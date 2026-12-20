import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

private lemma extremal_ub_core {n B : ℕ} (p : Equiv.Perm (Fin n)) (H w : Fin n → Fin n → ℕ)
    (hn : 0 < n)
    (hwH : ∀ i j, p j ≤ p i → w i j ≤ H i j)
    (hB : (∑ i, ((∑ j, w i j) - (∑ j, w j i))) ≤ B) :
    (∑ i, ∑ j, w i j) ≤ B * (n - 1) +
      ∑ i, ∑ j, if p j ≤ p i then H i j * (1 + ((p i).val - (p j).val)) else 0 := by
  let V : ℕ := ∑ i, ∑ j, if p j ≤ p i then H i j * (1 + ((p i).val - (p j).val)) else 0
  have hedge : ∀ i j : Fin n,
      (w i j : ℤ) ≤ (w i j : ℤ) * (((p j).val : ℤ) - ((p i).val : ℤ)) +
        ((if p j ≤ p i then H i j * (1 + ((p i).val - (p j).val)) else 0 : ℕ) : ℤ) := by
    intro i j
    by_cases hpji : p j ≤ p i
    · rw [if_pos hpji]
      have hle : (p j).val ≤ (p i).val := Fin.le_def.mp hpji
      have hwle : (w i j : ℤ) ≤ (H i j : ℤ) := Int.ofNat_le.mpr (hwH i j hpji)
      have hpos : (0 : ℤ) ≤ 1 + (((p i).val : ℤ) - ((p j).val : ℤ)) := by omega
      have hcast : ((H i j * (1 + ((p i).val - (p j).val)) : ℕ) : ℤ) =
          (H i j : ℤ) * (1 + (((p i).val : ℤ) - ((p j).val : ℤ))) := by
        push_cast [Nat.cast_sub hle]; ring
      rw [hcast]
      nlinarith
    · rw [if_neg hpji]
      have hlt : (p i).val < (p j).val := lt_of_not_ge (fun h => hpji (Fin.le_def.mpr h))
      have h1 : (1 : ℤ) ≤ ((p j).val : ℤ) - ((p i).val : ℤ) := by omega
      have hwnn : (0 : ℤ) ≤ (w i j : ℤ) := Int.ofNat_nonneg (w i j)
      push_cast
      nlinarith
  have hsum_edge : (∑ i : Fin n, ∑ j : Fin n, (w i j : ℤ)) ≤
      (∑ i : Fin n, ∑ j : Fin n, (w i j : ℤ) * (((p j).val : ℤ) - ((p i).val : ℤ))) + (V : ℤ) := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, (w i j : ℤ)) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          ((w i j : ℤ) * (((p j).val : ℤ) - ((p i).val : ℤ)) +
            ((if p j ≤ p i then H i j * (1 + ((p i).val - (p j).val)) else 0 : ℕ) : ℤ)) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hedge i j))
    have h2 : (∑ i : Fin n, ∑ j : Fin n,
          ((w i j : ℤ) * (((p j).val : ℤ) - ((p i).val : ℤ)) +
            ((if p j ≤ p i then H i j * (1 + ((p i).val - (p j).val)) else 0 : ℕ) : ℤ))) =
        (∑ i : Fin n, ∑ j : Fin n, (w i j : ℤ) * (((p j).val : ℤ) - ((p i).val : ℤ))) + (V : ℤ) := by
      simp_rw [Finset.sum_add_distrib]
      dsimp only [V]
      push_cast
      rfl
    linarith
  let N1 : ℤ := ((n - 1 : ℕ) : ℤ)
  have hpot : (∑ i : Fin n, ∑ j : Fin n, (w i j : ℤ) * (((p j).val : ℤ) - ((p i).val : ℤ))) =
      ∑ i : Fin n, (N1 - ((p i).val : ℤ)) *
        ((∑ j : Fin n, (w i j : ℤ)) - (∑ j : Fin n, (w j i : ℤ))) := by
    have hsplit1 : (∑ i : Fin n, ∑ j : Fin n, (w i j : ℤ) * (((p j).val : ℤ) - ((p i).val : ℤ))) =
        (∑ i : Fin n, ∑ j : Fin n, (w i j : ℤ) * ((p j).val : ℤ)) -
        (∑ i : Fin n, ∑ j : Fin n, (w i j : ℤ) * ((p i).val : ℤ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hswap1 : (∑ i : Fin n, ∑ j : Fin n, (w i j : ℤ) * ((p j).val : ℤ)) =
        ∑ i : Fin n, ((p i).val : ℤ) * (∑ j : Fin n, (w j i : ℤ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hout1 : (∑ i : Fin n, ∑ j : Fin n, (w i j : ℤ) * ((p i).val : ℤ)) =
        ∑ i : Fin n, ((p i).val : ℤ) * (∑ j : Fin n, (w i j : ℤ)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hzero_bal : (∑ i : Fin n, N1 * ((∑ j : Fin n, (w i j : ℤ)) - (∑ j : Fin n, (w j i : ℤ)))) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have hcomm : (∑ i : Fin n, ∑ j : Fin n, (w j i : ℤ)) = ∑ i : Fin n, ∑ j : Fin n, (w i j : ℤ) :=
        Finset.sum_comm
      rw [hcomm, sub_self, mul_zero]
    rw [hsplit1, hswap1, hout1]
    have hrhs : (∑ i : Fin n, (N1 - ((p i).val : ℤ)) *
          ((∑ j : Fin n, (w i j : ℤ)) - (∑ j : Fin n, (w j i : ℤ)))) =
        (∑ i : Fin n, N1 * ((∑ j : Fin n, (w i j : ℤ)) - (∑ j : Fin n, (w j i : ℤ)))) +
        ((∑ i : Fin n, ((p i).val : ℤ) * (∑ j : Fin n, (w j i : ℤ))) -
         (∑ i : Fin n, ((p i).val : ℤ) * (∑ j : Fin n, (w i j : ℤ)))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have hpot_le : (∑ i : Fin n, (N1 - ((p i).val : ℤ)) *
        ((∑ j : Fin n, (w i j : ℤ)) - (∑ j : Fin n, (w j i : ℤ)))) ≤ ((B * (n - 1) : ℕ) : ℤ) := by
    have hvtx : ∀ i : Fin n,
        (N1 - ((p i).val : ℤ)) * ((∑ j : Fin n, (w i j : ℤ)) - (∑ j : Fin n, (w j i : ℤ))) ≤
        N1 * ((((∑ j : Fin n, w i j) - (∑ j : Fin n, w j i) : ℕ)) : ℤ) := by
      intro i
      have hlt_n : (p i).val < n := (p i).isLt
      have hcoef1 : (0 : ℤ) ≤ N1 - ((p i).val : ℤ) := by dsimp only [N1]; omega
      have hcoef2 : N1 - ((p i).val : ℤ) ≤ N1 := by dsimp only [N1]; omega
      let a_out : ℕ := ∑ j : Fin n, w i j
      let a_in : ℕ := ∑ j : Fin n, w j i
      have hout_c : (∑ j : Fin n, (w i j : ℤ)) = (a_out : ℤ) := by dsimp only [a_out]; push_cast; rfl
      have hin_c : (∑ j : Fin n, (w j i : ℤ)) = (a_in : ℤ) := by dsimp only [a_in]; push_cast; rfl
      rw [hout_c, hin_c]
      have hdiff_le : (a_out : ℤ) - (a_in : ℤ) ≤ ((a_out - a_in : ℕ) : ℤ) := by omega
      have hdiff_nn : (0 : ℤ) ≤ ((a_out - a_in : ℕ) : ℤ) := Int.ofNat_nonneg _
      nlinarith
    have hsum1 : (∑ i : Fin n, (N1 - ((p i).val : ℤ)) *
          ((∑ j : Fin n, (w i j : ℤ)) - (∑ j : Fin n, (w j i : ℤ)))) ≤
        N1 * ∑ i : Fin n, ((((∑ j : Fin n, w i j) - (∑ j : Fin n, w j i) : ℕ)) : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hvtx i)
    have hB_z : (∑ i : Fin n, ((((∑ j : Fin n, w i j) - (∑ j : Fin n, w j i) : ℕ)) : ℤ)) ≤ (B : ℤ) := by
      exact_mod_cast hB
    have hN1_nn : (0 : ℤ) ≤ N1 := Int.ofNat_nonneg _
    have hprod : N1 * ∑ i : Fin n, ((((∑ j : Fin n, w i j) - (∑ j : Fin n, w j i) : ℕ)) : ℤ) ≤
        ((B * (n - 1) : ℕ) : ℤ) := by
      have h2 : N1 * ∑ i : Fin n, ((((∑ j : Fin n, w i j) - (∑ j : Fin n, w j i) : ℕ)) : ℤ) ≤ N1 * (B : ℤ) :=
        mul_le_mul_of_nonneg_left hB_z hN1_nn
      have h3 : N1 * (B : ℤ) = ((B * (n - 1) : ℕ) : ℤ) := by dsimp only [N1]; push_cast; ring
      linarith
    linarith
  have htot_z : ((∑ i : Fin n, ∑ j : Fin n, w i j : ℕ) : ℤ) ≤ ((B * (n - 1) + V : ℕ) : ℤ) := by
    have h1 : ((∑ i : Fin n, ∑ j : Fin n, w i j : ℕ) : ℤ) = ∑ i : Fin n, ∑ j : Fin n, (w i j : ℤ) := by
      push_cast; rfl
    have h2 : ((B * (n - 1) + V : ℕ) : ℤ) = ((B * (n - 1) : ℕ) : ℤ) + (V : ℤ) := by push_cast; rfl
    linarith
  exact Int.ofNat_le.mp htot_z



private lemma exists_bijOn_subset {α : Type*} [Fintype α]
    (f : α → α) : ∀ (m : ℕ) (W : Finset α), W.card ≤ m → W.Nonempty →
    (∀ i ∈ W, f i ∈ W) →
    ∃ S : Finset α, S ⊆ W ∧ S.Nonempty ∧ Set.BijOn f (↑S : Set α) (↑S : Set α) := by
  intro m
  induction m with
  | zero =>
    intro W hle hne
    rcases hne with ⟨x, hx⟩
    have hpos : 0 < W.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  | succ m ih =>
    intro W hle hne hmaps
    let W' : Finset α := W.image f
    have hW'_sub : W' ⊆ W := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hmaps x hx
    have hW'_le : W'.card ≤ W.card := Finset.card_le_card hW'_sub
    by_cases hlt : W'.card < W.card
    · have hW'_m : W'.card ≤ m := by omega
      have hW'_ne : W'.Nonempty := hne.image f
      have hW'_maps : ∀ y ∈ W', f y ∈ W' := fun y hy =>
        Finset.mem_image_of_mem f (hW'_sub hy)
      rcases ih W' hW'_m hW'_ne hW'_maps with ⟨S, hSW', hSne, hbij⟩
      exact ⟨S, Finset.Subset.trans hSW' hW'_sub, hSne, hbij⟩
    · have hcard_eq : W'.card = W.card := by omega
      have hW'_eq : W' = W := Finset.eq_of_subset_of_card_le hW'_sub (by omega)
      refine ⟨W, Finset.Subset.refl W, hne, ?_⟩
      refine ⟨fun x hx => hmaps x hx, ?_, ?_⟩
      · intro x1 hx1 x2 hx2 hfeq
        by_contra hne_x
        have himg_sub : W' ⊆ (W.erase x2).image f := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
          by_cases hzx2 : z = x2
          · rw [hzx2, ← hfeq]
            exact Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hne_x, hx1⟩)
          · exact Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hzx2, hz⟩)
        have h1 : W'.card ≤ ((W.erase x2).image f).card := Finset.card_le_card himg_sub
        have h2 : ((W.erase x2).image f).card ≤ (W.erase x2).card := Finset.card_image_le
        have h3 : (W.erase x2).card < W.card := Finset.card_erase_lt_of_mem hx2
        omega
      · intro y hy
        have hy' : y ∈ W' := hW'_eq.symm ▸ hy
        rcases Finset.mem_image.mp hy' with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩

private lemma topo_labeling {n : ℕ} (E : Fin n → Fin n → Prop)
    (hacyc : ¬ ∃ S : Finset (Fin n), S.Nonempty ∧ ∃ f : Fin n → Fin n,
      Set.BijOn f (↑S : Set (Fin n)) (↑S : Set (Fin n)) ∧ ∀ i ∈ S, E i (f i)) :
    ∀ (k : ℕ) (U : Finset (Fin n)), U.card = k →
    ∃ g : Fin n → ℕ,
      (∀ x ∈ U, g x < k) ∧
      Set.InjOn g (↑U : Set (Fin n)) ∧
      (∀ i ∈ U, ∀ j ∈ U, E i j → g i < g j) := by
  intro k
  induction k with
  | zero =>
    intro U hcard
    have hU : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ k ih =>
    intro U hcard
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hsink_ex : ∃ u ∈ U, ∀ j ∈ U, ¬ E u j := by
      by_contra hno
      have hall : ∀ i ∈ U, ∃ j ∈ U, E i j := by
        intro i hi
        by_contra h1
        apply hno
        refine ⟨i, hi, fun j hj he => h1 ⟨j, hj, he⟩⟩
      let f : Fin n → Fin n := fun i => if hi : i ∈ U then Classical.choose (hall i hi) else i
      have hfU : ∀ i ∈ U, f i ∈ U := by
        intro i hi; dsimp only [f]; rw [dif_pos hi]; exact (Classical.choose_spec (hall i hi)).1
      have hfE : ∀ i ∈ U, E i (f i) := by
        intro i hi; dsimp only [f]; rw [dif_pos hi]; exact (Classical.choose_spec (hall i hi)).2
      rcases exists_bijOn_subset f (k + 1) U (by omega) hUne hfU with ⟨S, hSU, hSne, hbij⟩
      exact hacyc ⟨S, hSne, f, hbij, fun i hi => hfE i (hSU hi)⟩
    rcases hsink_ex with ⟨u, huU, hsink⟩
    let U' : Finset (Fin n) := U.erase u
    have hcard' : U'.card = k := by
      change (U.erase u).card = k
      rw [Finset.card_erase_of_mem huU, hcard]
      rfl
    rcases ih U' hcard' with ⟨g', hlt', hinj', hord'⟩
    let g : Fin n → ℕ := fun x => if x = u then k else g' x
    refine ⟨g, ?_, ?_, ?_⟩
    · intro x hx
      dsimp only [g]
      by_cases hxu : x = u
      · rw [if_pos hxu]; omega
      · rw [if_neg hxu]
        have hx' : x ∈ U' := Finset.mem_erase.mpr ⟨hxu, hx⟩
        have := hlt' x hx'
        omega
    · intro x hx y hy heq
      dsimp only [g] at heq
      by_cases hxu : x = u
      · by_cases hyu : y = u
        · rw [hxu, hyu]
        · rw [if_pos hxu, if_neg hyu] at heq
          have hy' : y ∈ U' := Finset.mem_erase.mpr ⟨hyu, hy⟩
          have := hlt' y hy'
          omega
      · by_cases hyu : y = u
        · rw [if_neg hxu, if_pos hyu] at heq
          have hx' : x ∈ U' := Finset.mem_erase.mpr ⟨hxu, hx⟩
          have := hlt' x hx'
          omega
        · rw [if_neg hxu, if_neg hyu] at heq
          exact hinj' (Finset.mem_erase.mpr ⟨hxu, hx⟩) (Finset.mem_erase.mpr ⟨hyu, hy⟩) heq
    · intro i hi j hj heij
      have hiu : i ≠ u := fun h => by subst h; exact hsink j hj heij
      have hi' : i ∈ U' := Finset.mem_erase.mpr ⟨hiu, hi⟩
      dsimp only [g]
      rw [if_neg hiu]
      by_cases hju : j = u
      · rw [if_pos hju]; exact hlt' i hi'
      · rw [if_neg hju]
        exact hord' i hi' j (Finset.mem_erase.mpr ⟨hju, hj⟩) heij

private lemma order_core : (by
  classical
  exact
    ∀ (n : ℕ) (w H : Fin n → Fin n → ℕ),
      ((∃ S : Finset (Fin n), S.Nonempty ∧ ∃ f : Fin n → Fin n,
        Set.BijOn f (↑S : Set (Fin n)) (↑S : Set (Fin n)) ∧
        ∀ i ∈ S, H i (f i) < w i (f i)) ↔
       (∀ p : Equiv.Perm (Fin n), ∃ i j : Fin n, p j ≤ p i ∧ H i j < w i j))) := by
  classical
  intro n w H
  constructor
  · rintro ⟨S, hSne, f, hbij, hstrict⟩ p
    let T : Finset (Fin n) := S.image p
    have hTne : T.Nonempty := hSne.image p
    let m : Fin n := T.min' hTne
    have hm_mem : m ∈ T := Finset.min'_mem T hTne
    rcases Finset.mem_image.mp hm_mem with ⟨j0, hj0S, hpj0⟩
    rcases hbij.2.2 hj0S with ⟨i, hiS, hfi⟩
    refine ⟨i, f i, ?_, hstrict i hiS⟩
    rw [hfi, hpj0]
    exact Finset.min'_le T (p i) (Finset.mem_image_of_mem p hiS)
  · intro hall_p
    by_contra hacyc
    have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    rcases topo_labeling (fun i j => H i j < w i j) hacyc n Finset.univ hcard_univ with
      ⟨g, hlt, hinj, hord⟩
    let pf : Fin n → Fin n := fun x => ⟨g x, hlt x (Finset.mem_univ x)⟩
    have hpf_inj : Function.Injective pf := fun x y heq =>
      hinj (Finset.mem_univ x) (Finset.mem_univ y) (congrArg Fin.val heq)
    have hpf_bij : Function.Bijective pf := by
      refine ⟨hpf_inj, fun y => ?_⟩
      have hc : (Finset.univ.image pf).card = (Finset.univ : Finset (Fin n)).card :=
        Finset.card_image_of_injective Finset.univ hpf_inj
      have huniv : Finset.univ.image pf = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
      have hy : y ∈ Finset.univ.image pf := huniv.symm ▸ Finset.mem_univ y
      exact Finset.mem_image.mp hy |>.imp (fun _ h => h.2)
    let p : Equiv.Perm (Fin n) := Equiv.ofBijective pf hpf_bij
    have hp_val : ∀ x : Fin n, (p x).val = g x := fun x => by
      change (Equiv.ofBijective pf _ x).val = g x
      rw [Equiv.ofBijective_apply]
    rcases hall_p p with ⟨i, j, hpji, hstrict⟩
    have hle : g j ≤ g i := by
      rw [← hp_val j, ← hp_val i]
      exact Fin.le_def.mp hpji
    have hgt : g i < g j := hord i (Finset.mem_univ i) j (Finset.mem_univ j) hstrict
    omega

theorem Conjectures.Goldbach.Hpz77aRoutes : (by
  classical
  exact
    ∀ (n k : ℕ) (P : Finset ℕ) (s t : ℕ → Fin n) (R : ℕ → ℕ → Prop)
        (D : Fin n → Fin n → ℕ),
      0 < n → 0 < k → (∀ x ∈ P, R x x) → (∀ x ∈ P, ∀ y ∈ P, R x y → R y x) →
      let A := fun i j => P.filter fun x => s x = i ∧ t x = j
      (∀ x ∈ P, ∀ i j, ((A i j).filter fun y => R x y).card ≤ D i j) →
      let B := ∑ i, (((P.filter fun x => s x = i).card) - (P.filter fun x => t x = i).card)
      (∀ p : Equiv.Perm (Fin n), B*(n-1) +
        (∑ i, ∑ j, if p j ≤ p i then n*k*D i j*(1+((p i).val-(p j).val)) else 0) < P.card) →
      ∃ S : Finset (Fin n), S.Nonempty ∧ ∃ f : Fin n → Fin n,
        Set.BijOn f (↑S : Set (Fin n)) (↑S : Set (Fin n)) ∧
        ∃ g : Fin k → Fin n → ℕ, (∀ a i, i ∈ S → g a i ∈ A i (f i)) ∧
          ∀ a b i j, i ∈ S → j ∈ S → (a,i) ≠ (b,j) → ¬ R (g a i) (g b j)) := by
  classical
  intro n k P s t R D hn _hk _hrefl hsym A hdeg B hstrict_p
  let w : Fin n → Fin n → ℕ := fun i j => (A i j).card
  let H : Fin n → Fin n → ℕ := fun i j => n * k * D i j
  have hrow : ∀ i : Fin n, (∑ j : Fin n, w i j) = (P.filter (fun x => s x = i)).card := by
    intro i
    dsimp only [w, A]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := P.filter (fun x => s x = i)) (t := (Finset.univ : Finset (Fin n)))
      (f := t) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1; ext x
    simp only [Finset.mem_filter, and_assoc]
  have hcol : ∀ i : Fin n, (∑ j : Fin n, w j i) = (P.filter (fun x => t x = i)).card := by
    intro i
    dsimp only [w, A]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := P.filter (fun x => t x = i)) (t := (Finset.univ : Finset (Fin n)))
      (f := s) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1; ext x
    simp only [Finset.mem_filter]
    tauto
  have htot : (∑ i : Fin n, ∑ j : Fin n, w i j) = P.card := by
    simp_rw [hrow]
    symm
    exact Finset.card_eq_sum_card_fiberwise (s := P) (t := (Finset.univ : Finset (Fin n)))
      (f := s) (fun _ _ => Finset.mem_univ _)
  have hbal : (∑ i : Fin n, ((∑ j : Fin n, w i j) - (∑ j : Fin n, w j i))) ≤ B := by
    dsimp only [B]
    simp_rw [hrow, hcol]
    exact le_rfl
  have hall_p : ∀ p : Equiv.Perm (Fin n), ∃ i j : Fin n, p j ≤ p i ∧ H i j < w i j := by
    intro p
    by_contra hno
    have hle : ∀ i j : Fin n, p j ≤ p i → w i j ≤ H i j := by
      intro i j hpji
      by_contra hgt
      exact hno ⟨i, j, hpji, lt_of_not_ge hgt⟩
    have hub := extremal_ub_core p H w hn hle hbal
    have hlt := hstrict_p p
    rw [htot] at hub
    dsimp only [H] at hub
    omega
  rcases (order_core n w H).mpr hall_p with ⟨S, hSne, f, hbij, hlarge⟩
  refine ⟨S, hSne, f, hbij, ?_⟩
  have hgreedy : ∀ (m : ℕ) (U : Finset (Fin k × Fin n)),
      U.card = m → m ≤ n * k → (∀ q ∈ U, q.2 ∈ S) →
      ∃ h : Fin k × Fin n → ℕ,
        (∀ q ∈ U, h q ∈ A q.2 (f q.2)) ∧
        (∀ q1 ∈ U, ∀ q2 ∈ U, q1 ≠ q2 → ¬ R (h q1) (h q2)) := by
    intro m
    induction m with
    | zero =>
      intro U hcard _ _
      have hU : U = ∅ := Finset.card_eq_zero.mp hcard
      subst hU
      exact ⟨fun _ => 0, by simp, by simp⟩
    | succ m ih =>
      intro U hcard hmle hUS
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      rcases hUne with ⟨q0, hq0U⟩
      let U' : Finset (Fin k × Fin n) := U.erase q0
      have hcard' : U'.card = m := by
        change (U.erase q0).card = m
        rw [Finset.card_erase_of_mem hq0U, hcard]; rfl
      rcases ih U' hcard' (by omega) (fun q hq => hUS q (Finset.mem_of_mem_erase hq)) with
        ⟨h', hh'A, hh'R⟩
      let i0 : Fin n := q0.2
      have hi0S : i0 ∈ S := hUS q0 hq0U
      let Bad : Finset ℕ := U'.biUnion (fun q => (A i0 (f i0)).filter (fun y => R (h' q) y))
      have hBad_card : Bad.card < (A i0 (f i0)).card := by
        have h1 : Bad.card ≤ ∑ q ∈ U', ((A i0 (f i0)).filter (fun y => R (h' q) y)).card :=
          Finset.card_biUnion_le
        have h2 : (∑ q ∈ U', ((A i0 (f i0)).filter (fun y => R (h' q) y)).card) ≤
            ∑ _q ∈ U', D i0 (f i0) := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          have hqP : h' q ∈ P := (Finset.mem_filter.mp (hh'A q hq)).1
          exact hdeg (h' q) hqP i0 (f i0)
        rw [Finset.sum_const, hcard', smul_eq_mul] at h2
        have h3 : m * D i0 (f i0) ≤ n * k * D i0 (f i0) :=
          Nat.mul_le_mul_right (D i0 (f i0)) (by omega)
        have h4 : n * k * D i0 (f i0) < (A i0 (f i0)).card := hlarge i0 hi0S
        omega
      have hsdiff_ne : ((A i0 (f i0)) \ Bad).Nonempty := by
        apply Finset.card_pos.mp
        have hsd := Finset.le_card_sdiff Bad (A i0 (f i0))
        omega
      rcases hsdiff_ne with ⟨y0, hy0_mem⟩
      have hy0A : y0 ∈ A i0 (f i0) := (Finset.mem_sdiff.mp hy0_mem).1
      have hy0_notBad : y0 ∉ Bad := (Finset.mem_sdiff.mp hy0_mem).2
      let h : Fin k × Fin n → ℕ := fun q => if q = q0 then y0 else h' q
      refine ⟨h, ?_, ?_⟩
      · intro q hq
        dsimp only [h]
        by_cases hqq0 : q = q0
        · rw [if_pos hqq0, hqq0]; exact hy0A
        · rw [if_neg hqq0]; exact hh'A q (Finset.mem_erase.mpr ⟨hqq0, hq⟩)
      · intro q1 hq1 q2 hq2 hne12
        dsimp only [h]
        by_cases h1 : q1 = q0
        · have h2 : q2 ≠ q0 := fun heq => hne12 (h1.trans heq.symm)
          rw [if_pos h1, if_neg h2]
          have hq2' : q2 ∈ U' := Finset.mem_erase.mpr ⟨h2, hq2⟩
          intro hR
          have hy0P : y0 ∈ P := (Finset.mem_filter.mp hy0A).1
          have hq2P : h' q2 ∈ P := (Finset.mem_filter.mp (hh'A q2 hq2')).1
          have hR' : R (h' q2) y0 := hsym y0 hy0P (h' q2) hq2P hR
          apply hy0_notBad
          exact Finset.mem_biUnion.mpr ⟨q2, hq2', Finset.mem_filter.mpr ⟨hy0A, hR'⟩⟩
        · by_cases h2 : q2 = q0
          · rw [if_neg h1, if_pos h2]
            have hq1' : q1 ∈ U' := Finset.mem_erase.mpr ⟨h1, hq1⟩
            intro hR
            apply hy0_notBad
            exact Finset.mem_biUnion.mpr ⟨q1, hq1', Finset.mem_filter.mpr ⟨hy0A, hR⟩⟩
          · rw [if_neg h1, if_neg h2]
            exact hh'R q1 (Finset.mem_erase.mpr ⟨h1, hq1⟩) q2 (Finset.mem_erase.mpr ⟨h2, hq2⟩) hne12
  let Uall : Finset (Fin k × Fin n) := (Finset.univ : Finset (Fin k)) ×ˢ S
  have hU_card : Uall.card ≤ n * k := by
    dsimp only [Uall]
    rw [Finset.card_product, Finset.card_fin]
    have hSn : S.card ≤ n := by
      have h1 := Finset.card_le_univ S
      rw [Fintype.card_fin] at h1
      exact h1
    calc k * S.card ≤ k * n := Nat.mul_le_mul_left k hSn
      _ = n * k := Nat.mul_comm k n
  rcases hgreedy Uall.card Uall rfl hU_card (fun q hq => (Finset.mem_product.mp hq).2) with
    ⟨h, hhA, hhR⟩
  refine ⟨fun a i => h (a, i), ?_, ?_⟩
  · intro a i hiS
    exact hhA (a, i) (Finset.mem_product.mpr ⟨Finset.mem_univ a, hiS⟩)
  · intro a b i j hiS hjS hne
    exact hhR (a, i) (Finset.mem_product.mpr ⟨Finset.mem_univ a, hiS⟩)
      (b, j) (Finset.mem_product.mpr ⟨Finset.mem_univ b, hjS⟩) hne
