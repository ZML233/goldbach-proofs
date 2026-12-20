import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace Hpz76sDistanceAux

private lemma pref_succ (P : Finset ℕ) (z : ℕ → ℤ) (x : ℕ) :
    (∑ i ∈ P ∩ Finset.Ico 0 (x + 1), z i) =
      (∑ i ∈ P ∩ Finset.Ico 0 x, z i) + if x ∈ P then z x else 0 := by
  have hico : Finset.Ico 0 (x + 1) = insert x (Finset.Ico 0 x) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hxnot : x ∉ Finset.Ico 0 x := by simp
  rw [hico]
  by_cases hxP : x ∈ P
  · have hinter : P ∩ insert x (Finset.Ico 0 x) = insert x (P ∩ Finset.Ico 0 x) := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hiP, rfl | hiI⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hiP, hiI⟩
      · rintro (rfl | ⟨hiP, hiI⟩)
        · exact ⟨hxP, Or.inl rfl⟩
        · exact ⟨hiP, Or.inr hiI⟩
    have hxnot' : x ∉ P ∩ Finset.Ico 0 x := fun h => hxnot (Finset.mem_inter.mp h).2
    simp only [hxP, ↓reduceIte]
    rw [hinter, Finset.sum_insert hxnot', add_comm]
  · have hinter : P ∩ insert x (Finset.Ico 0 x) = P ∩ Finset.Ico 0 x := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hiP, rfl | hiI⟩
        · exact absurd hiP hxP
        · exact ⟨hiP, hiI⟩
      · rintro ⟨hiP, hiI⟩
        exact ⟨hiP, Or.inr hiI⟩
    rw [hinter]
    simp only [hxP, ↓reduceIte, add_zero]

private lemma sum_Ico_eq_pref_sub (P : Finset ℕ) (z : ℕ → ℤ) {l r : ℕ} (hlr : l ≤ r) :
    (∑ i ∈ P ∩ Finset.Ico l r, z i) =
      (∑ i ∈ P ∩ Finset.Ico 0 r, z i) - (∑ i ∈ P ∩ Finset.Ico 0 l, z i) := by
  have hunion : P ∩ Finset.Ico 0 r = (P ∩ Finset.Ico 0 l) ∪ (P ∩ Finset.Ico l r) := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Ico]
    by_cases hiP : i ∈ P <;> simp only [hiP, true_and, false_and, or_self]
    omega
  have hdisj : Disjoint (P ∩ Finset.Ico 0 l) (P ∩ Finset.Ico l r) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have a1 := (Finset.mem_Ico.mp (Finset.mem_inter.mp h1).2).2
    have a2 := (Finset.mem_Ico.mp (Finset.mem_inter.mp h2).2).1
    omega
  rw [hunion, Finset.sum_union hdisj]
  linarith

private lemma sum_Ico_sub (g : ℕ → ℤ) {l r : ℕ} (hlr : l ≤ r) :
    (∑ i ∈ Finset.Ico l r, (g (i + 1) - g i)) = g r - g l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlr
  clear hlr
  induction k with
  | zero => simp
  | succ k ih =>
    have hico : Finset.Ico l (l + (k + 1)) = insert (l + k) (Finset.Ico l (l + k)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : l + k ∉ Finset.Ico l (l + k) := by simp
    rw [hico, Finset.sum_insert hnot, ih]
    have heq : l + (k + 1) = l + k + 1 := by omega
    rw [heq]
    linarith

private lemma levels_fwd (P : Finset ℕ) (z : ℕ → ℤ) (d : ℕ)
    (hz : ∀ i ∈ P, |z i| ≤ 1)
    (hT : ∀ l r : ℕ, |∑ i ∈ P ∩ Finset.Ico l r, z i| ≤ (d : ℤ)) :
    ∃ f : ℕ → ℕ, (∀ i ∈ P, z i ≠ 0 → f i < d) ∧
      ∀ l r : ℕ, ∀ k < d,
        let v := ∑ i ∈ (P ∩ Finset.Ico l r).filter (fun i => f i = k), z i
        |v| ≤ 1 ∧ 0 ≤ v * (∑ i ∈ P ∩ Finset.Ico l r, z i) ∧
          ((∑ i ∈ P ∩ Finset.Ico l r, z i) = 0 → v = 0) := by
  let pref : ℕ → ℤ := fun x => ∑ i ∈ P ∩ Finset.Ico 0 x, z i
  let M : ℕ := P.sup id + 1
  have hpref_const : ∀ x : ℕ, M ≤ x → pref x = pref M := by
    intro x hx
    dsimp only [pref]
    congr 1
    ext i
    simp only [Finset.mem_inter, Finset.mem_Ico]
    constructor
    · rintro ⟨hiP, _, _⟩
      have hle : i ≤ P.sup id := Finset.le_sup (f := id) hiP
      exact ⟨hiP, Nat.zero_le _, by omega⟩
    · rintro ⟨hiP, _, hlt⟩
      exact ⟨hiP, Nat.zero_le _, by omega⟩
  let R : Finset ℤ := (Finset.range (M + 1)).image pref
  have hRne : R.Nonempty := ⟨pref 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩
  let m0 : ℤ := R.min' hRne
  have hm0_mem : m0 ∈ R := Finset.min'_mem R hRne
  rcases Finset.mem_image.mp hm0_mem with ⟨x0, _, hx0⟩
  have hpref_mem : ∀ x : ℕ, pref x ∈ R := by
    intro x
    by_cases hxM : x ≤ M
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), rfl⟩
    · rw [hpref_const x (by omega)]
      exact Finset.mem_image.mpr ⟨M, Finset.mem_range.mpr (by omega), rfl⟩
  have hm0_le : ∀ x : ℕ, m0 ≤ pref x := fun x => Finset.min'_le R (pref x) (hpref_mem x)
  have hpref_diff_le : ∀ x : ℕ, pref x - m0 ≤ (d : ℤ) := by
    intro x
    rw [← hx0]
    rcases le_total x0 x with hle | hle
    · have hs := sum_Ico_eq_pref_sub P z hle
      have hb := abs_le.mp (hT x0 x)
      dsimp only [pref] at hs ⊢
      linarith
    · have hs := sum_Ico_eq_pref_sub P z hle
      have hb := abs_le.mp (hT x x0)
      dsimp only [pref] at hs ⊢
      linarith
  let h : ℕ → ℕ := fun x => (pref x - m0).toNat
  have hh_cast : ∀ x : ℕ, (h x : ℤ) = pref x - m0 := fun x =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (hm0_le x))
  have hh_le : ∀ x : ℕ, h x ≤ d := by
    intro x
    have h1 := hh_cast x
    have h2 := hpref_diff_le x
    omega
  let f : ℕ → ℕ := fun i => if z i = 1 then h i else h i - 1
  have hstep_h : ∀ i : ℕ, (h (i + 1) : ℤ) = (h i : ℤ) + if i ∈ P then z i else 0 := by
    intro i
    rw [hh_cast (i + 1), hh_cast i]
    have hs := pref_succ P z i
    dsimp only [pref] at hs ⊢
    linarith
  refine ⟨f, ?_, ?_⟩
  · intro i hiP hzne
    have hzb := abs_le.mp (hz i hiP)
    have hs := hstep_h i
    simp only [hiP, ↓reduceIte] at hs
    have hh1 := hh_le (i + 1)
    have hh0 := hh_le i
    dsimp only [f]
    by_cases h1 : z i = 1
    · simp only [h1, ↓reduceIte]
      omega
    · simp only [h1, ↓reduceIte]
      have hm1 : z i = -1 := by omega
      omega
  · intro l r k hk
    dsimp only
    by_cases hlr : l ≤ r
    · let ind : ℕ → ℤ := fun x => if k < h x then 1 else 0
      have hind_step : ∀ i : ℕ, ind (i + 1) - ind i = if i ∈ P ∧ f i = k then z i else 0 := by
        intro i
        have hs := hstep_h i
        dsimp only [ind, f]
        by_cases hiP : i ∈ P
        · simp only [hiP, ↓reduceIte, true_and] at hs ⊢
          have hzb := abs_le.mp (hz i hiP)
          by_cases h1 : z i = 1
          · simp only [h1, ↓reduceIte] at hs ⊢
            by_cases hkeq : h i = k
            · have hlt1 : k < h (i + 1) := by omega
              simp only [hkeq, hlt1, ↓reduceIte, lt_irrefl]
              omega
            · by_cases hlt0 : k < h i
              · have hlt1 : k < h (i + 1) := by omega
                simp only [hkeq, hlt1, hlt0, ↓reduceIte, sub_self]
              · have hlt1 : ¬(k < h (i + 1)) := by omega
                simp only [hkeq, hlt1, hlt0, ↓reduceIte, sub_self]
          · simp only [h1, ↓reduceIte] at hs ⊢
            by_cases hm1 : z i = -1
            · simp only [hm1] at hs ⊢
              by_cases hkeq : h i - 1 = k
              · have hlt1 : ¬(k < h (i + 1)) := by omega
                have hlt0 : k < h i := by omega
                simp only [hkeq, hlt1, hlt0, ↓reduceIte]
                omega
              · by_cases hlt0 : k < h i
                · have hlt1 : k < h (i + 1) := by omega
                  simp only [hkeq, hlt1, hlt0, ↓reduceIte, sub_self]
                · have hlt1 : ¬(k < h (i + 1)) := by omega
                  simp only [hkeq, hlt1, hlt0, ↓reduceIte, sub_self]
            · have h0 : z i = 0 := by omega
              simp only [h0, add_zero] at hs
              have heq : h (i + 1) = h i := by omega
              rw [heq, sub_self, h0, ite_self]
        · simp only [hiP, ↓reduceIte, add_zero, false_and] at hs ⊢
          have heq : h (i + 1) = h i := by omega
          rw [heq, sub_self]
      have hv_eq : (∑ i ∈ (P ∩ Finset.Ico l r).filter (fun i => f i = k), z i) = ind r - ind l := by
        have h1 : (∑ i ∈ (P ∩ Finset.Ico l r).filter (fun i => f i = k), z i) =
            ∑ i ∈ Finset.Ico l r, if i ∈ P ∧ f i = k then z i else 0 := by
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨⟨a, b⟩, c⟩⟩
        rw [h1]
        have h2 : (∑ i ∈ Finset.Ico l r, if i ∈ P ∧ f i = k then z i else 0) =
            ∑ i ∈ Finset.Ico l r, (ind (i + 1) - ind i) :=
          Finset.sum_congr rfl (fun i _ => (hind_step i).symm)
        rw [h2, sum_Ico_sub ind hlr]
      have hT_eq : (∑ i ∈ P ∩ Finset.Ico l r, z i) = (h r : ℤ) - (h l : ℤ) := by
        rw [sum_Ico_eq_pref_sub P z hlr]
        have hr := hh_cast r
        have hl := hh_cast l
        dsimp only [pref] at hr hl
        linarith
      rw [hv_eq, hT_eq]
      dsimp only [ind]
      by_cases hrk : k < h r <;> by_cases hlk : k < h l
      · simp only [hrk, hlk, ↓reduceIte, sub_self]
        exact ⟨by decide, by simp, fun _ => trivial⟩
      · simp only [hrk, hlk, ↓reduceIte, sub_zero, one_mul]
        exact ⟨by decide, by omega, fun h0 => by omega⟩
      · simp only [hrk, hlk, ↓reduceIte, zero_sub]
        exact ⟨by decide, by nlinarith, fun h0 => by omega⟩
      · simp only [hrk, hlk, ↓reduceIte, sub_self]
        exact ⟨by decide, by simp, fun _ => trivial⟩
    · have hemp : Finset.Ico l r = ∅ := Finset.Ico_eq_empty (by omega)
      simp [hemp]

private lemma card_inter_eq_sum (P X : Finset ℕ) (hXP : X ⊆ P) (l r : ℕ) :
    (((X ∩ Finset.Ico l r).card : ℕ) : ℤ) =
      ∑ i ∈ P ∩ Finset.Ico l r, if i ∈ X then (1 : ℤ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hset : X ∩ Finset.Ico l r = (P ∩ Finset.Ico l r).filter (fun i => i ∈ X) := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hiX, hiI⟩; exact ⟨⟨hXP hiX, hiI⟩, hiX⟩
    · rintro ⟨⟨_, hiI⟩, hiX⟩; exact ⟨hiX, hiI⟩
  rw [hset]

private lemma nat_dist_cast_eq_abs_sub (a b : ℕ) :
    ((Nat.dist a b : ℕ) : ℤ) = |(b : ℤ) - (a : ℤ)| := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, abs_of_nonneg (by omega)]
    omega
  · rw [Nat.dist_eq_sub_of_le_right hba, abs_of_nonpos (by omega)]
    omega

private lemma cube_main (P : Finset ℕ) (w : ℕ → ℚ) (lo hi : ℕ → ℕ → ℕ) (A B : Finset ℕ)
    (hbestA : (A ⊆ P ∧ ∀ l r, lo l r ≤ (A ∩ Finset.Ico l r).card ∧ (A ∩ Finset.Ico l r).card ≤ hi l r) ∧
      ∀ Y, (Y ⊆ P ∧ ∀ l r, lo l r ≤ (Y ∩ Finset.Ico l r).card ∧ (Y ∩ Finset.Ico l r).card ≤ hi l r) →
        (∑ i ∈ A, w i) ≤ ∑ i ∈ Y, w i)
    (hbestB : (B ⊆ P ∧ ∀ l r, lo l r ≤ (B ∩ Finset.Ico l r).card ∧ (B ∩ Finset.Ico l r).card ≤ hi l r) ∧
      ∀ Y, (Y ⊆ P ∧ ∀ l r, lo l r ≤ (Y ∩ Finset.Ico l r).card ∧ (Y ∩ Finset.Ico l r).card ≤ hi l r) →
        (∑ i ∈ B, w i) ≤ ∑ i ∈ Y, w i)
    (d : ℕ)
    (hdist : ∀ l r, Nat.dist (A ∩ Finset.Ico l r).card (B ∩ Finset.Ico l r).card ≤ d) :
    ∃ f : ℕ → ℕ,
      (∀ i ∈ P, (i ∈ A ↔ i ∈ B) ∨ f i < d) ∧
      let C := fun U : Finset ℕ => P.filter fun i => if f i ∈ U then i ∈ B else i ∈ A
      ∀ U ⊆ Finset.range d,
        ((C U ⊆ P ∧ ∀ l r, lo l r ≤ (C U ∩ Finset.Ico l r).card ∧ (C U ∩ Finset.Ico l r).card ≤ hi l r) ∧
          ∀ Y, (Y ⊆ P ∧ ∀ l r, lo l r ≤ (Y ∩ Finset.Ico l r).card ∧ (Y ∩ Finset.Ico l r).card ≤ hi l r) →
            (∑ i ∈ C U, w i) ≤ ∑ i ∈ Y, w i) ∧
        ∀ k < d, ∀ l r,
          Nat.dist (C U ∩ Finset.Ico l r).card (C (insert k U) ∩ Finset.Ico l r).card ≤ 1 := by
  classical
  have hAP : A ⊆ P := hbestA.1.1
  have hBP : B ⊆ P := hbestB.1.1
  let z : ℕ → ℤ := fun i => (if i ∈ B then (1 : ℤ) else 0) - (if i ∈ A then (1 : ℤ) else 0)
  have hz_bnd : ∀ i ∈ P, |z i| ≤ 1 := by
    intro i _
    dsimp only [z]
    by_cases hiB : i ∈ B <;> by_cases hiA : i ∈ A <;> simp only [hiB, hiA, ↓reduceIte] <;> decide
  have hT_eq : ∀ l r : ℕ, (∑ i ∈ P ∩ Finset.Ico l r, z i) =
      ((B ∩ Finset.Ico l r).card : ℤ) - ((A ∩ Finset.Ico l r).card : ℤ) := by
    intro l r
    rw [card_inter_eq_sum P B hBP l r, card_inter_eq_sum P A hAP l r, ← Finset.sum_sub_distrib]
  have hT_bnd : ∀ l r : ℕ, |∑ i ∈ P ∩ Finset.Ico l r, z i| ≤ (d : ℤ) := by
    intro l r
    rw [hT_eq l r, ← nat_dist_cast_eq_abs_sub]
    exact_mod_cast hdist l r
  rcases levels_fwd P z d hz_bnd hT_bnd with ⟨f, hfd, hprop⟩
  let C : Finset ℕ → Finset ℕ := fun U => P.filter fun i => if f i ∈ U then i ∈ B else i ∈ A
  have hfd' : ∀ i ∈ P, (i ∈ A ↔ i ∈ B) ∨ f i < d := by
    intro i hiP
    by_cases hiff : i ∈ A ↔ i ∈ B
    · exact Or.inl hiff
    · right
      refine hfd i hiP ?_
      dsimp only [z]
      by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB] at hiff ⊢
  let v : ℕ → ℕ → ℕ → ℤ := fun l r k =>
    ∑ i ∈ (P ∩ Finset.Ico l r).filter (fun i => f i = k), z i
  have hCU_diff : ∀ (U : Finset ℕ) (l r : ℕ),
      ((C U ∩ Finset.Ico l r).card : ℤ) - ((A ∩ Finset.Ico l r).card : ℤ) =
        ∑ k ∈ U, v l r k := by
    intro U l r
    have hCP : C U ⊆ P := Finset.filter_subset _ _
    rw [card_inter_eq_sum P (C U) hCP l r, card_inter_eq_sum P A hAP l r, ← Finset.sum_sub_distrib]
    have hpw : ∀ i ∈ P ∩ Finset.Ico l r,
        (if i ∈ C U then (1 : ℤ) else 0) - (if i ∈ A then 1 else 0) =
          if f i ∈ U then z i else 0 := by
      intro i hi
      have hiP : i ∈ P := (Finset.mem_inter.mp hi).1
      dsimp only [C, z]
      simp only [Finset.mem_filter, hiP, true_and]
      by_cases hU : f i ∈ U <;> simp [hU]
    rw [Finset.sum_congr rfl hpw, ← Finset.sum_filter]
    have hmaps : ∀ i ∈ (P ∩ Finset.Ico l r).filter (fun i => f i ∈ U), f i ∈ U :=
      fun i hi => (Finset.mem_filter.mp hi).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl ?_
    intro k hk
    dsimp only [v]
    congr 1
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hi, _⟩, rfl⟩; exact ⟨hi, rfl⟩
    · rintro ⟨hi, rfl⟩; exact ⟨⟨hi, hk⟩, rfl⟩
  have hT_decomp : ∀ l r : ℕ, (∑ k ∈ Finset.range d, v l r k) =
      ((B ∩ Finset.Ico l r).card : ℤ) - ((A ∩ Finset.Ico l r).card : ℤ) := by
    intro l r
    rw [← hCU_diff (Finset.range d) l r]
    have hCB : C (Finset.range d) = B := by
      ext i
      simp only [C, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hiP, hcond⟩
        by_cases hlt : f i < d
        · simp only [hlt, ↓reduceIte] at hcond; exact hcond
        · simp only [hlt, ↓reduceIte] at hcond
          rcases hfd' i hiP with hiff | hlt'
          · exact hiff.mp hcond
          · exact absurd hlt' hlt
      · intro hiB
        have hiP : i ∈ P := hBP hiB
        refine ⟨hiP, ?_⟩
        by_cases hlt : f i < d
        · simp only [hlt, ↓reduceIte]; exact hiB
        · simp only [hlt, ↓reduceIte]
          rcases hfd' i hiP with hiff | hlt'
          · exact hiff.mpr hiB
          · exact absurd hlt' hlt
    rw [hCB]
  have hok_CU : ∀ U ⊆ Finset.range d,
      C U ⊆ P ∧ ∀ l r, lo l r ≤ (C U ∩ Finset.Ico l r).card ∧ (C U ∩ Finset.Ico l r).card ≤ hi l r := by
    intro U hU
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro l r
    have hdiff := hCU_diff U l r
    have htot := hT_decomp l r
    have hA_ok := hbestA.1.2 l r
    have hB_ok := hbestB.1.2 l r
    rcases le_total ((A ∩ Finset.Ico l r).card : ℤ) ((B ∩ Finset.Ico l r).card : ℤ) with hAB | hBA
    · have hv_nn : ∀ k ∈ Finset.range d, 0 ≤ v l r k := by
        intro k hk
        have hp := hprop l r k (Finset.mem_range.mp hk)
        dsimp only at hp
        rw [hT_eq l r] at hp
        dsimp only [v]
        by_cases h0 : ((B ∩ Finset.Ico l r).card : ℤ) - ((A ∩ Finset.Ico l r).card : ℤ) = 0
        · rw [hp.2.2 h0]
        · have hpos : 0 < ((B ∩ Finset.Ico l r).card : ℤ) - ((A ∩ Finset.Ico l r).card : ℤ) := by omega
          have hmul := hp.2.1
          nlinarith
      have hge0 : 0 ≤ ∑ k ∈ U, v l r k := Finset.sum_nonneg (fun k hk => hv_nn k (hU hk))
      have hle_tot : (∑ k ∈ U, v l r k) ≤ ∑ k ∈ Finset.range d, v l r k :=
        Finset.sum_le_sum_of_subset_of_nonneg hU (fun k hk _ => hv_nn k hk)
      omega
    · have hv_np : ∀ k ∈ Finset.range d, v l r k ≤ 0 := by
        intro k hk
        have hp := hprop l r k (Finset.mem_range.mp hk)
        dsimp only at hp
        rw [hT_eq l r] at hp
        dsimp only [v]
        by_cases h0 : ((B ∩ Finset.Ico l r).card : ℤ) - ((A ∩ Finset.Ico l r).card : ℤ) = 0
        · rw [hp.2.2 h0]
        · have hneg : ((B ∩ Finset.Ico l r).card : ℤ) - ((A ∩ Finset.Ico l r).card : ℤ) < 0 := by omega
          have hmul := hp.2.1
          nlinarith
      have hle0 : (∑ k ∈ U, v l r k) ≤ 0 := Finset.sum_nonpos (fun k hk => hv_np k (hU hk))
      have hge_tot : (∑ k ∈ Finset.range d, v l r k) ≤ ∑ k ∈ U, v l r k := by
        have hdiff_s := Finset.sum_sdiff hU (f := v l r)
        have hsdiff_np : (∑ k ∈ Finset.range d \ U, v l r k) ≤ 0 :=
          Finset.sum_nonpos (fun k hk => hv_np k (Finset.mem_sdiff.mp hk).1)
        linarith
      omega
  refine ⟨f, hfd', ?_⟩
  dsimp only
  intro U hU
  refine ⟨⟨hok_CU U hU, ?_⟩, ?_⟩
  · let U' := Finset.range d \ U
    have hU' : U' ⊆ Finset.range d := Finset.sdiff_subset
    have hok1 := hok_CU U hU
    have hok2 := hok_CU U' hU'
    have hsum_w : (∑ i ∈ C U, w i) + (∑ i ∈ C U', w i) = (∑ i ∈ A, w i) + (∑ i ∈ B, w i) := by
      have hsum_filt : ∀ X : Finset ℕ, X ⊆ P → (∑ i ∈ X, w i) = ∑ i ∈ P, if i ∈ X then w i else 0 := by
        intro X hXP
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hXP h, h⟩, fun h => h.2⟩
      rw [hsum_filt (C U) hok1.1, hsum_filt (C U') hok2.1, hsum_filt A hAP, hsum_filt B hBP,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hiP
      dsimp only [C, U']
      simp only [Finset.mem_filter, hiP, true_and, Finset.mem_sdiff, Finset.mem_range]
      by_cases h1 : f i ∈ U
      · have hlt : f i < d := Finset.mem_range.mp (hU h1)
        simp only [h1, hlt, not_true_eq_false, and_false, ↓reduceIte]
        rw [add_comm]
      · by_cases hlt : f i < d
        · simp only [h1, hlt, not_false_eq_true, and_true, ↓reduceIte]
        · rcases hfd' i hiP with hiff | hlt'
          · simp only [h1, hlt, false_and, ↓reduceIte]
            by_cases hiA : i ∈ A
            · have hiB := hiff.mp hiA; simp [hiA, hiB]
            · have hiB : i ∉ B := fun hb => hiA (hiff.mpr hb); simp [hiA, hiB]
          · exact absurd hlt' hlt
    have hAB_eq : (∑ i ∈ A, w i) = ∑ i ∈ B, w i :=
      le_antisymm (hbestA.2 B hbestB.1) (hbestB.2 A hbestA.1)
    have hCU_ge : (∑ i ∈ A, w i) ≤ ∑ i ∈ C U, w i := hbestA.2 (C U) hok1
    have hCU'_ge : (∑ i ∈ A, w i) ≤ ∑ i ∈ C U', w i := hbestA.2 (C U') hok2
    have hCU_eq : (∑ i ∈ C U, w i) = ∑ i ∈ A, w i := by linarith
    intro Y hY
    rw [hCU_eq]
    exact hbestA.2 Y hY
  · intro k hk l r
    by_cases hkU : k ∈ U
    · rw [Finset.insert_eq_of_mem hkU, Nat.dist_self]
      omega
    · have h1 := hCU_diff U l r
      have h2 := hCU_diff (insert k U) l r
      rw [Finset.sum_insert hkU] at h2
      have hdiff_eq : ((C (insert k U) ∩ Finset.Ico l r).card : ℤ) - ((C U ∩ Finset.Ico l r).card : ℤ) =
          v l r k := by linarith
      have hv_bnd : |v l r k| ≤ 1 := (hprop l r k hk).1
      have hd_cast := nat_dist_cast_eq_abs_sub (C U ∩ Finset.Ico l r).card (C (insert k U) ∩ Finset.Ico l r).card
      rw [hdiff_eq] at hd_cast
      dsimp only [C] at hd_cast
      omega

private lemma clamp_inter (P X : Finset ℕ) (hXP : X ⊆ P) (l r : ℕ) :
    X ∩ Finset.Ico l r = X ∩ Finset.Ico (min l (P.sup id + 1)) (min r (P.sup id + 1)) := by
  ext i
  simp only [Finset.mem_inter, Finset.mem_Ico]
  constructor
  · rintro ⟨hiX, hli, hir⟩
    have hle : i ≤ P.sup id := Finset.le_sup (f := id) (hXP hiX)
    exact ⟨hiX, by omega, by omega⟩
  · rintro ⟨hiX, hli, hir⟩
    have hle : i ≤ P.sup id := Finset.le_sup (f := id) (hXP hiX)
    exact ⟨hiX, by omega, by omega⟩

private lemma dist_path_le (g : ℕ → ℕ) :
    ∀ m : ℕ, (∀ t < m, Nat.dist (g t) (g (t + 1)) ≤ 1) → Nat.dist (g 0) (g m) ≤ m := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [Nat.dist_self]
  | succ m ih =>
    intro hstep
    have h1 := ih (fun t ht => hstep t (by omega))
    have h2 := hstep m (by omega)
    have htri := Nat.dist.triangle_inequality (g 0) (g m) (g (m + 1))
    omega

end Hpz76sDistanceAux

theorem Conjectures.Goldbach.Hpz76sDistance : (by
  classical
  exact
    ∀ (P : Finset ℕ) (w : ℕ → ℚ) (lo hi : ℕ → ℕ → ℕ) (A B : Finset ℕ),
      let N := fun (X : Finset ℕ) (l r : ℕ) => (X ∩ Finset.Ico l r).card
      let ok := fun X : Finset ℕ => X ⊆ P ∧ ∀ l r, lo l r ≤ N X l r ∧ N X l r ≤ hi l r
      let best := fun X : Finset ℕ => ok X ∧ ∀ Y, ok Y → (∑ i ∈ X, w i) ≤ ∑ i ∈ Y, w i
      best A → best B →
      ∃ l r : ℕ, let d := Nat.dist (N A l r) (N B l r);
        (∀ i j, Nat.dist (N A i j) (N B i j) ≤ d) ∧
        IsLeast {m : ℕ | ∃ X : ℕ → Finset ℕ,
          X 0 = A ∧ X m = B ∧ (∀ t ≤ m, best (X t)) ∧
          ∀ t < m, ∀ i j, Nat.dist (N (X t) i j) (N (X (t+1)) i j) ≤ 1} d) := by
  classical
  intro P w lo hi A B
  dsimp only
  intro hbestA hbestB
  let M : ℕ := P.sup id + 1
  let Q : Finset (ℕ × ℕ) := (Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))
  have hQne : Q.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), Finset.mem_range.mpr (Nat.succ_pos _)⟩⟩
  let val : ℕ × ℕ → ℕ := fun p => Nat.dist (A ∩ Finset.Ico p.1 p.2).card (B ∩ Finset.Ico p.1 p.2).card
  rcases Finset.exists_max_image Q val hQne with ⟨⟨l0, r0⟩, _, hmax⟩
  refine ⟨l0, r0, ?_⟩
  set d : ℕ := Nat.dist (A ∩ Finset.Ico l0 r0).card (B ∩ Finset.Ico l0 r0).card
  have hle_all : ∀ i j : ℕ, Nat.dist (A ∩ Finset.Ico i j).card (B ∩ Finset.Ico i j).card ≤ d := by
    intro i j
    have hAeq := Hpz76sDistanceAux.clamp_inter P A hbestA.1.1 i j
    have hBeq := Hpz76sDistanceAux.clamp_inter P B hbestB.1.1 i j
    rw [hAeq, hBeq]
    have hmem : (min i M, min j M) ∈ Q :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    exact hmax (min i M, min j M) hmem
  refine ⟨hle_all, ?_, ?_⟩
  · rcases Hpz76sDistanceAux.cube_main P w lo hi A B hbestA hbestB d hle_all with ⟨f, hfd, hC⟩
    let C : Finset ℕ → Finset ℕ := fun U => P.filter fun i => if f i ∈ U then i ∈ B else i ∈ A
    refine ⟨fun t => C (Finset.range t), ?_, ?_, ?_, ?_⟩
    · ext i
      simp only [C, Finset.range_zero, Finset.notMem_empty, ↓reduceIte, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hbestA.1.1 h, h⟩⟩
    · ext i
      simp only [C, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hiP, hcond⟩
        by_cases hlt : f i < d
        · simp only [hlt, ↓reduceIte] at hcond; exact hcond
        · simp only [hlt, ↓reduceIte] at hcond
          rcases hfd i hiP with hiff | hlt'
          · exact hiff.mp hcond
          · exact absurd hlt' hlt
      · intro hiB
        have hiP : i ∈ P := hbestB.1.1 hiB
        refine ⟨hiP, ?_⟩
        by_cases hlt : f i < d
        · simp only [hlt, ↓reduceIte]; exact hiB
        · simp only [hlt, ↓reduceIte]
          rcases hfd i hiP with hiff | hlt'
          · exact hiff.mpr hiB
          · exact absurd hlt' hlt
    · intro t ht
      exact (hC (Finset.range t) (Finset.range_mono ht)).1
    · intro t ht i j
      dsimp only
      have hr : Finset.range (t + 1) = insert t (Finset.range t) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hr]
      exact (hC (Finset.range t) (Finset.range_mono (le_of_lt ht))).2 t ht i j
  · intro m hm
    rcases hm with ⟨X, hX0, hXm, _, hstep⟩
    have hpath := Hpz76sDistanceAux.dist_path_le (fun t => (X t ∩ Finset.Ico l0 r0).card) m
      (fun t ht => hstep t ht l0 r0)
    rw [hX0, hXm] at hpath
    exact hpath
