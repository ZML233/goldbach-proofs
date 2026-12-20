import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma my_sum_comm_int {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℤ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => (Finset.sum_insert (f := fun x => f x b) ha).symm

private lemma sum_affine_zmod (p : ℕ) [Fact (Nat.Prime p)] (f : ZMod p → ℤ)
    (c i : ZMod p) (hc : c ≠ 0) :
    (∑ j : ZMod p, f (c * (j + i))) = ∑ x : ZMod p, f x := by
  refine Finset.sum_bij (fun j _ => c * (j + i)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro j1 _ j2 _ heq
    exact add_right_cancel (mul_left_cancel₀ hc heq)
  · intro x _
    refine ⟨c⁻¹ * x - i, Finset.mem_univ _, ?_⟩
    rw [sub_add_cancel, mul_inv_cancel_left₀ hc]

private lemma sum_Y_sq_zmod (p : ℕ) [Fact (Nat.Prime p)] (A : Finset (ZMod p)) (f : ZMod p → ℤ)
    (hf0 : (∑ x : ZMod p, f x) = 0) :
    (∑ c ∈ (Finset.univ.erase (0 : ZMod p)), ∑ j : ZMod p, (∑ i ∈ A, f (c * (j + i))) ^ 2) =
      (A.card : ℤ) * ((p : ℤ) - (A.card : ℤ)) * ∑ x : ZMod p, (f x) ^ 2 := by
  classical
  set U := Finset.univ.erase (0 : ZMod p)
  have hUcard : (U.card : ℤ) = (p : ℤ) - 1 := by
    have hcard : U.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hp : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
    rw [hcard, Nat.cast_sub hp, Nat.cast_one]
  have hpair : ∀ i ∈ A, ∀ k ∈ A,
      (∑ c ∈ U, ∑ j : ZMod p, f (c * (j + i)) * f (c * (j + k))) =
        if i = k then ((p : ℤ) - 1) * ∑ x : ZMod p, (f x) ^ 2
        else -∑ x : ZMod p, (f x) ^ 2 := by
    intro i _ k _
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte]
      calc
        (∑ c ∈ U, ∑ j : ZMod p, f (c * (j + i)) * f (c * (j + i)))
          = ∑ c ∈ U, ∑ j : ZMod p, (f (c * (j + i))) ^ 2 := by
              apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ c ∈ U, ∑ x : ZMod p, (f x) ^ 2 := by
              apply Finset.sum_congr rfl
              intro c hc
              exact sum_affine_zmod p (fun x => (f x) ^ 2) c i (Finset.mem_erase.mp hc).1
        _ = (U.card : ℤ) * ∑ x : ZMod p, (f x) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((p : ℤ) - 1) * ∑ x : ZMod p, (f x) ^ 2 := by rw [hUcard]
    · simp only [hik, ↓reduceIte]
      set Scod := ((Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))).filter
        (fun xy => xy.1 ≠ xy.2)
      have hki : k - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hik)
      have hbij : (∑ c ∈ U, ∑ j : ZMod p, f (c * (j + i)) * f (c * (j + k))) =
          ∑ xy ∈ Scod, f xy.1 * f xy.2 := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun cj _ => (cj.1 * (cj.2 + i), cj.1 * (cj.2 + k))) ?_ ?_ ?_
          (fun _ _ => rfl)
        · rintro ⟨c, j⟩ hcj
          have hc : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hcj).1).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
          intro heq
          exact hik (add_left_cancel (mul_left_cancel₀ hc heq))
        · rintro ⟨c1, j1⟩ h1 ⟨c2, j2⟩ h2 heq
          have hc1 : c1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp h1).1).1
          have hfst : c1 * (j1 + i) = c2 * (j2 + i) := congrArg Prod.fst heq
          have hsnd : c1 * (j1 + k) = c2 * (j2 + k) := congrArg Prod.snd heq
          have hsub : c1 * (k - i) = c2 * (k - i) := by
            calc
              c1 * (k - i) = c1 * (j1 + k) - c1 * (j1 + i) := by ring
              _ = c2 * (j2 + k) - c2 * (j2 + i) := by rw [hsnd, hfst]
              _ = c2 * (k - i) := by ring
          have hc_eq : c1 = c2 := mul_right_cancel₀ hki hsub
          subst hc_eq
          have hj_eq : j1 = j2 := add_right_cancel (mul_left_cancel₀ hc1 hfst)
          exact Prod.ext rfl hj_eq
        · rintro ⟨x, y⟩ hxy
          have hne : x ≠ y := (Finset.mem_filter.mp hxy).2
          have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          let c : ZMod p := (y - x) * (k - i)⁻¹
          have hc : c ≠ 0 := mul_ne_zero hyx (inv_ne_zero hki)
          let j : ZMod p := c⁻¹ * x - i
          refine ⟨(c, j), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩,
            Finset.mem_univ _⟩, Prod.ext ?_ ?_⟩
          · dsimp only [j]
            rw [sub_add_cancel, mul_inv_cancel_left₀ hc]
          · have hci : c * (j + i) = x := by
              dsimp only [j]; rw [sub_add_cancel, mul_inv_cancel_left₀ hc]
            have hck : c * (k - i) = y - x := by
              dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hki, mul_one]
            calc
              c * (j + k) = c * (j + i) + c * (k - i) := by ring
              _ = x + (y - x) := by rw [hci, hck]
              _ = y := by ring
      have hall : (∑ xy ∈ (Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)),
          f xy.1 * f xy.2) = 0 := by
        rw [Finset.sum_product, ← Finset.sum_mul_sum, hf0, mul_zero]
      set Sdiag := ((Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))).filter
        (fun xy => xy.1 = xy.2)
      have hdisj : Disjoint Scod Sdiag := by
        rw [Finset.disjoint_left]
        intro xy h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : Scod ∪ Sdiag = (Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)) := by
        ext xy
        simp only [Scod, Sdiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and]
        tauto
      have hdiag_sum : (∑ xy ∈ Sdiag, f xy.1 * f xy.2) = ∑ x : ZMod p, (f x) ^ 2 := by
        symm
        refine Finset.sum_bij (fun x _ => (x, x)) ?_ ?_ ?_ (fun x _ => by ring)
        · intro x _
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
        · intro x1 _ x2 _ heq; exact congrArg Prod.fst heq
        · rintro ⟨x, y⟩ hxy
          have heq : x = y := (Finset.mem_filter.mp hxy).2
          subst heq
          exact ⟨x, Finset.mem_univ _, rfl⟩
      rw [hbij]
      rw [← hunion, Finset.sum_union hdisj, hdiag_sum] at hall
      linarith
  have hexpand :
      (∑ c ∈ U, ∑ j : ZMod p, (∑ i ∈ A, f (c * (j + i))) ^ 2) =
        ∑ i ∈ A, ∑ k ∈ A, ∑ c ∈ U, ∑ j : ZMod p, f (c * (j + i)) * f (c * (j + k)) := by
    have hsq : ∀ c j, (∑ i ∈ A, f (c * (j + i))) ^ 2 =
        ∑ i ∈ A, ∑ k ∈ A, f (c * (j + i)) * f (c * (j + k)) := by
      intro c j
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    calc
      (∑ c ∈ U, ∑ j : ZMod p, (∑ i ∈ A, f (c * (j + i))) ^ 2)
        = ∑ c ∈ U, ∑ j : ZMod p, ∑ i ∈ A, ∑ k ∈ A, f (c * (j + i)) * f (c * (j + k)) :=
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => hsq c j
      _ = ∑ c ∈ U, ∑ i ∈ A, ∑ j : ZMod p, ∑ k ∈ A, f (c * (j + i)) * f (c * (j + k)) :=
            Finset.sum_congr rfl fun c _ => my_sum_comm_int _ _ _
      _ = ∑ i ∈ A, ∑ c ∈ U, ∑ j : ZMod p, ∑ k ∈ A, f (c * (j + i)) * f (c * (j + k)) :=
            my_sum_comm_int _ _ _
      _ = ∑ i ∈ A, ∑ c ∈ U, ∑ k ∈ A, ∑ j : ZMod p, f (c * (j + i)) * f (c * (j + k)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => my_sum_comm_int _ _ _
      _ = ∑ i ∈ A, ∑ k ∈ A, ∑ c ∈ U, ∑ j : ZMod p, f (c * (j + i)) * f (c * (j + k)) :=
            Finset.sum_congr rfl fun i _ => my_sum_comm_int _ _ _
  rw [hexpand]
  have hsubst :
      (∑ i ∈ A, ∑ k ∈ A, ∑ c ∈ U, ∑ j : ZMod p, f (c * (j + i)) * f (c * (j + k))) =
        ∑ i ∈ A, ∑ k ∈ A,
          if i = k then ((p : ℤ) - 1) * ∑ x : ZMod p, (f x) ^ 2
          else -∑ x : ZMod p, (f x) ^ 2 :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => hpair i hi k hk
  rw [hsubst]
  have hinner : ∀ i ∈ A,
      (∑ k ∈ A, if i = k then ((p : ℤ) - 1) * ∑ x : ZMod p, (f x) ^ 2
        else -∑ x : ZMod p, (f x) ^ 2) =
        ((p : ℤ) - (A.card : ℤ)) * ∑ x : ZMod p, (f x) ^ 2 := by
    intro i hi
    rw [← Finset.add_sum_erase A _ hi]
    simp only [↓reduceIte]
    have hrest :
        (∑ k ∈ A.erase i, if i = k then ((p : ℤ) - 1) * ∑ x : ZMod p, (f x) ^ 2
          else -∑ x : ZMod p, (f x) ^ 2) =
          ((A.erase i).card : ℤ) * (-∑ x : ZMod p, (f x) ^ 2) := by
      calc
        (∑ k ∈ A.erase i, if i = k then ((p : ℤ) - 1) * ∑ x : ZMod p, (f x) ^ 2
            else -∑ x : ZMod p, (f x) ^ 2)
          = ∑ _k ∈ A.erase i, (-∑ x : ZMod p, (f x) ^ 2) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hne : i ≠ k := Ne.symm (Finset.mem_erase.mp hk).1
              simp [hne]
        _ = ((A.erase i).card : ℤ) * (-∑ x : ZMod p, (f x) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [hrest]
    have her : ((A.erase i).card : ℤ) = (A.card : ℤ) - 1 := by
      have h1 : (A.erase i).card = A.card - 1 := Finset.card_erase_of_mem hi
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [h1, Nat.cast_sub hpos, Nat.cast_one]
    rw [her]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma C_formula (k s : ℤ) (hk : 0 < k) :
    (s ^ 2 + s % k * (k - s % k)) / k = k * (s / k) ^ 2 + 2 * (s / k) * (s % k) + s % k := by
  set q := s / k
  set rem := s % k
  have hdiv : k * q + rem = s := by linarith [Int.emod_add_mul_ediv s k]
  have hnum : s ^ 2 + rem * (k - rem) = k * (k * q ^ 2 + 2 * q * rem + rem) := by
    rw [← hdiv]
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ (ne_of_gt hk)]

private lemma sum_sq_ge_C {α : Type*} (S : Finset α) (y : α → ℤ) (hSne : S.Nonempty) :
    let k := (S.card : ℤ)
    let s := ∑ a ∈ S, y a
    (s ^ 2 + s % k * (k - s % k)) / k ≤ ∑ a ∈ S, (y a) ^ 2 := by
  intro k s
  have hk : 0 < k := by
    dsimp only [k]
    exact_mod_cast Finset.card_pos.mpr hSne
  rw [C_formula k s hk]
  set q := s / k
  set rem := s % k
  have hdiv : k * q + rem = s := by linarith [Int.emod_add_mul_ediv s k]
  have hpt : ∀ a ∈ S, (0 : ℤ) ≤ (y a - q) * (y a - q - 1) := by
    intro a _
    rcases le_or_gt (y a) q with hle | hgt
    · nlinarith
    · have hge : q + 1 ≤ y a := by omega
      nlinarith
  have hsum : (0 : ℤ) ≤ ∑ a ∈ S, (y a - q) * (y a - q - 1) := Finset.sum_nonneg hpt
  have hexp : (∑ a ∈ S, (y a - q) * (y a - q - 1)) =
      (∑ a ∈ S, (y a) ^ 2) - (2 * q + 1) * s + k * q * (q + 1) := by
    have h1 : (∑ a ∈ S, (y a - q) * (y a - q - 1)) =
        ∑ a ∈ S, ((y a) ^ 2 + (-(2 * q + 1)) * y a + q * (q + 1)) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    change (∑ a ∈ S, (y a) ^ 2) + -(2 * q + 1) * s + k * (q * (q + 1)) = _
    ring
  rw [hexp, ← hdiv] at hsum
  nlinarith

private lemma C_mono (k s1 s2 : ℤ) (hk : 0 < k) (hs1 : 0 ≤ s1) (hle : s1 ≤ s2) :
    (s1 ^ 2 + s1 % k * (k - s1 % k)) / k ≤ (s2 ^ 2 + s2 % k * (k - s2 % k)) / k := by
  rw [C_formula k s1 hk, C_formula k s2 hk]
  set q1 := s1 / k
  set r1 := s1 % k
  set q2 := s2 / k
  set r2 := s2 % k
  have h1 : k * q1 + r1 = s1 := by linarith [Int.emod_add_mul_ediv s1 k]
  have h2 : k * q2 + r2 = s2 := by linarith [Int.emod_add_mul_ediv s2 k]
  have hr1_0 : 0 ≤ r1 := Int.emod_nonneg s1 (ne_of_gt hk)
  have hr1_lt : r1 < k := Int.emod_lt_of_pos s1 hk
  have hr2_0 : 0 ≤ r2 := Int.emod_nonneg s2 (ne_of_gt hk)
  have hr2_lt : r2 < k := Int.emod_lt_of_pos s2 hk
  have hq1_0 : 0 ≤ q1 := Int.ediv_nonneg hs1 (le_of_lt hk)
  have hq12 : q1 ≤ q2 := Int.ediv_le_ediv hk hle
  rcases eq_or_lt_of_le hq12 with hqeq | hqlt
  · have hr12 : r1 ≤ r2 := by nlinarith
    rw [hqeq]
    nlinarith
  · have hqsucc : q1 + 1 ≤ q2 := by omega
    nlinarith

private lemma sum_sq_ge_C_of_le {α : Type*} (S : Finset α) (y : α → ℤ) (t : ℤ)
    (hSne : S.Nonempty) (ht0 : 0 ≤ t) (htle : t ≤ ∑ a ∈ S, y a) :
    let k := (S.card : ℤ)
    (t ^ 2 + t % k * (k - t % k)) / k ≤ ∑ a ∈ S, (y a) ^ 2 := by
  intro k
  have hk : 0 < k := by
    dsimp only [k]
    exact_mod_cast Finset.card_pos.mpr hSne
  exact le_trans (C_mono k t (∑ a ∈ S, y a) hk ht0 htle) (sum_sq_ge_C S y hSne)

theorem Conjectures.Goldbach.Hpz72sPayback : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (A B G : Finset (ZMod p)) (f : ZMod p → ℤ) (L : ℤ),
      A.Nonempty → B.Nonempty → A.card < p → B.card < p →
      (∑ x, f x) = 0 → f 0 = 0 → 0 < L → 0 ∉ G →
      (∀ c ∈ G, L ≤ ∑ j ∈ B, ∑ i ∈ A, f (c*(i+j))) →
      let C := fun (k : ℤ) (s : ℤ) => (s^2 + s % k * (k - s % k))/k
      let m := (G.card : ℤ)
      let r := (p:ℤ)-1-m
      let b := (B.card : ℤ)
      let d := (p:ℤ)-b
      0 < r ∧ m*(C b L + C d L) + C (r*b) (m*L) + C (r*d) (m*L) ≤
        (A.card : ℤ)*((p:ℤ)-A.card)*(∑ x, (f x)^2)) := by
  classical
  intro p _ A B G f L hAne hBne hAlt hBlt hfsum hf0 hL0 h0G hG C m r b d
  set U := Finset.univ.erase (0 : ZMod p)
  set G' := U \ G
  let Y : ZMod p → ZMod p → ℤ := fun c j => ∑ i ∈ A, f (c * (j + i))
  let T : ZMod p → ℤ := fun c => ∑ j ∈ B, Y c j
  have hGsubU : G ⊆ U := fun c hc =>
    Finset.mem_erase.mpr ⟨fun h0 => h0G (h0 ▸ hc), Finset.mem_univ c⟩
  have hUcard : U.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hG'card : (G'.card : ℤ) = r := by
    have hnat : G'.card = U.card - G.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hGsubU]
    have hle : G.card ≤ U.card := Finset.card_le_card hGsubU
    rw [hnat, hUcard]
    have hle' : G.card ≤ p - 1 := by omega
    dsimp only [r, m]
    rw [Nat.cast_sub hle', Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
  have hBc_card : ((Bᶜ).card : ℤ) = d := by
    have hnat : B.card + (Bᶜ).card = p := by
      rw [Finset.card_add_card_compl, Fintype.card_eq_nat_card, Nat.card_zmod]
    have hcast : (B.card : ℤ) + ((Bᶜ).card : ℤ) = (p : ℤ) := by exact_mod_cast hnat
    dsimp only [d, b]
    linarith
  have hBc_ne : (Bᶜ).Nonempty := by
    rw [← Finset.card_pos]
    have : 0 < ((Bᶜ).card : ℤ) := by rw [hBc_card]; dsimp only [d, b]; omega
    exact_mod_cast this
  have hT_ge_L : ∀ c ∈ G, L ≤ T c := by
    intro c hc
    have h1 := hG c hc
    have heq : (∑ j ∈ B, ∑ i ∈ A, f (c * (i + j))) = T c := by
      dsimp only [T, Y]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      rw [add_comm]
    rwa [heq] at h1
  have hsumY_zero : ∀ c ∈ U, (∑ j : ZMod p, Y c j) = 0 := by
    intro c hc
    dsimp only [Y]
    rw [my_sum_comm_int]
    apply Finset.sum_eq_zero
    intro i _
    rw [sum_affine_zmod p f c i (Finset.mem_erase.mp hc).1, hfsum]
  have hsumT_U : (∑ c ∈ U, T c) = 0 := by
    dsimp only [T, Y]
    rw [my_sum_comm_int]
    apply Finset.sum_eq_zero
    intro j _
    rw [my_sum_comm_int]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hji : j + i = 0
    · apply Finset.sum_eq_zero
      intro c _
      rw [hji, mul_zero, hf0]
    · have hbij : (∑ c ∈ U, f (c * (j + i))) = ∑ x ∈ U, f x := by
        refine Finset.sum_bij (fun c _ => c * (j + i)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro c hc
          exact Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.mem_erase.mp hc).1 hji, Finset.mem_univ _⟩
        · intro c1 _ c2 _ heq
          exact mul_right_cancel₀ hji heq
        · intro x hx
          refine ⟨x * (j + i)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.mem_erase.mp hx).1
            (inv_ne_zero hji), Finset.mem_univ _⟩, ?_⟩
          rw [mul_assoc, inv_mul_cancel₀ hji, mul_one]
      rw [hbij]
      have htot := hfsum
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : ZMod p)), hf0, zero_add] at htot
      exact htot
  have hU_split : ∀ F : ZMod p → ℤ, (∑ c ∈ U, F c) = (∑ c ∈ G, F c) + ∑ c ∈ G', F c := by
    intro F
    have hdisj : Disjoint G G' := Finset.disjoint_sdiff
    have hunion : G ∪ G' = U := Finset.union_sdiff_of_subset hGsubU
    rw [← hunion, Finset.sum_union hdisj]
  have hsumT_G_ge : m * L ≤ ∑ c ∈ G, T c := by
    calc
      m * L = ∑ _c ∈ G, L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ G, T c := Finset.sum_le_sum hT_ge_L
  have hsumT_G' : (∑ c ∈ G', (-T c)) = ∑ c ∈ G, T c := by
    have h1 := hU_split T
    rw [hsumT_U] at h1
    rw [Finset.sum_neg_distrib]
    linarith
  have hG'_ne : G'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    by_cases hGne : G.Nonempty
    · have hm_pos : (0 : ℤ) < m := by dsimp only [m]; exact_mod_cast Finset.card_pos.mpr hGne
      have hpos : 0 < ∑ c ∈ G, T c := by nlinarith
      rw [hemp, Finset.sum_empty] at hsumT_G'
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hGne
      have hr0 : r = 0 := by rw [← hG'card, hemp, Finset.card_empty, Nat.cast_zero]
      have hm0 : m = 0 := by dsimp only [m]; rw [hGne, Finset.card_empty, Nat.cast_zero]
      dsimp only [r] at hr0
      omega
  have hr_pos : 0 < r := by
    rw [← hG'card]
    exact_mod_cast Finset.card_pos.mpr hG'_ne
  have hB1 : m * C b L ≤ ∑ c ∈ G, ∑ j ∈ B, (Y c j) ^ 2 := by
    calc
      m * C b L = ∑ _c ∈ G, C b L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ G, ∑ j ∈ B, (Y c j) ^ 2 := by
            apply Finset.sum_le_sum
            intro c hc
            exact sum_sq_ge_C_of_le B (fun j => Y c j) L hBne (le_of_lt hL0) (hT_ge_L c hc)
  have hB2 : m * C d L ≤ ∑ c ∈ G, ∑ j ∈ Bᶜ, (Y c j) ^ 2 := by
    calc
      m * C d L = ∑ _c ∈ G, C d L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ G, ∑ j ∈ Bᶜ, (Y c j) ^ 2 := by
            apply Finset.sum_le_sum
            intro c hc
            have hcomp : (∑ j ∈ Bᶜ, -Y c j) = T c := by
              have htot := hsumY_zero c (hGsubU hc)
              rw [← Finset.sum_add_sum_compl B (fun j => Y c j)] at htot
              rw [Finset.sum_neg_distrib]
              change T c + ∑ j ∈ Bᶜ, Y c j = 0 at htot
              linarith
            have hle := sum_sq_ge_C_of_le Bᶜ (fun j => -Y c j) L hBc_ne (le_of_lt hL0)
              (by rw [hcomp]; exact hT_ge_L c hc)
            rw [hBc_card] at hle
            have hsq : (∑ j ∈ Bᶜ, (-Y c j) ^ 2) = ∑ j ∈ Bᶜ, (Y c j) ^ 2 :=
              Finset.sum_congr rfl fun j _ => by ring
            rwa [hsq] at hle
  have hmL_nonneg : 0 ≤ m * L := mul_nonneg (Nat.cast_nonneg G.card) (le_of_lt hL0)
  have hB3 : C (r * b) (m * L) ≤ ∑ c ∈ G', ∑ j ∈ B, (Y c j) ^ 2 := by
    have hcard : ((G' ×ˢ B).card : ℤ) = r * b := by
      rw [Finset.card_product, Nat.cast_mul, hG'card]
    have hsum_neg : (∑ cj ∈ G' ×ˢ B, -Y cj.1 cj.2) = ∑ c ∈ G, T c := by
      rw [Finset.sum_product]
      have h1 : (∑ c ∈ G', ∑ j ∈ B, -Y c j) = ∑ c ∈ G', -T c :=
        Finset.sum_congr rfl fun c _ => by rw [Finset.sum_neg_distrib]
      rw [h1, hsumT_G']
    have hle := sum_sq_ge_C_of_le (G' ×ˢ B) (fun cj => -Y cj.1 cj.2) (m * L)
      (hG'_ne.product hBne) hmL_nonneg (by rw [hsum_neg]; exact hsumT_G_ge)
    rw [hcard] at hle
    have hsq : (∑ cj ∈ G' ×ˢ B, (-Y cj.1 cj.2) ^ 2) = ∑ c ∈ G', ∑ j ∈ B, (Y c j) ^ 2 := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro j _
      ring
    rwa [hsq] at hle
  have hB4 : C (r * d) (m * L) ≤ ∑ c ∈ G', ∑ j ∈ Bᶜ, (Y c j) ^ 2 := by
    have hcard : ((G' ×ˢ Bᶜ).card : ℤ) = r * d := by
      rw [Finset.card_product, Nat.cast_mul, hG'card, hBc_card]
    have hsum_pos : (∑ cj ∈ G' ×ˢ Bᶜ, Y cj.1 cj.2) = ∑ c ∈ G, T c := by
      rw [Finset.sum_product]
      have h1 : (∑ c ∈ G', ∑ j ∈ Bᶜ, Y c j) = ∑ c ∈ G', -T c := by
        apply Finset.sum_congr rfl
        intro c hc
        have htot := hsumY_zero c (Finset.sdiff_subset hc)
        rw [← Finset.sum_add_sum_compl B (fun j => Y c j)] at htot
        change T c + ∑ j ∈ Bᶜ, Y c j = 0 at htot
        linarith
      rw [h1, hsumT_G']
    have hle := sum_sq_ge_C_of_le (G' ×ˢ Bᶜ) (fun cj => Y cj.1 cj.2) (m * L)
      (hG'_ne.product hBc_ne) hmL_nonneg (by rw [hsum_pos]; exact hsumT_G_ge)
    rw [hcard] at hle
    rwa [Finset.sum_product] at hle
  have htotal :
      (∑ c ∈ U, ∑ j : ZMod p, (Y c j) ^ 2) =
        (∑ c ∈ G, ∑ j ∈ B, (Y c j) ^ 2) + (∑ c ∈ G, ∑ j ∈ Bᶜ, (Y c j) ^ 2) +
        (∑ c ∈ G', ∑ j ∈ B, (Y c j) ^ 2) + (∑ c ∈ G', ∑ j ∈ Bᶜ, (Y c j) ^ 2) := by
    rw [hU_split (fun c => ∑ j : ZMod p, (Y c j) ^ 2)]
    have hsp : ∀ S : Finset (ZMod p),
        (∑ c ∈ S, ∑ j : ZMod p, (Y c j) ^ 2) =
          (∑ c ∈ S, ∑ j ∈ B, (Y c j) ^ 2) + (∑ c ∈ S, ∑ j ∈ Bᶜ, (Y c j) ^ 2) := by
      intro S
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => (Finset.sum_add_sum_compl B (fun j => (Y c j) ^ 2)).symm
    rw [hsp G, hsp G']
    ring
  have hid := sum_Y_sq_zmod p A f hfsum
  refine ⟨hr_pos, ?_⟩
  linarith
