import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hpp18aZeroExtrapolateAux

private def ell (T : Finset ℕ) (i : ℕ) (x : ℚ) : ℚ :=
  ∏ j ∈ T.erase i, (x - (j : ℚ)) / ((i : ℚ) - (j : ℚ))

private def Lfun (T : Finset ℕ) : ℚ :=
  ∑ i ∈ T, ∏ j ∈ T.erase i, (j : ℚ) / |(j : ℚ) - (i : ℚ)|

private def rank (T : Finset ℕ) (i : ℕ) : ℕ :=
  (T.filter (fun j => j < i)).card

private noncomputable def choosePoly (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((Nat.factorial k : ℚ)⁻¹) *
    ∏ m ∈ Finset.range k, (Polynomial.X - Polynomial.C (m : ℚ))

private lemma descFactorial_prod_rat (x k : ℕ) :
    ∏ m ∈ Finset.range k, ((x : ℚ) - (m : ℚ)) = (Nat.descFactorial x k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    by_cases hkx : k ≤ x
    · rw [Nat.cast_sub hkx]
    · have h0 : Nat.descFactorial x k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

private lemma eval_choosePoly (k x : ℕ) :
    (choosePoly k).eval (x : ℚ) = (Nat.choose x k : ℚ) := by
  unfold choosePoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : ∏ m ∈ Finset.range k, Polynomial.eval (x : ℚ) (Polynomial.X - Polynomial.C (m : ℚ)) =
      (Nat.descFactorial x k : ℚ) := by
    rw [← descFactorial_prod_rat x k]
    refine Finset.prod_congr rfl fun m _ => by simp
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hfac : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hfac]

private lemma choosePoly_natDegree (k : ℕ) : (choosePoly k).natDegree = k := by
  unfold choosePoly
  have hfac : ((Nat.factorial k : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k)
  have hmonic : (∏ m ∈ Finset.range k, (Polynomial.X - Polynomial.C (m : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _
  have hdeg_prod : (∏ m ∈ Finset.range k, (Polynomial.X - Polynomial.C (m : ℚ))).natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _]
    have h1 : ∑ m ∈ Finset.range k, (Polynomial.X - Polynomial.C (m : ℚ)).natDegree =
        ∑ _m ∈ Finset.range k, 1 :=
      Finset.sum_congr rfl fun m _ => Polynomial.natDegree_X_sub_C (m : ℚ)
    rw [h1]
    simp
  rw [Polynomial.natDegree_C_mul hfac, hdeg_prod]

private lemma choosePoly_leadingCoeff (k : ℕ) :
    (choosePoly k).leadingCoeff = (Nat.factorial k : ℚ)⁻¹ := by
  unfold choosePoly
  have hmonic : (∏ m ∈ Finset.range k, (Polynomial.X - Polynomial.C (m : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]

private lemma poly_expand_choosePoly :
    ∀ (d : ℕ) (Q : Polynomial ℚ), Q.natDegree ≤ d →
      ∃ c : ℕ → ℚ, Q = ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * choosePoly k := by
  intro d
  induction d with
  | zero =>
    intro Q hdeg
    refine ⟨fun _ => Q.coeff 0, ?_⟩
    have hQ : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    conv_lhs => rw [hQ]
    simp [choosePoly]
  | succ d ih =>
    intro Q hdeg
    let a : ℚ := Q.coeff (d + 1) * (Nat.factorial (d + 1) : ℚ)
    let Q' : Polynomial ℚ := Q - Polynomial.C a * choosePoly (d + 1)
    have hQ'_deg : Q'.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      dsimp only [Q']
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hmd : m = d + 1
      · subst hmd
        have hlc : (choosePoly (d + 1)).coeff (d + 1) = (Nat.factorial (d + 1) : ℚ)⁻¹ := by
          have h := choosePoly_leadingCoeff (d + 1)
          rwa [Polynomial.leadingCoeff, choosePoly_natDegree] at h
        rw [hlc]
        have hfac : (Nat.factorial (d + 1) : ℚ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (d + 1)
        dsimp only [a]
        rw [mul_assoc, mul_inv_cancel₀ hfac, mul_one, sub_self]
      · have hgt : d + 1 < m := by omega
        have h1 : Q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have h2 : (choosePoly (d + 1)).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [choosePoly_natDegree]; omega)
        rw [h1, h2, mul_zero, sub_self]
    rcases ih Q' hQ'_deg with ⟨c', hc'⟩
    refine ⟨fun k => if k = d + 1 then a else c' k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hlow : ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (if k = d + 1 then a else c' k) * choosePoly k = Q' := by
      rw [hc']
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ d + 1 := Nat.ne_of_lt (Finset.mem_range.mp hk)
      simp [hne]
    rw [hlow]
    dsimp only [Q']
    ring

private lemma P_eval_eq_poly (d : ℕ) (b : ℕ → ℚ) :
    let Qb : Polynomial ℚ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (b k) * choosePoly k
    Qb.degree < (d + 1 : ℕ) ∧
      ∀ x : ℕ, Qb.eval (x : ℚ) = ∑ k ∈ Finset.range (d + 1), b k * (Nat.choose x k : ℚ) := by
  intro Qb
  constructor
  · have hnat : Qb.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      dsimp only [Qb]
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkl : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [choosePoly_natDegree]; omega), mul_zero]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnat))
  · intro x
    have h := congrArg (Polynomial.evalRingHom (x : ℚ)) (rfl : Qb = Qb)
    dsimp only [Qb]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, eval_choosePoly]

private lemma eval_lagrange_basis (T : Finset ℕ) (i : ℕ) (x : ℚ) :
    (Lagrange.basis T (fun j : ℕ => (j : ℚ)) i).eval x = ell T i x := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  unfold ell
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]

private lemma lagrange_eval_eq (T : Finset ℕ) (Q : Polynomial ℚ) (hdeg : Q.degree < T.card) (x : ℚ) :
    Q.eval x = ∑ i ∈ T, Q.eval (i : ℚ) * ell T i x := by
  have hinj : Set.InjOn (fun j : ℕ => (j : ℚ)) T := Nat.cast_injective.injOn
  have hpoly := Lagrange.eq_interpolate (v := fun j : ℕ => (j : ℚ)) (s := T) (f := Q) hinj hdeg
  have heval := congrArg (Polynomial.evalRingHom x) hpoly
  simp only [Polynomial.coe_evalRingHom, Lagrange.interpolate_apply, map_sum, map_mul,
    Polynomial.eval_C, eval_lagrange_basis] at heval
  exact heval

private lemma ell_zero_abs_and_sign {T : Finset ℕ} (hpos : ∀ j ∈ T, 0 < j) {i : ℕ} (_hi : i ∈ T) :
    |ell T i 0| = (∏ j ∈ T.erase i, (j : ℚ) / |(j : ℚ) - (i : ℚ)|) ∧
    ell T i 0 = (-1 : ℚ) ^ rank T i * |ell T i 0| ∧
    0 < |ell T i 0| := by
  have habs : |ell T i 0| = ∏ j ∈ T.erase i, (j : ℚ) / |(j : ℚ) - (i : ℚ)| := by
    unfold ell
    rw [Finset.abs_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjT : j ∈ T := Finset.mem_of_mem_erase hj
    have hjpos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast hpos j hjT
    rw [abs_div, zero_sub, abs_neg, abs_of_pos hjpos, abs_sub_comm]
  have hsign : ell T i 0 = (-1 : ℚ) ^ rank T i * |ell T i 0| := by
    rw [habs]
    unfold ell
    have hfactor : ∀ j ∈ T.erase i,
        ((0 : ℚ) - (j : ℚ)) / ((i : ℚ) - (j : ℚ)) =
          (if j < i then (-1 : ℚ) else 1) * ((j : ℚ) / |(j : ℚ) - (i : ℚ)|) := by
      intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      by_cases hlt : j < i
      · simp only [hlt, ↓reduceIte]
        have hneg : (j : ℚ) - (i : ℚ) < 0 := by
          have : (j : ℚ) < (i : ℚ) := by exact_mod_cast hlt
          linarith
        rw [abs_of_neg hneg]
        have hne1 : (i : ℚ) - (j : ℚ) ≠ 0 := by linarith
        have hne2 : (j : ℚ) - (i : ℚ) ≠ 0 := by linarith
        field_simp [hne1, hne2]
        ring
      · simp only [hlt, ↓reduceIte, one_mul]
        have hgt : i < j := by omega
        have hpos' : 0 < (j : ℚ) - (i : ℚ) := by
          have : (i : ℚ) < (j : ℚ) := by exact_mod_cast hgt
          linarith
        rw [abs_of_pos hpos']
        have hne1 : (i : ℚ) - (j : ℚ) ≠ 0 := by linarith
        have hne2 : (j : ℚ) - (i : ℚ) ≠ 0 := by linarith
        field_simp [hne1, hne2]
        ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    congr 1
    have hfilt : (T.erase i).filter (fun j => j < i) = T.filter (fun j => j < i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hjT⟩, hlt⟩; exact ⟨hjT, hlt⟩
      · rintro ⟨hjT, hlt⟩; exact ⟨⟨Nat.ne_of_lt hlt, hjT⟩, hlt⟩
    rw [← Finset.prod_filter_mul_prod_filter_not (T.erase i) (fun j => j < i)]
    have h1 : ∏ j ∈ (T.erase i).filter (fun j => j < i), (if j < i then (-1 : ℚ) else 1) =
        (-1 : ℚ) ^ rank T i := by
      have hc : ∏ j ∈ (T.erase i).filter (fun j => j < i), (if j < i then (-1 : ℚ) else 1) =
          ∏ _j ∈ (T.erase i).filter (fun j => j < i), (-1 : ℚ) :=
        Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [hc, Finset.prod_const, hfilt, rank]
    have h2 : ∏ j ∈ (T.erase i).filter (fun j => ¬ j < i), (if j < i then (-1 : ℚ) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    rw [h1, h2, mul_one]
  have hgt0 : 0 < |ell T i 0| := by
    rw [habs]
    refine Finset.prod_pos fun j hj => ?_
    have hjT : j ∈ T := Finset.mem_of_mem_erase hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjpos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast hpos j hjT
    have hden : (0 : ℚ) < |(j : ℚ) - (i : ℚ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
    exact div_pos hjpos hden
  exact ⟨habs, hsign, hgt0⟩

private lemma Lfun_eq_sum_abs {T : Finset ℕ} (hpos : ∀ j ∈ T, 0 < j) :
    Lfun T = ∑ i ∈ T, |ell T i 0| := by
  unfold Lfun
  refine Finset.sum_congr rfl fun i hi => (ell_zero_abs_and_sign hpos hi).1.symm

private lemma Lfun_pos {T : Finset ℕ} (hTne : T.Nonempty) (hpos : ∀ j ∈ T, 0 < j) :
    0 < Lfun T := by
  rw [Lfun_eq_sum_abs hpos]
  exact Finset.sum_pos (fun i hi => (ell_zero_abs_and_sign hpos hi).2.2) hTne

private lemma ell_sign_lt_min {T : Finset ℕ} {x i : ℕ} (_hi : i ∈ T)
    (hlt : ∀ j ∈ T, x < j) :
    0 < (-1 : ℚ) ^ rank T i * ell T i (x : ℚ) := by
  have hfactor : ∀ j ∈ T.erase i,
      ((x : ℚ) - (j : ℚ)) / ((i : ℚ) - (j : ℚ)) =
        (if j < i then (-1 : ℚ) else 1) * (((j : ℚ) - (x : ℚ)) / |(j : ℚ) - (i : ℚ)|) := by
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    by_cases hji : j < i
    · simp only [hji, ↓reduceIte]
      have hneg : (j : ℚ) - (i : ℚ) < 0 := by
        have : (j : ℚ) < (i : ℚ) := by exact_mod_cast hji
        linarith
      rw [abs_of_neg hneg]
      have hne1 : (i : ℚ) - (j : ℚ) ≠ 0 := by linarith
      have hne2 : (j : ℚ) - (i : ℚ) ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    · simp only [hji, ↓reduceIte, one_mul]
      have hgt : i < j := by omega
      have hpos' : 0 < (j : ℚ) - (i : ℚ) := by
        have : (i : ℚ) < (j : ℚ) := by exact_mod_cast hgt
        linarith
      rw [abs_of_pos hpos']
      have hne1 : (i : ℚ) - (j : ℚ) ≠ 0 := by linarith
      have hne2 : (j : ℚ) - (i : ℚ) ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
  have hell_eq : ell T i (x : ℚ) =
      (-1 : ℚ) ^ rank T i * ∏ j ∈ T.erase i, ((j : ℚ) - (x : ℚ)) / |(j : ℚ) - (i : ℚ)| := by
    unfold ell
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    congr 1
    have hfilt : (T.erase i).filter (fun j => j < i) = T.filter (fun j => j < i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hjT⟩, h⟩; exact ⟨hjT, h⟩
      · rintro ⟨hjT, h⟩; exact ⟨⟨Nat.ne_of_lt h, hjT⟩, h⟩
    rw [← Finset.prod_filter_mul_prod_filter_not (T.erase i) (fun j => j < i)]
    have h1 : ∏ j ∈ (T.erase i).filter (fun j => j < i), (if j < i then (-1 : ℚ) else 1) =
        (-1 : ℚ) ^ rank T i := by
      have hc : ∏ j ∈ (T.erase i).filter (fun j => j < i), (if j < i then (-1 : ℚ) else 1) =
          ∏ _j ∈ (T.erase i).filter (fun j => j < i), (-1 : ℚ) :=
        Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [hc, Finset.prod_const, hfilt, rank]
    have h2 : ∏ j ∈ (T.erase i).filter (fun j => ¬ j < i), (if j < i then (-1 : ℚ) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    rw [h1, h2, mul_one]
  have hsq1 : (-1 : ℚ) ^ (2 * rank T i) = 1 := by rw [pow_mul]; norm_num
  rw [hell_eq, ← mul_assoc, ← pow_add, ← two_mul, hsq1, one_mul]
  refine Finset.prod_pos fun j hj => ?_
  have hjT : j ∈ T := Finset.mem_of_mem_erase hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  have hnum : (0 : ℚ) < (j : ℚ) - (x : ℚ) := by
    have : (x : ℚ) < (j : ℚ) := by exact_mod_cast hlt j hjT
    linarith
  have hden : (0 : ℚ) < |(j : ℚ) - (i : ℚ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  exact div_pos hnum hden

private lemma ell_sign_gt_max {T : Finset ℕ} {d x i : ℕ} (hcard : T.card = d + 1)
    (hi : i ∈ T) (hgt : ∀ j ∈ T, j < x) :
    0 < (-1 : ℚ) ^ d * ((-1 : ℚ) ^ rank T i * ell T i (x : ℚ)) := by
  have hfactor : ∀ j ∈ T.erase i,
      ((x : ℚ) - (j : ℚ)) / ((i : ℚ) - (j : ℚ)) =
        (if i < j then (-1 : ℚ) else 1) * (((x : ℚ) - (j : ℚ)) / |(j : ℚ) - (i : ℚ)|) := by
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hpos' : 0 < (j : ℚ) - (i : ℚ) := by
        have : (i : ℚ) < (j : ℚ) := by exact_mod_cast hij
        linarith
      rw [abs_of_pos hpos']
      have hne1 : (i : ℚ) - (j : ℚ) ≠ 0 := by linarith
      have hne2 : (j : ℚ) - (i : ℚ) ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    · simp only [hij, ↓reduceIte, one_mul]
      have hji : j < i := by omega
      have hneg : (j : ℚ) - (i : ℚ) < 0 := by
        have : (j : ℚ) < (i : ℚ) := by exact_mod_cast hji
        linarith
      rw [abs_of_neg hneg]
      have hne1 : (i : ℚ) - (j : ℚ) ≠ 0 := by linarith
      have hne2 : (j : ℚ) - (i : ℚ) ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
  have hcard_split : rank T i + ((T.erase i).filter (fun j => i < j)).card = d := by
    have hfilt_lt : (T.erase i).filter (fun j => j < i) = T.filter (fun j => j < i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hjT⟩, h⟩; exact ⟨hjT, h⟩
      · rintro ⟨hjT, h⟩; exact ⟨⟨Nat.ne_of_lt h, hjT⟩, h⟩
    have hdisj : Disjoint (T.filter (fun j => j < i)) ((T.erase i).filter (fun j => i < j)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : T.filter (fun j => j < i) ∪ (T.erase i).filter (fun j => i < j) = T.erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hjT, hlt⟩ | ⟨⟨hne, hjT⟩, _⟩)
        · exact ⟨Nat.ne_of_lt hlt, hjT⟩
        · exact ⟨hne, hjT⟩
      · rintro ⟨hne, hjT⟩
        by_cases hlt : j < i
        · left; exact ⟨hjT, hlt⟩
        · right; exact ⟨⟨hne, hjT⟩, by omega⟩
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem hi, hcard] at hadd
    dsimp only [rank]
    omega
  have hell_eq : ell T i (x : ℚ) =
      (-1 : ℚ) ^ ((T.erase i).filter (fun j => i < j)).card *
        ∏ j ∈ T.erase i, ((x : ℚ) - (j : ℚ)) / |(j : ℚ) - (i : ℚ)| := by
    unfold ell
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (T.erase i) (fun j => i < j)]
    have h1 : ∏ j ∈ (T.erase i).filter (fun j => i < j), (if i < j then (-1 : ℚ) else 1) =
        (-1 : ℚ) ^ ((T.erase i).filter (fun j => i < j)).card := by
      have hc : ∏ j ∈ (T.erase i).filter (fun j => i < j), (if i < j then (-1 : ℚ) else 1) =
          ∏ _j ∈ (T.erase i).filter (fun j => i < j), (-1 : ℚ) :=
        Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [hc, Finset.prod_const]
    have h2 : ∏ j ∈ (T.erase i).filter (fun j => ¬ i < j), (if i < j then (-1 : ℚ) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    rw [h1, h2, mul_one]
  have hsq1 : (-1 : ℚ) ^ (2 * d) = 1 := by rw [pow_mul]; norm_num
  rw [hell_eq, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_assoc d, hcard_split,
    ← two_mul, hsq1, one_mul]
  refine Finset.prod_pos fun j hj => ?_
  have hjT : j ∈ T := Finset.mem_of_mem_erase hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  have hnum : (0 : ℚ) < (x : ℚ) - (j : ℚ) := by
    have : (j : ℚ) < (x : ℚ) := by exact_mod_cast hgt j hjT
    linarith
  have hden : (0 : ℚ) < |(j : ℚ) - (i : ℚ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  exact div_pos hnum hden

end Hpp18aZeroExtrapolateAux

theorem Conjectures.Goldbach.Hpp18aZeroExtrapolate : (by
  classical
  exact
    ∀ N d : ℕ, d < N →
      let S := Finset.Icc 1 N
      let P := fun (c : ℕ → ℚ) (x : ℕ) => ∑ k ∈ Finset.range (d+1), c k * Nat.choose x k
      let L := fun T : Finset ℕ => ∑ i ∈ T, ∏ j ∈ T.erase i, (j : ℚ) / |(j : ℚ) - i|
      ∃ T ∈ S.powersetCard (d+1), ∃ c : ℕ → ℚ,
        P c 0 = 1 ∧ (∀ x ∈ S, |P c x| * L T ≤ 1) ∧
        ∀ U ∈ S.powersetCard (d+1), L T ≤ L U ∧
          ∀ b : ℕ → ℚ, P b 0 = 1 → ∃ x ∈ S, 1 ≤ |P b x| * L U) := by
  classical
  intro N d hd S P L
  have hSpos : ∀ j ∈ S, 0 < j := by
    intro j hj
    have := (Finset.mem_Icc.mp hj).1
    omega
  have hScard : S.card = N := by simp [S]
  have hPowNe : (S.powersetCard (d + 1)).Nonempty := by
    rcases Finset.exists_subset_card_eq (by omega : d + 1 ≤ S.card) with ⟨U0, hsub, hcard⟩
    exact ⟨U0, Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩⟩
  rcases Finset.exists_min_image (S.powersetCard (d + 1)) L hPowNe with ⟨T, hTmem, hTmin⟩
  have hTsub : T ⊆ S := (Finset.mem_powersetCard.mp hTmem).1
  have hTcard : T.card = d + 1 := (Finset.mem_powersetCard.mp hTmem).2
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hTpos : ∀ j ∈ T, 0 < j := fun j hj => hSpos j (hTsub hj)
  have hLT_eq : L T = Hpp18aZeroExtrapolateAux.Lfun T := rfl
  have hLT_pos : 0 < L T := Hpp18aZeroExtrapolateAux.Lfun_pos hTne hTpos
  have hLT_ne : L T ≠ 0 := ne_of_gt hLT_pos
  let Q : Polynomial ℚ :=
    Polynomial.C (L T)⁻¹ *
      ∑ i ∈ T, Polynomial.C ((-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i) *
        Lagrange.basis T (fun j : ℕ => (j : ℚ)) i
  have hQ_deg_lt : Q.degree < T.card := by
    have hinj : Set.InjOn (fun j : ℕ => (j : ℚ)) T := Nat.cast_injective.injOn
    have hsum_deg :
        (∑ i ∈ T, Polynomial.C ((-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i) *
          Lagrange.basis T (fun j : ℕ => (j : ℚ)) i).degree < T.card := by
      have h := Lagrange.degree_interpolate_lt (v := fun j : ℕ => (j : ℚ)) (s := T)
        (r := fun i => (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i) hinj
      simpa [Lagrange.interpolate_apply] using h
    calc Q.degree
        ≤ (Polynomial.C (L T)⁻¹).degree +
            (∑ i ∈ T, Polynomial.C ((-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i) *
              Lagrange.basis T (fun j : ℕ => (j : ℚ)) i).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (∑ i ∈ T, Polynomial.C ((-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i) *
              Lagrange.basis T (fun j : ℕ => (j : ℚ)) i).degree := by
          gcongr
          exact Polynomial.degree_C_le
      _ = (∑ i ∈ T, Polynomial.C ((-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i) *
              Lagrange.basis T (fun j : ℕ => (j : ℚ)) i).degree := zero_add _
      _ < T.card := hsum_deg
  have hQ_natDeg : Q.natDegree ≤ d := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have h1 : (Q.natDegree : WithBot ℕ) < (d + 1 : ℕ) := by
        rw [← Polynomial.degree_eq_natDegree hQ0, ← hTcard]
        exact hQ_deg_lt
      have h2 : Q.natDegree < d + 1 := by exact_mod_cast h1
      omega
  rcases Hpp18aZeroExtrapolateAux.poly_expand_choosePoly d Q hQ_natDeg with ⟨c, hcQ⟩
  have hPc_eq : ∀ x : ℕ, P c x = Q.eval (x : ℚ) := by
    intro x
    have h := (Hpp18aZeroExtrapolateAux.P_eval_eq_poly d c).2 x
    rw [← hcQ] at h
    exact h.symm
  have hQ_eval : ∀ x : ℚ, Q.eval x =
      (L T)⁻¹ * ∑ i ∈ T, (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i *
        Hpp18aZeroExtrapolateAux.ell T i x := by
    intro x
    dsimp only [Q]
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Hpp18aZeroExtrapolateAux.eval_lagrange_basis]
  have hQ_at_T : ∀ i ∈ T, Q.eval (i : ℚ) = (L T)⁻¹ * (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i := by
    intro i hi
    have hinj : Set.InjOn (fun j : ℕ => (j : ℚ)) T := Nat.cast_injective.injOn
    dsimp only [Q]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    have h := Lagrange.eval_interpolate_at_node (v := fun j : ℕ => (j : ℚ)) (s := T)
      (r := fun j => (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T j) hinj hi
    simpa [Lagrange.interpolate_apply] using h
  have hPc0 : P c 0 = 1 := by
    rw [hPc_eq 0, Nat.cast_zero, hQ_eval 0]
    have hsum : ∑ i ∈ T, (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i *
        Hpp18aZeroExtrapolateAux.ell T i 0 = L T := by
      rw [hLT_eq, Hpp18aZeroExtrapolateAux.Lfun_eq_sum_abs hTpos]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Hpp18aZeroExtrapolateAux.ell_zero_abs_and_sign hTpos hi).2.1, ← mul_assoc,
        ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hsum, inv_mul_cancel₀ hLT_ne]
  have hPc_bound : ∀ x ∈ S, |P c x| * L T ≤ 1 := by
    intro x hxS
    rw [hPc_eq x]
    by_cases hxT : x ∈ T
    · rw [hQ_at_T x hxT, abs_mul, abs_inv, abs_of_pos hLT_pos, abs_pow, abs_neg, abs_one,
        one_pow, mul_one, inv_mul_cancel₀ hLT_ne]
    · by_contra hgt
      push Not at hgt
      have hQx_abs_gt : (L T)⁻¹ < |Q.eval (x : ℚ)| := by
        have h1 : (L T)⁻¹ * 1 < (L T)⁻¹ * (|Q.eval (x : ℚ)| * L T) :=
          mul_lt_mul_of_pos_left hgt (inv_pos.mpr hLT_pos)
        have h2 : (L T)⁻¹ * (|Q.eval (x : ℚ)| * L T) = |Q.eval (x : ℚ)| := by
          field_simp [hLT_ne]
        linarith
      have hQx_ne : Q.eval (x : ℚ) ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hQx_abs_gt
        linarith [inv_pos.mpr hLT_pos]
      set Tlt := T.filter (fun j => j < x)
      set Tgt := T.filter (fun j => x < j)
      have hex_adj : ∃ i ∈ T,
          (∀ j ∈ T, ¬ (x < j ∧ j < i) ∧ ¬ (i < j ∧ j < x)) ∧
          0 < (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i * Q.eval (x : ℚ) := by
        by_cases hlt_empty : Tlt = ∅
        · have hall_gt : ∀ j ∈ T, x < j := by
            intro j hjT
            have hne : j ≠ x := fun h => hxT (h ▸ hjT)
            have hnotlt : ¬ j < x := by
              intro h
              have hmem : j ∈ Tlt := Finset.mem_filter.mpr ⟨hjT, h⟩
              rw [hlt_empty] at hmem
              exact Finset.notMem_empty j hmem
            omega
          set i := T.min' hTne
          have hiT : i ∈ T := Finset.min'_mem T hTne
          have hrank0 : Hpp18aZeroExtrapolateAux.rank T i = 0 := by
            have hemp : T.filter (fun j => j < i) = ∅ := by
              ext j
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
              exact fun hjT => Finset.min'_le T j hjT
            simp [Hpp18aZeroExtrapolateAux.rank, hemp]
          have hQx_pos : 0 < Q.eval (x : ℚ) := by
            rw [hQ_eval (x : ℚ)]
            refine mul_pos (inv_pos.mpr hLT_pos) ?_
            exact Finset.sum_pos (fun j hj => Hpp18aZeroExtrapolateAux.ell_sign_lt_min hj hall_gt) hTne
          refine ⟨i, hiT, ?_, ?_⟩
          · intro j hjT
            have h1 := hall_gt j hjT
            have h2 := Finset.min'_le T j hjT
            omega
          · rw [hrank0]; simpa using hQx_pos
        · by_cases hgt_empty : Tgt = ∅
          · have hall_lt : ∀ j ∈ T, j < x := by
              intro j hjT
              have hne : j ≠ x := fun h => hxT (h ▸ hjT)
              have hnotgt : ¬ x < j := by
                intro h
                have hmem : j ∈ Tgt := Finset.mem_filter.mpr ⟨hjT, h⟩
                rw [hgt_empty] at hmem
                exact Finset.notMem_empty j hmem
              omega
            set i := T.max' hTne
            have hiT : i ∈ T := Finset.max'_mem T hTne
            have hrankd : Hpp18aZeroExtrapolateAux.rank T i = d := by
              have hfilt : T.filter (fun j => j < i) = T.erase i := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨hjT, hlt⟩; exact ⟨Nat.ne_of_lt hlt, hjT⟩
                · rintro ⟨hne, hjT⟩
                  have hle := Finset.le_max' T j hjT
                  exact ⟨hjT, by omega⟩
              rw [Hpp18aZeroExtrapolateAux.rank, hfilt, Finset.card_erase_of_mem hiT, hTcard]
              omega
            have hQx_sign : 0 < (-1 : ℚ) ^ d * Q.eval (x : ℚ) := by
              rw [hQ_eval (x : ℚ)]
              have heq : (-1 : ℚ) ^ d * ((L T)⁻¹ * ∑ j ∈ T, (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T j *
                  Hpp18aZeroExtrapolateAux.ell T j (x : ℚ)) =
                  (L T)⁻¹ * ∑ j ∈ T, (-1 : ℚ) ^ d *
                    ((-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T j * Hpp18aZeroExtrapolateAux.ell T j (x : ℚ)) := by
                rw [mul_left_comm, Finset.mul_sum]
              rw [heq]
              refine mul_pos (inv_pos.mpr hLT_pos) ?_
              exact Finset.sum_pos
                (fun j hj => Hpp18aZeroExtrapolateAux.ell_sign_gt_max hTcard hj hall_lt) hTne
            refine ⟨i, hiT, ?_, ?_⟩
            · intro j hjT
              have h1 := hall_lt j hjT
              have h2 := Finset.le_max' T j hjT
              omega
            · rw [hrankd]; exact hQx_sign
          · have hlt_ne : Tlt.Nonempty := Finset.nonempty_iff_ne_empty.mpr hlt_empty
            have hgt_ne : Tgt.Nonempty := Finset.nonempty_iff_ne_empty.mpr hgt_empty
            set iL := Tlt.max' hlt_ne
            set iR := Tgt.min' hgt_ne
            have hiL_mem : iL ∈ Tlt := Finset.max'_mem Tlt hlt_ne
            have hiR_mem : iR ∈ Tgt := Finset.min'_mem Tgt hgt_ne
            have hiLT : iL ∈ T := (Finset.mem_filter.mp hiL_mem).1
            have hiRT : iR ∈ T := (Finset.mem_filter.mp hiR_mem).1
            have hiLx : iL < x := (Finset.mem_filter.mp hiL_mem).2
            have hxiR : x < iR := (Finset.mem_filter.mp hiR_mem).2
            have hno_mid : ∀ j ∈ T, ¬ (iL < j ∧ j < iR) := by
              intro j hjT ⟨h1, h2⟩
              have hne : j ≠ x := fun h => hxT (h ▸ hjT)
              by_cases hjx : j < x
              · have := Finset.le_max' Tlt j (Finset.mem_filter.mpr ⟨hjT, hjx⟩)
                omega
              · have := Finset.min'_le Tgt j (Finset.mem_filter.mpr ⟨hjT, by omega⟩)
                omega
            have hrank_succ : Hpp18aZeroExtrapolateAux.rank T iR =
                Hpp18aZeroExtrapolateAux.rank T iL + 1 := by
              have hfilt : T.filter (fun j => j < iR) = insert iL (T.filter (fun j => j < iL)) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨hjT, hjR⟩
                  by_cases hjeq : j = iL
                  · left; exact hjeq
                  · right
                    have hnotmid := hno_mid j hjT
                    exact ⟨hjT, by omega⟩
                · rintro (rfl | ⟨hjT, hjL⟩)
                  · exact ⟨hiLT, by omega⟩
                  · exact ⟨hjT, by omega⟩
              have hiLnot : iL ∉ T.filter (fun j => j < iL) := by simp
              rw [Hpp18aZeroExtrapolateAux.rank, Hpp18aZeroExtrapolateAux.rank, hfilt,
                Finset.card_insert_of_notMem hiLnot]
            have hsign_opp : (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T iR =
                -((-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T iL) := by
              rw [hrank_succ, pow_succ]
              ring
            have hprod_ne : (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T iL * Q.eval (x : ℚ) ≠ 0 :=
              mul_ne_zero (pow_ne_zero _ (by norm_num)) hQx_ne
            rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
            · refine ⟨iR, hiRT, ?_, ?_⟩
              · intro j hjT
                have := hno_mid j hjT
                omega
              · rw [hsign_opp]; linarith
            · refine ⟨iL, hiLT, ?_, hpos⟩
              intro j hjT
              have := hno_mid j hjT
              omega
      rcases hex_adj with ⟨i, hiT, hadj, hQx_sign⟩
      set T' := insert x (T.erase i)
      have hxnotEr : x ∉ T.erase i := fun h => hxT (Finset.mem_of_mem_erase h)
      have hT'sub : T' ⊆ S := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjEr
        · exact hxS
        · exact hTsub (Finset.mem_of_mem_erase hjEr)
      have hT'card : T'.card = d + 1 := by
        rw [Finset.card_insert_of_notMem hxnotEr, Finset.card_erase_of_mem hiT, hTcard]
        omega
      have hT'mem : T' ∈ S.powersetCard (d + 1) := Finset.mem_powersetCard.mpr ⟨hT'sub, hT'card⟩
      have hT'pos : ∀ j ∈ T', 0 < j := fun j hj => hSpos j (hT'sub hj)
      have hrank_x : Hpp18aZeroExtrapolateAux.rank T' x = Hpp18aZeroExtrapolateAux.rank T i := by
        have hfilt : T'.filter (fun j => j < x) = T.filter (fun j => j < i) := by
          ext j
          simp only [T', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hne, hjT⟩, hjx⟩
            · omega
            · have := hadj j hjT
              exact ⟨hjT, by omega⟩
          · rintro ⟨hjT, hji⟩
            have hjx : j ≠ x := fun h => hxT (h ▸ hjT)
            have := hadj j hjT
            exact ⟨Or.inr ⟨Nat.ne_of_lt hji, hjT⟩, by omega⟩
        simp [Hpp18aZeroExtrapolateAux.rank, hfilt]
      have hrank_j : ∀ j ∈ T.erase i,
          Hpp18aZeroExtrapolateAux.rank T' j = Hpp18aZeroExtrapolateAux.rank T j := by
        intro j hjEr
        have hji : j ≠ i := (Finset.mem_erase.mp hjEr).1
        have hjT : j ∈ T := Finset.mem_of_mem_erase hjEr
        have hjx : j ≠ x := fun h => hxT (h ▸ hjT)
        have hnotmid := hadj j hjT
        have hxi_iff : x < j ↔ i < j := by omega
        by_cases hij : i < j
        · have hxj : x < j := hxi_iff.mpr hij
          have h1 : T'.filter (fun y => y < j) = insert x ((T.erase i).filter (fun y => y < j)) := by
            ext y
            simp only [T', Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy, hlt⟩
              · left; rfl
              · right; exact ⟨hy, hlt⟩
            · rintro (rfl | ⟨hy, hlt⟩)
              · exact ⟨Or.inl rfl, hxj⟩
              · exact ⟨Or.inr hy, hlt⟩
          have h2 : T.filter (fun y => y < j) = insert i ((T.erase i).filter (fun y => y < j)) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨hyT, hlt⟩
              by_cases hyi : y = i
              · left; exact hyi
              · right; exact ⟨⟨hyi, hyT⟩, hlt⟩
            · rintro (rfl | ⟨⟨_, hyT⟩, hlt⟩)
              · exact ⟨hiT, hij⟩
              · exact ⟨hyT, hlt⟩
          have hxnotF : x ∉ (T.erase i).filter (fun y => y < j) := fun h =>
            hxnotEr (Finset.mem_filter.mp h).1
          have hinotF : i ∉ (T.erase i).filter (fun y => y < j) := fun h =>
            (Finset.notMem_erase i T) (Finset.mem_filter.mp h).1
          rw [Hpp18aZeroExtrapolateAux.rank, Hpp18aZeroExtrapolateAux.rank, h1, h2,
            Finset.card_insert_of_notMem hxnotF, Finset.card_insert_of_notMem hinotF]
        · have hnotxj : ¬ x < j := fun h => hij (hxi_iff.mp h)
          have hfilt : T'.filter (fun y => y < j) = T.filter (fun y => y < j) := by
            ext y
            simp only [T', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨_, hyT⟩, hlt⟩
              · omega
              · exact ⟨hyT, hlt⟩
            · rintro ⟨hyT, hlt⟩
              have hyi : y ≠ i := fun h => hij (h ▸ hlt)
              exact ⟨Or.inr ⟨hyi, hyT⟩, hlt⟩
          simp [Hpp18aZeroExtrapolateAux.rank, hfilt]
      have hQ0_T' : Q.eval 0 = ∑ j ∈ T', Q.eval (j : ℚ) * Hpp18aZeroExtrapolateAux.ell T' j 0 :=
        Hpp18aZeroExtrapolateAux.lagrange_eval_eq T' Q (by rw [hT'card, ← hTcard]; exact hQ_deg_lt) 0
      have hQ0_one : Q.eval 0 = 1 := by
        have := hPc0
        rw [hPc_eq 0, Nat.cast_zero] at this
        exact this
      rw [hQ0_one, Finset.sum_insert hxnotEr] at hQ0_T'
      have hterm_x : Q.eval (x : ℚ) * Hpp18aZeroExtrapolateAux.ell T' x 0 =
          |Q.eval (x : ℚ)| * |Hpp18aZeroExtrapolateAux.ell T' x 0| := by
        have hxT' : x ∈ T' := Finset.mem_insert_self x _
        conv_lhs => rw [(Hpp18aZeroExtrapolateAux.ell_zero_abs_and_sign hT'pos hxT').2.1, hrank_x]
        have hpos_val : Q.eval (x : ℚ) * (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i =
            |Q.eval (x : ℚ)| := by
          have hprod_pos : 0 < Q.eval (x : ℚ) * (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i := by
            linarith
          have habs_eq : |Q.eval (x : ℚ) * (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i| =
              |Q.eval (x : ℚ)| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
          rw [← habs_eq, abs_of_pos hprod_pos]
        calc Q.eval (x : ℚ) * ((-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i *
              |Hpp18aZeroExtrapolateAux.ell T' x 0|)
            = (Q.eval (x : ℚ) * (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T i) *
                |Hpp18aZeroExtrapolateAux.ell T' x 0| := by ring
          _ = |Q.eval (x : ℚ)| * |Hpp18aZeroExtrapolateAux.ell T' x 0| := by rw [hpos_val]
      have hterm_rest : ∑ j ∈ T.erase i, Q.eval (j : ℚ) * Hpp18aZeroExtrapolateAux.ell T' j 0 =
          (L T)⁻¹ * ∑ j ∈ T.erase i, |Hpp18aZeroExtrapolateAux.ell T' j 0| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hjEr => ?_
        have hjT : j ∈ T := Finset.mem_of_mem_erase hjEr
        have hjT' : j ∈ T' := Finset.mem_insert_of_mem hjEr
        conv_lhs =>
          rw [hQ_at_T j hjT, (Hpp18aZeroExtrapolateAux.ell_zero_abs_and_sign hT'pos hjT').2.1,
            hrank_j j hjEr]
        have hsq1 : (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T j *
            (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (L T)⁻¹ * (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T j *
              ((-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T j * |Hpp18aZeroExtrapolateAux.ell T' j 0|)
            = (L T)⁻¹ * ((-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T j *
                (-1 : ℚ) ^ Hpp18aZeroExtrapolateAux.rank T j) *
                |Hpp18aZeroExtrapolateAux.ell T' j 0| := by ring
          _ = (L T)⁻¹ * |Hpp18aZeroExtrapolateAux.ell T' j 0| := by rw [hsq1, mul_one]
      have hell_x_pos : 0 < |Hpp18aZeroExtrapolateAux.ell T' x 0| :=
        (Hpp18aZeroExtrapolateAux.ell_zero_abs_and_sign hT'pos (Finset.mem_insert_self x _)).2.2
      have hLT'_eq : L T' = |Hpp18aZeroExtrapolateAux.ell T' x 0| +
          ∑ j ∈ T.erase i, |Hpp18aZeroExtrapolateAux.ell T' j 0| := by
        change Hpp18aZeroExtrapolateAux.Lfun T' = _
        rw [Hpp18aZeroExtrapolateAux.Lfun_eq_sum_abs hT'pos, Finset.sum_insert hxnotEr]
      have hstrict : (L T)⁻¹ * L T' < 1 := by
        rw [hQ0_T', hterm_x, hterm_rest, hLT'_eq, mul_add]
        have hlt_x : (L T)⁻¹ * |Hpp18aZeroExtrapolateAux.ell T' x 0| <
            |Q.eval (x : ℚ)| * |Hpp18aZeroExtrapolateAux.ell T' x 0| :=
          mul_lt_mul_of_pos_right hQx_abs_gt hell_x_pos
        linarith
      have hLT'_lt : L T' < L T := by
        have hmul := mul_lt_mul_of_pos_left hstrict hLT_pos
        have hcancel : L T * ((L T)⁻¹ * L T') = L T' := by field_simp [hLT_ne]
        linarith
      linarith [hTmin T' hT'mem]
  refine ⟨T, hTmem, c, hPc0, hPc_bound, ?_⟩
  intro U hUmem
  refine ⟨hTmin U hUmem, ?_⟩
  intro b hb0
  have hUsub : U ⊆ S := (Finset.mem_powersetCard.mp hUmem).1
  have hUcard : U.card = d + 1 := (Finset.mem_powersetCard.mp hUmem).2
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hUpos : ∀ j ∈ U, 0 < j := fun j hj => hSpos j (hUsub hj)
  rcases Finset.exists_max_image U (fun x => |P b x|) hUne with ⟨x0, hx0U, hx0max⟩
  refine ⟨x0, hUsub hx0U, ?_⟩
  let Qb : Polynomial ℚ :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (b k) * Hpp18aZeroExtrapolateAux.choosePoly k
  have hQb := Hpp18aZeroExtrapolateAux.P_eval_eq_poly d b
  have hdeg : Qb.degree < U.card := by rw [hUcard]; exact hQb.1
  have hinterp := Hpp18aZeroExtrapolateAux.lagrange_eval_eq U Qb hdeg 0
  have hQb0 : Qb.eval 0 = 1 := by
    have := hQb.2 0
    rw [Nat.cast_zero] at this
    exact this.trans hb0
  have hLU_eq : L U = ∑ i ∈ U, |Hpp18aZeroExtrapolateAux.ell U i 0| :=
    Hpp18aZeroExtrapolateAux.Lfun_eq_sum_abs hUpos
  calc (1 : ℚ) = |Qb.eval 0| := by rw [hQb0]; norm_num
    _ = |∑ i ∈ U, Qb.eval (i : ℚ) * Hpp18aZeroExtrapolateAux.ell U i 0| := by rw [hinterp]
    _ ≤ ∑ i ∈ U, |Qb.eval (i : ℚ) * Hpp18aZeroExtrapolateAux.ell U i 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ U, |P b i| * |Hpp18aZeroExtrapolateAux.ell U i 0| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, hQb.2 i]
    _ ≤ ∑ i ∈ U, |P b x0| * |Hpp18aZeroExtrapolateAux.ell U i 0| :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hx0max i hi) (abs_nonneg _)
    _ = |P b x0| * L U := by rw [← Finset.mul_sum, hLU_eq]
