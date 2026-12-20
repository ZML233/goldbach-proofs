import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

theorem Conjectures.TwinPrimes.Fqgl2DrinfeldRank2TorsionCard : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (K : Type) [Field K] [Algebra F K]
      [IsAlgClosed K] (θ g₁ g₂ : K),
      g₂ ≠ 0 →
      let q : ℕ := Fintype.card F
      let phiT : Polynomial K :=
        Polynomial.C g₂ * Polynomial.X ^ (q ^ 2) +
        Polynomial.C g₁ * Polynomial.X ^ q +
        Polynomial.C θ * Polynomial.X
      let phiIter : ℕ → Polynomial K := fun n =>
        Nat.rec Polynomial.X (fun _ acc => phiT.comp acc) n
      let evalAction : Polynomial F → Polynomial K := fun a =>
        ∑ i ∈ a.support, Polynomial.C (algebraMap F K (a.coeff i)) * phiIter i
      ∀ (a : Polynomial F), a ≠ 0 → Polynomial.eval₂ (algebraMap F K) θ a ≠ 0 →
        (evalAction a).roots.toFinset.card = q ^ (2 * a.natDegree)) := by
  classical
  intro F _ _ K _ _ _ θ g₁ g₂ hg₂
  dsimp only
  set q : ℕ := Fintype.card F
  set phiT : Polynomial K :=
    Polynomial.C g₂ * Polynomial.X ^ (q ^ 2) +
    Polynomial.C g₁ * Polynomial.X ^ q +
    Polynomial.C θ * Polynomial.X
  set phiIter : ℕ → Polynomial K := fun n =>
    Nat.rec Polynomial.X (fun _ acc => phiT.comp acc) n
  set evalAction : Polynomial F → Polynomial K := fun a =>
    ∑ i ∈ a.support, Polynomial.C (algebraMap F K (a.coeff i)) * phiIter i
  have hq_gt_one : 1 < q := Fintype.one_lt_card
  have hq_cast_F : (q : F) = 0 := by
    have h := card_nsmul_eq_zero (x := (1 : F))
    rw [nsmul_eq_mul, mul_one] at h
    exact h
  have hq_cast_K : (q : K) = 0 := by
    have := congrArg (algebraMap F K) hq_cast_F
    simpa using this
  have hq2_cast_K : ((q ^ 2 : ℕ) : K) = 0 := by
    push_cast
    rw [hq_cast_K]
    ring
  have hphiT_deg_info : phiT.natDegree = q ^ 2 ∧ phiT ≠ 0 := by
    have hlt1 : (Polynomial.C θ * Polynomial.X : Polynomial K).degree < ((q ^ 2 : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_le θ) ?_
      exact WithBot.coe_lt_coe.mpr (by nlinarith)
    have hlt2 : (Polynomial.C g₁ * Polynomial.X ^ q : Polynomial K).degree < ((q ^ 2 : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      refine lt_of_le_of_lt (add_le_add (Polynomial.degree_C_le) (Polynomial.degree_X_pow_le q)) ?_
      rw [zero_add]
      exact WithBot.coe_lt_coe.mpr (by nlinarith)
    have hlow_lt :
        (Polynomial.C g₁ * Polynomial.X ^ q + Polynomial.C θ * Polynomial.X : Polynomial K).degree <
          (Polynomial.C g₂ * Polynomial.X ^ (q ^ 2) : Polynomial K).degree := by
      rw [Polynomial.degree_C_mul_X_pow (q ^ 2) hg₂]
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hlt2 hlt1)
    have hphiT_eq :
        phiT = Polynomial.C g₂ * Polynomial.X ^ (q ^ 2) +
          (Polynomial.C g₁ * Polynomial.X ^ q + Polynomial.C θ * Polynomial.X) := by
      simp only [phiT, add_assoc]
    have hdeg_eq : phiT.degree = ((q ^ 2 : ℕ) : WithBot ℕ) := by
      rw [hphiT_eq, Polynomial.degree_add_eq_left_of_degree_lt hlow_lt,
        Polynomial.degree_C_mul_X_pow (q ^ 2) hg₂]
    have hne : phiT ≠ 0 := by
      intro hz
      rw [hz, Polynomial.degree_zero] at hdeg_eq
      exact WithBot.bot_ne_coe hdeg_eq
    have hnd : phiT.natDegree = q ^ 2 := Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
    exact ⟨hnd, hne⟩
  have hphiT_deriv : Polynomial.derivative phiT = Polynomial.C θ := by
    simp only [phiT, map_add, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, hq_cast_K, hq2_cast_K, map_zero, zero_mul, mul_zero,
      zero_add, mul_one]
  have hphiIter_deg : ∀ n : ℕ, (phiIter n).natDegree = q ^ (2 * n) ∧ phiIter n ≠ 0 := by
    intro n
    induction n with
    | zero =>
      exact ⟨by simp [phiIter], by simp [phiIter]⟩
    | succ n ih =>
      have hstep : phiIter (n + 1) = phiT.comp (phiIter n) := rfl
      rw [hstep, Polynomial.natDegree_comp, hphiT_deg_info.1, ih.1]
      have hpow : q ^ 2 * q ^ (2 * n) = q ^ (2 * (n + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      refine ⟨rfl, ?_⟩
      intro hz
      have hpos : 0 < q ^ (2 * (n + 1)) := pow_pos (by omega) _
      have hnd0 : (phiT.comp (phiIter n)).natDegree = 0 := by rw [hz, Polynomial.natDegree_zero]
      rw [Polynomial.natDegree_comp, hphiT_deg_info.1, ih.1, hpow] at hnd0
      omega
  have hphiIter_deriv : ∀ n : ℕ, Polynomial.derivative (phiIter n) = Polynomial.C (θ ^ n) := by
    intro n
    induction n with
    | zero =>
      simp [phiIter]
    | succ n ih =>
      have hstep : phiIter (n + 1) = phiT.comp (phiIter n) := rfl
      rw [hstep, Polynomial.derivative_comp, hphiT_deriv, ih, Polynomial.C_comp, ← map_mul, pow_succ, mul_comm]
  have hdeg_sum_lt : ∀ (s : Finset ℕ) (f : ℕ → Polynomial K) (D : ℕ),
      (∀ i ∈ s, (f i).degree < (D : WithBot ℕ)) →
        (∑ i ∈ s, f i).degree < (D : WithBot ℕ) := by
    intro s f D
    refine Finset.induction_on s ?_ ?_
    · intro _
      simp
    · intro x s hx ih hsub
      rw [Finset.sum_insert hx]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact hsub x (Finset.mem_insert_self x s)
      · exact ih (fun i hi => hsub i (Finset.mem_insert_of_mem hi))
  intro a ha hθ
  set P : Polynomial K := evalAction a
  set d : ℕ := a.natDegree
  have hP_deg : P.natDegree = q ^ (2 * d) := by
    have hd_mem : d ∈ a.support := by
      rw [Polynomial.mem_support_iff]
      change a.leadingCoeff ≠ 0
      exact Polynomial.leadingCoeff_ne_zero.mpr ha
    have hcoeff_ne : algebraMap F K (a.coeff d) ≠ 0 := by
      have hc : a.coeff d ≠ 0 := Polynomial.mem_support_iff.mp hd_mem
      intro hz
      exact hc ((injective_iff_map_eq_zero (algebraMap F K)).mp (RingHom.injective _) _ hz)
    have hsplit :
        P = Polynomial.C (algebraMap F K (a.coeff d)) * phiIter d +
          ∑ i ∈ a.support.erase d, Polynomial.C (algebraMap F K (a.coeff i)) * phiIter i := by
      change (∑ i ∈ a.support, Polynomial.C (algebraMap F K (a.coeff i)) * phiIter i) = _
      exact (Finset.add_sum_erase a.support
        (fun i => Polynomial.C (algebraMap F K (a.coeff i)) * phiIter i) hd_mem).symm
    have hlead_deg :
        (Polynomial.C (algebraMap F K (a.coeff d)) * phiIter d).degree =
          ((q ^ (2 * d) : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_C_mul hcoeff_ne,
        Polynomial.degree_eq_natDegree (hphiIter_deg d).2, (hphiIter_deg d).1]
    have hrest_lt :
        (∑ i ∈ a.support.erase d, Polynomial.C (algebraMap F K (a.coeff i)) * phiIter i).degree <
          ((q ^ (2 * d) : ℕ) : WithBot ℕ) := by
      refine hdeg_sum_lt _ _ _ fun i hi => ?_
      have hi_ne : i ≠ d := (Finset.mem_erase.mp hi).1
      have hi_mem : i ∈ a.support := (Finset.mem_erase.mp hi).2
      have hi_le : i ≤ d := Polynomial.le_natDegree_of_mem_supp i hi_mem
      have hi_lt : i < d := lt_of_le_of_ne hi_le hi_ne
      have hpow_lt : q ^ (2 * i) < q ^ (2 * d) := Nat.pow_lt_pow_right hq_gt_one (by omega)
      have hle_mul :
          (Polynomial.C (algebraMap F K (a.coeff i)) * phiIter i).degree ≤ (phiIter i).degree := by
        calc
          (Polynomial.C (algebraMap F K (a.coeff i)) * phiIter i).degree
              ≤ (Polynomial.C (algebraMap F K (a.coeff i))).degree + (phiIter i).degree :=
                Polynomial.degree_mul_le _ _
          _ ≤ 0 + (phiIter i).degree := add_le_add Polynomial.degree_C_le le_rfl
          _ = (phiIter i).degree := zero_add _
      refine lt_of_le_of_lt hle_mul ?_
      rw [Polynomial.degree_eq_natDegree (hphiIter_deg i).2, (hphiIter_deg i).1]
      exact WithBot.coe_lt_coe.mpr hpow_lt
    have hP_deg_eq : P.degree = ((q ^ (2 * d) : ℕ) : WithBot ℕ) := by
      rw [hsplit, Polynomial.degree_add_eq_left_of_degree_lt (by rwa [hlead_deg]), hlead_deg]
    exact Polynomial.natDegree_eq_of_degree_eq_some hP_deg_eq
  have hP_deriv : Polynomial.derivative P = Polynomial.C (Polynomial.eval₂ (algebraMap F K) θ a) := by
    change Polynomial.derivative
      (∑ i ∈ a.support, Polynomial.C (algebraMap F K (a.coeff i)) * phiIter i) = _
    rw [map_sum]
    calc
      (∑ i ∈ a.support, Polynomial.derivative (Polynomial.C (algebraMap F K (a.coeff i)) * phiIter i))
          = ∑ i ∈ a.support, Polynomial.C (algebraMap F K (a.coeff i) * θ ^ i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Polynomial.derivative_C_mul, hphiIter_deriv i, ← map_mul]
      _ = Polynomial.C (∑ i ∈ a.support, algebraMap F K (a.coeff i) * θ ^ i) := (map_sum _ _ _).symm
      _ = Polynomial.C (Polynomial.eval₂ (algebraMap F K) θ a) := by
            rw [Polynomial.eval₂_eq_sum]
            rfl
  have hP_sep : P.Separable := by
    change IsCoprime P (Polynomial.derivative P)
    rw [hP_deriv]
    refine ⟨0, Polynomial.C (Polynomial.eval₂ (algebraMap F K) θ a)⁻¹, ?_⟩
    rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hθ, map_one]
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hroots_nodup : P.roots.Nodup := Polynomial.nodup_roots hP_sep
  rw [Multiset.toFinset_card_of_nodup hroots_nodup, ← hP_splits.natDegree_eq_card_roots, hP_deg]
