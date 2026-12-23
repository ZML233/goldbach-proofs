import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma eval_finset_sum_poly {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → Polynomial ℝ) (t : ℝ) :
    (∑ a ∈ s, g a).eval t = ∑ a ∈ s, (g a).eval t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma coeff_finset_sum_poly {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → Polynomial ℝ) (n : ℕ) :
    (∑ a ∈ s, g a).coeff n = ∑ a ∈ s, (g a).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma natDegree_sum_le_of_bound {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → Polynomial ℝ) (n : ℕ) (hg : ∀ a ∈ s, (g a).natDegree ≤ n) :
    (∑ a ∈ s, g a).natDegree ≤ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact hg a (Finset.mem_insert_self a s)
    · exact ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))

private lemma linear_prod_natDegree_and_coeff {α : Type*} [DecidableEq α] (s : Finset α)
    (y : α → ℝ) :
    (∏ a ∈ s, (1 + Polynomial.C (y a) * Polynomial.X)).natDegree ≤ s.card ∧
      (∏ a ∈ s, (1 + Polynomial.C (y a) * Polynomial.X)).coeff s.card = ∏ a ∈ s, y a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hq_deg, hq_coeff⟩ := ih
    let p : Polynomial ℝ := 1 + Polynomial.C (y a) * Polynomial.X
    let q : Polynomial ℝ := ∏ b ∈ s, (1 + Polynomial.C (y b) * Polynomial.X)
    have hp_deg : p.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have hp_coeff : p.coeff 1 = y a := by
      change (1 + Polynomial.C (y a) * Polynomial.X).coeff 1 = y a
      rw [Polynomial.coeff_add, Polynomial.coeff_one, if_neg one_ne_zero, zero_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hcard]
    refine ⟨?_, ?_⟩
    · calc (p * q).natDegree
          ≤ p.natDegree + q.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + s.card := Nat.add_le_add hp_deg hq_deg
        _ = s.card + 1 := Nat.add_comm 1 s.card
    · rw [Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (1, s.card)]
      · rw [hp_coeff, hq_coeff]
      · intro b hb hne
        have hsum : b.1 + b.2 = s.card + 1 := Finset.mem_antidiagonal.mp hb
        by_cases h1 : 1 < b.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg.trans_lt h1), zero_mul]
        · by_cases h1eq : b.1 = 1
          · exact (hne (Prod.ext h1eq (by omega))).elim
          · have h2 : s.card < b.2 := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq_deg.trans_lt h2), mul_zero]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_antidiagonal]
        omega

private lemma pole_interp_abstract {α : Type*} [DecidableEq α] (s : Finset α)
    (y w : α → ℝ) (G c : ℝ) (T : Finset ℝ)
    (hy : ∀ a ∈ s, 0 < y a)
    (hcard : s.card < T.card)
    (hT : ∀ t ∈ T, 0 ≤ t)
    (heq : ∀ t ∈ T, G + ∑ a ∈ s, (1 + t * y a)⁻¹ = c + ∑ a ∈ s, w a / (1 + t * y a)) :
    c = G := by
  let f : α → Polynomial ℝ := fun a => 1 + Polynomial.C (y a) * Polynomial.X
  let Q : Polynomial ℝ := ∑ a ∈ s, Polynomial.C (1 - w a) * ∏ b ∈ s.erase a, f b
  let P : Polynomial ℝ := Polynomial.C (G - c) * ∏ a ∈ s, f a + Q
  have hdeg_prod : ∀ u : Finset α, (∏ a ∈ u, f a).natDegree ≤ u.card :=
    fun u => (linear_prod_natDegree_and_coeff u y).1
  have hdeg_P : P.natDegree ≤ s.card := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (hdeg_prod s)
    · refine natDegree_sum_le_of_bound s _ s.card ?_
      intro a _
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((hdeg_prod (s.erase a)).trans Finset.card_erase_le)
  have heval : ∀ t ∈ T, P.eval t = 0 := by
    intro t ht
    have hden_ne : ∀ a ∈ s, 1 + t * y a ≠ 0 := by
      intro a ha
      have hmul_nn : 0 ≤ t * y a := mul_nonneg (hT t ht) (hy a ha).le
      linarith
    have hfeval : ∀ a : α, (f a).eval t = 1 + t * y a := by
      intro a
      simp only [f, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hzero_sum : (G - c) + ∑ a ∈ s, (1 - w a) / (1 + t * y a) = 0 := by
      have hsub : ∑ a ∈ s, (1 - w a) / (1 + t * y a) =
          (∑ a ∈ s, (1 + t * y a)⁻¹) - ∑ a ∈ s, w a / (1 + t * y a) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sub_div, one_div]
      rw [hsub]
      linarith [heq t ht]
    have hmul_eq :
        P.eval t = ((G - c) + ∑ a ∈ s, (1 - w a) / (1 + t * y a)) * ∏ b ∈ s, (1 + t * y b) := by
      simp only [P, Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, eval_finset_sum_poly, hfeval]
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.prod_erase_mul s (fun b => 1 + t * y b) ha,
        mul_comm (∏ b ∈ s.erase a, (1 + t * y b)) (1 + t * y a),
        ← mul_assoc, div_mul_cancel₀ _ (hden_ne a ha)]
    rw [hmul_eq, hzero_sum, zero_mul]
  have hP_zero : P = 0 := by
    by_contra hP
    have hsub : T ⊆ P.roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      exact heval t ht
    have h1 : T.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    have h2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    have h3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have hcoeff0 : P.coeff s.card = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  have hsum_coeff : Q.coeff s.card = 0 := by
    simp only [Q, coeff_finset_sum_poly]
    refine Finset.sum_eq_zero fun a ha => ?_
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    calc (Polynomial.C (1 - w a) * ∏ b ∈ s.erase a, f b).natDegree
        ≤ (∏ b ∈ s.erase a, f b).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ (s.erase a).card := hdeg_prod (s.erase a)
      _ < s.card := Finset.card_erase_lt_of_mem ha
  have hcoeff_eq : P.coeff s.card = (G - c) * ∏ a ∈ s, y a := by
    simp only [P, Polynomial.coeff_add, hsum_coeff, add_zero, Polynomial.coeff_C_mul]
    rw [(linear_prod_natDegree_and_coeff s y).2]
  have hprod_pos : 0 < ∏ a ∈ s, y a := Finset.prod_pos hy
  have hGc : G - c = 0 := by
    have hmul : (G - c) * ∏ a ∈ s, y a = 0 := by linarith [hcoeff0, hcoeff_eq]
    exact (mul_eq_zero.mp hmul).resolve_right hprod_pos.ne'
  linarith

private lemma y_pos_of_mem (N q r : ℕ) (hN : 4 ≤ N) (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≤ r) (hprod : q * r < N) :
    0 < 1 - Real.cos (Real.pi * (1 - |Real.log (r : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hlog_q_pos : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq.one_lt)
  have hlog_N_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog_le : Real.log (q : ℝ) ≤ Real.log (r : ℝ) :=
    Real.log_le_log hq_pos (by exact_mod_cast hqr)
  have habs : |Real.log (r : ℝ) - Real.log (q : ℝ)| = Real.log (r : ℝ) - Real.log (q : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr hlog_le)
  have hr_lt_N : r < N := by
    have hq2 : 2 ≤ q := hq.two_le
    have : 1 * r < q * r := Nat.mul_lt_mul_of_pos_right (by omega) hr.pos
    omega
  have hlog_r_lt_N : Real.log (r : ℝ) < Real.log (N : ℝ) :=
    Real.log_lt_log hr_pos (by exact_mod_cast hr_lt_N)
  have hdiv_nonneg : 0 ≤ |Real.log (r : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ) :=
    div_nonneg (abs_nonneg _) hlog_N_pos.le
  have hdiv_lt_one : |Real.log (r : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ) < 1 := by
    rw [div_lt_one hlog_N_pos, habs]
    linarith
  have hx_pos : 0 < Real.pi * (1 - |Real.log (r : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ)) :=
    mul_pos Real.pi_pos (by linarith)
  have hx_le_pi : Real.pi * (1 - |Real.log (r : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ)) ≤ Real.pi := by
    calc Real.pi * (1 - |Real.log (r : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ))
        ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
      _ = Real.pi := mul_one Real.pi
  have hcos_lt :
      Real.cos (Real.pi * (1 - |Real.log (r : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ))) < 1 := by
    have h := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hx_pos.le, hx_le_pi⟩ hx_pos
    simpa only [Real.cos_zero] using h
  linarith

theorem Conjectures.Goldbach.ExplorepBRatioPoleInterpolation : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
    let G : ℝ := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card : ℝ)
    let x : ℕ × ℕ → ℝ := fun a => Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
    let y : ℕ × ℕ → ℝ := fun a => 1 - Real.cos (x a)
    let R : ℝ → ℝ := fun t => G + ∑ a ∈ S, (1 + t * y a)⁻¹
    ∀ w : ℕ × ℕ → ℝ, ∀ c : ℝ, ∀ T : Finset ℝ, S.card < T.card → (∀ t ∈ T, 0 ≤ t) →
      (∀ t ∈ T, R t = c + ∑ a ∈ S, w a / (1 + t * y a)) → c = G) := by
  classical
  intro N hN _ S G x y R w c T hcard hT heq
  refine pole_interp_abstract S y w G c T ?_ hcard hT heq
  intro a ha
  have hmem := (Finset.mem_filter.mp ha).2
  exact y_pos_of_mem N a.1 a.2 hN hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2.1
