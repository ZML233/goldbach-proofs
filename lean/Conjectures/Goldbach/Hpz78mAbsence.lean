import Mathlib

open scoped BigOperators

namespace Hpz78mAbsenceAux

noncomputable def A (x : ℝ) : ℝ := -x / (1 - x) - Real.log (1 - x)
noncomputable def G (x : ℝ) : ℝ := Real.log (1 - x) / x

lemma A_hasDerivAt (x : ℝ) (hx : x ≠ 1) :
    HasDerivAt A (-x / (1 - x) ^ 2) x := by
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hden : HasDerivAt (fun w : ℝ => 1 - w) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    change HasDerivAt (fun w : ℝ => 1 - w) (0 - 1) x at h
    convert h using 1
    ring
  have hquot : HasDerivAt (fun w : ℝ => -w / (1 - w)) ((-1) / (1 - x) ^ 2) x := by
    have h1 : HasDerivAt (fun w : ℝ => -w) (-1) x := by
      have h := (hasDerivAt_id x).neg
      change HasDerivAt (fun w : ℝ => -w) (-1) x at h
      exact h
    have h := h1.div hden hx1
    convert h using 1
    field_simp [hx1]
    ring
  have hlog : HasDerivAt (fun w : ℝ => Real.log (1 - w)) ((-1) / (1 - x)) x := by
    have h := hden.log hx1
    simpa only [Pi.neg_apply, neg_div] using h
  have h := hquot.sub hlog
  unfold A
  convert h using 1
  field_simp [hx1]
  ring

lemma A_continuousOn : ContinuousOn A (Set.Ioo (0 : ℝ) 1) := by
  intro x hx
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have hden : ContinuousAt (fun y : ℝ => 1 - y) x := by
    fun_prop
  have hquot : ContinuousAt (fun y : ℝ => -y / (1 - y)) x :=
    continuousAt_neg.div hden hx1
  have hlog : ContinuousAt (fun y : ℝ => Real.log (1 - y)) x :=
    (Real.continuousAt_log hx1).comp' hden
  unfold A
  exact (hquot.sub hlog).continuousWithinAt

lemma log_one_add_quad (t : ℝ) (ht : 0 < t) :
    t - t ^ 2 / 2 < Real.log (1 + t) := by
  by_cases h2 : t ≤ 2
  · have hlower : 2 * t / (t + 2) < Real.log (1 + t) := Real.lt_log_one_add_of_pos ht
    have hcmp : t - t ^ 2 / 2 < 2 * t / (t + 2) := by
      have ht2 : 0 < t + 2 := by linarith
      rw [show t - t ^ 2 / 2 = (t * (2 - t)) / 2 by ring]
      field_simp [ht2.ne', show (2 : ℝ) ≠ 0 by norm_num]
      nlinarith [pow_pos ht 3]
    exact hcmp.trans hlower
  · have hgt2 : 2 < t := lt_of_not_ge h2
    have hpos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
    have hneg : t - t ^ 2 / 2 < 0 := by nlinarith
    linarith

lemma A_eq_log (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    A x = Real.log (1 + x / (1 - x)) - x / (1 - x) := by
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  unfold A
  have hinv : 1 + x / (1 - x) = (1 - x)⁻¹ := by
    field_simp [hx1.ne']
    ring
  rw [hinv, Real.log_inv]
  field_simp [hx1.ne']
  ring

lemma second_deriv_neg_aux (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    -x ^ 2 / (1 - x) ^ 2 - 2 * A x < 0 := by
  let t := x / (1 - x)
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have ht : 0 < t := div_pos hx.1 hx1
  have hAlog := A_eq_log x hx
  have hsq : x ^ 2 / (1 - x) ^ 2 = t ^ 2 := by
    unfold t
    field_simp [hx1.ne']
  have hlog := log_one_add_quad t ht
  have hAlog' : A x = Real.log (1 + t) - t := by simpa [t] using hAlog
  rw [neg_div]
  rw [hsq, hAlog']
  linarith

lemma G_deriv_eq (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv G x = A x / x ^ 2 := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : (1 - x) ≠ 0 := by linarith [hx.2]
  have hnum : HasDerivAt (fun w : ℝ => Real.log (1 - w)) ((-1) / (1 - x)) x := by
    have hsub : HasDerivAt (fun w : ℝ => 1 - w) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      change HasDerivAt (fun w : ℝ => 1 - w) (0 - 1) x at h
      convert h using 1
      ring
    have h := hsub.log hx1
    simpa only [Pi.neg_apply, neg_div] using h
  have hden : HasDerivAt (fun w : ℝ => w) (1 : ℝ) x := hasDerivAt_id x
  have h := hnum.div hden hx0
  change HasDerivAt G (((-1) / (1 - x) * x - Real.log (1 - x) * 1) / x ^ 2) x at h
  rw [h.deriv]
  congr 1
  unfold A
  field_simp [hx0, hx1]

lemma G_second_deriv_eq (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv G) x = (-x ^ 2 / (1 - x) ^ 2 - 2 * A x) / x ^ 3 := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds x := Ioo_mem_nhds hx.1 hx.2
  have hev : deriv G =ᶠ[nhds x] fun y : ℝ => A y / y ^ 2 := by
    filter_upwards [hmem] with y hy
    exact G_deriv_eq y hy
  rw [hev.deriv_eq]
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : (1 - x) ≠ 0 := by linarith [hx.2]
  have hA := A_hasDerivAt x (by linarith [hx.2])
  have hden : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have h := hA.div hden (by positivity)
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  change HasDerivAt (fun y : ℝ => A y / y ^ 2)
    ((-x / (1 - x) ^ 2 * x ^ 2 - A x * (2 * x)) / (x ^ 2) ^ 2) x at h
  rw [h.deriv]
  field_simp [hx0, hx1, hx2]

lemma continuous_G : ContinuousOn G (Set.Ioo (0 : ℝ) 1) := by
  intros x hx
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have hden : ContinuousAt (fun y : ℝ => 1 - y) x := by
    fun_prop
  have h1 : ContinuousAt (fun y : ℝ => Real.log (1 - y)) x := by
    exact (Real.continuousAt_log hx1).comp' hden
  have h2 : ContinuousAt (fun y : ℝ => y) x := continuousAt_id
  exact (h1.div h2 hx0).continuousWithinAt

lemma G_strictConcave : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) G := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioo (0 : ℝ) 1) continuous_G
  intro x hx
  change deriv (deriv G) x < 0
  rw [G_second_deriv_eq x hx]
  apply div_neg_of_neg_of_pos
  · exact second_deriv_neg_aux x hx
  · exact pow_pos hx.1 3

lemma deriv_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (z : ℝ) :
    deriv (fun w : ℝ => ∏ i, (1 + p i * (w - 1))) z =
      ∑ i, (∏ j ∈ (Finset.univ : Finset ι).erase i, (1 + p j * (z - 1))) * p i := by
  let A : ι → ℝ → ℝ := fun i w => 1 + p i * (w - 1)
  have hf : ∀ i ∈ (Finset.univ : Finset ι), HasDerivAt (A i) (p i) z := by
    intro i hi
    have hsub : HasDerivAt (fun w : ℝ => w - 1) 1 z :=
      (hasDerivAt_id z).sub_const 1
    have hmul : HasDerivAt (fun w : ℝ => p i * (w - 1)) (p i) z := by
      convert hsub.const_mul (p i) using 1
      ring
    have hadd : HasDerivAt (fun w : ℝ => 1 + p i * (w - 1)) (p i) z :=
      hmul.const_add 1
    simpa only [A] using hadd
  have hh := HasDerivAt.fun_finsetProd hf
  simpa [A, smul_eq_mul] using hh.deriv

lemma deriv2_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    deriv (fun z : ℝ => deriv (fun w : ℝ => ∏ i, (1 + p i * (w - 1))) z) 1 =
      (∑ i, p i) ^ 2 - ∑ i, (p i) ^ 2 := by
  have hfun : (fun z : ℝ => deriv (fun w : ℝ => ∏ i, (1 + p i * (w - 1))) z) =
      fun z : ℝ => ∑ i, (∏ j ∈ (Finset.univ : Finset ι).erase i,
        (1 + p j * (z - 1))) * p i := by
    funext z
    exact deriv_prod p z
  rw [hfun]
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun z : ℝ => (∏ j ∈ (Finset.univ : Finset ι).erase i,
        (1 + p j * (z - 1))) * p i)
        ((∑ j ∈ (Finset.univ : Finset ι).erase i,
          (∏ k ∈ ((Finset.univ : Finset ι).erase i).erase j,
            (1 + p k * (1 - 1))) * p j) * p i) 1 := by
    intro i hi
    let B : ι → ℝ → ℝ := fun j z => 1 + p j * (z - 1)
    have hf : ∀ j ∈ (Finset.univ : Finset ι).erase i, HasDerivAt (B j) (p j) 1 := by
      intro j hj
      have hsub : HasDerivAt (fun w : ℝ => w - 1) 1 1 :=
        (hasDerivAt_id (1 : ℝ)).sub_const 1
      have hmul : HasDerivAt (fun w : ℝ => p j * (w - 1)) (p j) 1 := by
        convert hsub.const_mul (p j) using 1
        ring
      have hadd : HasDerivAt (fun w : ℝ => 1 + p j * (w - 1)) (p j) 1 :=
        hmul.const_add 1
      simpa only [B] using hadd
    have hprod := HasDerivAt.fun_finsetProd hf
    have hmul := hprod.mul_const (p i)
    simpa [B, smul_eq_mul] using hmul
  have hsum := HasDerivAt.fun_sum hterm
  have hd := hsum.deriv
  rw [hd]
  simp only [sub_self, mul_zero, add_zero, Finset.prod_const, one_pow]
  rw [sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ x)]
  simp only [one_mul]
  rw [sub_mul, Finset.sum_mul, Finset.mul_sum]
  ring_nf
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  ring

lemma deriv_powSum (U : Finset ℕ) (f : ℕ → ℕ) (z : ℝ) :
    deriv (fun w : ℝ => ∑ i ∈ U, w ^ f i) z =
      ∑ i ∈ U, (f i : ℝ) * z ^ (f i - 1) := by
  have hpow : ∀ i ∈ U, HasDerivAt (fun w : ℝ => w ^ f i)
      ((f i : ℝ) * z ^ (f i - 1)) z := by
    intro i hi
    exact hasDerivAt_pow (f i) z
  exact (HasDerivAt.fun_sum hpow).deriv

lemma deriv2_powSum (U : Finset ℕ) (f : ℕ → ℕ) (z : ℝ) :
    deriv (fun w : ℝ => deriv (fun y : ℝ => ∑ i ∈ U, y ^ f i) w) z =
      ∑ i ∈ U, ((f i : ℝ) * ((f i - 1 : ℕ) : ℝ) * z ^ ((f i - 1) - 1)) := by
  have hfun : (fun w : ℝ => deriv (fun y : ℝ => ∑ i ∈ U, y ^ f i) w) =
      fun w : ℝ => ∑ i ∈ U, (f i : ℝ) * w ^ (f i - 1) := by
    funext w
    exact deriv_powSum U f w
  rw [hfun]
  have hterm : ∀ i ∈ U, HasDerivAt (fun w : ℝ => (f i : ℝ) * w ^ (f i - 1))
      ((f i : ℝ) * (((f i - 1 : ℕ) : ℝ) * z ^ ((f i - 1) - 1))) z := by
    intro i hi
    exact (hasDerivAt_pow (f i - 1) z).const_mul (f i : ℝ)
  have hsum := HasDerivAt.fun_sum hterm
  simpa only [mul_assoc] using hsum.deriv

lemma deriv_sum_div (U : Finset ℕ) (f : ℕ → ℕ) (z : ℝ) :
    deriv (fun w : ℝ => (∑ i ∈ U, w ^ f i) / (U.card : ℝ)) z =
      (∑ i ∈ U, (f i : ℝ) * z ^ (f i - 1)) / (U.card : ℝ) := by
  have hpow : ∀ i ∈ U, HasDerivAt (fun w : ℝ => w ^ f i)
      ((f i : ℝ) * z ^ (f i - 1)) z := by
    intro i hi
    exact hasDerivAt_pow (f i) z
  exact ((HasDerivAt.fun_sum hpow).div_const (U.card : ℝ)).deriv

lemma deriv2_sum_div (U : Finset ℕ) (f : ℕ → ℕ) (z : ℝ) :
    deriv (fun w : ℝ => deriv (fun y : ℝ => (∑ i ∈ U, y ^ f i) / (U.card : ℝ)) w) z =
      (∑ i ∈ U, (f i : ℝ) * ((f i - 1 : ℕ) : ℝ) * z ^ ((f i - 1) - 1)) /
        (U.card : ℝ) := by
  have hfun : (fun w : ℝ => deriv (fun y : ℝ => (∑ i ∈ U, y ^ f i) / (U.card : ℝ)) w) =
      fun w : ℝ => (∑ i ∈ U, (f i : ℝ) * w ^ (f i - 1)) / (U.card : ℝ) := by
    funext w
    exact deriv_sum_div U f w
  rw [hfun]
  have hterm : ∀ i ∈ U, HasDerivAt (fun w : ℝ => (f i : ℝ) * w ^ (f i - 1))
      ((f i : ℝ) * (((f i - 1 : ℕ) : ℝ) * z ^ ((f i - 1) - 1))) z := by
    intro i hi
    exact (hasDerivAt_pow (f i - 1) z).const_mul (f i : ℝ)
  have hsum := (HasDerivAt.fun_sum hterm).div_const (U.card : ℝ)
  simpa only [mul_assoc] using hsum.deriv

lemma deriv_prod_at_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    deriv (fun z : ℝ => ∏ i, (1 + p i * (z - 1))) 1 = ∑ i, p i := by
  rw [deriv_prod p 1]
  simp

lemma falling_eq_sq_sub (k : ℕ) :
    (k : ℝ) * ((k - 1 : ℕ) : ℝ) = (k : ℝ) ^ 2 - (k : ℝ) := by
  by_cases hk : k = 0
  · simp [hk]
  · have hpos : 0 < k := Nat.pos_of_ne_zero hk
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ k by omega)]
      norm_num
    rw [hk1]
    ring

end Hpz78mAbsenceAux

open Hpz78mAbsenceAux

theorem Conjectures.Goldbach.Hpz78mAbsence : (by
  classical
  exact
    ∀ (U : Finset ℕ) (f : ℕ → ℕ) (n : ℕ) (p : Fin n → ℝ),
      U.Nonempty → (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      let G := fun z : ℝ => (∑ i ∈ U, z^(f i)) / (U.card:ℝ)
      (∀ z : ℝ, G z = ∏ i, (1 + p i*(z-1))) →
      let m := (∑ i ∈ U, (f i:ℝ)) / (U.card:ℝ)
      let V := (∑ i ∈ U, ((f i:ℝ)-m)^2) / (U.card:ℝ)
      let d := 1-V/m
      0 < m → 0 < G 0 →
      0 < d ∧ d < 1 ∧ d*Real.log (G 0) ≤ m*Real.log (1-d) ∧
        ((d*Real.log (G 0) = m*Real.log (1-d)) ↔
          (∃ k : ℕ, 0 < k ∧ ∀ z : ℝ, G z = (1 + d*(z-1))^k))) := by
  classical
  intro U f n p hU hp Gfunc hequal m_val V_val d_val hm hGzero
  have hNpos : 0 < U.card := Finset.card_pos.mpr hU
  have hN : (U.card : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hfun : Gfunc = fun z : ℝ => ∏ i : Fin n, (1 + p i * (z - 1)) := by
    funext z
    exact hequal z
  have hd1 := congrArg (fun q : ℝ → ℝ => deriv q 1) hfun
  rw [deriv_sum_div, deriv_prod_at_one] at hd1
  simp only [one_pow, mul_one] at hd1
  have hmean : m_val = ∑ i : Fin n, p i := by
    simpa only [m_val, Finset.sum_div] using hd1
  have h2fun : (fun z : ℝ => deriv Gfunc z) =
      fun z : ℝ => deriv (fun w : ℝ => ∏ i : Fin n, (1 + p i * (w - 1))) z := by
    funext z
    rw [hfun]
  have hd2 := congrArg (fun q : ℝ → ℝ => deriv q 1) h2fun
  rw [deriv2_sum_div, deriv2_prod] at hd2
  simp only [one_pow, mul_one] at hd2
  have hfall : (∑ i ∈ U, (f i : ℝ) * ((f i - 1 : ℕ) : ℝ)) =
      (∑ i ∈ U, (f i : ℝ) ^ 2) - ∑ i ∈ U, (f i : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact falling_eq_sq_sub (f i)
  rw [hfall] at hd2
  have hsum_p : (∑ i : Fin n, p i) = m_val := hmean.symm
  have hsum_p_sq : (∑ i : Fin n, (p i) ^ 2) =
      m_val ^ 2 - ((∑ i ∈ U, (f i : ℝ) ^ 2) - ∑ i ∈ U, (f i : ℝ)) / (U.card : ℝ) := by
    rw [hsum_p] at hd2
    linarith
  have hs1 : (∑ i ∈ U, (f i : ℝ)) = m_val * (U.card : ℝ) := by
    simp only [m_val]
    field_simp [hN]
  have hV : V_val = ((∑ i ∈ U, (f i : ℝ) ^ 2) / (U.card : ℝ)) - m_val ^ 2 := by
    simp only [V_val]
    have hsqsum : (∑ i ∈ U, ((f i : ℝ) - m_val) ^ 2) =
        (∑ i ∈ U, (f i : ℝ) ^ 2) - 2 * m_val * (∑ i ∈ U, (f i : ℝ)) +
          (U.card : ℝ) * m_val ^ 2 := by
      calc
        (∑ i ∈ U, ((f i : ℝ) - m_val) ^ 2) =
            ∑ i ∈ U, ((f i : ℝ) ^ 2 - 2 * m_val * (f i : ℝ) + m_val ^ 2) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = (∑ i ∈ U, (f i : ℝ) ^ 2) -
              ∑ i ∈ U, (2 * m_val * (f i : ℝ)) +
              ∑ i ∈ U, m_val ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by
              rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hsqsum, hs1]
    field_simp [hN]
    ring
  have hP2 : (∑ i : Fin n, (p i) ^ 2) = m_val - V_val := by
    have hquot : ((∑ i ∈ U, (f i : ℝ) ^ 2) - ∑ i ∈ U, (f i : ℝ)) /
        (U.card : ℝ) = (∑ i ∈ U, (f i : ℝ) ^ 2) / (U.card : ℝ) - m_val := by
      rw [hs1]
      field_simp [hN]
    rw [hV, hsum_p_sq, hquot]
    ring
  have hd_eq : d_val = (∑ i : Fin n, (p i) ^ 2) / m_val := by
    rw [hP2]
    simp only [d_val, V_val]
    field_simp [ne_of_gt hm]
  have hzero_eq : Gfunc 0 = ∏ i : Fin n, (1 - p i) := by
    calc
      Gfunc 0 = ∏ i : Fin n, (1 + p i * (0 - 1)) := hequal 0
      _ = ∏ i : Fin n, (1 - p i) := by
        apply Finset.prod_congr rfl
        intro i hi
        ring
  have hprod_ne : (∏ i : Fin n, (1 - p i)) ≠ 0 := by
    rw [← hzero_eq]
    exact ne_of_gt hGzero
  have hfactor_ne : ∀ i : Fin n, 1 - p i ≠ 0 := by
    intro i
    exact (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  have hp_lt_one : ∀ i : Fin n, p i < 1 := by
    intro i
    have hnonneg : 0 ≤ 1 - p i := sub_nonneg.mpr (hp i).2
    have hne : 0 ≠ 1 - p i := Ne.symm (hfactor_ne i)
    have hpos : 0 < 1 - p i := lt_of_le_of_ne hnonneg hne
    linarith
  have hsome : ∃ i : Fin n, 0 < p i := by
    by_contra hnone
    push Not at hnone
    have hpzero : ∀ i : Fin n, p i = 0 := by
      intro i
      exact le_antisymm (hnone i) (hp i).1
    have hsumzero : m_val = 0 := by
      rw [hmean]
      simp [hpzero]
    linarith
  have hsum_sq_pos : 0 < ∑ i : Fin n, (p i) ^ 2 := by
    apply Finset.sum_pos'
    · intro i hi
      exact sq_nonneg (p i)
    · rcases hsome with ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ i, pow_pos hi 2⟩
  have hdiff_pos : 0 < m_val - ∑ i : Fin n, (p i) ^ 2 := by
    rw [← hsum_p, ← Finset.sum_sub_distrib]
    apply Finset.sum_pos'
    · intro i hi
      have hi_eq : p i - (p i) ^ 2 = p i * (1 - p i) := by ring
      rw [hi_eq]
      exact mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2)
    · rcases hsome with ⟨i, hi⟩
      refine ⟨i, Finset.mem_univ i, ?_⟩
      have hi_eq : p i - (p i) ^ 2 = p i * (1 - p i) := by ring
      rw [hi_eq]
      exact mul_pos hi (sub_pos.mpr (hp_lt_one i))
  have hd_pos : 0 < d_val := by
    rw [hd_eq]
    exact div_pos hsum_sq_pos hm
  have hd_lt_one : d_val < 1 := by
    have hlt : (∑ i : Fin n, (p i) ^ 2) < m_val := by linarith
    rw [hd_eq]
    exact (div_lt_one hm).mpr hlt
  let S : Finset (Fin n) := Finset.univ.filter (fun i => p i ≠ 0)
  have hS_nonempty : S.Nonempty := by
    rcases hsome with ⟨i, hi⟩
    exact ⟨i, by simp [S, ne_of_gt hi]⟩
  have hS_mem : ∀ i ∈ S, p i ≠ 0 := by
    intro i hi
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  have hS_pos : ∀ i ∈ S, 0 < p i := by
    intro i hi
    exact lt_of_le_of_ne (hp i).1 (Ne.symm (hS_mem i hi))
  let w : Fin n → ℝ := fun i => p i / m_val
  have hw_pos : ∀ i ∈ S, 0 < w i := by
    intro i hi
    exact div_pos (hS_pos i hi) hm
  have hsum_S : ∑ i ∈ S, p i = m_val := by
    calc
      ∑ i ∈ S, p i = ∑ i : Fin n, p i := by
        simpa only [S] using
          (Finset.sum_filter_ne_zero (s := (Finset.univ : Finset (Fin n))) (f := p))
      _ = m_val := hsum_p
  have hsum_Ssq : ∑ i ∈ S, (p i) ^ 2 = ∑ i : Fin n, (p i) ^ 2 := by
    rw [← Finset.sum_filter_ne_zero
      (s := (Finset.univ : Finset (Fin n))) (f := fun i : Fin n => (p i) ^ 2)]
    apply Finset.sum_congr
    · ext i
      simp [S]
    · intro i hi
      rfl
  have hw_sum : ∑ i ∈ S, w i = 1 := by
    calc
      ∑ i ∈ S, w i = (∑ i ∈ S, p i) / m_val := by
        simp only [w]
        rw [Finset.sum_div]
      _ = m_val / m_val := by rw [hsum_S]
      _ = 1 := div_self (ne_of_gt hm)
  have hw_point : ∑ i ∈ S, w i • p i = d_val := by
    calc
      ∑ i ∈ S, w i • p i = ∑ i ∈ S, (p i) ^ 2 / m_val := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [w, smul_eq_mul]
        ring
      _ = (∑ i ∈ S, (p i) ^ 2) / m_val := by rw [Finset.sum_div]
      _ = (∑ i : Fin n, (p i) ^ 2) / m_val := by rw [hsum_Ssq]
      _ = d_val := hd_eq.symm
  have hnotS_zero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ S → p i = 0 := by
    intro i hi hnot
    by_contra hne
    exact hnot (by simp [S, hne])
  have hlogP : Real.log (Gfunc 0) = ∑ i ∈ S, p i * G (p i) := by
    calc
      Real.log (Gfunc 0) = Real.log (∏ i : Fin n, (1 - p i)) := by rw [hzero_eq]
      _ = ∑ i : Fin n, Real.log (1 - p i) := by
        rw [Real.log_prod]
        intro i hi
        exact hfactor_ne i
      _ = ∑ i ∈ S, Real.log (1 - p i) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i hi hnot
        rw [hnotS_zero i hi hnot]
        simp
      _ = ∑ i ∈ S, p i * G (p i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hpi : p i ≠ 0 := hS_mem i hi
        simp only [G]
        field_simp [hpi]
  have hmem : ∀ i ∈ S, p i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i hi
    exact ⟨hS_pos i hi, hp_lt_one i⟩
  have hw_nonneg : ∀ i ∈ S, 0 ≤ w i := by
    intro i hi
    exact le_of_lt (hw_pos i hi)
  have hJensen : ∑ i ∈ S, w i • G (p i) ≤ G (∑ i ∈ S, w i • p i) :=
    G_strictConcave.concaveOn.le_map_sum hw_nonneg hw_sum hmem
  rw [hw_point] at hJensen
  have hlog_div_eq : Real.log (Gfunc 0) / m_val = ∑ i ∈ S, w i • G (p i) := by
    calc
      Real.log (Gfunc 0) / m_val = (∑ i ∈ S, p i * G (p i)) / m_val := by rw [hlogP]
      _ = ∑ i ∈ S, (p i * G (p i)) / m_val := by rw [Finset.sum_div]
      _ = ∑ i ∈ S, w i • G (p i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [w, smul_eq_mul]
        ring
  have hlog_div_le : Real.log (Gfunc 0) / m_val ≤ G d_val := by
    rw [hlog_div_eq]
    exact hJensen
  have hlog_le : Real.log (Gfunc 0) ≤ m_val * (Real.log (1 - d_val) / d_val) := by
    have h := (div_le_iff₀ hm).mp hlog_div_le
    simpa only [G, mul_comm] using h
  have hmain_le : d_val * Real.log (Gfunc 0) ≤ m_val * Real.log (1 - d_val) := by
    have h := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hd_pos)
    have hcalc : d_val * (m_val * (Real.log (1 - d_val) / d_val)) =
        m_val * Real.log (1 - d_val) := by
      field_simp [ne_of_gt hd_pos]
    rwa [hcalc] at h
  have hd_G : d_val * G d_val = Real.log (1 - d_val) := by
    simp only [G]
    field_simp [ne_of_gt hd_pos]
  have heq_iff_log :
      d_val * Real.log (Gfunc 0) = m_val * Real.log (1 - d_val) ↔
        Real.log (Gfunc 0) = m_val * G d_val := by
    constructor
    · intro h
      rw [← hd_G] at h
      apply mul_left_cancel₀ (ne_of_gt hd_pos)
      linarith
    · intro h
      rw [← hd_G, h]
      ring
  have hJensen_iff :
      Real.log (Gfunc 0) = m_val * G d_val ↔
        ∀ j ∈ S, ∀ k ∈ S, p j = p k := by
    constructor
    · intro hlogeq
      have hsum_eq : ∑ i ∈ S, w i • G (p i) = G d_val := by
        calc
          ∑ i ∈ S, w i • G (p i) = Real.log (Gfunc 0) / m_val := hlog_div_eq.symm
          _ = (m_val * G d_val) / m_val := by rw [hlogeq]
          _ = G d_val := by field_simp [ne_of_gt hm]
      exact (G_strictConcave.map_sum_eq_iff_of_pos hw_pos hw_sum hmem).mp (by
        rw [hw_point]
        exact hsum_eq.symm)
    · intro hall
      have hmap := (G_strictConcave.map_sum_eq_iff_of_pos hw_pos hw_sum hmem).mpr hall
      rw [hw_point] at hmap
      have hsum_eq : ∑ i ∈ S, w i • G (p i) = G d_val := hmap.symm
      calc
        Real.log (Gfunc 0) = (Real.log (Gfunc 0) / m_val) * m_val := by
          field_simp [ne_of_gt hm]
        _ = (∑ i ∈ S, w i • G (p i)) * m_val := by rw [hlog_div_eq]
        _ = G d_val * m_val := by rw [hsum_eq]
        _ = m_val * G d_val := by ring
  have hconst_to_pow :
      (∀ j ∈ S, ∀ k ∈ S, p j = p k) →
        ∃ k : ℕ, 0 < k ∧ ∀ z : ℝ,
          Gfunc z = (1 + d_val * (z - 1)) ^ k := by
    intro hall
    have hS_card_pos : 0 < S.card := Finset.card_pos.mpr hS_nonempty
    have hpd : ∀ i ∈ S, p i = d_val := by
      intro i hi
      rcases hS_nonempty with ⟨i0, hi0⟩
      have hpi : p i = p i0 := hall i hi i0 hi0
      have hsum_const : ∑ j ∈ S, w j • p j = p i0 := by
        calc
          ∑ j ∈ S, w j • p j = ∑ j ∈ S, w j * p i0 := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [smul_eq_mul, hall j hj i0 hi0]
          _ = (∑ j ∈ S, w j) * p i0 := by rw [Finset.sum_mul]
          _ = p i0 := by rw [hw_sum, one_mul]
      have hdi : d_val = p i0 := by
        rw [← hw_point]
        exact hsum_const
      rw [hpi]
      exact hdi.symm
    have hprod_S : ∀ z : ℝ,
        Gfunc z = ∏ i ∈ S, (1 + p i * (z - 1)) := by
      intro z
      calc
        Gfunc z = ∏ i : Fin n, (1 + p i * (z - 1)) := hequal z
        _ = ∏ i ∈ S, (1 + p i * (z - 1)) := by
          symm
          apply Finset.prod_subset (Finset.subset_univ S)
          intro i hi hnot
          rw [hnotS_zero i hi hnot]
          ring
    refine ⟨S.card, hS_card_pos, ?_⟩
    intro z
    calc
      Gfunc z = ∏ i ∈ S, (1 + p i * (z - 1)) := hprod_S z
      _ = ∏ i ∈ S, (1 + d_val * (z - 1)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [hpd i hi]
      _ = (1 + d_val * (z - 1)) ^ S.card := by
        apply Finset.prod_eq_pow_card
        intro i hi
        rfl
  have hpow_to_logeq :
      (∃ k : ℕ, 0 < k ∧ ∀ z : ℝ,
          Gfunc z = (1 + d_val * (z - 1)) ^ k) →
        Real.log (Gfunc 0) = m_val * G d_val := by
    rintro ⟨k, hk, hGpow⟩
    have h0 : Gfunc 0 = (1 - d_val) ^ k := by
      calc
        Gfunc 0 = (1 + d_val * (0 - 1)) ^ k := hGpow 0
        _ = (1 - d_val) ^ k := by
          congr 1
          ring
    have hderG : deriv Gfunc 1 = m_val := by
      rw [hfun, deriv_prod_at_one]
      exact hsum_p
    have hlin : HasDerivAt (fun z : ℝ => 1 + d_val * (z - 1)) d_val 1 := by
      have hsub : HasDerivAt (fun z : ℝ => z - 1) 1 1 :=
        (hasDerivAt_id (1 : ℝ)).sub_const 1
      have hmul : HasDerivAt (fun z : ℝ => d_val * (z - 1)) d_val 1 := by
        convert hsub.const_mul d_val using 1
        ring
      exact hmul.const_add 1
    have hderPow : deriv (fun z : ℝ => (1 + d_val * (z - 1)) ^ k) 1 =
        (k : ℝ) * d_val := by
      have hpow := hlin.fun_pow k
      simpa using hpow.deriv
    have hfun_pow : (fun z : ℝ => (1 + d_val * (z - 1)) ^ k) = Gfunc := by
      funext z
      exact (hGpow z).symm
    have hder_eq := congrArg (fun q : ℝ → ℝ => deriv q 1) hfun_pow
    rw [hderPow, hderG] at hder_eq
    calc
      Real.log (Gfunc 0) = (k : ℝ) * Real.log (1 - d_val) := by
        rw [h0, Real.log_pow]
      _ = (k : ℝ) * (d_val * G d_val) := by rw [hd_G]
      _ = ((k : ℝ) * d_val) * G d_val := by ring
      _ = m_val * G d_val := by rw [hder_eq]
  have heq_iff_pow :
      d_val * Real.log (Gfunc 0) = m_val * Real.log (1 - d_val) ↔
        ∃ k : ℕ, 0 < k ∧ ∀ z : ℝ,
          Gfunc z = (1 + d_val * (z - 1)) ^ k := by
    constructor
    · intro h
      exact hconst_to_pow (hJensen_iff.mp (heq_iff_log.mp h))
    · intro h
      exact heq_iff_log.mpr (hpow_to_logeq h)
  exact ⟨hd_pos, hd_lt_one, hmain_le, heq_iff_pow⟩
