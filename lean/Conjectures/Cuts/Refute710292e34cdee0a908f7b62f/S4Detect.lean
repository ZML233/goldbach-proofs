import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Series
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

lemma y_le_one {K n : ℕ} (hk : 2 ≤ K) (hn : 0 < n) : y K n ≤ 1 ↔ n ≤ K := by
  have hp : 1 < (K:ℝ) := by exact_mod_cast hk
  rw [y,h,div_le_one (Real.log_pos hp),Real.log_le_log_iff (by positivity) (by positivity)]
  exact Nat.cast_le

lemma transform_finite {K : ℕ} (hk : 2 ≤ K) (x : X K) (φ : ℝ → ℂ)
    (hf : ∀ v : ℝ, 1 < v → φ v = 0) :
    HasSum (fun m : Smooth K => SM4.a K x m * φ (y K m))
      (∑ n ∈ Icc 1 K, SM4.a K x n * φ (y K n)) := by
  let g := fun n => SM4.a K x n * φ (y K n)
  have hz (n : ℕ) (hn : n ∉ Icc 1 K) : g n = 0 := by
    by_cases hn0 : n = 0
    · simp [g,SM4.a,hn0]
    have ho : 1 < y K n := lt_of_not_ge fun h' =>
      hn (mem_Icc.mpr ⟨by omega,(y_le_one hk (by omega : 0 < n)).mp h'⟩)
    simp [g,hf _ ho]
  have hs : Function.support g ⊆ Smooth K := by
    intro n hn
    have hn' : n ∈ Icc 1 K := Classical.byContradiction fun h => hn (hz n h)
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn'
    exact Nat.mem_smoothNumbers_of_lt h1 (by omega)
  exact (hasSum_subtype_iff_of_support_subset hs).mpr (hasSum_sum_of_ne_finset_zero hz)

lemma eval_first {K : ℕ} (hk : 2 ≤ K) (x : X K) (z : ℂ) {k : ℝ → ℂ}
    (hi : Integrable k)
    (hf : ∀ r : ℝ, transform k r =
      if r ≤ 1 then Complex.exp (Complex.I*z*(1-(r:ℂ))) - 1 else 0) :
    H K x z - sumF K x = ∫ u, k u * prodL K x (line u) := by
  have hh := transform_finite hk x (transform k) (fun v hv => by
    rw [hf,ite_eq_right (not_le.mpr hv)])
  refine Eq.trans ?_ (hh.unique (series_transform hk x hi).2)
  rw [H,sumF,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  rw [hf,ite_eq_left ((y_le_one hk h1).mpr h2)]
  ring

lemma eval_indicator {s : ℂ} (_hs : 2 ≤ s.re) {v : ℝ} (hv : 0 ≤ v) :
    s * (∫ t in Set.Icc (0:ℝ) (1/4), if v ≤ t then Complex.exp (-s*(t:ℂ)) else 0)
      = Complex.exp (-s*(v:ℂ)) - Complex.exp (-s*((max (1/4:ℝ) v:ℝ):ℂ)) := by
  by_cases h : v ≤ 1/4
  · rw [max_eq_left h]
    have he : (∫ t in Set.Icc (0:ℝ) (1/4), if v ≤ t then Complex.exp (-s*(t:ℂ)) else 0)
        = ∫ t in v..(1/4:ℝ), Complex.exp (-s*(t:ℂ)) := by
      rw [intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc]
      change (∫ t in Set.Icc (0:ℝ) (1/4),
        (Set.Ici v).indicator (fun t : ℝ => Complex.exp (-s*(t:ℂ))) t) = _
      have hset : Set.Ici v ∩ Set.Icc (0:ℝ) (1/4) = Set.Icc v (1/4) := by
        ext t
        simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Icc]
        exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hv.trans h.1,h.2⟩⟩
      rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,hset]
    rw [he,← intervalIntegral.integral_const_mul]
    have hd (t : ℝ) : HasDerivAt (fun r : ℝ => -Complex.exp (-s*(r:ℂ)))
        (s * Complex.exp (-s*(t:ℂ))) t := by
      convert ((Complex.ofRealCLM.hasDerivAt.const_mul (-s)).cexp.neg) using 1
      · rfl
      · simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous (fun t : ℝ => s * Complex.exp (-s*(t:ℂ)))).intervalIntegrable _ _)]
    ring
  · rw [max_eq_right (not_le.mp h).le,sub_self]
    have he : (∫ t in Set.Icc (0:ℝ) (1/4), if v ≤ t then Complex.exp (-s*(t:ℂ)) else 0)
        = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ite_eq_right (fun he => h (he.trans ht.2))
    rw [he,mul_zero]

lemma eval_test {K : ℕ} (hk : 2 ≤ K) (x : X K) {s : ℂ} (hs : 2 ≤ s.re) :
    s * test K x s = ∑ n ∈ Icc 1 K, SM4.a K x n *
      (Complex.exp (-s*(y K n:ℂ)) - Complex.exp (-s*((max (1/4:ℝ) (y K n):ℝ):ℂ))) := by
  let w := fun n (t : ℝ) => if y K n ≤ t then Complex.exp (-s*(t:ℂ)) else 0
  let I := Set.Icc (0:ℝ) (1/4)
  have hi (n : ℕ) : IntegrableOn (w n) I := by
    have hi : IntegrableOn (fun t : ℝ => Complex.exp (-s*(t:ℂ))) I :=
      (by fun_prop : Continuous (fun t : ℝ => Complex.exp (-s*(t:ℂ)))).integrableOn_Icc
    exact hi.indicator (measurableSet_Ici (a := y K n))
  have ht : test K x s = ∫ t in I, ∑ n ∈ Icc 1 K, SM4.a K x n * w n t := by
    unfold test
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    change Complex.exp (-s*(t:ℂ)) * SM4.pre K x t = ∑ n ∈ Icc 1 K, SM4.a K x n * w n t
    rw [SM4.pre,sum_filter,mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold w
    split <;> ring
  rw [ht,integral_finsetSum _ (fun n _ => (hi n).const_mul _),mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [integral_const_mul,mul_left_comm]
  exact congrArg _ (eval_indicator hs (y_nonneg hk (mem_Icc.mp hn).1))

lemma eval_second {K : ℕ} (hk : 2 ≤ K) (x : X K) {s : ℂ} (hs : 2 ≤ s.re) {k : ℝ → ℂ}
    (hi : Integrable k)
    (hf : ∀ r : ℝ, transform k r = -Complex.exp (-s*((max (1/4:ℝ) r:ℝ):ℂ))) :
    s * test K x s - prodL K x s = ∫ u, k u * prodL K x (line u) := by
  let φ := fun r : ℝ => Complex.exp (-s*(r:ℂ)) - Complex.exp (-s*((max (1/4:ℝ) r:ℝ):ℂ))
  have ht := transform_finite hk x φ (fun v hv => by
    simp only [φ,max_eq_right (by linarith : (1/4:ℝ) ≤ v),sub_self])
  rw [eval_test hk x hs]
  have ht' := ht.sub (prodL_series hk x (s := s) (by linarith)).2
  suffices hh : HasSum (fun m : Smooth K => SM4.a K x m * transform k (y K m))
      ((∑ n ∈ Icc 1 K, SM4.a K x n * φ (y K n)) - prodL K x s) from
    hh.unique (series_transform hk x hi).2
  convert ht' using 1
  ext1 m
  rw [hf,dir_eq]
  unfold φ
  ring
end SM4
end
