import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Defs
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Mult
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

abbrev Smooth (K : ℕ) := Nat.smoothNumbers (K+1)

def dir (K : ℕ) (x : X K) (s : ℂ) : ℕ →* ℂ where
  toFun n := SM4.a K x n * Complex.exp (-s * (y K n:ℂ))
  map_one' := by simp [SM4.a,y,mult_one]
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm,SM4.a]
    by_cases hn : n = 0
    · simp [hn,SM4.a]
    simp only [SM4.a,y,mult_mul K x (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn),
      Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),
      Real.log_mul (by exact_mod_cast hm : (m:ℝ) ≠ 0) (by exact_mod_cast hn : (n:ℝ) ≠ 0),
      Complex.ofReal_mul,add_div,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring

lemma dir_eq (K : ℕ) (x : X K) (s : ℂ) (n : ℕ) :
    dir K x s n = SM4.a K x n * Complex.exp (-s * (y K n:ℂ)) := rfl

lemma y_nonneg {K n : ℕ} (hk : 2 ≤ K) (hn : 1 ≤ n) : 0 ≤ y K n :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hn))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega)))

lemma dir_abs (K : ℕ) (x : X K) (s : ℂ) (n : ℕ) :
    ‖dir K x s n‖ = Real.exp (-s.re * y K n) / Real.sqrt n := by
  rw [dir_eq,SM4.a,norm_mul,norm_div,norm_mult,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_exp]
  simp [Complex.mul_re,div_eq_mul_inv,mul_comm]

lemma prodL_series {K : ℕ} (hk : 2 ≤ K) (x : X K) {s : ℂ} (hs : 0 ≤ s.re) :
    Summable (fun m : Smooth K => ‖dir K x s m‖) ∧
    HasSum (fun m : Smooth K => dir K x s m) (prodL K x s) := by
  have hp : ∀ {p : ℕ}, p.Prime → ‖dir K x s p‖ < 1 := by
    intro p hp
    rw [dir_abs]
    have h1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    have h2 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (y_nonneg hk hp.pos))
    exact (div_lt_one (by positivity)).mpr (h2.trans_lt (by rw [Real.lt_sqrt (by norm_num)]; simpa using h1))
  obtain ⟨ha,hb⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := dir K x s) hp (K+1)
  refine ⟨ha,?_⟩
  convert hb using 1
  unfold prodL
  have he : Nat.primesLE K = Nat.primesBelow (K+1) := rfl
  rw [he]
  refine prod_congr rfl fun p _ => ?_
  rw [dir_eq,SM4.a,fac]
  ring

def line (u : ℝ) : ℂ := 1 + Complex.I*(u:ℂ)

lemma line_re (u : ℝ) : (line u).re = 1 := by simp [line]

def transform (k : ℝ → ℂ) (r : ℝ) := ∫ u, k u * Complex.exp (-line u * (r:ℂ))

lemma transform_norm (k : ℝ → ℂ) (r u : ℝ) :
    ‖k u * Complex.exp (-line u * (r:ℂ))‖ = ‖k u‖ * Real.exp (-r) := by
  rw [norm_mul, Complex.norm_exp]
  simp [Complex.mul_re,line_re]

lemma transform_int {k : ℝ → ℂ} (hi : Integrable k) (r : ℝ) :
    Integrable (fun u => k u * Complex.exp (-line u * (r:ℂ))) := by
  refine (hi.norm.mul_const (Real.exp (-r))).mono' ?_ (Eventually.of_forall fun u =>
    (transform_norm k r u).le)
  have hc : Continuous (fun u => Complex.exp (-line u * (r:ℂ))) := by unfold line; fun_prop
  exact hi.aestronglyMeasurable.mul hc.aestronglyMeasurable

lemma line_one_norm (K : ℕ) (x : X K) (n : ℕ) (u : ℝ) :
    ‖dir K x (line u) n‖ = ‖dir K x 1 n‖ := by
  rw [dir_abs,dir_abs,line_re,Complex.one_re]

lemma dir_int (K : ℕ) (x : X K) {k : ℝ → ℂ} (hi : Integrable k) (n : ℕ) :
    Integrable (fun u => k u * dir K x (line u) n) := by
  convert (transform_int hi (y K n)).const_mul (SM4.a K x n) using 1
  ext1 u
  simp only [dir_eq]
  ring

lemma series_transform {K : ℕ} (hk : 2 ≤ K) (x : X K) {k : ℝ → ℂ} (hi : Integrable k) :
    Integrable (fun u => k u * prodL K x (line u)) ∧
    HasSum (fun m : Smooth K => SM4.a K x m * transform k (y K m))
      (∫ u, k u * prodL K x (line u)) := by
  let g := fun (m : Smooth K) (u : ℝ) => k u * dir K x (line u) m
  have hi' (m : Smooth K) : Integrable (g m) := dir_int K x hi m
  have hg (u : ℝ) : (∑' m, g m u) = k u * prodL K x (line u) :=
    (((prodL_series hk x (s := line u) (by simp [line_re])).2).mul_left (k u)).tsum_eq
  have hs : Summable (fun m => ∫ u, ‖g m u‖) := by
    have hs := (prodL_series hk x (s := 1) (by simp)).1
    convert hs.mul_left (∫ u, ‖k u‖) using 1
    ext1 m
    simp only [g,norm_mul,line_one_norm,integral_mul_const]
  have he (m : Smooth K) : (∫ u, g m u) = SM4.a K x m * transform k (y K m) := by
    rw [transform, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => by simp only [g,dir_eq]; ring)
  have ht : (fun u => k u * prodL K x (line u)) = fun u => ∑' m, g m u := funext
    (fun u => (hg u).symm)
  constructor
  · refine (hi.norm.mul_const (∑' m : Smooth K, ‖dir K x 1 m‖)).mono' ?_ ?_
    · have hm : Measurable (fun u => prodL K x (line u)) := by
        unfold prodL fac line
        fun_prop
      exact hi.aestronglyMeasurable.mul hm.aestronglyMeasurable
    · refine Eventually.of_forall fun u => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hu := prodL_series hk x (s := line u) (by simp [line_re])
      rw [← hu.2.tsum_eq]
      simpa only [line_one_norm] using norm_tsum_le_tsum_norm hu.1
  rw [ht]
  simp_rw [← he]
  exact hasSum_integral_of_summable_integral_norm hi' hs
end SM4
end
