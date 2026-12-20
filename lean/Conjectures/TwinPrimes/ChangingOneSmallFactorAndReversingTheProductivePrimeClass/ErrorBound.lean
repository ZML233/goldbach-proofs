import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Bounds

open Filter Finset Topology
noncomputable section
namespace ProductiveT70


variable {m : ℕ}

lemma err_arith {s x t k L l B D U M : ℝ}
    (hD : 0 < D) (hU : 0 < U) (hM : 0 ≤ M) (hx : 0 ≤ x)
    (hL : 2 ≤ L) (hl : 1 ≤ l) (ht : L ≤ t) (hu : s*k + 1 ≤ U*l^2)
    (hd : x ≤ B * M * L * l^m)
    (hs : 40 * D * U * B * l^(m+2) ≤ L) :
    D * (s * x * t^(-(3:ℝ)) * k + x * t^(-(3:ℝ))) ≤ M / 40 := by
  have ht' : 0 < t := by linarith
  have hpow : t ^ (-(3:ℝ)) = (t^3)⁻¹ := by
    rw [Real.rpow_neg ht'.le]
    congr 1
    simp
  have hbase : L * L ≤ t^3 := by
    have hh : L^2 ≤ t^2 := pow_le_pow_left₀ (by linarith) ht _
    exact (show L*L = L^2 by ring).le.trans (hh.trans
      (pow_le_pow_right₀ (by linarith) (show 2 ≤ 3 by decide)))
  rw [hpow,show D * (s*x*(t^3)⁻¹*k + x*(t^3)⁻¹) =
    (s*k+1) * (D*x) / t^3 by rw [div_eq_mul_inv];ring,div_le_iff₀ (by positivity)]
  calc
    _ ≤ U*l^2 * (D * (B*M*L*l^m)) := mul_le_mul hu
      (mul_le_mul_of_nonneg_left hd hD.le) (by positivity) (by positivity)
    _ = M / 40 * ((40 * D * U * B * l^(m+2)) * L) := by rw [pow_add];ring
    _ ≤ M / 40 * t^3 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hs (by linarith)).trans hbase) (by positivity)

lemma scl_bound (m : ℕ) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ X : ℕ in atTop,
      scl m (lam m (Real.log X)) * Real.log (Real.log (paramX m X)) + 1 ≤
        U * Real.log (Real.log X) ^ 2 := by
  let K := (total m : ℝ) / Real.log 2 + 3
  have hk : 0 < K := by unfold K; positivity
  refine ⟨2*K+1,by positivity,?_⟩
  filter_upwards [par_ll m,(Real.tendsto_log_atTop.comp tend_log_nat).eventually_ge_atTop 1]
    with X hll hs
  let l := Real.log (Real.log X)
  have hl : 1 ≤ l := hs
  have h1 : scl m (lam m (Real.log X)) ≤ K * l := by
    rw [scl,sum_lam]
    change (total m:ℝ) * l / Real.log 2 + 3 ≤ K * l
    rw [mul_div_right_comm,show K = (total m:ℝ) / Real.log 2 + 3 by rfl]
    linarith
  have h2 := mul_le_mul h1 hll.2 hll.1 (by positivity)
  change _ ≤ (2*K+1) * l^2
  change _ ≤ K * l * (2*l) at h2
  nlinarith only [h2,one_le_pow₀ hl (n:=2)]

lemma err_bound {D : ℝ} (hD : 0 < D)
    (hden : ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop,
      paramX m X ≤ B * mass m X * Real.log X * Real.log (Real.log X) ^ m) :
    ∀ᶠ X : ℕ in atTop,
      D * err m (lam m (Real.log X)) (paramX m X) ≤ mass m X / 40 := by
  obtain ⟨B,_,hd⟩ := hden
  obtain ⟨U,hU,hu⟩ := scl_bound m
  filter_upwards [hd,hu,par_log m,
    tend_log_nat.eventually (small_logpow (m+2) (40*D*U*B)),
    tend_log_nat.eventually_ge_atTop 2,(Real.tendsto_log_atTop.comp tend_log_nat).eventually_ge_atTop 1]
    with X hd' hu' ht hs hL hl
  have hx : 0 ≤ paramX m X := (show (0:ℝ) ≤ 2*X by positivity).trans (par_ge m hL)
  exact err_arith hD hU (mass_nonneg m X) hx hL hl ht.1 hu' hd' hs

lemma par_tends (m : ℕ) : Tendsto (paramX m) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tend_log_nat.eventually_ge_atTop 2] with X hL
  exact (show (X:ℝ) ≤ 2*X by linarith [Nat.cast_nonneg (α:=ℝ) X]).trans (par_ge m hL)

lemma raw_use {N : ℤ} (hr : raw m N)
    (hden : ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop,
      paramX m X ≤ B * mass m X * Real.log X * Real.log (Real.log X) ^ m) :
    ∀ᶠ X : ℕ in atTop, ∀ u v : ℕ → ℝ,
      (∀ a ∈ kset m (lam m (Real.log X)), (X:ℝ)/2 ≤ u a ∧ u a ≤ v a ∧ v a ≤ paramX m X) →
      (∑ a ∈ kset m (lam m (Real.log X)),
        (rightRow (paramX m X) N u v a - leftRow (paramX m X) N u v a)) ≤ mass m X / 40 := by
  obtain ⟨D,hD,H⟩ := hr
  filter_upwards [err_bound hD hden,(par_tends m).eventually H,
    par_lam m,par_root m,tend_log_nat.eventually_ge_atTop 2] with X he h hl hs hL
  intro u v huv
  specialize h (lam m (Real.log X)) hl.1 hl.2 (fun i hi _ => lam_growth hL i hi)
    u v (fun a ha => ⟨hs.trans (huv a ha).1,(huv a ha).2⟩)
  rw [sum_sub_distrib]
  refine le_trans ?_ (le_trans h he)
  rw [abs_sub_comm]
  exact le_abs_self _

end ProductiveT70
