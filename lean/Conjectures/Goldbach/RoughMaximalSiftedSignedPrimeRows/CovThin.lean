import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.PrimeDistributionChebyshev
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovBasic

-- Adapted from allezgavin, RoughAsymmetricMaximalSiftedCovariance.Thin (Codex, GPT-6.3-Astra and GPT-6.2-Sol).
noncomputable section
open Finset
open scoped Classical
open AnalyticNumberTheory.PrimeDistribution
namespace QCov

private def thinK : ℝ := 2 * mertensOneBound / Real.log 2

private lemma thinK_nonneg : 0 ≤ thinK :=
  div_nonneg (by linarith [mertensOneBound_pos]) (Real.log_nonneg (by norm_num))

private lemma mertens_uniform {x : ℝ} (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (p:ℝ)⁻¹ -
        (Real.log (Real.log x) + meisselMertensConstant)| ≤ thinK := by
  refine (abs_mertens_two_sub_le hx).trans ?_
  unfold thinK
  exact div_le_div_of_nonneg_left (by linarith [mertensOneBound_pos])
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)

private lemma thin_phi {N : ℕ} {η : ℝ} (h : B N η) :
    T N η = ∏ p ∈ N.primeFactors ∪ Masked.P N η, (1 - (p:ℝ)⁻¹) := by
  have hphi := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors N)
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv] at hphi
  have hd : Disjoint N.primeFactors (Masked.P N η) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (primeP hq).2.2.1 (Nat.mem_primeFactors.mp hp).2.1
  rw [T,φ,hphi,mul_comm (N:ℝ),mul_div_cancel_right₀ _ (nr h).ne',prod_union hd,v]
  simp [one_div]

private lemma thin_T {N : ℕ} {η : ℝ} (h : B N η) (hz : 4 ≤ z N η) :
    L N * T N η ≤ 2 * Real.exp (thinK - meisselMertensConstant) / η := by
  let x := z N η / 2
  let P := Nat.primesLE ⌊x⌋₊
  have hx : 2 ≤ x := by dsimp [x]; linarith
  have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hη := h.2.2.1
  have hlz : Real.log (z N η) = η * L N := Real.log_rpow (nr h) _
  have hlog : η * L N / 2 ≤ Real.log x := by
    have h4 := Real.log_le_log (by norm_num : (0:ℝ)<4) hz
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h4
    dsimp [x]
    rw [Real.log_div (zp h).ne' (by norm_num),hlz]
    push_cast at h4
    linarith
  have hsub : P ⊆ N.primeFactors ∪ Masked.P N η := by
    intro p hp
    obtain ⟨hpx,pp⟩ := Nat.mem_primesLE.mp hp
    have hpx' : (p:ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hpx
    have hpz : (p:ℝ) < z N η := by dsimp [x] at hpx'; linarith
    by_cases hd : p ∣ N
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨pp,hd,(np h).ne'⟩)
    · have hp2 : 2 < p := by
        have hne : p ≠ 2 := by rintro rfl; exact hd (even_iff_two_dvd.mp h.2.1)
        exact lt_of_le_of_ne pp.two_le hne.symm
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hpz.trans_le (zn h)),pp,hp2,hd,hpz⟩)
  have hpprime : ∀ p ∈ N.primeFactors ∪ Masked.P N η, p.Prime := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact Nat.prime_of_mem_primeFactors hp
    · exact (primeP hp).1
  have hnon : ∀ p ∈ N.primeFactors ∪ Masked.P N η, 0 ≤ 1 - (p:ℝ)⁻¹ := by
    intro p hp
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (hpprime p hp).one_le
    rw [← one_div]
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp1)
  have hT : T N η ≤ Real.exp (-∑ p ∈ P, (p:ℝ)⁻¹) := by
    rw [thin_phi h,← sum_neg_distrib,Real.exp_sum]
    refine (prod_le_prod_of_subset_of_le_one₀ hsub hnon (fun p _ _ => sub_le_self _ (by positivity))).trans ?_
    exact prod_le_prod₀ (fun p hp => hnon p (hsub hp)) (fun p _ => by
      simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(p:ℝ)⁻¹))
  have hm := (abs_le.mp (mertens_uniform hx)).1
  change -thinK ≤ ∑ p ∈ P, (p:ℝ)⁻¹ - (Real.log (Real.log x) + meisselMertensConstant) at hm
  have hex : T N η ≤ Real.exp (thinK - meisselMertensConstant) / Real.log x := by
    refine hT.trans ?_
    rw [← Real.exp_log hxlog, ← Real.exp_sub, Real.exp_le_exp]
    linarith
  apply (le_div_iff₀ hη).mpr
  calc
    L N * T N η * η = (η * L N) * T N η := by ring
    _ ≤ (2 * Real.log x) * T N η := mul_le_mul_of_nonneg_right (by linarith) (t_range h).1
    _ ≤ (2 * Real.log x) * (Real.exp (thinK - meisselMertensConstant) / Real.log x) :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    _ = _ := by field_simp

private lemma thin_powerset {N : ℕ} {η : ℝ} (_h : B N η) {R : ℕ} (_hR : R ≤ N)
    (Q : Finset ℕ) (hQ : ∀ d ∈ D N η R, d.primeFactors ⊆ Q) :
    ∑ d ∈ D N η R, (d:ℝ)⁻¹ ≤ ∏ p ∈ Q, (1 + (p:ℝ)⁻¹) := by
  rw [prod_one_add]
  let S := (D N η R).image Nat.primeFactors
  have hs : S ⊆ Q.powerset := by
    intro s hs
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (hQ d hd)
  have heq : ∑ d ∈ D N η R, (d:ℝ)⁻¹ =
      ∑ s ∈ S, ∏ p ∈ s, (p:ℝ)⁻¹ := by
    rw [show S = (D N η R).image Nat.primeFactors from rfl,sum_image]
    · apply sum_congr rfl
      intro d hd
      rw [prod_inv_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (dmem hd).2.2.1.2.1]
    · intro a ha b hb hab
      rw [← Nat.prod_primeFactors_of_squarefree (dmem ha).2.2.1.2.1,
          ← Nat.prod_primeFactors_of_squarefree (dmem hb).2.2.1.2.1,hab]
  rw [heq]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ => by positivity)


private lemma thin_D {N : ℕ} {η : ℝ} (h : B N η) (hz : 4 ≤ z N η) {R : ℕ} (hR : R ≤ N) :
    ∑ d ∈ D N η R, (d:ℝ)⁻¹ ≤ 2 * Real.exp (2*thinK) / η := by
  let x := z N η / 2
  let P := Nat.primesLE ⌊x⌋₊
  let Q := N.primesLE \ P
  have hx : 2 ≤ x := by dsimp [x]; linarith
  have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hη := h.2.2.1
  have hlz : Real.log (z N η) = η * L N := Real.log_rpow (nr h) _
  have hlog : η * L N / 2 ≤ Real.log x := by
    have h4 := Real.log_le_log (by norm_num : (0:ℝ)<4) hz
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h4
    dsimp [x]
    rw [Real.log_div (zp h).ne' (by norm_num),hlz]
    push_cast at h4
    linarith
  have hxN : x ≤ N := by dsimp [x]; linarith [zn h]
  have hsub : P ⊆ N.primesLE := by
    intro p hp
    obtain ⟨hp,pp⟩ := Nat.mem_primesLE.mp hp
    have hpx : (p:ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hp
    exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast hpx.trans hxN,pp⟩
  have hQ : ∀ d ∈ D N η R, d.primeFactors ⊆ Q := by
    intro d hd p hp
    have hh := dmem hd
    have hpn := (Nat.le_of_dvd hh.1 (Nat.mem_primeFactors.mp hp).2.1).trans (hh.2.1.trans hR)
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn,Nat.prime_of_mem_primeFactors hp⟩,?_⟩
    intro hpP
    have hpX : (p:ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp (Nat.mem_primesLE.mp hpP).1
    have hpz := hh.2.2.1.2.2 p hp
    dsimp [x] at hpX
    linarith
  have hsum : ∑ p ∈ Q, (p:ℝ)⁻¹ ≤ Real.log (L N) - Real.log (Real.log x) + 2*thinK := by
    have hn : 2 ≤ (N:ℝ) := by exact_mod_cast h.1
    have hN := (abs_le.mp (mertens_uniform hn)).2
    rw [Nat.floor_natCast] at hN
    have hP := (abs_le.mp (mertens_uniform hx)).1
    have heq := sum_sdiff (f := fun p : ℕ => (p:ℝ)⁻¹) hsub
    change (∑ p ∈ Q, (p:ℝ)⁻¹) + (∑ p ∈ P, (p:ℝ)⁻¹) = _ at heq
    change -thinK ≤ (∑ p ∈ P, (p:ℝ)⁻¹) - _ at hP
    unfold L
    linarith
  calc
    _ ≤ ∏ p ∈ Q, (1 + (p:ℝ)⁻¹) := thin_powerset h hR Q hQ
    _ ≤ ∏ p ∈ Q, Real.exp ((p:ℝ)⁻¹) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => by simpa [add_comm] using Real.add_one_le_exp ((p:ℝ)⁻¹))
    _ ≤ Real.exp (Real.log (L N) - Real.log (Real.log x) + 2*thinK) := by
      rw [← Real.exp_sum,Real.exp_le_exp]
      exact hsum
    _ = L N / Real.log x * Real.exp (2*thinK) := by
      rw [Real.exp_add,Real.exp_sub,Real.exp_log (lp h),Real.exp_log hxlog]
    _ ≤ _ := by
      apply (le_div_iff₀ hη).mpr
      have hh : L N * η / Real.log x ≤ 2 := (div_le_iff₀ hxlog).mpr (by linarith)
      calc
        _ = L N * η / Real.log x * Real.exp (2*thinK) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

private lemma thin_small {N : ℕ} {η : ℝ} (h : B N η) (hz : z N η < 4) {R : ℕ} (hR : R ≤ N) :
    ∑ d ∈ D N η R, F N η d ≤ (Real.log 4 * (1 + Real.log 4)) / η^2 := by
  have hη := h.2.2.1
  have hη1 : η ≤ 1 := by linarith [h.2.2.2]
  have hl : η * L N ≤ Real.log 4 := by
    unfold L
    rw [← Real.log_rpow (nr h)]
    exact Real.log_le_log (zp h) hz.le
  have hh : ∑ d ∈ D N η R, (1:ℝ)/d ≤ 1 + L N := by
    calc
      _ ≤ ∑ d ∈ Icc 1 N, (1:ℝ)/d := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          exact mem_Icc.mpr ⟨(dmem hd).1, (dmem hd).2.1.trans hR⟩
        · intros; positivity
      _ = (harmonic N:ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
      _ ≤ _ := harmonic_le_one_add_log N
  have hsum : ∑ d ∈ D N η R, F N η d ≤ L N * (1 + L N) := by
    calc
      _ ≤ ∑ d ∈ D N η R, L N * (1/d) := sum_le_sum fun d _ => by
        rw [mul_one_div]
        exact (frange h d).2
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hh (lp h).le
  apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
  calc
    _ ≤ (L N * (1 + L N)) * η^2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
    _ = (η * L N) * (η + η * L N) := by ring
    _ ≤ _ := mul_le_mul hl (by linarith) (add_nonneg hη.le (mul_nonneg hη.le (lp h).le)) (Real.log_nonneg (by norm_num))

theorem thin : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (η : ℝ), B N η →
    ∀ R : ℕ, R ≤ N → (∑ d ∈ D N η R, F N η d) ≤ C / η^2 := by
  let K := 2 * Real.exp (thinK - meisselMertensConstant) * (2 * Real.exp (2*thinK))
  refine ⟨max 1 (max K (Real.log 4 * (1 + Real.log 4))),le_max_left _ _,?_⟩
  intro N η h R hR
  have hη := h.2.2.1
  by_cases hz : 4 ≤ z N η
  · have h1 := thin_T h hz
    have h2 := thin_D h hz hR
    calc
      _ = (L N * T N η) * ∑ d ∈ D N η R, (d:ℝ)⁻¹ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro d _
        rw [F,div_eq_mul_inv]
      _ ≤ (2 * Real.exp (thinK - meisselMertensConstant) / η) *
          (2 * Real.exp (2*thinK) / η) :=
        mul_le_mul h1 h2 (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = K / η^2 := by dsimp [K]; ring
      _ ≤ _ := div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)
  · exact (thin_small h (lt_of_not_ge hz) hR).trans
      (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _))
end QCov
