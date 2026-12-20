import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeWindowError
import Mathlib.Topology.Sequences
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseChannel

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueHilbert.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def residueEnergy {q : ℕ} [NeZero q] (f : ZMod q → ℂ) : ℝ :=
  (∑ a, ‖f a‖ ^ 2) / (q : ℝ)

noncomputable def residueLift {d q : ℕ} (f : ZMod d → ℂ) (a : ZMod q) : ℂ :=
  f (a.val : ZMod d)

theorem residueEnergy_nonneg {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    0 ≤ residueEnergy f := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem residueMean_lift {d q : ℕ} [NeZero d] [NeZero q]
    (hd : d ∣ q) (f : ZMod d → ℂ) : residueMean (residueLift (q := q) f) = residueMean f := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hc (a x : ℝ) (hx : x ≠ 0) : a*x/(x*x) = a/x := by field_simp
  apply Complex.ext
  · simpa [residueMean, residueLift, Complex.div_re, Complex.normSq, hc _ _ hq, hc _ _ hd0] using
      residue_quotient_mean hd (fun a => (f a).re)
  · simpa [residueMean, residueLift, Complex.div_im, Complex.normSq, hc _ _ hq, hc _ _ hd0] using
      residue_quotient_mean hd (fun a => (f a).im)

theorem residueEnergy_lift {d q : ℕ} [NeZero d] [NeZero q]
    (hd : d ∣ q) (f : ZMod d → ℂ) :
    residueEnergy (residueLift (q := q) f) = residueEnergy f :=
  residue_quotient_mean hd (fun a => ‖f a‖ ^ 2)

theorem residueMean_mul_norm_sq {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) :
    ‖residueMean (fun a => f a * g a)‖ ^ 2 ≤ residueEnergy f * residueEnergy g := by
  have hn := norm_sum_le (univ : Finset (ZMod q)) (fun a => f a * g a)
  simp only [norm_mul] at hn
  have hs := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod q))
    (fun a => ‖f a‖) (fun a => ‖g a‖)
  have hsq : ‖∑ a, f a * g a‖ ^ 2 ≤
      (∑ a, ‖f a‖ ^ 2) * (∑ a, ‖g a‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs
  unfold residueMean residueEnergy
  rw [norm_div, Complex.norm_natCast, div_pow, div_mul_div_comm]
  simpa only [pow_two] using div_le_div_of_nonneg_right hsq (sq_nonneg (q : ℝ))

theorem residueMean_mul_norm_le {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) :
    ‖residueMean (fun a => f a * g a)‖ ≤
      Real.sqrt (residueEnergy f * residueEnergy g) :=
  Real.le_sqrt_of_sq_le (residueMean_mul_norm_sq f g)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueProfiles.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

structure ResidueProfile where
  value : (q : ℕ+) → ZMod (q : ℕ) → ℂ
  compatible : ∀ (d q : ℕ+) (_ : (d : ℕ) ∣ (q : ℕ)) (g : ZMod (d : ℕ) → ℂ),
    residueMean (fun a => value q a * residueLift g a) =
      residueMean (fun a => value d a * g a)
  energy_bounded : BddAbove (Set.range fun q => residueEnergy (value q))

theorem residueMean_re {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (residueMean f).re = (∑ a, (f a).re) / (q : ℝ) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  simp [residueMean, Complex.div_re, Complex.normSq]
  field_simp

theorem residueMean_self_conj_re {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (residueMean (fun a => f a * star (f a))).re = residueEnergy f := by
  rw [residueMean_re]
  unfold residueEnergy
  congr 1
  apply sum_congr rfl
  intro a _
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]

theorem residueEnergy_sub {q : ℕ} [NeZero q] (f g : ZMod q → ℂ) :
    residueEnergy (fun a => f a - g a) = residueEnergy f + residueEnergy g -
      2 * (residueMean (fun a => f a * star (g a))).re := by
  have he (z w : ℂ) : ‖z-w‖^2 = ‖z‖^2 + ‖w‖^2 - 2*(z * star w).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp only [residueEnergy, residueMean_re, he, sum_sub_distrib, sum_add_distrib]
  rw [← mul_sum]
  ring

namespace ResidueProfile

theorem refinement_energy (W : ResidueProfile) {d q : ℕ+} (hd : (d : ℕ) ∣ (q : ℕ)) :
    residueEnergy (fun a => W.value q a - residueLift (W.value d) a) =
      residueEnergy (W.value q) - residueEnergy (W.value d) := by
  rw [residueEnergy_sub, residueEnergy_lift hd]
  have hc := W.compatible d q hd (fun a => star (W.value d a))
  have he : residueMean (fun a : ZMod (q : ℕ) =>
      W.value q a * star (residueLift (W.value d) a)) =
      residueMean (fun a => W.value d a * star (W.value d a)) := hc
  rw [he, residueMean_self_conj_re]
  ring

theorem energy_mono (W : ResidueProfile) {d q : ℕ+} (hd : (d : ℕ) ∣ (q : ℕ)) :
    residueEnergy (W.value d) ≤ residueEnergy (W.value q) := by
  have h := residueEnergy_nonneg (fun a => W.value q a - residueLift (W.value d) a)
  rw [W.refinement_energy hd] at h
  linarith

theorem exists_approximation (W : ResidueProfile) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ+, ∀ q : ℕ+, (d : ℕ) ∣ (q : ℕ) →
      residueEnergy (fun a => W.value q a - residueLift (W.value d) a) < ε := by
  have hn : (Set.range fun q => residueEnergy (W.value q)).Nonempty :=
    Set.range_nonempty _
  obtain ⟨x, hx, hclose⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup (Set.range fun q => residueEnergy (W.value q))) hε)
  obtain ⟨d, rfl⟩ := hx
  refine ⟨d, fun q hd => ?_⟩
  rw [W.refinement_energy hd]
  have hq := le_csSup W.energy_bounded (Set.mem_range_self q)
  linarith

end ResidueProfile
end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/EmpiricalResidueProfile.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def empiricalResidueCoefficient (H : ℕ → ℕ → ℂ) (N : ℕ)
    (q : ℕ+) (a : ZMod (q : ℕ)) : ℂ :=
  (q : ℕ) * ((∑ n ∈ range N, if (n : ZMod (q : ℕ)) = a then H N n else 0) / (N : ℂ))

noncomputable def empiricalResidueTest (H : ℕ → ℕ → ℂ) (N : ℕ)
    {q : ℕ} (f : ZMod q → ℂ) : ℂ :=
  (∑ n ∈ range N, H N n * f (n : ZMod q)) / (N : ℂ)

theorem empiricalResidueCoefficient_test (H : ℕ → ℕ → ℂ) (N : ℕ)
    (q : ℕ+) (f : ZMod (q : ℕ) → ℂ) :
    residueMean (fun a => empiricalResidueCoefficient H N q a * f a) =
      empiricalResidueTest H N f := by
  classical
  have hq : ((q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast q.ne_zero
  have hs : (∑ a : ZMod (q : ℕ),
      (∑ n ∈ range N, if (n : ZMod (q : ℕ)) = a then H N n else 0) * f a) =
      ∑ n ∈ range N, H N n * f (n : ZMod (q : ℕ)) := by
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    simp only [ite_mul, zero_mul]
    simp
  unfold residueMean empiricalResidueCoefficient empiricalResidueTest
  have hf (a : ZMod (q : ℕ)) :
      (((q : ℕ) : ℂ) * ((∑ n ∈ range N,
        if (n : ZMod (q : ℕ)) = a then H N n else 0) / (N : ℂ))) * f a =
      (((q : ℕ) : ℂ) / N) * ((∑ n ∈ range N,
        if (n : ZMod (q : ℕ)) = a then H N n else 0) * f a) := by ring
  simp_rw [hf]
  rw [← mul_sum, hs]
  field_simp

theorem empiricalResidueCoefficient_norm_le (H : ℕ → ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ N n, ‖H N n‖ ≤ C) (N : ℕ) (q : ℕ+)
    (a : ZMod (q : ℕ)) : ‖empiricalResidueCoefficient H N q a‖ ≤ (q : ℕ) * C := by
  classical
  have hs : ‖∑ n ∈ range N, if (n : ZMod (q : ℕ)) = a then H N n else 0‖ ≤ (N : ℝ)*C := by
    have h := norm_sum_le_of_le (range N) (fun n _ => show
        ‖if (n : ZMod (q : ℕ)) = a then H N n else 0‖ ≤ C from by
      split_ifs
      · exact hH N n
      · simpa using hC)
    simpa using h
  by_cases hN : N = 0
  · simp [empiricalResidueCoefficient, hN, mul_nonneg (Nat.cast_nonneg _) hC]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero hN)
  unfold empiricalResidueCoefficient
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hNpos).mpr (by simpa only [mul_comm] using hs)) (Nat.cast_nonneg _)

theorem empiricalResidueCoefficient_subsequence (H : ℕ → ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ N n, ‖H N n‖ ≤ C) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧
      ∃ V : (q : ℕ+) → ZMod (q : ℕ) → ℂ,
        ∀ q a, Tendsto (fun N => empiricalResidueCoefficient H (s N) q a) atTop (nhds (V q a)) := by
  let K : Set ((q : ℕ+) → ZMod (q : ℕ) → ℂ) :=
    {V | ∀ (q : ℕ+) (a : ZMod (q : ℕ)), V q a ∈ Metric.closedBall 0 ((q : ℕ) * C)}
  have hK : IsCompact K := isCompact_pi_infinite fun (q : ℕ+) =>
    isCompact_pi_infinite fun (_ : ZMod (q : ℕ)) => isCompact_closedBall 0 ((q : ℕ) * C)
  have hx (N : ℕ) : empiricalResidueCoefficient H N ∈ K := by
    intro q a
    rw [Metric.mem_closedBall, dist_zero_right]
    exact empiricalResidueCoefficient_norm_le H hC hH N q a
  obtain ⟨V,_,s,hs,hlim⟩ := hK.tendsto_subseq hx
  refine ⟨s,hs,V,fun q a => ?_⟩
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim q)) a

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueProfileLimits.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem empiricalResidueCoefficient_density_bound (H : ℕ → ℕ → ℂ) {C : ℝ}
    (hH : ∀ N n, ‖H N n‖ ≤ C) (N : ℕ) (q : ℕ+) (a : ZMod (q : ℕ)) :
    ‖empiricalResidueCoefficient H N q a‖ ≤
      (q : ℕ) * C * ((∑ n ∈ range N,
        if (n : ZMod (q : ℕ)) = a then (1 : ℝ) else 0) / (N : ℝ)) := by
  classical
  have hs := norm_sum_le_of_le (range N) (fun n _ => show
      ‖if (n : ZMod (q : ℕ)) = a then H N n else 0‖ ≤
        C * (if (n : ZMod (q : ℕ)) = a then 1 else 0) from by
    split_ifs <;> simp_all)
  rw [← mul_sum] at hs
  unfold empiricalResidueCoefficient
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  calc
    _ ≤ (q : ℕ) * ((C * ∑ n ∈ range N,
      if (n : ZMod (q : ℕ)) = a then (1 : ℝ) else 0) / (N : ℝ)) := by
      gcongr
    _ = _ := by ring

theorem residueCoefficient_limit_bound (H : ℕ → ℕ → ℂ) {C : ℝ}
    (hH : ∀ N n, ‖H N n‖ ≤ C) {s : ℕ → ℕ} (hs : StrictMono s)
    {q : ℕ+} {a : ZMod (q : ℕ)} {z : ℂ}
    (hz : Tendsto (fun N => empiricalResidueCoefficient H (s N) q a) atTop (nhds z)) :
    ‖z‖ ≤ C := by
  classical
  have hcnt := real_periodic_moment_tendsto
    (fun b : ZMod (q : ℕ) => if b = a then (1 : ℝ) else 0) 1
  simp only [pow_one, sum_ite_eq', mem_univ, ite_true] at hcnt
  have hlim : Tendsto (fun N => ((q : ℕ) : ℝ)*C *
      ((∑ n ∈ range (s N), if (n : ZMod (q : ℕ)) = a then (1 : ℝ) else 0) / (s N : ℝ)))
      atTop (nhds (((q : ℕ) : ℝ)*C * (1 / ((q : ℕ) : ℝ)))) :=
    tendsto_const_nhds.mul (hcnt.comp hs.tendsto_atTop)
  have hle := le_of_tendsto_of_tendsto' hz.norm hlim
    (fun N => empiricalResidueCoefficient_density_bound H hH (s N) q a)
  have hq : ((q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast q.ne_zero
  convert hle using 1; field_simp

theorem residueCoefficient_test_limit (H : ℕ → ℕ → ℂ) (s : ℕ → ℕ)
    (V : (q : ℕ+) → ZMod (q : ℕ) → ℂ)
    (hV : ∀ q a, Tendsto (fun N => empiricalResidueCoefficient H (s N) q a) atTop (nhds (V q a)))
    (q : ℕ+) (f : ZMod (q : ℕ) → ℂ) :
    Tendsto (fun N => empiricalResidueTest H (s N) f) atTop
      (nhds (residueMean (fun a => V q a * f a))) := by
  have h := (tendsto_finsetSum univ (fun a _ => (hV q a).mul_const (f a))).div_const
    (((q : ℕ) : ℂ))
  change Tendsto (fun N => residueMean (fun a => empiricalResidueCoefficient H (s N) q a * f a))
    atTop (nhds (residueMean (fun a => V q a * f a))) at h
  simpa only [empiricalResidueCoefficient_test] using h

theorem residueLift_natCast {d q : ℕ} [NeZero d] [NeZero q] (hd : d ∣ q)
    (f : ZMod d → ℂ) (n : ℕ) : residueLift (q := q) f (n : ZMod q) = f (n : ZMod d) := by
  unfold residueLift
  congr 1
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd n hd]

theorem residueCoefficient_limit_compatible (H : ℕ → ℕ → ℂ) (s : ℕ → ℕ)
    (V : (q : ℕ+) → ZMod (q : ℕ) → ℂ)
    (hV : ∀ q a, Tendsto (fun N => empiricalResidueCoefficient H (s N) q a) atTop (nhds (V q a)))
    (d q : ℕ+) (hd : (d : ℕ) ∣ (q : ℕ)) (f : ZMod (d : ℕ) → ℂ) :
    residueMean (fun a => V q a * residueLift f a) = residueMean (fun a => V d a * f a) := by
  have hq := residueCoefficient_test_limit H s V hV q (residueLift f)
  have hd' := residueCoefficient_test_limit H s V hV d f
  have he (N : ℕ) : empiricalResidueTest H (s N) (residueLift (q := (q : ℕ)) f) =
      empiricalResidueTest H (s N) f := by
    unfold empiricalResidueTest
    simp only [residueLift_natCast hd]
  simp only [he] at hq
  exact tendsto_nhds_unique hq hd'


theorem exists_residueProfile (H : ℕ → ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ N n, ‖H N n‖ ≤ C) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ W : ResidueProfile,
      (∀ q a, ‖W.value q a‖ ≤ C) ∧
      ∀ (q : ℕ+) (f : ZMod (q : ℕ) → ℂ),
        Tendsto (fun N => empiricalResidueTest H (s N) f) atTop
          (nhds (residueMean (fun a => W.value q a * f a))) := by
  obtain ⟨s,hs,V,hV⟩ := empiricalResidueCoefficient_subsequence H hC hH
  have hbound (q : ℕ+) (a : ZMod (q : ℕ)) : ‖V q a‖ ≤ C :=
    residueCoefficient_limit_bound H hH hs (hV q a)
  have henergy (q : ℕ+) : residueEnergy (V q) ≤ C^2 := by
    unfold residueEnergy
    have hq : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.pos
    apply (div_le_iff₀ hq).mpr
    calc
      _ ≤ ∑ _a : ZMod (q : ℕ), C^2 := sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hbound q a) 2
      _ = _ := by simp [mul_comm]
  let W : ResidueProfile := {
    value := V
    compatible := residueCoefficient_limit_compatible H s V hV
    energy_bounded := ⟨C^2, by rintro _ ⟨q,rfl⟩; exact henergy q⟩ }
  exact ⟨s,hs,W,hbound,residueCoefficient_test_limit H s V hV⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/PartialWeightedChannel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open scoped BigOperators NNReal

theorem independentPairKernel_weighted {C E D R : Type*} [Fintype C] [Fintype E]
    [DecidableEq D] [DecidableEq R]
    (w : C → ℝ) (v : E → ℝ) (cell : C → E → Option (D × R)) (weight : E → ℝ)
    (m : ℝ) (a b : D × R) :
    independentPairMass w v cell a b / (m * m) =
      weightedDiscardedKernel w v cell weight m a b +
        exclusiveProductKernel w (fun _ => m)
          (fun c => optionCellMass (fun e => v e * weight e) (cell c)) a b := by
  unfold weightedDiscardedKernel weightedDiscardedMass exclusiveProductKernel independentPairMass
  ring

theorem partialFairPrimeKernel_weighted_smooth_error {D R : Type*}
    [DecidableEq D] [DecidableEq R]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (cell : ℕ → Option (D × R))
    (weight : (Q → Bool) → ℝ) (f : (Q → Bool) → ℝ → ℝ) (location : D × R → ℝ)
    {m M η : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hf : ∀ c x, |f c x| ≤ M)
    (hlocal : ∀ c a,
      |optionCellMass (fun e => quarterPrimeMass Q e * weight e) (primeProductCell Q cell c) a / m -
        f c (location a)| ≤ η) (a b : D × R) :
    |(finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (partialFairPrimeTransition Q cell) a b -
        weightedDiscardedKernel (quarterPrimeMass Q) (quarterPrimeMass Q)
          (primeProductCell Q cell) weight m a b) -
      smoothMixtureKernel (quarterPrimeMass Q) f location a b| ≤
        2 * M * η + η ^ 2 + (9 / (8 * N : ℝ)) / (m * m) := by
  have herr := partialFairPrimeKernel_independent_error Q hQ hN hcut cell hm a b
  rw [independentPairKernel_weighted _ _ _ weight] at herr
  have hhigh := exclusiveProductKernel_smooth_error (quarterPrimeMass Q)
    (fun c => optionCellMass (fun e => quarterPrimeMass Q e * weight e) (primeProductCell Q cell c))
    f location (quarterPrimeMass_nonneg Q hQ) (quarterPrimeMass_sum Q) hm.ne' hM hη hf hlocal a b
  have heq : (finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m)
      (partialFairPrimeTransition Q cell) a b -
      weightedDiscardedKernel (quarterPrimeMass Q) (quarterPrimeMass Q)
        (primeProductCell Q cell) weight m a b) - smoothMixtureKernel (quarterPrimeMass Q) f location a b =
      (finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (partialFairPrimeTransition Q cell) a b -
        (weightedDiscardedKernel (quarterPrimeMass Q) (quarterPrimeMass Q)
          (primeProductCell Q cell) weight m a b +
        exclusiveProductKernel (quarterPrimeMass Q) (fun _ => m)
          (fun c => optionCellMass (fun e => quarterPrimeMass Q e * weight e) (primeProductCell Q cell c)) a b)) +
      (exclusiveProductKernel (quarterPrimeMass Q) (fun _ => m)
          (fun c => optionCellMass (fun e => quarterPrimeMass Q e * weight e) (primeProductCell Q cell c)) a b -
        smoothMixtureKernel (quarterPrimeMass Q) f location a b) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add herr hhigh).trans_eq (add_comm _ _))


theorem partialFairPrimeWeightedCoarse_square_bound {D R : Type*}
    [Fintype D] [Fintype R] [Nonempty R] [DecidableEq D] [DecidableEq R]
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (cell : ℕ → Option (D × R))
    (weight : (Q → Bool) → ℝ) (low : (Q → Bool) → Prop) [DecidablePred low]
    (hweight : ∀ e, 0 ≤ weight e ∧ weight e ≤ 1)
    (hhigh : ∀ e, ¬low e → weight e = 1)
    (f : (Q → Bool) → ℝ → ℝ) (location : D × R → ℝ)
    {m H M η mesh : ℝ} {L₀ : ℝ≥0}
    (hm : 0 < m) (hH : 0 ≤ H) (hM : 0 ≤ M) (hη : 0 ≤ η) (hmesh : 0 ≤ mesh)
    (hf : ∀ c x, |f c x| ≤ M) (hLip : ∀ c, LipschitzWith L₀ (f c))
    (hdiam : ∀ d r s, |location (d, r) - location (d, s)| ≤ mesh)
    (hmarginal : ∀ a, independentCellMarginal (quarterPrimeMass Q) (quarterPrimeMass Q)
      (primeProductCell Q cell) a ≤ H * m)
    (hcommon : ∀ e, low e → ∀ a,
      optionCellMass (quarterPrimeMass Q) (fun c => primeProductCell Q cell c e) a ≤ H * m)
    (hlocal : ∀ c a,
      |optionCellMass (fun e => quarterPrimeMass Q e * weight e) (primeProductCell Q cell c) a / m -
        f c (location a)| ≤ η)
    (g : (Q → Bool) → ℝ) :
    (∑ a : D × R, m *
      (finiteChannel (fullPrimeMass Q) (fun _ => m) (partialFairPrimeTransition Q cell) g a -
        finiteResidueAverage (fun r =>
          finiteChannel (fullPrimeMass Q) (fun _ => m) (partialFairPrimeTransition Q cell) g (a.1, r))) ^ 2) ≤
      (8 * lowExclusiveProbability (quarterPrimeMass Q) low * H +
        4 * (2 * M * η + η ^ 2 + (9 / (8 * N : ℝ)) / (m * m) +
          2 * M * (L₀ : ℝ) * mesh) * ∑ _a : D × R, m) *
            ∑ x, fullPrimeMass Q x * g x ^ 2 := by
  have hquarter := quarterPrimeMass_nonneg Q hQ
  have hσ := lowExclusiveProbability_nonneg (quarterPrimeMass Q) low hquarter
  let K := finiteTwoSplitKernel (fullPrimeMass Q) (fun _ => m) (partialFairPrimeTransition Q cell)
  let W := weightedDiscardedKernel (quarterPrimeMass Q) (quarterPrimeMass Q)
    (primeProductCell Q cell) weight m
  have hW (a b : D × R) : 0 ≤ W a b :=
    weightedDiscardedKernel_nonneg _ _ _ weight hquarter hquarter hweight hm.le a b
  have hrows (a : D × R) : (∑ b : D × R, m * W a b) ≤
      2 * lowExclusiveProbability (quarterPrimeMass Q) low * H := by
    calc
      _ ≤ ∑ b : D × R, m * lowUnionExclusiveKernel (quarterPrimeMass Q) (quarterPrimeMass Q)
          (primeProductCell Q cell) low (fun _ => m) a b := by
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left
          (weightedDiscardedKernel_le_lowUnion _ _ _ weight low hquarter hquarter
            hweight hhigh hm.le a b) hm.le
      _ ≤ _ := lowUnionExclusiveKernel_weighted_rows _ _ _ _ hquarter hquarter
        (quarterPrimeMass_sum Q) hm hmarginal hcommon a
  have hsmooth := partialFairPrimeKernel_weighted_smooth_error Q hQ hN hcut cell weight f location
    hm hM hη hf hlocal
  have hε : 0 ≤ 2 * M * η + η ^ 2 + (9 / (8 * N : ℝ)) / (m * m) := by positivity
  have hbound := coarseChannel_square_bound (fullPrimeMass Q) (partialFairPrimeTransition Q cell)
    (quarterPrimeMass Q) f location W (fun a b => K a b - W a b)
    (fullPrimeMass_nonneg Q hQ) hquarter (quarterPrimeMass_sum Q)
    hm (mul_nonneg (mul_nonneg (by norm_num) hσ) hH) hε hM hmesh hf hLip hdiam hW hrows
    (fun a b => by dsimp [K]; ring) hsmooth g
  convert hbound using 1
  ring

end JointDickman

end OAI

end
