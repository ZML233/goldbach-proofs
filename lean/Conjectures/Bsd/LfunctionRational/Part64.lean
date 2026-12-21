import Conjectures.Bsd.LfunctionRational.Part62
import Conjectures.Bsd.LfunctionRational.Part63
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.Zeta.Poisson -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real Set MeasureTheory
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

def qf (x : ι → ℝ) := ∑ i, (x i)^2

def gau (a : ℝ) (x : ι → ℝ) := exp (-π * a * qf x)

lemma integral_gau (a : ℝ) :
    (∫ x : ι → ℝ, gau a x) = (√(1/a))^(Fintype.card ι) := by
  simp_rw [gau, qf, neg_mul π, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (f := fun (_ : ι) (x : ℝ) ↦
    exp (-(π * a) * x^2))]
  simp_rw [integral_gaussian, show π / (π*a) = 1/a by grind [Real.pi_pos]]
  rw [Finset.prod_const, Finset.card_univ]

lemma int_gau {a : ℝ} (ha : 0 < a) : Integrable (gau (ι := ι) a) := by
  by_contra hn
  have : 0 < (∫ x : ι → ℝ, gau a x) := by rw [integral_gau]; positivity
  exact this.ne' (integral_undef hn)

lemma gau_pos (a : ℝ) (x : ι → ℝ) : 0 < gau a x := Real.exp_pos _

lemma gau_corr (y : ι → ℝ) (x) :
    gau 2 (x+y) * gau 2 x = gau 4 (x + (1/2 : ℝ) • y) * gau 1 y := by
  unfold gau qf
  rw [← exp_add, ← exp_add]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma integral_corr (y : ι → ℝ) :
    (∫ x, gau 2 (x+y) * gau 2 x) = (1/2 : ℝ)^Fintype.card ι * gau 1 y := by
  simp_rw [gau_corr]
  rw [integral_mul_const, integral_add_right_eq_self, integral_gau,
    show √(1/4) = 1/2 by rw [show (1/4 : ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]]


def wave (y x : ι → ℝ) :=
  Complex.exp (2 * π * Complex.I * (y ⬝ᵥ x))

lemma wave_shift (y x z : ι → ℝ) :
    wave y (x + z) = wave y x * wave y z := by
  rw [wave, wave, wave, dotProduct_add, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma wave_norm (y x : ι → ℝ) : ‖wave y x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

lemma wave_cont (y : ι → ℝ) : Continuous (wave y) := by
  unfold wave dotProduct
  fun_prop

lemma wave_sub (y z x : ι → ℝ) :
    wave y x * conj (wave z x) = wave (y-z) x := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [mul_add, sub_eq_add_neg, add_dotProduct, map_ofNat]

lemma wave_integer {y x : ι → ℝ} (h : ∃ n : ℤ, y ⬝ᵥ x = n) : wave y x = 1 := by
  obtain ⟨n,hn⟩ := h
  rw [wave, hn, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

lemma wave_half {y : ι → ℝ} (hy : y ≠ 0) : ∃ z, wave y z = -1 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by by_contra! h; exact hy (funext h)
  refine ⟨Pi.single i (1/2 / y i), ?_⟩
  rw [wave, dotProduct_single, mul_div_cancel₀ _ hi, ← Complex.exp_pi_mul_I]
  push_cast
  congr 1; ring

lemma wave_gau (y : ι → ℝ) :
    ‖∫ x, (gau 2 x : ℂ) * conj (wave y x)‖^2 =
      (1/2 : ℝ)^Fintype.card ι * gau 1 y := by
  let b : ℂ := π * 2
  let c (i : ι) : ℂ := -(2 * π * Complex.I) * y i
  have e (x : ι → ℝ) : (gau 2 x : ℂ) * conj (wave y x) =
      Complex.exp (-b * ∑ i, (x i : ℂ)^2 + ∑ i, c i * x i) := by
    simp [gau, wave, qf, ← Complex.exp_conj, ← Complex.exp_add, map_ofNat,
      b, c, dotProduct, ← Finset.mul_sum, mul_assoc]
  have pi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb : 0 < b.re := by simpa [b, Complex.mul_re] using Real.pi_pos
  have hc : (∑ i, c i ^ 2) / (4*b) = ↑(-π/2 * qf y) := by
    unfold qf b c
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, neg_sq, mul_pow, Complex.I_sq]
    field_simp; ring
  simp_rw [e]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hb, hc,
    show ↑π / b = ((1/2:ℝ):ℂ) by unfold b; push_cast; field_simp,
    norm_mul, Complex.norm_exp, Complex.ofReal_re, mul_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  rw [pow_two, ← Real.rpow_add (by positivity),
    ← Complex.add_re, add_halves, Complex.natCast_re, Real.rpow_natCast,
    pow_two, ← exp_add, gau]
  congr 2; ring

variable {G : Type*} [AddCommGroup G] [Countable G] {e : G →+ (ι → ℝ)} {v : ℝ}
variable (T : HR.Tiling e v)

def theta (e : G →+ (ι → ℝ)) := ∑' g, gau 1 (e g)

include T in
lemma bounded {a : ℝ} (ha : 0 < a) :
    ∃ C, ∀ x, Summable (fun g ↦ gau a (x + e g)) ∧ (∑' g, gau a (x + e g)) ≤ C := by
  let B := π * a * (Fintype.card ι * T.rad^2)
  refine T.sample (fun x ↦ (gau_pos _ _).le) (fun x ↦ exp B * gau (a/2) x)
    ((int_gau (half_pos ha)).const_mul _) ?_
  intro x y hy
  have h : qf (y+x) ≤ 2 * (Fintype.card ι * T.rad^2 + qf x) := by
    rw [qf, qf, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Pi.add_apply]
    have h0 : |y i| ≤ T.rad := (Real.norm_eq_abs _ ▸ norm_le_pi_norm y i).trans (T.norm_le_rad _ hy)
    have hsq : y i ^ 2 ≤ T.rad ^ 2 := by nlinarith [abs_le.mp h0]
    nlinarith [sq_nonneg (y i - x i)]
  rw [gau, gau, ← exp_add, exp_le_exp]
  dsimp only [B]
  nlinarith [mul_pos Real.pi_pos (half_pos ha)]

include T in
lemma summable_theta : Summable (fun g ↦ gau 1 (e g)) := by
  simpa using ((bounded T zero_lt_one).choose_spec 0).1

def P (e : G →+ (ι → ℝ)) (x : ι → ℝ) := ∑' g, gau 2 (x + e g)

lemma P_meas : Measurable (P e) := by
  unfold P gau qf; fun_prop

omit [Countable G] in
lemma P_period (x) (g) : P e (x + e g) = P e x := by
  unfold P
  simp_rw [add_assoc, ← map_add]
  exact (Equiv.addLeft g).tsum_eq (fun g ↦ gau 2 (x + e g))

include T

lemma P_bound : ∃ C, ∀ x, ‖P e x‖ ≤ C := by
  obtain ⟨C,h⟩ := bounded T (show 0 < 2 by norm_num)
  refine ⟨C, fun x ↦ ?_⟩
  rw [P, Real.norm_of_nonneg (tsum_nonneg (fun _ ↦ (gau_pos _ _).le))]
  exact (h x).2

lemma P_energy :
    (∫ x in T.base, ‖(P e x : ℂ)‖^2) = (1/2 : ℝ)^Fintype.card ι * theta e := by
  simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨C,hC⟩ := P_bound T
  have hi : Integrable (fun x ↦ P e x * gau 2 x) :=
    (int_gau (by norm_num)).bdd_mul P_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  calc
    _ = ∫ x, P e x * gau 2 x := by
        rw [← T.integral_period hi]
        simp_rw [pow_two, P_period, tsum_mul_left]
        rfl
    _ = ∑' g, ∫ x, gau 2 (x + e g) * gau 2 x := by
        simp_rw [P, ← tsum_mul_right]
        symm
        apply integral_tsum_of_summable_integral_norm
        · intro g
          simp_rw [gau_corr]
          exact ((int_gau (by norm_num)).comp_add_right _).mul_const _
        · simp_rw [norm_mul, Real.norm_of_nonneg (gau_pos ..).le, integral_corr]
          exact (summable_theta T).mul_left _
    _ = _ := by simp_rw [integral_corr, tsum_mul_left]; rfl

lemma wave_P (y : ι → ℝ) (hy : ∀ g, wave y (e g) = 1) :
    ‖∫ x in T.base, (P e x : ℂ) * conj (wave y x)‖^2 =
      (1/2 : ℝ)^Fintype.card ι * gau 1 y := by
  have hi : Integrable (fun x ↦ (gau 2 x : ℂ) * conj (wave y x)) :=
    (int_gau (by norm_num)).ofReal.mul_bdd (wave_cont y).star.aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun x ↦ by simp [wave_norm])
  rw [← wave_gau, ← T.integral_period hi]
  simp_rw [wave_shift, hy, mul_one, tsum_mul_right, P, Complex.ofReal_tsum]

lemma wave_zero (y : ι → ℝ) (hy : ∀ g, wave y (e g) = 1) (hne : y ≠ 0) :
    (∫ x in T.base, wave y x) = 0 := by
  obtain ⟨z,hz⟩ := wave_half hne
  have hi : IntegrableOn (wave y) T.base :=
    (integrableOn_const (C := (1:ℝ)) T.vol_lt_top.ne).mono'
      (wave_cont y).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ (wave_norm y x).le)
  have h := HR.Tiling.integral_shift_invariant e T hi
    (fun x g ↦ by rw [wave_shift, hy, mul_one]) z
  simp_rw [wave_shift, hz, mul_neg_one, integral_neg] at h
  exact neg_eq_self.mp h



theorem poisson_ge {I : Type*} (y : I → ι → ℝ) (hy : Function.Injective y)
    (pairing : ∀ i g, ∃ n : ℤ, y i ⬝ᵥ e g = n) :
    ∑' i, gau 1 (y i) ≤ exp v * theta e := by
  classical
  have hp (i g) : wave (y i) (e g) = 1 := wave_integer (pairing i g)
  have ho (i j) : (∫ x in T.base, wave (y j) x * conj (wave (y i) x)) =
      if i = j then (exp v : ℂ) else 0 := by
    simp_rw [wave_sub]
    split
    · subst j
      simp [wave, T.vol_real]
    · rename_i h
      exact wave_zero T _ (fun g ↦ by rw [← wave_sub, hp, hp]; simp)
        (sub_ne_zero.mpr (fun he ↦ h (hy he.symm)))
  have : IsFiniteMeasure (volume.restrict T.base) := ⟨by simpa using T.vol_lt_top⟩
  obtain ⟨C,hC⟩ := P_bound T
  have h := bessel (exp_pos v) (fun i ↦ wave (y i))
    (fun i ↦ .of_bound (wave_cont _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ (wave_norm ..).le)) ho
    (fun x ↦ (P e x : ℂ)) (.of_bound P_meas.complex_ofReal.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ by rw [Complex.norm_real]; exact hC x))
  simp_rw [fun i ↦ wave_P T _ (hp i), tsum_mul_left, P_energy T] at h
  focus (rename_i _ri0 _ri1 _; exact (@Classical.byContradiction (@LE.le Real Real.instLE (@tsum Real I instAddCommMonoid (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I)) (@HMul.hMul Real Real Real (@instHMul Real instMul) (exp v) (@theta ι _ri0 G _ri1 e))) fun h_1 ↦ have _d0 : @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) → False := @Cash.Proof.hfalse Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d1 : ∀ (a b : Cash.Proof.Kind) (x y r : Real), @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) a x → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) b y → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x y r → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (a.add b) r := @Cash.Proof.hadd Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d2 : Real → Real → Real := @Cash.Proof.node Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d3 : Cash.Proof.Q → Real → Real := @Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d4 : Real → Real := _d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)); let _d5 : Real → Nat → Real → Real := @Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d6 : Real → Real := _d5 (exp v) (nat_lit 1); let _d7 : Real → Real := _d5 (@theta ι _ri0 G _ri1 e) (nat_lit 1); let _d8 : Real := @Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d9 : Real := _d5 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0)) (nat_lit 1) _d8; let _d10 : Real := _d7 _d9; let _d11 : Real := _d6 _d10; let _d12 : Real := _d4 _d11; let _d13 : Real → Real := _d3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)); let _d14 : Real → Real := _d5 (@tsum Real I instAddCommMonoid (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I)) (nat_lit 1); let _d15 : Real := _d14 _d9; let _d16 : Real := _d13 _d15; let _d17 : Real := _d2 _d12 _d16; let _d18 : Real := _d13 _d11; let _d19 : Real := _d4 _d15; let _d20 : Real := _d2 _d18 _d19; let _d21 : Real := @Cash.Proof.z Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d22 : ∀ (x y r : Real), @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt x → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt y → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x y r → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Kind.gt.mul Cash.Proof.Kind.gt) r := @Cash.Proof.hmul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt Cash.Proof.Kind.gt; let _d23 : Real := _d14 _d8; let _d24 : Real := _d13 _d23; let _d25 : Real := _d7 _d8; let _d26 : Real := _d6 _d25; let _d27 : Real := _d4 _d26; let _d28 : Real := _d2 _d24 _d27; let _d29 : Real := _d13 _d9; have _d30 : ∀ (k : Cash.Proof.Kind) (x y r : Real), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real (@SubNegMonoid.toSub Real (@AddGroup.toSubNegMonoid Real (@AddGroupWithOne.toAddGroup Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) y x) r → @Cash.Proof.cmp Real (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) k x y → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) k r := @Cash.Proof.certify Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d31 : ∀ (x y r : Real), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real (@SubNegMonoid.toSub Real (@AddGroup.toSubNegMonoid Real (@AddGroupWithOne.toAddGroup Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) y x) r → @Cash.Proof.cmp Real (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) Cash.Proof.Kind.gt x y → @Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt r := _d30 Cash.Proof.Kind.gt; have _d32 : ∀ (x y p q r : Real), @Eq Real x p → @Eq Real (@Neg.neg Real (@NegZeroClass.toNeg Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@SubtractionCommMonoid.toSubtractionMonoid Real (@AddCommGroup.toDivisionAddCommMonoid Real (@Ring.toAddCommGroup Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))))) y) q → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) p q r → @Eq Real (@HSub.hSub Real Real Real (@instHSub Real (@SubNegMonoid.toSub Real (@AddGroup.toSubNegMonoid Real (@AddGroupWithOne.toAddGroup Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) x y) r := @Cash.Proof.normSub Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d33 : ∀ (x : Real), @Eq Real x (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) x (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))) := @Cash.Proof.normAtom Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d34 : @Eq Real (@tsum Real I instAddCommMonoid (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I)) (@Cash.Proof.leaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@Cash.Proof.pre Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@tsum Real I instAddCommMonoid (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Cash.Proof.eps Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))) := _d33 (@tsum Real I instAddCommMonoid (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I)); have _d35 : ∀ (x p q : Real), @Eq Real x p → @Cash.Proof.AddOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) p q (@Cash.Proof.z Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) → @Eq Real (@Neg.neg Real (@NegZeroClass.toNeg Real (@SubNegZeroMonoid.toNegZeroClass Real (@SubtractionMonoid.toSubNegZeroMonoid Real (@SubtractionCommMonoid.toSubtractionMonoid Real (@AddCommGroup.toDivisionAddCommMonoid Real (@Ring.toAddCommGroup Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))))) x) q := @Cash.Proof.normNeg Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); let _d36 : Real := _d13 _d26; have _d37 : ∀ (x y p q r : Real), @Eq Real x p → @Eq Real y q → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) p q r → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))) x y) r := @Cash.Proof.normMul Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing); have _d38 : ∀ (y p q r : Real), @Eq Real (exp v) p → @Eq Real y q → @Cash.Proof.MulOK Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) p q r → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))) (exp v) y) r := _d37 (exp v); let _d39 : Real := _d6 _d8; _d0 (_d1 Cash.Proof.Kind.gt Cash.Proof.Kind.ge _d17 _d20 _d21 (_d22 _d28 _d29 _d17 (_d31 (@HMul.hMul Real Real Real (@instHMul Real instMul) (exp v) (@theta ι _ri0 G _ri1 e)) (@tsum Real I instAddCommMonoid (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I)) _d28 (_d32 (@tsum Real I instAddCommMonoid (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I)) (@HMul.hMul Real Real Real (@instHMul Real instMul) (exp v) (@theta ι _ri0 G _ri1 e)) _d24 _d27 _d28 _d34 (_d35 (@HMul.hMul Real Real Real (@instHMul Real instMul) (exp v) (@theta ι _ri0 G _ri1 e)) _d36 _d27 (_d38 (@theta ι _ri0 G _ri1 e) (_d13 _d39) (_d13 _d25) _d36 (_d33 (exp v)) (_d33 (@theta ι _ri0 G _ri1 e)) (@Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d39 _d25 _d26 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.preL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (exp v) _d8 _d25 _d25 (nat_lit 1) (@Cash.Proof.epsL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d25)) (@Eq.refl Bool true))) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d26 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true))) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24 _d27)) (@Cash.Proof.negLE Real linearOrder (@tsum Real I instAddCommMonoid (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I)) (@HMul.hMul Real Real Real (@instHMul Real instMul) (exp v) (@theta ι _ri0 G _ri1 e)) h_1)) (@Or.resolve_right (@Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt _d29) (@Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.ge (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d8)) (@Or.imp (@LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@Semiring.toMonoid Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0))) (@Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.gt _d29) (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real (@Cash.Proof.Setup.o Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))))) (@Cash.Proof.Holds Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) Cash.Proof.Kind.ge (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d8)) (fun h ↦ _d31 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0)) _d29 (_d32 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) _d29 _d21 _d29 (_d33 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0))) (_d35 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) _d21 _d21 (@Cash.Proof.normZero Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.azl Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d21)) (@Cash.Proof.azr Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d29)) h) (fun h ↦ _d30 Cash.Proof.Kind.ge (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d8) (_d32 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) _d21 (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d8) (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d8) (@Cash.Proof.normZero Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (_d35 (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _d8) (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d8) (@Eq.trans Real (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HMul.hMul Real Real Real (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@Inv.inv Real (@InvOneClass.toInv Real (@DivInvOneMonoid.toInvOneClass Real (@DivisionMonoid.toDivInvOneMonoid Real (@DivisionCommMonoid.toDivisionMonoid Real (@CommGroupWithZero.toDivisionCommMonoid Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _d8) (@Cash.Rules.div_rule Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (_d37 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@Inv.inv Real (@InvOneClass.toInv Real (@DivInvOneMonoid.toInvOneClass Real (@DivisionMonoid.toDivInvOneMonoid Real (@DivisionCommMonoid.toDivisionMonoid Real (@CommGroupWithZero.toDivisionCommMonoid Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real (@Cash.Proof.Setup.f Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (_d13 _d8) (_d3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _d8) (_d3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _d8) (@Cash.Proof.normOne Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing)) (@Cash.Proof.invConst Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (_d3 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) _d8) (_d3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _d8) (@Cash.Proof.normNat Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (nat_lit 2)) (@Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d8 _d8 _d8 (Cash.Proof.Q.mk (nat_lit 2) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.epsL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d8) (@Eq.refl Bool true))) (@Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d8 _d8 _d8 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (@Cash.Proof.epsL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d8) (@Eq.refl Bool true)))) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d8 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool true))) (@Cash.Proof.azl Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d8))) h) (@Cash.Rules.powFacts Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0)).2.1) fun h ↦ _d0 (_d1 Cash.Proof.Kind.ge Cash.Proof.Kind.gt (_d3 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) _d8) (_d3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _d8) _d21 h (_d22 (_d13 _d8) (_d3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _d8) (_d3 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) _d8) (@Cash.Proof.hpos Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.hpos Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool true)) (@Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d8 _d8 _d8 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (@Cash.Proof.epsL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d8) (@Eq.refl Bool true))) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d8 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 1)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool true)))) (@Cash.Proof.mulL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d24 _d27 _d29 _d16 _d12 _d17 (@Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d23 _d9 _d15 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.preL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@tsum Real I instAddCommMonoid (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I)) _d8 _d9 _d9 (nat_lit 1) (@Cash.Proof.epsL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d9)) (@Eq.refl Bool true)) (@Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d26 _d9 _d11 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Cash.Proof.preL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (exp v) _d25 _d9 _d10 (nat_lit 1) (@Cash.Proof.preL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@theta ι _ri0 G _ri1 e) _d8 _d9 _d9 (nat_lit 1) (@Cash.Proof.epsL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d9))) (@Eq.refl Bool true)) (@Cash.Proof.ajs Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d16 _d12))) (_d30 Cash.Proof.Kind.ge (@HMul.hMul Real Real Real (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@DivisionSemiring.toSemiring Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real instField)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0)) (@tsum Real I (@Semiring.toAddCommMonoid Real (@DivisionSemiring.toSemiring Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real instField)))) (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I))) (@HMul.hMul Real Real Real (@instHMul Real instMul) (exp v) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0)) (@theta ι _ri0 G _ri1 e))) _d20 (_d32 (@HMul.hMul Real Real Real (@instHMul Real instMul) (exp v) (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0)) (@theta ι _ri0 G _ri1 e))) (@HMul.hMul Real Real Real (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@DivisionSemiring.toSemiring Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real instField)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0)) (@tsum Real I (@Semiring.toAddCommMonoid Real (@DivisionSemiring.toSemiring Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real instField)))) (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I))) _d18 _d19 _d20 (_d38 (@HMul.hMul Real Real Real (@instHMul Real instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0)) (@theta ι _ri0 G _ri1 e)) (_d13 _d39) (_d13 _d10) _d18 (_d33 (exp v)) (_d37 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0)) (@theta ι _ri0 G _ri1 e) _d29 (_d13 _d25) (_d13 _d10) (_d33 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0))) (_d33 (@theta ι _ri0 G _ri1 e)) (@Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d9 _d25 _d10 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.preR Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@theta ι _ri0 G _ri1 e) _d9 _d8 _d9 (nat_lit 1) (@Cash.Proof.epsR Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d9)) (@Eq.refl Bool true))) (@Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d39 _d10 _d11 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.preL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (exp v) _d8 _d10 _d10 (nat_lit 1) (@Cash.Proof.epsL Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d10)) (@Eq.refl Bool true))) (_d35 (@HMul.hMul Real Real Real (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@DivisionSemiring.toSemiring Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real instField)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0)) (@tsum Real I (@Semiring.toAddCommMonoid Real (@DivisionSemiring.toSemiring Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real instField)))) (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I))) _d16 _d19 (_d37 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0)) (@tsum Real I instAddCommMonoid (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I)) _d29 _d24 _d16 (_d33 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@Fintype.card ι _ri0))) _d34 (@Cash.Proof.mLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d9 _d23 _d15 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Cash.Proof.preR Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) (@tsum Real I instAddCommMonoid (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real pseudoMetricSpace)) (fun i ↦ @gau ι _ri0 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real instOne)) (y i)) (SummationFilter.unconditional I)) _d9 _d8 _d9 (nat_lit 1) (@Cash.Proof.epsR Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d9)) (@Eq.refl Bool true))) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d15 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true))) (@Cash.Proof.aj Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d18 _d19)) h) (@Cash.Proof.both Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d12 _d16 _d18 _d19 _d21 _d21 _d21 (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d11 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.cLeaf Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d15 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (@Eq.refl Bool true)) (@Cash.Proof.azl Real (@Cash.Proof.Setup.mk Real instField linearOrder instIsStrictOrderedRing) _d21)))))

end OAI.NumberTheory.RankCircuits.Zeta
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Shifted -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Real MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace
open Zeta






private theorem equality {I E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    {V : ℝ} {w : I → E}
    (hw : ∀ i j, ⟪w i, w j⟫_ℂ = if i = j then (V:ℂ) else 0) {p : E}
    (sat : HasSum (fun i ↦ ‖⟪w i, p⟫_ℂ‖^2) (V * ‖p‖^2)) (q : E) :
    HasSum (fun i ↦ conj (⟪w i, p⟫_ℂ) * ⟪w i, q⟫_ℂ) (V * ⟪p, q⟫_ℂ) := by
  let S (s : Finset I) := ∑ i ∈ s, ⟪w i, p⟫_ℂ • w i
  let u := (V:ℂ) • p
  have hz (s) (i) (hi : i ∈ s) : ⟪w i, u - S s⟫_ℂ = 0 := by
    unfold u
    rw [inner_sub_right, inner_smul_right]
    simp [S, inner_smul_right, inner_sum, hw, hi, mul_comm]
  have key (s) : dist (S s) u ^ 2 =
      V * (V * ‖p‖^2 - ∑ i ∈ s, ‖⟪w i, p⟫_ℂ‖^2) := by
    have H : ⟪S s, u - S s⟫_ℂ = 0 := by
      unfold S
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [inner_smul_left, hz s i hi, mul_zero]
    rw [dist_comm, dist_eq_norm, ← Complex.ofReal_inj]
    push_cast
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u - S s)).symm.trans ?_
    rw [inner_sub_left, H, sub_zero]
    unfold u
    rw [inner_smul_left]
    simp only [S, inner_sub_right, inner_smul_right, inner_sum,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    simp_rw [← inner_conj_symm p (w _), Complex.mul_conj, ← Complex.sq_norm]
    push_cast; rfl
  have ht : Tendsto S atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    change Tendsto (fun s ↦ ∑ i ∈ s, ‖⟪w i, p⟫_ℂ‖^2) atTop (𝓝 (V * ‖p‖^2)) at sat
    have hh : Tendsto (fun s ↦ dist (S s) u ^ 2) atTop
        (𝓝 (V * (V * ‖p‖^2 - V * ‖p‖^2))) := by
      simp_rw [key]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub sat)
    simpa [Real.sqrt_sq dist_nonneg] using hh.sqrt
  change Tendsto _ atTop _
  simpa only [S, sum_inner, inner_smul_left, u, Complex.conj_ofReal] using
    ht.inner (𝕜 := ℂ) (tendsto_const_nhds (x := q))

variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Countable G]
  {e : G →+ (ι → ℝ)} {v : ℝ}
  (T : HR.Tiling e v)

private lemma corr (z : ι → ℝ) :
    (∫ x in T.base, P e (x+z) * P e x) =
      (1/2 : ℝ)^Fintype.card ι * ∑' g, gau 1 (z + e g) := by
  obtain ⟨C,hC⟩ := P_bound T
  have hi : Integrable (fun x ↦ P e (x+z) * gau 2 x) :=
    (int_gau (by norm_num)).bdd_mul
      (P_meas.comp (measurable_id'.add_const z)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ hC _)
  calc
    _ = ∫ x, P e (x+z) * gau 2 x := by
        rw [← T.integral_period hi]
        simp_rw [add_right_comm _ (e _) z, P_period, tsum_mul_left]
        rfl
    _ = ∑' g, ∫ x, gau 2 (x + (z + e g)) * gau 2 x := by
        simp_rw [P, ← tsum_mul_right, add_assoc]
        symm
        apply integral_tsum_of_summable_integral_norm
        · intro g
          simp_rw [gau_corr]
          exact ((int_gau (by norm_num)).comp_add_right _).mul_const _
        · simp_rw [norm_mul, Real.norm_of_nonneg (gau_pos ..).le, integral_corr]
          exact ((bounded T zero_lt_one).choose_spec z).1.mul_left _
    _ = _ := by simp_rw [integral_corr, tsum_mul_left]

private lemma cross (y : ι → ℝ) (hy : ∀ g, wave y (e g) = 1) (z : ι → ℝ) :
    conj (∫ x in T.base, (P e x : ℂ) * conj (wave y x)) *
      (∫ x in T.base, (P e (x+z) : ℂ) * conj (wave y x)) =
      ↑((1/2 : ℝ)^Fintype.card ι) * (wave y z * gau 1 y) := by
  have hi : IntegrableOn (fun x ↦ (P e x : ℂ) * conj (wave y x)) T.base := by
    obtain ⟨C,hC⟩ := P_bound T
    exact (integrableOn_const (C := C) T.vol_lt_top.ne).mono'
      (P_meas.complex_ofReal.mul (wave_cont y).star.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [wave_norm] using hC x)
  have h := HR.Tiling.integral_shift_invariant e T hi
    (fun x g ↦ by rw [P_period, wave_shift, hy, mul_one]) z
  simp_rw [wave_shift, map_mul, ← mul_assoc, integral_mul_const] at h
  have hz : conj (wave y z) * wave y z = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, wave_norm]; simp
  rw [← mul_one (∫ x in T.base, (P e (x+z) : ℂ) * _), ← hz, ← mul_assoc _ (conj _), h,
    ← mul_assoc, mul_comm (conj _), Complex.mul_conj, ← Complex.sq_norm, wave_P T y hy,
    Complex.ofReal_mul]
  ring

include T in
theorem shifted_poisson {I : Type} (y : I → ι → ℝ) (hy : Function.Injective y)
    (pairing : ∀ i g, ∃ n : ℤ, y i ⬝ᵥ e g = n)
    (sat : HasSum (fun i ↦ gau 1 (y i)) (exp v * theta e))
    (z : ι → ℝ) :
    HasSum (fun i ↦ wave (y i) z * gau 1 (y i))
      ((exp v : ℂ) * ↑(∑' g, gau 1 (z + e g))) := by
  have hp (i g) : wave (y i) (e g) = 1 := wave_integer (pairing i g)
  let μ := volume.restrict T.base
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using T.vol_lt_top⟩
  have W (i) : MemLp (wave (y i)) 2 μ :=
    .of_bound (wave_cont _).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ (wave_norm ..).le)
  have ho (i j) : ⟪(W i).toLp _, (W j).toLp _⟫_ℂ = if i = j then (exp v : ℂ) else 0 := by
    rw [inner_two]
    simp_rw [wave_sub]
    split
    · subst j
      simp [μ, wave, T.vol_real]
    · rename_i h
      exact wave_zero T _ (fun g ↦ by rw [← wave_sub, hp, hp]; simp)
        (sub_ne_zero.mpr (fun he ↦ h (hy he.symm)))
  obtain ⟨C,hC⟩ := P_bound T
  have hq (u) : MemLp (fun x ↦ (P e (x+u) : ℂ)) 2 μ :=
    .of_bound (P_meas.complex_ofReal.comp
      (measurable_id'.add_const u)).aestronglyMeasurable C
      (Eventually.of_forall fun _ ↦ (Complex.norm_real _).trans_le (hC _))
  have hf : MemLp (fun x ↦ (P e x : ℂ)) 2 μ := by simpa using hq 0
  have heq := equality ho (p := hf.toLp _) (by
    rw [norm_two hf]
    simp_rw [inner_two, μ, fun i ↦ wave_P T _ (hp i), P_energy T]
    rw [mul_left_comm (exp v)]
    exact sat.mul_left _) ((hq z).toLp _)
  simp_rw [inner_two, μ, fun i ↦ cross T _ (hp i) z, Complex.conj_ofReal,
    ← Complex.ofReal_mul, integral_complex_ofReal, corr T] at heq
  have hc : (↑((1/2 : ℝ)^Fintype.card ι) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_mul, mul_left_comm (exp v : ℂ)] at heq
  simpa only [inv_mul_cancel_left₀ hc] using heq.mul_left
    ((↑((1/2 : ℝ)^Fintype.card ι) : ℂ))⁻¹
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.Zeta.Lattice -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real NumberField Module
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

def offset : ℝ := finrank ℚ K * rdLog K / 2

abbrev Y := InfinitePlace K → ℝ

variable {K}

def sumArch (y : Y K) : ℝ := ∑ w, (w.mult : ℝ) * y w


def deg (J : FI K) (y : Y K) := offset K + mass J + sumArch y

lemma sumArch_eq (y : Y K) :
    sumArch y = ∑ σ : Arch K, y (.mk σ) := by
  classical
  unfold sumArch
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun σ ↦ y (.mk σ))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ y w)
    (fun _ h ↦ congrArg y (Finset.mem_filter.mp h).2), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

lemma det_basis (J : FI K) [DecidableEq (Arch K)] :
    |(Matrix.of (fun σ i ↦ hart σ ((latBasis J) i).val)).det| =
      exp (offset K + mass J) := by
  let b := (RingOfIntegers.basis K).reindex (HR.archIdx (integralBasis K))
  let b' := b.localizationLocalization ℚ ℤ⁰ K
  let a (i) := ((latBasis J) i).val
  have hd : Algebra.discr ℚ a =
      (FractionalIdeal.absNorm J.val)^2 * Algebra.discr ℚ b' := by
    have h := Algebra.discr_of_matrix_vecMul b' (b'.toMatrix a)
    rw [Basis.toMatrix_map_vecMul, ← Basis.det_apply] at h
    have hn : |b'.det a| = _ :=
      FractionalIdeal.abs_det_basis_change b J.val (latBasis J)
    rwa [← hn, sq_abs]
  apply (sq_eq_sq₀ (abs_nonneg _) (exp_pos _).le).mp
  rw [HR.hart_det a, hd]
  unfold b'
  rw [Algebra.discr_localizationLocalization, discr_eq_discr, Rat.cast_mul, Rat.cast_pow,
    abs_mul, abs_of_nonneg (sq_nonneg _), exp_add, mul_pow, mass, exp_log (absNorm_pos J),
    offset, pow_two (exp _), ← exp_add, add_halves, exp_rdLog, mul_comm]
  simp

def lat (J : FI K) (y : Y K) : Node J →+ (Arch K → ℝ) where
  toFun x σ := exp (y (.mk σ)) * hart σ x.val
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

omit [NumberField K] in
lemma lat_apply (J : FI K) (y : Y K) (x) (σ) :
    lat J y x σ = exp (y (.mk σ)) * hart σ x.val := rfl

lemma lat_tile (J : FI K) (y : Y K) : Nonempty (HR.Tiling (lat J y) (deg J y)) := by
  classical
  let e (σ : Arch K) := (Pi.evalAddMonoidHom (fun _ : Arch K ↦ ℝ) σ).comp (lat J y)
  have h : |(Matrix.of fun σ i ↦ e σ (latBasis J i)).det| = exp (deg J y) := by
    change |(Matrix.of fun σ i ↦ exp (y (.mk σ)) * hart σ (latBasis J i).val).det| = _
    have d := Matrix.det_mul_column (fun σ ↦ exp (y (.mk σ)))
        (Matrix.of fun σ i ↦ hart σ (latBasis J i).val)
    simp only [Matrix.of_apply] at d
    rw [d, ← exp_sum, abs_mul, abs_of_pos (exp_pos _), det_basis,
      ← sumArch_eq, mul_comm, ← exp_add]
    rfl
  exact ⟨(HR.tiling_basis e (latBasis J) (deg J y) h).choose⟩

lemma deg_dual (J : FI K) (y : Y K) :
    deg (dual J) (-y) = -deg J y := by
  simp only [deg, mass_dual, offset, sumArch, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

omit [NumberField K] in
lemma arch_mk_star (σ : Arch K) : InfinitePlace.mk (star σ) = InfinitePlace.mk σ :=
  InfinitePlace.mk_conjugate_eq σ

lemma qf_lat (J : FI K) (y : Y K) (x) :
    qf (lat J y x) = sumArch (fun w ↦ (exp (y w) * w x.val)^2) := by
  rw [sumArch_eq]
  simp_rw [qf, lat_apply, mul_pow]
  exact sum_weight_hart_sq x.val (fun σ ↦ exp (y (.mk σ)) ^ 2)
    (fun σ ↦ by rw [arch_mk_star])

lemma lat_inj (J : FI K) (y : Y K) : Function.Injective (lat J y) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  by_contra hn
  have hv : x.val ≠ 0 := fun h ↦ hn (Subtype.ext h)
  have : 0 < qf (lat J y x) := by
    rw [qf_lat, sumArch_eq]
    exact Finset.sum_pos (fun σ _ ↦ pow_pos
      (mul_pos (exp_pos _) ((InfinitePlace.mk σ).val.pos hv)) _) Finset.univ_nonempty
  simp [hx, qf] at this

lemma pairing (J : FI K) (y : Y K) (i : Node (dual J)) (g : Node J) :
    ∃ n : ℤ, (fun σ ↦ lat (dual J) (-y) i (star σ)) ⬝ᵥ lat J y g = n := by
  obtain ⟨n, hn⟩ :=
    (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) J.ne_zero).mp i.property _ g.property
  rw [Algebra.traceForm_apply, mul_comm] at hn
  refine ⟨n, ?_⟩
  refine Eq.trans ?_ ((hart_pairing g.val i.val).trans (by rw [← hn]; simp))
  unfold dotProduct
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  beta_reduce
  rw [lat_apply, lat_apply, Pi.neg_apply, arch_mk_star, exp_neg]
  field_simp

lemma gau_star (f : Arch K → ℝ) :
    gau 1 (fun σ ↦ f (star σ)) = gau 1 f := by
  have q : qf (fun σ ↦ f (star σ)) = qf f :=
    Equiv.sum_comp (star_involutive.toPerm (star : Arch K → _)) (fun σ ↦ (f σ)^2)
  rw [gau, q]; rfl

lemma theta_dual_le (J : FI K) (y : Y K) :
    theta (lat (dual J) (-y)) ≤ exp (deg J y) * theta (lat J y) := by
  have := countable_field K
  obtain ⟨T⟩ := lat_tile J y
  have hinj : Function.Injective (fun i σ ↦ lat (dual J) (-y) i (star σ)) := by
    intro a b h
    apply lat_inj (dual J) (-y)
    funext σ
    simpa using congrFun h (star σ)
  simpa only [gau_star, theta] using poisson_ge T _ hinj (pairing J y)

lemma theta_eq (J : FI K) (y : Y K) :
    theta (lat J y) = exp (-deg J y) * theta (lat (dual J) (-y)) := by
  have h := theta_dual_le (dual J) (-y)
  rw [dual_dual, neg_neg, deg_dual] at h
  refine le_antisymm h ?_
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact theta_dual_le J y

lemma theta_conv (J : FI K) (y : Y K) :
    Summable (fun x ↦ gau 1 (lat J y x)) := by
  have := countable_field K
  exact summable_theta (lat_tile J y).some

end OAI.NumberTheory.RankCircuits.Zeta
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.Zeta.Point -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real MeasureTheory NumberField
open scoped ENNReal

variable (K : Type*) [Field K] [NumberField K]

structure Point where
  J : FI K
  y : Y K

variable {K}

namespace Point

instance : MeasurableSpace (Point K) :=
  ⨅ J, MeasurableSpace.map (mk J) inferInstance

omit [NumberField K] in
lemma meas_mk (J : FI K) : Measurable (mk J) := by
  rw [measurable_iff_le_map]
  exact iInf_le (fun J ↦ MeasurableSpace.map (mk J) inferInstance) J

omit [NumberField K] in
lemma meas_of_mk {A : Type*} [MeasurableSpace A] {f : Point K → A}
    (h : ∀ J, Measurable (fun y ↦ f ⟨J,y⟩)) : Measurable f := by
  rw [measurable_iff_comap_le]
  refine le_iInf fun J s hs ↦ ?_
  obtain ⟨t,ht,rfl⟩ := hs
  exact h J ht

def vol : Measure (Point K) :=
  Measure.sum fun J ↦ volume.map (mk J)

lemma integrate {f : Point K → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂vol) = ∑' J, ∫⁻ y, f ⟨J,y⟩ := by
  rw [vol, lintegral_sum_measure]
  simp_rw [lintegral_map hf (meas_mk _)]

def D (p : Point K) : Point K := ⟨dual p.J, -p.y⟩

def shift (z : Y K) (p : Point K) : Point K := ⟨p.J, p.y + z⟩

def move (x : Kˣ) (p : Point K) : Point K := ⟨p.J / prin x, p.y + archLog x⟩

lemma meas_D : Measurable (@D K _ _) :=
  meas_of_mk fun J ↦ (meas_mk (dual J)).comp (by fun_prop)

omit [NumberField K] in
lemma meas_shift (z : Y K) : Measurable (shift z) :=
  meas_of_mk fun J ↦ (meas_mk J).comp (measurable_id'.add_const z)

lemma meas_move (x : Kˣ) : Measurable (move x) :=
  meas_of_mk fun J ↦ (meas_mk (J / prin x)).comp (measurable_id'.add_const (archLog x))

variable {f : Point K → ℝ≥0∞}

lemma integrate_D (hf : Measurable f) :
    (∫⁻ p, f (D p) ∂vol) = ∫⁻ p, f p ∂vol := by
  rw [integrate (hf.fun_comp meas_D), integrate hf]
  unfold D
  refine Eq.trans (tsum_congr (fun J ↦ lintegral_neg_eq_self (fun y ↦ f ⟨dual J,y⟩))) ?_
  exact (Function.Involutive.toPerm dual dual_dual).tsum_eq (fun J ↦ ∫⁻ y, f ⟨J,y⟩)

lemma integrate_shift (hf : Measurable f) (z : Y K) :
    (∫⁻ p, f (shift z p) ∂vol) = ∫⁻ p, f p ∂vol := by
  rw [integrate (hf.fun_comp (meas_shift z)), integrate hf]
  exact tsum_congr fun J ↦ lintegral_add_right_eq_self (fun y ↦ f ⟨J,y⟩) z

lemma integrate_move (hf : Measurable f) (x : Kˣ) :
    (∫⁻ p, f (move x p) ∂vol) = ∫⁻ p, f p ∂vol := by
  rw [integrate (hf.fun_comp (meas_move x)), integrate hf]
  refine Eq.trans (tsum_congr (fun J ↦
    lintegral_add_right_eq_self (fun y ↦ f ⟨J / prin x,y⟩) (archLog x))) ?_
  exact (Equiv.divRight (prin x)).tsum_eq (fun J ↦ ∫⁻ y, f ⟨J,y⟩)

lemma D_D (p : Point K) : D (D p) = p := by simp [D, dual_dual]

omit [NumberField K] in
lemma log_add (x y : Kˣ) : archLog (x*y) = archLog x + archLog y := by
  funext w
  rw [archLog, Units.val_mul, map_mul, log_mul (norm_place_pos w x).ne' (norm_place_pos w y).ne']
  rfl

lemma move_one (p : Point K) : move 1 p = p := by
  have e : archLog (1 : Kˣ) = 0 := by ext; simp [archLog]
  simp [move, e]

lemma move_move (x y : Kˣ) (p : Point K) :
    move y (move x p) = move (x*y) p := by
  simp [move, log_add, add_assoc, div_div]

lemma D_move (x : Kˣ) (p : Point K) :
    D (move x p) = move x⁻¹ (D p) := by
  have e : archLog x⁻¹ = -archLog x := by ext; simp [archLog]
  simp [D, move, e, div_eq_mul_inv, dual_mul, add_comm]

lemma shift_move (x : Kˣ) (z : Y K) (p : Point K) :
    shift z (move x p) = move x (shift z p) := by simp [shift, move, add_right_comm]

def b (p : Point K) := deg p.J p.y

lemma meas_b : Measurable (@b K _ _) := by
  refine meas_of_mk fun J ↦ ?_
  change Measurable (deg J)
  unfold deg sumArch; fun_prop

lemma b_D (p : Point K) : b (D p) = -b p := deg_dual ..

lemma sumArch_add (y z : Y K) : sumArch (y+z) = sumArch y + sumArch z := by
  simp [sumArch, mul_add, Finset.sum_add_distrib]

lemma b_shift (z : Y K) (p : Point K) : b (shift z p) = b p + sumArch z := by
  simp [b, deg, shift, sumArch_add, add_assoc]

lemma b_move (x : Kˣ) (p : Point K) : b (move x p) = b p := by
  have h : mass (prin x) = sumArch (archLog x) := mass_prin x
  simp [b, deg, move, div_eq_mul_inv, mass_mul, mass_inv, h, sumArch_add]
  ring

def weight (y : Y K) :=
  exp (-π * sumArch (fun w ↦ (exp (y w))^2))

open Classical in

def W (p : Point K) : ℝ≥0∞ :=
  if 1 ≤ p.J then ENNReal.ofReal (weight p.y) else 0

lemma meas_W : Measurable (@W K _ _) := by
  refine meas_of_mk fun J ↦ ?_
  by_cases h : 1 ≤ J
  · simp only [W, ite_eq_left h]
    unfold weight sumArch
    fun_prop
  · simp [W, h]


def sweep (g : Point K → ℝ≥0∞) (p : Point K) :=
  ∑' x : Kˣ, g (move x p)

lemma countable_units : Countable Kˣ := by
  have := countable_field K
  exact Units.val_injective.countable

lemma meas_sweep (hf : Measurable f) : Measurable (sweep f) := by
  have : Countable Kˣ := countable_units
  exact Measurable.tsum fun x ↦ hf.comp (meas_move x)

lemma sweep_move (x : Kˣ) (p : Point K) :
    sweep f (move x p) = sweep f p := by
  simp_rw [sweep, move_move]
  exact (Equiv.mulLeft x).tsum_eq (fun y ↦ f (move y p))

lemma W_support (p : Point K) (x : Kˣ) :
    0 < W (move x p) ↔ (x : K) ∈ p.J.val := by
  classical
  rw [W, ← prin_le, ← one_le_div p.J (prin x)]
  change ((0:ℝ≥0∞) < if 1 ≤ (move x p).J then _ else 0) ↔ 1 ≤ (move x p).J
  split <;> simp_all [weight, exp_pos]

lemma W_gau (p : Point K) (x : Kˣ) (hx : (x : K) ∈ p.J.val) :
    W (move x p) = ENNReal.ofReal (gau 1 (lat p.J p.y ⟨x,hx⟩)) := by
  have h : 1 ≤ (move x p).J := (one_le_div _ _).mpr ((prin_le _ _).mpr hx)
  rw [W, ite_eq_left h, weight, gau, qf_lat, mul_one]
  simp [move, exp_add, archLog, exp_log (norm_place_pos _ x)]

lemma theta_sweep (p : Point K) :
    ENNReal.ofReal (theta (lat p.J p.y)) = 1 + sweep W p := by
  classical
  rw [theta, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (gau_pos ..).le) (theta_conv ..),
    ENNReal.tsum_eq_add_tsum_ite (b := (0 : Node p.J))]
  rw [map_zero, show gau 1 (0 : Arch K → ℝ) = 1 by simp [gau, qf], ENNReal.ofReal_one]
  congr 1
  let i (x : Function.support (fun x ↦ W (move x p))) : Node p.J :=
    ⟨x.val,(W_support p x.val).mp (pos_iff_ne_zero.mpr x.property)⟩
  unfold sweep
  refine tsum_eq_tsum_of_ne_zero_bij i
    (fun _ _ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h))) ?_ ?_
  · intro g hg
    have hn : g.val ≠ 0 := by
      intro e
      obtain rfl : g = 0 := Subtype.ext e
      simp at hg
    exact ⟨⟨Units.mk0 g.val hn, ((W_support ..).mpr g.property).ne'⟩, rfl⟩
  · intro x
    have hx : i x ≠ 0 := fun h ↦ x.val.ne_zero (congrArg Subtype.val h)
    simpa only [ite_eq_right hx] using (W_gau p x.val (i x).property).symm

lemma poisson (p : Point K) :
    1 + sweep W p = ENNReal.ofReal (exp (-p.b)) * (1 + sweep W p.D) := by
  rw [← theta_sweep, ← theta_sweep, theta_eq, ENNReal.ofReal_mul (exp_pos _).le]
  rfl

lemma sweep_pos (p : Point K) : 0 < sweep W p := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (Arch K))
  let x := latBasis p.J σ
  have hx : x.val ≠ 0 := fun h ↦ (latBasis p.J).ne_zero σ (Subtype.ext h)
  exact ((W_support p (Units.mk0 x.val hx)).mpr x.property).trans_le (show _ ≤ sweep W p from ENNReal.le_tsum (f := fun u => W (move u p)) (Units.mk0 x.val hx))

lemma sweep_lt_top (p : Point K) : sweep W p < ⊤ :=
  (le_add_self.trans_eq (theta_sweep p).symm).trans_lt ENNReal.ofReal_lt_top

def partition (p : Point K) := W p / sweep W p

lemma meas_partition : Measurable (@partition K _ _) := meas_W.div (meas_sweep meas_W)

lemma partition_mul (p : Point K) : partition p * sweep W p = W p :=
  ENNReal.div_mul_cancel (sweep_pos p).ne' (sweep_lt_top p).ne

lemma unity (p : Point K) : sweep partition p = 1 := by
  rw [sweep]
  simp_rw [partition, sweep_move, div_eq_mul_inv, ENNReal.tsum_mul_right]
  exact ENNReal.div_self (sweep_pos p).ne' (sweep_lt_top p).ne

lemma exchange {g : Point K → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, f p * sweep g p ∂vol) = ∫⁻ p, sweep f p * g p ∂vol := by
  have : Countable Kˣ := countable_units
  simp_rw [sweep, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun x ↦ (hf.fun_mul (hg.fun_comp (meas_move x))).aemeasurable),
    lintegral_tsum (fun x ↦ ((hf.fun_comp (meas_move x)).fun_mul hg).aemeasurable)]
  refine Eq.trans ?_ ((Equiv.inv Kˣ).tsum_eq _)
  refine tsum_congr fun x ↦ ?_
  rw [← integrate_move (hf.fun_mul (hg.fun_comp (meas_move x))) x⁻¹]
  simp [move_move, move_one]

lemma swap {g : Point K → ℝ≥0∞} (hf : Measurable f)
    (hp : ∀ x p, f (move x p) = f p)
    (hg : Measurable g) (h : ∀ p, sweep g p = 1) :
    (∫⁻ p, f p * g p ∂vol) = ∫⁻ p, f p * partition p ∂vol := by
  have sw (p : Point K) : sweep (fun p ↦ f p * g p) p = f p := by
    simp_rw [sweep, hp, ENNReal.tsum_mul_left]
    exact (congrArg (f p * ·) (h p)).trans (mul_one _)
  simpa only [unity, mul_one, sw] using exchange (hf.fun_mul hg) meas_partition

lemma invariant_shift (z : Y K) (hf : Measurable f)
    (hp : ∀ x p, f (move x p) = f p) :
    (∫⁻ p, f (shift z p) * partition p ∂vol) = ∫⁻ p, f p * partition p ∂vol := by
  rw [← integrate_shift ((hf.fun_comp (meas_shift z)).fun_mul meas_partition) (-z)]
  have h (p) : shift z (shift (-z) p) = p := by simp [shift]
  simp_rw [h]
  refine swap hf hp (meas_partition.fun_comp (meas_shift (-z))) (fun p ↦ ?_)
  simp_rw [sweep, shift_move]
  exact unity _

lemma invariant_D (hf : Measurable f)
    (hp : ∀ x p, f (move x p) = f p) :
    (∫⁻ p, f (D p) * partition p ∂vol) = ∫⁻ p, f p * partition p ∂vol := by
  rw [← integrate_D ((hf.fun_comp meas_D).fun_mul meas_partition)]
  simp_rw [D_D]
  refine swap hf hp (meas_partition.fun_comp meas_D) (fun p ↦ ?_)
  simp_rw [sweep, D_move]
  exact ((Equiv.inv Kˣ).tsum_eq (fun x ↦ partition (move x (D p)))).trans (unity (D p))

end Point

end OAI.NumberTheory.RankCircuits.Zeta
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Theta -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Zeta Real
open scoped ComplexConjugate



variable {K : Type} [Field K] [NumberField K]

def smear (t : Y K) : K →+ Arch K → ℝ where
  toFun x σ := exp (t (.mk σ)) * hart σ x
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

def fleck (t : Y K) (x : K) := gau 1 (smear t x)

lemma fleck_pos (t : Y K) (x : K) : 0 < fleck t x := gau_pos ..

lemma fleck_zero (t : Y K) : fleck t 0 = 1 := by simp [fleck, gau, qf]

lemma fleck_summable (J : D K) (t : Y K) :
    Summable (fun x : J.lat ↦ fleck t x) := theta_conv J.fi t

lemma buzz_wave (I : Zeta.FI K) (t : Y K) (x : K) (y : Node I) :
    buzz (y.val * x) =
      Zeta.wave (fun σ ↦ lat I (-t) y (star σ)) (smear t x) := by
  rw [buzz, mul_comm _ x, Zeta.wave]
  congr 2
  rw [← Complex.ofReal_ratCast, ← hart_pairing]
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ by
    simp [smear, lat_apply, exp_neg]
    field_simp

lemma fleck_dual {I J : D K} (e : I.fi = dual J.fi) (t : Y K) (x : K) :
    HasSum (fun y : I.lat ↦ buzz (y.val * x) * fleck (-t) y)
      ((exp (Zeta.deg J.fi t) : ℂ) * ↑(∑' z : J.lat, fleck t (x+z))) := by
  have := countable_field K
  have hinj : Function.Injective (fun y σ ↦ lat (dual J.fi) (-t) y (star σ)) := by
    intro a b h
    apply lat_inj _ (-t)
    funext σ
    simpa using congrFun h (star σ)
  have h := shifted_poisson (lat_tile J.fi t).some _ hinj (pairing _ _) (by
    simp_rw [gau_star]
    rw [theta_eq J.fi, exp_neg, mul_inv_cancel_left₀ (exp_pos _).ne']
    exact (theta_conv ..).hasSum) (smear t x)
  simp_rw [gau_star] at h
  have hmemI (a : K) : a ∈ I.lat ↔ a ∈ (dual J.fi).val := by rw [← e]; rfl
  let eI : I.lat ≃ Node (dual J.fi) :=
    { toFun := fun y => ⟨y.val, (hmemI y.val).mp y.property⟩,
      invFun := fun y => ⟨y.val, (hmemI y.val).mpr y.property⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eJ : J.lat ≃ Node J.fi :=
    { toFun := fun z => ⟨z.val, z.property⟩,
      invFun := fun z => ⟨z.val, z.property⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← eI.hasSum_iff] at h
  have hfun : (fun y : I.lat ↦ buzz (y.val * x) * (fleck (-t) y : ℂ)) =
      (fun y : I.lat ↦ Zeta.wave (fun σ ↦ lat (dual J.fi) (-t) (eI y) (star σ)) (smear t x) *
        (gau 1 (lat (dual J.fi) (-t) (eI y)) : ℂ)) := by
    funext y
    have hbv := buzz_wave (dual J.fi) t x (eI y)
    change buzz (y.val * x) = _ at hbv
    rw [hbv]; rfl
  have hsum : (∑' z : J.lat, fleck t (x + z)) = ∑' z : Node J.fi, gau 1 (smear t x + lat J.fi t z) :=
    (tsum_congr fun z => by rw [fleck, map_add]; rfl).trans
      (eJ.tsum_eq (fun z : Node J.fi ↦ gau 1 (smear t x + lat J.fi t z)))
  rw [hfun, hsum]
  exact h

namespace Hecke

variable (H : Hecke K)

def theta (J : D K) (t : Y K) := ∑' x : J.lat, H.paint J x * fleck t x

lemma theta_sum (J : D K) (t : Y K) :
    HasSum (fun x : J.lat ↦ H.paint J x * fleck t x) (H.theta J t) :=
  ((fleck_summable J t).of_norm_bounded (fun x ↦ by
    rw [norm_mul, Complex.norm_of_nonneg (fleck_pos ..).le]
    exact mul_le_of_le_one_left (fleck_pos ..).le (H.paint_bound ..))).hasSum

lemma theta_cell (J : D K) (t : Y K) :
    H.theta J t = H.cellSum J (fun x ↦
      H.paint J x * ↑(∑' z : D.lat (J+H.F), fleck t (x+z))) := by
  have h := (J.repEquiv H.nn).hasSum_iff.mpr (H.theta_sum J t)
  rw [← h.tsum_eq, h.summable.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  beta_reduce
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun z ↦ ?_
  rw [Function.comp_apply, D.repEquiv_val, H.paint_period
    (show J.rep H.nn i + z - J.rep H.nn i ∈ D.lat _ by simp)]

lemma theta_dual {I J : D K} (h : H.pad = I + J) (t : Y K) :
    (exp (Zeta.deg (D.fi (J+H.F)) t) : ℂ) * H.theta J t =
      H.gauss * conj (H.theta I (-t)) := by
  have e : I.fi = dual (D.fi (J+H.F)) := by
    rw [← fi_dual, ← H.pad_add, h, add_assoc, add_sub_cancel_right]
  have hh : HasSum (fun y : I.lat ↦ H.four J y * fleck (-t) y)
      ((exp (Zeta.deg (D.fi (J+H.F)) t) : ℂ) * H.theta J t) := by
    rw [theta_cell]
    simp_rw [four, cellSum, Finset.sum_mul, Finset.mul_sum]
    exact hasSum_sum fun i _ ↦ by
      simp_rw [mul_assoc, mul_left_comm (↑(exp _) : ℂ) (H.paint ..)]
      exact (fleck_dual e t _).mul_left _
  exact hh.unique (((H.theta_sum I (-t)).star.mul_left H.gauss).congr_fun fun y ↦ by
    simp [H.four_eq h y.property, mul_assoc])

end Hecke

lemma offset_eq :
    offset K = log (different K).norm / 2 := by
  rw [different_norm, Rat.cast_natCast, offset]
  congr 1
  rw [← log_exp (_ * _), exp_rdLog]
  simp

def pt (J : D K) (t : Y K) : Point K := ⟨J.fi, t⟩
def pj (p : Point K) := FI.fac p.J

@[simp] lemma pj_pt (J : D K) (t : Y K) : pj (pt J t) = J := D.fac_fi _
@[simp] lemma pt_y (J : D K) (t : Y K) : (pt J t).y = t := rfl
@[simp] lemma pt_pj (p : Point K) : pt (pj p) p.y = p := by simp [pt,pj]

lemma pt_meas (J : D K) : Measurable (pt J) := Point.meas_mk J.fi

lemma pt_of_meas {A : Type} [MeasurableSpace A] {f : Point K → A}
    (h : ∀ J, Measurable (fun t ↦ f (pt J t))) : Measurable f :=
  Point.meas_of_mk fun I ↦ by simpa [pt] using h (FI.fac I)

lemma pt_move (J : D K) (t : Y K) (x : Kˣ) :
    (pt J t).move x = pt (J - divisor (x:K)) (t + archLog x) := by
  rw [pt, pt, D.fi_sub, fi_divisor]; rfl

lemma pt_rec {motive : Point K → Prop} (h : ∀ J t, motive (pt J t))
    (p : Point K) : motive p := pt_pj p ▸ h (pj p) p.y

namespace D
lemma ln_add (I J : D K) :
    log (D.norm (I+J)) = log I.norm + log J.norm := by
  rw [D.norm_add, Rat.cast_mul, log_mul (by exact_mod_cast I.norm_ne) (by exact_mod_cast J.norm_ne)]

lemma ln_neg (I : D K) : log (D.norm (-I)) = -log I.norm := by simp [D.norm_neg]

end D

namespace Hecke
variable (H : Hecke K)


def b (p : Point K) := p.b + log H.F.norm / 2
def turn (p : Point K) := pt (H.pad - pj p) (-p.y)

lemma ln_cond : log H.cond = log (different K).norm + log H.F.norm := by
  rw [cond, Rat.cast_mul, log_mul (by exact_mod_cast (different K).norm_ne)
    (by exact_mod_cast H.F.norm_ne)]

lemma b_pt (J : D K) (t : Y K) :
    H.b (pt J t) = log H.cond / 2 + log J.norm + sumArch t := by
  change offset K + log J.norm + sumArch t + _ = _
  rw [offset_eq, ln_cond]
  ring

lemma b_meas : Measurable H.b := Point.meas_b.add_const _

lemma b_move (x : Kˣ) (p : Point K) : H.b (p.move x) = H.b p := by simp [b,Point.b_move]

lemma turn_pt (J : D K) (t : Y K) :
    H.turn (pt J t) = pt (H.pad - J) (-t) := by simp [turn]

lemma turn_meas : Measurable H.turn :=
  pt_of_meas fun J ↦ by simp_rw [turn_pt]; exact (pt_meas _).comp (by fun_prop)

lemma turn_turn (p : Point K) : H.turn (H.turn p) = p := by simp [turn]

lemma b_turn (p : Point K) : H.b (H.turn p) = -H.b p := by
  induction p using pt_rec
  rw [turn_pt, b_pt, b_pt, sub_eq_add_neg, D.ln_add, norm_pad, Rat.cast_inv,
    log_inv, D.ln_neg]
  simp only [sumArch, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

lemma turn_move (x : Kˣ) (p : Point K) : H.turn (p.move x) = (H.turn p).move x⁻¹ := by
  have h : divisor (↑(x⁻¹) : K) = -divisor (x:K) := by
    rw [eq_neg_iff_add_eq_zero, ← divisor_mul (Units.ne_zero _) x.ne_zero, Units.inv_mul, divisor_one]
  have e : archLog x⁻¹ = -archLog x := by ext; simp [archLog]
  induction p using pt_rec
  rw [pt_move, turn_pt, turn_pt, pt_move, h, e]
  congr 1 <;> abel

def burst (p : Point K) := H.theta (pj p) p.y
lemma burst_turn (p : Point K) :
    (exp (H.b p) : ℂ) * H.burst p = H.root * conj (H.burst (H.turn p)) := by
  have ne : 0 < (H.F.norm : ℝ) := by exact_mod_cast H.F.norm_pos
  induction p using pt_rec
  rename_i J t
  simp only [turn_pt, burst, pj_pt, pt_y, root]
  rw [div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast (Real.sqrt_pos.2 ne).ne'),
    mul_right_comm, ← H.theta_dual (J := J) (by simp)]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.exp_half (log H.F.norm) |>.trans
    (congrArg Real.sqrt (exp_log ne)), ← exp_add]
  congr 2
  rw [b_pt, ln_cond]
  change _ = offset K + log (D.norm (J + H.F)) + _
  rw [offset_eq, D.ln_add]; ring
end Hecke
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Drip -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Zeta Real MeasureTheory
open scoped ComplexConjugate ENNReal

variable {K : Type} [Field K] [NumberField K]

private lemma sweep_zero_real {f : Point K → ℝ} (mf : Measurable f)
    (h : ∀ p : Point K, HasSum (fun x ↦ f (p.move x)) 0) :
    ∫ p, f p ∂Point.vol = 0 := by
  by_cases hi : Integrable f Point.vol
  swap; · exact integral_undef hi
  have ex (g : Point K → ℝ≥0∞) (mg : Measurable g) :
      ∫⁻ p, g p ∂Point.vol = ∫⁻ p, Point.sweep g p * p.partition ∂Point.vol := by
    rw [← Point.exchange mg Point.meas_partition]
    simp [Point.unity]
  have aux {a : Kˣ → ℝ} (ha : HasSum a 0) :
      ∑' x, ENNReal.ofReal (a x) = ∑' x, ENNReal.ofReal (-a x) := by
    have hp : Summable (fun x ↦ (a x)⁺) :=
      ha.summable.abs.of_nonneg_of_le (fun _ ↦ posPart_nonneg _) fun _ ↦
        max_le (le_abs_self _) (abs_nonneg _)
    have hn : HasSum (fun x ↦ (-a x)⁺) (∑' x, (a x)⁺) := by
      rw [← sub_zero (∑' x, (a x)⁺)]
      exact (hp.hasSum.sub ha).congr_fun fun x ↦ by
        rw [posPart_neg]
        linarith [posPart_sub_negPart (a x)]
    have eq := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ posPart_nonneg _) hn.summable
    rw [hn.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ posPart_nonneg _) hp] at eq
    simpa [posPart_def] using eq
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    ex _ mf.ennreal_ofReal, ex (fun x ↦ ENNReal.ofReal (-f x)) mf.neg.ennreal_ofReal]
  simp_rw [Point.sweep, fun p ↦ aux (h p), sub_self]

lemma sweep_zero {f : Point K → ℂ} (mf : Measurable f)
    (h : ∀ p : Point K, HasSum (fun x ↦ f (p.move x)) 0) :
    ∫ p, f p ∂Point.vol = 0 := by
  by_cases hi : Integrable f Point.vol
  swap; · exact integral_undef hi
  apply Complex.ext
  · exact (integral_re hi).symm.trans (sweep_zero_real
      (Complex.continuous_re.measurable.comp mf) fun p ↦ Complex.reCLM.hasSum (h p))
  · exact (integral_im hi).symm.trans (sweep_zero_real
      (Complex.continuous_im.measurable.comp mf) fun p ↦ Complex.imCLM.hasSum (h p))

lemma vol_pt :
    Point.vol = Measure.sum (fun J : D K ↦ volume.map (pt J)) := by
  let e : D K ≃ Zeta.FI K := ⟨D.fi,FI.fac,D.fac_fi,D.fi_fac⟩
  ext s hs
  rw [Point.vol, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  exact (e.tsum_eq (fun I ↦ (volume.map (Point.mk I)) s)).symm

lemma pt_pres {f : Point K → Point K} (e : D K ≃ D K) {g : Y K → Y K}
    (hg : MeasurePreserving g) (h : ∀ J t, f (pt J t) = pt (e J) (g t)) :
    MeasurePreserving f Point.vol Point.vol := by
  have m := pt_of_meas (f := f) (fun J ↦ by simp_rw [h]; exact (pt_meas _).comp hg.measurable)
  refine ⟨m, ?_⟩
  ext s hs
  rw [Measure.map_apply m hs, vol_pt, Measure.sum_apply _ (m hs), Measure.sum_apply _ hs]
  symm
  rw [← e.tsum_eq]
  refine tsum_congr fun J ↦ ?_
  rw [Measure.map_apply (pt_meas _) hs, Measure.map_apply (pt_meas _) (m hs),
    ← hg.measure_preimage ((pt_meas _ hs).nullMeasurableSet)]
  congr 1
  ext; simp [h]

lemma pres_int {f : Point K → ℂ} {L : Point K → Point K}
    (m : MeasurePreserving L Point.vol Point.vol) (h : Measurable f) :
    ∫ p, f (L p) ∂Point.vol = ∫ p, f p ∂Point.vol := by
  rw [← integral_map m.measurable.aemeasurable h.aestronglyMeasurable, m.map_eq]

namespace Hecke
variable (H : Hecke K)

lemma turn_pres : MeasurePreserving H.turn Point.vol Point.vol :=
  pt_pres (Equiv.subLeft H.pad) (Measure.measurePreserving_neg _) (H.turn_pt)

lemma drift (I : D K) : ∃ L : Point K → Point K, MeasurePreserving L Point.vol Point.vol ∧
    (∀ p, H.b (L p) = H.b p) ∧ (∀ p, pj (L p) = pj p - I) ∧
    (∀ p x, L (p.move x) = (L p).move x) := by
  let t : Y K := fun _ ↦ log I.norm / Fintype.card (Arch K)
  have ht : sumArch t = log I.norm := by
    rw [sumArch_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity)]
  refine ⟨fun p ↦ pt (pj p - I) (p.y+t), pt_pres (Equiv.subRight I)
    (measurePreserving_add_right volume t) (by simp), ?_, by simp, ?_⟩
  · intro p; induction p using pt_rec
    simp [b_pt, Point.sumArch_add, ht, sub_eq_add_neg, D.ln_add, D.ln_neg]
    ring
  · intro p x; induction p using pt_rec; simp [pt_move, sub_right_comm _ I,
/- -/ add_right_comm _ t]

def origin (p : Point K) := H.paint (pj p) 0

lemma cancel (ne : H ≠ 0) {f : Point K → ℂ} (mf : Measurable f)
    (g k : ℝ → ℂ)
    (hs : ∀ p : Point K, HasSum (fun x ↦ f (p.move x))
      (g (H.b p) * H.origin p + k (H.b p) * conj (H.origin (H.turn p)))) :
    ∫ p, f p ∂Point.vol = 0 := by
  by_cases hi : Integrable f Point.vol
  swap; · exact integral_undef hi
  obtain ⟨I,hI,h⟩ : ∃ I, Away H.F.bad I ∧ H.χ I ≠ 0 := by
    by_contra! nh; exact ne (H.eq_zero nh)
  obtain ⟨L,m,b,j,c⟩ := H.drift I
  have he : (∫ p, f (L p) - glow (H.χ I) * f p ∂Point.vol) = 0 := by
    refine sweep_zero ((mf.comp m.measurable).sub (measurable_const.mul mf)) fun p ↦ ?_
    simp_rw [c]
    have g' := (hs (L p)).sub ((hs p).mul_left (glow (H.χ I)))
    simp only [b, origin, turn, pj_pt, j] at g'
    rw [show H.pad - (pj p - I) = H.pad - pj p - (-I) by abel,
      H.paint_shift _ hI, H.paint_shift _ hI.neg, map_neg, glow_neg, map_mul,
      starRingEnd_self_apply, mul_add (glow _), mul_left_comm (glow _) (g _),
      mul_left_comm (glow _) (k _), sub_self] at g'
    exact g'
  rw [integral_sub (show Integrable (fun p ↦ f (L p)) _ from
    m.integrable_comp_of_integrable hi) (hi.const_mul _), pres_int m mf,
    integral_const_mul, ← one_sub_mul] at he
  exact (mul_eq_zero.mp he).resolve_left
    (sub_ne_zero.mpr (Ne.symm (mt glow_eq_one.mp h)))


def drip (p : Point K) := Paint.ink H.F.bad H.χ (-pj p) * Point.weight p.y

lemma drip_meas : Measurable H.drip := pt_of_meas fun J ↦ by
  simp only [drip, pj_pt, pt_y, Point.weight, sumArch]
  fun_prop

lemma drip_move (J : D K) (t : Y K) (x : Kˣ) :
    H.drip ((pt J t).move x) =
      if (x:K) ∈ J.lat then H.paint J x * fleck t x else 0 := by
  simp only [pt_move, drip, pj_pt, pt_y, neg_sub, Paint.ink, sub_nonneg,
    ← lat_iff x.ne_zero, ← H.paint_val]
  split
  · rename_i h
    change _ = H.paint J x * ↑(gau 1 (lat J.fi t ⟨x,h⟩))
    rw [Point.weight, gau, qf_lat]
    simp [archLog, exp_add, exp_log (norm_place_pos _ x)]
  · exact zero_mul _

lemma drip_sum (p : Point K) :
    HasSum (fun x ↦ H.drip (p.move x)) (H.burst p - H.origin p) := by
  induction p using pt_rec
  rename_i J t
  let f (x : K) := if x ∈ J.lat then H.paint J x * fleck t x else 0
  have h : HasSum f (H.theta J t) := by
    rw [← (Subtype.val_injective (p := fun x ↦ x ∈ J.lat)).hasSum_iff
      (fun x hx ↦ ite_eq_right (fun he ↦ hx ⟨⟨x,he⟩,rfl⟩))]
    exact (H.theta_sum J t).congr_fun fun x ↦ ite_eq_left x.property
  have h0 : f 0 = H.paint J 0 := by simp [f,fleck_zero]
  have hs := (Units.val_injective.hasSum_iff (fun x hx ↦ by
    have hx' : x = 0 := by by_contra ne; exact hx ⟨Units.mk0 _ ne,rfl⟩
    simp [hx',h0])).mpr (h.sub (hasSum_ite_eq (0:K) (H.paint J 0)))
  simp only [burst, origin, pj_pt, pt_y]
  exact hs.congr_fun fun x ↦ by simp [drip_move,f]

def rain (g : ℝ → ℂ) (p : Point K) := g (H.b p) * H.drip p

lemma rain_meas {g : ℝ → ℂ} (m : Measurable g) : Measurable (H.rain g) :=
  (m.comp H.b_meas).mul H.drip_meas

lemma rain_sum (g : ℝ → ℂ) (p : Point K) :
    HasSum (fun x ↦ H.rain g (p.move x))
      (g (H.b p) * (H.burst p - H.origin p)) := by
  simp_rw [rain,b_move]
  exact (H.drip_sum p).mul_left _

theorem rain_flip (ne : H ≠ 0) {g k : ℝ → ℂ} (mg : Measurable g) (mk : Measurable k)
    (he : ∀ r, g r = conj (k (-r)) * exp r)
    (ig : Integrable (H.rain g) Point.vol)
    (ik : Integrable (H.rain k) Point.vol) :
    (∫ p, H.rain g p ∂Point.vol) = H.root * conj (∫ p, H.rain k p ∂Point.vol) := by
  rw [← pres_int H.turn_pres (H.rain_meas mk), ← integral_conj, ← integral_const_mul,
    ← sub_eq_zero, ← integral_sub ig
      (show Integrable (fun a ↦ H.root * conj (H.rain k (H.turn a))) Point.vol from
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp (H.turn_pres.integrable_comp_of_integrable ik)).const_mul H.root)]
  refine H.cancel ne ((H.rain_meas mg).sub (measurable_const.mul
    (Complex.continuous_conj.measurable.comp ((H.rain_meas mk).comp H.turn_meas)))) (fun r ↦ -g r)
    (fun r ↦ H.root * conj (k (-r))) (fun p ↦ ?_)
  simp_rw [turn_move]
  have eq : g (H.b p) * (H.burst p - H.origin p) -
      H.root * conj (k (H.b (H.turn p)) * (H.burst (H.turn p) - H.origin (H.turn p))) =
      -g (H.b p) * H.origin p +
        H.root * conj (k (-H.b p)) * conj (H.origin (H.turn p)) := by
    rw [he, b_turn, map_mul, map_sub]
    linear_combination conj (k (-H.b p)) * H.burst_turn p
  rw [← eq]
  exact (H.rain_sum g p).sub
    (((Equiv.inv Kˣ).hasSum_iff.mpr (H.rain_sum k (H.turn p))).star.mul_left _)


lemma rain_unit {g : ℝ → ℂ} (m : Measurable g)
    (h : (∫ p, H.rain g p ∂Point.vol) ≠ 0) : ‖H.root‖ = 1 := by
  by_cases ne : H = 0
  · simp [ne]
  obtain ⟨p,hp⟩ : ∃ p, H.burst p ≠ 0 := by
    by_contra! hn
    exact h (H.cancel ne (H.rain_meas m) (fun r ↦ -g r) (fun _ ↦ 0)
      (fun p ↦ by simpa [hn] using H.rain_sum g p))
  have ha := congrArg norm (H.burst_turn p)
  have hb := congrArg norm (H.burst_turn (H.turn p))
  simp only [turn_turn, b_turn, norm_mul, Complex.norm_of_nonneg (exp_pos _).le,
    Complex.norm_conj] at ha hb
  rw [exp_neg] at hb
  have he : 0 < exp (H.b p) := exp_pos _
  have h2 : ‖H.burst (H.turn p)‖ = exp (H.b p) * (‖H.root‖ * ‖H.burst p‖) := by
    have hmul := congrArg (exp (H.b p) * ·) hb
    rwa [← mul_assoc, mul_inv_cancel₀ he.ne', one_mul] at hmul
  rw [h2] at ha
  have hpos : 0 < exp (H.b p) * ‖H.burst p‖ := mul_pos he (norm_pos_iff.mpr hp)
  have hsq : ‖H.root‖ ^ 2 = 1 := by nlinarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).mp hsq
end Hecke
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Ascent -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical



open DirSeries Filter
open scoped Topology ComplexConjugate

open scoped Real

def ramp (B : ℝ) (s : ℂ) := Real.exp (B*(1+‖s‖))

lemma ramp_add (B C : ℝ) (s : ℂ) : ramp (B+C) s = ramp B s * ramp C s := by
  simp [ramp,add_mul,Real.exp_add]

lemma ramp_le {B C : ℝ} (h : B ≤ C) (s : ℂ) : ramp B s ≤ ramp C s :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))

lemma one_le_ramp {B : ℝ} (h : 0 ≤ B) (s : ℂ) : 1 ≤ ramp B s :=
  Real.one_le_exp (by positivity)

lemma le_ramp {B : ℝ} (h : 0 ≤ B) (s : ℂ) : B ≤ ramp B s := by
  exact ((lt_add_one B).le.trans (Real.add_one_le_exp _)).trans
    (Real.exp_le_exp.mpr (le_mul_of_one_le_right h (le_add_of_nonneg_right (norm_nonneg _))))

def Rises (f : ℂ → ℂ) : Prop :=
  ∀ a b : ℝ, ∃ B, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ ramp B s

def Anchor (f : ℂ → ℂ) : Prop :=
  ∃ B, ∀ s : ℂ, s.re = 3/2 → ramp B s ≤ ‖f s‖

variable {f g : ℂ → ℂ}

namespace Rises

lemma pos (h : Rises f) (a b : ℝ) :
    ∃ B > 0, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ ramp B s :=
  let ⟨B,hB⟩ := h a b
  ⟨max B 1,by positivity,fun s l r ↦ (hB s l r).trans (ramp_le (le_max_left ..) _)⟩

lemma of_bdd (h : ∀ a b : ℝ, ∃ B : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ B) :
    Rises f := fun a b ↦
  let ⟨B,hB⟩ := h a b
  ⟨B,fun s l r ↦ (hB s l r).trans (le_ramp ((norm_nonneg _).trans (hB s l r)) _)⟩

lemma const (c : ℂ) : Rises (fun _ ↦ c) :=
  of_bdd (fun _ _ ↦ ⟨_, fun _ _ _ ↦ le_rfl⟩)

lemma self : Rises (fun s ↦ s) := fun _ _ ↦
  ⟨1,fun s _ _ ↦ ((lt_add_one _).le.trans (Real.add_one_le_exp _)).trans (Real.exp_le_exp.mpr (by linarith))⟩

lemma mul (h : Rises f) (j : Rises g) : Rises (fun s ↦ f s * g s) := fun a b ↦
  let ⟨B,i⟩ := h a b
  let ⟨C,k⟩ := j a b
  ⟨B+C,fun s l r ↦ by
    rw [norm_mul,ramp_add]
    exact mul_le_mul (i _ l r) (k _ l r) (norm_nonneg _) (Real.exp_pos _).le⟩

lemma add (h : Rises f) (j : Rises g) : Rises (fun s ↦ f s + g s) := by
  intro a b
  obtain ⟨B,i⟩ := h a b
  obtain ⟨C,k⟩ := j a b
  refine ⟨2+max B C,fun s l r ↦ (norm_add_le ..).trans ?_⟩
  rw [ramp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_ramp (by norm_num : (0:ℝ) ≤ 2) s)
    (Real.exp_pos _).le)
  rw [two_mul]
  exact add_le_add ((i _ l r).trans (ramp_le (le_max_left ..) _))
    ((k _ l r).trans (ramp_le (le_max_right ..) _))

lemma bar (h : Rises f) : Rises (fun s ↦ conj (f (conj s))) := fun a b ↦
  let ⟨B,i⟩ := h a b
  ⟨B,fun s l r ↦ by simpa [ramp] using i (conj s) l r⟩

end Rises

namespace Anchor

lemma mul (h : Anchor f) (j : Anchor g) : Anchor (fun s ↦ f s * g s) :=
  let ⟨B,i⟩ := h
  let ⟨C,k⟩ := j
  ⟨B+C,fun s l ↦ by
    rw [norm_mul,ramp_add]
    exact mul_le_mul (i _ l) (k _ l) (Real.exp_pos _).le (norm_nonneg _)⟩

lemma of_lower {c : ℝ} (hc : 0 < c) (h : ∀ s : ℂ, s.re = 3/2 → c ≤ ‖f s‖) :
    Anchor f := by
  refine ⟨min (Real.log c) 0, fun s l ↦ le_trans ?_ (h _ l)⟩
  rw [ramp,← Real.le_log_iff_exp_le hc,mul_add,mul_one]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (min_le_right ..) (norm_nonneg _))).trans
    (min_le_left ..)

lemma one : Anchor (fun _ ↦ 1) := of_lower one_pos (by simp)

lemma bar (h : Anchor f) : Anchor (fun s ↦ conj (f (conj s))) :=
  let ⟨B,i⟩ := h
  ⟨B,fun s l ↦ by simpa [ramp] using i (conj s) l⟩

lemma pow (h : Anchor f) (n : ℕ) : Anchor (fun s ↦ f s ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma ne (h : Anchor f) {s : ℂ} (hs : s.re = 3/2) : f s ≠ 0 :=
  let ⟨_,i⟩ := h
  norm_pos_iff.mp ((Real.exp_pos _).trans_le (i _ hs))

end Anchor

lemma gamma_line {s : ℂ} (hs : s.re = 3/2) :
    ‖Complex.Gamma s‖^2 =
      ‖s-1‖^2 * (π / Real.cosh (π*s.im)) := by
  have half : (s-1).re = 1/2 := by simp [hs]; norm_num
  have ne : s-1 ≠ 0 := by intro h; rw [h] at half; norm_num at half
  have up := Complex.Gamma_add_one (s-1) ne
  rw [sub_add_cancel] at up
  rw [up,norm_mul,mul_pow]
  congr 1
  have r := Complex.Gamma_mul_Gamma_one_sub (s-1)
  have eq : (π:ℂ) * (s-1) = π/2 - -((π:ℂ)*s.im*Complex.I) := by
    apply Complex.ext <;> simp [hs]; ring
  rw [show 1-(s-1) = conj (s-1) by apply Complex.ext <;> simp; linarith,
    Complex.Gamma_conj, eq,Complex.sin_pi_div_two_sub,Complex.cos_neg, Complex.cos_mul_I,
    ← Complex.ofReal_mul,← Complex.ofReal_cosh] at r
  have := congrArg norm r
  rwa [norm_mul, Complex.norm_conj, ← sq,norm_div, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le] at this

lemma gamma_anchor : Anchor Complex.Gamma := by
  refine ⟨-π,fun s hs ↦ ?_⟩
  rw [← sq_le_sq₀ (show 0 ≤ ramp (-π) s from (Real.exp_pos _).le) (norm_nonneg _), gamma_line hs,
    ← mul_div_assoc, le_div_iff₀ (Real.cosh_pos _)]
  have bound : Real.cosh (π*s.im) ≤ Real.exp (π*‖s‖) := by
    have m : π*s.im ≤ π*‖s‖ := by gcongr; exact Complex.im_le_norm _
    have n : -(π*s.im) ≤ π*‖s‖ := by
      rw [← mul_neg]
      gcongr
      simpa using Complex.im_le_norm (-s)
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr m,Real.exp_le_exp.mpr n]
  calc
    _ ≤ (ramp (-π) s)^2 * Real.exp (π*‖s‖) := by gcongr
    _ ≤ Real.exp (-1) := by
      rw [ramp,sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith [Real.two_le_pi,mul_nonneg Real.pi_pos.le (norm_nonneg s)]
    _ ≤ 1/2 := by
      rw [Real.exp_neg,← one_div]; gcongr
      linarith [Real.add_one_le_exp 1]
    _ ≤ (1/2)^2 * π := by linarith [Real.two_le_pi]
    _ ≤ _ := by
      gcongr
      apply le_trans _ (Complex.re_le_norm _)
      simp [hs]; norm_num

def wave (r : ℝ) (s : ℂ) := Complex.exp (s*r)

lemma diff_wave (r : ℝ) : Differentiable ℂ (wave r) := by unfold wave; fun_prop

lemma wave_ne (r : ℝ) (s : ℂ) : wave r s ≠ 0 := Complex.exp_ne_zero _

lemma norm_wave (r : ℝ) (s : ℂ) : ‖wave r s‖ = Real.exp (s.re*r) := by
  rw [wave,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

lemma wave_add (r t : ℝ) (s : ℂ) : wave (r+t) s = wave r s * wave t s := by
  rw [wave,Complex.ofReal_add,mul_add,Complex.exp_add]; rfl

lemma anchor_wave (r : ℝ) : Anchor (wave r) :=
  Anchor.of_lower (Real.exp_pos (3/2*r)) (fun s h ↦ by rw [norm_wave,h])

lemma wave_conj (r : ℝ) (s : ℂ) : wave r (conj s) = conj (wave r s) := by
  rw [wave,wave,← Complex.exp_conj,map_mul,Complex.conj_ofReal]

def diskGamma (s : ℂ) := wave (-Real.log (2*π)) s * Complex.Gamma s

lemma diskGamma_ne {s : ℂ} (hs : 0 < s.re) : diskGamma s ≠ 0 :=
  mul_ne_zero (wave_ne _ _) (Complex.Gamma_ne_zero_of_re_pos hs)

lemma diskGamma_conj (s : ℂ) : diskGamma (conj s) = conj (diskGamma s) := by
  rw [diskGamma,diskGamma,wave_conj,Complex.Gamma_conj,map_mul]

lemma diskGamma_anchor : Anchor diskGamma := (anchor_wave _).mul gamma_anchor

lemma diff_diskGamma {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ diskGamma s := by
  apply (diff_wave _ _).mul (Complex.differentiableAt_Gamma _ _)
  rintro m rfl
  simp at hs
  linarith

lemma diff_diskGamma_inv : Differentiable ℂ (fun s ↦ (diskGamma s)⁻¹) := by
  unfold diskGamma; simp only [mul_inv_rev]
  exact Complex.differentiable_one_div_Gamma.mul ((diff_wave _).inv (wave_ne _))

lemma echo_anchor (E : Echo) : Anchor E.L :=
  let ⟨_,hc,h⟩ := E.L_lower (by norm_num : (1:ℝ) < 3/2)
  Anchor.of_lower hc (fun s hs ↦ h s hs.ge)
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Mirror -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical






open DirSeries Filter
open scoped Topology ComplexConjugate


def scale (N : ℚ) := wave (Real.log N / 2)

lemma scale_ne (N : ℚ) (s : ℂ) : scale N s ≠ 0 := wave_ne _ _
lemma diff_scale (N : ℚ) : Differentiable ℂ (scale N) := diff_wave _
lemma anchor_scale (N : ℚ) : Anchor (scale N) := anchor_wave _
lemma scale_conj (N : ℚ) (s : ℂ) : scale N (conj s) = conj (scale N s) := wave_conj _ _

@[simp] lemma scale_one (s : ℂ) : scale 1 s = 1 := by simp [scale,wave]

lemma scale_mul {N M : ℚ} (n : 0 < N) (m : 0 < M) (s : ℂ) :
    scale (N*M) s = scale N s * scale M s := by
  unfold scale
  rw [Rat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div, wave_add]

def completed (E : Echo) (d : ℤ) (N : ℚ) (s : ℂ) :=
  scale N s * diskGamma s ^ d * E.L s

lemma completed_ne (E : Echo) (d : ℤ) (N : ℚ) {s : ℂ} (hs : 0 < s.re) :
    completed E d N s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (scale_ne _ _) (zpow_ne_zero _ (diskGamma_ne hs))) (E.L_ne _)

lemma diff_completed (E : Echo) (d : ℤ) (N : ℚ) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (completed E d N) s :=
  let h := lt_trans zero_lt_one hs
  ((diff_scale _ _).mul ((diff_diskGamma h).zpow (Or.inl (diskGamma_ne h)))).mul
    (E.hasDerivAt hs).differentiableAt

lemma anchor_completed (E : Echo) (d : ℕ) (N : ℚ) :
    Anchor (completed E d N) := by
  unfold completed; simp only [zpow_natCast]
  exact ((anchor_scale _).mul (diskGamma_anchor.pow d)).mul (echo_anchor E)


def flip (A : ℂ → ℂ) (s : ℂ) := conj (A (1-conj s))

lemma diff_bar {A : ℂ → ℂ} (h : Differentiable ℂ A) :
    Differentiable ℂ (fun s ↦ conj (A (conj s))) :=
  fun s ↦ by
    have := (h (conj s)).conj_conj
    rw [RCLike.conj_conj] at this
    exact this

lemma diff_flip {A : ℂ → ℂ} (h : Differentiable ℂ A) :
    Differentiable ℂ (flip A) := diff_bar (h.comp (differentiable_const _ |>.sub differentiable_id))

structure Reflect (E : Echo) (d : ℤ) (N : ℚ) (μ : ℂ) (A B : ℂ → ℂ) : Prop where
  pos : 0 < N
  da : Differentiable ℂ A
  db : Differentiable ℂ B
  upperA : Rises A
  upperB : Rises B
  anchorA : Anchor A
  anchorB : Anchor B
  eq : ∀ s : ℂ, 1 < s.re → A s = completed E d N s * B s
  ne : ∀ s : ℂ, 1 < s.re → B s ≠ 0
  fe : ∀ s, A s * flip B s = μ * flip A s * B s

def Mirror (E : Echo) (d : ℤ) (N : ℚ) (μ : ℂ) :=
  ∃ A B, Reflect E d N μ A B

variable {E F : Echo} {d e : ℤ} {N M : ℚ} {μ ν : ℂ} {A B : ℂ → ℂ}

lemma entire_unique (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    {z : ℂ} (h : ∃ᶠ s in 𝓝[≠] z, A s = B s) (s : ℂ) : A s = B s :=
  congrFun (AnalyticOnNhd.eq_of_frequently_eq (fun s _ ↦ ha.analyticAt s)
    (fun s _ ↦ hb.analyticAt s) h) s

lemma entire_right (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (h : ∀ s : ℂ, 1 < s.re → A s = B s) (s : ℂ) : A s = B s := by
  refine entire_unique ha hb (z := 2) (Eventually.frequently ?_) _
  exact (Complex.continuous_re.continuousAt.continuousWithinAt.eventually
    (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))).mono h

lemma entire_ne (ha : Differentiable ℂ A) {s : ℂ} (h : A s ≠ 0) (z : ℂ) :
    ∀ᶠ x in 𝓝[≠] z, A x ≠ 0 :=
  not_frequently.mp fun f ↦ h (entire_unique ha (differentiable_const _) f s)

lemma Reflect.also_ne (h : Reflect E d N μ A B) (s : ℂ) (hs : 1 < s.re) : A s ≠ 0 := by
  rw [h.eq s hs]
  exact mul_ne_zero (completed_ne _ _ _ (lt_trans zero_lt_one hs)) (h.ne s hs)

lemma Reflect.flip_ne (h : Reflect E d N μ A B) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, flip B s ≠ 0 :=
  entire_ne (diff_flip h.db) (s := -1)
    ((map_ne_zero _).mpr (h.ne (1-conj (-1)) (by norm_num))) z

lemma Reflect.norm (h : Reflect E d N μ A B) : ‖μ‖ = 1 := by
  obtain ⟨s,hb,ha⟩ := ((h.flip_ne 0).and
    (entire_ne h.da (h.also_ne 2 (by norm_num)) 0)).exists
  have e1 := congrArg (‖·‖) (h.fe s)
  have e2 := congrArg (‖·‖) (h.fe (1-conj s))
  simp [flip] at e1 e2
  have : ‖μ‖^2 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb))
    rw [flip, RCLike.norm_conj,one_mul]
    linear_combination -‖μ‖*e2 - e1
  nlinarith [norm_nonneg μ]

@[simp] lemma completed_zero (s : ℂ) : completed 0 0 1 s = 1 := by simp [completed]

lemma completed_add (E F : Echo) (d e : ℤ) (n : 0 < N) (m : 0 < M) {s : ℂ}
    (h : 1 < s.re) : completed (E+F) (d+e) (N*M) s =
      completed E d N s * completed F e M s := by
  unfold completed
  rw [scale_mul n m,zpow_add₀ (diskGamma_ne (lt_trans zero_lt_one h)),Echo.L_add _ _ h]
  ring

namespace Mirror

lemma zero : Mirror 0 0 1 1 :=
  ⟨fun _ ↦ 1,fun _ ↦ 1,one_pos,differentiable_const _,differentiable_const _,
    Rises.const _, Rises.const _,Anchor.one,Anchor.one,by simp,by simp,by simp [flip]⟩

lemma pos (h : Mirror E d N μ) : 0 < N := let ⟨_,_,r⟩ := h; r.pos
lemma norm (h : Mirror E d N μ) : ‖μ‖ = 1 := let ⟨_,_,r⟩ := h; r.norm
lemma ne (h : Mirror E d N μ) : μ ≠ 0 := norm_pos_iff.mp (by rw [h.norm]; exact one_pos)

lemma add (h : Mirror E d N μ) (g : Mirror F e M ν) :
    Mirror (E+F) (d+e) (N*M) (μ*ν) := by
  obtain ⟨A,B,r⟩ := h
  obtain ⟨C,D,t⟩ := g
  refine ⟨fun s ↦ A s*C s,fun s ↦ B s*D s,mul_pos r.pos t.pos,r.da.mul t.da,r.db.mul t.db,
    r.upperA.mul t.upperA, r.upperB.mul t.upperB,
    r.anchorA.mul t.anchorA,r.anchorB.mul t.anchorB,fun s hs ↦ ?_,
    fun s hs ↦ mul_ne_zero (r.ne s hs) (t.ne s hs),fun s ↦ ?_⟩
  · rw [completed_add _ _ _ _ r.pos t.pos hs,r.eq s hs,t.eq s hs]; ring
  · simp only [flip,map_mul]
    change A s * C s * (flip B s * flip D s) = _
    rw [mul_mul_mul_comm, r.fe, t.fe]; unfold flip; ring

lemma neg (h : Mirror E d N μ) : Mirror (-E) (-d) N⁻¹ μ⁻¹ := by
  have ne := h.ne
  obtain ⟨A,B,r⟩ := h
  have p := inv_pos.mpr r.pos
  refine ⟨B,A,p,r.db,r.da,r.upperB,r.upperA,r.anchorB,r.anchorA,fun s hs ↦ ?_,
    r.also_ne,fun s ↦ ?_⟩
  · rw [r.eq s hs, ← mul_assoc, ← completed_add _ _ _ _ p r.pos hs,
      neg_add_cancel, neg_add_cancel, inv_mul_cancel₀ r.pos.ne',completed_zero,one_mul]
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ ne]
    linear_combination -r.fe s

lemma sub (h : Mirror E d N μ) (g : Mirror F e M ν) :
    Mirror (E-F) (d-e) (N/M) (μ/ν) := by
  simp only [sub_eq_add_neg,div_eq_mul_inv]
  exact h.add g.neg

lemma bar (h : Mirror E d N μ) :
    Mirror E.bar d N (conj μ) := by
  obtain ⟨A,B,r⟩ := h
  refine ⟨fun s ↦ conj (A (conj s)), fun s ↦ conj (B (conj s)),
    r.pos,diff_bar r.da,diff_bar r.db,r.upperA.bar,r.upperB.bar,r.anchorA.bar,r.anchorB.bar,
    fun s hs ↦ ?_,fun s hs ↦ (map_ne_zero _).mpr (r.ne (conj s) hs),fun s ↦ ?_⟩
  · rw [r.eq (conj s) hs]
    simp [completed,scale_conj,diskGamma_conj,Echo.L_bar]
  · simpa [flip] using congrArg (conj) (r.fe (conj s))

lemma nsmul (h : Mirror E d N μ) (n : ℕ) :
    Mirror (n • E) (n • d) (N^n) (μ^n) := by
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul,pow_succ,pow_succ]
    exact ih.add h

end Mirror



lemma Reflect.transfer (r : Reflect E d N μ A B) {C D : ℂ → ℂ}
    (c : Differentiable ℂ C) (d' : Differentiable ℂ D)
    (eq : ∀ s : ℂ, 1 < s.re → C s = completed E d N s * D s)
    (s : ℂ) : C s * flip D s = μ * flip C s * D s := by
  have cross (s : ℂ) : B s * C s = A s * D s :=
    entire_right (r.db.mul c) (r.da.mul d') (fun z h ↦ by rw [Pi.mul_apply,Pi.mul_apply,eq z h,r.eq z h]; ring) s
  refine entire_unique (c.mul (diff_flip d'))
    (((differentiable_const μ).mul (diff_flip c)).mul d') (z := 0)
    (Eventually.frequently ?_) s
  filter_upwards [r.flip_ne 0, entire_ne r.db (r.ne 2 (by norm_num)) 0] with z hf hb
  have cr : flip B z * flip C z = flip A z * flip D z := by
    rw [flip,flip,flip,flip,← map_mul,← map_mul,cross]
  apply mul_left_cancel₀ (mul_ne_zero hb hf)
  simp only [Pi.mul_apply]
  linear_combination flip B z * flip D z * cross z +
    D z * flip D z * r.fe z - μ * B z * D z * cr
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Analytic.Zeta.Charge -/
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real MeasureTheory Point Set
open scoped ENNReal


def ep (x : ℝ) := ENNReal.ofReal (exp x)

lemma ep_add (x y : ℝ) : ep (x+y) = ep x * ep y := by
  rw [ep, exp_add, ENNReal.ofReal_mul (exp_pos _).le]; rfl

lemma ep_lt_top (x : ℝ) : ep x < ⊤ := ENNReal.ofReal_lt_top

lemma ep_pos (x : ℝ) : 0 < ep x := ENNReal.ofReal_pos.mpr (exp_pos _)

lemma ep_mono : Monotone ep :=
  fun _ _ h ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)

lemma continuous_ep : Continuous ep := ENNReal.continuous_ofReal.comp continuous_exp

variable (K : Type*) [Field K] [NumberField K]


def charge : Measure ℝ := Measure.map Point.b ((Point.vol (K := K)).withDensity W)

def haar : Measure ℝ := Measure.map Point.b ((Point.vol (K := K)).withDensity partition)

lemma charge_ac : charge K ≪ haar K := by
  have e : W (K := K) = partition * sweep W :=
    funext fun p ↦ (partition_mul p).symm
  rw [charge, e, withDensity_mul _ meas_partition (meas_sweep meas_W)]
  exact (withDensity_absolutelyContinuous ..).map meas_b

variable {f : ℝ → ℝ≥0∞}

lemma lintegral_charge (hf : Measurable f) :
    (∫⁻ t, f t ∂(charge K)) = ∫⁻ p : Point K, f (b p) * W p ∂vol := by
  rw [charge, lintegral_map hf meas_b,
    lintegral_withDensity_eq_lintegral_mul _ meas_W (hf.fun_comp meas_b)]
  simp_rw [Pi.mul_apply, mul_comm (W _)]

lemma lintegral_haar (hf : Measurable f) :
    (∫⁻ t, f t ∂(haar K)) = ∫⁻ p : Point K, f (b p) * partition p ∂vol := by
  rw [haar, lintegral_map hf meas_b,
    lintegral_withDensity_eq_lintegral_mul _ meas_partition (hf.fun_comp meas_b)]
  simp_rw [Pi.mul_apply, mul_comm (partition _)]

lemma lintegral_combined (hf : Measurable f) :
    (∫⁻ t, f t ∂(haar K + charge K)) =
      ∫⁻ p : Point K, (f (b p) * (1 + sweep W p)) * partition p ∂vol := by
  rw [lintegral_add_measure, lintegral_charge K hf, lintegral_haar K hf,
    ← lintegral_add_left ((hf.fun_comp meas_b).fun_mul meas_partition)]
  congr 1; funext p
  rw [← partition_mul p]
  ring

lemma reflect (hf : Measurable f) :
    (∫⁻ t, f t ∂(haar K + charge K)) =
      ∫⁻ t, f (-t) * ep t ∂(haar K + charge K) := by
  rw [lintegral_combined K hf, lintegral_combined K
    ((hf.fun_comp measurable_neg).fun_mul continuous_ep.measurable)]
  rw [← invariant_D ((hf.fun_comp meas_b).fun_mul
    (measurable_const.fun_add (meas_sweep meas_W)))
    (fun x p ↦ by rw [b_move, sweep_move])]
  congr 1; funext p
  rw [poisson (D p), D_D, b_D, neg_neg, ← mul_assoc (f _)]
  rfl

lemma lintegral_haar_shift (hf : Measurable f) (a : ℝ) :
    (∫⁻ t, f (a+t) ∂(haar K)) = ∫⁻ t, f t ∂(haar K) := by
  let z : Y K := fun _ ↦ a / Module.finrank ℚ K
  have he : sumArch z = a := by
    rw [sumArch_eq]
    unfold z
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
    grind [deg_cast_pos K]
  rw [lintegral_haar K (hf.fun_comp (measurable_const_add _)), lintegral_haar K hf,
    ← invariant_shift z (hf.fun_comp meas_b) (fun x p ↦ by rw [b_move])]
  simp_rw [b_shift, he, add_comm a]

instance haar_invariant : (haar K).IsAddLeftInvariant :=
  ⟨fun a ↦ Measure.ext_of_lintegral _ (fun _ hf ↦
    (lintegral_map hf (measurable_const_add _)).trans (lintegral_haar_shift K hf a))⟩


def moment (s : ℝ) := ∫⁻ t, ep (s*t) ∂(charge K)

lemma sweep_ge_one (p : Point K) (h : b p ≤ -1) :
    1 ≤ sweep W p := by
  have he : 2 ≤ ENNReal.ofReal (exp (-b p)) := by
    have : 2 ≤ exp (-b p) := by grind [add_one_le_exp (-b p)]
    simpa using ENNReal.ofReal_le_ofReal this
  have : 1 + 1 ≤ 1 + sweep W p := by
    rw [poisson p]
    simpa [one_add_one_eq_two] using mul_le_mul' he
      (show 1 ≤ 1 + sweep W (D p) by exact le_self_add)
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp this

lemma haar_patch :
    haar K (Ioo (-2) (-1)) ≤ ep 4 * moment K 2 := by
  rw [← lintegral_indicator_one measurableSet_Ioo,
    lintegral_haar K ((show Measurable (1 : ℝ → ℝ≥0∞) from measurable_const).indicator
      measurableSet_Ioo),
    moment, lintegral_charge K (show Measurable (fun t ↦ ep (2*t)) from continuous_ep.measurable.fun_comp (measurable_const.fun_mul measurable_id)),
    ← lintegral_const_mul' _ _ (ep_lt_top 4).ne]
  apply lintegral_mono
  intro p
  beta_reduce
  by_cases hp : b p ∈ Ioo (-2) (-1)
  · rw [indicator_of_mem hp, Pi.one_apply, one_mul, ← partition_mul p, ← mul_assoc, ← ep_add]
    have h : 1 ≤ ep (4 + 2*b p) := by
      simpa [ep] using ep_mono (show 0 ≤ 4 + 2*b p by grind)
    trans partition p * sweep W p
    · exact le_mul_of_one_le_right' (sweep_ge_one K p hp.2.le)
    · exact le_mul_of_one_le_left' h
  · simp [hp]

def pole := (haar K (Icc 0 1)).toReal

lemma haar_eq (h : moment K 2 < ⊤) :
    haar K = ENNReal.ofReal (pole K) • volume := by
  have : IsLocallyFiniteMeasure (haar K) := by
    refine ⟨fun x ↦ ?_⟩
    let a := -1.5-x
    refine ⟨(a+·) ⁻¹' Ioo (-2) (-1),
      (isOpen_Ioo.preimage (by fun_prop : Continuous (a + ·))).mem_nhds ⟨by grind, by grind⟩, ?_⟩
    rw [measure_preimage_add]
    exact (haar_patch K).trans_lt (ENNReal.mul_lt_top (ep_lt_top _) h)
  let c : ℝ≥0∞ := (haar K).addHaarScalarFactor volume
  have e : haar K = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  rw [pole, e, Measure.smul_apply, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    smul_eq_mul, mul_one, ENNReal.ofReal_toReal (by simp [c])]

lemma pole_pos (h : moment K 2 < ⊤) (h' : 0 < moment K 2) : 0 < pole K := by
  by_contra! hn
  have e : haar K = 0 := by rw [haar_eq K h, ENNReal.ofReal_of_nonpos hn, zero_smul]
  have : charge K = 0 := by ext s; exact charge_ac K (by rw [e]; simp)
  simp [moment, this] at h'

lemma charge_atomless (h : moment K 2 < ⊤) (x : ℝ) :
    charge K {x} = 0 := charge_ac K (by rw [haar_eq K h]; simp)

end OAI.NumberTheory.RankCircuits.Zeta
end
end
end


