import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseErrorLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.NaturalPrimeRectangle
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesTruncation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SamplingComparisonLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientRationalArc
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesPeriodic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/HyperbolaBlockBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma prime_subset_log_sum_le (P : Finset ℕ) (Q : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Q) :
    (∑ p ∈ P, Real.log p) ≤ Real.log 4*Q := by
  calc
    _ ≤ ∑ p ∈ Nat.primesLE Q, Real.log p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Nat.mem_primesLE.mpr ⟨(hP p hp).2,(hP p hp).1⟩
      · intro p hp hnot
        exact Real.log_natCast_nonneg p
    _ = Chebyshev.theta Q := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ _ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Q)

lemma rounded_hyperbola_norm_le (P : Finset ℕ) (M : ℕ → ℕ)
    (c : ℕ → ℕ → ℂ) (Z D H Q : ℕ) (T : ℝ)
    (hD : 0 < D) (hZ : ∀ p ∈ P, Z ≤ M p)
    (hH : ∀ p ∈ P, M p/D < H)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Q)
    (hc : ∀ p ∈ P, ∀ m ∈ Ioc Z (M p), ‖c p m‖ ≤ Real.log p)
    (hrect : ∀ k ∈ range H,
      ‖∑ p ∈ P.filter (fun p => M p/D=k),
        ∑ m ∈ Ioc Z (max Z (D*k)), c p m‖ ≤ T) :
    ‖∑ p ∈ P, ∑ m ∈ Ioc Z (M p), c p m‖ ≤
      (D:ℝ)*Real.log 4*Q + H*T := by
  let S := ∑ p ∈ P, ∑ m ∈ Ioc Z (M p), c p m
  let A := ∑ p ∈ P, ∑ m ∈ Ioc Z (max Z (D*(M p/D))), c p m
  have herr : ‖S-A‖ ≤ (D:ℝ)*Real.log 4*Q := by
    apply (rounded_hyperbola_error P M c Z D hD hZ hc).trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (prime_subset_log_sum_le P Q hP) (Nat.cast_nonneg D)
  have hA : ‖A‖ ≤ (H:ℝ)*T := by
    dsimp [A]
    rw [rounded_hyperbola_rectangles P M c Z D H hH]
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum hrect
  calc
    _ = ‖(S-A)+A‖ := by congr 1; dsimp [S]; abel
    _ ≤ ‖S-A‖+‖A‖ := norm_add_le _ _
    _ ≤ _ := add_le_add herr hA


theorem prime_hyperbola_block_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (P : Finset ℕ) (M : ℕ → ℕ) (b c : ℕ → ℂ) (Z U H Q q a : ℕ),
    0 < H → 2 ≤ Q → 0 < q → a.Coprime q →
    (∀ p ∈ P, p.Prime ∧ p ≤ Q) → (∀ p ∈ P, Z ≤ M p ∧ M p ≤ U) →
    (∀ p ∈ P, ‖b p‖ ≤ Real.log p) → (∀ m, ‖c m‖ ≤ 1) →
    ‖∑ p ∈ P, ∑ m ∈ Ioc Z (M p), b p*c m*additivePhase ((a:ℝ)/q*p*m)‖ ≤
      ((U/H+1:ℕ):ℝ)*Real.log 4*Q + (H:ℝ)*Real.sqrt
        (C*((Q:ℝ)*Real.log Q*(U:ℝ)^2 + Q*(U:ℝ)^2*Q*(1+Real.log q)/q +
          Q*U*Q + Q*U*q*(1+Real.log Q))) := by
  classical
  obtain ⟨C,hC,hrectangle⟩ := natural_prime_rational_rectangle_bound
  refine ⟨C,hC,?_⟩
  intro P M b c Z U H Q q a hH hQ hq ha hP hM hb hc
  let D := U/H+1
  have hD : 0 < D := Nat.succ_pos _
  have hcell (p : ℕ) (hp : p ∈ P) : M p/D < H :=
    (Nat.div_le_div_right (hM p hp).2).trans_lt (quotient_cell_count U H hH)
  have hcoeff (p : ℕ) (hp : p ∈ P) (m : ℕ) (_hm : m ∈ Ioc Z (M p)) :
      ‖b p*c m*additivePhase ((a:ℝ)/q*p*m)‖ ≤ Real.log p := by
    rw [norm_mul,norm_mul,show ‖additivePhase ((a:ℝ)/q*p*m)‖=1 from
      Complex.norm_exp_ofReal_mul_I _,mul_one]
    exact (mul_le_mul_of_nonneg_left (hc m) (norm_nonneg _)).trans
      (by simpa using hb p hp)
  apply rounded_hyperbola_norm_le P M
    (fun p m => b p*c m*additivePhase ((a:ℝ)/q*p*m)) Z D H Q _ hD
    (fun p hp => (hM p hp).1) hcell hP hcoeff
  intro k hk
  let R := P.filter (fun p => M p/D=k)
  by_cases hempty : R=∅
  · simp only [show P.filter (fun p => M p/D=k)=∅ from hempty,sum_empty,norm_zero]
    exact Real.sqrt_nonneg _
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hempty
  have hpP := (mem_filter.mp hp).1
  have hpk := (mem_filter.mp hp).2
  have hround : D*(M p/D) ≤ M p := by
    simpa [mul_comm] using Nat.div_mul_le_self (M p) D
  have hKU : max Z (D*k) ≤ U := max_le ((hM p hpP).1.trans (hM p hpP).2)
    (by rw [←hpk]; exact hround.trans (hM p hpP).2)
  apply Real.le_sqrt_of_sq_le
  apply hrectangle Q U q a Z (max Z (D*k)) R b c hQ hq ha (le_max_left _ _)
    ((Nat.sub_le _ _).trans hKU)
    (fun p hp => hP p (mem_filter.mp hp).1)
  · intro p hp
    have hpP := (mem_filter.mp hp).1
    exact (hb p hpP).trans (Real.log_le_log (by exact_mod_cast (hP p hpP).1.pos)
      (by exact_mod_cast (hP p hpP).2))
  · exact hc

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/GraphCoefficientSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def coefficientPairLag (D A E : Finset ℕ) : ℤ :=
  (((∏ p ∈ A, p : ℕ) : ℤ)-(∏ p ∈ E, p : ℕ))/(∏ p ∈ D, p : ℕ)

def GraphCoefficientAdmissible (T : ℕ) (D A E : Finset ℕ) : Prop :=
  A ≠ E ∧ coefficientPairLag D A E ≠ 0 ∧ (coefficientPairLag D A E).natAbs < T ∧
    ((∏ p ∈ A, p : ℕ) : ℤ)-(∏ p ∈ E, p : ℕ) = coefficientPairLag D A E*(∏ p ∈ D, p : ℕ) ∧
    (∏ p ∈ A, p).Coprime (coefficientPairLag D A E).natAbs


theorem nonzero_pairEnergy_admissible {B L T : ℕ} (τ C : ℝ) (u : ℕ → ℝ)
    (J : ℕ → ℂ) (N : ℕ) {D A E : Finset ℕ}
    (hD : D ⊆ auxiliaryPrimes B) (hA : A ⊆ auxiliaryPrimes B)
    (hE : E ⊆ auxiliaryPrimes B) (hAE : A ≠ E) (hT : T ≤ auxiliaryCutoff B)
    (h : firstFormPairEnergy B L τ C u (amplificationInnerWeight T) J N D A E ≠ 0) :
    GraphCoefficientAdmissible T D A E := by
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero h
  have hr := (mul_ne_zero_iff.mp hm).2
  have hp : star (firstFormAtom B L τ C (amplificationInnerWeight T) J N D m A) *
      firstFormAtom B L τ C (amplificationInnerWeight T) J N D m E ≠ 0 := by
    intro he
    exact hr (by rw [he]; rfl)
  have ha : firstFormAtom B L τ C (amplificationInnerWeight T) J N D m A ≠ 0 := by
    intro he
    apply hp
    rw [he,star_zero,zero_mul]
  have hb := (mul_ne_zero_iff.mp hp).2
  obtain ⟨j,hj0,hjT,hj,_,_,_,haj,_⟩ :=
    nonzero_atoms_small_coprime_lag τ C J N hD hA hE hAE hT m ha hb
  have hc : (∏ p ∈ D, p : ℕ) ≠ 0 := prod_ne_zero_iff.mpr
    (fun p hp => (auxiliaryPrimes_prime B p (hD hp)).ne_zero)
  have hlag : coefficientPairLag D A E = j := by
    unfold coefficientPairLag
    rw [hj,Int.mul_ediv_cancel _ (by exact_mod_cast hc)]
  exact ⟨hAE,by rwa [hlag],by rwa [hlag],by rwa [hlag],by rwa [hlag]⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientProfileFreeze.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory Filter

noncomputable def testFourierTransform (w : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ s : ℝ, (w s : ℂ)*additivePhase (-ξ*s)

theorem compact_weighted_phase_integral {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hsupp : ∀ s, s ≤ a ∨ b < s → w s = 0)
    (ρ : ℝ → ℂ) (ξ : ℝ) :
    (∫ s : ℝ, (w s : ℂ)*ρ s*additivePhase (-ξ*s)) =
      ∫ s in a..b, (w s : ℂ)*ρ s*additivePhase (-ξ*s) := by
  rw [intervalIntegral.integral_of_le hab]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  have h : s ≤ a ∨ b < s := by
    by_cases hsa : s ≤ a
    · exact Or.inl hsa
    · exact Or.inr (lt_of_not_ge (fun hsb => hs ⟨lt_of_not_ge hsa,hsb⟩))
  simp only [hsupp s h,Complex.ofReal_zero,zero_mul]

theorem coefficientDensity_log_difference (c : ℕ → ℝ) (H B : ℕ)
    {X s δ L : ℝ} (hB : 0 < B) (hX : 0 < X) (hs : 0 < s)
    (hx : δ ≤ Real.log X/B) (hsx : δ ≤ Real.log (s*X)/B)
    (hLip : ∀ u v : ℝ, δ ≤ u → δ ≤ v →
      |coefficientDensity c H B u-coefficientDensity c H B v| ≤ L*|u-v|) :
    |coefficientDensity c H B (Real.log (s*X)/B)-coefficientDensity c H B (Real.log X/B)| ≤
      L*|Real.log s|/B := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hh := hLip _ _ hsx hx
  have he : Real.log (s*X)/(B : ℝ)-Real.log X/B = Real.log s/B := by
    rw [Real.log_mul hs.ne' hX.ne']
    ring
  simpa only [he,abs_div,abs_of_pos hB0,mul_div_assoc] using hh

theorem coefficientFourier_freeze_bound (c : ℕ → ℝ) (H B : ℕ)
    {X a b δ M L R : ℝ} (hB : 0 < B) (hX : 0 < X) (ha : 0 < a) (hab : a ≤ b)
    (haX : 1 < a*X) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hx : δ ≤ Real.log X/B) (hsx : ∀ s ∈ Set.Icc a b, δ ≤ Real.log (s*X)/B)
    (hLip : ∀ u v : ℝ, δ ≤ u → δ ≤ v →
      |coefficientDensity c H B u-coefficientDensity c H B v| ≤ L*|u-v|)
    {w : ℝ → ℝ} (hw : Continuous w) (hwb : ∀ s, |w s| ≤ M)
    (hsupp : ∀ s, s ≤ a ∨ b < s → w s = 0)
    (hlog : ∀ s ∈ Set.Icc a b, |Real.log s| ≤ R) (ξ : ℝ) :
    ‖coefficientFourierTransform c H B X w ξ-
      (coefficientDensity c H B (Real.log X/B) : ℂ)*testFourierTransform w ξ‖ ≤
      (b-a)*M*(L*R/B) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  let f : ℝ → ℂ := fun s => (w s : ℂ)*additivePhase (-ξ*s)
  let g : ℝ → ℂ := fun s => (coefficientDensity c H B (Real.log (s*X)/B) : ℂ)
  let d : ℂ := (coefficientDensity c H B (Real.log X/B) : ℂ)
  have hf : Continuous f := (Complex.continuous_ofReal.comp hw).mul
    (continuous_additivePhase.comp (continuous_const.mul continuous_id))
  have hg : ContinuousOn g (Set.Icc a b) := Complex.continuous_ofReal.comp_continuousOn
    (coefficient_scaled_density_continuousOn c H B hB hX haX)
  have hi : IntervalIntegrable (fun s => f s*g s) volume a b :=
    (hf.continuousOn.mul hg).intervalIntegrable_of_Icc hab
  have hid : IntervalIntegrable (fun s => d*f s) volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  have hc : coefficientFourierTransform c H B X w ξ = ∫ s in a..b, f s*g s := by
    rw [coefficientFourierTransform,compact_weighted_phase_integral hab hsupp]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [f,g]
    ring
  have ht : testFourierTransform w ξ = ∫ s in a..b, f s := by
    simpa only [testFourierTransform,mul_one,f] using
      compact_weighted_phase_integral hab hsupp (fun _ => (1 : ℂ)) ξ
  rw [hc,ht,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi hid]
  have hbound : ∀ s ∈ Set.uIoc a b, ‖f s*g s-d*f s‖ ≤ M*(L*R/B) := by
    intro s hs
    have hs' : s ∈ Set.Icc a b := Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc hs
    have he := coefficientDensity_log_difference c H B hB hX (ha.trans_le hs'.1) hx
      (hsx s hs') hLip
    have he' : ‖g s-d‖ ≤ L*R/B := by
      dsimp [g,d]
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact he.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hlog s hs') hL) hB0.le)
    have hfb : ‖f s‖ ≤ M := by
      simpa only [f,norm_mul,norm_additivePhase,mul_one,Complex.norm_real,Real.norm_eq_abs]
        using hwb s
    calc
      _ = ‖f s*(g s-d)‖ := by congr 1; ring
      _ = ‖f s‖*‖g s-d‖ := norm_mul _ _
      _ ≤ _ := mul_le_mul hfb he' (norm_nonneg _) hM
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab),mul_comm (M*(L*R/B)),mul_assoc] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/UniformCoefficientFreeze.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory
open scoped Topology

theorem abs_log_le_box {a b s : ℝ} (ha : 0 < a) (hs : s ∈ Set.Icc a b) :
    |Real.log s| ≤ max |Real.log a| |Real.log b| := by
  apply abs_le.mpr
  constructor
  · have hl := Real.log_le_log ha hs.1
    have hm := le_max_left |Real.log a| |Real.log b|
    linarith [neg_abs_le (Real.log a)]
  · exact (Real.log_le_log (ha.trans_le hs.1) hs.2).trans
      ((le_abs_self _).trans (le_max_right _ _))

theorem coefficientFourier_freeze_uniform
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2)) (H : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X →
      (9/10 : ℝ)*B ≤ Real.log X → ∀ (w : ℝ → ℝ) (M : ℝ), 0 ≤ M →
      Continuous w → (∀ s, |w s| ≤ M) →
      (∀ s, s ≤ a ∨ b < s → w s = 0) → ∀ ξ : ℝ,
      ‖coefficientFourierTransform c H B X w ξ-
        (coefficientDensity c H B (Real.log X/B) : ℂ)*testFourierTransform w ξ‖ ≤ C*M/B := by
  obtain ⟨_,L,_,hL,hreg⟩ := coefficientDensity_bounded_lipschitz hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) H
  let R := max |Real.log a| |Real.log b|
  have hR : 0 ≤ R := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨(b-a)*L*R,by positivity,?_⟩
  filter_upwards [hreg,coefficient_support_window ha,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (5*R/2)] with B hregB hwindow hB hBR
  intro X hX hlog w M hM0 hw hwb hsupp ξ
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hx : (1/2 : ℝ) ≤ Real.log X/B := (le_div_iff₀ hB0).mpr (by linarith)
  have hsx : ∀ s ∈ Set.Icc a b, (1/2 : ℝ) ≤ Real.log (s*X)/B := by
    intro s hs
    rw [le_div_iff₀ hB0,Real.log_mul (ha.trans_le hs.1).ne' hX.ne']
    have hl := abs_log_le_box ha hs
    change |Real.log s| ≤ R at hl
    linarith [neg_abs_le (Real.log s)]
  have hh := coefficientFourier_freeze_bound c H B hB hX ha hab
    (lt_of_lt_of_le (by norm_num) (hwindow X hX hlog).1) hM0 hL
    hx hsx hregB.2 hw hwb hsupp (fun s hs => abs_log_le_box ha hs) ξ
  convert hh using 1; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/FrozenCoefficientLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory
open scoped Topology ArithmeticFunction.Moebius

theorem moebius_totient_complex_norm_le_one (q : ℕ) [NeZero q] :
    ‖(μ q : ℂ)/(q.totient : ℂ)‖ ≤ 1 := by
  have hφ : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hm : ‖(μ q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  rw [norm_div,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right hm (by positivity)).trans
    ((div_le_one (by linarith : (0 : ℝ) < q.totient)).mpr hφ)

theorem coefficient_frozen_majorArc_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X →
      Real.log X ∈ Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B) →
      ∀ (j q : ℕ) [NeZero j] [NeZero q] [NeZero (j*q)],
      (q : ℝ) ≤ (B : ℝ)^(15 : ℝ) → ∀ (t : Fin j) (r : Fin q), r.val.Coprime q →
      ∀ (w w' : ℝ → ℝ) (M N ξ : ℝ), 0 ≤ M → 0 ≤ N →
      (∀ x, HasDerivAt w (w' x) x) → Continuous w' →
      (∀ x, |w x| ≤ M) → (∀ x, |w' x| ≤ N) →
      (∀ x, x ≤ a ∨ b < x → w x = 0) → |ξ| ≤ (B : ℝ)^(14 : ℝ) →
      ‖smoothCoefficientAdditiveSum B X (-(j : ℝ)*
          (((arcLiftEquiv j q (t,r)).val : ℝ)/(j*q : ℕ)+ξ/((j : ℝ)*X))) w -
        (X : ℂ)*((μ q : ℂ)/(q.totient : ℂ))*
          ((coefficientDensity c H B (Real.log X/B) : ℂ)*testFourierTransform w ξ)‖ ≤
        X*((K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*(B : ℝ)^(-50 : ℝ)+C*M/B) := by
  obtain ⟨c,hc,hcpos,H,K,hK,hcoeff⟩ := coefficient_lifted_majorArc_law hSD hSW hM
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  intro a b ha hab
  obtain ⟨C,hC,hfreeze⟩ := coefficientFourier_freeze_uniform hM hMP c hc H ha hab
  refine ⟨C,hC,?_⟩
  filter_upwards [hcoeff a b ha hab,hfreeze] with B hcoeffB hfreezeB
  intro X hX hlog j q _ _ _ hq t r hr w w' M N ξ hM0 hN0 hw hw' hwb hw'b hsupp hξ
  have hfirst := hcoeffB X hX hlog j q hq t r hr w w' M N ξ hM0 hN0
    hw hw' hwb hw'b hsupp hξ
  have hsecond := hfreezeB X hX hlog.1 w M hM0
    (continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)) hwb hsupp ξ
  have hnorm : ‖(X : ℂ)*((μ q : ℂ)/(q.totient : ℂ))‖ ≤ X := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (moebius_totient_complex_norm_le_one q) hX.le
  calc
    _ ≤ ‖smoothCoefficientAdditiveSum B X (-(j : ℝ)*
          (((arcLiftEquiv j q (t,r)).val : ℝ)/(j*q : ℕ)+ξ/((j : ℝ)*X))) w -
        (X : ℂ)*((μ q : ℂ)/(q.totient : ℂ))*coefficientFourierTransform c H B X w ξ‖+
        ‖(X : ℂ)*((μ q : ℂ)/(q.totient : ℂ))*coefficientFourierTransform c H B X w ξ-
          (X : ℂ)*((μ q : ℂ)/(q.totient : ℂ))*
            ((coefficientDensity c H B (Real.log X/B) : ℂ)*testFourierTransform w ξ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*X*(B : ℝ)^(-50 : ℝ)+X*(C*M/B) := by
      apply add_le_add hfirst
      rw [← mul_sub,norm_mul]
      exact mul_le_mul hnorm hsecond (norm_nonneg _) hX.le
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SmallArcEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Function Finset
open scoped Topology

noncomputable def smallArcSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B j : ℕ) [NeZero j] (X : ℝ) (Q : ℕ) (K : (q : ℕ+) → ZMod (j*(q : ℕ)) → ℝ → E) : E :=
  ∑ q ∈ positiveDenominators (B^12), if (q : ℕ) ≤ Q then
    ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then
      ∫ x in (h.val : ℝ)/(j*(q : ℕ) : ℕ)-(B : ℝ)^13/(j*X)..
        (h.val : ℝ)/(j*(q : ℕ) : ℕ)+(B : ℝ)^13/(j*X), K q h x
    else 0 else 0

theorem smallArcSum_error_bound :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      ∀ j : ℕ, ∀ (_ : NeZero j), ∀ Q : ℕ,
      ∀ F G H : ℝ → ℂ, Continuous F → Continuous G → Continuous H →
      Periodic F 1 → Periodic G 1 → Periodic (fun x => F x*G x*H x) 1 →
      ∀ K : (q : ℕ+) → ZMod (j*(q : ℕ)) → ℝ → ℂ,
      (∀ q h, Continuous (K q h)) → ∀ E : ℝ, 0 ≤ E →
      (∀ q ∈ positiveDenominators (B^12), (q : ℕ) ≤ Q →
        ∀ h : ZMod (j*(q : ℕ)), h.val.Coprime (q : ℕ) →
        ∀ x ∈ Set.Icc ((h.val : ℝ)/(j*(q : ℕ) : ℕ)-(B : ℝ)^13/(j*X))
          ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+(B : ℝ)^13/(j*X)), ‖H x-K q h x‖ ≤ E) →
      ‖(∫ x in smallMajorArcRegion B j X Q, F x*G x*H x)-
        smallArcSum B j X Q (fun q h x => F x*G x*K q h x)‖ ≤
        E/2*((∫ x in (0 : ℝ)..1, ‖F x‖^2)+(∫ x in (0 : ℝ)..1, ‖G x‖^2)) := by
  filter_upwards [smallMajorArc_finite_sum,smallMajorArc_finite_sum_real] with B hsum hreal
  intro X hX hlog j hj Q F G H hF hG hH hpF hpG hp K hK E hE he
  let : NeZero j := hj
  let U : ℝ → ℝ := fun x => E/2*(‖F x‖^2+‖G x‖^2)
  have hU : Continuous U := continuous_const.mul ((hF.norm.pow 2).add (hG.norm.pow 2))
  have hpU : Periodic U 1 := fun x => by dsimp [U]; rw [hpF x,hpG x]
  have hU0 : ∀ x, 0 ≤ U x := fun x => by dsimp [U]; positivity
  have hw : 0 ≤ (B : ℝ)^13/(j*X) := by positivity
  have hlocal (q : ℕ+) (hq : q ∈ positiveDenominators (B^12)) (hqQ : (q : ℕ) ≤ Q)
      (h : ZMod (j*(q : ℕ))) (hh : h.val.Coprime (q : ℕ)) :
      ‖(∫ x in (h.val : ℝ)/(j*(q : ℕ) : ℕ)-(B : ℝ)^13/(j*X)..
          (h.val : ℝ)/(j*(q : ℕ) : ℕ)+(B : ℝ)^13/(j*X), F x*G x*H x)-
        (∫ x in (h.val : ℝ)/(j*(q : ℕ) : ℕ)-(B : ℝ)^13/(j*X)..
          (h.val : ℝ)/(j*(q : ℕ) : ℕ)+(B : ℝ)^13/(j*X), F x*G x*K q h x)‖ ≤
        ∫ x in (h.val : ℝ)/(j*(q : ℕ) : ℕ)-(B : ℝ)^13/(j*X)..
          (h.val : ℝ)/(j*(q : ℕ) : ℕ)+(B : ℝ)^13/(j*X), U x := by
    have hab : (h.val : ℝ)/(j*(q : ℕ) : ℕ)-(B : ℝ)^13/(j*X) ≤
        (h.val : ℝ)/(j*(q : ℕ) : ℕ)+(B : ℝ)^13/(j*X) := by linarith
    have hh' := weighted_interval_energy_error hab hE hF hG hH (hK q h) (he q hq hqQ h hh)
    simpa only [U,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (f := fun x => ‖F x‖^2) (g := fun x => ‖G x‖^2) ((hF.norm.pow 2).intervalIntegrable _ _)
        ((hG.norm.pow 2).intervalIntegrable _ _)] using hh'
  have hs : ‖smallArcSum B j X Q (fun _ _ x => F x*G x*H x)-
      smallArcSum B j X Q (fun q h x => F x*G x*K q h x)‖ ≤
      smallArcSum B j X Q (fun _ _ x => U x) := by
    unfold smallArcSum
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
    by_cases hqQ : (q : ℕ) ≤ Q
    · simp only [ite_eq_left hqQ,← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum (fun h _ => ?_))
      by_cases hh : h.val.Coprime (q : ℕ)
      · simpa only [ite_eq_left hh] using hlocal q hq hqQ h hh
      · simp [hh]
    · simp [hqQ]
  have hset : smallMajorArcRegion B j X Q ⊆ Set.Ioc 0 1 :=
    (smallMajorArcRegion_subset B j X Q).trans (by intro x hx; exact hx.1)
  have hi : IntegrableOn U (Set.Ioc 0 1) := (hU.intervalIntegrable 0 1).1
  calc
    _ ≤ smallArcSum B j X Q (fun _ _ x => U x) := by
      rw [hsum X hX hlog j hj Q (fun x => F x*G x*H x) ((hF.mul hG).mul hH) hp]
      exact hs
    _ = ∫ x in smallMajorArcRegion B j X Q, U x :=
      (hreal X hX hlog j hj Q U hU hpU).symm
    _ ≤ ∫ x in Set.Ioc 0 1, U x := setIntegral_mono_set hi
      (Filter.Eventually.of_forall hU0) (Filter.Eventually.of_forall hset)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      dsimp [U]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f := fun x => ‖F x‖^2) (g := fun x => ‖G x‖^2)
        ((hF.norm.pow 2).intervalIntegrable 0 1) ((hG.norm.pow 2).intervalIntegrable 0 1)]

end JointDickman

end OAI

end
