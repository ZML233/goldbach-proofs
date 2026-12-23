import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M092

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Theta.NullCone.Vanishing
section
open Complex Function.Periodic Matrix MvPolynomial
open scoped Real
noncomputable section
namespace SiegelSpace
variable {ι : Type} [Fintype ι] {M B m : ℕ} {τ : SiegelSpace ι} {S : ℝ}
theorem IsReduced.exists_fourierMonomial_eq_mul [NeZero M] (reduced : τ.IsReduced) {q : ℂ}
    (norm_eq : ‖q‖ = Real.exp (π / (4 * (reductionConstant (Fintype.card ι)) * M ^ 2))) :
    ∃ τ' : SiegelSpace ι, τ'.thetaMax ≤ (36 * (reductionConstant (Fintype.card ι))) ^ (Fintype.card ι) ∧
      ∀ T : FourierExponent ι, τ'.fourierMonomial M T = τ.fourierMonomial M T * q ^ T.1.trace := by
  classical
  have h_pos := reductionConstant_pos (Fintype.card ι)
  have M_ne := NeZero.ne M
  have q_ne : q ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_eq norm_eq.symm)
  let t := invQParam (2 * M ^ 2) q
  have t_im : t.im = -(4 * (reductionConstant (Fintype.card ι)) : ℝ)⁻¹ := by simp [t, im_invQParam, norm_eq, field]
  have im_eq : (τ.val + t • 1).map im = τ.imPart - (4 * (reductionConstant (Fintype.card ι)) : ℝ)⁻¹ • 1 := by
    ext j k
    by_cases eq : j = k <;> simp [imPart, eq, t_im, sub_eq_add_neg]
  have lower (v : ι → ℝ) : v ⬝ᵥ v ≤ 4 * (reductionConstant (Fintype.card ι)) * (v ⬝ᵥ (τ.val + t • 1).map im *ᵥ v) := by
    simp [im_eq, sub_mulVec, smul_mulVec, mul_sub, field]
    linear_combination 2 * reduced.dotProduct_le v
  have symm := τ.isSymm.add (isSymm_one.smul t)
  have posDef : ((τ.val + t • 1).map im).PosDef :=
    .of_dotProduct_mulVec_pos (symm.map im) fun v hv ↦
    pos_of_mul_pos_right ((dotProduct_self_star_pos_iff.2 hv).trans_le (lower v)) (by positivity)
  let τ' : SiegelSpace ι := ⟨_, symm, posDef⟩
  refine ⟨τ', ?_, fun T ↦ ?_⟩
  · exact (τ'.thetaMax_le_of_imPart_lower_bound (mod_cast by lia) lower).trans_eq (by ring)
  ·
    have cast : (T.1.map Int.cast).trace = (T.1.trace : ℂ) := by simp [trace]
    rw [← qParam_right_inv (show (2 * M ^ 2 : ℝ) ≠ 0 by positivity) q_ne]
    simp [fourierMonomial, τ', t, qParam, mul_add, ← exp_int_mul, ← exp_add, cast]
    ring_nf
theorem HasFourierSeries.norm_le_of_isReduced [NeZero M] {F : SiegelSpace ι → ℂ} {a}
    (hF : HasFourierSeries M F a) (order : ∀ T : FourierExponent ι, T.1.trace ≤ B → a T = 0)
    (large : 4 * (reductionConstant (Fintype.card ι)) * M ^ 2 * (36 * (reductionConstant (Fintype.card ι)) * (Fintype.card ι) * m + 1) ≤ B)
    (bound : ∀ τ, ‖F τ‖ / τ.thetaMax ^ m ≤ S) (reduced : τ.IsReduced) :
    ‖F τ‖ ≤ S * Real.exp (-1) := by
  have nonneg : 0 ≤ S := le_trans (by positivity [τ.thetaMax_pos]) (bound τ)
  have h_pos := reductionConstant_pos (Fintype.card ι)
  let R := Real.exp (π / (4 * (reductionConstant (Fintype.card ι)) * M ^ 2))
  have M_ne := NeZero.ne M
  have one_lt : 1 < R := Real.one_lt_exp_iff.2 (by positivity)
  let term (T) (q : ℂ) := a T * τ.fourierMonomial M T * q ^ (T.1.trace - B).toNat
  have circle {q : ℂ} (norm_eq : ‖q‖ = R) : ∃ τ' : SiegelSpace ι, τ'.thetaMax ≤ (36 * (reductionConstant (Fintype.card ι))) ^ (Fintype.card ι) ∧
      HasSum (term · q) (F τ' / q ^ B) := by
    obtain ⟨τ', max_le, monomial_eq⟩ := reduced.exists_fourierMonomial_eq_mul norm_eq
    refine ⟨τ', max_le, ((hF τ').div_const _).congr_fun fun T ↦ ?_⟩
    obtain low | high := le_or_gt T.1.trace B
    · simp [term, order T low]
    · have q_ne : q ≠ 0 := norm_pos_iff.1 (by linarith)
      simp only [term, monomial_eq, ← zpow_natCast, Int.toNat_sub_of_le high.le, zpow_sub₀ q_ne]
      ring
  obtain ⟨_, -, majorant⟩ := circle (q := R) (Complex.norm_of_nonneg (by positivity))
  have term_le (T q) (hq : q ∈ Metric.closedBall 0 R) : ‖term T q‖ ≤ ‖term T R‖ := by
    simp only [term, norm_mul, norm_pow]
    grw [mem_closedBall_zero_iff.1 hq, norm_real, ← Real.le_norm_self R]
  have holomorphic : DiffContOnCl ℂ (∑' T, term T ·) (Metric.ball 0 R) := .mk_ball
    (differentiableOn_tsum_of_summable_norm majorant.summable.norm (by fun_prop) Metric.isOpen_ball
      fun T q hq ↦ term_le T q (Metric.ball_subset_closedBall hq))
    (continuousOn_tsum (by fun_prop) majorant.summable.norm term_le)
  have value : ∑' T, term T 1 = F τ := by simpa [term] using (hF τ).tsum_eq
  suffices ∀ q ∈ frontier (Metric.ball 0 R), ‖∑' T, term T q‖ ≤ S * Real.exp (-1) from
    value ▸ norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball holomorphic this
      (subset_closure (by simpa))
  intro q hq
  have norm_eq : ‖q‖ = R := by simpa using Metric.frontier_ball_subset_sphere hq
  obtain ⟨τ', max_le, series⟩ := circle norm_eq
  have value_le : ‖F τ'‖ ≤ S * τ'.thetaMax ^ m :=
    (div_le_iff₀ (pow_pos τ'.thetaMax_pos m)).1 (bound τ')
  have gain : Real.exp (36 * (reductionConstant (Fintype.card ι)) * (Fintype.card ι) * m + 1) ≤ R ^ B := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    grw [← large, ← Real.two_le_pi]
    simp [field]
  calc _ = ‖F τ'‖ / R ^ B := by simp [series.tsum_eq, norm_eq]
    _ ≤ S * (Real.exp (36 * (reductionConstant (Fintype.card ι))) ^ (Fintype.card ι)) ^ m / Real.exp (36 * (reductionConstant (Fintype.card ι)) * (Fintype.card ι) * m + 1) := by
        grw [value_le, max_le, gain, (lt_add_one _).trans_le (Real.add_one_le_exp (36 * (reductionConstant (Fintype.card ι))))]
        exact τ'.thetaMax_pos.le
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_div_assoc, ← Real.exp_sub]
        ring_nf
def thetaNullJet (τ : SiegelSpace ι) (M : ℕ) (i : ThetaChar ι M × Option ι) : ℂ :=
  τ.weightedTheta (i.2.elim 1 (M • X ·)) i.1.toReal 0
theorem exists_norm_eval_thetaNullJet_le {α : Type} [Fintype α]
    (Q : α → MvPolynomial (ThetaChar ι M × Option ι) ℂ) :
    ∃ S > 0, ∀ i (τ : SiegelSpace ι), τ.IsReduced → ‖eval (τ.thetaNullJet M) (Q i)‖ ≤ S := by
  have bounded (i) : ∃ r, ∀ τ : SiegelSpace ι, τ.IsReduced → ‖τ.thetaNullJet M i‖ ≤ r := by
    let s := (2 * (reductionConstant (Fintype.card ι)) : ℝ)
    have pos : 0 < s := by positivity [reductionConstant_pos (Fintype.card ι)]
    obtain ⟨b, summable, majorises⟩ := exists_summable_majorant_of_le_imPart
      (i.2.elim 1 (M • X ·)) (inv_pos.2 pos) ‖(i.1.toReal, (0 : ι → ℂ))‖
    refine ⟨∑' v, b v, fun τ reduced ↦ ?_⟩
    have le_imPart (v : ι → ℝ) : s⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ τ.imPart *ᵥ v :=
      (inv_mul_le_iff₀ pos).2 (reduced.dotProduct_le v)
    exact tsum_of_norm_bounded summable.hasSum (majorises τ _ _ le_imPart le_rfl)
  choose r jet_le using bounded
  have compact : IsCompact (Set.univ.pi fun i ↦ Metric.closedBall (0 : ℂ) (r i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall ..
  obtain ⟨S, pos, le⟩ :=
    (compact.image (continuous_pi fun i ↦ (Q i).continuous_eval)).isBounded.exists_pos_norm_le
  exact ⟨S, pos, fun i τ reduced ↦ (norm_le_pi_norm _ i).trans
    (le _ ⟨_, fun j _ ↦ by simpa using jet_le j τ reduced, rfl⟩)⟩
variable [DecidableEq ι]
variable (m) in
def IsModularForm {E : Type} [SMul ℂ E] (F : SiegelSpace ι → E)
    (G : symplecticGroup ι ℤ → SiegelSpace ι → E) : Prop :=
  ∀ γ τ, ∃ j : ℂ, ‖j‖ = ‖τ.thetaMultiplier γ‖ ^ m ∧ F τ = j • G γ (γ • τ)
namespace IsModularForm
protected theorem eval {κ : Type} {f : SiegelSpace ι → κ → ℂ} {t} (hf : IsModularForm m f t)
    {P : MvPolynomial κ ℂ} {k} (hP : P.IsHomogeneous k) :
    IsModularForm (m * k) (fun τ ↦ eval (f τ) P) fun γ τ ↦ eval (t γ τ) P := fun γ τ ↦ by
  obtain ⟨j, modulus, law⟩ := hf γ τ
  exact ⟨j ^ k, by rw [norm_pow, modulus, pow_mul], by simp [law, hP.eval_smul]⟩
variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E] {F : SiegelSpace ι → E} {G}
  (hF : IsModularForm m F G)
include hF
theorem norm_div_eq (γ τ) : ‖F τ‖ / τ.thetaMax ^ m = ‖G γ (γ • τ)‖ / (γ • τ).thetaMax ^ m := by
  obtain ⟨j, modulus, law⟩ := hF γ τ
  simp [law, norm_smul, modulus, τ.thetaMax_smul γ, mul_pow, mul_div_mul_left,
    thetaMultiplier_ne_zero]
theorem norm_div_le (bound : ∀ γ τ, τ.IsReduced → ‖G γ τ‖ ≤ S) (τ) :
    ‖F τ‖ / τ.thetaMax ^ m ≤ S := by
  obtain ⟨γ, reduced⟩ := τ.exists_isReduced_smul
  grw [hF.norm_div_eq γ, ← one_le_thetaMax, one_pow, div_one, bound γ _ reduced]
end IsModularForm
theorem IsModularForm.eq_zero_iff [NeZero M] {F : SiegelSpace ι → ℂ} {G} (hF : IsModularForm m F G)
    {C : ℝ} (bounded : ∀ γ τ, τ.IsReduced → ‖G γ τ‖ ≤ C)
    {a : _ → FourierExponent ι → ℂ} (series : ∀ γ, HasFourierSeries M (G γ) (a γ))
    (large : 4 * (reductionConstant (Fintype.card ι)) * M ^ 2 * (36 * (reductionConstant (Fintype.card ι)) * (Fintype.card ι) * m + 1) ≤ B) :
    F = 0 ↔ ∀ γ (T : FourierExponent ι), T.1.trace ≤ B → a γ T = 0 := by
  refine ⟨fun zero γ T _ ↦ ?_, fun order ↦ ?_⟩
  ·
    have translate_zero : G γ = 0 := funext <| (MulAction.surjective γ).forall.2 fun τ ↦ by
      simpa [zero, (thetaMax_pos _).ne'] using (hF.norm_div_eq γ τ).symm
    exact congrFun ((series γ).eq_zero_iff.1 translate_zero) T
  let S := ⨆ τ, ‖F τ‖ / τ.thetaMax ^ m
  have bound (τ) : ‖F τ‖ / τ.thetaMax ^ m ≤ S :=
    le_ciSup ⟨C, Set.forall_mem_range.2 (hF.norm_div_le bounded)⟩ τ
  have translate_le (γ) : ∀ τ, ‖G γ τ‖ / τ.thetaMax ^ m ≤ S :=
    (MulAction.surjective γ).forall.2 fun τ ↦ (hF.norm_div_eq γ τ).ge.trans (bound τ)
  have improved : S ≤ S * Real.exp (-1) := ciSup_le <| hF.norm_div_le fun γ _ ↦
    (series γ).norm_le_of_isReduced (order γ) large (translate_le γ)
  have nonpos : S ≤ 0 := by nlinarith [Real.exp_lt_one_iff.2 neg_one_lt_zero]
  ext τ
  simpa [div_le_iff₀ (pow_pos τ.thetaMax_pos m)] using (bound τ).trans nonpos
end SiegelSpace
end
end

-- Lib.Lie.Nilpotent.Morozov
section
open Matrix Module.End Submodule
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {N V : Submodule K (Fin n → K)}
  {g : GL (Fin n) K}
theorem isIdeal_inf_killingPerp (hV : V.IsSubalgebra) : (V ⊓ L.killingPerp V).IsIdeal V :=
  hV.isIdeal_inf fun a ha _ ↦ lie_mem_killingPerp (hV a ha)
theorem mulVec_mem_normalizer_inf_killingPerp (hg : g ∈ L.autGroup K)
    (hV : ∀ x ∈ V, g.1 *ᵥ x ∈ V) : ∀ x ∈ V.normalizer ⊓ L.killingPerp V.normalizer,
      g.1 *ᵥ x ∈ V.normalizer ⊓ L.killingPerp V.normalizer := by
  have kept := mulVec_mem_transporter hg hV hV
  refine fun x hx ↦ ⟨kept x hx.1, mem_killingPerp.2 fun a ha ↦ ?_⟩
  obtain ⟨b, hb, rfl⟩ := (map_mulVecLin_eq_self_of_mapsTo kept).ge ha
  exact (IsHom.mulVec_dotProduct_killing _ _ hg g.isUnit).trans (mem_killingPerp.1 hx.2 b hb)
theorem IsNilSubalgebra.killingPerp_normalizer_le (hN : L.IsNilSubalgebra N)
    (radical_le : N.normalizer ⊓ L.killingPerp N.normalizer ≤ N) :
    L.killingPerp N.normalizer ≤ N :=
  hN.le_of_transporter_inf_le (fun a ha _ ↦ lie_mem_killingPerp
    (isSubalgebra_normalizer a (hN.isSubalgebra.le_normalizer ha))) radical_le
variable [CharZero K] (hL : L.IsKilling)
include hL
theorem IsKilling.isNilSubalgebra_normalizer_inf_killingPerp (V : Submodule K (Fin n → K)) :
    L.IsNilSubalgebra (V.normalizer ⊓ L.killingPerp V.normalizer) := by
  refine ⟨(isIdeal_inf_killingPerp isSubalgebra_normalizer).isSubalgebra, fun a ha ↦ ?_⟩
  wlog closed : IsAlgClosed K generalizing K
  · let Ω := AlgebraicClosure K
    let ι := algebraMap K Ω
    rw [← IsNilpotent.map_iff (f := ι.mapMatrix) (map_injective ι.injective), ι.mapMatrix_apply,
      map_ad]
    refine this (V.piBaseChange Ω) _ ?_ inferInstance
    simpa only [transporter_piBaseChange, killingPerp_piBaseChange, mem_inf,
      algebraMap_comp_mem_piBaseChange_iff, ι] using ha
  obtain ⟨s, x, rfl, semisimple, nilpotent, polynomial, commute⟩ :=
    hL.exists_eq_isSemisimple_add_isNilpotent a
  suffices L.ad K s = 0 by simpa [this] using nilpotent
  refine semisimple.isDiagonalizable.eq_zero_of_forall_trace_mul_applyFun fun φ ↦ ?_
  obtain ⟨h, ad_h⟩ : ∃ h, L.ad K h = (L.ad K s).applyFun (φ ·) :=
    hL.exists_ad_eq_applyFun semisimple.isDiagonalizable (by simp)
  have h_polynomial : L.ad K h ∈ Algebra.adjoin K {L.ad K (s + x)} :=
    Algebra.adjoin_singleton_le
      (by simpa using sub_mem (Algebra.self_mem_adjoin_singleton K _) polynomial)
      (ad_h ▸ applyFun_mem_adjoin _ _)
  have a_perp : h ⬝ᵥ L.killing K *ᵥ (s + x) = 0 :=
    mem_killingPerp.1 ha.2 h (mulVec_mem_of_mem_adjoin_singleton h_polynomial ha.1)
  have x_perp : h ⬝ᵥ L.killing K *ᵥ x = 0 := killing_eq_zero_of_isNilpotent nilpotent
    (kerAd_le_of_mem_adjoin h_polynomial (lie_eq_zero_comm.1 commute))
  rw [← ad_h, ← dotProduct_killing_mulVec_eq_trace, killing_comm]
  simpa [mulVec_add, x_perp] using a_perp
theorem IsKilling.killingPerp_engelFiltration_le (complement : L.killingPerp N.normalizer ≤ N)
    (j : ℤ) : L.killingPerp (L.engelFiltration N j) ≤ L.engelFiltration N (1 - j) := by
  have natural (k : ℕ) : L.killingPerp (L.engelFiltration N k) ≤ L.engelFiltration N (1 - k) := by
    induction k with
    | zero =>
      exact (killingPerp_antitone normalizer_le_engelFiltration_zero).trans
        (complement.trans le_engelFiltration_one)
    | succ k ih =>
      refine fun x hx ↦ transporter_engelFiltration_le (by omega) (mem_transporter.2 fun a ha ↦ ?_)
      simpa [neg_add_eq_sub] using ih (lie_mem_killingPerp (fun _ ↦ lie_mem_engelFiltration ha) hx)
  obtain ⟨k, rfl | rfl⟩ := j.eq_nat_or_neg
  · exact natural k
  · simpa [killingPerp_killingPerp (hL.isUnit_killing K), add_comm] using
      L.killingPerp_antitone (natural (k + 1))
variable (O : ValuationSubring K)
theorem IsNilSubalgebra.exists_degreeGE_eq_engelFiltration (hN : L.IsNilSubalgebra N)
    (complement : L.killingPerp N.normalizer ≤ N) :
    ∃ h, (∀ j, (L.killing K *ᵥ h) j ∈ O) ∧ L.IsBoundedGrading n h ∧
      ∀ j, L.degreeGE h j = L.engelFiltration N j := by
  let A := L.engelFiltration N
  have dual := hL.killingPerp_engelFiltration_le complement
  obtain ⟨δ, mem, splits⟩ := hN.exists_commutator_sub_smul_mem O
  have perfect := hL.isUnit_killing K
  let h := L.killingProj K δ
  have integral (j) : (L.killing K *ᵥ h) j ∈ O := by
    rw [← single_one_dotProduct j (_ *ᵥ h), dotProduct_killing_killingProj perfect, ad_single]
    exact sum_mem fun i _ ↦ O.toSubring.matrix.mul_mem (fun _ _ ↦ intCast_mem O.toSubring _) mem i i
  have acts {j x} (hx : x ∈ A j) : ⁅h, x⁆ - (j : K) • x ∈ A (j + 1) := by
    have projection :
        ⁅h, x⁆ - (j : K) • x = L.killingProj K (⁅δ, L.ad K x⁆ - (j : K) • L.ad K x) := by
      simp [h, killingProj_lie_ad perfect, killingProj_ad perfect]
    rw [projection, show j + 1 = 1 - -j by ring]
    refine dual (-j) <| mem_killingPerp.2 fun y hy ↦ ?_
    rw [dotProduct_killing_killingProj perfect]
    exact hN.trace_eq_zero (by simpa using! mul_mem_engelLowering hy (splits j _ hx))
  have bot {j x} (lt : (n : ℤ) < j) (hx : x ∈ A j) : x = 0 :=
    hL.eq_zero_of_forall_lie_eq_zero fun v ↦ hx 0 v (hN.engelFlag_eq_top.ge trivial)
  have top (x) : x ∈ A (-n) := by
    simpa [A] using dual (n + 1) (mem_killingPerp.2 fun y hy ↦ by simp [bot (lt_add_one _) hy])
  have le (j) : A j ≤ L.degrees h (.Icc j n) :=
    le_iSup_eigenspace_of_filtration (fun _ _ hx ↦ by simpa using acts hx) (fun _ lt _ ↦ bot lt) j
  have bounded : L.IsBoundedGrading n h := top_unique fun x _ ↦ le (-n) (top x)
  replace le (j) : A j ≤ L.degreeGE h j := (le j).trans (degrees_mono Set.Icc_subset_Ici_self)
  refine ⟨h, integral, bounded, fun j ↦ le_antisymm ?_ (le j)⟩
  calc L.degreeGE h j = L.killingPerp (L.degreeGE h (1 - j)) :=
        (bounded.killingPerp_degrees hL).symm
    _ ≤ L.killingPerp (A (1 - j)) := killingPerp_antitone (le _)
    _ ≤ A j := by simpa using dual (1 - j)
theorem IsKilling.morozov (hN : L.IsNilSubalgebra N) :
    ∃ h, (∀ j, (L.killing K *ᵥ h) j ∈ O) ∧ L.IsBoundedGrading n h ∧
      N.normalizer ≤ L.degreeGE h 0 ∧ N ≤ L.degreeGE h 1 ∧ ∀ g ∈ L.autGroup K,
        (∀ x ∈ N, g.1 *ᵥ x ∈ N) → ∀ j, ∀ x ∈ L.degreeGE h j, g.1 *ᵥ x ∈ L.degreeGE h j := by
  induction N using WellFoundedGT.induction with | _ N ih => ?_
  let R := N.normalizer ⊓ L.killingPerp N.normalizer
  have le : N ≤ R := le_inf hN.isSubalgebra.le_normalizer hN.le_killingPerp_normalizer
  obtain equal | lt := le.eq_or_lt
  ·
    obtain ⟨h, integral, bounded, eq⟩ :=
      hN.exists_degreeGE_eq_engelFiltration hL O (hN.killingPerp_normalizer_le equal.ge)
    refine ⟨h, integral, bounded, normalizer_le_engelFiltration_zero.trans (eq 0).ge,
      le_engelFiltration_one.trans (eq 1).ge, fun g hg maps j ↦ ?_⟩
    let Kept (U : Submodule K (Fin n → K)) := ∀ x ∈ U, g.1 *ᵥ x ∈ U
    have flag (k) : Kept (N.engelFlag k) :=
      Function.Iterate.rec Kept (by simp [Kept]) (fun _ ↦ mulVec_mem_transporter hg maps) _
    rw [eq]
    exact fun x hx k ↦ mulVec_mem_transporter hg (flag (k + j)) (flag k) x (hx k)
  ·
    obtain ⟨h, integral, bounded, nonneg, positive, keeps⟩ :=
      ih R lt (hL.isNilSubalgebra_normalizer_inf_killingPerp N)
    exact ⟨h, integral, bounded,
      (isIdeal_inf_killingPerp isSubalgebra_normalizer).normalizes.trans nonneg, le.trans positive,
      fun g hg maps ↦ keeps g hg (mulVec_mem_normalizer_inf_killingPerp hg maps)⟩
theorem IsKilling.exists_not_disjoint_degreeGE_one (hV : V.IsSubalgebra)
    (free : V.centralizer = ⊥) (not_semisimple : ¬L.IsSemisimpleSubalgebra V) :
    ∃ h, L.IsBoundedGrading n h ∧ V ≤ L.degreeGE h 0 ∧ ¬Disjoint V (L.degreeGE h 1) ∧
      ∀ g ∈ L.autGroup K, (∀ x ∈ V, g.1 *ᵥ x ∈ V) →
        ∀ x ∈ L.degreeGE h 1, g.1 *ᵥ x ∈ L.degreeGE h 1 := by
  obtain ⟨h, -, bounded, nonneg, radical, keeps⟩ :=
    hL.morozov ⊤ (hL.isNilSubalgebra_normalizer_inf_killingPerp V)
  replace nonneg : V.normalizer ≤ L.degreeGE h 0 :=
    (isIdeal_inf_killingPerp isSubalgebra_normalizer).normalizes.trans nonneg
  refine ⟨h, bounded, hV.le_normalizer.trans nonneg, fun disjoint ↦ not_semisimple ?_,
    fun g hg maps ↦ keeps g hg (mulVec_mem_normalizer_inf_killingPerp hg maps) 1⟩
  have regular : Disjoint V (L.killingPerp V.normalizer) :=
    disjoint_def.2 fun x hx perp ↦ disjoint.le_bot ⟨hx, radical ⟨hV x hx, perp⟩⟩
  exact IsIdeal.isSemisimpleSubalgebra ⟨hV, le_rfl⟩ (by simp [free]) regular
end LieLattice
end

-- Lib.BDivisor.MeanValue
section
open Module IntermediateField Submodule Set
namespace FunctionField.CartierBDivisor
variable {k K σ τ υ : Type} [Field k] [Field K] [Algebra k K] {D N : CartierBDivisor k K}
    {n r : ℕ}
  [Fintype σ] [Fintype τ] [Fintype υ] {x : σ → K} {w : τ → K} {u : υ → K} {y : K}
variable (D) in
def IsNonnegOnMovableCurves : Prop :=
  ∀ (F : IntermediateField k K) [HasDimension F K 1], ¬(pullback F K (-D)).IsBig
variable [CharZero k]
theorem isNonnegOnMovableCurves_zero : (0 : CartierBDivisor k K).IsNonnegOnMovableCurves :=
  fun F _ big ↦ big.ne' (by simpa using volume_nsmul 0 (0 : CartierBDivisor F K))
theorem IsNonnegOnMovableCurves.mono (h : D.IsNonnegOnMovableCurves) (le : D ≤ N) :
    N.IsNonnegOnMovableCurves :=
  fun F _ big ↦ h F (big.mono (pullback_mono (neg_le_neg le)))
theorem IsNonnegOnMovableCurves.nsmul (h : D.IsNonnegOnMovableCurves) (m : ℕ) :
    (m • D).IsNonnegOnMovableCurves :=
  fun F _ big ↦ h F (big.of_le_nsmul (m := m) (by simp))
theorem IsNonnegOnMovableCurves.of_nsmul {m : ℕ} (h : (m • D).IsNonnegOnMovableCurves)
    (hm : m ≠ 0) :
    D.IsNonnegOnMovableCurves :=
  fun F _ big ↦ h F (by simpa using big.nsmul hm.pos)
theorem IsNonnegOnMovableCurves.of_sections_eq_zero
    (h : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
      [Algebra.EssFiniteType F K] [IsIntegrallyClosedIn F K] (t : Unit → K),
      IsTranscendenceBasis F t → ∀ n > (0 : ℕ),
        ∀ s ∈ (n • pullback F K (-D) - poleDivisor F t).sections, s = 0) :
    D.IsNonnegOnMovableCurves := by
  intro F _ big
  obtain ⟨t, basis⟩ : ∃ t : Unit → K, IsTranscendenceBasis F t :=
    have ⟨_, basis⟩ := HasDimension.exists_isTranscendenceBasis F K
    ⟨_, basis.comp_equiv finOneEquiv.symm⟩
  obtain ⟨n, hn, s, hs, ne⟩ := big.exists_mem_sections (poleDivisor F t)
  let C := algebraicClosure F K
  have : Algebra.EssFiniteType C K := .of_comp F C K
  rw [Algebra.IsAlgebraic.isTranscendenceBasis_iff F C] at basis
  refine ne (h C t basis n hn s ?_)
  simpa [pullback_pullback] using algebraMap_mem_sections_pullback (k' := C) (E := K) hs
theorem volume_le_volume_sub_add [HasDimension k K 1] (g : K) (D : CartierBDivisor k K) :
    D.volume ≤ (D - poleDivisor k ![g]).volume + finrank k⟮g⟯ K := by
  obtain constant | hg : IsAlgebraic k g ∨ Transcendental k g := em _
  · simp [poleDivisor_eq_zero_of_isAlgebraic (x := ![g]) (by simpa)]
  have := hg.hasDimension (r := 0)
  have := HasDimension.finite k⟮g⟯ K
  set P := poleDivisor k ![g]
  set d := finrank k⟮g⟯ K
  have count (t : ℕ) : (t • D).ell ≤ (t • (D - P)).ell + t * d := by
    grw [(ell_mem_Icc_of_eq_add hg (sub_add_cancel _ _).symm).2, Set.finrank, finrank_le, smul_sub]
  suffices D.volume + -d ≤ (D - P).volume by linarith
  refine volume_add_le_of_ell (A := 0) (B := 0) fun t _ ↦ ?_
  simpa [mul_comm] using mod_cast count t
theorem IsNonnegOnMovableCurves.exists_finrank_le [Algebra.EssFiniteType k K]
    (h : (poleDivisor k u - poleDivisor k ![y]).IsNonnegOnMovableCurves)
    (F : IntermediateField k K) [HasDimension F K 1] (pos : 0 < finrank F⟮y⟯ K) :
    ∃ g, Transcendental k g ∧ poleDivisor k ![g] ≤ poleDivisor k u ∧
      finrank F⟮y⟯ K ≤ finrank F⟮g⟯ K := by
  obtain ⟨g, mem, poles⟩ := exists_subset_sections_poleDivisor F
    (W := (poleDivisor k u).sections) .of_finite
  obtain ⟨g, rfl⟩ : ∃ a, ![a] = g := ⟨g 0, FinVec.etaExpand_eq g⟩
  have le_g : poleDivisor F u ≤ poleDivisor F ![g] :=
    poleDivisor_le_iff.2 ⟨poleDivisor_nonneg, fun i ↦ poles (mem_sections_poleDivisor i)⟩
  have basis {f : K} (pos : 0 < finrank F⟮f⟯ K) : IsTranscendenceBasis F ![f] :=
    HasDimension.isTranscendenceBasis_of_finrank_pos (by rwa [Matrix.range_cons_empty])
  have nonpos : (poleDivisor F ![y] - poleDivisor F u).volume ≤ 0 := by
    simpa [IsBig] using! h F
  have larger : finrank F⟮y⟯ K ≤ finrank F⟮g⟯ K := by
    rify
    calc _ = (poleDivisor F ![y]).volume := by
          rw [volume_poleDivisor (basis pos), Matrix.range_cons_empty]
      _ ≤ (poleDivisor F ![y] - poleDivisor F ![g]).volume + finrank F⟮g⟯ K :=
        volume_le_volume_sub_add ..
      _ ≤ finrank F⟮g⟯ K := add_le_of_nonpos_left ((volume_mono_of_le (sub_le_sub_left le_g _)).trans nonpos)
  have hg : Transcendental F g := (basis (pos.trans_le larger)).1.transcendental 0
  exact ⟨g, hg.restrictScalars (algebraMap k F).injective,
    poleDivisor_le_iff.2 ⟨poleDivisor_nonneg, mem⟩, larger⟩
variable (top : adjoin k (range w) = ⊤)
include top
theorem volume_add_mul_le [HasDimension k K (r + 1)] {g : K} (hg : Transcendental k g)
    {z : Fin r → K} {d : ℕ} (degree : finrank (adjoin k⟮g⟯ (range z)) K = d)
    (le : poleDivisor k z ≤ N) : N.volume + (r + 1) * d ≤ (N + poleDivisor k ![g]).volume := by
  refine volume_add_le_of_ell (A := d • poleDivisor k w) (B := d • poleDivisor k w) fun j _ ↦ ?_
  set X := j • N + d • poleDivisor k w
  set ρ := (X.sections : Set K).finrank k⟮g⟯
  have := hg.hasDimension (r := r)
  have rank : d * j ^ r ≤ r.factorial * ρ := mul_pow_le_factorial_mul_finrank top degree le j
  have gain : X.ell + j * ρ ≤ (j • (N + poleDivisor k ![g]) + d • poleDivisor k w).ell :=
    (ell_mem_Icc_of_eq_add hg (by unfold X; module)).1
  rify [Nat.factorial_succ] at rank gain ⊢
  linear_combination (r + 1) * r.factorial * gain + (r + 1) * j * rank
theorem factorial_mul_ell_add_volume_le [HasDimension k K n]
    (h : (poleDivisor k u - poleDivisor k x).IsNonnegOnMovableCurves)
    (le : D + n • poleDivisor k w ≤ N) :
    n.factorial * D.ell + N.volume ≤
      n.factorial * (D - poleDivisor k x).ell + (N + poleDivisor k u).volume := by
  have grows (N : CartierBDivisor k K) : N.volume ≤ (N + poleDivisor k u).volume := by
    exact volume_mono_of_le (le_add_of_nonneg_right poleDivisor_nonneg)
  wlog nonneg : 0 ≤ D generalizing D N with effective
  ·
    obtain zero | pos := D.ell.eq_zero_or_pos
    · simpa [zero] using le_add_of_nonneg_of_le (by positivity) (grows N)
    obtain ⟨f, hf, ne⟩ := exists_mem_ne_zero_of_ne_bot (one_le_finrank_iff.1 pos)
    have shifted := effective (D := D + principal k f) (N := N + principal k f)
      (by grw [add_right_comm, le]) ((mem_sections_iff_nonneg ne).1 hf)
    simpa only [add_right_comm N (principal k f), ← sub_add_eq_add_sub, ell_add_principal ne,
      volume_add_principal ne] using shifted
  obtain same | ⟨y, hy, y_le, loss⟩ := ell_le_ell_sub_or x D
  · grw [← same, ← grows]
  set ρ := (D.sections : Set K).finrank k⟮y⟯
  replace loss : D.ell ≤ (D - poleDivisor k x).ell + ρ := loss
  obtain _ | r := n
  · have := HasDimension.finite k K
    exact absurd (.of_finite k y) hy
  have : HasDimension k⟮y⟯ K r := hy.hasDimension
  obtain ⟨z, basis, z_le, degree : r.factorial * ρ ≤ finrank (adjoin k⟮y⟯ (range z)) K⟩ :=
    exists_factorial_mul_finrank_le k⟮y⟯ top nonneg
  let F := adjoin k (range z)
  have : HasDimension F K 1 :=
    (basis.1.restrictScalars (algebraMap k _).injective).hasDimension_adjoin (add_comm 1 r)
  have comm (f : K) : finrank (adjoin k⟮f⟯ (range z)) K = finrank F⟮f⟯ K :=
    finrank_adjoin_adjoin_comm ..
  have pos : 0 < finrank F⟮y⟯ K :=
    have := basis.finiteDimensional_adjoin
    comm y ▸ finrank_pos
  obtain ⟨g, hg, g_le, larger : finrank F⟮y⟯ K ≤ finrank F⟮g⟯ K⟩ :=
    (h.mono (sub_le_sub_left y_le _)).exists_finrank_le F pos
  have gain := calc N.volume + (r + 1) * (r.factorial * ρ : ℕ)
    _ ≤ N.volume + (r + 1) * finrank F⟮g⟯ K := by grw [degree, comm, larger]
    _ ≤ (N + poleDivisor k ![g]).volume := volume_add_mul_le top hg (comm g) (z_le.trans le)
    _ ≤ (N + poleDivisor k u).volume := volume_mono_of_le (add_le_add le_rfl g_le)
  rify [Nat.factorial_succ] at loss gain ⊢
  linear_combination gain + (r + 1) * r.factorial * loss
omit top in
theorem IsNonnegOnMovableCurves.two_mul_volume_le [HasDimension k K n]
    (h : (poleDivisor k u - poleDivisor k x).IsNonnegOnMovableCurves) (D : CartierBDivisor k K) :
    2 * D.volume ≤ (D + poleDivisor k u).volume + (D - poleDivisor k x).volume := by
  obtain ⟨S, top⟩ := fg_top k K
  let A := -(n • poleDivisor k ((↑) : S → K))
  let L := poleDivisor k u
  let V := poleDivisor k x
  suffices D.volume + (D.volume - (D + L).volume) ≤ (D - V).volume by linarith
  refine volume_add_le_of_ell (A := A) (B := A) fun t _ ↦ ?_
  have ⟨L_eq, V_eq⟩ : t • L = poleDivisor k (u ^ t) ∧ t • V = poleDivisor k (x ^ t) := by
    simp [L, V, poleDivisor_pow]
  have powers : (t • L - t • V).IsNonnegOnMovableCurves := smul_sub t L V ▸ h.nsmul t
  have count : n.factorial * (t • D + A).ell + (t • D).volume ≤
      n.factorial * (t • D + A - t • V).ell + (t • D + t • L).volume := by
    rw [L_eq, V_eq] at powers ⊢
    exact factorial_mul_ell_add_volume_le (by simpa using top) powers (neg_add_cancel_right ..).le
  rw [← smul_add, volume_nsmul, volume_nsmul, add_sub_right_comm, ← smul_sub] at count
  linarith
end FunctionField.CartierBDivisor
end

-- Lib.BDivisor.Duality
section
namespace FunctionField
open CartierBDivisor Filter
variable {k K : Type} [Field k] [Field K] [Algebra k K] {D H : CartierBDivisor k K}
namespace CartierBDivisor
theorem exists_forall_pos_add_nsmul {I : AddSubgroup (CartierBDivisor k K)}
    {𝒯 : Finset (CartierBDivisor k K)}
    {S B : CartierBDivisor k K} {v : CartierBDivisor k K → ℝ} {n : ℕ}
    (scale : ∀ X Y (l : ℕ), X ≤ l • Y → v X ≤ l ^ n * v Y) (pos : 0 < v B)
    (cofinal : IsCofinal (I : Set (CartierBDivisor k K)))
    (mean : ∀ Λ ∈ I, ∃ a ∈ 𝒯, a ∈ I ∧ S - a ∈ I ∧ 2 * v Λ ≤ v (Λ + a) + v (Λ + (S - a))) :
    ∃ C, ∀ q : ℕ, 0 < v (C + q • S) := by
  classical
  obtain ⟨W₀, bound⟩ := ({0, B} ∪ 𝒯 ∪ 𝒯.image (S - ·)).exists_le
  obtain ⟨W, W_mem, W₀_le⟩ := cofinal W₀
  have nonneg : 0 ≤ W := (bound 0 (by simp)).trans W₀_le
  have le_W (a) (ha : a ∈ 𝒯) : a ≤ W ∧ S - a ≤ W :=
    ⟨(bound _ (by grind)).trans W₀_le, (bound _ (by grind)).trans W₀_le⟩
  refine ⟨W + ∑ a : 𝒯, |a - (2⁻¹ : ℚ) • S|, fun q ↦ ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * q + 1 := ⟨_, rfl⟩
  obtain ⟨t, t_eq⟩ : ∃ t, t = p * p ^ n := ⟨_, rfl⟩
  have ⟨p_pos, ht⟩ : 0 < p ∧ 0 < t := by simp [t_eq, hp]
  have first : v B ≤ v (t • W) := by
    simpa using scale B (t • W) 1
      (by grw [one_smul, bound B (by simp), W₀_le, ← le_self_nsmul nonneg ht.ne'])
  obtain ⟨η, hη, start⟩ : ∃ η > 0, v (t • W) = p * t * η :=
    ⟨_ / (p * t), by positivity [pos.trans_le first], (mul_div_cancel₀ _ (by positivity)).symm⟩
  have walk (l : ℕ) : ∃ Λ ∈ I, ∃ d : EuclideanSpace ℝ 𝒯, Λ ≤ (t + l) • W ∧
      (∀ u, Λ u = t * W u + l * (S u / 2) + d ⬝ᵥ (·.1 u - S u / 2)) ∧
      v (t • W) - l * η ≤ v Λ - η * ‖d‖ ^ 2 := by
    induction l with
    | zero => exact ⟨t • W, nsmul_mem W_mem t, 0, by simp⟩
    | succ l ih =>
      obtain ⟨Λ, mem, d, le, eq, reached⟩ := ih
      obtain ⟨a, ha, plus, minus, mean⟩ := mean Λ mem
      let e : EuclideanSpace ℝ 𝒯 := .single ⟨a, ha⟩ 1
      have below {X} (X_le : X ≤ W) : Λ + X ≤ (t + (l + 1)) • W := by
        grw [le, X_le, ← add_assoc, succ_nsmul]
      by_contra! worse
      have worse_plus : v (Λ + a) - η * ‖d + e‖ ^ 2 < v (t • W) - (l + 1) * η := mod_cast
        worse _ (add_mem mem plus) (d + e) (below (le_W a ha).1) fun u ↦ by simp [eq, e]; ring
      have worse_minus : v (Λ + (S - a)) - η * ‖d - e‖ ^ 2 < v (t • W) - (l + 1) * η := mod_cast
        worse _ (add_mem mem minus) (d - e) (below (le_W a ha).2) fun u ↦ by simp [eq, e]; ring
      have parallelogram : ‖d + e‖ ^ 2 + ‖d - e‖ ^ 2 = 2 * (‖d‖ ^ 2 + 1) := by
        simp [parallelogram_law_with_norm ℝ, e]
      linarith [congrArg (η * ·) parallelogram]
  obtain ⟨Λ, -, d, le, eq, reached⟩ := walk (2 * q * t)
  have lt : η * ‖d‖ ^ 2 < v Λ := sub_pos.1 <| calc
    0 < t * η := by positivity
    _ = p * t * η - (2 * q * t : ℕ) * η := by simp [hp]; ring
    _ ≤ _ := start ▸ reached
  have square : η * ‖d‖ ^ 2 ≤ η * t ^ 2 := calc
    _ ≤ v Λ := lt.le
    _ ≤ p ^ n * v (t • W) := scale _ _ p (le.trans_eq (by rw [hp]; module))
    _ = η * t ^ 2 := by
      rw [start, t_eq]
      push_cast
      ring
  have small (a) : |d a| ≤ t := (d.norm_apply_le a).trans
    (le_of_sq_le_sq (le_of_mul_le_mul_left square hη) t.cast_nonneg)
  suffices Λ ≤ t • (W + ∑ a : 𝒯, |a - (2⁻¹ : ℚ) • S| + q • S) from pos_of_mul_pos_right
    ((lt.trans_le' (by positivity)).trans_le (scale _ _ t this)) (by positivity)
  intro u
  have drift : d ⬝ᵥ (·.1 u - S u / 2) ≤ ∑ a : 𝒯, t * |a.1 u - S u / 2| :=
    Finset.sum_le_sum fun a _ ↦ by grw [le_abs_self (_ * _), abs_mul, small]
  calc Λ u ≤ t * W u + 2 * q * t * (S u / 2) + t * ∑ a : 𝒯, |a.1 u - S u / 2| := by
        simpa [eq, Finset.mul_sum] using drift
    _ = _ := by simp [div_eq_inv_mul]; ring
theorem IsNonnegOnMovableCurves.add_isBig [CharZero k] [Algebra.EssFiniteType k K]
    (h : D.IsNonnegOnMovableCurves) (big : H.IsBig) : (D + H).IsBig := by
  obtain ⟨n, dimension⟩ := exists_hasDimension k K
  obtain ⟨m, hm, _, _, w, x, eq⟩ := D.exists_nsmul_eq_poleDivisor_sub
  set L := poleDivisor k w
  have curves : (L - poleDivisor k x).IsNonnegOnMovableCurves := eq ▸ h.nsmul m
  have mean (Λ : CartierBDivisor k K) : 2 * Λ.volume ≤
      (Λ + L).volume + (Λ + (m • D - L)).volume := by
    simpa [eq, ← sub_eq_add_neg] using curves.two_mul_volume_le Λ
  obtain ⟨C, walk⟩ : ∃ C, ∀ R : ℕ, (C + R • m • D).IsBig :=
    exists_forall_pos_add_nsmul (I := ⊤) (𝒯 := {L}) (n := n)
      (fun _ _ _ le ↦ (volume_mono_of_le le).trans_eq (volume_nsmul ..)) big .univ (by simp [mean])
  obtain ⟨R, -, room : (R • m • H - C).IsBig⟩ := (big.nsmul hm).exists_nsmul_sub C
  exact ((walk R).add room).of_le_nsmul (m := R * m) (le_of_eq (by module))
end CartierBDivisor
end FunctionField
end

-- Lib.BDivisor.EffectiveDuality
section
open IntermediateField Set
namespace FunctionField.CartierBDivisor
variable {k K ι κ : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Fintype ι] [Fintype κ]
  {n : ℕ} [HasDimension k K n] {w : κ → K} {x : ι → K} (top : adjoin k (range w) = ⊤)
include top
theorem antitone_volume_sub_factorial_mul_ell (D : CartierBDivisor k K) :
    letI V := poleDivisor k x
    Antitone fun m : ℕ ↦
      (D - m • V + (n • poleDivisor k w + V)).volume - n.factorial * (D - m • V).ell := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have step := factorial_mul_ell_add_volume_le (x := x) (u := x) (D := D - m • poleDivisor k x)
    top (by simpa using isNonnegOnMovableCurves_zero) le_rfl
  rw [add_assoc] at step
  rw [succ_nsmul, ← sub_sub, sub_add_add_cancel]
  linarith
theorem effective_duality (h : (poleDivisor k w - poleDivisor k x).IsNonnegOnMovableCurves)
    {c R s : ℕ} (degree : (poleDivisor k w).volume + (n + 2) ≤ c)
    (large : n * c * (R + 3) ^ (n - 1) + c < s) :
    ((s * (R + 2)) • poleDivisor k w - (s * R) • poleDivisor k x).sections ≠ ⊥ := by
  obtain ⟨d, d_eq, hilbert⟩ := exists_volume_eq_and_mul_pow_le (n := n) top
  rw [d_eq] at degree
  norm_cast at degree
  set L := poleDivisor k w
  set V := poleDivisor k x
  set t := s * (R + 2) with t_eq
  set X := t • L - (s * R) • V
  obtain ⟨j, j_eq : t = j + d⟩ := Nat.exists_eq_add_of_le' (show d ≤ t by lia)
  have ⟨L_nonneg, V_nonneg⟩ : 0 ≤ L ∧ 0 ≤ V := ⟨poleDivisor_nonneg, poleDivisor_nonneg⟩
  have j_add : j + c ≤ s * (R + 3) := by lia
  have pos : L.IsBig := isBig_poleDivisor (Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top)
  have big (R : ℕ) : (R • (L - V) + L).IsBig := (h.nsmul R).add_isBig pos
  let B := n • L + V
  have lower : s • (L + (R • (L - V) + L)) = X := by
    unfold X t
    module
  have upper : t • L + B + (1 • (L - V) + L) ≤ (j + c) • L := by
    grw [← degree, j_eq]
    exact le_of_eq (by unfold B; module)
  intro bot
  have defect := calc s ^ n * L.volume
    _ ≤ (X + B).volume - n.factorial * X.ell := by
      grw [(big R).volume_le_volume_add L, ← volume_nsmul, lower, ell, bot]
      simpa using volume_mono_of_le (le_add_of_nonneg_right (show 0 ≤ B by positivity) : X ≤ X + B)

    _ ≤ (t • L + B).volume - n.factorial * (t • L).ell := by
      simpa using antitone_volume_sub_factorial_mul_ell (x := x) top (t • L) (s * R).zero_le
    _ ≤ ((j + c) • L).volume - (d * j ^ n : ℕ) := by
      refine sub_le_sub (((big 1).volume_le_volume_add _).trans (volume_mono_of_le upper)) ?_
      rw [j_eq]
      exact_mod_cast hilbert j
    _ = ((j + c) ^ n - j ^ n) * L.volume := by
      simp [volume_nsmul, d_eq, mul_sub, mul_comm]
  refine (le_of_mul_le_mul_right defect pos).not_gt ?_
  obtain _ | r := n
  · simp
  have s_pos : 0 < s := large.pos
  replace large : c * (r + 1) * (R + 3) ^ r < s := by lia
  rify at large j_add
  calc ((j + c) ^ (r + 1) - j ^ (r + 1) : ℝ) ≤ c * (r + 1) * (j + c) ^ r := by
        simpa [abs_of_nonneg, add_nonneg] using
          le_of_abs_le (abs_pow_sub_pow_le (j + c : ℝ) j (r + 1))
    _ < s ^ (r + 1) := by grw [j_add, mul_pow, mul_left_comm, large, pow_succ]
end FunctionField.CartierBDivisor
end

-- Lib.BDivisor.Metric
section
open Asymptotics FunctionField CartierBDivisor ComplexPoint Filter Topology Set
theorem pi_enorm_eq_iSup {ι : Type*} [Fintype ι] (z : ι → ℂ) : ‖z‖ₑ = ⨆ i, ‖z i‖ₑ := by
  simp [eNorm_eq_nnNorm, Pi.nnNorm_def, ENNReal.coe_finset_sup, Finset.sup_univ_eq_iSup]
theorem Asymptotics.IsBigO.exists_log_enorm_le {α E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : α → E} {g : α → F} (h : f =O[⊤] g) :
    ∃ C : ℝ, ∀ x, ENNReal.log ‖f x‖ₑ ≤ ENNReal.log ‖g x‖ₑ + C := by
  obtain ⟨C, pos, le⟩ := h.exists_pos
  refine ⟨C.log, fun x ↦ EReal.exp_le_exp_iff.1 ?_⟩
  simpa [EReal.exp_add, Real.exp_log pos, ENNReal.ofReal_mul pos.le, mul_comm] using
    ENNReal.ofReal_le_ofReal (isBigOWith_top.1 le x)
theorem Topology.IsInducing.isBigO_top {α V W : Type} [TopologicalSpace α] [Norm V]
    [SeminormedAddCommGroup W] {e : α → W} (he : IsInducing e) {f : α → V} {x : α} {t : ℕ}
    (near : f =O[𝓝 x] (‖e · - e x‖ ^ t))
    (far : f =O[⊤] fun z ↦ (1 + ‖e z‖) ^ t) :
    f =O[⊤] (‖e · - e x‖ ^ t) := by
  obtain ⟨C, -, ε, pos, inside⟩ := near.exists_mem_basis (he.basis_nhds Metric.nhds_basis_ball)
  let U := e ⁻¹' Metric.ball (e x) ε
  have const : (fun _ ↦ 1 + ‖e x‖) =O[𝓟 Uᶜ] (‖e · - e x‖) :=
    (isBigO_const_left_iff_pos_le_norm (by positivity)).2 ⟨ε, pos, by simp [U, dist_eq_norm]⟩
  have triangle (z) : ‖1 + ‖e z‖‖ ≤ 1 + ‖e x‖ + ‖e z - e x‖ := by
    grw [Real.norm_of_nonneg (by positivity), norm_le_insert' _ (e x), add_assoc]
  have linear : (1 + ‖e ·‖) =O[𝓟 Uᶜ] (‖e · - e x‖) :=
    .trans (.of_norm_le triangle) (const.add (isBigO_refl ..))
  rw [← principal_univ, ← union_compl_self U, ← sup_principal]
  exact .sup (.of_bound C inside) ((far.mono le_top).trans (linear.pow t))
namespace EtaleModel
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]
  {ξ : σ → K} {M : EtaleModel k ξ} {u v w w' : M.Point → EReal}
  {A B D D' : CartierBDivisor k K}
variable (M) in
inductive IsPotential : (M.Point → EReal) → CartierBDivisor k K → Prop
  | intro {α : Type} [Fintype α] (S : α → M.ring) (ne : (S · : α → K) ≠ 0) :
    IsPotential (ENNReal.log ‖· ∘ S‖ₑ) (hyperplaneDivisor k (S · : α → K))
namespace IsPotential
variable (hu : M.IsPotential u A) (hv : M.IsPotential v B)
include hu
theorem nsmul (m : ℕ) : M.IsPotential (m * u ·) (m • A) := by
  obtain ⟨S, ne⟩ := hu
  have := (Function.ne_iff.1 ne).nonempty
  convert intro (S ^ m) (pow_ne_zero m ne) using 1
  · simp [pi_enorm_eq_iSup, ← ENNReal.log_pow, ENNReal.iSup_pow]
  · exact (hyperplaneDivisor_pow ..).symm
include hv
theorem add : M.IsPotential (u + v) (A + B) := by
  obtain ⟨S, ne⟩ := hu
  obtain ⟨T, ne'⟩ := hv
  convert intro (segreProduct S T) (segreProduct_ne_zero.2 ⟨ne, ne'⟩) using 1
  · simp [funext_iff, pi_enorm_eq_iSup, iSup_prod, segreProduct, ← ENNReal.mul_iSup,
      ← ENNReal.iSup_mul, ENNReal.log_mul_add]
  · exact (hyperplaneDivisor_segreProduct ne ne').symm
theorem sup : M.IsPotential (u ⊔ v) (A ⊔ B) := by
  obtain ⟨S, ne⟩ := hu
  obtain ⟨T, ne'⟩ := hv
  let U := Sum.elim S T
  have union_ne : (U · : _ → K) ≠ 0 := fun zero ↦ ne (congrArg (· ∘ Sum.inl) zero)
  convert intro U union_ne using 1
  · simp [U, funext_iff, pi_enorm_eq_iSup, iSup_sum, ENNReal.log_monotone.map_sup]
  ·
    exact eq_of_forall_ge_iff (by simp [hyperplaneDivisor_le_iff, ne, ne', union_ne, U])
theorem exists_add_le_of_mem_sections {s : M.ring} (hs : ↑s ∈ (B - A).sections) :
    ∃ c : ℝ, ∀ x : M.Point, ENNReal.log ‖x s‖ₑ + u x ≤ v x + c := by
  obtain ⟨S, S_ne⟩ := hu
  obtain ⟨T, T_ne⟩ := hv
  have dominated (i) : IsValuativelyDominated k (s * S i : K) (T · : _ → K) :=
    isValuativelyDominated_of_mem_sections T_ne ((mem_sections_sub_hyperplaneDivisor S_ne).1 hs i)
  have small : (fun x : M.Point ↦ x s • x ∘ S) =O[⊤] (· ∘ T) := isBigO_pi.2 fun i ↦ by
    simpa using! isBigO_of_isValuativelyDominated (a := s * S i) (b := T) (dominated i)
  simpa [eNorm_smul, ENNReal.log_mul_add] using small.exists_log_enorm_le
end IsPotential
variable (M w) in
inductive IsWeightOn : CartierBDivisor k K → Prop
  | intro {u v : _} {A B : _} (hu : M.IsPotential u A) (hv : M.IsPotential v B) (C : ℝ)
    (bound : ∀ x, w x + v x ≤ u x + C) : IsWeightOn (A - B)
theorem isWeightOn_log_of_isBigO {α : Type} [Fintype α] {S : α → M.ring} (ne : (S · : α → K) ≠ 0)
    {V : M.Point → ℝ} {t : ℕ} (isBigO : V =O[⊤] (‖· ∘ S‖ ^ t)) :
    M.IsWeightOn (ENNReal.log ‖V ·‖ₑ) (t • hyperplaneDivisor k (S · : α → K)) := by
  obtain ⟨C, bound⟩ := isBigO.exists_log_enorm_le
  have potential := IsPotential.intro S ne
  simpa using IsWeightOn.intro (w := (ENNReal.log ‖V ·‖ₑ)) (potential.nsmul t) (potential.nsmul 0) C
    (by simpa [ENNReal.log_pow] using bound)
namespace IsWeightOn
theorem mono (h : M.IsWeightOn w D) {c : ℝ} (le : ∀ x, w' x ≤ w x + c) : M.IsWeightOn w' D := by
  obtain ⟨hu, hv, C, bound⟩ := h
  refine .intro hu hv (C + c) fun x ↦ ?_
  grw [le, add_right_comm, bound, add_assoc, EReal.coe_add]
theorem add (h : M.IsWeightOn w D) (h' : M.IsWeightOn w' D') :
    M.IsWeightOn (fun x ↦ w x + w' x) (D + D') := by
  obtain ⟨hu, hv, C, bound⟩ := h
  obtain ⟨hu', hv', C', bound'⟩ := h'
  rw [← add_sub_add_comm]
  refine .intro (hu.add hu') (hv.add hv') (C + C') fun x ↦ ?_
  simpa [add_add_add_comm] using add_le_add (bound x) (bound' x)
theorem nsmul (h : M.IsWeightOn w D) (m : ℕ) : M.IsWeightOn (m * w ·) (m • D) := by
  obtain ⟨hu, hv, C, bound⟩ := h
  rw [smul_sub]
  refine .intro (hu.nsmul m) (hv.nsmul m) (m * C) fun x ↦ ?_
  simpa [nsmul_add, EReal.nsmul_eq_mul] using nsmul_le_nsmul_right (bound x) m
theorem inf (h : M.IsWeightOn w D) (h' : M.IsWeightOn w D') : M.IsWeightOn w (D ⊓ D') := by
  obtain @⟨u, v, A, B, hu, hv, C, bound⟩ := h
  obtain @⟨u', v', A', B', hu', hv', C', bound'⟩ := h'
  have eq : A + A' - (B + A') ⊔ (A + B') = (A - B) ⊓ (A' - B') := by
    rw [sub_sup, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
  refine eq ▸ .intro (hu.add hu') ((hv.add hu').sup (hu.add hv')) (max C C') fun x ↦ ?_
  have left : w x + (v x + u' x) ≤ u x + u' x + C := by
    grw [← add_assoc, bound, add_right_comm]
  have right : w x + (u x + v' x) ≤ u x + u' x + C' := by
    grw [add_left_comm, bound', add_assoc]
  simpa only [Pi.sup_apply, Pi.add_apply, EReal.coe_strictMono.monotone.map_max, add_max] using
    max_le_max left right
theorem exists_forall_le {J : Type*} [Fintype J] [Nonempty J] {A : J → CartierBDivisor k K}
    (h : ∀ j, M.IsWeightOn w (A j)) : ∃ D, M.IsWeightOn w D ∧ ∀ j, D ≤ A j :=
  ⟨_, Finset.inf'_induction Finset.univ_nonempty A (fun _ h _ ↦ h.inf) fun j _ ↦ h j,
    fun j ↦ Finset.inf'_le A (Finset.mem_univ j)⟩
end IsWeightOn
theorem exists_family_vanishing_only_at [Fintype σ] [Nonempty σ] {x : M.Point}
    {χ : M.ring →ₐ[k] k} (hχ : (Algebra.ofId k ℂ).comp χ = x) :
    ∃ (α : Type) (_ : Fintype α) (g : α → M.ring), (g · : α → K) ≠ 0 ∧ (∀ a, χ (g a) = 0) ∧
      ∀ {t : ℕ} {f : M.Point → ℝ},
        f =O[𝓝 x] (‖M.etale.domain · - M.etale.domain x‖ ^ t) →
        f =O[⊤] (fun z ↦ (1 + ‖M.etale.domain z‖) ^ t) →
        f =O[⊤] (‖· ∘ g‖ ^ t) := by
  obtain ⟨Y, generates⟩ := Algebra.FiniteType.out (R := k) (A := M.ring)
  let y := Sum.elim ((↑) : Y → M.ring) M.coord
  let g (j) := y j - algebraMap k _ (χ (y j))
  have value (z : M.Point) : z ∘ g = z ∘ y - x ∘ y := by
    ext j
    simp [g, ← hχ]
  obtain ⟨i⟩ := ‹Nonempty σ›
  have nonconstant : ξ i ≠ algebraMap k K (χ (y (.inr i))) := fun eq ↦
    M.isTranscendenceBasis.1.transcendental i (eq ▸ isAlgebraic_algebraMap _)
  have g_ne : (g · : _ → K) ≠ 0 := Function.ne_iff.2 ⟨.inr i, sub_ne_zero.2 nonconstant⟩
  refine ⟨Y ⊕ σ, inferInstance, g, g_ne, by simp [g], fun {t f} near far ↦ ?_⟩
  have adjoin_eq : Algebra.adjoin k (range y) = ⊤ :=
    eq_top_mono (Algebra.adjoin_mono (by simp [y])) generates
  have dist_le : (‖M.etale.domain · - M.etale.domain x‖) =O[𝓝 x] (‖· ∘ y - x ∘ y‖) :=
    .norm_left (.of_norm_le fun z ↦ pi_norm_comp_le (z ∘ y - x ∘ y) .inr)
  have size_le : (1 + ‖M.etale.domain ·‖) =O[⊤] (1 + ‖· ∘ y‖) := .of_norm_le fun z ↦ by
    grw [Real.norm_of_nonneg (by positivity), ← pi_norm_comp_le (z ∘ y) .inr]
    rfl
  simpa only [value] using! (isClosedEmbedding_generators adjoin_eq).isInducing.isBigO_top
    (near.trans (dist_le.pow t)) (far.trans (size_le.pow t))
variable (M) in
def genericPoint (φ : K →ₐ[k] ℂ) : M.Point := φ.comp M.ring.val
section Generic
theorem mem_range_genericPoint {x : M.Point} (hx : Function.Injective x) :
    x ∈ range M.genericPoint :=
  ⟨IsFractionRing.liftAlgHom hx, AlgHom.ext (IsFractionRing.lift_algebraMap (K := K) hx)⟩
variable [Fintype σ]
theorem denseRange_genericPoint [Fact (Cardinal.aleph0 ≤ Algebra.trdeg k ℂ)] :
    DenseRange M.genericPoint :=
  have basis := M.etale.isTranscendenceBasis
  ((dense_setOf_algebraicIndependent k σ).preimage M.etale.domain.isOpenMap).mono
    fun _ independent ↦
      mem_range_genericPoint (basis.injective_of_algebraicIndependent_comp independent)
end Generic
section Extension
variable {k' K' τ : Type} [Field k'] [Field K'] [Algebra k' K'] [Algebra k' ℂ]
    [Algebra k k'] [Algebra K K']
  [Algebra k K'] [IsScalarTower k k' ℂ] [IsScalarTower k k' K'] [IsScalarTower k K K']
  {ξ' : τ → K'} {N : EtaleModel k' ξ'}
theorem IsPotential.comp_restrict (hu : M.IsPotential u A)
    (le : MapsTo (algebraMap K K') M.ring N.ring) :
    N.IsPotential (u ∘ restrict le) (pullback k' K' A) := by
  obtain ⟨S, ne⟩ := hu
  let T (a) : N.ring := ⟨algebraMap K K' (S a), le (S a).2⟩
  have potential : N.IsPotential (ENNReal.log ‖· ∘ T‖ₑ) (hyperplaneDivisor k' (T · : _ → K')) :=
    .intro T (by simpa [T, funext_iff] using ne)
  simpa [T] using! potential
variable (k' K') in
theorem IsPotential.exists_nonneg_add (hu : M.IsPotential u A) :
    ∃ a : K', a ≠ 0 ∧ ∀ {R : Subalgebra k' K'}
      (le : MapsTo (algebraMap K K') M.ring R) (mem : a ∈ R)
      (x : ComplexPoint k' R), 0 ≤ u (restrict le x) + ENNReal.log ‖x ⟨a, mem⟩‖ₑ := by
  obtain ⟨S, ne⟩ := hu
  obtain ⟨i, hi : (S i : K) ≠ 0⟩ := Function.ne_iff.1 ne
  refine ⟨(algebraMap K K' (S i))⁻¹, by simpa using hi, fun {R} le mem x ↦ ?_⟩
  have inverse : ⟨_, le (S i).2⟩ * ⟨_, mem⟩ = (1 : R) :=
    Subtype.ext (mul_inv_cancel₀ (by simpa using hi))
  rw [← ENNReal.log_mul_add, ENNReal.zero_le_log_iff]
  calc 1 = ‖x ⟨_, le (S i).2⟩‖ₑ * ‖x ⟨_, mem⟩‖ₑ := by
        rw [← eNorm_mul, ← map_mul, inverse, map_one, eNorm_one]
    _ ≤ _ := mul_le_mul_left
        (eNorm_le_iff_norm_le.2 (norm_le_pi_norm (ComplexPoint.restrict le x ∘ S) i)) _
end Extension
end EtaleModel
end

-- Lib.BDivisor.MaximumPrinciple
section
open FunctionField CartierBDivisor ComplexPoint Filter Topology Set
namespace EtaleModel
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] [Fintype σ]
  {η : σ → K} {M : EtaleModel k η}
theorem IsPotential.apply_mul_coord_eq_zero {ξ : Unit → K} {N : EtaleModel k ξ}
    {Z : N.Cover} {u v A B}
    (hu : N.IsPotential u A) (hv : N.IsPotential v B) (ne_bot : ∀ x, v x ≠ ⊥) {w}
    (hw : Z.p.Plurisubharmonic w) {C : ℝ} (bound : ∀ z, w z + v (Z z) ≤ u (Z z) + C)
    {s : N.ring} (mem : ↑s ∈ (B - A - poleDivisor k ξ).sections) {z : Z.Y}
    (finite : w z ≠ ⊥) : Z z (s * N.coord ()) = 0 := by
  have bounded (t : N.ring) (ht : ↑t ∈ (B - A).sections) :
      ∃ C' : ℝ, ∀ z, w z + ENNReal.log ‖Z z t‖ₑ ≤ C' := by
    obtain ⟨c, le⟩ := hu.exists_add_le_of_mem_sections hv ht
    refine ⟨c + C, fun z ↦ ?_⟩
    obtain ⟨b, hb⟩ := CanLift.prf (β := ℝ) (v (Z z)) ⟨by cases hv; simp, ne_bot _⟩
    rw [← (EReal.addLECancellable_coe b).add_le_add_iff_right, hb]
    calc w z + ENNReal.log ‖Z z t‖ₑ + v (Z z) ≤ ENNReal.log ‖Z z t‖ₑ + u (Z z) + C := by
          grw [add_right_comm, bound, add_comm, add_assoc]
      _ ≤ ↑(c + C) + v (Z z) := by grw [le, add_assoc, add_comm, EReal.coe_add]
  let W (z) := w z + ENNReal.log ‖Z z (s * N.coord ())‖ₑ
  obtain ⟨s_mem, mul_mem⟩ := mem_sections_sub_poleDivisor.1 mem
  obtain ⟨C₀, W_le : ∀ z, W z ≤ C₀⟩ := bounded (s * N.coord ()) (mul_mem ())
  obtain ⟨C₁, s_le⟩ := bounded s s_mem
  have decay (z) : W z ≤ ENNReal.log ‖Z.p z 0‖ₑ + C₁ := by
    simpa [W, ENNReal.log_mul_add, add_assoc, add_comm _ (C₁ : EReal), ← Z.branch.apply_eq] using! add_le_add_left (s_le z) (ENNReal.log ‖Z z (N.coord ())‖ₑ)
  have hW : Z.p.Plurisubharmonic W :=
    fun z ↦ (hw z).add_log_enorm ((Z.apply_mem_moderateGrowth _).1 z)
  have bot : W z = ⊥ := hW.eq_bot_of_le_log_add W_le decay z
  simpa [W, finite] using bot
theorem IsPotential.isNonnegOnMovableCurves {Y : M.Cover} {u v A B} (hu : M.IsPotential u A)
    (hv : M.IsPotential v B) {w} (hw : Y.p.Plurisubharmonic w) {C : ℝ}
    (bound : ∀ y, w y + v (Y y) ≤ u (Y y) + C) {φ y₀} (above : Y y₀ = M.genericPoint φ)
    (finite : w y₀ ≠ ⊥) : (A - B).IsNonnegOnMovableCurves := by
  refine .of_sections_eq_zero fun F _ _ _ _ _ _ ξ hξ r _ s mem ↦ ?_
  let := (φ.comp (IsScalarTower.toAlgHom k F K)).toAlgebra
  obtain ⟨a, -, nonneg⟩ := (hv.nsmul r).exists_nonneg_add F K
  obtain ⟨N, regular, ring_le⟩ := M.ring.exists_etaleModel hξ {s, a}
  lift s to N.ring using regular (by simp)
  let ρ := restrict ring_le
  have ne_bot (x) : r * v (ρ x) ≠ ⊥ := fun bot ↦ by
    simpa [ρ, bot] using nonneg ring_le (regular (by simp)) x
  obtain ⟨Z⟩ : Nonempty N.Cover := inferInstance
  obtain ⟨z₀, start⟩ := Z.surjective (N.genericPoint ⟨φ, fun _ ↦ rfl⟩)
  have below : Y y₀ = ρ (Z z₀) := start ▸ above
  obtain ⟨j, -, rfl, lifts, -, hj⟩ := Y.exists_map Z ring_le below
  replace lifts (z) : Y (j z) = ρ (Z z) := congrFun lifts z
  have subharmonic : Z.p.Plurisubharmonic fun z ↦ r * w (j z) :=
    (hw.comp j.continuous hj).const_mul r.cast_nonneg
  have multiple (z) :
      r * w (j z) + r * v (ρ (Z z)) ≤ r * u (ρ (Z z)) + (r * C : ℝ) := by
    simpa [nsmul_add, EReal.nsmul_eq_mul, lifts] using nsmul_le_nsmul_right (bound (j z)) r
  have zero : Z z₀ (s * N.coord ()) = 0 :=
    ((hu.nsmul r).comp_restrict ring_le).apply_mul_coord_eq_zero
      ((hv.nsmul r).comp_restrict ring_le) ne_bot subharmonic multiple
      (by simpa [smul_sub] using mem)
      (by simp [EReal.mul_eq_bot, finite, hw.ne_top])
  rw [start] at zero
  exact (mul_eq_zero.1 ((map_eq_zero φ).1 zero)).resolve_right (hξ.1.ne_zero ())
theorem IsWeightOn.isNonnegOnMovableCurves [IsIntegrallyClosedIn k K] {w D} (h : M.IsWeightOn w D)
    (hw : M.etale.domain.Plurisubharmonic w) {φ} (finite : w (M.genericPoint φ) ≠ ⊥) :
    D.IsNonnegOnMovableCurves := by
  obtain ⟨hu, hv, C, bound⟩ := h
  obtain ⟨Y⟩ : Nonempty M.Cover := inferInstance
  obtain ⟨y₀, above⟩ := Y.surjective (M.genericPoint φ)
  have pulled : Y.p.Plurisubharmonic (w ∘ Y) :=
    hw.comp Y.branch.1.continuous Y.branch.holomorphic
  exact hu.isNonnegOnMovableCurves hv pulled (fun _ ↦ bound _) above (by simpa [above])
end EtaleModel
end

-- Lib.Ramification.Unramified
section
open Set IntermediateField MvPolynomial
section
namespace Ramification
end Ramification
open Ramification
variable {L : Type} [Field L] {V : ValuationSubring L} {S A Φ : Set L} {a : L} {g : L ≃+* L}
theorem Ramification.integralOver_subset (hV : S ⊆ V) : (integralOver ℤ S : Set L) ⊆ V :=
  V.integralOver_subset (intCast_mem V) hV
theorem Ramification.map_mem_integralOver (hg : ∀ b ∈ S, g b = b) (ha : a ∈ integralOver ℤ S) :
    g a ∈ integralOver ℤ S :=
  IsIntegral.map_of_generators ha (g : L →+* L) (by simp [isIntegral_intCast])
    fun b hb ↦ by simpa [hg b hb] using! subset_integralOver hb
variable (A Φ) in
structure Ramification.IsUnramified : Prop where
  subset : Φ ⊆ integralOver ℤ A
  apply_eq : ∀ τ : L ≃+* L, (∀ a ∈ A, τ a = a) → ∀ U : ValuationSubring L, A ⊆ U →
    (∀ a ∈ Φ, U.valuation (τ a - a) < 1) → ∀ a ∈ Φ, τ a = a
theorem Ramification.IsUnramified.of_subset (subset : Φ ⊆ A) : IsUnramified A Φ :=
  ⟨subset.trans subset_integralOver, fun _ fixes _ _ _ a ha ↦ fixes a (subset ha)⟩
theorem Ramification.IsUnramified.apply_eq_of_isPrime (cover : IsUnramified A Φ) {R : Type} [CommRing R]
    (P : Ideal R) [P.IsPrime] {j : R →+* L} (injective : Function.Injective j) (hA : A ⊆ range j)
    (fixes : ∀ a ∈ A, g a = a) (close : ∀ a ∈ Φ, g a - a ∈ j '' P) :
    ∀ a ∈ Φ, g a = a := by
  obtain ⟨O, centre⟩ : ∃ O : ValuationSubring L, ∀ c, j c ∈ O ∧ (O.valuation (j c) < 1 ↔ c ∈ P) :=
    P.exists_valuationSubring_lt_one_iff j
      (((RingHom.injective_iff_ker_eq_bot j).1 injective).trans_le bot_le)
  refine cover.apply_eq g fixes O (hA.trans (range_subset_iff.2 fun c ↦ (centre c).1)) fun a ha ↦ ?_
  obtain ⟨c, mem, eq⟩ := close a ha
  exact eq ▸ (centre c).2.2 mem
section Coordinates
variable {ι : Type} {x : ι → L} {h : MvPolynomial ι ℤ}
theorem Ramification.generator_mem_intermediateField [CharZero L]
    (E : IntermediateField (adjoin ℚ (range x)) L) (i : ι) : x i ∈ E :=
  E.algebraMap_mem ⟨_, subset_adjoin ℚ _ (mem_range_self i)⟩
variable (x h) in
abbrev Ramification.coordinatesOff : Set L := insert (aeval x h)⁻¹ (range x)
theorem Ramification.coordinatesOff_subset {σ : Type} [SetLike σ L] [SubfieldClass σ L] {K : σ}
    (mem : range x ⊆ K) : coordinatesOff x h ⊆ K :=
  insert_subset (inv_mem (eval₂_mem (by simp) (range_subset_iff.1 mem))) mem
end Coordinates
open Pointwise in
theorem Ramification.IsUnramified.exists_isInvariantSubring [IsAlgClosed L] {K : Type} [Field K] [Algebra K L]
    {N : IntermediateField K L} [Algebra.IsAlgebraic K N] (cover : IsUnramified A Φ)
    (inside : Φ ⊆ N) {H : Subgroup Gal(N/K)} (subset : A ⊆ lift (fixedField H)) :
    ∃ H' ≤ H, Φ ⊆ lift (fixedField H') ∧
      ∃ (R : Subring N) (_ : IsInvariantSubring H R),
        (∀ c, c ∈ R ↔ c ∈ fixedField H' ∧ ↑c ∈ integralOver ℤ A) ∧
          ∀ (P : Ideal R) [P.IsPrime], ∀ g ∈ P.inertia H, ∀ c : R, g • c = c := by
  have extend (g : H) : ∃ θ : L ≃+* L, ∀ c : N, θ c = (g • c :) := by
    obtain ⟨θ, eq⟩ := exists_algEquiv_extend_of_isAlgebraic (N.val.comp g.1.toAlgHom)
    exact ⟨θ, eq⟩
  choose θ eq using extend
  have fixes (g a) (ha : a ∈ A) : θ g a = a := by
    obtain ⟨c, fixed, rfl⟩ := subset ha
    exact (eq g c).trans (have eqStep1 := show g • c = c from fixed g; congr(($eqStep1)))
  let F := fixingSubgroup H ((↑) ⁻¹' Φ : Set N)
  let H' := F.normalCore.map H.subtype
  let R := FixedPoints.subring N F.normalCore ⊓ (integralOver ℤ A).toSubring.comap (algebraMap N L)
  have mem_R {c : N} : c ∈ R ↔ (∀ g : F.normalCore, g • c = c) ∧ ↑c ∈ integralOver ℤ A := .rfl
  have mem_iff (c) : c ∈ R ↔ c ∈ fixedField H' ∧ ↑c ∈ integralOver ℤ A := by
    rw [mem_R, mem_fixedField_iff, Subtype.forall]
    exact and_congr_left' ⟨fun fixed _ ⟨g, hg, eq⟩ ↦ eq ▸ fixed g hg,
      fun fixed g hg ↦ fixed _ ⟨g, hg, rfl⟩⟩
  have invariant : IsInvariantSubring H R := by
    refine ⟨fun g c ⟨fixed, integral⟩ ↦ mem_R.2 ⟨smul_mem_fixedPoints_of_normal g fixed, ?_⟩⟩
    rw [← eq g c]
    exact map_mem_integralOver (fixes g) integral
  have mem {z} (hz : z ∈ Φ) : ⟨z, inside hz⟩ ∈ R :=
    mem_R.2 ⟨fun h ↦ F.normalCore_le h.2 ⟨_, hz⟩, cover.subset hz⟩
  let j := (algebraMap N L).comp R.subtype
  have A_subset : A ⊆ range j := fun a ha ↦ by
    obtain ⟨c, fixed, rfl⟩ := subset ha
    exact ⟨⟨c, (fixed ·), subset_integralOver ha⟩, rfl⟩
  have inertia_le (P : Ideal R) [P.IsPrime] : P.inertia H ≤ F := by
    intro g close
    have residues (z) (hz : z ∈ Φ) : θ g z - z ∈ j '' P := by
      rw [eq g ⟨z, inside hz⟩]
      exact ⟨_, close ⟨_, mem hz⟩, rfl⟩
    have fixed : ∀ z ∈ Φ, θ g z = z := cover.apply_eq_of_isPrime P
      (Subtype.val_injective.comp Subtype.val_injective) A_subset (fixes g) residues
    exact fun a ↦ Subtype.ext ((eq g a).symm.trans (fixed a a.2))
  have le_core (P : Ideal R) [P.IsPrime] : P.inertia H ≤ F.normalCore := fun g close b ↦
    have conjugate : b * g * b⁻¹ ∈ (b • P).inertia H := (P.inertia_smul b).ge ⟨g, close, rfl⟩
    inertia_le (b • P) conjugate
  have fixed : Φ ⊆ lift (fixedField H') := fun z hz ↦ ⟨_, ((mem_iff _).1 (mem hz)).1, rfl⟩
  refine ⟨H', Subgroup.map_subtype_le _, fixed, R, invariant, mem_iff, fun P _ g close c ↦ ?_⟩
  exact Subtype.ext ((mem_R.1 c.2).1 ⟨g, le_core P close⟩)
def Subring.unitsOrZero (C : Subring L) : Submonoid L where
  carrier := {c ∈ C | c⁻¹ ∈ C}
  one_mem' := by simp
  mul_mem' := by simp +contextual [mul_mem]
theorem Ramification.exists_subring_mem_unitsOrZero {E : Subfield L} {D : Subring L} (subset : A ⊆ E)
    (le : ∀ a ∈ E, a ∈ integralOver ℤ A → a ∈ D) : ∃ C ≤ D ⊓ E.toSubring, A ⊆ C ∧
      (∀ c ∈ C, c⁻¹ ∈ D → c ∈ C.unitsOrZero) ∧ ∀ a ∈ E, a ∈ integralOver ℤ C → a ∈ C := by
  let B := integralOver ℤ A
  let N : Submonoid L :=
    { carrier := {u | IsUnitIn (D ⊓ E.toSubring) u}
      mul_mem' := .mul
      one_mem' := .one }
  let T := B.saturation (B.toSubmonoid ⊓ N) inf_le_left
  have base : B ≤ T := B.le_saturation
  have : IsIntegrallyClosedIn T L :=
    FunctionField.isIntegrallyClosedIn_of_eq_saturation rfl (·.ne_zero rfl)
  let C := E.toSubring ⊓ T.toSubring
  have inside : C ≤ D ⊓ E.toSubring := by
    rintro c ⟨mem : c ∈ E, u, ⟨-, unit⟩, numerator⟩
    have product : u * c ∈ E := mul_mem unit.mem.2 mem
    exact unit.mem_of_mul_mem ⟨le _ product numerator, product⟩
  have units (c) (mem : c ∈ C) (inv_mem : c⁻¹ ∈ D) : c⁻¹ ∈ T := by
    obtain rfl | ne := eq_or_ne c 0
    · simp
    have ⟨u, ⟨u_mem, unit⟩, (numerator : u * c ∈ B)⟩ := mem.2
    exact ⟨u * c, ⟨numerator, unit.mul ⟨ne, inside mem, inv_mem, E.inv_mem mem.1⟩⟩, by simpa [ne]⟩
  exact ⟨C, inside, fun a ha ↦ ⟨subset ha, base (subset_integralOver ha)⟩,
    fun c mem inv_mem ↦ ⟨mem, E.inv_mem mem.1, units c mem inv_mem⟩,
    fun a mem integral ↦ ⟨mem, integralOver_le (B := T) inter_subset_right integral⟩⟩
variable (V) in
structure Ramification.IsRingOfGerms [CharZero L] (φ : L → L) (Θ : Set L) (C : Subring L) : Prop where
  mem_of_mem_integralOver {c} : c ∈ adjoin ℚ (C : Set L) → c ∈ integralOver ℤ C → c ∈ C
  subset_of_isUnramified {Φ : Set L} : IsUnramified C Φ → Φ ⊆ Θ → Φ ⊆ C
  /-- Addition with the indicated valuation bound preserves membership. -/ add_mem {c c'} : c ∈ C.unitsOrZero → c' ∈ C.unitsOrZero →
    V.valuation (φ c') ≤ V.valuation (φ (c + c')) → c + c' ∈ C.unitsOrZero
  natCast_mem {n : ℕ} : V.valuation n = 1 → ↑n ∈ C.unitsOrZero
end
end

-- Lib.Elimination.Integral.Dominates
section
section
namespace Size
end Size
open Size
variable {κ ι R : Type} [CommRing R] {e e' k l : ℕ} {b : κ → R}
theorem Size.IntegrallyDominates.det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R} {k : ι → ℕ}
    (h : ∀ i j, IntegrallyDominates e (k j) b (M i j)) (card_le : Fintype.card ι ≤ 2 ^ e') :
    IntegrallyDominates (Fintype.card ι * (e + e')) (∑ j, k j) b M.det := by
  rw [Matrix.det_apply', mul_add]
  refine .sum ?_ fun σ _ => ?_
  · grw [Finset.card_univ, Fintype.card_perm, Nat.factorial_le_pow, pow_mul', ← card_le]
  · have sign : IntegrallyDominates 0 0 b (Equiv.Perm.sign σ : ℤ) := .intCast (by simp)
    simpa using sign.mul (.prod (I := .univ) fun i _ => h (σ i) i)
open Pointwise in
theorem Size.IntegrallyDominates.of_mem_pow {x : R} (mem : x ∈ Set.range b ^ k) :
    IntegrallyDominates 0 k b x := by
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.1 mem
  simpa using prod (I := .univ) fun j _ => Set.forall_mem_range.2 (self b) _ (hf j)
section Points
open Set Polynomial
variable [Fintype κ] {a : R} {C : ℝ}
theorem Size.norm_monomial_le (bound : ∀ ψ : R →+* ℂ, ‖ψ a‖ ≤ C * ‖ψ ∘ b‖ ^ k) (ψ : R[X] →+* ℂ) :
    ‖ψ (monomial k a)‖ ≤ C * ‖ψ ∘ monomial 1 ∘ b‖ ^ k := by
  have value (n u) : ψ (monomial n u) = ψ X ^ n * ψ.comp Polynomial.C u := by
    rw [← C_mul_X_pow_eq_monomial, mul_comm, map_mul, map_pow, ψ.comp_apply]
  have scaled : ψ ∘ monomial 1 ∘ b = ψ X • (ψ.comp Polynomial.C ∘ b) :=
    funext fun i ↦ by simpa using! value 1 (b i)
  grw [value, norm_mul, norm_pow, bound, scaled, norm_smul, mul_pow, mul_left_comm]
variable [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
open Cardinal in
theorem SpecializesOver.norm_le {x : Option κ → R} {v : Option κ → ℂ}
    (specialises : SpecializesOver ℤ x v)
    (bound : ∀ ψ : R →+* ℂ, ‖ψ (x none)‖ ≤ C * ‖ψ ∘ x ∘ some‖ ^ k) :
    ‖v none‖ ≤ C * ‖v ∘ some‖ ^ k := by
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  have card_le : #R ≤ 𝔠 := by
    obtain ⟨n, π, onto⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℂ)).1 ‹_›
    grw [mk_le_of_surjective onto, MvPolynomial.cardinalMk_le_max]
    simp [aleph0_le_continuum, (nat_lt_continuum n).le]
  obtain ⟨j, injective⟩ : ∃ j : R →+* ℂ, Function.Injective j :=
    Complex.exists_ringHom_injective_of_mk_le_continuum card_le
  let Z := {v : Option κ → ℂ | ‖v none‖ ≤ C * ‖v ∘ some‖ ^ k}
  have generic : SpecializesOver ℤ (j ∘ x) v :=
    .trans (.of_injective x j.toIntAlgHom injective) specialises
  have conjugate_mem (σ : Gal(ℂ/ℚ)) : σ ∘ j ∘ x ∈ Z := bound (σ.toRingHom.comp j)
  have isClosed : IsClosed Z := isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal (range_subset_iff.2 conjugate_mem) isClosed
    generic.of_int.mem_closure_conjugates
theorem Size.IntegrallyDominates.of_forall_norm_le (mem : monomial k a ∈ reesClosure b)
    (bound : ∀ ψ : R →+* ℂ, ‖ψ a‖ ≤ 2 ^ e * ‖ψ ∘ b‖ ^ k) : IntegrallyDominates e k b a := by
  refine ⟨⟨_, mem⟩, rfl, fun χ small ↦ ?_⟩
  let p (o : Option κ) : reesClosure b := o.elim ⟨_, mem⟩ (reesClosure.gen b)
  have specialises : SpecializesOver ℤ ((reesClosure b).val ∘ p) (χ ∘ p) :=
    .comp_of_injective p _ Subtype.val_injective χ.toIntAlgHom
  have le_one : ‖(χ ∘ p) ∘ some‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 small
  calc ‖χ (p none)‖ ≤ 2 ^ e * ‖(χ ∘ p) ∘ some‖ ^ k := specialises.norm_le (norm_monomial_le bound :)
    _ ≤ 2 ^ e := by grw [le_one, one_pow, mul_one]
theorem Size.isIntegral_of_forall_norm_le [Nonempty κ]
    (bound : ∀ ψ : R →+* ℂ, ‖ψ a‖ ≤ C * ‖ψ ∘ b‖ ^ k) :
    IsIntegral (Algebra.adjoin ℂ (range b)) a := by
  let v : Option κ → ℂ := (·.elim 1 0)
  let y : Option κ → R := (·.elim a (b · ^ k))
  obtain ⟨n, Q, form, root, ne⟩ : ∃ n, ∃ Q : MvPolynomial (Option κ) ℤ,
      Q.IsHomogeneous n ∧ Q.aeval y = 0 ∧ Q.aeval v ≠ 0 := by
    by_contra! vanish
    have on_cone : SpecializesOver ℤ (monomial 1 <| y ·) v := fun P root ↦ by
      have part (n) : (P.homogeneousComponent n).aeval y = 0 := by
        simpa [root] using! (P.coeff_aeval_monomial 1 y n).symm
      rw [← P.sum_homogeneousComponent, map_sum]
      exact Finset.sum_eq_zero fun n _ ↦
        vanish n _ (P.homogeneousComponent_isHomogeneous n) (part n)
    have linear (ψ : R →+* ℂ) : ‖ψ a‖ ≤ C * ‖ψ ∘ (b · ^ k)‖ ^ 1 := by
      simpa [Function.comp_def, pi_norm_pow] using bound ψ
    have le : ‖v none‖ ≤ C * ‖v ∘ some‖ ^ 1 := on_cone.norm_le (norm_monomial_le linear :)
    norm_num [v, Function.comp_def] at le
  have complex : (Q.map (algebraMap ℤ ℂ)).aeval y = 0 := by rwa [MvPolynomial.aeval_map_algebraMap]
  exact (form.map _).isIntegral_of_eval_ne_zero (by rwa [MvPolynomial.eval_map]) complex
    fun i ↦ pow_mem (Algebra.subset_adjoin (mem_range_self i)) k
end Points
theorem Size.IsSmallInteger.exists_pow_eq {d : ℂ} {m : ℕ} (pos : 0 < m)
    (small : IsSmallInteger (m * e) d) : ∃ δ : ℂ, δ ^ m = d ∧ IsSmallInteger e δ := by
  obtain ⟨δ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq d pos
  exact ⟨δ, rfl, .of_pow pos small⟩
def Size.IntegrallyDominatesUpToDenominator [Algebra ℂ R] (e k : ℕ) (b : κ → R) (a : ι → R) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ IsSmallInteger e d ∧ ∀ i, IntegrallyDominates e k b (d • a i)
namespace Size.IntegrallyDominatesUpToDenominator
variable [Algebra ℂ R] {a a' : ι → R}
theorem of_integrallyDominates (h : ∀ i, IntegrallyDominates e k b (a i)) :
    IntegrallyDominatesUpToDenominator e k b a :=
  ⟨1, one_ne_zero, .one, by simpa using h⟩
variable (h : IntegrallyDominatesUpToDenominator e k b a)
include h
theorem mono (le : e ≤ e') : IntegrallyDominatesUpToDenominator e' k b a :=
  h.imp fun _ ⟨ne, small, dominates⟩ => ⟨ne, small.mono le, fun i => (dominates i).mono le⟩
theorem mono_degree (one_mem : 1 ∈ Set.range b) (le : k ≤ l) :
    IntegrallyDominatesUpToDenominator e l b a :=
  h.imp fun _ ⟨ne, small, dominates⟩ => ⟨ne, small, (dominates · |>.mono_degree one_mem le)⟩
theorem mul (h' : IntegrallyDominatesUpToDenominator e' l b a') :
    IntegrallyDominatesUpToDenominator (e + e') (k + l) b (a * a') :=
  have ⟨d, ne, small, dominates⟩ := h
  have ⟨d', ne', small', dominates'⟩ := h'
  ⟨d * d', mul_ne_zero ne ne', small.mul small',
    fun i => smul_mul_smul_comm d (a i) d' (a' i) ▸ (dominates i).mul (dominates' i)⟩
theorem comp {ι' : Type} (f : ι' → ι) : IntegrallyDominatesUpToDenominator e k b fun i => a (f i) :=
  h.imp fun _ ⟨ne, small, dominates⟩ => ⟨ne, small, fun i => dominates (f i)⟩
theorem pow (j : ℕ) : IntegrallyDominatesUpToDenominator (j * e) (j * k) b fun i => a i ^ j :=
  have ⟨d, ne, small, dominates⟩ := h
  ⟨d ^ j, pow_ne_zero j ne, by simpa using small.pow j,
    fun i => smul_pow d (a i) j ▸ (dominates i).pow j⟩
omit h in
theorem of_pow {m : ℕ} (pos : 0 < m)
    (h : IntegrallyDominatesUpToDenominator (m * e) (m * k) b fun i => a i ^ m) :
    IntegrallyDominatesUpToDenominator e k b a := by
  obtain ⟨_, ne, power, dominates⟩ := h
  obtain ⟨δ, rfl, small⟩ := power.exists_pow_eq pos
  exact ⟨δ, ne_zero_pow pos.ne' ne, small,
    fun i => .of_pow pos (by simpa only [smul_pow] using dominates i)⟩
omit h in
theorem of_esymm_pow {n : ℕ} {u : ι → Multiset R} {φ : ι → R} (one_mem : 1 ∈ Set.range b)
    (pos : 0 < n) (card : ∀ x, (u x).card = n) (mem : ∀ x, φ x ∈ u x)
    (h : IntegrallyDominatesUpToDenominator (n * e) (n * k) b fun (x, j) =>
      (u x).esymm j ^ (n / j)) :
    IntegrallyDominatesUpToDenominator (2 * e + 1) (2 * k) b φ := by
  obtain ⟨_, ne, power, dominates⟩ := h
  obtain ⟨δ, rfl, small⟩ := power.exists_pow_eq pos
  have raised (x j) {N} (le : n ≤ N) :
      IntegrallyDominates (N * e) (N * k) b (δ ^ N • (u x).esymm j ^ (n / j)) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' le
    rw [pow_add, mul_smul, Algebra.smul_def, add_mul]
    exact (((small.pow l).map_of_empty _).mul (dominates (x, j))).mono_degree one_mem (by lia)
  refine ⟨δ ^ 2, by simp_all [pos.ne'], .mono (small.pow 2) (by omega), fun x => ?_⟩
  refine .of_esymm (fun j ⟨j_pos, le⟩ => ?_) (Multiset.mem_map_of_mem (δ ^ 2 • ·) (mem x))
  have q_pos : 0 < n / j := Nat.div_pos (by simpa [card] using le) j_pos
  have large : n ≤ n / j * (j * 2) := by nlinarith [n.div_add_mod j, n.mod_lt j_pos]
  have power_eq : ((u x).map (δ ^ 2 • ·)).esymm j ^ (n / j) =
      δ ^ (n / j * (j * 2)) • (u x).esymm j ^ (n / j) := by
    simp only [← Multiset.pow_smul_esymm, smul_pow, pow_mul']
  exact .of_pow q_pos (by simpa only [power_eq, mul_assoc] using raised x j large)
end Size.IntegrallyDominatesUpToDenominator
end
end
