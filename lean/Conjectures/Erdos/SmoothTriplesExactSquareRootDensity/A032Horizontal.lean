import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A005PrimeTwist
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A012StepDrop
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A013Vertical
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A016Subdirect

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Horizontal.Kernel
/-! # One common bounded rational kernel for horizontal elimination -/

noncomputable section

open OAI.Erdos3 Module
open scoped TensorProduct
namespace ArrayChowla.Horizontal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {χ : L →ₗ[ℚ] ℚ} {p : ℝ}

def kernel (h : Subdirect.Horizontal χ) : LieSubalgebra ℚ L :=
  { (LinearMap.ker χ) with
    lie_mem' := fun {x y} _ _ => h x y }

theorem kernel_lt (D : RationalFilteredNilmanifold L s d)
    (h : Subdirect.Horizontal χ) (hn : χ ≠ 0) :
    finrank ℚ (kernel h) < d := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  have hv : (LinearMap.ker χ) < ⊤ := lt_top_iff_ne_top.mpr
    (mt LinearMap.ker_eq_top.mp hn)
  have ht := Submodule.finrank_lt_finrank_of_lt hv
  rw [finrank_top,finrank_eq_card_basis D.basis,Fintype.card_fin] at ht
  exact ht

def project (h : Subdirect.Horizontal χ) (U : L) (hU : χ U = 1) :
    L →ₗ[ℚ] kernel h :=
  (LinearMap.id - χ.smulRight U : L →ₗ[ℚ] L).codRestrict (LinearMap.ker χ) (by
    intro x
    rw [LinearMap.mem_ker]
    simp [hU])

@[simp] theorem project_apply (h : Subdirect.Horizontal χ) (U : L) (hU : χ U = 1)
    (x : L) : ((project h U hU x : kernel h) : L) = x - χ x • U := rfl

theorem project_real (h : Subdirect.Horizontal χ) (U : L) (hU : χ U = 1)
    (x : ℝ ⊗[ℚ] L) :
    realificationLieHom (kernel h).incl ((project h U hU).baseChange ℝ x) =
      x - Subdirect.realForm χ x • (1 ⊗ₜ[ℚ] U) := by
  induction x using TensorProduct.inductionOn with
  | tmul r v =>
    rw [LinearMap.baseChange_tmul,realificationLieHom_tmul,Subdirect.realForm_tmul]
    change r ⊗ₜ[ℚ] (v - χ v • U) = _
    rw [TensorProduct.tmul_sub,TensorProduct.tmul_smul,TensorProduct.smul_tmul',
      Rat.smul_def,mul_comm,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb,map_add,add_smul]
    abel

theorem project_span (b : Basis (Fin d) ℚ L) (h : Subdirect.Horizontal χ)
    (U : L) (hU : χ U = 1) :
    Submodule.span ℚ (Set.range (fun i => b i - χ (b i) • U)) = (kernel h).toSubmodule := by
  let P := (kernel h).incl.toLinearMap.comp (project h U hU)
  change Submodule.span ℚ (Set.range (P ∘ b)) = _
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact (project h U hU x).property
  · intro x hx
    refine ⟨x,?_⟩
    change x - χ x • U = x
    rw [show χ x = 0 from hx,zero_smul,sub_zero]

theorem pivot (b : Basis (Fin d) ℚ L) (hn : χ ≠ 0)
    (hp : 0 ≤ p) (hc : ∀ i, rationalLogHeight (χ (b i)) ≤ p) :
    ∃ (U : L) (m : ℕ), χ U = 1 ∧ 0 < m ∧ (m : ℝ) ≤ Real.exp (p+1) ∧
      (∀ i, RationalHeightLE (b.repr U i) ⌈Real.exp p⌉₊) ∧
      (fun i => b.repr U i) ∈ denominatorGrid m := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, χ (b i) ≠ 0 := by
    by_contra! he
    exact hn (b.ext (fun i => he i))
  let q := (χ (b i))⁻¹
  have hq : RationalHeightLE q ⌈Real.exp p⌉₊ := by
    have h := rationalHeightLE_ceil_exp (hc i)
    have he := Rat.den_inv_of_ne_zero (inv_ne_zero hi)
    rw [inv_inv] at he
    exact ⟨he ▸ h.2,(Rat.den_inv_of_ne_zero hi).trans_le h.1⟩
  refine ⟨q • b i,q.den,?_,q.den_pos,
    (Nat.cast_le.mpr hq.2).trans (ceil_exp_le_exp_add_one hp),?_,?_⟩
  · simp [q,hi]
  · intro k
    by_cases h : i = k
    · simpa [h] using hq
    · simpa [Finsupp.single_apply,h] using rationalHeightLE_zero (one_le_ceil_exp p)
  · apply (mem_denominatorGrid_iff _ q.den_pos _).mpr
    exact ⟨fun k => if i = k then q.num else 0,fun k => by
      by_cases h : i = k <;> simp [h,Rat.num_div_den]⟩

theorem project_height (b : Basis (Fin d) ℚ L) (hp : 0 ≤ p)
    (hc : ∀ i, rationalLogHeight (χ (b i)) ≤ p)
    {U : L} (hu : ∀ i, RationalHeightLE (b.repr U i) ⌈Real.exp p⌉₊) (i k : Fin d) :
    rationalLogHeight (b.repr (b i - χ (b i) • U) k) ≤ 4*(p+1) := by
  have h : RationalHeightLE (b.repr (b i) k) ⌈Real.exp p⌉₊ := by
    by_cases he : i = k
    · simpa [he] using rationalHeightLE_one (one_le_ceil_exp p)
    · simpa [Finsupp.single_apply,he] using rationalHeightLE_zero (one_le_ceil_exp p)
  rw [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
  apply rationalLogHeight_le_of_height (h.sub ((rationalHeightLE_ceil_exp (hc i)).mul (hu k)))
  have ht := ceil_exp_le_exp_add_one hp
  have h2 : 2 ≤ Real.exp (p+1) := by linarith [Real.add_one_le_exp (p+1)]
  push_cast
  rw [show 4*(p+1)=(p+1+(p+1))+(p+1+(p+1)) by ring,Real.exp_add,Real.exp_add]
  gcongr

def kernelCost (p : ℝ) := (4*(p+1)+3)^11

theorem model (D : RationalFilteredNilmanifold L s d)
    (h : Subdirect.Horizontal χ) (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hc : ∀ i, rationalLogHeight (χ (D.basis i)) ≤ p)
    {U : L} (hU : χ U = 1)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈Real.exp p⌉₊) :
    ∃ E : RationalFilteredNilmanifold (kernel h) s (finrank ℚ (kernel h)),
      E.lattice ≤ D.lattice.comap (NilpotentLieBCHGroup.map
        (hnil := E.filtration.lowerCentralSeries_eq_bot) (kernel h).incl) ∧
      E.GeometryComplexityLE (kernelCost p) ∧
      ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ 4*(p+1)+1 := by
  obtain ⟨E,_,hl,hg,hb⟩ := Freeze.restricted_model D (kernel h) _
    (project_span D.basis h U hU) (p := 4*(p+1)) (by positivity)
    (hD.mono D (by linarith)) (project_height D.basis hp hc hu)
  exact ⟨E,hl.le,hg,hb⟩

end ArrayChowla.Horizontal
end

-- Chowla.Horizontal.Factor
/-! # Polynomial factorization into one common horizontal kernel

The period representative is already conjugated into the kernel orbit.
No change of lattice is made when passing between residue classes.
-/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct
namespace ArrayChowla.Horizontal
open Subdirect (realForm realForm_tmul)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t : ℕ}
  {χ : L →ₗ[ℚ] ℚ}

/-- The two outer logarithms need no adaptation hypotheses. -/
theorem sandwich (F : NilpotentLieFiltration L s) {f g r : Log L}
    (hf : Degree t f) (hg : Degree t g) (hr : Degree t r) :
    ∃ z : Log L, Degree (s*(t+1)) z ∧ ∀ n,
      valAt z n = ((⟨valAt f n⟩ : F.Group)⁻¹ * ⟨valAt g n⟩ * ⟨valAt r n⟩).coord := by
  let φ := changeStep (slow F t).lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot
  let a := NilpotentLieFiltration.polynomialOrbitOfLog f (adapted_slow F hf)
  let b := NilpotentLieFiltration.polynomialOrbitOfLog g (adapted_slow F hg)
  let c := NilpotentLieFiltration.polynomialOrbitOfLog r (adapted_slow F hr)
  let v := a⁻¹ * b * c
  refine ⟨v.log, v.degreeLE, fun n => ?_⟩
  rw [← atN_coord]
  change (φ (atN v n)).coord = _
  dsimp only [v,atN]
  simp only [map_mul,map_inv]
  simp only [φ,coord_mul,coord_inv,changeStep_coord,
    NilpotentLieFiltration.polynomialOrbitEval_coord,
    a,b,c,NilpotentLieFiltration.polynomialOrbitOfLog_log,Int.cast_natCast,valAt]

def line (F : NilpotentLieFiltration L s) (U : L) (r : ℝ) :
    F.realification.Group := ⟨r • (1 ⊗ₜ[ℚ] U)⟩

@[simp] theorem line_coord (F : NilpotentLieFiltration L s) (U : L) (r : ℝ) :
    (line F U r).coord = r • (1 ⊗ₜ[ℚ] U) := rfl

theorem form_line (F : NilpotentLieFiltration L s) {U : L} (hU : χ U = 1)
    (r : ℝ) : realForm χ (line F U r).coord = r := by
  simp [hU]

theorem form_mul (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (a b : F.realification.Group) :
    realForm χ (a*b).coord = realForm χ a.coord + realForm χ b.coord := by
  by_cases hs : 1 ≤ s
  · exact linearMap_lieBCH_eq_add ((realForm χ).restrictScalars ℚ)
      (Subdirect.realForm_lie h) hs a.coord b.coord
  · obtain rfl : s = 0 := by omega
    have hz (x : ℝ ⊗[ℚ] L) : x = 0 := by
      have he : x ∈ F.realification.layer 1 := by rw [F.realification.one_eq_top]; trivial
      rwa [F.realification.terminal,Submodule.mem_bot] at he
    rw [hz (a*b).coord,hz a.coord,hz b.coord,map_zero,zero_add]

abbrev inclusion (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (E : NilpotentLieFiltration (kernel h) t) :
    E.realification.Group →* F.realification.Group :=
  realificationMap (hnil := E.lowerCentralSeries_eq_bot) (hM := F.lowerCentralSeries_eq_bot)
    (kernel h).incl

theorem restrict_log (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (E : NilpotentLieFiltration (kernel h) s) {U : L} (hU : χ U = 1)
    {z : Log (ℝ ⊗[ℚ] L)} (hz : Degree t z)
    (he : ∀ n, realForm χ (valAt z n) = 0) :
    ∃ v : (slow E t).realification.PolynomialOrbit wt, ∀ n,
      (inclusion F h (slow E t) (atN v n)).coord = valAt z n := by
  let P := ((project h U hU).baseChange ℝ).restrictScalars ℚ
  let v := NilpotentLieFiltration.polynomialOrbitOfLog _ (adapted_real_slow E (hz.map P))
  refine ⟨v,fun n => ?_⟩
  rw [inclusion,realificationMap_coord,atN_coord]
  change realificationLieHom (kernel h).incl (valAt (VectorPolynomial.map P z) n) = _
  rw [valAt,VectorPolynomial.eval_map]
  change realificationLieHom (kernel h).incl
    ((project h U hU).baseChange ℝ (valAt z n)) = _
  rw [project_real,he,zero_smul,sub_zero]

theorem factor (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (E : NilpotentLieFiltration (kernel h) s) {U : L} (hU : χ U = 1)
    (g : F.realification.PolynomialOrbit wt) (ht : s ≤ t)
    {r : Log (ℝ ⊗[ℚ] L)} (hr : Degree t r)
    {B : ℕ → ℝ} (hB : ∀ n, valAt r n = B n • (1 ⊗ₜ[ℚ] U)) :
    ∃ v : (slow E (s*(t+1))).realification.PolynomialOrbit wt, ∀ n,
      line F U (realForm χ (atN g n).coord + B n) *
        inclusion F h (slow E (s*(t+1))) (atN v n) = atN g n * line F U (B n) := by
  let Q := ((realForm χ).smulRight ((1:ℝ) ⊗ₜ[ℚ] U)).restrictScalars ℚ
  have hg : Degree t g.log := degree_mono g.degreeLE ht
  have hf := degree_add (hg.map Q) hr
  obtain ⟨z,hz,he⟩ := sandwich F.realification hf hg hr
  have he' (n : ℕ) :
      valAt z n = ((line F U (realForm χ (atN g n).coord + B n))⁻¹ *
        atN g n * line F U (B n)).coord := by
    have hf' : valAt (VectorPolynomial.map Q g.log + r) n =
        (realForm χ (atN g n).coord + B n) • (1 ⊗ₜ[ℚ] U) := by
      rw [valAt,map_add,VectorPolynomial.eval_map,atN_coord,add_smul,← hB]
      rfl
    rw [he,hf',hB]
    simp only [coord_mul,coord_inv,line_coord,atN_coord]
  have hzero (n : ℕ) : realForm χ (valAt z n) = 0 := by
    rw [he',form_mul F h,form_mul F h,coord_inv,map_neg,form_line F hU,form_line F hU]
    ring
  obtain ⟨v,hv⟩ := restrict_log F h E hU hz hzero
  refine ⟨v,fun n => ?_⟩
  rw [NilpotentLieBCHGroup.ext ((hv n).trans (he' n)),mul_assoc,← mul_assoc,
    mul_inv_cancel,one_mul]

end ArrayChowla.Horizontal
end

-- Chowla.Horizontal.Metric
/-! # Metric control on the horizontal line and the kernel quotient -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open OAI.Erdos3.RationalFilteredNilmanifold Module Real
open scoped TensorProduct NNReal
namespace ArrayChowla.Horizontal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {U : L} {p : ℝ}

theorem line_sub (F : NilpotentLieFiltration L s) (U : L) (x y : ℝ) :
    line F U x * (line F U y)⁻¹ = line F U (x-y) := by
  apply NilpotentLieBCHGroup.ext
  rw [coord_mul,coord_inv,line_coord,line_coord,line_coord,
    lieBCH_eq_add_of_lie_eq_zero F.realification.lowerCentralSeries_eq_bot]
  · rw [sub_smul,sub_eq_add_neg]
  · rw [lie_neg,smul_lie,lie_smul,lie_self,smul_zero,smul_zero,neg_zero]

theorem line_bound (hp : 0 ≤ p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (x : ℝ) (i : Fin d) :
    |(D.basis.baseChange ℝ).repr (line D.filtration U x).coord i| ≤ |x| * exp (p+1) := by
  have h := (hu i).abs_real_le.trans (ceil_exp_le_exp_add_one hp)
  rw [line_coord,map_smul,Finsupp.smul_apply,smul_eq_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa [Basis.baseChange_repr_tmul,Rat.smul_def] using h

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem line_dist (hp : 0 ≤ p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (x y : ℝ) :
    let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    dist (line D.filtration U x) (line D.filtration U y) ≤
      (d+1)* (|x-y| * exp (p+1)) := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  apply (dist_le_coordinateL2Norm_mul_inv (D.basis.baseChange ℝ) _ _).trans
  rw [line_sub]
  simpa only [Fintype.card_fin] using
    (coordinateL2Norm_le_card_bound
      (basisHomeomorph (D.basis.baseChange ℝ) (line D.filtration U (x-y)))
      (by positivity : 0 ≤ |x-y| * exp (p+1)) (line_bound hp hu (x-y)))

theorem line_observable {T : D.Niltest wt} (hp : 0 ≤ p) (hT : T.ComplexityLE p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (x y : ℝ) (g : D.RealGroup) :
    ‖T.observable (QuotientGroup.mk (line D.filtration U x * g)) -
      T.observable (QuotientGroup.mk (line D.filtration U y * g))‖ ≤
      exp (3*(p+1)) * |x-y| := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  let := D.metricSpace
  let z : D.Space := QuotientGroup.mk g
  have h₁ := (quotientMetricSpace_lipschitz_orbit (D.basis.baseChange ℝ)
    D.realLattice D.realLattice_closed_discrete.1 z).dist_le_mul
      (line D.filtration U x) (line D.filtration U y)
  rw [NNReal.coe_one,one_mul] at h₁
  have h₂ := T.lipschitz.dist_le_mul (line D.filtration U x • z) (line D.filtration U y • z)
  rw [dist_eq_norm] at h₂
  have hl : (T.lipBound:ℝ) ≤ exp (p+1) := by
    have ht := Niltest.observable_budget hT
    exact (by linarith [T.normBound.coe_nonneg] : (T.lipBound:ℝ) ≤ exp p).trans
      (exp_le_exp.mpr (by linarith))
  have hd : (d:ℝ)+1 ≤ exp (p+1) := by linarith [hT.1.1,Real.add_one_le_exp (p+1)]
  refine h₂.trans ((mul_le_mul hl (h₁.trans (line_dist hp hu x y)) dist_nonneg
    (exp_pos _).le).trans ?_)
  calc
    _ ≤ exp (p+1) * (exp (p+1) * (|x-y| * exp (p+1))) := by gcongr
    _ = _ := by rw [show 3*(p+1) = (p+1)+(p+1)+(p+1) by ring]; simp only [exp_add]; ring

def PullBound (D : RationalFilteredNilmanifold L s d) (p : ℝ) (a : ℕ) : Prop :=
  ∀ g : D.RealGroup,
    (∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ exp (6*(p+1))) →
    let := D.metricSpace
    ∃ C : ℝ≥0, (C:ℝ) ≤ exp ((8*(p+1)+a)^a) ∧
      LipschitzWith C (fun x : D.Space => g • x)

theorem pull_bound (s : ℕ) :
    ∃ a : ℕ, ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p : ℝ), 0 ≤ p →
      D.GeometryComplexityLE p → PullBound D p a := by
  obtain ⟨a,_,hleft⟩ := exists_uniform_quotient_left_lipschitz_exp_bound s 1
  refine ⟨a,?_⟩
  intro L _ _ _ _ _ _ d D p hp hD
  have he : (Fintype.card (Fin d):ℝ) ≤ 8*(p+1) := by
    rw [Fintype.card_fin]
    linarith [hD.1]
  have hH := (ceil_exp_le_exp_add_one hp).trans (exp_le_exp.mpr
    (show p+1 ≤ 8*(p+1) by linarith))
  obtain ⟨C,_,hC,hg⟩ := hleft (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    ⌈exp p⌉₊ (8*(p+1)) D.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    (by positivity) he hH (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  intro g hb
  exact ⟨C,hC,hg D.realLattice D.realLattice_closed_discrete.1 g
    (fun i => (hb i).trans (exp_le_exp.mpr (by rw [pow_one]; linarith)))⟩

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem shift_bound (hp : 0 ≤ p)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    {c b : ℝ} (hc : |c| ≤ exp p) (hb : |b| ≤ exp (3*(p+1))) (i : Fin d) :
    |(D.basis.baseChange ℝ).repr (line D.filtration U (c+b)).coord i| ≤ exp (6*(p+1)) := by
  have he : exp p ≤ exp (3*(p+1)) := exp_le_exp.mpr (by linarith)
  have ha : |c+b| ≤ 2*exp (3*(p+1)) := by linarith [abs_add_le c b]
  have h2 : 2 ≤ exp (p+1) := by linarith [Real.add_one_le_exp (p+1)]
  calc
    _ ≤ |c+b| * exp (p+1) := line_bound hp hu _ _
    _ ≤ (exp (p+1) * exp (3*(p+1))) * exp (p+1) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact ha.trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
    _ ≤ _ := by rw [← exp_add,← exp_add,exp_le_exp]; linarith

end ArrayChowla.Horizontal
end

-- Chowla.Horizontal.Pull
/-! # Testing an orbit on the fixed kernel quotient -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open OAI.Erdos3.RationalFilteredNilmanifold Module Real
open scoped TensorProduct NNReal
namespace ArrayChowla.Horizontal

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s t d e a : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold K t e}

def obsCost (a : ℕ) (p : ℝ) :=
  p + (8*(p+1)+a)^a + (8*(p+1)+2)^2 + kernelCost p

theorem obs_bounds {x y A B : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y)
    (hb : 0 ≤ B) (hx : 2+x+y ≤ exp p)
    (hx' : 0 ≤ 2+x) (hA : A ≤ exp ((8*(p+1)+a)^a))
    (hB : B ≤ exp ((8*(p+1)+2)^2)) :
    2+x+y*(A*B) ≤ exp (obsCost a p) := by
  let q := (8*(p+1)+a)^a
  let r := (8*(p+1)+2)^2
  have hq : 1 ≤ exp q := Real.one_le_exp (by unfold q; positivity)
  have hr : 1 ≤ exp r := Real.one_le_exp (by unfold r; positivity)
  calc
    _ ≤ (2+x)*(exp q*exp r)+y*(exp q*exp r) := by
      apply add_le_add (le_mul_of_one_le_right hx' (one_le_mul_of_one_le_of_one_le hq hr))
      exact mul_le_mul_of_nonneg_left (mul_le_mul hA hB hb (exp_pos _).le) hy
    _ = (2+x+y)*(exp q*exp r) := by ring
    _ ≤ exp p * (exp q*exp r) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ ≤ _ := by
      rw [← exp_add,← exp_add,exp_le_exp]
      have ht : 0 ≤ kernelCost p := by unfold kernelCost; positivity
      change p+(q+r) ≤ p+q+r+kernelCost p
      linarith

theorem pull_test (ι : K →ₗ⁅ℚ⁆ L) (hp : 0 ≤ p)
    (hφ : E.lattice ≤ D.lattice.comap (mapOfSteps ι))
    (hE : E.GeometryComplexityLE (kernelCost p)) (he : e ≤ d)
    (hb : ∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis i)) j) ≤ 4*(p+1)+1)
    (hL : PullBound D p a) (T : D.Niltest wt) (hT : T.ComplexityLE p)
    (g : D.RealGroup)
    (hg : ∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ exp (6*(p+1)))
    (v : E.filtration.realification.PolynomialOrbit wt) :
    ∃ S : E.Niltest wt, S.ComplexityLE (obsCost a p) ∧ S.normBound = T.normBound ∧
      ∀ n : ℕ, S.eval (fun _ => n) = T.observable
        (QuotientGroup.mk (g * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot) ι (atN v n))) := by
  let := E.metricSpace
  let := D.metricSpace
  obtain ⟨A,hA,hleft⟩ := hL g hg
  have hd : (Fintype.card (Fin d):ℝ) ≤ 8*(p+1) := by
    rw [Fintype.card_fin]
    linarith [hT.1.1]
  have he' : (Fintype.card (Fin e):ℝ) ≤ 8*(p+1) := by
    rw [Fintype.card_fin] at hd ⊢
    exact (Nat.cast_le.mpr he).trans hd
  have hH := (ceil_exp_le_exp_add_one
    (show 0 ≤ 4*(p+1)+1 by positivity)).trans (exp_le_exp.mpr
    (show 4*(p+1)+1+1 ≤ 8*(p+1) by linarith))
  obtain ⟨B,_,hB,hmap⟩ := exists_realificationMap_quotient_lipschitz_exp_bound
    E.basis D.basis ι E.lattice D.lattice hφ E.grid D.grid E.grid_pos D.grid_pos
    E.outer_grid D.outer_grid _ (by positivity : 0 ≤ 8*(p+1)) he' hd hH
    (fun k i => rationalHeightLE_ceil_exp (hb i k))
  let φ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι
  let f := cosetMap E.realLattice D.realLattice φ
    (realificationMap_subgroup ι E.lattice D.lattice hφ)
  let S : E.Niltest wt := {
    orbit := v
    observable := fun x => T.observable (g • f x)
    normBound := T.normBound
    lipBound := T.lipBound * (A*B)
    norm_le := fun _ => T.norm_le _
    lipschitz := T.lipschitz.comp (hleft.comp hmap) }
  refine ⟨S,⟨hE.mono E ?_,?_⟩,rfl,fun _ => rfl⟩
  · unfold obsCost
    exact le_add_of_nonneg_left (by positivity)
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    change 2 + (T.normBound : ℝ) + ((T.lipBound*(A*B):ℝ≥0):ℝ) ≤ _
    rw [NNReal.coe_mul,NNReal.coe_mul]
    exact obs_bounds hp T.lipBound.coe_nonneg B.coe_nonneg
      (Niltest.observable_budget hT) (by positivity) hA hB

end ArrayChowla.Horizontal
end

-- Chowla.Horizontal.Budget
/-! # A single log-complexity budget for all horizontal losses -/

noncomputable section

open OAI.Erdos3 Real
namespace ArrayChowla.Horizontal

def step (s A : ℕ) := s*(s*(s+A+1)+1)

def δ (p : ℝ) := exp (-(6*(p+1)))

def err (p : ℝ) := exp (-(3*(p+1)))

def base (t : ℕ) (p : ℝ) : ℝ := (⌈freezeCost t⌉₊ : ℝ) + p + 6*(p+1)

def parts (t : ℕ) (p : ℝ) := ⌈exp (base t p)⌉₊

def cost (a t : ℕ) (p : ℝ) : ℝ :=
  obsCost a p + ((⌈freezeCost t⌉₊ : ℝ) + 12*(p+1))

variable {p q : ℝ} {a t : ℕ}

theorem parts_pos (t : ℕ) (p : ℝ) : 0 < parts t p := one_le_ceil_exp _

theorem parts_bound (t : ℕ) (p : ℝ) :
    freezeCost t * exp p ≤ δ p * parts t p := by
  have hb : freezeCost t ≤ exp (⌈freezeCost t⌉₊ : ℝ) :=
    (Nat.le_ceil _).trans (by linarith [Real.add_one_le_exp (⌈freezeCost t⌉₊ : ℝ)])
  calc
    _ ≤ exp (⌈freezeCost t⌉₊ : ℝ) * exp p :=
      mul_le_mul_of_nonneg_right hb (exp_pos _).le
    _ = δ p * exp (base t p) := by
      unfold δ base
      rw [← exp_add,← exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (exp_pos _).le

theorem err_eq (p : ℝ) : exp (3*(p+1)) * δ p = err p := by
  unfold δ err
  rw [← exp_add]
  congr 1
  ring

theorem err_bound (hp : 0 ≤ p) : 4*exp p*err p ≤ 1 := by
  have hh : 4 ≤ exp 3 := by linarith [Real.add_one_le_exp 3]
  calc
    _ ≤ exp 3 * exp p * err p := by unfold err; gcongr
    _ ≤ _ := by
      unfold err
      rw [← exp_add,← exp_add,Real.exp_le_one_iff]
      linarith

theorem cost_lower (hp : 0 ≤ p) (hc : cost a t p ≤ q) :
    obsCost a p ≤ q ∧ base t p + 1 + 1 + p + 3*(p+1) ≤ q := by
  have ho : 0 ≤ obsCost a p := by unfold obsCost kernelCost; positivity
  unfold cost at hc
  unfold base
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) ⌈freezeCost t⌉₊]

theorem price (hp : 0 ≤ p) (hc : cost a t p ≤ q)
    {M : ℕ} (hM : (M:ℝ) ≤ exp (3*(p+1))) :
    p ≤ q ∧ (M:ℝ)*exp p ≤ exp q ∧ 2*exp p*(parts t p*M:ℕ) ≤ exp q := by
  have hc' := (cost_lower hp hc).2
  have hb : 0 ≤ base t p := by unfold base; positivity
  have hJ := ceil_exp_le_exp_add_one hb
  refine ⟨by linarith,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right hM (exp_pos p).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  · have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [Nat.cast_mul]
    unfold parts
    calc
      _ ≤ exp 1 * exp p * (exp (base t p+1) * exp (3*(p+1))) := by gcongr
      _ ≤ _ := by rw [← exp_add,← exp_add,← exp_add,exp_le_exp]; linarith

theorem uniform_cost (a t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → cost a t p ≤ (p+C)^C := by
  let P : Polynomial ℕ := Polynomial.X + 1
  let B := 8*P
  let C := Polynomial.X + (B+Polynomial.C a)^a + (B+2)^2 + (4*P+3)^11
  obtain ⟨N,hN,h⟩ := exists_natPolynomial_eval_budget
    (C + (Polynomial.C ⌈freezeCost t⌉₊ + 12*P))
  exact ⟨N,hN,fun p hp => by
    simpa [cost,obsCost,kernelCost,P,B,C,Polynomial.eval₂_pow] using h p hp⟩

end ArrayChowla.Horizontal
end

-- Chowla.Minimax.Subgroups
/-! # Counting the possible rational subgroups at a dimension drop

Choose one rational spanning list for each possible Lie subalgebra.
The matrix of its coordinates determines the subalgebra, even when
the list is redundant. The excluded vector does not affect the bound.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 Real
open scoped Classical

namespace ArrayChowla.Minimax

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

private theorem subgroup_count {p : ℝ} (hp : 2 ≤ p) (hd : (d:ℝ) ≤ p) :
    (Forbidden.formBound (d*d) ⌊exp p⌋₊ : ℝ) ≤ exp ((p+4)^4) := by
  have he : 6 ≤ exp (p+4) := by linarith [add_one_le_exp (p+4)]
  have h₁ := Forbidden.formBound_le (m:=d*d) he
    ((Nat.floor_le (exp_pos p).le).trans (exp_le_exp.mpr (by linarith)))
  rw [← exp_nat_mul] at h₁
  refine h₁.trans (exp_le_exp.mpr ?_)
  push_cast
  calc
    _ = 3*d*d*(p+4) := by ring
    _ ≤ (p+4)*(p+4)*(p+4)*(p+4) := by gcongr <;> linarith
    _ = _ := by ring

theorem subgroups (D : RationalFilteredNilmanifold L s d) (v : L)
    {p : ℝ} (hp : 2 ≤ p) (hd : (d:ℝ) ≤ p) :
    ∃ S : Finset (LieSubalgebra ℚ L), (S.card : ℝ) ≤ exp ((p+4)^4) ∧
      ∀ K, K ∈ S ↔ StepDrop.Small D K p ∧ v ∉ K := by
  let T := {K : LieSubalgebra ℚ L | StepDrop.Small D K p ∧ v ∉ K}
  choose b hb hw using fun K : T => K.property.1
  let f (K : T) := fun z : Fin d × Fin d => D.basis.repr (b K z.1) z.2
  have hf : Function.Injective f := by
    intro K M he
    have hb' : b K = b M := by
      funext i
      apply D.basis.repr.injective
      ext j
      exact congrFun he (i,j)
    apply Subtype.ext
    apply LieSubalgebra.toSubmodule_injective
    rw [← hb K, ← hb M, hb']
  obtain ⟨hfin,hcard⟩ := finite_card_bounded_height_arrays (Set.range f) ⌊exp p⌋₊ (by
    rintro _ ⟨K,rfl⟩ z
    exact (Subdirect.height_floor_exp _ _).mpr (hw K z.1 z.2))
  let e : T ≃ Set.range f := Equiv.ofInjective f hf
  let : Fintype (Set.range f) := hfin.fintype
  let : Finite T := Finite.of_injective e e.injective
  have ht : T.Finite := Set.toFinite _
  refine ⟨ht.toFinset, ?_, fun K => ht.mem_toFinset⟩
  have hcount : T.ncard = (Set.range f).ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr e
  rw [← Set.ncard_eq_toFinset_card T ht,hcount]
  rw [Fintype.card_prod,Fintype.card_fin] at hcard
  exact (Nat.cast_le.mpr hcard).trans (subgroup_count hp hd)

end ArrayChowla.Minimax
end
end
