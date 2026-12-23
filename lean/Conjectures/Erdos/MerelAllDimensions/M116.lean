import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M113
import Conjectures.Erdos.MerelAllDimensions.M115

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Shimura.GaloisOrbit.UniformizedModel.Division
section
open Matrix ProfiniteInt Set SiegelSpace Filter Topology
noncomputable section
namespace UniformizedModel
variable {Pt : Type} [TopologicalSpace Pt] (M : UniformizedModel Pt) (ι O : Type) [Fintype ι]
  [DecidableEq ι]
structure ThetaBundleSection where
  τ : Pt → SiegelSpace ι
  point : Pt → O → BundlePoint ι
  continuous_τ : Continuous τ
  continuous_vector (o) : Continuous fun x => (point x o).vector
  continuous_central (o) : Continuous fun x => (point x o).central
  isMonomialIn : IsMonomialIn M.boundary Unit (fun x => (τ x).bundleCoord (point x)) Prod.fst M.θ
  hasMonomialNulls : HasMonomialNulls τ M.θ M.boundary
  exists_isMarking {σ x x'} : M.IsConjugate σ x x' →
    ∃ u, IsMarking σ (τ x) (τ x') u ∧ u.map (reduce (2 * 4 ^ 2)) = 1
variable {M ι O} {i₀ : M.κ} {x x' : Pt} {σ : ℂ ≃+* ℂ}
section Monomial
variable {J S L : Type} [Fintype L] {z : Pt → J → ℂ} {π : J → S}
  (h : IsMonomialIn M.boundary L z π M.θ) (B : M.boundary)
variable (i₀ x) in
def scale : ℂ := ((h B B.2).choose_spec.1 x).choose / M.θ x i₀ ^ Fintype.card L
theorem scale_mul (c) : scale i₀ x h B * z x c = ∏ l, M.ratio i₀ x ((h B B.2).choose c l) := by
  simp [scale, div_mul_eq_mul_div, ((h B B.2).choose_spec.1 x).choose_spec, ratio]
theorem continuousAt_scale (ne : M.θ x i₀ ≠ 0) (hz : ∀ c, Continuous (z · c)) (z_ne : z x ≠ 0) :
    ContinuousAt (scale i₀ · h B) x := by
  obtain ⟨c, c_ne : z x c ≠ 0⟩ := Function.ne_iff.1 z_ne
  have quotient : ContinuousAt (fun y => (∏ l, M.ratio i₀ y ((h B B.2).choose c l)) / z y c) x := by
    unfold ratio
    have thetaCont := M.continuous_θ
    have zCont := hz c
    fun_prop (disch := assumption)
  exact quotient.congr <| ((hz c).continuousAt.eventually_ne c_ne).mono fun _ ne =>
    div_eq_of_eq_mul ne (scale_mul ..).symm
theorem IsConjugate.map_scale_mul (hσ : M.IsConjugate σ x x') (c) :
    σ (scale i₀ x h B * z x c) = scale i₀ x' h B * z x' c := by
  simp only [scale_mul, map_prod, ← hσ.comp_ratio, Function.comp]
theorem isIntegralOfGrowth_scale_mul (c) :
    Size.IsIntegralOfGrowth 0 (Fintype.card L) (M.ratio i₀ x) (scale i₀ x h B * z x c) := by
  simpa [scale_mul] using
    Size.IntegrallyDominates.prod (I := .univ) fun _ _ => Size.IsIntegralOfGrowth.self ..
theorem exists_large_in_block {V : ValuationSubring ℂ} (ne : M.θ x i₀ ≠ 0)
    (charts : ∀ j ∈ B.1, InChart (M.θ x) j V) (s) :
    ∃ c, π c = s ∧ 1 ≤ V.valuation (scale i₀ x h B * z x c) := by
  obtain ⟨c, block, mem⟩ := (h B B.2).choose_spec.2 s
  refine ⟨c, block, ?_⟩
  rw [scale_mul, map_prod]
  refine Finset.one_le_prod fun l _ => ?_
  rw [ratio, map_div₀, one_le_div₀ (V.valuation.pos_iff.2 ne)]
  exact (charts _ (mem l)).valuation_le i₀
end Monomial
namespace ThetaBundleSection
variable (D : M.ThetaBundleSection ι O) {r : ℕ} {a : DivisionClass ι O r}
def divisionCoverCoord (a : DivisionClass ι O r) (i₀ : M.κ) (x : Pt) (B : M.boundary) :=
  (D.τ x).divisionCoord (2 ^ Fintype.card ι * scale i₀ x D.hasMonomialNulls B)
    (scale i₀ x D.isMonomialIn B) (D.point x) a
theorem continuousAt_divisionCoverCoord (ne : M.θ x i₀ ≠ 0) (B d i) :
    ContinuousAt (D.divisionCoverCoord a i₀ · B d i) x := by
  have vector := D.continuous_vector
  have central := D.continuous_central
  have nulls : ContinuousAt (scale i₀ · D.hasMonomialNulls B) x :=
    continuousAt_scale _ B ne (fun _ => continuous_theta_comp D.continuous_τ continuous_const)
      ((D.τ x).thetaNull_ne_zero_of_even (by decide))
  have tuple : ContinuousAt (scale i₀ · D.isMonomialIn B) x :=
    have ⟨c, ne_zero⟩ := (D.τ x).exists_bundleCoord_ne_zero (D.point x) i.1
    continuousAt_scale _ B ne (continuous_bundleCoord D.continuous_τ vector central)
      (Function.ne_iff.2 ⟨_, ne_zero⟩)
  have coord (i) : ContinuousAt (fun x => (D.τ x).bundleCoord (a.divide (D.point x)) i) x := by
    refine (continuous_bundleCoord D.continuous_τ ?_ ?_ i).continuousAt <;>
      simp [DivisionClass.divide, multiple, bilinForm_apply] <;> fun_prop
  exact (tuple.mul (((nulls.const_mul _).mul (coord d)).pow _)).mul (coord i)
theorem isIntegralOfGrowth_divisionCoverCoord {j : ℕ} (a : DivisionClass ι O (2 ^ j)) (B d i) :
    Size.IsIntegralOfGrowth ((2 ^ j) ^ 2 * (2 * Fintype.card ι + 1))
      ((2 ^ j) ^ 2 * (2 * Fintype.card ι + 1)) (M.ratio i₀ x)
      (D.divisionCoverCoord a i₀ x B d i) :=
  isIntegralOfGrowth_divisionCoord (by omega)
    (fun c => (isIntegralOfGrowth_scale_mul D.hasMonomialNulls B c).mono le_rfl (by omega))
    (fun c => (isIntegralOfGrowth_scale_mul D.isMonomialIn B c).mono zero_le (by simp)) a d i
def affineMap : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod (2 * r ^ 2)) × ZMod (2 * r ^ 2) × DivisionClass ι O (r ^ 2) →
    DivisionClass ι O r → DivisionClass ι O r
  | (g, χ, k), a => ⟦conjugatePeriod g χ a.out * k.out⟧
theorem card_parameters_le [NeZero r] [Fintype O] [Nonempty O] :
    Nat.card (Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod (2 * r ^ 2)) × ZMod (2 * r ^ 2) × DivisionClass ι O (r ^ 2)) ≤
      (2 * r) ^ (20 * (Fintype.card ι + Fintype.card O) ^ 2) := by
  set g := Fintype.card ι
  set n := Fintype.card O
  let q := (2 * r) ^ 4
  have number : 4 * g ^ 2 + 1 + (2 * g + 1) * n ≤ 5 * (g + n) ^ 2 := by
    nlinarith [show 0 < n from Fintype.card_pos]
  have moduli : (2 * r ^ 2) ≤ 2 * r ^ 4 ∧ 2 * r ^ 4 ≤ q :=
    ⟨by grw [pow_le_pow_right₀ NeZero.one_le (show 2 ≤ 4 by decide)], by grind⟩
  calc _ ≤ (2 * r ^ 2) ^ (4 * g ^ 2 + 1) * (2 * r ^ 4) ^ ((2 * g + 1) * n) := by
        grw [Nat.card_prod, Nat.card_prod,
          Nat.card_le_card_of_surjective _ (DivisionClass.surjective_residues _)]
        simpa [Matrix, Nat.card_fun, g, n] using le_of_eq (by ring)
    _ ≤ q ^ (5 * (g + n) ^ 2) := by
        grw [moduli.1, moduli.2, ← pow_add]
        exact Nat.pow_le_pow_right (NeZero.pos _) number
    _ = _ := by
        rw [← pow_mul]
        ring
theorem exists_affineMap [NeZero r] [Nonempty O] (h : M.IsConjugate σ x x') :
    ∃ d, ∀ a : DivisionClass ι O r, IsConjugateBundlePoint σ (D.τ x) (D.τ x')
      (a.divide (D.point x)) ((affineMap d a).divide (D.point x')) := by
  have carries : IsConjugateBundlePoint σ (D.τ x) (D.τ x') (D.point x) (D.point x') :=
    D.isMonomialIn.proportional_comp (M.isOffZeroLocus x) h.proportional
  obtain ⟨u, marking, level⟩ := D.exists_isMarking h
  obtain ⟨k, root⟩ := marking.exists_isConjugateBundlePoint_divisionPoint (r ^ 2) level carries
  let g := u.map (reduce (2 * r ^ 2))
  let χ := reduce (2 * r ^ 2) (cyclotomic σ)
  refine ⟨(g, χ, k), fun a => ?_⟩
  have image : IsConjugateBundlePoint σ (D.τ x) (D.τ x') (a.divide (D.point x))
      (divisionPoint r (conjugatePeriod g χ a.out * k.out) (D.point x')) := by
    simpa only [DivisionClass.divide, divisionPoint, map_mul period, mul_assoc] using
      marking.isConjugateBundlePoint_divisionPoint level root a.out
  exact image.trans (proportional_divisionPoint_out ..).symm
variable {j : ℕ} {a b : DivisionClass ι O (2 ^ j)}
theorem map_divisionCoverCoord (h : M.IsConjugate σ x x')
    (carries : IsConjugateBundlePoint σ (D.τ x) (D.τ x') (a.divide (D.point x))
      (b.divide (D.point x'))) (i₀ B d i) :
    σ (D.divisionCoverCoord a i₀ x B d i) = D.divisionCoverCoord b i₀ x' B d i := by
  obtain ⟨_, marking, level⟩ := D.exists_isMarking h
  exact marking.map_divisionCoord level carries (h.map_scale_mul D.isMonomialIn B)
    (by simp [mul_assoc, map_ofNat, ← h.map_scale_mul D.hasMonomialNulls]) d i
variable [Nonempty O]
theorem eq_of_valuation_sub_lt_one {V : ValuationSubring ℂ} (ne : M.θ x i₀ ≠ 0)
    (off : IsOffZeroLocus M.boundary (M.θ x) V) (unit : V.valuation (2 : ℕ) = 1)
    (close : ∀ B d i, V.valuation
      (D.divisionCoverCoord a i₀ x B d i - D.divisionCoverCoord b i₀ x B d i) < 1) : a = b := by
  have good : (D.τ x).HasGoodThetaReduction V.valuation := by
    refine ⟨unit, fun s => ?_⟩
    obtain ⟨c, parity, largest : InChart ((D.τ x).thetaNull 4) c V⟩ :=
      D.hasMonomialNulls.exists_inChart off (fun _ mem => prod_mem fun l _ => mem l) s
    exact ⟨c, parity, (maxValue_eq_of_forall_le largest.valuation_le).symm⟩
  obtain ⟨B, hB, charts⟩ := off
  let s₀ := 2 ^ Fintype.card ι * scale i₀ x D.hasMonomialNulls ⟨B, hB⟩
  let s := scale i₀ x D.isMonomialIn ⟨B, hB⟩
  have null : 1 ≤ maxValue V.valuation (s₀ • (D.τ x).thetaNull 4) := by
    obtain ⟨c, -, large⟩ := exists_large_in_block D.hasMonomialNulls ⟨B, hB⟩ ne charts 0
    exact (le_maxValue _ _ c).trans' (by simpa [s₀, good.apply_two] using large)
  have top (o) : 1 ≤ maxValue V.valuation (s • ((D.τ x).bundleCoord (D.point x) ⟨o, ·⟩)) := by
    obtain ⟨⟨_, i⟩, rfl, large⟩ := exists_large_in_block D.isMonomialIn ⟨B, hB⟩ ne charts o
    exact (le_maxValue _ _ i).trans' large
  exact divisionClass_eq_of_divisionCoord_sub_lt good null top (close ⟨B, hB⟩)
def KeepsDivisionPoints (r : ℕ) (σ : ℂ ≃+* ℂ) (x x' : Pt) : Prop := ∀ (t : ℕ) c,
  IsConjugateBundlePoint σ (D.τ x) (D.τ x') (divisionPoint r c (multiple t (D.point x)))
    (divisionPoint r c (multiple t (D.point x')))
variable {D} in
theorem KeepsDivisionPoints.map_reduce_eq_one [NeZero r] (keeps : D.KeepsDivisionPoints r σ x x')
    {u} (marking : IsMarking σ (D.τ x) (D.τ x') u) (level : u.map (reduce (2 * 4 ^ 2)) = 1) :
    u.map (reduce r) = 1 := ZMod.ext_iff_mulVec_intCast.2 fun z ↦ by
  have conjugate : IsConjugatePoint σ (D.τ x) (D.τ x') u (z · / r) (z · / r) := by
    simpa [multiple, period, Pi.smul_def, Pi.add_def, inv_mul_eq_div] using
      marking.isConjugatePoint_vector level (keeps 0 fun _ ↦ ⟨z, 0⟩) (Classical.arbitrary O)
  have fixes : MulVecModEq r u z z := marking.isConjugatePoint_div_iff.1 conjugate
  rwa [one_mulVec]
variable [Fintype O]
variable (j) in
def cover : M.Cover where
  Index := DivisionClass ι O (2 ^ j) × M.boundary × (O × ThetaChar ι 4) × (O × ThetaChar ι 4)
  value i₀ x | (a, B, d, i) => D.divisionCoverCoord a i₀ x B d i
  twists := range fun d => Prod.map (affineMap d) id
  id_mem :=
    have ⟨d, moves⟩ := D.exists_affineMap (isConjugate_refl M.connected.toNonempty.some)
    ⟨d, funext fun a => Prod.ext (by simpa using DivisionClass.mk_eq_mk.2 (moves a.1).symm) rfl⟩
  exists_map_value h :=
    have ⟨d, moves⟩ := D.exists_affineMap h
    ⟨_, ⟨d, rfl⟩, fun i₀ (a, _) => D.map_divisionCoverCoord h (moves a) i₀ ..⟩
  continuousAt_value ne a := D.continuousAt_divisionCoverCoord ne ..
  size := (2 * 2 ^ j) ^ (20 * (Fintype.card ι + Fintype.card O) ^ 2)
  ncard_twists_le := (Finite.card_range_le _).trans card_parameters_le
  isIntegralOfGrowth_value _ _ := by
    have two_le : 2 ≤ 2 * 2 ^ j := by grind
    have degree := calc (2 ^ j) ^ 2 * (2 * Fintype.card ι + 1)
      _ ≤ (2 * 2 ^ j) ^ 2 * (2 * 2 ^ j) ^ (2 * Fintype.card ι) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.lt_pow_self two_le)
      _ ≤ (2 * 2 ^ j) ^ (20 * (Fintype.card ι + Fintype.card O) ^ 2) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by nlinarith [Fintype.card_pos (α := O)])
    exact (D.isIntegralOfGrowth_divisionCoverCoord ..).mono degree degree
  N := 2
  separated ne off unit := by
    rintro ⟨d, rfl⟩ ⟨d', rfl⟩ close
    exact funext fun a => Prod.ext (D.eq_of_valuation_sub_lt_one ne off unit
      fun B d i => close (a.1, B, d, i)) rfl
theorem isConjugateBundlePoint_divisionPoint (h : (D.cover j).IsConjugate σ x x') (c) :
    IsConjugateBundlePoint σ (D.τ x) (D.τ x') (divisionPoint (2 ^ j) c (D.point x))
      (divisionPoint (2 ^ j) c (D.point x')) := by
  obtain ⟨d, moves⟩ := D.exists_affineMap (r := 2 ^ j) h.1
  have trivial : Prod.map (affineMap d) id = @id (D.cover j).Index :=
    h.twist_eq_id ⟨d, rfl⟩ fun i₀ (a, _) => D.map_divisionCoverCoord h.1 (moves a) i₀ ..
  obtain ⟨B, hB, -⟩ := M.isOffZeroLocus x
  have fixes : affineMap d ⟦c⟧ = ⟦c⟧ :=
    congrArg Prod.fst (congrFun trivial (⟦c⟧, ⟨B, hB⟩, Classical.arbitrary _))
  have keeps := moves ⟦c⟧
  rw [fixes] at keeps
  exact ((proportional_divisionPoint_out ..).map σ).symm.trans
    (keeps.trans (proportional_divisionPoint_out ..))
theorem hasLevelCovers : M.HasLevelCovers (fun r _ => D.KeepsDivisionPoints r)
    (40 * (Fintype.card ι + Fintype.card O) ^ 2) := fun j => by
  refine ⟨D.cover (j * 2), ?size, Nat.le_self_pow (by positivity) 2, fun σ x x' h => ?_⟩
  case size =>
    simp only [cover, ← pow_succ', ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  obtain ⟨u, marking, congruent⟩ := D.exists_isMarking h.1
  refine marking.isConjugateBundlePoint_divisionPoint_multiple congruent fun c => ?_
  simpa only [pow_mul] using D.isConjugateBundlePoint_divisionPoint h c
end ThetaBundleSection
end UniformizedModel
end
end

-- New.Shimura.GaloisOrbit.Families.SpreadingOut
section
open Size Set
variable {d X Z b : ℕ} {σ : GrowthScale}
namespace Size.SmallVarietyThrough
variable {κ ι : Type} {S : κ → ℂ} {A : Set (ι → ℂ)} {f : ι → κ} (𝓜 : SmallVarietyThrough S d X Z)
  (large : σ (b + (b + 2) * (b + 1) + 11) ≤ Z)
include large
theorem generic_mem_of_isSmallConstructible (hA : IsSmallConstructible b A) (mem : S ∘ f ∈ A) :
    𝓜.ξ ∘ f ∈ A := by
  let π := 𝓜.place.toSpecialization
  set N := smallPolyRoots b (∅ : Set ℂ)
  set n := (b + 2) * (b + 1)
  obtain ⟨finite : N.Finite, count : N.ncard ≤ (smallUnivariatePolys b ∅).ncard * b⟩ :=
    ncard_smallPolyRoots_le_mul (R := ℂ) finite_empty
  have polys : (smallUnivariatePolys b (∅ : Set ℂ)).ncard ≤ 2 ^ n := by
    grw [(ncard_smallPolyValues_le (by simp)).2]
    simp [n]
  have hb : b ≤ σ.dim b := σ.le_dim_of_le_add_two le_self_add
  have few : N.ncard ≤ σ.dim (b + n) :=
    calc N.ncard ≤ 2 ^ n * b := by grw [count, polys]
      _ ≤ σ.dim (b + n) := GrowthScale.two_pow_mul_le_dim hb n
  have b_le : b ≤ σ (b + n) := GrowthScale.le_size_of_le_dim hb le_self_add
  have on_ξ : π.IsGenericUpTo (σ (b + n + 11)) (range 𝓜.ξ) :=
    𝓜.isGenericUpTo.mono (large.trans le_self_add) subset_union_right
  have on_union : π.IsGenericUpTo (σ (b + n + 1)) (range 𝓜.ξ ∪ N) :=
    on_ξ.union finite (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.dim _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (smallPolyRoots_mono (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (empty_subset _))
  have alike : SameSmallRelations b (graphOn π (range 𝓜.ξ ∪ N)) :=
    on_union.sameSmallRelations.mono b_le subset_rfl
  have fixes (a) (ha : a ∈ N) : π a = a :=
    𝓜.place.toSpecialization_algebraMap ⟨a, smallPolyRoots_subset_algebraicClosure ha⟩
  have on_graph :
      graphOn id N ∪ pairs (S ∘ f) (𝓜.ξ ∘ f) ⊆ Prod.swap '' graphOn π (range 𝓜.ξ ∪ N) := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(a, π a), ⟨a, .inr ha, rfl⟩, by simp [fixes a ha]⟩
    · exact ⟨_, ⟨𝓜.ξ (f i), by simp, rfl⟩, by simp [π, 𝓜.toSpecialization_ξ]⟩
  exact hA _ _ (alike.swap.mono le_rfl on_graph) mem
variable [Fintype κ]
theorem mem_closure_of_isSmallConstructible (hA : IsSmallConstructible b A) (mem : S ∘ f ∈ A)
    (z : 𝓜.Point) : z ∘ 𝓜.coord ∘ f ∈ closure A := by
  have conjugates (τ : Gal(ℂ/AlgebraicNumber)) : τ ∘ 𝓜.ξ ∘ f ∈ A :=
    hA.ringHom_comp_mem τ (fun a ha ↦ τ.commutes ⟨a, smallPolyRoots_subset_algebraicClosure ha⟩)
      (𝓜.generic_mem_of_isSmallConstructible large hA mem)
  have continuous : Continuous fun z : 𝓜.Point ↦ z ∘ 𝓜.coord ∘ f :=
    continuous_pi fun _ ↦ ComplexPoint.continuous_apply _
  exact (map_mem_closure continuous (ComplexPoint.denseRange_conjugate _ z)
    (forall_mem_range.2 conjugates) :)
theorem apply_coord_eq (pos : 0 < b) {i a} (small : a ∈ smallPolyRoots b ∅) (eq : S i = a)
    (z : 𝓜.Point) : z (𝓜.coord i) = a :=
  have constructible : IsSmallConstructible b {v : κ → ℂ | v i = a} := fun _ _ alike ↦
    (alike.eq_iff_eq (.inr ⟨i, rfl⟩) (.inl ⟨a, small, rfl⟩) pos).1
  have closed : IsClosed {v : κ → ℂ | v i = a} := isClosed_eq (by fun_prop) (by fun_prop)
  closed.closure_subset <|
    𝓜.mem_closure_of_isSmallConstructible large constructible (f := id) eq z
end Size.SmallVarietyThrough
namespace UniformizedModel.PairChart
variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt} {x : Bool → Pt}
  {C : M.PairChart x} (𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z)
  (equations : M.HasEquationsOfSize b) (large : σ (b + (b + 2) * (b + 1) + 11) ≤ Z)
include equations large
theorem mem_coneOver (z : 𝓜.Point) (j : Bool) : z ∘ 𝓜.coord ∘ (j, some ·) ∈ coneOver M.θ univ := by
  have given : C.affinePoint x ∘ (j, some ·) ∈ coneOver M.θ univ :=
    ⟨x j, trivial, .div (C.θ_ne_zero j)⟩
  have interior : IsOffZeroLocus M.boundary fun c ↦ z (𝓜.coord (j, some c)) :=
    M.isBoundary.isOffZeroLocus_of_forall given fun c ne ↦
      ((𝓜.isUnit_coord ((congrFun 𝓜.point_comp_coord _).trans_ne ne)).map z).ne_zero
  exact M.mem_coneOver_of_mem_closure interior
    (𝓜.mem_closure_of_isSmallConstructible large equations.isSmallConstructible given z)
theorem nonempty_familyThroughPair : Nonempty (C.FamilyThroughPair 𝓜) := by
  obtain ⟨π⟩ := ComplexPoint.nonempty_cover 𝓜.finiteEtaleAway
  obtain ⟨basePoint, branch_base⟩ := π.surjective 𝓜.point
  let g (j : Bool) (q : π.Y) : M.κ → ℂ := (π q ∘ 𝓜.coord) ∘ (j, some ·)
  have start (j) : Proportional (M.θ (x j)) (g j basePoint) := by
    unfold g
    rw [branch_base, 𝓜.point_comp_coord]
    exact .div (C.θ_ne_zero j)
  have continuous (j) : Continuous (g j) := (π.holomorphic_comp (𝓜.coord ⟨j, some ·⟩)).continuous
  have lift (j) : ∃ (point : C(π.Y, Pt)) (ρ : π.group →* M.Γ), point basePoint = x j ∧
      (∀ γ q, point (γ • q) = ρ γ • point q) ∧ ∀ q, Proportional (M.θ (point q)) (g j q) :=
    M.isUniformization.exists_equivariant_lift (continuous j) (by simp [g])
      (fun q ↦ mem_coneOver 𝓜 equations large (π q) j) (start j)
  choose point monodromy point_base map_smul above using lift
  have pos := equations.pos
  have ζ_eq (j q) : π q (𝓜.coord (j, none)) = M.ζ :=
    𝓜.apply_coord_eq large pos equations.ζ_mem_smallPolyRoots rfl (π q)
  have one : 1 ∈ smallPolyRoots b (∅ : Set ℂ) :=
    mem_smallPolyRoots_of_pow_eq_one one_pos pos (one_pow 1)
  have chart (j q) : g j q C.i₀ = 1 :=
    𝓜.apply_coord_eq large pos (i := (j, some C.i₀)) one (div_self (C.θ_ne_zero j)) (π q)
  have affine (j q c) : g j q c = M.ratio C.i₀ (point j q) c := by
    simpa [ratio, chart] using (above j q).div_eq c C.i₀
  exact .intro
    { basePoint, point_base, branch_base
      toCover := π
      point j :=
        { toContinuousMap := point j
          monodromy := monodromy j
          map_smul := map_smul j
          index := (j, some ·)
          proportional := above j }
      branch_coord
        | q, (j, none) => ζ_eq j q
        | q, (j, some c) => affine j q c }
end UniformizedModel.PairChart
end

-- New.WittVanishing.OneDenominator.Negligible
section
open MvPolynomial WittJet NumberField Finset GradedAlgebra FiltrationCone
open scoped NNReal
noncomputable section
namespace WittVanishing.PolynomialSystem
variable {F ι : Type} [Field F] [NumberField F] {n s k : ℕ} {D : PolynomialSystem F ι n s k}
  [Fintype ι] {R : Subring (𝓞 F)} (S : ScaledSolution D R) {i j : ℕ}
variable (D) in
def roundExponent (i : ℕ) : ℕ := (20 * D.formDegree + 3) ^ i * (2 * k ^ 2)
omit [NumberField F] [Fintype ι] in
theorem le_roundExponent (i) : 2 * k ^ 2 ≤ D.roundExponent i :=
  Nat.le_mul_of_pos_left _ (by positivity)
omit [NumberField F] [Fintype ι] in
theorem roundExponent_succ (i) :
    D.roundExponent (i + 1) = 20 * D.formDegree * D.roundExponent i + 3 * D.roundExponent i := by
  simp only [roundExponent]
  ring
namespace ScaledSolution
theorem roundExponent_mul_add_le_N (hi : i ≤ s) :
    D.roundExponent i * (11 * D.formDegree) + 10 * (Fintype.card (WittIndex (Coordinate D) n)) ≤ S.N := by
  let K := k ^ (4 * s + 5)
  have large : 2 ^ 6 ≤ k := by lia [S.mul_card_le, S.card_pos]
  have ratio_le : 20 * D.formDegree + 3 ≤ k ^ 4 := by nlinarith [pow_pos D.k_pos 3]
  have level_le : D.roundExponent i * (11 * D.formDegree) ≤ 22 * K := by
    grw [roundExponent, ratio_le, Nat.pow_le_pow_right (by positivity) hi]
    exact le_of_eq (by ring)
  have loss_le : 10 * (Fintype.card (WittIndex (Coordinate D) n)) ≤ K := by lia [S.mul_card_le, Nat.le_self_pow (n := 4 * s + 5) (by lia) k]
  have le := calc (D.roundExponent i * (11 * D.formDegree) + 10 * (Fintype.card (WittIndex (Coordinate D) n))) * 2 ^ 30
    _ ≤ (22 * K + K) * 2 ^ 30 := by gcongr
    _ ≤ K * (2 ^ 6) ^ 6 := by lia
    _ ≤ K * k ^ 6 := by gcongr
    _ = k ^ (4 * s + 11) := by ring
    _ ≤ S.errorRatio := S.le_errorRatio
  exact (le_div_iff₀ (by positivity)).2 (mod_cast le)
end ScaledSolution
variable [DecidableEq ι]
structure SolutionWithDuality extends SolutionAtPrime S where
  unit : ℕ
  unit_pos : 0 < unit
  integralClosure_pow_le : ∀ i < s, letI W := toSolutionAtPrime.dependenceIdeal i
    ∀ l : ℕ, W.integralClosure ^ (l + unit) ≤ W ^ l
  jetDuality : JetDuality unit (S.distributionFiltrations stage) (S.solutionPoint stage)
theorem ScaledSolution.eventually_exists_solutionWithDuality :
    ∀ᶠ st in stageUltrafilter F, ∃ Y : SolutionWithDuality S, Y.stage = st := by
  filter_upwards [S.eventually_exists_solutionAtPrime, S.eventually_jetDuality]
  rintro _ ⟨Y, rfl⟩ dual
  have large : ∀ᶠ r in .atTop, ∀ i < s, letI W := Y.dependenceIdeal i
      ∀ l : ℕ, W.integralClosure ^ (l + r) ≤ W ^ l :=
    (Set.finite_lt_nat s).eventually_all.2 fun _ _ ↦ Ideal.eventually_integralClosure_pow_le _
  obtain ⟨unit, duality, pos, power⟩ :=
    (dual.and_eventually ((Filter.eventually_gt_atTop 0).and large)).exists
  exact ⟨⟨Y, unit, pos, power, (duality _).some⟩, rfl⟩
namespace SolutionWithDuality
open SolutionAtPrime JetScales
variable {S} (Y : SolutionWithDuality S)
abbrev topDegree : ℝ := (D.roundExponent s * Y.unit) • (11 * D.formDegree)
def graphOrder : ℕ := k ^ 2 * Y.unit
abbrev graphIdeal (b i) := coreIdeal (forms (toSolutionAtPrime Y)) (topDegree Y) (Y.orderAlongGraph b i Y.graphOrder)
abbrev liouvilleIdeal (I) (i G : ℕ) :=
  (I ⊔ coreIdeal (forms (toSolutionAtPrime Y)) (topDegree Y) (Y.poleLE i (G - Y.graphOrder))) ⊓ (I ⊔ .span {Y.numeratorForm ^ G})
abbrev killedIdeal (U) := coreIdeal (forms (toSolutionAtPrime Y)) (topDegree Y) (Y.jetDuality.annihilator U)
theorem killedIdeal_sup (U U') : (killedIdeal Y) (U ⊔ U') = (killedIdeal Y) U ⊓ (killedIdeal Y) U' := by
  rw [killedIdeal, JetDuality.annihilator_sup, coreIdeal_inf]
theorem killedIdeal_anti : Antitone (killedIdeal Y) := fun U U' le ↦ by
  rw [← sup_eq_right.2 le, killedIdeal_sup]
  exact inf_le_left
variable {Y} in
theorem sup_le_killedIdeal_inf {I J U V} (kills : I ≤ (killedIdeal Y) U) (kills' : J ≤ (killedIdeal Y) V) : I ⊔ J ≤ (killedIdeal Y) (U ⊓ V) :=
  (sup_le_sup kills kills').trans (Y.killedIdeal_anti.le_map_inf ..)
theorem le_killedIdeal_sup' {α : Type} {A : Finset α} (ne : A.Nonempty)
    {V : α → S.FiltrationsModP} {I} (kills : ∀ a, I ≤ (killedIdeal Y) (V a Y.stage)) :
    I ≤ (killedIdeal Y) (A.sup' ne V Y.stage) :=
  sup'_induction ne V (p := fun W ↦ I ≤ (killedIdeal Y) (W Y.stage))
    (fun _ h _ h' ↦ (le_inf h h').trans_eq (Y.killedIdeal_sup ..).symm) fun a _ ↦ kills a
theorem forms_le {ω : _ → ℝ} (hω : ω ≤ 1) :
    (forms (toSolutionAtPrime Y)) (topDegree Y) ≤ weightLE _ (normalizedWeight Y.prime.p ω) ((S.N - 10 * (Fintype.card (WittIndex (Coordinate D) n))) * Y.unit) := by
  have degree_le : (topDegree Y) ≤ (S.N - 10 * (Fintype.card (WittIndex (Coordinate D) n))) * Y.unit := by
    grw [← S.roundExponent_mul_add_le_N le_rfl]
    simp [mul_right_comm]
  exact (Y.forms_le_weightLE (a := 1) fun c ↦
    (hω c).trans (by simpa using (D.weight_mem c).1)).trans
    (weightLE_mono (by simpa using degree_le))
theorem le_killedIdeal_weightGE {ω : _ → ℝ≥0} (hω : ω ≤ 1)
    (one_le : 1 ≤ ∑ β : WittIndex D.Coordinate n, ω β.1) (I) :
    I ≤ (killedIdeal Y) ((S.distributionFiltrations Y.stage).weightGE (ω ·.1) S.N) := fun _ _ _ ↦
  Y.jetDuality.le_annihilator_weightGE hω one_le _
    ⟨Y.forms_le hω (Subtype.prop _), Y.forms_le le_rfl (Subtype.prop _)⟩
theorem coreIdeal_le_killedIdeal {T : Finset _}
    (lower : IsLowerSet (T : Set (WittIndex D.Coordinate n))) {C y} {θ : ℝ}
    (order : C ≤ orderGEAt _ y T ((#T * θ + 10 * (Fintype.card (WittIndex (Coordinate D) n))) * Y.unit)) :
    coreIdeal (forms (toSolutionAtPrime Y)) (topDegree Y) C ≤ (killedIdeal Y) ((S.distributionFiltrations Y.stage).distributionsAt y T θ) :=
  coreIdeal_mono fun _ ⟨form, mem⟩ ↦
    Y.jetDuality.le_annihilator_distributionsAt y θ lower ⟨order mem, Y.forms_le le_rfl form⟩
theorem span_pow_le_killedIdeal (g : ℕ) : .span {Y.numeratorForm ^ (g * Y.unit)} ≤
    (killedIdeal Y) ((S.distributionFiltrations Y.stage).distributionsAt 0 {S.firstWittCoord (.inr none)} (g - 10 * (Fintype.card (WittIndex (Coordinate D) n)))) := by
  set v := S.firstWittCoord (.inr none)
  have order : X v ∈ orderGEAt Y.prime.p 0 {v} (normalizedWeight Y.prime.p 1 v) := by
    simpa [mem_vanishingOrderGE, ← Pi.zero_def] using
      X_mem_weightGE (w := Set.indicator {v} (normalizedWeight Y.prime.p 1)) v
  have mem : Y.numeratorForm ∈ orderGEAt _ 0 {v} 1 := by
    rw [numeratorForm, ghostComponent_genericCoord]
    exact pow_prime_pow_mem_graded v.2.2 order
  have multiples (G : ℕ) : .span {Y.numeratorForm} ^ G ≤ coreIdeal (forms (toSolutionAtPrime Y)) (topDegree Y) (orderGEAt _ 0 {v} G) :=
    span_pow_le_coreIdeal mem_orderGEAt_zero (by simpa using Y.numeratorForm_mem) (by simpa) G
  have first : IsMin v := by
    unfold v
    rintro _ ⟨⟩
    exact Sigma.mk_le_mk_iff.2 (Nat.zero_le _)
  have lower : IsLowerSet {v} := first.Iic_eq ▸ .Iic v
  grw [← Ideal.span_singleton_pow, multiples]
  exact Y.coreIdeal_le_killedIdeal (mod_cast lower) (by simp)
omit [DecidableEq ι] in
theorem card_mul_le (S : ScaledSolution D R) : (Fintype.card (Option ι) * 2 : ℝ) ≤ (Fintype.card (WittIndex (Coordinate D) n)) := mod_cast by
  grw [D.card_wittIndex, ← Nat.le_mul_of_pos_right _ S.depth_pos]
  lia
theorem graphIdeal_le_killedIdeal (b y) : Y.graphIdeal b i ≤
    (killedIdeal Y) ((S.distributionFiltrations Y.stage).distributionsAt (D.graphPoint _ b y) (D.activeBlocks i)
      (Fintype.card (Option ι) * 2)) := by
  have lower : IsLowerSet (D.activeBlocks i : Set (WittIndex D.Coordinate n)) := by
    rintro _ _ ⟨⟩
    simp
  have order_le := calc
    ((#(D.activeBlocks i) * (Fintype.card (Option ι) * 2) + 10 * (Fintype.card (WittIndex (Coordinate D) n))) * Y.unit : ℝ)
      ≤ ((Fintype.card (WittIndex (Coordinate D) n)) * (Fintype.card (WittIndex (Coordinate D) n)) + 10 * (Fintype.card (WittIndex (Coordinate D) n))) * Y.unit := by grw [card_mul_le S, card_le_univ]
    _ ≤ Y.graphOrder := mod_cast Nat.mul_le_mul_right _ (by nlinarith [S.mul_card_le, S.card_pos])
  exact Y.coreIdeal_le_killedIdeal lower (iInf_le_of_le y (vanishingOrderGE_anti order_le))
variable (i j) (I I' : ∀ Y : SolutionWithDuality S, Ideal (JetRing Y.ConstantField _ n))
def IsNegligible : Prop :=
  ∃ U, S.NearlyContains S.solutionPoint (D.activeBlocks i) j U ∧
    ∀ Y, I Y ≤ Y.killedIdeal (U Y.stage)
namespace IsNegligible
variable {i j I I'} (h : IsNegligible i j I)
include h
theorem of_le_coreIdeal
    (le : ∀ Y, I' Y ≤ coreIdeal Y.forms Y.topDegree ((I Y).restrictScalars _)) :
    IsNegligible i j I' :=
  h.imp fun _ ↦ .imp_right fun kills Y ↦ (le Y).trans <|
    coreIdeal_mono fun _ ⟨form, mem⟩ ↦ mem_of_mem_coreIdeal form (kills Y mem)
theorem mono (le : I' ≤ I) : IsNegligible i j I' :=
  h.imp fun _ ↦ .imp_right fun kills Y ↦ (le Y).trans (kills Y)
theorem succ : IsNegligible (i + 1) j I :=
  h.imp fun _ ↦ .imp_left fun near ↦ near.mono (monotone_filter_right _ fun _ _ ↦ Nat.le_succ_of_le)
theorem sup (h' : IsNegligible i j I') : IsNegligible i (j + 1) (I ⊔ I') :=
  have ⟨⟨_, near, kills⟩, _, near', kills'⟩ := And.intro h h'
  ⟨_, near.inf near', fun Y ↦ sup_le_killedIdeal_inf (kills Y) (kills' Y)⟩
theorem eventually_mem_pointIdeal (hj : j + 2 ≤ 10 * (Fintype.card (WittIndex (Coordinate D) n))) : ∀ᶠ st in stageUltrafilter F,
    ∀ Y, Y.stage = st → ∀ f ∈ I Y, f ∈ Y.forms Y.topDegree → f ∈ Y.pointIdeal := by
  obtain ⟨U, near, kills⟩ := h
  filter_upwards [(near.mono (Finset.subset_univ _)).relVal_lt hj] with st lt Y eq f mem form
  subst eq
  by_contra ne_zero
  exact lt.not_ge (Y.jetDuality.le_relVal ne_zero (mem_of_mem_coreIdeal form (kills Y mem)))
theorem liouville (hj : 3 * (Fintype.card (WittIndex (Coordinate D) n)) ≤ j) {g : ℕ} (le : k ^ 2 ≤ g) (small : g ≤ S.N) :
    IsNegligible i (j + 6) fun Y ↦ Y.liouvilleIdeal (I Y) i (g * Y.unit) := by
  obtain ⟨U, near, kills⟩ := h
  have poles := S.hasPolesAndNumerator i
  let γ : ℝ := g - k ^ 2 + 10 * (Fintype.card (WittIndex (Coordinate D) n))
  have margin : (20 * (Fintype.card (WittIndex (Coordinate D) n)) + 2 : ℝ) ≤ k ^ 2 := mod_cast by
    nlinarith [S.mul_card_le, S.card_pos]
  have gap : γ + 2 ≤ g - 10 * (Fintype.card (WittIndex (Coordinate D) n)) := by linarith
  have nonneg : 0 ≤ γ := add_nonneg (sub_nonneg.2 (mod_cast le)) (by positivity)
  let Z (t : ℝ) (st) := (S.distributionFiltrations st).weightGE (D.activePoleWeight i ·.1) t
  let O (st) := (S.distributionFiltrations st).distributionsAt 0 {S.firstWittCoord (.inr none)} (g - 10 * (Fintype.card (WittIndex (Coordinate D) n)))
  let W := (U ⊔ Z S.N) ⊓ fun st ↦ (S.distributionFiltrations st).window
  refine ⟨W ⊓ Z γ ⊔ W ⊓ O,
    near.cut poles gap nonneg ((sub_le_self _ (by positivity)).trans small) hj, fun Y ↦ ?_⟩
  have kills_W : I Y ≤ Y.killedIdeal (W Y.stage) := by
    refine le_trans ?_ (Y.killedIdeal_anti inf_le_left)
    rw [Pi.sup_apply, killedIdeal_sup]
    exact le_inf (kills Y) (Y.le_killedIdeal_weightGE poles.weight_le_one poles.one_le_sum _)
  have light : coreIdeal Y.forms Y.topDegree (Y.poleLE i ((g * Y.unit : ℕ) - Y.graphOrder)) ≤
      Y.killedIdeal (Z γ Y.stage) := coreIdeal_mono fun _ ⟨form, pole⟩ ↦
    Y.jetDuality.le_annihilator_weightGE poles.weight_le_one poles.one_le_sum γ
      ⟨by simpa [γ, graphOrder, sub_mul] using pole, Y.forms_le le_rfl form⟩
  calc Y.liouvilleIdeal (I Y) i (g * Y.unit)
    _ ≤ Y.killedIdeal (W Y.stage ⊓ Z γ Y.stage) ⊓ Y.killedIdeal (W Y.stage ⊓ O Y.stage) :=
        inf_le_inf (sup_le_killedIdeal_inf kills_W light)
          (sup_le_killedIdeal_inf kills_W (Y.span_pow_le_killedIdeal g))
    _ = _ := (Y.killedIdeal_sup ..).symm
end IsNegligible
section
variable {B : ℕ} (many : (n * (6 * D.formDegree * S.errorRatio) + 2) ^ (n + 2) < B)
  (le_prime : B ≤ Y.prime.p)
include many le_prime
theorem distributionsAt_le_of_line (b) {y l T θ U} (heavy : (S.distributionFiltrations Y.stage).weightGE 1 S.N ≤ U)
    (line : ∀ a : Fin B, (S.distributionFiltrations Y.stage).distributionsAt
      (D.graphPoint _ b (Function.update y l (a : ℕ))) T (θ + 2) ≤ U) :
    (S.distributionFiltrations Y.stage).distributionsAt (D.graphPoint _ b y) T θ ≤ U := by
  let d := 6 * D.formDegree
  let Ξ := map Y.prime.toWittVector ∘ D.graph b
  have degree_le (c) : (Ξ c).totalDegree ≤ d := (totalDegree_map_le ..).trans
    (Size.totalDegree_le_of_mem_smallPolysOver (S.graph_mem b c).2)
  have point (z) :
      .ofPadicInt _ _ ∘ D.graphPoint _ b z = fun c ↦ (Ξ c).eval (.ofPadicInt _ _ ∘ z) :=
    funext fun c ↦ (eval₂_comp_left _ _ z (D.graph b c)).trans (eval_map ..).symm
  refine Y.jetDuality.distributionsAt_le (fun G degree order ↦ ?_) heavy line
  simp only [padicEval, point, Function.comp_update, map_natCast] at order ⊢
  have weight_le : G ∈ weightLE _ (normalizedWeight _ 1) (S.errorRatio * Y.unit : ℕ) :=
    weightLE_mono (by grw [Nat.cast_mul, div_le_self (by positivity) (by norm_num)]) degree
  exact eval_eq_zero_of_vanishingOrderGE_on_line S.depth_pos
    (by positivity [D.k_pos, S.thousand_le_errorRatio]) Y.unit_pos (many.trans_le le_prime)
    degree_le weight_le fun a ha ↦ order ⟨a, ha.trans_lt many⟩
theorem distributionsAt_le_of_grid (b) {T U} (heavy : (S.distributionFiltrations Y.stage).weightGE 1 S.N ≤ U)
    (grid : ∀ a : Option ι → Fin B, (S.distributionFiltrations Y.stage).distributionsAt
      (D.graphPoint _ b fun l ↦ (a l : ℕ)) T (Fintype.card (Option ι) * 2) ≤ U) (y) :
    (S.distributionFiltrations Y.stage).distributionsAt (D.graphPoint _ b y) T 0 ≤ U := by
  suffices ∀ (A : Finset _) (y : _ → ℤ_[_]), (∀ l ∉ A, ∃ a : Fin B, y l = (a : ℕ)) →
      (S.distributionFiltrations Y.stage).distributionsAt (D.graphPoint _ b y) T ((Fintype.card (Option ι) - #A) * 2) ≤ U by
    simpa using this univ y (by simp)
  intro A
  induction A using Finset.induction with
  | empty =>
    intro y hy
    choose a eq using (hy · (notMem_empty _))
    simpa [funext eq] using grid a
  | insert l A hl ih =>
    refine fun y hy ↦ Y.distributionsAt_le_of_line many le_prime b heavy (l := l) fun a ↦ ?_
    rw [card_insert_of_notMem hl, Nat.cast_succ, ← sub_sub, sub_one_mul, sub_add_cancel]
    exact ih _ fun o _ ↦ by by_cases o = l <;> simp [Fin.val_inj, *]
end
variable {i j}
theorem hasSmallHeight_distributionsAt_graphPoint (b T) {y : Option ι → ℕ} (lt : ∀ l, y l < S.W) :
    S.HasSmallHeight (3 * (Fintype.card (WittIndex (Coordinate D) n))) fun st ↦
      (S.distributionFiltrations st).distributionsAt (D.graphPoint st.2 b (y ·)) T (Fintype.card (Option ι) * 2) := by
  have order_le : (Fintype.card (Option ι) * 2 : ℝ) ≤ S.N := by
    grw [card_mul_le S, ← S.roundExponent_mul_add_le_N le_rfl]
    exact mod_cast by lia
  exact hasSmallHeight_distributionsAt (fun _ _ ↦ S.hasDenominatorLE_graphPoint b lt _)
    ⟨by positivity, order_le⟩ le_rfl
theorem card_grid_lt (S : ScaledSolution D R) :
    Fintype.card (Option ι → Fin ((S.errorRatio ^ 2) ^ (n + 2))) < S.errorRatio ^ (3 * (Fintype.card (WittIndex (Coordinate D) n)) + 1) := by
  set c := Fintype.card (Option ι)
  have exponent_le : 2 * (n + 2) * c ≤ 3 * ((s + 2) * c * n) := by
    lia [Nat.le_mul_of_pos_right c S.depth_pos]
  rw [D.card_wittIndex]
  calc _ = S.errorRatio ^ (2 * (n + 2) * c) := by simp [pow_mul, c]
    _ < _ := Nat.pow_lt_pow_right (by linarith [S.thousand_le_errorRatio]) (by lia)
open DistributionFiltrations in
theorem isNegligible_graphIdeal (b) (hj : 6 * (Fintype.card (WittIndex (Coordinate D) n)) < j) :
    IsNegligible i j fun Y : SolutionWithDuality S ↦ Y.graphIdeal b i := by
  let B := (S.errorRatio ^ 2) ^ (n + 2)
  have B_le : B ≤ S.W :=
    (pow_mul ..).ge.trans (S.errorRatio_pow_le (by lia [D.n_le_card_wittIndex, S.depth_pos]))
  have many : (n * (6 * D.formDegree * S.errorRatio) + 2) ^ (n + 2) < B := Nat.pow_lt_pow_left
    (by nlinarith [S.mul_degree_lt_errorRatio, S.thousand_le_errorRatio]) (by simp)
  have := S.nonempty_wittIndex
  let V : Option (Option ι → Fin B) → S.FiltrationsModP
    | none, st => (S.distributionFiltrations st).weightGE 1 S.N
    | some a, st => (S.distributionFiltrations st).distributionsAt (D.graphPoint st.2 b fun l ↦ (a l : ℕ))
      (D.activeBlocks i) (Fintype.card (Option ι) * 2)
  let U := univ.sup' univ_nonempty V
  have kills (Y : SolutionWithDuality S) :
      Y.graphIdeal b i ≤ Y.killedIdeal (U Y.stage) := by
    apply Y.le_killedIdeal_sup'
    rintro (_ | a)
    · exact Y.le_killedIdeal_weightGE (ω := 1) le_rfl one_le_sum_one _
    · exact Y.graphIdeal_le_killedIdeal b _
  have low : ∀ a, S.HasSmallHeight (3 * (Fintype.card (WittIndex (Coordinate D) n))) (V a)
    | none => hasSmallResidualHeight_weightGE one_le_sum_one N_mem (by lia [S.card_pos])
    | some a => hasSmallHeight_distributionsAt_graphPoint b _ fun l ↦ (a l).2.trans_le B_le
  have small : S.HasSmallHeight (3 * (Fintype.card (WittIndex (Coordinate D) n)) + 1 + 3 * (Fintype.card (WittIndex (Coordinate D) n))) U :=
    .sup' _ low (Fintype.card_option.trans_le (card_grid_lt S))
  refine ⟨U, .of_le (small.mono (by omega)) ?_, kills⟩
  filter_upwards [S.eventually_exists_solutionWithDuality, eventually_le_prime fun _ ↦ B]
  rintro _ ⟨Y, rfl⟩ le_prime
  have term_le (a) : V a Y.stage ≤ U Y.stage := le_sup' V (mem_univ a) _
  let z := S.solutionPoint Y.stage ∘ D.copy 0
  have dirac_le :
      (S.distributionFiltrations Y.stage).distributionsAt (D.graphPoint Y.prime b z) (D.activeBlocks i) 0 ≤ U Y.stage :=
    Y.distributionsAt_le_of_grid many (mod_cast le_prime) b (term_le none) (term_le <| some ·) z
  rwa [S.graphPoint_solutionPoint] at dirac_le
end SolutionWithDuality
end WittVanishing.PolynomialSystem
end
end

-- Lib.Hermitian.ArithmeticGroup.Representative
section
open Matrix
theorem IsPreconnected.subset_of_finite_cover {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {X : Set α} (connected : IsPreconnected X) {S : ι → Set α}
    (cover : ∀ z ∈ X, ∃ i, ∀ᶠ w in nhdsWithin z X, w ∈ S i) {A : ℕ → Set α} (mono : Monotone A)
    (step : ∀ {i j z}, z ∈ S i → z ∈ A j → S i ⊆ A (j + 1)) {x} (hx : x ∈ X) (start : x ∈ A 0) :
    X ⊆ A (Fintype.card ι) := by
  obtain ⟨j, le, pause⟩ : ∃ j ≤ Fintype.card ι, ∀ i, S i ⊆ A (j + 1) → S i ⊆ A j :=
    mono.exists_gap S
  have close (z) (hz : z ∈ X) : ∀ᶠ w in nhdsWithin z X, z ∈ A j ↔ w ∈ A j := by
    obtain ⟨i, near⟩ := cover z hz
    have here : z ∈ S i := near.self_of_nhdsWithin hz
    exact near.mono fun w there ↦
      ⟨fun h ↦ pause i (step here h) there, fun h ↦ pause i (step there h) here⟩
  intro y hy
  have same : x ∈ A j ↔ y ∈ A j :=
    connected.induction₂ _ close (fun _ _ _ _ _ _ ↦ .trans) (fun _ _ _ _ ↦ .symm) hx hy
  exact mono le (same.1 (mono j.zero_le start))
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {σ : GrowthScale}
    {s : ℕ}
  {Γ : Subgroup D.aut}
variable (D Γ) in
structure IsSmallQuotient [Γ.FiniteIndex] (g : ℕ) : Prop where
  sizeLE : D.SizeLE g
  index_le : Γ.index ≤ g
namespace IsSmallQuotient
variable [Γ.FiniteIndex]
theorem mono {g g' : ℕ} (hΓ : D.IsSmallQuotient Γ g) (le : g ≤ g') : D.IsSmallQuotient Γ g' :=
  ⟨hΓ.sizeLE.mono le, hΓ.index_le.trans le⟩
variable (hΓ : D.IsSmallQuotient Γ (σ s)) (hσ : σ.Absorbs id)
include hΓ hσ
theorem sizeIn : D.SizeIn σ (s + 1) := hΓ.sizeLE.toSizeLE.sizeIn_succ hσ
theorem discrLE : D.DiscrLE σ (s + 10) :=
  ⟨by (focus have := (hΓ.sizeLE.dim_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), by (focus have := ((hΓ.sizeIn hσ).natAbs_det_killing_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))⟩
theorem isSmallSlice (hy : y ∈ D.domain) : D.IsSmallSlice ⊤ y σ (s + 10) :=
  isSmallSlice_top (hΓ.discrLE hσ) hy
theorem siegelSetCovers : D.SiegelSetCovers Γ (σ (s + 100)) := fun y hy ↦ by
  have disc := hΓ.discrLE hσ
  have dim_le := disc.dim_le
  let S (P) := {z | ∃ γ ∈ Γ, γ • z ∈ D.siegelSet P (σ (s + 15))}
  obtain ⟨T, card_T : T.card ≤ σ (s + 90), classes⟩ :=
    exists_finset_mul_mem_of_mem_siegelSet (by (focus have := (hΓ.index_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) disc
  have cover (z) (hz : z ∈ D.domain) : ∃ P : T, ∀ᶠ w in nhdsWithin z D.domain, w ∈ S P := by
    obtain ⟨P, near⟩ := exists_eventually_mem_siegelSet dim_le hz
    obtain ⟨γ, hγ, mem⟩ := classes P z (near.self_of_nhdsWithin hz)
    exact ⟨⟨_, mem⟩, near.mono fun _ hw => ⟨γ, hγ, (act_mem_siegelSet_iff γ).2 hw⟩⟩
  let b : ℝ := σ (s + 21)
  let A (j : ℕ) := {z | ∃ γ ∈ Γ, γ • z ∈ D.siegelSet 1 (σ (s + 22) * b ^ j)}
  have base : D.base ∈ A 0 := ⟨1, one_mem _, by
    simpa using domainNormLE_subset_siegelSet_one (hΓ.sizeIn hσ)
      ⟨base_mem_domain, by (focus have := (hΓ.sizeLE.norm_base_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))⟩⟩
  have one_le : 1 ≤ b := σ.one_le_cast _
  have mono : Monotone A := fun j k le z ⟨γ, hγ, reduced⟩ ↦
    ⟨γ, hγ, siegelSet_mono (by gcongr) reduced⟩
  have step {P j x} : x ∈ S P → x ∈ A j → S P ⊆ A (j + 1) := by
    rintro ⟨α, hα, hx⟩ ⟨γ, hγ, reduced⟩ z ⟨β, hβ, hz⟩
    rw [← act_mem_siegelSet_iff (γ * α⁻¹), ← mul_smul] at hx hz
    rw [inv_mul_cancel_right] at hx
    refine ⟨_, mul_mem (mul_mem hγ (inv_mem hα)) hβ, ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact mem_siegelSet_mul (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) hx hz reduced (by positivity)
  obtain ⟨γ, hγ, reduced⟩ : y ∈ A (σ (s + 90)) := mono (by simpa) <|
    isPreconnected_connectedComponentIn.subset_of_finite_cover cover mono step
      base_mem_domain base hy
  exact ⟨γ, hγ, siegelSet_mono (by (focus have := (b); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); positivity))) reduced⟩
theorem exists_act_mem_domainNormLE_of_isThick (hy : D.IsThick (σ (s + 100)) y) :
    ∃ γ ∈ Γ, γ • y ∈ D.domainNormLE (σ (s + 140)) := by
  obtain ⟨γ, hγ, reduced⟩ := hΓ.siegelSetCovers hσ hy.mem
  obtain ⟨mem, le⟩ := (hy.act_of_mem_aut γ).mem_domainNormLE_of_mem_siegelSet_one reduced
    ((hΓ.sizeIn hσ).mono (by omega)).rank_le
  exact ⟨γ, hγ, mem, by (focus (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)⟩
theorem exists_norm_act_le {x κ} (thick : D.IsThick (σ (s + 40)) x)
    (near : D.HodgeNormsComparable κ x y) : ∃ γ ∈ Γ, ‖γ • y‖ ≤ σ (s + 200) * κ := by
  obtain ⟨γ, hγ, -, x_le⟩ := hΓ.exists_act_mem_domainNormLE_of_isThick hσ (thick.mono (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))
  refine ⟨γ, hγ, ?_⟩
  calc ‖γ • y‖ ≤ σ (s + 10) * (1 + ‖γ • x‖) * κ :=
        (near.mulVec (isRealAut_coe γ)).norm_right_le_mul_one_add_norm_left (hΓ.sizeIn hσ)
    _ ≤ σ (s + 200) * κ := mul_le_mul_of_nonneg_right (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity)) near.pos.le
end IsSmallQuotient
variable (Γ) [Γ.FiniteIndex]
theorem eventually_isSmallQuotient (σ : GrowthScale) :
    ∀ᶠ s in .atTop, D.IsSmallQuotient Γ (σ s) := by
  filter_upwards [D.eventually_sizeLE σ, σ.eventually_le ‖D.base‖, σ.eventually_le Γ.index]
    with s size base index_le
  exact ⟨⟨size.mono (σ.dim_le_size s), base⟩, mod_cast index_le⟩
theorem eventually_siegelSetCovers (σ : GrowthScale) :
    ∀ᶠ s in .atTop, D.SiegelSetCovers Γ (σ s) := by
  obtain ⟨r, small⟩ := (eventually_isSmallQuotient Γ Size.𝒮).exists
  exact (σ.strictMono.tendsto_atTop.eventually_ge_atTop _).mono
    fun _ ↦ (small.siegelSetCovers Size.absorbs_id).mono
theorem exists_discrLE (D : HermitianDatum n) : ∃ (τ : GrowthScale) (s : ℕ), D.DiscrLE τ s :=
  ⟨.slowest, (D.eventually_discrLE _).exists⟩
end HermitianDatum
end

-- Lib.Abelian.Period.Lemma
section
open Matrix Module NumberField ProfiniteInt Heisenberg AbsoluteValue
theorem Matrix.exists_mulVec_apply_eq_half {κ ι : Type} [Fintype ι]
    {A : Matrix κ ι ℤ} (ne : A ≠ 0) :
    ∃ x k, SiegelSpace.IsTorsionPoint x ∧ (A.map (↑) *ᵥ x) k = 1 / 2 := by
  classical
  obtain ⟨k, j, entry_ne⟩ : ∃ k j, A k j ≠ 0 := by simpa [← Matrix.ext_iff] using ne
  refine ⟨_, k, ⟨Pi.single j (2 * A k j : ℚ)⁻¹, rfl⟩, ?_⟩
  simp [mulVec, dotProduct, Pi.single_apply, apply_ite ((↑) : ℚ → ℝ), entry_ne]
namespace SiegelSpace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {τ τ' : SiegelSpace ι} {M : ℕ} [NeZero M]
  {ψ : Matrix κ (ι ⊕ ι) ℤ} {ε : ℝ} {σ : GrowthScale} {s : ℕ}
theorem hasPeakOverCoset_torusKer {D : ℕ} [NeZero D] {θ} (mem : θ ∈ τ.thetaSpace D) (ne : θ ≠ 0)
    (card : Fintype.card ι ≤ σ.dim s) (entry_le : ∀ i j, |τ.complexStructure i j| ≤ σ s)
    (ψ_le : ∀ k i, |(ψ k i : ℝ)| ≤ σ s) (D_ge : 256 * σ (s + 5) ≤ D) {ξ : ι ⊕ ι → ℝ} {k : κ}
    (half : (ψ.map (↑) *ᵥ ξ) k = 1 / 2) :
    τ.HasPeakOverCoset (NormedField.toAbsoluteValue ℂ) D ψ.torusKer ξ 1 := by
  have D_pos : (0 : ℝ) < D := mod_cast NeZero.pos D
  let ω : ι ⊕ ι → ℤ := Sum.elim (-ψ k ∘ .inr) (ψ k ∘ .inl)
  let v : ι ⊕ ι → ℝ := (ω · / D)
  have v_eq : v = (D : ℝ)⁻¹ • (↑) ∘ ω := funext (by simp [v, div_eq_inv_mul])
  have row (x) : bilinForm (D • -J ι ℤ) x v = (ψ.map (↑) *ᵥ x) k :=
    calc _ = bilinForm (-J ι ℤ) x ((↑) ∘ ω) := by
          simp [v_eq, -nsmul_eq_mul, nsmul_eq_mul _ (_ : ℝ), field]
      _ = _ := by simp [ω, ↓bilinForm_neg_J, mulVec, dotProduct, mul_comm]
  have ω_le : ∀ i, |(ω i : ℝ)| ≤ σ s := by simp [ω, ψ_le]
  have length_le : |(ψ.map (↑) *ᵥ τ.complexStructure *ᵥ (↑) ∘ ω) k| ≤ σ (s + 5) := by
    simp only [mulVec, dotProduct, Function.comp_apply, map_apply]
    (focus open Size in ((try unfold smallPolysOver at *); simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast, ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast, Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]; (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible rw [Real.norm_eq_abs]); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_sum_le_size); (try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible rw [Real.norm_eq_abs]); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible rw [Real.norm_eq_abs]); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg); (with_reducible apply norm_nonneg)))
  have short : bilinForm (D • -J ι ℤ) (τ.complexStructure *ᵥ v) v ≤ 1 / 256 := by
    grw [row, v_eq, mulVec_smul, mulVec_smul, Pi.smul_apply, le_of_abs_le length_le]
    simpa [field, mul_comm] using (Nat.cast_le (α := ℝ)).2 D_ge
  obtain ⟨_, ⟨y, rfl⟩, largest⟩ := ((isPeriodic_norm mem).isCompact_range
    mem.1.continuous.norm).exists_isGreatest (Set.range_nonempty _)
  obtain ⟨c, rfl⟩ : ∃ c, c + ξ = y := add_right_surjective ξ y
  obtain ⟨z, value_ne⟩ := Function.ne_iff.1 ne
  let β := ‖θ (c + ξ)‖ / 2
  have β_pos : 0 < β := half_pos ((norm_pos_iff.2 value_ne).trans_le (largest ⟨z, rfl⟩))
  let f (a : ℂ) := a • torsionTranslation D ω (-J ι ℤ) θ + θ
  have f_mem (a) : f a ∈ τ.thetaSpace D := add_mem (Submodule.smul_mem _ a (torsionTranslation_mem ω mem (by simp))) mem
  obtain ⟨a, large : 3 * β ≤ ‖f a (c + ξ)‖, small⟩ :=
    mem.1.exists_add_twistedTranslate_peak (by simp [-nsmul_eq_mul]) (largest ⟨·, rfl⟩) short
  have small_on (x) (hx : x ∈ ψ.torusKer) : ‖f a (c + x)‖ ≤ β := by
    obtain ⟨n, hn : Int.cast ∘ n = ψ.map Int.cast *ᵥ -x⟩ := neg_mem hx
    have opposite : bilinForm (D • -J ι ℤ) (c + ξ - (c + x)) v = n k + 1 / 2 := by
      rw [row, add_sub_add_left_eq_sub, sub_eq_neg_add, mulVec_add, ← hn, ← half]
      rfl
    exact small _ (n k) opposite
  refine ⟨f a, c, f_mem a, norm_pos_iff.1 (by linarith), Set.forall_mem_image.2 fun x hx => ?_⟩
  suffices Real.exp 1 * ‖f a (c + x)‖ ≤ ‖f a (c + ξ)‖ by
    simpa [canonicalNorm, canonicalLocalHeight_complex, Real.exp_neg, le_inv_mul_iff₀, Real.exp_pos]
  grw [small_on x hx, Real.exp_one_lt_three, large]
section Marking
variable {g : ℂ ≃+* ℂ} {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt} (hu : IsMarking g τ τ' u)
  (four_dvd : 4 ∣ M) {w : AbsoluteValue ℂ ℝ}
include hu four_dvd
theorem IsMarking.exists_canonicalNorm_eq {f' : (ι ⊕ ι → ℝ) → ℂ}
    (hf' : f' ∈ τ'.thetaSpace (M ^ 2)) :
    ∃ f ∈ τ.thetaSpace (M ^ 2), ∀ {z z'}, IsConjugatePoint g τ τ' u z z' →
      τ.canonicalNorm (w.comp g.toRingHom.injective) (M ^ 2) f z =
        τ'.canonicalNorm w (M ^ 2) f' z' := by
  obtain ⟨f, mem, conj⟩ := hu.symm.exists_mem_thetaFunctions (by grind) f' hf'
  refine ⟨f, mem, fun {z z'} hz => ?_⟩
  obtain ⟨a, ne, values⟩ := hz.exists_map_nsmul_eq hu four_dvd
  have value : g (f z) = a * f' z' := by simpa using values 1 f mem f' hf' (conj.symm hu.inv_mul)
  have growth : τ.canonicalLocalHeight (w.comp g.toRingHom.injective) (M • z) =
      Real.log (w a) + τ'.canonicalLocalHeight w (M • z') :=
    hu.canonicalLocalHeight_eq w (by grind) ne values
  simp only [canonicalNorm, Nat.cast_pow, ← QuadraticMap.map_nsmul_eq, growth]
  simp [value, Real.exp_add, Real.exp_log, ne, mul_div_mul_left]
theorem IsMarking.hasPeakOverCoset {Γ Γ' : AddSubgroup (ι ⊕ ι → ℝ)} {x x'}
    (small : τ'.HasPeakOverCoset w (M ^ 2) Γ' x' ε)
    (hΓ : ∀ z ∈ Γ, ∃ z' ∈ Γ', IsConjugatePoint g τ τ' u z z')
    (hx : IsConjugatePoint g τ τ' u x x') :
    τ.HasPeakOverCoset (w.comp g.toRingHom.injective) (M ^ 2) Γ x ε := by
  obtain ⟨f', c', peak⟩ := small
  obtain ⟨f, mem, norm_eq⟩ := hu.exists_canonicalNorm_eq (w := w) four_dvd peak.mem
  obtain ⟨c, hc⟩ := hu.exists_isConjugatePoint_left c'
  have add {z z'} (conj : IsConjugatePoint g τ τ' u z z') :
      IsConjugatePoint g τ τ' u (c + z) (c' + z') := by
    simpa using hc.sub hu (isConjugatePoint_zero.sub hu conj)
  refine ⟨f, c, mem, fun zero => peak.ne_zero ?_, Set.forall_mem_image.2 fun z hz => ?_⟩
  · simpa [canonicalNorm, zero] using (norm_eq (add hx)).symm
  · obtain ⟨z', hz', conj⟩ := hΓ z hz
    rw [norm_eq (add conj), norm_eq (add hx)]
    exact peak.le _ ⟨z', hz', rfl⟩
end Marking
variable (τ) in
def conjugatesIn (G : Subgroup (ℂ ≃+* ℂ)) (Γ : AddSubgroup (ι ⊕ ι → ℝ)) : AddSubgroup (ι ⊕ ι → ℝ) :=
  .ofSub {z | ∀ g ∈ G, ∀ u, IsMarking g τ τ u → u.map (reduce 32) = 1 →
      ∃ z' ∈ Γ, IsConjugatePoint g τ τ u z z'}
    ⟨0, fun _ _ _ _ _ => ⟨0, Γ.zero_mem, isConjugatePoint_zero⟩⟩ fun _ hy _ hz g hg u hu congr =>
      have ⟨_, y_mem, y_conj⟩ := hy g hg u hu congr
      have ⟨_, z_mem, z_conj⟩ := hz g hg u hu congr
      ⟨_, Γ.sub_mem y_mem z_mem, y_conj.sub hu z_conj⟩
variable (card : Fintype.card ι ≤ σ.dim s) (height_le : absLogHeight (τ.thetaNull 4) ≤ σ s)
  (entry_le : ∀ i j, |τ.complexStructure i j| ≤ σ s)
include card height_le entry_le
theorem exists_isProjection_of_conjugates_mem_torusKer (ψ_le : ∀ k i, |(ψ k i : ℝ)| ≤ σ s)
    {G : Subgroup (ℂ ≃+* ℂ)} (le : G ≤ τ.levelStabilizer 32)
    (index : G.index ∈ Set.Icc 1 (σ s)) :
    ∃ p, ∃ N ≤ σ (s + 25), τ.IsProjection p N ∧ ψ * p = N • ψ ∧
      ∀ z ∈ τ.conjugatesIn G ψ.torusKer, τ.CanonicalHeightLE z (1 / σ (s + 30)) →
        z ∈ p.torusKer := by
  set Γ := τ.conjugatesIn G ψ.torusKer
  let M := 256 * σ (s + 5)
  have : NeZero M := ⟨by positivity [σ.one_le (s + 5)]⟩
  have M_le : (256 * σ (s + 5)) ^ 2 ≤ σ (s + 10) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_dim_of_le_add_two (by omega)))
  have margin : absLogHeight (τ.thetaNull 4) + 1 ≤ σ (s + 1) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.one_le_cast _ _)))
  obtain ⟨p, N, N_le, hp, kills, F, degree : arithmeticPlaces.DegreeLE F (σ (s + 7) * σ (s + 1)),
      bounds : ∀ w, τ.localHeightError w 2 ≤ F w ∧ ∀ ξ ε, p.map Int.cast *ᵥ ξ = 0 →
        τ.HasPeakOverCoset w (M ^ 2) Γ ξ ε → σ (s + 15) * ε ≤ F w⟩ :=
    determinant_inequality (hasAlgebraicModuli_of_finiteIndex le index.1) margin card Γ M_le
  refine ⟨p, N, N_le, hp, by_contra fun ne => ?_,
    fun z hz low => kills z hz (low.trans_le (by grw [← σ.one_le_cast (s + 1)]))⟩
  let e := N • 1 - p
  have he : IsComplexTorusHom τ.complexStructure τ.complexStructure e := hp.compl.hom
  replace ne : ψ * e ≠ 0 := by
    rwa [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_ne_zero, ne_comm]
  obtain ⟨x, k, -, half⟩ := exists_mulVec_apply_eq_half ne
  rw [map_mul_intCast, ← mulVec_mulVec] at half
  have base : τ.HasPeakOverCoset (NormedField.toAbsoluteValue ℂ) (M ^ 2) ψ.torusKer
      (e.map (↑) *ᵥ x) 1 :=
    hasPeakOverCoset_torusKer (thetaBasis_mem_thetaFunctions (by grind) 0)
      (τ.thetaBasis_ne_zero 0) card entry_le ψ_le (Nat.le_self_pow two_ne_zero M) half
  have large (g : G) : σ (s + 15) * 1 ≤ F (place (g.1 : ℂ →+* ℂ)) := by
    obtain ⟨u, hu, congr⟩ := le g.2
    obtain ⟨x₀, conj⟩ := hu.exists_isConjugatePoint_left x
    have offset : IsConjugatePoint g.1 τ τ u (e.map (↑) *ᵥ x₀) (e.map (↑) *ᵥ x) :=
      conj.mulVec_of_reduce_eq_one hu hu congr congr he
    exact (bounds _).2 _ 1 (hp.mulVec_compl_mulVec x₀)
      (hu.hasPeakOverCoset (by grind) base (fun z hz => hz g g.2 u hu congr) offset)
  let k := FixedPoints.subfield G ℂ
  obtain ⟨_, degree_le⟩ : NumberField k ∧ Module.finrank ℚ k ≤ σ s := numberField_fixedPoints index
  have share : σ (s + 15) * 1 ≤ Module.finrank ℚ k * (σ (s + 7) * σ (s + 1) : ℝ) :=
    degree.liouville_inequality k G (fun w => localHeightError_nonneg.trans (bounds w).1)
      (.infinite 1) large
  have level_lt : Module.finrank ℚ k * (σ (s + 7) * σ (s + 1)) < σ (s + 15) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.lt_size_succ_of_le_size); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  exact level_lt.not_ge (by simpa [← Nat.cast_le (α := ℝ)] using share)
theorem period_lemma {μ : Type} [Fintype μ] [DecidableEq μ] {τ₀ : SiegelSpace μ}
    (ψ_le : ∀ k i, |(ψ k i : ℝ)| ≤ σ s) (le : τ₀.levelStabilizer 32 ≤ τ.levelStabilizer 32)
    (index : (τ₀.levelStabilizer 32).index ∈ Set.Icc 1 (σ s)) :
    ∃ p, ∃ N ≤ σ (s + 25), τ.IsProjection p N ∧ ψ * p = N • ψ ∧
      ∀ f, IsComplexTorusHom τ₀.complexStructure τ.complexStructure f → ψ * f = 0 → p * f = 0 := by
  obtain ⟨p, N, N_le, hp, fixes, kills⟩ :=
    exists_isProjection_of_conjugates_mem_torusKer card height_le entry_le ψ_le le index
  refine ⟨p, N, N_le, hp, fixes, fun f hf zero => by_contra fun ne => ?_⟩
  obtain ⟨y, i, torsion, half⟩ := exists_mulVec_apply_eq_half ne
  have conjugates : f.map (↑) *ᵥ y ∈ τ.conjugatesIn (τ₀.levelStabilizer 32) ψ.torusKer := by
    intro g ⟨u₀, hu₀, congr₀⟩ u hu congr
    obtain ⟨y', conj⟩ := hu₀.exists_isConjugatePoint y
    exact ⟨f.map (↑) *ᵥ y', mem_torusKer_mul.1 (by simp [zero]),
      conj.mulVec_of_reduce_eq_one hu₀ hu congr₀ congr hf⟩
  obtain ⟨n, integral⟩ : y ∈ (p * f).torusKer := mem_torusKer_mul.2 <|
    kills _ conjugates ((torsion.intMulVec f).canonicalHeightLE.trans_le (by positivity))
  exact absurd (congrArg Int.fract ((congrFun integral i).trans half)) (by norm_num)
end SiegelSpace
end

-- Lib.Abelian.Galois.Action
section
open Matrix ProfiniteInt AlgebraicGeometry
noncomputable section
section
namespace AbelianVariety
end AbelianVariety
open AbelianVariety
variable {K : Type} [Field K] {A : AbelianVariety K} (f : A.FiniteMorphismToProj)
section
variable [Algebra K ℂ] {N : ℕ} [NeZero N]
variable (N) in
def AbelianVariety.torsionPoint : (A.PeriodIndex → ℤ) →+ A.points (algebraMap K ℂ) :=
  A.expRealCoord.comp (.mk' (fun a ↦ (a · / N)) (by simp [add_div, Pi.add_def]))
theorem AbelianVariety.torsionPoint_eq_iff {a b} :
    A.torsionPoint N a = A.torsionPoint N b ↔ ((↑) ∘ a : _ → ZMod N) = (↑) ∘ b := by
  rw [← div_sub_div_mem_intVectors_iff, ← A.ker_expRealCoord, AddMonoidHom.sub_mem_ker_iff]
  exact eq_comm
theorem AbelianVariety.nsmul_eq_zero_iff_exists_eq_torsionPoint {P} : N • P = 0 ↔ ∃ a, P = A.torsionPoint N a := by
  refine ⟨fun killed ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := A.expRealCoord_surjective P
    obtain ⟨a, ha⟩ : N • x ∈ intVectors _ := A.ker_expRealCoord.le ((map_nsmul ..).trans killed)
    refine ⟨a, congrArg A.expRealCoord (funext fun i ↦ ?_)⟩
    simpa [eq_div_iff (NeZero.ne (N : ℝ)), mul_comm] using congrFun ha.symm i
  · rintro ⟨a, rfl⟩
    rw [← map_nsmul, ← map_zero (A.torsionPoint N), torsionPoint_eq_iff]
    exact funext (by simp)
def AbelianVariety.FiniteMorphismToProj.zarhinModel : ZarhinModel A.periodMap.complexStructure f.riemannForm :=
  f.ample.isRiemannForm.nonempty_zarhinModel.some
theorem ZarhinModel.incl_sub_mem_iff {E} (Z : ZarhinModel A.periodMap.complexStructure E)
    {x y} : Z.incl.map (↑) *ᵥ x - Z.incl.map (↑) *ᵥ y ∈ intVectors _ ↔
      A.expRealCoord x = A.expRealCoord y := by
  rw [← AddMonoidHom.sub_mem_ker_iff, ker_expRealCoord, ← mulVec_sub]
  refine ⟨fun period => ?_, mulVec_mem_intVectors _⟩
  simpa only [Z.proj_mulVec_incl_mulVec] using mulVec_mem_intVectors Z.proj period
end
section
variable {i : Algebra K ℂ} [i' : Algebra K ℂ] {σ : ℂ ≃+* ℂ}
  (hσ : (σ : ℂ →+* ℂ).comp i.algebraMap = algebraMap K ℂ)
theorem AbelianVariety.FiniteMorphismToProj.proportional_comp ⦃y y'⦄
    (image : A.pointsMap _ hσ (letI := i; A.expRealCoord y) = A.expRealCoord y') :
    Proportional (f.theta y') (σ ∘ letI := i; f.theta y) :=
  have conjugate : Proportional (f.coord (A.expRealCoord y'))
      (σ ∘ f.coord (letI := i; A.expRealCoord y)) :=
    image ▸ f.proportional_coord_pointsMap hσ _
  (f.lifts y').symm.trans (conjugate.trans ((letI := i; f.lifts y).map σ))
open SiegelSpace
variable {μ : Type} [Fintype μ] [DecidableEq μ] {τ τ' : SiegelSpace μ}
    {v : Matrix (μ ⊕ μ) (μ ⊕ μ) ProfiniteInt}
  (hv : IsMarking σ τ τ' v)
include hv in
theorem AbelianVariety.exists_isComplexTorusHom_conjugate {φ}
    (hφ : IsComplexTorusHom τ.complexStructure (letI := i; A.periodMap.complexStructure) φ) :
    ∃ φ', IsComplexTorusHom τ'.complexStructure A.periodMap.complexStructure φ' ∧
      ∀ ⦃x x'⦄, IsConjugatePoint σ τ τ' v x x' →
        A.pointsMap _ hσ (letI := i; A.expRealCoord (φ.map (↑) *ᵥ x)) =
          A.expRealCoord (φ'.map (↑) *ᵥ x') := by
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  have moves (w) (same : ∀ t : ℝ, Proportional (f.theta 0) (f.theta (t • w))) : w = 0 :=
    f.eq_zero_of_line_subset_fibre w fun t ↦
      ((f.lifts 0).trans (same t)).trans (f.lifts _).symm
  let exp (i : Algebra K ℂ) :=
    QuotientAddGroup.liftEquiv _ A.expRealCoord_surjective A.ker_expRealCoord.symm
  let s := (exp i').symm.toAddMonoidHom.comp ((A.pointsMap _ hσ).comp (exp i).toAddMonoidHom)
  have s_eq {y y' : _ → ℝ} : s y = y' ↔
      A.pointsMap _ hσ (letI := i; A.expRealCoord y) = A.expRealCoord y' :=
    (exp i').symm_apply_eq
  obtain ⟨φ', hφ', image⟩ :=
    hv.exists_isComplexTorusHom_conjugate_of_proportional (letI := i; f.ample)
    f.ample moves s (fun _ _ image ↦ f.proportional_comp hσ (s_eq.1 image)) hφ
  exact ⟨φ', hφ', fun _ _ conj ↦ s_eq.1 (image conj)⟩
end
variable [Algebra K ℂ]
section Descent
variable {k : Type} [Field k] [Algebra K k] [Algebra k ℂ] [IsScalarTower K k ℂ]
  {P : A.points (algebraMap K ℂ)}
theorem AbelianVariety.smul_eq_self_iff {σ : Gal(ℂ/k)} : σ • P = P ↔
    ∀ U, IsAffineOpen U → PointMem P U → ∀ s, σ (pointValue P U s) = pointValue P U s := by
  refine ⟨fun fixed U _ mem s ↦ ?_, fun fixed ↦ ?_⟩
  · exact (pointValue_mapPoints mem _ s).symm.trans (congrArg (pointValue · U s) fixed)
  · obtain ⟨U, hU, mem⟩ := P.exists_isAffineOpen_pointMem
    exact points_ext hU (mem.pointsMap ..) mem fun s ↦
      (pointValue_mapPoints mem _ s).trans (fixed U hU mem s)
theorem AbelianVariety.mem_range_mapPoints_iff : P ∈ (A.mapPoints (IsScalarTower.toAlgHom K k ℂ)).range ↔
    ∀ σ : Gal(ℂ/k), σ • P = P := by
  constructor
  · rintro ⟨Q, rfl⟩ σ
    exact (A.mapPoints_mapPoints ..).trans (congrArg (A.mapPoints · Q) (AlgHom.ext σ.commutes))
  · exact fun fixed ↦ A.mem_range_mapPoints _ fun U hU mem s ↦
      IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv fun σ ↦
        smul_eq_self_iff.1 (fixed σ) U hU mem s
end Descent
theorem AbelianVariety.smul_mapPoints_eq_self_iff {k : Type} [Field k] [Algebra K k] (e : k →ₐ[K] ℂ)
    (γ : k →ₐ[K] k) {σ : Gal(ℂ/K)} (comm : ∀ z, σ (e z) = e (γ z)) {P} :
    σ • A.mapPoints e P = A.mapPoints e P ↔ A.mapPoints γ P = P := by
  have acts : σ • A.mapPoints e P = A.mapPoints e (A.mapPoints γ P) := by
    rw [mapPoints_mapPoints, ← show σ.toAlgHom.comp e = e.comp γ from AlgHom.ext comm]
    exact A.mapPoints_mapPoints ..
  rw [acts, (A.mapPoints_injective e).eq_iff]
variable {N : ℕ} [NeZero N] {P : A.points (algebraMap K ℂ)} {σ : Gal(ℂ/K)}
variable (A N) in
theorem AbelianVariety.encard_setOf_nsmul_eq_zero_le :
    {P : A.points (algebraMap K ℂ) | N • P = 0}.encard ≤ N ^ (2 * A.dim) := by
  choose! a eq using fun P ↦ (A.nsmul_eq_zero_iff_exists_eq_torsionPoint (N := N) (P := P)).1
  calc _ ≤ (Set.univ : Set (A.PeriodIndex → ZMod N)).encard :=
        Set.encard_le_encard_of_injOn (f := fun P ↦ (↑) ∘ a P)
          (Set.mapsTo_univ ..) fun P hP Q hQ same ↦ by
          rw [eq P hP, eq Q hQ, A.torsionPoint_eq_iff.2 same]
    _ = _ := by simp [two_mul, -Nat.cast_add]
variable (σ) in
theorem AbelianVariety.exists_smul_torsionPoint_eq_iff : ∃ U : Matrix A.PeriodIndex A.PeriodIndex ProfiniteInt,
    ∀ (N : ℕ) [NeZero N] a a',
      σ • A.torsionPoint N a = A.torsionPoint N a' ↔ MulVecModEq N U a a' := by
  have matrix (N : ℕ+) : ∃ C, ∀ a, σ • A.torsionPoint N a = A.torsionPoint N (C *ᵥ a) := by
    have column (k) : ∃ c, σ • A.torsionPoint N (Pi.single k 1) = A.torsionPoint N c :=
      nsmul_eq_zero_iff_exists_eq_torsionPoint.1 <| by
        rw [smul_comm, nsmul_eq_zero_iff_exists_eq_torsionPoint.2 ⟨_, rfl⟩, smul_zero]
    choose c image using column
    have maps_eq : (DistribSMul.toAddMonoidHom _ σ).comp (A.torsionPoint N) =
        (A.torsionPoint N).comp (of c)ᵀ.mulVecLin.toAddMonoidHom := by
      ext k
      simpa using! image k
    exact ⟨_, DFunLike.congr_fun maps_eq⟩
  choose C value using matrix
  obtain ⟨U, cluster⟩ := exists_clusterPt_map_reduce fun N ↦ (C N).map (↑)
  refine ⟨U, fun N _ a a' ↦ ?_⟩
  obtain ⟨N', ⟨m, eq : _ = N * m⟩, near : ((C N').map (↑)).map (reduce N) = U.map (reduce N)⟩ :=
    cluster N
  have hm : m ≠ 0 := right_ne_zero_of_mul (eq.symm.trans_ne N'.ne_zero)
  have multiple (b) : A.torsionPoint N b = A.torsionPoint N' (m • b) :=
    congrArg A.expRealCoord (funext fun _ ↦ by simp [eq, field])
  have image : σ • A.torsionPoint N a = A.torsionPoint N (C N' *ᵥ a) := by
    rw [multiple, value, mulVec_smul, multiple]
  rw [image, torsionPoint_eq_iff, MulVecModEq, ← near, mulVecModEq_map_intCast]
def AbelianVariety.tateRepresentation : Gal(ℂ/K) →* Matrix A.PeriodIndex A.PeriodIndex ProfiniteInt :=
  let ρ (σ) := (A.exists_smul_torsionPoint_eq_iff σ).choose
  have image (σ) (N : ℕ) [NeZero N] {a a'} :
      σ • A.torsionPoint N a = A.torsionPoint N a' ↔ MulVecModEq N (ρ σ) a a' :=
    (A.exists_smul_torsionPoint_eq_iff σ).choose_spec N a a'
  { toFun := ρ
    map_one' := ext_map_reduce fun N _ ↦ ZMod.ext_iff_mulVec_intCast.2 fun a ↦ by simp [← image]
    map_mul' σ σ' := ext_map_reduce fun N _ ↦ ZMod.ext_iff_mulVec_intCast.2 fun a ↦ by
      obtain ⟨a', first⟩ := exists_mulVecModEq N (ρ σ') a
      obtain ⟨a'', second⟩ := exists_mulVecModEq N (ρ σ) a'
      have product : MulVecModEq N (ρ σ * ρ σ') a a'' := first.mul_iff.2 second
      rw [product, ← MulVecModEq, ← image, mul_smul, (image σ' N).2 first, (image σ N).2 second] }
theorem AbelianVariety.smul_torsionPoint_eq_iff {a a'} :
    σ • A.torsionPoint N a = A.torsionPoint N a' ↔ MulVecModEq N (A.tateRepresentation σ) a a' :=
  (A.exists_smul_torsionPoint_eq_iff σ).choose_spec N a a'
open SiegelSpace in
theorem AbelianVariety.tateRepresentation_mul_eq_mul {μ : Type} [Fintype μ] [DecidableEq μ] {τ τ' : SiegelSpace μ}
    {v} (hv : IsMarking σ.toRingEquiv τ τ' v) {φ φ' : Matrix A.PeriodIndex (μ ⊕ μ) ℤ}
    (image : ∀ ⦃x x'⦄, IsConjugatePoint σ.toRingEquiv τ τ' v x x' →
      σ • A.expRealCoord (φ.map (↑) *ᵥ x) = A.expRealCoord (φ'.map (↑) *ᵥ x')) :
    A.tateRepresentation σ * φ.map (Int.cast : ℤ → ProfiniteInt) =
      φ'.map (Int.cast : ℤ → ProfiniteInt) * v :=
  mul_eq_mul_iff_forall_mulVecModEq.2 fun N _ a a' lifts ↦
    A.smul_torsionPoint_eq_iff.1 <| by
      simpa only [map_intCast_mulVec_div] using! image (hv.isConjugatePoint_div_iff.2 lifts)
variable (A N) in
def AbelianVariety.torsionField : IntermediateField K ℂ :=
  .fixedField (fixingSubgroup _ {P : A.points (algebraMap K ℂ) | N • P = 0})
omit [NeZero N] in
theorem AbelianVariety.pointValue_mem_torsionField (hP : N • P = 0) {U} (hU : IsAffineOpen U) (mem : PointMem P U)
    (s) : pointValue P U s ∈ A.torsionField N :=
  fun ⟨_, points⟩ ↦ smul_eq_self_iff.1 (points ⟨P, hP⟩) U hU mem s
omit [NeZero N] in
theorem AbelianVariety.mem_fixingSubgroup_torsionField : σ ∈ (A.torsionField N).fixingSubgroup ↔
    ∀ P : A.points (algebraMap K ℂ), N • P = 0 → σ • P = P := by
  refine ⟨fun fixes P hP ↦ ?_, fun points z ↦ z.2 ⟨σ, fun P ↦ points _ P.2⟩⟩
  exact smul_eq_self_iff.2 fun U hU mem s ↦ fixes ⟨_, pointValue_mem_torsionField hP hU mem s⟩
omit [NeZero N] in
theorem AbelianVariety.torsionField_le {L : IntermediateField K ℂ} (fixes : ∀ σ ∈ L.fixingSubgroup,
    ∀ P : A.points (algebraMap K ℂ), N • P = 0 → σ • P = P) : A.torsionField N ≤ L := by
  intro z hz
  obtain ⟨y, rfl⟩ := IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv (F := L)
    fun g ↦ hz ⟨g.restrictScalars K, fun P ↦ fixes (g.restrictScalars K) g.commutes _ P.2⟩
  exact y.2
theorem AbelianVariety.mem_fixingSubgroup_torsionField_iff :
    σ ∈ (A.torsionField N).fixingSubgroup ↔ (A.tateRepresentation σ).map (reduce N) = 1 := by
  simp only [mem_fixingSubgroup_torsionField, nsmul_eq_zero_iff_exists_eq_torsionPoint,
    forall_exists_index, forall_eq_apply_imp_iff, smul_torsionPoint_eq_iff,
    ZMod.ext_iff_mulVec_intCast, one_mulVec]
theorem AbelianVariety.torsionField_mono {M N : ℕ} (dvd : M ∣ N) : A.torsionField M ≤ A.torsionField N := by
  obtain ⟨c, rfl⟩ := dvd
  exact IntermediateField.fixedField_le
    (fixingSubgroup_antitone _ _ fun P ↦ by simp +contextual [mul_nsmul])
end
end
end
