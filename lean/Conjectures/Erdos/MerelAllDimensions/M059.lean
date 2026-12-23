import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M057

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.WittVanishing.Atlas.Basic
section
abbrev sourceTypeUp1091.{u} {α : Sort u} (_ : α) : Sort u := α
open MvPolynomial WittJet NumberField Size
open WittVector (ghostComponent)
noncomputable section
namespace WittVanishing
structure ChartFamily (A : Type) [CommRing A] (η : Type) where
  (ChartIndex CoordIndex : Type)
  [fintypeChartIndex : Fintype ChartIndex]
  [fintypeCoordIndex : Fintype CoordIndex]
  coord : ChartIndex → CoordIndex → MvPolynomial η A
  coordWeight : CoordIndex → ℝ
  multiplier : ChartIndex → MvPolynomial η A
  γ : ℝ
structure Atlas (A : Type) [CommRing A] (ι δ : Type) where
  J : Type
  [fintypeFamilyIndex : Fintype J]
  den : δ → MvPolynomial ι A
  chartFamily : J → ChartFamily A (ι ⊕ δ)
instance srcUp10911 : sourceTypeUp1091 (@ChartFamily.fintypeChartIndex) := @ChartFamily.fintypeChartIndex
instance srcUp10912 : sourceTypeUp1091 (@ChartFamily.fintypeCoordIndex) := @ChartFamily.fintypeCoordIndex
instance srcUp10913 : sourceTypeUp1091 (@Atlas.fintypeFamilyIndex) := @Atlas.fintypeFamilyIndex
variable {A : Type} [CommRing A] {η ι δ : Type} {F : Type} [Field F] [NumberField F]
  {R : OrderWithModulus F} {n s k Y : ℕ} {H H' g g' : ℝ}
namespace ChartFamily
variable (ρ : ChartFamily A η) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
  [Algebra (AlgebraicClosure (ZMod p)) S] (σ : A →+* WittVector p (AlgebraicClosure (ZMod p))) (x : η → WittVector p S)
  (v : Valuation S NNReal) (G : S)
variable (n k) in
def ClearsPoles : Prop :=
  ∀ chart : ρ.ChartIndex, ∀ α ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
    (∀ i, v.WittSizeLE (AlgebraicClosure (ZMod p)) n (α * ρ.coordWeight i + r)
      (eval₂ (baseChange S σ) x (ρ.coord chart i))) →
      ghostComponent (n - 1) (eval₂ (baseChange S σ) x (ρ.multiplier chart)) * G ∈
        v.ball (AlgebraicClosure (ZMod p)) ((α * ρ.γ + k * r) * p ^ (n - 1))
variable {ρ σ x v G} in
theorem ClearsPoles.of_pos (clears : ∀ f, ∀ α ≥ 0, ∀ r > 0,
    (∀ i, v.WittSizeLE (AlgebraicClosure (ZMod p)) n (α * ρ.coordWeight i + r)
      (eval₂ (baseChange S σ) x (ρ.coord f i))) →
      ghostComponent (n - 1) (eval₂ (baseChange S σ) x (ρ.multiplier f)) * G ∈
        v.ball (AlgebraicClosure (ZMod p)) ((α * ρ.γ + k * r) * p ^ (n - 1))) : ρ.ClearsPoles n k σ x v G := by
  intro f α hα r hr le
  let bound (r : ℝ) := Real.exp ((α * ρ.γ + k * r) * p ^ (n - 1))
  have larger (r') (lt : r < r') : v _ ≤ bound r' :=
    clears f α hα r' (hr.trans_lt lt) fun i ↦ (le i).mono (by gcongr)
  exact le_on_closure (s := .Ioi r) larger continuousOn_const (by fun_prop) (by simp)
end ChartFamily
namespace Atlas
variable (𝒜 : Atlas A ι δ)
def IsPoint {B : Type*} [CommRing B] (σ : A →+* B) (x : ι ⊕ δ → B) : Prop :=
  ∀ j, eval₂ σ (x ∘ Sum.inl) (𝒜.den j) * x (Sum.inr j) = 1
variable (n s k) in
structure VanishingChain where
  p : ℕ
  [prime : Fact p.Prime]
  S : Type
  [commRing : CommRing S]
  [algebra : Algebra (AlgebraicClosure (ZMod p)) S]
  σ : A →+* WittVector p (AlgebraicClosure (ZMod p))
  x : ι ⊕ δ → WittVector p S
  isPoint : 𝒜.IsPoint (baseChange S σ) x
  T : ℕ → Set (BoundedValuation n x)
  π : S →ₐ[(AlgebraicClosure (ZMod p))] (AlgebraicClosure (ZMod p))
  cleared : ∀ j a, ∀ G ∈ valuesDegreeLE n k x,
    (∀ V ∈ T a, (𝒜.chartFamily j).ClearsPoles n k σ x V.v G) →
      (∀ V ∈ T (a + 1), G ∈ V.decayGE k) ∧ (a < s → π G = 0)
instance srcUp10914 : sourceTypeUp1091 (@VanishingChain.prime) := @VanishingChain.prime
instance srcUp10915 : sourceTypeUp1091 (@VanishingChain.commRing) := @VanishingChain.commRing
instance srcUp10916 : sourceTypeUp1091 (@VanishingChain.algebra) := @VanishingChain.algebra
instance (𝒯 : 𝒜.VanishingChain n s k) : CharP 𝒯.S 𝒯.p :=
  charP_of_injective_algebraMap (Function.LeftInverse.injective 𝒯.π.commutes) 𝒯.p
variable {𝒜} in
abbrev VanishingChain.value (𝒯 : 𝒜.VanishingChain n s k) :
    MvPolynomial (ι ⊕ δ) A → WittVector 𝒯.p 𝒯.S :=
  eval₂ (baseChange 𝒯.S 𝒯.σ) 𝒯.x
variable {𝒜} in
def VanishingChain.pullback {ι' δ' : Type} {𝒜' : Atlas A ι' δ'} {k' : ℕ}
    (𝒯 : 𝒜'.VanishingChain n s k') {f : ι → ι'} {g : δ → δ'}
    (den_eq : ∀ j, 𝒜'.den (g j) = rename f (𝒜.den j))
    (cleared : ∀ j a, ∀ G ∈ valuesDegreeLE n k 𝒯.x,
      (∀ V ∈ 𝒯.T a, (𝒜.chartFamily j).ClearsPoles n k 𝒯.σ (𝒯.x ∘ Sum.map f g) V.v G) →
        (∀ V ∈ 𝒯.T (a + 1), G ∈ V.decayGE k) ∧ (a < s → 𝒯.π G = 0)) : 𝒜.VanishingChain n s k :=
  { 𝒯 with
    x := 𝒯.x ∘ Sum.map f g
    isPoint j := by simpa [den_eq, eval₂_rename] using! 𝒯.isPoint (g j)
    T a := (𝒯.T a).image fun V ↦ { V with le _ := V.le _ }
    cleared j a G hG := by
      simpa only [Set.forall_mem_image] using cleared j a G (valuesWeightLE_comp_le _ hG) }
open Fintype in
def width [Fintype ι] [Fintype δ] : ℕ :=
  card δ + card ι + card 𝒜.J + 2 +
    ∑ j, card (𝒜.chartFamily j).ChartIndex * (card (𝒜.chartFamily j).CoordIndex + 2)
variable (Y) in
structure SizeLE (C : Set A) : Prop where
  den : ∀ j, 𝒜.den j ∈ smallPolysOver Y C ι
  coord : ∀ j f i, (𝒜.chartFamily j).coord f i ∈ smallPolysOver Y C (ι ⊕ δ)
  mult : ∀ j f, (𝒜.chartFamily j).multiplier f ∈ smallPolysOver Y C (ι ⊕ δ)
theorem SizeLE.mono {𝒜 : Atlas A ι δ} {C : Set A} {Y Y' : ℕ} (size : 𝒜.SizeLE Y C) (hY : Y ≤ Y') :
    𝒜.SizeLE Y' C where
  den j := smallPolysOver_mono hY le_rfl (size.den j)
  coord j c i := smallPolysOver_mono hY le_rfl (size.coord j c i)
  mult j c := smallPolysOver_mono hY le_rfl (size.mult j c)
variable (R H g) in
structure HasLargeMultipliers (𝒜 : Atlas (𝓞 F) ι δ) (x : ι ⊕ δ → F) : Prop where
  isPoint : 𝒜.IsPoint (algebraMap (𝓞 F) F) x
  height_le : ∀ l, absLogHeight₁ (x (.inl l)) ≤ H
  abs_coordWeight_le : ∀ j i, |(𝒜.chartFamily j).coordWeight i| ≤ H
  abs_γ_le : ∀ j, |(𝒜.chartFamily j).γ| ≤ H
  exists_chart : ∀ j, let ρ := 𝒜.chartFamily j
    ∃ chart : Place F → ρ.ChartIndex,
      (∀ v i, R.IsNear (ρ.coordWeight i) (aeval x (ρ.coord (chart v) i)) v) ∧
      (∀ v, aeval x (ρ.multiplier (chart v)) ≠ 0) ∧
      ρ.γ + g ≤ placeAverage fun v ↦ Real.log (v.abs (aeval x (ρ.multiplier (chart v))))
theorem HasLargeMultipliers.mono {𝒜 : Atlas (𝓞 F) ι δ} {x : ι ⊕ δ → F}
    (large : 𝒜.HasLargeMultipliers R H g x) (hH : H ≤ H')
    (hg : g' ≤ g) : 𝒜.HasLargeMultipliers R H' g' x where
  isPoint := large.isPoint
  height_le l := (large.height_le l).trans hH
  abs_coordWeight_le j i := (large.abs_coordWeight_le j i).trans hH
  abs_γ_le j := (large.abs_γ_le j).trans hH
  exists_chart j := (large.exists_chart j).imp fun _ ⟨near, ne_zero, le_mean⟩ ↦
    ⟨near, ne_zero, le_mean.trans' (by gcongr)⟩
end Atlas
theorem eval₂_det_X {B μ : Type} [CommRing B] [Fintype μ] [DecidableEq μ] (φ : A →+* B) (x : ι → B)
    (e : μ → μ → ι) :
    eval₂ φ x (Matrix.of fun a b ↦ X (e a b)).det = (Matrix.of fun a b ↦ x (e a b)).det :=
  ((eval₂Hom φ x).map_det _).trans (congrArg Matrix.det (Matrix.ext fun _ _ ↦ eval₂_X ..))
variable (i : ι) (j : δ) (b : Bool) (e : ℤ)
variable (A) in
def unitVarPow : MvPolynomial (ι ⊕ δ) A :=
  bif b then X (.inl i) ^ e.toNat * X (.inr j) ^ (-e).toNat else 1
variable {i j}
theorem eval₂_unitVarPow {B : Type} [CommRing B] (φ : A →+* B) {x : ι ⊕ δ → B} (u : Bˣ)
    (hi : x (.inl i) = u) (hj : x (.inr j) = u⁻¹.val) :
    eval₂ φ x (unitVarPow A i j b e) = ((bif b then u else 1) ^ e).val := by
  obtain ⟨m, rfl | rfl⟩ := e.eq_nat_or_neg <;> cases b <;> simp [unitVarPow, hi, hj, ← inv_pow]
variable {e} in
theorem unitVarPow_mem_smallPolysOver {C : Set A} (le : e.natAbs ≤ Y) :
    unitVarPow A i j b e ∈ smallPolysOver Y C _ := by
  cases b
  · exact one_mem_smallPolyValues
  · exact smallPolysOver_mono (by omega) subset_rfl <|
      mul_mem_smallPolyValues_add (X_pow_mem_smallPolysOver ..) (X_pow_mem_smallPolysOver ..)
end WittVanishing
end
end

-- New.WittVanishing.OneDenominator.Defs
section
abbrev sourceTypeUp1142.{u} {α : Sort u} (_ : α) : Sort u := α
open MvPolynomial WittJet NumberField Size
noncomputable section
namespace WittVanishing
section
variable {A B η δ : Type} [CommRing A] [CommRing B] {m : ℕ} {den : δ → MvPolynomial η A}
  {I : Finset δ}
variable (m den) in
def homogenizedDen (o : Option η) (I : Finset δ) : MvPolynomial (Option η) A :=
  X o * homogenize none some m (∏ i ∈ I, den i)
variable {C : Set A} (mem : ∏ i ∈ I, den i ∈ smallPolysOver m C η)
include mem
theorem homogenizedDen_mem (o) : homogenizedDen m den o I ∈ smallPolysOver (1 + 2 * m) C _ :=
  mul_mem_smallPolyValues_add (X_mem_smallPolysOver o) (homogenize_mem_smallPolysOver mem _ _)
theorem eval₂_homogenizedDen (σ : A →+* B) {Γ : Option η → B} {x : η → B}
    (hΓ : ∀ l, Γ (some l) = x l * Γ none) (o) :
    eval₂ σ Γ (homogenizedDen m den o I) = Γ o * (Γ none ^ m * ∏ i ∈ I, eval₂ σ x (den i)) := by
  rw [homogenizedDen, eval₂_mul, eval₂_X, ← eval₂_prod,
    eval₂_homogenize (totalDegree_le_of_mem_smallPolysOver mem) σ hΓ]
end
variable {F ι : Type} [Field F]
variable (F ι) in
structure PolynomialSystem (n s k : ℕ) where
  denomExponent : ι → ℕ
  u : ι
  (PointIndex DenIndex : Type)
  [fintypeDenIndex : Fintype DenIndex]
  proj : Option PointIndex → ι
  den : DenIndex → MvPolynomial PointIndex (𝓞 F)
  denDegree : ℕ
  relation : ι → MvPolynomial ((ι ⊕ PointIndex) ⊕ DenIndex) (𝓞 F)
  denomExponent_pos : ∀ l, 0 < denomExponent l
  denomExponent_u : denomExponent u = 1
  denomExponent_proj : ∀ o, denomExponent (proj o) = denomExponent (proj none)
  /-- Bound on the weighted sum of denominator exponents. -/ add_le : ∀ l, denomExponent l + (1 + denDegree) * denomExponent (proj none) ≤ k
instance srcUp11421 : sourceTypeUp1142 (@PolynomialSystem.fintypeDenIndex) := @PolynomialSystem.fintypeDenIndex
namespace PolynomialSystem
variable {n s k : ℕ} (D : PolynomialSystem F ι n s k)
abbrev Entry : Type := (ι ⊕ D.PointIndex) ⊕ D.DenIndex
abbrev denWeight : ℕ := (1 + D.denDegree) * D.denomExponent (D.proj none)
theorem denWeight_lt : D.denWeight < k := by lia [D.add_le D.u, D.denomExponent_u]
include D in
theorem k_pos : 0 < k := D.denWeight_lt.pos
variable [NumberField F] [Fintype ι]
abbrev atlas : Atlas (𝓞 F) (ι ⊕ D.PointIndex) D.DenIndex where
  J := Unit
  den i := rename .inr (D.den i)
  chartFamily _ :=
    { ChartIndex := Unit
      CoordIndex := ι
      coord _ l := X (.inl (.inl l))
      coordWeight l := D.denomExponent l + n
      multiplier _ := X (.inl (.inl D.u)) ^ k
      γ := k - 1 }
def HasVanishingChain (N : ℕ) : Prop :=
  ∃ 𝒯 : D.atlas.VanishingChain n s k, N < 𝒯.p ∧ ∀ l i, ∀ V ∈ 𝒯.T i,
    V.v.WittSizeLE (AlgebraicClosure (ZMod 𝒯.p)) n (-(k * V.bound)) (𝒯.value (D.relation l))
structure IsSolution (R : Subring (𝓞 F)) (t : ℕ) (Λ : ℝ) (M : 𝓞 F) (y : ι → 𝓞 F)
    (z : D.Entry → F) : Prop where
  den_mem : ∀ I, ∏ i ∈ I, D.den i ∈ smallPolysOver D.denDegree (R.logHouseBall Λ) _
  relation_mem : ∀ l, D.relation l ∈ smallPolysOver k (R.logHouseBall Λ) _
  mem : ∀ l, y l ∈ R.logHouseBall (D.denomExponent l * Real.log t + 1)
  isPoint : D.atlas.IsPoint (algebraMap _ F) z
  apply_inl : ∀ l, z (.inl (.inl l)) = y l
  apply_proj : ∀ l, y (D.proj (some l)) = z (.inl (.inr l)) * y (D.proj none)
  eval_den : eval (y ∘ D.proj) (homogenizedDen D.denDegree D.den none .univ) = M
  aeval_relation : ∀ l, aeval z (D.relation l) = 0
  apply_u : y D.u = t
theorem IsSolution.mono {D : PolynomialSystem F ι n s k} {R t Λ Λ' M y z}
    (h : D.IsSolution R t Λ M y z) (le : Λ ≤ Λ') : D.IsSolution R t Λ' M y z :=
  { h with
    den_mem I := smallPolysOver_mono le_rfl (R.logHouseBall_mono le) (h.den_mem I)
    relation_mem l := smallPolysOver_mono le_rfl (R.logHouseBall_mono le) (h.relation_mem l) }
end PolynomialSystem
variable [NumberField F] (R : Subring (𝓞 F)) (a s n k : ℕ) (Λ : ℝ)
def HasVanishing (M : 𝓞 F) (t : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (D : PolynomialSystem F ι n s k), Fintype.card ι ≤ a →
    ∀ y z, D.IsSolution R t Λ M y z → ∀ N, D.HasVanishingChain N
end WittVanishing
end
end

-- New.WittVanishing.CriticalValue.ShortRelations
section
open NumberField Module Finset MvPolynomial SetLike
noncomputable section
namespace WittVanishing.IntegerVarPolynomial
variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)} {Y : ℝ} {j k k' n n' : ℕ}
  {Θ Θ' Γ : IntegerVarPolynomial F}
def shortRelationSpan (S : Finset (𝓞 F)) (Y : ℝ) (n k : ℕ) : Submodule ℚ (IntegerVarPolynomial F) :=
  .span ℚ {c | IsShort ℤ S Y k c ∧ c ∈ vanishingIdealAt ^ n}
theorem shortRelationSpan_mono (hY : 1 ≤ Y) (hn : n' ≤ n) (hk : k ≤ k') :
    shortRelationSpan S Y n k ≤ shortRelationSpan S Y n' k' :=
  Submodule.span_mono fun _ ⟨short, vanishes⟩ =>
    ⟨short.mono hY hk, Ideal.pow_le_pow_right hn vanishes⟩
theorem mul_mem_shortRelationSpan (h : Θ ∈ shortRelationSpan S Y n k)
    (h' : Θ' ∈ shortRelationSpan S Y n' k') :
    Θ * Θ' ∈ shortRelationSpan S Y (n + n') (k + k') := by
  refine ((Submodule.span_mul_span ..).trans_le (Submodule.span_mono ?_))
    (Submodule.mul_mem_mul h h')
  rintro _ ⟨c, ⟨short, vanishes⟩, c', ⟨short', vanishes'⟩, rfl⟩
  exact ⟨short.mul short',
    (pow_add vanishingIdealAt n n').ge (Ideal.mul_mem_mul vanishes vanishes')⟩
omit [NumberField F] in
theorem taylor_mem_ofDegreeLE (hΘ : Θ ∈ ofDegreeLE F S j) : taylor (↑) Θ ∈ ofDegreeLE F S j :=
  map_mem_of_mem_ofDegreeLE (taylor _).toAlgHom (fun _ _ le _ h => ofDegreeLE_mono h le)
    (fun x hx => by simpa using add_mem (X_mem_ofDegreeLE hx) (C_mem_ofDegreeLE (x : F))) hΘ
theorem exists_near_of_mem_shortRelationSpan (hY : 0 ≤ Y) (hΘ : Θ ∈ shortRelationSpan S Y n k) :
    ∃ c ∈ ofDegreeLE ℤ S k,
      c ∈ vanishingIdealAt ^ n ∧ houseNorm (Θ - c) ≤ (#S + 1) ^ k * Y ^ k := by
  have le : shortRelationSpan S Y n k ≤ ofDegreeLE ℚ S k :=
    Submodule.span_le.2 fun c hc => mem_ofDegreeLE_of_tower ℚ hc.1.mem
  unfold shortRelationSpan at le
  have := Submodule.finiteDimensional_of_le le
  obtain ⟨θ, card_le, hθ, rfl⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.1 hΘ
  have error_le (v) (hv : v ∈ θ.support) : houseNorm (θ v • v - ⌊θ v⌋ • v) ≤ Y ^ k := by
    have fract_le : house (algebraMap ℚ F (Int.fract (θ v))) ≤ 1 := by
      simp [house_le_iff_forall_embedding, Int.abs_fract, (Int.fract_lt_one _).le]
    grw [← Int.cast_smul_eq_zsmul ℚ, ← sub_smul, houseNorm_smul_le, Int.self_sub_floor, fract_le,
      one_mul, (hθ hv).1.norm_le]
  refine ⟨∑ v ∈ θ.support, ⌊θ v⌋ • v, sum_mem fun v hv => zsmul_mem (hθ hv).1.mem _,
    sum_mem fun v hv => zsmul_mem (hθ hv).2 _, ?_⟩
  grw [Finsupp.sum, ← sum_sub_distrib, map_sum_le_sum, sum_le_card_nsmul _ _ _ error_le,
    nsmul_eq_mul, card_le, Submodule.finrank_mono le, finrank_ofDegreeLE_le]
  simp
variable (large : BoundsDegreeDiscr F Y) (hS : ∀ x ∈ S, house (x : F) ≤ Y)
  (separates : SeparatesConjugates Γ) (Γ_short : IsShort (𝓞 F) S Y k (Γ ^ n))
include large hS separates Γ_short
theorem trace_mul_mem_shortRelationSpan (vanishes : Θ ∈ vanishingIdealAt ^ n)
    (hΘ : Θ ∈ ofDegreeLE F S j) : trace (Θ * Γ ^ n) ∈ shortRelationSpan S Y n (2 * j + k + 2) := by
  let P := taylor (↑) Θ
  have support : P.support ⊆ exponents S j := (mem_ofDegreeLE.1 (taylor_mem_ofDegreeLE hΘ)).1
  have order (m) (lt : m.degree < n) : m ∉ P.support :=
    notMem_support_iff.2 (mem_ker_eval_pow_iff.1 vanishes m lt)
  obtain ⟨b, hb⟩ := exists_basis_house_le F
  let M (m) := (taylor ((↑) : 𝓞 F → F)).symm.toAlgHom (monomial m 1)
  have expand : Θ = ∑ m ∈ P.support, ∑ i, b.repr (P.coeff m) i • b i • M m := by
    simp only [← smul_assoc, ← sum_smul, b.sum_repr]
    simp [← map_smul, ← map_sum, M, P]
  have factor_short (x) (hx : x ∈ S) : IsShort (𝓞 F) S Y 2 (X x - C (x : F)) :=
    (isShort_X hx (hS x hx)).sub large.two_le
      (isShort_C (k := 1) (z := x) (by simpa using hS x hx))
  have term_mem {m} (hm : m ∈ P.support) (i) :
      trace (b i • M m * Γ ^ n) ∈ shortRelationSpan S Y n (2 * j + k + 2) := by
    have power : IsShort (𝓞 F) S Y (j * 2) (M m) :=
      isShort_map_monomial large.one_le (hm := support hm) (by simpa using factor_short)
    have short : IsShort (𝓞 F) S Y (1 + j * 2) (b i • M m) :=
      power.smul (z := ⟨b i, (hb i).1⟩) (by simpa using! (hb i).2.trans large.field_le)
    have high : b i • M m ∈ vanishingIdealAt ^ n := Submodule.smul_of_tower_mem _ _ <|
      mem_ker_eval_pow_iff.2 fun α lt ↦ by
        classical simp [M, coeff_monomial, ne_of_mem_of_not_mem hm (order α lt)]
    have near : trace (b i • M m * Γ ^ n) - b i • M m * Γ ^ n ∈ vanishingIdealAt ^ n :=
      separates.trace_sub_mem_of_pow_dvd (dvd_mul_left ..)
    exact Submodule.subset_span ⟨((short.mul Γ_short).trace large).mono large.one_le,
      (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ high)).1 near⟩
  rw [expand]
  simp only [sum_mul, map_sum, smul_mul_assoc (_ : ℚ), map_smul]
  exact sum_mem fun m hm => sum_mem fun i _ => Submodule.smul_mem _ _ (term_mem hm i)
theorem mem_shortRelationSpan_of_one_mem_smallMultipleSpan (hn : 0 < n)
    (small : 1 ∈ smallMultipleSpan S Y (value (Γ ^ n)) k) (vanishes : Θ ∈ vanishingIdealAt ^ n)
    (hΘ : Θ ∈ ofDegreeLE ℚ S j) : Θ ∈ shortRelationSpan S Y n (2 * j + n * (2 * k + 2)) := by
  let traces := trace ∘ₗ (LinearMap.toSpanSingleton F _ (Γ ^ n)).restrictScalars ℚ
  have le : smallMultipleSpan S Y (value (Γ ^ n)) k ≤
      shortRelationSpan S Y 1 (2 * k + 2) ⊔ traces.range := by
    refine Submodule.span_le.2 fun p ⟨hp, q, value_p, q_le⟩ => ?_
    have short : IsShort ℤ S Y (2 * k + 2) (p - trace (q • Γ ^ n)) :=
      hp.sub large.two_le ((Γ_short.smul q_le).trace large)
    exact Submodule.mem_sup.2 ⟨_, Submodule.subset_span
      ⟨short, by simp [value_p, separates.value_trace_smul_pow hn]⟩, _, ⟨q, rfl⟩, sub_add_cancel ..⟩
  obtain ⟨ρ, hρ, _, ⟨q, rfl⟩, one_eq : ρ + trace (q • Γ ^ n) = 1⟩ := Submodule.mem_sup.1 (le small)
  have split : Θ * ρ + trace (q • Θ * Γ ^ n) = Θ := by
    rw [smul_mul_assoc, ← mul_smul_comm, trace_mul hΘ, ← mul_add, one_eq, mul_one]
  have trace_mem : trace (q • Θ * Γ ^ n) ∈ shortRelationSpan S Y n (2 * j + k + 2) :=
    trace_mul_mem_shortRelationSpan large hS separates Γ_short
      (Submodule.smul_of_tower_mem _ q vanishes)
      (Submodule.smul_mem _ q (mem_ofDegreeLE_of_tower F hΘ))
  suffices ∀ i ≤ n, Θ ∈ shortRelationSpan S Y i (2 * j + i * (2 * k + 2)) from this n le_rfl
  intro i hi
  induction i with
  | zero =>
    refine Submodule.span_mono (Set.image_subset_iff.2 fun m hm => ?_) hΘ
    exact ⟨(isShort_monomial large.one_le hS hm).mono large.one_le, by simp⟩
  | succ i ih =>
    simpa only [split, add_one_mul i, ← add_assoc] using add_mem (mul_mem_shortRelationSpan (ih (by omega)) hρ)
        (shortRelationSpan_mono large.one_le hi (by omega) trace_mem)
end WittVanishing.IntegerVarPolynomial
end
end

-- New.WittVanishing.CriticalValue.Main
section
open NumberField Module Real Finset MvPolynomial WittVanishing.IntegerVarPolynomial
noncomputable section
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem exists_int_interpolant_near_rat_interpolant {S₀ : Finset (𝓞 F)} {Y : ℝ}
    {Γ : IntegerVarPolynomial F} {i j k K l : ℕ} (large : BoundsDegreeDiscr F Y)
    (hS₀ : FewSmallIntegers S₀ i Y)
    (Γ_short : IsShort (𝓞 F) S₀ Y j (Γ ^ n)) (separates : SeparatesConjugates Γ)
    (value_ne : value Γ ≠ 0) (hn : 0 < n) (hl : finrank ℚ F ≤ 2 ^ l) (level_lt : j + 1 < k)
    (card_lt : i + (l + 3) ^ 2 < k) (le_K : 8 * n * k ≤ K) :
    ∃ S : Finset (𝓞 F), FewSmallIntegers S k (Y ^ k) ∧ ∀ x : 𝓞 F, IsCriticalValue n x →
      ∀ p ∈ ofDegreeLE ℚ S₀ k, p.Interpolates (↑) n x →
        ∃ c ∈ ofDegreeLE ℤ S K, c.Interpolates (↑) n x ∧ houseNorm (p - c) ≤ (Y ^ k) ^ (2 * K) := by
  classical
  obtain ⟨a, value_eq⟩ : ∃ a : 𝓞 F, a = value (Γ ^ n) := exists_coe_eq_value Γ_short.mem
  have one_le := large.one_le
  have le_pow : Y ≤ Y ^ k := le_self_pow₀ one_le level_lt.ne_bot
  have large' : BoundsDegreeDiscr F (Y ^ k) := large.mono le_pow
  have ha : a ≠ 0 := fun zero => pow_ne_zero n value_ne (by simpa [zero] using value_eq.symm)
  have a_le : 1 + exp (logDegreeRootDiscr F) * house (a : F) ≤ Y ^ k := by
    grw [value_eq, Γ_short.house_value_le, large.field_le, ← pow_succ']
    simpa using pow_add_pow_le_pow large.two_le (j := 0) (k := j + 1) (by omega)
  obtain ⟨G_level, U_level⟩ : (l + 2) * l ≤ k ∧ 3 * (l + 1) + 7 ≤ k := by grind
  obtain ⟨G, hG : FewSmallIntegers G ((l + 2) * l) (Y ^ k),
      generates : ∀ y : 𝓞 F, ∃ c ∈ ofDegreeLE ℤ G ((l + 2) * l), ∃ q : 𝓞 F, y = value c + a * q⟩ :=
    exists_eq_value_add_mul ha a_le hl
  obtain ⟨U, hU : FewSmallIntegers U (l + 1) (Y ^ k),
      small : 1 ∈ smallMultipleSpan U (Y ^ k) a k⟩ :=
    exists_one_mem_smallMultipleSpan ha a_le large' (by omega) U_level
  rw [value_eq] at generates small
  let S := S₀ ∪ G ∪ U
  obtain ⟨S₀_subset, G_subset⟩ : S₀ ⊆ S ∧ G ⊆ S := union_subset_iff.1 subset_union_left
  have card_le : i + (l + 2) * l + (l + 1) ≤ k := by linarith
  have few : FewSmallIntegers S k (Y ^ k) :=
    (((hS₀.mono le_rfl le_pow).union hG).union hU).mono card_le le_rfl
  have short : IsShort (𝓞 F) S (Y ^ k) k (Γ ^ n) := Γ_short.mono one_le (by omega) S₀_subset le_pow
  have one_mem : 1 ∈ smallMultipleSpan S (Y ^ k) (value (Γ ^ n)) k :=
    smallMultipleSpan_mono large'.one_le subset_union_right small
  have values (y : 𝓞 F) : ∃ c ∈ ofDegreeLE ℤ S k, value c = y := by
    obtain ⟨c, hc, q, y_eq⟩ := generates y
    refine ⟨c + trace (q • Γ ^ n), add_mem (ofDegreeLE_mono hc G_level G_subset)
      (trace_mem_ofDegreeLE_int (Submodule.smul_mem _ q short.mem)), ?_⟩
    rw [map_add, separates.value_trace_smul_pow hn, y_eq]
  refine ⟨S, few, fun x hx p hp p_near => ?_⟩
  obtain ⟨c, hc, c_near⟩ : ∃ c ∈ ofDegreeLE ℤ S (2 * n * k), c.Interpolates (↑) n x :=
    hx.exists_mem_ofDegreeLE values
  have sub_vanishes : p - c ∈ vanishingIdealAt ^ n := by simpa using! sub_mem p_near c_near
  have degree_le : p - c ∈ ofDegreeLE ℚ S (2 * n * k) :=
    sub_mem (ofDegreeLE_mono hp (by nlinarith) S₀_subset) (mem_ofDegreeLE_of_tower ℚ hc)
  have relation : p - c ∈ shortRelationSpan S (Y ^ k) n K :=
    have level_le : 2 * (2 * n * k) + n * (2 * k + 2) ≤ K := by nlinarith [level_lt.pos]
    shortRelationSpan_mono large'.one_le le_rfl level_le <|
      mem_shortRelationSpan_of_one_mem_smallMultipleSpan large' few.house_le separates short hn
        one_mem sub_vanishes degree_le
  obtain ⟨q, hq, vanishes, q_near⟩ : ∃ q ∈ ofDegreeLE ℤ S K,
      q ∈ vanishingIdealAt ^ n ∧ houseNorm (p - c - q) ≤ (#S + 1) ^ K * (Y ^ k) ^ K :=
    exists_near_of_mem_shortRelationSpan (by positivity) relation
  exact ⟨c + q, add_mem (ofDegreeLE_mono hc (by linarith)) hq,
    by simpa [Interpolates, add_sub_right_comm] using add_mem c_near vanishes,
    by grw [← sub_sub, q_near, few.card_le, large.add_one_le_pow k, two_mul, pow_add]⟩
theorem exists_small_interpolant_of_isCriticalValue (hn : 0 < n) {r : ℕ} {y : ℝ}
    (hr : log (finrank ℚ F) ≤ r) (le_r : 1000 * n ≤ r)
    (hy : 2 * r ^ 9 * logDegreeRootDiscr F ≤ y) :
    ∃ S : Finset (𝓞 F), FewSmallIntegers S (r ^ 3) (exp y) ∧ ∀ x : 𝓞 F, IsCriticalValue n x →
      HasInterpolantIn S n (r ^ 4) x (3 ^ r ^ 3 * house (x : F) + exp y) := by
  let X := exp (logDegreeRootDiscr F)
  have h : BoundsDegreeDiscr F X := ⟨le_rfl⟩
  have le_pow : finrank ℚ F ≤ 2 ^ (2 * r) :=
    mod_cast (le_exp_of_log_le hr).trans (Real.exp_le_two_pow (by simp))
  have le_sq : 1000 * r ≤ r ^ 2 := by nlinarith
  have le_cube : 1000 * n * r ^ 2 ≤ r ^ 3 := by grw [le_r, ← pow_succ']
  obtain ⟨S₀, few₀, frame⟩ := h.exists_finset_rat_approx_houseNorm_le le_pow
  have card₀ : #S₀ ≤ 2 * (2 * r) := few₀.card_le
  have large : BoundsDegreeDiscr F (X ^ r ^ 2) := h.mono (le_self_pow₀ h.one_le (by omega))
  have hS₀ : FewSmallIntegers S₀ (2 * (2 * r)) (X ^ r ^ 2) :=
    few₀.mono le_rfl (pow_le_pow_right₀ h.one_le (by omega))
  have rational (P) (hP : P ∈ ofDegreeLE F S₀ 1) :
      ∃ p ∈ ofDegreeLE ℚ S₀ (37 * r), p - P ∈ vanishingIdealAt ^ 2 :=
    (frame (by omega) P hP).imp fun _ => .imp_right And.left
  obtain ⟨Γ, Γ_short, separates, value_ne⟩ := exists_bezoutian large hS₀.house_le rational
  have level_lt : n * (#S₀ * (3 * (37 * r) + 4 + #S₀)) + 1 < r ^ 3 :=
    calc _ ≤ n * (4 * r * (116 * r)) + 1 := by gcongr <;> omega
      _ < r ^ 3 := by linarith [Nat.mul_pos hn (show 0 < r ^ 2 by omega)]
  have few : 2 * (2 * r) + (2 * r + 3) ^ 2 < r ^ 3 := by nlinarith
  have degree_le : 8 * n * r ^ 3 ≤ r ^ 4 := by grw [show 8 * n ≤ r by omega, ← pow_succ']
  obtain ⟨S, hS, rounding⟩ := exists_int_interpolant_near_rat_interpolant large hS₀
    (Γ_short.pow n) separates value_ne hn le_pow level_lt few degree_le
  have error_le : ((X ^ r ^ 2) ^ r ^ 3) ^ (2 * r ^ 4) ≤ exp y := by
    simp only [X, ← exp_nat_mul, exp_le_exp]
    push_cast
    linarith
  refine ⟨S, hS.mono le_rfl ?_, fun x hx => ?_⟩
  · exact (le_self_pow₀ (one_le_pow₀ large.one_le) (by simp; omega)).trans error_le
  have frame_le : (n + 1) ^ 2 * (2 * (2 * r) + 2) ≤ r ^ 3 :=
    calc _ ≤ 2 * n * r * (5 * r) := by grw [sq]; gcongr <;> omega
      _ ≤ r ^ 3 := by linarith
  obtain ⟨p, hp, p_near, p_le⟩ := frame frame_le (C x) (C_mem_ofDegreeLE (x : F))
  obtain ⟨c, hc, c_near, close⟩ := rounding x hx p hp p_near
  exact ⟨c, hc, c_near,
    by grw [le_map_add_map_sub' houseNorm c p, p_le, close, error_le, houseNorm_C]⟩
end WittVanishing
end
end

-- New.WittVanishing.Gluing.PartitionOfUnity
section
open NumberField Real Function
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {η : Type} [Fintype η] {B : ℝ}
namespace OrderWithModulus
variable (R : OrderWithModulus F)
theorem exists_projective_coordinates (x : η → F)
    (le : affineAbsLogHeight x + R.minkowskiThreshold ≤ B) :
    ∃ y : Option η → 𝓞 F,
      y none ≠ 0 ∧ (∀ l, y (some l) = x l * y none) ∧ ∀ o, y o ∈ R.logHouseBall B := by
  let X (o : Option η) := o.elim 1 x
  let H (v : Place F) := log (⨆ o, v.abs (X o))
  have hH : HasFiniteSupport H := Place.hasFiniteSupport_log_iSup_abs X
  have ha : HasFiniteSupport (fun v : Place F ↦ (v.arch : ℝ) * B) :=
    Place.hasFiniteSupport_arch.mul_left (fun _ ↦ B)
  have hs : HasFiniteSupport (fun v : Place F ↦ (v.arch : ℝ) * B - H v) := ha.sub hH
  have volume : R.minkowskiThreshold ≤ placeAverage fun v ↦ v.arch * B - H v := by
    rw [placeAverage_sub ha hH, placeAverage_arch_mul, ← absLogHeight_eq_placeAverage]
    exact le_sub_iff_add_le'.2 le
  obtain ⟨Γ, ne, Γ_le⟩ :
      ∃ Γ ≠ 0, ∀ v : Place F, v.abs Γ ≤ exp (v.arch * B - H v - R.modulusSize v) :=
    R.exists_ne_zero_abs_le hs (by simp [H, sub_mem]) volume
  have small (o) (v : Place F) : v.abs (X o * Γ) ≤ exp (v.arch * B - R.modulusSize v) := by
    grw [map_mul, Γ_le, v.abs_le_exp_log_iSup X o, ← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  have integral (o) : ∃ y ∈ R.logHouseBall B, y = X o * Γ :=
    exists_mem_logHouseBall_of_forall_isNear fun v ↦ .of_abs_le (small o v)
  choose y mem y_eq using integral
  refine ⟨y, ?_, by simp [y_eq, X], mem⟩
  simpa [← RingOfIntegers.coe_eq_zero_iff, y_eq, X] using ne
section
variable {R} {τ : ℝ} {z z' : F}
theorem IsNear.add : ∀ {v : Place F}, R.IsNear τ z v → R.IsNear τ z' v → R.IsNear (τ + 1) (z + z') v
  | .infinite w, (near : w z ≤ exp τ), (near' : w z' ≤ exp τ) =>
    calc w (z + z') ≤ w z + w z' := w.1.add_le z z'
      _ ≤ exp (τ + 1) := by grw [near, near', ← mul_two, exp_one_gt_two, exp_add]
  | .finite v, ⟨y, hy, near⟩, ⟨y', hy', near'⟩ => ⟨y + y', add_mem hy hy', by
    push_cast
    grw [add_sub_add_comm, Place.isNonarchimedean_abs_finite v _ _, near, near', max_self]⟩
theorem IsNear.mul_left {W : 𝓞 F} (hW : W ∈ R.logHouseBall B) :
    ∀ {v : Place F}, R.IsNear τ z v → R.IsNear (B + τ) (W * z) v
  | .infinite w, (near : w z ≤ exp τ) => by
    grw [IsNear, map_mul, house_le_iff_forall_infinitePlace.1 hW.2 w, near, exp_add]
  | .finite v, ⟨y, hy, near⟩ => ⟨W * y, mul_mem hW.1 hy, by
    push_cast
    grw [← mul_sub, map_mul, near, Place.abs_finite_le_one_of_isIntegral v W.isIntegral_coe,
      one_mul]⟩
end
theorem exists_sum_eq_abs_sub_le {r : Place F → ℝ} (finite : r.HasFiniteSupport)
    (mem : ∀ v, r v ∈ v.valueGroup) (volume : R.minkowskiThreshold ≤ placeAverage r) {Φ : Type}
    [Fintype Φ] (chart : Place F → Φ) (q : F) :
    ∃ N : Φ → F, ∑ f, N f = q ∧ (∀ f ∉ Set.range chart, N f = 0) ∧ ∀ f v,
      v.abs (N f - {v | chart v = f}.indicator (fun _ ↦ q) v) ≤
        exp (v.arch * Fintype.card Φ + (r v - R.modulusSize v)) := by
  classical
  let b (f) := {v | chart v = f}.indicator fun _ ↦ q
  have approx (f) : ∃ a, (f ∉ Set.range chart → a = 0) ∧
      ∀ v, v.abs (a - b f v) ≤ exp (r v - R.modulusSize v) := by
    by_cases chosen : f ∈ Set.range chart
    · simpa only [chosen, not_true, false_implies, true_and] using
        R.strong_approximation finite mem volume ..
    · exact ⟨0, fun _ ↦ rfl, fun v ↦ by simp [b, show chart v ≠ f by grind, exp_nonneg]⟩
  choose a zero near using approx
  let f₀ := chart (.infinite (Classical.arbitrary _))
  let others := Finset.univ.erase f₀
  refine ⟨update a f₀ (q - ∑ f ∈ others, a f), ?_, by grind, fun f v ↦ ?_⟩
  · simp [Finset.sum_update_of_mem, Finset.sdiff_singleton_eq_erase, others]
  rw [exp_add]
  obtain rfl | ne := eq_or_ne f f₀
  ·
    have centres : ∑ f, b f v = q := by simp [b, Set.indicator_apply]
    have error_eq : q - ∑ f ∈ others, a f - b f₀ v = -∑ f ∈ others, (a f - b f v) := by
      simp [others, centres, sub_right_comm]
    grw [update_self, error_eq, v.abs.map_neg,
      v.abs.sum_le_card_pow_arch_mul (exp_nonneg _) fun f _ ↦ near f v, Finset.card_le_univ,
      v.natCast_pow_arch_le, mul_comm _ (v.arch : ℝ)]
  · grw [update_of_ne ne, near, ← one_le_exp (x := _ * _) (by positivity), one_mul]
theorem exists_partition_of_unity {Φ : Type} [Fintype Φ]
    (chart : Place F → Φ) {z : Φ → η → F} {τ : η → ℝ}
    (near : ∀ v l, R.IsNear (τ l) (z (chart v) l) v) {W : 𝓞 F} (hW : W ∈ R.logHouseBall B)
    (large : ∀ l,
      Fintype.card Φ + R.minkowskiThreshold + absLogHeight (uncurry z) ≤ B + τ l) :
    ∃ N : Φ → F, ∑ f, N f = W ∧ (∀ f ∉ Set.range chart, N f = 0) ∧
      ∀ f l, ∃ y ∈ R.logHouseBall (B + τ l + 1), y = N f * z f l := by
  let H (v : Place F) := log (⨆ p, v.abs (uncurry z p))
  let c := R.minkowskiThreshold + absLogHeight (uncurry z)
  have hH : HasFiniteSupport H := Place.hasFiniteSupport_log_iSup_abs (uncurry z)
  have ha : HasFiniteSupport (fun v : Place F ↦ (v.arch : ℝ) * c) :=
    Place.hasFiniteSupport_arch.mul_left (fun _ ↦ c)
  have hs : HasFiniteSupport (fun v : Place F ↦ (v.arch : ℝ) * c - H v) := ha.sub hH
  have volume : R.minkowskiThreshold ≤ placeAverage fun v ↦ v.arch * c - H v := by
    rw [placeAverage_sub ha hH, placeAverage_arch_mul, ← absLogHeight_eq_placeAverage, add_sub_cancel_right]
  obtain ⟨N, sum_eq, unused, close⟩ :=
    R.exists_sum_eq_abs_sub_le hs (by simp [H, sub_mem]) volume chart W
  refine ⟨N, sum_eq, unused, fun f l ↦ R.exists_mem_logHouseBall_of_forall_isNear fun v ↦ ?_⟩
  let b := {v | chart v = f}.indicator (fun _ ↦ (W : F)) v
  have error_near : R.IsNear (B + τ l) ((N f - b) * z f l) v := .of_abs_le <| by
    have z_le : v.abs (z f l) ≤ exp (H v) := v.abs_le_exp_log_iSup (uncurry z) (f, l)
    grw [map_mul, close, z_le, ← large l, ← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  have target_near : R.IsNear (B + τ l) (b * z f l) v := by
    obtain rfl | ne := eq_or_ne (chart v) f
    · simpa [b] using (near v l).mul_left hW
    · exact .of_abs_le (by simp [b, ne, exp_nonneg])
  simpa [sub_mul] using error_near.add target_near
end OrderWithModulus
end WittVanishing
end
