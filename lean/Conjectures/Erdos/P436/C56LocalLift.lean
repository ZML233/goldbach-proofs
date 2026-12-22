import Mathlib
import Conjectures.Erdos.P436.C54Transport
import Conjectures.Erdos.P436.C55PrimeTwist

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.LocalLift.Section
/-! # Lifting through the actual image of each layer

Each coefficient is lifted by a rational linear map chosen for its
own degree. These maps need not agree on intersections. Requiring a
homomorphic section, or surjectivity onto the entire ambient target,
would be unnecessarily strong.
-/

noncomputable section
noncomputable section

open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def sectionHeight (p : ℝ) : ℝ := (((p+2)^4+3)^7+2)^4

/-- A section on the image with an extension to all coordinates. -/
theorem layer_section (a : Data D B π k p) (hp : 0 ≤ p) (i : Fin (s+1)) :
    ∃ S : M →ₗ[ℚ] L,
      (∀ y, S y ∈ D.filtration.layer (i.val+1)) ∧
      (∀ x ∈ D.filtration.layer (i.val+1), π (S (π x)) = π x) ∧
      ∀ j l, rationalLogHeight (D.basis.repr (S (B.basis j)) l) ≤ sectionHeight p := by
  let U := (D.filtration.layerIdeal (i.val+1)).toLieSubalgebra
  let f := π.toLinearMap.comp U.incl.toLinearMap
  let b : Basis (Fin (finrank ℚ U)) ℚ U := D.layerBasis i
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p := by simpa using a.source.1
  have hm : (Fintype.card (Fin e) : ℝ) ≤ p := by simpa using a.target.1
  have hn : (Fintype.card (Fin (finrank ℚ U)) : ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (lie_subalgebra_finrank_le D.basis U)).trans hd
  let q := (p+2)^4
  have hq : 0 ≤ q := by unfold q; positivity
  have hpq : p ≤ q := le_power_budget hp (by decide : 1 ≤ 4)
  have hcoord (j l) : rationalLogHeight (B.basis.repr (f (b l)) j) ≤ q :=
    linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap hp hd
      (fun i j => a.height j i) _ (a.source.2.2.2 i l) j
  obtain ⟨σ,hσ,hvals⟩ := exists_bounded_linear_image_section b B.basis f
    (one_le_ceil_exp q) (fun j l => rationalHeightLE_ceil_exp (hcoord j l))
  have hbound : (rationalKernelHeight (Fintype.card (Fin e)) ⌈Real.exp q⌉₊ : ℝ)
      ≤ Real.exp ((q+3)^7) := by
    rw [show q+3 = q+1+2 by ring]
    exact rationalKernelHeight_le_budget _ _ (by positivity)
      ((hm.trans hpq).trans (le_add_of_nonneg_right zero_le_one)) (ceil_exp_le_exp_add_one hq)
  have hr : p ≤ (q+3)^7 := by
    rw [show q+3 = q+1+2 by ring]
    exact (hpq.trans (le_add_of_nonneg_right zero_le_one)).trans
      (le_power_budget (by positivity) (by decide : 1 ≤ 7))
  refine ⟨U.incl.toLinearMap.comp σ,fun y => (σ y).property,?_,?_⟩
  · intro x hx
    exact DFunLike.congr_fun hσ (⟨x,hx⟩ : U)
  · intro j l
    exact linearMap_coordinate_logHeight b D.basis U.incl.toLinearMap (hp.trans hr) (hn.trans hr)
      (fun w z => (a.source.2.2.2 i w z).trans hr) (σ (B.basis j))
      (fun w => rationalLogHeight_le_of_height (hvals w j) hbound) l

def Sections (D : RationalFilteredNilmanifold L s d) (B : RationalFilteredNilmanifold M s e)
    (π : L →ₗ⁅ℚ⁆ M) (S : ℕ → M →ₗ[ℚ] L) (p : ℝ) : Prop :=
  ∀ j,
    (∀ y, S j y ∈ D.filtration.layer j) ∧
    (∀ x ∈ D.filtration.layer j, π (S j (π x)) = π x) ∧
    ∀ i l, rationalLogHeight (D.basis.repr (S j (B.basis i)) l) ≤ p

theorem Data.sections (a : Data D B π k p) (hp : 0 ≤ p) :
    ∃ S : ℕ → M →ₗ[ℚ] L, Sections D B π S (sectionHeight p) := by
  classical
  suffices h : ∀ j, ∃ S : M →ₗ[ℚ] L,
      (∀ y, S y ∈ D.filtration.layer j) ∧
      (∀ x ∈ D.filtration.layer j, π (S (π x)) = π x) ∧
      ∀ i l, rationalLogHeight (D.basis.repr (S (B.basis i)) l) ≤ sectionHeight p by
    choose S hS using h
    exact ⟨S,hS⟩
  intro j
  rcases j with _|j
  · have hzero : D.filtration.layer 0 = D.filtration.layer 1 := by
      have h := D.filtration.antitone (Nat.zero_le 1)
      rw [D.filtration.one_eq_top] at h ⊢
      exact top_unique h
    rw [hzero]
    exact layer_section a hp ⟨0, Nat.succ_pos _⟩
  by_cases hj : j ≤ s
  · exact layer_section a hp ⟨j,Nat.lt_succ_of_le hj⟩
  · refine ⟨0,fun y => Submodule.zero_mem _,?_,?_⟩
    · intro x hx
      have hm := D.filtration.antitone (show s+1 ≤ j+1 by omega) hx
      rw [D.filtration.terminal,Submodule.mem_bot] at hm
      rw [hm]; rfl
    · intro i l
      have hq : 0 ≤ sectionHeight p := by unfold sectionHeight; positivity
      have ht : ((1:ℕ):ℝ) ≤ Real.exp (sectionHeight p) := by
        rw [Nat.cast_one]
        exact Real.one_le_exp_iff.mpr hq
      simpa using rationalLogHeight_le_of_height (rationalHeightLE_zero
        (by decide : 1 ≤ 1)) ht

namespace Sections

open Transport (deg ByDegree Quality mapCap)
variable {S : ℕ → M →ₗ[ℚ] L} {q : ℝ}

theorem real (hs : Sections D B π S q) {j : ℕ}
    {x : ℝ ⊗[ℚ] L} (hx : x ∈ D.filtration.realification.layer j) :
    (S j).baseChange ℝ (realificationLieHom π x) ∈ D.filtration.realification.layer j ∧
      realificationLieHom π ((S j).baseChange ℝ (realificationLieHom π x)) =
        realificationLieHom π x := by
  obtain ⟨hy,hx',_⟩ := hs j
  let U := D.filtration.layer j
  let f := π.toLinearMap
  have hm : (⊤ : Submodule ℚ M) ≤ U.comap (S j) := fun y _ => hy y
  have h₁ := Submodule.baseChange_mono ℝ hm
  rw [Submodule.baseChange_top,realification_comap] at h₁
  refine ⟨h₁ (Submodule.mem_top : realificationLieHom π x ∈ ⊤),?_⟩
  have he : U ≤ LinearMap.ker ((f.comp (S j)).comp f - f) :=
    fun y h => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hx' y h))
  have he' := Submodule.baseChange_mono ℝ he
  rw [real_baseChange_ker,LinearMap.baseChange_sub,
    LinearMap.baseChange_comp,LinearMap.baseChange_comp] at he'
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (he' hx))

theorem lift (hs : Sections D B π S q) (a : Data D B π k p)
    {y : Transport.Orbit B.filtration.realification}
    (hy : y ∈ (Direct.projectOrbit D.filtration B.filtration π a.layers).range) :
    ∃ x, Direct.projectOrbit D.filtration B.filtration π a.layers x = y ∧ ByDegree S y x := by
  rw [projection_range,mem_target] at hy
  let P := fun α (v : ℝ ⊗[ℚ] L) =>
    v = (S (deg α)).baseChange ℝ (coefficients y.log α)
  have haux (α) : ∃ v ∈ D.filtration.realification.layer (deg α),
      realificationLieHom π v = coefficients y.log α ∧ P α v := by
    obtain ⟨x,hx,hx'⟩ := hy α
    obtain ⟨hm,he⟩ := hs.real hx
    exact ⟨_,hm,he.trans hx',by unfold P; rw [hx']⟩
  obtain ⟨x,hx,hx'⟩ := lift_coefficients _ _ _ a.layers y
    (fun α v => realificationLieHom π v = coefficients y.log α → P α v)
    (fun α h => by unfold P; rw [← h,map_zero,map_zero])
    (fun α => by obtain ⟨v,hv,hv',hP⟩ := haux α; exact ⟨v,hv,hv',fun _ => hP⟩)
  refine ⟨x,hx,fun α => hx' α ?_⟩
  rw [← hx,Direct.projectOrbit_log,coefficients_map]
  rfl

theorem lift_pair (hs : Sections D B π S q) (a : Data D B π k p)
    {N : ℝ} (hN : 0 ≤ N) {A : ℕ}
    {u v : Transport.Orbit B.filtration.realification}
    (hu : u ∈ (Direct.projectOrbit D.filtration B.filtration π a.layers).range)
    (hv : v ∈ (Direct.projectOrbit D.filtration B.filtration π a.layers).range)
    (h : Quality B.filtration B.basis N A u v) :
    ∃ x y, Direct.projectOrbit D.filtration B.filtration π a.layers x = u ∧
      Direct.projectOrbit D.filtration B.filtration π a.layers y = v ∧
      Quality D.filtration D.basis N (mapCap s e d ⌈Real.exp q⌉₊ A) x y := by
  obtain ⟨x,hx,hx'⟩ := hs.lift a hu
  obtain ⟨y,hy,hy'⟩ := hs.lift a hv
  refine ⟨x,y,hx,hy,?_⟩
  simpa only [Fintype.card_fin] using h.by_degree (f := D.basis) hN S
    (fun j _ i l => rationalHeightLE_ceil_exp ((hs j).2.2 i l)) hx' hy'

end Sections

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.ProjectionBounds
/-! # Bounds on the two corrections to a local factorization

We lift each discrepancy into the subgroup using a section for each
degree. Only the actual images of the layers are used. The factors
do not have to lie in any chosen coordinate complement.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace Chowla.LocalLift
open Direct (projectOrbit)
open Transport (Quality ByDegree cap cap_upper)

def power (C : ℕ) (u : ℝ) := (u+C)^C

lemma power_ge {C : ℕ} (hC : 2 ≤ C) {u : ℝ} (hu : 0 ≤ u) : u ≤ power C u := by
  have ht : (2:ℝ) ≤ C := by exact_mod_cast hC
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_self_pow₀ (by linarith : 1 ≤ u+C) (by omega : C ≠ 0))

lemma cap_ge {C : ℕ} (hC : 2 ≤ C) {u : ℝ} (hu : 0 ≤ u) {X : ℕ}
    (hx : (X:ℝ) ≤ Real.exp u) : X ≤ cap C u :=
  Nat.cast_le.mp (hx.trans ((Real.exp_le_exp.mpr (power_ge hC hu)).trans (Nat.le_ceil _)))

def mapExponent (s : ℕ) : ℕ := Classical.choose (Quality.by_degree_uniform.{0,0,0,0} s)
def productExponent (s : ℕ) : ℕ := Classical.choose (Quality.product_uniform.{0} s)

lemma mapExponent_two (s : ℕ) : 2 ≤ mapExponent s :=
  (Classical.choose_spec (Quality.by_degree_uniform.{0,0,0,0} s)).1

lemma productExponent_two (s : ℕ) : 2 ≤ productExponent s :=
  (Classical.choose_spec (Quality.product_uniform.{0} s)).1

def mapHeight (s : ℕ) (u : ℝ) := power (mapExponent s) u + 1

lemma mapHeight_ge {u : ℝ} (s : ℕ) (hu : 0 ≤ u) : u ≤ mapHeight s u :=
  (power_ge (mapExponent_two s) hu).trans (le_add_of_nonneg_right zero_le_one)

lemma sectionHeight_ge {u : ℝ} (hu : 0 ≤ u) : u ≤ sectionHeight u := by
  have h := le_power_budget hu (by decide : 1 ≤ 4)
  have h' := le_power_budget (by positivity : 0 ≤ (u+2)^4+1) (by decide : 1 ≤ 7)
  rw [show (u+2)^4+1+2=(u+2)^4+3 by ring] at h'
  exact ((h.trans (le_add_of_nonneg_right zero_le_one)).trans h').trans
    (le_power_budget (by positivity) (by decide : 1 ≤ 4))

def liftHeight (s : ℕ) (u : ℝ) := mapHeight s (sectionHeight u)
def pushedHeight (s : ℕ) (u : ℝ) := mapHeight s (liftHeight s u)
def adjustHeight (s : ℕ) (u : ℝ) := power (productExponent s) (pushedHeight s u) + 1

lemma liftHeight_ge {u : ℝ} (s : ℕ) (hu : 0 ≤ u) : u ≤ liftHeight s u :=
  (sectionHeight_ge hu).trans (mapHeight_ge s (hu.trans (sectionHeight_ge hu)))

lemma pushedHeight_ge {u : ℝ} (s : ℕ) (hu : 0 ≤ u) : u ≤ pushedHeight s u :=
  (liftHeight_ge s hu).trans (mapHeight_ge s (hu.trans (liftHeight_ge s hu)))

lemma adjustHeight_ge {u : ℝ} (s : ℕ) (hu : 0 ≤ u) : u ≤ adjustHeight s u :=
  ((pushedHeight_ge s hu).trans (power_ge (productExponent_two s)
    (hu.trans (pushedHeight_ge s hu)))).trans (le_add_of_nonneg_right zero_le_one)

variable {L M V : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing V] [LieAlgebra ℚ V]
  {s d e n k X Y : ℕ} {u N : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {E : RationalFilteredNilmanifold V s n} {π : L →ₗ⁅ℚ⁆ M} {ι : V →ₗ⁅ℚ⁆ L}

theorem quality_project (hD : D.GeometryComplexityLE u) (hB : B.GeometryComplexityLE u)
    (he : ∀ i j, rationalLogHeight (B.basis.repr (π (D.basis i)) j) ≤ u)
    (hf : ∀ j, ∀ x ∈ D.filtration.layer j, π x ∈ B.filtration.layer j)
    (hN : 0 ≤ N) (hx : (X:ℝ) ≤ Real.exp u)
    {a r} (h : Quality D.filtration D.basis N X a r) :
    let f := projectOrbit D.filtration B.filtration π hf
    Quality B.filtration B.basis N (cap (mapExponent s) u) (f a) (f r) := by
  have hu := (Nat.cast_nonneg d).trans hD.1
  refine (Classical.choose_spec (Quality.by_degree_uniform.{0,0,0,0} s)).2
    (F := D.filtration) (B := B.filtration) (e := D.basis) (f := B.basis) hN hu (by rw [Fintype.card_fin]; exact hD.1)
    (by rw [Fintype.card_fin]; exact hB.1) hx h (fun _ => π.toLinearMap)
    (fun _ _ => he) ?_ ?_
  all_goals
    intro α
    rw [Direct.projectOrbit_log,coefficients_map]
    rfl

theorem Data.quality_lift (A : Data D B π k u)
    (hN : 0 ≤ N) (hx : (X:ℝ) ≤ Real.exp u)
    {x y} (ha : x ∈ (projectOrbit D.filtration B.filtration π A.layers).range)
    (hb : y ∈ (projectOrbit D.filtration B.filtration π A.layers).range)
    (h : Quality B.filtration B.basis N X x y) :
    ∃ a r, projectOrbit D.filtration B.filtration π A.layers a = x ∧
      projectOrbit D.filtration B.filtration π A.layers r = y ∧
      Quality D.filtration D.basis N (cap (mapExponent s) (sectionHeight u)) a r := by
  have hu := (Nat.cast_nonneg d).trans A.source.1
  have he := sectionHeight_ge hu
  obtain ⟨S,hS⟩ := A.sections hu
  obtain ⟨a,h₁,h₁'⟩ := hS.lift A ha
  obtain ⟨r,h₂,h₂'⟩ := hS.lift A hb
  refine ⟨a,r,h₁,h₂,(Classical.choose_spec (Quality.by_degree_uniform.{0,0,0,0} s)).2
    (F := B.filtration) (B := D.filtration) (e := B.basis) (f := D.basis)
    hN (hu.trans he) (by rw [Fintype.card_fin]; exact A.target.1.trans he)
    (by rw [Fintype.card_fin]; exact A.source.1.trans he)
    (hx.trans (Real.exp_le_exp.mpr he)) h S (fun j _ => (hS j).2.2) h₁' h₂'⟩

theorem quality_combine (hD : D.GeometryComplexityLE u) (hN : 0 < N)
    (hx : (X:ℝ) ≤ Real.exp u)
    {a r x y} (h : Quality D.filtration D.basis N X a r)
    (h' : Quality D.filtration D.basis N X x y) :
    Quality D.filtration D.basis N (cap (productExponent s) u) (a*x) (y⁻¹*r) := by
  obtain ⟨hs,q,hq,hq',hr⟩ := h'
  exact (Classical.choose_spec (Quality.product_uniform.{0} s)).2 D hN hD hx
    ⟨h.1,q,hq,hq',hr.inv⟩ ⟨hs,h.2⟩

theorem Data.adjusts (A : Data D B π (k+1) u) (A' : Data E B (π.comp ι) k u)
    (he : ∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis i)) j) ≤ u)
    (hf : ∀ j, ∀ x ∈ E.filtration.layer j, ι x ∈ D.filtration.layer j)
    (hN : 0 < N) (hx : (X:ℝ) ≤ Real.exp u) (hy : (Y:ℝ) ≤ Real.exp u) :
    Adjusts (projectOrbit D.filtration B.filtration π A.layers)
      (projectOrbit E.filtration D.filtration ι hf)
      (Quality D.filtration D.basis N X) (Quality B.filtration B.basis N Y)
      (Quality D.filtration D.basis N (cap (productExponent s) (pushedHeight s u))) := by
  have hu := (Nat.cast_nonneg d).trans A.source.1
  have hl := liftHeight_ge s hu
  have hm := mapHeight_ge s (hu.trans hl)
  have hcomp := projection_comp E.filtration D.filtration B.filtration ι π hf
    A.layers A'.layers (fun _ => rfl)
  intro a r har x hx₀ y hy₀ hxy
  rw [hcomp] at hx₀ hy₀
  obtain ⟨b,c,hb,hc,hbc⟩ := A'.quality_lift hN.le hy hx₀ hy₀ hxy
  have h₁ := quality_project (A'.source.mono _ hl) (A.source.mono _ hl)
    (fun i j => (he i j).trans hl) hf hN.le
    (cap_upper (mapExponent s) (hu.trans (sectionHeight_ge hu))) hbc
  refine ⟨b,c,(DFunLike.congr_fun hcomp b).trans hb,(DFunLike.congr_fun hcomp c).trans hc,?_⟩
  exact quality_combine (A.source.mono _ (hl.trans hm)) hN
    (cap_upper (mapExponent s) (hu.trans hl))
    (har.mono (cap_ge (mapExponent_two s) (hu.trans hl)
      (hx.trans (Real.exp_le_exp.mpr hl)))) h₁

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Projected
/-! # Finite transport on the projection of a restricted orbit

The actual image of the new source is used in the transport theorem.
No ambient quotient or change of the original target is required.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
namespace Chowla.LocalLift

open Transport (intrinsic_factor_finite intrinsic_image_spanned Controlled progression Quality cap)
open Direct (projectOrbit)
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k X P H₀ H t : ℕ} {u : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def moveExponent (hs : 1 ≤ s) : ℕ := Classical.choose (intrinsic_factor_finite.{0} hs)

theorem moveExponent_two (hs : 1 ≤ s) : 2 ≤ moveExponent hs :=
  (Classical.choose_spec (intrinsic_factor_finite.{0} hs)).1

theorem Data.controlled (hs : 1 ≤ s) (A : Data D B π k u)
    (hH : H₀ ≤ H) (hlog : (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P)
    (hroom : Real.exp (power (moveExponent hs) u) ≤ H₀)
    (ht : (t:ℝ) ≤ Real.exp u) (hX : (X:ℝ) ≤ Real.exp u) :
    Controlled (progression B.filtration.realification)
      (projectOrbit D.filtration B.filtration π A.layers).range
      (Quality B.filtration B.basis H X)
      (Quality B.filtration B.basis ((P:ℝ)*H) (cap (moveExponent hs) u))
      (Quality B.filtration B.basis H (cap (moveExponent hs) u))
      P t 1 (cap (moveExponent hs) u) := by
  rw [projection_range]
  have hu := (Nat.cast_nonneg d).trans A.source.1
  exact (Classical.choose_spec (intrinsic_factor_finite.{0} hs)).2 u hu P H₀ H hH hlog
    hroom t ht B _ A.target X hX (intrinsic_image_spanned D A.source π.toLinearMap
      (fun i j => A.height j i))

end Chowla.LocalLift
end
end

-- Chowla.Pair.Realize
noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)
open Orbit.Affine (Pulls)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e n k P H Q Q' m : ℕ} {u q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def affineExponent (s : ℕ) : ℕ := Classical.choose (affine_extension s)

lemma affineExponent_two (s : ℕ) : 2 ≤ affineExponent s :=
  (Classical.choose_spec (affine_extension s)).1

/-- A projected row can only realize a trajectory in the actual
projected image, since affine substitution on trajectories is invertible. -/
theorem Data.row_range (A : Data D B π k u) {p : ℕ} (b : Fin p)
    (a : Paths D.filtration) (x : Paths B.filtration)
    (ha : A.orbit.π a = progression B.filtration.realification p b x) :
    x ∈ A.orbit.π.range := by
  let y := Transport.reverse D.filtration.realification p b a
  refine ⟨y, Transport.progression_injective B.filtration.realification p b ?_⟩
  rw [← A.affine.proj_line]
  have hy : A.affine.line b y = a := Transport.progression_reverse b a
  rw [hy]
  exact ha

/-- Lift the global projected pair, then extend the particular local
row. The right-hand factor only needs to match the cosets rowwise. -/
theorem realizes_global {X Y : ℕ} {l x : ℝ}
    (A : Data D B π (k+1) u) (hu : 1 ≤ u) (hul : u ≤ l) (hl : liftHeight s u ≤ l)
    (ha : power (affineExponent s) l ≤ x) (hlx : l ≤ x)
    (hH : 0 < H) (hP : Real.exp x < P)
    (hX : (X:ℝ) ≤ Real.exp u) (hY : (Y:ℝ) ≤ Real.exp l)
    (z : Paths B.filtration × Paths B.filtration)
    (hz : Quality B.filtration B.basis ((P:ℝ)*H) X z.1 z.2) :
    Realizes (A.mono le_rfl (hul.trans hlx)) P H (Quality D.filtration D.basis H Y) z := by
  intro p hp b a r har h₁ h₂
  obtain ⟨_,r₀,_,hr₀,_,m,hm,hm',hg⟩ :=
    A.quality_lift (by positivity) hX (A.row_range b a z.1 h₁) (A.row_range b r z.2 h₂) hz
  have hu₀ := zero_le_one.trans hu
  have hm₁ : (m:ℝ) ≤ Real.exp (liftHeight s u) :=
    (Nat.cast_le.mpr hm').trans (Transport.cap_upper (mapExponent s)
      (hu₀.trans (sectionHeight_ge hu₀)))
  have hg₀ : Transport.SmallGrid D.filtration D.basis l r₀ :=
    ⟨m,hm,hm₁.trans (Real.exp_le_exp.mpr hl),hg⟩
  have hp' : Real.exp (power (affineExponent s) l) < P :=
    (Real.exp_le_exp.mpr ha).trans_lt hP
  obtain ⟨a',r',ha',hr',hrow,hread,Z,hZ,hquality⟩ :=
    (Classical.choose_spec (affine_extension s)).2 (hu.trans hul) (A.mono le_rfl hul)
      P H p hH hp' hp b a r Y hY har z.1 z.2 h₁ h₂ r₀ hr₀ hg₀
  exact ⟨a',r',ha',hr',hrow,hread,Z,hZ.trans (Real.exp_le_exp.mpr ha),hquality⟩

end Chowla.LocalLift
end
end

-- Chowla.PrimeTwist.LocalForm
/-!
# A local integral polynomial obstruction

An excluded vertex gives this conclusion directly. In the complementary
case the simultaneous form produced by the central argument is enough,
with its rational polynomial equal to zero.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla.Paths Chowla

variable {α ι : Type*} [Fintype α] {X : ι → ℝ} {v : ι → ℕ → α → ℝ}
  {V : Finset ι} {N r b C : ℕ} {D K h d Y T U : ℝ}

def LocalForm (N : ℕ) (h : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (U : ℝ) : Prop :=
  ∃ (i : ι) (m : α → ℤ), m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ U) ∧
    ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * X i| ≤ h →
      |(∑ t, (m t : ℝ) * vectorEval N (v i) s t) - rightEval N D s| ≤ U

theorem LocalForm.mono (hv : LocalForm N h X v T) (ht : T ≤ U) : LocalForm N h X v U := by
  obtain ⟨i, m, hm, h₁, A, h₂⟩ := hv
  exact ⟨i, m, hm, fun t => (h₁ t).trans ht, A, fun s hs => (h₂ s hs).trans ht⟩

theorem LocalForm.recover {R : ι → ℕ → α → ℤ}
    (hv : LocalForm (2*N) h X (fun i => Poly.normalVector N b (v i) (R i)) U)
    (hr : max 1 (Poly.interpolation (2*N) * U) < h) :
    ∃ (i : ι) (m : α → ℤ), m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ U) ∧
      ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * X i| ≤ h →
        |(b:ℝ) * (∑ t, (m t : ℝ) * vectorEval N (v i) s t) - rightEval N D s| ≤ U := by
  obtain ⟨i, m, hm, h₁, A, h₂⟩ := hv
  exact ⟨i, m, hm, h₁, undo_normal h₂ hr⟩

theorem SmallForm.local {M : ℝ} (hv : SmallForm N h X v V M K)
    (hV : V.Nonempty) (hm : M ≤ U) (hk : K ≤ U) : LocalForm N h X v U := by
  obtain ⟨m, h₀, h₁, h₂⟩ := hv
  obtain ⟨i,hi⟩ := hV
  refine ⟨i,m,h₀,fun t => (h₁ t).trans hm,0,fun s hs => ?_⟩
  have he : rightEval N 0 s = 0 := by simp [rightEval,coeffEval]
  rw [he,sub_zero]
  exact (h₂ i hi s hs).trans hk

theorem local_or_excludes {G : CentralLift.Charts ι α}
    (ha : G.height (G.limit K) ≤ U) (hb : G.accuracy (G.limit K) ≤ U)
    (hn : ¬ LocalForm G.d G.h G.X G.v U) : G.Excludes K := by
  intro i m hm h₁ A h₂
  exact hn ⟨i,m,hm,fun t => (h₁ t).trans ha,A,fun s hs => (h₂ s hs).trans hb⟩

universe u v

theorem local_form_bound (r N b : ℕ) :
    ∃ C : ℕ, ∀ {α : Type u} {ι : Type v} [Fintype α]
      (D K h d Y T : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (V : Finset ι),
      2 ≤ T → 0 ≤ D → D ≤ T → 0 ≤ K → K ≤ T → 0 < d → d ≤ 1 → d⁻¹ ≤ T → 0 < Y →
      geometryConclusion r N b D K h d Y X v V → LocalForm N h X v (T^C) := by
  obtain ⟨C,hC⟩ := polynomial_height r N b
  refine ⟨C, ?_⟩
  intro α ι _ D K h d Y T X v V hT hD₀ hD hK₀ hK hd₀ hd hd' hy hv
  obtain ⟨_,h₁,h₂⟩ := hC D K d T hT hD₀ hD hK₀ hK hd₀ hd hd'
  have hs : 0 < CentralLift.sideSize d := div_pos (side_pos arithmeticConst_pos hd₀) (by norm_num)
  have hV : 0 < (V.card : ℝ) := lt_of_lt_of_le (by positivity) hv.1
  exact SmallForm.local hv.2 (card_pos.mp (Nat.cast_pos.mp hV)) h₁ h₂

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.GeometryThreshold
/-!
# Uniform small powers for the geometric threshold

A single restriction on T gives both the central density budget and
the interpolation radius needed to undo normalization.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla

variable {n r C b : ℕ} {T Q Y h : ℝ}

def geometryGain (r : ℕ) : ℝ := min densityGap (smallLoss r)

theorem geometryGain_pos (r : ℕ) : 0 < geometryGain r :=
  lt_min (by unfold densityGap; norm_num) (smallLoss_pos r)

theorem geometryGain_le (r : ℕ) : geometryGain r ≤ 1 :=
  (min_le_right _ _).trans (smallLoss_le r)

def geometryCut (r C : ℕ) : ℝ := geometryGain r / C

theorem geometryCut_pos (r : ℕ) (hC : 0 < C) : 0 < geometryCut r C :=
  div_pos (geometryGain_pos r) (Nat.cast_pos.mpr hC)

theorem geometryCut_power (hs : Scale Y Q n) (hC : 0 < C) (ht : 2 ≤ T)
    (hT : T ≤ (n:ℝ) ^ geometryCut r C) :
    T ^ C ≤ (n:ℝ) ^ geometryGain r := by
  have hN := hs.npos
  have hh := pow_le_pow_left₀ (by linarith) hT C
  rwa [← Real.rpow_mul_natCast hN.le, geometryCut,
    div_mul_cancel₀ _ (show (C:ℝ) ≠ 0 by positivity)] at hh

theorem power_inputs (hs : Scale Y Q n) (hC : 0 < C) (hb : 1 ≤ b) (ht : 2 ≤ T)
    (hT : T ^ C ≤ (n:ℝ) ^ geometryGain r) :
    T^C ≤ (n:ℝ)^densityGap ∧ T ≤ Y^smallLoss r ∧ T ≤ Y^b := by
  have hN : 1 ≤ (n:ℝ) := by linarith [hs.n16]
  have hy := hN.trans hs.size
  have h := (le_self_pow₀ (by linarith : 1 ≤ T) hC.ne').trans hT
  have he : T ≤ Y ^ smallLoss r := by
    apply h.trans
    exact (Real.rpow_le_rpow (zero_le_one.trans hN) hs.size (geometryGain_pos r).le).trans
      (Real.rpow_le_rpow_of_exponent_le hy (min_le_right _ _))
  refine ⟨hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_left _ _)), he, ?_⟩
  rw [← Real.rpow_natCast]
  exact he.trans (Real.rpow_le_rpow_of_exponent_le hy
    ((smallLoss_le _).trans (by exact_mod_cast hb)))

theorem output_radius (hs : Scale Y Q n) (N : ℕ) (hi : Poly.interpolation N ≤ Q)
    (hh : Q^20 ≤ h) (hT : T ^ C ≤ (n:ℝ) ^ geometryGain r) :
    max 1 (Poly.interpolation N * T^C) < h := by
  have hN : 1 ≤ (n:ℝ) := by linarith [hs.n16]
  have hQ : 1 ≤ Q := by linarith [hs.q16]
  have hQ₀ := hs.qpos
  have h₁ : Q ≤ h := (le_self_pow₀ hQ (show 20 ≠ 0 by decide)).trans hh
  have h₂ : T^C ≤ 3*Q := hT.trans ((Real.rpow_le_rpow_of_exponent_le hN
    (geometryGain_le r)).trans (by simpa only [Real.rpow_one] using hs.count))
  refine max_lt (by linarith [hs.q16]) ?_
  calc
    _ ≤ Poly.interpolation N * (3*Q) :=
      mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (Poly.interpolation_ge _))
    _ ≤ Q * (3*Q) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = 3 * Q^2 := by ring
    _ < Q * Q^2 := mul_lt_mul_of_pos_right (by linarith [hs.q16]) (by positivity)
    _ = Q^3 := by ring
    _ ≤ h := (pow_le_pow_right₀ hQ (by decide : 3 ≤ 20)).trans hh

variable {α ι : Type*} [Fintype α] {E : Edges ι} {X : ι → ℝ}
  {B : Bracket α} {D : ℝ}

def initialCharts (N : ℕ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D) (hh : 0 < h) :
    CentralLift.Charts ι α where
  pos := ⟨N, Q, 1, dyadicPrimes Q, X, 0, hp.hQ, zero_lt_one, hp.primes, hp.band, hp.sep⟩
  h := h
  hpos := hh
  B := B
  D := D
  hB := hB
  v := v
  z := z

omit [Fintype α] in
theorem nonempty_positions [Fintype ι] {P : Finset ℕ}
    (hp : Positions E X P Y Q) (hn : 0 < (P.card:ℝ))
    (hm : Y * (P.card:ℝ)^2 ≤ T * countEdges E univ univ) : Nonempty ι := by
  by_contra! h
  have hy := hp.ypos
  have hu : (univ : Finset ι) = ∅ := by ext x; exact isEmptyElim x
  rw [countEdges,hu,sum_empty,Nat.cast_zero,mul_zero] at hm
  exact (by positivity : 0 < Y * (P.card:ℝ)^2).not_ge hm

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.Sample.Suffix
/-! # The rounded suffix and its common prime band -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)
open Chowla.Prefix.Scheduled (cutoff cutoff_large)

abbrev Tail (Q : ℕ) := Fin (m Q - h Q) × Fin (k Q)
def offset (Q : ℕ) (i : Tail Q) : ℕ := (i.1.val+h Q)*k Q+i.2.val

theorem offset_injective (Q : ℕ) : Function.Injective (offset Q) := by
  intro x y hxy
  have hcmp (x y : Tail Q) (hlt : x.1.val < y.1.val) : offset Q x < offset Q y := by
    have hu := Nat.mul_le_mul_right (k Q) (show x.1.val+h Q+1 ≤ y.1.val+h Q by omega)
    rw [Nat.succ_mul] at hu
    unfold offset
    exact (Nat.add_lt_add_left x.2.isLt _).trans_le (hu.trans (Nat.le_add_right _ _))
  have hf : x.1.val = y.1.val := by
    rcases lt_trichotomy x.1.val y.1.val with lt | eq | gt
    · exact ((hcmp _ _ lt).ne hxy).elim
    · exact eq
    · exact ((hcmp _ _ gt).ne hxy.symm).elim
  unfold offset at hxy
  rw [hf] at hxy
  exact Prod.ext (Fin.ext hf) (Fin.ext (Nat.add_left_cancel hxy))

theorem offset_lo (Q : ℕ) (i : Tail Q) : h Q*k Q ≤ offset Q i :=
  (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)

theorem offset_hi (Q : ℕ) (i : Tail Q) : offset Q i < n Q := by
  have hu := Nat.mul_le_mul_right (k Q) (show i.1.val+h Q+1 ≤ m Q by
    have := i.1.isLt
    omega)
  rw [Nat.succ_mul] at hu
  exact (Nat.add_lt_add_left i.2.isLt _).trans_le hu

theorem card_tail_le (Q : ℕ) : Fintype.card (Tail Q) ≤ n Q := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem hm_lt : h Q < m Q := by
  have hh : (h Q:ℝ) < m Q := by linarith only [a.hhi,a.small₁,a.hw,mlo Q]
  exact_mod_cast hh

theorem card_tail : 3 ≤ Fintype.card (Tail Q) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hk : (3:ℝ) ≤ k Q := by linarith only [klo Q,a.hw]
  exact (show 3 ≤ k Q by exact_mod_cast hk).trans
    (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt a.hm_lt))

variable (s : Bins.Supply Q) (b : Label (s.segment (h Q) (m Q - h Q)))

theorem suffix_separate :
    StageBins.Separate (s.segment (h Q) (m Q - h Q)) :=
  by
    have := a.hm
    exact s.selection_separate _ (offset_injective Q)

theorem suffix_band : Bins.SeparatedBand (cutoff Q) (s.factor (h Q) (m Q-h Q) b)
    (chosen (s.segment (h Q) (m Q-h Q)) b) := by
  let d := s.factor (h Q) (m Q-h Q) b
  let v : Fin (m Q-h Q) → ℝ :=
    fun i => Fixed.X (chosen (s.stage (i.val+h Q)) (fun t => b (i,t)))
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (s.factor_pos ..)
  have hd' : (d:ℝ) = ∏ i, (⌊v i⌋₊:ℝ) := by
    unfold d Bins.Supply.factor
    rw [Nat.cast_prod]
    rfl
  have hv : Fixed.X (chosen (s.segment (h Q) (m Q-h Q)) b) = ∏ i, v i := by
    rw [Fixed.X,Fintype.prod_prod_type]
    rfl
  have hx : (cutoff Q:ℝ) ≤ X Q (h Q * k Q) := Nat.floor_le (X_pos ..).le
  refine ⟨(show 4 ≤ 200 by decide).trans (cutoff_large a.ranges),a.card_tail,
    s.selection_lower (offset Q) (offset_lo Q) hx b,?_,?_⟩
  · rw [hv,hd']
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun _ _ => Nat.floor_le (Fixed.X_pos _).le)
  · have ht : 1+1/(n Q:ℝ)^2 ≤ L Q :=
      le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (Nat.succ_ne_zero _)
    have hc := (pow_le_pow_right₀ (L_ge_one Q) (Nat.sub_le (m Q) (h Q))).trans a.L_m
    rw [hv]
    calc
      _ ≤ ∏ i, L Q * (⌊v i⌋₊:ℝ) := by
        refine prod_le_prod₀ (fun _ _ => (Fixed.X_pos _).le) (fun i _ => ?_)
        exact (s.stage_rounding (i.val+h Q) (fun t => b (i,t))).trans
          (mul_le_mul_of_nonneg_right ht (by positivity))
      _ = L Q ^ (m Q-h Q) * (d:ℝ) := by
        rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,hd']
      _ < _ := mul_lt_mul_of_pos_right (hc.trans_lt (by norm_num)) hd

theorem suffix_max :
    (s.factor (h Q) (m Q-h Q) b:ℝ) ≤ X Q (n Q) :=
  (a.suffix_band s b).lo.trans (s.selection_X _ (offset_injective Q) (offset_hi Q) b)

theorem suffix_d (c : Fixed.Choice (chosen (s.segment (h Q) (m Q-h Q)) b)) :
    Fixed.d (chosen (s.segment (h Q) (m Q-h Q)) b) c ≤ 3*s.factor (h Q) (m Q-h Q) b := by
  apply (a.suffix_band s b).d_upper c
  apply (s.selection_d_le (offset Q) b c).trans
  apply mul_le_mul_of_nonneg_right _ (Fixed.X_pos _).le
  apply le_trans _ a.L_m
  rw [L, ← pow_mul]
  apply pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
  apply le_trans (card_tail_le Q)
  rw [n, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem suffix_cap : Fixed.cap (chosen (s.segment (h Q) (m Q-h Q)) b) ≤ radius Q := by
  rw [Fixed.cap, Fintype.prod_prod_type]
  apply le_trans _ (a.suffix (fun i : Fin (m Q-h Q) => i.val+h Q)
    (by rw [Fintype.card_fin]; exact Nat.sub_le _ _))
  refine prod_le_prod₀ (fun _ _ => (Fixed.cap_pos _).le) (fun i _ => ?_)
  exact s.stage_cap (i.val+h Q) (by have := i.isLt; omega) (fun t => b (i,t))

omit a in theorem suffix_volume (i : Tail Q) :
    (n Q:ℝ)^6 ≤ (s.segment (h Q) (m Q-h Q) i).V := by
  have hv := s.volume (offset Q i)
  rw [v,ite_eq_right (not_lt.mpr (offset_lo Q i))] at hv
  exact hv

theorem suffix_budget :
    StageBins.budget (s.segment (h Q) (m Q-h Q)) ≤ 8 / (n Q:ℝ)^5 := by
  have hn := a.nq
  calc
    _ ≤ ∑ _i : Tail Q, 8 / (n Q:ℝ)^6 := by
      refine sum_le_sum fun i _ => div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (suffix_volume s i)
    _ ≤ n Q * (8 / (n Q:ℝ)^6) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_tail_le Q)) (by positivity)
    _ = _ := by field_simp

theorem suffix_error :
    exp (StageBins.budget (s.segment (h Q) (m Q-h Q))) - 1 ≤ 1 / u Q := by
  have hu := a.uq
  have hn := a.nq
  have h₁ : 16 * u Q ≤ (n Q:ℝ)^5 := by
    have h₂ : 16 ≤ u Q ^ 4 := by linarith only [pow_le_pow_left₀ (by norm_num) a.hu 4]
    apply le_trans _ (pow_le_pow_left₀ hu.le a.nlo 5)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h₂ hu.le
  have h₂ : 2 * (8 / (n Q:ℝ)^5) ≤ 1 / u Q := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hu]
    linarith only [h₁]
  apply le_trans (sub_le_sub (exp_le_exp.mpr (a.suffix_budget s)) (le_refl (1:ℝ)))
  exact exp_error (by positivity) h₂ (div_le_self (by norm_num) a.u1)

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.LastVariance
/-! # Removing the last slot from the actual prior -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
open Chowla.Entropy Chowla.Law
open Chowla.Entropy.StageBins (Label chosen)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Slot) (i : ι)

/-- Keep all earlier bins as the first component and expose one final bin. -/
def lastSplit : Label s ≃ Label (fun j : {j // j ≠ i} => s j) × (s i).Label :=
  (Equiv.piSplitAt i (fun j => (s j).Label)).trans (Equiv.prodComm ..)

private theorem extract (f : ι → ℝ) :
    (∏ x, f x) = (∏ x : {j // j ≠ i}, f x) * f i := by
  rw [← Finset.prod_subtype (p := fun j => j ≠ i) (univ.erase i) (by simp)]
  exact (prod_erase_mul _ _ (mem_univ i)).symm

theorem lastSplit_prior (x : Label s) : StageBins.prior s x =
    StageBins.prior (fun j : {j // j ≠ i} => s j) (lastSplit s i x).1 *
      (s i).prior (lastSplit s i x).2 :=
  extract i fun j => (s j).prior (x j)

theorem lastSplit_X (x : Label s) : Fixed.X (chosen s x) =
    Fixed.X (chosen (fun j : {j // j ≠ i} => s j) (lastSplit s i x).1) *
    ((s i).bin (lastSplit s i x).2).x :=
  extract i fun j => ((s j).bin (x j)).x

theorem lastSplit_variance {M : ℕ} [NeZero M] (P : Label s → ℕ)
    (hx : ∀ (b : Label (fun j : {j // j ≠ i} => s j)) (c : (s i).Label),
      (200 : ℝ)^4 * 2 ≤ ((s i).bin c).x ∧
      Fixed.X (chosen (fun j : {j // j ≠ i} => s j) b) ≤ ((s i).bin c).x)
    (hP : ∀ b, (P b:ℝ) ≤ Fixed.X (chosen s b) ∧ Fixed.X (chosen s b) < 2 * (P b:ℝ))
    (hd : ∀ b, ∀ p ∈ primes (P b), p ∣ M)
    (hne : ∀ b, (primes (P b)).Nonempty) :
    Haar.mean M (fun z => ((∑ b, StageBins.prior s b * markMean (P b) 0 z) - 1)^2) ≤
      512 / (s i).V := by
  let r := fun j : {j // j ≠ i} => s j
  let e := lastSplit s i
  let f := fun b : Label r => Fixed.X (chosen r b)
  have hf (b : Label r) : 1 ≤ f b := one_le_prod₀ fun j _ => (chosen r b j).hx
  have ht (b : Label r) (c : (s i).Label) :
      (P (e.symm (b,c)):ℝ) ≤ f b * ((s i).bin c).x ∧
      f b * ((s i).bin c).x < 2 * (P (e.symm (b,c)):ℝ) := by
    have h := hP (e.symm (b,c))
    rw [lastSplit_X s i] at h
    simp only [e,Equiv.apply_symm_apply] at h
    exact h
  have hw (z : ℕ) : (∑ b, StageBins.prior s b * markMean (P b) 0 z) =
      ∑ b : Label r × (s i).Label, (StageBins.prior r b.1 * (s i).prior b.2) *
        markMean (P (e.symm b)) 0 z := by
    refine Fintype.sum_equiv e _ _ fun b => ?_
    rw [Equiv.symm_apply_apply,lastSplit_prior s i]
  simp only [hw]
  exact Haar.variance_last (s i) (fun x => P (e.symm x)) f hf hx ht
    (fun x => hd _) (fun x => hne _) (StageBins.prior_nonneg r) (StageBins.prior_sum r)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem suffix_variance (g : Bins.Supply Q) {M : ℕ} [NeZero M]
    (hd : ∀ b, ∀ p ∈ primes (g.factor (h Q) (m Q-h Q) b), p ∣ M)
    (hne : ∀ b, (primes (g.factor (h Q) (m Q-h Q) b)).Nonempty) :
    Haar.mean M (fun z => ((∑ b, StageBins.prior (g.segment (h Q) (m Q-h Q)) b *
      markMean (g.factor (h Q) (m Q-h Q) b) 0 z) - 1)^2) ≤ 1 / u Q := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (offset Q)
    (show (univ : Finset (Tail Q)).Nonempty from Finset.card_pos.mp
      (by rw [card_univ]; exact lt_of_lt_of_le (by decide) a.card_tail))
  let t := fun j : {j // j ≠ i} => offset Q j
  have ht : Function.Injective t := (offset_injective Q).comp Subtype.val_injective
  have hlt (j : {j // j ≠ i}) : t j < offset Q i :=
    lt_of_le_of_ne (hi j (mem_univ _)) ((offset_injective Q).ne j.property)
  apply le_trans (lastSplit_variance (g.segment (h Q) (m Q-h Q)) i _
    (g.last_dominates t ht hlt) (fun b => ⟨(a.suffix_band g b).lo,(a.suffix_band g b).hi⟩)
    hd hne)
  have hu := a.uq
  have hn := a.nq
  have h₁ : 512 * u Q ≤ (n Q:ℝ)^6 := by
    have h₂ : 512 ≤ u Q ^ 5 := by linarith only [pow_le_pow_left₀ (by norm_num) a.hu 5]
    apply le_trans _ (pow_le_pow_left₀ hu.le a.nlo 6)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h₂ hu.le
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) (suffix_volume g i)) hu,one_mul]
  exact h₁.trans (suffix_volume g i)

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Prefix.Words
/-! # Reusing the actual block dictionaries in the row decoder

The row alphabet is the upper word and one residue. Both words used
in fitting are drawn from the original dictionaries. The final upper
window is shortened by monotonicity of the unnormalized error.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)
namespace Row

variable {H T P K M m F : ℕ} {cut : Cut} {Y : Obs}
    {B₀ R δ D t τ : ℝ} {W : ℕ → ℝ}
    {J : Type} [Fintype J] [DecidableEq J] {j : J → Bin}

abbrev Letter (a : Ascent.Code H) := ↥a.book

theorem card (a : Ascent.Code H) : Fintype.card (Letter a) = a.book.card :=
  Fintype.card_coe _

def pick (a : Ascent.Code H) (X n : ℕ) : Letter a := ⟨_, a.mem X n⟩

def unpack (a : Ascent.Code H) (z : Letter a) : Fin H → ℝ := z.val

theorem one (a : Ascent.Code H) (z : Letter a) (i : Fin H) : |unpack a z i| ≤ 1 :=
  a.bound _ z.property _

theorem shorten {l v : ℕ} (h : l ≤ v) (a : Ascent.Code H)
    (hy : UnitBound Y) (hw : Bdd fun _ n => W n) (hn : ∀ n, 0 ≤ W n) :
    Rows.err cut l W a.read (Rows.view H Y) ≤ v * Ascent.err cut v Y W a := by
  rw [← Rows.ascent_err cut v a hy hw]
  exact I_prefix cut h
    (Rows.bdd_distance hw (show Rows.One a.read from a.abs_le) (Rows.one_view hy H))
    (fun X n => Rows.distance_nonneg hn n _ _)

/-- The right-hand side of the normalized estimate for one row. -/
def price (cut : Cut) (T P : ℕ) (j : J → Bin) (W : ℕ → ℝ)
    (a : Ascent.Code H) (z : Ascent.Code (P*H)) (δ : ℝ) (Y : Obs) : ℝ :=
  250000 *
    (128 * Ascent.err cut (128*T) Y (Rows.lowerW j W P) a +
     128 * Ascent.err cut (128*(P*T)) Y (Rows.upperW j W) z + δ)

theorem bound [NeZero M]
    (s : Rows.Setting M P H m j W B₀ R δ)
    (a : Ascent.Code H) (z : Ascent.Code (P*H))
    (hT : 0 < T) (hy : Fit cut F Y τ)
    (hr : Rows.Rate B₀ R δ D t)
    (hcost : log ((a.book.card*a.book.card:ℕ):ℝ) + 18 ≤ t * H * δ)
    (hl : 3*P*(T*128) ≤ F) (hc : Rows.maxWeight P B₀ R * τ ≤ δ)
    [Nonempty (Letter a)] :
    Combine.before cut T P H W (s.record (pick z)) (s.decode (unpack a) (unpack z)) Y ≤
      price cut T P j W a z δ Y := by
  have hcost' : log (Fintype.card (Letter a × Letter a)) + 18 ≤ t * H * δ := by
    rw [Fintype.card_prod, card]
    exact hcost
  have hp := s.P_pos
  refine (s.before_rate (one a) (one z) (pick a) (pick z) hT hy hr hcost' hl hc).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) le_rfl) (by norm_num)
  · change Rows.err cut (T*128) (Rows.lowerW j W P) a.read (Rows.view H Y) / T ≤ _
    rw [Nat.mul_comm T 128, Rows.ascent_err cut _ a hy.bound s.lower_bdd, Nat.cast_mul]
    push_cast
    field_simp
    exact le_rfl
  · have hlen : T*P*32 ≤ 128*(P*T) := by
      rw [Nat.mul_comm P T, Nat.mul_comm 128]
      exact Nat.mul_le_mul_left _ (by decide)
    refine (div_le_div_of_nonneg_right
      (shorten (cut := cut) hlen z hy.bound s.upper_bdd s.upper_nonneg)
      (by positivity : 0 ≤ (T:ℝ)*P)).trans ?_
    push_cast
    field_simp
    exact le_rfl

omit [DecidableEq J] in
theorem size (z : Ascent.Code (P*H)) (hK : 200 ≤ K)
    (g : Bins.SeparatedBand K P j) (hlog : log P ≤ K)
    (hcost : (K:ℝ)^6 * log z.book.card ≤ P) (hs : Fixed.Separate j) :
    (K:ℝ)^5 * log (Fintype.card (Rows.Alphabet (Letter z) (3*K).factorial j)) ≤ P := by
  unfold Rows.Alphabet
  rw [Fintype.card_prod, card, Fintype.card_fin]
  exact Combine.record_size hK g.large hlog z.card_pos hcost
    (Nat.factorial_pos _) le_rfl hs g.record

end Row

end Chowla.Prefix
end
end

-- Chowla.Prefix.Assembly
/-! # Assembling the row records for every initial segment

The decoder, the alphabet and the estimate of its cost are all obtained
from a pair of actual block codes. No uniform error in the suffix label
is needed.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot}
    {J : Type} [Fintype J] [DecidableEq J] {j : J → Bin}
    {Q P K M : ℕ} {U V ε δ B₀ R D t τ : ℝ}
    {A : Finset ℕ} {cut : Cut} {Y : Obs}
    (G : Scale s Q P K) (hw : Sample.SeedWeights A U V ε Q)
    (a : ∀ b, Ascent.Code (G.H b)) (z : ∀ b, Ascent.Code (P * G.H b))

def rowCost (cut : Cut) (j : J → Bin) (δ : ℝ) (Y : Obs) : ℝ :=
  ∑ b, prior s b * Row.price cut (G.T b) P j ((G.family (ofWeights hw)).W b)
    (a b) (z b) δ Y

theorem messages [NeZero M]
    (g : Bins.SeparatedBand K P j) (hK : 200 ≤ K) (hlog : log P ≤ K)
    (l : ∀ b, Rows.Setting M P (G.H b) (3*K).factorial j
      ((G.family (ofWeights hw)).W b) B₀ R δ)
    (hr : Rows.Rate B₀ R δ D t)
    (ha : ∀ b, log (((a b).book.card*(a b).book.card:ℕ):ℝ) + 18 ≤ t * G.H b * δ)
    (hz : ∀ b, (K:ℝ)^6 * log (z b).book.card ≤ P)
    (hfit : ∀ b, Fit cut (3*P*(G.T b*128)) Y τ)
    (hc : Rows.maxWeight P B₀ R * τ ≤ δ) :
    G.Messages hw cut B₀ (G.rowCost hw a z cut j δ Y) Y := by
  let hn : ∀ b, Nonempty (Row.Letter (a b)) := fun b => ⟨Row.pick (a b) 0 0⟩
  let σ (b) := Rows.Alphabet (Row.Letter (z b)) (3*K).factorial j
  let r : Combine.Records (G.family (ofWeights hw)) B₀ σ := {
    pick := fun b => (l b).record (Row.pick (z b))
    row := fun b => (l b).decode (Row.unpack (a b)) (Row.unpack (z b))
    decodes := fun b => (l b).decodes _ _ (Row.one (a b)) }
  refine ⟨σ, inferInstance, r, fun b => Row.size (z b) hK g hlog (hz b) (l b).separate, ?_⟩
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (StageBins.prior_nonneg s b)
  exact Row.bound (l b) (a b) (z b) (G.time_pos b) (hfit b) hr (ha b) le_rfl hc

theorem messages_eventually [NeZero M]
    (g : Bins.SeparatedBand K P j) (hK : 200 ≤ K) (hlog : log P ≤ K)
    (l : ∀ b, Rows.Setting M P (G.H b) (3*K).factorial j
      ((G.family (ofWeights hw)).W b) B₀ R δ)
    (hr : Rows.Rate B₀ R δ D t)
    (ha : ∀ b, log (((a b).book.card*(a b).book.card:ℕ):ℝ) + 18 ≤ t * G.H b * δ)
    (hz : ∀ b, (K:ℝ)^6 * log (z b).book.card ≤ P) :
    ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      G.Messages hw cut B₀ (G.rowCost hw a z cut j δ Y) Y := by
  let w := Rows.maxWeight P B₀ R
  obtain ⟨b⟩ := (inferInstance : Nonempty (Label s))
  have hw₀ : 0 ≤ w := (l b).cap_nonneg
  have hw₁ : 0 < w + 1 := by linarith
  have ht := div_pos hr.small hw₁
  have hlim : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      ∀ b, Fit cut (3*P*(G.T b*128)) Y (δ/(w+1)) :=
    Filter.eventually_all.mpr fun _ => Ascent.eventually_fit cut _ ht
  have hprec : w * (δ/(w+1)) ≤ δ :=
    (mul_le_mul_of_nonneg_right (show w ≤ w+1 by linarith) ht.le).trans_eq
      (mul_div_cancel₀ _ hw₁.ne')
  exact hlim.mono fun _ hf => G.messages hw a z g hK hlog l hr ha hz hf hprec

end Scale

end Chowla.Prefix
end
end

-- Chowla.Prefix.FinalRows
/-! # The fitted messages obtained from the two ascent dictionaries

All count and decoder bounds are discharged using the deterministic
schedule. The only remaining estimate is the mean of the two risks
with the appropriate weights.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Scheduled

variable {Q N : ℕ} {δ ξ ε : ℝ} {cut : Cut}
    {s : Bins.Supply Q} (a : Ready N Q ε) (x : Ascent.Books s cut δ)

/-- Slots of the suffix. -/
abbrev later (s : Bins.Supply Q) := s.segment (h Q) (m Q - h Q)

/-- The candidate cost at one suffix label after averaging all prefixes. -/
def postCost (ξ : ℝ) (Y : Obs) (j : Ascent.Post s) : ℝ :=
  ∑ b, prior (slots s) b * Row.price cut (Ascent.T s b) (Ascent.P s j) (chosen (later s) j)
    (Ascent.old s x.A x.U x.V b) (x.lower b) (x.upper j b) ξ Y

theorem cutoff_band (hQ : Large Q) (s : Bins.Supply Q) (j : Ascent.Post s) :
    cutoff Q ^ 6 ≤ Ascent.P s j :=
  (Nat.pow_le_pow_right (show 0 < cutoff Q from
    (show 0 < 200 by decide).trans_le (cutoff_large hQ.ranges)) (show 6 ≤ 9 by decide)).trans
    (hQ.suffix_band s j).large

theorem suffix_large (hQ : Large Q) (s : Bins.Supply Q) (j : Ascent.Post s) :
    ∀ p ∈ Fixed.S (chosen (later s) j), 3 * cutoff Q < p := by
  intro p hp
  have hk := cutoff_large hQ.ranges
  refine lt_trans ?_ ((hQ.suffix_band s j).lower p hp)
  have h : 3*cutoff Q < cutoff Q^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact h.trans_le (Nat.pow_le_pow_right (by omega) (by decide))

/-- The fit limit is taken after both code families have been produced. -/
theorem Ready.messages (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hK : 1 / (cutoff Q:ℝ) ≤ ξ)
    (hs : 480 * rho Q (h Q) * radius Q ≤ ξ^3) (j : Ascent.Post s) :
    ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      (scale a.large s (cutoff_band a.large s j)).Messages x.seed cut
        (B Q (x.V / Divisors.mass x.A) (h Q)) (postCost x ξ Y j) Y := by
  let P := Ascent.P s j
  let G := scale a.large s (cutoff_band a.large s j)
  let M := (2*P).factorial
  have : NeZero M := ⟨(Nat.factorial_pos _).ne'⟩
  have hX := a.large.suffix_max s j
  have hg := a.large.suffix_band s j
  have hc := a.comparison _ _ x.seed.capLo x.seed.capHi (cutoff_band a.large s j) hX
  have l := fun b => a.setting s (cutoff_band a.large s j) hX x.seed b
    (M := M) (dvd_refl _) (chosen (later s) j) ((a.large.suffix_separate s).fixed j)
    hg.d_lower (a.large.suffix_d s j) (suffix_large a.large s j) hg.upper
    (a.large.suffix_cap s j) (a.large.radius_log (Nat.cast_pos.mpr hc.band_pos) hX) hK
  exact G.messages_eventually x.seed x.lower (x.upper j) hg hc.length hc.log l
    (a.large.rate x.seed.capLo hξ hξ')
    (fun b => a.large.pair_cost x.seed.capLo x.seed.capHi hs (x.length b)
      (x.lower b).card_pos (x.lower_cost b))
    (fun b => a.large.upper_cost x.seed.capLo (G.length b) (Nat.floor_le (X_pos ..).le)
      (x.upper j b).card_pos (x.upper_cost j b))

include a in
theorem Ready.select_books (hε : 0 < ε) (hδ : δ ≤ ε)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hK : 1 / (cutoff Q:ℝ) ≤ ξ)
    (hs : 480 * rho Q (h Q) * radius Q ≤ ξ^3)
    (he : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      ∑ j, prior (later s) j * postCost x ξ Y j ≤ ε^2 / 8192) :
    Combine.Candidate cut ε N (ε^2/8192) := by
  refine a.select hε s x.seed hδ (prior (later s)) (StageBins.prior_nonneg _)
    (StageBins.prior_sum _) (Ascent.P s) (cutoff_band a.large s) (a.large.suffix_max s) ?_
  have hall := Filter.eventually_all.mpr (a.messages x hξ hξ' hK hs)
  exact (hall.and he).mono fun Y h => ⟨postCost x ξ Y, h.1, h.2⟩

end Scheduled

end Chowla.Prefix
end
end

-- Chowla.Rows.Prices
/-! # Pool the error of the actual record prices over the two sets of labels -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open StageBins (Label chosen prior)
open Chowla.Sample.Schedule

variable {r E₀ E₁ ξ : ℝ}

private theorem linear_avg {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∑ i, w i = 1)
    (X Y : α → ℝ) (ξ : ℝ) :
    (∑ i, w i * (250000 * (128 * X i + 128 * Y i + ξ))) =
      250000 * (128 * (∑ i, w i * X i) + 128 * (∑ i, w i * Y i) + ξ) := by
  simp only [mul_left_comm (w _) (250000:ℝ), ← mul_sum, mul_add,
    sum_add_distrib, mul_left_comm (w _) (128:ℝ), ← sum_mul, hw, one_mul]

theorem pool_numbers {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∑ i, w i = 1) (hv : ∑ i, v i = 1)
    (hw₀ : ∀ i, 0 ≤ w i)
    (X Y : α → β → ℝ) (A : α → ℝ) (ξ : ℝ)
    (hx : ∀ i, (∑ j, v j * X i j) ≤ 4 * A i + 12 * r)
    (h₀ : (∑ i, w i * A i) ≤ E₀)
    (h₁ : (∑ j, v j * ∑ i, w i * Y i j) ≤ E₁) :
    (∑ j, v j * ∑ i, w i * (250000 * (128 * X i j + 128 * Y i j + ξ))) ≤
      250000 * (128 * (4*E₀ + 12*r) + 128 * E₁ + ξ) := by
  have hX : (∑ i, w i * ∑ j, v j * X i j) ≤ 4 * E₀ + 12 * r := by
    refine le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw₀ i))) ?_
    simp only [mul_add, sum_add_distrib, ← sum_mul, hw, one_mul, mul_left_comm (w _) (4:ℝ),
      ← mul_sum]
    linarith only [h₀]
  have he : (∑ j, v j * ∑ i, w i * X i j) = ∑ i, w i * ∑ j, v j * X i j := by
    simp only [mul_sum, mul_left_comm (v _) (w _)]
    exact sum_comm
  have ha (j) := linear_avg w hw (fun i => X i j) (fun i => Y i j) ξ
  simp_rw [ha]
  rw [linear_avg _ hv, he]
  linarith only [hX, h₁]

/-- The two errors that the ascent actually supplies can be pooled
before the common suffix is selected. -/
theorem pooled_prices {Q : ℕ} {u : Cut} {ε : ℝ}
    {s : Bins.Supply Q} (books : Ascent.Books s u ε) (Y : Obs) (ξ : ℝ)
    (hx : ∀ b, (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      Ascent.err u (128*Ascent.T s b) Y
        (lowerW (chosen (s.segment (h Q) (m Q-h Q)) j)
          (Ascent.old s books.A books.U books.V b) (Ascent.P s j)) (books.lower b)) ≤
        4 * Ascent.err u (128*Ascent.T s b) Y
          (Ascent.old s books.A books.U books.V b) (books.lower b) + 12*r)
    (h₀ : (∑ b, prior (s.block (h Q)) b *
      Ascent.err u (128*Ascent.T s b) Y
        (Ascent.old s books.A books.U books.V b) (books.lower b)) ≤ E₀)
    (h₁ : (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      ∑ b, prior (s.block (h Q)) b * Ascent.err u (128*(Ascent.P s j*Ascent.T s b)) Y
        (Ascent.total s books.A books.U books.V j b) (books.upper j b)) ≤ E₁) :
    (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      ∑ b, prior (s.block (h Q)) b * Prefix.Row.price u (Ascent.T s b) (Ascent.P s j)
        (chosen (s.segment (h Q) (m Q-h Q)) j) (Ascent.old s books.A books.U books.V b)
        (books.lower b) (books.upper j b) ξ Y) ≤
      250000 * (128 * (4*E₀ + 12*r) + 128 * E₁ + ξ) :=
  pool_numbers (prior (s.block (h Q))) (prior (s.segment (h Q) (m Q-h Q)))
    (StageBins.prior_sum _) (StageBins.prior_sum _) (StageBins.prior_nonneg _)
    (fun b j => Ascent.err u (128*Ascent.T s b) Y
      (lowerW (chosen (s.segment (h Q) (m Q-h Q)) j)
        (Ascent.old s books.A books.U books.V b) (Ascent.P s j)) (books.lower b))
    (fun b j => Ascent.err u (128*(Ascent.P s j*Ascent.T s b)) Y
      (Ascent.total s books.A books.U books.V j b) (books.upper j b))
    (fun b => Ascent.err u (128*Ascent.T s b) Y
      (Ascent.old s books.A books.U books.V b) (books.lower b)) ξ hx h₀ h₁

end Chowla.Rows
end
end
