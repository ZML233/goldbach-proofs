import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A029StepDrop
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A085LocalLift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A086Transport

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.MarkedGraph.Affine
/-! # Extending a local pair along an affine prime row -/

noncomputable section
noncomputable section

open OAI.Erdos3
open Real (exp exp_pos exp_le_exp exp_add add_one_le_exp)
open scoped TensorProduct
namespace ArrayChowla.LocalLift
open Transport (Quality Slow SmallGrid affineCost progression)

private lemma wrapped_read {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (z : Transport.Orbit D.filtration.realification)
    (i : ℕ) :
    (QuotientGroup.mk (Freeze.valAt D i (Transport.wrap D.filtration z)) : D.Space) =
      OrbitNet.point D.filtration.realification D.realLattice z i := by
  simp only [Freeze.valAt,Transport.wrap,MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_ofClass,MulEquiv.symm_apply_apply,OrbitNet.point]

/-- Extend the slow factor by inverse substitution. For the rational factor only
the residual in the projection kernel is reindexed modulo its short period. -/
theorem affine_extension (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e k : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M} {u : ℝ},
      1 ≤ u → ∀ (A : Data D B π k u) (P H p : ℕ), 0 < H → exp ((u+C)^C) < P →
      p ∈ Law.primes P → ∀ (b : Fin p) (a r : Transport.Orbit D.filtration.realification)
      (Y : ℕ), (Y:ℝ) ≤ exp u → Quality D.filtration D.basis H Y a r →
      ∀ (x y : Transport.Orbit B.filtration.realification),
      A.orbit.π a = progression B.filtration.realification p b x →
      A.orbit.π r = progression B.filtration.realification p b y →
      ∀ r₀ : Transport.Orbit D.filtration.realification, A.orbit.π r₀ = y →
      SmallGrid D.filtration D.basis u r₀ →
      ∃ a' r', A.orbit.π a' = x ∧ A.orbit.π r' = y ∧ A.affine.line b a' = a ∧
      (∀ i, A.orbit.read (A.affine.line b r') i = A.orbit.read r i) ∧ ∃ X : ℕ,
      (X:ℝ) ≤ exp ((u+C)^C) ∧ Quality D.filtration D.basis (↑(P*H):ℝ) X a' r' := by
  obtain ⟨K,hK,hgrid⟩ := Transport.period_extension s
  obtain ⟨J,hJ,hperiod⟩ := Freeze.exists_period s
  let W := (s+1)*2^s*4^s
  let R : Polynomial ℕ := ((Polynomial.X + Polynomial.C K)^K + Polynomial.C J)^J +
    Polynomial.C W + Polynomial.X
  obtain ⟨C,hC,hbud⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e k D B π u hu A P H p hH hP hp b a r Y hY hQ x y ha hr r₀ hr₀ h₀
  have hu₀ := zero_le_one.trans hu
  have hbig : ((u+K)^K + J)^J + W + u ≤ (u+C)^C := by
    simpa only [R,Polynomial.eval₂_add,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,
      Nat.coe_castRingHom] using hbud u hu₀
  have hKbig : u ≤ (u+K)^K :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_self_pow₀ (hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) (by omega))
  have hJbig : (u+K)^K ≤ ((u+K)^K + J)^J :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_self_pow₀ ((hu.trans hKbig).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) (by omega))
  have hcost : ((u+K)^K + J)^J ≤ (u+C)^C := by linarith [Nat.cast_nonneg (α := ℝ) W]
  have hP' : 0 < P := Nat.cast_pos.mp ((exp_pos _).trans hP)
  obtain ⟨hs,q,hq,hqY,hg⟩ := hQ
  obtain ⟨a',hax,ha',hs'⟩ := A.affine.smooth b
    (bound := Slow D.filtration D.basis ((P:ℝ)*H) (affineCost s Y))
    ha (Transport.progression_injective B.filtration.realification p b)
    ⟨Transport.reverse D.filtration.realification p b a, Transport.progression_reverse b a,
      hs.inverse_progression (Nat.one_le_cast.mpr hH) hP' hp b⟩
  have hsmall : SmallGrid D.filtration D.basis u r :=
    ⟨q,hq,(Nat.cast_le.mpr hqY).trans hY,hg⟩
  let z := (progression D.filtration.realification p b r₀)⁻¹ * r
  obtain ⟨⟨m,hm,hmB,hmz⟩,hres⟩ := hgrid D A.source h₀ hsmall b
  obtain ⟨t,ht,htB,hcos⟩ := hperiod D ((u+K)^K) (hu.trans hKbig)
    (A.source.mono _ hKbig) m hm hmB
  have htp : t < p := Nat.cast_lt.mp <| htB.trans_lt <| (exp_le_exp.mpr hcost).trans_lt
    (hP.trans_le (Nat.cast_le.mpr (Law.mem_primes.mp hp).1.1))
  have hread : ∀ n m, n ≡ m [MOD t] → A.orbit.read z n = A.orbit.read z m := by
    intro n m hnm
    have he := hcos (Transport.wrap D.filtration z) (Transport.wrapped_grid.mp hmz) n m hnm
    rw [wrapped_read,wrapped_read] at he
    exact he
  obtain ⟨r',hry,hr',q',hq',hqB,hg'⟩ := A.affine.rational b
    (bound := SmallGrid D.filtration D.basis ((u+K)^K))
    (Law.mem_primes.mp hp).2 hr r₀ hr₀ z rfl ht htp hread (fun a _ c _ => hres a c)
  refine ⟨a',r',hax,hry,ha',hr',max (affineCost s Y) q',?_,?_,q',hq',le_max_right _ _,hg'⟩
  · rw [Nat.cast_max]
    refine max_le ?_ (hqB.trans (exp_le_exp.mpr (hJbig.trans hcost)))
    have hW : (W:ℝ) + u ≤ (u+C)^C := by linarith
    apply le_trans _ (exp_le_exp.mpr hW)
    have he : affineCost s Y = W*Y := by unfold affineCost W; rw [mul_right_comm _ Y]
    rw [he,Nat.cast_mul,exp_add]
    exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) hY
      (Nat.cast_nonneg _) (exp_pos _).le
  · rw [Nat.cast_mul]
    exact hs'.mono (le_max_left _ _)

end ArrayChowla.LocalLift
end
end

-- Chowla.Direct.Tuple
/-! # The filtered product manifold and its projections -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct

namespace ArrayChowla.Direct

namespace Joint

open NilpotentLieFiltration (piRealOrbit piRealOrbit_project_log)

variable {ι : Type} [Fintype ι] {s : ℕ} {d : ι → ℕ} (D : ∀ i, Geometry s (d i))

abbrev factors (i : ι) := (D i).model

def space : Geometry s (Fintype.card (Σ i, Fin (d i))) := by
  let : FiniteDimensional ℚ (∀ i, (D i).L) :=
    (productFinBasis (factors D)).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) :=
    realification_moduleTopology_t2 (productFinBasis (factors D))
  exact { L := ∀ i, (D i).L, model := pi (factors D) }

def projection (i : ι) : (space D).L →ₗ⁅ℚ⁆ (D i).L :=
  liePiEval (M := fun j => (D j).L) i

theorem layers (i : ι) (j : ℕ) (x : (space D).L)
    (hx : x ∈ (space D).model.filtration.layer j) :
    projection D i x ∈ (D i).model.filtration.layer j :=
  (NilpotentLieFiltration.mem_pi_layer (fun a => (D a).model.filtration) j x).mp hx i

def project (i : ι) : (space D).Orbit →* (D i).Orbit :=
  projectOrbit (space D).model.filtration (D i).model.filtration (projection D i) (layers D i)

def combine (g : ∀ i, (D i).Orbit) : (space D).Orbit :=
  piRealOrbit (fun i => (D i).model.filtration) g

theorem project_combine (i : ι) (g : ∀ i, (D i).Orbit) :
    project D i (combine D g) = g i := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  exact piRealOrbit_project_log (fun a => (D a).model.filtration) g i

end Joint
end ArrayChowla.Direct
end
end

-- Chowla.Minimax.Factors
/-! # From the subgroup criterion to local factors

Membership of the middle polynomial in a rational subgroup is used
coefficient by coefficient. On the restricted subgroup the image of
each layer is exactly the intersection with the original layer.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open Real (exp)
open scoped TensorProduct
namespace ArrayChowla.Minimax
open LocalLift
open Transport (Quality deg wrap)
variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p H u : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

theorem subgroup_layers (F : NilpotentLieFiltration L s) (K : LieSubalgebra ℚ L) :
    ∀ j, ∀ x ∈ (F.restrictLieSubalgebra K).layer j, K.incl x ∈ F.layer j :=
  fun _ _ hx => hx

abbrev subgroupOrbit (F : NilpotentLieFiltration L s) (K : LieSubalgebra ℚ L) :=
  Direct.projectOrbit (F.restrictLieSubalgebra K) F K.incl (subgroup_layers F K)

theorem inside_range {K : LieSubalgebra ℚ L}
    (y : Transport.Orbit D.filtration.realification)
    (hy : StepDrop.Inside D K (wrap D.filtration y)) :
    y ∈ (subgroupOrbit D.filtration K).range := by
  have hl (j : ℕ) :
      ((D.filtration.restrictLieSubalgebra K).layer j).map K.incl.toLinearMap =
        D.filtration.layer j ⊓ K.toSubmodule := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv,v.property⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨⟨x,hx'⟩,hx,rfl⟩
  rw [subgroupOrbit,projection_range (D.filtration.restrictLieSubalgebra K) D.filtration
    K.incl (subgroup_layers D.filtration K),Transport.Target.mem_group]
  intro a
  change coefficients y.log a ∈ (((D.filtration.restrictLieSubalgebra K).layer
    (deg a)).map K.incl.toLinearMap).baseChange ℝ
  rw [hl,realification_inf]
  exact ⟨(D.filtration.realification.adapted_iff_coefficients _ _).mp y.adapted a,hy a⟩

theorem split_quality {K : LieSubalgebra ℚ L} (hH : 0 < H)
    {x : Transport.Orbit D.filtration.realification}
    (hs : StepDrop.Split D (wrap D.filtration x) K H u) :
    ∃ a y r, Quality D.filtration D.basis H ⌈exp u⌉₊ a r ∧
      a * subgroupOrbit D.filtration K y * r = x := by
  obtain ⟨a,y,r,m,he,ha,hm,hm',hr,hy⟩ := hs
  let W := wrap D.filtration
  obtain ⟨z,hz⟩ := inside_range (D:=D) (K:=K) (W.symm y) hy
  refine ⟨W.symm a,z,W.symm r,⟨?_,m,hm,Nat.cast_le.mp (hm'.trans (Nat.le_ceil _)),
    Transport.wrapped_grid.mpr hr⟩,?_⟩
  · exact (Transport.wrapped_slow hH).mpr
      (D.filtration.polynomialSlowBound_mono D.basis StepDrop.wt
        (fun _ => H) (fun _ => hH) (Nat.le_ceil _) a ha)
  · rw [hz,← map_mul,← map_mul,he]
    exact W.symm_apply_apply x

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem factors_of_split (A : Data D B π k p) {N Q r : ℕ} (hH : 0 < H)
    {K : LieSubalgebra ℚ L} {b : Fin r} {x : Transport.Orbit D.filtration.realification}
    {g : Transport.Orbit B.filtration.realification}
    (hs : StepDrop.Split D (D.filtration.realification.polynomialOrbitCoordinates
      StepDrop.wt x) K H u)
    (hx : A.orbit.π x = Transport.progression B.filtration.realification r b g)
    (F : ℕ → D.Space → ℂ) :
    (A.orbit.factors (Transport.progression B.filtration.realification) g N Q
      (subgroupOrbit D.filtration K) (Quality D.filtration D.basis H ⌈exp u⌉₊))
        r b F (A.orbit.read x) := by
  obtain ⟨a,y,z,hq,he⟩ := split_quality (D:=D) (x:=x) hH hs
  exact ⟨a,y,z,hq,(congrArg A.orbit.π he).trans hx,congrArg A.orbit.read he⟩

end ArrayChowla.Minimax
end
end

-- Chowla.Minimax.Rebase
/-! # Starting a lift step in a basis adapted to the filtration

Changing the basis leaves the lattice and polynomial trajectories
unchanged. We estimate the new matrix of the projection in the source
coordinates and enlarge the allowed Lipschitz constant and test budget
once. The target model and the child list stay exactly the same.
-/

noncomputable section

noncomputable section
open OAI.Erdos3
open Real (exp exp_pos exp_le_exp exp_add one_le_exp_iff add_one_le_exp)
open scoped TensorProduct

namespace ArrayChowla.Minimax
open LocalLift Law
variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {d e s k Q : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

private theorem adapted_height (A : Data D B π k p) (hp : 2 ≤ p)
    (R : Adapted.Control D p d) (i : Fin e) (j : Fin d) :
    rationalLogHeight (B.basis.repr (π (R.model.basis j)) i) ≤ (p+3)^14 := by
  have h : p ≤ p+1 := by linarith
  have hb := linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap
    (by linarith : 0 ≤ p+1) (by rw [Fintype.card_fin]; exact A.source.1.trans h)
    (fun j i => (A.height i j).trans h) (R.model.basis j) (R.forward_height j) i
  rw [show p+1+2 = p+3 by ring] at hb
  exact hb.trans (pow_le_pow_right₀ (by linarith) (by decide))

private theorem budget_cost (hp : 2 ≤ p) (hq : (Q:ℝ) ≤ exp p) :
    ((Q * (⌈exp ((p+3)^11)⌉₊ + 1) : ℕ):ℝ) ≤ exp ((p+3)^14) := by
  have h : 1 ≤ p+3 := by linarith
  have h₀ : 0 ≤ (p+3)^11 := by positivity
  have h₁ : 1 ≤ exp ((p+3)^11+1) := one_le_exp_iff.mpr (by linarith)
  have h₂ : (⌈exp ((p+3)^11)⌉₊:ℝ) + 1 ≤ exp ((p+3)^11+2) := by
    rw [show (p+3)^11+2 = (p+3)^11+1+1 by ring,exp_add _ 1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) (exp_pos _).le)
    linarith only [h₁, ceil_exp_le_exp_add_one h₀]
  push_cast
  refine (mul_le_mul hq h₂ (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add]
  have hz : p+3 ≤ (p+3)^11 := le_self_pow₀ h (by decide)
  apply exp_le_exp.mpr
  calc
    _ ≤ 2*(p+3)^11 := by linarith
    _ ≤ (p+3)*(p+3)^11 := mul_le_mul_of_nonneg_right (by linarith) h₀
    _ = (p+3)^12 := by ring
    _ ≤ _ := pow_le_pow_right₀ h (by decide)

private theorem step_dist {G : Type*} {J : Type*} {X : Type*} [Group G] [Group J] (Z : Orbit G J X)
    (d' : X → X → ℝ) (nn : ∀ x y, 0 ≤ d' x y)
    (K : ℕ) (hd : ∀ x y, Z.d x y ≤ K * d' x y)
    (l : Transport.Action G) (g : G) (P N Q : ℕ) :
    let Z' : Orbit G J X := {Z with d := d', nonneg := nn}
    ∀ gap loss m A₁,
      (Z'.problem l g N (Q*(K+1))).Step (primes P) N gap loss m A₁ →
      (Z.problem l g N Q).Step (primes P) N gap loss m A₁ := by
  intro Z'
  rintro gap loss m A₁ ⟨E,hE,S,hS,hA,htr⟩
  refine ⟨E,hE,S,hS,hA,?_⟩
  intro q b hb F hF u hu
  have hd' : Distortion N 1 K Z.d d' (fun _ x => x) := by
    intro n _ j _ _ x y
    exact (hd x y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg _)) (Nat.cast_nonneg _))
  have hK : Q ≤ Q * (K+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
  have hF' : LocalSieve.Allowed N (Q * (K+1)) d' F :=
    pullback (d:=Z.d) hF (fun _ x => x) Nat.one_pos nn hd'
      ((Nat.mul_one _).trans_le hK) le_rfl
  exact htr q b hb F hF' u hu

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem rebase (A : Data D B π k p) (hp : 2 ≤ p) {g} (hg : g ∈ A.orbit.π.range)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ exp p) (P H : ℕ) :
    ∃ D' : RationalFilteredNilmanifold L s d, ∃ w : Fin d → ℕ,
      (∀ j, D'.filtration.layer j = Submodule.span ℚ (D'.basis '' {i | j ≤ w i})) ∧
      ∃ A' : Data D' B π k ((p+3)^14), ∃ Q' : ℕ, 1 ≤ Q' ∧
        (Q':ℝ) ≤ exp ((p+3)^14) ∧ g ∈ A'.orbit.π.range ∧
        ∀ gap loss m A₁,
          (A'.orbit.problem (Transport.progression B.filtration.realification)
            g (P*H) Q').Step (primes P) (P*H) gap loss m A₁ →
          (A.orbit.problem (Transport.progression B.filtration.realification)
            g (P*H) Q).Step (primes P) (P*H) gap loss m A₁ := by
  obtain ⟨R⟩ := Adapted.exists_control D (by linarith) A.source
  have h : 1 ≤ p+3 := by linarith
  have h₀ : p ≤ (p+3)^14 := (by linarith : p ≤ p+3).trans (le_self_pow₀ h (by decide))
  let A' : Data R.model B π k ((p+3)^14) :=
    ⟨R.geometry.mono _ (pow_le_pow_right₀ h (by decide)), A.target.mono _ h₀,
      adapted_height A hp R, A.layers, A.kernel⟩
  let K := ⌈exp ((p+3)^11)⌉₊
  have hK : Q ≤ Q * (K+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
  refine ⟨R.model,R.weight,R.model_layers,A',Q * (K+1),hQ.trans hK,
    budget_cost hp hq,hg,?_⟩
  have hd (x y : D.Space) : A.orbit.d x y ≤ K * A'.orbit.d x y :=
    (R.original_dist_le x y).trans (mul_le_mul_of_nonneg_right
      (Nat.le_ceil _) (A'.orbit.nonneg x y))
  exact step_dist A.orbit A'.orbit.d A'.orbit.nonneg K hd
    (Transport.progression B.filtration.realification) g P (P*H) Q

end ArrayChowla.Minimax
end
end
