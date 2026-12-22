import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A029StepDrop
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A082Direct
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

-- Chowla.Freeze.Distortion
/-! # Time-dependent maps between intrinsic orbit problems -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace ArrayChowla.Freeze

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e q t N M : ℕ} {U V : ℝ}
  (E : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
  (ι : K →ₗ⁅ℚ⁆ L) (hι : ∀ j x, x ∈ E.filtration.layer j → ι x ∈ D.filtration.layer j)

abbrev orbitCoord (a : Transport.Orbit D.filtration.realification) : Poly D :=
  D.filtration.realification.polynomialOrbitCoordinates wt a

def Pullback (N t M : ℕ) (a r : Transport.Orbit D.filtration.realification) : Prop :=
  ∃ φ : ℕ → E.Space → D.Space,
    (let := D.metricSpace
     let := E.metricSpace
     LocalLift.Distortion N t M dist dist φ) ∧
    ∀ u : Transport.Orbit E.filtration.realification, ∀ n < N,
      φ n (OrbitNet.point E.filtration.realification E.realLattice u n) =
        OrbitNet.point D.filtration.realification D.realLattice
          (a * Direct.projectOrbit E.filtration D.filtration ι hι u * r) n

theorem pullback_of_maps (a r : Transport.Orbit D.filtration.realification)
    (hN : 0 < N) (hu : U ≤ M) (hv : V ≤ M)
    (hm : Maps E D ι q U V)
    (hs : ∀ n < N, Bounded D (valAt D n (orbitCoord D a)) U)
    (hd : ∀ x < N, ∀ y < N, ∀ δ : ℝ, 0 ≤ δ → |(x:ℝ)-y| ≤ N*δ →
      let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ)
      dist (valAt D x (orbitCoord D a)) (valAt D y (orbitCoord D a)) ≤ U*δ)
    (hr : D.filtration.PolynomialRationalGrid D.basis wt q (orbitCoord D r))
    (ht : ∀ n m : ℕ, n % t = m % t → (QuotientGroup.mk (valAt D n (orbitCoord D r)) : D.Space) =
      QuotientGroup.mk (valAt D m (orbitCoord D r))) :
    Pullback E D ι hι N t M a r := by
  classical
  let A := fun n => valAt D n (orbitCoord D a)
  let R := fun n => valAt D n (orbitCoord D r)
  let := D.metricSpace
  let := E.metricSpace
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hf (n : ℕ) : ∃ f : E.Space → D.Space,
      (∀ x y, dist (f x) (f y) ≤ V * dist x y) ∧
      ∀ z : E.RealGroup, f (QuotientGroup.mk z) =
        QuotientGroup.mk (A (n % N) * incl E D ι z * R (n % N)) :=
    hm _ _ (hs _ (Nat.mod_lt n hN)) (grid_value hr _)
  choose φ hφ hread using hf
  have he (n : ℕ) (hn : n < N) (z : E.RealGroup) :
      φ n (QuotientGroup.mk z) = QuotientGroup.mk (A n * incl E D ι z * R n) := by
    simpa only [Nat.mod_eq_of_lt hn] using hread n z
  refine ⟨φ,?_,?_⟩
  · intro n hn m hmn hnm x y
    let δ := |(n:ℝ)/N - (m:ℝ)/N|
    have hδ : 0 ≤ δ := abs_nonneg _
    have heq : |(n:ℝ)-m| ≤ N*δ := by
      have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
      unfold δ
      rw [← sub_div,abs_div,abs_of_pos hN',mul_div_cancel₀ _ hN'.ne']
    have htime : dist (φ n x) (φ m x) ≤ U*δ := by
      obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective x
      rw [he n hn,he m hmn]
      exact (dist_change D _ _ _ _ _ (ht n m hnm)).trans (hd _ hn _ hmn δ hδ heq)
    refine (dist_triangle _ (φ m x) _).trans ?_
    rw [mul_add]
    exact add_le_add (htime.trans (mul_le_mul_of_nonneg_right hu hδ))
      ((hφ _ x y).trans (mul_le_mul_of_nonneg_right hv dist_nonneg))
  · intro u n hn
    unfold OrbitNet.point
    rw [he n hn,map_mul,map_mul,Direct.projectOrbit_eval]
    rfl

end ArrayChowla.Freeze
end
end

-- Chowla.Freeze.Pullbacks
/-! # One child model per denominator, selected before the trajectories -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.Freeze

private theorem pullback_limits (a b c d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p+a)^a ≤ (p+C)^C ∧ Real.exp ((p+b)^b) ≤ Real.exp ((p+C)^C) ∧
        ∃ M : ℕ, (M:ℝ) ≤ Real.exp ((p+C)^C) ∧
          Real.exp ((p+c)^c) ≤ M ∧ Real.exp ((p+d)^d) ≤ M := by
  let X : Polynomial ℕ := Polynomial.X
  let U := (X+Polynomial.C a)^a + (X+Polynomial.C b)^b +
    (X+Polynomial.C c)^c + (X+Polynomial.C d)^d
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (U+1)
  refine ⟨C,hC,fun p hp => ?_⟩
  let u := (p+a)^a + (p+b)^b + (p+c)^c + (p+d)^d
  have hu : 0 ≤ u := by unfold u; positivity
  have ha : 0 ≤ (p+a)^a := by positivity
  have hb : 0 ≤ (p+b)^b := by positivity
  have hc : 0 ≤ (p+c)^c := by positivity
  have hd : 0 ≤ (p+d)^d := by positivity
  have ht : u+1 ≤ (p+C)^C := by simpa [U,X,u,Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨?_,Real.exp_le_exp.mpr ?_,⌈Real.exp u⌉₊,
    (ceil_exp_le_exp_add_one hu).trans (Real.exp_le_exp.mpr ht),
    (Real.exp_le_exp.mpr ?_).trans (Nat.le_ceil _),
    (Real.exp_le_exp.mpr ?_).trans (Nat.le_ceil _)⟩
  all_goals unfold u at *; linarith

theorem exists_pullbacks (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} (B : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
      (ι : K →ₗ⁅ℚ⁆ L) (p : ℝ),
      1 ≤ p → B.GeometryComplexityLE p → D.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (ι (B.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Real.exp p →
        ∃ E : RationalFilteredNilmanifold K s e,
          E.filtration = B.filtration ∧ E.basis = B.basis ∧
          E.GeometryComplexityLE ((p+C)^C) ∧
          ∃ t M : ℕ, 0 < t ∧ (t:ℝ) ≤ Real.exp ((p+C)^C) ∧ (M:ℝ) ≤ Real.exp ((p+C)^C) ∧
          ∀ hι : ∀ j x, x ∈ E.filtration.layer j → ι x ∈ D.filtration.layer j,
          ∀ N : ℕ, 0 < N → ∀ a r : Transport.Orbit D.filtration.realification,
            D.filtration.PolynomialSlowBound D.basis wt (fun _ => (N:ℝ)) (Real.exp p)
              (orbitCoord D a) →
            D.filtration.PolynomialRationalGrid D.basis wt q (orbitCoord D r) →
            Pullback E D ι hι N t M a r := by
  obtain ⟨A,_,hmodel⟩ := exists_cover s
  obtain ⟨B',_,hperiod⟩ := exists_period s
  obtain ⟨a,_,hslow⟩ := exists_slow s
  obtain ⟨b,_,hmaps⟩ := exists_maps s a
  obtain ⟨C,hC,hlimit⟩ := pullback_limits A B' a b
  refine ⟨C,hC,?_⟩
  intro K L _ _ _ _ _ _ _ _ _ _ _ _ d e B D ι p hp hB hD hι q hq hqp
  have hp0 := zero_le_one.trans hp
  obtain ⟨hA,hB',M,hM,ha,hb⟩ := hlimit p hp0
  obtain ⟨E,hEF,hEb,hE,hcompat⟩ := hmodel B D ι p hp0 hB hD hι q hq hqp
  obtain ⟨t,ht,htb,hper⟩ := hperiod D p hp hD q hq hqp
  have hm := hmaps E D ι p hp0 hB.1 hD (by rw [hEb]; exact hι) q hcompat
  refine ⟨E,hEF,hEb,hE.mono E hA,t,M,ht,htb.trans hB',hM,?_⟩
  intro hπ N hN A₀ R₀ hslowA hrat
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hs,hd⟩ := hslow D p N N hp0 hD hN' hN'
    (le_mul_of_one_le_left hN'.le (Real.one_le_exp hp0)) (orbitCoord D A₀) hslowA
  exact pullback_of_maps E D ι hπ A₀ R₀ hN ha hb hm
    (fun _ h => hs _ (Nat.cast_le.mpr h.le))
    (fun _ h _ k => hd _ _ (Nat.cast_le.mpr h.le) (Nat.cast_le.mpr k.le))
    hrat (hper _ hrat)

end ArrayChowla.Freeze
end
end

-- Chowla.Pair.Children
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.LocalLift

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

abbrev Paths {V : Type} [LieRing V] [LieAlgebra ℚ V]
    (F : NilpotentLieFiltration V s) := Transport.Orbit F.realification

def subgroupPaths (D : RationalFilteredNilmanifold L s d) (K : LieSubalgebra ℚ L) :
    Paths (D.filtration.restrictLieSubalgebra K) →* Paths D.filtration :=
  Direct.projectOrbit (D.filtration.restrictLieSubalgebra K) D.filtration
    K.incl (fun _ _ h => h)

/-- The extensions can depend on the prime and the row. The quality
parameter may also vary, provided the logarithmic bound is uniform. -/
def Realizes (A : Data D B π (k+1) u) (P H : ℕ)
    (new : Transport.Bound (Paths D.filtration))
    (z : Paths B.filtration × Paths B.filtration) : Prop :=
  ∀ p ∈ Law.primes P, ∀ (b : Fin p) (a r : Paths D.filtration), new a r →
    A.orbit.π a = progression B.filtration.realification p b z.1 →
    A.orbit.π r = progression B.filtration.realification p b z.2 →
    ∃ a' r', A.orbit.π a' = z.1 ∧ A.orbit.π r' = z.2 ∧ A.affine.line b a' = a ∧
      (∀ j, A.orbit.read (A.affine.line b r') j = A.orbit.read r j) ∧
      ∃ X : ℕ, (X:ℝ) ≤ Real.exp u ∧ Quality D.filtration D.basis (↑(P*H)) X a' r'

/-- A single global child for one denominator, with a fixed trajectory
group and an arbitrary new readout space. -/
def LatticeChild {J : Type} [Group J] (A : Data D B π (k+1) u)
    (ι : J →* Paths D.filtration) (g : Paths B.filtration) (P H Q Q' m : ℕ) (q : ℝ) : Prop :=
  ∃ (Y : Type) (R : Orbit (Paths B.filtration) J Y),
    (∀ t, R.π t = A.orbit.π (ι t)) ∧
    (∀ p : ℕ, ∀ b : Fin p, A.affine.Row ι R b) ∧
    Ranked s k P H q (R.problem (progression B.filtration.realification) g (P*H) Q') ∧
    ∀ a r : Paths D.filtration,
      D.filtration.PolynomialSlowBound D.basis Freeze.wt (fun _ => (↑(P*H))) (Real.exp u)
        (Freeze.orbitCoord D a) →
      D.filtration.PolynomialRationalGrid D.basis Freeze.wt m (Freeze.orbitCoord D r) →
      Pulls A.orbit ι R (P*H) Q Q' a r

/-- Fix all the children first, indexed by positive integers up to the
exponential budget. Each row uses its actual grid denominator. -/
theorem children_of_denominators {J : Type} [Group J] (A : Data D B π (k+1) u)
    (ι : J →* Paths D.filtration) (g : Paths B.filtration)
    (z : Paths B.filtration × Paths B.filtration)
    (new : Transport.Bound (Paths D.filtration)) (hε : 0 ≤ ε)
    (hN : 0 < P*H) (realize : Realizes A P H new z)
    (child : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ Real.exp u →
      LatticeChild A ι (rem g z) P H Q Q' m q) :
    A.orbit.Children (progression B.filtration.realification) g (P*H) Q P ι
      new ε ⌈Real.exp u⌉₊ (Ranked s k P H q) z := by
  classical
  let I := Fin ⌊Real.exp u⌋₊
  have hi (i : I) := child (i.val+1) (Nat.succ_pos _)
    ((Nat.cast_le.mpr i.isLt).trans (Nat.floor_le (Real.exp_pos u).le))
  unfold LatticeChild at hi
  choose Y R hproj hrow hrank hpull using hi
  have hw : Fintype.card I ≤ ⌈Real.exp u⌉₊ := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le (α := ℝ)).mp
      ((Nat.floor_le (Real.exp_pos u).le).trans (Nat.le_ceil _))
  refine Orbit.Affine.children A.affine hε hw R hproj (fun p _ b i => hrow i p b)
    hrank ?_
  intro p hp b a r hnew ha hr
  obtain ⟨a',r',ha',hr',hl,hc,X,hX,hs,m,hm,hm',hg⟩ := realize p hp b a r hnew ha hr
  have hm₀ := Nat.le_floor ((Nat.cast_le.mpr hm').trans hX)
  let i : I := ⟨m-1,by omega⟩
  have hg' : D.filtration.PolynomialRationalGrid D.basis Freeze.wt (i.val+1)
      (Freeze.orbitCoord D r') := by
    rw [show i.val+1 = m by exact Nat.sub_add_cancel hm]
    exact Transport.wrapped_grid.mp hg
  refine ⟨a',r',ha',hr',hl,hc,i,hpull i a' r' ?_ hg'⟩
  have hn : 0 < (↑(P*H):ℝ) := Nat.cast_pos.mpr hN
  exact D.filtration.polynomialSlowBound_mono D.basis Freeze.wt (fun _ => (↑(P*H)))
    (fun _ => hn) hX _ ((Transport.wrapped_slow hn).mp hs)

end ArrayChowla.LocalLift
end
end

-- Chowla.Pair.LatticeModel
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.LocalLift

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

/-- The source of the child trajectories is specified by its filtration.
The readout, metric and lattice come from E and are allowed to vary. -/
theorem lattice_of_model (A : Data D B π (k+1) u)
    (K : LieSubalgebra ℚ L) [TopologicalSpace (ℝ ⊗[ℚ] K)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)] [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)]
    [T2Space (ℝ ⊗[ℚ] K)]
    (F : NilpotentLieFiltration K s)
    (hF : ∀ j, ∀ x ∈ F.layer j, K.incl x ∈ D.filtration.layer j)
    (E : RationalFilteredNilmanifold K s n) (he : E.filtration = F)
    (R : Data E B (π.comp K.incl) k q)
    (g : Paths B.filtration)
    (hg : g ∈ (A.orbit.π.comp (Direct.projectOrbit F D.filtration K.incl hF)).range)
    (hQ' : 1 ≤ Q') (hq' : (Q':ℝ) ≤ Real.exp q) {t W : ℕ}
    (ht : 0 < t) (ht' : Q*t ≤ Q') (hW : Q*(W+1) ≤ Q')
    (hpull : ∀ hι : ∀ j x, x ∈ E.filtration.layer j → K.incl x ∈ D.filtration.layer j,
      ∀ a r : Paths D.filtration,
      D.filtration.PolynomialSlowBound D.basis Freeze.wt (fun _ => (↑(P*H))) (Real.exp u)
        (Freeze.orbitCoord D a) →
      D.filtration.PolynomialRationalGrid D.basis Freeze.wt m (Freeze.orbitCoord D r) →
      Freeze.Pullback E D K.incl hι (P*H) t W a r) :
    LatticeChild A (Direct.projectOrbit F D.filtration K.incl hF) g P H Q Q' m q := by
  subst F
  let ι := Direct.projectOrbit E.filtration D.filtration K.incl hF
  have hπ : A.orbit.π.comp ι = R.orbit.π :=
    projection_comp E.filtration D.filtration B.filtration K.incl π
      hF A.layers R.layers (fun _ => rfl)
  have hr : g ∈ R.orbit.π.range := by rw [← hπ]; exact hg
  refine ⟨E.Space,R.orbit,?_,?_,.intrinsic R hQ' hq' hr,?_⟩
  · exact fun x => (DFunLike.congr_fun hπ x).symm
  · intro p b x
    refine ⟨Transport.reverse E.filtration.realification p b x,?_,?_⟩
    · change progression D.filtration.realification p b
        (Direct.projectOrbit E.filtration D.filtration K.incl hF
          (Transport.reverse E.filtration.realification p b x)) = _
      rw [← Direct.projectOrbit_progression,Transport.progression_reverse]
    · intro i
      rw [← R.progression_read,Transport.progression_reverse]
  · intro a r hs hgrid
    exact ⟨t,W,ht,ht',hW,hpull hF a r hs hgrid⟩

theorem lattice_budget (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 1 ≤ u →
      let v := (u+c)^c
      u+v+2 ≤ (u+C)^C ∧ (v+2)^4 ≤ (u+C)^C := by
  let X : Polynomial ℕ := Polynomial.X
  let V := (X + Polynomial.C c)^c
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    (X+V+2+(V+2)^4)
  refine ⟨C,hC,fun u hu => ?_⟩
  let v := (u+c)^c
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have h₁ : u+v+2+(v+2)^4 ≤ (u+C)^C := by
    simpa [X,V,v,Polynomial.eval₂_pow] using h u hu₀
  have hv : 0 ≤ v := by unfold v; positivity
  exact ⟨(le_add_of_nonneg_right (by positivity : 0 ≤ (v+2)^4)).trans h₁,
    (le_add_of_nonneg_left (by positivity : 0 ≤ u+v+2)).trans h₁⟩

theorem lattice_size {v : ℝ} (hv : 0 ≤ v) (hQ : (Q:ℝ) ≤ Real.exp u)
    {y : ℕ} (hy : (y:ℝ) ≤ Real.exp v) :
    Q*(y+1) ≤ ⌈Real.exp (u+v+1)⌉₊ := by
  have h₁ : (y:ℝ)+1 ≤ Real.exp v * Real.exp 1 := by
    calc
      _ ≤ Real.exp v * 2 := by linarith [Real.one_le_exp hv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1])
        (Real.exp_pos _).le
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.exp_add,Real.exp_add,mul_assoc]
  exact mul_le_mul hQ h₁ (by positivity) (Real.exp_pos _).le

end ArrayChowla.LocalLift
end
end

-- Chowla.Pair.Lattice
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)

/-- Lattice children of a subgroup comparison. The denominator range
is chosen once from u, independent of the prime, test and row data.
The same logarithmic budget q suffices for every child. -/
theorem lattice_children (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e n k : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M}
      {u : ℝ} (A : Data D B π (k+1) u), 1 ≤ u →
      ∀ {P H Q : ℕ} {ε : ℝ}, 0 < P → 0 < H → 1 ≤ Q → (Q:ℝ) ≤ Real.exp u → 0 ≤ ε →
      ∀ (K : LieSubalgebra ℚ L) {v : L}, v ∉ K → π v = 0 →
      ∀ (E : RationalFilteredNilmanifold K s n),
        E.filtration = D.filtration.restrictLieSubalgebra K → E.GeometryComplexityLE u →
        (∀ i j, rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ u) →
      ∀ (g : Paths B.filtration) (z : Paths B.filtration × Paths B.filtration),
        rem g z ∈ (A.orbit.π.comp (subgroupPaths D K)).range →
      ∀ new : Transport.Bound (Paths D.filtration), Realizes A P H new z →
      ∀ q : ℝ, (u+C)^C ≤ q →
        A.orbit.Children (progression B.filtration.realification) g (P*H) Q P
          (subgroupPaths D K) new ε ⌈Real.exp u⌉₊ (Ranked s k P H q) z := by
  obtain ⟨c,hc,hpull⟩ := Freeze.exists_pullbacks.{0,0} s
  obtain ⟨C,hC,hbudget⟩ := lattice_budget c
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e n k D B π u A hu P H Q ε hP hH hQ hQ' hε
    K v hv hπ E hf hE he g z hg new hr q hq
  let w := (u+c)^c
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have huw : u ≤ w := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_self_pow₀ (by linarith : 1 ≤ u+c) (by omega : c ≠ 0))
  have hw := hu₀.trans huw
  obtain ⟨h₁,h₂⟩ := hbudget u hu
  let Q' := ⌈Real.exp (u+w+1)⌉₊
  have hQ₁ : 1 ≤ Q' := one_le_ceil_exp _
  have hQ₂ : (Q':ℝ) ≤ Real.exp q := by
    apply (ceil_exp_le_exp_add_one (by positivity : 0 ≤ u+w+1)).trans
    apply Real.exp_le_exp.mpr
    rw [show u+w+1+1 = u+w+2 by ring]
    exact h₁.trans hq
  have hN := Nat.mul_pos hP hH
  refine children_of_denominators (Q':=Q') A _ g z new hε hN hr ?_
  intro m hm hm'
  let : FiniteDimensional ℚ K := E.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := intrinsic_t2 E
  obtain ⟨E',hfil,hbasis,hgeom,t,W,ht,ht',hW,hfun⟩ :=
    hpull E D K.incl u hu hE A.source (fun i j => he j i) m hm hm'
  have hfil' := hfil.trans hf
  have hmap (i j) : rationalLogHeight (D.basis.repr (K.incl (E'.basis i)) j) ≤ w := by
    rw [hbasis]
    exact (he i j).trans huw
  have R := ((A.mono le_rfl huw).restrict hw K hv hπ E' hfil' hgeom hmap).mono
    le_rfl (h₂.trans hq)
  have ht₁ : Q*t ≤ Q' :=
    (Nat.mul_le_mul_left Q (Nat.le_succ t)).trans (lattice_size hw hQ' ht')
  have hW₁ : Q*(W+1) ≤ Q' := lattice_size hw hQ' hW
  exact lattice_of_model A K (D.filtration.restrictLieSubalgebra K) (fun _ _ h => h)
    E' hfil' R (rem g z) hg hQ₁ hQ₂ ht ht₁ hW₁ (fun hι => hfun hι _ hN)

end ArrayChowla.LocalLift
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
namespace ArrayChowla.LocalLift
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

end ArrayChowla.LocalLift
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
namespace ArrayChowla.LocalLift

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

end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Split
/-! # An excess local average forces a proper subgroup

The selected test is a single vertical character on a subprogression.
The subgroup criterion applies at the ambient scale H even though
the exact length of the sampled line can differ from H.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.CircleFourier OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal BigOperators

namespace ArrayChowla.LocalLift
open Law (primes mem_primes)
open Minimax (length lt_length)
open Vertical

variable {P H p Q : ℕ} {b : Fin p}

theorem line_lengths (hH : 2 ≤ H) (hp : p ∈ primes P) (b : Fin p) :
    p ≤ P*H ∧ H ≤ 4 * length (P*H) b ∧ length (P*H) b ≤ H := by
  obtain ⟨⟨h,h'⟩,_⟩ := mem_primes.mp hp
  have hP : 0 < P := by omega
  have hpn : p ≤ P*H := h'.le.trans ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hH))
  have hl : 1 ≤ length (P*H) b := Minimax.length_pos hpn b
  refine ⟨hpn,?_,not_lt.mp (fun hlt =>
    (Nat.mul_le_mul_right H h).not_gt (lt_of_le_of_lt (Nat.le_add_left _ _) (lt_length.mp hlt)))⟩
  let m := length (P*H) b
  have he : P*H ≤ b.val+p*m := not_lt.mp (fun h => (lt_length.mpr h).false)
  apply Nat.le_of_mul_le_mul_left _ hP
  calc
    _ ≤ b.val+p*m := he
    _ ≤ p*(1+m) := by rw [mul_add,mul_one]; exact Nat.add_le_add_right b.isLt.le _
    _ ≤ (2*P)*(2*m) := Nat.mul_le_mul h'.le (by omega)
    _ = _ := by change 2*P*(2*m) = P*(4*m); ring

private theorem nontrivial_angle {k : ℤ} (hk : k ≠ 0) :
    ∃ r : ℝ, character (k • (r : Angle)) ≠ 1 := by
  refine ⟨1 / 2 / k,?_⟩
  rw [half_turn hk]
  norm_num

universe u
variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem avoid_line (v : L) (hz : ∀ w : L, ⁅v,w⁆ = 0)
    {K : LieSubalgebra ℚ L} {T : D.Niltest StepDrop.wt} (h : StepDrop.Avoids D T K)
    {k : ℤ} (hk : k ≠ 0)
    (hf : let := D.metricSpace; ∀ (t : Angle) y, T.observable ((Central.action D v hz).act t y) =
      character (k • t) * T.observable y) : v ∉ K := by
  let := D.metricSpace
  intro hmem
  obtain ⟨r,hr⟩ := nontrivial_angle hk
  let z : D.RealGroup := realBCHLine (Central.direction D v) r
  have hm : z.coord ∈ realificationLieSubalgebra K := by
    change r • Central.direction D v ∈ realificationLieSubalgebra K
    rw [Central.direction_eq]
    exact (realificationLieSubalgebra K).smul_mem _ ((realificationLieSubalgebra K).smul_mem _
      ((rational_inclusion_mem_realificationLieSubalgebra_iff K v).mpr hmem))
  refine hr (h z hm (realBCHLine_commute _ (Central.direction_central D v hz) r) _ ?_)
  intro x
  have hact := hf (r:Angle) x
  rw [Central.action_coe] at hact
  exact hact

/-- Logarithmic size for a vertical test and its subprogression. -/
def verticalSize (u : ℝ) := 43*(u^2+3*u)

private theorem line_exp {r : ℝ} (hr : 2 ≤ r) (hH : 2 ≤ H) (hp : p ∈ primes P)
    (b : Fin p) :
    Real.exp (-(43*r))*H ≤ Real.exp (-(41*r))*length (P*H) b := by
  obtain ⟨_,hl,_⟩ := line_lengths hH hp b
  have hf : (4:ℝ) ≤ Real.exp (2*r) := by linarith [Real.add_one_le_exp (2*r)]
  have hc : Real.exp (-(43*r))*4 ≤ Real.exp (-(41*r)) := by
    refine (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ Real.exp (-(43*r)) * (4 * (length (P*H) b:ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (Real.exp_pos _).le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

theorem split {C : ℕ} (crit : StepDrop.Criterion.{u} s C)
    (D : RationalFilteredNilmanifold L s d)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j =
      Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (v : L) (hz : ∀ y : L, ⁅v,y⁆ = 0)
    {u T : ℝ} (hu : 2 ≤ u) (hD : D.GeometryComplexityLE u)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ u)
    (hQ : (Q:ℝ) ≤ Real.exp u) (hT : 1 ≤ T) (ht : T ≤ Real.exp u)
    (hroom : Real.exp ((verticalSize u+C)^C) ≤ H)
    (hH : 2 ≤ H) (hp : p ∈ primes P) (b : Fin p)
    (g : Transport.Orbit D.filtration.realification)
    (F : ℕ → D.Space → ℂ) :
    let := D.metricSpace
    let h : ℕ → D.Space := fun i =>
      OrbitNet.point D.filtration.realification D.realLattice g i
    LocalSieve.Allowed (P*H) Q dist F →
    along (P*H) b (family (Central.action D v hz) F) h + 1 / (2*T)
      < along (P*H) b F h →
    ∃ K : LieSubalgebra ℚ L, StepDrop.Small D K ((verticalSize u+C)^C) ∧ v ∉ K ∧
      StepDrop.Split D (D.filtration.realification.polynomialOrbitCoordinates StepDrop.wt g)
        K H ((verticalSize u+C)^C) := by
  intro _ h hF hgap
  let r := u^2 + 3*u
  have hr : 2 ≤ r := by unfold r; nlinarith
  have hru : u+1 ≤ r := by unfold r; nlinarith
  have hur : u ≤ r := by linarith
  have hq : (Q:ℝ) ≤ Real.exp r := hQ.trans (Real.exp_le_exp.mpr hur)
  have hbig : (2:ℝ)*Real.exp u ≤ Real.exp r := by
    refine (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1] :
      (2:ℝ) ≤ Real.exp 1) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp : Real.exp (-r) ≤ 1/(2*T) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by linarith) ((by linarith : 2*T ≤ 2*Real.exp u).trans hbig)
  obtain ⟨hpn,_,hlen⟩ := line_lengths hH hp b
  obtain ⟨a,M,q,m,f,hM,hq₀,hqQ,hm,hindices,hne,_,hl,hf,hchar,hbias⟩ :=
    extract_exp (Central.action D v hz) (D := ⟨Real.exp r,(Real.exp_pos _).le⟩)
      (Central.displacement D v hz hD hv) (b := b) hpn hF h _ le_rfl hr hq le_rfl
      (hexp.trans (by linarith only [hgap]))
  have hr43 : r ≤ verticalSize u := by change r ≤ 43*r; linarith
  have he : u ≤ verticalSize u := hur.trans hr43
  let U : D.Niltest StepDrop.wt :=
    { orbit := g, observable := f, normBound := 1, lipBound := Q,
      norm_le := hf, lipschitz := hl }
  have hU : U.ComplexityLE (verticalSize u) := by
    refine ⟨hD.mono _ he,?_⟩
    change Real.log (2 + ((1:ℝ≥0):ℝ) + ((Q:ℝ≥0):ℝ)) ≤ _
    simp only [NNReal.coe_one,NNReal.coe_natCast]
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact (by linarith only [Real.add_one_le_exp u,hu,hQ,hbig] :
      2+1+(Q:ℝ) ≤ Real.exp r).trans (Real.exp_le_exp.mpr hr43)
  have hi (i : ℕ) (h : i < M) := (hindices i h).trans_le hlen
  have ha : a ≤ H := by simpa using (hi 0 hM).le
  have hm' : M ≤ H := not_lt.mp (fun h' =>
    ((Nat.le_mul_of_pos_left H hq₀).trans (Nat.le_add_left _ a)).not_gt (hi H h'))
  have hb : StepDrop.Bias D U a q M (verticalSize u) := by
    refine (Real.exp_le_exp.mpr (by change -(43*r) ≤ -(41*r); linarith)).trans ?_
    simpa only [U,h,RationalFilteredNilmanifold.Niltest.eval,OrbitNet.point,Nat.cast_add,
      Nat.cast_mul] using hbias
  have hmax : (H:ℝ) ≤ Real.exp (verticalSize u) * H :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_exp_iff.mpr (by linarith))
  obtain ⟨K,hsize,havoid,hfactor⟩ :=
    crit D w hw U a q M (verticalSize u) H (by linarith) hU hroom
      (by simpa using (Nat.cast_le.mpr ha).trans hmax) hq₀
      ((Nat.cast_le.mpr hqQ).trans (hQ.trans (Real.exp_le_exp.mpr he)))
      ((line_exp hr hH hp b).trans hm) ((Nat.cast_le.mpr hm').trans hmax) hb
  exact ⟨K,hsize,avoid_line v hz havoid hne hchar,hfactor⟩

end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Limits
/-! # One simultaneous choice of the budgets at a positive node

All the logarithmic sizes on a node are fixed before the row, the
subgroup and the test are selected. The auxiliary exponent for the
terminal estimate is included so that an injective projection can
stop immediately, even at a node of nominally positive rank.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
namespace ArrayChowla.LocalLift

/-- The four outer exponents govern the subgroup criterion, the
transport theorem, affine extension, and the lattice children. -/
structure Limits (s C c a b : ℕ) (p q : ℝ) where
  u : ℝ
  w : ℝ
  y : ℝ
  z : ℝ
  j : ℝ
  f : ℝ
  l : ℝ
  x : ℝ
  start : p ≤ u
  basis : (p+3)^14 ≤ u
  line : (((p+3)^14+1)^2+2)^7 ≤ u
  small : power C (verticalSize u) = w
  uw : u ≤ w
  wy : w+1 ≤ y
  model : (w+3)^11 ≤ y
  yz : y ≤ z
  restriction : (y+2)^4 ≤ z
  prime : u+2+(w+4)^4 ≤ z
  zj : z ≤ j
  image : mapHeight s z ≤ j
  jf : j ≤ f
  move : power c j + 1 ≤ f
  fl : f ≤ l
  correction : adjustHeight s f ≤ l
  lift : liftHeight s f ≤ l
  lx : l ≤ x
  extend : power a l ≤ x
  xq : x < q
  lattice : power b x ≤ q
  mean : meanHeight s u ≤ q
  count : u+3+(w+4)^4+(power c j+1)+(x+1) ≤ q

namespace Cost
variable {f : ℝ → ℝ}

lemma power_cost (hf : Cost f) (a : ℕ) : Cost (fun p => power a (f p)) :=
  (hf.add (nat a)).pow a

lemma mean_cost (hf : Cost f) (s : ℕ) : Cost (fun p => meanHeight s (f p)) := by
  have h : Cost (fun p => quotientHeight (f p)) :=
    (((hf.add three).pow 51).add two).pow 9
  have h' : Cost (fun p => changeHeight (quotientHeight (f p))) :=
    (((h.add three).pow 5).add two).pow 4
  exact h'.add ((((h.add one).add (nat (Vertical.quotientExponent s))).pow
    (Vertical.quotientExponent s)).add one)

lemma map_cost (hf : Cost f) (s : ℕ) : Cost (fun p => mapHeight s (f p)) :=
  (hf.power_cost (mapExponent s)).add one

lemma correction_cost (hf : Cost f) (s : ℕ) : Cost (fun p => adjustHeight s (f p)) := by
  have h : Cost (fun p => sectionHeight (f p)) :=
    (((((hf.add two).pow 4).add three).pow 7).add two).pow 4
  exact (((h.map_cost s).map_cost s).power_cost (productExponent s)).add one

end Cost

lemma adjust_lift {p : ℝ} (s : ℕ) (hp : 0 ≤ p) : liftHeight s p ≤ adjustHeight s p := by
  have hm := mapHeight_ge s (hp.trans (liftHeight_ge s hp))
  exact (hm.trans (power_ge (productExponent_two s)
    (hp.trans (pushedHeight_ge s hp)))).trans (le_add_of_nonneg_right zero_le_one)

lemma growth_three {p : ℝ} {c : ℕ} (h : 0 ≤ p) (hc : 1 ≤ c) :
    p+1 ≤ (p+3)^c := by
  rw [show p+3=p+1+2 by ring]
  exact le_power_budget (by positivity) hc

lemma vertical_weaken {p : ℝ} (h : 0 ≤ p) : p ≤ verticalSize p := by
  unfold verticalSize
  linarith only [h,sq_nonneg p]

lemma mean_pos {p : ℝ} (s : ℕ) (h : 0 ≤ p) : 0 ≤ meanHeight s p := by
  have hq := h.trans (quotientHeight_ge h)
  have hc := hq.trans (changeHeight_ge hq)
  exact add_nonneg hc (add_nonneg (pow_nonneg
    (add_nonneg (add_nonneg hq zero_le_one) (Nat.cast_nonneg _)) _) zero_le_one)

lemma u_ge {p : ℝ} (hp : 0 ≤ p) : p ≤ ((p+1)^2+2)^7 := by
  have h : 1 ≤ p+1 := le_add_of_nonneg_left hp
  have h' := (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ h (by decide : 2 ≠ 0))
  exact h'.trans (le_power_budget (hp.trans h') (by decide : 1 ≤ 7))

theorem limits (s t C c a b : ℕ) (ht : 2 ≤ t) (hC : 2 ≤ C)
    (hc : 2 ≤ c) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ p : ℝ, 2 ≤ p →
      power t p ≤ power m p ∧ Nonempty (Limits s C c a b p (power m p)) := by
  let U (p : ℝ) := (((p+3)^14+1)^2+2)^7
  let W p := power C (verticalSize (U p))
  let Y p := (W p + 3)^11
  let Z p := (Y p + 2)^4 + (U p + 2 + (W p + 4)^4)
  let J p := mapHeight s (Z p)
  let F p := power c (J p) + 1
  let L' p := adjustHeight s (F p)
  let X p := power a (L' p)
  let M p := U p + 3 + (W p + 4)^4 + F p + (X p + 1)
  have hU : Cost U :=
    (((((Cost.var.add Cost.three).pow 14).add Cost.one).pow 2).add Cost.two).pow 7
  have hW : Cost W :=
    (Cost.fortyThree.mul ((hU.pow 2).add (Cost.three.mul hU))).power_cost C
  have hY : Cost Y := (hW.add Cost.three).pow 11
  have hZ : Cost Z :=
    ((hY.add Cost.two).pow 4).add ((hU.add Cost.two).add ((hW.add Cost.four).pow 4))
  have hJ : Cost J := hZ.map_cost s
  have hF : Cost F := (hJ.power_cost c).add Cost.one
  have hL : Cost L' := hF.correction_cost s
  have hX : Cost X := hL.power_cost a
  have hM : Cost M :=
    (((hU.add Cost.three).add ((hW.add Cost.four).pow 4)).add hF).add (hX.add Cost.one)
  obtain ⟨m,hm,hbudget⟩ := ((((Cost.var.power_cost t).add (hU.mean_cost s)).add
    (hX.power_cost b)).add hM).bound
  refine ⟨m,hm,fun p hp => ?_⟩
  have hp₀ : 0 ≤ p := by linarith
  have h₀ : (p+3)^14 ≤ U p := u_ge (by positivity)
  have h₁ := ((le_add_of_nonneg_right zero_le_one).trans
    (growth_three hp₀ (by decide : 1 ≤ 14))).trans h₀
  have hu := hp₀.trans h₁
  have hv : U p ≤ verticalSize (U p) := vertical_weaken hu
  have h₂ : U p ≤ W p := hv.trans (power_ge hC (hu.trans hv))
  have hw := hu.trans h₂
  have h₃ : W p+1 ≤ Y p := growth_three hw (by decide : 1 ≤ 11)
  have hy := (add_nonneg hw zero_le_one).trans h₃
  have hz₁ : (Y p+2)^4 ≤ Z p := le_add_of_nonneg_right
    (add_nonneg (add_nonneg hu (by norm_num)) (pow_nonneg (add_nonneg hw (by norm_num)) _))
  have hz₂ : U p+2+(W p+4)^4 ≤ Z p := le_add_of_nonneg_left
    (pow_nonneg (add_nonneg hy (by norm_num)) _)
  have h₄ := (le_power_budget hy (by decide : 1 ≤ 4)).trans hz₁
  have hz := hy.trans h₄
  have h₅ : Z p ≤ J p := mapHeight_ge s hz
  have hj := hz.trans h₅
  have h₆ : J p ≤ F p := (power_ge hc hj).trans (le_add_of_nonneg_right zero_le_one)
  have hf := hj.trans h₆
  have h₇ : F p ≤ L' p := adjustHeight_ge s hf
  have hl := hf.trans h₇
  have h₈ : L' p ≤ X p := power_ge ha hl
  have hx := hl.trans h₈
  have h₉ := mean_pos s hu
  have ht' := hp₀.trans (power_ge ht hp₀)
  have hb' := hx.trans (power_ge hb hx)
  have hm' : X p + 1 ≤ M p := le_add_of_nonneg_left
    (add_nonneg (add_nonneg (add_nonneg hu (by norm_num))
      (pow_nonneg (add_nonneg hw (by norm_num)) _)) hf)
  have hm₀ := (add_nonneg hx zero_le_one).trans hm'
  have h := hbudget p hp₀
  change power t p + meanHeight s (U p) + power b (X p) + M p ≤ power m p at h
  have htotal : M p ≤ power m p :=
    (le_add_of_nonneg_left (add_nonneg (add_nonneg ht' h₉) hb')).trans h
  refine ⟨?_,⟨⟨U p,W p,Y p,Z p,J p,F p,L' p,X p,h₁,h₀,le_rfl,rfl,h₂,h₃,le_rfl,h₄,hz₁,
    hz₂,h₅,le_rfl,h₆,le_rfl,h₇,le_rfl,adjust_lift _ hf,h₈,le_rfl,?_,?_,?_,htotal⟩⟩⟩
  · exact (((le_add_of_nonneg_right h₉).trans (le_add_of_nonneg_right hb')).trans
      (le_add_of_nonneg_right hm₀)).trans h
  · exact (lt_add_of_pos_right _ zero_lt_one).trans_le (hm'.trans htotal)
  · exact ((le_add_of_nonneg_left (add_nonneg ht' h₉)).trans
      (le_add_of_nonneg_right hm₀)).trans h
  · exact (((le_add_of_nonneg_left ht').trans (le_add_of_nonneg_right hb')).trans
      (le_add_of_nonneg_right hm₀)).trans h

end ArrayChowla.LocalLift
end
end

-- Chowla.Minimax.Track
/-! # Direct products of polynomial orbit groups and their tests

The witness is the uniform mean of one observable on each factor. A sup
distance on the finite product keeps its Lipschitz constant independent of
the number of factors. Taking one extra factor contains the local orbit.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace ArrayChowla.Minimax
open Levels Entropy Entropy.Row Wave LocalLift

/-- A group of trajectories, a quotient in which they are read, and the
affine restriction maps of the trajectory group. -/
structure Track where
  G : Type
  [group : Group G]
  X : Type
  read : G → ℕ → X
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  L : Transport.Action G
  sample : ∀ (p : ℕ) (b : Fin p) (g : G) (n : ℕ),
    read (L p b g) n = read g (b.val+p*n)

instance instTrackGroup (A : Track) : Group A.G := A.group

namespace Track

variable {m N : ℕ} {K L : ℝ}

def product (A B : Track) : Orbit A.G (A.G × B.G) (A.X × B.X) where
  π := MonoidHom.fst _ _
  read u n := (A.read u.1 n,B.read u.2 n)
  d x y := max (A.d x.1 y.1) (B.d x.2 y.2)
  nonneg _ _ := le_max_of_le_left (A.nonneg _ _)

def bundle (T : Fin m → Track) : Track where
  G := ∀ i, (T i).G
  X := ∀ i, (T i).X
  read g n i := (T i).read (g i) n
  d x y := ⨆ i, (T i).d (x i) (y i)
  nonneg x y := Real.iSup_nonneg fun i => (T i).nonneg (x i) (y i)
  L p b := MonoidHom.pi fun i => ((T i).L p b).comp (Pi.evalMonoidHom (fun i => (T i).G) i)
  sample p b g n := funext fun i => (T i).sample p b (g i) n

theorem coord_le (T : Fin m → Track) (x y : ∀ i, (T i).X) (i : Fin m) :
    (T i).d (x i) (y i) ≤ (bundle T).d x y :=
  le_ciSup (f := fun i => (T i).d (x i) (y i)) (Set.finite_range _).bddAbove i

/-- Evaluation on the base product is a normalized finite sum. -/
def mean (T : Fin m → Track) (φ : ∀ i, (T i).X → ℂ) :
    (∀ i, (T i).X) → ℂ := fun x => cav (uniformLaw _) (fun i => φ i (x i))

theorem regular_mean {T : Fin m → Track} {φ : ∀ i, (T i).X → ℂ}
    (hm : 0 < m) (hK : 0 ≤ K) (hφ : ∀ i, Regular (T i).d K (φ i)) :
    Regular (bundle T).d K (mean T φ) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  constructor
  · intro x
    exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) fun i => (hφ i).bound _
  intro x y
  change (∀ i, (T i).X) at x y
  rw [mean, mean, ← cav_sub]
  exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) fun i =>
    ((hφ i).lip (x i) (y i)).trans (mul_le_mul_of_nonneg_left (coord_le T x y i) hK)

theorem regular_phase {A : Track} {φ : A.X → ℂ} (h : Regular A.d K φ)
    {z : ℂ} (hz : ‖z‖ = 1) : Regular A.d K (fun x => z * φ x) := by
  constructor
  · intro x
    rw [norm_mul,hz,one_mul]
    exact h.bound x
  · intro x y
    rw [← mul_sub,norm_mul,hz,one_mul]
    exact h.lip x y

theorem regular_fst {A : Track} (B : Track) {φ : A.X → ℂ} (hK : 0 ≤ K)
    (h : Regular A.d K φ) : Regular (A.product B).d K (fun x => φ x.1) :=
  ⟨fun _ => h.bound _, fun _ _ =>
    (h.lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)⟩

theorem regular_snd (A : Track) {B : Track} {ψ : B.X → ℂ} (hL : 0 ≤ L)
    (h : Regular B.d L ψ) : Regular (A.product B).d L (fun x => ψ x.2) :=
  ⟨fun _ => h.bound _, fun _ _ =>
    (h.lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)⟩

/-- Realization of a finite word along a trajectory. -/
def Realizes (B : Track) (K : ℝ) (x : Block N) : Prop :=
  ∃ g : B.G, ∃ φ : B.X → ℂ, Regular B.d K φ ∧
    ∀ n < N, φ (B.read g n) = pad x n

theorem realizes_mean {T : Fin m → Track} {f : Fin m → Block N} (hm : 0 < m)
    (hK : 0 ≤ K) (h : ∀ i, (T i).Realizes K (f i)) :
    (bundle T).Realizes K (blend f) := by
  choose g φ hφ he using h
  refine ⟨g, mean T φ, regular_mean hm hK hφ, ?_⟩
  intro n hn
  rw [pad,dite_eq_left hn]
  change cav (uniformLaw _) (fun i => φ i ((T i).read (g i) n)) =
    cav (uniformLaw _) (fun i => f i ⟨n,hn⟩)
  exact cav_congr fun i => by rw [he i n hn,pad,dite_eq_left hn]

/-- Pointwise realization of a witness class, with the choice of space
made separately for each witness. -/
def Tests (allow : Track → Prop) (K : ℝ) (Good : (ℤ → ℂ) → Prop) : Prop :=
  ∀ u, Good u → ∃ B : Track, allow B ∧
    ∃ g : B.G, ∃ φ : B.X → ℂ, Regular B.d K φ ∧ ∀ n, φ (B.read g n) = u n

theorem Tests.rotated {allow : Track → Prop} {Good : (ℤ → ℂ) → Prop}
    (h : Tests allow K Good) {x : Block N}
    (hx : x ∈ rotations {f | ∃ u, Good u ∧ f = fun i : Fin N => u i.val}) :
    ∃ B : Track, allow B ∧ B.Realizes K x := by
  obtain ⟨_,⟨u,hu,rfl⟩,z,hz,rfl⟩ := hx
  obtain ⟨B,hB,g,φ,hφ,he⟩ := h u hu
  refine ⟨B,hB,g,_,regular_phase hφ hz,?_⟩
  intro n hn
  rw [he,pad,dite_eq_left hn]
  rfl

/-- One source family on a fixed model. Varying the polynomial orbit
does not leave the original family of allowed tests. -/
def SourceModel (B : Track) (A : Source) (L : ℝ) (U : Set (ℤ → ℂ)) : Prop :=
  ∀ u ∈ U, ∃ ψ : B.X → ℂ, Regular B.d L ψ ∧
    (∃ t : B.G, ∀ n, ψ (B.read t n) = u n) ∧
    ∀ t : B.G, ∃ y ∈ A.tests, ∀ n, ψ (B.read t n) = y n

/-- The quantitative comparison required of each genuine product
projection. It is independent of all observable choices. -/
def Comparison (A B : Track) (S : Finset ℕ) (N : ℕ) (K L ε δ : ℝ) : Prop :=
  ∀ g : A.G, ∃ Q : ℕ, 3 ≤ Q ∧ K+L ≤ Q ∧
    ((A.product B).problem A.L g N Q).Holds S N ε δ

variable {A : Source} {B R : Track} {S : Finset ℕ} {U : Set (ℤ → ℂ)} {ε δ : ℝ}

theorem joint_of_comparison {g : Block N}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (h : R.Realizes K g)
    (hB : B.SourceModel A L U) (hc : R.Comparison B S N K L ε δ) :
    ∃ D : Problem.{0}, Joint D A S U g ∧ D.Holds S N ε δ := by
  obtain ⟨r,φ,hφ,he⟩ := h
  obtain ⟨Q,hQ,hKL,hcomp⟩ := hc r
  refine ⟨(R.product B).problem R.L r N Q,?_,hcomp⟩
  refine ⟨fun x => φ x.1, ?_⟩
  intro u hu
  obtain ⟨ψ,hψ,⟨t,ht⟩,hy⟩ := hB u hu
  refine ⟨fun x => ψ x.2,?_,?_,?_⟩
  · intro z hz I hI
    exact joint_allowed (R.product B).nonneg (regular_fst B hK hφ)
      (regular_snd R hL hψ) hQ hKL hz hI
  · intro p b
    let l := (R.L p b r,t)
    refine ⟨_,⟨l,rfl,rfl⟩,?_⟩
    intro i hi
    refine ⟨?_,ht i⟩
    change φ (R.read (R.L p b r) i) = _
    rw [R.sample,he _ (lt_length.mp hi)]
  · rintro _ ⟨⟨r',t'⟩,hr,rfl⟩
    change r' = r at hr
    subst r'
    obtain ⟨y,hy',hy''⟩ := hy t'
    exact ⟨y,hy',fun n hn => ⟨he n hn,hy'' n⟩⟩

end Track
end ArrayChowla.Minimax
end
end

-- Chowla.Minimax.Polynomial
/-! # The multiplicative group of polynomial trajectories as a track -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace ArrayChowla.Minimax

variable {V : Type} [LieRing V] [LieAlgebra ℚ V] {s : ℕ}
  (F : NilpotentLieFiltration V s) (Γ : Subgroup F.Group) [M : MetricSpace (F.Group ⧸ Γ)]

def polynomial : Track where
  G := Transport.Orbit F
  X := F.Group ⧸ Γ
  read g n := OrbitNet.point F Γ g n
  d := dist
  nonneg _ _ := dist_nonneg
  L := Transport.progression F
  sample p b g n := by
    unfold OrbitNet.point
    rw [Transport.progression_eval, Nat.cast_add, Nat.cast_mul]

theorem polynomial_eval (p : ℕ) (b : Fin p) (g : Transport.Orbit F) (n : ℤ) :
    F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) ((polynomial F Γ).L p b g) =
      F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => b.val+p*n) g :=
  Transport.progression_eval _ _ _ _

theorem polynomial_log (p : ℕ) (b : Fin p) (g : Transport.Orbit F) :
    ((polynomial F Γ).L p b g : Transport.Orbit F).log =
      weightedDilation (fun _ : Unit => 1) (p:ℚ)
        (translate (fun _ => (b.val:ℚ)) g.log) :=
  Transport.progression_log _ _ _

end ArrayChowla.Minimax
end
end

-- Chowla.Minimax.Native
/-! # The track of a intrinsic rational filtered nilmanifold -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct NNReal

namespace ArrayChowla.Minimax
open Direct

variable {s d : ℕ} (D : Geometry s d)

/-- Trajectories are the original one-variable polynomial orbit group. -/
def track : Track :=
  let := D.model.metricSpace
  polynomial D.model.filtration.realification D.model.realLattice

theorem track_eval (p : ℕ) (b : Fin p) (g : D.Orbit) (n : ℤ) :
    D.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      (fun _ => n) ((track D).L p b g) =
    D.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      (fun _ => b.val+p*n) g :=
  Transport.progression_eval _ _ _ _

theorem track_log (p : ℕ) (b : Fin p) (g : D.Orbit) :
    ((track D).L p b g : D.Orbit).log =
      weightedDilation (fun _ : Unit => 1) (p:ℚ)
        (translate (fun _ => (b.val:ℚ)) g.log) :=
  Transport.progression_log _ _ _

theorem track_word {q : ℝ} (a : D.Observable q) (g : D.Orbit) (n : ℕ) :
    a.val.observable ((track D).read g n) = Geometry.word a g n := rfl

theorem track_regular {q : ℝ} (a : D.Observable q) :
    Regular (track D).d (Real.exp q) a.val.observable := by
  let := D.model.metricSpace
  have hbound : (a.val.lipBound:ℝ) ≤ Real.exp q := by
    have hb := RationalFilteredNilmanifold.Niltest.observable_budget a.property.1
    linarith only [hb, a.val.normBound.coe_nonneg]
  refine ⟨fun x => (a.val.norm_le x).trans (by exact_mod_cast a.property.2),?_⟩
  intro x y
  change D.model.Space at x y
  change ‖a.val.observable x - a.val.observable y‖ ≤ Real.exp q * dist x y
  rw [← dist_eq_norm]
  exact (a.val.lipschitz.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right hbound dist_nonneg)

/-- Only the geometry belongs to the admitted class. No orbit or
observable is fixed by this condition. -/
def admitted (s : ℕ) (q : ℝ) (R : Track) : Prop :=
  ∃ d, ∃ D : Geometry s d, D.model.GeometryComplexityLE q ∧ R = track D

theorem track_tests (s : ℕ) (q : ℝ) :
    Track.Tests (admitted s q) (Real.exp q) (NativeWord s q) := by
  rintro _ ⟨d,D,T,hT,hb,rfl⟩
  let a : D.Observable q := ⟨T,hT,hb⟩
  exact ⟨track D,⟨d,D,hT.1,rfl⟩,T.orbit,T.observable,track_regular D a,fun _ => rfl⟩

end ArrayChowla.Minimax
end
end

-- Chowla.Minimax.Precision
/-! # Explicit integer tolerances for a product comparison -/

noncomputable section
noncomputable section
open Real

namespace ArrayChowla.Minimax

/-- The period, number of intervals, and Lipschitz bound required of the comparison. -/
def testSize (q L : ℝ) : ℕ := ⌈exp q + L + 3⌉₊

/-- Simultaneous inverse tolerance for a list of M source manifolds. -/
def tolerance (q κ : ℝ) (M : ℕ) : ℕ := ⌈40 * (1+κ) * (M+1) * exp q⌉₊

variable {q κ L : ℝ} {M : ℕ}

theorem testSize_bounds (q : ℝ) (hL : 0 ≤ L) :
    3 ≤ testSize q L ∧ exp q + L ≤ testSize q L ∧ (testSize q L : ℝ) ≤ exp q + L + 4 := by
  have hi : exp q + L + 3 ≤ (testSize q L : ℝ) := Nat.le_ceil _
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ exp q + L + 3)
  unfold testSize at *
  have h₃ : (3:ℝ) ≤ ⌈exp q + L + 3⌉₊ := by linarith only [hi,hL, exp_pos q]
  exact ⟨by exact_mod_cast h₃, by linarith only [hi], by linarith only [hu]⟩

theorem sparseSize_exp (hq : 0 ≤ q) :
    (sparseSize (exp (-q)) : ℝ) ≤ 5 * exp (2*q) := by
  have hs := sparseSize_upper (exp_pos (-q)) (exp_le_one_iff.mpr (by linarith))
  rw [exp_neg, inv_pow, div_inv_eq_mul, ← exp_nat_mul, Nat.cast_ofNat] at hs
  rwa [exp_neg]

theorem tolerance_pos (q : ℝ) (hκ : 0 < κ) (M : ℕ) : 0 < tolerance q κ M :=
  Nat.ceil_pos.mpr (by positivity)

theorem tolerance_error (q : ℝ) (hκ : 0 < κ) (M : ℕ) :
    (1:ℝ) / tolerance q κ M ≤ exp (-q) / 20 ∧
      (1:ℝ) / tolerance q κ M ≤ exp (-q) / (40*κ) / (M+1) := by
  have hT : 0 < (tolerance q κ M:ℝ) := Nat.cast_pos.mpr (tolerance_pos q hκ M)
  have hi : 40 * (1+κ) * (M+1) * exp q ≤ (tolerance q κ M : ℝ) := Nat.le_ceil _
  have hm : 1 ≤ (M:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hκ.le) hm
  have hy := mul_le_mul_of_nonneg_right hx (exp_pos q).le
  have hz := mul_le_mul_of_nonneg_right hm (exp_pos q).le
  rw [exp_neg]
  constructor
  · field_simp
    linarith only [hi,hy,exp_pos q]
  · field_simp
    linarith only [hi,hz,exp_pos q]

theorem tolerance_large (hq : 0 ≤ q) (M : ℕ) :
    (tolerance q (exp (2*q)) M:ℝ) ≤ (80*((M:ℝ)+1)+1)*exp (3*q) := by
  have hu := Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 40 * (1+exp (2*q)) * (M+1) * exp q)
  have hh : exp q ≤ exp (3*q) := exp_le_exp.mpr (by linarith)
  have h₁ : 1 ≤ exp (3*q) := one_le_exp_iff.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ M+1)
  have he : exp (2*q)*exp q = exp (3*q) := by rw [← exp_add]; congr 1; ring
  have he' : (M+1:ℝ)*(exp (2*q)*exp q) = (M+1:ℝ)*exp (3*q) :=
    congrArg (fun z => (M+1:ℝ)*z) he
  unfold tolerance
  linarith only [hu,h₁,hm,he']

/-- It suffices to establish the single inverse tolerance in both slots. -/
theorem comparison_of_uniform {A B : Track} {S : Finset ℕ} {N : ℕ}
    (hκ : 0 < κ) (hL : 0 ≤ L)
    (h : ∀ g : A.G, ((A.product B).problem A.L g N (testSize q L)).Holds S N
      (1/(tolerance q κ M:ℝ)) (1/(tolerance q κ M:ℝ))) :
    A.Comparison B S N (exp q) L (exp (-q)/20) (exp (-q)/(40*κ)/(M+1)) := by
  intro g
  obtain ⟨h₁,h₂,_⟩ := testSize_bounds q hL
  obtain ⟨he,hd⟩ := tolerance_error q hκ M
  exact ⟨_,h₁,h₂,(h g).mono he hd⟩

theorem comparison_reduce {A B : Track} {S : Finset ℕ} {N : ℕ} {r : ℝ}
    (hκ : 0 < κ) (hqr : q ≤ r)
    (h : A.Comparison B S N (exp r) L
      (1/(tolerance q κ M:ℝ)) (1/(tolerance q κ M:ℝ))) :
    A.Comparison B S N (exp q) L (exp (-q)/20) (exp (-q)/(40*κ)/(M+1)) := by
  intro g
  obtain ⟨Q,hQ,hKL,hc⟩ := h g
  obtain ⟨he,hd⟩ := tolerance_error q hκ M
  exact ⟨Q,hQ,(add_le_add (exp_le_exp.mpr hqr) le_rfl).trans hKL,hc.mono he hd⟩

theorem tolerance_exp (hq : 0 ≤ q) (M : ℕ) :
    (tolerance q (exp (2*q)) M:ℝ) ≤ exp (80*((M:ℝ)+1)+1 + 3*q) := by
  rw [exp_add]
  exact (tolerance_large hq M).trans
    (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
      (add_one_le_exp _)) (exp_pos _).le)

theorem enlarge_size {r : ℝ} {d : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    r ≤ exp ((r + d)^d) := by
  have hh : 1 ≤ r+d := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  exact ((le_add_of_nonneg_right (Nat.cast_nonneg d)).trans
    (le_self_pow₀ hh (by omega))).trans ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _))

end ArrayChowla.Minimax
end
end

-- Chowla.Direct.Target
/-! # Required comparison for the bundle of sparse witnesses -/

noncomputable section
noncomputable section

open Real
open scoped TensorProduct

namespace ArrayChowla.Direct

open Minimax (Track admitted track)

/-- At the indicated input precision, the base can contain exponentially
many factors. The extra fiber has bounded dimension independently of
that precision. -/
def BundleComparison (s s₀ k C : ℕ) (q₀ : ℝ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ ∀ {q : ℝ} {m : ℕ},
    2 ≤ q → (m:ℝ) ≤ 5 * exp (2*q) →
    let p := exp ((q+d)^d)
    ∀ (P H₀ H : ℕ) (T : ℝ), H₀^2 ≤ P → H₀ ≤ H → 1 ≤ T → T ≤ exp p →
      log P ≤ (H₀:ℝ)^(1/5:ℝ) → (H₀:ℝ)^(1/20:ℝ) ≤ log P →
      exp ((p+C)^C) ≤ H₀ →
      ∀ R : Fin m → Track, (∀ i, admitted s q (R i)) →
      ∀ {k' : ℕ}, k' ≤ k → ∀ F : Geometry s₀ k', F.model.GeometryComplexityLE q₀ →
        (Track.bundle R).Comparison (track F) (Law.primes P) (P*H)
          (exp q) (exp q₀) (1/T) (1/T)

end ArrayChowla.Direct
end
end

-- Chowla.Direct.ProductScale
/-! # Complexity of a product of exponentially many factors

One application of growth covers the product geometry and the Lipschitz
loss of taking the coordinate observations. The second application
adjoins the fixed fiber. All these quantities are *logarithmic* budgets.
-/

noncomputable section

noncomputable section
open Real OAI.Erdos3

namespace ArrayChowla.Direct.ProductScale

def growth (x : ℝ) : ℝ := x + (x+2)^2 + (x^2+x+3)^2

theorem le_growth (x : ℝ) : x ≤ growth x :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem geometry {x : ℝ} (hx : 0 ≤ x) : (x+2)^2 ≤ growth x :=
  (le_add_of_nonneg_left hx).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem readout {x : ℝ} (hx : 0 ≤ x) : (x+2)^2 + (x^2+x+3)^2 ≤ growth x := by
  unfold growth
  rw [add_assoc x]
  exact le_add_of_nonneg_left hx

theorem projection {x : ℝ} (hx : 0 ≤ x) : (x^2+x+3)^2 ≤ growth x :=
  le_add_of_nonneg_left (add_nonneg hx (sq_nonneg _))

def initial (q q₀ : ℝ) (m : ℕ) := q + q₀ + m + 2

def total (x : ℝ) := x + growth x + growth (growth x) + 10

def liftedSize (q q₀ x : ℝ) : ℕ :=
  Minimax.testSize q (exp q₀) * (⌈exp (growth x + growth (growth x))⌉₊ + 1)

theorem initial_bounds {q q₀ : ℝ} (hq : 2 ≤ q) (h₀ : 0 ≤ q₀) (m : ℕ) :
    let x := initial q q₀ m
    2 ≤ x ∧ q ≤ x ∧ q₀ ≤ x ∧ (m:ℝ) ≤ x := by
  dsimp only [initial]
  have hm := Nat.cast_nonneg (α := ℝ) m
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem total_bounds {x : ℝ} (hx : 2 ≤ x) :
    2 ≤ total x ∧ growth (growth x) ≤ total x := by
  have h := le_growth x
  have h' := le_growth (growth x)
  unfold total
  exact ⟨by linarith,by linarith⟩

theorem liftedSize_bounds {x q q₀ : ℝ} (hx : 0 ≤ x) (hq : q ≤ x) (h₀ : q₀ ≤ x) :
    1 ≤ liftedSize q q₀ x ∧ (liftedSize q q₀ x:ℝ) ≤ exp (total x) := by
  obtain ⟨hQ,_,hu⟩ := Minimax.testSize_bounds q (exp_pos q₀).le
  unfold liftedSize
  refine ⟨Nat.mul_pos (by omega) (Nat.succ_pos _),?_⟩
  let y := growth x + growth (growth x)
  have h₁ : 1 ≤ exp x := one_le_exp_iff.mpr hx
  have h₂ : 1 ≤ exp y := one_le_exp_iff.mpr
    (add_nonneg (hx.trans (le_growth x)) (hx.trans ((le_growth x).trans (le_growth _))))
  have hQ' : (Minimax.testSize q (exp q₀):ℝ) ≤ exp (x+6) := by
    rw [exp_add x 6]
    have h6 : (6:ℝ) ≤ exp 6 := by linarith [add_one_le_exp (6:ℝ)]
    linarith only [hu,exp_le_exp.mpr hq,exp_le_exp.mpr h₀,h₁,
      mul_le_mul_of_nonneg_left h6 (exp_pos x).le]
  have hR : (⌈exp y⌉₊:ℝ) + 1 ≤ exp (y+4) := by
    rw [exp_add y 4]
    have h4 : (4:ℝ) ≤ exp 4 := by linarith [add_one_le_exp (4:ℝ)]
    linarith only [h₂,Nat.ceil_lt_add_one (exp_pos y).le,
      mul_le_mul_of_nonneg_left h4 (exp_pos y).le]
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul hQ' hR (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  unfold y total
  ring

/-- One exponent depending only on the original precision q₀ covers
both the model parameters and the enlarged testing size. -/
theorem bound (q₀ : ℝ) (h₀ : 0 ≤ q₀) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ {q : ℝ} {m : ℕ}, 2 ≤ q → (m:ℝ) ≤ 5 * exp (2*q) →
      total (initial q q₀ m) ≤ exp ((q+d)^d) := by
  let X : Polynomial ℕ := Polynomial.X
  let G (Y : Polynomial ℕ) := Y + (Y+2)^2 + (Y^2+Y+3)^2
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (X + G X + G (G X) + 10)
  let d := 3*C + ⌈q₀⌉₊ + 10
  have hd : 2 ≤ d := by unfold d; omega
  refine ⟨d,hd,?_⟩
  intro q m hq hm
  let x := initial q q₀ m
  have hx : 0 ≤ x := by unfold x initial; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h₁ : total x ≤ (x + C)^C := by
    simpa [total,growth,X,G,Polynomial.eval₂_pow] using hbudget x hx
  have h₂ : x + C ≤ exp (3*q+q₀+C+7) := by
    have he : 1 ≤ exp (2*q) := one_le_exp_iff.mpr (by linarith)
    have hQ : 0 ≤ q + q₀ + C + 2 := by linarith [Nat.cast_nonneg (α:=ℝ) C]
    rw [show 3*q+q₀+C+7 = q+q₀+C+7 + 2*q by ring,exp_add]
    unfold x initial
    linarith only [hm,le_mul_of_one_le_right hQ he,
      mul_le_mul_of_nonneg_right (add_one_le_exp (q+q₀+C+7)) (exp_pos (2*q)).le,
      exp_pos (2*q)]
  have h₃ : (C:ℝ)*(3*q+q₀+C+7) ≤ (q+d)^d := by
    have hd' : 3*(C:ℝ) + q₀ + 10 ≤ d := by
      unfold d
      push_cast
      linarith [Nat.le_ceil q₀]
    have hc : 0 ≤ (C:ℝ) := Nat.cast_nonneg _
    have hy : 1 ≤ q + d := by linarith
    refine le_trans ?_ (pow_le_pow_right₀ hy hd)
    calc
      _ ≤ (C:ℝ)*(3*(q+d)) := mul_le_mul_of_nonneg_left (by linarith) hc
      _ = (3*C)*(q+d) := by ring
      _ ≤ (q+d)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine h₁.trans ((pow_le_pow_left₀ (by positivity) h₂ C).trans ?_)
  rw [← exp_nat_mul]
  exact exp_le_exp.mpr h₃

end ArrayChowla.Direct.ProductScale
end
end
