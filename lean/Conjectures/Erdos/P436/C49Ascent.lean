import Mathlib
import Conjectures.Erdos.P436.C44CentralLift
import Conjectures.Erdos.P436.C48Witness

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

-- Chowla.LocalLift.Native
/-! # The intrinsic orbit problem and target comparison -/

noncomputable section
noncomputable section

open OAI.Erdos3
open scoped TensorProduct
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

namespace Data

def orbit (h : Data D B π k p) :
    Orbit (Transport.Orbit B.filtration.realification)
      (Transport.Orbit D.filtration.realification) D.Space :=
  letI := D.metricSpace
  { π := Direct.projectOrbit D.filtration B.filtration π h.layers
    read := fun g n => OrbitNet.point D.filtration.realification D.realLattice g n
    d := dist
    nonneg := fun _ _ => dist_nonneg }

end Data

/-- Bounds are in the intrinsic logarithmic scale. C is independent of
the ambient dimension, the trajectory and the test. -/
def Comparison (s k C : ℕ) : Prop :=
  ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d)
      (B : RationalFilteredNilmanifold M s e) (π : L →ₗ⁅ℚ⁆ M)
      (p : ℝ), 2 ≤ p → ∀ (A : Data D B π k p) (P H₀ H Q : ℕ) (T : ℝ),
    H₀^2 ≤ P → H₀ ≤ H → 1 ≤ Q → 1 ≤ T → (Q:ℝ) ≤ Real.exp p → T ≤ Real.exp p →
      Real.log P ≤ (H₀:ℝ)^(1/5:ℝ) → (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P →
      Real.exp ((p+C)^C) ≤ H₀ →
      ∀ g ∈ A.orbit.π.range,
        (A.orbit.problem (Transport.progression B.filtration.realification) g (P*H) Q).Holds
          (Law.primes P) (P*H) (1/T) (1/T)

namespace Data

theorem progression_read (h : Data D B π k p)
    (q : ℕ) (b : Fin q) (g : Transport.Orbit D.filtration.realification) (n : ℕ) :
    h.orbit.read (Transport.progression D.filtration.realification q b g) n =
      h.orbit.read g (b.val+q*n) := by
  simp only [orbit,OrbitNet.point,Transport.progression_eval,Nat.cast_add,Nat.cast_mul]

def affine (h : Data D B π k p) :
    h.orbit.Affine (Transport.progression B.filtration.realification) where
  reindex a c := D.filtration.realification.polynomialOrbitSubstitute
    (Transport.affineSub a c) (Transport.affine_degree a c)
  read a c g n := by
    simp only [orbit,OrbitNet.point]
    congr 1
    apply D.filtration.realification.polynomialOrbitSubstitute_eval
    intro i
    simp [Transport.affineSub,add_comm]
  kernel a c g hg := by
    let l := B.filtration.realification.polynomialOrbitSubstitute
      (Transport.affineSub a c) (Transport.affine_degree a c)
    refine Eq.trans ?_ ((congrArg l hg).trans (map_one _))
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact VectorPolynomial.map_substitute _ _ _
  proj q b g := Direct.projectOrbit_progression _ _ _ h.layers q b g
  left u v w n he := by
    simp only [orbit,OrbitNet.point,map_mul] at he ⊢
    exact congrArg (fun x : D.Space => D.filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => n) u • x) he

end Data
end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Lattices
/-! # From adjusted factorizations to a finite list of lattice children

A lattice index is the only discrete datum still needed after fixing
the subgroup and global pair. The pullback, the smooth extension and
the cosets of the periodic extension may all vary from row to row.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift.Orbit

open Transport (Action Bound rem)
open Law (primes)
open Minimax (length)

universe u
variable {G J K : Type*} {X Y : Type u} [Group G] [Group J] [Group K]
  {N Q Q' P W : ℕ} {g : G} {L : Action G} {ε : ℝ}
  {D : Orbit G J X} {ι : K →* J} {C : Problem.{u} → Prop}
  {new : Bound J} {p : ℕ} {b : Fin p} {z : G × G}

namespace Affine

/-- Compatibility of the subgroup's progression substitution. Forming
the row map on its trajectories must be surjective, which is where
the freedom to choose real polynomial coefficients is used. -/
def Row (s : Affine D L) (ι : K →* J) (B : Orbit G K Y) {p : ℕ} (b : Fin p) : Prop :=
  ∀ k : K, ∃ u : K, s.line b (ι u) = ι k ∧ ∀ i, B.read u (b.val+p*i) = B.read k i

/-- The pullback is required only on the global interval. The same
map works for all trajectories of the subgroup. -/
def Pulls (D : Orbit G J X) (ι : K →* J) (B : Orbit G K Y) (N Q Q' : ℕ)
    (a' r' : J) : Prop :=
  ∃ t M : ℕ, 0 < t ∧ Q * t ≤ Q' ∧ Q * (M+1) ≤ Q' ∧
    ∃ φ : ℕ → Y → X, Distortion N t M D.d B.d φ ∧
      ∀ u : K, ∀ n < N, φ n (B.read u n) = D.read (a' * ι u * r') n

theorem transfer {B : Orbit G K Y} {s : Affine D L}
    (proj : ∀ k : K, B.π k = D.π (ι k)) (row : s.Row ι B b)
    (hε : 0 ≤ ε) (a r a' r' : J) (k : K)
    (ha : D.π a' = z.1) (hr : D.π r' = z.2)
    (hk : D.π (ι k) = L p b (rem g z))
    (hl : s.line b a' = a) (hc : ∀ i, D.read (s.line b r') i = D.read r i)
    (pull : Pulls D ι B N Q Q' a' r') (F : ℕ → X → ℂ)
    (hF : LocalSieve.Allowed N Q D.d F) :
    (D.problem L g N Q).Transfer (B.problem L (rem g z) N Q') N b F
      (D.read (a * ι k * r)) ε := by
  obtain ⟨t,M,ht,hqt,hqM,φ,hφ,hg⟩ := pull
  refine change F hF φ ht hφ hqt hqM _ _ k ((proj k).trans hk) ?_ ?_ hε
  · intro i hi
    obtain ⟨u,hu,hu'⟩ := row k
    rw [← hu' i,hg u _ (Minimax.lt_length.mp hi),← s.read_line,map_mul,map_mul,hl,hu]
    exact s.left _ _ _ _ (hc i)
  · intro u hu
    refine ⟨a' * ι u * r',?_,hg u⟩
    rw [map_mul,map_mul,ha,hr,← proj,hu,rem]
    group

/-- A family of lattices of cardinal at most W, specified before
seeing a row. The realization clause only refers to the right-hand
cosets on the row. -/
theorem children {I : Type*} [Fintype I] {Y : I → Type u}
    (s : Affine D L) (hε : 0 ≤ ε) (hW : Fintype.card I ≤ W)
    (B : ∀ i : I, Orbit G K (Y i))
    (proj : ∀ i k, (B i).π k = D.π (ι k))
    (row : ∀ p ∈ primes P, ∀ b : Fin p, ∀ i, s.Row ι (B i) b)
    (ha : ∀ i, C ((B i).problem L (rem g z) N Q'))
    (realize : ∀ p ∈ primes P, ∀ (b : Fin p) (a r : J), new a r →
      D.π a = L p b z.1 → D.π r = L p b z.2 →
      ∃ a' r', D.π a' = z.1 ∧ D.π r' = z.2 ∧ s.line b a' = a ∧
        (∀ j, D.read (s.line b r') j = D.read r j) ∧
        ∃ i, Pulls D ι (B i) N Q Q' a' r') :
    D.Children L g N Q P ι new ε W C z := by
  classical
  let child i := (B i).problem L (rem g z) N Q'
  refine ⟨univ.image child,card_image_le.trans ((card_univ).trans_le hW),?_,?_⟩
  · intro D' hD'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hD'
    exact ha i
  · intro p hp b a k r hn h₁ h₂ h₃ F hF
    obtain ⟨a',r',h₁',h₃',hl,hc,i,hpull⟩ := realize p hp b a r hn h₁ h₃
    exact ⟨child i,mem_image_of_mem child (mem_univ _),
      transfer (proj i) (row p hp b i) hε a r a' r' k h₁' h₃' h₂ hl hc hpull F hF⟩

end Affine
end Chowla.LocalLift.Orbit
end
end

-- Chowla.Forbidden.Single
/-! # Forbidden prime labels on one physical window -/

noncomputable section
noncomputable section
open Finset Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.Forbidden

variable {P : Finset ℕ} {U R K c : ℝ} {d : ℕ} {F : ℝ → ℝ}

private lemma positive_bound (hp : ∀ p ∈ P, Nat.Prime p)
    (hu : ∀ p ∈ P, (p:ℝ) ≤ U) (hU : 1 ≤ U)
    {p : ℕ} (h : p ∈ insert 1 P) : 0 < p ∧ (p:ℝ) ≤ U := by
  rcases mem_insert.mp h with rfl | h'
  · exact ⟨Nat.zero_lt_one,by simpa using hU⟩
  exact ⟨(hp _ h').pos, hu _ h'⟩

/-- Two approximations at coprime dilations yield an integral approximation
on the original interval, with no further loss in the approximation error. -/
lemma descend {A B : ℕ → ℤ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b)
    (hr : ((a:ℝ)*b) * max 1 (Poly.interpolation d * (2*K)) < R)
    (hA : ∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d A (t/a)| ≤ K)
    (hB : ∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d B (t/b)| ≤ K) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D t| ≤ K := by
  have he := CentralLift.compare_scaled (A := A) (B := B) (C := c) (k := 0) (l := 0)
    ha hb (by
      intro t ht
      simp only [Int.cast_zero,add_zero]
      rw [two_mul]
      exact (abs_sub_le _ (F t) _).trans (add_le_add
        (by rw [abs_sub_comm]; exact hA t ht) (hB t ht))) hr
  obtain ⟨D,hD⟩ := CentralLift.descend_pair_all ha hcop he
  exact ⟨D,fun t ht => by rw [← hD]; exact hA t ht⟩

/-- A common set of at most two forbidden labels suffices for all single
or double dilations, including repeated labels. -/
theorem single_unit (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (hx : ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2 ∧ 1 ∉ bad ∧
      ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ bad → q ∉ bad →
        ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D (t/(p*q:ℕ))| ≤ K := by
  let bad (a : ℕ) : Prop := ∃ A : ℕ → ℤ,
    ∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d A (t/a)| ≤ K
  have hd : ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, ∀ r ∈ insert 1 P, ∀ s ∈ insert 1 P,
      bad (p*q) → bad (r*s) → Nat.Coprime (p*q) (r*s) → False := by
    rintro p h₁ q h₂ r h₃ s h₄ ⟨A,hA⟩ ⟨B,hB⟩ hcop
    obtain ⟨h₁',hp'⟩ := positive_bound hp hu hU h₁
    obtain ⟨h₂',hq'⟩ := positive_bound hp hu hU h₂
    obtain ⟨h₃',hr'⟩ := positive_bound hp hu hU h₃
    obtain ⟨h₄',hs'⟩ := positive_bound hp hu hU h₄
    have hUU : ((p*q:ℕ):ℝ) * (r*s:ℕ) ≤ U^4 := by
      rw [Nat.cast_mul,Nat.cast_mul,show U^4 = U*U*(U*U) by ring]
      exact mul_le_mul (mul_le_mul hp' hq' (by positivity) (zero_le_one.trans hU))
        (mul_le_mul hr' hs' (by positivity) (zero_le_one.trans hU)) (by positivity) (by positivity)
    obtain ⟨D,hD⟩ := descend (Nat.mul_pos h₁' h₂') (Nat.mul_pos h₃' h₄') hcop
      ((mul_le_mul_of_nonneg_right hUU (zero_le_one.trans (le_max_left _ _))).trans_lt hr) hA hB
    exact hx D hD
  obtain ⟨B,hB,ho,he⟩ := hit hp bad hd
  exact ⟨B,hB,ho,fun p hp' q hq ha hb D hD => he p hp' q hq ha hb ⟨D,hD⟩⟩

theorem single (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (hx : ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2 ∧ ∀ p ∈ P, ∀ q ∈ P, p ∉ bad → q ∉ bad →
      ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D (t/(p*q:ℕ))| ≤ K := by
  obtain ⟨B,hB,_,he⟩ := single_unit hp hu hU hr hx
  exact ⟨B,hB,fun p hp' q hq => he p (mem_insert_of_mem hp') q (mem_insert_of_mem hq)⟩

variable {ι : Type*} {f : ι → ℝ → ℝ}

theorem finite_unit (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι)
    (hx : ∀ i ∈ A, ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*A.card ∧ 1 ∉ bad ∧
      ∀ i ∈ A, ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ bad → q ∉ bad →
        ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D (t/(p*q:ℕ))| ≤ K :=
  combine A (fun i p q => ∀ D : ℕ → ℤ,
    ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D (t/(p*q:ℕ))| ≤ K)
    (fun i hi => single_unit hp hu hU hr (hx i hi))

theorem finite (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι)
    (hx : ∀ i ∈ A, ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*A.card ∧ ∀ i ∈ A, ∀ p ∈ P, ∀ q ∈ P,
      p ∉ bad → q ∉ bad →
        ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D (t/(p*q:ℕ))| ≤ K := by
  obtain ⟨B,hB,_,he⟩ := finite_unit hp hu hU hr A hx
  exact ⟨B,hB,fun i hi p hp' q hq =>
    he i hi p (mem_insert_of_mem hp') q (mem_insert_of_mem hq)⟩

theorem finite_one (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι)
    (hx : ∀ i ∈ A, ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*A.card ∧ ∀ i ∈ A, ∀ p ∈ P, p ∉ bad →
      ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D (t/p)| ≤ K := by
  obtain ⟨B,hB,ho,he⟩ := finite_unit hp hu hU hr A hx
  refine ⟨B,hB,fun i hi p hp' ha => ?_⟩
  simpa only [Nat.mul_one] using he i hi p (mem_insert_of_mem hp') 1 (mem_insert_self _ _) ha ho

end Chowla.Forbidden
end
end

-- Chowla.Ascent.Segment
/-! # Labels and growth factors for a consecutive set of stages -/

noncomputable section
noncomputable section
open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Bins.Supply

variable {Q : ℕ} (s : Supply Q)

/-- The jth through (j+l−1)th stages. A segment starting at zero
is definitionally the block of length l. -/
abbrev segment (j l : ℕ) (i : Fin l × Fin (k Q)) : Slot :=
  s.stage (i.1.val+j) i.2

/-- The integral length multiplier at one stage. -/
def D (j : ℕ) (x : Label (s.stage j)) : ℕ :=
  ⌊Fixed.X (chosen (s.stage j) x)⌋₊

/-- The composite length multiplier for an entire segment. -/
def factor (j l : ℕ) (x : Label (s.segment j l)) : ℕ :=
  ∏ i : Fin l, s.D (i.val+j) (fun t => x (i,t))

theorem factor_pos (j l : ℕ) (x : Label (s.segment j l)) :
    0 < s.factor j l x :=
  prod_pos fun i _ => s.stage_D_pos (i.val+j) _

theorem factor_zero (j : ℕ) (x : Label (s.segment j 0)) :
    s.factor j 0 x = 1 := by simp [factor]

/-- Split off the fresh tuple of bin labels. -/
def split (j l : ℕ) : Label (s.segment j (l+1)) ≃
    Label (s.segment j l) × Label (s.stage (l+j)) where
  toFun x := (fun i => x (i.1.castSucc,i.2), fun t => x (Fin.last l,t))
  invFun y := fun i => Fin.lastCases (motive := fun r => (s.segment j (l+1) (r,i.2)).Label)
    (y.2 i.2) (fun r => y.1 (r,i.2)) i.1
  left_inv x := by
    ext ⟨i,t⟩
    induction i using Fin.lastCases <;> simp
  right_inv y := by
    refine Prod.ext ?_ ?_
    · funext i
      simp
    · funext i
      simp

theorem factor_succ (j l : ℕ) (x : Label (s.segment j (l+1))) :
    s.factor j (l+1) x = s.D (l+j) ((s.split j l x).2) *
      s.factor j l ((s.split j l x).1) := by
  unfold factor
  rw [Fin.prod_univ_castSucc, mul_comm]
  rfl

theorem prior_succ (j l : ℕ) (x : Label (s.segment j (l+1))) :
    prior (s.segment j (l+1)) x =
      prior (s.segment j l) (s.split j l x).1 *
      prior (s.stage (l+j)) (s.split j l x).2 := by
  unfold prior
  rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc, Fintype.prod_prod_type]
  rfl

theorem weight_succ (j l : ℕ) (x : Label (s.segment j (l+1))) (z : ℕ) :
    Fixed.L (chosen (s.segment j (l+1)) x) z =
      Fixed.L (chosen (s.segment j l) (s.split j l x).1) z *
      Fixed.L (chosen (s.stage (l+j)) (s.split j l x).2) z := by
  unfold Fixed.L
  rw [Fintype.prod_prod_type, Fin.prod_univ_castSucc, Fintype.prod_prod_type]
  rfl

theorem sum_succ (j l : ℕ) (F : Label (s.segment j l) → Label (s.stage (l+j)) → ℝ) :
    (∑ x, prior (s.segment j (l+1)) x * F (s.split j l x).1 (s.split j l x).2) =
      ∑ y, prior (s.segment j l) y * ∑ t, prior (s.stage (l+j)) t * F y t := by
  simp only [s.prior_succ, mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type' (fun y t =>
    (prior (s.segment j l) y * prior (s.stage (l+j)) t) * F y t)]
  exact Fintype.sum_equiv (s.split j l) _ _ fun _ => rfl

end Chowla.Bins.Supply
end
end

-- Chowla.Ascent.State
/-! # A valid code at an intermediate stage -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent

/-- Deterministic fields for a fixed choice of bins up to a stage. -/
structure State where
  H : ℕ
  T : ℕ
  w : Weight
  a : Code H

namespace State

def error (z : State) (u : Cut) := risk u (128*z.T) z.w.W z.a

theorem error_nonneg (z : State) (u : Cut) : 0 ≤ z.error u :=
  risk_nonneg u _ z.w.bdd z.w.nonneg z.a

/-- The bounds needed to apply another stage of the numerical schedule. -/
structure Valid (z : State) (Q : ℕ) (B₀ : ℝ) (j : ℕ) : Prop where
  pos : 0 < z.T
  time : z.T ≤ z.H
  low : Q^(2^j) ≤ z.H
  high : (z.H : ℝ) ≤ X Q (j*k Q)
  period : Real.log z.w.M ≤ X Q (j*k Q)
  primes : ∀ p : ℕ, p.Prime → p ∣ z.w.M → (p:ℝ) ≤ X Q (j*k Q)
  cap : ∀ n, z.w.W n ≤ B Q B₀ j
  cost : z.a.cost ≤ z.H * rho Q j / B Q B₀ j

variable {Q j : ℕ} {B₀ : ℝ} {z : State} (s : Bins.Supply Q)

/-- Deterministic transformation of lengths and weights at one stage. -/
structure Advances (z z' : State) (j : ℕ) (x : Label (s.stage j)) : Prop where
  height : z'.H = s.D j x * z.H
  time : z'.T = s.D j x * z.T
  weight : ∀ n, z'.w.W n = z.w.W n * Fixed.L (chosen (s.stage j) x) n

theorem small_primes (hz : z.Valid Q B₀ j) (x : Label (s.stage j))
    (p : ℕ) (hp : p.Prime) (h : p ∣ z.w.M * Fixed.q (chosen (s.stage j) x)) :
    (p:ℝ) ≤ X Q ((j+1)*k Q) := by
  rcases hp.dvd_mul.mp h with h | h
  · exact (hz.primes p hp h).trans
      (X_mono Q (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  by_contra hn
  refine (hp.coprime_iff_not_dvd.mp ?_) h
  refine Nat.Coprime.prod_right (fun i _ => Nat.Coprime.prod_right (fun r hr =>
    (Nat.coprime_primes hp (((s.stage j i).bin (x i)).hp r hr)).mpr ?_))
  intro he
  subst r
  exact hn (s.stage_upper j p (mem_biUnion.mpr
    ⟨i, mem_univ i, (s.stage j i).bin_subset (x i) hr⟩)).le

theorem low_next (hz : z.Valid Q B₀ j) (x : Label (s.stage j)) :
    Q^(2^(j+1)) ≤ s.D j x * z.H := by
  rw [pow_succ, pow_mul, sq]
  exact Nat.mul_le_mul (hz.low.trans (s.stage_H_le_D j x hz.high)) hz.low

def toll (Q j : ℕ) : ℝ :=
  2 * √(beta Q) + √(√(8 * (Sample.Schedule.L Q * beta Q * rho Q j * R Q j / theta Q j)))

def extraToll (Q j : ℕ) : ℝ :=
  2 * √(√(Real.exp (8 * k Q / v Q (j * k Q)) - 1))

theorem toll_nonneg (Q j : ℕ) : 0 ≤ toll Q j := by unfold toll; positivity
theorem extraToll_nonneg (Q j : ℕ) : 0 ≤ extraToll Q j := by unfold extraToll; positivity

theorem next_one (u : Cut) (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hz : z.Valid Q B₀ j) (x : Label (s.stage j)) :
    ∃ z' : State, z'.Valid Q B₀ (j+1) ∧ Advances s z z' j x ∧
      √(z'.error u) ≤ Sample.Schedule.L Q *
        √(risk u (128*z.T) (fun n => z.w.W n * Fixed.A (chosen (s.stage j) x) n) z.a)
        + toll Q j := by
  let b := chosen (s.stage j) x
  let D := s.D j x
  have hs : Fixed.Separate b := (s.stage_separate j).fixed x
  have hc : (Fixed.q b).Coprime z.w.M := (s.stage_coprime j hz.primes).coprime_dvd_left
    (StageBins.chosen_q_dvd (s.stage j) x)
  have hp (p : ℕ) (h : p ∈ Fixed.S b) : z.H ≤ p := by
    exact_mod_cast hz.high.trans (s.stage_lower j p
      (StageBins.subset (s.stage j) x h)).le
  have ht : 0 < 128*z.T := Nat.mul_pos (by decide) hz.pos
  have hB := B_pos Q (zero_lt_one.trans_le hb) j
  obtain ⟨a, ha, he⟩ := fixed_step u z.w b z.a hs hc hp ht (hz.pos.trans_le hz.time)
    (s.stage_D_pos j x) rfl (s.stage_D_le j x)
    (zero_le_one.trans (L_ge_one Q)) (s.stage_d_le j x) hB hz.cap
    (rho_pos Q j).le (theta_pos Q j) hz.cost (s.stage_cap j hj x)
  let z' : State := ⟨D*z.H, D*z.T, z.w.extend hs hc, a⟩
  refine ⟨z', ?_, ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
  · refine ⟨Nat.mul_pos (s.stage_D_pos j x) hz.pos,
      Nat.mul_le_mul_left _ hz.time, low_next s hz x, s.stage_H j x hz.high,
      s.stage_log j x z.w.pos hz.period, small_primes s hz x,
      z.w.extend_bound hs hc hz.cap (s.stage_cap j hj x),
      ha.trans ?_⟩
    exact hQ.closure hb hb' hj rfl hz.low (s.stage_period j x z.w.pos hz.period)
  · rw [show ⌊Fixed.X (chosen (s.stage j) x)⌋₊ * (128*z.T) = 128*(D*z.T)
      from Nat.mul_left_comm _ _ _, Fintype.card_fin, add_assoc] at he
    exact he

end State
end Chowla.Ascent
end
end

-- Chowla.Ascent.Interface
/-! # The two code families supplied by the paired-prime iteration -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent

variable {Q : ℕ} (s : Bins.Supply Q)

abbrev Pre := Label (s.block (h Q))
abbrev Post := Label (s.segment (h Q) (m Q-h Q))
abbrev H (b : Pre s) : ℕ := Q^2 * s.factor 0 (h Q) b
abbrev T (b : Pre s) : ℕ := Q * s.factor 0 (h Q) b
abbrev P (j : Post s) : ℕ := s.factor (h Q) (m Q-h Q) j

abbrev old (A : Finset ℕ) (U V : ℝ) (b : Pre s) (z : ℕ) : ℝ :=
  Divisors.W A U V z * Fixed.L (chosen (s.block (h Q)) b) z

abbrev total (A : Finset ℕ) (U V : ℝ) (j : Post s) (b : Pre s) (z : ℕ) : ℝ :=
  old s A U V b z * Fixed.L (chosen (s.segment (h Q) (m Q-h Q)) j) z

/-- A common pair of dictionaries at the end of the initial segment and the
end of the suffix, with error bounds valid for arbitrarily good fits. -/
structure Books (u : Cut) (ε : ℝ) where
  A : Finset ℕ
  U : ℝ
  V : ℝ
  seed : Sample.SeedWeights A U V ε Q
  lower : ∀ b : Pre s, Code (H s b)
  upper : ∀ j : Post s, ∀ b : Pre s, Code (P s j * H s b)
  length : ∀ b, Q^(2^(h Q)) ≤ H s b
  lower_cost : ∀ b, (lower b).cost ≤
    H s b * rho Q (h Q) / B Q (V / Divisors.mass A) (h Q)
  upper_cost : ∀ j b, (upper j b).cost ≤
    ((P s j * H s b : ℕ):ℝ) * rho Q (m Q) / B Q (V / Divisors.mass A) (m Q)
  lower_err : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ f in (fits u : Filter Obs),
    (∑ b, prior (s.block (h Q)) b *
      err u (128*T s b) f (old s A U V b) (lower b)) ≤ (e Q ε (h Q))^2 + ξ
  upper_err : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ f in (fits u : Filter Obs),
    (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      ∑ b, prior (s.block (h Q)) b * err u (128*(P s j*T s b)) f
        (total s A U V j b) (upper j b)) ≤ (e Q ε (m Q))^2 + ξ

end Chowla.Ascent
end
end

-- Chowla.Ascent.AverageStep
/-! # Averaging a fresh stage, conditionally and jointly -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent.State

variable {Q j : ℕ} {B₀ : ℝ} {z : State} (s : Bins.Supply Q) (u : Cut)

theorem risk_A_nonneg (x : Label (s.stage j)) (z : State) :
    0 ≤ risk u (128*z.T) (fun n => z.w.W n * Fixed.A (chosen (s.stage j) x) n) z.a := by
  rw [← risk_extra]
  exact expect_nonneg (fun c _ => risk_nonneg u _ (z.w.row_bdd _ c)
    (fun n => mul_nonneg (z.w.nonneg _) (Fixed.U_nonneg _ c n)) z.a)

theorem one_stage (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hz : z.Valid Q B₀ j) :
    ∃ z' : Label (s.stage j) → State,
      (∀ x, (z' x).Valid Q B₀ (j+1)) ∧
      (∀ x, Advances s z (z' x) j x) ∧
      √(∑ x, prior (s.stage j) x * (z' x).error u) ≤
        Sample.Schedule.L Q * √(z.error u) +
        (Sample.Schedule.L Q * extraToll Q j + toll Q j) := by
  choose z' hv ha he using next_one s u hQ hb hb' hj hz
  refine ⟨z', hv, ha, ?_⟩
  have hm := risk_over_bins u z.w z.a (s.stage_separate j) (s.stage_coprime j hz.primes)
    (Nat.mul_pos (by decide : 0 < 128) hz.pos) (hz.pos.trans_le hz.time) (s.stage_budget j)
  have h := weighted_rms_le (StageBins.prior_nonneg (s.stage j)) (StageBins.prior_sum _)
    (fun x => (z' x).error_nonneg u) (fun x => risk_A_nonneg s u x z)
    (zero_le_one.trans (L_ge_one Q)) (toll_nonneg Q j) he (z.error_nonneg u) hm
  rwa [mul_add, add_assoc] at h

theorem recurrence (Q j : ℕ) (ε : ℝ) :
    e Q ε (j+1) =
      Sample.Schedule.L Q * e Q ε j +
        (Sample.Schedule.L Q * extraToll Q j + toll Q j) := by
  rw [e, toll, extraToll]
  ring

variable {Y : Type*} [Fintype Y] (p : Y → ℝ) (Z : Y → State) {ε : ℝ}

theorem next_many (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y = 1)
    (hz : ∀ y, (Z y).Valid Q B₀ j)
    (he : √(∑ y, p y * (Z y).error u) ≤ e Q ε j) :
    ∃ Z' : Y → Label (s.stage j) → State,
      (∀ y x, (Z' y x).Valid Q B₀ (j+1)) ∧
      (∀ y x, Advances s (Z y) (Z' y x) j x) ∧
      √(∑ y, p y * ∑ x, prior (s.stage j) x * (Z' y x).error u) ≤
        e Q ε (j+1) := by
  choose Z' hv ha herr using fun y => one_stage s u hQ hb hb' hj (hz y)
  refine ⟨Z', hv, ha, ?_⟩
  have hK := zero_le_one.trans (L_ge_one Q)
  have hE := add_nonneg (mul_nonneg hK (extraToll_nonneg Q j)) (toll_nonneg Q j)
  rw [recurrence]
  exact (weighted_rms hp hn (fun y => sum_nonneg fun x _ =>
    mul_nonneg (StageBins.prior_nonneg _ _) ((Z' y x).error_nonneg u))
    (fun y => (Z y).error_nonneg u) hK hE herr).trans
      (add_le_add (mul_le_mul_of_nonneg_left he hK) le_rfl)

end Chowla.Ascent.State
end
end

-- Chowla.Ascent.Initial
/-! # Starting the recursion at the supplied divisor dictionary -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open scoped Topology
namespace Chowla.Ascent

variable {Q : ℕ} {ε U V : ℝ} {A : Finset ℕ}

def initialWeight (h : Sample.SeedWeights A U V ε Q) : Weight where
  M := (2*Q).factorial
  pos := Nat.factorial_pos _
  W := fun z => Divisors.W A U V z
  nonneg := h.nonneg
  periodic := h.period
  invariant := h.invariant
  mass := fun u k => (h.average u k).2

def start (h : Sample.SeedWeights A U V ε Q) (a : Code (Q^2)) : State :=
  ⟨Q^2, Q, initialWeight h, a⟩

theorem log_factorial (N : ℕ) (h : 0 < N) :
    Real.log (N.factorial:ℝ) ≤ (N:ℝ)^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast h
  have hm := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos N))
    (Nat.cast_le.mpr (Nat.factorial_le_pow N))
  rw [Nat.cast_pow, Real.log_pow] at hm
  rw [sq]
  exact hm.trans (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)) hn.le)

theorem valid_start (hQ : Large Q) (h : Sample.SeedWeights A U V ε Q)
    (a : Code (Q^2)) (ha : a.cost ≤ (Q:ℝ)^2 * Sample.rho₀ Q / (V / Divisors.mass A)) :
    (start h a).Valid Q (V / Divisors.mass A) 0 := by
  have hbase := hQ.ranges.base
  have ht : Q ≤ Q^2 := by rw [sq]; exact Nat.le_mul_self _
  refine ⟨h.hQ, ht, by rw [pow_zero, pow_one]; exact ht, ?_, ?_, ?_, h.bound, ?_⟩
  · change ((Q^2:ℕ):ℝ) ≤ _
    rw [zero_mul, Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by norm_num : (1 : ℝ) ≤ 2)) 2).trans hbase
  · rw [zero_mul]
    exact (log_factorial (2*Q) (Nat.mul_pos (by decide) h.hQ)).trans (by
      push_cast; exact hbase)
  · intro p hp hd
    rw [zero_mul]
    have hl : p ≤ 2*Q := hp.dvd_factorial.mp hd
    have hq : 1 ≤ 2*(Q:ℝ) := by
      have hq' := hQ.q1
      linarith
    exact le_trans (by exact_mod_cast hl : (p:ℝ) ≤ 2*(Q:ℝ))
      ((le_self_pow₀ hq (by decide : (2:ℕ) ≠ 0)).trans hbase)
  · change a.cost ≤ (↑(Q^2):ℝ) * rho Q 0 / B Q _ 0
    rwa [rho_zero, B_zero, Nat.cast_pow]

theorem start_of_seed (u : Cut) (hQ : Large Q) (hs : Sample.Seed u 128 ε Q) :
    ∃ (A : Finset ℕ) (U V : ℝ) (h : Sample.SeedWeights A U V ε Q) (a : Code (Q^2)),
      (start h a).Valid Q (V / Divisors.mass A) 0 ∧
      √((start h a).error u) ≤ e Q ε 0 := by
  obtain ⟨A,U,V,book,read,h,hm,hb,hc,hr⟩ := hs
  let a : Code (Q^2) := ⟨book,read,hm,hb⟩
  refine ⟨A,U,V,h,a,valid_start hQ h a hc, ?_⟩
  rw [e]
  apply Real.sqrt_le_sqrt
  change risk u (128*Q) (initialWeight h).W a ≤ ε / 128
  rw [Nat.mul_comm 128]
  by_contra! hbad
  let δ := risk u (Q*128) (initialWeight h).W a - ε / 128
  have hd : 0 < δ := sub_pos.mpr hbad
  have he : risk u (Q*128) (initialWeight h).W a ≤ (16*δ+ε) / 128 := by
    refine le_of_tendsto (tendsto_err u (Q*128) (initialWeight h).bdd a) ?_
    filter_upwards [eventually_fit u (2*Q*128) hd] with f hf
    rw [err_eq_risk]
    refine le_trans (div_le_div_of_nonneg_right (hr hf le_rfl) (by positivity)) ?_
    have hq := h.hQ
    exact le_of_eq (by push_cast; field_simp)
  unfold δ at hd he
  linarith only [hd, he]

end Chowla.Ascent
end
end

-- Chowla.Ascent.Iterate
/-! # Iteration over a consecutive set of prime stages -/

noncomputable section
noncomputable section
open Finset Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent.State

variable {Q j l : ℕ} {B₀ ε : ℝ} (s : Bins.Supply Q)

/-- The arithmetic parameters of a whole segment are deterministic. -/
structure Across (z z' : State) (j l : ℕ) (x : Label (s.segment j l)) : Prop where
  height : z'.H = s.factor j l x * z.H
  time : z'.T = s.factor j l x * z.T
  weight : ∀ n, z'.w.W n = z.w.W n * Fixed.L (chosen (s.segment j l) x) n

theorem across_zero (z : State) (j : ℕ) (x : Label (s.segment j 0)) :
    Across s z z j 0 x := by
  refine ⟨by rw [s.factor_zero, one_mul], by rw [s.factor_zero, one_mul], fun n => ?_⟩
  simp [Fixed.L]

theorem across_succ {z y z' : State} {x : Label (s.segment j (l+1))}
    (h : Across s z y j l (s.split j l x).1)
    (h' : Advances s y z' (l+j) (s.split j l x).2) :
    Across s z z' j (l+1) x := by
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [h'.height, h.height, s.factor_succ, mul_assoc]
  · rw [h'.time, h.time, s.factor_succ, mul_assoc]
  rw [h'.weight, h.weight, s.weight_succ, mul_assoc]

variable (u : Cut) {Y : Type*} [Fintype Y] (p : Y → ℝ) (Z : Y → State)

/-- An arbitrary initial segment can remain fixed as the second label of the
new words. This retains one common earlier code across all suffixes. -/
theorem run (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hl : l+j ≤ m Q) (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y = 1)
    (hz : ∀ y, (Z y).Valid Q B₀ j)
    (he : √(∑ y, p y * (Z y).error u) ≤ e Q ε j) :
    ∃ Z' : Label (s.segment j l) → Y → State,
      (∀ x y, (Z' x y).Valid Q B₀ (l+j)) ∧
      (∀ x y, Across s (Z y) (Z' x y) j l x) ∧
      √(∑ x, prior (s.segment j l) x * ∑ y, p y * (Z' x y).error u) ≤ e Q ε (l+j) := by
  induction l with
  | zero =>
    refine ⟨fun _ y => Z y, fun x y => by simpa only [zero_add] using hz y,
      fun x y => across_zero s (Z y) j x, ?_⟩
    rwa [← sum_mul, StageBins.prior_sum, one_mul, zero_add]
  | succ l ih =>
    obtain ⟨z, hv, ha, herr⟩ := ih (by omega)
    let A := Label (s.segment j l)
    let p' (i : A × Y) := prior (s.segment j l) i.1 * p i.2
    let Z₁ (i : A × Y) := z i.1 i.2
    have hp' (i) : 0 ≤ p' i := mul_nonneg (StageBins.prior_nonneg _ _) (hp _)
    have hn' : ∑ i, p' i = 1 := by
      simp only [p', Fintype.sum_prod_type, ← mul_sum, hn, mul_one]
      exact StageBins.prior_sum (s.segment j l)
    have he' : √(∑ i, p' i * (Z₁ i).error u) ≤ e Q ε (l+j) := by
      simpa only [p', Z₁, Fintype.sum_prod_type, mul_assoc, ← mul_sum] using herr
    obtain ⟨Z₂, hv₂, ha₂, he₂⟩ := next_many s u p' Z₁ hQ hb hb' (j := l+j)
      (by omega) hp' hn' (fun i => hv i.1 i.2) he'
    let Z₃ := fun (x : Label (s.segment j (l+1))) y =>
      Z₂ ((s.split j l x).1, y) (s.split j l x).2
    refine ⟨Z₃, ?_, ?_, ?_⟩
    · intro x y
      rw [Nat.succ_add]
      exact hv₂ _ _
    · exact fun x y => across_succ s (ha _ _) (ha₂ ((s.split j l x).1, y) _)
    · rw [Nat.succ_add, s.sum_succ j l (fun i t => ∑ y, p y * (Z₂ (i,y) t).error u)]
      refine le_trans (le_of_eq (congrArg Real.sqrt ?_)) he₂
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp only [p', mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun t _ => by ring

end Chowla.Ascent.State
end
end

-- Chowla.Ascent.TwoCuts
/-! # Two compatible terminal collections from the same recursion -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent

variable {Q : ℕ} {ε : ℝ} (s : Bins.Supply Q) (u : Cut)

theorem two_cuts {B₀ : ℝ} (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (z : State) (hv : z.Valid Q B₀ 0) (he : √(z.error u) ≤ e Q ε 0) :
    ∃ (y : Pre s → State) (x : Post s → Pre s → State),
      (∀ b, (y b).Valid Q B₀ (h Q)) ∧
      (∀ b, State.Across s z (y b) 0 (h Q) b) ∧
      √(∑ b, prior (s.block (h Q)) b * (y b).error u) ≤ e Q ε (h Q) ∧
      (∀ j b, (x j b).Valid Q B₀ (m Q)) ∧
      (∀ j b, State.Across s (y b) (x j b) (h Q) (m Q-h Q) j) ∧
      √(∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
        ∑ b, prior (s.block (h Q)) b * (x j b).error u) ≤ e Q ε (m Q) := by
  obtain ⟨Y,hy,ha,hE⟩ := State.run s u (fun _ : Unit => 1) (fun _ => z)
    hQ hb hb' (j := 0) (l := h Q) (ε := ε) hQ.hm
    (fun _ => zero_le_one) (by simp) (fun _ => hv) (by simpa)
  let y : Pre s → State := fun b => Y b ()
  have hY (b) : (y b).Valid Q B₀ (h Q) := hy b ()
  have hE' : √(∑ b, prior (s.block (h Q)) b * (y b).error u) ≤ e Q ε (h Q) := by
    simp only [Fintype.sum_unique, one_mul] at hE
    exact hE
  obtain ⟨x,hx,ht,hE₂⟩ := State.run s u (prior (s.block (h Q))) y
    hQ hb hb' (l := m Q-h Q) (Nat.sub_add_cancel hQ.hm).le
    (StageBins.prior_nonneg _) (StageBins.prior_sum _) hY hE'
  rw [Nat.sub_add_cancel hQ.hm] at hx hE₂
  exact ⟨y,x,hY,(fun b => ha b ()),hE',hx,ht,hE₂⟩

end Chowla.Ascent
end
end

-- Chowla.Ascent.Finish
/-! # Extracting actual dictionary words for a common fit -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
open scoped Topology
namespace Chowla.Ascent

namespace State

variable (z : State) {h₁ : ℕ}

/-- Reindex a code after identifying its length arithmetically. -/
def code (h : z.H = h₁) : Code h₁ := h ▸ z.a

theorem code_cost (h : z.H = h₁) : (z.code h).cost = z.a.cost := by
  subst h₁
  rfl

theorem tendsto_code (u : Cut) (h : z.H = h₁)
    {t : ℕ} {W : ℕ → ℝ} (ht : z.T = t) (hw : ∀ n, z.w.W n = W n) :
    Tendsto (fun f => err u (128*t) f W (z.code h)) (fits u : Filter Obs)
      (𝓝 (z.error u)) := by
  subst h₁ t
  rw [← funext hw]
  exact tendsto_err u _ z.w.bdd z.a

end State

theorem eventually_sq {u : Cut} {F : Obs → ℝ} {r e : ℝ}
    (ht : Tendsto F (fits u : Filter Obs) (𝓝 r)) (h : √r ≤ e) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ f in (fits u : Filter Obs), F f ≤ e^2 + ξ := by
  have hr := (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h)).mp h
  exact (ht.eventually (gt_mem_nhds (hr.trans_lt (lt_add_of_pos_right _ hξ)))).mono
    (fun _ he => le_of_lt he)

end Chowla.Ascent
end
end

-- Chowla.Ascent.Books
/-! # Two compatible small dictionaries for composite and prime recovery -/

noncomputable section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
open scoped Topology
namespace Chowla.Ascent

variable {Q : ℕ} {ε : ℝ} (s : Bins.Supply Q) (u : Cut)

/-- Run the paired-prime construction to the two specified cuts. -/
theorem books (hQ : Large Q) (hseed : Sample.Seed u 128 ε Q) :
    Nonempty (Books s u ε) := by
  obtain ⟨A,U,V,hs,a,hv,he⟩ := start_of_seed u hQ hseed
  obtain ⟨y,x,hy,ha,hE,hx,ht,hE₂⟩ := two_cuts s u hQ hs.capLo hs.capHi (start hs a) hv he
  have hyH (b) : (y b).H = H s b :=
    (ha b).height.trans (Nat.mul_comm _ _)
  have hyT (b) : (y b).T = T s b :=
    (ha b).time.trans (Nat.mul_comm _ _)
  have hyW (b n) : (y b).w.W n = old s A U V b n := (ha b).weight n
  have hxH (j b) : (x j b).H = P s j * H s b :=
    (ht j b).height.trans (congrArg (_ * ·) (hyH b))
  have hxT (j b) : (x j b).T = P s j * T s b :=
    (ht j b).time.trans (congrArg (_ * ·) (hyT b))
  have hxW (j b n) : (x j b).w.W n = total s A U V j b n :=
    (ht j b).weight n |>.trans (congrArg (· * _) (hyW b n))
  refine ⟨⟨A,U,V,hs,(fun b => (y b).code (hyH b)),
    (fun j b => (x j b).code (hxH j b)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro b
    exact (hy b).low.trans_eq (hyH b)
  · intro b
    rw [State.code_cost]
    simpa only [hyH b] using (hy b).cost
  · intro j b
    rw [State.code_cost]
    simpa only [hxH j b] using (hx j b).cost
  · intro ξ hξ
    refine eventually_sq ?_ hE hξ
    exact tendsto_finsetSum _ fun b _ =>
      ((y b).tendsto_code u (hyH b) (hyT b) (hyW b)).const_mul _
  · intro ξ hξ
    refine eventually_sq ?_ hE₂ hξ
    exact tendsto_finsetSum _ fun j _ =>
      (tendsto_finsetSum _ fun b _ =>
        ((x j b).tendsto_code u (hxH j b) (hxT j b) (hxW j b)).const_mul _).const_mul _

/-- Independent choices of slots are permitted at every sufficiently large scale. -/
theorem books_eventually (u : Cut) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, ∀ s : Bins.Supply Q, Nonempty (Books s u (ε Q)) := by
  obtain ⟨ε,hε,ht,he⟩ := Sample.seeds u 128
  refine ⟨ε,hε,ht,?_⟩
  filter_upwards [he, large] with Q hseed hQ
  exact fun s => books s u hQ hseed

end Chowla.Ascent
end
end

-- Chowla.Lift.Normalize
/-! # Horizontal normalization with polynomial losses -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter ErdosGRH Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum

variable {ι α : Type*} {Y Q h Z T K m w r₀ : ℝ} {d b b₀ p q A : ℕ}
  {E : Edges α} {P : Finset ℕ} {x : α → ℝ} {v : α → ℕ → ι → ℝ}
  {z : α → ℕ → ℝ} {W : ι → ℝ} {R : α → ℕ → ι → ℤ} {a l : α}

/-- A bounded integral polynomial on the comparison window is constant, even when
the center of the range of values is an arbitrary real number. -/
theorem right_constant {f : ℕ → ℤ}
    (hf : ∀ t : ℝ, |t-m| ≤ r₀ → |rightEval d f t - w| ≤ K)
    (hr : max 1 (interpolation d * K) < r₀) :
    ∀ t : ℝ, rightEval d f t = f 0 := by
  let g := series d (fun i => (f i:ℝ)) - C w
  have hg : g.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le (series_degree _ _) (by simp))
  have hc (i : ℕ) (hi : 0 < i) (hi' : i ≤ d) : ∃ z : ℤ, g.coeff i * (1:ℝ)^i = z := by
    refine ⟨f i,?_⟩
    rw [show g = _ from rfl,coeff_sub,series_coeff hi',coeff_C,ite_eq_right hi.ne',
      sub_zero,one_pow,mul_one]
  have hsmall (t : ℝ) (ht : |t-m| ≤ r₀) : |g.eval t| ≤ K := by
    rw [show g = _ from rfl,Polynomial.eval_sub,series_eval,eval_C]
    exact hf t ht
  have hdeg := const_of_clear hg zero_lt_one hc hsmall (by rwa [one_mul])
  intro t
  have h := congrArg (fun f : ℝ[X] => f.eval t) (eq_C_of_natDegree_le_zero hdeg.le)
  dsimp only [g] at h
  rw [Polynomial.eval_sub,series_eval,eval_C,eval_C,coeff_sub,series_coeff (Nat.zero_le _),
    coeff_C_zero] at h
  exact sub_left_inj.mp h

def moved (b b₀ p q : ℕ) (c L R : ℕ → ι → ℤ) (i : ι) (j : ℕ) :=
  clearHorizontal b b₀ c j i + stretch p R j i - stretch q L j i

theorem moved_eval (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (d p q : ℕ) (c L R : ℕ → ι → ℤ) (i : ι) (t : ℝ) :
    rightEval d (moved b b₀ p q c L R i) t =
      ((b:ℝ) • rightVector d b₀ c t + rightVector d 1 R (p*t) -
        rightVector d 1 L (q*t)) i := by
  rw [← horizontal_clear hb₀ hd,← stretch_eval,← stretch_eval]
  rw [show moved b b₀ p q c L R i = fun j =>
    clearHorizontal b b₀ c j i + stretch p R j i - stretch q L j i by rfl,right_sub,right_add]
  simp only [rightVector,Pi.add_apply,Pi.sub_apply,Nat.cast_one,div_one]

variable [Fintype ι] {B : Bracket ι} {c : ℕ → ι → ℤ} {D : ℕ → ℤ}

theorem moved_value (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (e : RawEdge B d b₀ (v a) (v l) (z a) (z l) p q c D T m r₀)
    (R : α → ℕ → ι → ℤ) (i : ι) (t : ℝ) :
    rightEval d (moved b b₀ p q c (R a) (R l) i) t =
      vectorEval (2*d) (normalVector d b (v a) (R a)) (q*t) i -
      vectorEval (2*d) (normalVector d b (v l) (R l)) (p*t) i -
      b * (e.e i).eval t := by
  rw [moved_eval hb₀ hd,normalVector_eval,normalVector_eval,e.horizontal]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The two charts differ by a constant after dilation. Thus the adjusted right
factor, which has integral coefficients, is exactly constant on the horizontal space. -/
theorem moved_constant (hp : Positions E x P Y Q) (he : (p,q) ∈ E a l)
    (hh : 0 < h) (hy : 12 ≤ Y) (hz : 6 ≤ Z)
    (hb₀ : 0 < b₀) (hd : b₀ ∣ b) (hb : (b:ℝ) ≤ K)
    (e : RawEdge B d b₀ (v a) (v l) (z a) (z l) p q c D T (h*x a/q) (h/Q))
    (ha : ∀ t : ℝ, |t-h*x a| ≤ Z*h → ∀ i, |vectorEval (2*d)
      (normalVector d b (v a) (R a)) t i - W i * Y * Real.log (t/(h*x a))| ≤ K)
    (hl : ∀ t : ℝ, |t-h*x l| ≤ Z*h → ∀ i, |vectorEval (2*d)
      (normalVector d b (v l) (R l)) t i - W i * Y * Real.log (t/(h*x l))| ≤ K)
    (hr : max 1 (interpolation d * (2*K+K*T)) < h/Q) :
    ∃ C : ι → ℤ, ∀ t : ℝ, (b:ℝ) • rightVector d b₀ c t + rightVector d 1 (R l) (p*t)
      - rightVector d 1 (R a) (q*t) = fun i => (C i:ℝ) := by
  let f := moved b b₀ p q c (R a) (R l)
  refine ⟨fun i => f i 0,?_⟩
  intro t
  funext i
  rw [← moved_eval hb₀ hd]
  apply right_constant (w := W i * Y * Real.log (q*x l/(p*x a))) (m := h*x a/q) _ hr
  intro u hu
  have hm : |h*x a/q - h*x a/q| ≤ h/Q := by
    rw [sub_self,abs_zero]
    exact (div_pos hh hp.qpos).le
  obtain ⟨h₁,h₂⟩ := two_centers hp he hh hm hu
  have ha' := ha _ (h₁.trans (mul_le_mul_of_nonneg_right hz hh.le)) i
  have hl' := hl _ (h₂.trans (mul_le_mul_of_nonneg_right hz hh.le)) i
  have he' : |(b:ℝ) * (e.e i).eval u| ≤ K*T := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hb (e.esmall u hu i) (abs_nonneg _) ((Nat.cast_nonneg b).trans hb)
  rw [moved_value hb₀ hd e,← dilated_logs hp he hy hh h₁,mul_sub]
  apply (le_of_eq _).trans ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans ((add_le_add ha' hl').trans_eq (two_mul K).symm)) he'))
  congr 1
  ring

theorem window_height (hq : 16 ≤ Q) (hh : Q^20 ≤ h) :
    Q^4 ≤ h/Q := by
  have h1 : 1 ≤ Q := by linarith
  rw [le_div_iff₀ (by linarith : 0 < Q),← pow_succ]
  exact (pow_le_pow_right₀ h1 (show 5 ≤ 20 by decide)).trans hh

theorem rigid_height (hq : 16 ≤ Q) (hh : Q^20 ≤ h)
    (hi : interpolation d ≤ Q) (hk : K ≤ Q) (ht : T ≤ K) (ht' : 2 ≤ T) :
    max 1 (interpolation d * (2*K+K*T)) < h/Q := by
  have hq' : 0 < Q := by linarith
  have h1 : 1 < Q := by linarith
  have h2 : 2*K+K*T ≤ 2*Q^2 := by
    have h := mul_le_mul hk (ht.trans hk) (by linarith) hq'.le
    nlinarith
  apply lt_of_lt_of_le _ (window_height hq hh)
  apply max_lt (one_lt_pow₀ h1 (by decide))
  apply lt_of_le_of_lt (mul_le_mul hi h2 (by nlinarith) hq'.le)
  have h3 : 2 * Q^3 < Q * Q^3 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith

def chartRadius (A : ℕ) : ℝ := 4 * ((A+3:ℕ):ℝ)

theorem chartRadius_ge (A : ℕ) : 6 ≤ chartRadius A := by
  unfold chartRadius
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) A]

omit [Fintype ι] in
theorem chart_control {x₀ : ℝ} {v₀ : ℕ → ι → ℝ} {M : ℝ}
    (hy : 0 < Y) (hx : Y ≤ x₀) (hx' : x₀ ≤ 2*Y) (hh : 0 < h)
    (hZ : 2*chartRadius A ≤ Y) (hk : K ≤ M)
    (he : ∀ t : ℝ, |t-h*x₀| ≤ chartRadius A * h → ∀ i,
      |vectorEval d v₀ t i - W i * Y * Real.log (t/(h*x₀))| ≤ K) :
    HorizontalControl W d A M h Y x₀ v₀ := by
  intro u hu i
  have hx₀ := hy.trans_le hx
  have hz : ((A+3:ℕ):ℝ) ≤ Y := by unfold chartRadius at hZ; linarith
  have he' := he _ (chartPoint_window hy hx₀ hx' hh hu hz) i
  have hlog : Real.log (chartPoint h x₀ Y u / (h*x₀)) = u/Y := by
    rw [chartPoint,mul_div_cancel_left₀ _ (by positivity),Real.log_exp]
  rw [hlog,show W i * Y * (u/Y) = u * W i by field_simp] at he'
  exact he'.trans hk

theorem Aligned.normalize (ha : Aligned E (dyadicPrimes Q) x v d b₀ Y h (chartRadius A) K)
    (hp : Positions E x (dyadicPrimes Q) Y Q) (hs : Scale Y Q (dyadicPrimes Q).card)
    (hb₀ : 0 < b₀) (ht : 2 ≤ T) (htk : T ≤ K) (hk : K ≤ Q)
    (hz : 2*chartRadius A ≤ Y) (hi : interpolation d ≤ Q)
    (hh : Q^20 ≤ h) (hr : Raw B d b₀ E x v z Q h T) :
    Normalized B d A b₀ E x v z Y Q h (K^2*T) := by
  obtain ⟨S,b,R,W,hb,hb',hd,hS,hW,hf⟩ := ha
  have hq := hp.qpos
  have hh' : 0 < h := lt_of_lt_of_le (by positivity) hh
  have ht₀ : 0 ≤ T := by linarith
  have hk₀ : 1 ≤ K := by linarith
  have hbig : K ≤ K^2*T := (le_self_pow₀ hk₀ (show 2 ≠ 0 by decide)).trans
    (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  refine ⟨S,b,R,W,hb,hb'.trans hbig,hd,hS.trans ?_,?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right hbig (by unfold countEdges; positivity)
  · intro i
    have h : K ≤ Y^3 := (hk.trans hs.upper).trans (le_self_pow₀ hp.hY (by decide))
    rw [pow_add,mul_comm]
    exact (hW i).trans (mul_le_mul_of_nonneg_right h (pow_nonneg hp.ypos.le _))
  · intro i hi
    exact chart_control hp.ypos (hp.scale i).1 (hp.scale i).2 hh' hz hbig (hf i hi)
  intro i j p q h₁ h₂ he
  obtain ⟨c,D,⟨e⟩⟩ := hr he
  have hrigid := rigid_height hs.q16 hh hi hk htk ht
  obtain ⟨C,hC⟩ := moved_constant hp he hh' (by linarith [hs.y16]) (chartRadius_ge A)
    hb₀ hd hb' e (hf i h₁) (hf j h₂) hrigid
  obtain ⟨D',⟨e'⟩⟩ := e.normalize hb₀ hb hd ht₀ (R i) (R j) C hC
  have hle := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg b) hb' 2) ht₀
  refine ⟨C,D',⟨e'.e,e'.g,e'.edeg,e'.gdeg,?_,?_,e'.horizontal,e'.central⟩⟩
  · exact fun t ht i => (e'.esmall t ht i).trans hle
  exact fun t ht => (e'.gsmall t ht).trans hle

universe u v

/-- Horizontal normalization with a uniform cost and no replacement edges.
The exponent depends only on the horizontal dimension, degree and chart radius. -/
theorem normalization (hGRH : DirichletLNonvanishingRightOfHalf) (r d A : ℕ) :
    Normalization.{u,v} r d A := by
  obtain ⟨n,a,ha,hfamily⟩ := family.{u,v} hGRH r d
  obtain ⟨j,hj⟩ := fixed_power (windowFactor d (chartRadius A) + 1)
  let m := j + (1+n*r+n)
  have hm : 0 < m := by unfold m; omega
  obtain ⟨c,hc,hpow⟩ := eventually_power hGRH m zero_lt_one
  refine ⟨m*2+1,min a c,Nat.succ_pos _,lt_min ha hc,?_⟩
  filter_upwards [hfamily,hpow,eventually_scale hGRH,eventually_ge_atTop (2*chartRadius A),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (interpolation d))]
    with Y hf hp hs hz hi
  intro Q hlo hup α ι fin inst dec ne B b₀ E x v z h T hr hpos hsym ht hT hh he hb₀ hb₀' hraw
  have hsc := hs Q hlo hup
  have hN : (1:ℝ) ≤ (dyadicPrimes Q).card := by linarith [hsc.n16]
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT₁
  have hQ := hpos.qpos
  have h₀ : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hK : T^m ≤ Q := by
    simpa only [one_mul] using hp Q hlo hup T ht (decrease_gap hN (min_le_right _ _) hT)
  have hwidth : 2 ≤ h/Q := (show (2:ℝ) ≤ Q by linarith [hsc.q16]).trans
    ((le_self_pow₀ hpos.hQ (show 4 ≠ 0 by decide)).trans (window_height hsc.q16 hh))
  have hcoord := hf Q hlo hup univ (card_univ.trans hr) hpos hsym ht
    (decrease_gap hN (min_le_left _ _) hT) hh he hb₀ hb₀'
    (hraw.compatible hQ hwidth hb₀ hb₀')
  have hcost : (windowFactor d (chartRadius A) + 1) * (T * (T^n)^(Fintype.card ι) * T^n)
      ≤ T^m := by
    rw [hr,← pow_mul]
    unfold m
    rw [pow_add T j (1+n*r+n),pow_add T (1+n*r) n,pow_add T 1 (n*r),pow_one]
    exact mul_le_mul_of_nonneg_right (hj T ht) (by positivity)
  have halign := hcoord.align hpos h₀ (by linarith [chartRadius_ge A]) hz (one_le_pow₀ hT₁)
    hb₀ hb₀' hT₁ hcost
  rw [pow_succ,pow_mul]
  exact halign.normalize hpos hsc hb₀ ht (power_lower ht hm) hK hz (hi.trans hsc.log_q)
    hh hraw

end Poly
end
end Chowla.Lift
end

-- Chowla.PrimeTwist.Palette
/-! # A common integral form after deleting exceptional vertices -/

noncomputable section
open Finset Chowla.Lift
namespace Chowla.PrimeTwist.Spectrum

variable {α ι : Type*} [Fintype ι] {E : Edges α} {P : Finset ℕ} {S : Finset α}
  {Y T : ℝ}

private theorem palette_bound (ι : Type*) [Fintype ι] (k : ℕ) (ht : 2 ≤ T) :
    ((CentralLift.box (T^k) (0 : ι → ℝ)).card:ℝ) ≤ T^((k+3) * Fintype.card ι) := by
  rw [CentralLift.box_card,CentralLift.paletteSize,Nat.cast_pow,pow_mul]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
  have ht₁ : 1 ≤ T := by linarith
  have hk : 1 ≤ T^k := one_le_pow₀ ht₁
  have hh : (CentralLift.digits (T^k):ℝ) < T^k+1+1 :=
    Nat.ceil_lt_add_one (by linarith)
  have h₃ : (8:ℝ) ≤ T^3 := by
    exact (show (8:ℝ) = 2^3 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) ht 3)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,pow_add]
  linarith only [hh,hk,mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hk)]

/-- Extract a single nonzero bounded form whose property holds simultaneously
on many vertices. Both the vertex fraction and the coefficient bound are
explicit powers of the same parameter. -/
theorem common_of_supported (hl : Labelling E P) (hb : Balanced E)
    (ht : 2 ≤ T) (hm : Y * (P.card:ℝ)^2 ≤ T * countEdges E S S)
    (k : ℕ) (H : α → (ι → ℤ) → Prop)
    (hs : ∀ U ⊆ S, Y * (P.card:ℝ)^2 ≤ T^2 * countEdges E U U →
      ∃ i ∈ U, ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ T^k) ∧ H i m) :
    ∃ (U : Finset α) (m : ι → ℤ), U ⊆ S ∧
      Y ≤ T^(3 + (k+3) * Fintype.card ι) * U.card ∧
      m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ T^k) ∧ ∀ i ∈ U, H i m := by
  classical
  let f := fun i => ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ T^k) ∧ H i m
  obtain ⟨V,hV,hsize,hf⟩ := many_of_supported hl hb ht hm f hs
  have hY : 0 < Y := by
    have hpos : 0 < Y * (P.card:ℝ)^2 := by
      by_contra! h
      obtain ⟨i,hi,_⟩ := hs ∅ (empty_subset _) (by simpa [countEdges] using h)
      exact notMem_empty _ hi
    exact pos_of_mul_pos_left hpos (sq_nonneg _)
  have ht₀ : 0 < T := by linarith
  have hV' : 0 < (V.card:ℝ) := pos_of_mul_pos_right (hY.trans_le hsize) (by positivity)
  unfold f at hf
  choose! m hm₀ hmt hmH using hf
  let A := CentralLift.box (T^k) (0 : ι → ℝ)
  have ha : ∀ i ∈ V, m i ∈ A := by
    intro i hi
    exact CentralLift.mem_box (fun t => by simpa using hmt i hi t)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hV')
  have hc : A.card • (Y / T^(3 + (k+3) * Fintype.card ι)) ≤ (V.card:ℝ) := by
    rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity),pow_add]
    calc
      _ ≤ T^((k+3) * Fintype.card ι) * (T^3 * (V.card:ℝ)) :=
        mul_le_mul (palette_bound ι k ht) hsize hY.le (by positivity)
      _ = _ := by ring
  obtain ⟨w,_,hw⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to ha ⟨_,ha i hi⟩ hc
  let U := V.filter fun i => m i = w
  have hu : Y ≤ T^(3 + (k+3) * Fintype.card ι) * U.card := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hw
  have hu' : 0 < (U.card:ℝ) := pos_of_mul_pos_right (hY.trans_le hu) (by positivity)
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.cast_pos.mp hu')
  obtain ⟨hj',hw'⟩ := mem_filter.mp hj
  refine ⟨U,w,(filter_subset _ _).trans hV,hu,hw' ▸ hm₀ j hj',hw' ▸ hmt j hj',?_⟩
  intro l h
  obtain ⟨hl',he⟩ := mem_filter.mp h
  exact he ▸ hmH l hl'

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.Sample.Selection
/-! # Choosing the seed and the terminal error budgets -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
open Chowla.Prefix.Scheduled (Ready ready_eventually cutoff cutoff_lower)
open scoped Topology

private theorem inverse_peak {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ Q : ℕ in atTop, 1/(cutoff Q:ℝ) ≤ ξ := by
  filter_upwards [large,(tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_le_const hξ]
    with Q a he
  have hp := zero_lt_one.trans a.q1
  apply le_trans _ he
  apply one_div_le_one_div_of_le hp
  exact_mod_cast (show Q ≤ Q^2 by rw [sq]; exact Nat.le_mul_self Q).trans (cutoff_lower a.ranges)

private theorem inverse_log {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ Q : ℕ in atTop, 1/u Q ≤ ξ^2 := by
  have hl : Tendsto (fun Q => 1/u Q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop u_atTop
  exact hl.eventually_le_const (pow_pos hξ 2)

theorem select (cut : Law.Cut) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : ℕ) (ξ δ τ : ℝ),
      Ready N Q ε ∧ 0 < ξ ∧ ξ ≤ 1 ∧ 1 / (cutoff Q:ℝ) ≤ ξ ∧ 1 / u Q ≤ ξ^2 ∧
      480 * rho Q (h Q) * radius Q ≤ ξ^3 ∧ 0 < δ ∧ δ ≤ ε ∧ Seed cut 128 δ Q ∧
      0 < τ ∧ 250000*(128*(4*((e Q δ (h Q))^2+τ)+12*ξ)+
        128*((e Q δ (m Q))^2+τ)+ξ) ≤ ε^2/8192 := by
  obtain ⟨δ,hδp,hδ,hs⟩ := seeds cut 128
  let ξ := min 1 (ε^2 / 10000000000000000)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hp : ∀ᶠ Q in atTop, (e Q (δ Q) (h Q))^2 ≤ ξ := by
    apply ((e_prefix hδ).pow 2).eventually_le_const
    simpa using hξ
  have hm : ∀ᶠ Q in atTop, (e Q (δ Q) (m Q))^2 ≤ ξ := by
    apply ((e_end hδ).pow 2).eventually_le_const
    simpa using hξ
  have hgood : ∀ᶠ Q in atTop,
      Ready N Q ε ∧ 1 / (cutoff Q:ℝ) ≤ ξ ∧ 1 / u Q ≤ ξ^2 ∧
      480 * rho Q (h Q) * radius Q ≤ ξ^3 ∧ δ Q ≤ ε ∧ Seed cut 128 (δ Q) Q ∧
      (e Q (δ Q) (h Q))^2 ≤ ξ ∧ (e Q (δ Q) (m Q))^2 ≤ ξ :=
    (ready_eventually N hε).and ((inverse_peak hξ).and ((inverse_log hξ).and
      ((prefix_eventually hξ).and ((hδ.eventually_le_const hε).and (hs.and (hp.and hm))))))
  obtain ⟨Q,hr,hK,hu,hρ,hd,hseed,hp',hm'⟩ := hgood.exists
  refine ⟨Q,ξ,δ Q,ξ,hr,hξ,min_le_left _ _,hK,hu,hρ,hδp _,hd,hseed,hξ,?_⟩
  have h₁ : ξ ≤ ε^2 / 10000000000000000 := min_le_right _ _
  linarith only [h₁,hξ,hp',hm']

end Chowla.Sample.Schedule
end
end
