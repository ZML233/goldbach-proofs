import Conjectures.Erdos.Oai14OrderTriple.Dilation

/-
SPDX-License-Identifier: Apache-2.0
Disjoint sums of Hermite nodes for independent families of columns.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
abbrev Block (D : J → Type) := ∀ j, Matrix (D j) (D j) ℂ
def matrix (D : J → Type) [∀ j, Fintype (D j)] :
    Block D →+* Matrix (Σ j, D j) (Σ j, D j) ℂ :=
  blockDiagonal'RingHom D ℂ

@[simp] lemma matrix_eq (M : Block D) (j) (a b : D j) :
    matrix D M ⟨j,a⟩ ⟨j,b⟩ = M j a b :=
  blockDiagonal'_apply_eq M j a b
lemma matrix_ne (M : Block D) {j k} (a : D j) (b : D k) (h : j ≠ k) :
    matrix D M ⟨j,a⟩ ⟨k,b⟩ = 0 := blockDiagonal'_apply_ne M _ _ h

lemma real_matrix (M : Block D) (h : ∀ j, RealEntries (M j)) : RealEntries (matrix D M) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases he : i = j
  · subst j; simpa only [matrix_eq] using h i x y
  simp [matrix_ne _ _ _ he]

lemma transpose (M : Block D) : (matrix D M)ᵀ = matrix D (fun j => (M j)ᵀ) :=
  blockDiagonal'_transpose M

def node (X : ∀ j, Node (D j)) : Node (Σ j, D j) where
  C := matrix D (fun j => (X j).C)
  T := matrix D (fun j => (X j).T)
  D := matrix D (fun j => (X j).D)
  rc := real_matrix _ fun j => (X j).rc
  rt := real_matrix _ fun j => (X j).rt
  rd := real_matrix _ fun j => (X j).rd
  sc := by rw [transpose]; simp_rw [Node.sc]
  sd := by rw [transpose]; simp_rw [Node.sd]
  inv := IsUnit.map (matrix D) (Pi.isUnit_iff.mpr fun j => (X j).inv)
  iso := by
    rw [transpose,← map_mul,← map_mul,← map_add,← map_one (matrix D)]
    apply congrArg
    exact funext fun j => (X j).iso
  matchD := by
    rw [transpose,← map_mul,← map_mul]
    apply congrArg
    exact funext fun j => (X j).matchD

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
Block diagonal flows and pointwise restriction of their linear maps.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
def flow (B : ∀ j, Flow (D j) n) : Flow (Σ j, D j) n where
  node t := node (fun j => (B j).node t)
  L t := matrix D (fun j => (B j).L t)
  R t := matrix D (fun j => (B j).R t)
  U t := matrix D (fun j => (B j).U t)
  factor t := by
    simp only [node,← map_mul]
    apply congrArg
    exact funext fun j => (B j).factor t
  cancel t := by
    rw [← map_mul,← map_one (matrix D)]
    apply congrArg
    exact funext fun j => (B j).cancel t

def adjustNode {I : Type} [Fintype I] {d : DecidableEq I} (M : @Node I _ d) :
    @Node I _ (fun a b => Classical.propDecidable (a = b)) := by
  refine @Node.mk I _ (fun a b => Classical.propDecidable (a = b)) M.C M.T M.D
    M.rc M.rt M.rd M.sc M.sd ?_ ?_ M.matchD
  · have e : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    subst d
    exact M.inv
  have e : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  exact M.iso

def adjust {I : Type} [Fintype I] {d : DecidableEq I} (M : @Flow I _ d n) :
    @Flow I _ (fun a b => Classical.propDecidable (a = b)) n := by
  refine @Hermite.Flow.mk I _ (fun a b => Classical.propDecidable (a = b)) n (fun j => adjustNode (d:=d) (M.node j))
    M.L M.U M.R M.factor ?_
  have e : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  exact M.cancel

abbrev oldEq (D : J → Type) : DecidableEq (Σ j, D j) := inferInstance
local instance (priority := 2000) sigmaEq {J : Type} {D : J → Type} :
    DecidableEq (Σ j, D j) := fun _ _ => Classical.propDecidable _

def recipe (B : ∀ j, Recipe (D j) n) : Recipe (Σ j, D j) n where
  L := adjust (d:=oldEq D) (flow (fun j => (B j).L))
  μ t i := (B i.1).μ t i.2
  η i := (B i.1).η i.2
  ρ t i := (B i.1).ρ t i.2
  s i := (B i.1).s i.2

lemma tune (B : ∀ j, Recipe (D j) n) (hb : ∀ j, (B j).L.Tuned (B j).ρ (B j).s) :
    (recipe B).L.Tuned (recipe B).ρ (recipe B).s := by
  constructor
  · rintro ⟨i,j⟩
    simpa only [recipe,adjust,flow,Flow.ell,matrix_eq] using (hb i).1 j
  rintro t ⟨i,j⟩
  simpa only [recipe,adjust,flow,Flow.ell,Flow.u,matrix_eq] using (hb i).2 t j

abbrev slice {R : Type} (x : (Σ j, D j) → R) (i : J) (a : D i) := x ⟨i,a⟩

lemma split_vec (B : Block D) (x : (Σ j, D j) → ℂ) (i : J) :
    slice (matrix D B *ᵥ x) i = B i *ᵥ slice x i := by
  funext a
  rw [slice,mulVec,dotProduct,Fintype.sum_sigma,sum_eq_single_of_mem i (mem_univ _)]
  · simp [mulVec,dotProduct,slice]
  intro k _ hk
  simp [matrix_ne _ _ _ (Ne.symm hk)]

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
The zero-rotation quadratic cost decomposes pointwise over the block index.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
local instance (priority := 2000) sigmaEqFlowValue {J : Type} {D : J → Type} :
    DecidableEq (Σ j, D j) := fun _ _ => Classical.propDecidable _
def restrict (x : Stream (Σ j, D j) n) (i : J) : Stream (D i) n :=
  fun t => slice (x t) i

lemma sum_sq (x : (Σ j, D j) → ℂ) : Hermite.sq x = ∑ i, Hermite.sq (slice x i) := by
  simp only [sq_sum,Fintype.sum_sigma,slice]

lemma sum_vec (x : (Σ j, D j) → ℂ) (M : Block D) :
    (x ⬝ᵥ (matrix D M *ᵥ x)).re = ∑ i, (slice x i ⬝ᵥ M i *ᵥ slice x i).re := by
  simp only [← split_vec,dotProduct,Fintype.sum_sigma,Complex.re_sum,slice]

lemma split_total (B : ∀ j, Recipe (D j) n) (x : Stream (Σ j, D j) n) :
    ((recipe B).L.total 0 x).re = ∑ i, ((B i).L.total 0 (restrict x i)).re := by
  have hh (t : Fin n) (i : J) :
      slice ((recipe B).L.h x t) i = (B i).L.h (restrict x i) t :=
    split_vec (fun j => (B j).L.R t) _ _
  have ht (i : J) : slice ((recipe B).L.tail x) i = (B i).L.tail (restrict x i) :=
    split_vec (fun j => (B j).L.L (Fin.last n)) _ _
  have hc (t : Fin n) : ((recipe B).L.node t).C =
      matrix D (fun j => ((B j).L.node t).C) := rfl
  simp only [Hermite.Flow.total_zero,sum_add_distrib,hc,sum_vec,
    sum_sq,hh,ht,← sum_sub_distrib]
  exact congrArg (_ + ·) sum_comm

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
Assembling parallel experiments on an arbitrary common family of pages.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
local instance (priority := 2000) sigmaEqWiring {J : Type} {D : J → Type} :
    DecidableEq (Σ j, D j) := fun _ _ => Classical.propDecidable _
variable {K X S : Type} [Field K] {env : Env X}
    (Q : ∀ i, Mux K env (Fin n) (D i) n)

structure Wiring (X J S : Type) (n : ℕ) where
  off : S → ℝ
  pos : ∀ s, 0 < off s
  tap : S → TapList X
  start : J → ℝ
  gt : ∀ i, (n:ℝ) < start i
  page : J → Fin n ↪ S
  offset : ∀ i t, off (page i t) = start i - t.val

variable (W : Wiring X J S n)
def pack : Mux K env S (Σ j, D j) n where
  off := W.off
  off_pos := W.pos
  tap := W.tap
  win i := (Q i.1).win i.2
  base i := (Q i.1).base i.2
  start i := W.start i.1
  start_gt i := W.gt i.1
  page i t := W.page i.1 t
  page_off i t := W.offset i.1 t
  top i := (Q i.1).top i.2

abbrev join {R : Type} (m : ∀ i, D i → R) : (Σ j, D j) → R := fun i => m i.1 i.2

variable (m : ∀ i, D i → Bool)

omit [Fintype J] [∀ j, Fintype (D j)] in
lemma related {j : J} {a b : D j} (h : (group (Q j) (m j)).rel a b) :
    (group (pack Q W) (join m)).rel ⟨j,a⟩ ⟨j,b⟩ := ⟨h.1,h.2.1,h.2.2.1,rfl⟩

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
Order and block support for the common-page flow.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
local instance (priority := 2000) sigmaEqWireSupport {J : Type} {D : J → Type} :
    DecidableEq (Σ j, D j) := fun _ _ => Classical.propDecidable _
variable {K X S : Type} [Field K] {env : Env X}
    (Q : ∀ i, Mux K env (Fin n) (D i) n)
variable (W : Wiring X J S n) (m : ∀ i, D i → Bool) (B : ∀ i, Recipe (D i) n)

lemma retain (M : Block D) (h : ∀ j, (group (Q j) (m j)).Block (M j)) :
    (group (pack Q W) (join m)).Block (matrix D M) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ he
  by_cases e : j = k
  · subst k
    rw [matrix_eq]
    apply h
    rintro (rfl|hr)
    · exact he (Or.inl rfl)
    exact he (Or.inr (related Q W m hr))
  exact matrix_ne _ _ _ e

lemma sparse (M : Block D) (h : ∀ j, (group (Q j) (m j)).Sparse (M j)) :
    (group (pack Q W) (join m)).Sparse (matrix D M) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ he
  by_cases e : j = k
  · subst k
    rw [matrix_eq]
    exact h j _ _ fun h' => he (related Q W m h')
  exact matrix_ne _ _ _ e

lemma order (M : Block D) (t : Fin (n+1)) (f : ℝ → ℝ → Prop)
    (h : ∀ j a b, M j a b ≠ 0 → a = b ∨ f (freq (Q j) t a) (freq (Q j) t b)) :
    ∀ a b, matrix D M a b ≠ 0 → a = b ∨ f (freq (pack Q W) t a) (freq (pack Q W) t b) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ he
  by_cases e : j = k
  · subst k
    rw [matrix_eq] at he
    exact (h j a b he).imp_left (congrArg (Sigma.mk j))
  exact (he (matrix_ne _ _ _ e)).elim

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
The direct sum of ready recipes on different axes is ready.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
local instance (priority := 2000) sigmaEqWireReady {J : Type} {D : J → Type} :
    DecidableEq (Σ j, D j) := fun _ _ => Classical.propDecidable _
variable {K X S : Type} [Field K] {env : Env X}
    (Q : ∀ i, Mux K env (Fin n) (D i) n)
variable (W : Wiring X J S n) (m : ∀ i, D i → Bool) (B : ∀ i, Recipe (D i) n)

lemma suitable (h : ∀ j, Suits (Q j) (m j) (B j).L) :
    Suits (pack Q W) (join m) (recipe B).L where
  lower t := order Q W (fun i => (B i).L.L t) t (fun x y => y < x) (fun i => (h i).lower t)
  upper t := order Q W (fun i => (B i).L.U t) t.succ (· < ·) (fun i => (h i).upper t)
  sep := {
    C := fun t => sparse Q W m (fun i => ((B i).L.node t).C) (fun i => (h i).sep.C t)
    D := fun t => sparse Q W m (fun i => ((B i).L.node t).D) (fun i => (h i).sep.D t)
    T := fun t => retain Q W m (fun i => ((B i).L.node t).T) (fun i => (h i).sep.T t)
    R := fun t => retain Q W m (fun i => (B i).L.R t) (fun i => (h i).sep.R t) }
  low t := retain Q W m (fun i => (B i).L.L t) (fun i => (h i).low t)
  high t := retain Q W m (fun i => (B i).L.U t) (fun i => (h i).high t)

lemma ready (h : ∀ j, Cascade.Ready (Q j) (m j) (Q j).weight 0 (B j)) :
    Cascade.Ready (pack Q W) (join m) (pack Q W).weight 0 (recipe B) where
  matchFlow := suitable Q W m B (fun i => (h i).matchFlow)
  tune := tune B fun j => (h j).tune
  pos i := (h i.1).pos i.2
  normalize i := (h i.1).normalize i.2

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform averages restrict along injections of page or noise coordinates.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
variable {I X S : Type} [Fintype I] [Fintype S] [Fintype X] [Nonempty X]
    [DecidableEq I] [DecidableEq S]

lemma marginal (e : I ↪ S) (f : (I → X) → ℝ) :
    (𝔼 x : S → X, f (x ∘ e)) = 𝔼 y, f y := by
  let T := {j : S // j ∉ Set.range e}
  let d : I ⊕ T ≃ S := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl T)).trans
    (Equiv.sumCompl (· ∈ Set.range e))
  let w := (d.symm.arrowCongr (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow I T X)
  apply (Fintype.expect_equiv w _ (fun y => f y.1) (fun _ => rfl)).trans
  rw [BasisPair.product_avg]
  simp

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma marginal_two (e : I ↪ S) (r : A ↪ B) (f : ((I → X) × (A → Fin 4)) → ℝ) :
    (𝔼 x : (S → X) × (B → Fin 4), f (x.1 ∘ e,x.2 ∘ r)) = 𝔼 y, f y := by
  rw [BasisPair.product_avg,BasisPair.product_avg]
  refine Eq.trans ?_ (marginal e (fun x => 𝔼 z, f (x,z)))
  exact Finset.expect_congr rfl fun x _ => marginal r (fun z => f (x ∘ e,z))

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
Noise and assignments for each axis are read by coordinate restriction.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
local instance (priority := 2000) sigmaEqWireNoise {J : Type} {D : J → Type} :
    DecidableEq (Σ j, D j) := fun _ _ => Classical.propDecidable _
variable {K X S : Type} [Field K] {env : Env X}
    (Q : ∀ i, Mux K env (Fin n) (D i) n)
variable (W : Wiring X J S n) (m : ∀ i, D i → Bool) (B : ∀ i, Recipe (D i) n)

def noise (j : J) : (Q j).Noise ↪ (pack Q W).Noise where
  toFun x := ⟨⟨j,x.1⟩,x.2⟩
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have e : (⟨j,a⟩ : Σ i, D i) = ⟨j,c⟩ := congrArg Sigma.fst h
    have g := sigma_mk_injective e
    subst c
    cases h
    rfl

abbrev Outcome {S D : Type} (P : Mux K env S D n) := Noise.Data (S → X) P.Noise (Fin 4)
def datum {S D : Type} [Fintype D] (P : Mux K env S D n) (m : D → Bool)
    (B : Recipe D n) (τ : PlaceC K) (t : Outcome P) : Stream D n :=
  ref (carrier P τ) (noiseCoeff P m τ B.η) t - B.μ

lemma sub_datum (hp : ∀ j i f, (Q j).page i f = f) (τ : PlaceC K) (t : Outcome (pack Q W)) (j : J) :
    restrict (datum (pack Q W) (join m) (recipe B) τ t) j =
      datum (Q j) (m j) (B j) τ (t.1 ∘ W.page j,t.2 ∘ noise Q W j) := by
  funext f i
  simp only [restrict,slice,datum,Pi.sub_apply,ref,Noise.mix]
  rw [sum_mix _ _ _ _ (fun x => Noise.unit (t.2 x)),
    sum_mix _ _ _ _ (fun x => Noise.unit ((t.2 ∘ noise Q W j) x))]
  have hc : (pack Q W).carrier true ⟨j,i⟩ f t.1 =
      (Q j).carrier true i f (t.1 ∘ W.page j) := by
    induction f using Fin.lastCases <;> simp [Mux.carrier,pack,hp]
  unfold carrier
  rw [hc]
  rfl

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
Exact additivity of charges under block-diagonal assembly, including the random noise term.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
local instance (priority := 2000) sigmaEqWirePrice {J : Type} {D : J → Type} :
    DecidableEq (Σ j, D j) := fun _ _ => Classical.propDecidable _
variable {K X S : Type} [Field K] {env : Env X}
    (Q : ∀ i, Mux K env (Fin n) (D i) n)
variable (W : Wiring X J S n) (m : ∀ i, D i → Bool) (B : ∀ i, Recipe (D i) n)

variable [Fintype S] [Fintype X] [Nonempty X] (τ : PlaceC K)

omit [Nonempty X] in
lemma fee_mean {S D : Type} [Fintype S] [Fintype D]
    (P : Mux K env S D n) (m : D → Bool) (B : Recipe D n)
    (a : Fintype (Outcome P)) :
    fee P m τ B = (letI := a; 𝔼 t : Outcome P, (B.L.total 0 (datum P m B τ t)).re)/2 := by
  unfold fee Noise.cost Noise.avg
  rw [BasisPair.switch_avg _ a,Noise.avg_re]
  rfl

lemma split_fee (hp : ∀ j i f, (Q j).page i f = f) :
    fee (pack Q W) (join m) τ (recipe B) = ∑ j, fee (Q j) (m j) τ (B j) := by
  rw [fee_mean τ _ _ _ (inferInstance : Fintype (Outcome (pack Q W)))]
  simp only [split_total,sub_datum Q W m B hp,expect_sum_comm,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [fee_mean τ _ _ _ (inferInstance : Fintype (Outcome (Q j)))]
  exact congrArg (· / 2) (marginal_two (W.page j) (noise Q W j)
    (fun t => ((B j).L.total 0 (datum (Q j) (m j) (B j) τ t)).re))

lemma split_tab [NumberField K] (hp : ∀ j i f, (Q j).page i f = f) :
    sharpTab (pack Q W) (join m) 0 τ (recipe B) = ∑ j, sharpTab (Q j) (m j) 0 τ (B j) := by
  simp only [sharpTab,split_fee Q W m B τ hp,slopeCost,Mux.duesInf,sum_sub_distrib,
    sum_add_distrib,Fintype.sum_sigma]
  rfl

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
A separate dilation coordinate for each group of windows of equal ratio.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
open Mux
variable [DecidableEq J] {K X : Type} [Field K] {env : Env X}
    (P : Mux K env Unit (Σ j, D j) 1) (r : J → Factor) (g : Factor)

abbrev Path (J : Type) (n : ℕ) := Σ j : J, Fiber n j
def axis (s : WindowProtocol J n) : Factor :=
  ⟨∏ j, (r j).val ^ (s j).val, prod_pos fun _ _ => pow_pos (r _).property _⟩

def initial (p : Path J n) := g * axis r (line p.1 (0,p.2))

lemma next (i : J) (f : Fiber n i) (t : Fin (n+1)) :
    g * axis r (line i (t,f)) = initial r g ⟨i,f⟩ * tick (r i) t.val := by
  have hi (k : Fin (n+1)) : line i (k,f) i = k := by simp [line]
  have hj (k : Fin (n+1)) (j : {j : J // j ≠ i}) : line i (k,f) j = f j :=
    by simp [line,j.property]
  apply Subtype.ext
  simp only [initial,Positive.val_mul,axis,tick]
  conv_lhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  conv_rhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [hi,hj,Fin.val_zero,pow_zero,one_mul]
  ring

def wiring (n : ℕ) : Wiring X (Path J n) (WindowProtocol J n) (n+1) where
  off := gridOffset
  pos s := lt_trans (by positivity) (lt_gridOffset s)
  tap s := (P.stretch (g * axis r s)).tap ()
  start p := gridOffset (line p.1 (0,p.2))
  gt p := lt_gridOffset _
  page p := ⟨fun t => line p.1 (t,p.2),fun _ _ e => (Prod.mk.inj ((line p.1).injective e)).1⟩
  offset p t := gridOffset_line ..

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
Assemble the repeated experiments into one window protocol on the product grid.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
open Mux
variable [DecidableEq J] {K X : Type} [Field K] {env : Env X}
    (P : Mux K env Unit (Σ j, D j) 1) (r : J → Factor) (g : Factor)

def part (j : J) : Mux K env Unit (D j) 1 :=
  solo 0 (slice P.win j) (slice P.base j) (fun i => P.top ⟨j,i⟩ 0)

def column (p : Path J n) : Mux K env (Fin (n+1)) (D p.1) (n+1) :=
  repeatAt (part P p.1) (r p.1) (initial r g p) (n+1)

abbrev Columns (D : J → Type) (n : ℕ) := Σ p : Path J n, D p.1

def box (n : ℕ) : Mux K env (WindowProtocol J n) (Columns D n) (n+1) :=
  pack (D:=fun p : Path J n => D p.1) (column P r g) (wiring P r g n)

def source (x : Columns D n) : Σ i, D i := ⟨x.1.1,x.2⟩
def regular := ∀ j, EvenGrid (part P j) (r j)

omit [∀ j, Fintype (D j)] in
lemma base_eq (h : regular P r) (x : Columns D n) (t : Fin (n+1)) :
    (box P r g n).band x t =
      (P.stretch (g * axis r ((box P r g n).page x t))).base (source x) := by
  change (repeatAt (part P x.1.1) (r x.1.1) (initial r g x.1) (n+1)).band x.2 t =
    (P.stretch (g * axis r (line x.1.1 (t,x.1.2)))).base (source x)
  rw [EvenGrid.bands _ _ _ (h x.1.1),next]
  rfl

omit [∀ j, Fintype (D j)] in
lemma top_eq (x : Columns D n) (t : Fin (n+1)) :
    (box P r g n).top x t =
      (P.stretch (g * axis r ((box P r g n).page x t))).top (source x) 0 := by
  change _ = (P.stretch (g * axis r (line x.1.1 (t,x.1.2)))).top (source x) 0
  rw [next]
  rfl

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
On every page the resulting test is exactly the original experiment at the product dilation.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
open Mux
variable [DecidableEq J] {K X : Type} [Field K] {env : Env X}
    (P : Mux K env Unit (Σ j, D j) 1) (r : J → Factor) (g : Factor)

variable [NumberField K] [Finite X] [Nonempty X] {v : FinPlace K} {κ : ℝ}

lemma box_cost (h : regular P r) (L : ScaledModel v κ) (δ : (Σ j, D j) → ℝ) (n : ℕ) :
    (box P r g n).cost L (fun x => δ (source x)) =
      ∑ s : WindowProtocol J n, (P.stretch (g * axis r s)).cost L δ := by
  refine sum_congr rfl fun s _ => ?_
  rw [solo_cost]
  congr 2
  rw [solo_read, Mux.read]
  refine congrArg (_ ⊔ ·) (le_antisymm (Finset.sup_le fun F _ =>
    Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_))
  · split
    · next e =>
        subst s
        unfold Mux.slot
        rw [base_eq P r g h,top_eq]
        refine Finset.le_sup_of_le (mem_univ (source F)) ?_
        exact le_rfl
    · exact bot_le
  · obtain ⟨⟨j,f⟩, rfl⟩ := (line i.1).surjective s
    refine (Finset.le_sup_of_le (mem_univ ⟨⟨i.1,f⟩,i.2⟩)
      (Finset.le_sup_of_le (mem_univ j) ?_))
    rw [ite_eq_left (by rfl), Mux.slot,base_eq P r g h,top_eq]
    exact le_rfl

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
Combining the geometric stacks of independently aligned bases.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
open Mux
variable [DecidableEq J] {K X : Type} [Field K] {env : Env X}
    (P : Mux K env Unit (Σ j, D j) 1) (r : J → Factor) (g : Factor)
variable (m : (Σ j, D j) → Bool) (η : (Σ j, D j) → ℝ)
    (F : ∀ j, BasisPair (D j))

def trial (n : ℕ) (p : Path J n) :=
  (F p.1).build (part P p.1) (r p.1) (initial r g p) (slice η p.1) (n+1)
def total (n : ℕ) : Recipe (Columns D n) (n+1) :=
  recipe (D:=fun p : Path J n => D p.1) (trial P r g η F n)

lemma total_ready (h : regular P r) (ha : ∀ i, (F i).Aligned (part P i) (slice m i)) :
    Cascade.Ready (box P r g n) (fun x => m (source x)) (box P r g n).weight 0
      (total P r g η F n) := by
  apply ready (D:=fun p : Path J n => D p.1) (column P r g) (wiring P r g n)
    (fun p => slice m p.1) (trial P r g η F n)
  intro p
  exact (ha p.1).ready _ _ _ _ _ _ (h p.1) _

variable [NumberField K] [Fintype X] [Nonempty X]

lemma total_tab (h : regular P r) (τ : PlaceC K) :
    sharpTab (box P r g n) (fun x => m (source x)) 0 τ (total P r g η F n) =
      ∑ p : Path J n, (pagesMass (r p.1) (initial r g p) (n+1) *
        (F p.1).charge (part P p.1) (slice m p.1) (r p.1) (slice η p.1) τ +
        sizeAt (r p.1) (initial r g p) (n+1) *
        (F p.1).remainder (part P p.1) (slice m p.1) (slice η p.1) τ) := by
  refine (split_tab (D:=fun p : Path J n => D p.1) (column P r g) (wiring P r g n)
    (fun p => slice m p.1) (trial P r g η F n) τ (fun _ _ _ => rfl)).trans ?_
  exact sum_congr rfl fun p _ => (F p.1).tab_eq _ (slice m p.1) _ (initial r g p) (slice η p.1) (h p.1) (n+1) τ

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
Each direction of the dilation grid counts the full mass once.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
open Mux
variable [DecidableEq J] {K X : Type} [Field K] {env : Env X}
    (P : Mux K env Unit (Σ j, D j) 1) (r : J → Factor) (g : Factor)

def mass (n : ℕ) := ∑ s : WindowProtocol J n, (g * axis r s).val

lemma mass_axis (n : ℕ) (i : J) :
    mass r g n = ∑ f : Fiber n i, pagesMass (r i) (initial r g ⟨i,f⟩) (n+1) := by
  rw [mass,← (line i).sum_comp,Fintype.sum_prod_type_right]
  simp only [next,pagesMass,sizeAt]

lemma invoice_bound (a b : J → ℝ) (n : ℕ) :
    (∑ p : Path J n, (pagesMass (r p.1) (initial r g p) (n+1)*a p.1 +
      sizeAt (r p.1) (initial r g p) (n+1)*b p.1)) ≤
    mass r g n * ∑ j, (a j + (r j).val^(n+1)*|b j|) := by
  rw [Fintype.sum_sigma,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mass_axis r g n i,sum_mul]
  refine sum_le_sum fun f _ => ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  simp only [size_eq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (r i).property.le _))
    (initial r g ⟨i,f⟩).property.le).trans
    (mul_le_mul_of_nonneg_right (mass_le _ _ _) (by have := (r i).property; positivity))

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
Comparison with the warm and cold prices at every page of the product grid.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
open Mux
variable [DecidableEq J] {K X : Type} [Field K] {env : Env X}
    (P : Mux K env Unit (Σ j, D j) 1) (r : J → Factor) (g : Factor)
variable [NumberField K] [Fintype X] [Nonempty X]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    {e : K →+* A} {S : Gauss.PriceSystem e} (Z : Zoom S) (v₀ : FinPlace K)
    {κ : ℝ} {t t' : Test K env}
open Pool
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable (h : regular P r) (sheet : Z.WindowProtocol)
    (hm : P.Match t) (V : Finset (FinPlace K)) (hk : 0 < κ)

include h sheet
lemma box_cold (δ : (Σ j, D j) → ℝ) :
    (box P r g n).cost (Z.coldLab v₀) (fun i => δ (source i)) =
    ∑ j : WindowProtocol J n, (g*axis r j).val * P.cost (frozen Z v₀ (g*axis r j)) δ := by
  rw [box_cost P r g h]
  exact sum_congr rfl fun j _ => Pool.stretch _ _ _ sheet _ _

include hm
lemma box_zero (n : ℕ) :
    (box P r g n).cost (Z.coldLab v₀) 0 =
    ∑ j : WindowProtocol J n, (g*axis r j).val * (frozen Z v₀ (g*axis r j)).testPrice.cost t := by
  refine (box_cold P r g Z v₀ h sheet 0).trans ?_
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (hm.cost₀ _)

lemma box_hot (v : FinPlace K) (hk : 0 < κ) :
    Z.mean v κ (fun z => (box P r g n).cost (Z.thermalLab hk z) 0) =
    ∑ j : WindowProtocol J n, (g*axis r j).val * (thermal Z v hk (g*axis r j)).cost t := by
  have he (z : Z.Z v κ) :
      (box P r g n).cost (Z.thermalLab hk z) 0 =
        ∑ j : WindowProtocol J n, (g*axis r j).val *
          (scaledWarm Z v hk (g*axis r j) z).testPrice.cost t := by
    refine (box_cost P r g h _ 0 _).trans ?_
    refine sum_congr rfl fun j _ => ?_
    rw [Pool.stretch_v _ _ sheet,hm.cost₀]
  simp only [he,Mean.sum,Mean.mul]
  rfl

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
In the dilation mean, all terminal allowances tend to zero simultaneously.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
open Mux
variable [DecidableEq J] {K X : Type} [Field K] {env : Env X}
    (P : Mux K env Unit (Σ j, D j) 1) (r : J → Factor) (g : Factor)

open Mean
lemma box_mean {f : Factor → ℝ} {a b : J → ℝ} (hr : ∀ i, (r i).val < 1) (hf : Bdd f)
    (he : ∀ (n : ℕ) (g : Factor), ∑ s : WindowProtocol J n, (g*axis r s).val * f (g*axis r s) ≤
      ∑ p : Path J n, (pagesMass (r p.1) (initial r g p) (n+1)*a p.1 +
        sizeAt (r p.1) (initial r g p) (n+1)*b p.1)) :
    factorMean f ≤ ∑ i, a i := by
  have ht (i : J) : Tendsto (fun n : ℕ => a i + (r i).val^(n+1)*|b i|) atTop (𝓝 (a i)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r i).property.le (hr i)
    simpa using (((h.comp (tendsto_add_atTop_nat 1)).mul_const |b i|).const_add (a i))
  apply ge_of_tendsto' (tendsto_finsetSum _ (fun i _ => ht i))
  intro n
  exact factorMean_le hf (fun s : WindowProtocol J n => axis r s)
    fun g => (he n g).trans (invoice_bound r g a b n)

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
Dilation with a common price bound for the shifted readings.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
open Mux
variable [DecidableEq J] {K X : Type} [Field K] {env : Env X}
    (P : Mux K env Unit (Σ j, D j) 1) (r : J → Factor) (g : Factor)
variable [NumberField K] [Fintype X] [Nonempty X]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    {e : K →+* A} {S : Gauss.PriceSystem e} (Z : Zoom S) (v₀ : FinPlace K)
    {κ : ℝ} {t t' : Test K env}
open Pool
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable (h : regular P r) (sheet : Z.WindowProtocol)
    (hm : P.Match t) (V : Finset (FinPlace K)) (hk : 0 < κ)

include h sheet hm
lemma gap_box (δ : (Σ j,D j) → ℝ)
    (hu : ∀ g, P.cost (frozen Z v₀ g) δ ≤ (frozen Z v₀ g).testPrice.cost t') :
    ∑ j : WindowProtocol J n, (g*axis r j).val * gapAt Z v₀ V hk t t' (g*axis r j) ≤
      gap (box P r g n) Z v₀ V hk - quoted Z v₀ (box P r g n) (δ ∘ source) := by
  have hh : (box P r g n).cost (Z.coldLab v₀) (δ ∘ source) ≤
      ∑ j : WindowProtocol J n, (g*axis r j).val * (frozen Z v₀ (g*axis r j)).testPrice.cost t' := by
    refine (box_cold P r g Z v₀ h sheet δ).trans_le ?_
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu _) (g*axis r j).property.le
  unfold quoted
  refine le_trans ?_ (sub_le_sub le_rfl (sub_le_sub hh le_rfl))
  simp only [Cascade.gap,box_zero P r g Z v₀ h sheet hm,box_hot P r g Z h sheet hm]
  apply le_of_eq
  simp only [gapAt,mul_sub,mul_sum,sum_sub_distrib]
  congr 2
  all_goals rw [sum_comm]; simp only [mul_left_comm]

end OrderTriple.Bundle
end

/-
SPDX-License-Identifier: Apache-2.0
The geometric matrix rule with an independent ratio for each block.
-/
noncomputable section
namespace OrderTriple.Bundle
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Sensor
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Cascade Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix ComplexConjugate
open Finset Matrix
variable {J : Type} [Fintype J] {D : J → Type} [∀ j, Fintype (D j)] {n : ℕ}
open Mux
variable [DecidableEq J] {K X : Type} [Field K] {env : Env X}
    (P : Mux K env Unit (Σ j, D j) 1) (r : J → Factor) (g : Factor)
variable [NumberField K] [Fintype X] [Nonempty X]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    {e : K →+* A} {S : Gauss.PriceSystem e} (Z : Zoom S) (v₀ : FinPlace K)
    {κ : ℝ} {t t' : Test K env}
open Pool
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable (h : regular P r) (sheet : Z.WindowProtocol)
    (hm : P.Match t) (V : Finset (FinPlace K)) (hk : 0 < κ)
variable (m : (Σ j, D j) → Bool) (η : (Σ j, D j) → ℝ)
    (F : PlaceC K → ∀ j, BasisPair (D j))

def price (j : J) := 𝔼 τ, (F τ j).charge (part P j) (slice m j) (r j) (slice η j) τ
def escrow (j : J) := 𝔼 τ, (F τ j).remainder (part P j) (slice m j) (slice η j) τ

include h
lemma total_expect (n : ℕ) :
    κ * (𝔼 τ, sharpTab (box P r g n) (fun i => m (source i)) 0 τ (total P r g η (F τ) n)) =
    ∑ p : Path J n, (pagesMass (r p.1) (initial r g p) (n+1) * (κ*price P r m η F p.1) +
      sizeAt (r p.1) (initial r g p) (n+1) * (κ*escrow P m η F p.1)) := by
  simp only [total_tab P r g m η _ h,expect_sum_comm,expect_add_distrib,← mul_expect,mul_sum,
    price,escrow]
  exact sum_congr rfl fun _ _ => by ring

variable [IsGalois ℚ K] [Algebra.IsAlgebraic ℚ A]

include sheet hm hk
theorem multi_page (core : Core S) (hd : ∀ τ : PlaceC K, DenseRange (intEmb τ))
    (hr : ∀ i, (r i).val < 1) (hc : t.Covered V) (hw : Whole P m)
    (ha : ∀ τ i, (F τ i).Aligned (part P i) (slice m i))
    (hu : ∀ g, P.cost (frozen Z v₀ g) (change m κ η) ≤ (frozen Z v₀ g).testPrice.cost t') :
    ∑ v ∈ V, v.place.weight * ((pooled Z v₀ sheet).C.cost t - ((pooled Z v₀ sheet).W v κ).cost t) ≤
      (pooled Z v₀ sheet).C.cost t' - (pooled Z v₀ sheet).C.cost t +
        ∑ j, κ*price P r m η F j := by
  apply pool_rule Z v₀ V hk sheet
  refine box_mean r (b:=fun i => κ * escrow P m η F i) hr (diff_bdd ..) fun n g => ?_
  apply (gap_box P r g Z v₀ h sheet hm V hk _ hu).trans
  have hw' : Whole (box P r g n) (fun x => m (source x)) := fun i => hw (source i)
  have hc' : (box P r g n).Covered V := fun i => hm.win _ hc (source i)
  have hl := cascade_rule (v:=v₀) Z hw' core hd hk hc'
    (fun τ => total_ready P r g m η (F τ) h (ha τ))
  have he (τ : PlaceC K) :
      shiftedPrice (box P r g n) (m ∘ source) Z v₀ κ (total P r g η (F τ) n) =
      quoted Z v₀ (box P r g n) (change m κ η ∘ source) := rfl
  rw [← total_expect P r g h m η F]
  simp only [Function.comp_def] at he
  simp only [he,expect_add_distrib,Fintype.expect_const,← mul_expect] at hl
  exact sub_le_iff_le_add'.mpr hl

end OrderTriple.Bundle
end
