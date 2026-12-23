import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M006
import Conjectures.Erdos.MerelAllDimensions.M007
import Conjectures.Erdos.MerelAllDimensions.M033

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Foundations.RankModule.Points
section
abbrev sourceTypeUp0853.{u} {α : Sort u} (_ : α) : Sort u := α
open Matrix Filter
noncomputable section
def Filter.generic (α : Type*) [Preorder α] : Filter α where
  sets := {S | ∀ a, ∃ b ≥ a, Set.Ici b ⊆ S}
  univ_sets a := ⟨a, by simp⟩
  sets_of_superset hS le a := (hS a).imp fun _ => .imp_right (·.trans le)
  inter_sets hS hT a := by
    obtain ⟨b, _, _⟩ := hS a
    obtain ⟨c, _, _⟩ := hT b
    exact ⟨c, by grind⟩
instance {α : Type*} [Preorder α] [Nonempty α] : (generic α).NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun _ h => (h (Classical.arbitrary α)).imp fun _ h => h.2 le_rfl
namespace ValuedModule
open Premodule
variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ] {A : M.Obj ι} {B : M.Obj κ} {X : M.Obj μ} {t : Matrix κ ι R}
variable (X) in
structure Cover where
  {ν : Type}
  [fintype : Fintype ν]
  obj : M.Obj ν
  map : Matrix μ ν R
  onto : ∀ {ι} [Fintype ι] {u : Matrix ι μ R} {D}, u * map ∈ M.hom obj D ↔ u ∈ M.hom X D
instance srcUp08531 : sourceTypeUp0853 (@Cover.fintype) := @Cover.fintype
variable (X A) in
theorem exists_cover_directSum [DecidableEq ι] :
    ∃ S : Cover X, ∃ a ∈ M.hom S.obj A, ∃ j ∈ M.hom A S.obj, a * j = 1 ∧ S.map * j = 0 := by
  classical
  obtain ⟨S, hS⟩ := M.exists_pi (Equiv.sumEquivSigmaBool μ ι).symm (Bool.rec X A)
  obtain ⟨hi, hp⟩ : submatrix 1 id Sum.inl ∈ M.hom X S ∧ selectionMatrix R .inl ∈ M.hom S X :=
    hS false
  obtain ⟨hj, ha⟩ : submatrix 1 id Sum.inr ∈ M.hom A S ∧ selectionMatrix R .inr ∈ M.hom S A :=
    hS true
  refine ⟨⟨S, _, fun hu => ?_, (M.mul_mem · hp)⟩, _, ha, _, hj, ?_⟩
  · simpa [Matrix.mul_assoc, selectionMatrix_mul, submatrix_one _ Sum.inl_injective] using
      M.mul_mem hu hi
  · simp [selectionMatrix_mul, ← Matrix.ext_iff, Matrix.one_apply]
theorem exists_cover_sub_mem {s : Matrix κ μ R} (hs : s ∈ M.hom X (M.mapSup A t B)) :
    ∃ Y : Cover X, ∃ a ∈ M.hom Y.obj A, s * Y.map - t * a ∈ M.hom Y.obj B := by
  classical
  obtain ⟨⟨S, p, onto⟩, a, ha, j, hj, aj, pj⟩ := exists_cover_directSum A X
  let d := s * p - t * a
  let Y := M.infComap S d B
  obtain ⟨le, maps⟩ : 1 ∈ M.hom Y S ∧ d ∈ M.hom Y B := mem_infComap_self ..
  have image : 1 ∈ M.hom (M.mapSup S d B) (M.mapSup A t B) := by
    simpa [M.mem_mapSup, mem_mapSup_self] using
      sub_mem (onto.2 hs) (M.mul_mem (mem_mapSup_self ..).1 ha)
  have kernel : 1 ∈ M.hom (M.infComap A j Y) (M.infComap A t B) := by
    simpa [M.mem_infComap, mem_infComap_self, d, Matrix.sub_mul, Matrix.mul_assoc, aj, pj] using
      M.mul_mem maps (mem_infComap_self A j Y).2
  have all : M.mapSup A j Y = S := M.eq_of_val_le (by simp [M.mem_mapSup, hj, le]) <| by
    linarith [M.modular A j Y, M.modular S d B, M.modular A t B, M.val_mono image,
      M.val_mono kernel]
  refine ⟨⟨Y, p, ?_⟩, a, by simpa using M.mul_mem ha le, maps⟩
  intros
  rw [← onto, ← all, M.mem_mapSup, Matrix.mul_assoc, pj]
  simp
inductive ChainTo : ∀ {ν : Type} [Fintype ν], M.Obj ν → Type 1
  | nil {ν : Type} [Fintype ν] (Y : M.Obj ν) : ChainTo Y
  | cons {ν : Type} [Fintype ν] {Y : M.Obj ν} : ChainTo Y → (c : Cover Y) → ChainTo c.obj
variable (M) in
structure Chain where
  {ν : Type}
  [fintype : Fintype ν]
  {obj : M.Obj ν}
  links : ChainTo obj
instance srcUp08532 : sourceTypeUp0853 (@Chain.fintype) := @Chain.fintype
abbrev Chain.extend (σ : M.Chain) (c : Cover σ.obj) : M.Chain := ⟨σ.links.cons c⟩
instance : Preorder M.Chain where
  le := Relation.ReflTransGen fun σ τ => ∃ c, σ.extend c = τ
  le_refl _ := .refl
  le_trans _ _ _ := .trans
instance : Nonempty M.Chain := ⟨⟨.nil (M.nonempty Unit).some⟩⟩
theorem eventually_of_extend {P : M.Chain → Prop}
    (h : ∀ᶠ σ in (generic (Chain M)), (P σ → ∀ c, P (σ.extend c)) ∧ ∃ c, P (σ.extend c)) :
    ∀ᶠ σ in (generic (Chain M)), P σ := by
  show ∀ σ, ∃ τ ≥ σ, ∀ υ ≥ τ, P υ
  intro σ
  obtain ⟨τ, above, beyond⟩ := h σ
  obtain ⟨c, holds⟩ := (beyond Set.self_mem_Ici).2
  refine ⟨τ.extend c, above.tail ⟨c, rfl⟩, fun υ later => ?_⟩
  induction later with
  | refl => exact holds
  | tail earlier extend ih =>
    obtain ⟨c', rfl⟩ := extend
    exact (beyond (earlier.head ⟨c, rfl⟩)).1 ih c'
variable (M) in
def CompatibleRows : Submodule R (∀ σ : M.Chain, σ.ν → R) where
  carrier := {w | ∀ᶠ σ in (generic (Chain M)), ∀ c, w (σ.extend c) = w σ ᵥ* c.map}
  zero_mem' := (by simp); add_mem' {x y} h h' := by
    change ∀ᶠ σ in generic (Chain M), ∀ c, (x + y) (σ.extend c) = (x + y) σ ᵥ* c.map
    filter_upwards [h, h'] with σ hx hy c
    simp only [Pi.add_apply, hx, hy, add_vecMul]
  smul_mem' r x h := by
    change ∀ᶠ σ in generic (Chain M), ∀ c, (r • x) (σ.extend c) = (r • x) σ ᵥ* c.map
    filter_upwards [h] with σ hx c
    simp only [Pi.smul_apply, hx, smul_vecMul]
def Chain.eval (σ : M.Chain) : (ι → M.CompatibleRows) →ₗ[R] Matrix ι σ.ν R :=
  (ofLinearEquiv R).toLinearMap ∘ₗ (LinearMap.proj σ ∘ₗ M.CompatibleRows.subtype).compLeft ι
omit [Fintype κ] in
theorem Chain.eval_onTuples (σ : M.Chain) (t : Matrix κ ι R) (x) :
    σ.eval (t.onTuples x) = t * σ.eval x := by
  ext
  simp [eval, onTuples_apply, Matrix.mul_apply]
omit [Fintype ι] in
theorem exists_eventually_eval {Q : ∀ σ : M.Chain, Matrix ι σ.ν R → Prop}
    (h : ∀ᶠ σ in (generic (Chain M)),
      (∀ a c, Q σ a → Q (σ.extend c) (a * c.map)) ∧ ∃ c a, Q (σ.extend c) a) :
    ∃ x, ∀ᶠ σ in (generic (Chain M)), Q σ (σ.eval x) := by
  classical
  obtain ⟨a, a_extend⟩ : ∃ a : ∀ σ : M.Chain, Matrix ι σ.ν R, ∀ (σ : M.Chain) c, a (σ.extend c) =
      if Q σ (a σ) then a σ * c.map else Classical.epsilon (Q (σ.extend c)) :=
    ⟨fun σ => σ.links.rec (motive := fun {ν} _ _ _ => Matrix ι ν R) 0 fun σ c a =>
      if Q ⟨σ⟩ a then a * c.map else Classical.epsilon (Q ⟨σ.cons c⟩), fun _ _ => rfl⟩
  have solved : ∀ᶠ σ in (generic (Chain M)), Q σ (a σ) := by
    refine eventually_of_extend (h.mono fun σ ⟨persists, c, solvable⟩ => ⟨?kept, c, ?found⟩)
    case kept => simp +contextual [a_extend, persists]
    case found =>
      rw [a_extend]
      exact iteInduction (persists _ c) fun _ => Classical.epsilon_spec solvable
  have compatible (i) : (a · i) ∈ M.CompatibleRows :=
    by
      change ∀ᶠ σ in generic (Chain M), ∀ c, a (σ.extend c) i = a σ i ᵥ* c.map
      filter_upwards [solved] with σ h c
      simp [a_extend, h, mul_apply_eq_vecMul]
  exact ⟨fun i => ⟨_, compatible i⟩, solved⟩
variable (A) in
def tuplesInto : Submodule R (ι → M.CompatibleRows) where
  carrier := {x | ∀ᶠ σ in (generic (Chain M)), σ.eval x ∈ M.hom σ.obj A}
  zero_mem' := (by simp); add_mem' {x y} h h' := by
    change ∀ᶠ σ in generic (Chain M), σ.eval (x + y) ∈ M.hom σ.obj A
    filter_upwards [h, h'] with σ hx hy
    rw [map_add]; exact add_mem hx hy
  smul_mem' r x h := by
    change ∀ᶠ σ in generic (Chain M), σ.eval (r • x) ∈ M.hom σ.obj A
    filter_upwards [h] with σ hx
    rw [map_smul]; exact Submodule.smul_mem _ r hx
theorem mem_hom_iff_mapsTo : t ∈ M.hom A B ↔ ∀ x ∈ tuplesInto A, t.onTuples x ∈ tuplesInto B := by
  refine ⟨fun ht x hx => ?_, fun maps => by_contra fun fails => ?_⟩
  · change ∀ᶠ σ in generic (Chain M), σ.eval (t.onTuples x) ∈ M.hom σ.obj B
    filter_upwards [hx] with σ mem
    simpa only [Chain.eval_onTuples] using M.mul_mem ht mem
  classical
  let Witness (σ : M.Chain) (a) := a ∈ M.hom σ.obj A ∧ t * a ∉ M.hom σ.obj B
  obtain ⟨x, witness⟩ : ∃ x, ∀ᶠ σ in (generic (Chain M)), Witness σ (σ.eval x) := by
    refine exists_eventually_eval (.of_forall fun σ => ⟨?persists, ?solvable⟩)
    case persists => simp [Witness, ← Matrix.mul_assoc, Cover.onto]
    obtain ⟨S, a, ha, j, hj, aj, -⟩ := exists_cover_directSum A σ.obj
    exact ⟨S, a, ha, fun mem => fails (by simpa [Matrix.mul_assoc, aj] using M.mul_mem mem hj)⟩
  obtain ⟨σ, ⟨-, notMem⟩, mem⟩ := (witness.and (maps x (witness.mono fun _ => And.left))).exists
  exact notMem (by rwa [← σ.eval_onTuples])
variable (M) in
def Carrier := M.CompatibleRows ⧸ ⨅ U : M.Obj Unit, (tuplesInto U).comap (.pi fun _ => .id)
deriving AddCommGroup, Module R
def toCarrier : M.CompatibleRows →ₗ[R] M.Carrier := Submodule.mkQ _
omit [Fintype ι] in
theorem surjective_toCarrier :
    Function.Surjective fun x : ι → M.CompatibleRows => toCarrier ∘ x :=
  (Submodule.mkQ_surjective _).comp_left
theorem toCarrier_eq_zero_iff {w} :
    toCarrier w = 0 ↔ ∀ U : M.Obj Unit, (fun _ => w) ∈ tuplesInto U :=
  (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_iInf _)
def points (A : M.Obj ι) : Submodule R (ι → M.Carrier) :=
  (tuplesInto A).map (toCarrier.compLeft ι)
theorem comap_points : (points A).comap (toCarrier.compLeft ι) = tuplesInto A := by
  classical
  rw [points]
  refine Submodule.comap_map_eq_self fun z zero => ?_
  let e (i) := (1 : Matrix ι ι R).submatrix id fun _ : Unit => i
  let U (i) := M.infComap (M.nonempty Unit).some (e i) A
  have term (i) : (e i).onTuples (fun _ => z i) ∈ tuplesInto A :=
    mem_hom_iff_mapsTo.1 (mem_infComap_self ..).2 _
      (toCarrier_eq_zero_iff.1 (congrFun zero i) (U i))
  rw [← onTuples_one (R := R) z, onTuples_eq_sum_onTuples_submatrix (.sigmaPUnit ι)]
  exact sum_mem fun i _ => term i
variable (M) in
def Sub (ι : Type) [Fintype ι] : Type 1 := M.Obj ι
theorem points_injective : Function.Injective (α := M.Sub ι) points := fun A B eq => by
  classical
  have le {A B : M.Sub ι} (eq : points A = points B) : 1 ∈ M.hom A B :=
    mem_hom_iff_mapsTo.2 (by
      have he : tuplesInto A = tuplesInto B :=
        (comap_points (A := A)).symm.trans ((congrArg
          (fun P : Submodule R (ι → M.Carrier) => P.comap (toCarrier.compLeft ι)) eq).trans
            (comap_points (A := B)))
      intro x hx
      rw [onTuples_one, ← he]
      exact hx)
  exact M.eq_of_val_le (le eq) (M.val_mono (le eq.symm))
instance : SetLike (M.Sub ι) (ι → M.Carrier) where
  coe A := points A
  coe_injective := SetLike.coe_injective.comp points_injective
instance : AddSubgroupClass (M.Sub ι) (ι → M.Carrier) :=
  { add_mem {A} := (points A).add_mem
    zero_mem A := (points A).zero_mem
    neg_mem {A} := (points A).neg_mem
  }
namespace Sub
abbrev mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub κ := M.mapSup A t B
abbrev infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := M.infComap A t B
abbrev hom (A : M.Sub ι) (B : M.Sub κ) : Submodule R (Matrix κ ι R) := M.hom A B
variable {A : M.Sub ι} {B : M.Sub κ}
theorem toCarrier_comp_mem {x} :
    toCarrier ∘ x ∈ A ↔ ∀ᶠ σ in (generic (Chain M)), σ.eval x ∈ M.hom σ.obj A :=
  SetLike.ext_iff.1 comap_points x
theorem mem_hom : t ∈ A.hom B ↔ ∀ x ∈ A, t.onTuples x ∈ B := by
  simpa only [surjective_toCarrier.forall, onTuples_comp, toCarrier_comp_mem]
    using! mem_hom_iff_mapsTo
@[simp] theorem mem_infComap {x} : x ∈ A.infComap t B ↔ x ∈ A ∧ t.onTuples x ∈ B := by
  obtain ⟨x, rfl⟩ := surjective_toCarrier x
  simp only [onTuples_comp, toCarrier_comp_mem, Chain.eval_onTuples, ← eventually_and]
  exact Filter.eventually_congr (.of_forall fun _ => M.mem_infComap)
theorem mem_mapSup {y} : y ∈ A.mapSup t B ↔ ∃ x ∈ A, ∃ z ∈ B, t.onTuples x + z = y := by
  classical
  refine ⟨fun hy => ?_, ?sums⟩
  case sums =>
    rintro ⟨x, hx, z, hz, rfl⟩
    obtain ⟨left, right⟩ := mem_mapSup_self A t B
    exact add_mem (mem_hom.1 left x hx) (by simpa using mem_hom.1 right z hz)
  obtain ⟨y, rfl⟩ := surjective_toCarrier y
  let Splits (σ : M.Chain) (a) := a ∈ M.hom σ.obj A ∧ σ.eval y - t * a ∈ M.hom σ.obj B
  obtain ⟨x, splits⟩ : ∃ x, ∀ᶠ σ in (generic (Chain M)), Splits σ (σ.eval x) := by
    apply exists_eventually_eval
    filter_upwards [eventually_all.2 fun k => (y k).2, toCarrier_comp_mem.1 hy] with σ rows mem
    have compatible (c) : (σ.extend c).eval y = σ.eval y * c.map := funext (rows · c)
    have persists (a c) : Splits σ a → Splits (σ.extend c) (a * c.map) := by
      simp only [Splits, compatible, ← Matrix.mul_assoc, ← Matrix.sub_mul]
      exact fun h => ⟨c.onto.2 h.1, c.onto.2 h.2⟩
    have solvable : ∃ c a, Splits (σ.extend c) a := by
      simpa only [Splits, compatible] using exists_cover_sub_mem mem
    exact ⟨persists, solvable⟩
  obtain ⟨hx, hz⟩ : toCarrier ∘ x ∈ A ∧ toCarrier ∘ (y - t.onTuples x) ∈ B := by
    simpa only [toCarrier_comp_mem, map_sub, Chain.eval_onTuples, ← eventually_and] using splits
  exact ⟨_, hx, _, hz, by simp [onTuples_comp]⟩
end Sub
end ValuedModule
end
end

-- New.Foundations.RankModule.Defs
section
abbrev sourceTypeUp0845.{u} {α : Sort u} (_ : α) : Sort u := α
open Matrix
noncomputable section
section
namespace ValuedModule
end ValuedModule
open ValuedModule
variable {R : Type} [CommRing R] {M : ValuedModule R}
  {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]
instance : Nonempty (M.Sub ι) := M.nonempty ι
namespace ValuedModule.Sub
open Classical in
instance : Lattice (M.Sub ι) :=
  let _ := PartialOrder.lift _ (points_injective (M := M) (ι := ι))
  let _ : Max (M.Sub ι) := ⟨(mapSup · 1 ·)⟩
  let _ : Min (M.Sub ι) := ⟨(infComap · 1 ·)⟩
  points_injective.lattice _ .rfl .rfl
    (fun _ _ => Submodule.ext fun _ => mem_mapSup.trans (by simpa using! Submodule.mem_sup.symm))
    fun _ _ => Submodule.ext fun _ => mem_infComap.trans <| by
      rw [onTuples_one]
      rfl
variable {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι) (A : ∀ j, M.Sub (μ j))
open Classical in
def pi : M.Sub ι := (M.exists_pi e A).choose
def directSum (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  pi (Equiv.sumEquivSigmaBool ι κ).symm (Bool.rec A B)
def box (U : ι → M.Sub Unit) : M.Sub ι := pi (.sigmaPUnit ι) U
abbrev pow (U : M.Sub Unit) (ι : Type) [Fintype ι] : M.Sub ι := box fun _ => U
def toSubmodule (U : M.Sub Unit) : Submodule R M.Carrier :=
  (points U).comap (LinearMap.pi fun _ => LinearMap.id)
end ValuedModule.Sub
open Classical in
instance : MetricLattice (M.Sub ι) where
  __ := M.pseudoMetricSpace
  val := M.val
  val_sup_add_val_inf A B := M.modular A 1 B
  dist_eq A B := by linarith! [M.dist_def A B, M.modular A 1 B]
  eq_of_dist_eq_zero {A B} zero := by
    obtain ⟨le, le'⟩ := M.mem_mapSup_self A 1 B
    refine (M.eq_of_val_le le ?_).trans (M.eq_of_val_le le' ?_).symm
    all_goals linarith! [M.dist_def A B, M.val_mono le, M.val_mono le']
open MetricLattice in
theorem ValuedModule.val_mapSup_add_val_infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    val (A.mapSup t B) + val (A.infComap t B) = val A + val B := M.modular A t B
structure RankModule (R : Type) [CommRing R] extends ValuedModule R where
  [boundedOrder : ∀ ι [Fintype ι], BoundedOrder (toValuedModule.Sub ι)]
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  valuation_bot : ∀ ι [Fintype ι], MetricLattice.val (⊥ : toValuedModule.Sub ι) = 0
  val_top : ∀ ι [Fintype ι], MetricLattice.val (⊤ : toValuedModule.Sub ι) = Fintype.card ι
instance ValuedModule.srcUp08451 : sourceTypeUp0845 (@RankModule.boundedOrder) := @RankModule.boundedOrder
instance ValuedModule.srcUp08452 : sourceTypeUp0845 (@RankModule.completeSpace) := @RankModule.completeSpace
instance : CoeOut (RankModule R) (ValuedModule R) := ⟨RankModule.toValuedModule⟩
instance (M : RankModule R) : CompleteMetricLattice (M.Sub ι) where
  val_bot := M.valuation_bot ι
namespace ValuedModule.Sub
variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]
def map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := A.mapSup t ⊥
def infKer (A : M.Sub ι) (t : Matrix κ ι R) : M.Sub ι := A.infComap t ⊥
def comap (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := infComap ⊤ t B
end ValuedModule.Sub
end
end
end

-- New.Foundations.RankModule.Operations
section
section
namespace ValuedModule.Sub
end ValuedModule.Sub
open ValuedModule.Sub
open Matrix
variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]
  {A A' : M.Sub ι} {B B' : M.Sub κ} {U V : M.Sub Unit} {t : Matrix κ ι R}
section Membership
theorem ValuedModule.Sub.ext (h : ∀ x, x ∈ A ↔ x ∈ A') : A = A' := SetLike.ext h
theorem ValuedModule.Sub.ext_iff : A = A' ↔ ∀ x, x ∈ A ↔ x ∈ A' :=
  ⟨by rintro rfl x; exact Iff.rfl, fun h => ValuedModule.Sub.ext h⟩
theorem ValuedModule.Sub.le_def : A ≤ A' ↔ ∀ x ∈ A, x ∈ A' := Iff.rfl
@[simp] theorem ValuedModule.Sub.mem_inf {x} : x ∈ A ⊓ A' ↔ x ∈ A ∧ x ∈ A' := mem_infComap.trans (by simp)
theorem ValuedModule.Sub.mem_sup {x} : x ∈ A ⊔ A' ↔ ∃ y ∈ A, ∃ z ∈ A', y + z = x := mem_mapSup.trans (by simp)
@[simp] theorem ValuedModule.Sub.mem_pi {μ : J → Type} [∀ j, Fintype (μ j)] {e : (Σ j, μ j) ≃ ι}
    {A : ∀ j, M.Sub (μ j)} {x} :
    x ∈ pi e A ↔ ∀ j, x ∘ e ∘ .mk j ∈ A j := by
  classical
  have maps := (M.exists_pi e A).choose_spec
  refine ⟨fun hx j => ?_, fun hx => ?_⟩
  ·
    simpa using! mem_hom.1 (maps j).2 x hx
  ·
    rw [← onTuples_one (R := R) x, onTuples_eq_sum_onTuples_submatrix e]
    exact sum_mem fun j _ => mem_hom.1 (maps j).1 _ (hx j)
@[simp] theorem ValuedModule.Sub.mem_directSum {x} :
    x ∈ A.directSum B ↔ x ∘ Sum.inl ∈ A ∧ x ∘ Sum.inr ∈ B := mem_pi.trans Bool.forall_bool
@[simp] theorem ValuedModule.Sub.mem_toSubmodule {w} : w ∈ U.toSubmodule ↔ (fun _ => w) ∈ U := Iff.rfl
theorem ValuedModule.Sub.mem_iff_toSubmodule {x : Unit → M.Carrier} : x ∈ U ↔ x () ∈ U.toSubmodule := Iff.rfl
@[simp] theorem ValuedModule.Sub.mem_box {U : ι → M.Sub Unit} {x} : x ∈ box U ↔ ∀ i, x i ∈ (U i).toSubmodule :=
  mem_pi
theorem ValuedModule.Sub.toSubmodule_le_toSubmodule : U.toSubmodule ≤ V.toSubmodule ↔ U ≤ V :=
  ⟨fun hUV x hx => hUV (x := x ()) hx, fun hUV _ hw => hUV hw⟩
theorem ValuedModule.Sub.toSubmodule_sup (U V : M.Sub Unit) :
    (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule := by
  ext
  simp [mem_sup, Submodule.mem_sup, (Equiv.funUnique Unit M.Carrier).symm.surjective.exists,
    funext_iff]
  rfl
theorem ValuedModule.Sub.toSubmodule_inf (U V : M.Sub Unit) :
    (U ⊓ V).toSubmodule = U.toSubmodule ⊓ V.toSubmodule := Submodule.ext fun _ => mem_inf
instance [IsEmpty ι] : Subsingleton (M.Sub ι) :=
  ⟨fun _ _ => ext fun x => by simp [Subsingleton.elim x 0]⟩
end Membership
@[local simp] alias ValuedModule.Sub.auxUp08521 := mem_hom
@[local simp] alias ValuedModule.Sub.auxUp08522 := mem_mapSup
@[local simp] alias ValuedModule.Sub.auxUp08523 := mem_sup
@[local simp] alias ValuedModule.Sub.auxUp08524 := onTuples_mul
section Relative
theorem ValuedModule.Sub.one_mem_hom_iff_le [DecidableEq ι] : 1 ∈ A.hom A' ↔ A ≤ A' := by simp [le_def]
theorem ValuedModule.Sub.hom_mono (hA : A' ≤ A) (hB : B ≤ B') : A.hom B ≤ A'.hom B' :=
  fun _ ht => mem_hom.2 fun x hx => hB (mem_hom.1 ht x (hA hx))
theorem ValuedModule.Sub.mapSup_le_iff : A.mapSup t B ≤ B' ↔ t ∈ A.hom B' ∧ B ≤ B' := by
  classical
  rw [← one_mem_hom_iff_le, ← one_mem_hom_iff_le (A := B)]
  exact (M.mem_mapSup (A := A) (B := B) (Y := B') (t := t) (s := 1)).trans
    (by rw [Matrix.one_mul])
theorem ValuedModule.Sub.le_infComap_iff : A' ≤ A.infComap t B ↔ A' ≤ A ∧ t ∈ A'.hom B := by
    simp [le_def, forall_and]
theorem ValuedModule.Sub.mem_hom_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : t ∈ A.hom (A.mapSup t B) :=
  (mapSup_le_iff.1 le_rfl).1
theorem ValuedModule.Sub.right_le_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : B ≤ A.mapSup t B :=
  (mapSup_le_iff.1 le_rfl).2
theorem ValuedModule.Sub.infComap_le_left (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : A.infComap t B ≤ A :=
  (le_infComap_iff.1 le_rfl).1
theorem ValuedModule.Sub.mem_hom_infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    t ∈ (A.infComap t B).hom B :=
  (le_infComap_iff.1 le_rfl).2
theorem ValuedModule.Sub.infComap_eq_left (h : t ∈ A.hom B) : A.infComap t B = A :=
  (infComap_le_left ..).antisymm (le_infComap_iff.2 ⟨le_rfl, h⟩)
theorem ValuedModule.Sub.mapSup_eq_of_sub_mem_hom {t' : Matrix κ ι R} (h : t - t' ∈ A.hom B) :
    A.mapSup t B = A.mapSup t' B :=
  eq_of_forall_ge_iff fun C => by
    simpa only [mapSup_le_iff, sub_add_cancel] using
      and_congr_left fun le => (A.hom C).add_mem_iff_right (y := t') (hom_mono le_rfl le h)
theorem ValuedModule.Sub.mapSup_smul_of_isUnit {c : R} (hc : IsUnit c) (A : M.Sub ι)
    (t : Matrix κ ι R) (B : M.Sub κ) :
    A.mapSup (c • t) B = A.mapSup t B :=
  eq_of_forall_ge_iff fun _ => by simp only [mapSup_le_iff, Submodule.smul_mem_iff_of_isUnit _ hc]
theorem ValuedModule.Sub.infComap_smul_of_isUnit {c : R} (hc : IsUnit c) (A : M.Sub ι)
    (t : Matrix κ ι R) (B : M.Sub κ) :
    A.infComap (c • t) B = A.infComap t B :=
  eq_of_forall_le_iff fun _ => by simp only [le_infComap_iff, Submodule.smul_mem_iff_of_isUnit _ hc]
theorem ValuedModule.Sub.infComap_eq_of_sub_mem_hom {t' : Matrix κ ι R} (h : t - t' ∈ A.hom B) :
    A.infComap t B = A.infComap t' B :=
  eq_of_forall_le_iff fun C => by
    simpa only [le_infComap_iff, sub_add_cancel] using
      and_congr_right fun le => (C.hom B).add_mem_iff_right (y := t') (hom_mono le le_rfl h)
theorem ValuedModule.Sub.mapSup_mono (hA : A ≤ A') (hB : B ≤ B') : A.mapSup t B ≤ A'.mapSup t B' :=
  mapSup_le_iff.2 ⟨hom_mono hA le_rfl (mem_hom_mapSup A' t B'), hB.trans (right_le_mapSup A' t B')⟩
theorem ValuedModule.Sub.infComap_mono (hA : A ≤ A') (hB : B ≤ B') :
    A.infComap t B ≤ A'.infComap t B' :=
  le_infComap_iff.2 ⟨(infComap_le_left ..).trans hA, hom_mono le_rfl hB (mem_hom_infComap A t B)⟩
@[simp] theorem ValuedModule.Sub.mapSup_one [DecidableEq ι] (A A' : M.Sub ι) :
    A.mapSup (1 : Matrix ι ι R) A' = A ⊔ A' := by
  simp [Sub.ext_iff]
@[simp] theorem ValuedModule.Sub.infComap_one [DecidableEq ι] (A A' : M.Sub ι) :
    A.infComap (1 : Matrix ι ι R) A' = A ⊓ A' := by
  simp [Sub.ext_iff]
@[simp] theorem ValuedModule.Sub.infComap_zero (A : M.Sub ι) (B : M.Sub κ) :
    A.infComap (0 : Matrix κ ι R) B = A := infComap_eq_left (zero_mem _)
end Relative
variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]
@[simp] theorem ValuedModule.Sub.mem_bot {x} : x ∈ (⊥ : M.Sub ι) ↔ x = 0 := by
  refine ⟨fun hx => funext fun i => ?_, fun zero => by simp [zero]⟩
  obtain ⟨x, rfl⟩ := surjective_toCarrier x
  exact toCarrier_eq_zero_iff.2 fun U =>
    toCarrier_comp_mem.1 (mem_box.1 (bot_le (a := pow U ι) hx) i)
@[simp] theorem ValuedModule.Sub.mem_top (x) : x ∈ (⊤ : M.Sub ι) := by
  obtain ⟨x, rfl⟩ := surjective_toCarrier x
  exact toCarrier_comp_mem.2 (.of_forall fun σ => hom_mono le_rfl le_top (mem_hom_mapSup σ.obj _ ⊤))
theorem ValuedModule.Sub.mem_map {y} : y ∈ A.map t ↔ ∃ x ∈ A, t.onTuples x = y :=
  mem_mapSup.trans (by simp)
@[simp] theorem ValuedModule.Sub.mem_infKer {x} : x ∈ A.infKer t ↔ x ∈ A ∧ t.onTuples x = 0 :=
  mem_infComap.trans (by simp)
@[simp] theorem ValuedModule.Sub.mem_comap {x} : x ∈ B.comap t ↔ t.onTuples x ∈ B :=
  mem_infComap.trans (by simp)
theorem ValuedModule.Sub.mem_map_selectionMatrix {f : κ → ι} {y} :
    y ∈ A.map (selectionMatrix R f) ↔ ∃ x ∈ A, x ∘ f = y := by
  simp [mem_map]
theorem ValuedModule.Sub.mem_finset_inf {I : Type*} {s : Finset I} {A : I → M.Sub ι} {x} :
    x ∈ s.inf A ↔ ∀ j ∈ s, x ∈ A j := by
  induction s using Finset.cons_induction <;> simp [*]
theorem RankModule.mem_iInf {M : RankModule R} {I : Type*} [Finite I] {A : I → M.Sub ι}
    {x} : x ∈ ⨅ j, A j ↔ ∀ j, x ∈ A j := by
  have := Fintype.ofFinite I
  simpa [Finset.inf_univ_eq_iInf] using mem_finset_inf (s := .univ) (A := A) (x := x)
@[simp] theorem ValuedModule.Sub.toSubmodule_bot : (⊥ : M.Sub Unit).toSubmodule = ⊥ := by
  simp [SetLike.ext_iff, funext_iff]
@[local simp] alias ValuedModule.Sub.auxUp08525 := mem_map
section Map
theorem ValuedModule.Sub.mapSup_eq (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : A.mapSup t B = A.map t ⊔ B := by
  simp [Sub.ext_iff]
theorem ValuedModule.Sub.map_mono (t : Matrix κ ι R) (h : A ≤ A') : A.map t ≤ A'.map t :=
  mapSup_mono h le_rfl
theorem ValuedModule.Sub.map_le_iff_mem_hom : A.map t ≤ B ↔ t ∈ A.hom B := mapSup_le_iff.trans (and_iff_left bot_le)
theorem ValuedModule.Sub.map_le_iff_forall_onTuples_mem : A.map t ≤ B ↔ ∀ x ∈ A, t.onTuples x ∈ B :=
  map_le_iff_mem_hom.trans mem_hom
theorem ValuedModule.Sub.map_le_iff_le_comap : A.map t ≤ B ↔ A ≤ B.comap t := by
  simp [le_def]
theorem ValuedModule.Sub.gc_map_comap (t : Matrix κ ι R) : GaloisConnection (map (M := M) t) (comap t) :=
  fun _ _ => map_le_iff_le_comap
@[simp] theorem ValuedModule.Sub.map_bot (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (gc_map_comap t).l_bot
theorem ValuedModule.Sub.map_inf_le (t : Matrix κ ι R) (A A' : M.Sub ι) : (A ⊓ A').map t ≤ A.map t ⊓ A'.map t :=
  (gc_map_comap t).monotone_l.map_inf_le A A'
theorem ValuedModule.Sub.map_map (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).map s = A.map (s * t) := by
  simp [Sub.ext_iff]
theorem ValuedModule.Sub.infComap_map (A : M.Sub ι) (t : Matrix κ ι R) (s : Matrix μ κ R) (C : M.Sub μ) :
    (A.map t).infComap s C = (A.infComap (s * t) C).map t := by
  apply ValuedModule.Sub.ext
  intro y
  simp
  grind
@[simp] theorem ValuedModule.Sub.map_one [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  simp [Sub.ext_iff]
@[simp] theorem ValuedModule.Sub.map_zero (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ :=
  bot_unique (map_le_iff_mem_hom.2 (zero_mem _))
theorem ValuedModule.Sub.map_smul_of_isUnit {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) :
    A.map (c • t) = A.map t := mapSup_smul_of_isUnit hc ..
theorem ValuedModule.Sub.map_top_of_mul_eq_one [DecidableEq κ] {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_unique fun y _ => mem_map.2
    ⟨s.onTuples y, mem_top _, by rw [← onTuples_mul, h, onTuples_one]⟩
end Map
section Preimage
theorem ValuedModule.Sub.infKer_fromRows (A : M.Sub ι) (k : Matrix μ ι R) (p : Matrix κ ι R) :
    A.infKer (k.fromRows p) = (A.infKer k).infKer p := by
  simp [Sub.ext_iff, onTuples_fromRows, Sum.elim_eq_zero_iff, and_assoc]
theorem ValuedModule.Sub.comap_mono (t : Matrix κ ι R) (h : B ≤ B') : B.comap t ≤ B'.comap t :=
  infComap_mono le_rfl h
theorem ValuedModule.Sub.comap_inf (t : Matrix κ ι R) (B B' : M.Sub κ) :
    (B ⊓ B').comap t = B.comap t ⊓ B'.comap t := (gc_map_comap t).u_inf
@[simp] theorem ValuedModule.Sub.comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap t = ⊤ := (gc_map_comap t).u_top
@[simp] theorem ValuedModule.Sub.comap_one [DecidableEq ι] (A : M.Sub ι) : A.comap (1 : Matrix ι ι R) = A := by
  simp [Sub.ext_iff]
end Preimage
end
end

-- New.Foundations.RankModule.Products
section
namespace ValuedModule.Sub
open Matrix
variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ ν J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype J]
  {B : M.Sub κ}
@[local simp] alias auxUp08551 := mem_hom
@[local simp] alias auxUp08552 := mem_mapSup
@[local simp] alias auxUp08553 := mem_map
@[local simp] alias auxUp08554 := onTuples_fromCols
@[local simp] alias auxUp08555 := Sum.exists_fun_iff_exists_elim
section Sum
variable {M : RankModule R} (X : M.Sub μ) (p : Matrix ι μ R) (t : Matrix κ ι R) (Y : M.Sub ν)
  (q : Matrix κ ν R)
theorem map_directSum_mul_fromCols :
    (X.directSum Y).map ((t * p).fromCols q) = (X.map p).mapSup t (Y.map q) := by
  simp [Sub.ext_iff, onTuples_mul, and_assoc]
theorem map_infKer_directSum :
    ((X.directSum Y).infKer ((t * p).fromCols q)).map (p.fromCols 0) =
      (X.map p).infComap t (Y.map q) := by
  rw [← map_smul_of_isUnit isUnit_one.neg q Y]
  simp [Sub.ext_iff, onTuples_mul, add_eq_zero_iff_neg_eq']
  grind
theorem infKer_directSum_fromBlocks :
    (X.directSum Y).infKer (fromBlocks p 0 0 q) = (X.infKer p).directSum (Y.infKer q) := by
  simp [Sub.ext_iff, ← fromRows_fromCols_eq_fromBlocks, onTuples_fromRows, Sum.elim_eq_zero_iff,
    and_and_and_comm]
end Sum
section Pi
variable {τ : J → Type} [∀ j, Fintype (τ j)] {e : (Σ j, τ j) ≃ ι} {S S' : ∀ j, M.Sub (τ j)}
theorem pi_mono (h : ∀ j, S j ≤ S' j) : pi e S ≤ pi e S' := by
  simp_all [le_def]
theorem pi_inf_pi : pi e S ⊓ pi e S' = pi e fun j => S j ⊓ S' j := by
  simp [Sub.ext_iff, forall_and]
@[simp] theorem pi_bot {M : RankModule R} : pi e (fun _ => ⊥) = (⊥ : M.Sub ι) := by
  simp [Sub.ext_iff, funext_iff, e.surjective.forall, Sigma.forall]
@[simp] theorem pi_top {M : RankModule R} : pi e (fun _ => ⊤) = (⊤ : M.Sub ι) := by
  simp [Sub.ext_iff]
theorem mem_pi_hom {t : Matrix κ ι R} :
    t ∈ (pi e S).hom B ↔ ∀ j, t.submatrix id (e ∘ .mk j) ∈ (S j).hom B := by
  classical
  refine ⟨fun h j => ?_, fun h => mem_hom.2 fun x hx => ?_⟩
  ·
    let inclusion := (1 : Matrix ι ι R).submatrix id (e ∘ .mk j)
    have includes : inclusion ∈ (S j).hom (pi e S) := ((M.exists_pi e S).choose_spec j).1
    have block : t * inclusion = t.submatrix id (e ∘ .mk j) := mul_submatrix_one (.refl _) ..
    exact block ▸ M.mul_mem h includes
  · rw [onTuples_eq_sum_onTuples_submatrix e]
    exact sum_mem fun j _ => mem_hom.1 (h j) _ (mem_pi.1 hx j)
theorem eq_pi_iff [DecidableEq ι] {P : M.Sub ι} : P = pi e S ↔ ∀ j,
    (1 : Matrix ι ι R).submatrix id (e ∘ .mk j) ∈ (S j).hom P ∧
      selectionMatrix R (e ∘ .mk j) ∈ P.hom (S j) := by
  rw [forall_and, ← mem_pi_hom, one_mem_hom_iff_le, le_antisymm_iff, and_comm]
  simp [le_def, forall_comm (α := J)]
end Pi
section Box
variable {S S' : ι → M.Sub Unit}
theorem box_mono (h : ∀ i, S i ≤ S' i) : box S ≤ box S' := pi_mono h
theorem box_sum (S : ι ⊕ κ → M.Sub Unit) : box S = (box (S ∘ .inl)).directSum (box (S ∘ .inr)) := by
  simp [Sub.ext_iff]
@[simp] theorem box_unit (S : Unit → M.Sub Unit) : box S = S () :=
  ext fun _ => mem_box.trans Unique.forall_iff
theorem mem_box_hom {t : Matrix κ ι R} :
    t ∈ (box S).hom B ↔ ∀ i, replicateCol Unit (t · i) ∈ (S i).hom B := mem_pi_hom
@[simp] theorem pow_unit (U : M.Sub Unit) : U.pow Unit = U := box_unit _
theorem mem_pow_hom_pow (t : Matrix κ ι R) (U : M.Sub Unit) : t ∈ (U.pow ι).hom (U.pow κ) :=
  mem_hom.2 fun _ hx => mem_box.2 fun _ => Submodule.sum_smul_mem _ _ fun i _ => mem_box.1 hx i
variable {M : RankModule R}
@[simp] theorem bot_pow : (⊥ : M.Sub Unit).pow ι = ⊥ := pi_bot
@[simp] theorem top_pow : (⊤ : M.Sub Unit).pow ι = ⊤ := pi_top
theorem map_pow_le (t : Matrix κ ι R) (U : M.Sub Unit) : (U.pow ι).map t ≤ U.pow κ :=
  map_le_iff_mem_hom.2 (mem_pow_hom_pow t U)
end Box
end ValuedModule.Sub
end

-- New.Foundations.RankModule.Hom
section
namespace ValuedModule
variable {R : Type} [CommRing R] {M N : ValuedModule R} {ι κ J : Type}
  [Fintype ι] [Fintype κ] [Fintype J] {O S : Type} [CommRing O] [CommRing S] [Algebra O R]
section Lax
variable {N : ValuedModule S} (σ : O →+* S) (f : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι)
structure IsLax : Prop where
  mem_hom : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι O) {A : M.Sub ι} {B : M.Sub κ},
    t.mapAlgebraMap R ∈ A.hom B → t.map σ ∈ (f A).hom (f B)
variable {σ f}
theorem IsLax.of_le_infComap
    (le : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι O) B,
    f (A.infComap (t.mapAlgebraMap R) B) ≤ (f A).infComap (t.map σ) (f B)) : IsLax σ f where
  mem_hom t A B maps := by
    rw [← Sub.infComap_eq_left maps]
    exact (Sub.le_infComap_iff.1 (le A t B)).2
variable (h : IsLax σ f)
include h
open Matrix
theorem IsLax.monotone : Monotone (f (ι := ι)) := fun A B => by
  classical
  simpa [Sub.one_mem_hom_iff_le] using h.mem_hom (1 : Matrix ι ι O) (A := A) (B := B)
theorem IsLax.mapSup_le (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    (f A).mapSup (t.map σ) (f B) ≤ f (A.mapSup (t.mapAlgebraMap R) B) :=
  Sub.mapSup_le_iff.2 ⟨h.mem_hom t (Sub.mem_hom_mapSup _ _ _), h.monotone (Sub.right_le_mapSup ..)⟩
theorem IsLax.le_infComap (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    f (A.infComap (t.mapAlgebraMap R) B) ≤ (f A).infComap (t.map σ) (f B) :=
  Sub.le_infComap_iff.2 ⟨h.monotone (Sub.infComap_le_left ..),
    h.mem_hom t (Sub.mem_hom_infComap _ _ _)⟩
theorem IsLax.map_pi {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    (A : ∀ j, M.Sub (μ j)) :
    f (Sub.pi e A) = Sub.pi e fun j => f (A j) := by
  classical
  refine Sub.eq_pi_iff.2 fun j => ?_
  obtain ⟨into, onto⟩ := (Sub.eq_pi_iff (P := Sub.pi e A)).1 rfl j
  constructor
  ·
    simpa [← submatrix_map] using h.mem_hom ((1 : Matrix ι ι O).submatrix id (e ∘ .mk j))
      (by simpa [← submatrix_map] using into)
  ·
    simpa [selectionMatrix_map] using h.mem_hom (selectionMatrix O (e ∘ .mk j))
      (by simpa [selectionMatrix_map] using onto)
theorem IsLax.map_directSum (A : M.Sub ι) (B : M.Sub κ) :
    f (A.directSum B) = (f A).directSum (f B) :=
  (h.map_pi ..).trans (congrArg _ (funext (Bool.rec rfl rfl)))
theorem IsLax.map_box (U : ι → M.Sub Unit) : f (Sub.box U) = Sub.box fun i => f (U i) :=
  h.map_pi _ U
end Lax
open MetricLattice
variable (M) in
structure Reduction (σ : O →+* S) (N : ValuedModule S) where
  app : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι
  isLax : IsLax σ app
  val_sub : ∀ {ι} [Fintype ι] (A B : M.Sub ι), val (app A) - val (app B) = val A - val B
namespace Reduction
variable {σ : O →+* S} {N : ValuedModule S} (r : M.Reduction σ N)
theorem dist_app_le (A B : M.Sub ι) : dist (r.app A) (r.app B) ≤ dist A B :=
  dist_apply_le_of_val_sub_le r.isLax.monotone (r.val_sub ..).le
theorem continuous_app : Continuous (r.app (ι := ι)) :=
  (LipschitzWith.mk_one r.dist_app_le).continuous
theorem dist_app_infComap (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    dist (r.app (A.infComap (t.mapAlgebraMap R) B)) ((r.app A).infComap (t.map σ) (r.app B)) =
      dist (r.app (A.mapSup (t.mapAlgebraMap R) B)) ((r.app A).mapSup (t.map σ) (r.app B)) := by
  have before := val_mapSup_add_val_infComap A (t.mapAlgebraMap R) B
  have after := val_mapSup_add_val_infComap (r.app A) (t.map σ) (r.app B)
  rw [dist_of_le (r.isLax.le_infComap A t B), dist_comm, dist_of_le (r.isLax.mapSup_le A t B)]
  linarith [r.val_sub A (A.infComap (t.mapAlgebraMap R) B),
    r.val_sub (A.mapSup (t.mapAlgebraMap R) B) B]
theorem app_pow (U : M.Sub Unit) : r.app (U.pow ι) = (r.app U).pow ι := r.isLax.map_box _
end Reduction
variable (M N) in
structure Hom extends M.Reduction (.id R) N where
  app_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι R) B,
    app (A.infComap t B) = (app A).infComap t (app B)
  isLax := .of_le_infComap fun A t B => (app_infComap A t B).le
namespace Hom
theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] (A : M.Sub ι), φ.app A = ψ.app A) :
    φ = ψ := by
  obtain ⟨⟨⟩⟩ := φ
  obtain ⟨⟨⟩⟩ := ψ
  congr
  exact funext₃ h
instance : Monoid (M.Hom M) where
  one :=
    { app A := A
      app_infComap _ _ _ := rfl
      val_sub _ _ := rfl }
  mul φ ψ :=
    { app A := φ.app (ψ.app A)
      app_infComap A t B := by rw [ψ.app_infComap, φ.app_infComap]
      val_sub A B := by rw [φ.val_sub, ψ.val_sub] }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
@[simp] theorem one_app (A : M.Sub ι) : (1 : M.Hom M).app A = A := rfl
@[simp] theorem mul_app (φ ψ : M.Hom M) (A : M.Sub ι) : (φ * ψ).app A = φ.app (ψ.app A) := rfl
variable (φ : Hom M N)
theorem app_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B) :
    φ.app (A.mapSup t B) = (φ.app A).mapSup t (φ.app B) :=
  dist_eq_zero.1 <| (φ.dist_app_infComap A t B).symm.trans (dist_eq_zero.2 (φ.app_infComap A t B))
theorem app_inf (A B : M.Sub ι) : φ.app (A ⊓ B) = φ.app A ⊓ φ.app B := φ.app_infComap ..
theorem app_sup (A B : M.Sub ι) : φ.app (A ⊔ B) = φ.app A ⊔ φ.app B := φ.app_mapSup ..
end Hom
def Reduction.IsEquivariant {σ : O →+* S} {N : ValuedModule S} (r : M.Reduction σ N)
    (φ : M.Hom M) (ψ : N.Hom N) : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), r.app (φ.app A) = ψ.app (r.app A)
end ValuedModule
end

-- New.Foundations.RankModule.Definable
section
abbrev sourceTypeUp0844.{u} {α : Sort u} (_ : α) : Sort u := α
namespace ValuedModule
variable {R : Type} [CommRing R] {M : RankModule R} {ι κ : Type} [Fintype ι] [Fintype κ]
open Matrix in
structure PPFormula (R : Type) [CommRing R] (T : Type*) (ι : Type) where
  {Var : Type}
  {Eqn : Type}
  [fintypeVar : Fintype Var]
  [fintypeEqn : Fintype Eqn]
  label : Var → T
  eqn : Matrix Eqn Var R
  out : Matrix ι Var R
  onto : (eqn.fromRows out).mulVec.Surjective
instance srcUp08441 : sourceTypeUp0844 (@PPFormula.fintypeVar) := @PPFormula.fintypeVar
instance srcUp08442 : sourceTypeUp0844 (@PPFormula.fintypeEqn) := @PPFormula.fintypeEqn
namespace PPFormula
open Matrix
variable {T : Type*} (w : PPFormula R T ι) (t : Matrix κ ι R) (w' : PPFormula R T κ)
abbrev box [DecidableEq ι] (a : ι → T) : PPFormula R T ι where
  Eqn := Empty
  label := a
  eqn := 0
  out := 1
  onto y := ⟨y ∘ .inr, by simp [funext_iff]⟩
omit [Fintype ι] in
abbrev relabel {T'} (f : T → T') : PPFormula R T' ι := { w with label := f ∘ w.label }
abbrev rows : Matrix (w.Eqn ⊕ ι) w.Var R := w.eqn.fromRows w.out
omit [Fintype ι] in
variable {w} in
theorem surjective_eqn : w.eqn.mulVec.Surjective :=
  Sum.inl_injective.surjective_comp_right.comp w.onto
abbrev infComap : PPFormula R T ι where
  label := Sum.elim w.label w'.label
  eqn := (fromBlocks w.eqn 0 0 w'.eqn).fromRows (fromCols (t * w.out) w'.out)
  out := fromCols w.out 0
  onto := by
    simp only [Function.Surjective, Sum.forall_fun_iff_forall_elim]
    intro e e' z y
    obtain ⟨x, eq⟩ := w.onto (Sum.elim e y)
    obtain ⟨x', eq'⟩ := w'.onto (Sum.elim e' (z - (t * w.out) *ᵥ x))
    exact ⟨Sum.elim x x', by simp_all [Sum.elim_eq_iff, fromBlocks_mulVec]⟩
abbrev mapSup : PPFormula R T κ where
  label := Sum.elim w.label w'.label
  eqn := fromBlocks w.eqn 0 0 w'.eqn
  out := fromCols (t * w.out) w'.out
  onto := (w.infComap t w').surjective_eqn
variable {S : Type} [CommRing S] (σ : R →+* S) {N : RankModule S} (U : T → N.Sub Unit)
noncomputable def eval : N.Sub ι :=
  ((Sub.box fun j => U (w.label j)).infKer (w.eqn.map σ)).map (w.out.map σ)
theorem eval_box [DecidableEq ι] (a : ι → T) : (box a).eval σ U = Sub.box fun i => U (a i) := by
  simp [eval, Sub.infKer]
theorem eval_mapSup : (w.mapSup t w').eval σ U = (w.eval σ U).mapSup (t.map σ) (w'.eval σ U) := by
  unfold eval
  rw [← Sub.map_directSum_mul_fromCols, ← Sub.infKer_directSum_fromBlocks]
  simp [Sub.box_sum, Function.comp_def, fromBlocks_map, fromCols_map, Matrix.map_mul]
theorem eval_infComap :
    (w.infComap t w').eval σ U = (w.eval σ U).infComap (t.map σ) (w'.eval σ U) := by
  unfold eval
  rw [← Sub.map_infKer_directSum, ← Sub.infKer_directSum_fromBlocks, ← Sub.infKer_fromRows]
  simp [Sub.box_sum, Function.comp_def, fromRows_map, fromBlocks_map, fromCols_map, Matrix.map_mul]
end PPFormula
inductive IsDefinableFrom (𝒰 : Set (M.Sub Unit)) : ∀ {ι : Type} [Fintype ι], M.Sub ι → Prop
  | of_mem {U} : U ∈ 𝒰 → IsDefinableFrom 𝒰 U
  | bot {ι : Type} [Fintype ι] : IsDefinableFrom 𝒰 (⊥ : M.Sub ι)
  | top {ι : Type} [Fintype ι] : IsDefinableFrom 𝒰 (⊤ : M.Sub ι)
  | mapSup {ι κ : Type} [Fintype ι] [Fintype κ] {A : M.Sub ι} {B : M.Sub κ} :
    IsDefinableFrom 𝒰 A → ∀ t, IsDefinableFrom 𝒰 B → IsDefinableFrom 𝒰 (A.mapSup t B)
  | infComap {ι κ : Type} [Fintype ι] [Fintype κ] {A : M.Sub ι} {B : M.Sub κ} :
    IsDefinableFrom 𝒰 A → ∀ t, IsDefinableFrom 𝒰 B → IsDefinableFrom 𝒰 (A.infComap t B)
namespace IsDefinableFrom
variable {𝒰 : Set (M.Sub Unit)} {A B : M.Sub ι}
theorem map (hA : IsDefinableFrom 𝒰 A) (t : Matrix κ ι R) : IsDefinableFrom 𝒰 (A.map t) :=
  hA.mapSup t bot
theorem infKer (hA : IsDefinableFrom 𝒰 A) (t : Matrix κ ι R) : IsDefinableFrom 𝒰 (A.infKer t) :=
  hA.infComap t bot
theorem comap (hA : IsDefinableFrom 𝒰 A) (t : Matrix ι κ R) : IsDefinableFrom 𝒰 (A.comap t) :=
  top.infComap t hA
theorem sup (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) : IsDefinableFrom 𝒰 (A ⊔ B) :=
  hA.mapSup _ hB
theorem inf (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) : IsDefinableFrom 𝒰 (A ⊓ B) :=
  hA.infComap _ hB
theorem iInf {J : Type*} [Finite J] {A : J → M.Sub ι} (hA : ∀ j, IsDefinableFrom 𝒰 (A j)) :
    IsDefinableFrom 𝒰 (⨅ j, A j) :=
  InfClosed.iInf_mem (s := {B | IsDefinableFrom 𝒰 B}) (fun _ hB _ => inf hB) top hA
theorem pi {μ : κ → Type} [∀ j, Fintype (μ j)] {e : (Σ j, μ j) ≃ ι} {A : ∀ j, M.Sub (μ j)}
    (hA : ∀ j, IsDefinableFrom 𝒰 (A j)) : IsDefinableFrom 𝒰 (Sub.pi e A) := by
  convert iInf fun j => (hA j).comap (.selectionMatrix R (e ∘ .mk j))
  simp [Sub.ext_iff, RankModule.mem_iInf]
theorem directSum {B : M.Sub κ} (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) :
    IsDefinableFrom 𝒰 (A.directSum B) := pi (Bool.rec hA hB)
theorem box {U : ι → M.Sub Unit} (hU : ∀ i, IsDefinableFrom 𝒰 (U i)) :
    IsDefinableFrom 𝒰 (Sub.box U) := pi hU
end IsDefinableFrom
theorem PPFormula.exists_eval_eq {K : Type} {T : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {N : RankModule K} {U : T → N.Sub Unit} {𝒰}
    (among : 𝒰 ∪ {⊥, ⊤} ⊆ Set.range U) {A : N.Sub ι} (definable : IsDefinableFrom 𝒰 A) :
    ∃ w : PPFormula R T ι, w.eval (algebraMap R K) U = A := by
  classical
  have pow {ι : Type} [Fintype ι] {V} (mem : V ∈ 𝒰 ∪ {⊥, ⊤}) :
      ∃ w : PPFormula R T ι, w.eval (algebraMap R K) U = V.pow ι := by
    obtain ⟨a, rfl⟩ := among mem
    exact ⟨box fun _ => a, eval_box ..⟩
  induction definable with
  | of_mem mem => simpa using pow (ι := Unit) (.inl mem)
  | bot => simpa using pow (V := ⊥) (by simp)
  | top => simpa using pow (V := ⊤) (by simp)
  | mapSup _ t _ hA hB =>
    obtain ⟨⟨w, rfl⟩, w', rfl⟩ := And.intro hA hB
    obtain ⟨c, t', unit, eq : t'.map _ = c • t⟩ := t.exists_mapAlgebraMap_eq_smul (O := R)
    exact ⟨w.mapSup t' w', by rw [eval_mapSup, eq, Sub.mapSup_smul_of_isUnit unit]⟩
  | infComap _ t _ hA hB =>
    obtain ⟨⟨w, rfl⟩, w', rfl⟩ := And.intro hA hB
    obtain ⟨c, t', unit, eq : t'.map _ = c • t⟩ := t.exists_mapAlgebraMap_eq_smul (O := R)
    exact ⟨w.infComap t' w', by rw [eval_infComap, eq, Sub.infComap_smul_of_isUnit unit]⟩
end ValuedModule
end

-- New.Foundations.RankModule.Continuity
section
namespace ValuedModule
open MetricLattice
variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ J : Type}
  [Fintype ι] [Fintype κ] [Fintype J]
theorem relVal_infComap_le {X : M.Sub ι} {t : Matrix κ ι R} {B C : M.Sub κ} (maps : t ∈ X.hom C) :
    relVal X (X.infComap t B) ≤ relVal C B := by
  have image : X.mapSup t B ≤ C ⊔ B :=
    Sub.mapSup_le_iff.2 ⟨Sub.hom_mono le_rfl le_sup_left maps, le_sup_right⟩
  rw [relVal_of_ge (Sub.infComap_le_left ..), relVal_eq_val_sup_sub]
  linarith [val_mono image, val_mapSup_add_val_infComap X t B]
theorem relVal_le_sum {J α : Type} [LinearOrder α] {μ : J → Type} [∀ j, Fintype (μ j)]
    (s : Finset J) (g : J → α) (t : ∀ j, Matrix (μ j) ι R) {B C : ∀ j, M.Sub (μ j)} {X Y : M.Sub ι}
    (bound : ∀ x ∈ X, ∀ j ∈ s, (∀ k ∈ s, g k < g j → (t k).onTuples x ∈ B k) →
      (t j).onTuples x ∈ C j)
    (solutions : ∀ x ∈ X, (∀ j ∈ s, (t j).onTuples x ∈ B j) → x ∈ Y) :
    relVal X Y ≤ ∑ j ∈ s, relVal (C j) (B j) := by
  classical
  induction s using Finset.induction_on_min_value g generalizing X with
  | empty => exact relVal_nonpos_iff.2 (by simpa using! solutions)
  | insert j s notMem first ih =>
    let X' := X.infComap (t j) (B j)
    have cut : relVal X X' ≤ relVal (C j) (B j) :=
      relVal_infComap_le (Sub.mem_hom.2 fun x hx => bound x hx j (by simp) (by grind))
    have rest : relVal X' Y ≤ ∑ k ∈ s, relVal (C k) (B k) := by
      simp only [Finset.forall_mem_insert] at bound solutions
      exact ih (by grind [Sub.mem_infComap]) (by grind [Sub.mem_infComap])
    grw [relVal_triangle X X', cut, rest, Finset.sum_insert notMem]
theorem relVal_pi_le {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ κ)
    (A B : ∀ j, M.Sub (μ j)) :
    relVal (Sub.pi e A) (Sub.pi e B) ≤ ∑ j, relVal (A j) (B j) :=
  relVal_le_sum _ (fun _ => 0) (fun j => .selectionMatrix R (e ∘ .mk j)) (by simp) (by simp)
theorem continuous_mapSup (t : Matrix κ ι R) :
    Continuous fun p : M.Sub ι × M.Sub κ => p.1.mapSup t p.2 :=
  UniformContinuous.continuous (α := M.Sub ι × M.Sub κ) M.uniformContinuous_mapSup
theorem continuous_infComap (t : Matrix κ ι R) :
    Continuous fun p : M.Sub ι × M.Sub κ => p.1.infComap t p.2 :=
  UniformContinuous.continuous (α := M.Sub ι × M.Sub κ) M.uniformContinuous_infComap
theorem continuous_pi {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ κ) :
    Continuous (Sub.pi (M := M) e) := by
  refine (LipschitzWith.of_dist_le' (K := Fintype.card J) fun A B => ?_).continuous
  have le : dist (Sub.pi e A) (Sub.pi e B) ≤ ∑ j, dist (A j) (B j) := by
    simpa only [dist_eq_relVal_add_relVal, Finset.sum_add_distrib] using add_le_add (relVal_pi_le e A B) (relVal_pi_le e B A)
  grw [le, dist_le_pi_dist A B]
  simp
theorem continuous_box : Continuous (Sub.box : (ι → M.Sub Unit) → M.Sub ι) := continuous_pi _
end ValuedModule
end

-- New.Foundations.RankModule.Dimension
section
open ValuedModule MetricLattice
variable {R : Type} [CommRing R] {M N : RankModule R} {ι κ μ J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]
namespace RankModule
variable {A B : M.Sub ι}
noncomputable abbrev dim (A : M.Sub ι) : ℝ := val A
theorem dim_bot : dim (⊥ : M.Sub ι) = 0 := M.valuation_bot ι
theorem dim_mono (h : A ≤ B) : dim A ≤ dim B := val_mono h
@[simp] theorem dim_top : dim (⊤ : M.Sub ι) = Fintype.card ι := M.val_top ι
variable (M) in
theorem val_top_unit : val (⊤ : M.Sub Unit) = 1 := dim_top.trans (by simp)
theorem dim_pi {τ : J → Type} [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι) (A : ∀ j, M.Sub (τ j)) :
    dim (Sub.pi e A) = ∑ j, dim (A j) := by
  apply le_antisymm
  · simpa [relVal, dim_bot] using relVal_pi_le e A fun _ => ⊥
  · simpa [relVal, dim_top, ← Fintype.card_congr e, sub_add] using
      relVal_pi_le e (fun _ => ⊤) A
theorem dim_box (U : ι → M.Sub Unit) : dim (Sub.box U) = ∑ i, dim (U i) := dim_pi _ U
theorem dim_pow (U : M.Sub Unit) : dim (U.pow ι) = Fintype.card ι * dim U := by
  simp [dim_box]
theorem dim_of_isEmpty [IsEmpty ι] (A : M.Sub ι) : dim A = 0 := by
  rw [Subsingleton.elim A ⊥, dim_bot]
theorem dim_map_add_dim_infKer (t : Matrix κ ι R) (A : M.Sub ι) :
    dim (A.map t) + dim (A.infKer t) = dim A := by
  simpa [dim_bot] using! val_mapSup_add_val_infComap A t ⊥
theorem dist_map_le (t : Matrix κ ι R) (A B : M.Sub ι) : dist (A.map t) (B.map t) ≤ dist A B := by
  have contracts : dist (A.map t) (B.map t) + dist (A.infKer t) (B.infKer t) ≤
      dist A B + dist (⊥ : M.Sub κ) ⊥ := Premodule.dist_mapSup_add_dist_infComap_le
  simpa using le_of_add_le_of_nonneg_left contracts dist_nonneg
theorem dim_map_infKer (A : M.Sub ι) (k : Matrix μ ι R) (p : Matrix κ ι R) :
    dim ((A.infKer k).map p) = dim (A.map (k.fromRows p)) - dim (A.map k) := by
  linarith [A.infKer_fromRows k p ▸ dim_map_add_dim_infKer (k.fromRows p) A,
    dim_map_add_dim_infKer k A, dim_map_add_dim_infKer p (A.infKer k)]
theorem dim_comap_of_right_inverse [DecidableEq κ] {t : Matrix κ ι R}
    (onto : ∃ s : Matrix ι κ R, t * s = 1) (B : M.Sub κ) :
    dim (B.comap t) = Fintype.card ι - Fintype.card κ + dim B := by
  have modular : Fintype.card κ + dim (B.comap t) = Fintype.card ι + dim B := by
    simpa [Sub.mapSup_eq, Sub.map_top_of_mul_eq_one onto.choose_spec] using!
      val_mapSup_add_val_infComap ⊤ t B
  linarith
theorem dim_inf_add_dim_inf_le {S U : M.Sub ι} {t : Matrix κ ι R} {V : M.Sub κ}
    (maps : t ∈ (S ⊓ U).hom V) (T : M.Sub κ) :
    dim (S ⊓ U) + dim (T ⊓ V) ≤ dim (S.infComap t T ⊓ U) + dim (S.mapSup t T ⊓ V) := by
  have kernel_le : (S ⊓ U).infComap t (T ⊓ V) ≤ S.infComap t T ⊓ U :=
    le_inf (Sub.infComap_mono inf_le_left inf_le_left)
      ((Sub.infComap_le_left ..).trans inf_le_right)
  have image_le : (S ⊓ U).mapSup t (T ⊓ V) ≤ S.mapSup t T ⊓ V :=
    le_inf (Sub.mapSup_mono inf_le_left inf_le_left) (Sub.mapSup_le_iff.2 ⟨maps, inf_le_right⟩)
  linarith [dim_mono kernel_le, dim_mono image_le, val_mapSup_add_val_infComap (S ⊓ U) t (T ⊓ V)]
theorem toSubmodule_iSup {I : Type*} [Finite I] (A : I → M.Sub Unit) :
    (⨆ i, A i).toSubmodule = ⨆ i, (A i).toSubmodule := by
  have := Fintype.ofFinite I
  simpa [Finset.sup_univ_eq_iSup] using!
    Finset.apply_sup_eq_sup_comp (s := .univ) (f := A) _ Sub.toSubmodule_sup Sub.toSubmodule_bot
theorem relVal_iInf_comap_le {τ : J → Type} [∀ j, Fintype (τ j)] {t : ∀ j, Matrix (τ j) ι R}
    {B C : ∀ j, M.Sub (τ j)} (maps : ∀ j, A.map (t j) ≤ C j) :
    relVal A (⨅ j, (B j).comap (t j)) ≤ ∑ j, relVal (C j) (B j) :=
  relVal_le_sum _ (fun _ => 0) t (fun x hx j _ _ => maps j (Sub.mem_map.2 ⟨x, hx, rfl⟩))
    (by simp [mem_iInf])
end RankModule
open RankModule CompleteMetricLattice
namespace ValuedModule.Reduction
variable {O k : Type} [CommRing O] [CommRing k] [Algebra O R] {σ : O →+* k} {N : RankModule k}
  (r : M.Reduction σ N)
theorem dim_app (A : M.Sub ι) : dim (r.app A) = dim A := by
  apply le_antisymm
  · linarith [r.val_sub A ⊤, val_le_val_top (r.app (⊤ : M.Sub ι)), M.val_top ι, N.val_top ι]
  · linarith [r.val_sub A ⊥, val_nonneg (r.app (⊥ : M.Sub ι)), M.valuation_bot ι]
@[simp] theorem app_bot : r.app (⊥ : M.Sub ι) = ⊥ :=
  eq_bot_of_val_nonpos ((r.dim_app ⊥).trans dim_bot).le
@[simp] theorem app_top : r.app (⊤ : M.Sub ι) = ⊤ :=
  eq_of_le_of_val_le le_top (by simp [dim_app])
theorem app_comap_le (t : Matrix κ ι O) (B : M.Sub κ) :
    r.app (B.comap (t.mapAlgebraMap R)) ≤ (r.app B).comap (t.map σ) :=
  (r.isLax.le_infComap ⊤ t B).trans (Sub.infComap_mono le_top le_rfl)
theorem map_app_le (t : Matrix κ ι O) (A : M.Sub ι) :
    (r.app A).map (t.map σ) ≤ r.app (A.map (t.mapAlgebraMap R)) :=
  (Sub.mapSup_mono le_rfl bot_le).trans (r.isLax.mapSup_le A t ⊥)
theorem app_infKer_le (t : Matrix κ ι O) (A : M.Sub ι) :
    r.app (A.infKer (t.mapAlgebraMap R)) ≤ (r.app A).infKer (t.map σ) := by
  simpa only [app_bot] using! r.isLax.le_infComap A t ⊥
end ValuedModule.Reduction
namespace ValuedModule.Hom
variable (φ : M.Hom N)
theorem app_map (t : Matrix κ ι R) (A : M.Sub ι) : φ.app (A.map t) = (φ.app A).map t := by
  rw [Sub.map, φ.app_mapSup, φ.app_bot, Sub.map]
theorem app_infKer (A : M.Sub ι) (t : Matrix κ ι R) : φ.app (A.infKer t) = (φ.app A).infKer t := by
  rw [Sub.infKer, φ.app_infComap, φ.app_bot, Sub.infKer]
theorem app_eval {O : Type} {T : Type*} [CommRing O] (σ : O →+* R) (w : PPFormula O T ι)
    (U : T → M.Sub Unit) : φ.app (w.eval σ U) = w.eval σ fun a => φ.app (U a) := by
  simp only [PPFormula.eval, app_map, app_infKer, φ.isLax.map_box]
end ValuedModule.Hom
namespace ValuedModule.IsDefinableFrom
variable {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}
theorem app {A : M.Sub ι} (hA : IsDefinableFrom 𝒰 A) (φ : M.Hom N) (maps : Set.MapsTo φ.app 𝒰 𝒱) :
    IsDefinableFrom 𝒱 (φ.app A) := by
  induction hA with
  | of_mem mem => exact of_mem (maps mem)
  | bot => simpa using bot
  | top => simpa using top
  | mapSup _ t _ hA hB => simpa only [φ.app_mapSup] using hA.mapSup t hB
  | infComap _ t _ hA hB => simpa only [φ.app_infComap] using hA.infComap t hB
theorem exists_app_eq {B : N.Sub ι} (hB : IsDefinableFrom 𝒱 B) (φ : M.Hom N)
    (onto : Set.SurjOn φ.app 𝒰 𝒱) : ∃ A, IsDefinableFrom 𝒰 A ∧ φ.app A = B := by
  induction hB with
  | of_mem mem => exact (onto mem).imp fun _ => .imp_left of_mem
  | bot => exact ⟨⊥, bot, φ.app_bot⟩
  | top => exact ⟨⊤, top, φ.app_top⟩
  | mapSup _ t _ ih ih' =>
    obtain ⟨⟨A, hA, rfl⟩, B, hB, rfl⟩ := And.intro ih ih'
    exact ⟨_, hA.mapSup t hB, φ.app_mapSup ..⟩
  | infComap _ t _ ih ih' =>
    obtain ⟨⟨A, hA, rfl⟩, B, hB, rfl⟩ := And.intro ih ih'
    exact ⟨_, hA.infComap t hB, φ.app_infComap ..⟩
end ValuedModule.IsDefinableFrom
end

-- New.Foundations.RankModule.Completion
section
abbrev sourceTypeUp0842.{u} {α : Sort u} (_ : α) : Sort u := α
open ValuedModule MetricLattice UniformSpace
variable {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
namespace Premodule
variable {C : Premodule R} {A : C.Obj ι} {B : C.Obj κ} {t : Matrix κ ι R}
open Classical
local instance srcUp08421 : sourceTypeUp0842 (@preorder) := @preorder
noncomputable local instance srcUp08422 : sourceTypeUp0842 (@pseudoMetricSpace) := @pseudoMetricSpace
open Completion
variable {X X' : Completion (C.Obj ι)} {Y : Completion (C.Obj κ)} {Z : Completion (C.Obj μ)}
@[local simp] alias auxUp08423 := map₂_coe_coe
@[local simp] alias auxUp08424 := extension_coe
@[local simp] alias auxUp08425 := uniformContinuous_mapSup
@[local simp] alias auxUp08426 := uniformContinuous_infComap
@[local simp] alias auxUp08427 := uniformContinuous_val
theorem coe_eq_of_forall_ge_iff {A' : C.Obj ι}
    (h : ∀ D : C.Obj ι, 1 ∈ C.hom A D ↔ 1 ∈ C.hom A' D) : (A : Completion (C.Obj ι)) = A' := by
  rw [← dist_le_zero, Completion.dist_eq, dist_def]
  linarith [val_mapSup_le ((h A').2 (le_refl A')) le_rfl,
    val_mapSup_le le_rfl ((h A).1 (le_refl A))]
@[local simp] theorem coe_mapSup (ht : t ∈ C.hom A B) :
    (C.mapSup A t B : Completion (C.Obj κ)) = B :=
  coe_eq_of_forall_ge_iff fun _ => C.mem_mapSup.trans (and_iff_right_of_imp (C.mul_mem · ht))
theorem completion_dist : dist X X' = 2 * (Completion.extension (val C)) ((Completion.map₂ (mapSup C · 1 ·) X X')) - (Completion.extension (val C)) X - (Completion.extension (val C)) X' :=
  induction_on₂ X X' (isClosed_eq (continuous_fst.dist continuous_snd) (by exact ((continuous_const.mul ((Completion.continuous_extension (f := @Premodule.val _ _ C ι _)).comp ((Completion.continuous_map₂ (continuous_fst) (continuous_snd))))).sub ((Completion.continuous_extension (f := @Premodule.val _ _ C ι _)).comp (continuous_fst))).sub ((Completion.continuous_extension (f := @Premodule.val _ _ C ι _)).comp (continuous_snd)))) (by simp [dist_def])
theorem mapSup_assoc (s : Matrix μ κ R) : (Completion.map₂ (mapSup C · s ·) ((Completion.map₂ (mapSup C · t ·) X Y)) Z) = (Completion.map₂ (mapSup C · (s * t) ·) X ((Completion.map₂ (mapSup C · s ·) Y Z))) := by
  refine induction_on₃ X Y Z (isClosed_eq ((Completion.continuous_map₂ ((Completion.continuous_map₂ (continuous_fst) (continuous_snd.fst))) (continuous_snd.snd))) ((Completion.continuous_map₂ (continuous_fst) ((Completion.continuous_map₂ (continuous_snd.fst) (continuous_snd.snd)))))) fun A B D => ?_
  simp only [map₂_coe_coe, uniformContinuous_mapSup]
  exact coe_eq_of_forall_ge_iff (by simp [C.mem_mapSup, and_assoc])
variable (X Y) in
def completionHom : Submodule R (Matrix κ ι R) := by
  refine .ofLinearComb {t | (Completion.map₂ (mapSup C · t ·) X Y) = Y} ⟨0, induction_on₂ X Y (isClosed_eq ((Completion.continuous_map₂ (continuous_fst) (continuous_snd))) (continuous_snd)) (by simp)⟩
    fun s hs t ht a b => ?_
  have absorbs : (Completion.map₂ (mapSup C · (a • s + b • t) ·) X ((Completion.map₂ (mapSup C · s ·) X ((Completion.map₂ (mapSup C · t ·) X Y))))) = (Completion.map₂ (mapSup C · s ·) X ((Completion.map₂ (mapSup C · t ·) X Y))) := by
    refine induction_on₂ X Y (isClosed_eq ((Completion.continuous_map₂ (continuous_fst) ((Completion.continuous_map₂ (continuous_fst) ((Completion.continuous_map₂ (continuous_fst) (continuous_snd))))))) ((Completion.continuous_map₂ (continuous_fst) ((Completion.continuous_map₂ (continuous_fst) (continuous_snd)))))) fun A B => ?_
    simp only [map₂_coe_coe, uniformContinuous_mapSup]
    exact coe_eq_of_forall_ge_iff (by simp +contextual [C.mem_mapSup, add_mem, Submodule.smul_mem])
  rwa [ht.out, hs.out] at absorbs
@[local simp] theorem mem_completionHom : t ∈ completionHom X Y ↔ (Completion.map₂ (mapSup C · t ·) X Y) = Y := .rfl
theorem mul_mem_completionHom {s : Matrix μ κ R} (hs : s ∈ completionHom Y Z)
    (ht : t ∈ completionHom X Y) : s * t ∈ completionHom X Z :=
  calc (Completion.map₂ (mapSup C · (s * t) ·) X Z) = (Completion.map₂ (mapSup C · s ·) ((Completion.map₂ (mapSup C · t ·) X Y)) Z) := by rw [mapSup_assoc, hs.out]
    _ = Z := by rw [ht.out, hs.out]
theorem mem_completionHom_mapSup {s : Matrix μ κ R} :
    s ∈ completionHom ((Completion.map₂ (mapSup C · t ·) X Y)) Z ↔ s * t ∈ completionHom X Z ∧ s ∈ completionHom Y Z := by
  refine ⟨fun hs => ?_, fun ⟨from_X, from_Y⟩ => ?_⟩
  ·
    have into : (Completion.map₂ (mapSup C · t ·) X ((Completion.map₂ (mapSup C · t ·) X Y))) = (Completion.map₂ (mapSup C · t ·) X Y) ∧ (Completion.map₂ (mapSup C · 1 ·) Y ((Completion.map₂ (mapSup C · t ·) X Y))) = (Completion.map₂ (mapSup C · t ·) X Y) :=
      induction_on₂ X Y (.inter (isClosed_eq ((Completion.continuous_map₂ (continuous_fst) ((Completion.continuous_map₂ (continuous_fst) (continuous_snd))))) ((Completion.continuous_map₂ (continuous_fst) (continuous_snd)))) (isClosed_eq ((Completion.continuous_map₂ (continuous_snd) ((Completion.continuous_map₂ (continuous_fst) (continuous_snd))))) ((Completion.continuous_map₂ (continuous_fst) (continuous_snd))))) (by simp [mem_mapSup_self])
    simpa using into.imp (mul_mem_completionHom hs) (mul_mem_completionHom hs)
  ·
    rw [mem_completionHom, mapSup_assoc, from_Y.out, from_X.out]
theorem mem_completionHom_infComap {s : Matrix ι μ R} :
    s ∈ completionHom Z ((Completion.map₂ (infComap C · t ·) X Y)) ↔ s ∈ completionHom Z X ∧ t * s ∈ completionHom Z Y := by
  refine ⟨fun hs => ?_, fun ⟨to_X, to_Y⟩ => ?_⟩
  ·
    have out : (Completion.map₂ (mapSup C · 1 ·) ((Completion.map₂ (infComap C · t ·) X Y)) X) = X ∧ (Completion.map₂ (mapSup C · t ·) ((Completion.map₂ (infComap C · t ·) X Y)) Y) = Y :=
      induction_on₂ X Y (.inter (isClosed_eq ((Completion.continuous_map₂ ((Completion.continuous_map₂ (continuous_fst) (continuous_snd))) (continuous_fst))) (continuous_fst)) (isClosed_eq ((Completion.continuous_map₂ ((Completion.continuous_map₂ (continuous_fst) (continuous_snd))) (continuous_snd))) (continuous_snd))) (by simp [mem_infComap_self])
    simpa using out.imp (mul_mem_completionHom · hs) (mul_mem_completionHom · hs)
  ·
    have maps : s ∈ completionHom Z ((Completion.map₂ (infComap C · t ·) ((Completion.map₂ (mapSup C · s ·) Z X)) ((Completion.map₂ (mapSup C · (t * s) ·) Z Y)))) :=
      induction_on₃ X Y Z (isClosed_eq ((Completion.continuous_map₂ (continuous_snd.snd) ((Completion.continuous_map₂ ((Completion.continuous_map₂ (continuous_snd.snd) (continuous_fst))) ((Completion.continuous_map₂ (continuous_snd.snd) (continuous_snd.fst))))))) ((Completion.continuous_map₂ ((Completion.continuous_map₂ (continuous_snd.snd) (continuous_fst))) ((Completion.continuous_map₂ (continuous_snd.snd) (continuous_snd.fst)))))) (by simp [C.mem_infComap, mem_mapSup_self])
    rwa [to_X.out, to_Y.out] at maps
variable (C) in
noncomputable def completion : ValuedModule R where
  Obj ι _ := Completion (C.Obj ι)
  hom := completionHom
  mapSup X t Y := (Completion.map₂ (mapSup C · t ·) X Y)
  infComap X t Y := (Completion.map₂ (infComap C · t ·) X Y)
  val := (Completion.extension (val C))
  nonempty ι _ := (C.nonempty ι).map (↑)
  one_mem X := induction_on X (isClosed_eq ((Completion.continuous_map₂ (continuous_id) (continuous_id))) (continuous_id)) (by simp [C.one_mem])
  mul_mem := mul_mem_completionHom
  mem_mapSup := mem_completionHom_mapSup
  mem_infComap := mem_completionHom_infComap
  modular {ι κ _ _} X t Y := induction_on₂ X Y (isClosed_eq (((Completion.continuous_extension (f := @Premodule.val _ _ C κ _)).comp ((Completion.continuous_map₂ (f := fun x y => C.mapSup x t y) continuous_fst continuous_snd))).add ((Completion.continuous_extension (f := @Premodule.val _ _ C ι _)).comp ((Completion.continuous_map₂ (f := fun x y => C.infComap x t y) continuous_fst continuous_snd)))) (((Completion.continuous_extension (f := @Premodule.val _ _ C ι _)).comp (continuous_fst)).add ((Completion.continuous_extension (f := @Premodule.val _ _ C κ _)).comp (continuous_snd)))) (by simp [C.modular])
  eq_of_val_le {_ _ _ X X'} le ge := dist_le_zero.1 <| by
    rw [completion_dist, show (Completion.map₂ (mapSup C · _ ·) X X') = X' by convert le.out]
    linarith
variable (ι) in
noncomputable def completionEquiv : Completion (C.Obj ι) ≃ᵢ C.completion.Sub ι :=
  ⟨.refl _, .of_dist_eq fun _ _ => completion_dist.symm⟩
instance : CompleteSpace (C.completion.Sub ι) := (completionEquiv ι).symm.completeSpace
variable (C) in
noncomputable def toSub (A : C.Obj ι) : C.completion.Sub ι := completionEquiv ι A
variable (C ι) in
theorem denseRange_toSub : DenseRange (C.toSub (ι := ι)) :=
  (completionEquiv ι).surjective.denseRange.comp denseRange_coe (completionEquiv ι).continuous
theorem mem_toSub_hom (ht : t ∈ C.hom A B) : t ∈ (C.toSub A).hom (C.toSub B) :=
  show (Completion.map₂ (mapSup C · t ·) (↑A) (↑B)) = B by simp [ht]
variable (A t B)
theorem toSub_mapSup : C.toSub (C.mapSup A t B) = (C.toSub A).mapSup t (C.toSub B) :=
  (map₂_coe_coe _ _ _ uniformContinuous_mapSup).symm
theorem toSub_infComap : C.toSub (C.infComap A t B) = (C.toSub A).infComap t (C.toSub B) :=
  (map₂_coe_coe _ _ _ uniformContinuous_infComap).symm
theorem val_toSub : MetricLattice.val (C.toSub A) = C.val A := extension_coe uniformContinuous_val A
end Premodule
theorem ValuedModule.exists_extension_of_denseRange {O K T : Type} [CommRing O] [CommRing K]
    [Algebra O K] (σ : O →+* R) {M : ValuedModule K} {N : ValuedModule R}
    [∀ ι [Fintype ι], CompleteSpace (N.Sub ι)]
    {φ : ∀ {ι} [Fintype ι], PPFormula O T ι → M.Sub ι}
    {ψ : ∀ {ι} [Fintype ι], PPFormula O T ι → N.Sub ι}
    (dense : ∀ ι [Fintype ι], DenseRange (φ (ι := ι)))
    (φ_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] w (t : Matrix κ ι O) w',
      φ (w.infComap t w') = (φ w).infComap (t.mapAlgebraMap K) (φ w'))
    (ψ_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] w (t : Matrix κ ι O) w',
      ψ (w.infComap t w') = (ψ w).infComap (t.map σ) (ψ w'))
    (val_sub : ∀ {ι} [Fintype ι] (w w' : PPFormula O T ι),
      val (ψ w) - val (ψ w') = val (φ w) - val (φ w')) :
    ∃ r : M.Reduction σ N, (∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι O) B,
      r.app (A.infComap (t.mapAlgebraMap K) B) = (r.app A).infComap (t.map σ) (r.app B)) ∧
      ∀ {ι} [Fintype ι] (w : PPFormula O T ι), r.app (φ w) = ψ w := by
  classical
  have dist_le (ι : Type) [Fintype ι] (w w' : PPFormula O T ι) :
      dist (ψ w) (ψ w') ≤ dist (φ w) (φ w') := by
    let meet := w.infComap 1 w'
    obtain ⟨hφ, hψ⟩ : φ meet = φ w ⊓ φ w' ∧ ψ meet = ψ w ⊓ ψ w' := by
      simp [meet, φ_infComap, ψ_infComap]
    simp only [dist_eq_val_add_sub, ← hφ, ← hψ]
    linarith [val_sub w meet, val_sub w' meet]
  choose f continuous agree using fun ι [Fintype ι] =>
    (dense ι).exists_continuous_extension (dist_le ι)
  have val_f {ι : Type} [Fintype ι] (X Y) : val (f ι X) - val (f ι Y) = val X - val Y :=
    (dense ι).induction_on₂ (isClosed_eq ((continuous_val.comp ((continuous ι).comp continuous_fst)).sub (continuous_val.comp ((continuous ι).comp continuous_snd))) ((continuous_val.comp continuous_fst).sub (continuous_val.comp continuous_snd))) (by simp [agree, val_sub]) X Y
  have exact {ι κ : Type} [Fintype ι] [Fintype κ] (X) (t : Matrix κ ι O) (Y) :
      f ι (X.infComap (t.mapAlgebraMap K) Y) = (f ι X).infComap (t.map σ) (f κ Y) := by
    refine (dense ι).induction_on X (isClosed_eq ((continuous ι).comp ((continuous_infComap (M := M) (t.mapAlgebraMap K)).comp₂ continuous_id continuous_const)) ((continuous_infComap (M := N) (t.map σ)).comp₂ (continuous ι) continuous_const)) fun w => ?_
    refine (dense κ).induction_on Y (isClosed_eq ((continuous ι).comp ((continuous_infComap (M := M) (t.mapAlgebraMap K)).comp₂ continuous_const continuous_id)) ((continuous_infComap (M := N) (t.map σ)).comp₂ continuous_const (continuous κ))) fun w' => ?_
    simp only [← φ_infComap, ← ψ_infComap, agree]
  exact ⟨⟨f _, .of_le_infComap fun X t Y => (exact X t Y).le, val_f⟩, exact, agree _⟩
end

-- New.Foundations.Place.Basic
section
abbrev sourceTypeUp0836.{u} {α : Sort u} (_ : α) : Sort u := α
open Filter Topology Set ValuedModule MetricLattice
namespace ValuedModule.Sub
variable {R ι κ ρ : Type} [CommRing R] [Fintype ι] [Fintype κ] [Fintype ρ] {M : ValuedModule R}
  (X : M.Sub κ) (u : Matrix ρ κ R) (D : M.Sub ρ)
noncomputable def conditions : ℝ := val (X.mapSup u D) - val D
theorem conditions_eq : X.conditions u D = val X - val (X.infComap u D) := by
  rw [conditions, sub_eq_sub_iff_add_eq_add, val_mapSup_add_val_infComap]
theorem infComap_fromRows (p : Matrix ι κ R) (E : M.Sub ι) :
    X.infComap (p.fromRows u) (E.directSum D) = (X.infComap p E).infComap u D := by
  simp [Sub.ext_iff, Matrix.onTuples_fromRows, and_assoc]
theorem conditions_fromRows (p : Matrix ι κ R) (E : M.Sub ι) :
    X.conditions (p.fromRows u) (E.directSum D) =
      X.conditions p E + (X.infComap p E).conditions u D := by
  simp only [conditions_eq, infComap_fromRows, sub_add_sub_cancel]
variable {X u D}
theorem mapSup_mapSup {B} (maps : u ∈ B.hom D) (Y : M.Sub ι) (t) :
    (Y.mapSup t B).mapSup u D = Y.mapSup (u * t) D := by
  refine eq_of_forall_ge_iff fun _ => ?_
  simp only [mapSup_le_iff]
  exact and_congr_left fun le => M.mem_mapSup.trans (and_iff_left (hom_mono le_rfl le maps))
theorem conditions_sub_mem_Icc {X'} (le : X ≤ X') :
    X'.conditions u D - X.conditions u D ∈ Icc 0 (val X' - val X) := by
  have images : val (X.mapSup u D) ≤ val (X'.mapSup u D) := val_mono (mapSup_mono le le_rfl)
  have solutions : val (X.infComap u D) ≤ val (X'.infComap u D) :=
    val_mono (infComap_mono le le_rfl)
  exact ⟨by simpa [conditions], by linarith [X.conditions_eq u D, X'.conditions_eq u D]⟩
end ValuedModule.Sub
structure PlaceModule (O : Type) [CommRing O] extends ValuedModule O where
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  base : toValuedModule.Sub Unit
  twist : AddChar ℤ (toValuedModule.Hom toValuedModule)
  twist_base_le : (twist 1).app base ≤ base
  val_base_pow : ∀ (s : ℤ) ι [Fintype ι],
    val (((twist s).app base).pow ι) = -(s * Fintype.card ι)
instance srcUp08361 : sourceTypeUp0836 (@PlaceModule.completeSpace) := @PlaceModule.completeSpace
namespace PlaceModule
variable {O : Type} [CommRing O] (P : PlaceModule O) {ι κ : Type} [Fintype ι] [Fintype κ]
noncomputable def ball (φ : ℤ) (ι : Type) [Fintype ι] : P.Sub ι := ((P.twist φ).app P.base).pow ι
variable {P} {φ : ℤ}
theorem twist_add (s t : ℤ) (S : P.Sub ι) :
    (P.twist (s + t)).app S = (P.twist s).app ((P.twist t).app S) := by
  rw [AddChar.map_add_eq_mul, Hom.mul_app]
theorem val_ball (φ : ℤ) : val (P.ball φ ι) = -(φ * Fintype.card ι) := P.val_base_pow φ ι
theorem twist_ball (s φ : ℤ) : (P.twist s).app (P.ball φ ι) = P.ball (s + φ) ι := by
  rw [ball, Reduction.app_pow, ← twist_add, ball]
theorem val_twist (s : ℤ) (S : P.Sub ι) : val ((P.twist s).app S) = val S - s * Fintype.card ι := by
  have shift : val ((P.twist s).app S) - val (P.ball s ι) = val S - val (P.ball 0 ι) := by
    simpa [twist_ball] using (P.twist s).val_sub S (P.ball 0 ι)
  simpa [val_ball, eq_sub_iff_add_eq] using shift
theorem ball_antitone : Antitone fun φ => P.ball φ ι := antitone_int_of_succ_le fun φ => by
  rw [ball, twist_add]
  exact Sub.box_mono fun _ => (P.twist φ).isLax.monotone P.twist_base_le
theorem ball_eq_box (φ : ℤ) : P.ball φ ι = Sub.box fun _ => P.ball φ Unit := by
  rw [ball, ball, Sub.pow_unit]
theorem ball_le_box {n : ℕ} {d : ι → ℕ} (le : ∀ i, d i ≤ n) :
    P.ball n ι ≤ .box fun i => P.ball (d i) Unit :=
  (ball_eq_box _).trans_le (Sub.box_mono fun i => ball_antitone (Nat.cast_le.2 (le i)))
theorem mem_hom_of_le_ball {X Y} (hX : X ≤ P.ball φ ι) (hY : P.ball φ κ ≤ Y) (g : Matrix κ ι O) :
    g ∈ X.hom Y :=
  Sub.hom_mono hX hY (Sub.mem_pow_hom_pow g _)
theorem sup_ball_mapSup (S : P.Sub ι) (g : Matrix κ ι O) {T : P.Sub κ} (le : P.ball φ κ ≤ T) :
    (S ⊔ P.ball φ ι).mapSup g T = S.mapSup g T := by
  classical simpa using Sub.mapSup_mapSup (mem_hom_of_le_ball le_rfl le g) S 1
theorem ball_inf_infComap (X : P.Sub ι) (g : Matrix κ ι O) (Y : P.Sub κ) (φ : ℤ) :
    (P.ball φ ι ⊓ X).infComap g (P.ball φ κ ⊓ Y) = P.ball φ ι ⊓ X.infComap g Y := by
  simp +contextual [Sub.ext_iff, iff_def, Sub.mem_hom.1 (mem_hom_of_le_ball le_rfl le_rfl g)]
theorem ball_le_infComap (t : Matrix κ ι O) {X Y} (hX : P.ball φ ι ≤ X) (hY : P.ball φ κ ≤ Y) :
    P.ball φ ι ≤ X.infComap t Y :=
  Sub.le_infComap_iff.2 ⟨hX, mem_hom_of_le_ball le_rfl hY t⟩
theorem val_ball_inf_twist (X : P.Sub ι) (s : ℤ) :
    val (P.ball 0 ι ⊓ (P.twist (-s)).app X) = val X - val (X ⊔ P.ball s ι) := by
  have meet : P.ball 0 ι ⊓ (P.twist (-s)).app X = (P.twist (-s)).app (X ⊓ P.ball s ι) := by
    rw [Hom.app_inf, twist_ball, neg_add_cancel, inf_comm]
  have modular := val_sup_add_val_inf X (P.ball s ι)
  rw [val_ball] at modular
  rw [meet, val_twist, Int.cast_neg]
  linarith
section Layer
variable (s n : ℕ) (X : P.Sub ι)
noncomputable def layer : P.Sub ι := P.ball 0 ι ⊓ (P.twist (-s)).app X ⊔ P.ball n ι
theorem layer_eq : layer s n X = P.ball 0 ι ⊓ (P.twist (-s)).app (X ⊔ P.ball (s + n : ℕ) ι) := by
  simp [layer, Hom.app_sup, twist_ball, inf_sup_assoc_of_le _ (ball_antitone n.cast_nonneg)]
theorem layer_ball (φ : ℤ) : layer s n (P.ball φ ι) = P.ball (min (max 0 (-s + φ)) n) ι := by
  simp [layer, twist_ball, ← ball_antitone.map_inf, ← ball_antitone.map_sup]
theorem layer_mem_Icc : layer s n X ∈ Icc (P.ball n ι) (P.ball 0 ι) :=
  ⟨le_sup_right, (layer_eq ..).trans_le inf_le_left⟩
theorem isLax_layer : IsLax (.id O) (layer (P := P) s n) := .of_le_infComap fun X t Y => by
  rw [layer, Hom.app_infComap, ← ball_inf_infComap]
  exact sup_le (Sub.infComap_mono le_sup_left le_sup_left)
    (ball_le_infComap _ le_sup_right le_sup_right)
theorem continuous_layer : Continuous (layer s n : P.Sub ι → _) :=
  (continuous_const.inf (P.twist _).continuous_app).sup continuous_const
theorem val_layer : val (layer s n X) = val (X ⊔ P.ball (s + n : ℕ) ι) - val (X ⊔ P.ball s ι) := by
  rw [layer_eq, val_ball_inf_twist, sup_assoc, sup_of_le_right (ball_antitone (by simp))]
variable {X} in
theorem sum_val_layer (mem : X ∈ Icc (P.ball n ι) (P.ball 0 ι)) :
    ∑ j ∈ .range n, val (layer j 1 X) = val X := by
  simp only [val_layer, Finset.sum_range_sub fun j : ℕ => val (X ⊔ P.ball j ι)]
  simp [sup_of_le_left mem.1, sup_of_le_right mem.2, val_ball]
variable {s n} in
theorem layer_layer {m} (le : s + n ≤ m) (k : ℕ) : layer s n (layer k m X) = layer (k + s) n X :=
  calc _ = P.ball 0 ι ⊓ (P.twist (-s)).app (layer k (s + n) X) := by
        rw [layer_eq, layer, sup_assoc, sup_of_le_right (ball_antitone (by omega)), layer]
    _ = P.ball 0 ι ⊓ P.ball (-s) ι ⊓
          (P.twist (-(k + s : ℕ))).app (X ⊔ P.ball (k + s + n : ℕ) ι) := by
        simp [layer_eq, Hom.app_inf, twist_ball, ← twist_add, inf_assoc, add_assoc]
    _ = _ := by rw [inf_of_le_left (ball_antitone (by simp)), layer_eq]
end Layer
variable (P) in
def symmetries : Submonoid (P.toValuedModule.Hom P.toValuedModule) where
  carrier := {g | g.app P.base = P.base ∧ ∀ s, Commute g (P.twist s)}
  one_mem' := ⟨rfl, fun _ => .one_left _⟩
  mul_mem' hg hg' := ⟨by rw [Hom.mul_app, hg'.1, hg.1], fun s => (hg.2 s).mul_left (hg'.2 s)⟩
variable (g : P.symmetries)
theorem app_twist (s : ℤ) (S : P.Sub ι) :
    g.1.app ((P.twist s).app S) = (P.twist s).app (g.1.app S) :=
  have ⟨_, commutes⟩ := g.2
  (have eqStep1 := commutes s; congr(($eqStep1).app S))
theorem app_ball (φ : ℤ) : g.1.app (P.ball φ ι) = P.ball φ ι := by
  have ⟨fixes, _⟩ := g.2
  rw [ball, Reduction.app_pow, app_twist, fixes]
theorem app_layer (s n : ℕ) (S : P.Sub ι) : g.1.app (layer s n S) = layer s n (g.1.app S) := by
  simp only [layer, Hom.app_sup, Hom.app_inf, app_ball, app_twist]
theorem val_app (S : P.Sub ι) : val (g.1.app S) = val S := by
  simpa [app_ball] using g.1.val_sub S (P.ball 0 ι)
end PlaceModule
end

-- New.Foundations.Place.Ray
section
open Filter Topology Set ValuedModule MetricLattice
variable {O : Type} [CommRing O] {ι κ : Type} [Fintype ι] [Fintype κ]
namespace PlaceModule
variable {P : PlaceModule O} {A X : ℕ → P.Sub ι} {B X' : ℕ → P.Sub κ} {t : Matrix κ ι O}
  {s m n : ℕ}
noncomputable def depthShift (q : ℕ × ℕ) (X : ℕ → P.Sub ι) (n : ℕ) : P.Sub ι :=
  layer q.1 n (X (q.1 + n + q.2))
theorem depthShift_depthShift (q q') :
    depthShift q (depthShift q' X) = depthShift (q' + q) X := funext fun n => by
  simp only [depthShift, layer_layer _ le_self_add, Prod.fst_add, Prod.snd_add]
  ring_nf
theorem depthShift_mono (q) : Monotone (depthShift (P := P) (ι := ι) q) :=
  fun _ _ le _ => (isLax_layer ..).monotone (le _)
theorem continuous_depthShift (q) : Continuous (depthShift (P := P) (ι := ι) q) := by
  unfold depthShift
  exact continuous_pi fun n => (continuous_layer q.1 n).comp (continuous_apply _)
def IsRay (A : ℕ → P.Sub ι) : Prop := ∀ q, depthShift q A = A
theorem isRay_of_tendsto {α} {l : Filter α} [l.NeBot] {u : α → ℕ → P.Sub ι}
    (limit : Tendsto u l (𝓝 X)) (shifted : ∀ q, Tendsto (depthShift q <| u ·) l (𝓝 X)) : IsRay X :=
  fun q => tendsto_nhds_unique (((continuous_depthShift q).tendsto X).comp limit) (shifted q)
theorem isRay_ball : IsRay (P.ball · ι) := fun q => funext fun n =>
  (layer_ball ..).trans (congrArg (P.ball · ι) (by omega))
theorem isRay_const : IsRay fun _ => P.ball 0 ι := fun q => funext fun n =>
  (layer_ball ..).trans (congrArg (P.ball · ι) (by omega))
theorem exists_tendsto_of_mem_Icc {α : Type} [SemilatticeSup α] [Nonempty α] {u : α → ℕ → P.Sub ι}
    (mono : Monotone u ∨ Antitone u) (mem : ∀ i (n : ℕ), u i n ∈ Icc (P.ball n ι) (P.ball 0 ι)) :
    ∃ Y, Tendsto u atTop (𝓝 Y) := by
  suffices ∀ n, ∃ Y, Tendsto (u · n) atTop (𝓝 Y) by simpa [tendsto_pi_nhds, Classical.skolem]
  obtain mono | anti := mono
  · exact fun n => exists_tendsto_of_monotone (mono.apply₂ n) fun i => val_mono (mem i n).2
  · exact fun n => exists_tendsto_of_antitone (anti.apply₂ n) fun i => val_mono (mem i n).1
variable (X) in
noncomputable def limitRay : ℕ → P.Sub ι := limUnder atTop (depthShift · X)
section Limit
variable (h : (∀ q, X ≤ depthShift q X) ∨ ∀ q, depthShift q X ≤ X)
include h
theorem tendsto_limitRay : Tendsto (depthShift · X) atTop (𝓝 (limitRay X)) := by
  have later {q q'} (le : q ≤ q') : depthShift q' X = depthShift q (depthShift (q' - q) X) := by
    rw [depthShift_depthShift, tsub_add_cancel_of_le le]
  refine tendsto_nhds_limUnder (exists_tendsto_of_mem_Icc ?_ fun _ _ => layer_mem_Icc ..)
  obtain rises | falls := h
  · exact .inl fun q _ le => (depthShift_mono q (rises _)).trans_eq (later le).symm
  · exact .inr fun q _ le => (later le).trans_le (depthShift_mono q (falls _))
theorem isRay_limitRay : IsRay (limitRay X) :=
  isRay_of_tendsto (tendsto_limitRay h) fun q => by
    simpa only [depthShift_depthShift] using!
      (tendsto_limitRay h).comp (tendsto_atTop_mono (fun _ => le_self_add) tendsto_id)
theorem tendsto_val_div_val_limitRay
    (layers : ∀ k, val (layer k 1 (X (k + 1 + k))) = val (X (k + 1)) - val (X k)) :
    Tendsto (fun m : ℕ => val (X m) / m) atTop (𝓝 (val (limitRay X 1))) := by
  have shifts : Tendsto (fun k => layer k 1 (X (k + 1 + k))) atTop (𝓝 (limitRay X 1)) :=
    ((tendsto_pi_nhds.1 (tendsto_limitRay h) 1).comp tendsto_atTop_diagonal :)
  have increments :
      Tendsto (fun k => val (X (k + 1)) - val (X k)) atTop (𝓝 (val (limitRay X 1))) :=
    ((continuous_val.tendsto _).comp shifts).congr layers
  simpa [Finset.sum_range_sub (val <| X ·), inv_mul_eq_div, sub_div] using
    increments.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (val (X 0)))
end Limit
theorem mem_hom_limitRay_iff (rises : ∀ q, X ≤ depthShift q X) (falls : ∀ q, depthShift q X' ≤ X') :
    (∀ n, t ∈ (limitRay X n).hom (limitRay X' n)) ↔ ∀ n, t ∈ (X n).hom (X' n) := by
  have limit := tendsto_pi_nhds.1 (tendsto_limitRay (.inl rises))
  have limit' := tendsto_pi_nhds.1 (tendsto_limitRay (.inr falls))
  refine ⟨fun maps n => ?_, fun maps n => ?_⟩
  ·
    exact Sub.hom_mono (ge_of_tendsto' (limit n) (rises · n))
      (le_of_tendsto' (limit' n) (falls · n)) (maps n)
  ·
    have closed : IsClosed {Z : P.Sub ι × P.Sub κ | t ∈ Z.1.hom Z.2} := by
      simpa [Sub.mapSup_le_iff] using
        isClosed_le (continuous_mapSup (M := P.toValuedModule) t) continuous_snd
    exact closed.mem_of_tendsto ((limit n).prodMk_nhds (limit' n))
      (.of_forall fun q => (isLax_layer ..).mem_hom t (maps _))
namespace IsRay
variable (h : IsRay A)
include h
theorem layer_eq (le : s + n ≤ m) : layer s n (A m) = A n := by
  obtain ⟨l, rfl⟩ := exists_add_of_le le
  exact congrFun (h (s, l)) n
theorem mem_Icc (n : ℕ) : A n ∈ Icc (P.ball n ι) (P.ball 0 ι) := h 0 ▸ layer_mem_Icc ..
theorem sup_ball (le : n ≤ m) : A m ⊔ P.ball n ι = A n := by
  simpa [layer, (h.mem_Icc m).2] using h.layer_eq ((zero_add n).trans_le le)
theorem ball_inf_twist (s n : ℕ) : P.ball 0 ι ⊓ (P.twist (-s)).app (A (s + n)) = A n := by
  rw [← h.layer_eq (le_refl (s + n)), PlaceModule.layer_eq, h.sup_ball le_rfl]
theorem val_eq (n : ℕ) : val (A n) = n * val (A 1) := by
  have layers : ∀ j ∈ Finset.range n, val (layer j 1 (A n)) = val (A 1) :=
    fun j lt => congrArg val (h.layer_eq (Finset.mem_range.1 lt))
  simp [← sum_val_layer n (h.mem_Icc n), Finset.sum_congr rfl layers]
theorem tendsto_val_div : Tendsto (fun m : ℕ => val (A m) / m) atTop (𝓝 (val (A 1))) :=
  tendsto_nhds_of_eventually_eq
    ((eventually_ne_atTop 0).mono fun m ne => by simp [h.val_eq m, ne])
theorem limitRay_eq : limitRay A = A := (tendsto_const_nhds.congr (h · |>.symm)).limUnder_eq
variable (hB : IsRay B) (t)
include hB
theorem mapSup_le_depthShift (q) : (fun n => Sub.mapSup (A n) t (B n)) ≤ depthShift q (fun n => Sub.mapSup (A n) t (B n)) := fun n =>
  calc (fun n => Sub.mapSup (A n) t (B n)) n = (depthShift q A n).mapSup t (depthShift q B n) := by rw [h, hB]
    _ ≤ depthShift q (fun n => Sub.mapSup (A n) t (B n)) n := (isLax_layer ..).mapSup_le ..
theorem depthShift_le_infComap (q) : depthShift q (fun n => Sub.infComap (A n) t (B n)) ≤ (fun n => Sub.infComap (A n) t (B n)) := fun n =>
  calc depthShift q (fun n => Sub.infComap (A n) t (B n)) n
    _ ≤ (depthShift q A n).infComap t (depthShift q B n) := (isLax_layer ..).le_infComap ..
    _ = (fun n => Sub.infComap (A n) t (B n)) n := by rw [h, hB]
theorem mapSup_sup_ball (le : n ≤ m) : (fun n => Sub.mapSup (A n) t (B n)) m ⊔ P.ball n κ = (fun n => Sub.mapSup (A n) t (B n)) n := by
  simp only [← hB.sup_ball le, ← h.sup_ball le, sup_ball_mapSup _ _ le_sup_right]
  exact eq_of_forall_ge_iff (by simp [Sub.mapSup_le_iff, and_assoc])
theorem tendsto_val_mapSup_div :
    Tendsto (fun m : ℕ => val ((fun n => Sub.mapSup (A n) t (B n)) m) / m) atTop (𝓝 (val (limitRay (fun n => Sub.mapSup (A n) t (B n)) 1))) :=
  tendsto_val_div_val_limitRay (.inl (h.mapSup_le_depthShift t hB)) fun k => by
    rw [val_layer, h.mapSup_sup_ball t hB le_self_add, h.mapSup_sup_ball t hB le_add_self]
theorem val_infComap_sup_ball {r} (sum : s + m = r) :
    val ((fun n => Sub.infComap (A n) t (B n)) r ⊔ P.ball s ι) = val ((fun n => Sub.infComap (A n) t (B n)) r) - val ((fun n => Sub.infComap (A n) t (B n)) m) := by
  have divided : P.ball 0 ι ⊓ (P.twist (-s)).app ((fun n => Sub.infComap (A n) t (B n)) (s + m)) = (fun n => Sub.infComap (A n) t (B n)) m := by
    rw [Hom.app_infComap, ← ball_inf_infComap, h.ball_inf_twist, hB.ball_inf_twist]
  rw [← sum, ← divided, val_ball_inf_twist, sub_sub_cancel]
theorem tendsto_val_infComap_div :
    Tendsto (fun m : ℕ => val ((fun n => Sub.infComap (A n) t (B n)) m) / m) atTop (𝓝 (val (limitRay (fun n => Sub.infComap (A n) t (B n)) 1))) := by
  refine tendsto_val_div_val_limitRay (.inr (h.depthShift_le_infComap t hB)) fun k => ?_
  rw [val_layer, h.val_infComap_sup_ball t hB rfl, h.val_infComap_sup_ball t hB (add_comm ..),
    sub_sub_sub_cancel_left]
end IsRay
end PlaceModule
end

-- New.Foundations.RankModule.LogVolume
section
open Matrix MetricLattice
variable {R T : Type} [CommRing R] {ι κ μ : Type}
theorem Matrix.mulVec_surjective_fromBlocks_zero₂₁ {κ' ι'} [Fintype ι] [Fintype ι']
    {v : Matrix κ ι R} {u}
    {v' : Matrix κ' ι' R} (h : v.mulVec.Surjective) (h' : v'.mulVec.Surjective) :
    (fromBlocks v u 0 v').mulVec.Surjective := by
  refine Sum.forall_fun_iff_forall_elim.2 fun y y' => ?_
  obtain ⟨x', rfl⟩ := h' y'
  obtain ⟨x, eq⟩ := h (y - u *ᵥ x')
  exact ⟨Sum.elim x x', by simp [fromBlocks_mulVec, eq]⟩
theorem Matrix.mulVec_surjective_map {R' : Type} [CommRing R'] (τ : R →+* R') [Fintype ι]
    [Fintype κ] {v : Matrix κ ι R} (onto : v.mulVec.Surjective) : (v.map τ).mulVec.Surjective := by
  classical
  simp only [mulVec_surjective_iff_exists_right_inverse] at *
  exact onto.imp' (·.map τ) fun _ eq => by simp [← Matrix.map_mul, eq]
@[local simp] alias auxUp08511 := fromBlocks_mulVec
@[local simp] alias auxUp08512 := Sum.elim_eq_zero_iff
namespace ValuedModule
namespace PPFormula
variable {w : PPFormula R T ι} {w' : PPFormula R T κ} {w'' : PPFormula R T μ}
variable [Fintype ι] [Preorder T] [Fintype κ]
def hom (w : PPFormula R T ι) (w' : PPFormula R T κ) : Submodule R (Matrix κ ι R) where
  carrier := {t | ∃ θ : Matrix w'.Var w.Var R, θ.RespectsLabels w.label w'.label ∧
    ∀ x, w.eqn *ᵥ x = 0 → w'.eqn *ᵥ θ *ᵥ x = 0 ∧ w'.out *ᵥ θ *ᵥ x = t *ᵥ w.out *ᵥ x}
  zero_mem' := ⟨0, by simp [RespectsLabels]⟩; add_mem' := fun ⟨θ, hθ, h⟩ ⟨θ', hθ', h'⟩ =>
    ⟨θ + θ', by grind [RespectsLabels, Matrix.add_apply],
      by simp +contextual [← mulVec_mulVec, add_mulVec, mulVec_add, h, h']⟩
  smul_mem' c _ := fun ⟨θ, hθ, h⟩ => ⟨c • θ, fun k i ne => hθ k i (right_ne_zero_of_mul ne),
    by simp +contextual [smul_mulVec, mulVec_smul, h]⟩
theorem mul_mem_hom {s : Matrix μ κ R} {t} : s ∈ w'.hom w'' → t ∈ w.hom w' → s * t ∈ w.hom w'' := by
  intro ⟨θ', hθ', h'⟩ ⟨θ, hθ, h⟩
  exact ⟨θ' * θ, hθ'.mul hθ, by simp +contextual [← mulVec_mulVec, *]⟩
theorem mem_mapSup_hom {s : Matrix μ κ R} {t} :
    s ∈ (w.mapSup t w').hom w'' ↔ s * t ∈ w.hom w'' ∧ s ∈ w'.hom w'' := by
  constructor
  · intro ⟨Θ, hΘ, solves⟩
    obtain ⟨θ, θ', rfl⟩ : ∃ θ θ', fromCols θ θ' = Θ := ⟨_, _, fromCols_toCols Θ⟩
    exact ⟨⟨θ, (hΘ · <| .inl ·), fun x => by simpa [← mulVec_mulVec] using solves (Sum.elim x 0)⟩,
      ⟨θ', (hΘ · <| .inr ·), fun x' => by simpa [← mulVec_mulVec] using solves (Sum.elim 0 x')⟩⟩
  · intro ⟨⟨θ, hθ, left⟩, ⟨θ', hθ', right⟩⟩
    refine ⟨fromCols θ θ', fun j => Sum.rec (hθ j) (hθ' j), ?_⟩
    suffices ∀ x x', w.eqn *ᵥ x = 0 → w'.eqn *ᵥ x' = 0 → w''.eqn *ᵥ (θ *ᵥ x + θ' *ᵥ x') = 0 ∧
        w''.out *ᵥ (θ *ᵥ x + θ' *ᵥ x') = s *ᵥ (t *ᵥ w.out *ᵥ x + w'.out *ᵥ x') by
      simpa [← mulVec_mulVec, Sum.forall_fun_iff_forall_elim]
    simp +contextual [← mulVec_mulVec, mulVec_add, left, right]
theorem mem_hom_infComap [Fintype μ] {s : Matrix ι μ R} {t} :
    s ∈ w''.hom (w.infComap t w') ↔ s ∈ w''.hom w ∧ t * s ∈ w''.hom w' := by
  classical
  constructor
  ·
    have left : 1 ∈ (w.infComap t w').hom w :=
      ⟨fromCols 1 0, by simp +contextual [RespectsLabels, Matrix.one_apply], by simp +contextual⟩
    have right : -t ∈ (w.infComap t w').hom w' :=
      ⟨fromCols 0 1, by simp +contextual [RespectsLabels, Matrix.one_apply],
        by simp +contextual [neg_mulVec, add_eq_zero_iff_eq_neg']⟩
    exact fun hs => ⟨by simpa using mul_mem_hom left hs, by simpa using mul_mem_hom right hs⟩
  ·
    intro ⟨⟨θ, hθ, left⟩, hts⟩
    obtain ⟨θ', hθ', right⟩ : -(t * s) ∈ w''.hom w' := neg_mem hts
    exact ⟨fromRows θ θ', Sum.rec hθ hθ', by simp +contextual [← mulVec_mulVec, neg_mulVec, left, right]⟩
end PPFormula
open PPFormula
variable [Preorder T]
variable (R T) in
structure LogVolume where
  vol : ∀ ⦃κ ι : Type⦄ [Fintype κ] [Fintype ι], Matrix κ ι R → (ι → T) → ℝ
  mul_mul_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] (l : Matrix κ' κ R)
    {v : Matrix κ ι R} (θ : Matrix ι ι' R) {a a'}, θ.RespectsLabels a' a →
    Fintype.card κ' = Fintype.card κ → v.mulVec.Surjective → (l * v * θ).mulVec.Surjective →
    vol (l * v * θ) a' ≤ vol v a
  /-- Superadditivity on block triangular matrices. -/ add_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R} u
    {v' : Matrix κ' ι' R} a a', v.mulVec.Surjective → v'.mulVec.Surjective →
    vol v a + vol v' a' ≤ vol (fromBlocks v u 0 v') (Sum.elim a a')
  fromBlocks_eq : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R}
    {v' : Matrix κ' ι' R} a a', vol (fromBlocks v 0 0 v') (Sum.elim a a') = vol v a + vol v' a'
instance : CoeFun (LogVolume R T) fun _ =>
    ∀ ⦃κ ι : Type⦄ [Fintype κ] [Fintype ι], Matrix κ ι R → (ι → T) → ℝ := ⟨LogVolume.vol⟩
def PPFormula.logVolume (vol : LogVolume R T) [Fintype ι] (w : PPFormula R T ι) : ℝ :=
  vol w.rows w.label - vol w.eqn w.label
namespace LogVolume
variable [Fintype ι] [Fintype κ] (vol : LogVolume R T)
theorem vol_le_of_ker_mul_le_ker {κ' ι'} [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R}
    {v' : Matrix κ' ι' R} (θ : Matrix ι ι' R) {a a'} (respects : θ.RespectsLabels a' a)
    (hv : (v * θ).mulVec.Surjective) (hv' : v'.mulVec.Surjective)
    (ker : ∀ x, v *ᵥ θ *ᵥ x = 0 → v' *ᵥ x = 0)
    (card : Fintype.card κ' = Fintype.card κ := by simp; ring) :
    vol v' a' ≤ vol v a := by
  classical
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  have factor : v' * u * v * θ = v' := ext_iff_mulVec.2 fun x => by
    have inverse (y) : v *ᵥ θ *ᵥ u *ᵥ y = y := by simpa [← mulVec_mulVec] using congr($hu *ᵥ y)
    simpa [← mulVec_mulVec, mulVec_sub, sub_eq_zero, inverse] using ker (u *ᵥ v *ᵥ θ *ᵥ x - x)
  have onto : v.mulVec.Surjective := fun y => (hv y).imp' θ.mulVec (by simp)
  simpa only [factor] using vol.mul_mul_le (v' * u) θ respects card onto (by rwa [factor])
theorem eq_of_ker {κ'} [Fintype κ'] {v : Matrix κ ι R} {v' : Matrix κ' ι R} (a)
    (hv : v.mulVec.Surjective) (hv' : v'.mulVec.Surjective) (ker : ∀ x, v *ᵥ x = 0 ↔ v' *ᵥ x = 0)
    (card : Fintype.card κ = Fintype.card κ' := by simp; ring) : vol v a = vol v' a := by
  classical
  exact (vol.vol_le_of_ker_mul_le_ker 1 .one (by simpa) hv (by simp [ker]) card).antisymm
    (vol.vol_le_of_ker_mul_le_ker 1 .one (by simpa) hv' (by simp [ker]) card.symm)
theorem of_isEmpty {_ : Fintype μ} [IsEmpty μ] (v : Matrix μ ι R) (a) : vol v a = 0 := by
  have same : vol (fromBlocks v 0 0 v) (Sum.elim a a) = vol v a := by
    apply le_antisymm <;> exact vol.vol_le_of_ker_mul_le_ker (θ := 0)
      (respects := by simp [RespectsLabels]) (Function.surjective_to_subsingleton _)
      (Function.surjective_to_subsingleton _) (ker := by simp [funext_iff]) (card := by simp)
  have double : vol (fromBlocks v 0 0 v) (Sum.elim a a) = vol v a + vol v a := vol.fromBlocks_eq a a
  linarith
theorem logVolume_of_isEmpty (w : PPFormula R T ι) [IsEmpty w.Eqn] :
    w.logVolume vol = vol w.out w.label := by
  rw [logVolume, vol.of_isEmpty w.eqn, sub_zero]
  exact vol.eq_of_ker _ w.onto (Sum.inr_injective.surjective_comp_right.comp w.onto)
    (by simp [funext_iff]) (by simp)
theorem logVolume_le_logVolume_of_one_mem_hom [DecidableEq ι] {w w' : PPFormula R T ι}
    (le : 1 ∈ w.hom w') : w.logVolume vol ≤ w'.logVolume vol := by
  classical
  obtain ⟨θ, hθ, solves⟩ := le
  let labels := Sum.elim w.label w'.label
  let triangular := fromBlocks w.rows (fromRows 0 w'.out) 0 w'.eqn
  let diagonal := fromBlocks w.eqn 0 0 w'.rows
  let Q : Matrix (w.Var ⊕ w'.Var) (w.Var ⊕ w'.Var) R := fromBlocks 1 0 θ 1
  have respects : Q.RespectsLabels labels labels := by
    simpa +contextual [Q, labels, RespectsLabels, Matrix.one_apply] using hθ
  have onto : (diagonal * Q).mulVec.Surjective := by
    simpa only [Function.comp_def, mulVec_mulVec] using
      (mulVec_surjective_fromBlocks_zero₂₁ surjective_eqn w'.onto).comp
        (mulVec_surjective_iff_isUnit.2 (by simp [Q] : IsUnit Q))
  have ker : ∀ x, diagonal *ᵥ Q *ᵥ x = 0 → triangular *ᵥ x = 0 := by
    simp +contextual [← mulVec_mulVec, diagonal, Q, triangular, mulVec_add, solves, ← Sum.elim_add_add]
  refine sub_le_sub_iff.2 ?_
  calc vol w.rows w.label + vol w'.eqn w'.label ≤ vol triangular labels :=
        vol.add_le _ _ _ w.onto surjective_eqn
    _ ≤ vol diagonal labels := vol.vol_le_of_ker_mul_le_ker Q respects onto
      (mulVec_surjective_fromBlocks_zero₂₁ w.onto surjective_eqn) ker
    _ = vol w'.rows w'.label + vol w.eqn w.label := (vol.fromBlocks_eq ..).trans (add_comm ..)
theorem logVolume_mapSup_add_logVolume_infComap (w : PPFormula R T ι) (t : Matrix κ ι R)
    (w' : PPFormula R T κ) : (w.mapSup t w').logVolume vol + (w.infComap t w').logVolume vol =
      w.logVolume vol + w'.logVolume vol := by
  have same_rows (a) : vol (w.infComap t w').rows a = vol (fromBlocks w.rows 0 0 w'.rows) a :=
    vol.eq_of_ker a (onto _) (mulVec_surjective_fromBlocks_zero₂₁ w.onto w'.onto)
      (by simp +contextual [← mulVec_mulVec, fromCols_mulVec, and_comm, iff_def])
  simp only [logVolume, same_rows, vol.fromBlocks_eq]
  ring
variable [Nonempty T]
abbrev premodule : Premodule R where
  Obj ι _ := PPFormula R T ι
  hom := hom
  mapSup w t w' := w.mapSup t w'
  infComap w t w' := w.infComap t w'
  val := logVolume vol
  nonempty ι _ := by classical exact ⟨box (Classical.arbitrary _)⟩
  one_mem _ := by classical exact ⟨1, .one fun _ => le_rfl, by simp⟩
  mul_mem := mul_mem_hom
  mem_mapSup := mem_mapSup_hom
  mem_infComap := mem_hom_infComap
  val_mono := vol.logVolume_le_logVolume_of_one_mem_hom
  modular := vol.logVolume_mapSup_add_logVolume_infComap
open Premodule (toSub mem_toSub_hom toSub_mapSup toSub_infComap val_toSub)
noncomputable def lattice (a : T) : vol.premodule.completion.Sub Unit := (toSub (premodule vol)) (box fun _ => a)
theorem mem_toSub_box_hom [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {a b}
    (ht : t.RespectsLabels a b) : t ∈ ((toSub (premodule vol)) (box a)).hom ((toSub (premodule vol)) (box b)) :=
  mem_toSub_hom ⟨t, ht, by simp⟩
theorem lattice_mono : Monotone vol.lattice := fun _ _ le =>
  Sub.one_mem_hom_iff_le.1 (vol.mem_toSub_box_hom (.one fun _ => le))
variable [DecidableEq κ] (b : κ → T)
theorem toSub_box : (toSub (premodule vol)) (box b) = Sub.box fun j => vol.lattice (b j) :=
  Sub.eq_pi_iff.2 fun j =>
    ⟨vol.mem_toSub_box_hom fun k _ => RespectsLabels.one le_rfl k j,
      vol.mem_toSub_box_hom (by simp +contextual [RespectsLabels, selectionMatrix])⟩
theorem val_box : val (Sub.box fun j => vol.lattice (b j)) = vol (1 : Matrix κ κ R) b := by
  rw [← toSub_box, val_toSub]
  exact vol.logVolume_of_isEmpty (box b)
theorem val_mapSup_box (v : Matrix κ ι R) (a : ι → T) :
    val ((Sub.box fun i => vol.lattice (a i)).mapSup v (.box fun j => vol.lattice (b j))) =
      vol (v.fromCols 1) (Sum.elim a b) := by
  classical
  rw [← toSub_box, ← toSub_box, ← toSub_mapSup, val_toSub]
  simpa using! vol.logVolume_of_isEmpty ((box a).mapSup v (box b))
theorem exists_action {G : Type} [Monoid G] [MulAction G T] (d : G → ℝ)
    (invariant : ∀ (g : G) {κ ι} [Fintype κ] [Fintype ι] {v : Matrix κ ι R}, v.mulVec.Surjective →
      ∀ a, vol v ((g • ·) ∘ a) = vol v a + Fintype.card κ * d g) :
    ∃ c : G →* Hom _ _, ∀ g a, (c g).app (vol.lattice a) = vol.lattice (g • a) := by
  classical
  let ψ (g : G) {ι : Type} [Fintype ι] (w : PPFormula R T ι) := (toSub (premodule vol)) (w.relabel (g • ·))
  have shift (g) {ι : Type} [Fintype ι] (w : PPFormula R T ι) :
      val (ψ g w) = val ((toSub (premodule vol)) w) + Fintype.card ι * d g := by
    rw [val_toSub, val_toSub]
    show vol w.rows ((g • ·) ∘ w.label) - vol w.eqn ((g • ·) ∘ w.label) = w.logVolume vol + _
    rw [invariant g w.onto, invariant g surjective_eqn, logVolume, Fintype.card_sum,
      Nat.cast_add]
    ring
  have commutes (g) {ι κ : Type} [Fintype ι] [Fintype κ] (w : PPFormula R T ι) (t w') :
      ψ g (w.infComap (κ := κ) t w') = (ψ g w).infComap t (ψ g w') := by
    simp only [ψ, ← toSub_infComap, relabel, Sum.comp_elim]
  have dense (ι) [Fintype ι] := vol.premodule.denseRange_toSub ι
  choose r exact agree using fun g => exists_extension_of_denseRange (ψ := ψ g) (.id R) dense
    (fun _ _ _ => toSub_infComap ..) (commutes g) (by simp [shift])
  let M := vol.premodule.completion
  have ext {c c' : M.Hom M} (eq : ∀ ι [Fintype ι] w, c.app ((toSub (premodule vol)) w : M.Sub ι) = c'.app ((toSub (premodule vol)) w)) :
      c = c' :=
    Hom.ext fun ι _ S => (dense ι).induction_on S (isClosed_eq (c.toReduction.continuous_app) (c'.toReduction.continuous_app)) (eq ι)
  let c : G →* M.Hom M :=
    { toFun g := ⟨r g, exact g⟩
      map_one' := ext fun _ _ w => by simpa only [ψ, one_smul] using! agree 1 w
      map_mul' g g' := ext fun _ _ w => by
        simp only [Hom.mul_app, agree, ψ, mul_smul]
        rfl }
  exact ⟨c, fun g a => agree g _⟩
end LogVolume
end ValuedModule
end

-- Lib.NumberField.Prime.PadicPoint
section
open NumberField
variable {F : Type*} [Field F] [NumberField F]
section
variable {p : ℕ} [Fact p.Prime]
theorem NumberField.absNorm_ker {m : ℕ} (f : 𝓞 F →+* ZMod m) :
    Ideal.absNorm (RingHom.ker f) = m := by
  have quotient := RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)
  rw [Ideal.absNorm_eq_natCard, Nat.card_congr quotient.toEquiv, Nat.card_zmod]
theorem PadicInt.ker_toZModPow_comp (f : 𝓞 F →+* ℤ_[p]) (n : ℕ) :
    RingHom.ker ((toZModPow n).comp f) = RingHom.ker (toZMod.comp f) ^ n := by
  have pow_le : RingHom.ker (toZMod.comp f) ^ n ≤ RingHom.ker ((toZModPow n).comp f) := by
    rw [← RingHom.comap_ker, ← RingHom.comap_ker, ker_toZModPow, ker_toZMod,
      maximalIdeal_eq_span_p, ← Ideal.span_singleton_pow]
    exact Ideal.le_comap_pow f n
  obtain ⟨J, factor⟩ := Ideal.dvd_iff_le.2 pow_le
  have unit : J = ⊤ := by simpa [absNorm_ker, NeZero.ne] using congr(Ideal.absNorm $factor)
  rw [factor, unit, Ideal.mul_top]
theorem PadicInt.ringHom_eq_of_ker_eq {f g : 𝓞 F →+* ℤ_[p]}
    (ker_eq : RingHom.ker (toZMod.comp f) = RingHom.ker (toZMod.comp g)) : f = g :=
  toZModPow_eq_iff_ext.1 fun _ ↦
    ZMod.ringHom_eq_of_ker_eq _ _ (by simp only [ker_toZModPow_comp, ker_eq])
theorem PadicInt.surjective_toZModPow_of_injective {ι : Type*} [Finite ι] {f : ι → 𝓞 F →+* ℤ_[p]}
    (hf : Function.Injective f) (n : ι → ℕ) :
    Function.Surjective fun x i ↦ toZModPow (n i) (f i x) := by
  have maximal (i : ι) : (RingHom.ker (toZMod.comp (f i))).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective _)
  have coprime : Pairwise (Function.onFun IsCoprime
      fun i ↦ RingHom.ker ((toZModPow (n i)).comp (f i))) := fun i j hij ↦ by
    simp only [Function.onFun, ker_toZModPow_comp]
    exact (Ideal.isCoprime_of_isMaximal (mt ringHom_eq_of_ker_eq (hf.ne hij))).pow
  intro r
  choose y hy using fun i ↦ ZMod.ringHom_surjective ((toZModPow (n i)).comp (f i)) (r i)
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal coprime y
  exact ⟨x, funext fun i ↦ ((RingHom.sub_mem_ker_iff _).1 (hx i)).trans (hy i)⟩
end
theorem NumberField.exists_injective_smul {S : Set F} (finite : S.Finite) :
    ∃ α : 𝓞 F, (Function.Injective fun σ : Gal(F/ℚ) ↦ σ • α) ∧ (α : F) ∉ S := by
  let B := Field.powerBasisOfFiniteOfSeparable ℚ F
  let x := B.gen
  have apart : Function.Injective fun σ : Gal(F/ℚ) ↦ σ x := fun _ _ eq ↦
    AlgEquiv.coe_toAlgHom_injective (B.algHom_ext eq)
  obtain ⟨c, ne, integral⟩ : ∃ c : ℤ, c ≠ 0 ∧ IsIntegral ℤ (c • x) := by
    simpa using exists_integral_multiples ℤ ℚ {x}
  have shifts : Function.Injective fun k : ℕ ↦ c • x + k := fun _ _ ↦ by simp
  obtain ⟨_, ⟨k, rfl⟩, off⟩ := (Set.infinite_range_of_injective shifts).exists_notMem_finite finite
  refine ⟨⟨_, integral.add (isIntegral_natCast k)⟩, fun σ τ eq ↦ apart ?_, off⟩
  have same : σ (c • x + k) = τ (c • x + k) := congr(($eq : F))
  simpa [ne] using same
open IsDedekindDomain
variable (F) in
structure PadicIntPoint extends ideal : HeightOneSpectrum (𝓞 F) where
  toPadicInt : 𝓞 F →+* ℤ_[ideal.p]
  ker_eq : RingHom.ker (PadicInt.toZMod.comp toPadicInt) = asIdeal
namespace PadicIntPoint
variable (v : PadicIntPoint F)
theorem exists_p_eq {p : ℕ} [Fact p.Prime] (f : 𝓞 F →+* ℤ_[p]) :
    ∃ v : PadicIntPoint F, v.p = p := by
  obtain ⟨𝔭, ker_eq⟩ : ∃ 𝔭 : HeightOneSpectrum (𝓞 F),
      RingHom.ker (PadicInt.toZMod.comp f) = 𝔭.asIdeal :=
    ⟨⟨_, RingHom.ker_isPrime _, (Submodule.ne_bot_iff _).2 ⟨p, by simp, mod_cast NeZero.ne p⟩⟩, rfl⟩
  obtain rfl : 𝔭.p = p := (𝔭.p_eq_iff Fact.out).2 (by simp [← ker_eq])
  exact ⟨⟨𝔭, f, ker_eq⟩, rfl⟩
theorem isUnit_toPadicInt_iff {a : 𝓞 F} : IsUnit (v.toPadicInt a) ↔ a ∉ v.asIdeal := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, ← ker_eq]
  rfl
noncomputable def toZModPow (n : ℕ) : 𝓞 F →+* ZMod (v.p ^ n) :=
  (PadicInt.toZModPow n).comp v.toPadicInt
theorem ker_toZModPow (n : ℕ) : RingHom.ker (v.toZModPow n) = v.asIdeal ^ n := by
  rw [toZModPow, PadicInt.ker_toZModPow_comp, ker_eq]
noncomputable def toWittVector : 𝓞 F →+* WittVector v.p (AlgebraicClosure (ZMod v.p)) :=
  (WittVector.ofPadicInt v.p _).comp v.toPadicInt
theorem toPadicInt_injective : Function.Injective v.toPadicInt := by
  rw [RingHom.injective_iff_ker_eq_bot, ← Ideal.absNorm_eq_zero_iff]
  simpa using Ideal.absNorm_mem (RingHom.ker v.toPadicInt)
theorem surjective_toZModPow_smul (n : Gal(F/ℚ) → ℕ) :
    Function.Surjective fun (x : 𝓞 F) (τ : Gal(F/ℚ)) ↦ v.toZModPow (n τ) (τ • x) := by
  obtain ⟨α, apart, -⟩ := exists_injective_smul (F := F) Set.finite_empty
  have distinct : Function.Injective fun τ : Gal(F/ℚ) ↦
      v.toPadicInt.comp (MulSemiringAction.toRingHom _ (𝓞 F) τ) :=
    fun _ _ eq ↦ apart (v.toPadicInt_injective congr($eq α))
  exact PadicInt.surjective_toZModPow_of_injective distinct n
end PadicIntPoint
end
