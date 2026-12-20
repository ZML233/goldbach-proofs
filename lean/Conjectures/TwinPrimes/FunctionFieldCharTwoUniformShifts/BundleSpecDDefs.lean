import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFrobeniusADefs
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.RieszMultiplicity

/- SpecDDefs -/
section
/-!
# The overconvergent affine complex

A section is a single coefficient array belonging to a weighted space
of some radius strictly larger than one.
-/

noncomputable section
namespace TgfqtLongProof.EvalSum.Affine

open Finset Dwork TgfqtLongProof.EvalSum.Action Narrow
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def dagger (I : Type) [Fintype I] : Submodule ℂ_[2] (Index I → ℂ_[2]) :=
  { carrier := {f | ∃ r : Radius, Filter.Tendsto (fun i => ‖f i‖ * (rad 2 r i).1)
      Filter.cofinite (nhds 0)},
    zero_mem' := ⟨⟨2,by norm_num⟩, (0 : TSeries 2 I ⟨2,by norm_num⟩).tendsto_zero⟩, add_mem' := by
      rintro f g ⟨r,h⟩ ⟨l,k⟩
      let x : TSeries 2 I r := ⟨f,h⟩
      let y : TSeries 2 I l := ⟨g,k⟩
      rcases le_total l.r r.r with h|h
      · exact ⟨l,(includeMap 2 I h x + y).tendsto_zero⟩
      · exact ⟨r,(x + includeMap 2 I h y).tendsto_zero⟩,
    smul_mem' := by
      rintro a f ⟨r,h⟩
      exact ⟨r,(a • (⟨f,h⟩ : TSeries 2 I r)).tendsto_zero⟩ }

abbrev Dagger (I : Type) [Fintype I] := ↥(dagger I)
abbrev DaggerForm (I : Type) [Fintype I] := Finset I → Dagger I

def high (I : Type) [Fintype I] : Submodule ℂ_[2] (DaggerForm I) :=
  { carrier := {f | (∀ S, S ≠ univ → f S = 0) ∧ (Function.support (f univ).val).Finite},
    zero_mem' := ⟨fun _ _ => rfl,by change (Function.support (0 : Index I → ℂ_[2])).Finite; simp⟩, add_mem' := by
      rintro f g ⟨h,h'⟩ ⟨k,k'⟩
      refine ⟨fun S hs => by rw [Pi.add_apply,h S hs,k S hs,add_zero],(h'.union k').subset ?_⟩
      intro i hi
      by_contra h
      simp only [Set.mem_union,Function.mem_support,not_or,not_not] at h
      exact hi (show (f univ).val i + (g univ).val i = 0 by
        rw [h.1,h.2,add_zero]),
    smul_mem' := by
      rintro a f ⟨h,h'⟩
      refine ⟨fun S hs => by simp [h S hs],h'.subset ?_⟩
      intro i hi he
      exact hi (show a • (f univ).val i = 0 by rw [he,smul_zero]) }

def low (I : Type) [Fintype I] : Submodule ℂ_[2] (DaggerForm I) :=
  { carrier := {f | f univ = 0},
    zero_mem' := rfl, add_mem' := by
      intro f g h k
      exact show f univ + g univ = 0 by rw [h,k,add_zero],
    smul_mem' := by
      intro a f h
      exact show a • f univ = 0 by rw [h,smul_zero] }

def CohBound {V : Type} [AddCommGroup V] [Module ℂ_[2] V] (d : Module.End ℂ_[2] V)
    (W : Submodule ℂ_[2] V) (N : ℕ) : Prop :=
  ∃ A : Fin N → V, ∀ v ∈ W, d v = 0 → ∃ u, v - d u ∈ Submodule.span ℂ_[2] (Set.range A)

def rootDim {X : Type} {w : X → PosReal}
    (U : WeightedC0 2 X w →L[ℂ_[2]] WeightedC0 2 X w) (z : ℂ_[2]) : ℕ :=
  Module.finrank ℂ_[2] ↥(⨆ n : ℕ, genEigenspace U z n)

def toDag {r : Radius} : TSeries 2 I r →ₗ[ℂ_[2]] Dagger I where
  toFun x := ⟨x, r,x.tendsto_zero⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toDag_injective {r : Radius} : Function.Injective (toDag (I:=I) (r:=r)) :=
  fun _ _ h => DFunLike.coe_injective (congrArg Subtype.val h)

theorem toDag_exists (x : Dagger I) : ∃ (r : Radius) (v : TSeries 2 I r), toDag v = x := by
  obtain ⟨r,h⟩ := x.property
  exact ⟨r,⟨x.val,h⟩,rfl⟩

@[simp] theorem toDag_include {l r : Radius} (h : l.r ≤ r.r) (x : TSeries 2 I r) :
    toDag (includeMap 2 I h x) = toDag x := rfl

variable {r l : Radius}

theorem toDag_together (x y : Dagger I) :
    ∃ (r : Radius) (u v : TSeries 2 I r), toDag u = x ∧ toDag v = y := by
  obtain ⟨r,u,rfl⟩ := toDag_exists x
  obtain ⟨l,v,rfl⟩ := toDag_exists y
  rcases le_total l.r r.r with h|h
  · exact ⟨l,includeMap 2 I h u,v,rfl,rfl⟩
  · exact ⟨r,u,includeMap 2 I h v,rfl,rfl⟩

def naturalOp (D : ∀ r : Radius, Op 2 I r) : Prop :=
  ∀ (l r : Radius) (h : l.r ≤ r.r), (D l).comp (includeMap 2 I h) =
    (includeMap 2 I h).comp (D r)

private def fromSeries (D : ∀ r : Radius, Op 2 I r) (x : Dagger I) : Dagger I :=
  toDag (D _ (toDag_exists x).choose_spec.choose)

private theorem fromSeries_apply {D : ∀ r : Radius, Op 2 I r}
    (hD : naturalOp D) (x : TSeries 2 I r) : fromSeries D (toDag x) = toDag (D r x) := by
  suffices ∀ (l : Radius) (y : TSeries 2 I l), toDag y = toDag x →
      toDag (D l y) = toDag (D r x) from this _ _ (toDag_exists (toDag x)).choose_spec.choose_spec
  intro l y h
  rcases le_total l.r r.r with hl|hl
  · have e : y = includeMap 2 I hl x := toDag_injective h
    rw [e,← ContinuousLinearMap.comp_apply,hD l r hl,ContinuousLinearMap.comp_apply,toDag_include]
  · have e : x = includeMap 2 I hl y := toDag_injective h.symm
    rw [e,← ContinuousLinearMap.comp_apply,hD r l hl,ContinuousLinearMap.comp_apply,toDag_include]

def dagOp (D : ∀ r : Radius, Op 2 I r) (hD : naturalOp D) : Module.End ℂ_[2] (Dagger I) where
  toFun := fromSeries D
  map_add' x y := by
    obtain ⟨r,u,v,rfl,rfl⟩ := toDag_together x y
    rw [← map_add,fromSeries_apply hD,fromSeries_apply hD,fromSeries_apply hD,map_add,map_add]
  map_smul' a x := by
    obtain ⟨r,u,rfl⟩ := toDag_exists x
    rw [← map_smul,fromSeries_apply hD,fromSeries_apply hD,map_smul,map_smul]
    rfl

@[simp] theorem dagOp_toDag (D : ∀ r : Radius, Op 2 I r) (hD : naturalOp D)
    (x : TSeries 2 I r) : dagOp D hD (toDag x) = toDag (D r x) := fromSeries_apply hD x

variable (b : J → ℂ_[2]) (W : J → Index I) (c : Finset I → I → ℂ_[2])

def dagChain (i j : Finset I) : Module.End ℂ_[2] (Dagger I) :=
  dagOp (fun r => chainMap r b W ∅ c i j) (fun _ _ h => Wide.natural h b W ∅ c i j)

@[simp] theorem dagChain_toDag (i j : Finset I) (x : TSeries 2 I r) :
    dagChain b W c i j (toDag x) = toDag (chainMap r b W ∅ c i j x) := dagOp_toDag _ _ _

def dagDiff : Module.End ℂ_[2] (DaggerForm I) where
  toFun x i := ∑ j, dagChain b W c i j (x j)
  map_add' x y := by funext i; simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' a x := by funext i; simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

theorem dagDiff_apply (x : DaggerForm I) (i : Finset I) :
    dagDiff b W c x i = ∑ j, dagChain b W c i j (x j) := rfl

end TgfqtLongProof.EvalSum.Affine
end
end

/- SpecDEuler -/
section
/-!
# An alternating rank bound from cycle representatives
-/

noncomputable section
namespace TgfqtLongProof.EvalSum.Affine

open Finset Dwork TgfqtLongProof.EvalSum.Action Narrow
open scoped Classical

namespace CohBound
open Module

variable {V : Type} [AddCommGroup V] [Module ℂ_[2] V] [FiniteDimensional ℂ_[2] V]

theorem rank_sup (A B : Submodule ℂ_[2] V) :
    finrank ℂ_[2] ↥(A ⊔ B) ≤ finrank ℂ_[2] A + finrank ℂ_[2] B := by
  exact (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq A B)

theorem rank_mid (d p : Module.End ℂ_[2] V) (hd : ∀ x, d (d x) = 0)
    (hp : ∀ x, d (p x) + p (d x) = d x) :
    finrank ℂ_[2] (LinearMap.range d) ≤ finrank ℂ_[2] (LinearMap.range p) := by
  let S := LinearMap.range p
  let e := d.domRestrict S
  let f := S.subtype.comp (LinearMap.ker e).subtype
  have he : LinearMap.range d ≤ LinearMap.range e ⊔ LinearMap.range f := by
    rintro _ ⟨x,rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨d (p x),⟨⟨p x,⟨x,rfl⟩⟩,rfl⟩,p (d x),?_,hp x⟩
    have hk : d (p (d x)) = 0 := by simpa only [hd x,map_zero,add_zero] using hp (d x)
    exact ⟨⟨⟨p (d x),⟨d x,rfl⟩⟩,hk⟩,rfl⟩
  refine (Submodule.finrank_mono he).trans ((rank_sup _ _).trans ?_)
  exact (Nat.add_le_add_left (LinearMap.finrank_range_le f) _).trans_eq
    (LinearMap.finrank_range_add_finrank_ker e)

private theorem kernel_bound (d : Module.End ℂ_[2] V) {N L : ℕ}
    (a : Fin N → V) (b : Fin L → V)
    (h : LinearMap.ker d ≤ LinearMap.range d ⊔
        (Submodule.span ℂ_[2] (Set.range a) ⊔ Submodule.span ℂ_[2] (Set.range b))) :
    finrank ℂ_[2] V ≤ 2 * finrank ℂ_[2] (LinearMap.range d) + (N + L) := by
  have ha : finrank ℂ_[2] (Submodule.span ℂ_[2] (Set.range a)) ≤ N := by
    simpa only [Fintype.card_fin, Set.finrank] using finrank_range_le_card (R:=ℂ_[2]) a
  have hb : finrank ℂ_[2] (Submodule.span ℂ_[2] (Set.range b)) ≤ L := by
    simpa only [Fintype.card_fin, Set.finrank] using finrank_range_le_card (R:=ℂ_[2]) b
  have hk := (Submodule.finrank_mono h).trans ((rank_sup _ _).trans
    (Nat.add_le_add_left ((rank_sup _ _).trans (Nat.add_le_add ha hb)) _))
  have he := d.finrank_range_add_finrank_ker
  omega

variable {Z A : Type} [Fintype Z] [Fintype A]
variable (E : Z → A → Type) [∀ z i, AddCommGroup (E z i)] [∀ z i, Module ℂ_[2] (E z i)]
  [∀ z i, FiniteDimensional ℂ_[2] (E z i)]

abbrev Total := ∀ z i, E z i

def mask (p : Z → A → Prop) : Module.End ℂ_[2] (Total E) where
  toFun x z i := if p z i then x z i else 0
  map_add' x y := by funext z i; by_cases h : p z i <;> simp [h]
  map_smul' a x := by funext z i; by_cases h : p z i <;> simp [h]

private theorem mask_bound (p : Z → A → Prop) :
    finrank ℂ_[2] (LinearMap.range (mask E p)) ≤
      ∑ z, ∑ i, if p z i then finrank ℂ_[2] (E z i) else 0 := by
  let F (z : Z) (i : A) : Submodule ℂ_[2] (E z i) := if p z i then ⊤ else ⊥
  have h (x : LinearMap.range (mask E p)) (z : Z) (i : A) : x.val z i ∈ F z i := by
    obtain ⟨x,x,rfl⟩ := x
    change (if p z i then x z i else 0) ∈ _
    by_cases hh : p z i <;> simp [F,hh]
  let L : LinearMap.range (mask E p) →ₗ[ℂ_[2]] (∀ z i, F z i) :=
    { toFun := fun x z i => ⟨x.val z i,h x z i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := fun _ _ he =>
    Subtype.ext (funext fun z => funext fun i => congrArg Subtype.val (congrFun (congrFun he z) i))
  refine (LinearMap.finrank_le_finrank_of_injective hi).trans_eq ?_
  rw [Module.finrank_pi_fintype]
  apply sum_congr rfl
  intro z _
  rw [Module.finrank_pi_fintype]
  apply sum_congr rfl
  intro i _
  by_cases hp : p z i
  · rw [ite_eq_left hp]
    have he : F z i = ⊤ := ite_eq_left hp
    rw [he,finrank_top]
  · rw [ite_eq_right hp]
    have he : F z i = ⊥ := ite_eq_right hp
    rw [he,finrank_bot]

def score (s : A → ℤ) (z : Z) : ℤ :=
  ∑ i, s i * (finrank ℂ_[2] (E z i) : ℤ)

def side (s : A → ℤ) (z : Z) (i : A) : Prop :=
  if 0 ≤ score E s z then s i = -1 else s i = 1

omit [Fintype Z] [∀ z i, FiniteDimensional ℂ_[2] (E z i)] in
theorem side_flip (s : A → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (z : Z) {i j : A} (h : s i = -s j) : side E s z i ↔ ¬ side E s z j := by
  unfold side
  split <;> rcases hs j with he|he <;> simp [h,he]

omit [Fintype Z] [∀ z i, FiniteDimensional ℂ_[2] (E z i)] in
private theorem score_formula (s : A → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (z : Z) :
    |score E s z| = (∑ i, (finrank ℂ_[2] (E z i) : ℤ)) -
      2 * (∑ i, if side E s z i then (finrank ℂ_[2] (E z i) : ℤ) else 0) := by
  rw [mul_sum,← Finset.sum_sub_distrib]
  rcases le_total 0 (score E s z) with h|h
  · rw [abs_of_nonneg h,score]
    apply sum_congr rfl
    intro i _
    rcases hs i with he|he <;> simp [side,h,he]
    ring
  · by_cases h' : 0 ≤ score E s z
    · rw [abs_of_nonneg h',score]
      apply sum_congr rfl
      intro i _
      rcases hs i with he|he <;> simp [side,h',he]
      ring
    · rw [abs_of_nonpos h,score,← Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rcases hs i with he|he <;> simp [side,h',he]
      ring

theorem rank_bound (s : A → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (d : Module.End ℂ_[2] (Total E)) (hd : ∀ x, d (d x) = 0)
    (hp : ∀ x, d (mask E (side E s) x) + mask E (side E s) (d x) = d x)
    {N L : ℕ} (a : Fin N → Total E) (b : Fin L → Total E)
    (h : LinearMap.ker d ≤ LinearMap.range d ⊔
        (Submodule.span ℂ_[2] (Set.range a) ⊔ Submodule.span ℂ_[2] (Set.range b))) :
    (∑ z, |score E s z|) ≤ ((N+L:ℕ):ℤ) := by
  have hk := kernel_bound d a b h
  have hr := (rank_mid d (mask E (side E s)) hd hp).trans (mask_bound E _)
  let k := ∑ z, ∑ i, if side E s z i then finrank ℂ_[2] (E z i) else 0
  have he : (∑ z, |score E s z|) =
      (finrank ℂ_[2] (Total E) : ℤ) - 2 * (k : ℤ) := by
    unfold Total k
    simp only [score_formula E s hs,Module.finrank_pi_fintype,Finset.sum_sub_distrib,
      ← Finset.mul_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  change _ ≤ k at hr
  omega

end CohBound

end TgfqtLongProof.EvalSum.Affine
end
end

/- SpecDRoot -/
section
/-!
# Generalized eigenspaces of nuclear operators
-/

noncomputable section
namespace TgfqtLongProof.EvalSum.Affine

open Finset Dwork TgfqtLongProof.EvalSum.Action Narrow
open scoped Classical

variable {X Y : Type} {w : X → PosReal} {v : Y → PosReal}

abbrev RootOp {X : Type} (w : X → PosReal) :=
  WeightedC0 2 X w →L[ℂ_[2]] WeightedC0 2 X w

abbrev roots (U : RootOp w) (z : ℂ_[2]) := ⨆ n : ℕ, genEigenspace U z n

variable {U : RootOp w} {V : RootOp v} {z : ℂ_[2]}

theorem root_stability [DecidableEq X] (hu : IsNuclear U) (hz : z ≠ 0) {m : ℕ}
    {h : ℕ → ℂ_[2]} (hh : IsPadicEntire 2 h) (hne : evalEntire h z ≠ 0)
    (hdet : fredholmDet U = oneSubInvX z ^ m * PowerSeries.mk h) :
    roots U z = genEigenspace U z m := by
  obtain ⟨_,_,hs⟩ := finrank_genEigenspace_eq_vanishingOrder hu hz hh hne hdet
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup (genEigenspace U z) m)
  rcases le_total n m with h|h
  · exact genEigenspace_mono U z h
  · exact (hs n h).le

theorem rootDim_eq [DecidableEq X] (hu : IsNuclear U) (hz : z ≠ 0) {m : ℕ}
    {h : ℕ → ℂ_[2]} (hh : IsPadicEntire 2 h) (hne : evalEntire h z ≠ 0)
    (hdet : fredholmDet U = oneSubInvX z ^ m * PowerSeries.mk h) : rootDim U z = m := by
  change Module.finrank ℂ_[2] (roots U z) = _
  rw [root_stability hu hz hh hne hdet]
  exact (finrank_genEigenspace_eq_vanishingOrder hu hz hh hne hdet).2.1

theorem root_order [DecidableEq X] (hu : IsNuclear U) (hz : z ≠ 0) :
    ∃ h : ℕ → ℂ_[2], IsPadicEntire 2 h ∧ h 0 = 1 ∧ evalEntire h z ≠ 0 ∧
      fredholmDet U = oneSubInvX z ^ rootDim U z * PowerSeries.mk h := by
  obtain ⟨m,h,hh,h0,hne,hdet⟩ := exists_vanishingOrder hu.isPadicEntire_fredholmCoeff
    (fredholmCoeff_zero U) hz
  change fredholmDet U = _ at hdet
  exact ⟨h,hh,h0,hne,by rw [rootDim_eq hu hz hh hne hdet,hdet]⟩

theorem root_finite (hu : IsNuclear U) (hz : z ≠ 0) :
    FiniteDimensional ℂ_[2] (roots U z) := by
  obtain ⟨h,hh,_,hne,hdet⟩ := root_order hu hz
  rw [root_stability hu hz hh hne hdet]
  exact (finrank_genEigenspace_eq_vanishingOrder hu hz hh hne hdet).1

theorem root_stable (hu : IsNuclear U) (hz : z ≠ 0) :
    roots U z = genEigenspace U z (rootDim U z) := by
  obtain ⟨h,hh,_,hne,hdet⟩ := root_order hu hz
  exact root_stability hu hz hh hne hdet

theorem rootDim_same (hu : IsNuclear U) (hv : IsNuclear V) (hz : z ≠ 0)
    (htr : ∀ n : ℕ, 0 < n → nuclearTrace (U^n) = nuclearTrace (V^n)) :
    rootDim U z = rootDim V z := by
  obtain ⟨h,hh,_,hne,hdet⟩ := root_order hv hz
  exact rootDim_eq hu hz hh hne ((fredholmDet_eq_of_trace_pow_eq hu hv htr).trans hdet)

theorem mem_roots {x : WeightedC0 2 X w} :
    x ∈ roots U z ↔ ∃ n : ℕ, ((1 - z • U : RootOp w)^n) x = 0 := by
  rw [roots,Submodule.mem_iSup_of_directed _ (show Directed (· ≤ ·) (genEigenspace U z) by
    exact fun i j => ⟨max i j,genEigenspace_mono U z (le_max_left ..),
      genEigenspace_mono U z (le_max_right ..)⟩)]
  rfl

end TgfqtLongProof.EvalSum.Affine
end
end

/- SpecDFit -/
section
/-!
# The Fitting decomposition on a weighted coefficient space
-/

noncomputable section
namespace TgfqtLongProof.EvalSum.Affine

open Finset Dwork TgfqtLongProof.EvalSum.Action Narrow
open scoped Classical

variable {X Y : Type} {w : X → PosReal} {v : Y → PosReal}
variable {U : RootOp w} {V : RootOp v} {z : ℂ_[2]}

private theorem finite_surject (B : RootOp w)
    (hf : FiniteDimensional ℂ_[2] (LinearMap.range B.toLinearMap))
    (hi : Function.Injective (1 - B : RootOp w)) : Function.Surjective (1 - B : RootOp w) := by
  let S := LinearMap.range B.toLinearMap
  have hb (x : WeightedC0 2 X w) : B x ∈ S := ⟨x,rfl⟩
  let D := (1 - B : RootOp w)
  let a : S →ₗ[ℂ_[2]] S := D.toLinearMap.restrict fun x hx => S.sub_mem hx (hb x)
  have ha : Function.Injective a := by
    intro x y h
    exact Subtype.ext (hi (congrArg Subtype.val h))
  intro x
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp ha ⟨B x,hb x⟩
  have he : D y.val = B x := congrArg Subtype.val hy
  refine ⟨x + y.val,?_⟩
  change D (x + y.val) = x
  rw [map_add,he]
  exact sub_add_cancel x (B x)

private theorem trunc_finite (F : Finset X) (A : RootOp w) :
    FiniteDimensional ℂ_[2] (LinearMap.range ((truncProj F).comp A).toLinearMap) := by
  let S := LinearMap.range ((truncProj F).comp A).toLinearMap
  let eval : S →ₗ[ℂ_[2]] (F → ℂ_[2]) :=
    { toFun := fun x i => x.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hzero (x : S) (i : X) (hi : i ∉ F) : x.val i = 0 := by
    obtain ⟨y,hy⟩ := x.property
    rw [← hy]
    change truncProj F (A y) i = 0
    rw [truncProj_apply,ite_eq_right hi]
  apply Module.Finite.of_injective eval
  intro x y h
  apply Subtype.ext
  apply WeightedC0.ext
  intro i
  by_cases hi : i ∈ F
  · exact congrFun h ⟨i,hi⟩
  · rw [hzero x i hi,hzero y i hi]

private theorem nuc_surject (A : RootOp w) (h : IsNuclear (1 - A : RootOp w))
    (hi : Function.Injective A) : Function.Surjective A := by
  let U : RootOp w := 1 - A
  obtain ⟨F,hF⟩ := h.exists_finset_rowSup_le (show (0:ℝ) < 1/2 by norm_num)
  let B : RootOp w := (truncProj F).comp U
  have hn : ‖-(U - B)‖ < 1 := by
    rw [norm_neg]
    exact (norm_sub_truncProj_comp_le F U (by norm_num : (0:ℝ) ≤ 1/2) hF).trans_lt (by norm_num)
  obtain ⟨S,hS,_⟩ := neumann_isUnit _ hn
  have hs (x) : S x = A x + B x := by
    change S.toContinuousLinearMap x = _
    rw [hS]
    change x + -(x - A x - B x) = _
    abel
  let C := (truncProj F).comp (U.comp S.symm.toContinuousLinearMap)
  have hc (x) : (1 - C : RootOp w) x = A (S.symm x) := by
    change x - B (S.symm x) = _
    have he := hs (S.symm x)
    rw [S.apply_symm_apply] at he
    exact sub_eq_iff_eq_add.mpr he
  have hj : Function.Injective (1 - C : RootOp w) := by
    intro x y he
    rw [hc,hc] at he
    exact S.symm.injective (hi he)
  intro y
  obtain ⟨x,hx⟩ := finite_surject C (trunc_finite ..) hj y
  exact ⟨S.symm x,(hc x).symm.trans hx⟩

private theorem nuc_pow (hu : IsNuclear U) (n : ℕ) :
    IsNuclear (1 - (1 - z • U : RootOp w)^n) := by
  induction n with
  | zero => rw [pow_zero,sub_self]; exact IsNuclear.zero
  | succ n ih =>
    rw [pow_succ,mul_sub,mul_one,sub_sub_eq_add_sub,add_sub_right_comm]
    exact ih.add ((hu.smul z).comp_left _)

def shift (U : RootOp w) (z : ℂ_[2]) : RootOp w := 1 - z • U

theorem double_kernel (hu : IsNuclear U) (hz : z ≠ 0)
    (x : WeightedC0 2 X w)
    (hx : ((shift U z)^(rootDim U z)) x ∈ roots U z) : x ∈ roots U z := by
  rw [root_stable hu hz,mem_genEigenspace] at hx
  rw [mem_roots]
  refine ⟨rootDim U z + rootDim U z,?_⟩
  rw [pow_add]
  exact hx

theorem annihilate (hu : IsNuclear U) (hz : z ≠ 0)
    {n : ℕ} (hn : rootDim U z ≤ n) {x : WeightedC0 2 X w} (hx : x ∈ roots U z) :
    (shift U z ^ n) x = 0 := by
  rw [root_stable hu hz] at hx
  exact mem_genEigenspace.mp (genEigenspace_mono U z hn hx)

theorem image_zero (hu : IsNuclear U) (hz : z ≠ 0)
    {n : ℕ} (hn : rootDim U z ≤ n) {x : WeightedC0 2 X w}
    (hx : (shift U z ^ n) x ∈ roots U z) : (shift U z ^ n) x = 0 := by
  apply annihilate hu hz hn
  rw [mem_roots]
  refine ⟨rootDim U z + n,?_⟩
  rw [pow_add]
  exact annihilate hu hz le_rfl hx

private theorem fit_aux (hu : IsNuclear U) (hz : z ≠ 0)
    (n : ℕ) (hn : rootDim U z ≤ n) :
    ∃ P : RootOp w, (∀ x, P x ∈ roots U z) ∧
      ∀ x, ∃ y, x - P x = (shift U z ^ n) y := by
  let := root_finite hu hz
  obtain ⟨p,_,_,_,_,_,_,hp,hf⟩ := exists_nuclear_proj (roots U z)
  let D : RootOp w := shift U z ^ n
  let A : RootOp w := p + D - p * D
  have ha (x) : A x = p x + D x - p (D x) := rfl
  have hi : Function.Injective A := by
    have hker (x) (hx : A x = 0) : x = 0 := by
      have he : D x = p (D x) - p x := by
        rw [ha,sub_eq_zero,add_comm] at hx
        exact eq_sub_of_add_eq hx
      have hmem : D x ∈ roots U z := he.symm ▸ (roots U z).sub_mem (hp (D x)) (hp x)
      have hroot : x ∈ roots U z := mem_roots.mpr ⟨n,image_zero hu hz hn hmem⟩
      rw [ha,hf _ hroot,hf _ hmem,add_sub_cancel_right] at hx
      exact hx
    exact fun x y e => sub_eq_zero.mp (hker _ ((map_sub A x y).trans (sub_eq_zero.mpr e)))
  have ha' : IsNuclear (1 - A) := by
    have he : 1 - A = (1 - p) * (1 - D) := by unfold A; noncomm_ring
    rw [he]
    exact (nuc_pow (z:=z) hu n).comp_left _
  let S := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (nuc_surject A ha' hi))
  refine ⟨1 - D.comp S.symm.toContinuousLinearMap,fun x => ?_,fun x => ⟨S.symm x,?_⟩⟩
  · have he : p (S.symm x) + D (S.symm x) - p (D (S.symm x)) = x :=
      S.apply_symm_apply x
    change x - D (S.symm x) ∈ roots U z
    rw [← sub_add_eq_add_sub] at he
    rw [← eq_sub_of_add_eq he]
    exact (roots U z).sub_mem (hp _) (hp _)
  · exact sub_sub_cancel x (D (S.symm x))

private theorem fit_unique (hu : IsNuclear U) (hz : z ≠ 0)
    {n : ℕ} (hn : rootDim U z ≤ n) {x y : WeightedC0 2 X w}
    (hx : x ∈ roots U z) (hy : y ∈ roots U z)
    (he : ∃ a, x-y = (shift U z ^ n) a) : x = y := by
  obtain ⟨a,ha⟩ := he
  have hm := (roots U z).sub_mem hx hy
  rw [ha] at hm
  exact sub_eq_zero.mp (ha.trans (image_zero hu hz hn hm))

/-- The continuous projection along the stable range of the shifted operator. -/
def spectral (hu : IsNuclear U) (hz : z ≠ 0) : RootOp w :=
  (fit_aux hu hz (rootDim U z) le_rfl).choose

theorem spectral_mem (hu : IsNuclear U) (hz : z ≠ 0) (x : WeightedC0 2 X w) :
    spectral hu hz x ∈ roots U z :=
  (fit_aux hu hz (rootDim U z) le_rfl).choose_spec.1 x

theorem spectral_rest (hu : IsNuclear U) (hz : z ≠ 0) (x : WeightedC0 2 X w) (n : ℕ) :
    ∃ y, x - spectral hu hz x = (shift U z ^ n) y := by
  let m := rootDim U z
  obtain ⟨P,hP,hres⟩ := fit_aux hu hz (m+n) (Nat.le_add_right ..)
  obtain ⟨a,ha⟩ := hres x
  have he : spectral hu hz x = P x := by
    apply fit_unique hu hz le_rfl (spectral_mem hu hz x) (hP x)
    obtain ⟨b,hb⟩ := (fit_aux hu hz m le_rfl).choose_spec.2 x
    change x - spectral hu hz x = (shift U z ^ m) b at hb
    refine ⟨(shift U z ^ n) a - b,?_⟩
    rw [pow_add] at ha
    rw [map_sub,← hb]
    change _ = (shift U z ^ m * shift U z ^ n) a - _
    rw [← ha]
    abel
  rw [he,ha,add_comm,pow_add]
  exact ⟨(shift U z ^ m) a,rfl⟩

theorem spectral_fixed (hu : IsNuclear U) (hz : z ≠ 0) {x : WeightedC0 2 X w}
    (hx : x ∈ roots U z) : spectral hu hz x = x :=
  (fit_unique hu hz le_rfl hx (spectral_mem hu hz x)
    (spectral_rest hu hz x _)).symm

theorem shift_intertwine {g : Maps 2 w v} (h : ∀ x, g (U x) = V (g x)) (z : ℂ_[2])
    (n : ℕ) (x : WeightedC0 2 X w) :
    g ((shift U z ^ n) x) = (shift V z ^ n) (g x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change g ((shift U z ^ n) x - z • U ((shift U z ^ n) x)) =
      (shift V z ^ n) (g x) - z • V ((shift V z ^ n) (g x))
    rw [map_sub,map_smul,h,ih]

theorem map_roots {g : Maps 2 w v} (h : ∀ x, g (U x) = V (g x))
    {x : WeightedC0 2 X w} (hx : x ∈ roots U z) : g x ∈ roots V z := by
  obtain ⟨n,hn⟩ := mem_roots.mp hx
  rw [mem_roots]
  exact ⟨n,(shift_intertwine h z n x).symm.trans ((congrArg g hn).trans (map_zero g))⟩

theorem spectral_natural (hu : IsNuclear U) (hv : IsNuclear V) (hz : z ≠ 0)
    {g : Maps 2 w v} (h : ∀ x, g (U x) = V (g x)) (x : WeightedC0 2 X w) :
    g (spectral hu hz x) = spectral hv hz (g x) := by
  apply fit_unique hv hz le_rfl (map_roots h (spectral_mem hu hz x)) (spectral_mem hv hz _)
  obtain ⟨a,ha⟩ := spectral_rest hu hz x (rootDim V z)
  obtain ⟨b,hb⟩ := spectral_rest hv hz (g x) (rootDim V z)
  refine ⟨b-g a,?_⟩
  rw [map_sub,← hb,← shift_intertwine h,← ha,map_sub]
  abel

theorem spectral_orthogonal (hu : IsNuclear U) (hz : z ≠ 0) {t : ℂ_[2]} (ht : t ≠ 0)
    (hz' : z ≠ t) {x : WeightedC0 2 X w} (hx : x ∈ roots U t) :
    spectral hu hz x = 0 := by
  have hcomm (x) : spectral hu hz (U x) = U (spectral hu hz x) :=
    (spectral_natural hu hu hz (g:=U) (fun _ => rfl) x).symm
  have he (y : WeightedC0 2 X w) (hy : y ∈ roots U z) (hk : shift U t y = 0) :
      y = 0 := by
    have hty : t • U y = y := (sub_eq_zero.mp hk).symm
    have hroot : shift U z y = ((t-z)/t) • y := by
      have hU : U y = t⁻¹ • y := (inv_smul_eq_iff₀ ht).mpr hty.symm |>.symm
      change y - z • U y = _
      rw [hU,smul_smul,sub_div,div_self ht,sub_smul,one_smul,div_eq_mul_inv]
    have hp (n : ℕ) : (shift U z ^ n) y = (((t-z)/t)^n) • y := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',mul_apply_eq_comp,ih,map_smul,hroot,smul_smul,pow_succ]
    obtain ⟨n,hn⟩ := mem_roots.mp hy
    have hzero : (((t-z)/t)^n) • y = 0 := (hp n).symm.trans hn
    exact (smul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr hz'.symm) ht))
  have hkill (n : ℕ) (a : WeightedC0 2 X w) (ha : a ∈ roots U z) (hn : (shift U t ^ n) a = 0) :
      a = 0 := by
    induction n generalizing a with
    | zero => exact hn
    | succ n ih =>
      rw [pow_succ] at hn
      apply he a ha
      exact ih _ (map_roots (U:=U) (V:=U) (g:=shift U t)
        (fun y => show U y - t • U (U y) = U (y - t • U y) by rw [map_sub,map_smul]) ha) hn
  obtain ⟨n,hn⟩ := mem_roots.mp (map_roots hcomm hx)
  exact hkill n _ (spectral_mem hu hz _) hn

end TgfqtLongProof.EvalSum.Affine
end
end

/- SpecDCut -/
section
/-!
# Gluing the spectral projectors at varying radii
-/

noncomputable section
namespace TgfqtLongProof.EvalSum.Affine

open Finset Dwork TgfqtLongProof.EvalSum.Action Narrow
open scoped Classical

namespace Tower

variable {I J : Type} [Fintype I] [Fintype J]
variable {b : J → ℂ_[2]} {W : J → Index I} {c : Finset I → I → ℂ_[2]}
variable {M : ℕ → ℂ_[2]} (T : Tower b W c M)
variable {z : ℂ_[2]} (hz : z ≠ 0) (i : Finset I)

abbrev space (z : ℂ_[2]) (i : Finset I) := roots (T.F T.R le_rfl i) z

theorem space_finite (hz : z ≠ 0) : FiniteDimensional ℂ_[2] (T.space z i) :=
  root_finite (T.nuc T.R le_rfl i) hz

private theorem at_radius (x : Dagger I) :
    ∃ (l : Radius) (_ : l.r ≤ T.R.r) (v : TSeries 2 I l), toDag v = x := by
  obtain ⟨r,v,rfl⟩ := toDag_exists x
  rcases le_total r.r T.R.r with h|h
  · exact ⟨r,h,v,rfl⟩
  · exact ⟨T.R,le_rfl,includeMap 2 I h v,rfl⟩

private theorem nat_apply {r l : Radius} (hl : l.r ≤ T.R.r) (hr : r.r ≤ T.R.r)
    (h : l.r ≤ r.r) (x : TSeries 2 I r) :
    includeMap 2 I h (T.F r hr i x) = T.F l hl i (includeMap 2 I h x) :=
  DFunLike.congr_fun (T.nat l hl r hr h i).symm x

private theorem at_root (hz : z ≠ 0) {r : Radius} (hr : r.r ≤ T.R.r) (x : TSeries 2 I r)
    (hx : x ∈ roots (T.F r hr i) z) :
    ∃ y : TSeries 2 I T.R, y ∈ T.space z i ∧ toDag y = toDag x := by
  let H := roots (T.F r hr i) z
  let f : T.space z i →ₗ[ℂ_[2]] H :=
    (includeMap 2 I hr).toLinearMap.restrict
      (fun _ hy => map_roots (T.nat_apply i hr le_rfl hr) hy)
  have h₁ : FiniteDimensional ℂ_[2] (T.space z i) := T.space_finite i hz
  have h₂ : FiniteDimensional ℂ_[2] H := root_finite (T.nuc r hr i) hz
  have hd : Module.finrank ℂ_[2] (T.space z i) = Module.finrank ℂ_[2] H :=
    rootDim_same (T.nuc T.R le_rfl i) (T.nuc r hr i) hz (T.same T.R le_rfl r hr i)
  have hinj : Function.Injective f := by
    intro a b e
    have he : includeMap 2 I hr a.val = includeMap 2 I hr b.val := congrArg Subtype.val e
    exact Subtype.ext (toDag_injective (congrArg (toDag (r:=r)) he))
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj ⟨x,hx⟩
  exact ⟨y.val,y.property,congrArg toDag (congrArg Subtype.val hy)⟩

private theorem cut_exists (hz : z ≠ 0) (x : Dagger I) :
    ∃ y : TSeries 2 I T.R, y ∈ T.space z i ∧ ∀ (r : Radius) (hr : r.r ≤ T.R.r)
      (v : TSeries 2 I r), toDag v = x →
      toDag y = toDag (spectral (T.nuc r hr i) hz v) := by
  obtain ⟨l,hl,u,rfl⟩ := T.at_radius x
  obtain ⟨y,hy,he⟩ := T.at_root i hz hl _ (spectral_mem (T.nuc l hl i) hz u)
  refine ⟨y,hy,fun r hr v hv => he.trans ?_⟩
  rcases le_total l.r r.r with h|h
  · have hu : includeMap 2 I h v = u := toDag_injective hv
    rw [← hu,← spectral_natural (T.nuc r hr i) (T.nuc l hl i) hz
      (T.nat_apply i hl hr h),toDag_include]
  · have hu : includeMap 2 I h u = v := toDag_injective hv.symm
    rw [← hu,← spectral_natural (T.nuc l hl i) (T.nuc r hr i) hz
      (T.nat_apply i hr hl h),toDag_include]

private def cutVal (hz : z ≠ 0) (x : Dagger I) := (T.cut_exists i hz x).choose

private theorem cutVal_at (hz : z ≠ 0) {r : Radius} (hr : r.r ≤ T.R.r) (v : TSeries 2 I r) :
    toDag (T.cutVal i hz (toDag v)) = toDag (spectral (T.nuc r hr i) hz v) :=
  (T.cut_exists i hz (toDag v)).choose_spec.2 r hr v rfl

def cut (hz : z ≠ 0) : Dagger I →ₗ[ℂ_[2]] TSeries 2 I T.R where
  toFun := T.cutVal i hz
  map_add' x y := by
    obtain ⟨r,u,v,rfl,rfl⟩ := toDag_together x y
    obtain ⟨l,hl,u,v,hu,hv⟩ :
        ∃ (l : Radius) (_ : l.r ≤ T.R.r) (u' v' : TSeries 2 I l),
          toDag u' = toDag u ∧ toDag v' = toDag v := by
      rcases le_total r.r T.R.r with h|h
      · exact ⟨r,h,u,v,rfl,rfl⟩
      · exact ⟨T.R,le_rfl,includeMap 2 I h u,includeMap 2 I h v,rfl,rfl⟩
    apply toDag_injective
    rw [← hu,← hv,← map_add,map_add toDag (T.cutVal ..),T.cutVal_at i hz hl,
      T.cutVal_at i hz hl,T.cutVal_at i hz hl,map_add,map_add]
  map_smul' a x := by
    obtain ⟨r,hr,u,rfl⟩ := T.at_radius x
    apply toDag_injective
    rw [← map_smul,map_smul toDag _ (T.cutVal ..),T.cutVal_at i hz hr,T.cutVal_at i hz hr,
      map_smul,map_smul]
    rfl

theorem cut_mem (hz : z ≠ 0) (x : Dagger I) : T.cut i hz x ∈ T.space z i :=
  (T.cut_exists i hz x).choose_spec.1

theorem cut_at (hz : z ≠ 0) {r : Radius} (hr : r.r ≤ T.R.r) (x : TSeries 2 I r) :
    toDag (T.cut i hz (toDag x)) = toDag (spectral (T.nuc r hr i) hz x) :=
  T.cutVal_at i hz hr x

theorem cut_top (hz : z ≠ 0) (x : TSeries 2 I T.R) :
    T.cut i hz (toDag x) = spectral (T.nuc T.R le_rfl i) hz x :=
  toDag_injective (T.cut_at i hz le_rfl x)

theorem cut_fix (hz : z ≠ 0) {x : TSeries 2 I T.R} (hx : x ∈ T.space z i) :
    T.cut i hz (toDag x) = x := by
  rw [T.cut_top i hz]
  exact spectral_fixed _ hz hx

theorem cut_off (hz : z ≠ 0) {t : ℂ_[2]} (ht : t ≠ 0) (h : z ≠ t)
    {x : TSeries 2 I T.R} (hx : x ∈ T.space t i) : T.cut i hz (toDag x) = 0 := by
  rw [T.cut_top i hz]
  exact spectral_orthogonal _ hz ht h hx

theorem cut_diff (j : Finset I) (hz : z ≠ 0) (x : Dagger I) :
    T.cut i hz (dagChain b W c i j x) = chainMap T.R b W ∅ c i j (T.cut j hz x) := by
  obtain ⟨r,hr,x,rfl⟩ := T.at_radius x
  have h : ∀ v, chainMap r b W ∅ c i j (T.F r hr j v) =
      T.F r hr i (chainMap r b W ∅ c i j v) := fun v => DFunLike.congr_fun (T.comm r hr i j) v
  apply toDag_injective
  rw [dagChain_toDag,T.cut_at i hz hr,← dagChain_toDag,T.cut_at j hz hr,
      dagChain_toDag,spectral_natural (T.nuc r hr j) (T.nuc r hr i) hz h]

theorem space_diff (j : Finset I) {x : TSeries 2 I T.R} (hx : x ∈ T.space z j) :
    chainMap T.R b W ∅ c i j x ∈ T.space z i := by
  exact map_roots (g:=chainMap T.R b W ∅ c i j)
    (fun v => DFunLike.congr_fun (T.comm T.R le_rfl i j) v) hx

end Tower

end TgfqtLongProof.EvalSum.Affine
end
end

/- SpecDBlock -/
section
/-!
# The finite complex for a set of reciprocal roots
-/

noncomputable section
namespace TgfqtLongProof.EvalSum.Affine

open Finset Dwork TgfqtLongProof.EvalSum.Action Narrow
open scoped Classical

namespace Tower

variable {I J : Type} [Fintype I] [Fintype J]
variable {b : J → ℂ_[2]} {W : J → Index I} {c : Finset I → I → ℂ_[2]}
variable {M : ℕ → ℂ_[2]} (T : Tower b W c M)
variable (Z : Finset ℂ_[2]) (hz : ∀ z ∈ Z, z ≠ 0)

abbrev fibres (z : Z) (i : Finset I) := ↥(T.space z.val i)
abbrev Block := CohBound.Total (T.fibres Z)

include hz in
theorem finite_fibres (z : Z) (i : Finset I) :
    FiniteDimensional ℂ_[2] (T.fibres Z z i) :=
  T.space_finite i (hz _ z.property)

def assemble : T.Block Z →ₗ[ℂ_[2]] DaggerForm I where
  toFun x i := ∑ z : Z, toDag (x z i).val
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,Submodule.coe_add,map_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,map_smul,Finset.smul_sum,
      RingHom.id_apply]

def collect (hz : ∀ z ∈ Z, z ≠ 0) : DaggerForm I →ₗ[ℂ_[2]] T.Block Z where
  toFun x z i := ⟨T.cut i (hz _ z.property) (x i),T.cut_mem i (hz _ z.property) (x i)⟩
  map_add' x y := by
    funext z i
    exact Subtype.ext (map_add (T.cut i (hz _ z.property)) _ _)
  map_smul' a x := by
    funext z i
    exact Subtype.ext (map_smul (T.cut i (hz _ z.property)) _ _)

theorem collect_val (x : DaggerForm I) (z : Z) (i : Finset I) :
    (T.collect Z hz x z i).val = T.cut i (hz _ z.property) (x i) := rfl

theorem collect_assemble (x : T.Block Z) : T.collect Z hz (T.assemble Z x) = x := by
  funext z i
  apply Subtype.ext
  rw [collect_val]
  change T.cut i (hz _ z.property) (∑ t : Z, toDag (x t i).val) = _
  rw [map_sum,sum_eq_single z]
  · exact T.cut_fix i _ (x z i).property
  · intro t _ hne
    exact T.cut_off i _ (hz _ t.property) (fun h => hne (Subtype.ext h.symm)) (x t i).property
  · simp

def differential : Module.End ℂ_[2] (T.Block Z) where
  toFun x z i := ⟨∑ j, chainMap T.R b W ∅ c i j (x z j).val,
    Submodule.sum_mem _ fun j _ => T.space_diff i j (x z j).property⟩
  map_add' x y := by
    funext z i
    apply Subtype.ext
    simp only [Pi.add_apply,Submodule.coe_add,map_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext z i
    apply Subtype.ext
    simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply,
      Finset.smul_sum]

theorem differential_val (x : T.Block Z) (z : Z) (i : Finset I) :
    (T.differential Z x z i).val = ∑ j, chainMap T.R b W ∅ c i j (x z j).val := rfl

theorem assemble_diff (x : T.Block Z) :
    T.assemble Z (T.differential Z x) = dagDiff b W c (T.assemble Z x) := by
  funext i
  rw [dagDiff_apply]
  change (∑ z : Z, toDag (T.differential Z x z i).val) =
    ∑ j, dagChain b W c i j (∑ z : Z, toDag (x z j).val)
  simp only [map_sum,dagChain_toDag,differential_val]
  rw [sum_comm]

theorem collect_differential (x : DaggerForm I) :
    T.collect Z hz (dagDiff b W c x) = T.differential Z (T.collect Z hz x) := by
  funext z i
  apply Subtype.ext
  simp only [collect_val,dagDiff_apply,map_sum,T.cut_diff,differential_val]

include hz in
theorem differential_square (h2 : dagDiff b W c * dagDiff b W c = 0)
    (x : T.Block Z) : T.differential Z (T.differential Z x) = 0 := by
  have he := T.collect_assemble Z hz (T.differential Z (T.differential Z x))
  rw [assemble_diff,assemble_diff,← mul_apply_eq_comp,h2,LinearMap.zero_apply,map_zero] at he
  exact he.symm

def signIndex (i : Finset I) : ℤ := (-1)^i.card

omit [Fintype I] in
theorem signIndex_cases (i : Finset I) : signIndex i = 1 ∨ signIndex i = -1 := by
  rcases Nat.even_or_odd i.card with h|h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

theorem differential_flip (x : T.Block Z) :
    let p := CohBound.side (T.fibres Z) signIndex
    T.differential Z (CohBound.mask (T.fibres Z) p x) +
      CohBound.mask (T.fibres Z) p (T.differential Z x) = T.differential Z x := by
  intro p
  funext z i
  apply Subtype.ext
  have hm (x : T.Block Z) (i : Finset I) :
      (CohBound.mask (T.fibres Z) p x z i).val = if p z i then (x z i).val else 0 := by
    change (if p z i then x z i else 0).val = _
    split <;> rfl
  simp only [Pi.add_apply,Submodule.coe_add,differential_val,hm]
  by_cases h : p z i
  · rw [ite_eq_left h,add_eq_right]
    refine sum_eq_zero fun j _ => ?_
    rcases degree (b:=b) (W:=W) (T:=∅) (c:=c) (r:=T.R) i j with he|he
    · rw [he]
      rfl
    · have hs : signIndex i = - signIndex j := by rw [signIndex,he,pow_succ']; simp [signIndex]
      have hj := (CohBound.side_flip (T.fibres Z) signIndex signIndex_cases z hs).mp h
      rw [ite_eq_right hj,map_zero]
  · rw [ite_eq_right h,add_zero]
    refine sum_congr rfl fun j _ => ?_
    rcases degree (b:=b) (W:=W) (T:=∅) (c:=c) (r:=T.R) i j with he|he
    · rw [he]
      rfl
    · have hs : signIndex i = - signIndex j := by rw [signIndex,he,pow_succ']; simp [signIndex]
      have hj : p z j := by
        by_contra hh
        exact h ((CohBound.side_flip (T.fibres Z) signIndex signIndex_cases z hs).mpr hh)
      rw [ite_eq_left hj]

end Tower

end TgfqtLongProof.EvalSum.Affine
end
end

/- SpecDRank -/
section
/-!
# Bounding the signed Fredholm multiplicities by the two cohomology bounds
-/

noncomputable section
namespace TgfqtLongProof.EvalSum.Affine

open Finset Dwork TgfqtLongProof.EvalSum.Action Narrow
open scoped Classical

namespace Tower

variable {I J : Type} [Fintype I] [Fintype J]
variable {b : J → ℂ_[2]} {W : J → Index I} {c : Finset I → I → ℂ_[2]}
variable {M : ℕ → ℂ_[2]} (T : Tower b W c M)
variable (Z : Finset ℂ_[2]) (hz : ∀ z ∈ Z, z ≠ 0)

/-- An arbitrary coefficient array in the top exterior degree. -/
def topForm {r : Radius} : TSeries 2 I r →ₗ[ℂ_[2]] DaggerForm I where
  toFun x S := if S = univ then toDag x else 0
  map_add' x y := by funext S; by_cases h : S = univ <;> simp [h]
  map_smul' a x := by funext S; by_cases h : S = univ <;> simp [h]

theorem top_closed {x : DaggerForm I} (h : ∀ S, S ≠ univ → x S = 0) :
    dagDiff b W c x = 0 := by
  funext i
  rw [dagDiff_apply]
  apply sum_eq_zero
  intro j _
  by_cases hj : j = univ
  · subst j
    obtain ⟨r,v,hv⟩ := toDag_exists (x univ)
    have hd : chainMap r b W ∅ c i univ = 0 := by
      apply (degree i univ).resolve_right
      have hcard := card_le_univ i
      rw [card_univ]
      omega
    rw [← hv,dagChain_toDag,hd,zero_apply,map_zero]
  · rw [h j hj,map_zero]

theorem top_finite {r : Radius} (i : Index I) (a : ℂ_[2]) :
    topForm (r:=r) (WeightedC0.single i a) ∈ high I := by
  refine ⟨fun S h => ite_eq_right h,(Set.finite_singleton i).subset ?_⟩
  intro j hj
  by_contra h
  apply hj
  have hji : j ≠ i := h
  change (if (univ : Finset I) = univ then
    toDag (WeightedC0.single (w:=rad 2 r) i a) else 0).val j = 0
  rw [ite_eq_left rfl]
  change WeightedC0.single (w:=rad 2 r) i a j = 0
  simp [hji]

private theorem collect_top_continuous :
    Continuous ((T.collect Z hz).comp (topForm (I:=I) (r:=T.R))) := by
  apply continuous_pi
  intro z
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  change Continuous (fun v : TSeries 2 I T.R =>
    T.cut i (hz _ z.property) (if i = univ then toDag v else 0))
  by_cases hi : i = univ
  · simp only [ite_eq_left hi,T.cut_top]
    exact ContinuousLinearMap.continuous _
  · simp only [ite_eq_right hi,map_zero]
    exact continuous_const

theorem collect_top_finite (x : TSeries 2 I T.R) :
    T.collect Z hz (topForm x) ∈ Submodule.map (T.collect Z hz) (high I) := by
  let := T.finite_fibres Z hz
  let M := Submodule.map (T.collect Z hz) (high I)
  let L := (T.collect Z hz).comp (topForm (I:=I) (r:=T.R))
  have ht : HasSum (fun i => L (WeightedC0.single i (x i))) (L x) :=
    (WeightedC0.hasSum_single x).map L (T.collect_top_continuous Z hz)
  have hfinite : FiniteDimensional ℂ_[2] (T.Block Z) := by
    unfold Block CohBound.Total
    infer_instance
  have hf : FiniteDimensional ℂ_[2] M := FiniteDimensional.finiteDimensional_submodule M
  apply M.isClosed_of_finiteDimensional.mem_of_tendsto ht
  exact Filter.Eventually.of_forall fun F => M.sum_mem fun i _ =>
    ⟨topForm (r:=T.R) (WeightedC0.single i (x i)),top_finite _ _,rfl⟩

theorem collect_split {x : T.Block Z} (hx : T.differential Z x = 0) :
    ∃ a ∈ high I, ∃ b' ∈ low I, dagDiff b W c a = 0 ∧ dagDiff b W c b' = 0 ∧
      T.collect Z hz a + T.collect Z hz b' = x := by
  let y : TSeries 2 I T.R := ∑ z : Z, (x z univ).val
  obtain ⟨a,ha,he⟩ := T.collect_top_finite Z hz y
  refine ⟨a,ha,T.assemble Z x - topForm y,?_,top_closed ha.1,?_,?_⟩
  · change (∑ z : Z, toDag (x z univ).val) -
      (if (univ : Finset I) = univ then toDag y else 0) = 0
    rw [ite_eq_left rfl,← map_sum,sub_self]
  · rw [map_sub,← T.assemble_diff,hx,map_zero,top_closed (x:=topForm y) (fun _ h => ite_eq_right h),
      sub_zero]
  · rw [map_sub,T.collect_assemble,he,add_sub_cancel]

private theorem span_map {N : ℕ} {a : Fin N → DaggerForm I} {x : DaggerForm I}
    (hx : x ∈ Submodule.span ℂ_[2] (Set.range a)) :
    T.collect Z hz x ∈ Submodule.span ℂ_[2] (Set.range (T.collect Z hz ∘ a)) := by
  rw [Set.range_comp,← Submodule.map_span]
  exact ⟨x,hx,rfl⟩

theorem rankBound {Ntop Nlow : ℕ} (h2 : dagDiff b W c * dagDiff b W c = 0)
    (hh : CohBound (dagDiff b W c) (high I) Ntop)
    (hl : CohBound (dagDiff b W c) (low I) Nlow)
    (Z : Finset ℂ_[2]) (hz : ∀ z ∈ Z, z ≠ 0) :
    (∑ z ∈ Z, |∑ S : Finset I, (-1:ℤ)^S.card *
        (rootDim (T.F T.R le_rfl S) z : ℤ)|) ≤ ((Ntop+Nlow:ℕ):ℤ) := by
  obtain ⟨a,ha⟩ := hh
  obtain ⟨u,hu⟩ := hl
  let := T.finite_fibres Z hz
  rw [Finset.sum_subtype Z (p:=fun z => z ∈ Z) (fun _ => Iff.rfl)]
  apply CohBound.rank_bound (T.fibres Z) signIndex signIndex_cases (T.differential Z)
    (T.differential_square Z hz h2) (T.differential_flip Z)
    (T.collect Z hz ∘ a) (T.collect Z hz ∘ u)
  intro x hx
  obtain ⟨y,hy,t,ht,hdy,hdt,he⟩ := T.collect_split Z hz (x:=x) hx
  obtain ⟨r,hr⟩ := ha y hy hdy
  obtain ⟨s,hs⟩ := hu t ht hdt
  refine Submodule.mem_sup.mpr ⟨T.differential Z (T.collect Z hz (r+s)),
    ⟨T.collect Z hz (r+s),rfl⟩,T.collect Z hz (y-dagDiff b W c r) +
      T.collect Z hz (t-dagDiff b W c s),Submodule.mem_sup.mpr
        ⟨_,T.span_map Z hz hr,_,T.span_map Z hz hs,rfl⟩,?_⟩
  rw [← T.collect_differential,map_add,map_add,map_sub,map_sub,← he]
  abel

end Tower

end TgfqtLongProof.EvalSum.Affine
end
end
