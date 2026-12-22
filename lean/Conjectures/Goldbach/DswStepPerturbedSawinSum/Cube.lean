import Conjectures.Goldbach.DswStepPerturbedSawinSum.Powers
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Transitions
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Cartier

/- NuclearCube -/
section
open Dwork Finset Equiv Fruit.Rank.Tate
open Fruit.Fiber.Koszul (parity parity_insert)
open Fruit.Digits (send send_card mem_send send_mul)
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type}

abbrev Face (J : Type) (t : ℕ) := {I : Finset J // I.card = t}

abbrev Slice (J : Type) (b : Bool) (t : ℕ) :=
  {u : J × Face J t // if b then u.1 ∈ u.2.val else u.1 ∉ u.2.val}

abbrev Whole (J : Type) (X : ℕ → Type) (t : ℕ) := Face J t × X t

abbrev Marked (J : Type) (X : ℕ → Type) (b : Bool) (t : ℕ) := Slice J b t × X t

abbrev Op (p : ℕ) [Fact p.Prime] (X : ℕ → Type) (t : ℕ) :=
  Ball p (X t) →L[ℂ_[p]] Ball p (X t)

/- Signs of the column permutation belong to T. The Koszul sign of
   deleting a column is inserted here once, on the target face. -/
structure Data (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] [LinearOrder J]
    (X : ℕ → Type) where
  π : Perm J
  D : ∀ t, J → Ball p (X (t+1)) →L[ℂ_[p]] Ball p (X t)
  T : ∀ t, Finset J → Op p X t
  proj : ∀ t, Op p X t
  nuclear : ∀ t (I : Finset J), I.card = t → IsNuclear (T t I)
  square : ∀ t i j x, D t i (D (t+1) j x) = D t j (D (t+1) i x)
  chain : ∀ t (I : Finset J), I.card = t → ∀ i ∉ I, ∀ x,
    T t I (parity ℂ_[p] i I • D t i x) =
      parity ℂ_[p] (π i) (send π I) • D t (π i) (T (t+1) (insert i I) x)
  idem : ∀ t x, proj t (proj t x) = proj t x
  proj_op : ∀ t (I : Finset J), I.card = t →
    ∀ x, proj t (T t I x) = T t I (proj t x)
  proj_d : ∀ t i x, proj t (D t i x) = D t i (proj (t+1) x)

namespace Data
variable (C : Data p J X)

def iterate (t : ℕ) (I : Finset J) : ℕ → Op p X t
  | 0 => 1
  | k+1 => (C.T t (send (C.π^k) I)).comp (iterate t I k)

def term (t k : ℕ) :=
  ∑ I ∈ univ.filter (fun I : Finset J => I.card = t ∧ send (C.π^k) I = I),
    nuclearTrace ((C.proj t).comp (C.iterate t I k))

def alternating (k : ℕ) :=
  ∑ t ∈ range (Fintype.card J + 1), (-1 : ℂ_[p])^t * C.term t k

end Data


namespace Flat

variable {I A B : Type}

private lemma prod_inj (i : I) : Function.Injective (Prod.mk i : A → I × A) :=
  fun _ _ h => congrArg Prod.snd h

def get (i : I) : Ball p (I × A) →L[ℂ_[p]] Ball p A :=
  let L : Ball p (I × A) →ₗ[ℂ_[p]] Ball p A :=
    ⟨⟨fun x => ⟨fun a => x (i,a),x.tendsto_zero.comp (prod_inj i).tendsto_cofinite⟩,
      fun _ _ => rfl⟩,fun _ _ => rfl⟩
  L.mkContinuous 1 fun x => by
    rw [one_mul]
    apply (WeightedC0.norm_le_iff (norm_nonneg _)).mpr
    intro a
    exact WeightedC0.term_le_norm x (i,a)

def put (i : I) : Ball p A →L[ℂ_[p]] Ball p (I × A) :=
  Raw.along p (Prod.mk i)

lemma get_apply (i : I) (x : Ball p (I × A)) (a : A) : get i x a = x (i,a) := rfl

lemma get_put (i : I) (x : Ball p A) : get i (put i x) = x :=
  WeightedC0.ext fun a => Raw.along_coord (prod_inj i) x a

lemma get_other {i j : I} (h : i ≠ j) (x : Ball p A) : get i (put j x) = 0 := by
  apply WeightedC0.ext
  intro a
  exact Raw.along_miss (Prod.mk j) (i := (i,a))
    (by rintro ⟨_,he⟩; exact h (congrArg Prod.fst he).symm) x

lemma ext {x y : Ball p (I × A)} (he : ∀ i, get i x = get i y) : x = y := by
  apply WeightedC0.ext
  rintro ⟨i,a⟩
  exact DFunLike.congr_fun (he i) a

variable [Fintype I]

def join (x : I → Ball p A) : Ball p (I × A) := ∑ i, put i (x i)

lemma get_join (x : I → Ball p A) (i : I) : get i (join x) = x i := by
  rw [join,map_sum,sum_eq_single_of_mem i (mem_univ _)]
  · exact get_put i _
  · exact fun j _ hj => get_other hj.symm _

lemma expand (x : Ball p (I × A)) : ∑ i, put i (get i x) = x :=
  ext fun i => get_join (fun j => get j x) i

def coords : Ball p (I × A) ≃ₗ[ℂ_[p]] (I → Ball p A) := by
  let l : Ball p (I × A) →ₗ[ℂ_[p]] (I → Ball p A) :=
    LinearMap.pi fun i => (get i).toLinearMap
  exact LinearEquiv.ofBijective l
    ⟨fun _ _ h => ext (congrFun h),fun x => ⟨join x,funext (get_join x)⟩⟩

def build (f : I → Ball p B →L[ℂ_[p]] Ball p A) : Ball p B →L[ℂ_[p]] Ball p (I × A) :=
  ∑ i, (put i).comp (f i)

lemma get_build (f : I → Ball p B →L[ℂ_[p]] Ball p A) (i : I) (x : Ball p B) :
    get i (build f x) = f i x := by
  rw [build,sum_apply]
  exact get_join (fun j => f j x) i

variable (π : Perm I) (T : I → Ball p A →L[ℂ_[p]] Ball p A)

def permute : Ball p (I × A) →L[ℂ_[p]] Ball p (I × A) :=
  ∑ i, (put (π i)).comp ((T i).comp (get i))

theorem nuclear (h : ∀ i, IsNuclear (T i)) : IsNuclear (permute π T) :=
  sum_nuclear _ _ fun i => ((h i).comp_right _).comp_left _

lemma get_permute (i : I) (x : Ball p (I × A)) :
    get (π i) (permute π T x) = T i (get i x) := by
  rw [permute,sum_apply,map_sum,sum_eq_single_of_mem i (mem_univ _)]
  · exact get_put (π i) _
  · exact fun j _ hj => get_other (π.injective.ne hj.symm) _

lemma permute_put (i : I) (x : Ball p A) :
    permute π T (put i x) = put (π i) (T i x) := by
  rw [permute,sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · simp only [ContinuousLinearMap.comp_apply,get_put]
  · intro j _ hj
    simp only [ContinuousLinearMap.comp_apply,get_other hj,map_zero]

def across (P : Ball p A →L[ℂ_[p]] Ball p A) :
    Ball p (I × A) →L[ℂ_[p]] Ball p (I × A) :=
  permute (Equiv.refl I) (fun _ => P)

lemma get_across (P : Ball p A →L[ℂ_[p]] Ball p A)
    (i : I) (x : Ball p (I × A)) : get i (across P x) = P (get i x) :=
  get_permute (Equiv.refl I) (fun _ => P) i x

lemma across_put (P : Ball p A →L[ℂ_[p]] Ball p A)
    (i : I) (x : Ball p A) : across P (put i x) = put i (P x) :=
  permute_put (Equiv.refl I) (fun _ => P) i x

abbrev projected (P : Ball p A →L[ℂ_[p]] Ball p A) (h : ∀ i, IsNuclear (T i))
    (hi : ∀ x, P (P x) = P x) (hc : ∀ i x, P (T i x) = T i (P x)) :
    Projected p where
  raw := ⟨_,_,permute π T,nuclear π T h⟩
  proj := across P
  idem x := by
    apply ext
    intro i
    rw [get_across,get_across,hi]
  comm x := by
    apply ext
    intro j
    obtain ⟨i,rfl⟩ := π.surjective j
    change get (π i) (across P (permute π T x)) = get (π i) (permute π T (across P x))
    rw [get_across,get_permute,get_permute,get_across,hc]

theorem trace (U : Ball p (I × A) →L[ℂ_[p]] Ball p (I × A)) (h : IsNuclear U) :
    nuclearTrace U = ∑ i : I, nuclearTrace (((get i).comp U).comp (put i)) := by
  let g (i : I) := (put i).comp ((get i).comp U)
  have hg (i : I) : IsNuclear (g i) := (h.comp_left _).comp_left _
  have he : ∑ i, g i = U := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    exact expand (U x)
  calc
    _ = nuclearTrace (∑ i, g i) := congrArg _ he.symm
    _ = _ := by
      rw [trace_sum univ g hg]
      exact sum_congr rfl fun i _ =>
        (nuclearTrace_comp_comm (h.comp_left (get i)) (put i)).symm

end Flat

def facePerm (π : Perm J) (t : ℕ) : Perm (Face J t) where
  toFun I := ⟨send π I.val,(send_card _ _).trans I.property⟩
  invFun I := ⟨send π.symm I.val,(send_card _ _).trans I.property⟩
  left_inv I := by
    apply Subtype.ext
    change send π.symm (send π I.val) = I.val
    ext j
    obtain ⟨i,rfl⟩ := π.symm.surjective j
    rw [mem_send]
    obtain ⟨u,rfl⟩ := π.surjective i
    rw [mem_send,π.symm_apply_apply]
  right_inv I := by
    apply Subtype.ext
    change send π (send π.symm I.val) = I.val
    ext j
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [mem_send]
    obtain ⟨u,rfl⟩ := π.symm.surjective i
    rw [mem_send,π.apply_symm_apply]

def slicePerm (π : Perm J) (b : Bool) (t : ℕ) : Perm (Slice J b t) :=
  (Equiv.prodCongr π (facePerm π t)).subtypeEquiv (by
    rintro ⟨j,I⟩
    change (if b then j ∈ I.val else j ∉ I.val) ↔
      (if b then π j ∈ send π I.val else π j ∉ send π I.val)
    rw [mem_send])

namespace Data

variable (C : Data p J X)

abbrev fullStage (t : ℕ) : Projected p :=
  Flat.projected (facePerm C.π t) (fun I => C.T t I.val) (C.proj t)
    (fun I => C.nuclear _ _ I.property) (C.idem t) (fun I => C.proj_op _ _ I.property)

abbrev cutStage (b : Bool) (t : ℕ) : Projected p :=
  Flat.projected (slicePerm C.π b t) (fun u => C.T t u.val.2.val) (C.proj t)
    (fun u => C.nuclear _ _ u.val.2.property) (C.idem t)
    (fun u => C.proj_op _ _ u.val.2.property)

end Data


section Differential

open Flat

variable {t : ℕ}

def above (I : Face J t) (i : J) (hi : i ∉ I.val) : Face J (t+1) :=
  ⟨insert i I.val,by rw [card_insert_of_notMem hi,I.property]⟩

omit [Fintype J] in
lemma above_val (I : Face J t) (i : J) (hi : i ∉ I.val) :
    (above I i hi).val = insert i I.val := rfl

omit [Fintype J] [LinearOrder J] in
lemma face_val (π : Perm J) (I : Face J t) : (facePerm π t I).val = send π I.val := rfl

omit [Fintype J] in
lemma face_insert (π : Perm J) (I : Face J t) (i : J) (hi : i ∉ I.val)
    (h : π i ∉ (facePerm π t I).val) :
    above (facePerm π t I) (π i) h = facePerm π (t+1) (above I i hi) := by
  apply Subtype.ext
  rw [above_val,face_val,face_val,above_val,send,send,map_insert]
  rfl

namespace Data
variable (C : Data p J X)

def edge (I : Face J t) (i : J) :
    Ball p (Whole J X (t+1)) →L[ℂ_[p]] Ball p (X t) :=
  if hi : i ∉ I.val then
    parity ℂ_[p] i I.val • (C.D t i).comp (get (above I i hi))
  else 0

lemma edge_in (I : Face J t) (i : J) (hi : i ∈ I.val) (x : Ball p (Whole J X (t+1))) :
    C.edge I i x = 0 := by
  rw [edge,dite_eq_right (not_not.mpr hi),zero_apply]

lemma edge_out (I : Face J t) (i : J) (hi : i ∉ I.val) (x : Ball p (Whole J X (t+1))) :
    C.edge I i x = parity ℂ_[p] i I.val • C.D t i (get (above I i hi) x) := by
  rw [edge,dite_eq_left hi,smul_apply,ContinuousLinearMap.comp_apply]

def lower (t : ℕ) :
    Ball p (Whole J X (t+1)) →L[ℂ_[p]] Ball p (Whole J X t) :=
  build fun I => ∑ i, C.edge I i

lemma lower_apply (I : Face J t) (x : Ball p (Whole J X (t+1))) :
    get I (C.lower t x) = ∑ i, C.edge I i x := by
  rw [lower,get_build,sum_apply]

def path (I : Face J t) (i j : J) (x : Ball p (Whole J X (t+2))) : Ball p (X t) :=
  if hi : i ∉ I.val then
    parity ℂ_[p] i I.val • C.D t i (C.edge (above I i hi) j x)
  else 0

lemma path_in (I : Face J t) {i j : J} (hi : i ∈ I.val)
    (x : Ball p (Whole J X (t+2))) : C.path I i j x = 0 := by
  rw [path,dite_eq_right (not_not.mpr hi)]

lemma path_second (I : Face J t) {i j : J} (hj : j ∈ insert i I.val)
    (x : Ball p (Whole J X (t+2))) : C.path I i j x = 0 := by
  rw [path]
  split
  · rename_i hi
    rw [edge_in _ _ _ (show j ∈ (above I i hi).val from hj),map_zero,smul_zero]
  · rfl

lemma path_sum (I : Face J t) (i : J) (x : Ball p (Whole J X (t+2))) :
    C.edge I i (C.lower (t+1) x) = ∑ j, C.path I i j x := by
  by_cases hi : i ∈ I.val
  · rw [edge_in _ _ _ hi]
    exact (sum_eq_zero fun _ _ => C.path_in I hi x).symm
  rw [edge_out _ _ _ hi,lower_apply,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [path,dite_eq_left hi]

set_option maxHeartbeats 500000 in
lemma path_pair (I : Face J t) (i j : J) (x : Ball p (Whole J X (t+2))) :
    C.path I i j x + C.path I j i x = 0 := by
  by_cases hi : i ∈ I.val
  · rw [C.path_in I hi,C.path_second I (mem_insert_of_mem hi),zero_add]
  by_cases hj : j ∈ I.val
  · rw [C.path_second I (mem_insert_of_mem hj),C.path_in I hj,zero_add]
  by_cases hij : i = j
  · subst j
    rw [C.path_second I (mem_insert_self _ _),zero_add]
  have hji : j ∉ (above I i hi).val := by simp [above_val,Ne.symm hij,hj]
  have hij' : i ∉ (above I j hj).val := by simp [above_val,hij,hi]
  have hsame : above (above I i hi) j hji = above (above I j hj) i hij' :=
    Subtype.ext (Finset.insert_comm j i I.val)
  rw [path,dite_eq_left hi,path,dite_eq_left hj,C.edge_out _ _ hji,C.edge_out _ _ hij',
    hsame,map_smul,map_smul,C.square t i j,smul_smul,smul_smul,← add_smul,
    above_val,above_val,parity_insert _ _ hi,parity_insert _ _ hj]
  have hz : parity ℂ_[p] i I.val *
      ((if i < j then -1 else 1 : ℂ_[p]) * parity ℂ_[p] j I.val) +
      parity ℂ_[p] j I.val *
      ((if j < i then -1 else 1 : ℂ_[p]) * parity ℂ_[p] i I.val) = 0 := by
    rcases lt_or_gt_of_ne hij with h|h
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]
      ring
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]
      ring
  rw [hz,zero_smul]

theorem lower_square (t : ℕ) (x : Ball p (Whole J X (t+2))) :
    C.lower t (C.lower (t+1) x) = 0 := by
  apply Flat.ext
  intro I
  rw [map_zero,lower_apply]
  simp_rw [C.path_sum]
  let y := ∑ i, ∑ j, C.path I i j x
  have h : (2:ℂ_[p]) • y = 0 := by
    rw [two_smul]
    unfold y
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_eq_zero fun j _ => C.path_pair I i j x
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

abbrev fullOp (t : ℕ) : Ball p (Whole J X t) →L[ℂ_[p]] Ball p (Whole J X t) :=
  (C.fullStage t).raw.op

abbrev fullProj (t : ℕ) : Ball p (Whole J X t) →L[ℂ_[p]] Ball p (Whole J X t) :=
  (C.fullStage t).proj

lemma move (I : Face J t) (x : Ball p (Whole J X t)) :
    get (facePerm C.π t I) (C.fullOp t x) = C.T t I.val (get I x) :=
  get_permute (facePerm C.π t) (fun a => C.T t a.val) I x

lemma project (I : Face J t) (x : Ball p (Whole J X t)) :
    get I (C.fullProj t x) = C.proj t (get I x) := get_across _ _ _

theorem lower_op (t : ℕ) (x : Ball p (Whole J X (t+1))) :
    C.lower t (C.fullOp (t+1) x) = C.fullOp t (C.lower t x) := by
  apply Flat.ext
  intro M
  obtain ⟨I,rfl⟩ := (facePerm C.π t).surjective M
  rw [C.move,lower_apply,lower_apply,map_sum,← Equiv.sum_comp C.π]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I.val
  · have hi' : C.π i ∈ (facePerm C.π t I).val := (mem_send _ _ _).mpr hi
    rw [C.edge_in _ _ hi',C.edge_in _ _ hi,map_zero]
  have hi' : C.π i ∉ (facePerm C.π t I).val := (mem_send _ _ _).not.mpr hi
  rw [C.edge_out _ _ hi',C.edge_out _ _ hi,face_insert _ _ _ hi,C.move,
    C.chain t I.val I.property i hi,face_val,above_val]

theorem lower_proj (t : ℕ) (x : Ball p (Whole J X (t+1))) :
    C.fullProj t (C.lower t x) = C.lower t (C.fullProj (t+1) x) := by
  apply Flat.ext
  intro I
  rw [project,lower_apply,lower_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I.val
  · rw [C.edge_in _ _ hi,C.edge_in _ _ hi,map_zero]
  rw [C.edge_out _ _ hi,C.edge_out _ _ hi,map_smul,proj_d,project]

end Data
end Differential

end Fruit.Nuclear.Cube
end
end

/- NuclearCubeSlice -/
section
open Dwork Finset Equiv Fruit.Rank.Tate
open Fruit.Digits (send mem_send)
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube

open Flat

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {t : ℕ} {b : Bool}

def matchesSide (b : Bool) (j : J) (I : Face J t) : Prop :=
  if b then j ∈ I.val else j ∉ I.val

omit [Fintype J] [LinearOrder J] in
lemma matches_move (π : Perm J) (b : Bool) (j : J) (I : Face J t) :
    matchesSide b (π j) (facePerm π t I) ↔ matchesSide b j I := by
  unfold matchesSide
  rw [face_val,mem_send]

def spread (b : Bool) (j : J) :
    Ball p (Marked J X b t) →L[ℂ_[p]] Ball p (Whole J X t) :=
  build fun I => if h : matchesSide b j I then get (⟨(j,I),h⟩ : Slice J b t) else 0

omit [LinearOrder J] in
lemma spread_on {j : J} {I : Face J t} (h : matchesSide b j I) (x : Ball p (Marked J X b t)) :
    get I (spread b j x) = get (⟨(j,I),h⟩ : Slice J b t) x := by
  rw [spread,get_build,dite_eq_left h]

omit [LinearOrder J] in
lemma spread_off {j : J} {I : Face J t} (h : ¬ matchesSide b j I)
    (x : Ball p (Marked J X b t)) : get I (spread b j x) = 0 := by
  rw [spread,get_build,dite_eq_right h,zero_apply]

omit [LinearOrder J] in
theorem spread_ext {x y : Ball p (Marked J X b t)}
    (h : ∀ j, spread b j x = spread b j y) : x = y := by
  apply Flat.ext
  rintro ⟨⟨j,I⟩,hi⟩
  have hh := congrArg (get I) (h j)
  rwa [spread_on (show matchesSide b j I from hi),spread_on (show matchesSide b j I from hi)] at hh

def collect (b : Bool) : (J → Ball p (Whole J X t)) →ₗ[ℂ_[p]] Ball p (Marked J X b t) :=
  Flat.coords.symm.toLinearMap.comp (LinearMap.pi fun u =>
    (get u.val.2).toLinearMap.comp (LinearMap.proj u.val.1))

lemma get_collect (u : Slice J b t) (x : J → Ball p (Whole J X t)) :
    get u (collect b x) = get u.val.2 (x u.val.1) := by
  let y (v : Slice J b t) := get v.val.2 (x v.val.1)
  exact congrFun ((Flat.coords (I := Slice J b t)).apply_symm_apply y) u

lemma spread_collect {j : J} {I : Face J t} (h : matchesSide b j I)
    (x : J → Ball p (Whole J X t)) : get I (spread b j (collect b x)) = get I (x j) := by
  rw [spread_on h,get_collect]

lemma collect_spread (b : Bool) (x : Ball p (Marked J X b t)) :
    collect b (fun j => spread b j x) = x := by
  apply Flat.ext
  rintro ⟨⟨j,I⟩,hi⟩
  rw [get_collect]
  exact spread_on (show matchesSide b j I from hi) x

lemma spread_sum (x : J → Ball p (Whole J X t)) (j : J) :
    spread false j (collect false x) + spread true j (collect true x) = x j := by
  apply Flat.ext
  intro I
  rw [map_add]
  by_cases hj : j ∈ I.val
  · rw [spread_off (show ¬matchesSide false j I from not_not.mpr hj),
      spread_collect (show matchesSide true j I from hj),zero_add]
  rw [spread_off (show ¬matchesSide true j I from hj),
    spread_collect (show matchesSide false j I from hj),add_zero]

def splitLevel (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] [LinearOrder J]
    (X : ℕ → Type) (t : ℕ) :
    (Ball p (Marked J X false t) × Ball p (Marked J X true t)) ≃ₗ[ℂ_[p]]
      (J → Ball p (Whole J X t)) := by
  let f := (collect (p := p) (J := J) (X := X) (t := t) false).prod (collect true)
  refine (LinearEquiv.ofBijective f ⟨?_,?_⟩).symm
  · intro x y h
    have hl : collect false x = collect false y := congrArg Prod.fst h
    have hr : collect true x = collect true y := congrArg Prod.snd h
    funext j
    exact (spread_sum x j).symm.trans (by rw [hl,hr,spread_sum])
  · rintro ⟨x,y⟩
    refine ⟨fun j => spread false j x + spread true j y,?_⟩
    apply Prod.ext
    · change collect false (fun j => spread false j x + spread true j y) = x
      apply Flat.ext
      rintro ⟨⟨j,I⟩,h⟩
      have hi : j ∉ I.val := h
      rw [get_collect]
      change get I (spread false j x + spread true j y) = _
      rw [map_add,spread_on (show matchesSide false j I from hi),
        spread_off (show ¬matchesSide true j I from hi),add_zero]
    · change collect true (fun j => spread false j x + spread true j y) = y
      apply Flat.ext
      rintro ⟨⟨j,I⟩,h⟩
      have hi : j ∈ I.val := h
      rw [get_collect]
      change get I (spread false j x + spread true j y) = _
      rw [map_add,spread_off (show ¬matchesSide false j I from not_not.mpr hi),
        spread_on (show matchesSide true j I from hi),zero_add]

lemma split_left (x : Ball p (Marked J X false t)) (j : J) :
    splitLevel p J X t (x,0) j = spread false j x := by
  let v := splitLevel p J X t (x,0)
  have he : (collect false v,collect true v) = (x,0) :=
    (splitLevel p J X t).symm_apply_apply _
  have hl : collect false v = x := congrArg Prod.fst he
  have hr : collect true v = 0 := congrArg Prod.snd he
  have h := spread_sum v j
  rw [hl,hr,map_zero,add_zero] at h
  exact h.symm

lemma split_right (x : J → Ball p (Whole J X t)) :
    ((splitLevel p J X t).symm x).2 = collect true x := rfl

namespace Data

variable (C : Data p J X)

abbrev cutOp (b : Bool) (t : ℕ) : Ball p (Marked J X b t) →L[ℂ_[p]] Ball p (Marked J X b t) :=
  (C.cutStage b t).raw.op

abbrev cutProj (b : Bool) (t : ℕ) : Ball p (Marked J X b t) →L[ℂ_[p]] Ball p (Marked J X b t) :=
  (C.cutStage b t).proj

lemma cut_move (u : Slice J b t) (x : Ball p (Marked J X b t)) :
    get (slicePerm C.π b t u) (C.cutOp b t x) = C.T t u.val.2.val (get u x) :=
  get_permute (slicePerm C.π b t) (fun a => C.T t a.val.2.val) u x

lemma cut_project (u : Slice J b t) (x : Ball p (Marked J X b t)) :
    get u (C.cutProj b t x) = C.proj t (get u x) := get_across _ _ _

lemma spread_op (x : Ball p (Marked J X b t)) (j : J) :
    spread b (C.π j) (C.cutOp b t x) = C.fullOp t (spread b j x) := by
  apply Flat.ext
  intro I
  obtain ⟨I,rfl⟩ := (facePerm C.π t).surjective I
  rw [C.move]
  by_cases hi : matchesSide b j I
  · rw [spread_on ((matches_move C.π b j I).mpr hi),spread_on hi]
    exact C.cut_move ⟨(j,I),hi⟩ x
  rw [spread_off ((matches_move C.π b j I).not.mpr hi),spread_off hi,map_zero]

lemma spread_proj (x : Ball p (Marked J X b t)) (j : J) :
    spread b j (C.cutProj b t x) = C.fullProj t (spread b j x) := by
  apply Flat.ext
  intro I
  rw [C.project]
  by_cases hi : matchesSide b j I
  · rw [spread_on hi,spread_on hi,C.cut_project]
  rw [spread_off hi,spread_off hi,map_zero]

lemma collect_op (b : Bool) (x : J → Ball p (Whole J X t)) :
    collect b (fun j => C.fullOp t (x (C.π.symm j))) = C.cutOp b t (collect b x) := by
  apply Flat.ext
  intro u
  obtain ⟨u,rfl⟩ := (slicePerm C.π b t).surjective u
  rw [get_collect,C.cut_move,get_collect]
  change get (facePerm C.π t u.val.2) (C.fullOp t (x (C.π.symm (C.π u.val.1)))) = _
  rw [C.π.symm_apply_apply,C.move]

lemma collect_proj (b : Bool) (x : J → Ball p (Whole J X t)) :
    collect b (fun j => C.fullProj t (x j)) = C.cutProj b t (collect b x) := by
  apply Flat.ext
  intro u
  rw [get_collect,C.cut_project,get_collect,C.project]

def cutLower (b : Bool) (t : ℕ) :
    Ball p (Marked J X b (t+1)) →L[ℂ_[p]] Ball p (Marked J X b t) :=
  build fun u => (get u.val.2).comp ((C.lower t).comp (spread b u.val.1))

lemma cutLower_apply (u : Slice J b t) (x : Ball p (Marked J X b (t+1))) :
    get u (C.cutLower b t x) = get u.val.2 (C.lower t (spread b u.val.1 x)) := by
  rw [cutLower,get_build]
  rfl

lemma spread_lower (x : Ball p (Marked J X false (t+1))) (j : J) :
    spread false j (C.cutLower false t x) = C.lower t (spread false j x) := by
  apply Flat.ext
  intro I
  by_cases hi : j ∉ I.val
  · rw [spread_on (show matchesSide false j I from hi),C.cutLower_apply]
  rw [spread_off (show ¬matchesSide false j I from hi),C.lower_apply]
  symm
  apply sum_eq_zero
  intro i _
  by_cases h : i ∈ I.val
  · exact C.edge_in I i h _
  have hbad : ¬matchesSide false j (above I i h) := by
    change ¬j ∉ insert i I.val
    exact not_not.mpr (mem_insert_of_mem (not_not.mp hi))
  rw [C.edge_out I i h,spread_off hbad,map_zero,smul_zero]

lemma collect_lower (x : J → Ball p (Whole J X (t+1))) :
    collect true (fun j => C.lower t (x j)) = C.cutLower true t (collect true x) := by
  apply Flat.ext
  rintro ⟨⟨j,I⟩,hj⟩
  rw [get_collect,C.cutLower_apply]
  change get I (C.lower t (x j)) = get I (C.lower t (spread true j (collect true x)))
  rw [C.lower_apply,C.lower_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I.val
  · rw [C.edge_in I i h,C.edge_in I i h]
  have ha : matchesSide true j (above I i h) := mem_insert_of_mem (show j ∈ I.val from hj)
  rw [C.edge_out I i h,C.edge_out I i h,spread_collect ha]

lemma cut_square (b : Bool) (t : ℕ) (x : Ball p (Marked J X b (t+2))) :
    C.cutLower b t (C.cutLower b (t+1) x) = 0 := by
  cases b with
  | false =>
    apply spread_ext
    intro j
    rw [spread_lower,spread_lower,lower_square,map_zero]
  | true =>
    let v := fun j => spread true j x
    have h : collect true v = x := collect_spread _ _
    rw [← h,← collect_lower,← collect_lower]
    simp only [lower_square]
    exact map_zero (collect true)

lemma cut_chain (b : Bool) (t : ℕ) (x : Ball p (Marked J X b (t+1))) :
    C.cutLower b t (C.cutOp b (t+1) x) = C.cutOp b t (C.cutLower b t x) := by
  cases b with
  | false =>
    apply spread_ext
    intro j
    obtain ⟨j,rfl⟩ := C.π.surjective j
    rw [spread_lower,spread_op,spread_op,spread_lower,lower_op]
  | true =>
    let v := fun j => spread true j x
    have h : collect true v = x := collect_spread _ _
    rw [← h,← collect_op,← collect_lower,← collect_lower,← collect_op]
    simp only [lower_op]

lemma cut_proj (b : Bool) (t : ℕ) (x : Ball p (Marked J X b (t+1))) :
    C.cutProj b t (C.cutLower b t x) = C.cutLower b t (C.cutProj b (t+1) x) := by
  cases b with
  | false =>
    apply spread_ext
    intro j
    rw [spread_proj,spread_lower,spread_lower,spread_proj,lower_proj]
  | true =>
    let v := fun j => spread true j x
    have h : collect true v = x := collect_spread _ _
    rw [← h,← collect_lower,← collect_proj,← collect_proj,← collect_lower]
    simp only [lower_proj]

end Data


namespace Delete

open Fruit.Fiber.Koszul (parity parity_insert)

variable {R : Type} [CommRing R]

def twist (R : Type) [CommRing R] (j : J) (I : Finset J) : R :=
  (-1:R)^((I.filter fun i => j < i).card)

omit [Fintype J] in
lemma twist_square (j : J) (I : Finset J) : twist R j I * twist R j I = 1 := by
  rw [twist,← mul_pow,neg_mul_neg,one_mul,one_pow]

omit [Fintype J] in
lemma twist_insert (j : J) (I : Finset J) (i : J) (hi : i ∉ I) :
    twist R j (insert i I) = (if j < i then -1 else 1 : R) * twist R j I := by
  rw [twist,twist,filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hi (mem_filter.mp h).1),pow_succ']
  · rw [one_mul]

omit [Fintype J] in
lemma twist_edge (j : J) (I : Finset J) (hj : j ∉ I) (i : J) (hi : i ∉ I) :
    twist R j I * parity R i (insert j I) = parity R i I * twist R j (insert i I) := by
  rw [parity_insert i j hj,twist_insert j I i hi]
  ring

def extras (j : J) (I : Face J t) (hj : j ∉ I.val) : Slice J true (t+1) :=
  ⟨(j,above I j hj),show j ∈ insert j I.val from mem_insert_self _ _⟩

def read (j : J) (I : Face J t) (hj : j ∉ I.val)
    (x : Ball p (Marked J X true (t+1))) :=
  twist ℂ_[p] j I.val • get (extras j I hj) x

omit [Fintype J] in
lemma read_twice (j : J) (I : Face J t) (hj : j ∉ I.val)
    (x : Ball p (Marked J X true (t+1))) :
    twist ℂ_[p] j I.val • read j I hj x = get (extras j I hj) x := by
  rw [read,smul_smul,twist_square,one_smul]

def term (C : Data p J X) (j : J) (I : Face J t) (i : J)
    (x : Ball p (Marked J X true (t+2))) : Ball p (X (t+1)) :=
  if hi : i ∉ I.val then
    if hj : j ∉ (above I i hi).val then
      parity ℂ_[p] i I.val • C.D (t+1) i (read j (above I i hi) hj x)
    else 0
  else 0

set_option maxHeartbeats 600000 in
lemma term_eq (C : Data p J X) (j : J) (I : Face J t) (hj : j ∉ I.val) (i : J)
    (x : Ball p (Marked J X true (t+2))) :
    twist ℂ_[p] j I.val • C.edge (above I j hj) i (spread true j x) = term C j I i x := by
  by_cases h : i ∈ I.val
  · have hh : i ∈ (above I j hj).val := mem_insert_of_mem h
    rw [C.edge_in _ _ hh,smul_zero,term,dite_eq_right (not_not.mpr h)]
  by_cases he : i = j
  · subst i
    have hh : j ∈ (above I j hj).val := mem_insert_self _ _
    rw [C.edge_in _ _ hh,smul_zero,term,dite_eq_left h]
    split
    · rename_i hm
      exact (hm hh).elim
    · rfl
  have hi' : i ∉ (above I j hj).val := by simp [above_val,he,h]
  have hj' : j ∉ (above I i h).val := by simp [above_val,Ne.symm he,hj]
  have hh : above (above I j hj) i hi' = above (above I i h) j hj' :=
    Subtype.ext (Finset.insert_comm i j I.val)
  have ht : matchesSide true j (above (above I i h) j hj') := mem_insert_self _ _
  rw [C.edge_out _ _ hi',hh,spread_on ht,term,dite_eq_left h,dite_eq_left hj',
    read,map_smul,smul_smul,smul_smul,above_val,above_val,twist_edge _ _ hj _ h]
  rfl

theorem boundary (C : Data p J X) (j : J) (I : Face J t) (hj : j ∉ I.val)
    (x : Ball p (Marked J X true (t+2))) :
    read j I hj (C.cutLower true (t+1) x) =
      ∑ i ∈ univ \ insert j I.val, term C j I i x := by
  unfold read
  rw [C.cutLower_apply]
  change twist ℂ_[p] j I.val • get (above I j hj) (C.lower (t+1) (spread true j x)) = _
  rw [C.lower_apply,smul_sum]
  calc
    _ = ∑ i, term C j I i x := sum_congr rfl fun i _ => term_eq C j I hj i x
    _ = _ := by
      symm
      refine sum_subset sdiff_subset ?_
      intro i hi ho
      have hm : i ∈ insert j I.val := by
        by_contra hh
        exact ho (mem_sdiff.mpr ⟨hi,hh⟩)
      rw [← term_eq C j I hj,C.edge_in _ _ (show i ∈ (above I j hj).val from hm),smul_zero]

end Delete

end Fruit.Nuclear.Cube
end
end

/- NuclearCubeGrade -/
section
open Dwork Module Finset Equiv
open Fruit.Rank.Tate (Ball)
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {m : ℕ}

structure Levels (p : ℕ) [Fact p.Prime] where
  space : ℕ → Projected p
  delta : ∀ t, (space (t+1)).space →ₗ[ℂ_[p]] (space t).space
  squared : ∀ t x, delta t (delta (t+1) x) = 0
  chain : ∀ t x, delta t ((space (t+1)).raw.op x) = (space t).raw.op (delta t x)
  project : ∀ t x, (space t).proj (delta t x) = delta t ((space (t+1)).proj x)

abbrev Index (m : ℕ) := Fin (m+1)
def prev (m : ℕ) := (finRotate (m+1)).symm
def evenDeg (i : Index m) := 2*i.val
def oddDeg (i : Index m) := 2*i.val+1

lemma step_prev {i : Index m} (hi : i ≠ 0) : evenDeg i = oddDeg (prev m i) + 1 := by
  have h : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
  rw [evenDeg,oddDeg,prev,coe_finRotate_symm_of_ne_zero hi]
  omega

lemma prev_first (m : ℕ) : prev m 0 = Fin.last m :=
  (Equiv.symm_apply_eq (finRotate (m+1))).mpr finRotate_last.symm

namespace Levels

variable (A : Levels p)

/- This definition also supplies the zero wraparound arrow.
   The indices in the graded object never require an equality cast. -/
def jump (s t : ℕ) : (A.space s).space →ₗ[ℂ_[p]] (A.space t).space :=
  if h : s = t+1 then h.symm ▸ A.delta t else 0

lemma jump_succ (t : ℕ) : A.jump (t+1) t = A.delta t := by
  rw [jump,dite_eq_left rfl]

lemma jump_miss {s t : ℕ} (h : s ≠ t+1) : A.jump s t = 0 := by
  rw [jump,dite_eq_right h]

lemma jump_square (r s t : ℕ) (x : (A.space r).space) :
    A.jump s t (A.jump r s x) = 0 := by
  by_cases h : s = t+1
  · subst s
    by_cases k : r = t+1+1
    · subst r
      rw [jump_succ,jump_succ,A.squared]
    rw [jump_miss _ k,LinearMap.zero_apply,map_zero]
  rw [jump_miss _ h,LinearMap.zero_apply]

lemma jump_chain (s t : ℕ) (x : (A.space s).space) :
    A.jump s t ((A.space s).raw.op x) = (A.space t).raw.op (A.jump s t x) := by
  by_cases h : s = t+1
  · subst s
    rw [jump_succ,A.chain]
  rw [jump_miss _ h,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

lemma jump_proj (s t : ℕ) (x : (A.space s).space) :
    (A.space t).proj (A.jump s t x) = A.jump s t ((A.space s).proj x) := by
  by_cases h : s = t+1
  · subst s
    rw [jump_succ,A.project]
  rw [jump_miss _ h,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

abbrev graded (m : ℕ) : Graded p (Index m) where
  even i := A.space (evenDeg i)
  odd i := A.space (oddDeg i)
  σ := prev m
  d i := A.jump (evenDeg i) (oddDeg (prev m i))
  e i := A.delta (evenDeg i)
  de i y := by
    change A.jump (evenDeg i) (oddDeg (prev m i)) (A.delta (evenDeg i) y) = 0
    rw [← jump_succ]
    exact A.jump_square _ _ _ y
  ed i x := by
    change A.delta (evenDeg (prev m i)) (A.jump (evenDeg i) (oddDeg (prev m i)) x) = 0
    rw [← jump_succ]
    exact A.jump_square _ _ _ x
  d_op i := A.jump_chain _ _
  e_op i := A.chain _
  d_proj i := A.jump_proj _ _
  e_proj i := A.project _

/- Shift the quotient down by one. Pair its old even term i with its old
   odd predecessor. This makes the new bottom term the old
   term of degree one and leaves all deletion signs unchanged. -/
abbrev shifted (m : ℕ) : Graded p (Index m) where
  even i := (A.graded m).odd (prev m i)
  odd i := (A.graded m).even i
  σ := prev m
  d i := (A.graded m).e (prev m i)
  e i := (A.graded m).d i
  de i := (A.graded m).ed i
  ed i := (A.graded m).de (prev m i)
  d_op i := (A.graded m).e_op (prev m i)
  e_op i := (A.graded m).d_op i
  d_proj i := (A.graded m).e_proj (prev m i)
  e_proj i := (A.graded m).d_proj i

end Levels

namespace Data
variable (C : Data p J X)

abbrev fullLevels : Levels p :=
  ⟨C.fullStage,fun t => (C.lower t).toLinearMap,C.lower_square,C.lower_op,C.lower_proj⟩

abbrev cutLevels (b : Bool) : Levels p :=
  ⟨C.cutStage b,fun t => (C.cutLower b t).toLinearMap,C.cut_square b,C.cut_chain b,C.cut_proj b⟩

abbrev total := C.fullLevels.graded (Fintype.card J)
abbrev left := (C.cutLevels false).graded (Fintype.card J)
abbrev right := (C.cutLevels true).shifted (Fintype.card J)

end Data


namespace Data

open Flat Fruit.Digits
variable (C : Data p J X) {t k : ℕ}

omit [Fintype J] [LinearOrder J] in
lemma iter_face (π : Perm J) (k : ℕ) (I : Face J t) :
    (((facePerm π t)^k) I).val = send (π^k) I.val := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    change I.val = send 1 I.val
    ext j
    exact (mem_send 1 I.val j).symm
  | succ k ih =>
    rw [pow_succ',pow_succ' π,Perm.mul_apply,face_val,ih,send_mul]

lemma full_pow (k : ℕ) (I : Face J t) (x : Ball p (X t)) :
    (C.fullOp t ^ k) (put I x) =
      put (((facePerm C.π t)^k) I) (C.iterate t I.val k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ' (facePerm C.π t),Perm.mul_apply,
      iterate,ContinuousLinearMap.comp_apply]
    have h := permute_put (p := p) (facePerm C.π t) (fun a => C.T t a.val)
      (((facePerm C.π t)^k) I) (C.iterate t I.val k x)
    rw [iter_face] at h
    exact h

lemma diagonal_trace (I : Face J t) (k : ℕ) :
    nuclearTrace (((get I).comp ((C.fullProj t).comp (C.fullOp t ^ k))).comp (put I)) =
      if send (C.π^k) I.val = I.val then
        nuclearTrace ((C.proj t).comp (C.iterate t I.val k)) else 0 := by
  have h (x : Ball p (X t)) :
      C.fullProj t ((C.fullOp t ^ k) (put I x)) =
        put (((facePerm C.π t)^k) I) (C.proj t (C.iterate t I.val k x)) := by
    rw [full_pow]
    exact across_put _ _ _
  split
  · rename_i he
    have hi : ((facePerm C.π t)^k) I = I := Subtype.ext ((iter_face C.π k I).trans he)
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,h,hi,get_put]
  · rename_i he
    have hi : I ≠ ((facePerm C.π t)^k) I := fun hh =>
      he ((iter_face C.π k I).symm.trans (congrArg Subtype.val hh.symm))
    have hz : ((get I).comp ((C.fullProj t).comp (C.fullOp t ^ k))).comp (put I) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.comp_apply,h,get_other hi,zero_apply]
    rw [hz,nuclearTrace_zero]

theorem trace_level (t : ℕ) (hk : 1 ≤ k) :
    nuclearTrace ((C.fullProj t).comp (C.fullOp t ^ k)) = C.term t k := by
  rw [Flat.trace _ (((C.fullStage t).raw.nuc.pow hk).comp_left (C.fullProj t))]
  let g (I : Finset J) := if send (C.π^k) I = I then
    nuclearTrace ((C.proj t).comp (C.iterate t I k)) else 0
  let s := univ.filter (fun I : Finset J => I.card = t)
  calc
    _ = ∑ I : Face J t, g I.val := sum_congr rfl fun I _ => C.diagonal_trace I k
    _ = ∑ I ∈ s, g I :=
      (Finset.sum_subtype (p := fun I => I.card = t) s (by simp [s]) g).symm
    _ = _ := by
      unfold g s term
      rw [← sum_filter,filter_filter]

lemma term_zero (ht : Fintype.card J < t) (k : ℕ) : C.term t k = 0 := by
  apply sum_eq_zero
  intro I hi
  have h := (mem_filter.mp hi).2.1
  exact (ht.not_ge (h ▸ I.card_le_univ)).elim

lemma pair_sum {K : Type} [CommRing K] (g : ℕ → K) (n : ℕ) :
    ∑ i ∈ range n, (g (2*i) - g (2*i+1)) =
      ∑ i ∈ range (2*n), (-1:K)^i * g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_succ,sum_range_succ,
      pow_succ (-1:K) (2*n),pow_mul,neg_one_sq,one_pow]
    ring

theorem trace_eq (hk : 1 ≤ k) : C.total.supertrace k = C.alternating k := by
  let n := Fintype.card J + 1
  change (∑ i : Fin n, nuclearTrace ((C.fullProj (2*i.val)).comp (C.fullOp (2*i.val)^k))) -
    (∑ i : Fin n, nuclearTrace ((C.fullProj (2*i.val+1)).comp (C.fullOp (2*i.val+1)^k))) = _
  simp_rw [C.trace_level _ hk]
  rw [← sum_sub_distrib]
  change (∑ i : Fin n, (fun a => C.term (2*a) k - C.term (2*a+1) k) i.val) = _
  refine (Fin.sum_univ_eq_sum_range (fun a => C.term (2*a) k - C.term (2*a+1) k) n).trans ?_
  refine (pair_sum (fun i => C.term i k) n).trans ?_
  symm
  apply sum_subset (range_mono (show Fintype.card J + 1 ≤ 2*n by unfold n; omega))
  intro i _ hi
  have ht : Fintype.card J < i := by rw [mem_range] at hi; omega
  rw [C.term_zero ht,mul_zero]

end Data

end Fruit.Nuclear.Cube
end
end

/- NuclearCubePartition -/
section
open Dwork Module Equiv Finset Fruit.Rank.Tate
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube

open Block
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {ι : Type} [Fintype ι]

namespace Data
variable (C : Data p J X)

abbrev W (s : ι → ℕ) (i : ι) := (C.fullStage (s i)).part
abbrev L (s : ι → ℕ) (i : ι) := (C.cutStage false (s i)).part
abbrev H (s : ι → ℕ) (η : Perm ι) (i : ι) := (C.cutStage true (s (η i))).part

abbrev FSpace (s : ι → ℕ) := Block.total (C.W s)
abbrev LSpace (s : ι → ℕ) := Block.total (C.L s)
abbrev HSpace (s : ι → ℕ) (η : Perm ι) := Block.total (C.H s η)

variable (s : ι → ℕ) (η : Perm ι)

def cutPair : (J → C.FSpace s) →ₗ[ℂ_[p]] (C.LSpace s × C.HSpace s η) :=
  let ev (i : ι) : (J → C.FSpace s) →ₗ[ℂ_[p]] (J → Ball p (Whole J X (s i))) :=
    LinearMap.pi fun j => (pull (C.W s) i).toLinearMap.comp (LinearMap.proj j)
  let l := (components (C.L s)).symm.toLinearMap.comp
    (LinearMap.pi fun i => (collect false).comp (ev i))
  let r := (components (C.H s η)).symm.toLinearMap.comp
    (LinearMap.pi fun i => (collect true).comp (ev (η i)))
  l.prod r

lemma cutPair_left (x : J → C.FSpace s) (i : ι) :
    pull (C.L s) i (C.cutPair s η x).1 = collect false (fun j => pull (C.W s) i (x j)) := by
  let f (i : ι) := collect false (fun j => pull (C.W s) i (x j))
  exact congrFun ((components (C.L s)).apply_symm_apply f) i

lemma cutPair_right (x : J → C.FSpace s) (i : ι) :
    pull (C.H s η) i (C.cutPair s η x).2 =
      collect true (fun j => pull (C.W s) (η i) (x j)) := by
  let f (i : ι) := collect true (fun j => pull (C.W s) (η i) (x j))
  exact congrFun ((components (C.H s η)).apply_symm_apply f) i

theorem cutPair_bijective : Function.Bijective (C.cutPair s η) := by
  constructor
  · intro x y h
    funext j
    apply by_components
    intro i
    let f (k : J) := pull (C.W s) i (x k)
    let g (k : J) := pull (C.W s) i (y k)
    have hl : collect false f = collect false g := by
      unfold f g
      rw [← C.cutPair_left s η,← C.cutPair_left s η,h]
    have hr (k : ι) : collect true (fun a => pull (C.W s) (η k) (x a)) =
        collect true (fun a => pull (C.W s) (η k) (y a)) := by
      rw [← C.cutPair_right,← C.cutPair_right,h]
    have hh : collect true f = collect true g := by
      have hh := hr (η.symm i)
      rw [η.apply_symm_apply] at hh
      exact hh
    exact (spread_sum f j).symm.trans (by rw [hl,hh]; exact spread_sum g j)
  · rintro ⟨x,y⟩
    let r := (LinearEquiv.piCongrLeft ℂ_[p] (fun i => (C.cutStage true (s i)).space) η)
      (components (C.H s η) y)
    let f (i : ι) := splitLevel p J X (s i) (pull (C.L s) i x,r i)
    let z (j : J) := (components (C.W s)).symm (fun i => f i j)
    have hz (i : ι) (j : J) : pull (C.W s) i (z j) = f i j :=
      congrFun ((components (C.W s)).apply_symm_apply _) i
    have he (i : ι) : (collect false (f i),collect true (f i)) =
        (pull (C.L s) i x,r i) :=
      (splitLevel p J X (s i)).symm_apply_apply _
    refine ⟨z,Prod.ext ?_ ?_⟩
    · apply by_components
      intro i
      rw [C.cutPair_left]
      simp_rw [hz]
      exact congrArg Prod.fst (he i)
    · apply by_components
      intro i
      rw [C.cutPair_right]
      simp_rw [hz]
      have hr : (fun i => r (η i)) = components (C.H s η) y :=
        (LinearEquiv.piCongrLeft ℂ_[p] (fun i => (C.cutStage true (s i)).space) η).symm_apply_apply _
      exact (congrArg Prod.snd (he (η i))).trans (congrFun hr i)

def merge : (C.LSpace s × C.HSpace s η) ≃ₗ[ℂ_[p]] (J → C.FSpace s) :=
  (LinearEquiv.ofBijective _ (C.cutPair_bijective s η)).symm

lemma merge_left (x : C.LSpace s) (j : J) (i : ι) :
    pull (C.W s) i (C.merge s η (x,0) j) = spread false j (pull (C.L s) i x) := by
  let z := C.merge s η (x,0)
  have hp : C.cutPair s η z = (x,0) := (C.merge s η).symm_apply_apply _
  have hl := C.cutPair_left s η z i
  rw [hp] at hl
  have hr : collect true (fun k => pull (C.W s) i (z k)) = 0 := by
    obtain ⟨a,rfl⟩ := η.surjective i
    rw [← C.cutPair_right s η,hp]
    exact map_zero _
  have he := spread_sum (fun k => pull (C.W s) i (z k)) j
  rw [← hl,hr,map_zero,add_zero] at he
  exact he.symm

lemma merge_right (x : J → C.FSpace s) (i : ι) :
    pull (C.H s η) i ((C.merge s η).symm x).2 =
      collect true (fun j => pull (C.W s) (η i) (x j)) :=
  C.cutPair_right s η x i

lemma period_left (x : C.LSpace s) (j : J) :
    C.merge s η ((pack (C.L s)).op x,0) (C.π j) = (pack (C.W s)).op (C.merge s η (x,0) j) := by
  apply by_components
  intro i
  rw [pull_op,merge_left,pull_op,merge_left]
  change spread false (C.π j) (C.cutProj false (s i) (C.cutOp false (s i) _)) =
    C.fullProj (s i) (C.fullOp (s i) _)
  rw [spread_proj,spread_op]

lemma period_right (x : J → C.FSpace s) :
    ((C.merge s η).symm (fun j => (pack (C.W s)).op (x (C.π.symm j)))).2 =
      (pack (C.H s η)).op ((C.merge s η).symm x).2 := by
  apply by_components
  intro i
  rw [pull_op,merge_right,merge_right]
  have hh : (fun j => pull (C.W s) (η i) ((pack (C.W s)).op (x (C.π.symm j)))) =
      fun j => (C.W s (η i)).op (pull (C.W s) (η i) (x (C.π.symm j))) :=
    funext fun j => pull_op _ _ _
  rw [hh]
  let y := fun j => pull (C.W s) (η i) (x j)
  change collect true (fun j => C.fullProj (s (η i)) (C.fullOp (s (η i)) (y (C.π.symm j)))) =
    C.cutProj true (s (η i)) (C.cutOp true (s (η i)) (collect true y))
  rw [collect_proj,collect_op]

lemma jump_left (u v : ℕ) (x : Ball p (Marked J X false u)) (j : J) :
    C.fullLevels.jump u v (spread false j x) =
      spread false j ((C.cutLevels false).jump u v x) := by
  by_cases h : u = v+1
  · subst u
    rw [Levels.jump_succ,Levels.jump_succ]
    exact (C.spread_lower x j).symm
  rw [Levels.jump_miss _ h,Levels.jump_miss _ h,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

lemma jump_right (u v : ℕ) (x : J → Ball p (Whole J X u)) :
    (C.cutLevels true).jump u v (collect true x) =
      collect true (fun j => C.fullLevels.jump u v (x j)) := by
  by_cases h : u = v+1
  · subst u
    rw [Levels.jump_succ,Levels.jump_succ]
    exact (C.collect_lower x).symm
  rw [Levels.jump_miss _ h,Levels.jump_miss _ h,LinearMap.zero_apply]
  exact (map_zero (collect true)).symm

variable (m : ℕ)

abbrev evenMerge := C.merge (evenDeg (m := m)) (Equiv.refl _)
abbrev oddMerge := C.merge (oddDeg (m := m)) (prev m)

set_option maxHeartbeats 800000 in
lemma even_d_left (x : C.LSpace (evenDeg (m := m))) (j : J) :
    (C.fullLevels.graded m).down (C.evenMerge m (x,0) j) =
      C.oddMerge m (((C.cutLevels false).graded m).down x,0) j := by
  apply by_components (C.W (oddDeg (m := m)))
  intro k
  obtain ⟨i,rfl⟩ := (prev m).surjective k
  unfold Graded.down evenMerge oddMerge
  rw [merge_left]
  have hw := Block.pull_assemble (C.W evenDeg) (C.W oddDeg) (prev m)
    (C.fullLevels.graded m).d i (C.merge evenDeg (Equiv.refl _) (x,0) j)
  have hl := Block.pull_assemble (C.L evenDeg) (C.L oddDeg) (prev m)
    ((C.cutLevels false).graded m).d i x
  refine hw.trans ?_
  rw [merge_left]
  exact (C.jump_left _ _ _ _).trans (congrArg (spread false j) hl.symm)

set_option maxHeartbeats 800000 in
lemma odd_e_left (x : C.LSpace (oddDeg (m := m))) (j : J) :
    (C.fullLevels.graded m).up (C.oddMerge m (x,0) j) =
      C.evenMerge m (((C.cutLevels false).graded m).up x,0) j := by
  apply by_components (C.W (evenDeg (m := m)))
  intro i
  unfold Graded.up evenMerge oddMerge
  rw [merge_left]
  have hw := Block.pull_assemble (C.W oddDeg) (C.W evenDeg) (Equiv.refl _)
    (C.fullLevels.graded m).e i (C.merge oddDeg (prev m) (x,0) j)
  have hl := Block.pull_assemble (C.L oddDeg) (C.L evenDeg) (Equiv.refl _)
    ((C.cutLevels false).graded m).e i x
  refine hw.trans ?_
  rw [merge_left]
  exact (C.spread_lower _ _).symm.trans (congrArg (spread false j) hl.symm)

set_option maxHeartbeats 800000 in
lemma even_d_right (x : J → C.FSpace (evenDeg (m := m))) :
    ((C.cutLevels true).shifted m).up ((C.evenMerge m).symm x).2 =
      ((C.oddMerge m).symm (fun j => (C.fullLevels.graded m).down (x j))).2 := by
  apply by_components (C.H (oddDeg (m := m)) (prev m))
  intro i
  have hr := Block.pull_assemble (C.H evenDeg (Equiv.refl _)) (C.H oddDeg (prev m))
    (Equiv.refl _) ((C.cutLevels true).shifted m).e i ((C.evenMerge m).symm x).2
  have hw (j : J) := Block.pull_assemble (C.W evenDeg) (C.W oddDeg)
    (prev m) (C.fullLevels.graded m).d i (x j)
  refine hr.trans ?_
  unfold oddMerge evenMerge Graded.down
  rw [merge_right,merge_right]
  refine (C.jump_right (evenDeg i) (oddDeg (prev m i))
    (fun j => pull (C.W evenDeg) i (x j))).trans ?_
  exact congrArg (collect true) (funext fun j => (hw j).symm)

set_option maxHeartbeats 800000 in
lemma odd_e_right (x : J → C.FSpace (oddDeg (m := m))) :
    ((C.cutLevels true).shifted m).down ((C.oddMerge m).symm x).2 =
      ((C.evenMerge m).symm (fun j => (C.fullLevels.graded m).up (x j))).2 := by
  apply by_components (C.H (evenDeg (m := m)) (Equiv.refl _))
  intro k
  obtain ⟨i,rfl⟩ := (prev m).surjective k
  have hr := Block.pull_assemble (C.H oddDeg (prev m)) (C.H evenDeg (Equiv.refl _))
    (prev m) ((C.cutLevels true).shifted m).d i ((C.oddMerge m).symm x).2
  have hw (j : J) := Block.pull_assemble (C.W oddDeg) (C.W evenDeg)
    (Equiv.refl _) (C.fullLevels.graded m).e (prev m i) (x j)
  refine hr.trans ?_
  unfold oddMerge evenMerge Graded.up
  rw [merge_right,merge_right]
  refine (C.collect_lower (t := evenDeg (prev m i))
    (fun j => pull (C.W oddDeg) (prev m i) (x j))).symm.trans ?_
  exact congrArg (collect true) (funext fun j => (hw j).symm)

set_option maxHeartbeats 1600000 in
def partition : PeriodComplex.Partition C.π C.total.folded C.left.folded C.right.folded.shift where
  even := C.evenMerge _
  odd := C.oddMerge _
  d_left := C.even_d_left _
  e_left := C.odd_e_left _
  d_right := C.even_d_right _
  e_right := C.odd_e_right _
  even_left := C.period_left evenDeg (Equiv.refl _)
  odd_left := C.period_left oddDeg (prev _)
  even_right := C.period_right evenDeg (Equiv.refl _)
  odd_right := C.period_right oddDeg (prev _)

end Data
end Fruit.Nuclear.Cube
end
end

/- NuclearCubeControl -/
section
open Dwork Module Equiv Finset Fruit.Rank.Tate
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {m b d n : ℕ} {R : ℝ} {r : ℂ_[p]}

namespace Levels
variable (A : Levels p)

def Low (t : ℕ) (r : ℂ_[p]) (b d : ℕ) : Prop :=
  let V := coinvariants (A.delta t) (A.space t).proj
  Carries V V (A.space t).raw.op r b d

def High (t : ℕ) (R : ℝ) : Prop :=
  Shrink (A.delta (t+1)) (A.delta (t+1)) (A.delta t).ker (A.delta t).ker
    (A.space (t+1)).raw.op (A.space (t+2)).raw.op (1/R)

lemma high_even {s t : ℕ} (h : s = t+1) (ha : A.High t R) :
    Shrink (A.delta s) (A.delta s) (A.jump s t).ker (A.jump s t).ker
      (A.space s).raw.op (A.space (s+1)).raw.op (1/R) := by
  subst s
  rw [jump_succ]
  exact ha

lemma high_odd {s t : ℕ} (h : s = t+1+1) (ha : A.High t R) :
    Shrink (A.jump s (t+1)) (A.jump s (t+1)) (A.delta t).ker (A.delta t).ker
      (A.space (t+1)).raw.op (A.space s).raw.op (1/R) := by
  subst s
  rw [jump_succ]
  exact ha

lemma vacant {U V : Block p} (D : V.space →ₗ[ℂ_[p]] U.space)
    (Z : Submodule ℂ_[p] U.space) (hr : 0 < R)
    (hz : ∀ x : U.space, x = 0) : Shrink D D Z Z U.op V.op (1/R) := by
  refine ⟨by positivity,fun x => (hz _).trans (hz _).symm,?_,?_,?_⟩
  · exact fun x _ => (hz (U.op x)).symm ▸ Z.zero_mem
  · exact fun y => (hz (D y)).symm ▸ Z.zero_mem
  · intro x _
    exact ⟨0,by rw [hz x,map_zero,map_zero,sub_zero,norm_zero,mul_zero]⟩

def VacantAfter (m : ℕ) := ∀ t, m < t → ∀ x : (A.space t).space, x = 0

lemma all_odd (hr : 0 < R) (hz : A.VacantAfter m)
    (h : ∀ t, t+1 ≤ m → A.High t R) : (A.graded m).OddShrink R := by
  intro i
  by_cases hi : i = 0
  · subst i
    apply vacant (U := (A.space (oddDeg (prev m 0))).raw) (V := (A.space 0).raw) _ _ hr
    apply hz
    rw [prev_first,oddDeg,Fin.val_last]
    omega
  by_cases ht : oddDeg (prev m i) ≤ m
  · exact A.high_odd (t := evenDeg (prev m i)) (step_prev hi) (h _ ht)
  exact vacant (U := (A.space (oddDeg (prev m i))).raw) (V := (A.space (evenDeg i)).raw)
    _ _ hr (hz _ (lt_of_not_ge ht))

lemma all_even (hr : 0 < R) (hz : A.VacantAfter m)
    (h : ∀ t, t+1 ≤ m → A.High t R) : (A.graded m).EvenShrink 0 R := by
  intro i hi
  have he := step_prev hi
  by_cases ht : evenDeg i ≤ m
  · exact A.high_even he (h _ (he ▸ ht))
  exact vacant (U := (A.space (evenDeg i)).raw) (V := (A.space (oddDeg i)).raw)
    _ _ hr (hz _ (lt_of_not_ge ht))

def control_left (hr : 0 < ‖r‖^d) (hz : A.VacantAfter m)
    (l : A.Low 0 r b d) (h : ∀ t, t+1 ≤ m → A.High t (‖r‖^d)) :
    PeriodComplex.Controlled (A.graded m).folded r b d :=
  (A.graded m).controlled 0 hr l (A.all_odd hr hz h) (A.all_even hr hz h)

def start (m : ℕ) : Index m := (prev m).symm 0

lemma prev_start (m : ℕ) : prev m (start m) = 0 := (prev m).apply_symm_apply _

lemma first_ne (hm : 0 < m) : start m ≠ 0 := by
  intro h
  have he := prev_start m
  rw [h,prev_first] at he
  have hi := congrArg Fin.val he
  rw [Fin.val_last,Fin.val_zero] at hi
  exact hm.ne' hi

lemma start_degree (m : ℕ) : oddDeg (prev m (start m)) = 1 := by
  rw [prev_start,oddDeg,Fin.val_zero]

lemma shifted_odd (hr : 0 < R) (hz : A.VacantAfter m)
    (h0 : ∀ x : (A.space 0).space, x = 0)
    (h : ∀ t, 1 ≤ t → t+1 ≤ m → A.High t R) :
    (A.shifted m).OddShrink R := by
  intro i
  let j := prev m i
  by_cases hj : j = 0
  · have he : evenDeg j = 0 := by rw [hj,evenDeg,Fin.val_zero,Nat.mul_zero]
    have hs : ∀ x : (A.space (evenDeg j)).space, x = 0 := by rw [he]; exact h0
    exact vacant (U := (A.space (evenDeg j)).raw) (V := (A.space (oddDeg j)).raw) _ _ hr hs
  have he := step_prev hj
  by_cases ht : evenDeg j ≤ m
  · exact A.high_even he (h _ (by unfold oddDeg; omega) (he ▸ ht))
  exact vacant (U := (A.space (evenDeg j)).raw) (V := (A.space (oddDeg j)).raw)
    _ _ hr (hz _ (lt_of_not_ge ht))

lemma shifted_even (hr : 0 < R) (hz : A.VacantAfter m)
    (h : ∀ t, 1 ≤ t → t+1 ≤ m → A.High t R) :
    (A.shifted m).EvenShrink (start m) R := by
  intro i hi
  by_cases ht : oddDeg (prev m i) ≤ m
  · have h0 : i ≠ 0 := by
      intro he
      rw [he,prev_first,oddDeg,Fin.val_last] at ht
      omega
    have h1 : (prev m i).val ≠ 0 := by
      intro he
      exact hi ((prev m).injective ((Fin.ext he).trans (prev_start m).symm))
    exact A.high_odd (t := evenDeg (prev m i)) (step_prev h0)
      (h _ (by unfold evenDeg; omega) ht)
  exact vacant (U := (A.space (oddDeg (prev m i))).raw) (V := (A.space (evenDeg i)).raw)
    _ _ hr (hz _ (lt_of_not_ge ht))

lemma low_jump {s t : ℕ} (hs : s = t+1) (ht : t = 1) (h : A.Low 1 r b d) :
    let V := coinvariants (A.jump s t) (A.space t).proj
    Carries V V (A.space t).raw.op r b d := by
  subst s
  subst t
  rw [jump_succ]
  exact h

def control_right (hm : 0 < m) (hr : 0 < ‖r‖^d) (hz : A.VacantAfter m)
    (h0 : ∀ x : (A.space 0).space, x = 0)
    (l : A.Low 1 r b d) (h : ∀ t, 1 ≤ t → t+1 ≤ m → A.High t (‖r‖^d)) :
    PeriodComplex.Controlled (A.shifted m).folded r b d :=
  (A.shifted m).controlled (start m) hr
    (A.low_jump (step_prev (first_ne hm)) (start_degree m) l)
    (A.shifted_odd hr hz h0 h) (A.shifted_even hr hz h)

end Levels

def bottom (b : Bool) : ℕ := if b then 1 else 0

namespace Data
variable (C : Data p J X)

lemma cut_vacant (b : Bool) : (C.cutLevels b).VacantAfter (Fintype.card J) := by
  intro t ht x
  apply WeightedC0.ext
  rintro ⟨u,a⟩
  exact (ht.not_ge (u.val.2.property ▸ u.val.2.val.card_le_univ)).elim

lemma cut_zero (x : ((C.cutLevels true).space 0).space) : x = 0 := by
  apply WeightedC0.ext
  rintro ⟨⟨⟨j,I⟩,hj⟩,a⟩
  have h : j ∈ I.val := hj
  rw [card_eq_zero.mp I.property] at h
  exact (notMem_empty _ h).elim

def Low (side : Bool) (r : ℂ_[p]) (b d : ℕ) :=
  (C.cutLevels side).Low (bottom side) r b d

def High (side : Bool) (R : ℝ) :=
  ∀ t, bottom side ≤ t → t+1 ≤ Fintype.card J → (C.cutLevels side).High t R

structure Certificate (side : Bool) (r : ℂ_[p]) (b d : ℕ) : Prop where
  low : C.Low side r b d
  high : C.High side (‖r‖^d)

def left_control (hr : 0 < ‖r‖^d) (h : C.Certificate false r b d) :
    PeriodComplex.Controlled C.left.folded r b d :=
  (C.cutLevels false).control_left hr (C.cut_vacant false) h.low
    (fun t => h.high t (Nat.zero_le _))

def right_control (hm : 0 < Fintype.card J) (hr : 0 < ‖r‖^d)
    (h : C.Certificate true r b d) : PeriodComplex.Controlled C.right.folded r b d :=
  (C.cutLevels true).control_right hm hr (C.cut_vacant true) C.cut_zero h.low h.high

set_option maxHeartbeats 1200000 in
theorem charges (j : J) (hr : 0 < ‖r‖^d) (l : C.Certificate false r b d)
    (u : C.Certificate true r b d) {U V : Block p}
    (he : ∀ k, 1 ≤ k → U.trace k - V.trace k = C.alternating k) :
    RootBound U.op V.op (‖r‖^d) ((‖r‖^d)^b) ∧
    RootBound V.op U.op (‖r‖^d) ((‖r‖^d)^b) :=
  C.total.raw_charges j C.partition (C.left_control hr l)
    (C.right_control (Fintype.card_pos_iff.mpr ⟨j⟩) hr u)
    fun k hk => (he k hk).trans (C.trace_eq hk).symm

set_option maxHeartbeats 1200000 in
theorem model {k : ℕ} (j : J) (hm : Fintype.card J = m)
    (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (l : C.Certificate false r (Rank.endpoint n m k) d)
    (u : C.Certificate true r (Rank.endpoint n m k) d)
    {T : ℕ → ℤ} (he : ∀ k, 1 ≤ k → (T k : ℂ_[p]) = C.alternating k) :
    Spectrum.Model p ((Real.sqrt p ^ d)^(n-m+3))
      (((Real.sqrt p ^ d)^(n-m+3))^(2*m*(n-m+2)*Rank.columnBound n (m-1) k)) T := by
  have hR : 0 < ‖r‖^d := by
    rw [hr]
    exact zero_lt_one.trans_le (one_le_pow₀ (one_le_pow₀ (sqrt_base p)))
  have hpos : 0 < m := (Fintype.card_pos_iff.mpr ⟨j⟩).trans_eq hm
  exact C.total.ordered_model j C.partition hr (C.left_control hR l)
    (C.right_control (hm.symm ▸ hpos) hR u) fun k hk => (he k hk).trans (C.trace_eq hk).symm

end Data
end Fruit.Nuclear.Cube
end
end
