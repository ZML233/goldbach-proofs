import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeARead
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinExp
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeAOrder
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDivided
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDDefs

/- FreeASupport -/
section
/-!
# Coordinate conditions and overconvergent extension

At each radius a regular linear map acts by continuous sums of columns.
A nonzero output therefore has a contributing input column.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}

open Dwork TgfqtLongProof.EvalSum.Affine

theorem support_image {B : Type} [Fintype B] {I : Type} [Fintype I]
    {F : Module.End ℂ_[2] (Space B I)} (hF : Regular F)
    {x : Space B I} {b : B} {v : Index I} (hv : (F x b).val v ≠ 0) :
    ∃ a u, (x a).val u ≠ 0 ∧ (F (embed _ _ (atom a u)) b).val v ≠ 0 := by
  by_contra! h
  apply hv
  obtain ⟨r,x,rfl⟩ := stage_exists x
  obtain ⟨s,U,hU⟩ := hF r
  rw [← hU]
  let V : Stage B I r →L[ℂ_[2]] ℂ_[2] :=
    ((WeightedC0.coordCLM v).comp (ContinuousLinearMap.proj b)).comp U
  change V x = 0
  rw [← Finset.univ_sum_single x,map_sum]
  refine sum_eq_zero fun a _ => ?_
  let L := V.comp (ContinuousLinearMap.single ℂ_[2] (fun _ : B => TSeries 2 I r) a)
  have hs := (WeightedC0.hasSum_single (x a)).mapL L
  have he (u : Index I) : L (WeightedC0.single (w:=rad 2 r) u (x a u)) = 0 := by
    by_cases hu : x a u = 0
    · rw [hu,WeightedC0.single_zero,map_zero]
    have hx : WeightedC0.single (p:=2) (w:=rad 2 r) u (x a u) = (x a u) • basic 2 r u := by
      rw [basic,← WeightedC0.single_smul,mul_one]
    rw [hx,map_smul]
    suffices hz : L (basic 2 r u) = 0 by rw [hz,smul_zero]
    change (Gysin.insert s (U (Pi.single a (basic 2 r u))) b).val v = 0
    rw [← enter_atom,hU,insert_enter]
    exact h a u hu
  change L (x a) = 0
  rw [← hs.tsum_eq]
  simp only [he,tsum_zero]

variable {k : ℕ}

def Allowed (A : Family n K N) (r k : ℕ) (s : A.FaceT) (T : Finset (Fin n))
    (e : Index (Var n)) : Prop :=
  (∀ j, A.meek s T e j) ∧
  (s.val.card < r → T = A.axes s ∧ ∀ i ∉ A.axes s, e (some i) = 0) ∧
  (s.val.card = r → ∀ i : Fin n, r ≤ i.val → i.val < k → i ∉ T ∧ e (some i) = 0)

def Progress (A : Family n K N) (r k : ℕ) (x : A.FormsD) : Prop :=
  ∀ s a T e, (x (s,a,T)).val e ≠ 0 → A.Allowed r k s T e

def Omit (A : Family n K N) (r : ℕ) (i : Fin n) (x : A.FormsD) : Prop :=
  ∀ s a T e, (x (s,a,T)).val e ≠ 0 → s.val.card = r → i ∉ T

def ConstantAt (A : Family n K N) (r : ℕ) (i : Fin n) (x : A.FormsD) : Prop :=
  ∀ s a T e, (x (s,a,T)).val e ≠ 0 → s.val.card = r → covers r T → e (some i) = 0

theorem start {x : A.FormsD} (hx : A.low x) : A.Progress 0 0 x :=
  fun s a T e he => ⟨hx s a T e he,fun h => (Nat.not_lt_zero _ h).elim,
    fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Progress.low {x : A.FormsD} (hx : A.Progress r k x) : A.low x :=
  fun s a T e he => (hx s a T e he).1

theorem Progress.atom {x : A.FormsD} (hx : A.Progress r k x)
    {s : A.FaceT} {a : MonicBase.Tag N} {T : Finset (Fin n)} {e : Index (Var n)}
    (he : (x (s,a,T)).val e ≠ 0) :
    A.Progress r k (embed _ _ (atom (s,a,T) e)) := by
  intro t b U v hv
  rw [embed_apply,atom_coefficient] at hv
  obtain ⟨h,rfl⟩ := of_not_not fun h => hv (ite_eq_right h)
  obtain ⟨rfl,ht⟩ := Prod.mk.inj h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
  exact hx _ _ _ _ he

theorem Omit.atom {x : A.FormsD} {i : Fin n} (hx : A.Omit r i x)
    {s : A.FaceT} {a : MonicBase.Tag N} {T : Finset (Fin n)} {e : Index (Var n)}
    (he : (x (s,a,T)).val e ≠ 0) :
    A.Omit r i (embed _ _ (atom (s,a,T) e)) := by
  intro t b U v hv
  rw [embed_apply,atom_coefficient] at hv
  obtain ⟨h,rfl⟩ := of_not_not fun h => hv (ite_eq_right h)
  obtain ⟨rfl,ht⟩ := Prod.mk.inj h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
  exact hx _ _ _ _ he

theorem Allowed.covers {s : A.FaceT} {T : Finset (Fin n)} {e : Index (Var n)}
    (h : A.Allowed r k s T e) : covers s.val.card T := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ((A.axes_iff s i).mpr hi)
  exact (h.1 j hj).1

theorem Progress.next {x : A.FormsD} {i : Fin n} (hx : A.Progress r i.val x)
    (ho : A.Omit r i x) (hc : A.ConstantAt r i x) : A.Progress r (i.val+1) x := by
  intro s a T e he
  have h := hx _ _ _ _ he
  refine ⟨h.1,h.2.1,fun hs j hj hj' => ?_⟩
  rcases (show j.val ≤ i.val from Nat.lt_succ_iff.mp hj').eq_or_lt with heq|hlt
  · obtain rfl : j = i := Fin.ext heq
    exact ⟨ho _ _ _ _ he hs,hc _ _ _ _ he hs (hs ▸ h.covers)⟩
  exact h.2.2 hs _ hj hlt

theorem Progress.rank {x : A.FormsD} (hx : A.Progress r n x) : A.Progress (r+1) (r+1) x := by
  intro s a T e he
  have h := hx _ _ _ _ he
  refine ⟨h.1,fun hs => ?_,fun _ _ hj hj' => (hj.not_gt hj').elim⟩
  rcases (Nat.lt_succ_iff.mp hs).eq_or_lt with heq|hlt
  · have hfree (i : Fin n) (hi : i ∉ A.axes s) : i ∉ T ∧ e (some i) = 0 :=
      h.2.2 heq i (heq ▸ (le_of_not_gt (mt (A.axes_iff s i).mpr hi))) i.isLt
    exact ⟨Subset.antisymm (fun i hi => by_contra fun h => (hfree i h).1 hi) (h.covers.axes rfl),
      fun i hi => (hfree i hi).2⟩
  exact h.2.1 hlt

theorem Progress.finish {x : A.FormsD} (hx : A.Progress (n+1) k x) : A.finite x := by
  intro s a T e he
  have h := hx _ _ _ _ he
  exact ⟨h.1,h.2.1 (Nat.lt_succ_of_le s.property.1)⟩

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAFirst -/
section
/-!
# A tame primitive in the first free direction

A boundary error returning to the original rank loses one pole, while
a connection term adds two. Thus the total order strictly increases on
constant entries, up to the maximal order allowed on the face.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}


namespace Comparison
variable (C : A.Comparison) (i : Fin n)

theorem error_formula (f : A.Layer i.val) :
    (A.Error i (C.B i) f).val =
      A.atRank i.val (A.timesY i (C.tangent i f.val - (C.B i f).val)) := by
  have hf : A.scalarLayer i.val f.val := f.property
  have hb : A.scalarLayer i.val (C.B i f).val := (C.B i f).property
  change A.atRank i.val (C.tangent i (A.Y i f.val)) - A.Y i (C.B i f).val - f.val = _
  rw [C.tangent_Y i hf,map_add,hf.at_rank,map_sub,map_sub,timesY_layer i hb,
    (A.Y_layer i _ hb).at_rank]
  abel

theorem error_constant (f : A.Layer i.val) : A.flat i (A.Error i (C.B i) f).val := by
  have hf : A.scalarLayer i.val f.val := f.property
  rw [C.error_formula]
  exact (A.timesY_upper i (C.tangent_rank i hf.ge).rest (m:=0) (Or.inl rfl)).1

theorem error_order (f : A.Layer i.val) (hf : A.flat i f.val) {m : ℕ} (hm : f.val ∈ A.heavy m) :
    (A.Error i (C.B i) f).val ∈ A.heavy (m+1) := by
  rw [C.error_formula,C.vanishes i f hf,Submodule.coe_zero,sub_zero]
  have ht := C.tangent_const i f hf hm
  exact (A.timesY_upper i ht.1 (m:=m+1) (Or.inr ht.2)).2

theorem error_nil (f : A.Layer i.val) (hf : A.flat i f.val) :
    (A.Error i (C.B i) ^ (i.val+1)) f = 0 := by
  let E := A.Error i (C.B i)
  have h (k : ℕ) : A.flat i ((E^k) f).val ∧ ((E^k) f).val ∈ A.heavy (i.val+k) := by
    induction k with
    | zero =>
      rw [pow_zero,one_apply_eq_self,Nat.add_zero]
      refine ⟨hf,?_⟩
      intro s a e he
      obtain ⟨hs,hm⟩ := f.property s a e he
      exact hs.ge.trans (A.order_range s hm).1
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp,← Nat.add_assoc]
      exact ⟨C.error_constant i _,C.error_order i _ ih.1 ih.2⟩
  let g := (E^(i.val+1)) f
  apply Subtype.ext
  change g.val = (0 : A.ScalarP)
  funext ⟨s,a⟩
  apply coeff_ext_zero
  intro e
  by_contra he
  obtain ⟨hs,hm⟩ := g.property s a e he
  have hle := (A.order_range s hm).2
  have hge := (h (i.val+1)).2 s a e he
  omega

theorem bounds : A.Bounds i (C.B i) :=
  ⟨C.vanishes i,C.error_constant i,C.error_nil i,C.divided_block i (C.B i) (C.B_def i)⟩

def firstPrimitive : A.Primitive i (C.B i) := Classical.choice (A.primitive i (C.B i) (C.bounds i))

end Comparison
end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAPartial -/
section
/-!
# Successive scalar primitives

Once the first free variable is constant the remaining directions use
ordinary polynomial integration, with the same coefficient bounds.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}


variable {k : ℕ}

def partialSpace (A : Family n K N) (r k : ℕ) : Submodule ℂ_[2] A.ScalarP :=
  A.Layer r ⊓ ⨅ i : Fin n, ⨅ (_ : r ≤ i.val), ⨅ (_ : i.val < k), Primitive.flatSpace A i

theorem partial_mem (A : Family n K N) (r k : ℕ) (f : A.ScalarP) :
    f ∈ A.partialSpace r k ↔
      A.scalarLayer r f ∧ ∀ i : Fin n, r ≤ i.val → i.val < k → A.flat i f := by
  simp only [partialSpace,Submodule.mem_inf,Submodule.mem_iInf]
  rfl

theorem partial_atom (A : Family n K N) (s : A.FaceT) (a : MonicBase.Tag N)
    (e : Index (Var n)) (hs : s.val.card = r) (he : A.scalarMeek s e)
    (h : ∀ i : Fin n, r ≤ i.val → i.val < k → e (some i) = 0) :
    atom (s,a) e ∈ A.partialSpace r k := by
  refine (A.partial_mem ..).mpr ⟨layer_atom hs he,fun i hi hi' t => ?_⟩
  rw [mono_at]
  split
  · rw [multi_X,degreeOf_monomial_eq _ _ one_ne_zero,expn_at,h i hi hi']
  exact degreeOf_zero _

theorem partial_entry {f : A.ScalarP} (hf : f ∈ A.partialSpace r k)
    {s : A.FaceT} {a : MonicBase.Tag N} {e : Index (Var n)}
    (he : (f (s,a)).coeff (expn e) ≠ 0) :
    s.val.card = r ∧ A.scalarMeek s e ∧
      ∀ i : Fin n, r ≤ i.val → i.val < k → e (some i) = 0 := by
  obtain ⟨hl,hf⟩ := (A.partial_mem ..).mp hf
  obtain ⟨hs,hm⟩ := hl _ _ _ he
  exact ⟨hs,hm,fun i hi hi' => (A.flat_iff i _).mp (hf i hi hi') _ _ he⟩

theorem scalarMeek.raise {s : A.FaceT} {e : Index (Var n)} (he : A.scalarMeek s e)
    {i : Fin n} (hi : s.val.card ≤ i.val) : A.scalarMeek s (Pi.single (some i) 1+e) := by
  intro j hj
  have hn : (A.chart s).pl j ≠ i := fun h =>
    ((A.pl_lt s hj).trans_le hi).ne (congrArg Fin.val h)
  rw [Pi.add_apply,Pi.single_eq_of_ne (mt Option.some.inj hn),zero_add]
  exact he j hj

theorem scalarMeek.lower {s : A.FaceT} {e : Index (Var n)} (he : A.scalarMeek s e)
    (i : Fin n) : A.scalarMeek s (e-bit (some i)) := fun j hj => (Nat.sub_le ..).trans (he j hj)

namespace Comparison
variable (C : A.Comparison)

theorem plain_block (s : A.FaceT) (a : MonicBase.Tag N) (e : Index (Var n))
    (hs : s.val.card = r) (h : ∀ i : Fin n, r ≤ i.val → i.val < k → e (some i) = 0)
    (hk : r < k) (i : Fin n) (hi : r ≤ i.val) :
    C.block r i (atom (s,a) e) = (e (some i):ℂ_[2]) • atom (s,a) (e-bit (some i)) :=
  C.ordinary_block s a e ⟨r,hi.trans_lt i.isLt⟩ hs (h _ le_rfl hk) i hi

theorem block_partial {f : A.ScalarP} (hf : f ∈ A.partialSpace r k)
    (i : Fin n) (hi : r ≤ i.val) : C.block r i f ∈ A.partialSpace r k := by
  by_cases hk : r < k
  · apply poly_induction (C.block r i) f _
    rintro ⟨s,a⟩ e he
    have ⟨hs,hm,h⟩ := partial_entry hf he
    rw [C.plain_block s a e hs h hk i hi]
    refine Submodule.smul_mem _ _ (A.partial_atom s a _ hs (hm.lower _) ?_)
    intro j hj hj'
    rw [Pi.sub_apply,h _ hj hj',zero_tsub]
  exact (A.partial_mem ..).mpr ⟨C.block_layer hi hf.1,fun _ hj hj' => (hk (hj.trans_lt hj')).elim⟩

theorem block_zero {f : A.ScalarP} (hf : f ∈ A.partialSpace r k)
    (i : Fin n) (hi : r ≤ i.val) (hi' : i.val < k) : C.block r i f = 0 := by
  refine poly_eq (C.block r i) 0 f ?_
  rintro ⟨s,a⟩ e he
  have ⟨hs,_,h⟩ := partial_entry hf he
  rw [C.plain_block s a e hs h (hi.trans_lt hi') i hi,h _ hi hi',Nat.cast_zero,zero_smul]
  rfl

def primitiveAt (r : ℕ) (i : Fin n) : Module.End ℂ_[2] A.ScalarP :=
  if r = i.val then (C.firstPrimitive i).R else A.integrate i

theorem primitiveAt_tame (r : ℕ) (i : Fin n) : TameMap (C.primitiveAt r i) := by
  rw [primitiveAt]
  split
  · exact (C.firstPrimitive _).tame
  exact A.integrate_tame i

theorem primitiveAt_partial (i : Fin n) (hi : r ≤ i.val)
    {f : A.ScalarP} (hf : f ∈ A.partialSpace r i.val) :
    C.primitiveAt r i f ∈ A.partialSpace r i.val := by
  rw [primitiveAt]
  rcases hi.eq_or_lt with h|h
  · subst r
    rw [ite_eq_left rfl,A.partial_mem]
    exact ⟨(C.firstPrimitive i).mem _,fun j hj hj' => (hj.not_gt hj').elim⟩
  rw [ite_eq_right h.ne]
  apply poly_induction (A.integrate i) f _
  rintro ⟨s,a⟩ e he
  obtain ⟨hs,hm,h⟩ := partial_entry hf he
  rw [A.integrate_atom]
  refine Submodule.smul_mem _ _ (A.partial_atom s a _ hs (hm.raise (hs.trans_le hi)) ?_)
  intro j hj hj'
  have hne : j ≠ i := fun h => hj'.ne (congrArg Fin.val h)
  rw [Pi.add_apply,Pi.single_eq_of_ne (mt Option.some.inj hne),zero_add,h j hj hj']

theorem primitiveAt_right (i : Fin n) (hi : r ≤ i.val)
    {f : A.ScalarP} (hf : f ∈ A.partialSpace r i.val) :
    C.block r i (C.primitiveAt r i f) = f := by
  rw [primitiveAt]
  rcases hi.eq_or_lt with h|h
  · subst r
    rw [ite_eq_left rfl]
    exact congrArg Subtype.val ((C.firstPrimitive i).right ⟨f,hf.1⟩)
  rw [ite_eq_right h.ne]
  refine poly_eq ((C.block r i).comp (A.integrate i)) LinearMap.id f ?_
  rintro ⟨s,a⟩ e he
  obtain ⟨hs,_,h'⟩ := partial_entry hf he
  have hv (j : Fin n) (hj : r ≤ j.val) (hj' : j.val < i.val) :
      (Pi.single (some i) 1+e : Index (Var n)) (some j) = 0 := by
    have hne : j ≠ i := fun h => hj'.ne (congrArg Fin.val h)
    rw [Pi.add_apply,Pi.single_eq_of_ne (mt Option.some.inj hne),zero_add,h' j hj hj']
  have hz : (Pi.single (some i) 1+e) - bit (some i) = e := add_tsub_cancel_left _ _
  rw [LinearMap.comp_apply,A.integrate_atom,map_smul,C.plain_block s a _ hs hv h i hi,
    hz,Pi.add_apply,Pi.single_eq_same,add_comm 1,smul_smul,inv_mul_cancel₀,one_smul]
  · rfl
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

theorem primitiveAt_left (i : Fin n) (hi : r ≤ i.val)
    {f : A.ScalarP} (hf : f ∈ A.partialSpace r i.val) :
    A.flat i (f - C.primitiveAt r i (C.block r i f)) := by
  rw [primitiveAt]
  rcases hi.eq_or_lt with h|h
  · subst r
    rw [ite_eq_left rfl]
    exact (C.firstPrimitive i).left ⟨f,hf.1⟩
  rw [ite_eq_right h.ne]
  refine poly_induction (LinearMap.id - (A.integrate i).comp (C.block r i)) f
    (Primitive.flatSpace A i) ?_
  rintro ⟨s,a⟩ e he
  obtain ⟨hs,_,h'⟩ := partial_entry hf he
  change A.flat i (atom (s,a) e - A.integrate i (C.block r i (atom (s,a) e)))
  rw [C.plain_block s a e hs h' h i hi]
  by_cases hu : e (some i) = 0
  · rw [hu,Nat.cast_zero,zero_smul,map_zero,sub_zero]
    intro t
    rw [mono_at]
    split
    · rw [multi_X,degreeOf_monomial_eq _ _ one_ne_zero,expn_at,hu]
    exact degreeOf_zero _
  have hz : Pi.single (some i) 1 + (e-bit (some i)) = e := add_tsub_cancel_of_le (bit_le hu)
  rw [map_smul,A.integrate_atom,hz,Pi.sub_apply,bit_at,ite_eq_left rfl,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hu),smul_smul,mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr hu),one_smul,sub_self]
  exact fun _ => degreeOf_zero _

end Comparison
end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAParts -/
section
/-!
# The components at a rank cut

At rank r only exterior subsets containing all r normal directions are
needed. On those subsets reading in the original coordinates changes
the local coefficient by a nonzero scalar.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}

variable {k : ℕ} {i : Fin n} {T : Finset (Fin n)}

def part (A : Family n K N) (r : ℕ) (T : Finset (Fin n)) :
    A.FormsP →ₗ[ℂ_[2]] A.ScalarP := (A.atRank r).comp (A.read T)

theorem part_def (A : Family n K N) (r : ℕ) (T : Finset (Fin n)) (f : A.FormsP) :
    A.part r T f = A.atRank r (A.read T f) := rfl

theorem part_tame (A : Family n K N) (r : ℕ) (T : Finset (Fin n)) :
    TameMap (A.part r T) := by
  refine ⟨1,1,0,fun f m c hc h t => ?_⟩
  obtain ⟨s,a⟩ := t
  rw [A.part_def,atRank_apply,Nat.cast_one,pow_zero,one_mul,one_mul,one_mul]
  split
  · exact (A.norm_read T hc h (s,a)).mono le_rfl (Nat.le_succ _)
  exact Tame.zero hc

theorem write_tame (A : Family n K N) (T : Finset (Fin n)) : TameMap (A.write T) := by
  refine ⟨1,1,0,fun f m c hc h t => ?_⟩
  rw [Nat.cast_one,pow_zero,one_mul,one_mul,one_mul]
  exact (A.norm_write T hc h t).mono le_rfl (Nat.le_succ _)

theorem part_coeff {f : A.FormsP} {s : A.FaceT} {a : MonicBase.Tag N}
    {e : Index (Var n)} (ht : covers r T) (hs : s.val.card = r) :
    (A.part r T f (s,a)).coeff (expn e) ≠ 0 ↔ (f (s,a,T)).coeff (expn e) ≠ 0 := by
  rw [part_def,atRank_apply,ite_eq_left hs,A.read_local _ _ _ (ht.axes hs),coeff_smul,
    smul_eq_mul,mul_ne_zero_iff]
  exact and_iff_right (A.diagonal_ne _)

theorem part_rank (A : Family n K N) {f : A.FormsP} {s : A.FaceT} {a : MonicBase.Tag N}
    {e : Index (Var n)} (he : (A.part r T f (s,a)).coeff (expn e) ≠ 0) : s.val.card = r := by
  by_contra hs
  exact he (by rw [A.part_def,atRank_apply,ite_eq_right hs];rfl)

theorem part_zero {f : A.FormsP} (ht : covers r T)
    (hf : ∀ s a e, (f (s,a,T)).coeff (expn e) ≠ 0 → s.val.card = r → False) :
    A.part r T f = 0 := by
  funext ⟨s,a⟩
  apply coeff_ext_zero
  intro e
  by_contra he
  have hs := A.part_rank he
  exact hf s a e ((part_coeff ht hs).mp he) hs

theorem Progress.part {f : A.FormsP} (hf : A.Progress r k (embed _ _ f)) (ht : covers r T) :
    A.part r T f ∈ A.partialSpace r k := by
  refine (A.partial_mem ..).mpr ⟨low_poly.project hf.low T r,?_⟩
  intro i hi hi'
  rw [A.flat_iff]
  rintro ⟨s,a⟩ e he
  have hs := A.part_rank he
  exact ((hf s a T e ((part_coeff ht hs).mp he)).2.2 hs i hi hi').2

theorem Progress.zero {f : A.FormsP} (hf : A.Progress r k (embed _ _ f)) (ht : covers r T)
    {j : Fin n} (hj : r ≤ j.val) (hj' : j.val < k) (hjt : j ∈ T) : A.part r T f = 0 :=
  part_zero ht fun s a e he hs => ((hf s a T e he).2.2 hs j hj hj').1 hjt

theorem Omit.zero {f : A.FormsP} (hf : A.Omit r i (embed _ _ f)) (ht : covers r T)
    (hit : i ∈ T) : A.part r T f = 0 :=
  part_zero ht fun s a e he hs => hf s a T e he hs hit

theorem progress_of_parts {f : A.FormsP} (hl : A.low_poly f)
    (hb : ∀ s a U e, (f (s,a,U)).coeff (expn e) ≠ 0 → s.val.card < r →
      U = A.axes s ∧ ∀ j ∉ A.axes s, e (some j) = 0)
    (hp : ∀ U, covers r U → A.part r U f ∈ A.partialSpace r k)
    (hz : ∀ U, covers r U → ∀ j : Fin n, r ≤ j.val → j.val < k → j ∈ U → A.part r U f = 0) :
    A.Progress r k (embed _ _ f) := by
  intro s a U e he
  refine ⟨hl s a U e he,hb s a U e he,?_⟩
  intro hs j hj hj'
  have hu : covers r U := fun l h => (hl.entry he).1 ((A.axes_iff s l).mpr (h.trans_eq hs.symm))
  have he' := (part_coeff (f:=f) hu hs).mpr he
  exact ⟨fun hjU => he' (by rw [hz U hu j hj hj' hjU];rfl),
    (partial_entry (hp _ hu) he').2.2 _ hj hj'⟩

theorem omit_of_parts {f : A.FormsP} (hl : A.low_poly f)
    (hz : ∀ U, covers r U → i ∈ U → A.part r U f = 0) :
    A.Omit r i (embed _ _ f) := by
  intro s a U e he hs hi
  have hu : covers r U := fun l h => (hl.entry he).1 ((A.axes_iff s l).mpr (h.trans_eq hs.symm))
  exact (part_coeff (f:=f) hu hs).mpr he (by rw [hz U hu hi];rfl)

theorem covers.card_le (ht : covers r T) (hr : r ≤ n) : r ≤ T.card := by
  let h : Fin r → Fin n := fun j => ⟨j.val,j.isLt.trans_le hr⟩
  have hh : Function.Injective h := fun _ _ he => Fin.ext (congrArg (fun z : Fin n => z.val) he)
  have hs : univ.image h ⊆ T := by
    intro j hj
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    exact ht _ l.isLt
  simpa only [card_image_of_injective _ hh,card_univ,Fintype.card_fin] using card_le_card hs

namespace Comparison
variable (C : A.Comparison)

theorem lower_D_zero {s : A.FaceT} (hs : s.val.card < r) (a : MonicBase.Tag N)
    (u : Index (Var n)) {U : Finset (Fin n)} (hu : r < U.card) :
    A.read U (C.D (atom (s,a,A.axes s) u)) = 0 := by
  rw [C.read_D]
  apply sum_eq_zero
  intro j hj
  have hne : (U.erase j).card ≠ (A.axes s).card := by
    have h := card_erase_add_one hj
    have h' : (A.axes s).card ≤ s.val.card := card_image_le
    omega
  rw [A.read_atom,word_level _ _ _ hne,zero_smul,map_zero,smul_zero]

theorem read_progress {f : A.FormsP} (hf : A.Progress r k (embed _ _ f))
    {U : Finset (Fin n)} (hU : covers r U) (hu : r < U.card) :
    A.part r U (C.D f) = ∑ j ∈ U with r ≤ j.val,
      sgn 2 U j • C.block r j (A.part r (U.erase j) f) := by
  let F := (A.part r U).comp C.D
  let G := ∑ j ∈ U with r ≤ j.val,
    sgn 2 U j • (C.block r j).comp (A.part r (U.erase j))
  have hG (g : A.FormsP) : G g = ∑ j ∈ U with r ≤ j.val,
      sgn 2 U j • C.block r j (A.part r (U.erase j) g) := by
    simp only [G,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]
  rw [← hG]
  apply poly_eq F G f
  rintro ⟨s,a,V⟩ u he
  rw [hG]
  change A.atRank r (A.read U (C.D (atom (s,a,V) u))) = _
  by_cases hs : s.val.card < r
  · have hv := ((hf _ _ _ _ he).2.1 hs).1
    subst V
    rw [C.lower_D_zero hs a u hu,map_zero]
    symm
    apply sum_eq_zero
    intro j hj
    have hz : A.part r (U.erase j) (atom (s,a,A.axes s) u) = 0 := by
      apply part_zero (hU.erase (mem_filter.mp hj).2)
      intro t b e he' ht
      rw [atom_coefficient] at he'
      obtain ⟨h,_⟩ := of_not_not fun h => he' (ite_eq_right h)
      exact hs.ne ((congrArg (fun z : A.Tag => z.1.val.card) h).symm.trans ht)
    rw [hz,map_zero,smul_zero]
  have hp : A.supportedFrom r (atom (s,a,V) u) := by
    intro t b W ht
    rw [mono_at,ite_eq_right (fun h => hs
      ((congrArg (fun z : A.Tag => z.1.val.card) h).symm.trans_lt ht))]
  exact C.project_read_D hp (hf.atom he).low U

end Comparison
end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAHom -/
section
/-!
# The homotopy in a single free direction
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}


namespace Comparison
variable (C : A.Comparison) {i : Fin n} {T : Finset (Fin n)}

def integral (r : ℕ) (i : Fin n) (T : Finset (Fin n)) : A.FormsP →ₗ[ℂ_[2]] A.ScalarP :=
  if covers r T ∧ i ∉ T then sgn 2 T i •
      ((C.primitiveAt r i).comp (A.part r (insert i T)))
    else 0

theorem integral_tame (r : ℕ) (i : Fin n) (T : Finset (Fin n)) : TameMap (C.integral r i T) := by
  rw [integral]
  split
  · exact ((C.primitiveAt_tame _ _).comp (A.part_tame ..)).smul _
  exact TameMap.zero

theorem integral_eq (ht : covers r T) (hi : i ∉ T) (f : A.FormsP) :
    C.integral r i T f = sgn 2 T i • C.primitiveAt r i (A.part r (insert i T) f) := by
  rw [integral,ite_eq_left (And.intro ht hi),LinearMap.smul_apply,LinearMap.comp_apply]

theorem integral_zero (h : ¬(covers r T ∧ i ∉ T)) (f : A.FormsP) : C.integral r i T f = 0 := by
  rw [integral,ite_eq_right h,LinearMap.zero_apply]

theorem integral_partial (hi : r ≤ i.val) {f : A.FormsP}
    (hf : A.Progress r i.val (embed _ _ f)) (U : Finset (Fin n)) :
    C.integral r i U f ∈ A.partialSpace r i.val := by
  by_cases h : covers r U ∧ i ∉ U
  · rw [C.integral_eq h.1 h.2]
    exact Submodule.smul_mem _ _ (C.primitiveAt_partial i hi (hf.part (h.1.insert i)))
  rw [C.integral_zero h]
  exact Submodule.zero_mem _

theorem integral_earlier {f : A.FormsP} (hf : A.Progress r i.val (embed _ _ f))
    {j : Fin n} (hj : r ≤ j.val) (hj' : j.val < i.val) (hjt : j ∈ T) :
    C.integral r i T f = 0 := by
  by_cases h : covers r T ∧ i ∉ T
  · rw [C.integral_eq h.1 h.2,hf.zero (h.1.insert i) hj hj' (mem_insert_of_mem hjt),
      map_zero,smul_zero]
  exact C.integral_zero h _

def hom (r : ℕ) (i : Fin n) : Module.End ℂ_[2] A.FormsP :=
  ∑ U, (A.write U).comp (C.integral r i U)

theorem hom_tame (r : ℕ) (i : Fin n) : TameMap (C.hom r i) :=
  TameMap.sum _ _ (fun _ _ => (A.write_tame _).comp (C.integral_tame ..))

theorem hom_at (r : ℕ) (i : Fin n) (f : A.FormsP) (s : A.FaceT)
    (a : MonicBase.Tag N) (U : Finset (Fin n)) :
    C.hom r i f (s,a,U) = (A.diagonal s)⁻¹ • C.integral r i U f (s,a) := by
  rw [hom,LinearMap.sum_apply,Finset.sum_apply]
  simp [LinearMap.comp_apply,write_at]

theorem hom_part (ht : covers r T) {f : A.FormsP}
    (hf : A.scalarLayer r (C.integral r i T f)) :
    A.part r T (C.hom r i f) = C.integral r i T f := by
  funext ⟨s,a⟩
  rw [part_def,atRank_apply]
  split
  · next hs =>
    rw [A.read_local _ _ _ (ht.axes hs),C.hom_at,smul_smul,mul_inv_cancel₀ (A.diagonal_ne _),
      one_smul]
  next hs => exact (hf.rank _ _ hs).symm

theorem hom_supported (hi : r ≤ i.val) {f : A.FormsP}
    (hf : A.Progress r i.val (embed _ _ f)) :
    A.supportedFrom r (C.hom r i f) := by
  intro s a U hs
  have hu : A.scalarLayer r (C.integral r i U f) := (C.integral_partial hi hf U).1
  rw [C.hom_at,hu.rank s a hs.ne,smul_zero]

theorem hom_low (hi : r ≤ i.val) {f : A.FormsP}
    (hf : A.Progress r i.val (embed _ _ f)) : A.low_poly (C.hom r i f) := by
  intro s a U e he
  rw [embed_apply,C.hom_at] at he
  have hu : A.scalarLayer r (C.integral r i U f) := (C.integral_partial hi hf U).1
  by_cases h : covers r U
  · apply hu.write h s a U e
    rwa [embed_apply,A.write_at,ite_eq_left rfl]
  rw [C.integral_zero (fun h' => h h'.1),Pi.zero_apply,smul_zero] at he
  exact (he rfl).elim

theorem hom_deriv_part (hi : r ≤ i.val) {f : A.FormsP}
    (hf : A.Progress r i.val (embed _ _ f)) (ht : covers r T) :
    A.part r T (C.D (C.hom r i f)) =
      ∑ j ∈ T with r ≤ j.val, sgn 2 T j • C.block r j (C.integral r i (T.erase j) f) := by
  rw [part_def,C.project_read_D (C.hom_supported hi hf) (C.hom_low hi hf)]
  apply sum_congr rfl
  intro j hj
  rw [← part_def,C.hom_part (ht.erase (mem_filter.mp hj).2) (C.integral_partial hi hf _).1]

theorem hom_deriv_partial (hi : r ≤ i.val) {f : A.FormsP}
    (hf : A.Progress r i.val (embed _ _ f)) (ht : covers r T) :
    A.part r T (C.D (C.hom r i f)) ∈ A.partialSpace r i.val := by
  rw [C.hom_deriv_part hi hf ht]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
    (C.block_partial (C.integral_partial hi hf _) j (mem_filter.mp hj).2)

theorem hom_deriv_earlier (hi : r ≤ i.val) {f : A.FormsP}
    (hf : A.Progress r i.val (embed _ _ f)) (ht : covers r T)
    {j : Fin n} (hj : r ≤ j.val) (hj' : j.val < i.val) (hjt : j ∈ T) :
    A.part r T (C.D (C.hom r i f)) = 0 := by
  rw [C.hom_deriv_part hi hf ht]
  apply sum_eq_zero
  intro k _
  by_cases hk : k = j
  · subst k
    rw [C.block_zero (C.integral_partial hi hf _) j hj hj',smul_zero]
  rw [C.integral_earlier hf hj hj' (mem_erase.mpr ⟨Ne.symm hk,hjt⟩),map_zero,smul_zero]

theorem hom_deriv_cancel (hi : r ≤ i.val) {f : A.FormsP}
    (hf : A.Progress r i.val (embed _ _ f)) (ht : covers r T) (hit : i ∈ T) :
    A.part r T (C.D (C.hom r i f)) = A.part r T f := by
  rw [C.hom_deriv_part hi hf ht,sum_eq_single_of_mem i (mem_filter.mpr ⟨hit,hi⟩)]
  · rw [C.integral_eq (ht.erase hi) (notMem_erase i _),insert_erase hit,map_smul,
      C.primitiveAt_right i hi (hf.part ht),smul_smul]
    rw [sgn_erase,sgn_self,one_smul]
  intro j _ hji
  have hj : i ∈ T.erase j := mem_erase.mpr ⟨hji.symm,hit⟩
  rw [C.integral_zero (fun h => h.2 hj),map_zero,smul_zero]

end Comparison
end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAOne -/
section
/-!
# Removing a free coordinate

Subtracting the differential of the primitive removes the exterior
component. For closed inputs the companion identity on the other side
of the differential removes dependence on the free polynomial variable.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}


theorem low_poly.sub {f g : A.FormsP} (hf : A.low_poly f) (hg : A.low_poly g) :
    A.low_poly (f-g) := by
  intro s a T e he
  rw [embed_apply,Pi.sub_apply,coeff_sub] at he
  by_cases h : (f (s,a,T)).coeff (expn e) = 0
  · exact hg _ _ _ _ fun hh => he (by rw [h,← embed_apply,hh,sub_zero])
  exact hf _ _ _ _ h

namespace Comparison
variable (C : A.Comparison) {i : Fin n} {T : Finset (Fin n)}

theorem sub_hom_progress (hi : r ≤ i.val) {f : A.FormsP}
    (hf : A.Progress r i.val (embed _ _ f)) :
    A.Progress r i.val (embed _ _ (f - C.D (C.hom r i f))) ∧
      A.Omit r i (embed _ _ (f - C.D (C.hom r i f))) := by
  have hl : A.low_poly (f - C.D (C.hom r i f)) :=
    low_poly.sub hf.low (C.meek _ (C.hom_low hi hf))
  constructor
  · apply progress_of_parts hl
    · intro s a U e he hs
      have hz := C.form_rank (C.hom_supported hi hf) (C.hom_low hi hf) s a U hs
      rw [Pi.sub_apply,hz,sub_zero] at he
      exact (hf s a U e he).2.1 hs
    · intro U hu
      rw [map_sub]
      exact Submodule.sub_mem _ (hf.part hu) (C.hom_deriv_partial hi hf hu)
    intro U hu j hj hj' hjU
    rw [map_sub,hf.zero hu hj hj' hjU,C.hom_deriv_earlier hi hf hu hj hj' hjU,sub_zero]
  apply omit_of_parts hl
  intro U hu hiU
  rw [map_sub,C.hom_deriv_cancel hi hf hu hiU,sub_self]

theorem part_closed (hi : r ≤ i.val) {f : A.FormsP}
    (hf : A.Progress r i.val (embed _ _ f)) (ho : A.Omit r i (embed _ _ f))
    (ht : covers r T) (hit : i ∉ T) :
    A.part r (insert i T) (C.D f) = sgn 2 T i • C.block r i (A.part r T f) := by
  have hc : r < (insert i T).card := by
    rw [card_insert_of_notMem hit]
    exact Nat.lt_succ_of_le (ht.card_le (hi.trans i.isLt.le))
  rw [C.read_progress hf (ht.insert i) hc,
    sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_insert_self ..,hi⟩),sgn_insert,erase_insert hit]
  intro j hj hji
  have h : i ∈ (insert i T).erase j := mem_erase.mpr ⟨hji.symm,mem_insert_self ..⟩
  rw [ho.zero ((ht.insert i).erase (mem_filter.mp hj).2) h,map_zero,smul_zero]

theorem hom_closed (hi : r ≤ i.val) {f : A.FormsP}
    (hf : A.Progress r i.val (embed _ _ f)) (ho : A.Omit r i (embed _ _ f))
    (ht : covers r T) :
    A.flat i (A.part r T (f - C.hom r i (C.D f))) := by
  rw [map_sub]
  by_cases hit : i ∈ T
  · have hz : C.integral r i T (C.D f) = 0 := C.integral_zero (fun h => h.2 hit) _
    have hl : A.scalarLayer r (C.integral r i T (C.D f)) := by
      rw [hz];exact (A.Layer r).zero_mem
    rw [ho.zero ht hit,C.hom_part ht hl,hz,sub_zero]
    exact fun _ => degreeOf_zero _
  have he : C.integral r i T (C.D f) = C.primitiveAt r i (C.block r i (A.part r T f)) := by
    rw [C.integral_eq ht hit,C.part_closed hi hf ho ht hit,map_smul,smul_smul,sgn_self,one_smul]
  have hl : A.scalarLayer r (C.integral r i T (C.D f)) := by
    rw [he]
    exact (C.primitiveAt_partial i hi (C.block_partial (hf.part ht) i hi)).1
  rw [C.hom_part ht hl,he]
  exact C.primitiveAt_left i hi (hf.part ht)

theorem sub_hom_constant (hi : r ≤ i.val) {f : A.FormsP}
    (hf : A.Progress r i.val (embed _ _ f)) (ho : A.Omit r i (embed _ _ f)) :
    A.ConstantAt r i (embed _ _ (f - C.hom r i (C.D f))) := by
  intro s a U e he hs hu
  exact (A.flat_iff i _).mp (C.hom_closed hi hf ho hu) (s,a) e ((part_coeff hu hs).mpr he)

def homD (r : ℕ) (i : Fin n) : Module.End ℂ_[2] A.FormsD := (C.hom_tame r i).extend

theorem sub_homD_progress (hi : r ≤ i.val) {x : A.FormsD} (hx : A.Progress r i.val x) :
    A.Progress r i.val (x - C.tame.extend (C.homD r i x)) ∧
      A.Omit r i (x - C.tame.extend (C.homD r i x)) := by
  let F := LinearMap.id - C.tame.extend.comp (C.homD r i)
  have hF : Regular F := Regular.id.sub (C.tame.regular.comp (C.hom_tame r i).regular)
  have h (t : A.FaceT) (b : MonicBase.Tag N) (U : Finset (Fin n)) (v : Index (Var n))
      (hv : (F x (t,b,U)).val v ≠ 0) :
      A.Allowed r i.val t U v ∧ (t.val.card = r → i ∉ U) := by
    obtain ⟨⟨s,a,T⟩,e,he,hv'⟩ := support_image hF hv
    rw [show F = _ from rfl,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
      homD,TameMap.extend_embed,TameMap.extend_embed,← map_sub] at hv'
    obtain ⟨hp,ho⟩ := C.sub_hom_progress hi (hx.atom he)
    exact ⟨hp t b U v hv',ho t b U v hv'⟩
  exact ⟨fun t b U v hv => (h t b U v hv).1,fun t b U v hv => (h t b U v hv).2⟩

theorem constant_of_closed (hi : r ≤ i.val) {x : A.FormsD} (hx : A.Progress r i.val x)
    (ho : A.Omit r i x) (hz : C.tame.extend x = 0) : A.ConstantAt r i x := by
  let F := LinearMap.id - (C.homD r i).comp C.tame.extend
  have hF : Regular F := Regular.id.sub ((C.hom_tame r i).regular.comp C.tame.regular)
  have hfx : F x = x := by
    rw [show F = _ from rfl,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
      hz,map_zero,sub_zero]
  rw [← hfx]
  intro t b U v hv
  obtain ⟨⟨s,a,T⟩,e,he,hv'⟩ := support_image hF hv
  rw [show F = _ from rfl,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,homD,
    TameMap.extend_embed,TameMap.extend_embed,← map_sub] at hv'
  exact C.sub_hom_constant hi (hx.atom he) (ho.atom he) t b U v hv'

end Comparison
end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end
