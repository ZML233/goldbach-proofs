import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Present

/- SPDX-License-Identifier: Apache-2.0

Two packets are placed inside one copy of the standard tree. The first
label records the parameter, or its negative minus the old label. This
identifies the exceptional points when testing closures of countable sets.
-/

open Set Filter Function Ordinal Cardinal Topology
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

open K

theorem freeBase : base.free := free_of_short not_long_zero

def smallHalf := Wings base 0

def intoSmall : Chart K smallHalf := wing base freeBase 0

def intoOther : Chart K smallHalfᶜ :=
  move_first.choose.start (K.changeLabel (Homeomorph.neg C))

theorem intoSmall_first (x : K) : first (intoSmall x) = 0 :=
  wing_first (intoSmall.mem _)

theorem intoOther_first (x : K) : first (intoOther x) = -x.first :=
  (move_first.choose_spec _).trans (twist_first (Homeomorph.neg C) x)

theorem halves_disjoint (v w : K) : intoSmall v ≠ intoOther w := by
  intro e
  exact intoOther.mem w (e ▸ intoSmall.mem v)

def number : Slot → ℕ
  | (0,j) => j
  | (k+1,j) => Nat.pair k j

def halves : Slot × K → ℕ × K
  | ((0,j),v) => (j,intoSmall v)
  | ((k+1,j),v) => (Nat.pair k j,intoOther v)

theorem halves_bij : Bijective halves := by
  constructor
  · rintro ⟨⟨_|k,j⟩,v⟩ ⟨⟨_|m,l⟩,w⟩ h
    · have e := Prod.mk.inj h
      have hf : v = w := intoSmall.inj e.2
      have hj : j = l := e.1
      rw [hf,hj]
    · exact (halves_disjoint v w (Prod.mk.inj h).2).elim
    · exact (halves_disjoint w v (Prod.mk.inj h.symm).2).elim
    have hf : v = w := intoOther.inj (Prod.mk.inj h).2
    have he : (k,j) = (m,l) := Nat.pairEquiv.injective (Prod.mk.inj h).1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [hf]
  · rintro ⟨i,x⟩
    by_cases h : x ∈ smallHalf
    · obtain ⟨v,rfl⟩ := intoSmall.obtain_mem h
      exact ⟨((0,i),v),rfl⟩
    obtain ⟨v,rfl⟩ := intoOther.obtain_mem h
    exact ⟨(((Nat.unpair i).1+1,(Nat.unpair i).2),v),Prod.ext (Nat.pair_unpair _) rfl⟩

def halvesAt (t : C) : Slot × K ≃ ℕ × K :=
  (Equiv.prodCongr (Equiv.refl _) (T (-t)).toEquiv).trans
    ((Equiv.ofBijective _ halves_bij).trans (Equiv.prodCongr (Equiv.refl _) (T t).toEquiv))

def portion (t : C) (i : Slot) (x : K) := (halvesAt t (i,x)).2

theorem halvesAt_eq (t : C) (i : Slot) (x : K) :
    halvesAt t (i,x) = (number i,portion t i x) := by
  rcases i with ⟨_|k,j⟩ <;> rfl

theorem portion_zero (t : C) (j : ℕ) (v : K) :
    portion t (0,j) v = T t (intoSmall (T (-t) v)) := rfl

theorem portion_succ (t : C) (k j : ℕ) (v : K) :
    portion t (k+1,j) v = T t (intoOther (T (-t) v)) := rfl

theorem portion_zero_first (t : C) (j : ℕ) (v : K) :
    first (portion t (0,j) v) = t := by
  rw [portion_zero,T_first,intoSmall_first,zero_add]

theorem triple_neg (t : C) : t+t = -t := by
  funext n
  exact (show ∀ z : ZMod 3, z+z = -z from by decide) (t n)

theorem portion_succ_first (t : C) (k j : ℕ) (v : K) :
    first (portion t (k+1,j) v) = -v.first-t := by
  rw [portion_succ,T_first,intoOther_first,T_first,neg_add,neg_neg,add_assoc,triple_neg,sub_eq_add_neg]

theorem portion_T (t d : C) (i : Slot) (v : K) :
    portion (t+d) i (T d v) = T d (portion t i v) := by
  have h : d + -(t+d) = -t := by abel
  rcases i with ⟨_|k,j⟩ <;> simp only [portion_zero,portion_succ,T_add,h]



theorem chart_half {S : Set K} (e : Chart K S) (t : C) (h : IsClopen S) :
    Continuous (fun v => T t (e (T (-t) v))) ∧
      IsClopen (range fun v => T t (e (T (-t) v))) := by
  have he : range (fun v => T t (e (T (-t) v))) = (T t) '' S := by
    change range ((T t) ∘ (e.val ∘ T (-t))) = _
    rw [range_comp,range_comp,(T (-t)).surjective.range_eq,image_univ,e.onto]
  rw [he]
  exact ⟨(T t).continuous.comp (e.cont.comp (T (-t)).continuous),
    (T t).isClosedMap _ h.1,(T t).isOpenMap _ h.2⟩

theorem portion_prop (t : C) (i : Slot) :
    Continuous (portion t i) ∧ IsClopen (range (portion t i)) := by
  rcases i with ⟨_|k,j⟩
  · exact chart_half intoSmall t (clopen_ord _ _)
  exact chart_half intoOther t (clopen_ord _ _).compl

namespace Form

variable (P : Form Slot) (t : C)

def mix : K ≃ K :=
  P.e.symm.trans ((Equiv.prodCongr (Equiv.refl K) (Equiv.optionCongr (halvesAt t))).trans std.e)

theorem mix_tip (u : K) : P.mix t (P.tip u) = std.tip u := by
  unfold mix tip
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem mix_part (u : K) (i : Slot) (v : K) :
    P.mix t (P.part u i v) = std.part u (number i) (portion t i v) := by
  unfold mix part
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  change std.e (u,some (halvesAt t (i,v))) = _
  rw [halvesAt_eq]

theorem mix_down (x : K) : std.down (P.mix t x) = P.down x := by
  rcases P.view x with ⟨u,rfl⟩|⟨u,i,v,rfl⟩
  · rw [mix_tip,std.down_tip,P.down_tip]
  rw [mix_part,std.down_part,P.down_part]

theorem inv_down (x : K) : P.down ((P.mix t).symm x) = std.down x := by
  rw [← mix_down P t,Equiv.apply_symm_apply]

theorem mix_up (f : K → K) (x : K) :
    P.mix t (P.up f x) = std.up f (P.mix t x) := by
  rcases P.view x with ⟨u,rfl⟩|⟨u,i,v,rfl⟩
  · rw [P.up_tip,mix_tip,mix_tip,std.up_tip]
  rw [P.up_part,mix_part,mix_part,std.up_part]

theorem mix_T (h : P.Natural) (d : C) (x : K) :
    P.mix (t+d) (T d x) = T d (P.mix t x) := by
  rcases P.view x with ⟨u,rfl⟩|⟨u,i,v,rfl⟩
  · rw [h.tip_T,mix_tip,mix_tip,std_natural.tip_T]
  rw [h.part_T,mix_part,mix_part,std_natural.part_T,portion_T]

def mixPart (u : K) (i : Slot) : Chart K ((P.mix t).symm ⁻¹' P.region u i) where
  val := P.mix t ∘ P.part u i
  cont := by
    have e : P.mix t ∘ P.part u i = std.part u (number i) ∘ portion t i :=
      funext (P.mix_part t u i)
    rw [e]
    exact (std.part_cont _ _).comp (portion_prop t i).1
  inj := (P.mix t).injective.comp (P.part_inj u i)
  onto := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      rw [mem_preimage,comp_apply,Equiv.symm_apply_apply]
      exact P.part_mem _ _ _
    · rintro ⟨v,hv⟩
      exact ⟨v,(congrArg (P.mix t) hv).trans ((P.mix t).apply_symm_apply _)⟩

theorem inv_clopen (u : K) (i : Slot) : IsClopen ((P.mix t).symm ⁻¹' P.region u i) := by
  let a := P.mixPart t u i
  have e : a.val = std.part u (number i) ∘ portion t i := funext (P.mix_part t u i)
  have g := a.onto
  rw [e,range_comp] at g
  rw [← g]
  exact (std.chart u (number i)).clopen_image (std.clopen _ _).2 (portion_prop t i).2

theorem inv_cont : Continuous (P.mix t).symm := by
  refine P.cont_of_parts ?_ (fun u i => ⟨P.inv_clopen t u i,?_⟩)
  · have e : P.down ∘ (P.mix t).symm = std.down := funext (P.inv_down t)
    rw [e]
    exact std.cont
  let a := P.mixPart t u i
  refine ((P.part_cont u i).comp_continuousOn a.back_cont).congr ?_
  intro x hx
  obtain ⟨v,rfl⟩ := a.obtain_mem hx
  rw [comp_apply,a.back_apply]
  exact (P.mix t).symm_apply_apply _

def bridge : K ≃ₜ K :=
  Continuous.homeoOfEquivCompactToT2 (f := (P.mix t).symm) (P.inv_cont t)

theorem bridge_down (x : K) : P.down (P.bridge t x) = std.down x := P.inv_down t x

theorem bridge_up (f : K → K) (x : K) :
    P.bridge t (std.up f x) = P.up f (P.bridge t x) := by
  apply (P.mix t).injective
  rw [mix_up]
  exact ((P.mix t).apply_symm_apply _).trans
    (congrArg (std.up f) ((P.mix t).apply_symm_apply x)).symm

theorem bridge_T (h : P.Natural) (d : C) (x : K) :
    P.bridge (t+d) (T d x) = T d (P.bridge t x) := by
  apply (P.mix (t+d)).injective
  rw [mix_T _ _ h]
  exact ((P.mix _).apply_symm_apply _).trans
    (congrArg (T d) ((P.mix t).apply_symm_apply x)).symm

end Form


def passAt (t : C) (n : ℕ) := (layers n).bridge t

def sight (t : C) (n : ℕ) (x : K) := passAt t n (piAt (n+1) x)

theorem sight_cont (t : C) (n : ℕ) : Continuous (sight t n) :=
  (passAt t n).continuous.comp (pi_cont (n+1))

theorem sight_inv (t : C) (n : ℕ) (x : K) :
    (layers n).mix t (sight t n x) = piAt (n+1) x :=
  ((layers n).mix t).apply_symm_apply _

theorem sight_T (t : C) (n : ℕ) (d : C) (x : K) :
    sight (t+d) n (T d x) = T d (sight t n x) := by
  rw [sight,pi_T,sight]
  exact (layers n).bridge_T _ (layers_natural n) _ _

theorem sight_pi {m n : ℕ} (h : m ≤ n) (t : C) (x : K) :
    piAt m (sight t n x) = piAt m x :=
  pi_lower h (((layers n).bridge_down _ _).trans (pi_prev n x))

theorem sight_sight {m n : ℕ} (h : m < n) (t b : C) (x : K) :
    sight t m (sight b n x) = sight t m x := by
  rw [sight,sight_pi h]
  rfl

theorem sight_lift {m n : ℕ} (h : m ≤ n) (t : C) (f : K → K) (x : K) :
    sight t n ((layers m).up f x) = (layers m).up f (sight t n x) := by
  obtain ⟨g,hg⟩ := up_lower h f
  have a : piAt (n+1) ((layers n).up g x) = std.up g (piAt (n+1) x) := by
    rw [← (layers n).up_next]
    exact (layers n).next.up_down _ _
  rw [hg,sight,a,sight]
  exact (layers n).bridge_up _ _ _

def innerLabel (x : K) : C :=
  match std.rest x with
  | none => 0
  | some (_,v) => v.first

theorem innerLabel_part (u : K) (j : ℕ) (v : K) :
    innerLabel (std.part u j v) = v.first := by
  rw [innerLabel,std.rest_part]

theorem sight_fresh (t : C) (n : ℕ) (x : K) {u v : K} {j : ℕ}
    (h : sight t n x = (layers n).part u (0,j) v) :
    innerLabel (piAt (n+1) x) = t := by
  rw [← sight_inv t,h,Form.mix_part,innerLabel_part,portion_zero_first]

theorem sight_rise (t : C) (n : ℕ) (x : K) {u v : K} {k j : ℕ}
    (h : sight t n x = (layers n).part u (k+1,j) v) :
    innerLabel (piAt (n+1) x) = -v.first-t := by
  rw [← sight_inv t,h,Form.mix_part,innerLabel_part,portion_succ_first]

end BranchSpace

