import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Pull

namespace SixBridge.Layers
noncomputable section
open Equiv AddSubgroup CaySq
variable {V : Type} [AddCommGroup V] [Fintype V]
  {K : AddSubgroup V} {a : V} {m : ℕ}

lemma generator_mod (h : zmultiples a = ⊤) (K : AddSubgroup V) :
    addOrderOf (QuotientAddGroup.mk' K a) = K.index := by
  apply addOrderOf_eq_card_of_zmultiples_eq_top
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective K y
  obtain ⟨i,rfl⟩ := mem_zmultiples_iff.mp (show x ∈ zmultiples a by rw [h]; trivial)
  rw [map_zsmul]
  exact zsmul_mem (mem_zmultiples _) _

def twist (K : AddSubgroup V) (a : V) : K := ⟨K.index • a,K.nsmul_index_mem _⟩

lemma twist_all (h : zmultiples a = ⊤) (K : AddSubgroup V) :
    zmultiples (twist K a) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := mem_zmultiples_iff.mp
    (show x.val ∈ zmultiples a by rw [h];trivial)
  have div : (K.index : ℤ) ∣ i := by
    rw [← generator_mod h K,addOrderOf_dvd_iff_zsmul_eq_zero,← map_zsmul,hi]
    exact (QuotientAddGroup.eq_zero_iff _).mpr x.property
  obtain ⟨t,ht⟩ := div
  apply mem_zmultiples_iff.mpr
  refine ⟨t,Subtype.ext ?_⟩
  rw [coe_zsmul]
  change t • K.index • a = x.val
  rw [ht,mul_comm,mul_smul,natCast_zsmul] at hi
  exact hi

structure Deck (m : ℕ) (K : AddSubgroup V) (a : V) where
  e : Board m K ≃ V
  val : ∀ i x, e (i,x) = i.val • a + x.val
  num : K.index = m+1

lemma deck (h : zmultiples a = ⊤) (n : K.index = m+1) : Nonempty (Deck m K a) := by
  classical
  let _ := Fintype.ofFinite K
  let f (z : Board m K) := z.1.val • a + z.2.val
  have mod (i : Fin (m+1)) (x : K) :
      QuotientAddGroup.mk' K (f (i,x)) = i.val • QuotientAddGroup.mk' K a := by
    have eq : QuotientAddGroup.mk' K x.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr x.property
    simp [f,map_nsmul,eq]
  have bi : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ eq
      have u := congrArg (QuotientAddGroup.mk' K) eq
      rw [mod,mod,nsmul_eq_nsmul_iff_modEq,generator_mod h,n] at u
      have ij := Fin.ext (u.eq_of_lt_of_lt i.isLt j.isLt)
      subst j
      exact Prod.ext rfl (Subtype.ext (add_left_cancel eq))
    · rw [Fintype.card_prod,Fintype.card_fin,← n,← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card,index_mul_card]
  exact ⟨⟨Equiv.ofBijective f bi,fun _ _ => rfl,n⟩⟩

namespace Deck
variable (D : Deck m K a)

lemma climb : Climb m (Equiv.addRight (twist K a)) (via D.e (Equiv.addRight a)) := by
  constructor
  · intro i x
    apply D.e.injective
    rw [via_act,D.val,D.val]
    simp only [Fin.val_castSucc,Fin.val_succ,Equiv.coe_addRight,succ_nsmul]
    abel
  · intro x
    apply D.e.injective
    rw [via_act,D.val,D.val]
    simp only [Equiv.coe_addRight,Fin.val_last,Fin.val_zero,zero_smul,zero_add,coe_add,twist,
      D.num,succ_nsmul]
    abel

lemma across (b : K) : via D.e (Equiv.addRight b.val) = lay m (Equiv.addRight b) := by
  ext ⟨i,x⟩ : 1
  apply D.e.injective
  rw [via_act]
  change D.e (i,x) + b.val = D.e (i,x+b)
  rw [D.val,D.val,coe_add,add_assoc]

lemma horiz (b : K) : pull D.e (strand b.val) = circle (lay m (Equiv.addRight b)) := by
  rw [strand_circle,pull_circle,D.across]

end Deck

lemma lay_eval {X : Type} (p : Perm X) (i j : Fin (m+1)) (x y : X) :
    circle (lay m p) (i,x) (j,y) = if i=j then circle p x y else 0 := by
  by_cases e : i=j
  · subst j
    simp [circle,lay]
  · simp [circle,bit,lay,e,Ne.symm e]

lemma lay_sum {X : Type} {p q r s : Perm X}
    (eq : circle p + circle q = circle r + circle s) (m : ℕ) :
    circle (lay m p) + circle (lay m q) = circle (lay m r) + circle (lay m s) := by
  funext ⟨i,x⟩ ⟨j,y⟩
  simp only [Pi.add_apply,lay_eval]
  split
  · exact congrFun (congrFun eq x) y
  · rfl

end
end SixBridge.Layers
