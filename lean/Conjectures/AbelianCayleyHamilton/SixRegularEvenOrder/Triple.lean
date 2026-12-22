import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Switching

namespace SixBridge
noncomputable section
open Equiv Finset HamTorus CaySq AddSubgroup
variable {V : Type} [AddCommGroup V] [Fintype V] {S : Finset V} {a b c : V}

def Goal (S : Finset V) := HamDecomp.PermDecomp (cay S) 3
def span2 (a b : V) := zmultiples a ⊔ zmultiples b

structure Triple (S : Finset V) (a b c : V) : Prop where
  good : Good S 3
  ab : Directions a b
  ac : Directions a c
  bc : Directions b c
  mem : ∀ x, x ∈ S ↔ x = a ∨ x = -a ∨ x = b ∨ x = -b ∨ x = c ∨ x = -c

structure Free (S : Finset V) : Prop where
  good : Good S 3
  clean : ∀ u ∈ S, u + u ≠ 0
  small : ∀ u ∈ S, ∀ K : AddSubgroup V, (∀ v ∈ S, v ≠ u → v ≠ -u → v ∈ K) →
    Nat.card K ≤ 16 → Goal S

lemma Good.val {k} (g : Good S k) : CaySq.Valid S k :=
  ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2⟩

lemma Free.dirs (F : Free S) (ha : a ∈ S) (hb : b ∈ S) (e : b ≠ a) (f : b ≠ -a) :
    Directions a b := by
  exact ⟨fun x => F.good.2.1 (x ▸ ha),fun x => F.good.2.1 (x ▸ hb),
    fun h => F.clean a ha (eq_neg_iff_add_eq_zero.mp h),
    fun h => F.clean b hb (eq_neg_iff_add_eq_zero.mp h),e.symm,
    fun h => f (by rw [h,neg_neg])⟩

lemma Free.triple (F : Free S) (ha : a ∈ S) : ∃ b c, Triple S a b c := by
  classical
  have n : S.card = 6 := F.good.2.2.2.1
  have neg := F.good.2.2.1
  obtain ⟨b,hb,e⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,-a} : Finset V).card < S.card by
      have := card_insert_le a ({-a} : Finset V); rw [card_singleton] at this; omega)
  simp only [mem_insert,mem_singleton,not_or] at e
  have ab := F.dirs ha hb e.1 e.2
  have negab : -a ≠ b := Ne.symm e.2
  have card4 : ({a,-a,b,-b} : Finset V).card = 4 := by
    simp [card_insert_of_notMem,ab.ab,ab.anb,ab.a2,ab.b2,negab]
  obtain ⟨c,hc,g⟩ := exists_mem_notMem_of_card_lt_card (card4.trans_lt (by omega : 4 < S.card))
  simp only [mem_insert,mem_singleton,not_or] at g
  have ac := F.dirs ha hc g.1 g.2.1
  have bc := F.dirs hb hc g.2.2.1 g.2.2.2
  have card6 : ({a,-a,b,-b,c,-c} : Finset V).card = 6 := by
    simp [card_insert_of_notMem,ab.ab,ab.anb,ab.a2,ab.b2,negab,
      ac.ab,ac.anb,ac.b2,bc.ab,bc.anb,Ne.symm g.2.1,Ne.symm g.2.2.2]
  have sub : ({a,-a,b,-b,c,-c} : Finset V) ⊆ S := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | apply neg;assumption
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨b,c,F.good,ab,ac,bc,fun x => by rw [← eq];simp⟩

lemma Triple.flip (D : Triple S a b c) : Triple S a c b := by
  refine ⟨D.good,D.ac,D.ab,D.bc.flip,?_⟩
  intro x; rw [D.mem]; tauto

lemma Triple.rotate (D : Triple S a b c) : Triple S b c a := by
  refine ⟨D.good,D.bc,D.ab.flip,D.ac.flip,?_⟩
  intro x; rw [D.mem]; tauto

lemma Triple.first (D : Triple S a b c) : a ∈ S := (D.mem _).mpr (.inl rfl)

lemma Triple.rest (D : Triple S a b c) (x) (hx : x ∈ S) (xa : x ≠ a) (xn : x ≠ -a) :
    x ∈ span2 b c := by
  have hb : b ∈ span2 b c := (show zmultiples b ≤ span2 b c from le_sup_left) (mem_zmultiples _)
  have hc : c ∈ span2 b c := (show zmultiples c ≤ span2 b c from le_sup_right) (mem_zmultiples _)
  rcases (D.mem _).mp hx with h|h|rfl|rfl|rfl|rfl
  · exact (xa h).elim
  · exact (xn h).elim
  · exact hb
  · exact neg_mem hb
  · exact hc
  · exact neg_mem hc

lemma Triple.sum (D : Triple S a b c) : adjNet (cay S) = strand a + strand b + strand c := by
  classical
  have sub : ({a,b,c} : Finset V) ⊆ S := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact D.first
    · exact D.rotate.first
    · exact D.rotate.rotate.first
  have neg : Oriented ({a,b,c} : Finset V) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx ⊢
    rcases hx with rfl|rfl|rfl <;>
      simp [neg_eq_iff_eq_neg,D.ab.a2,D.ab.b2,D.ac.b2,D.ab.anb,D.ac.anb,D.bc.anb,
        D.ab.flip.anb,D.ac.flip.anb,D.bc.flip.anb]
  have cover (x) (hx : x ∈ S) : x ∈ ({a,b,c} : Finset V) ∨ -x ∈ ({a,b,c} : Finset V) := by
    rw [D.mem] at hx
    simpa only [mem_insert,mem_singleton,neg_eq_iff_eq_neg] using
      (show (x=a ∨ x=b ∨ x=c) ∨ x= -a ∨ x= -b ∨ x= -c by tauto)
  rw [D.good.val.directions sub neg cover,fabric,sum_insert (by simp [D.ab.ab,D.ac.ab]),
    sum_pair D.bc.ab,add_assoc]

lemma span2_iff : span2 a b = ⊤ ↔ Spans a b := by
  constructor
  · intro h x
    have hx : x ∈ span2 a b := by rw [h]; trivial
    obtain ⟨y,hy,z,hz,e⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨i,rfl⟩ := mem_zmultiples_iff.mp hy
    obtain ⟨j,rfl⟩ := mem_zmultiples_iff.mp hz
    exact ⟨i,j,e.symm⟩
  · intro h
    apply top_unique
    intro x _
    obtain ⟨i,j,rfl⟩ := h x
    exact AddSubgroup.mem_sup.mpr ⟨_,zsmul_mem (mem_zmultiples _) _,_,
      zsmul_mem (mem_zmultiples _) _,rfl⟩

open AlspachSixReg SectionFour
variable {A : FinAbelianGroup} {W : SixRegCayley A}

lemma backToMath (t : HasThreeHamiltonDecomp A W) : Goal (steps W) := by
  have matchG (x y : Point A) : (cay (steps W)).Adj x y ↔ CayleyAdj A W.gens (idx A x) (idx A y) := by
    rw [cay,adj_sum (valid W)]
    constructor
    · rintro ⟨z,hz,eq⟩
      obtain ⟨i,rfl⟩ := (mem_steps W _).mp hz
      exact ⟨i,eq⟩
    · rintro ⟨i,eq⟩
      exact ⟨W.gens i,(mem_steps W _).mpr ⟨i,rfl⟩,eq⟩
  obtain ⟨t⟩ := ofSix (idx A) matchG t
  exact t.perms

lemma freeData (h : InvFree W) : Free (steps W) := by
  classical
  refine ⟨valid W,clean h,?_⟩
  intro u hu K sub small
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at small
  let f : K → Fin 16 := fun x => Fin.castLE small (Fintype.equivFin K x)
  have inj : Function.Injective f := by
    intro x y e
    apply (Fintype.equivFin K).injective
    exact Fin.ext (congrArg (@Fin.val 16) e)
  have mem (x : Fin A.order) (p : ComplementMember A W u x) : x ∈ K := by
    induction p with
    | zero => exact K.zero_mem
    | step i _ a b ih => exact K.add_mem ih (sub _ ((mem_steps W _).mpr ⟨i,rfl⟩) a b)
  apply backToMath
  apply theorem2_small_quartic_fibres A W u ((mem_steps W _).mp hu) (clean h _ hu)
  refine ⟨fun i => idx A (Function.invFun f i).val,?_⟩
  intro x hx
  let v : K := ⟨x,mem x hx⟩
  exact ⟨f v,by dsimp only; rw [Function.leftInverse_invFun inj v];rfl⟩

end
end SixBridge
