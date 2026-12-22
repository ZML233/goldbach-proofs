import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Indices
import Conjectures.AbelianCayleyHamilton.FourRegularComplete

namespace SixBridge
open AlspachSixReg SimpleGraph AddSubgroup HamTorus
open Conjectures.AbelianCayleyHamilton

section
variable {V : Type} [AddCommGroup V] [DecidableEq V] {a b : V}
def four (a b : V) : Finset V := {a,-a,b,-b}

lemma mem4 (x a b : V) : x ∈ four a b ↔ x = a ∨ x = -a ∨ x = b ∨ x = -b := by
  simp [four]

lemma good4 (d : Directions a b) (c : closure (four a b : Set V) = ⊤) : Good (four a b) 2 := by
  have negab : -a ≠ b := fun h => d.anb (by rw [← h,neg_neg])
  refine ⟨by decide,?_,?_,?_,c⟩
  · simp [mem4,Ne.symm d.a0,Ne.symm d.b0,eq_neg_iff_add_eq_zero,d.a0,d.b0]
  · intro x h
    rw [mem4] at h ⊢
    rcases h with rfl|rfl|rfl|rfl <;> simp
  · simp [four,Finset.card_insert_of_notMem,d.ab,d.anb,d.a2,d.b2,negab]

lemma fourFull (h : Spans a b) : closure (four a b : Set V) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i,j,rfl⟩ := h x
  have ha : a ∈ closure (four a b : Set V) := subset_closure (by simp [four])
  have hb : b ∈ closure (four a b : Set V) := subset_closure (by simp [four])
  exact add_mem (zsmul_mem ha _) (zsmul_mem hb _)

lemma solve4 [Fintype V] (h : Good (four a b) 2) :
    HamDecomp.PermDecomp (addCayley (four a b : Set V)) 2 := by
  have le := Finset.card_le_univ (four a b)
  rw [h.2.2.2.1] at le
  apply (HamDecomp.perm_iff _ _ (by omega)).mp
  exact FourRegularComplete V _ h
end

theorem ids {V : Type} {n : ℕ} {G : SimpleGraph V} (E : EdgeIdGraph n (2*n))
    (f : V ≃ Fin n) (t : Tours G n 2)
    (give : ∀ u v, G.Adj u v → ∃ e, s(f u,f v) = s((E.ends e).1,(E.ends e).2)) :
    HasEdgeIdTwoDecomp E := by
  let w (c : Fin 2) := (t.f c).trans f
  have bij (c) : IsBijective (w c) := ⟨fun _ _ h => (w c).injective h,(w c).surjective⟩
  choose e he using fun c i => give _ _ (t.adj c i)
  have inj (c) : Function.Injective (e c) :=
    TwoInv.stepInj t.large (w c) (bij c) (e c) E.ends
      (fun i => TwoInv.usame.mpr (Sym2.eq_iff.mp (he c i)))
  have sep (c d) (h : c ≠ d) (i j) (eq : e c i = e d j) : False := by
    have a := he c i
    rw [eq,← he d j,Sym2.eq_iff] at a
    apply t.disj c d h i j
    rw [Sym2.eq_iff]
    rcases a with ⟨r,s⟩|⟨r,s⟩
    · exact Or.inl ⟨f.injective r,f.injective s⟩
    · exact Or.inr ⟨f.injective r,f.injective s⟩
  have all : Function.Bijective (fun z : Fin 2 × Fin n => e z.1 z.2) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp⟩
    rintro ⟨c,i⟩ ⟨d,j⟩ eq
    have eq' : c = d := by_contra fun h => sep c d h i j eq
    subst d
    exact Prod.ext rfl (inj c eq)
  refine ⟨⟨t.large,fun c => w c,e,fun c =>
    ⟨t.large,bij c,inj c,fun i => Sym2.eq_iff.mp (he c i)⟩,sep 0 1 (by decide),?_⟩⟩
  intro r
  obtain ⟨⟨c,i⟩,h⟩ := all.2 r
  exact ⟨c,i,h⟩

theorem bfm : BFM89Hypothesis := by
  intro A a' b' ha hb ha2 hb2 ab anb conn
  let a : Point A := a'
  let b : Point A := b'
  have D : Directions a b := ⟨ha,hb,fun h => ha2 (eq_neg_iff_add_eq_zero.mp h),
    fun h => hb2 (eq_neg_iff_add_eq_zero.mp h),ab,anb⟩
  have h : Good (four a b) 2 := by
    apply good4 D
    apply top_unique
    intro x _
    apply fromReach (A:=A) _ (conn A.zero x) (zero_mem _)
    intro i
    apply AddSubgroup.subset_closure
    apply (mem4 _ a b).mpr
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have le := Finset.card_le_univ (four a b)
  rw [h.2.2.2.1,count] at le
  obtain ⟨t⟩ := makeTours (count A) (by omega) (solve4 h)
  apply ids _ (idx A) t
  intro x y edge
  obtain ⟨z,hz,rfl⟩ := (adj_sum h _ _).mp edge
  rcases (mem4 z a b).mp hz with eq|eq|eq|eq <;> rw [eq]
  · refine ⟨TwoInv.block (0,idx A x),?_⟩
    rw [TwoInv.pairEnds]; rfl
  · refine ⟨TwoInv.block (0,idx A (x + -a)),?_⟩
    rw [TwoInv.pairEnds,Sym2.eq_iff]
    exact Or.inr ⟨show x = x + -a + a by abel,rfl⟩
  · refine ⟨TwoInv.block (1,idx A x),?_⟩
    rw [TwoInv.pairEnds]; rfl
  · refine ⟨TwoInv.block (1,idx A (x + -b)),?_⟩
    rw [TwoInv.pairEnds,Sym2.eq_iff]
    exact Or.inr ⟨show x = x + -b + b by abel,rfl⟩

end SixBridge
