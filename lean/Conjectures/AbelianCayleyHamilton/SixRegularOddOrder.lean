import Conjectures.AbelianCayleyHamilton.SixRegularOddOrder.Placement
import Conjectures.AbelianCayleyHamilton.SixRegularOddOrder.Vertical

section

namespace HamSix
open Equiv
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] {m n : ℕ} [NeZero m] {a : A} {π : A → Q}
    {B C : Perm A} {L : Board a π B n m} {R : Board a π C n m}
    {x y z : ℕ} {d e : ℕ} {u v : Fin m}

lemma no_odd_step {i j : Fin m} (hi : i.val+1 < m) (oi : Odd i.val)
    (oj : Odd j.val) : j ≠ i+1 := by
  intro h
  rw [h,val_next hi] at oj
  rw [Nat.odd_iff] at oi oj
  omega

namespace Selection
lemma apart (U : Selection n x y z)
    (w : Count u d) (g : Count v e) (ho : Odd n)
    (mt : Match L R x y z) (om : Odd m) (al : ∀ r, R.pos (n-2) r = L.pos x r) :
    ∃ s, Apart (U.left w ho s) (right g n) L (R.slide (pitch m s)) := by
  by_contra! fail
  have h (s) : U.Blocked L R w g ho s := by
    by_contra bad
    exact fail s (fun q b c => bad ⟨q,b,c⟩)
  obtain ⟨i,hi,hz,j,hj,oj,ha⟩ := clash mt om al (h false)
  obtain ⟨l,hl,hy,r,hr,or',b⟩ := clash mt om al (h true)
  have e := U.single _ (List.getElem_mem hi) _ (List.getElem_mem hl) hz hy
  have eq : i=l := U.sorted.nodup.getElem_inj_iff.mp e
  subst l
  by_cases he : Even i
  · simp only [Cuts.level,left,he,ite_true,pitch,ite_false,Bool.false_eq_true,Int.cast_zero] at ha b
    have t := R.rows n (ha.symm.trans b)
    rw [add_assoc] at t
    exact no_odd_step hr or' oj ((add_left_cancel t).trans (add_comm _ _))
  · simp only [Cuts.level,left,he,ite_true,pitch,ite_false,Bool.false_eq_true,Int.cast_one,Int.cast_neg] at ha b
    have h₂ := congrArg (fun t : A => t+a+a) ha
    change L.pos z (-1) + a + a = R.pos n (1+j) + a + a at h₂
    rw [L.up,L.up,R.up,R.up,neg_add_cancel,zero_add,b] at h₂
    have t := R.rows n h₂
    have u : 1+1+r = 1+1+(j+1) := t.trans (by abel)
    exact no_odd_step hj oj or' (add_left_cancel u)
end Selection
end HamSix

end

section

namespace HamSix
open Equiv
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] [Fintype A] [Fintype Q] {m n : ℕ} [NeZero m]
    {a : A} {π : A → Q} {f : Fibers a π m}
    {B C : Perm A} {p q : Perm Q} {G : SimpleGraph A}

lemma large_done (tree : TreeGoal) (pick : SelectionGoal) (hm : Odd m) (ho : Odd n)
    (hn : n = Fintype.card Q) (h9 : 9 ≤ n)
    (w : Frame a B C G) (b : Ready f n B p) (c : Ready f n C q) : HamDecomp.PermDecomp G 3 := by
  obtain ⟨L,R,x,y,z,lw,rw,mt⟩ := triple_layout b c hn h9
  obtain ⟨U⟩ := pick h9 mt.seq
  obtain ⟨t,eq⟩ := L.align R mt.first.symm f.size
  have b₁ : Count L.twist b.d := lw.symm ▸ b.cnt
  have c₁ : Count R.twist c.d := rw.symm ▸ c.cnt
  obtain ⟨s,ha⟩ := U.apart b₁ c₁ ho (mt.slide t) hm eq
  have fin := (mt.slide t).slide (pitch m s)
  apply solve_tree tree w (U.left b₁ ho s) (Selection.right c₁ n)
    L ((R.slide t).slide (pitch m s)) hn U.size (U.fits_left b₁ ho s)
    (Selection.fits_right (R:=((R.slide t).slide (pitch m s))) c₁) fin.sparse _ ha
  exact U.linked f.onto fin b₁ c₁ ho s

theorem large_main (tree : TreeGoal) (pick : SelectionGoal) : LargeGoal := by
  intro A Q _ _ _ a π B C p q G oa na h9 ho hs he b c hd hg
  let m := addOrderOf a
  let _ : NeZero m := ⟨(addOrderOf_pos a).ne'⟩
  have hm : Odd m := Odd.of_dvd_nat oa (addOrderOf_dvd_card (x:=a))
  have h1 : m ≠ 1 := by
    intro e
    have eq : m • a = 0 := addOrderOf_nsmul_eq_zero _
    exact na (by rwa [e,one_smul] at eq)
  have h3 : 3 ≤ m := by rw [Nat.odd_iff] at hm; omega
  have f : Fibers a π m := ⟨h3,rfl,hs,he⟩
  have w : Frame a B C G := ⟨hd,hg⟩
  have three : 3 ≤ Fintype.card Q := by omega
  rcases prepare b f rfl three hm with l|l <;>
    rcases prepare c f rfl three hm with r|r
  · exact large_done tree pick hm ho rfl h9 w (Classical.choice l) (Classical.choice r)
  · exact large_done tree pick hm ho rfl h9 w.swap.revB.swap (Classical.choice l) (Classical.choice r)
  · exact large_done tree pick hm ho rfl h9 w.revB (Classical.choice l) (Classical.choice r)
  exact large_done tree pick hm ho rfl h9 w.revB.swap.revB.swap (Classical.choice l) (Classical.choice r)
end HamSix

end

section

namespace HamSix

theorem reduce_six (large : LargeGoal) (transBoard : TransGoal) (tree : TreeGoal) : (by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
    fun {A} _ S k =>
      1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
      AddSubgroup.closure (S : Set A) = ⊤
  exact ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
    Odd (Fintype.card A) → IsValidCayleyGen S 3 →
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 3) := by
  exact assemble large (small_merge small_three
    (small_merge57 (smallFive transBoard tree) (small_seven transBoard tree)))
    unitGoal fiveGoal threeGoal

end HamSix

end


theorem Conjectures.AbelianCayleyHamilton.SixRegularOddOrder : (
by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
    fun {A} _ S k =>
      1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
      AddSubgroup.closure (S : Set A) = ⊤
  exact ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
    Odd (Fintype.card A) → IsValidCayleyGen S 3 →
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 3
) :=
  HamSix.reduce_six (HamSix.large_main HamSix.treeGoal HamSix.selection) HamSix.transBoard HamSix.treeGoal
