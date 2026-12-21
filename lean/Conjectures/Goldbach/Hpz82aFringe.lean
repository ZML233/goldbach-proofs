import Conjectures.Goldbach.Hpz82aRaise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
open Finset
/- The monotonicity step uses the published Hpz82aRaise matching. -/
namespace Fringe82
def layer (A : Finset ℕ) (k t : ℕ) := (A.powersetCard k).filter fun S => (∑ i ∈ S,i)=t
variable {A T S E : Finset ℕ} {k t n m a j d : ℕ}
theorem mem : S ∈ layer A k t ↔ S ⊆ A ∧ S.card=k ∧ (∑ i ∈ S,i)=t := by
  simp only [layer,mem_filter,mem_powersetCard,and_assoc]

theorem climb (lt : t ≤ m) (lim : 2*m ≤ j*(n-1)) :
    (layer (range n) j t).card ≤ (layer (range n) j m).card := by
  induction m,lt using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    obtain ⟨f,inj,hf⟩ := Conjectures.Goldbach.Hpz82aRaise n j m (by omega)
    exact (ih (by omega)).trans (card_le_card_of_injOn f (fun _ h => (hf _ h).1) inj)

theorem flipLayer (n j m : ℕ) :
    (layer (range n) j m).card ≤ (layer (range n) j (j*(n-1)-m)).card := by
  let f (x : ℕ) := n-1-x
  have le {S} (h : S ∈ layer (range n) j m) : ∀ x ∈ S, x < n :=
    fun _ hx => mem_range.mp ((mem.mp h).1 hx)
  have back {S} (h : S ∈ layer (range n) j m) : (S.image f).image f=S := by
    rw [image_image]
    refine (image_congr (g:=id) (fun x hx => ?_)).trans image_id
    have := le h x hx
    simp only [Function.comp_apply,f,id_eq]
    omega
  refine card_le_card_of_injOn (fun S => S.image f) ?_ ?_
  · intro S h
    change S ∈ layer (range n) j m at h
    obtain ⟨_,c,s⟩ := mem.mp h
    have inj : Set.InjOn f ↑S := by
      intro x hx y hy eq
      have := le h x hx
      have := le h y hy
      unfold f at eq
      omega
    refine mem.mpr ⟨?_, (card_image_of_injOn inj).trans c, ?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have := le h y hy
      exact mem_range.mpr (by unfold f;omega)
    · rw [sum_image inj]
      unfold f
      rw [sum_tsub_distrib S (fun x hx => show x ≤ n-1 by have := le h x hx;omega),sum_const,smul_eq_mul,c,s]
  · intro S h R g eq
    exact (back h).symm.trans ((congrArg (fun U : Finset ℕ => U.image f) eq).trans (back g))

def addSet (T : Finset ℕ) (a : ℕ) (S : Finset ℕ) := T ∪ S.image (a+·)
theorem attachMem (sep : Disjoint T (Ico a (a+n))) (h : S ∈ layer (range n) j t) :
    addSet T a S ∈ layer (T ∪ Ico a (a+n)) (T.card+j) ((∑ x ∈ T,x)+a*j+t) := by
  have sub : S.image (a+·) ⊆ Ico a (a+n) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_range.mp ((mem.mp h).1 hy)
    exact mem_Ico.mpr (by omega)
  have ds := sep.mono_right sub
  have inj : Function.Injective (a+·) := fun _ _ eq => Nat.add_left_cancel eq
  obtain ⟨_,c,s⟩ := mem.mp h
  unfold addSet
  refine mem.mpr ⟨union_subset_union (le_refl _) sub,?_,?_⟩
  · rw [card_union_of_disjoint ds,card_image_of_injective _ inj,c]
  · rw [sum_union ds,sum_image inj.injOn,sum_add_distrib,sum_const,smul_eq_mul,c,s,mul_comm j a,add_assoc]

theorem attachInj (sep : Disjoint T (Ico a (a+n))) :
    Set.InjOn (addSet T a) ↑(layer (range n) j t) := by
  have recov {S} (h : S ∈ layer (range n) j t) : ∀ x, x ∈ S ↔ x<n ∧ a+x ∈ addSet T a S := by
    intro x
    constructor
    · exact fun hx => ⟨mem_range.mp ((mem.mp h).1 hx),mem_union_right _ (mem_image_of_mem _ hx)⟩
    · rintro ⟨lt,hm⟩
      rcases mem_union.mp hm with u|u
      · exact (disjoint_left.mp sep u (mem_Ico.mpr (by omega))).elim
      · simpa using u
  intro S hs R hr eq
  ext x
  rw [recov hs,recov hr,eq]

theorem tri (j : ℕ) : 2*j.choose 2 + j = j*j := by
  rw [Nat.choose_two_right,← sum_range_id,mul_comm 2,sum_range_id_mul_two]
  cases j with
  | zero => rfl
  | succ j => simp only [Nat.succ_sub_one];ring

def base (d : ℕ) := layer (range (2*d)) d (d.choose 2 + d)
theorem pad (dj : d ≤ j) (jn : j+d ≤ n) :
    (base d).card ≤ (layer (range n) j (j.choose 2 + d)).card := by
  let u := j-d
  have uj : u+d=j := Nat.sub_add_cancel dj
  have sep : Disjoint (range u) (Ico u (u+2*d)) :=
    disjoint_left.mpr fun _ x y => (mem_range.mp x).not_ge (mem_Ico.mp y).1
  refine card_le_card_of_injOn (addSet (range u) u) ?_ (attachInj sep)
  intro S h
  obtain ⟨sub,c,s⟩ := mem.mp (attachMem sep (show S ∈ base d from h))
  rw [card_range,uj] at c
  refine mem.mpr ⟨?_,c,?_⟩
  · intro x hx
    rcases mem_union.mp (sub hx) with hx|hx
    · exact mem_range.mpr ((mem_range.mp hx).trans_le (by omega))
    · exact mem_range.mpr ((mem_Ico.mp hx).2.trans_le (by omega))
  · rw [s,sum_range_id,← Nat.choose_two_right,← uj]
    nlinarith only [tri u,tri d,tri (u+d)]

theorem middle (dj : d ≤ j) (jn : j+d ≤ n)
    (lo : j.choose 2 + d ≤ m) (hi : m+d ≤ j.choose 2 + j*(n-j)) :
    (base d).card ≤ (layer (range n) j m).card := by
  apply (pad dj jn).trans
  by_cases h : 2*m ≤ j*(n-1)
  · exact climb lo h
  have eq : j*(n-1) = 2*j.choose 2 + j*(n-j) := by
    have a := tri j
    have b : j*(n-j)+j*j=j*n := by rw [← mul_add,Nat.sub_add_cancel (by omega)]
    have c : j*(n-1)+j=j*n := by
      by_cases z : n=0
      · have : j=0 := by omega
        simp [this]
      rw [← Nat.mul_succ,show (n-1).succ=n by omega]
    omega
  have mm : m ≤ j*(n-1) := by omega
  have flip := flipLayer n j (j*(n-1)-m)
  rw [Nat.sub_sub_self mm] at flip
  exact (climb (by omega) (by omega)).trans flip

theorem branch (sep : Disjoint T (Ico a (a+n))) (tk : T.card ≤ k)
    (dj : d ≤ k-T.card) (jn : k-T.card+d ≤ n)
    (lo : (∑ x ∈ T,x)+a*(k-T.card)+(k-T.card).choose 2+d ≤ m)
    (hi : m+d ≤ (∑ x ∈ T,x)+a*(k-T.card)+(k-T.card).choose 2+(k-T.card)*(n-(k-T.card))) :
    (base d).card ≤ ((layer (T ∪ Ico a (a+n)) k m).filter fun S => T ⊆ S).card := by
  let u := m-((∑ x ∈ T,x)+a*(k-T.card))
  apply (middle (m:=u) dj jn (by omega) (by omega)).trans
  refine card_le_card_of_injOn (addSet T a) ?_ (attachInj sep)
  intro S h
  have H := attachMem sep (show S ∈ layer (range n) (k-T.card) u from h)
  rw [show T.card+(k-T.card)=k by omega,show (∑ x ∈ T,x)+a*(k-T.card)+u=m by omega] at H
  exact mem_filter.mpr ⟨H,subset_union_left⟩
end Fringe82
open Fringe82

theorem Conjectures.Goldbach.Hpz82aFringe : (by
  classical
  exact
    ∀ (a n k m d : ℕ) (E : Finset ℕ), Disjoint E (Finset.Ico a (a+n)) →
      let count := fun (A : Finset ℕ) (r t : ℕ) =>
        ((A.powersetCard r).filter fun S => (∑ i ∈ S, i) = t).card
      let G := E.powerset.filter fun T =>
        let j := k - T.card
        let b := (∑ x ∈ T, x) + a*j + Nat.choose j 2
        T.card ≤ k ∧ d ≤ j ∧ j+d ≤ n ∧ b+d ≤ m ∧ m+d ≤ b+j*(n-j)
      G.card * count (Finset.range (2*d)) d (Nat.choose d 2 + d) ≤
        count (E ∪ Finset.Ico a (a+n)) k m) := by
  classical
  intro a n k m d E sep count G
  let B (T : Finset ℕ) := (layer (T ∪ Ico a (a+n)) k m).filter fun S => T ⊆ S
  have sub {T} (ht : T ∈ G) : T ⊆ E := mem_powerset.mp (mem_filter.mp ht).1
  have tag {T S} (ht : T ∈ G) (hs : S ∈ B T) : S ∩ E = T := by
    obtain ⟨u,v⟩ := mem_filter.mp hs
    apply Subset.antisymm _ (subset_inter v (sub ht))
    intro x hx
    obtain ⟨p,q⟩ := mem_inter.mp hx
    exact (mem_union.mp ((Fringe82.mem.mp u).1 p)).resolve_right (disjoint_left.mp sep q)
  have dis : (↑G : Set (Finset ℕ)).PairwiseDisjoint B := by
    intro T ht R hr ne
    exact disjoint_left.mpr fun _ u v => ne ((tag ht u).symm.trans (tag hr v))
  change G.card * (base d).card ≤ (layer (E ∪ Ico a (a+n)) k m).card
  calc
    _ = ∑ _T ∈ G,(base d).card := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ T ∈ G,(B T).card := by
      refine sum_le_sum fun T ht => ?_
      obtain ⟨tk,dj,jn,lo,hi⟩ := (mem_filter.mp ht).2
      exact branch (sep.mono_left (sub ht)) tk dj jn lo hi
    _ = (G.biUnion B).card := (card_biUnion dis).symm
    _ ≤ _ := by
      apply card_le_card
      intro S hs
      obtain ⟨T,ht,hs⟩ := mem_biUnion.mp hs
      obtain ⟨u,v,w⟩ := Fringe82.mem.mp (mem_filter.mp hs).1
      exact Fringe82.mem.mpr ⟨u.trans (union_subset_union (sub ht) (le_refl _)),v,w⟩
