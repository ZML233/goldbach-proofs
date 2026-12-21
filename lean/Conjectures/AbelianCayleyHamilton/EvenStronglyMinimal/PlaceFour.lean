import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Join

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

namespace Place
open Sat HamOdd.Place
variable {I Q : Type} {P J K : Perm Q} {x y : Q}

def Far (P : Perm Q) (x y : Q) := y ≠ P x ∧ y ≠ P.symm x

lemma Far.symm (h : Far P x y) : Far P y x := by
  simp only [Far,ne_eq,P.eq_symm_apply] at *
  grind only

def Spacing (P J K : Perm Q) (x y : Q) :=
  (∀ a, group K y a → Far P x a) ∧ (∀ a, group J x a → Far P y a) ∧
    y ≠ P (P x) ∧ x ≠ P (P y)

def Pair (extra : Prop) (P J K : Perm Q) (x y : Q) :=
  (∀ u, area J x true u → ¬ area K y true u) ∧ (extra → Spacing P J K x y)

lemma Pair.symm {ex : Prop} (h : Pair ex P J K x y) : Pair ex P K J y x := by
  refine ⟨fun u h1 h2 => h.1 _ h2 h1,fun a => ?_⟩
  obtain ⟨b,c,d,e⟩ := h.2 a
  exact ⟨c,b,e,d⟩

variable [DecidableEq Q]

def block (P J : Perm Q) (x : Q) : Finset Q :=
  [P x,P.symm x,P (J x),P.symm (J x),P (J (J x)),P.symm (J (J x)),
   P (P x),P.symm (P.symm x)].toFinset

def near (P : Perm Q) (x : Q) : Finset Q := [P x,P.symm x].toFinset
def four (J : Perm Q) (x : Q) : Finset Q := [x,J x,J (J x),J (J (J x))].toFinset

lemma mem_four {a : Q} : a ∈ four J x ↔ area J x true a := by
  simp [four,area,group,or_assoc]

lemma out_block (h : y ∉ block P J x) :
    (∀ a, group J x a → Far P y a) ∧ y ≠ P (P x) ∧ x ≠ P (P y) := by
  simp only [block,List.mem_toFinset,List.mem_cons,List.not_mem_nil,P.eq_symm_apply,or_false] at h
  refine ⟨?_,by tauto,by grind only⟩
  intro a ha
  apply Far.symm
  rcases ha with rfl|rfl|rfl <;> simp only [Far,P.eq_symm_apply,ne_eq] <;> tauto

lemma out_near (h : y ∉ near P x) : Far P x y := by
  simpa [near,Far] using h

def pos (J : Perm Q) (s : Finset Q) := s.image J.symm
lemma out_pos {s : Finset Q} (h : y ∉ pos K s) : K y ∉ s :=
  fun m => h (mem_image.mpr ⟨_,m,K.symm_apply_apply _⟩)

lemma pos_size (J : Perm Q) (s : Finset Q) : (pos J s).card ≤ s.card := card_image_le

def bad₀ (J K : Perm Q) (x : Q) :=
  let s := four J x
  s ∪ pos K (s ∪ pos K (s ∪ pos K (s ∪ pos K s)))

def bad₁ (P J K : Perm Q) (x : Q) :=
  let s := block P J x
  let t := near P x
  s ∪ pos K (s ∪ pos K (t ∪ pos K t))

lemma bound₀ (J K : Perm Q) (x : Q) : (bad₀ J K x).card ≤ 20 := by
  let s := four J x
  have h : s.card ≤ 4 := List.toFinset_card_le _
  have grow (t : Finset Q) {k : ℕ} (ht : t.card ≤ k) :
      (s ∪ pos K t).card ≤ 4+k :=
    (card_union_le _ _).trans (Nat.add_le_add h ((pos_size K t).trans ht))
  exact grow _ (grow _ (grow _ (grow _ h)))

lemma bound₁ (P J K : Perm Q) (x : Q) : (bad₁ P J K x).card ≤ 20 := by
  have h : (block P J x).card ≤ 8 := List.toFinset_card_le _
  have k : (near P x).card ≤ 2 := List.toFinset_card_le _
  have grow {s t : Finset Q} {a b : ℕ} (ha : s.card ≤ a) (hb : t.card ≤ b) :
      (s ∪ pos K t).card ≤ a+b :=
    (card_union_le _ _).trans (Nat.add_le_add ha ((pos_size K t).trans hb))
  exact grow h (grow h (grow k k))

lemma clean₀ (h : y ∉ bad₀ J K x) (a : Q) (ha : a=y ∨ a=K y) :
    ∀ u, area J x true u → ¬ area K a true u := by
  have h₁ := not_or.mp (mt mem_union.mpr h)
  have h₂ := not_or.mp (mt mem_union.mpr (out_pos h₁.2))
  have h₃ := not_or.mp (mt mem_union.mpr (out_pos h₂.2))
  have h₄ := not_or.mp (mt mem_union.mpr (out_pos h₃.2))
  have h₅ := out_pos h₄.2
  intro u hu ht
  rw [← mem_four] at hu ht
  simp only [four,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at ht
  have h0 := h₁.1
  have h1 := h₂.1
  have h2 := h₃.1
  have h3 := h₄.1
  grind only

lemma clean₁ (h : y ∉ bad₁ P J K x) (a : Q) (ha : a=y ∨ a=K y) :
    Spacing P J K x a := by
  have h₁ := not_or.mp (mt mem_union.mpr h)
  have h₂ := not_or.mp (mt mem_union.mpr (out_pos h₁.2))
  have h₃ := not_or.mp (mt mem_union.mpr (out_pos h₂.2))
  have hy := out_block h₁.1
  have hz := out_block h₂.1
  have hf := out_near h₃.1
  have hg := out_near (out_pos h₃.2)
  have u : Far P x y := (hy.1 _ (.inl rfl)).symm
  have v : Far P x (K y) := (hz.1 _ (.inl rfl)).symm
  rcases ha with rfl|rfl
  · refine ⟨?_,hy⟩
    rintro _ (rfl|rfl|rfl) <;> assumption
  refine ⟨?_,hz⟩
  rintro _ (rfl|rfl|rfl) <;> assumption

lemma cost (k m : ℕ) (h : m<k) : (if 3 ≤ k then 40 else 20)*m < 3^(k+1) := by
  by_cases hl : 3 ≤ k
  · rw [if_pos hl]
    have z : 40*(k-1) < 3^(k+1) := by
      clear h
      induction k,hl using Nat.le_induction with
      | base => decide
      | succ n hn ih => rw [pow_succ]; omega
    omega
  rw [if_neg hl]
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl <;> norm_num <;> omega

def allowed (P J : Perm Q) (x : Q) := Far P x (J x) ∧ Far P x (J (J x))

variable [Fintype Q] [Fintype I]

structure Four (P : Perm Q) (p : I → Perm Q) (a : I → Q) : Prop where
  good : ∀ i, allowed P (p i) (a i)
  apart : ∀ i j, i ≠ j → Pair (3 ≤ Fintype.card I) P (p i) (p j) (a i) (a j)

omit [DecidableEq Q] in
theorem place (P : Perm Q) (p : I → Perm Q)
    (can : ∀ i y, allowed P (p i) y ∨ allowed P (p i) (p i y))
    (hn : 3^(Fintype.card I+1) ≤ Fintype.card Q) :
    ∃ a, Four P p a := by
  classical
  let ex := 3 ≤ Fintype.card I
  suffices aux : ∀ S : Finset I, ∃ a : I → Q, (∀ i ∈ S, allowed P (p i) (a i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Pair ex P (p i) (p j) (a i) (a j) by
    obtain ⟨a,g,h⟩ := aux univ
    exact ⟨a,fun i => g i (mem_univ _),fun i j => h i (mem_univ _) j (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨q⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by positivity) hn)
    exact ⟨fun _ => q,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha,hb⟩ := ih
    let H (l) := bad₀ (p l) (p i) (a l) ∪ (if ex then bad₁ P (p l) (p i) (a l) else ∅)
    have bound (l) : (H l).card ≤ if 3 ≤ Fintype.card I then 40 else 20 := by
      unfold H ex
      split
      · exact (card_union_le _ _).trans (Nat.add_le_add (bound₀ _ _ _) (bound₁ _ _ _ _))
      rw [union_empty]
      exact bound₀ _ _ _
    have card := card_le_univ (insert i S)
    rw [card_insert_of_notMem hi] at card
    obtain ⟨y,hy⟩ := fresh (lt_of_le_of_lt (cost_union S H _ bound)
      ((cost _ _ card).trans_le hn))
    obtain ⟨v,hv,ok⟩ : ∃ v, (v=y ∨ v=p i y) ∧ allowed P (p i) v := by
      rcases can i y with h|h
      · exact ⟨_,.inl rfl,h⟩
      exact ⟨_,.inr rfl,h⟩
    have both (l) (hl : l ∈ S) : Pair ex P (p l) (p i) (a l) v := by
      have out : y ∉ H l := fun t => hy (mem_biUnion.mpr ⟨l,hl,t⟩)
      obtain ⟨o,r⟩ := not_or.mp (mt mem_union.mpr out)
      refine ⟨clean₀ o _ hv,fun e => ?_⟩
      rw [if_pos e] at r
      exact clean₁ r _ hv
    have ne (l) (hl : l ∈ S) : l≠i := fun t => hi (t ▸ hl)
    refine ⟨Function.update a i v,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rwa [Function.update_self]
      rw [Function.update_of_ne (ne _ h)]
      exact ha _ h
    intro j hj l hl e
    rcases mem_insert.mp hj with rfl|hj <;> rcases mem_insert.mp hl with eq|hl
    · exact (e eq.symm).elim
    · rw [Function.update_self,Function.update_of_ne (ne _ hl)]
      exact (both l hl).symm
    · subst l
      rw [Function.update_self,Function.update_of_ne (ne _ hj)]
      exact both j hj
    rw [Function.update_of_ne (ne _ hj),Function.update_of_ne (ne _ hl)]
    exact hb j hj l hl e

end Place

end EvenLift
