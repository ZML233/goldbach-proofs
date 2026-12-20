import Mathlib

open Finset

/- Source: hpz73v-forest, FACTOR-MATCHING.md as cited in the problem.
   The reachable set keeps a nearly complete matching for each possible hole. -/
namespace Hpz73vForest

def legal (S : Finset ℕ) (A : ℕ → Finset ℕ) (g : ℕ → ℕ) :=
  Set.InjOn g S ∧ ∀ j ∈ S, g j ∈ A j

lemma fill {S : Finset ℕ} {A : ℕ → Finset ℕ} {g : ℕ → ℕ} {i y : ℕ}
    (_hi : i ∈ S) (hg : legal (S.erase i) A g) (hy : y ∈ A i)
    (hf : ∀ j ∈ S.erase i, g j ≠ y) :
    legal S A (fun j => if j = i then y else g j) := by
  constructor
  · intro a ha b hb he
    by_cases h : a = i
    · subst a
      by_cases t : b = i
      · exact t.symm
      · exact (hf b (mem_erase.mpr ⟨t,hb⟩) (by simpa [t] using he.symm)).elim
    · by_cases t : b = i
      · subst b
        exact (hf a (mem_erase.mpr ⟨h,ha⟩) (by simpa [h] using he)).elim
      · exact hg.1 (mem_erase.mpr ⟨h,ha⟩) (mem_erase.mpr ⟨t,hb⟩) (by simpa [h,t] using he)
  · intro a ha
    by_cases h : a = i
    · simpa [h] using hy
    · simpa [h] using hg.2 a (mem_erase.mpr ⟨h,ha⟩)

variable (I M : Finset ℕ) (A : ℕ → Finset ℕ) (f : ℕ → ℕ)

def can (r : ℕ) :=
  ∃ x ∈ I \ M, ∃ g : ℕ → ℕ, legal (insert x M) A g ∧
    (M.filter (fun i => g i ≠ f i)).card ≤ r

def reach (R : Finset ℕ) (t i : ℕ) :=
  ∃ x ∈ I \ M, ∃ g : ℕ → ℕ,
    i ∈ insert x M ∧ legal ((insert x M).erase i) A g ∧
    (∀ j ∈ (insert x M).erase i, g j ∈ M.image f) ∧
    (∀ j ∈ M, j ∉ R → g j = f j) ∧
    (M.filter (fun j => j = i ∨ g j ≠ f j)).card ≤ t

lemma reach_zero (hf : legal M A f) : ∀ i ∈ I \ M, reach I M A f (I \ M) 0 i := by
  intro i hi
  refine ⟨i, hi, f, mem_insert_self .., ?_, ?_, fun _ _ _ => rfl, by simp [(mem_sdiff.mp hi).2]⟩
  · rwa [erase_insert (mem_sdiff.mp hi).2]
  · rw [erase_insert (mem_sdiff.mp hi).2]
    exact fun j hj => mem_image_of_mem f hj

lemma reach_more {R R' : Finset ℕ} {i t : ℕ} (h : R ⊆ R')
    (hi : reach I M A f R t i) : reach I M A f R' (t+1) i := by
  obtain ⟨x,hx,g,hg,hv,hi',ho,hc⟩ := hi
  exact ⟨x,hx,g,hg,hv,hi',fun j hj hj' => ho j hj (fun hmem => hj' (h hmem)),by omega⟩

lemma changes (g : ℕ → ℕ) (i y : ℕ) :
    M.filter (fun a => (if a = i then y else g a) ≠ f a) ⊆
      M.filter (fun a => a = i ∨ g a ≠ f a) := by
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha, ?_⟩
  by_cases h : a = i
  · exact Or.inl h
  · exact Or.inr (by simpa [h] using he)

lemma new_changes (g : ℕ → ℕ) (i j : ℕ) :
    (M.filter (fun a => a = j ∨ (if a = i then f j else g a) ≠ f a)).card ≤
      (M.filter (fun a => a = i ∨ g a ≠ f a)).card + 1 := by
  refine (card_le_card ?_).trans (card_insert_le j _)
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  rcases he with e | e
  · exact mem_insert.mpr (Or.inl e)
  · exact mem_insert.mpr (Or.inr (changes M f g i (f j) (mem_filter.mpr ⟨ha,e⟩)))

lemma used {R : Finset ℕ} {t r : ℕ} (ht : t ≤ r) (hno : ¬ can I M A f r)
    (hr : ∀ i ∈ R, reach I M A f R t i) : R.biUnion A ⊆ M.image f := by
  intro y hy
  by_contra hfree
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
  obtain ⟨x,hx,g,hg,hv,hi',_,hc⟩ := hr i hi
  exact hno ⟨x,hx,_,fill hg hv hy (fun j hj he => hfree (he ▸ hi' j hj)),
    (card_le_card (changes M f g i y)).trans (hc.trans ht)⟩

lemma transfer {R R' : Finset ℕ} {t j : ℕ} (hsub : R ⊆ R')
    (hr : ∀ i ∈ R, reach I M A f R t i)
    (hj : j ∈ M) (hj' : j ∉ R) (hfj : f j ∈ R.biUnion A) :
    reach I M A f R' (t+1) j := by
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hfj
  obtain ⟨x,hx,g,hg,hv,hi',ho,hc⟩ := hr i hi
  let S := insert x M
  have hne : j ≠ i := fun h => hj' (h.symm ▸ hi)
  have hjS : j ∈ S.erase i := mem_erase.mpr ⟨hne, mem_insert_of_mem hj⟩
  have hgj := ho j hj hj'
  have hh : legal ((S.erase j).erase i) A g := by
    have inc : (S.erase j).erase i ⊆ S.erase i := erase_subset_erase i (erase_subset j S)
    exact ⟨hv.1.mono (by exact fun _ h => inc h), fun a ha => hv.2 a (inc ha)⟩
  refine ⟨x,hx,fun a => if a = i then f j else g a,mem_insert_of_mem hj,
    fill (mem_erase.mpr ⟨hne.symm,hg⟩) hh hy ?_,?_,?_,(new_changes M f g i j).trans (by omega)⟩
  · intro a ha he
    obtain ⟨hai,haj⟩ := mem_erase.mp ha
    obtain ⟨haj,ha⟩ := mem_erase.mp haj
    exact haj (hv.1 (mem_erase.mpr ⟨hai,ha⟩) hjS (he.trans hgj.symm))
  · intro a ha
    by_cases h : a = i
    · simp only [ite_eq_left h]
      exact mem_image_of_mem f hj
    · simp only [ite_eq_right h]
      exact hi' a (mem_erase.mpr ⟨h,(mem_erase.mp ha).2⟩)
  · intro a ha ha'
    have h : a ≠ i := fun e => ha' (e.symm ▸ hsub hi)
    simp only [ite_eq_right h, ho a ha (fun hmem => ha' (hsub hmem))]

lemma augment {r : ℕ} (hm : M ⊆ I) (hf : legal M A f)
    (hexp : ∀ S ⊆ I, 2*S.card ≤ (S.biUnion A).card)
    (hbound : I.card < (I \ M).card * (2^(r+2)-1)) : can I M A f r := by
  by_contra hno
  have grow (t : ℕ) (ht : t ≤ r+1) :
      ∃ R ⊆ I, (I \ M).card * (2^(t+1)-1) ≤ R.card ∧
        ∀ i ∈ R, reach I M A f R t i := by
    induction t with
    | zero =>
      exact ⟨I \ M, sdiff_subset, by simp, reach_zero I M A f hf⟩
    | succ t ih =>
      obtain ⟨R,hR,hsize,hr⟩ := ih (by omega)
      let W := M.filter (fun j => f j ∈ R.biUnion A)
      let R' := (I \ M) ∪ W ∪ R
      have hW : W ⊆ M := filter_subset _ _
      have hsub : R ⊆ R' := subset_union_right
      have hc : 2*R.card ≤ W.card := by
        have hs : R.biUnion A ⊆ W.image f := by
          intro y hy
          obtain ⟨j,hj,rfl⟩ := mem_image.mp (used I M A f (by omega : t ≤ r) hno hr hy)
          exact mem_image_of_mem _ (mem_filter.mpr ⟨hj, hy⟩)
        exact (hexp R hR).trans ((card_le_card hs).trans card_image_le)
      have hdis : Disjoint (I \ M) W :=
        disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (hW hb)
      refine ⟨R', union_subset (union_subset sdiff_subset (hW.trans hm)) hR, ?_, ?_⟩
      · have hh : (I \ M).card + W.card ≤ R'.card := by
          rw [← card_union_of_disjoint hdis]
          exact card_le_card subset_union_left
        have hpow : 2^(t+1+1)-1 = 2*(2^(t+1)-1)+1 := by
          have hpos : 0 < (2:ℕ)^(t+1) := by positivity
          rw [pow_succ']
          omega
        rw [hpow, mul_add, mul_one, mul_left_comm (I \ M).card 2]
        omega
      · intro j hj
        by_cases h : j ∈ R
        · exact reach_more I M A f hsub (hr j h)
        rcases mem_union.mp (mem_union.mp hj |>.resolve_right h) with hroot | hw
        · have hroot' : I \ M ⊆ R' := subset_union_left.trans subset_union_left
          obtain ⟨x,hx,g,hg,hv,hi',ho,hc'⟩ := reach_zero I M A f hf j hroot
          exact ⟨x,hx,g,hg,hv,hi',fun a ha ha' => ho a ha (fun hmem => ha' (hroot' hmem)),by omega⟩
        · exact transfer I M A f hsub hr (hW hw) h (mem_filter.mp hw).2
  obtain ⟨R,hR,hsize,_⟩ := grow (r+1) le_rfl
  exact (not_lt_of_ge (hsize.trans (card_le_card hR))) hbound

def choices (h i : ℕ) : Finset ℕ :=
  insert (h+2*i) (insert (h+2*i+1) (if h ≤ i then {i} else ∅))

lemma branches {h i y : ℕ} (hy : y ∈ choices h i) (hn : y ≠ i) :
    h+2*i ≤ y ∧ y ≤ h+2*i+1 := by
  unfold choices at hy
  split at hy <;> simp at hy <;> omega

lemma branches_expand (h : ℕ) (S : Finset ℕ) :
    2*S.card ≤ (S.biUnion (choices h)).card := by
  let T := fun i : ℕ => ({h+2*i,h+2*i+1} : Finset ℕ)
  have hs : S.biUnion T ⊆ S.biUnion (choices h) := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    simp only [T, mem_insert, mem_singleton] at hy
    simp only [choices, mem_insert]
    tauto
  refine le_trans ?_ (card_le_card hs)
  rw [card_biUnion]
  · have hc (i : ℕ) : (T i).card = 2 := by
      unfold T
      rw [card_insert_of_notMem (by simp), card_singleton]
    simp [hc, mul_comm]
  · intro i _ j _ hne
    refine disjoint_left.mpr fun y hy hz => ?_
    simp only [T, mem_insert, mem_singleton] at hy hz
    omega

lemma deep {n h x : ℕ} {g : ℕ → ℕ} (hh : 0 < h)
    (hg : legal (insert x (Ico h n)) (choices h) g) (t i : ℕ)
    (hi : i ∈ insert x (Ico h n)) (hne : g i ≠ i)
    (hs : (i+h+1)*2^t ≤ n+h) :
    t ≤ (((Ico h n).filter (fun j => g j ≠ j)).filter (fun j => i < j)).card := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    obtain ⟨h1,h2⟩ := branches (hg.2 i hi) hne
    have hs' : (g i+h+1)*2^t ≤ n+h := by
      calc
        _ ≤ ((i+h+1)*2)*2^t := Nat.mul_le_mul_right _ (by omega)
        _ = (i+h+1)*2^(t+1) := by rw [pow_succ', mul_assoc]
        _ ≤ _ := hs
    have hle := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^t)).trans hs'
    have hj : g i ∈ Ico h n := mem_Ico.mpr ⟨by omega, by omega⟩
    have hj' : g i ∈ insert x (Ico h n) := mem_insert_of_mem hj
    have hnext : g (g i) ≠ g i := fun e => hne (hg.1 hj' hi e)
    let D := (Ico h n).filter (fun j => g j ≠ j)
    let P := D.filter (fun j => g i < j)
    have hl : t ≤ P.card := ih (g i) hj' hnext hs'
    have hsub : insert (g i) P ⊆ D.filter (fun j => i < j) := by
      intro j hjj
      rcases mem_insert.mp hjj with rfl | h
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hj,hnext⟩,by omega⟩
      · obtain ⟨h,h'⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨h,by omega⟩
    have he : g i ∉ P := fun h => lt_irrefl _ (mem_filter.mp h).2
    refine le_trans ?_ (card_le_card hsub)
    rw [card_insert_of_notMem he]
    omega

end Hpz73vForest

open Hpz73vForest

theorem Conjectures.Goldbach.Hpz73vForest : (by
  classical
  exact
    ∀ (n h r : ℕ), 0 < h → h ≤ n →
      ((∀ (I M : Finset ℕ) (A : ℕ → Finset ℕ) (f : ℕ → ℕ),
        I.card = n → M ⊆ I → (I \ M).card = h →
        Set.InjOn f M → (∀ i ∈ M, f i ∈ A i) →
        (∀ S ⊆ I, 2*S.card ≤ (S.biUnion A).card) →
        ∃ x ∈ I \ M, ∃ g : ℕ → ℕ, Set.InjOn g (insert x M) ∧
          (∀ i ∈ insert x M, g i ∈ A i) ∧ (M.filter (fun i => g i ≠ f i)).card ≤ r) ↔
       n < h*(2^(r+2)-1))) := by
  classical
  intro n h r hh hn
  constructor
  · intro guarantee
    by_contra! hlarge
    have hm : Ico h n ⊆ range n := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
    have hsize : (range n \ Ico h n).card = h := by
      rw [card_sdiff_of_subset hm, card_range, Nat.card_Ico]
      omega
    have hu : Set.InjOn (fun i : ℕ => i) (Ico h n) := fun _ _ _ _ e => e
    have hv : ∀ i ∈ Ico h n, i ∈ choices h i := by
      intro i hi
      simp [choices,(mem_Ico.mp hi).1]
    obtain ⟨x,hx,g,hg,ha,hc⟩ := guarantee (range n) (Ico h n) (choices h)
      (fun i => i) (card_range _) hm hsize hu hv (fun S _ => branches_expand h S)
    obtain ⟨hx,hxm⟩ := mem_sdiff.mp hx
    have hx0 : x < h := by
      rw [mem_Ico] at hxm
      have hxn := mem_range.mp hx
      omega
    have hne : g x ≠ x := by
      intro he
      have hxx := ha x (mem_insert_self ..)
      rw [he] at hxx
      simp [choices,not_le.mpr hx0] at hxx
      omega
    have hs : (x+h+1)*2^(r+1) ≤ n+h := by
      calc
        _ ≤ (h*2)*2^(r+1) := Nat.mul_le_mul_right _ (by omega)
        _ = h*2^(r+2) := by rw [mul_assoc, pow_succ' 2 (r+1)]
        _ ≤ n+h := by rw [Nat.mul_sub, mul_one] at hlarge; omega
    have hd := deep hh ⟨by simpa only [coe_insert] using hg,ha⟩ (r+1) x (mem_insert_self ..) hne hs
    exact Nat.not_succ_le_self r (hd.trans ((card_filter_le _ _).trans hc))
  · intro bound I M A f hc hsub hdiff hinj hleg hexp
    have h := augment I M A f hsub ⟨hinj,hleg⟩ hexp (by rwa [hc,hdiff])
    obtain ⟨x,hx,g,⟨hi,hv⟩,hd⟩ := h
    exact ⟨x,hx,g,by simpa only [coe_insert] using hi,hv,hd⟩
