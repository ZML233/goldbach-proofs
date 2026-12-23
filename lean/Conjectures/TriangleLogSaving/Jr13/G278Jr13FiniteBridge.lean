import Conjectures.TriangleLogSaving.Jr13.G278Jr13BoxCheck
import Conjectures.TriangleLogSaving.Jr13.G278Jr13PairCheck

/- Box reflection adapts JE09 Boxes, goldbach-proofs commit
   cf84d48d5d1f055a50680fc29f5047e97f87b230. -/

namespace JR13

open Finset

def GeometryAt (x : ℕ) : Prop :=
  (∀ p ∈ parents x, ∀ q ∈ parents x, p ≠ q → ∀ y ∈ R p, y ∈ R q → y = x) ∧
  (∀ r ∈ C x, ∀ s ∈ C x, 140 ≤ r → 140 ≤ s → par r = par s → r = s) ∧
  (∀ p ∈ parents x, ∀ q ∈ parents x, p ≠ q → near (TLS09.shade p) (TLS09.shade q)) ∧
  (∀ p ∈ parents x, (∀ r ∈ C x, par r = p → r = p) →
    ∀ q ∈ parents x, q ≠ p → ∃ r ∈ C x, par r = q ∧ 140 ≤ r ∧ (R r).card ≤ 2) ∧
  ∀ e ∈ insert 1133 (C x),
    ∃ r ∈ C x, 5 ≤ r ∧ r ≠ e ∧
      ∃ s ∈ C x, 5 ≤ s ∧ s ≠ e ∧ ∀ y ∈ R r, y ∈ R s → y = x

def geometry_of_finite (h : ∀ x : Fin 1129, GeometryAt x.val) : TableGeometry where
  parent_inter x hx := (h ⟨x,mem_range.mp hx⟩).1
  child_unique x hx := (h ⟨x,mem_range.mp hx⟩).2.1
  parent_colors x hx := (h ⟨x,mem_range.mp hx⟩).2.2.1
  small_child x hx := (h ⟨x,mem_range.mp hx⟩).2.2.2.1
  private_pair x hx e := by
    classical
    let f := if e ∈ C x then e else 1133
    have hf : f ∈ insert 1133 (C x) := by by_cases he : e ∈ C x <;> simp [f,he]
    obtain ⟨r,hr,h5,hn,s,hs,h5',hn',hi⟩ := (h ⟨x,mem_range.mp hx⟩).2.2.2.2 f hf
    have away {a : ℕ} (ha : a ∈ C x) (hne : a ≠ f) : a ≠ e := by
      rintro rfl
      exact hne (by simp [f,ha])
    exact ⟨r,hr,h5,away hr hn,s,hs,h5',away hs hn',hi⟩

lemma rowList_set (r : ℕ) : (rowList r).toFinset = R r := by
  ext x
  rw [List.mem_toFinset,rowList_mem]

lemma inside_box_of_screen {p q : ℕ} (hs : screen (rowList p ++ rowList q) = true)
    {A : Finset ℕ} (ha : A ⊆ R p ∪ R q) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ priv, R i ∩ (R p ∪ R q) = {x} → i = e) :
    Clash (R p ∪ R q) A e := by
  have he : (rowList p ++ rowList q).toFinset = R p ∪ R q := by
    rw [List.toFinset_append,rowList_set,rowList_set]
  rw [← he] at ha light ⊢
  exact screen_ok hs ha hc e light

private lemma firstTwo_sound {xs : List ℕ} (h : firstTwo xs = true) :
    ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b := by
  rcases xs with _ | ⟨a,tail⟩
  · simp [firstTwo] at h
  rcases tail with _ | ⟨b,tail⟩
  · simp [firstTwo] at h
  exact ⟨a,by simp,b,by simp,by simpa [firstTwo,bne_iff_ne] using h⟩

lemma vacancy_from_check {p q : ℕ} (h : safeGap p = true) (hq : q < 140) (hpq : p ≤ q)
    (e : ℕ) :
    ∃ r, 5 ≤ r ∧ r < 140 ∧ r ≠ e ∧ Disjoint (R r) (R p ∪ R q) := by
  have ht := Bool.or_eq_true_iff.mp (List.all_eq_true.mp h q (List.mem_range.mpr hq))
  obtain ⟨a,ha,b,hb,hne⟩ := firstTwo_sound (ht.resolve_left (by simpa using hpq))
  obtain ⟨r,hr,he⟩ : ∃ r ∈ gapList p q, r ≠ e := by
    by_cases h' : a = e
    · exact ⟨b,hb,by omega⟩
    · exact ⟨a,ha,h'⟩
  simp only [gapList,List.mem_filter,List.mem_map,decide_eq_true_eq,blank,beq_iff_eq] at hr
  obtain ⟨⟨i,⟨_,hi⟩,rfl⟩,hh⟩ := hr
  refine ⟨_,by omega,by omega,he,disjoint_left.mpr ?_⟩
  intro x hx hy
  have v : (rb (i+5) &&& (rb p ||| rb q)).testBit x = true := by
    rw [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,bit,bit,bit]
    exact ⟨hx,mem_union.mp hy⟩
  simp [hh] at v

lemma PairCert.symm {x y e : ℕ} (h : PairCert x y e) : PairCert y x e := by
  have he (r : ℕ) : Single y x e r ↔ Single x y e r := by
    unfold Single
    rw [pair_comm y x]
  refine ⟨?_,?_⟩
  · obtain ⟨r,hr,h5,s,hs,h5',hd⟩ := h.localize
    exact ⟨r,(he r).mpr hr,h5,s,(he s).mpr hs,h5',hd⟩
  · intro z hz hf
    rw [pair_comm]
    exact h.restrict z hz (fun r hr s hs => hf r ((he r).mpr hr) s ((he s).mpr hs))

abbrev BoxSound : Prop :=
  ∀ {p q : ℕ}, p < 140 → q < 140 → ∀ {A : Finset ℕ},
    A ⊆ R p ∪ R q → 1 < A.card → ∀ e : ℕ,
    (∀ x ∈ A, ∀ r ∈ priv, R r ∩ (R p ∪ R q) = {x} → r = e) →
      Clash (R p ∪ R q) A e

def disjoint_of_finite
    (gaps : ∀ p : Fin 140, safeGap p.val = true)
    (boxes : BoxSound)
    (pairs : ∀ p : Fin 140, ∀ x ∈ R p.val, ∀ y ∈ R p.val, x < y → ∀ e, PairCert x y e) :
    DisjointCertificates where
  empty_reader := by
    intro p q hp hq e
    rcases le_total p q with order | order
    · exact vacancy_from_check (gaps ⟨p,hp⟩) hq order e
    rw [union_comm]
    exact vacancy_from_check (gaps ⟨q,hq⟩) hp order e
  boxed := boxes
  pair hp hx hy ne e := by
    rcases ne.lt_or_gt with h|h
    · exact pairs ⟨_,hp⟩ _ hx _ hy h e
    · exact (pairs ⟨_,hp⟩ _ hy _ hx h e).symm

end JR13
