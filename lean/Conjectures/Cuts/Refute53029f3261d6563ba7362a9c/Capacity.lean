import Conjectures.Cuts.Refute53029f3261d6563ba7362a9c.Edges

open Finset
namespace TriadBound

def extra := (range 28).filter fun g => g % 4 = 0

def freeMarks : Finset Mark :=
  ((range 28).image fun g => (g,5)) ∪ (extra.image fun g => (g,6))

lemma extra_card : extra.card = 7 := by decide +kernel

lemma free_card : freeMarks.card ≤ 35 := by
  unfold freeMarks
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_range,extra_card]

lemma free_iff {g c : ℕ} :
    (g,c) ∈ freeMarks ↔ g < 28 ∧ (c = 5 ∨ (c = 6 ∧ g % 4 = 0)) := by
  simp [freeMarks,extra]
  grind

lemma free_of_color {g c : ℕ} (hg : g < 28) (h : allowedColor g c)
    (h₃ : c ≠ 3) (h₄ : c ≠ 4) : (g,c) ∈ freeMarks := by
  apply free_iff.mpr
  unfold allowedColor at h
  omega

lemma bi_bound {α β : Type} [DecidableEq β] (A : Finset α) (f : α → Finset β) (n : ℕ)
    (h : ∀ a ∈ A, (f a).card ≤ n) : (A.biUnion f).card ≤ A.card * n :=
  card_biUnion_le.trans (sum_le_card_nsmul A _ n h)

abbrev Pair := Mark × Mark

namespace Arrangement
variable (s : Arrangement)

-- There are at most 70 ordered pairs ending in a 5. For an ending 6
-- there are just seven possible groups, each with at most two predecessors.
def pairs5 : Finset Pair :=
  freeMarks.biUnion fun a => (s.nexts a.1).image fun g => (a,(g,5))

def pairs6 : Finset Pair :=
  extra.biUnion fun g => (s.prevs g).biUnion fun p => {((p,5),(g,6)),((p,6),(g,6))}

def pairs := s.pairs5 ∪ s.pairs6

lemma pairs_card : s.pairs.card ≤ 98 := by
  have h5 : s.pairs5.card ≤ freeMarks.card * 2 := by
    apply bi_bound
    rintro ⟨p,c⟩ ha
    exact card_image_le.trans (s.nexts_card p (free_iff.mp ha).1)
  have h6 : s.pairs6.card ≤ extra.card * 4 := by
    apply bi_bound
    intro g hg
    refine (bi_bound (s.prevs g) _ 2 (fun _ _ => card_le_two)).trans ?_
    exact Nat.mul_le_mul_right _ (s.prevs_card g (mem_range.mp (mem_filter.mp hg).1))
  rw [extra_card] at h6
  refine (card_union_le _ _).trans ?_
  have h := free_card
  omega

lemma pair_mem {a b : Mark} (ha : a ∈ freeMarks) (hb : b ∈ freeMarks)
    (e : s.edge a.1 b.1) : (a,b) ∈ s.pairs := by
  obtain ⟨p,c⟩ := a
  obtain ⟨g,d⟩ := b
  obtain ⟨hp,hc⟩ := free_iff.mp ha
  obtain ⟨hg,hd⟩ := free_iff.mp hb
  rcases hd with rfl|⟨rfl,ex⟩
  · exact mem_union_left _ (mem_biUnion.mpr ⟨(p,c),ha,
      mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_range.mpr hg,e⟩,rfl⟩⟩)
  · apply mem_union_right
    refine mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_range.mpr hg,ex⟩,
      mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr hp,e⟩,?_⟩⟩
    rcases hc with rfl|⟨rfl,_⟩ <;> simp

end Arrangement
end TriadBound
