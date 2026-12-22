import Conjectures.TriangleLogSaving.Jz10.Probe

open Finset Puncture
namespace TwoHoles

open scoped Classical

def T := ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
def Q := ∀ W ∈ D.powerset, W.card = 4 → ∀ E ∈ H,
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E,
      W ∩ U = {x} ∨ W \ U = {x}).card

lemma triples : T := by
  intro x hx y hy z hz xy xz yz
  have one (e : ℕ) (he : e ∈ I) :
      ∃ U ∈ H.erase (row e), (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U) := by
    obtain ⟨U,hu,h,k⟩ := witness hx hy hz hy he xy xz yz
    exact ⟨U,hu,h,h.trans (not_congr k.symm)⟩
  obtain ⟨U,hu,a⟩ := one 0 (mem_range.mpr (by decide))
  have um := (mem_erase.mp hu).2
  obtain ⟨e,he,rfl⟩ := exists_erasure um
  obtain ⟨V,hv,b⟩ := one e he
  obtain ⟨ne,vm⟩ := mem_erase.mp hv
  exact one_lt_card.mpr ⟨V,mem_filter.mpr ⟨vm,b⟩,row e,mem_filter.mpr ⟨um,a⟩,ne⟩

-- For any nominated pair of points of a four-set, a surviving row
-- separates them but keeps the other pair together.
lemma one_of_pair {W : Finset ℕ} (sub : W ⊆ D) (size : W.card = 4) {e : ℕ}
    (he : e ∈ I) {x y : ℕ} (hx : x ∈ W) (hy : y ∈ W) (xy : x ≠ y) :
    ∃ U ∈ H.erase (row e), (W ∩ U = {x} ∨ W \ U = {x}) ∨
                           (W ∩ U = {y} ∨ W \ U = {y}) := by
  have a : y ∈ W.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  have two : ((W.erase x).erase y).card = 2 := by
    rw [card_erase_of_mem a,card_erase_of_mem hx,size]
  obtain ⟨z,t,zt,eq⟩ := card_eq_two.mp two
  have hz : z ∈ (W.erase x).erase y := by rw [eq];simp
  have ht : t ∈ (W.erase x).erase y := by rw [eq];simp
  simp only [mem_erase] at hz ht
  have ws : W = {x,y,z,t} := by
    rw [← eq,insert_erase a,insert_erase hx]
  obtain ⟨U,hu,d,s⟩ := witness (sub hx) (sub hy) (sub hz.2.2) (sub ht.2.2)
    he xy hz.2.1.symm hz.1.symm
  refine ⟨U,hu,?_⟩
  rw [ws]
  by_cases h : x ∈ U <;> by_cases k : z ∈ U
  · right; right; ext i; simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · left; left; ext i; simp only [mem_inter,mem_insert,mem_singleton]; grind
  · left; right; ext i; simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · right; left; ext i; simp only [mem_inter,mem_insert,mem_singleton]; grind

theorem fours : Q := by
  intro W hw size E he
  obtain ⟨e,ie,rfl⟩ := exists_erasure he
  let L := W.filter fun x => ∃ U ∈ H.erase (row e), W ∩ U = {x} ∨ W \ U = {x}
  change 3 ≤ L.card
  have few : (W \ L).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,nx⟩ := mem_sdiff.mp hx
    obtain ⟨hy,ny⟩ := mem_sdiff.mp hy
    by_contra ne
    obtain ⟨U,hu,h⟩ := one_of_pair (mem_powerset.mp hw) size ie hx hy ne
    exact h.elim (fun p => nx (mem_filter.mpr ⟨hx,U,hu,p⟩))
      (fun p => ny (mem_filter.mpr ⟨hy,U,hu,p⟩))
  rw [card_sdiff_of_subset (show L ⊆ W from filter_subset ..)] at few
  omega

end TwoHoles
