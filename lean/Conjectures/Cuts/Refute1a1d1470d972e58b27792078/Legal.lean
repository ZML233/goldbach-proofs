import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Incidence

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

def pack (G Y : Fa) : Fa := (Base \ G) ∪ Y
def enter (S : Bl) (a b : Pt) : Fa := X.filter fun x => b ∈ x ∧ x.erase b ⊆ S.erase a
def legal (G : Fa) : Prop :=
  ((Disjoint (side true) (side false) ∧ side true ∪ side false = univ ∧
     (side true).card = N ∧ (side false).card = N) ∧ G ⊆ Base ∧ X ⊆ All \ Base) ∧
  (pack G X ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ pack G X, e ⊆ S)
def exchange (G : Fa) : Prop :=
  ∀ a ∈ side true, ∀ b ∈ side false, deg G a + deg G b +
    (enter (side true) a b).card + (enter (side false) b a).card ≤ 2*(N-1).choose 2

theorem Base_sub : Base ⊆ All := by
  intro x hx
  rcases mem_union.mp hx with h|h <;>
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩

theorem X_sub : X ⊆ All \ Base := by
  intro x hx
  obtain ⟨hh,hn⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨C_sub hh,hn⟩

theorem legal_of_good {H J : Fa} (g : Good true H) (j : Good false J) : legal (H ∪ J) := by
  refine ⟨⟨⟨side_disj true,side_full true,side_card true,side_card false⟩,
    union_subset (g.internal.trans (base_sub true)) (j.internal.trans (base_sub false)),X_sub⟩,
    union_subset (sdiff_subset.trans Base_sub) (X_sub.trans sdiff_subset),?_⟩
  intro S hS
  obtain ⟨x,hx,hxs⟩ := C_cover hS
  refine ⟨x,?_,hxs⟩
  by_cases hb : x ∈ Base
  · refine mem_union_left _ (mem_sdiff.mpr ⟨hb,?_⟩)
    intro h
    rcases mem_union.mp h with hm|hm
    · exact (mem_sdiff.mp (g.sub hm)).2 hx
    · exact (mem_sdiff.mp (j.sub hm)).2 hx
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hb⟩)

theorem enter_le {s : Bool} {a : Pt} (ha : a ∈ side s) (b : Pt) :
    (enter (side (!s)) b a).card ≤ rate s a := by
  rw [← group_card s a ha]
  apply card_le_card
  intro x hx
  obtain ⟨hxX,haX,hs⟩ := mem_filter.mp hx
  have eq := single_inter ha (hs.trans (erase_subset _ _))
  rw [insert_erase haX] at eq
  exact mem_filter.mpr ⟨hxX,eq⟩

theorem combined_deg {s : Bool} {H J : Fa} (j : Good (!s) J)
    {a : Pt} (ha : a ∈ side s) : deg (H ∪ J) a = deg H a := by
  unfold deg
  congr 1
  ext x
  simp only [mem_filter,mem_union]
  refine ⟨?_,fun h => ⟨.inl h.1,h.2⟩⟩
  rintro ⟨h|h,ha'⟩
  · exact ⟨h,ha'⟩
  · exact (side_excl ha ((mem_powersetCard.mp (j.internal h)).1 ha')).elim

theorem exchange_good {H J : Fa} (g : Good true H) (j : Good false J) : exchange (H ∪ J) := by
  intro a ha b hb
  have u : deg (H ∪ J) a + (enter (side false) b a).card ≤ (N-1).choose 2 := by
    rw [combined_deg (s := true) j ha]
    exact (Nat.add_le_add_left (enter_le ha b) _).trans (g.budget a ha)
  have v : deg (H ∪ J) b + (enter (side true) a b).card ≤ (N-1).choose 2 := by
    rw [union_comm,combined_deg (s := false) g hb]
    exact (Nat.add_le_add_left (enter_le hb a) _).trans (j.budget b hb)
  rw [two_mul ((N-1).choose 2)]
  refine le_trans ?_ (Nat.add_le_add u v)
  exact le_of_eq (by ac_rfl)

theorem floor_count {H J : Fa} (g : Good true H) (j : Good false J) :
    N + 1 ≤ (H ∪ J).card := by
  have h : N*low ≤ total true := sum_low true false
  have h1 : 1 ≤ low := by unfold low; rw [N_eq]; decide
  have h2 : N ≤ N*low := by simpa only [mul_one] using Nat.mul_le_mul_left N h1
  rw [good_count g j,X_count]
  exact Nat.succ_le_succ ((h2.trans h).trans (Nat.le_add_right _ _))

end
end ScarLift
