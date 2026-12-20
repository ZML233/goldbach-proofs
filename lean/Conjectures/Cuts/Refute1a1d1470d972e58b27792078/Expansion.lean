import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Restore
import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Cross

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

def vertices (D : Fa) : Bl := D.biUnion id

theorem mem_vertices {a : Pt} {D : Fa} : a ∈ vertices D ↔ ∃ h ∈ D, a ∈ h :=
  mem_biUnion

theorem vertices_sub {s : Bool} {D : Fa} (sub : D ⊆ (side s).powersetCard 3) :
    vertices D ⊆ side s := by
  intro a ha
  obtain ⟨h,hh,ha'⟩ := mem_vertices.mp ha
  exact (mem_powersetCard.mp (sub hh)).1 ha'

theorem vertices_three {s : Bool} {D : Fa} (sub : D ⊆ (side s).powersetCard 3) :
    D ⊆ (vertices D).powersetCard 3 := by
  intro h hh
  exact mem_powersetCard.mpr ⟨fun _ ha => mem_vertices.mpr ⟨h,hh,ha⟩,
    (mem_powersetCard.mp (sub hh)).2⟩

theorem vertices_full {s : Bool} {H : Fa} (g : Good s H) : vertices H = side s := by
  apply Subset.antisymm (vertices_sub g.internal)
  intro a ha
  have hp := (show 0 < floorDeg by unfold floorDeg; rw [N_eq]; decide).trans_le (g.hefty a ha)
  obtain ⟨h,hh⟩ := card_pos.mp hp
  exact mem_vertices.mpr ⟨h,(mem_filter.mp hh).1,(mem_filter.mp hh).2⟩

theorem small_number (k : ℕ) (hk : 0 < k) (hb : 5*k ≤ 4*N) : k.choose 3 < k*low := by
  have hi : k ≤ 4*N/5 := by omega
  have h := Nat.mul_le_mul (show k-1 ≤ 4*N/5 by omega) (show k-2 ≤ 4*N/5 by omega)
  have e := choose3 k
  rw [Nat.mul_assoc] at e
  have hi' : 4*N/5 * (4*N/5) < 6*low := by unfold low; rw [N_eq]; decide
  have hn := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt h hi') hk
  rw [← e, mul_left_comm k 6 low] at hn
  omega

theorem small_expansion {s : Bool} {D : Fa} (sub : D ⊆ (side s).powersetCard 3)
    (hne : D.Nonempty) (hb : 5*(vertices D).card ≤ 4*N) :
    D.card < (cross s (vertices D)).card := by
  have hi := card_le_card (vertices_three sub)
  rw [card_powersetCard] at hi
  obtain ⟨h,hh⟩ := hne
  have hc := (mem_powersetCard.mp (sub hh)).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < h.card by omega)
  have hp := card_pos.mpr (show (vertices D).Nonempty from ⟨a,mem_vertices.mpr ⟨h,hh,ha⟩⟩)
  rw [cross_card (vertices_sub sub)]
  have lo := sum_le_sum (s := vertices D) (fun b _ => (link_range (!s) b).1)
  rw [sum_const,smul_eq_mul] at lo
  exact lt_of_le_of_lt hi ((small_number _ hp hb).trans_le lo)

def isolated (H : Fa) (U : Bl) (a : Pt) : Fa :=
  (H.filter fun h => a ∈ h).filter fun h => ¬∃ b ∈ U, b ≠ a ∧ b ∈ h

theorem isolated_bound {s : Bool} {H : Fa} (g : Good s H) {U : Bl} (hu : U.card ≤ N/5)
    (a : Pt) (ha : a ∈ side s) : rate s a + 2 ≤ (isolated H U a).card := by
  have h := card_filter_add_card_filter_not (s := H.filter fun h => a ∈ h)
    (fun h => ∃ b ∈ U, b ≠ a ∧ b ∈ h)
  have le := (other_vertices g.internal a U).trans (Nat.mul_le_mul_right _ hu)
  have l := g.hefty a ha
  have r : rate s a ≤ high := (link_range (!s) a).2
  have c : N/5 * N + (high + 2) ≤ floorDeg := by unfold high floorDeg; rw [N_eq]; decide
  unfold isolated
  unfold deg at l
  omega

theorem isolated_disj (H : Fa) (U : Bl) :
    (U : Set Pt).PairwiseDisjoint (isolated H U) := by
  intro a _ b hb hab
  apply disjoint_left.mpr
  intro h ha hh
  exact (mem_filter.mp ha).2 ⟨b,hb,hab.symm,(mem_filter.mp (mem_filter.mp hh).1).2⟩

theorem isolated_sub {s : Bool} (H D : Fa) :
    (side s \ vertices D).biUnion (isolated H (side s \ vertices D)) ⊆ H \ D := by
  intro h hh
  obtain ⟨a,ha,hh'⟩ := mem_biUnion.mp hh
  obtain ⟨hhH,hah⟩ := mem_filter.mp (mem_filter.mp hh').1
  exact mem_sdiff.mpr ⟨hhH,fun hD => (mem_sdiff.mp ha).2 (mem_vertices.mpr ⟨h,hD,hah⟩)⟩

theorem large_expansion {s : Bool} {D H : Fa} (g : Good s H) (sub : D ⊆ H)
    (hne : vertices D ≠ side s) (hb : 4*N < 5*(vertices D).card) :
    D.card < (cross s (vertices D)).card := by
  let T := vertices D
  let U := side s \ T
  have ht : T ⊆ side s := vertices_sub (sub.trans g.internal)
  have hc : U.card + T.card = N := (card_sdiff_add_card_eq_card ht).trans (side_card s)
  have ht' : T.card < N :=
    (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht,hne⟩)).trans_eq (side_card s)
  change 4*N < 5*T.card at hb
  have hu : U.card ≤ N/5 := by omega
  have lo := sum_le_sum (s := U) (fun a ha => isolated_bound g hu a (mem_sdiff.mp ha).1)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_biUnion (isolated_disj H U)] at lo
  have l := lo.trans (card_le_card (isolated_sub (s := s) H D))
  have eq : (∑ a ∈ U, rate s a) + (∑ a ∈ T, rate s a) = total s := sum_sdiff ht
  have h1 := card_sdiff_add_card_eq_card sub
  rw [g.count] at h1
  have h2 : unit s ≤ 1 := by cases s <;> decide
  rw [cross_card ht]
  change D.card < ∑ a ∈ T, rate s a
  omega

end
end ScarLift
