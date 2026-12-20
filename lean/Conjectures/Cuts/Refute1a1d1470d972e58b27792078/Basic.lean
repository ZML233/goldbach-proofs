import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.World

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

def C : Fa := tCover cls color
def All : Fa := (univ : Bl).powersetCard 3
def Wins : Fa := (univ : Bl).powersetCard 5
def Base : Fa := (side true).powersetCard 3 ∪ (side false).powersetCard 3
def X : Fa := C \ Base
def raw (s : Bool) : Fa := (side s).powersetCard 3 \ C
def faces (s : Bool) : Fa := (side s).powersetCard 3 ∩ C
def link (S : Bl) (v : Pt) : Fa := (S.powersetCard 2).filter fun q => insert v q ∈ C
def deg (H : Fa) (a : Pt) : ℕ := (H.filter fun h => a ∈ h).card
def rate (s : Bool) (a : Pt) : ℕ := (link (side (!s)) a).card
def total (s : Bool) : ℕ := ∑ a ∈ side s, rate s a
def unit (s : Bool) : ℕ := if s then 1 else 0
def markedPair (h : Bl) : Prop := ∃ x ∈ h, ∃ y ∈ h, x ≠ y ∧ idx x ∈ marks ∧ idx y ∈ marks
def eligible (s : Bool) : Fa := (raw s).filter markedPair

theorem C_mem (e : Bl) : e ∈ C ↔ e.card = 3 ∧ ¬(mixed color e ∨ special cls e) := by
  simp [C,tCover,mem_powersetCard]

theorem C_card {e : Bl} (h : e ∈ C) : e.card = 3 := ((C_mem _).mp h).1

theorem C_cover {S : Bl} (h : S ∈ Wins) : ∃ e ∈ C, e ⊆ S :=
  local5 cls color color_sym (fun a b _ => color_valid a b) S (mem_powersetCard.mp h).2

theorem C_sub : C ⊆ All := filter_subset _ _

theorem base_side (s : Bool) : Base = (side s).powersetCard 3 ∪ (side (!s)).powersetCard 3 := by
  cases s
  · exact union_comm _ _
  · rfl

theorem base_sub (s : Bool) : (side s).powersetCard 3 ⊆ Base := by
  rw [base_side s]
  exact subset_union_left

theorem side_excl {s : Bool} {a : Pt} (ha : a ∈ side s) : a ∉ side (!s) :=
  disjoint_left.mp (side_disj s) ha

theorem side3_disj (s : Bool) :
    Disjoint ((side s).powersetCard 3) ((side (!s)).powersetCard 3) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨h,hc⟩ := mem_powersetCard.mp hx
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < x.card by omega)
  exact side_excl (h hv) ((mem_powersetCard.mp hy).1 hv)

theorem inc_sum (S : Bl) (H : Fa) :
    (∑ a ∈ S, deg H a) = ∑ h ∈ H, (h ∩ S).card := by
  simp only [deg, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [← card_filter,filter_mem_eq_inter, inter_comm]

theorem deg_sum {S : Bl} {H : Fa} (h : H ⊆ S.powersetCard 3) :
    ∑ a ∈ S, deg H a = 3 * H.card := by
  rw [inc_sum]
  have hc : ∀ x ∈ H, (x ∩ S).card = 3 := by
    intro x hx
    obtain ⟨hs,h3⟩ := mem_powersetCard.mp (h hx)
    rw [inter_eq_left.mpr hs,h3]
  rw [sum_congr rfl hc, sum_const, smul_eq_mul, mul_comm]

theorem deg_mono {H J : Fa} (h : H ⊆ J) (a : Pt) : deg H a ≤ deg J a :=
  card_le_card (filter_subset_filter _ h)

theorem deg_diff {H J : Fa} (h : J ⊆ H) (a : Pt) :
    deg (H \ J) a + deg J a = deg H a := by
  have e : ((H \ J).filter fun x => a ∈ x) = (H.filter fun x => a ∈ x) \ (J.filter fun x => a ∈ x) := by
    ext x
    simp only [mem_filter, mem_sdiff]
    tauto
  simp only [deg,e]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ h)

theorem erase_inj (a : Pt) {H : Fa} :
    Set.InjOn (fun h : Bl => h.erase a) ↑(H.filter fun h => a ∈ h) := by
  intro h hh g hg eq
  exact (insert_erase (mem_filter.mp hh).2).symm.trans
    ((congrArg (insert a) eq).trans (insert_erase (mem_filter.mp hg).2))

theorem deg_all {S : Bl} {a : Pt} (ha : a ∈ S) :
    deg (S.powersetCard 3) a = (S.card - 1).choose 2 := by
  rw [← card_erase_of_mem ha, ← card_powersetCard]
  apply card_bij (fun h _ => h.erase a)
  · intro h hh
    obtain ⟨hS,hv⟩ := mem_filter.mp hh
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    exact mem_powersetCard.mpr ⟨erase_subset_erase a hs, by rw [card_erase_of_mem hv,hc]⟩
  · exact fun _ hx _ hy e => erase_inj a hx hy e
  · intro q hq
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hq
    have hn : a ∉ q := fun h => notMem_erase _ _ (hs h)
    exact ⟨insert a q,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset ha (hs.trans (erase_subset _ _)),by rw [card_insert_of_notMem hn,hc]⟩,
      mem_insert_self _ _⟩,erase_insert hn⟩

theorem deg_faces (s : Bool) {a : Pt} (ha : a ∈ side s) :
    deg (faces s) a = (link (side s) a).card := by
  apply card_bij (fun h _ => h.erase a)
  · intro h hh
    obtain ⟨hh',hv⟩ := mem_filter.mp hh
    obtain ⟨hS,hC⟩ := mem_inter.mp hh'
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
      by rw [card_erase_of_mem hv,hc]⟩, by rw [insert_erase hv]; exact hC⟩
  · exact fun _ hx _ hy e => erase_inj a hx hy e
  · intro q hq
    obtain ⟨hS,hC⟩ := mem_filter.mp hq
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    have hn : a ∉ q := by
      intro h
      have hc' := C_card hC
      rw [insert_eq_of_mem h,hc] at hc'
      exact (by decide : (2 : ℕ) ≠ 3) hc'
    exact ⟨insert a q,mem_filter.mpr ⟨mem_inter.mpr
      ⟨mem_powersetCard.mpr ⟨insert_subset ha hs,C_card hC⟩,hC⟩,mem_insert_self _ _⟩,
      erase_insert hn⟩

theorem deg_raw (s : Bool) {a : Pt} (ha : a ∈ side s) :
    deg (raw s) a + (link (side s) a).card = (N-1).choose 2 := by
  have h := deg_diff (show faces s ⊆ (side s).powersetCard 3 from inter_subset_left) a
  rw [deg_faces s ha,deg_all ha,side_card] at h
  simpa only [raw,faces,sdiff_inter_self_left] using h

theorem raw_card_add (s : Bool) : (raw s).card + (faces s).card = N.choose 3 := by
  rw [raw, faces, card_sdiff_add_card_inter, card_powersetCard, side_card]

theorem choose3 (n : ℕ) : 6 * n.choose 3 = n * (n-1) * (n-2) := by
  rw [← show Nat.factorial 3 = 6 from rfl, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial]
  ring

end
end ScarLift
