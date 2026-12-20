import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Basic

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

theorem pair_fiber {V : Type} [DecidableEq V] (S : Finset V) {q : Finset V}
    (hq : q ∈ S.powersetCard 2) :
    ((S ×ˢ S).filter fun z => ({z.1,z.2} : Finset V) = q).card = 2 := by
  obtain ⟨sub,hc⟩ := mem_powersetCard.mp hq
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  have ha := sub (mem_insert_self _ _)
  have hb := sub (mem_insert_of_mem (mem_singleton_self _))
  have eq : ((S ×ˢ S).filter fun z => ({z.1,z.2} : Finset V) = {a,b}) =
      {(a,b),(b,a)} := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_,he⟩
      have h1 : a ∈ ({x,y} : Finset V) := he.symm ▸ mem_insert_self _ _
      have h2 : b ∈ ({x,y} : Finset V) := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert,mem_singleton] at h1 h2
      grind
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨⟨ha,hb⟩,rfl⟩
      · exact ⟨⟨hb,ha⟩,pair_comm _ _⟩
  rw [eq,card_pair (by simp [hab])]

def atom (a b c : Pt) : ℕ := if ({a,b,c} : Bl) ∈ C then 1 else 0

theorem triple_ne {a b c : Pt} (h : ({a,b,c} : Bl) ∈ C) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hc := C_card h
  have hbc : b ≠ c := by
    rintro rfl
    rw [insert_eq_of_mem (mem_singleton_self _)] at hc
    have hu : ({a,b} : Bl).card ≤ 2 := card_le_two
    omega
  have ha : a ∉ ({b,c} : Bl) := by
    intro ha
    rw [insert_eq_of_mem ha,card_pair hbc] at hc
    exact (by decide : (2 : ℕ) ≠ 3) hc
  simp only [mem_insert,mem_singleton,not_or] at ha
  exact ⟨ha.1,ha.2,hbc⟩

theorem link_count (S : Bl) (a : Pt) :
    2 * (link S a).card = ∑ b ∈ S, ∑ c ∈ S, atom a b c := by
  let f := fun z : Pt × Pt => ({z.1,z.2} : Bl)
  have hf (q) (hq : q ∈ link S a) :
      ((S ×ˢ S).filter fun z => f z = q).card = 2 :=
    pair_fiber S (mem_filter.mp hq).1
  have h : ((S ×ˢ S).filter fun z => f z ∈ link S a) =
      ((S ×ˢ S).filter fun z => ({a,z.1,z.2} : Bl) ∈ C) := by
    apply filter_congr
    rintro ⟨b,c⟩ hz
    obtain ⟨hb,hc⟩ := mem_product.mp hz
    simp only [link,mem_filter,f]
    refine and_iff_right_of_imp ?_
    intro hh
    exact mem_powersetCard.mpr ⟨insert_subset hb (singleton_subset_iff.mpr hc),
      card_pair (triple_ne hh).2.2⟩
  have e := sum_card_fiberwise_eq_card_filter (S ×ˢ S) (link S a) f
  rw [sum_congr rfl hf,sum_const,smul_eq_mul,mul_comm,h,card_filter,sum_product] at e
  exact e

theorem coord_sum (s t : Bool) (f : Tv → ℕ) :
    (∑ a ∈ side s, f (label a)) = ∑ a ∈ side t, f (label a) := by
  have lift (b : Bool) : ∑ a ∈ side b, f (label a) = ∑ v : Tv, K * f v := by
    rw [← sum_fiberwise (side b) label (fun x => f (label x))]
    apply sum_congr rfl
    intro v _
    have e := count_side b (fun w => w = v)
    rw [show (univ.filter fun w => w = v) = ({v} : Finset Tv) by ext u; simp,
      card_singleton,one_mul] at e
    rw [sum_congr rfl (show ∀ a ∈ (side b).filter (fun x => label x = v),
      f (label a) = f v from fun _ h => congrArg f (mem_filter.mp h).2),
      sum_const,smul_eq_mul,e]
  rw [lift s,lift t]

end
end ScarLift
