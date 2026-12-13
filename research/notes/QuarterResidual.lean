import QuarterWide

namespace QuarterFifth.Wide
open Finset Filter Switch
open scoped Classical

noncomputable def outside (N : ℕ) (a : ℝ) :=
  (far N a).filter fun x => N^21 < x.1^100

theorem remove_once (N : ℕ) (a : ℝ) :
    (marked N).card + (far N a).card ≤ (small N).card + (outside N a).card := by
  let F := (far N a).filter fun x => ¬ N^21 < x.1^100
  have hsum : (outside N a).card + F.card = (far N a).card :=
    card_filter_add_card_filter_not _
  have sub (x) (h : x ∈ F) : x ∈ rest N :=
    (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1
  have hd : Disjoint (marked N) F := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (sub x hy)).2 hx
  have all (x : ℕ × ℕ) (hx : x ∈ marked N ∪ F) :
      x ∈ products N ∧ x.2.Prime ∧ x.1^100 ≤ N^21 := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨hp,_,_,hr,ht⟩ := mem_filter.mp h
      exact ⟨hp,hr,ht⟩
    · obtain ⟨q,r⟩ := x
      have hh := (mem_sdiff.mp (mem_filter.mp h).1).1
      exact ⟨(mem_sdiff.mp (sub _ h)).1, ((semi_iff N q r).mp hh).2,
        le_of_not_gt (mem_filter.mp h).2⟩
  have hc : (marked N ∪ F).card ≤ (small N).card := by
    apply card_le_card_of_injOn (fun x : ℕ × ℕ => N-x.1*x.2)
    · rintro ⟨q,r⟩ hx
      obtain ⟨h,hr,ht⟩ := all _ hx
      have hm := (Switch.reverse N q r h).1
      have hp := (mem_filter.mp (mem_filter.mp hm).1).1
      simp only [products,mem_filter] at h
      obtain ⟨_,hq,_,hl,_,_,hu,_⟩ := h
      have hl' : q < r.minFac := hl
      have hr' : r.Prime := hr
      rw [hr'.minFac_eq] at hl'
      exact mem_filter.mpr ⟨hp,q,r,hq,hr',hl'.le,by change N-(N-q*r)=q*r; omega,ht⟩
    · rintro ⟨q,r⟩ hx ⟨s,t⟩ hy he
      change N-q*r = N-s*t at he
      exact (Switch.reverse N q r (all _ hx).1).2.symm.trans
        ((congrArg (splitAt N) he).trans (Switch.reverse N s t (all _ hy).1).2)
  rw [card_union_of_disjoint hd] at hc
  omega

theorem residual (hs : SieveInput) {a : ℝ} (ha : a < 1/2) :
    ∀ᶠ N : ℕ in atTop, Even N →
      1.14986 * theta N ≤ ((pairs N).card:ℝ) + (outside N a).card +
        (layerCount N 3).card + (layerCount N 4).card := by
  filter_upwards [trimmed_lower ha, upper hs] with N hl hu he
  have h : ((marked N).card:ℝ) + (far N a).card ≤
      ((small N).card:ℝ) + (outside N a).card := by exact_mod_cast remove_once N a
  linarith only [h, hl he, hu he]
end QuarterFifth.Wide
#print axioms QuarterFifth.Wide.remove_once
#print axioms QuarterFifth.Wide.residual
