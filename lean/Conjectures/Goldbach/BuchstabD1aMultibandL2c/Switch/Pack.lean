import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Bricks

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision aad9fe7,
PortWangRefinedExcludedSemiprimeUpper.
Source modules: SwitchPair, State, BrickAuxStarLift, BrickAuxStarPackParts, BrickAuxStarPack.
Every new pair is placed as a unit. The residual left and right
capacities are u and v. The extra reserve case handles late placements
without freezing the third group when its mass reaches 0.19.
-/

section
/- SPDX-License-Identifier: Apache-2.0
The two-at-a-time argument for the switched sieve. Variables are in logarithmic
units. Q is the left capacity, B = T-Q is the combined right capacity.
We keep the unused capacities u = Q-q and v = B-w-d, and d itself.
The original EXBrick.Star step at 0.5949 does not suffice for T above 0.61.
Here the third payment is maintained directly, without a lower bound on d.
-/
namespace EXBrick.SW613.SwitchPair


inductive Put (x u v d : ℝ) : ℝ → ℝ → ℝ → Prop
  | left : Put x u v d (u-x) v d
  | right : Put x u v d u (v-x) d
  | last : Put x u v d u (v-x) (d+x)

variable {D U G u v d x y : ℝ}

theorem terminal (s : State D U G u v d) (last : u+v ≤ G) :
    0 ≤ u ∧ 0 ≤ v ∧ D ≤ d+2*v ∧ u ≤ 2*(U-d) := by
  unfold State Simple Reserve at s
  grind

theorem step (s : State D U G u v d) (p : Simple D U G u d)
    (hx : 0 ≤ x) (h₂ : 2*x ≤ u+v) (hd : 7*x ≤ 2*(u+v+U-D)) :
    ∃ a b c, Put x u v d a b c ∧ State D U G a b c ∧ Simple D U G a c := by
  obtain ⟨hu,hv,hw,_⟩ := s
  by_cases h : x ≤ u
  · refine ⟨_,_,_,.left,?_,?_⟩
    · refine ⟨?_,hv,hw,.inl ?_⟩
      · grind
      · unfold Simple at *
        grind
    · unfold Simple at *
      grind
  by_cases h' : u ≤ 2*(U-(d+x))
  · exact ⟨_,_,_,.last,⟨hu, by grind, by grind, .inl (.inr h')⟩, .inr h'⟩
  exact ⟨_,_,_,.right,⟨hu, by grind, by grind, .inl p⟩, p⟩

theorem change (h : Reserve U G u v d) (hx : 0 ≤ x) :
    Reserve U G (u-x) v d := by
  unfold Reserve at *
  grind

theorem hold (h : Reserve U G u v d) (hp : ¬ u ≤ 2*(U-d))
    (hc : 3*x ≤ u+v) (hy0 : 0 ≤ y) (hy : y ≤ x) :
    x ≤ u ∧ (u-x ≤ 2*(U-d) ∨ y ≤ u-x) := by
  unfold Reserve at h
  grind

theorem conservation {a b c : ℝ} (p : Put x u v d a b c) :
    a+b = u+v-x := by
  cases p <;> grind

theorem pair (s : State D U G u v d) (hy : 0 ≤ y) (hyx : y ≤ x)
    (h₃ : 3*x ≤ u+v) (hd : 9*x ≤ 2*(u+v+U-D)) :
    ∃ a b c e f g, Put x u v d a b c ∧ Put y a b c e f g ∧ State D U G e f g := by
  have hx : 0 ≤ x := by grind
  have next {a b c : ℝ} (h : Put x u v d a b c) (hs : State D U G a b c)
      (hp : Simple D U G a c) :
      ∃ e f g, Put y a b c e f g ∧ State D U G e f g := by
    have hab := conservation h
    obtain ⟨e,f,g,hp',hs',_⟩ := step hs hp hy (by grind) (by grind)
    exact ⟨e,f,g,hp',hs'⟩
  by_cases h : Simple D U G u d
  · obtain ⟨a,b,c,hp,hs,hq⟩ := step s h hx (by grind) (by grind)
    obtain ⟨e,f,g,hp',hs'⟩ := next hp hs hq
    exact ⟨a,b,c,e,f,g,hp,hp',hs'⟩
  obtain ⟨_,hv,hw,hres⟩ := s
  have hres' : Reserve U G u v d := hres.resolve_left h
  obtain ⟨ha,hb⟩ := hold hres' (fun hh => h (.inr hh)) h₃ hy hyx
  have left := change hres' hx
  rcases hb with ha'|hb'
  · obtain ⟨e,f,g,hp',hs'⟩ := next .left ⟨by grind,hv,hw,.inr left⟩ (.inr ha')
    exact ⟨_,_,_,e,f,g,.left,hp',hs'⟩
  · exact ⟨_,_,_,_,_,_,.left,.left,⟨by grind,hv,hw,.inr (change left hy)⟩⟩

end EXBrick.SW613.SwitchPair
end

section
open Finset
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star

theorem Flex.size {ν q w d : ℝ} {s : Multiset ℝ} (h : Flex ν s q w d) :
    0 ≤ ν-0.00002-q ∧ 0.2262 ≤ d+(0.61302-ν-w-d) ∧ d ≤ 0.24976 := by
  rcases h with h|⟨h,_⟩
  · unfold State SwitchPair.State SwitchPair.Simple SwitchPair.Reserve at h
    rcases h with ⟨hu,hv,hd,(h|h)|⟨_,h|h|⟨h,_⟩⟩⟩ <;> exact ⟨hu,hd,by linarith⟩
  exact ⟨h.1,h.2.2.1,h.2.2.2.1⟩

theorem Paid.left {ν q x : ℝ} {s : Multiset ℝ} (h : Paid ν s q)
    (hx : 0 ≤ x) (hx' : x ≤ ν-0.00002-q) : Paid ν (x ::ₘ s) (x+q) := by
  obtain ⟨l,w,d,rfl,rfl,hl⟩ := h
  refine ⟨x ::ₘ l,w,d,by rw [Multiset.cons_add,Multiset.cons_add],Multiset.sum_cons _ _,?_⟩
  rw [Multiset.sum_cons]
  exact ⟨by linarith,hl.span,hl.near,by linarith only [hx,hl.dual]⟩

theorem Promise.left {ν q w d x : ℝ} (h : Promise ν q w d)
    (hx : 0 ≤ x) (hx' : x ≤ ν-0.00002-q) : Promise ν (x+q) w d := by
  rcases h with ⟨hu,hv,hd,hd',hr⟩
  refine ⟨by linarith,hv,hd,hd',?_⟩
  rw [show ν-0.00002-(x+q) = ν-0.00002-q-x by ring]
  exact SwitchPair.change hr hx


def pass (ν : ℝ) (s : Multiset ℝ) : Prop :=
  (∀ t ∈ s, t < 0.200999) ∧
  ∀ t ∈ s, (∀ a ∈ s, t ≤ a) →
    0.613 - s.sum - 2*t < 1.5*t - 0.02356 → Fits ν s t

theorem gate (ν : ℝ) : High.Gate (pass ν) :=
  fun t h => h.1 t (Multiset.mem_singleton_self t)

private theorem add_label {ν x a b c : ℝ} {l w d : Multiset ℝ}
    (h : SwitchPair.Put x (ν-0.00002-l.sum) (0.61302-ν-w.sum-d.sum) d.sum a b c) :
    ∃ L W D : Multiset ℝ, x ::ₘ (l+w+d) = L+W+D ∧
      a = ν-0.00002-L.sum ∧ b = 0.61302-ν-W.sum-D.sum ∧ c = D.sum := by
  cases h with
  | left =>
    refine ⟨x ::ₘ l,w,d,?_,?_,rfl,rfl⟩
    · rw [Multiset.cons_add,Multiset.cons_add]
    rw [Multiset.sum_cons]
    ring
  | right =>
    refine ⟨l,x ::ₘ w,d,?_,rfl,?_,rfl⟩
    · rw [Multiset.add_cons,Multiset.cons_add]
    rw [Multiset.sum_cons]
    ring
  | last =>
    refine ⟨l,w,x ::ₘ d,?_,rfl,?_,?_⟩
    · rw [Multiset.add_cons]
    · rw [Multiset.sum_cons]
      ring
    rw [Multiset.sum_cons]
    ring

theorem State.terminal {ν q w d : ℝ} (s : State ν q w d) (h : 0.495 ≤ q+w+d) :
    BB.SW613.Pack.Limits ν q w d := by
  unfold State at s
  obtain ⟨h₁,h₂,h₃,h₄⟩ := SwitchPair.terminal s (by linarith)
  constructor <;> linarith

theorem narrow_advance {ν x y : ℝ} {l w d : Multiset ℝ}
    (hs : Flex ν (l+w+d) l.sum w.sum d.sum)
    (hy : 0 ≤ y) (hy' : y ≤ x)
    (hc : 3*x ≤ 0.613-l.sum-w.sum-d.sum)
    (ht : 9*x ≤ 2*(0.613-l.sum-w.sum-d.sum+0.02356)) :
    Placed ν (y ::ₘ x ::ₘ (l+w+d)) := by
  let u := ν-0.00002-l.sum
  let v := 0.61302-ν-w.sum-d.sum
  have h₃ : 3*x ≤ u+v := by unfold u v; linarith only [hc]
  have hd : 9*x ≤ 2*(u+v+0.24976-0.2262) := by unfold u v; linarith only [ht]
  have hpair (h : State ν l.sum w.sum d.sum) : Placed ν (y ::ₘ x ::ₘ (l+w+d)) := by
    obtain ⟨a,b,c,e,f,g,hx,hy₁,hg⟩ := SwitchPair.pair h hy hy' h₃ hd
    obtain ⟨L,W,D,he,rfl,rfl,rfl⟩ := add_label (ν:=ν) (l:=l) (w:=w) (d:=d) hx
    obtain ⟨L',W',D',he',rfl,rfl,rfl⟩ := add_label (ν:=ν) (l:=L) (w:=W) (d:=D) hy₁
    rw [he]
    exact ⟨L',W',D',he',.inl hg⟩
  rcases hs with h|⟨h,hpaid⟩
  · exact hpair h
  have hu : 0 ≤ u := h.1
  have hv : 0 ≤ v := h.2.1
  have h₁ : 0.2262 ≤ d.sum+v := h.2.2.1
  by_cases hp : u ≤ 2*(0.24976-d.sum)
  · exact hpair ⟨hu,hv,h₁,.inl (.inr hp)⟩
  obtain ⟨hxu,hrest⟩ := SwitchPair.hold h.2.2.2.2 hp h₃ hy hy'
  have hx : 0 ≤ x := hy.trans hy'
  have he : ν-0.00002-(x ::ₘ l).sum = u-x := by
    unfold u
    rw [Multiset.sum_cons]
    ring
  have he' : x ::ₘ (l+w+d) = (x ::ₘ l)+w+d := by
    rw [Multiset.cons_add,Multiset.cons_add]
  rcases hrest with hp'|hyu
  · have hs' : SwitchPair.State 0.2262 0.24976 0.118 (u-x) v d.sum :=
      ⟨sub_nonneg.mpr hxu,hv,h₁,.inl (.inr hp')⟩
    obtain ⟨a,b,c,hy₁,hg,_⟩ := SwitchPair.step hs' (.inr hp') hy
      (by linarith only [h₃,hy']) (by linarith only [hd,hy'])
    rw [← he] at hy₁
    obtain ⟨L,W,D,he'',rfl,rfl,rfl⟩ := add_label (ν:=ν) (l:=x ::ₘ l) (w:=w) (d:=d) hy₁
    rw [he']
    exact ⟨L,W,D,he'',.inl hg⟩
  have hyu' : y ≤ ν-0.00002-(x+l.sum) := by linarith only [hyu]
  refine ⟨y ::ₘ x ::ₘ l,w,d,by rw [Multiset.cons_add,Multiset.cons_add,
    Multiset.cons_add,Multiset.cons_add],.inr ?_⟩
  rw [Multiset.sum_cons,Multiset.sum_cons]
  exact ⟨(h.left hx hxu).left hy hyu',(hpaid.left hx hxu).left hy hyu'⟩


end EXBrick.SW613.Star
end
end

section
/- BrickAuxStarLift -/
section

/-! Lift a three-part decomposition without assuming distinct labels.
The multiset lifting argument uses the label lemmas of Goldbach-Proofs,
WeakChenLi2026S2SieveLower.CutLimits (Apache-2.0). -/

open Finset
open EXBrick.Star (lift_labels)

namespace EXBrick.SW613.Star

theorem lift_limits {ν : ℝ} {r : ℕ} (v : Fin r → ℝ) {l w d : Multiset ℝ}
    (he : univ.val.map v = l + w + d) (hl : BB.SW613.Pack.Limits ν l.sum w.sum d.sum) :
    ∃ L W D : List (Fin r), (List.finRange r).Perm (L ++ W ++ D) ∧
      BB.SW613.Pack.Limits ν (WangS1.Split.mass v L) (WangS1.Split.mass v W) (WangS1.Split.mass v D) := by
  have hx : ((List.finRange r).map v : Multiset ℝ) = l + w + d := by
    rw [← Multiset.map_coe]
    exact he
  obtain ⟨L,W,D,hs,rfl,rfl,rfl⟩ := lift_labels v _ hx
  exact ⟨L,W,D,hs,by simpa only [Multiset.sum_coe, WangS1.Split.mass] using hl⟩

theorem erase_zero {ν : ℝ} {s l w d : Multiset ℝ}
    (he : (0:ℝ) ::ₘ s = l+w+d) (hl : Flex ν ((0:ℝ) ::ₘ s) l.sum w.sum d.sum) :
    ∃ L W D : Multiset ℝ, s = L+W+D ∧ Flex ν s L.sum W.sum D.sum := by
  have hl' : Flex ν s l.sum w.sum d.sum := by
    rcases hl with h|⟨h,a,b,c,h₀,h₁,h₂⟩
    · exact .inl h
    refine .inr ⟨h,?_⟩
    have hmem : (0:ℝ) ∈ a+b+c := h₀ ▸ Multiset.mem_cons_self 0 s
    rw [Multiset.mem_add,Multiset.mem_add] at hmem
    rcases hmem with (ha|hb)|hc
    · obtain ⟨A,rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.cons_add,Multiset.cons_add,Multiset.cons_inj_right] at h₀
      exact ⟨A,b,c,h₀,by simpa using h₁,by simpa using h₂⟩
    · obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.add_cons,Multiset.cons_add,Multiset.cons_inj_right] at h₀
      exact ⟨a,B,c,h₀,h₁,by simpa using h₂⟩
    obtain ⟨C,rfl⟩ := Multiset.exists_cons_of_mem hc
    rw [Multiset.add_cons,Multiset.cons_inj_right] at h₀
    exact ⟨a,b,C,h₀,h₁,by simpa using h₂⟩
  have h : (0:ℝ) ∈ l+w+d := he ▸ Multiset.mem_cons_self 0 s
  rw [Multiset.mem_add, Multiset.mem_add] at h
  rcases h with (h | h) | h
  · obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem h
    rw [Multiset.cons_add,Multiset.cons_add,Multiset.cons_inj_right] at he
    exact ⟨L,w,d,he,by simpa using hl'⟩
  · obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem h
    rw [Multiset.add_cons,Multiset.cons_add,Multiset.cons_inj_right] at he
    exact ⟨l,W,d,he,by simpa using hl'⟩
  · obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem h
    rw [Multiset.add_cons,Multiset.cons_inj_right] at he
    exact ⟨l,w,D,he,by simpa using hl'⟩

end EXBrick.SW613.Star

end
end

section
/- BrickAuxStarPackParts -/
section

/-! Odd initial segments, zero padding, and capacity of the remaining
labels. The room argument adapts the Goldbach-Proofs contributors'
PortWangSieveSbbSameBandPairLowerPremise/AllocProfile.lean, Apache-2.0. -/

open Finset
open WangS1.Split (acc term initial initial_succ mem_initial acc_fin term_fin Room)
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star

variable {r i : ℕ} {v : Fin r → ℝ}

open EXBrick.Star (part part_sum)

theorem part_cube (p : Wang2.Sort.Profile v 0.613 true) (hi : i < r)
    (ho : Odd (i+1)) : (part v i).sum + 3*v ⟨i,hi⟩ ≤ 0.613 := by
  rw [part_sum v hi.le]
  exact p.cube ⟨i,hi⟩ (by
    change JointTenth.Sort.marked true i
    simp [JointTenth.Sort.marked,Nat.not_even_iff_odd,ho])

end EXBrick.SW613.Star
end

end
end

section
/- BrickAuxStarPack -/
section

/-! Packing odd sieve tests. Each stage accepts two factors. For a wide
gap both insertions use the same payment rule. For a narrow gap the
tested odd segment may be redistributed together with its next factor.
A zero is used only temporarily when that next factor is absent. -/

open Finset
namespace EXBrick.SW613.Star

open EXBrick.Star (part part_next part_Iic part_all part_end)

private def Closed (ν : ℝ) (s : Multiset ℝ) : Prop :=
  ∃ l w d : Multiset ℝ, s = l+w+d ∧ BB.SW613.Pack.Limits ν l.sum w.sum d.sum

variable {ν : ℝ} {r i : ℕ} {v : Fin r → ℝ} {l w d : Multiset ℝ}

private theorem pair
    {x y : ℝ} (hs : Flex ν (l+w+d) l.sum w.sum d.sum)
    (hy : 0 ≤ y) (hy' : y ≤ x)
    (hc : (l+w+d).sum + 3*x ≤ 0.613)
    (hm : ∀ a ∈ x ::ₘ (l+w+d), x ≤ a)
    (ht : pass ν (x ::ₘ (l+w+d))) :
    Placed ν (y ::ₘ x ::ₘ (l+w+d)) := by
  by_cases h : 0.613 - (x ::ₘ (l+w+d)).sum - 2*x < 1.5*x - 0.02356
  · exact ht.2 x (Multiset.mem_cons_self _ _) hm h y hy hy'
  rw [Multiset.sum_cons,Multiset.sum_add,Multiset.sum_add] at h
  rw [Multiset.sum_add,Multiset.sum_add] at hc
  exact narrow_advance hs hy hy' (by linarith) (by linarith)

private theorem advance
    (p : Wang2.Sort.Profile v 0.613 true)
    (ht : ∀ j : Fin r, Odd (j.val+1) → pass ν ((Iic j).val.map v))
    (hi : i < r) (ho : Odd (i+1))
    (he : part v i = l+w+d) (hs : Flex ν (l+w+d) l.sum w.sum d.sum) :
    Placed ν (part v (i+2)) := by
  let j : Fin r := ⟨i,hi⟩
  have hstep (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ v j) :
      Placed ν (y ::ₘ part v (i+1)) := by
    rw [part_next v hi,he]
    apply pair hs hy hy'
    · rw [← he]
      exact part_cube p hi ho
    · rw [← he,← part_next v hi,part_Iic v hi]
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
      exact p.mono (mem_Iic.mp hb)
    · rw [← he,← part_next v hi,part_Iic v hi]
      exact ht j ho
  by_cases h : i+1 < r
  · rw [part_next v h]
    exact hstep _ (p.pos _) (p.mono (show j ≤ (⟨i+1,h⟩ : Fin r) from Nat.le_succ i))
  · obtain ⟨L,W,D,he',hs'⟩ := hstep 0 le_rfl (p.pos j)
    rw [part_all v (show r ≤ i+2 by omega),← part_all v (show r ≤ i+1 by omega)]
    exact erase_zero he' hs'

private theorem terminal {s : Multiset ℝ} (ht : 0.495 ≤ s.sum) (h : Placed ν s) :
    Closed ν s := by
  obtain ⟨l,w,d,rfl,hs⟩ := h
  rcases hs with hs|⟨_,a,b,c,he,_,hl⟩
  case inr => exact ⟨a,b,c,he,hl⟩
  rw [Multiset.sum_add,Multiset.sum_add] at ht
  exact ⟨l,w,d,rfl,hs.terminal ht⟩

private theorem march (hν : 0.0699 ≤ ν) (hν' : ν ≤ 0.33334)
    (p : Wang2.Sort.Profile v 0.613 true)
    (ht : ∀ j : Fin r, Odd (j.val+1) → pass ν ((Iic j).val.map v))
    (hm : 0.495 ≤ (univ.val.map v).sum) (n : ℕ) :
    Closed ν (univ.val.map v) ∨ Placed ν (part v (2*n)) := by
  induction n with
  | zero =>
    right
    refine ⟨0,0,0,by simp [part,WangS1.Split.initial],.inl ?_⟩
    rw [Multiset.sum_zero]
    unfold State SwitchPair.State
    exact ⟨by linarith,by linarith,by linarith,Or.inl (.inl (by norm_num))⟩
  | succ n ih =>
    rcases ih with h|h
    · exact Or.inl h
    by_cases hi : 2*n < r
    · obtain ⟨l,w,d,he,hs⟩ := h
      have ho : Odd (2*n+1) := ⟨n,rfl⟩
      rw [Nat.mul_succ]
      exact Or.inr (advance p ht hi ho he (he ▸ hs))
    · rw [part_all v (le_of_not_gt hi)] at h
      exact Or.inl (terminal hm h)

theorem can_pack (ν : ℝ) (hν : 0.0699 ≤ ν) (hν' : ν ≤ 0.33334) :
    EXBrick.Sort.CanPack613 (pass ν) 0.613 ν := by
  intro r v p ht hmass
  have hm : 0.495 ≤ (univ.val.map v).sum := by
    rw [part_end,Multiset.sum_coe]
    exact hmass
  have hclosed : Closed ν (univ.val.map v) := by
    rcases march hν hν' p ht hm r with h|h
    · exact h
    · rw [part_all v (show r ≤ 2*r by omega)] at h
      exact terminal hm h
  obtain ⟨l,w,d,he,hs⟩ := hclosed
  exact lift_limits v he hs

end EXBrick.SW613.Star

end
end
