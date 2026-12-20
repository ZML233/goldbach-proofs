import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.World

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical

theorem two_values {k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (h : 0 < (univ.filter P).card ∧ (univ.filter P).card < k) (r : Bool) :
    ∃ y : Fin k, decide (P y) = r := by
  cases r with
  | true =>
    obtain ⟨y,hy⟩ := card_pos.mp h.1
    exact ⟨y,decide_eq_true (mem_filter.mp hy).2⟩
  | false =>
    have hn : ¬ (univ : Finset (Fin k)) ⊆ univ.filter P := by
      intro hh
      have hle := card_le_card hh
      rw [card_univ,Fintype.card_fin] at hle
      exact h.2.not_ge hle
    obtain ⟨y,_,hy⟩ := not_subset.mp hn
    exact ⟨y,decide_eq_false fun hP => hy (mem_filter.mpr ⟨mem_univ _,hP⟩)⟩

theorem size_pos (i : Cls) : 0 < size i := by
  have h : ∀ j : Cls, 0 < size j := by decide +kernel
  exact h i

set_option maxRecDepth 8000 in
theorem realize3to5 (x : Fin (size 3)) (r : Bool) :
    ∃ y : Fin (size 5), red ⟨3,x⟩ ⟨5,y⟩ = r := by
  have hc := YQrow x.val
  have hp : 0 < ((univ : Finset (Fin 182399)).filter (fun y => slot 182399 91200 x.val y.val)).card ∧
      ((univ : Finset (Fin 182399)).filter (fun y => slot 182399 91200 x.val y.val)).card < 182399 := by
    rw [hc]
    decide
  obtain ⟨y,hy⟩ := two_values _ hp r
  refine ⟨y,?_⟩
  have he : blockR 3 5 x.val y.val ↔ slot 182399 91200 x.val y.val := by
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  unfold red
  simp only [he]
  exact hy

set_option maxRecDepth 8000 in
theorem realize5to3 (x : Fin (size 5)) (r : Bool) :
    ∃ y : Fin (size 3), red ⟨5,x⟩ ⟨3,y⟩ = r := by
  have hc := YQcol x
  have hp : 0 < ((univ : Finset (Fin 182399000000)).filter (fun y => slot 182399 91200 y.val x.val)).card ∧
      ((univ : Finset (Fin 182399000000)).filter (fun y => slot 182399 91200 y.val x.val)).card < 182399000000 := by
    rw [hc]
    decide
  obtain ⟨y,hy⟩ := two_values _ hp r
  refine ⟨y,?_⟩
  have he : blockR 5 3 x.val y.val ↔ slot 182399 91200 y.val x.val := by
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  unfold red
  simp only [he]
  exact hy

set_option maxRecDepth 8000 in
theorem realize5to6 (x : Fin (size 5)) (r : Bool) :
    ∃ y : Fin (size 6), red ⟨5,x⟩ ⟨6,y⟩ = r := by
  have hc := QSrow x.val
  have hp : 0 < ((univ : Finset (Fin 182398715601)).filter (fun y => slot 182398715601 91198624401 x.val y.val)).card ∧
      ((univ : Finset (Fin 182398715601)).filter (fun y => slot 182398715601 91198624401 x.val y.val)).card < 182398715601 := by
    rw [hc]
    decide
  obtain ⟨y,hy⟩ := two_values _ hp r
  refine ⟨y,?_⟩
  have he : blockR 5 6 x.val y.val ↔ slot 182398715601 91198624401 x.val y.val := by
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  unfold red
  simp only [he]
  exact hy

set_option maxRecDepth 8000 in
theorem realize6to5 (x : Fin (size 6)) (r : Bool) :
    ∃ y : Fin (size 5), red ⟨6,x⟩ ⟨5,y⟩ = r := by
  have hc := QScol x
  have hp : 0 < ((univ : Finset (Fin 182399)).filter (fun y => slot 182398715601 91198624401 y.val x.val)).card ∧
      ((univ : Finset (Fin 182399)).filter (fun y => slot 182398715601 91198624401 y.val x.val)).card < 182399 := by
    rw [hc]
    split <;> decide
  obtain ⟨y,hy⟩ := two_values _ hp r
  refine ⟨y,?_⟩
  have he : blockR 6 5 x.val y.val ↔ slot 182398715601 91198624401 y.val x.val := by
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  unfold red
  simp only [he]
  exact hy

set_option maxRecDepth 8000 in
theorem realize7to9 (x : Fin (size 7)) (r : Bool) :
    ∃ y : Fin (size 9), red ⟨7,x⟩ ⟨9,y⟩ = r := by
  have hc := UZrow x.val
  have hp : 0 < ((univ : Finset (Fin 42000)).filter (fun y => slot 42000 25200 x.val y.val)).card ∧
      ((univ : Finset (Fin 42000)).filter (fun y => slot 42000 25200 x.val y.val)).card < 42000 := by
    rw [hc]
    decide
  obtain ⟨y,hy⟩ := two_values _ hp r
  refine ⟨y,?_⟩
  have he : blockR 7 9 x.val y.val ↔ slot 42000 25200 x.val y.val := by
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  unfold red
  simp only [he]
  exact hy

set_option maxRecDepth 8000 in
theorem realize9to7 (x : Fin (size 9)) (r : Bool) :
    ∃ y : Fin (size 7), red ⟨9,x⟩ ⟨7,y⟩ = r := by
  have hc := UZcol x
  have hp : 0 < ((univ : Finset (Fin 18000)).filter (fun y => slot 42000 25200 y.val x.val)).card ∧
      ((univ : Finset (Fin 18000)).filter (fun y => slot 42000 25200 y.val x.val)).card < 18000 := by
    rw [hc]
    decide
  obtain ⟨y,hy⟩ := two_values _ hp r
  refine ⟨y,?_⟩
  have he : blockR 9 7 x.val y.val ↔ slot 42000 25200 y.val x.val := by
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  unfold red
  simp only [he]
  exact hy

set_option maxRecDepth 8000 in
theorem realize10to12 (x : Fin (size 10)) (r : Bool) :
    ∃ y : Fin (size 12), red ⟨10,x⟩ ⟨12,y⟩ = r := by
  have hc := UZrow x.val
  have hp : 0 < ((univ : Finset (Fin 42000)).filter (fun y => slot 42000 25200 x.val y.val)).card ∧
      ((univ : Finset (Fin 42000)).filter (fun y => slot 42000 25200 x.val y.val)).card < 42000 := by
    rw [hc]
    decide
  obtain ⟨y,hy⟩ := two_values _ hp r
  refine ⟨y,?_⟩
  have he : blockR 10 12 x.val y.val ↔ slot 42000 25200 x.val y.val := by
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  unfold red
  simp only [he]
  exact hy

set_option maxRecDepth 8000 in
theorem realize12to10 (x : Fin (size 12)) (r : Bool) :
    ∃ y : Fin (size 10), red ⟨12,x⟩ ⟨10,y⟩ = r := by
  have hc := UZcol x
  have hp : 0 < ((univ : Finset (Fin 18000)).filter (fun y => slot 42000 25200 y.val x.val)).card ∧
      ((univ : Finset (Fin 18000)).filter (fun y => slot 42000 25200 y.val x.val)).card < 18000 := by
    rw [hc]
    decide
  obtain ⟨y,hy⟩ := two_values _ hp r
  refine ⟨y,?_⟩
  have he : blockR 12 10 x.val y.val ↔ slot 42000 25200 y.val x.val := by
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  unfold red
  simp only [he]
  exact hy

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem exceptional : ∀ i j : Cls, (colors i j).length ≠ 1 →
      (i = 3 ∧ j = 5) ∨
      (i = 5 ∧ j = 3) ∨
      (i = 5 ∧ j = 6) ∨
      (i = 6 ∧ j = 5) ∨
      (i = 7 ∧ j = 9) ∨
      (i = 9 ∧ j = 7) ∨
      (i = 10 ∧ j = 12) ∨
      (i = 12 ∧ j = 10) := by decide +kernel

theorem realize (v : Tv) (j : Cls) (r : Bool) (hr : r ∈ colors v.1 j) :
    ∃ w : Tv, w.1 = j ∧ red v w = r := by
  by_cases h : (colors v.1 j).length = 1
  · let w : Tv := ⟨j,⟨0,size_pos j⟩⟩
    have hw : red v w ∈ colors v.1 j := red_valid v w
    obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp h
    rw [hb] at hr hw
    exact ⟨w,rfl,(List.mem_singleton.mp hw).trans (List.mem_singleton.mp hr).symm⟩
  obtain ⟨i,x⟩ := v
  rcases exceptional i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨y,hy⟩ := realize3to5 x r
    exact ⟨⟨5,y⟩,rfl,hy⟩
  · obtain ⟨y,hy⟩ := realize5to3 x r
    exact ⟨⟨3,y⟩,rfl,hy⟩
  · obtain ⟨y,hy⟩ := realize5to6 x r
    exact ⟨⟨6,y⟩,rfl,hy⟩
  · obtain ⟨y,hy⟩ := realize6to5 x r
    exact ⟨⟨5,y⟩,rfl,hy⟩
  · obtain ⟨y,hy⟩ := realize7to9 x r
    exact ⟨⟨9,y⟩,rfl,hy⟩
  · obtain ⟨y,hy⟩ := realize9to7 x r
    exact ⟨⟨7,y⟩,rfl,hy⟩
  · obtain ⟨y,hy⟩ := realize10to12 x r
    exact ⟨⟨12,y⟩,rfl,hy⟩
  · obtain ⟨y,hy⟩ := realize12to10 x r
    exact ⟨⟨10,y⟩,rfl,hy⟩

theorem fresh_color (s : Bool) (a : Pt) (j : Cls) (r : Bool)
    (hr : r ∈ colors (cls a) j) (D : Bl) (hD : D.card ≤ 10) :
    ∃ x ∈ side s, cls x = j ∧ color a x = r ∧ unmarked x ∧ x ∉ D := by
  obtain ⟨w,hw,hc⟩ := realize (label a) j r hr
  obtain ⟨x,hx,he,hu,hn⟩ := fresh s w D hD
  exact ⟨x,hx,(congrArg Sigma.fst he).trans hw, by rw [color,he]; exact hc,hu,hn⟩

theorem fresh_class (s : Bool) (j : Cls) (D : Bl) (hD : D.card ≤ 10) :
    ∃ x ∈ side s, cls x = j ∧ unmarked x ∧ x ∉ D := by
  obtain ⟨x,hx,he,hu,hn⟩ := fresh s ⟨j,⟨0,size_pos j⟩⟩ D hD
  exact ⟨x,hx,congrArg Sigma.fst he,hu,hn⟩

end ScarLift
