import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Space

/- SPDX-License-Identifier: Apache-2.0

Extend one clopen region to the next level. The three-way test at a
meeting cancels the two consecutive values that agree in the limit at
either endpoint. A separate clopen restriction keeps the region inside
the prescribed open set.
-/

open Set Filter Function
open scoped Classical
noncomputable section
namespace CellBound

def Spread (A G : Signal) : Set Site :=
  {b | send A G b.1 b.2.val.base}

theorem spread_full {A G : Signal} {c : Zone} {t : Label} (ht : send A G c t) :
    Full (Spread A G) c t := by
  rintro a rfl
  exact ht

theorem spread_subset {B A : Signal} {Q : Set Site}
    (h : ∀ c r x, B c r x → Covered Q c r x) : Spread B A ⊆ Q := by
  intro b hb
  obtain ⟨c,r,x,hw,hx⟩ := send_source hb
  exact h c r x hx _ hw

def Fits (A : Signal) (c r : ℕ) (x : Label) : Prop :=
  match zoneEquiv.symm c with
  | (i,p,d,.inl _) => A i p (render d (sample (extra x) r)) =
                      A i p (render d (sample (extra x) (r+1)))
  | (_,_,_,.inr _) => True

theorem fits_tail {A : Signal} (ha : RegularSignal A) (c : Zone) :
    TailTest (Fits A c) := by
  intro u t hu r hr
  rcases zone_cases c with ⟨i,p,d,b,rfl⟩|⟨i,p,d,a,b,rfl⟩
  · simp only [Fits, prep, Equiv.symm_apply_apply]
    exact jump_agree hu.extra hr (ha i p) d
  · simp only [Fits, joint, Equiv.symm_apply_apply]
    exact Eventually.of_forall fun _ => trivial

theorem guard_left {A G : Signal} {i p r s : ℕ} {d : Code} {w : Label}
    (h : Fits A (prep i p d true) r (Meeting.left d r s w)) :
    guardBit A i p d r s w = send A G (prep i p d true) (Meeting.left d r s w) := by
  rw [send_prep]
  apply agreeBit_left
  simpa only [Fits, prep, Equiv.symm_apply_apply, Meeting.left_now, Meeting.left_next] using h

theorem guard_right {A G : Signal} {i p r s : ℕ} {d : Code} {w : Label}
    (h : Fits A (prep i p d false) s (Meeting.right d r s w)) :
    guardBit A i p d r s w = send A G (prep i p d false) (Meeting.right d r s w) := by
  rw [send_prep]
  apply agreeBit_right
  simpa only [Fits, prep, Equiv.symm_apply_apply, Meeting.right_now, Meeting.right_next] using h

theorem send_recovers {A B G : Signal} {c r z : ℕ} {x w : Label}
    (hw : Wire c r x z w) (hf : Fits A c r x)
    (hb : B c r x = send A G c x) : send B A z w ↔ send A G c x := by
  rcases zone_cases z with ⟨i,p,d,b,rfl⟩|⟨i,p,d,a,b,rfl⟩
  · obtain ⟨rfl,rfl,rfl⟩ := wire_prep_iff.mp hw
    rw [send_prep, hb]
  · rw [send_joint]
    rcases wire_joint_iff.mp hw with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · rw [guard_left (G := G) hf, hb]
      exact ⟨And.left, fun e => ⟨e,Or.inl e⟩⟩
    · rw [guard_right (G := G) hf, hb]
      exact ⟨And.left, fun e => ⟨e,Or.inr e⟩⟩

theorem cover_tail {A G : Signal} {Q : Set Site}
    (ha : RegularSignal A) (hg : RegularSignal G) (hq : Reach (Spread A G) Q)
    (c : Zone) : TailTest (fun r x => send A G c x → Covered Q c r x) := by
  intro u t hu r hr
  by_cases h : send A G c t
  · filter_upwards [hq.uniform (spread_full h) hu hr] with i hi
    exact fun _ => hi
  · filter_upwards [steady_send ha hg c hu] with i hi
    exact fun e => (h (hi.mp e)).elim

theorem extend_spread {A G : Signal} {Q : Set Site}
    (ha : RegularSignal A) (hg : RegularSignal G) (hq : Reach (Spread A G) Q) :
    ∃ B, RegularSignal B ∧ Spread B A ⊆ Q ∧ Follows (Spread A G) (Spread B A) := by
  choose H hH ht hs using fun c => (cover_tail ha hg hq c).shrink
  let B : Signal := fun c r x => send A G c x ∧ H c r x
  refine ⟨B, fun c r => (steady_send ha hg c).and (hH c r),
    spread_subset (fun c r x hx => hs c r x hx.2 hx.1), ?_⟩
  rintro ⟨c,a⟩
  have hh := a.val.eventually_piece (H c) fun _ hu _ hr => ht c hu hr
  have hf := a.val.eventually_piece (Fits A c) fun _ hu _ hr => fits_tail ha c hu hr
  filter_upwards [hh, hf, a.val.eventually_const (steady_send ha hg c)] with r hr hf' he
  rintro b ⟨x,hx,hw⟩
  have eq : B c r x = send A G c x := propext ⟨And.left, fun e => ⟨e,hr x hx⟩⟩
  exact (send_recovers hw (hf' x hx) eq).trans (iff_of_eq (he x hx))

end CellBound
