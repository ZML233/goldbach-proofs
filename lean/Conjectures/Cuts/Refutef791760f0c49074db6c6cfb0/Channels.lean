import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Parameters

/- SPDX-License-Identifier: Apache-2.0

The ports between two successive levels. Private channels are indexed by
the parent's zone, rank, finite-coordinate code and side. A meeting channel
receives a left and a right projection from the corresponding pair of zones.
-/

open Set Filter Function
open scoped Classical
noncomputable section
namespace CellBound

abbrev Zone := ℕ
abbrev Address := ℕ × ℕ × Code × (Bool ⊕ (ℕ × ℕ))

def zoneEquiv : Address ≃ Zone := by
  letI := Encodable.ofCountable Address
  letI := Denumerable.ofEncodableOfInfinite Address
  exact Denumerable.eqv _

def prep (c p : ℕ) (d : Code) (side : Bool) : Zone :=
  zoneEquiv (c,p,d,.inl side)

def joint (c p : ℕ) (d : Code) (r s : ℕ) : Zone :=
  zoneEquiv (c,p,d,.inr (r,s))

theorem prep_inj {c p c' p' : ℕ} {d d' : Code} {a b : Bool}
    (e : prep c p d a = prep c' p' d' b) : c = c' ∧ p = p' ∧ d = d' ∧ a = b := by
  simpa only [Prod.mk.injEq, Sum.inl.injEq] using zoneEquiv.injective e

theorem zone_cases (z : Zone) :
    (∃ c p d b, z = prep c p d b) ∨ (∃ c p d r s, z = joint c p d r s) := by
  obtain ⟨⟨c,p,d,b|⟨r,s⟩⟩,hz⟩ := zoneEquiv.surjective z
  · exact Or.inl ⟨_,_,_,_,hz.symm⟩
  · exact Or.inr ⟨_,_,_,_,_,hz.symm⟩

/-- A wire connects the source label x in zone c at rank r to the next
label w in zone z. -/
def Wire (c r : ℕ) (x : Label) (z : Zone) (w : Label) : Prop :=
  match zoneEquiv.symm z with
  | (i,p,_,.inl _) => c = i ∧ r = p ∧ x = original w
  | (i,p,d,.inr (a,b)) =>
    (c = prep i p d true ∧ r = a ∧ x = Meeting.left d a b w) ∨
    (c = prep i p d false ∧ r = b ∧ x = Meeting.right d a b w)

theorem wire_prep_iff {c r i p : ℕ} {x w : Label} {d : Code} {b : Bool} :
    Wire c r x (prep i p d b) w ↔ c = i ∧ r = p ∧ x = original w := by
  rw [Wire, prep, Equiv.symm_apply_apply]

theorem wire_joint_iff {c r i p : ℕ} {x w : Label} {d : Code} {a b : ℕ} :
    Wire c r x (joint i p d a b) w ↔
      (c = prep i p d true ∧ r = a ∧ x = Meeting.left d a b w) ∨
      (c = prep i p d false ∧ r = b ∧ x = Meeting.right d a b w) := by
  rw [Wire, joint, Equiv.symm_apply_apply]

theorem wire_prep (c r : ℕ) (d : Code) (b : Bool) (w : Label) :
    Wire c r (original w) (prep c r d b) w := wire_prep_iff.mpr ⟨rfl,rfl,rfl⟩

theorem wire_left (c p : ℕ) (d : Code) (r s : ℕ) (w : Label) :
    Wire (prep c p d true) r (Meeting.left d r s w) (joint c p d r s) w :=
  wire_joint_iff.mpr (.inl ⟨rfl,rfl,rfl⟩)

theorem wire_right (c p : ℕ) (d : Code) (r s : ℕ) (w : Label) :
    Wire (prep c p d false) s (Meeting.right d r s w) (joint c p d r s) w :=
  wire_joint_iff.mpr (.inr ⟨rfl,rfl,rfl⟩)

theorem incoming_bound (z : Zone) : ∃ m, ∀ c r x w, Wire c r x z w → r < m := by
  rcases zone_cases z with ⟨i,p,d,b,rfl⟩|⟨i,p,d,a,b,rfl⟩
  · refine ⟨p+1, fun c r x w h => ?_⟩
    rw [(wire_prep_iff.mp h).2.1]
    exact Nat.lt_succ_self p
  · refine ⟨max a b + 1, fun c r x w h => ?_⟩
    rcases wire_joint_iff.mp h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> omega

theorem Wire.compare {c k r s z : ℕ} {x y w : Label} (hx : Wire c r x z w)
    (hy : Wire k s y z w) :
    (c = k ∧ r = s ∧ x = y) ∨ (slot y = r ∧ s ≤ budget x r) ∨
      (slot x = s ∧ r ≤ budget y s) := by
  rcases zone_cases z with ⟨i,p,d,b,rfl⟩|⟨i,p,d,a,b,rfl⟩
  · obtain ⟨rfl,rfl,rfl⟩ := wire_prep_iff.mp hx
    exact Or.inl ⟨(wire_prep_iff.mp hy).1.symm, (wire_prep_iff.mp hy).2.1.symm,
      (wire_prep_iff.mp hy).2.2.symm⟩
  · rcases wire_joint_iff.mp hx with ⟨hc,hr,hx⟩|⟨hc,hr,hx⟩ <;>
      rcases wire_joint_iff.mp hy with ⟨hk,hs,hy⟩|⟨hk,hs,hy⟩ <;>
      rw [hc, hr, hx, hk, hs, hy]
    · exact Or.inl ⟨rfl,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨Meeting.index d a b w, Meeting.upper d a b w⟩)
    · exact Or.inr (Or.inr ⟨Meeting.index d a b w, Meeting.upper d a b w⟩)
    · exact Or.inl ⟨rfl,rfl,rfl⟩

abbrev Signal := Zone → ℕ → Label → Prop

def RegularSignal (A : Signal) : Prop := ∀ c r, Steady (A c r)

def agreeBit (P Q R : Prop) := (P ↔ Q) ↔ R

theorem agreeBit_left (P Q R : Prop) (e : Q = R) : agreeBit P Q R = P := by
  apply propext
  unfold agreeBit
  tauto

theorem agreeBit_right (P Q R : Prop) (e : R = P) : agreeBit P Q R = Q := by
  apply propext
  unfold agreeBit
  tauto

theorem agreeBit_true : agreeBit True True True := by unfold agreeBit; simp

def guardBit (G : Signal) (c p : ℕ) (d : Code) (r s : ℕ) (w : Label) : Prop :=
  agreeBit (G c p (original (Meeting.left d r s w)))
    (G c p (original (Meeting.right d r s w)))
    (G c p (render d (Meeting.middle r w)))

def send (A G : Signal) (z : Zone) (w : Label) : Prop :=
  match zoneEquiv.symm z with
  | (c,p,_,.inl _) => A c p (original w)
  | (c,p,d,.inr (r,s)) =>
    guardBit G c p d r s w ∧
      (A (prep c p d true) r (Meeting.left d r s w) ∨
       A (prep c p d false) s (Meeting.right d r s w))

theorem send_prep (A G : Signal) (c p : ℕ) (d : Code) (b : Bool) (w : Label) :
    send A G (prep c p d b) w = A c p (original w) := by
  rw [send, prep, Equiv.symm_apply_apply]

theorem send_joint (A G : Signal) (c p : ℕ) (d : Code) (r s : ℕ) (w : Label) :
    send A G (joint c p d r s) w =
      (guardBit G c p d r s w ∧
        (A (prep c p d true) r (Meeting.left d r s w) ∨
         A (prep c p d false) s (Meeting.right d r s w))) := by
  rw [send, joint, Equiv.symm_apply_apply]

theorem steady_guard {G : Signal} (hg : RegularSignal G) (c p : ℕ) (d : Code)
    (r s : ℕ) : Steady (guardBit G c p d r s) := by
  intro u t h
  filter_upwards [hg c p (carries_original (Meeting.carries_left d r s h)),
    hg c p (carries_original (Meeting.carries_right d r s h)),
    hg c p (Meeting.carries_middle d r h)] with j h1 h2 h3
  simp only [guardBit, comp_apply] at *
  rw [h1,h2,h3]

theorem steady_send {A G : Signal} (ha : RegularSignal A) (hg : RegularSignal G)
    (z : Zone) : Steady (send A G z) := by
  rcases zone_cases z with ⟨i,p,d,b,rfl⟩|⟨i,p,d,a,b,rfl⟩
  · rw [show send A G (prep i p d b) = _ from funext (send_prep A G i p d b)]
    exact (ha i p).comp carries_original
  · rw [show send A G (joint i p d a b) = _ from funext (send_joint A G i p d a b)]
    exact (steady_guard hg i p d a b).and
      (((ha _ _).comp (Meeting.carries_left d a b)).or
        ((ha _ _).comp (Meeting.carries_right d a b)))

theorem send_source {A G : Signal} {z : Zone} {w : Label} (h : send A G z w) :
    ∃ c r x, Wire c r x z w ∧ A c r x := by
  rcases zone_cases z with ⟨i,p,d,b,rfl⟩|⟨i,p,d,a,b,rfl⟩
  · rw [send_prep] at h
    exact ⟨_,_,_,wire_prep _ _ _ _ _, h⟩
  · rw [send_joint] at h
    rcases h.2 with h|h
    · exact ⟨_,_,_,wire_left _ _ _ _ _ _,h⟩
    · exact ⟨_,_,_,wire_right _ _ _ _ _ _,h⟩

def allTrue : Signal := fun _ _ _ => True

theorem regular_true : RegularSignal allTrue := fun _ _ => steady_const _

theorem Wire.send_true {A : Signal} {c r z : ℕ} {x w : Label} (h : Wire c r x z w)
    (ha : A c r x) : send A allTrue z w := by
  rcases zone_cases z with ⟨i,p,d,b,rfl⟩|⟨i,p,d,a,b,rfl⟩
  · obtain ⟨rfl,rfl,rfl⟩ := wire_prep_iff.mp h
    rwa [send_prep]
  · rw [send_joint]
    refine ⟨agreeBit_true, ?_⟩
    rcases wire_joint_iff.mp h with ⟨hc,hr,hx⟩|⟨hc,hr,hx⟩
    · exact Or.inl (by rwa [hc,hr,hx] at ha)
    · exact Or.inr (by rwa [hc,hr,hx] at ha)

end CellBound
