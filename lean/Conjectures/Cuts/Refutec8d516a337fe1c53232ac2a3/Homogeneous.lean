import Conjectures.Cuts.Refutec8d516a337fe1c53232ac2a3.Exchange

/- SPDX-License-Identifier: Apache-2.0

Removing the countable family at the central fiber. Reserve the ith
piece only on the disk of length i+2, trading it for one new packet in
an adjacent disk of equal length. On each shell the next projection
absorbs all the remaining pieces. The central view agrees with a single
continuous map on the source of the residual homeomorphism.
-/

open Set Filter Function Ordinal Cardinal Topology
open scoped Classical Ordinal Cardinal
noncomputable section
namespace BranchSpace

namespace X

variable {t c d : C} {x y z : K} {a : X} {n m : ℕ}

def panel (t : C) (n : ℕ) := Form.turn (passAt t n)

theorem panel_look (h : Apart t a.b n) :
    (panel t n).down (coord (n+2) a) = look t a := by
  rw [look_off h,panel,Form.turn_down,coord,pi_prev]
  rfl

def reserve (t : C) (y : K) (n : ℕ) : Set X :=
  slice (off t n) (n+2) ((panel t n).region y 0)

theorem reserve_apart (h : a ∈ reserve t y n) : Apart t a.b n :=
  disc_shell (off_apart _ _) h.1

theorem reserve_look (h : a ∈ reserve t y n) : look t a = y :=
  (panel_look (reserve_apart h)).symm.trans ((panel t n).down_mem h.2)

theorem reserve_center (z : K) (y : K) (t : C) :
    X.mk t z ∈ outside (reserve t y) :=
  fun _ h => (reserve_apart h).ne rfl

theorem reserve_nonempty (t : C) (y : K) (n : ℕ) : (reserve t y n).Nonempty :=
  slice_nonempty ⟨_,(panel t n).part_mem _ _ K.base⟩ _ _

theorem reserve_islands (t : C) (y : K) : Islands (X.mk t y) (reserve t y) := by
  refine ⟨fun _ => slice_clopen (Form.clopen _ _ _) _ _,
    fun _ _ _ h g => (reserve_apart h).unique (reserve_apart g),reserve_center _ _ _,
    shrink_disk (reserve_nonempty _ _) (fun _ _ h => (reserve_apart h).1) ?_⟩
  intro U hu
  apply Eventually.of_forall
  rintro n _ ⟨a,ha,rfl⟩
  rw [reserve_look ha]
  exact mem_of_mem_nhds hu

def skipAt (t c : C) (n : ℕ) := if c ∈ disc (off t n) (n+2) then 1 else 0

theorem same_skip (t : C) (e : d ∈ disc c (n+2)) : skipAt t d n = skipAt t c n := by
  have h : d ∈ disc (off t n) (n+2) ↔ c ∈ disc (off t n) (n+2) :=
    ⟨fun g => disc_trans g (disc_symm e),fun g => disc_trans g e⟩
  simp only [skipAt,h]

theorem reserve_away (y : K) (h : Apart t a.b n) :
    a ∈ outside (reserve t y) ↔
      coord (n+2) a ∈ leftAfter ((panel t n).region y) (skipAt t a.b n) := by
  rw [skipAt]
  split
  · rename_i g
    rw [left_one]
    refine ⟨fun e v => e n ⟨g,v⟩,fun e j hj => ?_⟩
    obtain rfl := h.unique (reserve_apart hj)
    exact e hj.2
  · rename_i g
    rw [left_zero]
    refine iff_of_true (fun j hj => ?_) (mem_univ _)
    obtain rfl := h.unique (reserve_apart hj)
    exact g hj.1

theorem reserve_disk (y : K) (h : Apart t c n) :
    disk c (n+2) ∩ outside (reserve t y) =
      slice c (n+2) (leftAfter ((panel t n).region y) (skipAt t c n)) := by
  ext a
  rw [slice,mem_inter_iff,mem_inter_iff]
  refine and_congr_right fun ha => ?_
  rw [reserve_away (a := a) y (disc_shell h ha), same_skip (d := a.b) _ ha]
  rfl

end X

open X

namespace K.Removal

variable {x y z : K} (r : Removal x y) {t c d : C} {a : X} {i n m : ℕ}

def central (t : C) (i : ℕ) := disk t (i+2) ∩ (look t ⁻¹' r.part i)

theorem central_center (z : K) (t : C) :
    X.mk t z ∈ outside (r.central t) ↔ z ∈ outside r.part := by
  refine ⟨fun h i g => h i ⟨disc_self _ _,?_⟩,fun h i g => h i ?_⟩
  · rwa [mem_preimage,look_center]
  have e := g.2
  rwa [mem_preimage,look_center] at e

theorem central_nonempty (t : C) (i : ℕ) : (r.central t i).Nonempty :=
  ⟨⟨t,r.chart i base⟩,disc_self _ _, by rw [mem_preimage,look_center]; exact (r.chart i).mem _⟩

theorem central_islands (t : C) : Islands (X.mk t x) (r.central t) := by
  refine ⟨fun i => (disk_clopen _ _).inter ((r.small.clopen i).preimage (look_cont _)),
    fun _ _ _ h g => r.small.sep h.2 g.2,(r.central_center x t).mpr r.small.out,
    shrink_disk (r.central_nonempty _) ?_ ?_⟩
  · intro i a h
    exact disc_mono _ (Nat.le_add_right i 2) h.1
  intro U hu
  refine (r.small.lim U hu).mono ?_
  rintro i hi _ ⟨z,hz,rfl⟩
  exact hi hz.2

theorem central_away (h : Apart t a.b n) :
    a ∈ outside (r.central t) ↔ look t a ∈ leftAfter r.part (n-1) := by
  constructor
  · intro g i hi hg
    exact g i ⟨(h.disc_iff _).mpr (by omega),hg⟩
  intro g i hi
  have e := h.bound hi.1
  exact g i (by omega) hi.2

theorem central_disk (h : Apart t c n) :
    disk c (n+2) ∩ outside (r.central t) =
      slice c (n+2) ((panel t n).down ⁻¹' leftAfter r.part (n-1)) := by
  ext a
  rw [slice,mem_inter_iff,mem_inter_iff]
  refine and_congr_right fun ha => ?_
  have g : Apart t a.b n := disc_shell h ha
  rw [r.central_away g,mem_preimage,mem_preimage,panel_look g]

theorem central_reserve (t : C) (i : ℕ) :
    Nonempty (IsoOn (r.central t i) (reserve t y i)) :=
  change_disk _ _ _ (r.chart i) ((panel t i).chart _ _)

def exchangeAt (t : C) (n k : ℕ) :=
  (r.exchange (panel t n) (n-1) k).choose

def relabelAt (t : C) (n : ℕ) (c : C) : K → K :=
  (r.exchangeAt t n (skipAt t c n)).val

def move (t : C) : X → X := along t r.iso (r.relabelAt t) (fun n => n+2)

theorem move_b (t : C) (a : X) : (r.move t a).b = a.b := along_b _ _ _ _ _
theorem move_center (t : C) (v : K) : r.move t ⟨t,v⟩ = ⟨t,r.iso v⟩ := along_t _ _ _ _ _

theorem move_away (h : Apart t a.b n) :
    r.move t a = liftFn (n+2) (r.relabelAt t n a.b) a :=
  along_off _ _ _ h

theorem move_local (t : C) :
    Local t (outside (r.central t)) (outside (reserve t y)) (r.move t) := by
  intro c hc
  obtain ⟨n,hn⟩ := apart_of_ne hc
  refine ⟨n+2,Local.of_disk (r.exchangeAt t n (skipAt t c n)) c (n+2)
    (r.central_disk hn) (reserve_disk y hn) ?_⟩
  intro a ha
  have e : Apart t a.b n := disc_shell hn ha.1
  rw [r.move_away e,relabelAt,same_skip (d := a.b) (c := c) _ ha.1]


theorem move_look (h : a ∈ outside (r.central t)) :
    look t (r.move t a) = r.squeeze (look t a) := by
  by_cases e : a.b = t
  · have he : (⟨t,a.z⟩ : X) = a := X.ext e.symm rfl
    have g := (r.central_center a.z t).mp (he.symm ▸ h : X.mk t a.z ∈ outside (r.central t))
    rw [← he,r.move_center,look_center,look_center,r.squeeze_out g]
  obtain ⟨n,hn⟩ := apart_of_ne e
  have he : Apart t (r.move t a).b n := by rw [r.move_b];exact hn
  have m : coord (n+2) a ∈ (panel t n).down ⁻¹' leftAfter r.part (n-1) := by
    rw [mem_preimage,panel_look hn]
    exact (r.central_away hn).mp h
  rw [← panel_look he,r.move_away hn,lift_coord,← panel_look hn]
  exact (r.exchange (panel t n) (n-1) (skipAt t a.b n)).choose_spec _ m

theorem move_cont (t : C) :
    ContinuousOn (look t ∘ r.move t) (outside (r.central t)) :=
  (r.squeeze_cont.comp (look_cont t)).continuousOn.congr fun _ h => r.move_look h

theorem move_central (t : C) :
    BijOn (r.move t) (fiber t ∩ outside (r.central t)) (fiber t ∩ outside (reserve t y)) :=
  bij_fiber r.iso.bij (fun v => r.central_center v t)
    (fun v => iff_of_true (reserve_center v y t) (mem_univ _)) (r.move_center t)

def moveIso (t : C) : IsoOn (outside (r.central t)) (outside (reserve t y)) :=
  (r.move_local t).iso (r.move_b t) (r.move_central t) (r.move_cont t)

theorem send_center (t : C) : r.moveIso t ⟨t,x⟩ = ⟨t,y⟩ :=
  (r.move_center t x).trans (congrArg (X.mk t) r.send)

include r in
theorem completes (t : C) : ∃ F : X ≃ₜ X, F ⟨t,x⟩ = ⟨t,y⟩ := by
  let a := r.central_islands t
  let b := reserve_islands t y
  let f := (r.moveIso t).change (univ_inter _).symm (univ_inter _).symm
  obtain ⟨e,he,_⟩ := a.glue b (mem_univ _) (fun _ => subset_univ _) (fun _ => subset_univ _)
    f (r.send_center t) (fun i => (r.central_reserve t i).some)
  exact ⟨e.toHomeo,(he ⟨mem_univ _,a.out⟩).trans (r.send_center t)⟩

end K.Removal

namespace X

theorem one_fiber (t : C) (x y : K) : ∃ F : X ≃ₜ X, F ⟨t,x⟩ = ⟨t,y⟩ := by
  rcases K.comparison x y with ⟨g,hg⟩|r|r
  · exact ⟨centerHomeo t g,(centerHomeo_t t g x).trans (congrArg (X.mk t) hg)⟩
  · exact r.some.completes t
  obtain ⟨g,hg⟩ := r.some.completes t
  exact ⟨g.symm,g.symm_apply_eq.mpr hg.symm⟩

theorem homogeneous (x y : X) : ∃ F : X ≃ₜ X, F x = y := by
  let d := y.b - x.b
  have e : (translation d x).b = y.b := by
    change x.b + (y.b - x.b) = y.b
    abel
  obtain ⟨g,hg⟩ := one_fiber y.b (translation d x).z y.z
  have h : translation d x = X.mk y.b (translation d x).z := ext e rfl
  exact ⟨(translation d).trans g,(congrArg g h).trans hg⟩

end X
end BranchSpace

