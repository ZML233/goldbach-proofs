import Conjectures.Bsd.LfunctionRational.Part100
import Conjectures.Bsd.LfunctionRational.Part101
import Conjectures.Bsd.LfunctionRational.Part15
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part62
import Conjectures.Bsd.LfunctionRational.Part89
import Conjectures.Bsd.LfunctionRational.Part92
import Conjectures.Bsd.LfunctionRational.Part93
import Conjectures.Bsd.LfunctionRational.Part94
import Conjectures.Bsd.LfunctionRational.Part95
import Conjectures.Bsd.LfunctionRational.Part96
import Conjectures.Bsd.LfunctionRational.Part97
import Conjectures.Bsd.LfunctionRational.Part98
import Conjectures.Bsd.LfunctionRational.Part99
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Engine -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

namespace Side
variable (P : Side m K)

def D (A : Parcel K) : Parcel K := A * P.Q * bell P.C

def M (A : Parcel K) : Parcel K := A * P.R

structure Engine (A : Parcel K) (r : ℂ) : Prop where
  gate : P.Gate A r
  loud : r ≠ 0
  ready : Kernel.DeckReady P.s (P.D A)

namespace Gate
variable {P} {A : Parcel K} {r : ℂ} (a : P.Gate A r)
include a

lemma M_local : (P.M A).Local P.e.away :=
  a.away.mul P.R_local

lemma factor : P.D A = P.e.v.eI * P.M A * bell P.C := by
  rw [D,Q, ← mul_assoc A, (a.comm (Quiet.iw _)).eq, mul_assoc _ A, M]

lemma D_self : star (P.D A) = P.D A :=
  self_mul (self_mul a.self P.Q_self (a.comm P.Q_quiet)) P.cap.self_bell
    (bell_commute ..).symm

lemma D_level : Ade.leftLevel K (P.D A) := by
  rw [D,(a.comm P.Q_quiet).eq]
  exact (P.Q_level.mul_right _).mul_right _

lemma hold {X} (h : X * P.Q = P.Q) : X * P.D A = P.D A := by
  rw [D,(a.comm P.Q_quiet).eq]
  exact absorb_mul (absorb_mul h _) _

lemma panel : Kernel.PanelReady (P.D A) (panel K S) where
  compatible _ h :=
    (((a.quiet.mul P.Q_quiet).mul (Quiet.bell _)) h).symm
  commute _ h _ k := Gen.quiet h k
  stable _ h := Gen.star h

lemma turn {X : Parcel K} (h : X.Local {P.e.loc})
    (c : Commute X P.e.v.eI) : Commute X (P.D A) := by
  rw [a.factor]
  exact (c.mul_right (h.commute a.M_local P.e.disjoint_away)).mul_right
    (bell_commute ..).symm

lemma skip (n N : ℕ) :
    P.spike n * P.D A ^ N = P.spike n * P.M A ^ N * bell (P.C ^ N) := by
  have c := P.e.v.eI_local.commute a.M_local P.e.disjoint_away
  have ec : P.spike n * P.e.v.eI ^ N = P.spike n := by
    induction N with
    | zero => rw [pow_zero,mul_one]
    | succ _ ih => rw [pow_succ, ← mul_assoc, ih]; exact P.e.v.CI_mul_eI ..
  rw [a.factor, (bell_commute ..).symm.mul_pow, c.mul_pow,
      ← mul_assoc, ← mul_assoc, ec, map_pow]

lemma D_note {f l} (p : Plays f l) (m : P.Mark l) (w : P.W.act f = f) :
    Note f (P.D A) r := by
  have c := Note.played p.cont (P.cap.preserve p.cont (P.core p m.root))
  simpa only [D,mul_one] using ((a.note p m).mul (P.Q_note p w)).mul c

end Gate

lemma D_core {A f z} (hp : Kernel.Periodic P.s f)
    (a : Note f (P.D A) z) (hz : z ≠ 0) : Core P.H f := by
  have h := P.cap.enforce a.cont (fun x g => by
    rw [show GL2.scalar (Ade.diagU x) = Ade.diagG (GL2.scalar x) from
      (GL2.map_scalar Ade.diag x).symm]
    exact hp.main ..) hp.center
  replace h := h.after (A * P.Q)
  rw [← mul_act _ _ a.cont, ← D, a.eqn] at h
  exact fun _ hc _ => mul_left_cancel₀ hz (h _ hc _)


def windows : Arch.Windows K where
  atPlace _ v := {x | point (v.place.postG x) * P.Q = P.Q}
  nhds := by
    intro p v
    have t := v.place.continuous_postG.tendsto 1
    rw [map_one] at t
    refine (t.eventually (Ade.level_iff.mp P.Q_level)).mono fun x h => h ?_
    rw [Place.postG_def]
    exact Ade.getG_postG_of_ne (show none ≠ some p by simp) _

def HushChime (b : Arch.Chimes (Spot E none)) (j : Key E S) :=
  b.Mutes S P.windows P.H P.arch (P.dest j).v

lemma kills_chime {j} (hs : m.plain j) {b} (mute : P.HushChime b j) (A) :
    Kernel.Kills P.s (P.D (A * P.chime b j)) := by
  intro f hf up dg rat dial
  let g := (P.Q * bell P.C).act f
  have cg : Continuous g := continuous_act _ hf
  have core : Core P.H g := by
    unfold g
    rw [mul_act _ _ hf]
    exact (P.cap.enforce hf rat dial).after _
  have inherit' {x} (h : ∀ y, f (x*y) = f y) (y) : g (x*y) = g y := by
    simp only [g,act_eq,mul_assoc,h]
  have right {x} (h : point x * P.Q = P.Q) (y) : g (y*x) = g y := by
    rw [← point_act _ cg]
    unfold g
    rw [← mul_act _ _ hf, ← mul_assoc, h]
  have kill : (P.chime b j).act g = 0 := by
    refine mute g cg (fun x => inherit' (up x)) (fun x => inherit' (dg x)) core ?_ ?_ ?_
    · intro k hk
      exact right (absorb ((P.dest j).v.point_mul_eK hk) (P.Q_ball (P.plain_away hs)))
    · intro q hq v k hk
      exact right (absorb (v.point_mul_eI hk) (P.Q_iw ⟨q,hq,v⟩))
    · exact fun _ _ _ _ hk => right hk
  rw [D, mul_assoc, mul_act _ _ hf]
  change (A * P.chime b j).act g = _
  rw [mul_act _ _ cg, kill, act_zero]

end Side

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Echo -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open Filter Topology

variable {E : Type} [Field E] [NumberField E]


def EchoFloor (E : Type) [Field E] [NumberField E] : Prop :=
  ∀ C : Set (Ade E), IsCompact C → (Ade.diag ⁻¹' C).Finite

private lemma small_int (v : Place E) {x : v.F} (h : ‖x‖ ≤ 1) : x ∈ v.int := by
  rcases v with ⟨_|r,v⟩
  · change x ∈ v.int
    rw [Spot.int_none]
    trivial
  · exact Spot.mem_int.mpr h

private lemma patch (v : Place E) {x : E} {y : Ade E}
    (hx : 1 < ‖v.read (Ade.diag x)‖)
    (e : v.read (Ade.diag (x+x⁻¹)) = v.read y) :
    ∃ z : v.F, ‖z‖ ≤ 1 ∧ v.read (Ade.diag x) = v.read y - z := by
  simp only [Place.read_diag] at hx e ⊢
  rw [map_add, map_inv₀] at e
  refine ⟨_ , ?_, eq_sub_of_add_eq e⟩
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hx.le

private def small (w : Place E) (C : Set (Ade E)) : Set E :=
  {x | ‖w.read (Ade.diag x)‖ ≤ 1 ∧
    ∃ y ∈ C, ∀ v : Place E, v ≠ w → v.read (Ade.diag (x+x⁻¹)) = v.read y}

private lemma tiny (w : Place E) {C : Set (Ade E)} (hc : IsCompact C)
    (h : EchoFloor E) : (small w C).Finite := by
  have hs (x : E) (hx : x ∈ small w C) (v : Place E)
      (hv : 1 < ‖v.read (Ade.diag x)‖) :
      ∃ y ∈ C, ∃ z : v.F, ‖z‖ ≤ 1 ∧ v.read (Ade.diag x) = v.read y - z := by
    obtain ⟨hw,y,hy,e⟩ := hx
    exact ⟨y,hy,patch v hv (e v (by rintro rfl; exact hv.not_ge hw))⟩
  suffices hp : IsCompact (closure (Ade.diag '' small w C)) from
    (h _ hp).subset fun x hx => subset_closure (Set.mem_image_of_mem _ hx)
  refine Ade.precompact_place ?_ ?_
  · intro v
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn v.continuous_read.continuousOn
    apply (isCompact_closedBall 0 (max 1 (B+1))).closure_of_subset
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases le_or_gt ‖v.read (Ade.diag x)‖ 1 with hl|hl
    · exact le_max_of_le_left hl
    obtain ⟨y,hy,z,hz,e⟩ := hs x hx v hl
    rw [e]
    exact le_max_of_le_right ((norm_sub_le _ _).trans (add_le_add (hB _ hy) hz))
  · filter_upwards [Ade.compact_late_place hc] with v hv
    rintro _ ⟨x,hx,rfl⟩
    rcases le_or_gt ‖v.read (Ade.diag x)‖ 1 with hl|hl
    · exact small_int v hl
    obtain ⟨y,hy,z,hz,e⟩ := hs x hx v hl
    rw [e]
    exact sub_mem (hv _ hy) (small_int v hz)

lemma echo (h : EchoFloor E) (w : Place E) {C : Set (Ade E)} (hc : IsCompact C) :
    ∃ B, ∀ r y : Ade E, y ∈ C → (∀ v : Place E, v ≠ w → v.read r = v.read y) →
      B < ‖w.read r‖ → ∀ x : E, r ≠ Ade.diag (x+x⁻¹+2) := by
  obtain ⟨B,hB⟩ := ((tiny w (hc.image (show Continuous (fun x : Ade E => x - 2) by fun_prop)) h).image
    (fun x => ‖w.read (Ade.diag (x+x⁻¹+2))‖)).bddAbove
  refine ⟨B, ?_⟩
  intro r y hy e hlt
  have key (x : E) (hx : ‖w.read (Ade.diag x)‖ ≤ 1) :
      r ≠ Ade.diag (x+x⁻¹+2) := by
    rintro rfl
    refine hlt.not_ge (hB ⟨x,⟨hx,y-2,⟨y,hy,rfl⟩,fun v hv => ?_⟩,rfl⟩)
    rw [map_sub, ← e v hv, map_add Ade.diag _ 2, map_ofNat Ade.diag,
        map_add v.read _ 2, add_sub_cancel_right]
  intro x
  rcases le_or_gt ‖w.read (Ade.diag x)‖ 1 with hx|hx
  · exact key x hx
  rw [show x+x⁻¹=x⁻¹+x⁻¹⁻¹ by rw [inv_inv, add_comm]]
  apply key
  rw [w.read_diag] at hx ⊢
  rw [map_inv₀, norm_inv]
  exact inv_le_one_of_one_le₀ hx.le

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Prism -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Pointwise

section Ratio
variable {R S : Type} [CommRing R] [CommRing S]

private def ratio (g : GL2 R) : R := (traceDet g).1 ^ 2 * ↑(g.det⁻¹)

private lemma ratio_eq (g : GL2 R) {x : R} :
    ratio g = x ↔ (traceDet g).1 ^ 2 = x * (traceDet g).2 := by
  rw [ratio]
  change _ ↔ _ = x * ↑g.det
  rw [Units.mul_inv_eq_iff_eq_mul]

private lemma continuous_ratio [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (ratio (R := R)) := by
  unfold ratio
  refine Continuous.mul ((continuous_fst.comp continuous_traceDet).pow 2) ?_
  exact Units.continuous_val.comp GL2.continuous_det.inv

private lemma ratio_map (f : R →+* S) (g : GL2 R) :
    f (ratio g) = ratio (GL2.map f g) := by
  symm
  rw [ratio_eq, traceDet_map]
  simpa only [Prod.map_fst, Prod.map_snd, map_pow, map_mul] using congrArg f ((ratio_eq g).mp rfl)

private lemma ratio_scalar (z : Rˣ) (g : GL2 R) :
    ratio (GL2.scalar z * g) = ratio g := by
  rw [ratio_eq, traceDet_scalar]
  simp only [mul_pow]
  rw [(ratio_eq g).mp rfl, mul_left_comm]

end Ratio

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

structure Prism (v : Place K) (w : Place E) (p : GL2 (Ade K) → GL2 (Ade E)) : Prop where
  continuous : Continuous p
  scalar (z : (Ade K)ˣ) (g) : ∃ y, p (GL2.scalar z * g) = GL2.scalar y * p g
  here {x} : Rooted {v} x → Rooted {w} (p x)
  away {y} : Rooted ({v}ᶜ) y → Rooted ({w}ᶜ) (p y)
  join {x y} : Rooted {v} x → Rooted ({v}ᶜ) y → p (x*y) = p x * p y


def Held {G : Type*} [TopologicalSpace G] (A : Amp G) (P : G → Prop) : Prop :=
  ∃ s, IsCompact s ∧ A.Within s ∧ ∀ g ∈ s, P g

variable (v : Place K) (w : Place E)
  (cast : GL2 (Ade K) → Ade E × Ade E)


def Dark (g : GL2 (Ade K)) : Prop :=
  ∀ x : E, (cast g).1 ^ 2 ≠ Ade.diag (x+x⁻¹+2) * (cast g).2

def Spiky (R : ℝ) (g : GL2 (Ade K)) : Prop :=
  Rooted {v} g ∧ R * ‖w.read (cast g).2‖ ≤ ‖w.read (cast g).1‖ ^ 2

lemma spiky_closed (hc : Continuous cast) (R : ℝ) :
    IsClosed {g | Spiky v w cast R g} := by
  simp only [Spiky, Set.ofPred_and]
  exact (Rooted.closed _).inter (isClosed_le (continuous_const.mul (w.continuous_read.comp (continuous_snd.comp hc)).norm) ((w.continuous_read.comp (continuous_fst.comp hc)).norm.pow 2))

variable {v w}

private lemma spike (w : Place E) (g : GL2 (Ade E)) {R : ℝ}
    (h : R * ‖w.read (traceDet g).2‖ ≤ ‖w.read (traceDet g).1‖ ^ 2) :
    R ≤ ‖w.read (ratio g)‖ := by
  have pos : 0 < ‖w.read (traceDet g).2‖ := by
    apply norm_pos_iff.mpr
    exact (g.det.isUnit.map w.read).ne_zero
  apply le_of_mul_le_mul_right _ pos
  rwa [← norm_mul, ← map_mul, ← (ratio_eq g).mp rfl, map_pow, norm_pow]



theorem Prism.escape (h : EchoFloor E)
    {p : GL2 (Ade K) → GL2 (Ade E)} (hp : Prism v w p)
    {M : Amp (GL2 (Ade K))} (hm : Held M (Rooted {v}ᶜ)) :
    ∃ B, ∀ R, B < R → ∀ I : Amp (GL2 (Ade K)),
      Held I (Spiky v w (traceDet ∘ p) R) → ∀ Z : Amp ((Ade K)ˣ),
        Held (I*M*Z.push GL2.scalar) (Dark (traceDet ∘ p)) := by
  obtain ⟨s,hs,ms,gms⟩ := hm
  obtain ⟨B,hB⟩ := echo h w (hs.image (continuous_ratio.comp hp.continuous))
  refine ⟨B, ?_⟩
  rintro R hR I ⟨t,ht,it,git⟩ Z
  obtain ⟨u,hu,zu⟩ := Z.exists_within
  refine ⟨_, (ht.mul hs).mul (hu.image GL2.continuous_scalar),
    (it.mul ms).mul (zu.push _), ?_⟩
  rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,_,⟨z,_,rfl⟩,rfl⟩ a hsplit
  obtain ⟨hx,large⟩ := git x hx
  simp only [Function.comp_apply] at hsplit
  rw [← (GL2.scalar_commute _ _).eq] at hsplit
  obtain ⟨z',e⟩ := hp.scalar z (x*y)
  have split := (ratio_eq _).mpr hsplit
  rw [e, ratio_scalar, hp.join hx (gms y hy)] at split
  refine hB _ (ratio (p y)) ⟨y,hy,rfl⟩ ?_ ?_ a split
  · intro i hi
    rw [ratio_map, ratio_map, map_mul, hp.here hx i hi, one_mul]
  · rw [ratio_map, map_mul, hp.away (gms y hy) w (by simp), mul_one, ← ratio_map]
    exact hR.trans_le (spike w (p x) large)

variable (t : Flight K E) {r : Row} {v : Spot K r} {w : Spot E r}
  (e : w.under t.i = v) (hs : ¬ t.Split v)
include e hs

lemma one_above :
    Place.under t.i ⁻¹' {v.place} = {w.place} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ?_)
  · rintro ⟨s,u⟩ h
    change (u.under t.i).place = v.place at h
    have : s = r := congrArg Place.row h
    subst s
    have : u.under t.i = v := by cases h; rfl
    rw [t.nonsplit_unique e hs this]
    rfl
  · change (w.under t.i).place = v.place
    rw [e]

lemma prism_down :
    Prism v.place w.place (GL2.map (Ade.map t.i)) where
  continuous := GL2.continuous_map (Ade.continuous_map t.i)
  scalar z g := by rw [map_mul, GL2.map_scalar]; exact ⟨_,rfl⟩
  here hx := (hx.map _).mono (one_above t e hs).le
  away hy := (hy.map _).mono (Set.compl_subset_compl.mpr (one_above t e hs).ge)
  join _ _ := map_mul _ _ _

lemma prism_up :
    Prism w.place w.place (bfold (GL2.map (Ade.map t.job)) t.d) where
  continuous := continuous_bfold (GL2.continuous_map (Ade.continuous_map t.job)) t.d
  scalar z g := ⟨_,bfold_scalar_mul _ _ z g⟩
  here hx := by rw [← one_above t e hs] at *; exact hx.flight_fold _
  away hy := by
    rw [← one_above t e hs, ← Set.preimage_compl] at *
    exact hy.flight_fold _
  join hx hy := by
    rw [← one_above t e hs] at hx hy
    rw [← Set.preimage_compl] at hy
    exact hx.flight_fold_mul hy disjoint_compl_right _

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Setup -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {S : Set Nat.Primes} {t : Flight F E}

namespace Key

lemma under_fiber {j k : Key E S} (ns : ¬ t.Split (j.under t.i).v)
    (h : k.under t.i = j.under t.i) : k = j := by
  have eq := one_above t (w:=j.v) rfl ns
  apply loc_inj
  exact eq.subset (congrArg loc h)

lemma above (j : Key E S) :
    j.loc ∈ Place.under t.i ⁻¹' {(j.under t.i).loc} := rfl

end Key

structure Setup (t : Flight F E) (S : Set Nat.Primes) where
  freq : Key E S → ℂ
  esc : Key E S
  dark : ¬ t.Split (esc.under t.i).v
  good {p} : p ∈ S → Good E p
  cofin : S ∈ cofinite
  C : Amp (Ade E)ˣ
  cap : Cap 1 Set.univ C
  carried : Cap (t.d * 1) (Set.range t.NAU) (carry t C)
  W : Parcel E
  V : Parcel F
  padUp : Pad S W
  padDown : Pad S V
  padMatch : t.Matches W V

namespace Setup
variable (p : Setup t S)

def score : Score E S where
  freq := p.freq
  plain j := t.Split (j.under t.i).v
  esc := p.esc
  dark := p.dark

def up : Side p.score E where
  dest := id
  arch := id
  arch_onto := Function.surjective_id
  only := id
  k _ := 1
  kpos _ := Nat.one_pos
  short _ := rfl
  size _ := (pow_one _).symm
  σ := t.job
  stable := t.nonsplit_job rfl p.dark
  s := 1
  pos := one_pos
  H := Set.univ
  C := p.C
  cap := p.cap
  reach _ := trivial
  W := p.W
  pad := p.padUp
  good j := p.good j.mem

def down : Side p.score F where
  dest := Key.under t.i
  arch := Spot.under t.i
  arch_onto := Spot.under_surjective _
  only := Key.under_fiber p.dark
  k j := t.stretch (j.under t.i).v
  kpos _ := by rw [Flight.stretch]; split; exact Nat.one_pos; exact t.prime.pos
  short h := ite_eq_left h
  size j := by
    unfold Spot.size
    rw [t.deg (w:=j.v) rfl, pow_mul]
    rfl
  σ := RingHom.id F
  stable := by simp
  s := t.d * 1
  pos := mul_pos (by exact_mod_cast t.prime.pos) one_pos
  H := Set.range t.NAU
  C := carry t p.C
  cap := p.carried
  reach j := ⟨_, t.NAU_P (w:=j.v) rfl⟩
  W := p.V
  pad := p.padDown
  good j := (p.good j.mem).under t.i

lemma down_spin : ⇑p.down.spin = id := by
  funext g
  change Ade.mapG (RingHom.id F) g = g
  have h (a : XL.Seed.Emb F) : a.comp (RingHom.id F) = a := by apply XL.Seed.Emb.ext; intro y; simp
  apply GL2.ext <;> (apply Ade.ext; intro r; apply B.ext; intro a; simp [Ade.mapG, h])

lemma inert_k {j} (hj : ¬ p.score.plain j) : p.down.k j = t.d := ite_eq_right hj

lemma above_esc :
    Place.under t.i ⁻¹' {p.down.e.loc} = {p.up.e.loc} :=
  one_above t (w:=p.esc.v) rfl p.dark

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Beam -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {r : Row}

structure Beam (w : Spot E r) (g x : GL2 (Ade E)) : Prop where
  root : Rooted {w.place} x
  here : GL2.map w.place.read x = GL2.map w.place.read g

variable {w : Spot E r}

lemma Beam.unique {g x y} (hx : Beam w g x) (hy : Beam w g y) : x = y := by
  apply Rooted.ext
  intro u
  by_cases e : u = w.place
  · subst u; exact hx.here.trans hy.here.symm
  · rw [hx.root u e, hy.root u e]

variable {t : Flight F E}

lemma spin_raise (g) : (GL2.map (Ade.map t.job)) ((GL2.map (Ade.map t.i)) g) = (GL2.map (Ade.map t.i)) g := by
  apply GL2.ext <;> exact t.jobA_i _

lemma from_place {w u : Spot E r} (e : w.place = u.place) : w = u := by cases e; rfl

lemma shift_inj : Function.Injective (Spot.under t.job (r:=r)) := by
  apply Function.LeftInverse.injective (g:=(Spot.under t.job (r:=r))^[t.d.pred])
  intro u
  rw [← Function.iterate_succ_apply, Nat.succ_pred_eq_of_pos t.prime.pos, t.under_job_d]

variable {g : GL2 (Ade F)} {x}

lemma Beam.turn (hx : Beam ((Spot.under t.job (r:=r)) w) ((GL2.map (Ade.map t.i)) g) x) : Beam w ((GL2.map (Ade.map t.i)) g) ((GL2.map (Ade.map t.job)) x) where
  root := by
    refine (hx.root.map _).mono ?_
    rintro ⟨s,u⟩ e
    change (u.under t.job).place = ((Spot.under t.job (r:=r)) w).place at e
    have : s = r := congrArg Place.row e
    subst s
    have : (Spot.under t.job (r:=r)) u = (Spot.under t.job (r:=r)) w := from_place e
    rw [shift_inj this]; exact rfl
  here := by
    rw [view_map (w:=w) t.job rfl, hx.here, ← view_map, spin_raise]

lemma Beam.iter (hx : Beam w ((GL2.map (Ade.map t.i)) g) x) (u : Spot E r) (j : ℕ) :
    GL2.map u.place.read ((GL2.map (Ade.map t.job))^[j] x) =
      if (Spot.under t.job (r:=r))^[j] u = w then GL2.map u.place.read ((GL2.map (Ade.map t.i)) g) else 1 := by
  induction j generalizing u with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
    split
    · subst u; exact hx.here
    · exact hx.root _ (fun e => by cases e; contradiction)
  | succ j ih =>
    rw [Function.iterate_succ_apply', view_map (w:=u) t.job rfl, ih,
        Function.iterate_succ_apply]
    split
    · rw [← view_map, spin_raise]
    · rw [map_one]

private lemma only {G H : Type*} [Group G] [Group H] (p : G →* H) (σ : G → G)
    {i n : ℕ} (hi : i < n) {x : G} (h : ∀ j < n, j ≠ i → p (σ^[j] x) = 1) :
    p (bfold σ n x) = p (σ^[i] x) := by
  have k (m : ℕ) (hm : m ≤ n) :
      p (bfold σ m x) = if i < m then p (σ^[i] x) else 1 := by
    induction m with
    | zero => simp [bfold_zero]
    | succ m ih =>
      rw [bfold_succ, map_mul, ih (by omega)]
      by_cases e : m = i
      · subst m; simp
      · rw [h m hm e, mul_one]
        split_ifs <;> first | rfl | omega
  rw [k n le_rfl, ite_eq_left hi]

lemma Beam.fold {v : Spot F r} (hx : Beam w ((GL2.map (Ade.map t.i)) g) x) (hw : w.under t.i = v)
    (hg : Rooted {v.place} g) (hs : t.Split v) :
    bfold (GL2.map (Ade.map t.job)) t.d x = (GL2.map (Ade.map t.i)) g := by
  have local_x : Rooted (Place.under t.i ⁻¹' {v.place}) x :=
    hx.root.mono (Set.singleton_subset_iff.mpr (congrArg Spot.place hw))
  apply Rooted.ext
  rintro ⟨s,u⟩
  by_cases hu : (u.under t.i).place = v.place
  · have : s = r := congrArg Place.row hu
    subst s
    change GL2.map u.place.read _ = _
    obtain ⟨i,hi,e⟩ := t.under_trans ((from_place hu).trans hw.symm)
    rw [only _ _ hi, hx.iter, ← t.under_deck, ite_eq_left e]
    intro j hj hj'
    rw [hx.iter, ← t.under_deck, ite_eq_right]
    exact fun h => hj' (t.split_inj (from_place hu) hs
      (Finset.mem_range.mpr hj) (Finset.mem_range.mpr hi) (h.trans e.symm))
  · rw [local_x.flight_fold _ _ hu, hg.map _ _ hu]

lemma rotate (t : Flight F E) (A B : Amp (GL2 (Ade E))) :
    (A*B).push t.castUp =
      (B * A.push (GL2.map (Ade.map t.job))).push t.castUp := by
  apply Amp.ext
  intro f hf
  have hfup : Continuous (fun x => f (t.castUp x)) := hf.comp t.continuous_castUp
  rw [push_apply _ t.continuous_castUp hf, push_apply _ t.continuous_castUp hf,
      Amp.mul_apply _ _ hfup, Amp.mul_apply _ _ hfup,
      swap A B (hfup.comp continuous_mul)]
  refine congrArg _ (funext fun y => ?_)
  rw [push_apply _ (GL2.continuous_map (Ade.continuous_map t.job)) (show Continuous (fun x => f (t.castUp (y * x))) from hfup.comp (continuous_const.mul continuous_id))]
  exact congrArg _ (funext fun x => congrArg f (t.castUp_mul x y))

lemma slide (X : Spot E r → Amp (GL2 (Ade E))) (H)
    (h : ∀ u, (X ((Spot.under t.job (r:=r)) u)).push (GL2.map (Ade.map t.job)) = X u)
    (hc : ∀ u, Commute (X u) H)
    (w w' : Spot E r) (e : w.under t.i = w'.under t.i) :
    (X w * H).push t.castUp = (X w' * H).push t.castUp := by
  obtain ⟨j,-,k⟩ := t.under_trans e
  rw [← k, t.under_deck]
  clear k
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ih, Function.iterate_succ_apply']
    symm
    rw [rotate, h, ← (hc _).eq]

lemma align {τ : Type*} (X : τ → Spot E r → Amp (GL2 (Ade E)))
    (h : ∀ i u, (X i ((Spot.under t.job (r:=r)) u)).push (GL2.map (Ade.map t.job)) = X i u)
    (hc : ∀ i u j v, Commute (X i u) (X j v))
    (s z : τ → Spot E r) (e : ∀ i, (s i).under t.i = (z i).under t.i)
    (l : List τ) :
    (l.map (fun i => X i (s i))).prod.push t.castUp =
      (l.map (fun i => X i (z i))).prod.push t.castUp := by
  suffices aux : ∀ H, (∀ i u, Commute (X i u) H) →
      ((l.map (fun i => X i (s i))).prod * H).push t.castUp =
      ((l.map (fun i => X i (z i))).prod * H).push t.castUp by
    simpa only [mul_one] using aux 1 fun _ _ => .one_right _
  induction l with
  | nil => simp
  | cons i l ih =>
    have c (a : τ → Spot E r) (u) :
        Commute (X i u) (l.map (fun j => X j (a j))).prod :=
      .list_prod_right _ _ (by simpa using fun _ _ => hc _ _ _ _)
    intro H hH
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc,
        slide _ _ (h i) (fun u => (c s u).mul_right (hH i u)) _ _ (e i),
        ← mul_assoc, (c s _).eq, (c z _).eq, mul_assoc, mul_assoc]
    exact ih _ fun _ _ => (hc _ _ _ _).mul_right (hH _ _)

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Ray -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  (t : Flight F E) {r : Row} (w : Spot E r)

def ray : GL2 (Ade F) →* GL2 (Ade E) :=
  w.place.postG.comp (w.place.readG.comp (Ade.mapG t.i))

lemma continuous_ray : Continuous (ray t w) :=
  w.place.continuous_postG.comp (w.place.continuous_readG.comp (GL2.continuous_map (Ade.continuous_map t.i)))

lemma beam_ray (g) : Beam w (Ade.mapG t.i g) (ray t w g) :=
  ⟨Rooted.postG w.place _, w.place.readG_postG _⟩

lemma ray_post {v} (e : w.under t.i = v) (g) :
    ray t w (v.place.postG g) = w.place.postG (Spot.mapG t.i e g) := by
  simp only [ray, MonoidHom.coe_comp, Function.comp_apply]
  rw [← Spot.mapG_place_readG t.i e, Place.readG_postG]

def shine : Parcel F →⋆ₐ[ℂ] Parcel E :=
  pushHom (ray t w) (continuous_ray t w)

lemma shine_post {v} (e : w.under t.i = v) (A : Amp (GL2 v.F)) :
    shine t w (A.push v.place.postG) =
      (A.push (Spot.mapG t.i e)).push w.place.postG := by
  rw [shine, pushHom_apply,
      push_push _ v.place.continuous_postG (continuous_ray t w),
      push_push _ (Spot.continuous_mapG t.i e) w.place.continuous_postG]
  exact congrArg (fun f => A.push f) (funext (ray_post t w e))

lemma shine_root (A) : (shine t w A).Local {w.place} :=
  (A.within_univ.push _).mono (by rintro _ ⟨g,_,rfl⟩; exact (beam_ray t w g).root)

lemma shine_commute (u : Spot E r) {A B} (h : Commute A B) :
    Commute (shine t w A) (shine t u B) := by
  by_cases e : w = u
  · subst u; exact h.map _
  · exact (shine_root t w A).commute (shine_root t u B)
      (Set.disjoint_singleton.mpr fun k => e (from_place k))

lemma shine_turn (A) :
    (shine t (w.under t.job) A).push (Ade.mapG t.job) = shine t w A := by
  rw [shine, pushHom_apply, push_push _ (continuous_ray t _) (GL2.continuous_map (Ade.continuous_map t.job))]
  suffices h : ∀ g, Ade.mapG t.job (ray t (w.under t.job) g) = ray t w g from
    congrArg (fun f => A.push f) (funext h)
  exact fun g => (beam_ray t (w.under t.job) g).turn.unique (beam_ray t w g)

lemma shine_match {v} (e : w.under t.i = v) (hs : t.Split v)
    {A : Parcel F} (ha : A.Local {v.place}) :
    t.Matches (shine t w A) A := by
  rw [Flight.Matches, shine, pushHom_apply,
      push_push _ (continuous_ray t w) t.continuous_castUp]
  exact ha.within.push_eq (t.continuous_castUp.comp (continuous_ray t w)) t.continuous_castDown
    (fun g hg => congrArg traceDet ((beam_ray t w g).fold e hg hs))

theorem shine_word {τ : Type*} {v : Spot F r} (hs : t.Split v)
    {up : τ → Parcel E} {down : τ → Parcel F}
    (root : ∀ i, (down i).Local {v.place})
    (hc : ∀ i j, Commute (down i) (down j))
    (link : ∀ i, ∃ w : Spot E r, w.under t.i = v ∧ up i = shine t w (down i))
    (l : List τ) :
    Stamp t {v.place} (l.map up).prod (l.map down).prod := by
  choose w hw e using link
  have loc : (l.map down).prod.Local {v.place} :=
    .list_prod (by simpa using fun i _ => root i)
  rw [funext e]
  refine ⟨.list_prod ?_, loc, ?_⟩
  · intro A hA
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
    exact (shine_root t (w i) _).mono
      (Set.singleton_subset_iff.mpr (congrArg Spot.place (hw i)))
  · obtain ⟨u,hu⟩ := Spot.under_surjective t.i v
    refine (align (fun i z => shine t z (down i)) (fun _ _ => shine_turn ..)
      (fun i _ j _ => shine_commute _ _ _ (hc i j)) w (fun _ => u)
      (fun i => (hw i).trans hu.symm) l).trans ?_
    have k := shine_match t u hu hs loc
    rw [map_list_prod, List.map_map] at k
    exact k

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Zones -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {S : Set Nat.Primes} {t : Flight F E}

inductive Zone (F : Type) [Field F] [NumberField F] (S : Set Nat.Primes)
  | bad
  | key (j : Key F S)
  | sky (v : Spot F none)

def Zone.places : Zone F S → Set (Place F)
  | .bad => badPlaces F S
  | .key j => {j.loc}
  | .sky v => {v.place}

lemma Zone.sep {i j : Zone F S} (h : i ≠ j) : Disjoint i.places j.places := by
  cases i <;> cases j
  · exact (h rfl).elim
  · exact Key.bad _
  · exact (fin_arch _).mono_left fin_bad
  · exact (Key.bad _).symm
  · exact Key.sep (by rintro rfl; exact h rfl)
  · exact (Key.arch ..).symm
  · exact ((fin_arch _).mono_left fin_bad).symm
  · exact Key.arch ..
  · exact Set.disjoint_singleton.mpr (fun e => by cases e; exact h rfl)

namespace Setup

lemma pad_stamp (p : Setup t S) : Stamp t (badPlaces F S) p.W p.V :=
  ⟨p.padUp.rooted,p.padDown.rooted,p.padMatch⟩

end Setup

private lemma deg_split {r : Row} {w : Spot E r} {v} (e : w.under t.i = v) (hs : t.Split v) :
    v.deg = w.deg := by
  rw [t.deg e, Flight.stretch, ite_eq_left hs, mul_one]

lemma shine_kind {j : Key F S} (hs : t.Split j.v)
    (w : Spot E (some j.p)) (e : w.under t.i = j.v) (k : Kind) :
    shine t w (k.op j) = k.op ⟨j.p,j.mem,w⟩ := by
  have d := deg_split e hs
  have ht : shine t w j.v.T = w.T :=
    Spot.T_nat _ e d _ (continuous_ray t w) (ray_post _ _ e)
  cases k with
  | ball => exact Spot.eK_nat _ e d _ (continuous_ray t w) (ray_post _ _ e)
  | t => exact ht
  | adj => rw [Kind.op, map_star, ht]; rfl

lemma shine_knob {v : Spot F none} (hs : t.Split v)
    (w : Spot E none) (e : w.under t.i = v) (h : Knob) :
    shine t w (h.ade v) = h.ade w := by
  have p := h.push_ade v w t.i e (deg_split e hs)
  simp only [Spot.mapG_place_readG] at p
  exact p

abbrev Letter (t : Flight F E) {r : Row} (v : Spot F r) (τ : Type) :=
  {w : Spot E r // w.under t.i = v} × τ

namespace Zone

def plainRule {j : Key F S} (hs : t.Split j.v) : Rule t (Chan E S) {j.loc} :=
  .word
    (fun i : Letter t j.v Kind => i.2.op ⟨j.p,j.mem,i.1.val⟩)
    (fun i => i.2.op j)
    (shine_word t hs (fun _ => Kind.cell ..) (fun _ _ => Kind.commute ..)
      fun i => ⟨i.1.val,i.1.property, (shine_kind hs _ i.1.property _).symm⟩)

lemma sky_words [Arch.Law] (v : Spot F none) (l : List (Letter t v Knob)) :
    Stamp t {v.place}
      (l.map (fun i => i.2.ade i.1.val)).prod
      (l.map (fun i => i.2.ade v)).prod := by
  by_cases hs : t.Split v
  · exact shine_word (up:=fun i : Letter t v Knob => i.2.ade i.1.val)
      (down:=fun i => i.2.ade v) t hs (fun _ => knob_local ..) (fun _ _ => Knob.commute_ade ..)
      (fun i => ⟨i.1.val,i.1.property, (shine_knob hs _ i.1.property i.2).symm⟩) l
  obtain ⟨w,e⟩ := Spot.under_surjective t.i v
  have eq : (fun i : Letter t v Knob => i.2.ade i.1.val) = fun i => i.2.ade w :=
    funext fun i => congrArg _ (t.nonsplit_unique e hs i.1.property)
  rw [eq]
  refine ⟨?_,?_,?_⟩
  · rw [one_above t e hs]
    apply Local.list_prod
    simp only [List.mem_map]
    rintro _ ⟨_,_,rfl⟩
    exact knob_local ..
  · apply Local.list_prod
    simp only [List.mem_map]
    rintro _ ⟨_,_,rfl⟩
    exact knob_local ..
  · simpa only [List.map_map, Function.comp_def] using
      Arch.Law.match_nonsplit t w v e hs (l.map Prod.snd)

def skyRule [Arch.Law] (t : Flight F E) (S) (v : Spot F none) :
    Rule t (Chan E S) {v.place} :=
  .word _ _ (sky_words v)

variable [FiniteLaw]

def inertRule (p : Setup t S) {j : Key F S} (hs : ¬ t.Split j.v)
    (w : Spot E (some j.p)) (e : w.under t.i = j.v) :
    Rule t (Chan E S) {j.loc} :=
  .once
    ⟨by rw [one_above t e hs]; exact w.eK_local,
      j.v.eK_local, (FiniteLaw.pair t (p.good j.mem) e hs).eK⟩
    w.eK_mul_self j.v.eK_mul_self
    (.land ⟨j.p,j.mem,w⟩)

def keyRule (p : Setup t S) (j : Key F S) : Rule t (Chan E S) {j.loc} :=
  if hs : t.Split j.v then plainRule hs
  else inertRule p hs _ (Spot.under_surjective t.i j.v).choose_spec

lemma key_inert (p : Setup t S) {j : Key F S} (hs : ¬ t.Split j.v)
    {w : Spot E (some j.p)} (e : w.under t.i = j.v) :
    keyRule p j = inertRule p hs w e := by
  have eq := t.nonsplit_unique e hs (Spot.under_surjective t.i j.v).choose_spec
  subst w
  rw [keyRule, dite_eq_right hs]

end Zone

namespace Setup
variable [FiniteLaw] [Arch.Law]

def desk (p : Setup t S) : Desk t (Chan E S) (Zone F S) where
  zone := Zone.places
  sep _ _ h := Zone.sep h
  rule
    | .bad => Rule.fixed p.pad_stamp p.padUp.idem p.padDown.idem
    | .key j => Zone.keyRule p j
    | .sky v => Zone.skyRule t S v

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Tickets -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {S : Set Nat.Primes} {t : Flight F E}

namespace Setup
variable [FiniteLaw] [Arch.Law] (p : Setup t S)

lemma pad_ticket : p.desk.Safe ∅ p.W p.V :=
  .of_rule .bad ⟨rfl,rfl⟩

lemma knob_ticket (v : Spot E none) (h : Knob) :
    p.desk.Safe ∅ (h.ade v) (h.ade (v.under t.i)) := by
  apply Desk.Safe.of_rule (.sky (v.under t.i))
  change (Zone.skyRule ..).takes ..
  let i : Letter t (v.under t.i) Knob := (⟨v,rfl⟩,h)
  exact ⟨[i],by simp [i]⟩

private lemma key_ticket (j : Key F S) {c A B}
    (h : (Zone.keyRule p j).takes c A B) : p.desk.Safe c A B :=
  .of_rule (.key j) h

lemma plain_ticket {j : Key E S} (hs : p.score.plain j) (k : Kind) :
    p.desk.Safe ∅ (k.op j) (k.op (p.down.dest j)) := by
  let v := p.down.dest j
  have e : t.Split v.v := hs
  let i : Letter t v.v Kind := (⟨j.v,rfl⟩,k)
  apply p.key_ticket v
  rw [Zone.keyRule, dite_eq_left e]
  refine ⟨[i], ?_⟩
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact ⟨rfl,rfl⟩

lemma ball_ticket (j : Key E S) :
    p.desk.Safe ∅ j.v.eK (p.down.dest j).v.eK := by
  by_cases hs : p.score.plain j
  · exact p.plain_ticket hs .ball
  apply p.key_ticket (p.down.dest j)
  rw [Zone.key_inert p (j:=p.down.dest j) hs (w:=j.v) rfl]
  exact Or.inl ⟨rfl,rfl⟩

private lemma diff_ticket {j : Key E S} (hs : ¬ p.score.plain j) {n} (hn : 0 < n) :
    p.desk.Safe {.land j} (j.v.CS 1 n) ((p.down.dest j).v.CS t.d n) := by
  let v := p.down.dest j
  have e : j.v.under t.i = v.v := rfl
  apply p.key_ticket v
  rw [Zone.key_inert p (j:=v) hs e]
  refine Or.inr ⟨rfl,⟨?_,v.v.CS_local ..,(FiniteLaw.pair t (p.good v.mem) e hs).CS n hn⟩,
    j.v.eK_mul_CS ..,j.v.CS_mul_eK ..,v.v.eK_mul_CS ..,v.v.CS_mul_eK ..⟩
  exact (j.v.CS_local ..).mono (one_above t e hs).ge

lemma shot_ticket {c n} (h : (p.score.shape c).valid n) :
    p.desk.Safe {c} (p.up.shot c n) (p.down.shot c n) := by
  cases c with
  | sky v b => exact ((p.knob_ticket v b).pow n).mono (Set.empty_subset _)
  | land j =>
    rw [Side.shot, Side.shot]
    split
    · rename_i hs; exact ((p.plain_ticket hs .t).pow n).mono (Set.empty_subset _)
    · rename_i hs
      rw [p.inert_k hs]
      exact p.diff_ticket hs (p.score.pos hs h)

lemma shots_ticket {L} (h : p.score.Valid L) :
    p.desk.Safe {c | c ∈ L.map Prod.fst} (p.up.shots L) (p.down.shots L) := by
  obtain ⟨nd,ok⟩ := h
  replace nd := (List.nodup_cons.mp nd).2
  unfold Side.shots
  induction L with
  | nil => exact .one
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp ok
    exact ((p.shot_ticket ha).join (ih hl nd.2)
      (Set.disjoint_singleton_left.mpr nd.1)).mono (fun _ => List.mem_cons.mpr)

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Mist -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

def skyList (K : Type) [Field K] [NumberField K] : List (Spot K none) :=
  Finset.univ.toList

def fog (h : Knob) (l : List (Spot K none)) : Parcel K :=
  (l.map h.ade).prod

namespace Side
variable (P : Side m K)

lemma gate_fog (h : Knob) (l) : P.Gate (fog h l) 1 :=
  Gate.list (fun _ => P.gate_knob ..) l

include P in
lemma rough_fog (h : Knob) {v} {l : List (Spot K none)} (hv : v ∈ l) :
    (fog h l).Rough (Spot.place v).postG := by
  induction l with
  | nil => cases hv
  | cons w l ih =>
    have : fog h (w::l) = h.ade w * fog h l := by simp [fog]
    rw [this]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (h.rough_ade v).mul _
    rw [((P.gate_knob w h).comm (P.gate_fog h l).quiet).eq]
    exact (ih hv).mul _

def Mist (A : Parcel K) : Prop :=
  ∃ h X, P.Gate X 1 ∧ A = fog h (skyList K) * X

variable {P} {A : Parcel K}

lemma Mist.gate (a : P.Mist A) : P.Gate A 1 := by
  obtain ⟨h,X,g,rfl⟩ := a
  simpa only [mul_one] using (P.gate_fog h (skyList K)).mul g

lemma Mist.rough (a : P.Mist A) (v : Spot K none) :
    A.Rough v.place.postG := by
  obtain ⟨h,X,_,rfl⟩ := a
  exact (P.rough_fog h (by simp [skyList])).mul X

end Side

namespace Setup
variable {t : Flight K E} [FiniteLaw] [Arch.Law] (p : Setup t S)

lemma mist_pair :
    ∃ A B, p.up.Mist A ∧ p.down.Mist B ∧ p.desk.Safe ∅ A B := by
  obtain ⟨h⟩ := Arch.knobs_exist
  let d := p.down.arch
  choose u e using p.down.arch_onto
  let l := skyList E
  let n := skyList K
  refine ⟨fog h l * fog h (n.map u), fog h (l.map d) * fog h n,
    ⟨h,_, p.up.gate_fog ..,rfl⟩,
    ⟨h,_, p.down.gate_fog h (l.map d),
      ((p.down.gate_fog ..).comm (p.down.gate_fog ..).quiet).eq⟩, ?_⟩
  simp only [fog,List.map_map,Function.comp_def]
  apply Desk.Safe.mul
  · exact .list fun v _ => p.knob_ticket v h
  · refine .list fun v _ => ?_
    conv_rhs => rw [← e v]
    exact p.knob_ticket (u v) h

lemma chime_ticket {j} (hs : p.score.plain j) (b) :
    p.desk.Safe ∅ (p.up.chime b j) (p.down.chime b j) := by
  have beat : p.desk.Safe ∅ (Arch.Chimes.beat (p.up.dest j).v)
      (Arch.Chimes.beat (p.down.dest j).v) :=
    ((p.plain_ticket hs .t).add (p.plain_ticket hs .adj)).smul _
  refine Desk.Safe.sum fun i _ => Desk.Safe.smul ((beat.pow _).mul ?_) _
  exact .list fun a _ => p.knob_ticket a.1 a.2

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Occurs -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

abbrev Tones (K : Type) [Field K] [NumberField K] :=
  ∀ p : Primes, Spot K (some p) → ℂ




structure Singer (S : Set Primes) (ω : (Ade K)ˣ →* ℂ) (t : Tones K)
    (f : GL2 (Ade K) → ℂ) : Prop where
  continuous : Continuous f
  bounded : ∃ C, ∀ x, ‖f x‖ ≤ C
  rational (g : GL2 K) (x) : f (map Ade.diag g * x) = f x
  center (z x) : f (x * scalar z) = ω z * f x
  knob (v : Spot K none) (h : Knob) : (h.ade v).act f = f
  sph (p : Primes) (hp : p ∈ S) (v : Spot K (some p)) : v.eK.act f = f
  tone (p : Primes) (hp : p ∈ S) (v : Spot K (some p)) : v.T.act f = t p v • f
  cusp : Cuspidal f

def Occurs (S : Set Primes) (ω : (Ade K)ˣ →* ℂ) (t : Tones K) : Prop :=
  ∃ f, Singer S ω t f ∧ f ≠ 0

def Attuned (S : Set Primes) (ω : (Ade K)ˣ →* ℂ) (t : Tones K)
    (W : Amp (GL2 (Ade K))) : Prop :=
  ∃ f, Singer S ω t f ∧ f ≠ 0 ∧ W.act f = f

variable {S S' : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t t' : Tones K}

lemma Attuned.occurs {W} (h : Attuned S ω t W) : Occurs S ω t := by
  obtain ⟨f, hf, n, _⟩ := h
  exact ⟨f, hf, n⟩

lemma Occurs.recut (h : Occurs S ω t) (sub : S' ⊆ S)
    (eq : ∀ p ∈ S', ∀ v, t p v = t' p v) :
    Occurs S' ω t' := by
  obtain ⟨f, hf, n⟩ := h
  exact ⟨f, {hf with
    sph := fun p hp => hf.sph p (sub hp)
    tone := fun p hp v => by rw [hf.tone p (sub hp), eq p hp]
    }, n⟩

lemma Occurs.continuous (h : Occurs S ω t) : Continuous ω := by
  obtain ⟨f, hf, n⟩ := h
  obtain ⟨x, hx⟩ := Function.ne_iff.mp n
  have : Continuous (fun z => f (x * scalar z) / f x) :=
    (hf.continuous.comp (continuous_const.mul GL2.continuous_scalar)).div_const _
  exact this.congr (fun z => by rw [hf.center, mul_div_cancel_right₀ _ hx])

lemma Occurs.principal (h : Occurs S ω t) (a : Kˣ) : ω (Ade.diagU a) = 1 := by
  obtain ⟨f, hf, n⟩ := h
  obtain ⟨x, hx⟩ := Function.ne_iff.mp n
  apply mul_right_cancel₀ hx
  rw [one_mul, ← hf.center, (scalar_commute x _).eq.symm]
  simpa only [map_scalar] using! hf.rational (scalar a) x

lemma Occurs.unit (h : Occurs S ω t) (p : Primes) (hp : p ∈ S)
    (v : Spot K (some p)) (z : v.Fˣ) (hz : ‖z.val‖ = 1) :
    ω (v.place.postU z) = 1 := by
  obtain ⟨f, hf, n⟩ := h
  obtain ⟨x, hx⟩ := Function.ne_iff.mp n
  apply mul_right_cancel₀ hx
  rw [one_mul, ← hf.center, ← Place.postG_scalar]
  exact (v.eK_act_fixed hf.continuous).mp (hf.sph p hp v) x _ (Spot.scalar_mem_ballG.mpr hz)
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Descent -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open Filter

namespace Flight

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]


structure Down (t : Flight F E) (S : Set Nat.Primes) (a : Tones E)
    (ω : (Ade F)ˣ →* ℂ) (b : Tones F) : Prop where
  occurs : Occurs S ω b
  norm : ∀ x, ω (t.NAU x) = 1
  tone : ∀ p ∈ S, ∀ w : Spot E (some p),
    a p w = adams (t.stretch (w.under t.i)) (b p (w.under t.i)) (ω (w.under t.i).P)


structure Summit (t : Flight F E) (S : Set Nat.Primes) (a : Tones E) : Prop where
  guided : t.Guided
  ac : AllComplex E
  cofin : S ∈ cofinite
  good : ∀ p ∈ S, Good E p
  escape : ∃ p ∈ S, ∃ v : Spot F (some p), ¬ t.Split v
  occurs : Occurs S 1 a
  stable : ∀ p ∈ S, ∀ w : Spot E (some p), a p (w.under t.job) = a p w
  aux : t.Aux S (fun p w => a p w = -2)

end Flight

class Descent : Prop where
  descend {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      {t : Flight F E} {S} {a} (h : t.Summit S a) :
    ∃ ω b, t.Down S a ω b
  cubic {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      {t : Flight F E} {S} {a} (h : t.Summit S a) (hd : t.d = 3) :
    ∃ b, t.Down S a 1 b ∧
      ∀ b', t.Down S a 1 b' → ∀ p ∈ S, ∀ v, b' p v = b p v

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Clef -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

def Line.pack (S) (ω : (Ade K)ˣ →* ℂ) (b : Tones K) : Line K S :=
  ⟨ω, fun j => b j.p j.v, fun _ _ => 1⟩

namespace Side

variable (P : Side m K)

structure Clef (l : Line K S) (f : GL2 (Ade K) → ℂ) : Prop where
  plays : Plays f l
  mark : P.Mark l
  ne : f ≠ 0
  bounded : ∃ B, ∀ g, ‖f g‖ ≤ B
  periodic : Kernel.Periodic P.s f
  cusp : Cuspidal f
  pad : P.W.act f = f

variable {P} {ω : (Ade K)ˣ →* ℂ} {b : Tones K} {f : GL2 (Ade K) → ℂ}

lemma Clef.sing (h : P.Clef (.pack S ω b) f) : Singer S ω b f where
  continuous := h.plays.cont
  bounded := h.bounded
  rational := h.periodic.main
  center := h.plays.center_eq
  knob v k := (h.plays.knob v k).play
  sph p hp v := (h.plays.sphere ⟨p,hp,v⟩).play
  tone p hp v := (h.plays.tone ⟨p,hp,v⟩).eqn
  cusp := h.cusp

lemma clef_of (h : P.Mark (.pack S ω b)) (att : Attuned S ω b P.W) :
    ∃ f, P.Clef (.pack S ω b) f := by
  obtain ⟨f,s,ne,pad⟩ := att
  have a : Plays f (.pack S ω b) := {
    center z := ⟨s.continuous, funext fun g => by
      rw [point_act _ s.continuous, s.center]; rfl⟩
    sphere j := .played s.continuous (s.sph _ j.mem _)
    tone j := ⟨s.continuous,s.tone _ j.mem _⟩
    knob v k := .played s.continuous (s.knob v k) }
  exact ⟨f,a,h,ne,s.bounded,
    Kernel.periodic_of s.rational (P.core a h.root _ P.cap.has),
    s.cusp,pad⟩

lemma Mark.pack {l} (h : P.Mark l) : ∃ ω b, l = Line.pack S ω b := by
  refine ⟨l.center, fun p v => if hp : p ∈ S then l.tone ⟨p,hp,v⟩ else 0,
    Line.ext rfl (funext fun j => ?_) (funext fun v => funext fun k => h.knob v k)⟩
  simp [Line.pack, j.mem]

lemma pack_mark :
    P.Mark (.pack S ω b) ↔ (∀ z ∈ P.H, ω z = 1) ∧
      ∀ j, m.freq j = adams (P.k j) (b _ (P.dest j).v) (ω (P.dest j).v.P) :=
  ⟨fun h => ⟨h.root,fun j => (congrFun h.read (.land j)).symm⟩,
    fun h => ⟨h.1, funext fun | .sky .. => rfl | .land j => (h.2 j).symm⟩⟩

end Side

def Lands (t : Flight K E) (S) (a : Tones E) (l : Line K S) : Prop :=
  ∃ ω b, t.Down S a ω b ∧ l = Line.pack S ω b


structure Peak {t : Flight K E} (p : Setup t S) (a : Tones E) : Prop where
  summit : t.Summit S a
  freq (j : Key E S) : a j.p j.v = p.freq j
  top : Attuned S 1 a p.W
  stable : p.W.push (Ade.mapG t.job) = p.W

namespace Peak
variable {t : Flight K E} {p : Setup t S} {a : Tones E} (h : Peak p a)
include h

lemma top_line {l} (m : p.up.Mark l) : l = Line.pack S 1 a := by
  refine Line.ext (DFunLike.ext _ _ fun z => m.root z trivial)
    (funext fun j => ?_) (funext fun v => funext fun k => m.knob v k)
  have e : adams 1 (l.tone j) (l.center j.v.P) = p.freq j := congrFun m.read (.land j)
  rw [adams_one, ← h.freq] at e
  exact e

lemma top_claim : ∃ f, p.up.Clef (.pack S 1 a) f := by
  refine Side.clef_of (Side.pack_mark.mpr ⟨fun _ _ => rfl, fun j => ?_⟩) h.top
  change p.freq j = adams 1 (a j.p j.v) 1
  rw [adams_one, h.freq]

lemma top_sing {l f} (c : p.up.Clef l f) : Singer S 1 a f := by
  rw [h.top_line c.mark] at c
  exact c.sing

lemma lands {l f} (c : p.down.Clef l f) : Lands t S a l := by
  obtain ⟨ω,b,rfl⟩ := c.mark.pack
  obtain ⟨r,k⟩ := Side.pack_mark.mp c.mark
  exact ⟨ω,b,⟨⟨f,c.sing,c.ne⟩,fun x => r _ ⟨x,rfl⟩,fun q hq w =>
    (h.freq ⟨q,hq,w⟩).trans (k _)⟩,rfl⟩

lemma claim {ω b} (d : t.Down S a ω b) (att : Attuned S ω b p.V) :
    ∃ f, p.down.Clef (.pack S ω b) f := by
  refine Side.clef_of (Side.pack_mark.mpr ⟨?_,fun j => ?_⟩) att
  · rintro _ ⟨x,rfl⟩
    exact d.norm _
  · exact (h.freq j).symm.trans (d.tone _ j.mem j.v)

end Peak


structure Bundle (t : Flight K E) (S : Set Nat.Primes) (a : Tones E) : Prop where
  descend : ∃ ω b, t.Down S a ω b
  small (s : Finset (Line K S)) (h : ∀ l ∈ s, Lands t S a l) : s.card ≤ t.d

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Texture -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

open Amp MeasureTheory

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]

private lemma amp_norm_mass [SecondCountableTopology H] {A : Amp H} {s}
    (a : A.Smooth) (w : A.Within s) (h : A.mass ≠ 0) :
    ∃ B : Amp H, B.Smooth ∧ B.Within s ∧ B.mass = 1 :=
  ⟨_,a.smul A.mass⁻¹,w.smul _,by rw [mass_smul, inv_mul_cancel₀ h]⟩

lemma Amp.exists_smooth [SecondCountableTopology H] {x : H} {s : Set H} (hs : s ∈ 𝓝 x) :
    ∃ A : Amp H, A.Smooth ∧ A.Within s ∧ A.mass = 1 := by
  obtain ⟨f,ef,z,k,h⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) (isOpen_interior (s := s)).isClosed_compl
    (by simpa using mem_interior_iff_mem_nhds.mpr hs)
  have nz : f x ≠ 0 := by rw [ef (Set.mem_singleton x)]; simp
  have p : 0 < ∫ y, f y ∂(Measure.haar) :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero k (fun y => (h y).1) nz
  let φ := Complex.ofReal ∘ f
  have kφ : HasCompactSupport (Complex.ofReal ∘ f) := k.comp_left Complex.ofReal_zero
  let A := test φ
  have d : A.Has φ := has_test (by unfold φ; fun_prop) kφ
  have w : A.Within s := d.within.mono (by
    intro y hy
    by_contra hn
    exact hy (by simp [φ,z (show y ∉ interior s from fun e => hn (interior_subset e))]))
  apply amp_norm_mass (Has.smooth d) w
  rw [d.mass]
  simp only [φ, Function.comp_def]
  rw [integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr p.ne'

lemma Amp.smooth_one [SecondCountableTopology H] [DiscreteTopology H] :
    (1 : Amp H).Smooth := by
  rw [← Amp.sub_bot_eq]
  exact smooth_subgroup (isOpen_discrete _)

namespace Bank
variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}
variable [T2Space G]


lemma zone_closed (s) : IsClosed (b.zone s : Set G) := by
  have : (b.zone s : Set G) = {x | b.clip s x = x} :=
    Set.ext fun x => ⟨b.clip_of_mem,fun (e : _ = _) => e ▸ b.clip_mem s x⟩
  rw [this]
  exact isClosed_eq (b.continuous_clip s) continuous_id

lemma localZoneLCS [LocallyCompactSpace G] (s) :
    LocallyCompactSpace (b.zone s) :=
  (b.zone_closed s).locallyCompactSpace

end Bank

private local instance ampSubSecond {G : Type} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (S : Subgroup G) : SecondCountableTopology S :=
  inferInstanceAs (SecondCountableTopology (S : Set G))

scoped instance {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G] {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)] (b : Bank G X) (s : Set ι) : LocallyCompactSpace (b.zone s) := b.localZoneLCS s

namespace Bank
variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}


variable [T2Space G]
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]


def Texture (s : Set ι) (A : Amp G) :=
  ∃ U : Amp (b.zone s), U.Smooth ∧ U.push (b.zone s).subtype = A

variable {b} {A B : Amp G}

lemma Texture.within (h : b.Texture s A) : A.Within (b.zone s) := by
  obtain ⟨U,_,rfl⟩ := h
  exact ((within_univ U).push _).mono (by rintro _ ⟨x,_,rfl⟩; exact x.property)

lemma Texture.smooth (h : b.Texture Set.univ A) : A.Smooth := by
  obtain ⟨U,u,rfl⟩ := h
  exact u.push_open (show IsOpenEmbedding ((b.zone Set.univ).subtype) from
    IsOpen.isOpenEmbedding_subtypeVal (by simp))

lemma texture_singleton (b : Bank G X) (i) [IsTopologicalGroup (X i)]
    [T2Space (X i)] [LocallyCompactSpace (X i)] [SecondCountableTopology (X i)]
    [MeasurableSpace (X i)] [BorelSpace (X i)]
    {D : Amp (X i)} (d : D.Smooth) : b.Texture {i} (D.push (b.send i)) :=
  ⟨_,d.push_equiv (b.localZone i).symm,
    push_push D (b.localZone i).symm.toHomeomorph.continuous continuous_subtype_val⟩

lemma texture_empty (b : Bank G X) : b.Texture ∅ 1 := by
  have : DiscreteTopology (b.zone ∅) := by rw [b.zone_empty]; infer_instance
  exact ⟨1, smooth_one, push_one continuous_subtype_val⟩

lemma Texture.mul (h : b.Texture s A) (h' : b.Texture t B) (d : Disjoint s t) :
    b.Texture (s ∪ t) (A * B) := by
  obtain ⟨U,u,rfl⟩ := h
  obtain ⟨V,v,rfl⟩ := h'
  refine ⟨_,(u.prod v).push_equiv (b.splitZone d).symm,?_⟩
  have cs : Continuous (b.zone s).subtype := continuous_subtype_val
  have ct : Continuous (b.zone t).subtype := continuous_subtype_val
  rw [mul_def, prod_push U V cs ct, push_push _ (by fun_prop) continuous_mul,
    push_push _ (map_continuous _) (show Continuous (b.zone (s ∪ t)).subtype
      from continuous_subtype_val)]
  rfl

lemma texture_noncommProd {α : Type*} (T : Finset α) (g : α → ι) (inj : Function.Injective g)
    (D : α → Amp G) (h : ∀ a ∈ T, b.Texture {g a} (D a))
    (c : (T : Set α).Pairwise (Function.onFun Commute D)) :
    b.Texture (g '' (T : Set α)) (T.noncommProd D c) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using b.texture_empty
  | @insert a T ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    rw [show g '' ((insert a T : Finset α) : Set α) = {g a} ∪ g '' (T : Set α) by simp [Set.image_insert_eq]]
    refine (h _ (Finset.mem_insert_self ..)).mul
      (ih (fun a' h' => h _ (Finset.mem_insert_of_mem h')) _) ?_
    simpa [inj.mem_set_image] using ha

lemma Texture.smooth_of_left
    [(Measure.haar : Measure G).IsMulRightInvariant]
    (h : b.Texture s A)
    (l : ∀ᶠ g in 𝓝 1, g ∈ b.zone sᶜ → point g * (A * B) = A * B) :
    (A * B).Smooth := by
  let p := (b.zone sᶜ).subtype
  have c : Continuous p := continuous_subtype_val
  have e : {g | point (p g) * (A * B) = A * B} ∈ 𝓝 1 := by
    have t := c.tendsto 1
    rw [map_one] at t
    exact (t.eventually l).mono (fun g h => h g.property)
  obtain ⟨V,v,w,m⟩ := exists_smooth e
  have r : V.push p * (A * B) = A * B := by
    rw [(w.push p).mul_of_point_mul (D := A * B), mass_push _ c, m, one_smul]
    rintro _ ⟨_,q,rfl⟩; exact q
  have h' : b.Texture sᶜ (V.push p) := ⟨V,v,rfl⟩
  have hv := h'.mul h disjoint_compl_left
  rw [Set.compl_union_self] at hv
  rw [← r, ← mul_assoc]
  exact hv.smooth.mul_right B

end Bank
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Level -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Ade

open Filter Topology
open XL.Auto GL2

open Amp
variable {K : Type} [Field K] [NumberField K]

variable {D : Amp (GL2 (Ade K))}

lemma level_conj {P} (l : level K P) {s} (hs : IsCompact s) :
    level K (fun g => ∀ x ∈ s, P (x⁻¹*g*x)) := by
  rw [level_iff] at *
  have w : ∀ᶠ p in 𝓝ˢ s ×ˢ 𝓝 1,
      getG none p.2 = 1 → P (p.1⁻¹*p.2*p.1) := by
    refine hs.mem_nhdsSet_prod_of_forall (fun x _ => ?_)
    have t := (show Continuous (fun p : GL2 (Ade K) × _ => p.1⁻¹*p.2*p.1) by fun_prop).tendsto (x,1)
    simp only [mul_one, inv_mul_cancel, nhds_prod_eq] at t
    exact (t.eventually l).mono fun p h e => h (by simp [e])
  obtain ⟨_,u,_,v,w⟩ := mem_prod_iff.mp w
  exact mem_of_superset v fun g hg e x hx => w (a := (x,g)) ⟨subset_of_mem_nhdsSet u hx,hg⟩ e

lemma leftLevel.mul_left (d : leftLevel K D) (A) : leftLevel K (A * D) := by
  obtain ⟨s,c,w⟩ := A.exists_within
  refine level_mono (level_conj d c) (fun g e => ?_)
  have eqn (x) (hx : x ∈ s) : point (g*x) * D = point x * D := by
    rw [show g*x = x*(x⁻¹*g*x) by simp [← mul_assoc], point_mul, mul_assoc, e x hx]
  apply Amp.ext; intro f hf
  rw [point_mul_apply _ _ hf,Amp.mul_apply A D (by fun_prop),Amp.mul_apply A D hf]
  simp only [← mul_assoc]
  exact w (D.continuous (hf.comp ((continuous_const.mul continuous_fst).mul continuous_snd))) (D.continuous (hf.comp continuous_mul)) fun x hx => by
    rw [← point_mul_apply _ _ hf, eqn x hx, point_mul_apply _ _ hf]

lemma rightLevel.mul_right (d : rightLevel K D) (A) : rightLevel K (D * A) := by
  simpa using (d.star.mul_left (Star.star A)).star


def ArchTexture (D : Amp (GL2 (Ade K))) : Prop :=
  (placeG K).Texture (Set.range (Spot.place (K := K) (r := none))) D

lemma ArchTexture.smooth (h : ArchTexture D)
    {A : Amp (GL2 (Ade K))} (l : leftLevel K (D*A)) : (D*A).Smooth := by
  unfold ArchTexture at h
  refine h.smooth_of_left ((level_iff.mp l).mono (fun g hg h => hg ?_))
  refine B.ext_readG fun v => ?_
  rw [map_one]
  exact h v.place (not_not.mpr (Set.mem_range_self v))

lemma archTexture_prod
    (U : ∀ v : Spot K none, Amp (GL2 v.F)) (h : ∀ v, (U v).Smooth)
    (c : ((Finset.univ : Finset (Spot K none)) : Set (Spot K none)).Pairwise
      (Function.onFun Commute (fun v => (U v).push v.place.postG))) :
    ArchTexture (Finset.univ.noncommProd (fun v => (U v).push v.place.postG) c) := by
  unfold ArchTexture
  rw [← Set.image_univ, ← Finset.coe_univ]
  exact Bank.texture_noncommProd _ _ (by intro v w e; simpa using e) _
    (fun v _ => (placeG K).texture_singleton v.place (h v)) c

lemma smooth_postG_mul {U : Amp (GL2 (B K none))} (h : U.Smooth)
    (l : leftLevel K (U.push (postG none)*D)) : (U.push (postG none)*D).Smooth :=
  ((rowG K).texture_singleton none h).smooth_of_left
    ((level_iff.mp l).mono fun _ hg z => hg (z none (by simp)))

end OAI.NumberTheory.RankCircuits.LT.Ade
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Forge -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

namespace Side
variable {P : Side m K}

private lemma product {ι R : Type*} [Fintype ι] [Monoid R]
    (f : ι → R) (h : ∀ i j, Commute (f i) (f j)) :
    Finset.univ.noncommProd f (fun i _ j _ _ => h i j) =
      (Finset.univ.toList.map f).prod := by
  simpa using Finset.noncommProd_toFinset Finset.univ.toList f
    (fun i _ j _ _ => h i j) (Finset.nodup_toList _)

lemma fog_texture (h : Knob) : Ade.ArchTexture (fog h (skyList K)) := by
  have c (v w : Spot K none) : Commute (h.ade v) (h.ade w) :=
    (Gen.sky (S:=∅) v h).quiet (.sky ..)
  rw [fog,skyList, ← product _ c]
  exact Ade.archTexture_prod h.loc h.smooth_loc _

lemma Mist.smooth {A} (a : P.Mist A) {X} (l : Ade.leftLevel K (A*X)) :
    (A*X).Smooth := by
  obtain ⟨h,Y,_,rfl⟩ := a
  rw [mul_assoc] at l ⊢
  exact (fog_texture h).smooth l

lemma forge {A} (a : P.Mist A) {j} (hs : m.plain j) (freq : m.freq j = -2)
    {b} (mute : P.HushChime b j) (ne : b.response ≠ 0) :
    P.Engine (A * P.chime b j) b.response := by
  have g := a.gate.mul (P.gate_chime hs freq b)
  rw [one_mul] at g
  have l := g.D_level
  refine ⟨g,ne,P.pos,g.D_self,P.kills_chime hs mute A,?_,l,?_⟩
  · rw [D,mul_assoc,mul_assoc] at l ⊢
    exact a.smooth l
  · intro v
    rw [D,mul_assoc,mul_assoc]
    exact (a.rough v).mul _

end Side

namespace Setup
variable {t : Flight K E} [FiniteLaw] [Arch.Law] (p : Setup t S)

lemma tail_ticket : p.desk.Safe ∅ p.up.tail p.down.tail := by
  refine Desk.Safe.lim (p.up.clip_limit Function.surjective_id)
    (p.down.clip_limit (Key.under_surj _)) (.of_forall fun s => ?_)
  induction s using Finset.induction_on with
  | empty =>
    rw [Side.clip_empty, Side.clip_empty]
    exact .one
  | insert i s _ ih =>
    rw [Side.clip_insert, Side.clip_insert]
    exact (p.ball_ticket i.1).mul ih

lemma R_ticket : p.desk.Safe ∅ p.up.R p.down.R :=
  p.pad_ticket.mul p.tail_ticket

lemma middle_match {A B} (h : p.desk.Safe ∅ A B) {L} (v : p.score.Valid L) (N : ℕ) :
    t.Matches (p.up.shots L * p.up.M A ^ N) (p.down.shots L * p.down.M B ^ N) :=
  ((p.shots_ticket v).mul ((h.mul p.R_ticket).pow N)).check


theorem forge {a} (peak : Peak p a) :
    ∃ A B r, p.up.Engine A r ∧ p.down.Engine B r ∧ p.desk.Safe ∅ A B := by
  obtain ⟨q,hq,w,f,hs,b,ne,bu,bd⟩ := Arch.Law.annihilate t peak.summit.ac S p.cofin
    (fun _ h => (p.good h).under t.i) (fun _ => p.good)
    _ peak.summit.aux p.up.windows p.down.windows
  let j : Key E S := ⟨q,hq,w⟩
  have s : p.score.plain j := hs
  have freq : p.score.freq j = -2 := (peak.freq j).symm.trans f
  obtain ⟨_,_,mu,md,k⟩ := p.mist_pair
  exact ⟨_,_,_, Side.forge mu s freq bu ne, Side.forge md s freq bd ne,
    k.mul (p.chime_ticket s b)⟩

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Lyric -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

class Lyric : Prop where
  attune {K : Type} [Field K] [NumberField K] {S : Set Primes}
    {ω : (Ade K)ˣ →* ℂ} {t : Tones K} {W}
    (good : ∀ p ∈ S, Good K p)
    (occ : Occurs S ω t) (pads : Pads S W) :
    ∀ᶠ n in atTop, Attuned S ω t (W n)
  thin {K : Type} [Field K] [NumberField K] {S : Set Primes}
    {t : Tones K} {W f g}
    (good : ∀ p ∈ S, Good K p) (ac : AllComplex K)
    (pad : Pad S W)
    (hf : Singer S 1 t f) (wf : W.act f = f)
    (hg : Singer S 1 t g) (wg : W.act g = g)
    (ng : g ≠ 0) : ∃ c : ℂ, f = c • g
  fixed {K : Type} [Field K] [NumberField K] {S : Set Primes}
    {t : Tones K} {W f}
    (good : ∀ p ∈ S, Good K p) (ac : AllComplex K)
    (pad : Pad S W)
    (hf : Singer S 1 t f) (wf : W.act f = f)
    (σ : K →+* K)
    (stable : ∀ p ∈ S, ∀ v : Spot K (some p), t p (v.under σ) = t p v)
    (push : W.push (GL2.map (Ade.map σ)) = W) :
    ∀ x, f (GL2.map (Ade.map σ) x) = f x
  conjugate {K : Type} [Field K] [NumberField K] {S : Set Primes}
    {t : Tones K} (occ : Occurs S 1 t) (σ : K →+* K) :
    Occurs S 1 (fun p v => t p (v.under σ))
  twist {K : Type} [Field K] [NumberField K] {S : Set Primes}
    {ω : (Ade K)ˣ →* ℂ} {t : Tones K} (occ : Occurs S ω t)
    (χ : (Ade K)ˣ →* ℂ) (continuous : Continuous χ)
    (d : ℕ) (pos : 0 < d) (power : χ ^ d = 1)
    (principal : ∀ a, χ (Ade.diagU a) = 1)
    (unit : ∀ p ∈ S, ∀ v : Spot K (some p), ∀ z : v.Fˣ, ‖z.val‖ = 1 →
      χ (v.place.postU z) = 1) :
    Occurs S (ω * χ ^ 2) (fun p (v : Spot K (some p)) => χ v.P * t p v)
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Deep -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {S : Set Nat.Primes} {t : Flight F E}

variable {a : Tones E}

theorem deep [PadLaw] [Lyric] (dome : Dome E 1) (h : t.Summit S a)
    {s : Finset (Line F S)} (hs : ∀ l ∈ s, Lands t S a l) :
    ∃ p : Setup t S, Peak p a ∧ ∀ l ∈ s, ∃ f, p.down.Clef l f := by
  obtain ⟨q,hq,v,ns⟩ := h.escape
  obtain ⟨w,rfl⟩ := Spot.under_surjective t.i v
  obtain ⟨C,c⟩ := Cap.exists_cap dome
  obtain ⟨W,V,hw,hv,e,r⟩ := PadLaw.paired t h.guided S h.cofin
  let P (n : ℕ) : Setup t S :=
    { freq := fun j => a _ j.v
      esc := ⟨q,hq,w⟩
      dark := ns
      good := h.good _
      cofin := h.cofin
      C := C
      cap := c
      carried := c.down (t.NAU_dial 1)
      W := W n
      V := V n
      padUp := hw.pad n
      padDown := hv.pad n
      padMatch := e n }
  have high : ∀ᶠ n in atTop, Peak (P n) a := by
    filter_upwards [Lyric.attune h.good h.occurs hw] with n hn
    exact ⟨h,fun _ => rfl,hn,r n⟩
  have low : ∀ᶠ n in atTop, ∀ l ∈ s, ∃ f, (P n).down.Clef l f := by
    apply (eventually_all_finset s).mpr
    intro l hl
    obtain ⟨ω,b,d,rfl⟩ := hs l hl
    filter_upwards [high,Lyric.attune (fun r hr => (h.good r hr).under t.i) d.occurs hv]
      with n hn he
    exact hn.claim d he
  obtain ⟨n,hn⟩ := (high.and low).exists
  exact ⟨P n,hn⟩

namespace Peak
variable [Lyric] {p : Setup t S} (h : Peak p a)
include h

lemma prop {l k f g} (c : p.up.Clef l f) (d : p.up.Clef k g) :
    ∃ z : ℂ, f = z • g :=
  Lyric.thin h.summit.good h.summit.ac p.padUp (h.top_sing c) c.pad
    (h.top_sing d) d.pad d.ne

lemma fixed {l f} (c : p.up.Clef l f) :
    ∀ g, f (p.up.spin g) = f g :=
  Lyric.fixed h.summit.good h.summit.ac p.padUp (h.top_sing c) c.pad
    _ h.summit.stable h.stable

end Peak

def Count (p : Setup t S) : Prop :=
  (∃ l f, p.down.Clef l f) ∧
  ∀ s : Finset (Line F S), (∀ l ∈ s, ∃ f, p.down.Clef l f) → s.card ≤ t.d

theorem bundle_of [PadLaw] [Lyric] (dome : Dome E 1) (h : t.Summit S a)
    (count : ∀ p : Setup t S, Peak p a → Count p) : Bundle t S a where
  descend := by
    obtain ⟨p,hp,-⟩ := deep dome h (s:=∅) (by simp)
    obtain ⟨_,_,c⟩ := (count p hp).1
    obtain ⟨_,_,d,-⟩ := hp.lands c
    exact ⟨_,_,d⟩
  small s hs := by
    obtain ⟨p,hp,k⟩ := deep dome h hs
    exact (count p hp).2 s k

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Listen -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

variable {f : GL2 (Ade K) → ℂ} {l : Line K S}

structure Tuned (S : Set Nat.Primes) (f : GL2 (Ade K) → ℂ) : Prop where
  ne : f ≠ 0
  eig {A} : Gen S A → ∃ x, Note f A x ∧ Note f (star A) (star x)

namespace Tuned
variable (a : Tuned S f)
include a

lemma note {A} (h : Gen S A) : ∃ x, Note f A x :=
  (a.eig h).imp fun _ => And.left

lemma mirror {A x} (h : Gen S A) (k : Note f A x) : Note f (star A) (star x) := by
  obtain ⟨y,n,s⟩ := a.eig h
  rwa [k.unique n a.ne]

lemma line (ball : ∀ j : Key K S, Note f j.v.eK 1) :
    ∃ l : Line K S, Plays f l := by
  obtain ⟨ω,hω⟩ := hear_char GL2.scalar a.ne (fun z => a.note (.center z))
  choose t ht using fun j => a.note (.fin .t j)
  choose x hx using fun v h => a.note (.sky v h)
  exact ⟨⟨ω,t,x⟩,hω,ball,ht,hx⟩

lemma split (j : Key K S) : Note f j.v.eK 0 ∨ Note f j.v.eK 1 := by
  obtain ⟨x,n⟩ := a.note (.fin .ball j)
  exact n.split a.ne j.v.eK_mul_self

lemma star_tone (h : Plays f l) (j : Key K S) :
    l.center j.v.P * star (l.tone j) = l.tone j := by
  have n : Note f (star j.v.T) (star (l.tone j)) :=
    a.mirror (.fin .t j) (h.tone j)
  replace n := (h.zed j).mul n
  rw [Spot.Z_mul_star_T] at n
  exact n.unique (h.tone j) a.ne

lemma star_z (h : Plays f l) (j : Key K S) :
    l.center j.v.P * star (l.center j.v.P) = 1 := by
  have n : Note f (star j.v.Z) (star (l.center j.v.P)) :=
    a.mirror (.center _) (h.zed j)
  replace n := n.mul (h.zed j)
  rw [Spot.star_Z_mul_Z] at n
  rw [mul_comm]
  exact n.unique (.one h.cont) a.ne

omit a in
private lemma star_adams {x z : ℂ} {n : ℕ} (hx : z * star x = x)
    (hz : z * star z = 1) (hn : z ^ n = 1) :
    star (adams n x z) = adams n x z := by
  have e : star (adams n x z) = adams n (star x) (star z) :=
    map_adams n x z (starRingEnd ℂ)
  rw [e]
  have k := adams_scale n z (star x) (star z)
  rwa [hx, sq, mul_assoc, hz, mul_one, hn, one_mul, eq_comm] at k

lemma real (P : Side m K) (h : Plays f l) (r : P.Root l)
    (c : Chan E S) : star (P.read l c) = P.read l c := by
  cases c with
  | land j =>
    exact star_adams (a.star_tone h _) (a.star_z h _) (r.pow j)
  | sky v b =>
    have n := h.knob (P.arch v) b
    have s := a.mirror (.sky _ _) n
    rw [Knob.star_ade] at s
    exact s.unique n a.ne

end Tuned

lemma Plays.transfer (h : Plays f l) {g : GL2 (Ade K) → ℂ}
    (t : ∀ A, Gen S A → ∀ x, Note f A x → Note g A x) :
    Plays g l where
  center z := t _ (.center z) _ (h.center z)
  sphere j := t _ (.fin .ball j) _ (h.sphere j)
  tone j := t _ (.fin .t j) _ (h.tone j)
  knob v b := t _ (.sky v b) _ (h.knob v b)

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Recorder -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

structure Recorder (P : Side m K) (A : Parcel K) (r : ℂ) (N : ℕ)
    extends Kernel.Tape P.s P.spin (P.D A) (panel K S) N where
  engine : P.Engine A r
  pos : 0 < N

variable {P : Side m K} {A : Parcel K} {r : ℂ} {N : ℕ}

lemma Side.Engine.record [Kernel.Playback] (e : P.Engine A r) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Recorder P A r (2*n)) := by
  filter_upwards [eventually_gt_atTop 0, Kernel.records (σ:=P.spin)
    e.ready e.gate.panel (.inr ⟨P.σ,rfl⟩)] with n hn tape
  exact ⟨⟨tape.some, e, by omega⟩⟩

namespace Recorder
variable (w : Recorder P A r N)

def live (i : w.I) : Prop := Note (w.v i) P.e.v.eK 1

abbrev Live := {i : w.I // w.live i}

lemma tun (i : w.I) : Tuned S (w.v i) where
  ne := w.nonzero i
  eig h := by
    obtain ⟨x,u,v⟩ := w.eigen h i
    exact ⟨x,⟨w.cont i,u⟩,w.cont i,v⟩

lemma dead {i} (h : ¬ w.live i) : Note (w.v i) P.e.v.eK 0 :=
  ((w.tun i).split _).resolve_right h

lemma main_note (i : w.I) : Note (w.v i) (P.D A) (w.t i) :=
  ⟨w.cont i,w.tone i⟩

lemma project {X} (h : X * P.Q = P.Q) (i : w.I) : Note (w.v i) X 1 :=
  (w.main_note i).project (w.tone_ne i) (w.engine.gate.hold h)

lemma pad (i : w.I) : P.W.act (w.v i) = w.v i :=
  (w.project P.Q_W i).play

lemma performed (i : w.Live) : ∃ l : Line K S, Plays (w.v i) l :=
  (w.tun i).line (fun j => by
    by_cases h : j = P.e
    · subst j; exact i.2
    exact w.project (P.Q_ball h) i)

def line (i : w.Live) : Line K S := (w.performed i).choose

lemma performs (i : w.Live) : Plays (w.v i) (w.line i) := (w.performed i).choose_spec

lemma root (i : w.Live) : P.Root (w.line i) :=
  P.rooted (w.performs i) (w.nonzero i)
    (P.D_core (w.periodic i) (w.main_note i) (w.tone_ne i))

def weight (i : w.I) : ℂ := w.ξ i * w.t i ^ N

def feed : Tape (Chan E S) w.Live where
  w i := w.weight i
  summable := w.toTape.summable.comp_injective Subtype.val_injective
  read i := P.read (w.line i)
  bdd c := by
    obtain ⟨C,b⟩ := Kernel.response_bound (P.raw c)
    exact ⟨C,fun i => b _ (w.cont i) (w.bounded i) (w.nonzero i) _
      (P.raw_note (w.performs i) c).eqn⟩
  real i c := (w.tun i).real P (w.performs i) (w.root i) c

abbrev Hit := {i : w.Live // w.feed.read i = m.target}

lemma clef (i : w.Hit) : P.Clef (w.line i.1) (w.v i.1) :=
  ⟨w.performs _,⟨w.root _,i.2⟩,w.nonzero _,w.bounded _,w.periodic _,w.cusp _,w.pad _⟩

lemma tag (i : w.Hit) : w.t i.1 = r :=
  (w.main_note _).unique
    (w.engine.gate.D_note (w.performs _) (w.clef i).mark (w.pad _))
    (w.nonzero _)

lemma wake {l f} (h : P.Clef l f) : ∃ i : w.Hit, w.line i.1 = l := by
  obtain ⟨j,_,e⟩ := w.covers h.plays.cont h.bounded h.periodic h.ne
    (w.engine.gate.D_note h.plays h.mark h.pad).eqn w.engine.loud
  have a : Plays (w.v j) l :=
    h.plays.transfer fun _ hx _ n => ⟨w.cont j,e _ hx _ n.eqn⟩
  let i : w.Live := ⟨j,a.sphere _⟩
  have eq := (w.performs i).unique a (w.nonzero j)
  refine ⟨⟨i,?_⟩,eq⟩
  change P.read (w.line i) = _
  rw [eq,h.mark.read]

lemma atom (fix : ∀ i : w.Hit, ∀ g, w.v i.1 (P.spin g) = w.v i.1 g) :
    w.feed.atom m.target = Nat.card w.Hit * r ^ N := by
  apply Tape.atom_eq
  intro i hi
  let j : w.Hit := ⟨i,hi⟩
  change w.ξ j.1 * w.t j.1 ^ N = _
  rw [w.tag j,w.fixed (fix j),one_mul]

end Recorder

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Strike -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

private lemma grab {A : Parcel K} {p : GL2 (Ade K) → Prop}
    (c : IsClosed {g | p g}) (h : A.Within {g | p g}) : Held A p := by
  obtain ⟨s,hp,hc,hs⟩ := h.compact c
  exact ⟨_,hc,hs,fun _ hg => hp hg⟩

namespace Side

variable (P : Side m K)


def strike (n : ℕ) (M : Parcel K) (N : ℕ) : Parcel K :=
  P.spike n * M * bell (P.C ^ N)

def Traces (A : Parcel K) (z : ℂ) : Prop :=
  Ade.rightLevel K A ∧ ∃ f, A.Has f ∧ Kernel.tr P.s P.spin f = z

private lemma control {v : Place K} {w : Place E}
    {f : GL2 (Ade K) → GL2 (Ade E)}
    (hp : Prism v w f) {M : Parcel K}
    (h : M.Local {v}ᶜ)
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (hs : ∀ n, 0 < n →
      (P.spike n).Within {g | Spiky v w (traceDet ∘ f) (r n) g}) (N : ℕ) :
    ∀ᶠ n in atTop, Held (P.strike n M N) (Dark (traceDet ∘ f)) := by
  obtain ⟨B,hB⟩ := hp.escape (fun _ => Ade.finite_diag)
    (grab (Rooted.closed _) h.within)
  filter_upwards [eventually_gt_atTop 0, hr.eventually (eventually_gt_atTop B)] with n hn hl
  exact hB _ hl _
    (grab (spiky_closed _ _ _ (continuous_traceDet.comp hp.continuous) _) (hs _ hn)) _

end Side

private lemma shades {cast : GL2 (Ade K) → Ade E × Ade E} {A : Parcel K}
    (h : Held A (Dark cast)) {f} (hf : A.Has f) :
    ∀ x, f x ≠ 0 → Geo.Escapes (cast x) := by
  obtain ⟨s,hs,ha,e⟩ := h
  exact fun x hx y _ => e x ((hf.within_iff hs.isClosed).mp ha hx) y

namespace Setup
variable {t : Flight K E} (p : Setup t S) [FiniteLaw]

private lemma fixed_pair : t.FinitePair (p.esc.v.under t.i) p.esc.v :=
  FiniteLaw.pair t (p.good p.esc.mem) rfl p.dark

omit [FiniteLaw] in
private lemma down_spike (n) :
    p.down.spike n = (p.esc.v.under t.i).CI t.d n := by
  rw [Side.spike, p.inert_k p.score.dark]
  rfl

variable {X : Parcel E} {Y : Parcel K}

lemma strike_match
    (hx : X.Local p.up.e.away) (hy : Y.Local p.down.e.away)
    (hm : t.Matches X Y) (N) (n) (hn : 0 < n) :
    t.Matches (p.up.strike n X N) (p.down.strike n Y N) := by
  have e : p.down.C ^ N = carry t (p.up.C ^ N) := (map_pow (carry t) p.up.C N).symm
  have h : t.Matches (p.up.spike n) (p.down.spike n) := by
    rw [p.down_spike]
    exact p.fixed_pair.CI n hn
  rw [Side.strike, Side.strike, e]
  refine ring_both _ (h.mul hm ?_ (p.down.spike_local n) ?_ hy p.down.e.disjoint_away) _
  · rw [p.above_esc]; exact p.up.spike_local n
  · rw [Key.away, Set.preimage_compl, p.above_esc]
    exact hx

lemma strike_compare [Geo.Law]
    (hx : X.Local p.up.e.away) (hy : Y.Local p.down.e.away)
    (hm : t.Matches X Y) (N) :
    ∀ᶠ n in atTop, ∀ x y : ℂ, p.up.Traces (p.up.strike n X N) x →
      p.down.Traces (p.down.strike n Y N) y → y = t.d * x := by
  let r := fun n : ℕ => (p.esc.p.val : ℝ)^n
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast p.esc.p.prop.one_lt)
  have u := p.up.control (prism_up t (w:=p.esc.v) rfl p.dark) hx r hr
    p.fixed_pair.escapeUp N
  have d := p.down.control (prism_down t (w:=p.esc.v) rfl p.dark) hy r hr
    (fun n hn => by rw [p.down_spike]; exact p.fixed_pair.escapeDown n hn) N
  filter_upwards [u, d, eventually_gt_atTop 0] with n hu hd hn
  rintro _ _ ⟨lx,f,hf,rfl⟩ ⟨ly,g,hg,rfl⟩
  rw [p.down_spin]
  exact Geo.Law.comparison (s:=1) one_pos (p.strike_match hx hy hm N n hn) hf hg lx ly
    (shades hu hf) (shades hd hg)

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Playback -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

namespace Recorder

variable {P : Side m K} {A : Parcel K} {r : ℂ} {N : ℕ} (w : Recorder P A r N)

def sample (L : List (Chan E S × ℕ)) (n : ℕ) : ℂ :=
  w.feed.sample m.shape ((m.out,n)::L)

lemma explain (L n) : w.sample L n = w.τ (P.sphereTest L n) := by
  let s (j : w.Live) := scan m.shape (w.feed.read j) ((m.out,n)::L)
  let b (i : w.I) := if h : w.live i then s ⟨i,h⟩ else 0
  have k (i : w.I) : Note (w.v i) (P.sphereTest L n) (b i) := by
    unfold b
    split
    · rename_i h
      exact P.sphereTest_live (w.performs ⟨i,h⟩) (w.root _) _ _
    · exact P.sphereTest_dead (w.dead ‹_›) _ _
  rw [← (w.plays (fun i => (k i).eqn)).tsum_eq]
  change ∑' j : w.Live, w.weight j * s j = ∑' i, w.weight i * b i
  have h : Function.support (fun i => w.weight i * b i) ⊆ {i | w.live i} := by
    intro i hi
    by_contra hn
    change ¬ w.live i at hn
    exact hi (by simp [b,hn])
  exact Eq.trans (tsum_congr (fun j => by simp [b,j.property]))
    (tsum_subtype_eq_of_support_subset h)

lemma swap {L} (v : m.Valid L) (n) :
    w.τ (P.burst L n) = w.τ (P.sphereTest L n) := by
  let t : Parcel K →ₗ[ℂ] ℂ := w.τ.comp (LinearMap.mulLeft ℂ (P.shots L))
  rw [Side.sphereTest, P.shot_out]
  refine P.e.v.cocenter (P.good P.e) t P.σ P.stable ?_ _ _
  intro X Y root h hk stable
  change w.τ (P.shots L * (X * Y)) = w.τ (P.shots L * (Y * X))
  have turn := w.engine.gate.turn root (h.trans hk.symm)
  rw [← mul_assoc, ← (root.commute (P.shots_local v) P.e.disjoint_away).eq,
      mul_assoc, w.cyclic turn stable, mul_assoc]

lemma readout (X) : P.Traces (X * P.D A ^ N) (w.τ X) := by
  have d : Ade.rightLevel K (P.D A) := by
    have := w.engine.gate.D_level.star
    rwa [w.engine.gate.D_self] at this
  have e : X * P.D A ^ N = (X * P.D A ^ (N-1)) * P.D A := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel w.pos]
  have s : (X * P.D A ^ N).Smooth := e.symm ▸ w.engine.ready.smooth.mul_left _
  exact ⟨e.symm ▸ d.mul_left _, _, s.has, (w.read s.has).symm⟩

lemma strikes {L} (v : m.Valid L) (n) :
    P.Traces (P.strike n (P.shots L * P.M A ^ N) N) (w.sample L n) := by
  have e : P.burst L n * P.D A ^ N = P.strike n (P.shots L * P.M A ^ N) N := by
    rw [Side.burst, mul_assoc, w.engine.gate.skip, ← mul_assoc, ← mul_assoc,
        ← ((P.spike_local n).commute (P.shots_local v) P.e.disjoint_away).eq,
        mul_assoc (P.spike n) (P.shots L), Side.strike]
  rw [w.explain, ← w.swap v, ← e]
  exact w.readout _

end Recorder

lemma Side.Gate.local_shots {P : Side m K} {A r} (g : P.Gate A r)
    {L} (v : m.Valid L) (N : ℕ) :
    (P.shots L * P.M A ^ N).Local P.e.away :=
  (P.shots_local v).mul (g.M_local.pow _)

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Count -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {S : Set Nat.Primes} {t : Flight F E}

namespace Setup
variable {a : Tones E} {p : Setup t S}
  {A : Parcel E} {B : Parcel F} {r : ℂ} {N : ℕ}
  (u : Recorder p.up A r N) (d : Recorder p.down B r N)

lemma compare [Arch.Law] [FiniteLaw] [Geo.Law]
    (safe : p.desk.Safe ∅ A B) :
    d.feed.atom p.score.target = t.d * u.feed.atom p.score.target := by
  apply Tape.compare d.feed p.score.shape p.score.out
  intro L nd ok
  have v : p.score.Valid L := ⟨nd,ok⟩
  have g := p.strike_compare
    (u.engine.gate.local_shots v N)
    (d.engine.gate.local_shots v N)
    (p.middle_match safe v N) N
  rw [p.score.shape_out]
  exact g.mono fun n e => e _ _ (u.strikes v n) (d.strikes v n)

lemma down_atom :
    d.feed.atom p.score.target = Nat.card d.Hit * r^N :=
  d.atom fun _ _ => congrArg _ (congrFun p.down_spin _)

lemma up_atom [Lyric] (h : Peak p a) :
    u.feed.atom p.score.target = r^N := by
  have : Nonempty u.Hit := by
    obtain ⟨_,c⟩ := h.top_claim
    obtain ⟨i,_⟩ := u.wake c
    exact ⟨i⟩
  have : Subsingleton u.Hit := ⟨fun i j => by
    obtain ⟨_,e⟩ := h.prop (u.clef i) (u.clef j)
    exact Subtype.ext (Subtype.ext (u.separate e))⟩
  rw [u.atom (fun i => h.fixed (u.clef i)),
      Nat.card_unique, Nat.cast_one, one_mul]

lemma count_of_size (size : Nat.card d.Hit = t.d) : Count p := by
  obtain ⟨⟨i⟩,fin⟩ := Nat.card_pos_iff.mp (size.symm ▸ t.prime.pos)
  refine ⟨⟨_,_,d.clef i⟩, ?_⟩
  intro s hs
  have k (l : s) : ∃ i : d.Hit, d.line i.1 = l.val := by
    obtain ⟨_,c⟩ := hs _ l.property
    exact d.wake c
  choose g hg using k
  have inj : Function.Injective g :=
    fun x y e => Subtype.ext (by rw [← hg, ← hg, e])
  simpa [size] using Nat.card_le_card_of_injective g inj

theorem count [Arch.Law] [FiniteLaw] [Geo.Law] [Lyric] [Kernel.Playback]
    (h : Peak p a) : Count p := by
  obtain ⟨A,B,r,eu,ed,k⟩ := p.forge h
  obtain ⟨n,⟨v⟩,⟨w⟩⟩ := (eu.record.and ed.record).exists
  apply count_of_size w
  have e := compare v w k
  rw [down_atom, up_atom v h] at e
  exact_mod_cast mul_right_cancel₀ (pow_ne_zero _ eu.loud) e

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Cubic -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {S : Set Nat.Primes} {t : Flight F E}

variable {a : Tones E} {ω χ : (Ade F)ˣ →* ℂ} {b : Tones F}

private lemma exponent (n : ∀ x, χ (t.NAU x) = 1) : χ ^ t.d = 1 := by
  ext x
  rw [MonoidHom.pow_apply, ← map_pow, ← t.NAU_map, n]
  rfl

lemma twist [Lyric] [CFT.Post] (h : t.Summit S a) (d : t.Down S a ω b)
    (c : Continuous χ) (principal : ∀ x, χ (Ade.diagU x) = 1)
    (n : ∀ x, χ (t.NAU x) = 1) :
    t.Down S a (ω * χ^2) (fun p v => χ v.P * b p v) where
  occurs := Lyric.twist d.occurs χ c t.d t.prime.pos (exponent n) principal (by
    intro p hp v z hz
    obtain ⟨w,e⟩ := Spot.under_surjective t.i v
    obtain ⟨y,hy,hy'⟩ := CFT.Post.unit t e (h.good p hp) z hz
    have ny : y ≠ 0 := norm_pos_iff.mp (hy'.symm ▸ one_pos)
    have k : t.NAU (w.place.postU (Units.mk0 y ny)) = v.place.postU z := Units.ext (by
      change Ade.normMap _ (w.place.post y) = v.place.post _
      rw [Ade.normMap_spot t.i e, hy])
    rw [← k, n])
  norm x := by rw [MonoidHom.mul_apply, MonoidHom.pow_apply, d.norm, n, one_pow, one_mul]
  tone p hp w := by
    have k := n w.P
    rw [t.NAU_P (w:=w) rfl,map_pow] at k
    rw [MonoidHom.mul_apply, MonoidHom.pow_apply, mul_comm (ω _), adams_scale,
        k, one_mul]
    exact d.tone p hp w

private lemma crowd (B : Bundle t S a) (hd : t.d = 3)
    {b c u v : Tones F} {χ ψ : (Ade F)ˣ →* ℂ}
    (p : t.Down S a 1 b) (q : t.Down S a 1 c)
    (r : t.Down S a χ u) (s : t.Down S a ψ v)
    (x : χ ≠ 1) (y : ψ ≠ 1) (z : ψ ≠ χ) :
    Line.pack S 1 b = Line.pack S 1 c := by
  by_contra ne
  have small := B.small {.pack S ψ v, .pack S χ u, .pack S 1 b, .pack S 1 c} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl)
    · exact ⟨_,_,s,rfl⟩
    · exact ⟨_,_,r,rfl⟩
    · exact ⟨_,_,p,rfl⟩
    · exact ⟨_,_,q,rfl⟩)
  rw [hd, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] at small
  · omega
  · exact Finset.mem_singleton.not.mpr ne
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e|e) <;> exact x (congrArg Line.center e)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e|e|e)
    · exact z (congrArg Line.center e)
    · exact y (congrArg Line.center e)
    · exact y (congrArg Line.center e)

theorem Bundle.cubic [Lyric] [CFT.Post] [CFT.Global] (B : Bundle t S a)
    (h : t.Summit S a) (hd : t.d = 3) :
    ∃ b, t.Down S a 1 b ∧
      ∀ b', t.Down S a 1 b' → ∀ p ∈ S, ∀ v, b' p v = b p v := by
  obtain ⟨ω,g,d⟩ := B.descend
  have f := twist h d d.occurs.continuous d.occurs.principal d.norm
  rw [← pow_succ', show 2+1=t.d from hd.symm, exponent d.norm] at f
  refine ⟨_,f, ?_⟩
  intro b db p hp v
  obtain ⟨χ,c,r,n,-,x,hx⟩ := CFT.Global.normCharacter t
  have u := twist h f c r n
  rw [one_mul] at u
  have w := twist h u c r n
  have k : χ^2 * χ = 1 := by rw [← pow_succ, show 2+1=t.d from hd.symm, exponent n]
  have kk : χ^2 * χ^2 = χ := by
    nth_rw 2 [sq]
    rw [← mul_assoc, k, one_mul]
  rw [kk] at w
  have ne : χ ≠ 1 := fun e => hx (DFunLike.congr_fun e x)
  have sqne : χ^2 ≠ 1 := by
    intro e
    rw [e,one_mul] at k
    exact ne k
  have eq := crowd B hd db f u w sqne ne (by
    intro e
    exact sqne (by rw [sq]; exact (congrArg (·*χ) e).trans k))
  exact congrArg (fun l => Line.tone l ⟨p,hp,v⟩) eq

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Match.Done -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

variable [Lyric] [FiniteLaw] [PadLaw] [Arch.Law] [Geo.Law] [Kernel.Playback]

theorem bundle {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {t : Flight F E} {S a} (h : t.Summit S a) :
    Bundle t S a :=
  bundle_of (Ade.dome E (by norm_num : (0:ℝ)<1)) h (fun _ => Setup.count)

theorem descent [CFT.Post] [CFT.Global] : Descent where
  descend h := (bundle h).descend
  cubic h hd := (bundle h).cubic h hd

end OAI.NumberTheory.RankCircuits.LT.Match
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Rays -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L]

def Fan (x : (Ade K)ˣ) (P : ∀ p : Primes, Spot K (some p) → Prop) : Prop :=
  ∀ U ∈ 𝓝 (1 : (Ade K)ˣ), ∃ᶠ p in cofinite,
    ∃ v, P p v ∧ v.deg = 1 ∧
      ∃ (a : Kˣ) (z : (B K none)ˣ), ∃ u ∈ U,
        Ade.diagU a = v.P * x * Ade.postU none z * u

lemma split_of_one (t : Flight K L) {p : Primes} (w : Spot L (some p))
    (d : w.deg = 1) :
    t.Split (w.under t.i) ∧ (w.under t.i).deg = 1 ∧ t.stretch (w.under t.i) = 1 := by
  rw [t.deg (w := w) rfl,mul_eq_one] at d
  refine ⟨?_,d⟩
  by_contra n
  have := d.2
  rw [Flight.stretch,ite_eq_right n] at this
  exact t.prime.ne_one this

variable {x : (Ade L)ˣ} {P : ∀ p : Primes, Spot L (some p) → Prop}

lemma Fan.down (fan : Fan x P) (t : Flight K L)
    {Q : ∀ p : Primes, Spot K (some p) → Prop}
    (norm : t.NAU x = 1)
    (step : ∀ᶠ p in cofinite, ∀ w, P p w → t.stretch (w.under t.i) = 1 →
      Q p (w.under t.i)) :
    Fan 1 Q := by
  intro U hU
  have c : Continuous t.NAU := Units.continuous_map (Ade.continuous_normMap _)
  have c1 := c.tendsto 1
  rw [map_one] at c1
  apply (fan (t.NAU ⁻¹' U) (c1 hU)).mp
  filter_upwards [step] with p hp
  rintro ⟨w,hw,d,a,z,u,m,e⟩
  obtain ⟨-,d',s⟩ := split_of_one t w d
  refine ⟨_,hp _ hw s,d',t.NU a,t.NBU none z,t.NAU u,m,?_⟩
  have ea : Ade.diagU (t.NU a) = t.NAU (Ade.diagU a) :=
    Units.ext (Ade.normMap_diag ..).symm
  have ez : t.NAU (Ade.postU none z) = Ade.postU none (t.NBU none z) :=
    Units.ext (Ade.normMap_post ..)
  rw [ea,e,map_mul,map_mul,map_mul,t.NAU_P rfl,s,pow_one,ez,norm]

lemma Fan.aux (fan : Fan 1 P) (t : Flight K L)
    {S : Set Primes} (cof : S ∈ cofinite) :
    t.Aux S P := by
  intro U hU
  have core : {u : (Ade L)ˣ | ∀ v : Place L, v.readU u ∈ v.intU} ∈ 𝓝 1 :=
    Ade.ripU_place.box_mem
      (fun v => (v.spot.intU_open.mem_nhds (by simp)))
      (Eventually.of_forall fun _ => Set.Subset.rfl)
  have each : {u : (Ade L)ˣ | ∀ q ∈ Sᶜ, u.val (some q) ∈ U q} ∈ 𝓝 1 :=
    ((show Sᶜ.Finite from cof).eventually_all).mpr fun q _ => by
      have c := ((Ade.continuous_get (some q)).comp Units.continuous_val).tendsto
        (1 : (Ade L)ˣ)
      rw [Function.comp_apply,Units.val_one,map_one] at c
      exact c (hU q)

  obtain ⟨p,⟨w,hw,d,a,z,u,⟨hu,hb⟩,e⟩,hp⟩ :=
    ((fan _ (inter_mem core each)).and_eventually (eventually_mem_set.mpr cof)).exists
  rw [mul_one] at e
  have key : Ade.diag a.val = w.place.post w.pi * Ade.post none z.val * u.val :=
    congrArg Units.val e
  have norm (q : Primes) (v : Spot L (some q)) :
      ‖v.diag a.val‖ = ‖v.place.read (w.place.post w.pi)‖ := by
    have ud : ‖v.place.read u.val‖ = 1 := by
      have h1 : ‖(v.place.readU u).val‖ = 1 := Spot.intU_iff.mp (hu v.place)
      rw [Place.readU, Units.coe_map] at h1
      exact h1
    have zd : v.place.read (Ade.post none z.val) = 1 := by
      change v.read (Ade.post none z.val (some q)) = 1
      rw [Ade.post_apply_of_ne (by simp),map_one]
    change ‖v.place.spot.diag _‖ = _
    rw [← Place.read_diag,key,map_mul,map_mul,zd,mul_one,norm_mul,ud,mul_one]
  refine ⟨p,hp,w,hw,(split_of_one t w d).1,a.val,?_,?_,?_⟩
  · rw [norm, Place.read_post]
    exact congrArg _ w.coe_pi
  · intro q v hv; rw [norm, Place.read_post_of_ne hv,norm_one]
  · intro q nq
    have ne : some q ≠ some p := fun he => nq ((Option.some.inj he).symm ▸ hp)
    change Ade.diag a.val = Ade.post _ (w.post w.pi) * _ * _ at key
    rw [← Ade.diag_apply,key,Ade.mul_apply,Ade.mul_apply,Ade.post_apply_of_ne ne,
      Ade.post_apply_of_ne (by simp),one_mul,one_mul]
    exact hb q nq

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Supply -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L]

variable [CFT.Global]

lemma supply (ac : AllComplex K)
    (χ : (Ade K)ˣ →* ℂ) (cont : Continuous χ) (fin : (Set.range χ).Finite)
    (prin : ∀ a, χ (Ade.diagU a) = 1) {x} (bad : χ x = -1) :
    Fan x (fun _ w => χ w.P = -1) := by
  intro U hU
  have near := CFT.cold χ cont fin
  apply (CFT.Global.dirichlet ac x _ (inter_mem hU near)).mono
  rintro p ⟨w,d,a,z,u,⟨hu,e⟩,r⟩
  refine ⟨w,?_,d,a,z,u,hu,r⟩
  have eq := prin a
  rw [r,map_mul,map_mul,map_mul,CFT.arch_one ac χ near,e,mul_one,mul_one,bad] at eq
  linear_combination -eq

lemma escape (t : Flight K L) {S : Set Primes} (cof : S ∈ cofinite) :
    ∃ p ∈ S, ∃ v : Spot K (some p), ¬ t.Split v := by
  obtain ⟨χ,c,pr,n,r,x,nx⟩ := CFT.Global.normCharacter t
  have fin : (Set.range χ).Finite := by
    apply (Polynomial.nthRootsFinset t.d (1 : ℂ)).finite_toSet.subset
    rintro _ ⟨y,rfl⟩; exact (Polynomial.mem_nthRootsFinset t.prime.pos _).mpr (r y)
  by_contra! all
  refine nx (CFT.Global.trivial χ c fin pr ?_ x)
  filter_upwards [cof] with p hp v
  obtain ⟨w,h⟩ := Spot.under_surjective t.i v
  have eq := n w.P
  rwa [t.NAU_P h,Flight.stretch,ite_eq_left (all p hp v),pow_one] at eq

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Cycle -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}


private lemma frob_close {x : QL p} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖(frob p ^ n) x - x ^ p.val ^ n‖ < 1 := by
  rw [← small_eq_iff p (by rw [norm_gloc]; exact hx)
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx), small_pow]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, small_frob, ih, pow_succ, pow_mul]

namespace Good
variable (h : Good K p)
include h

lemma frob_power (g : GLoc p) : ∃ n : ℕ, ∀ a : Emb K, loc p (frob p) ^ n • a = loc p g • a := by
  let φ := (MulAction.toPermHom GQ (Emb K)).comp (loc p)
  let H := (Subgroup.zpowers (φ (frob p))).comap φ
  have hc : IsClosed (H : Set (GLoc p)) := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
    filter_upwards [eventually_all.mpr fun a : Emb K =>
      ((continuous_loc p).tendsto x).eventually (a.eventually_smul _)] with y hy
    change φ y ∉ Subgroup.zpowers _
    rw [show φ y = φ x from Equiv.ext hy]
    exact hx
  have hi : inertia p ≤ H := by
    intro x hx
    change φ x ∈ Subgroup.zpowers _
    rw [show φ x = 1 from Equiv.ext (h.fixed x hx)]
    exact one_mem _
  have hg : g ∈ H := by rw [(froben_frob p).generates H hc hi (Subgroup.mem_zpowers _)]; trivial
  obtain ⟨n,he⟩ := mem_powers_iff_mem_zpowers.mpr
    (show φ g ∈ Subgroup.zpowers (φ (frob p)) from hg)
  refine ⟨n,fun a => ?_⟩
  rw [← map_pow]
  change φ ((frob p)^n) a = φ g a
  rw [map_pow]
  exact DFunLike.congr_fun he a

lemma same {a b : Emb K} :
    Spot.of (some p) a = Spot.of (some p) b ↔ ∃ n : ℕ, loc p (frob p) ^ n • a = b := by
  rw [Spot.of_eq]
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨n,e⟩ := h.frob_power g
    exact ⟨n,e a⟩
  · rintro ⟨n,rfl⟩
    exact ⟨frob p ^ n, by rw [map_pow]; rfl⟩

lemma period (a : Emb K) : MulAction.period (loc p (frob p)) a = (Spot.of (some p) a).deg := by
  let f := loc p (frob p)
  have hpos : 0 < MulAction.period f a :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      (Function.Injective.mem_periodicPts (MulAction.injective f) a)
  have e : (Spot.of (some p) a).fiber =
      (Finset.range (MulAction.period f a)).image (fun n => f ^ n • a) := by
    ext b
    rw [Spot.mem_fiber, eq_comm, h.same, Finset.mem_image]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_, Finset.mem_range.mpr (Nat.mod_lt n hpos), MulAction.pow_mod_period_smul _⟩
    · rintro ⟨n,_,he⟩; exact ⟨n,he⟩
  rw [Spot.deg, e, Finset.card_image_iff.mpr _, Finset.card_range]
  simpa [smul_iterate, MulAction.period_eq_minimalPeriod] using Function.iterate_injOn_Iio_minimalPeriod (f:=fun a => f • a) (x:=a)

lemma fix_iff (a : Emb K) (m : ℕ) :
    loc p (frob p) ^ m • a = a ↔ (Spot.of (some p) a).deg ∣ m := by
  rw [MulAction.pow_smul_eq_iff_period_dvd, h.period]

lemma fix_deg (a : Emb K) : loc p (frob p) ^ (Spot.of (some p) a).deg • a = a :=
  (h.fix_iff _ _).mpr dvd_rfl

lemma pow_size {v : Spot K (some p)} {x : v.F} (hx : ‖x‖ ≤ 1) : ‖x - x ^ v.size‖ < 1 := by
  obtain ⟨x,rfl⟩ := v.read_surjective x
  rw [← v.norm_embed, map_sub, map_pow, v.embed_read]
  have hx' : ‖x v.rep‖ ≤ 1 := by rwa [← v.embed_read, v.norm_embed]
  have he : airLoc (some p) (frob p ^ v.deg) • v.rep = v.rep := by
    rw [airLoc_some, map_pow, h.fix_iff, Spot.of_rep]
  have := frob_close hx' v.deg
  rwa [← x.equiv, he] at this

end Good

namespace Flight

variable (t : Flight K L) (good : Good L p) {v : Spot K (some p)} {w : Spot L (some p)}
include good

lemma split_iff_fix (b : Emb L) (h : Spot.of (some p) (b.comp t.i) = v) :
    t.Split v ↔ loc p (frob p) ^ v.deg • b = b := by
  rw [good.fix_iff, t.deg (v:=v) (by rwa [Spot.under_of]), stretch]
  split
  · simpa
  · rename_i hs
    simp only [hs, false_iff]
    exact Nat.not_dvd_of_pos_of_lt v.deg_pos (lt_mul_of_one_lt_right v.deg_pos t.prime.one_lt)

lemma fix_comp (b : Emb L) (h : Spot.of (some p) (b.comp t.i) = v) :
    ∃ j < t.d, b.comp (t.deck j) = loc p (frob p) ^ v.deg • b := by
  apply t.comp_trans
  rw [Emb.smul_comp, ← h]
  exact ((good.under t.i).fix_deg _).symm

lemma nonsplit_frob (h : w.under t.i = v) (hs : ¬ t.Split v) :
    ∃ j < t.d, 0 < j ∧ ∀ x : w.F, ‖x‖ ≤ 1 →
      ‖(t.localJob h hs)^[j] x - x ^ v.size‖ < 1 := by
  have hh : Spot.of (some p) (w.rep.comp t.i) = v := by rw [← Spot.under_of, Spot.of_rep, h]
  obtain ⟨j,hj,e⟩ := t.fix_comp good w.rep hh
  refine ⟨j,hj,Nat.pos_of_ne_zero ?_,fun x hx => ?_⟩
  · rintro rfl
    rw [deck_zero] at e
    exact hs ((t.split_iff_fix good _ hh).mpr e.symm)
  · obtain ⟨x,rfl⟩ := w.read_surjective x
    rw [localJob_iterate_read, ← deckB, ← w.norm_embed, map_sub, map_pow, w.embed_read,
      w.embed_read, B.map_apply, e, ← map_pow, ← airLoc_some, x.equiv]
    exact frob_close (by rwa [← w.embed_read, w.norm_embed]) _
end Flight
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Lands -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL North Seed Filter Topology
open scoped Classical


def Land (K : Type) [Field K] [NumberField K] (H : Subgroup GQ) : Prop :=
  ∀ a : Emb K, a.den = H

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L]

variable {H H' : Subgroup GQ}

lemma normal_conj (H : Subgroup GQ) [h : H.Normal] (g u : GQ) :
    u⁻¹ * g * u ∈ H ↔ g ∈ H := by
  rw [h.mem_comm_iff, mul_inv_cancel_left]

lemma land (H : Subgroup GQ) [H.Normal] (h : IsOpen (H : Set GQ)) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M), Land M H := by
  obtain ⟨M,f,n,a,e⟩ := Emb.nest H h
  refine ⟨M,f,n,fun b => ?_⟩
  obtain ⟨g,rfl⟩ := a.trans b
  ext
  rw [Emb.den_smul,e,normal_conj]

lemma rational : Land ℚ ⊤ := by
  intro a
  ext g
  refine iff_of_true ?_ trivial
  have : (g • a).hom = a.hom := Subsingleton.elim _ _
  exact Emb.ext (DFunLike.congr_fun this)

namespace Land

variable {p : Primes}

lemma deg (land : Land K H) (good : Good K p) (v : Spot K (some p)) (n : ℕ) :
    fr p ^ n ∈ H ↔ v.deg ∣ n := by
  obtain ⟨a,rfl⟩ := Spot.of_surjective v
  rw [← land a]
  exact good.fix_iff ..

lemma degree_one (land : Land K H) (good : Good K p) (v : Spot K (some p)) :
    v.deg = 1 ↔ fr p ∈ H := by
  simpa using (land.deg good v 1).symm

lemma degree_equal (land : Land K H) (good : Good K p) (v w : Spot K (some p)) :
    v.deg = w.deg := by
  apply Nat.dvd_antisymm
  · rw [← land.deg good v, land.deg good w]
  · rw [← land.deg good w, land.deg good v]

lemma split (upper : Land L H') (good : Good L p) (t : Flight K L) (v : Spot K (some p)) :
    t.Split v ↔ fr p ^ v.deg ∈ H' := by
  obtain ⟨a,rfl⟩ := Spot.of_surjective v
  obtain ⟨b,rfl⟩ := a.extend t.i
  rw [← upper b]
  exact t.split_iff_fix good b rfl

end Land


structure Jump (H H' : Subgroup GQ) (g : GQ) (d : ℕ) : Prop where
  prime : d.Prime
  sub : H' ≤ H
  mem : g ∈ H
  moves : g ∉ H'
  normalizes : ∀ z ∈ H', g⁻¹ * z * g ∈ H'
  period : g ^ d ∈ H'
  spans : ∀ h ∈ H, ∃ k : ℤ, h * g ^ k ∈ H'

namespace Jump

private def restrictHom : Deck L →* (L ≃+* L) where
  toFun t := t.toRingEquiv
  map_mul' _ _ := rfl
  map_one' := rfl

lemma flight {g : GQ} {d : ℕ} (j : Jump H H' g d)
    (lower : Land K H) {b : Emb L} (upper : b.den = H') :
    ∃ t : Flight K L, t.d = d ∧ b.comp t.job = g • b := by
  subst H'
  obtain ⟨σ,S⟩ := b.sends_exists g j.normalizes
  have e (x : L) : b (restrictHom σ x) = g (b x) := S.apply x
  let a := Classical.arbitrary (Emb K)
  obtain ⟨i,-⟩ := Emb.pull (show b.den ≤ a.den by rw [lower a]; exact j.sub)
  have low := lower (b.comp i)
  refine ⟨⟨d,j.prime,i, restrictHom σ,?_,?_⟩,rfl,Emb.ext e⟩
  · have : Fact d.Prime := ⟨j.prime⟩
    apply orderOf_eq_prime
    · rw [← map_pow,(S.pow d).ker.mpr j.period,map_one]
    intro z
    apply j.moves; exact (Emb.ext fun x => by simpa [z] using (e x).symm)
  · intro x
    constructor
    · intro hx
      have fix : g ∈ MulAction.stabilizer GQ (b x) :=
        (e x).symm.trans (congrArg b hx)
      have all (h : GQ) (hh : h ∈ H) : h (b x) = b x := by
        obtain ⟨k,m⟩ := j.spans h hh
        exact ((MulAction.stabilizer GQ (b x)).mul_mem_cancel_right (zpow_mem fix k)).mp
          (DFunLike.congr_fun m x)
      rw [← low, Emb.foreign] at all
      exact ⟨all.choose,b.injective all.choose_spec⟩
    · rintro ⟨y,rfl⟩
      exact b.injective ((e _).trans (DFunLike.congr_fun (low.symm ▸ j.mem) y))

lemma two (sub : H' ≤ H)
    (pair : ∀ a ∈ H, a ∉ H' → ∀ b ∈ H, b ∉ H' → a*b ∈ H')
    {g : GQ} (m : g ∈ H) (n : g ∉ H') :
    Jump H H' g 2 where
  prime := by decide
  sub := sub
  mem := m
  moves := n
  normalizes z hz := pair _ (H.mul_mem (H.inv_mem m) (sub hz))
    (fun e => n (H'.inv_mem_iff.mp ((H'.mul_mem_cancel_right hz).mp e))) g m n
  period := by rw [pow_two]; exact pair _ m n _ m n
  spans h hh := by
    by_cases e : h ∈ H'
    · exact ⟨0, by simpa⟩
    exact ⟨1, by rw [zpow_one]; exact pair _ hh e _ m n⟩

end Jump
end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Band -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open Filter



def Band (t : Primes → ℂ) (S : Set Primes) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∃ C : ℝ, ∀ x : ℝ, 0 < x → ∀ V : Finset (Finset Primes),
    (∀ s ∈ V, (∀ q ∈ s, q ∈ S) ∧ (∏ q ∈ s, (q : ℝ)) ∈ Set.Ico x (c * x)) →
    (∑ s ∈ V, ∏ q ∈ s, (‖t q‖ ^ 2 / (q : ℝ))) ≤ C

lemma prod_injective :
    Function.Injective (fun s : Finset Primes => ∏ q ∈ s, (q : ℕ)) := by
  have h (p : Primes) (s : Finset Primes) : p.val ∣ ∏ q ∈ s, (q : ℕ) ↔ p ∈ s := by
    rw [p.prop.prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨q,hq,d⟩
      have e : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp d)
      exact e ▸ hq
    · exact fun hp => ⟨p, hp, dvd_refl _⟩
  intro s t e
  ext p
  dsimp only at e
  rw [← h, ← h, e]
end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.GoodOne -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Filter

abbrev triPrime : Primes := ⟨3, by decide⟩

lemma signs (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = -1 := by revert x; decide

def three (x : ZMod 3) : ℂ :=
  if x = 0 then 0 else if x = 1 then 1 else -1

private lemma neg : three (-1) = -1 := by rw [three, ite_eq_right (by decide), ite_eq_right (by decide)]

def tri : DirichletCharacter ℂ 3 where
  toFun := three
  map_one' := by simp [three]
  map_mul' := by
    intro x y
    have z : three 0 = 0 := by simp [three]
    have o : three 1 = 1 := by simp [three]
    rcases signs x with rfl | rfl | rfl <;>
      rcases signs y with rfl | rfl | rfl <;> simp [z,o,neg]
  map_nonunit' := by
    intro x h
    have : x = 0 := not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr h)
    simp [this,three]

@[simp] lemma tri_neg_one : tri (-1) = -1 := neg

lemma tri_sq {x : ZMod 3} (hx : x ≠ 0) : tri x ^ 2 = 1 := by
  rcases (signs x).resolve_left hx with rfl|rfl <;> simp

open UpperHalfPlane CongruenceSubgroup
open scoped ModularForm

structure Depleted (t : Primes → ℂ) (S : Set Primes) (a : ℕ → ℂ) : Prop where
  one : a 1 = 1
  good (q : Primes) : q ∈ S → ∀ n : ℕ, 0 < n →
    a (q.val * n) + (if q.val ∣ n then tri q * a (n / q.val) else 0) = t q * a n
  bad (q : Primes) : q ∉ S → ∀ n : ℕ, 0 < n → a (q.val * n) = 0

def GoodOne (t : Primes → ℂ) (S : Set Primes) : Prop :=
  ∃ (M : ℕ) (f : CuspForm (Gamma1 M) 1), 0 < M ∧ 3 ∣ M ∧
    (∀ γ ∈ Gamma0 M, ⇑f ∣[(1 : ℤ)] γ = tri (γ 1 1) • ⇑f) ∧
    Depleted t S (fun n => (qExpansion 1 f).coeff n)
end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Faces -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Filter

open Gal
open scoped Matrix

variable {F : Type} [CommRing F]

lemma ch (x : Mat F) :
    x ^ 2 = x.trace • x - x.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> ring

lemma trace_square (x : Mat F) :
    (x ^ 2).trace = x.trace ^ 2 - 2*x.det := by
  rw [ch]; simp [pow_two,mul_comm (2:F)]


lemma skein (x y z : Mat F) (hz : y*z = 1) :
    x.trace*y.trace = (x*y).trace + y.det*(x*z).trace := by
  have e := congrArg (fun r => (x*r*z).trace) (ch y)
  simp [pow_two,mul_sub,sub_mul,mul_assoc,hz] at e
  rw [e]
  ring

abbrev F3 := ZMod 3
abbrev Cube := (Mat F3)ˣ

def det3 : Cube →* F3 := Matrix.detMonoidHom.comp (Units.coeHom _)
def tr3 (x : Cube) : F3 := x.val.trace

lemma det3_eq (x : Cube) : det3 x = x.val.det := rfl

lemma tr3_conj (x y : Cube) : tr3 (x*y*x⁻¹) = tr3 y := by
  rw [tr3,Units.val_mul,Matrix.trace_mul_comm,← Units.val_mul, inv_mul_cancel_left]; rfl

lemma det3_conj (x y : Cube) : det3 (x*y*x⁻¹) = det3 y := by
  rw [map_mul,mul_comm,← map_mul, inv_mul_cancel_left]

def Scalar (x : Cube) := x = 1 ∨ x = -1

def Quarter (x : Cube) := det3 x = 1 ∧ tr3 x = 0

private lemma quarter_pair :
    ∀ a b c : F3, a * -a - b*c = 1 →
    ∀ u v w : F3, u * -u - v*w = 1 →
    a*u + b*w + (c*v + (-a)*(-u)) = 0 ∨
    (a = u ∧ b = v ∧ c = w) ∨
    (a = -u ∧ b = -v ∧ c = -w) := by decide

variable {x y : Cube}

@[simp] lemma det3_neg (x : Cube) : det3 (-x) = det3 x := by
  simp [det3_eq,Matrix.det_neg]
@[simp] lemma tr3_neg (x : Cube) : tr3 (-x) = -tr3 x := by simp [tr3]

lemma neg_cube_ne (x : Cube) : -x ≠ x := by
  intro h
  have := congrArg (fun y : Cube => (y*x⁻¹).val 0 0) h
  simp at this
  exact (by decide : (-1:F3) ≠ 1) this

lemma Scalar.det (h : Scalar x) : det3 x = 1 := by rcases h with rfl|rfl <;> simp

lemma Quarter.neg (h : Quarter x) : Quarter (-x) := by simp [Quarter,h.1,h.2]

lemma Quarter.mul_self (h : Quarter x) : x*x = -1 := by
  apply Units.ext
  rw [Units.val_mul, ← pow_two,ch, ← det3_eq,show _ = _ from h.1,show x.val.trace = 0 from h.2]

  simp

lemma Quarter.inv (h : Quarter x) : x⁻¹ = -x := by
  rw [inv_eq_iff_mul_eq_one]; simp [h.mul_self]

lemma Quarter.not_scalar (h : Quarter x) : ¬Scalar x := by
  intro hx
  have := h.mul_self
  rcases hx with rfl|rfl <;> simp at this <;> exact neg_cube_ne _ this.symm

lemma Quarter.prod (h : Quarter x) (k : Quarter y) :
    x = y ∨ x = -y ∨ Quarter (x*y) := by
  rcases h with ⟨hx,tx⟩
  rcases k with ⟨hy,ty⟩
  have d : det3 (x*y) = 1 := by rw [map_mul,hx,hy,mul_one]
  rw [tr3,Matrix.trace_fin_two, add_comm, add_eq_zero_iff_eq_neg] at tx ty
  rw [det3_eq, Matrix.det_fin_two,tx] at hx
  rw [det3_eq, Matrix.det_fin_two,ty] at hy
  rcases quarter_pair _ _ _ hx _ _ _ hy with e | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · right; right; refine ⟨d,?_⟩
    simpa [tr3,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,tx,ty] using e
  · left; ext i j
    fin_cases i <;> fin_cases j <;> simp [tx,ty,a,b,c]
  · right; left; ext i j
    fin_cases i <;> fin_cases j <;> simp [tx,ty,a,b,c]

lemma Quarter.anti (h : Quarter x) (k : Quarter y) (p : Quarter (x*y)) :
    y*x = -(x*y) := by
  rw [← p.inv, mul_inv_rev, k.inv,h.inv, neg_mul_neg]

lemma Quarter.parallel (h : Quarter x) (k : Quarter y) (e : x*y = y*x) :
    x = y ∨ x = -y := by
  rcases h.prod k with r|r|p
  · exact Or.inl r
  · exact Or.inr r
  · exact (neg_cube_ne _ ((h.anti k p).symm.trans e.symm)).elim

def palm : Subgroup Cube where
  carrier := {x | Scalar x ∨ Quarter x}
  one_mem' := Or.inl (Or.inl rfl)
  mul_mem' := by
    rintro x y (r|h) (s|k)
    · left; rcases r with rfl|rfl <;> rcases s with rfl|rfl <;> simp [Scalar]
    · right; rcases r with rfl|rfl
      · rwa [one_mul]
      · simpa using k.neg
    · right; rcases s with rfl|rfl
      · rwa [mul_one]
      · simpa using h.neg
    rcases h.prod k with rfl | rfl | p
    · left; exact Or.inr h.mul_self
    · left; exact Or.inl (by rw [neg_mul,k.mul_self,neg_neg])
    · right; exact p
  inv_mem' := by
    rintro x (r|h)
    · left; rcases r with rfl|rfl <;> simp [Scalar]
    · right; rw [h.inv]; exact h.neg

instance : palm.Normal := by
  constructor
  rintro x (r|h) y
  · left; rcases r with rfl|rfl <;> simp [Scalar]
  · right; rw [Quarter,det3_conj,tr3_conj]; exact h

lemma palm_det (h : x ∈ palm) : det3 x = 1 := h.elim Scalar.det And.left

lemma outside_square (d : det3 x = -1) : x^2 = 1 ∨ Quarter (x^2) := by
  by_cases t : x.val.trace = 0
  · left; apply Units.ext; simp [ch,t, ←det3_eq,d]
  right; refine ⟨by simp [d], ?_⟩
  rw [tr3,Units.val_pow_eq_pow_val,trace_square, ← det3_eq,d]
  rcases (signs _).resolve_left t with e|e <;> rw [e] <;> decide

lemma inside_cube (d : det3 x = 1) (h : x ∉ palm) : Scalar (x^3) := by
  have t : x.val.trace ≠ 0 := fun u => h (Or.inr ⟨d,u⟩)
  have sq : x.val^2 = x.val.trace • x.val - 1 := by
    rw [ch, ← det3_eq, d,one_smul]
  rcases (signs _).resolve_left t with e|e
  · right
    apply Units.ext
    rw [e,one_smul] at sq
    rw [Units.val_pow_eq_pow_val,pow_succ,sq,sub_mul,←pow_two,sq]
    simp
  · left
    apply Units.ext
    rw [e,neg_one_smul] at sq
    rw [Units.val_pow_eq_pow_val,pow_succ,sq,sub_mul,neg_mul,←pow_two,sq]
    simp

private def shear (a : F3) : Cube where
  val := !![1,a;0,1]
  inv := !![1,-a;0,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

private lemma chart (d : det3 x = 1) : ∃ a, x * shear a ∈ palm := by
  by_cases c : x.val 1 0 = 0
  · rw [det3_eq,Matrix.det_fin_two,c,mul_zero,sub_zero] at d
    have nz := left_ne_zero_of_mul (d.symm ▸ one_ne_zero)
    rcases (signs (x.val 0 0)).resolve_left nz with e|e
    · rw [e,one_mul] at d
      refine ⟨-(x.val 0 1), Or.inl (Or.inl ?_)⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [shear,Matrix.mul_apply,Fin.sum_univ_two,c,e,d]
    · rw [e,neg_one_mul,neg_eq_iff_eq_neg] at d
      refine ⟨x.val 0 1, Or.inl (Or.inr ?_)⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [shear,Matrix.mul_apply,Fin.sum_univ_two,c,e,d]
  refine ⟨-x.val.trace / x.val 1 0, Or.inr ⟨?_,?_⟩⟩
  · rw [map_mul,d,one_mul,det3_eq]; simp [shear,Matrix.det_fin_two]
  · simp [tr3,shear,Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      mul_div_cancel₀ _ c]

lemma palm_three (dx : det3 x = 1) (dy : det3 y = 1)
    (hx : x ∉ palm) (hy : y ∉ palm) : x*y ∈ palm ∨ x*y⁻¹ ∈ palm := by
  obtain ⟨a,ha⟩ := chart dx
  obtain ⟨b,hb⟩ := chart dy
  have z : shear 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [shear]
  have an : a ≠ 0 := by rintro rfl; rw [z,mul_one] at ha; contradiction
  have bn : b ≠ 0 := by rintro rfl; rw [z,mul_one] at hb; contradiction
  have two : b = a ∨ b = -a := by
    rcases (signs _).resolve_left an with rfl|rfl <;>
      rcases (signs _).resolve_left bn with rfl|rfl <;> simp
  rcases two with rfl | rfl
  · right
    simpa [mul_assoc] using palm.mul_mem ha (palm.inv_mem hb)
  · left
    have rot : shear (-a)*y ∈ palm := by
      simpa [mul_assoc] using (inferInstance : palm.Normal).conj_mem _ hb (shear (-a))
    have inv : shear (-a) = (shear a)⁻¹ := Units.ext rfl
    simpa [mul_assoc, inv] using palm.mul_mem ha rot

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Outer.Inside -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

lemma tri_eq (x : F3) : tri x = ω x := by
  rcases signs x with rfl|rfl|rfl
  · have a : tri 0 = 0 := tri.map_nonunit (by simp)
    have b : ω 0 = 0 := ω.map_nonunit (by simp)
    exact a.trans b.symm
  · exact tri.map_one.trans ω.map_one.symm
  · exact tri_neg_one.trans ω_neg.symm


def inside : Subgroup GQ := (cycl₁ trio).ker

instance : inside.Normal := by unfold inside; infer_instance

lemma inside_open : IsOpen (inside : Set GQ) :=
  (isOpen_discrete ({1} : Set (ZMod trio)ˣ)).preimage (continuous_cycl₁ trio)

variable {g h : GQ}

lemma mem_inside : g ∈ inside ↔ (cycl₁ trio g : ZMod trio) = 1 :=
  (Units.ext_iff).trans (by simp)

lemma cycl_out (hg : g ∉ inside) : (cycl₁ trio g : ZMod trio) = -1 :=
  (tiny_units _ (Units.ne_zero _)).resolve_left (mt mem_inside.mpr hg)

lemma conj_out : conjInf ∉ inside := by rw [mem_inside, cycl₁_conjInf]; decide

lemma inside_pair (hg : g ∉ inside) (hh : h ∉ inside) : g*h ∈ inside := by
  rw [mem_inside, map_mul, Units.val_mul, cycl_out hg, cycl_out hh, neg_mul_neg, one_mul]

lemma inside_square (g : GQ) : g^2 ∈ inside := by
  by_cases h : g ∈ inside
  · exact inside.pow_mem h _
  rw [pow_two]; exact inside_pair h h

def sign : GQ →* ℂ where
  toFun g := ω ↑(cycl₁ trio g)
  map_one' := by simp
  map_mul' := by intros; simp

lemma sign_eq (g) : sign g = ω ↑(cycl₁ trio g) := rfl

lemma sign_in (hg : g ∈ inside) : sign g = 1 := by rw [sign_eq, mem_inside.mp hg,map_one]
lemma sign_out (hg : g ∉ inside) : sign g = -1 := by rw [sign_eq, cycl_out hg, ω_neg]
lemma sign_frob {q : Primes} (hne : q ≠ trio) :
    sign (loc q (frob q)) = ω q := by rw [sign_eq, cycl₁_frob hne.symm]
lemma sign_sq (g : GQ) : sign g ^ 2 = 1 := by rw [← map_pow, sign_in (inside_square g)]

lemma sign_inv (g : GQ) : sign g⁻¹ = sign g := by
  by_cases h : g ∈ inside
  · rw [sign_in (inside.inv_mem h), sign_in h]
  · rw [sign_out (mt inside.inv_mem_iff.mp h), sign_out h]

end OAI.NumberTheory.RankCircuits.LT.Outer
end
end
end

