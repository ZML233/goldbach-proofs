import Conjectures.Bsd.LfunctionRational.Part100
import Conjectures.Bsd.LfunctionRational.Part101
import Conjectures.Bsd.LfunctionRational.Part102
import Conjectures.Bsd.LfunctionRational.Part103
import Conjectures.Bsd.LfunctionRational.Part104
import Conjectures.Bsd.LfunctionRational.Part91
import Conjectures.Bsd.LfunctionRational.Part92
import Conjectures.Bsd.LfunctionRational.Part93
import Conjectures.Bsd.LfunctionRational.Part94
import Conjectures.Bsd.LfunctionRational.Part95
import Conjectures.Bsd.LfunctionRational.Part96
import Conjectures.Bsd.LfunctionRational.Part97
import Conjectures.Bsd.LfunctionRational.Part98
import Mathlib.Algebra.Module.ZLattice.Summable

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Packet -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


def note : {r : Row} → (v : Spot K r) → t.Note v
  | none, v => t.clarina v (b.tc v)
  | some p, v => t.shawm v (b.radius p) (b.radius_pos p)

variable {b} in
lemma Clean.note (h : b.Clean p) (v : Spot K (some p)) :
    (b.note v).play = t.clang v :=
  t.shawm_clang v (b.radius p) (b.radius_pos p) h.radius

def line (g : GL2 (Ade K)) (x : Ade L) (v : Place K) :=
  (b.note v.spot).play (v.readG g) (t.ear v.spot x)

variable {b} in
lemma Clean.line (h : b.Clean p) (v : Spot K (some p)) (g : GL2 (Ade K))
    (hg : v.place.readG g ∈ v.ballG) (x : Ade L) :
    b.line g x v.place = if ‖t.ear v x‖ ≤ 1 then 1 else 0 := by
  rw [Baton.line,h.note,t.clang_int _ h.good _ hg,bell_def]

lemma late_line {G : Set (GL2 (Ade K))} {X : Set (Ade L)}
    (c : IsCompact G) (d : IsCompact X) :
    ∀ᶠ v in cofinite, ∀ g ∈ G, ∀ x ∈ X, b.line g x v = 1 := by
  have s := (Ade.placeG K).compact_late c
  have s' := Ade.compact_late_place d

  rw [Place.cofinite_iff,cofinite_row] at s s' ⊢
  filter_upwards [b.clean,s,s'] with p h hs hs' v g hg x hx
  rw [h.line v g (hs v g hg), ite_eq_left]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro w
  rw [ear_apply]
  exact Spot.mem_int.mp (hs' _ x hx)

lemma late (g : GL2 (Ade K)) (x : Ade L) :
    ∀ᶠ v in cofinite, b.line g x v = 1 := by
  simpa using b.late_line (isCompact_singleton (x:=g)) (isCompact_singleton (x:=x))

def packet (g : GL2 (Ade K)) (x : Ade L) :=
  ∏ᶠ v, b.line g x v

lemma packet_def (g : GL2 (Ade K)) (x : Ade L) :
    b.packet g x = ∏ᶠ v, b.line g x v := by rfl

lemma cont_packet : Continuous (Function.uncurry b.packet) := by
  refine Flute.continuous_finprod
    (f:=fun (p : GL2 (Ade K) × Ade L) => b.line p.1 p.2) ?_ ?_
  · intro v
    unfold line
    exact (b.note _).continuous_play (v.continuous_readG.comp continuous_fst)
      ((t.continuous_ear _).comp continuous_snd)
  · intro p
    obtain ⟨S,c,d⟩ := exists_compact_mem_nhds p
    filter_upwards [tendsto_fst.eventually (eventually_mem_set.mpr d),
      tendsto_snd.eventually (b.late_line (c.image continuous_fst)
        (c.image continuous_snd))] with _ h e
    exact e _ ⟨_,h,rfl⟩ _ ⟨_,h,rfl⟩


lemma continuous_packet {X : Type} [TopologicalSpace X]
    {g : X → GL2 (Ade K)} {x : X → Ade L} (cg : Continuous g) (cx : Continuous x) :
    Continuous fun z => b.packet (g z) (x z) :=
  b.cont_packet.comp (cg.prodMk cx)

lemma packet_nonneg (x : Ade L) : 0 ≤ b.packet 1 x := by
  apply finprod_nonneg
  intro v
  rw [line,map_one]
  exact (b.note _).nonneg _

lemma packet_pos : 0 < b.packet 1 1 := by
  refine finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) ?_
  intro v
  rw [line,map_one,map_one]
  exact (b.note _).pos

lemma packet_diagA (a : (Ade K)ˣ) (g : GL2 (Ade K)) (x : Ade L) :
    b.packet (diagA a * g) x = b.packet g x := by
  rw [packet_def,packet_def]
  refine finprod_congr fun v => ?_
  rw [line,line,map_mul,map_diagA,Note.play_diagA]

lemma packet_upper (a : Ade K) (g : GL2 (Ade K)) (x : Ade L) :
    b.packet (upper a * g) x = Ade.ψ (a * (t.NA x * (det g)⁻¹.val)) * b.packet g x := by
  rw [packet_def,packet_def,Ade.ψ_places,← finprod_mul_distrib (Ade.late_place_ψ _) (b.late ..)]
  refine finprod_congr fun v => ?_
  rw [line,line,map_mul,map_upper,Note.play_upper,det_map,q_ear]
  rw [map_mul,map_mul v.read,div_eq_mul_inv,mul_assoc]
  rw [← Units.val_inv_eq_inv_val,← map_inv]
  rfl


variable (v : Spot K r)

def rest (g : GL2 (Ade K)) (x : Ade L) :=
  ∏ᶠ w ∈ ({v.place} : Set (Place K))ᶜ, b.line g x w

lemma packet_at (g : GL2 (Ade K)) (x : Ade L) :
    b.packet g x = b.rest v g x * (b.note v).play (v.place.readG g) (t.ear v x) := by
  rw [packet_def,mul_comm,← finprod_mem_univ,
    show Set.univ = insert v.place ({v.place} : Set (Place K))ᶜ by ext; simp [em],
    finprod_mem_insert']
  · rfl
  · simp
  · exact Set.Finite.inter_of_right (b.late g x) _

lemma line_ne {g : GL2 (Ade K)} {x : Ade L} (h : b.packet g x ≠ 0)
    (w : Place K) : b.line g x w ≠ 0 := by
  rw [b.packet_at w.spot] at h
  exact right_ne_zero_of_mul h

lemma rest_congr {g g' : GL2 (Ade K)} {x x' : Ade L}
    (h : ∀ w : Place K, w ≠ v.place →
      w.readG g = w.readG g' ∧ t.ear w.spot x = t.ear w.spot x') :
    b.rest v g x = b.rest v g' x' :=
  finprod_mem_congr rfl fun w hw => by rw [line,line,(h w hw).1,(h w hw).2]

lemma packet_right (g : GL2 (Ade K)) (x : Ade L) (k : GL2 v.F) (z : t.J v) :
    b.packet (g * v.place.postG k) (t.post v z * x) =
      b.rest v g x * (b.note v).play (v.place.readG g * k) (z * t.ear v x) := by
  rw [b.packet_at v,map_mul,map_mul,Place.readG_postG,ear_post]
  congr 1
  refine b.rest_congr v fun w hw => ?_
  rw [map_mul,map_mul,Place.readG_postG_of_ne hw,t.ear_post_ne (v':=w.spot) hw,mul_one,one_mul]
  exact ⟨rfl,rfl⟩

lemma packet_tune (g : GL2 (Ade K)) (x : Ade L) (k : GL2 v.F) :
    b.packet (g * v.place.postG k) x =
      b.rest v g x * (b.note v).play (v.place.readG g * k) (t.ear v x) := by
  simpa using b.packet_right v g x k 1

lemma packet_post (g : GL2 (Ade K)) (x : Ade L) (z : t.J v) :
    b.packet g (t.post v z * x) =
      b.rest v g x * (b.note v).play (v.place.readG g) (z * t.ear v x) := by
  simpa using b.packet_right v g x 1 z

lemma χ_packet (u : (Ade L)ˣ) (hu : t.NAU u = 1) (ne : b.packet 1 u ≠ 0) :
    b.χ u = 1 := by
  refine b.small u hu (fun p w => ?_)
  have h := b.line_ne ne w.place
  rw [line,map_one] at h
  exact (t.shawm_one w _ (b.radius_pos p)).mp h


end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Fence -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}


structure Fence where
  rail : Nat.Primes → ℝ
  nonneg (p : Nat.Primes) : 0 ≤ rail p
  late : ∀ᶠ p in cofinite, rail p = 1

namespace Fence

def pen (b : Fence) (x : Ade L) : Prop := ∀ p, ‖x (some p)‖ ≤ b.rail p

variable (a b : Fence)

def join : Fence :=
  ⟨fun p => max (a.rail p) (b.rail p), fun p => (a.nonneg p).trans (le_max_left ..),
    (a.late.and b.late).mono fun _ h => by rw [h.1,h.2,max_self]⟩

def prod : Fence :=
  ⟨fun p => a.rail p * b.rail p, fun p => mul_nonneg (a.nonneg p) (b.nonneg p),
    (a.late.and b.late).mono fun _ h => by rw [h.1,h.2,mul_one]⟩

lemma pen_sub {x y : Ade L} (hx : a.pen x) (hy : b.pen y) : (a.join b).pen (x-y) := by
  intro p
  rw [Ade.sub_apply,sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (hx p) ((norm_neg _).trans_le (hy p)))

lemma pen_mul {x y : Ade L} (hx : a.pen x) (hy : b.pen y) : (a.prod b).pen (x*y) := by
  intro p
  rw [Ade.mul_apply]
  exact (norm_mul_le ..).trans (mul_le_mul (hx p) (hy p) (norm_nonneg _) (a.nonneg p))

lemma find_rail (P : Nat.Primes → ℝ → Prop)
    (late : ∀ᶠ p in cofinite, P p 1) (exists_ : ∀ p, ∃ r, 0 ≤ r ∧ P p r) :
    ∃ b : Fence, ∀ p, P p (b.rail p) := by
  have h p : ∃ r, 0 ≤ r ∧ P p r ∧ (P p 1 → r = 1) := by
    by_cases e : P p 1
    · exact ⟨1,zero_le_one,e,fun _ => rfl⟩
    obtain ⟨r,i,k⟩ := exists_ p
    exact ⟨r,i,k,fun hr => (e hr).elim⟩
  choose r i k l using h
  exact ⟨⟨r,i,late.mono l⟩,k⟩

lemma of_compact {s : Set (Ade L)} (hs : IsCompact s) :
    ∃ b : Fence, ∀ x ∈ s, b.pen x := by
  obtain ⟨b,h⟩ := find_rail (fun p r => ∀ x ∈ s, ‖x (some p)‖ ≤ r)
    ((cofinite_row.mp (Ade.rip.compact_late hs)).mono fun p h x hx => B.mem_int.mp (h x hx))
    (fun p => by
      obtain ⟨r,h⟩ := hs.exists_bound_of_continuousOn (Ade.continuous_ap (some p)).continuousOn
      exact ⟨max r 0,le_max_right ..,fun x hx => (h x hx).trans (le_max_left ..)⟩)
  exact ⟨b,fun x hx p => h p x hx⟩

private lemma weight_aux {A E : Type} [AddCommGroup A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : AddSubgroup A) (p : A →+ E) (hp : Function.Injective p)
    (fin : ∀ R, {x | x ∈ G ∧ ‖p x‖ ≤ R}.Finite) (n : ℕ) :
    ∃ N, n ≤ N ∧ Summable ((G : Set A).indicator (fun x => ‖p x‖⁻¹ ^ N)) := by
  let Λ := (G.map p).toIntSubmodule
  have small (R : ℝ) : {x : Λ | ‖x‖ ≤ R}.Finite := by
    apply (((fin R).image p).preimage Subtype.val_injective.injOn).subset
    intro x hx
    obtain ⟨y,hy,e⟩ := x.property
    exact ⟨y,⟨hy,by rw [e]; exact hx⟩,e⟩
  have : DiscreteTopology Λ := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain rfl : x = y := (Set.mem_singleton_iff.mp hy).symm
    have u : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖+1 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [u, ((small (‖x‖+1)).sdiff (t:={x})).isClosed.isOpen_compl.mem_nhds
      (x:=x) (fun h => h.2 rfl)] with y hy h using by_contra fun ne => h ⟨hy.le,ne⟩
  obtain ⟨N,hN⟩ := exists_gt (max (Module.finrank ℤ Λ) n)
  refine ⟨N,(le_max_right ..).trans hN.le,summable_subtype_iff_indicator.mp ?_⟩
  let f : G → Λ := fun x => ⟨p x.val,x.val,x.property,rfl⟩
  have h := (ZLattice.summable_norm_pow_inv Λ N ((le_max_left ..).trans_lt hN)).comp_injective
    (show Function.Injective f from fun _ _ e =>
      Subtype.ext (hp (congrArg Subtype.val e)))
  refine h.congr fun x => ?_
  dsimp only [Function.comp]
  rw [show ‖f x‖ = ‖p x.val‖ by rfl]

lemma weight (n : ℕ) :
    ∃ N, n ≤ N ∧ Summable ({x : L | b.pen (Ade.diag x)}.indicator
      (fun x => ‖B.diag none x‖⁻¹ ^ N)) := by
  let G : AddSubgroup L :=
    { carrier := {x | b.pen (Ade.diag x)}
      zero_mem' := by
        intro p
        rw [map_zero,Ade.zero_apply,norm_zero]
        exact b.nonneg p
/- -/ add_mem' := by
        intro x y hx hy p
        rw [map_add,Ade.add_apply]
        exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx p) (hy p))
      neg_mem' := by
        intro x hx p
        rw [map_neg,Ade.neg_apply,norm_neg]
        exact hx p }
  refine weight_aux G (B.diag none).toAddMonoidHom (B.diag (K:=L) none).injective ?_ n
  intro R
  let r (u : Row) := u.elim R b.rail
  refine (Ade.finite_diag (K:=L) (Ade.compact_box
      (fun u => Metric.closedBall 0 (r u)) (fun _ => isCompact_closedBall ..)
      (cofinite_row.mpr (b.late.mono fun p e x hx => B.mem_int.mpr (by simpa [r,e] using hx))))).subset ?_
  rintro y ⟨hy,h⟩ u
  rw [Metric.mem_closedBall,dist_zero_right]
  cases u with
  | none => rw [Ade.diag_apply]; exact h
  | some p => exact hy p

end Fence
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Feather -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

open Auto GL2 MeasureTheory
open scoped ComplexOrder

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]


structure Feather (f : X → Ade L → ℂ) : Prop where
  cont : Continuous (Function.uncurry f)
  fin (s : Set X) (ks : IsCompact s) :
    ∃ b : Fence, ∀ t ∈ s, ∀ x, f t x ≠ 0 → b.pen x
  decay (s : Set X) (ks : IsCompact s) (n : ℕ) :
    ∃ C : ℝ, ∀ t ∈ s, ∀ x : Ade L, ‖x none‖ ^ n * ‖f t x‖ ≤ C

namespace Feather

variable {f : X → Ade L → ℂ} (h : Feather f)
include h

lemma comp {u : Y → X} (c : Continuous u) : Feather (fun t => f (u t)) where
  cont := h.cont.comp ((c.comp continuous_fst).prodMk continuous_snd)
  fin _ k := (h.fin _ (k.image c)).imp fun _ e t ht => e _ ⟨t,ht,rfl⟩
  decay _ k n := (h.decay _ (k.image c) n).imp fun _ e t ht => e _ ⟨t,ht,rfl⟩

lemma bounded (s : Set X) (k : IsCompact s) :
    ∃ C, ∀ t ∈ s, ∀ x, ‖f t x‖ ≤ C := by
  simpa using h.decay _ k 0

lemma scale {u : X → (Ade L)ˣ} (c : Continuous u) :
    Feather (fun t x => f t ((u t).val * x)) where
  cont := h.cont.comp (continuous_fst.prodMk
    ((Units.continuous_val.comp (c.comp continuous_fst)).mul continuous_snd))
  fin s k := by
    obtain ⟨b,e⟩ := h.fin s k
    obtain ⟨a,d⟩ := Fence.of_compact (k.image (f:=fun t => (u t)⁻¹.val) (by fun_prop))
    refine ⟨a.prod b, fun t ht x hx => ?_⟩
    simpa using a.pen_mul b (d _ ⟨t,ht,rfl⟩) (e t ht _ hx)
  decay s k n := by
    obtain ⟨C,e⟩ := h.decay s k n
    obtain ⟨D,d⟩ := k.exists_bound_of_continuousOn
      ((Ade.continuous_ap none).comp (Units.continuous_val.comp c.inv)).continuousOn
    refine ⟨D^n * C, fun t ht x => ?_⟩
    have l : ‖(u t)⁻¹.val none‖ ≤ D := d _ ht
    have pos := (norm_nonneg _).trans l
    have z : ‖x none‖ ≤ D * ‖((u t).val * x) none‖ := by
      conv_lhs => rw [show x = (u t)⁻¹.val * ((u t).val * x) by simp,Ade.mul_apply]
      exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))
    grw [z]
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (e t ht _) (pow_nonneg pos _)

lemma slide {u : X → Ade L} (c : Continuous u) :
    Feather (fun t x => f t (u t + x)) where
  cont := h.cont.comp (continuous_fst.prodMk ((c.comp continuous_fst).add continuous_snd))
  fin s k := by
    obtain ⟨b,e⟩ := h.fin s k
    obtain ⟨a,d⟩ := Fence.of_compact (k.image c)
    refine ⟨b.join a, fun t ht x hx => ?_⟩
    simpa using b.pen_sub a (e t ht _ hx) (d _ ⟨t,ht,rfl⟩)
  decay s k n := by
    obtain ⟨B,b⟩ := h.bounded s k
    obtain ⟨C,e⟩ := h.decay s k n
    obtain ⟨D,d⟩ := k.exists_bound_of_continuousOn ((Ade.continuous_ap none).comp c).continuousOn
    refine ⟨max ((2*D)^n * B) (2^n*C),fun t ht x => ?_⟩
    by_cases hx : ‖x none‖ ≤ 2*D
    · apply le_max_of_le_left
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) (b t ht _)
        (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hx) _)
    apply le_max_of_le_right
    have z : ‖x none‖ ≤ 2 * ‖(u t + x) none‖ := by
      have : ‖u t none‖ ≤ D := d t ht
      have m := norm_sub_le ((u t + x) none) (u t none)
      rw [← Ade.sub_apply,add_sub_cancel_left] at m
      linarith
    grw [z]
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (e t ht _) (by positivity)



lemma scaled (s : Set X) (k : IsCompact s) (n : ℕ) :
    ∃ b : L → ℝ, Summable b ∧ ∀ t ∈ s, ∀ a : L, a ≠ 0 →
      ∀ x : Ade L, ∀ r : ℝ, 1 ≤ r →
        (∀ p, x (some p) = (Ade.diag a) (some p)) →
        ‖x none‖ = r * ‖B.diag none a‖ →
        r^n * ‖f t x‖ ≤ b a := by
  obtain ⟨w,hw⟩ := h.fin s k
  obtain ⟨N,hN,d⟩ := w.weight (L:=L) n
  obtain ⟨C,e⟩ := h.decay s k N
  refine ⟨_,d.mul_right C, fun t ht a ha x r hr hf hx => ?_⟩
  by_cases p : w.pen (Ade.diag a)
  · rw [Set.indicator_of_mem (show a ∈ _ from p), inv_pow,le_inv_mul_iff₀]
    · grw [pow_le_pow_right₀ hr hN]
      rw [← mul_assoc, mul_comm _ (r ^ N), ← mul_pow, ← hx]
      exact e t ht x
    exact pow_pos (norm_pos_iff.mpr ((map_ne_zero _).mpr ha)) _
  have : f t x = 0 := by
    by_contra ne
    exact p fun u => by rw [← hf]; exact hw t ht x ne u
  rw [Set.indicator_of_notMem (show a ∉ _ from p),this,norm_zero,mul_zero,zero_mul]

lemma score : Score (fun a t => f t (Ade.diag a)) where
  cont _ := h.cont.comp (continuous_id'.prodMk continuous_const)
  dom s k := by
    obtain ⟨b,d,e⟩ := h.scaled s k 0
    obtain ⟨C,c⟩ := h.bounded s k
    refine ⟨Function.update b 0 C, ?_, fun a t ht => ?_⟩
    · apply d.congr_cofinite
      filter_upwards [eventually_cofinite_ne 0] with a ha
      rw [Function.update_of_ne ha]
    · by_cases ha : a = 0
      · rw [ha,Function.update_self]; exact c t ht _
      rw [Function.update_of_ne ha]
      simpa using e t ht a ha (Ade.diag a) 1 le_rfl (fun _ => rfl) (by simp)

lemma print (t : X) : Print (f t) :=
  ((h.comp (continuous_const (y:=t))).slide continuous_id').score

lemma scaled_sum (s : Set X) (k : IsCompact s) (n : ℕ) :
    ∃ C, ∀ t ∈ s, ∀ r : ℝ, 0 ≤ r →
      Real.exp r ^ n *
        ‖(∑' a, f t ((Ade.dial L r).val * Ade.diag a)) - f t 0‖ ≤ C := by
  obtain ⟨b,d,e⟩ := h.scaled s k n
  refine ⟨∑' a, ‖b a‖, fun t ht r hr => ?_⟩
  have summ : Summable (fun a => f t ((Ade.dial L r).val * Ade.diag a)) :=
    (h.scale (continuous_const (y:=Ade.dial L r))).score.summable t
  rw [summ.tsum_eq_add_tsum_ite 0,map_zero,mul_zero,add_sub_cancel_left]

  have z : Summable (fun a => if a = 0 then 0 else f t ((Ade.dial L r).val * Ade.diag a)) := by
    apply summ.congr_cofinite
    filter_upwards [eventually_cofinite_ne 0] with a ha
    exact (ite_eq_right ha).symm
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm z.norm) (by positivity)).trans ?_
  rw [← tsum_mul_left]
  refine (z.norm.mul_left _).tsum_le_tsum (fun a => ?_) d.norm
  split
  · simp
  next ne =>
    refine (e t ht a ne _ _ (Real.one_le_exp_iff.mpr hr) ?_ ?_).trans (le_abs_self _)
    · intro p
      rw [Ade.mul_apply]
      change Ade.post none _ (some p) * _ = _
      rw [Ade.post_apply_of_ne (by simp),one_mul]
    · rw [Ade.mul_apply,Ade.diag_apply]
      change ‖Ade.post none (algebraMap _ _ (Real.exp r)) none * _‖ = _
      rw [Ade.post_apply, ← Algebra.smul_def, norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]

end Feather
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Rush -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


omit [CFT.Post] in
private lemma ake (t : Duet K L) (r : Row) (x : Ade L) :
    ∃ v : Spot K r, ‖x r‖ ≤ ‖t.ear v x‖ := by
  obtain ⟨v,h⟩ := Finite.exists_max (fun v : Spot K r => ‖t.ear v x‖)
  refine ⟨v,B.norm_le_spots.mpr (fun w => ?_)⟩
  apply le_trans _ (h (w.under t.i))
  rw [show w.read (x r) = t.ear (w.under t.i) x ⟨w,rfl⟩ by rw [ear_apply]; rfl]
  exact norm_le_pi_norm ..

variable {S : Set (GL2 (Ade K))} (c : IsCompact S)
include c

private lemma last :
    ∀ᶠ p in cofinite, ∀ (v : Spot K (some p)), ∀ g ∈ S, ∀ x, b.packet g x ≠ 0 →
      b.line g x v.place = 1 ∧ ‖t.ear v x‖ ≤ 1 := by
  have h := (Ade.placeG K).compact_late c
  rw [Place.cofinite_iff,cofinite_row] at h
  filter_upwards [b.clean,h] with p hp h v g hg x hx
  have ne := b.line_ne hx v.place
  rw [hp.line v g (h v g hg)] at ne ⊢
  split at ne
  · rename_i l; exact ⟨ite_eq_left l,l⟩
  · exact (ne rfl).elim


private lemma span (v : Spot K (some p)) :
    ∃ C, IsCompact C ∧ ∀ g ∈ S, ∀ x, b.packet g x ≠ 0 → t.ear v x ∈ C := by
  obtain ⟨C,k,h⟩ := t.shawm_support v _ (b.radius_pos p)
    (c.image v.place.continuous_readG)
  exact ⟨C,k,fun g hg x hx => h _ ⟨g,hg,rfl⟩ _ (b.line_ne hx v.place)⟩

private lemma fence :
    ∃ d : Fence, ∀ g ∈ S, ∀ x, b.packet g x ≠ 0 → d.pen x := by
  suffices ∃ d : Fence, ∀ p (v : Spot K (some p)), ∀ g ∈ S, ∀ x, b.packet g x ≠ 0 →
      ‖t.ear v x‖ ≤ d.rail p by
    obtain ⟨d,h⟩ := this
    refine ⟨d,fun g hg x hx p => ?_⟩
    obtain ⟨v,l⟩ := ake t (some p) x
    exact l.trans (h p v g hg x hx)
  refine Fence.find_rail (fun p r => ∀ v : Spot K (some p), ∀ g ∈ S, ∀ x,
      b.packet g x ≠ 0 → ‖t.ear v x‖ ≤ r)
    ((b.last c).mono fun _ h v g hg x hx => (h v g hg x hx).2) (fun p => ?_)
  choose C k h using fun v : Spot K (some p) => b.span c v
  choose D l using fun v => (k v).exists_bound_of_continuousOn continuousOn_id
  obtain ⟨e,r⟩ := Finite.exists_max D
  exact ⟨max (D e) 0, le_max_right .., fun v g hg x hx =>
    le_max_of_le_left ((l v _ (h v g hg x hx)).trans (r v))⟩

private lemma rush (n : ℕ) (v : Place K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g ∈ S, ∀ x, b.packet g x ≠ 0 →
      ‖t.ear v.spot x‖ ^ n * ‖b.line g x v‖ ≤ D := by
  rcases v with ⟨_|p,w⟩
  · obtain ⟨D,pos,h⟩ := t.clarina_rapid w (b.tc w)
      (c.image w.place.continuous_readG) n
    exact ⟨D,pos.le,fun g hg x _ => h _ ⟨g,hg,rfl⟩ _⟩
  · obtain ⟨C,k,h⟩ := b.span c w
    obtain ⟨D,d⟩ := ((c.image w.place.continuous_readG).prod k).exists_bound_of_continuousOn
      (((continuous_snd.norm.pow n).mul (b.note w).cont.norm).continuousOn)
    exact ⟨max D 0, le_max_right .., fun g hg x hx => le_max_of_le_left
      ((le_abs_self _).trans (d (_,_) ⟨⟨g,hg,rfl⟩, h g hg x hx⟩))⟩

private lemma decay (n : ℕ) :
    ∃ D, ∀ g ∈ S, ∀ x : Ade L, ‖x none‖ ^ n * ‖b.packet g x‖ ≤ D := by
  choose D pos h using b.rush c
  let C v := max (D n v) (D 0 v)
  have m (v) : 0 ≤ C v := le_max_of_le_left (pos n v)
  have e : ∀ᶠ v : Place K in cofinite, v.row ≠ none ∧ ∀ g ∈ S, ∀ x, b.packet g x ≠ 0 →
      b.line g x v = 1 := by
    rw [Place.cofinite_iff,cofinite_row]
    filter_upwards [b.last c] with p hp v
    exact ⟨Option.some_ne_none _,fun g hg x hx => (hp v g hg x hx).1⟩
  obtain ⟨s,hs⟩ := (Flute.after_head e).exists
  refine ⟨∏ v ∈ s, C v, fun g hg x => ?_⟩
  by_cases hx : b.packet g x = 0
  · rw [hx,norm_zero,mul_zero]
    exact Finset.prod_nonneg (fun v _ => m v)
  rw [packet_def,Flute.to_head (fun v hv => (hs v hv).2 g hg x hx), norm_prod]
  obtain ⟨v,l⟩ := ake t none x
  have hv : v.place ∈ s := by_contra fun ne => (hs _ ne).1 rfl
  grw [l]
  rw [← s.mul_prod_erase _ hv, ← s.mul_prod_erase C hv, ← mul_assoc]
  refine mul_le_mul (le_max_of_le_left (h n v.place g hg x hx)) ?_
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (m _)
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => le_max_of_le_right ?_)
  simpa using h 0 w g hg x hx

omit c in
lemma feather : Feather b.packet :=
  ⟨b.cont_packet, fun _ => b.fence, fun _ => b.decay⟩

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Tempo -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)



def Hit (δ : (Ade K)ˣ) (h : (Ade L)ˣ) :=
  t.NAU h / δ ∈ Ade.diagU.range

lemma hit_prin (a : Kˣ) : t.Hit (Ade.diagU a) 1 := by
  rw [Hit,map_one,one_div]
  exact ⟨a⁻¹,map_inv ..⟩

lemma hit_norm (h : (Ade L)ˣ) : t.Hit (t.NAU h) h := by
  rw [Hit,div_self']
  exact Subgroup.one_mem _

def circle : Subgroup (Ade L)ˣ := Ade.diagU.range.comap t.NAU

lemma diag_circle (b : Lˣ) : Ade.diagU b ∈ t.circle :=
  ⟨t.NU b, Units.ext (Ade.normMap_diag t.i b).symm⟩

abbrev host : Lˣ →* t.circle := Ade.diagU.codRestrict t.circle (t.diag_circle)

lemma hit_circle (u : t.circle) : t.Hit 1 u := by
  rw [Hit,div_one]
  exact u.property

lemma closed_circle : IsClosed (t.circle : Set (Ade L)ˣ) := by
  have hc : IsClosed (Set.range (Ade.diagU (K:=K))) := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨s,k,n⟩ := exists_compact_mem_nhds x
    have fin := (Ade.finite_diagU k).image Ade.diagU
    rw [Set.image_preimage_eq_inter_range] at fin
    filter_upwards [n,fin.isClosed.isOpen_compl.mem_nhds (x:=x) (fun e => hx e.2)]
      with y hy h using fun m => h ⟨hy,m⟩
  exact hc.preimage (Units.continuous_map (Ade.continuous_normMap t.i))

instance : LocallyCompactSpace t.circle := (t.closed_circle).locallyCompactSpace

def Round (f : t.circle → ℂ) : Prop :=
  ∀ x b, f (x * t.host b) = f x

def beat : Amp t.circle := Classical.epsilon fun A => A.Halo t.Round

variable {t} {δ ε : (Ade K)ˣ} {h k : (Ade L)ˣ}

lemma Hit.mul (a : t.Hit δ h) (b : t.Hit ε k) : t.Hit (δ * ε) (h * k) := by
  rw [Hit,map_mul,← div_mul_div_comm]
  exact Subgroup.mul_mem _ a b

lemma Hit.inv (a : t.Hit δ h) : t.Hit δ⁻¹ h⁻¹ := by
  rw [Hit,map_inv,show (t.NAU h)⁻¹ / δ⁻¹ = (t.NAU h / δ)⁻¹ by simp [div_eq_mul_inv,mul_comm]]
  exact Subgroup.inv_mem _ a

lemma Hit.mass (a : t.Hit δ h) : Ade.mass h = Ade.mass δ := by
  obtain ⟨x,hx⟩ := a
  have e := Ade.mass_diag x
  rw [hx,Ade.mass_div] at e
  rw [← Ade.normMap_mass t.i]
  exact (div_eq_one_iff_eq (Ade.mass_pos δ).ne').mp e

lemma Hit.right (a : t.Hit δ h) (u : t.circle) : t.Hit δ (h*u.val) := by
  simpa only [mul_one] using a.mul (t.hit_circle u)

lemma Hit.together (a : t.Hit δ h) (b : t.Hit δ k) : ∃ u : t.circle, k = h*u.val := by
  have := a.inv.mul b
  rw [inv_mul_cancel, Hit, div_one] at this
  exact ⟨⟨_,this⟩,(mul_inv_cancel_left h k).symm⟩

lemma Hit.exists_mul_iff (a : t.Hit ε k) (δ : (Ade K)ˣ) :
    (∃ h, t.Hit (δ * ε) h) ↔ (∃ h, t.Hit δ h) := by
  constructor
  · rintro ⟨h,b⟩
    have := b.mul a.inv
    rw [mul_inv_cancel_right] at this
    exact ⟨_,this⟩
  rintro ⟨h,b⟩
  exact ⟨_,b.mul a⟩

variable (t)

lemma halo : t.beat.Halo t.Round := by
  apply Classical.epsilon_spec (p:=fun A : Amp t.circle => A.Halo t.Round)
  obtain ⟨s,c,e⟩ := Ade.cocompactU L one_pos 1
  have k := t.closed_circle.isClosedEmbedding_subtypeVal.isCompact_preimage c
  refine Amp.exists_halo _ k fun x => ?_
  obtain ⟨b,p⟩ := e x ((t.hit_circle x).mass.symm ▸ (by simp))
  refine ⟨x * t.host b,p, fun f h z => ?_⟩
  rw [← mul_assoc,h]

lemma lift_hits {S : Set (Ade K)ˣ} (kS : IsCompact S) :
    ∃ T : Set (Ade L)ˣ, IsCompact T ∧
      ∀ δ ∈ S, (∃ h, t.Hit δ h) → ∃ h ∈ T, t.Hit δ h := by
  have k := kS.insert (1 : (Ade K)ˣ)
  have n : (insert 1 S).Nonempty := Set.insert_nonempty _ _
  obtain ⟨a,-,l⟩ := k.exists_isMinOn n Ade.continuous_mass.continuousOn
  obtain ⟨b,-,u⟩ := k.exists_isMaxOn n Ade.continuous_mass.continuousOn
  obtain ⟨T,kT,e⟩ := Ade.cocompactU L (Ade.mass_pos a) (Ade.mass b)
  refine ⟨_,kT,?_⟩
  rintro δ d ⟨h,m⟩
  obtain ⟨c,g⟩ := e h (by rw [m.mass]; exact ⟨l (Or.inr d),u (Or.inr d)⟩)
  exact ⟨_,g,m.right (t.host c)⟩

def pickup (δ : (Ade K)ˣ) (f : (Ade L)ˣ → ℂ) : ℂ :=
  if m : ∃ h, t.Hit δ h then
    t.beat (fun u => f (m.choose * u.val))
  else 0

lemma pickup_miss (ne : ¬ ∃ h, t.Hit δ h) (f : (Ade L)ˣ → ℂ) :
    t.pickup δ f = 0 := dite_eq_right ne

lemma pickup_hit {f : (Ade L)ˣ → ℂ} (c : Continuous f)
    (inv : ∀ h b, f (h * Ade.diagU b) = f h) (m : t.Hit δ h) :
    t.pickup δ f = t.beat (fun u => f (h * u.val)) := by
  have e : ∃ h, t.Hit δ h := ⟨_,m⟩
  obtain ⟨v,hv⟩ := m.together e.choose_spec
  rw [pickup,dite_eq_left e,hv]
  simp only [mul_assoc]
  apply t.halo.shift (f:=fun u => f (h * u.val))
  · exact c.comp (continuous_const.mul continuous_subtype_val)
  intro u b
  change f (h * (u.val * Ade.diagU b)) = _
  rw [← mul_assoc,inv]

lemma continuous_pickup [CFT.Global] {X : Type} [TopologicalSpace X]
    {f : X → (Ade L)ˣ → ℂ} {vol : X → (Ade K)ˣ}
    (cf : Continuous (Function.uncurry f))
    (inv : ∀ x h b, f x (h * Ade.diagU b) = f x h)
    (cv : Continuous vol) :
    Continuous (fun x => t.pickup (vol x) (f x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have localLift (U : Set (Ade L)ˣ) (n : U ∈ 𝓝 1) :
      ∀ᶠ y in 𝓝 x, ∃ v ∈ U, vol y = vol x * t.NAU v := by
    have h : Tendsto (fun y => (vol x)⁻¹ * vol y) (𝓝 x) (𝓝 (t.NAU 1)) := by
      simpa using (show Continuous (fun y => (vol x)⁻¹ * vol y) from continuous_const.mul cv).tendsto x
    filter_upwards [h ((CFT.Global.isOpenMap t.toFlight).image_mem_nhds n)]
    rintro y ⟨v,hv,e⟩
    exact ⟨v,hv,by rw [e,mul_inv_cancel_left]⟩
  intro S hS
  change S ∈ 𝓝 (t.pickup (vol x) (f x)) at hS
  change ∀ᶠ y in 𝓝 x, t.pickup (vol y) (f y) ∈ S
  by_cases m : ∃ h, t.Hit (vol x) h
  swap
  · rw [t.pickup_miss m] at hS
    filter_upwards [localLift _ univ_mem]
    rintro y ⟨v,-,e⟩
    rw [e, t.pickup_miss (mt ((t.hit_norm v).exists_mul_iff (vol x)).mp m)]
    exact mem_of_mem_nhds hS
  obtain ⟨h,m⟩ := m
  have form y v (e : vol y = vol x * t.NAU v) :
      t.pickup (vol y) (f y) = t.beat (fun u => f y (h * v * u.val)) :=
    t.pickup_hit (cf.comp (continuous_const.prodMk continuous_id')) (inv y)
      (e.symm ▸ m.mul (t.hit_norm v))
  have c : Continuous (fun p : X × (Ade L)ˣ => t.beat (fun u => f p.1 (h * p.2 * u.val))) :=
    t.beat.continuous (cf.comp
      (show Continuous (fun q : (X × (Ade L)ˣ) × t.circle =>
        (q.1.1, h * q.1.2 * q.2.val)) by fun_prop))
  rw [form x 1 (by simp)] at hS
  have n := (c.tendsto (x,1)) hS
  rw [nhds_prod_eq] at n
  obtain ⟨_,n₁,_,n₂,p⟩ := mem_prod_iff.mp n
  filter_upwards [n₁,localLift _ n₂]
  rintro y hy ⟨v,hv,e⟩
  rw [form y v e]
  exact @p (y,v) ⟨hy,hv⟩

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Theme -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)


def gain : (Ade L)ˣ →* ℂ where
  toFun h := Real.sqrt (Ade.mass h) * b.χ h
  map_one' := by simp
  map_mul' x y := by
    rw [Ade.mass_mul,Real.sqrt_mul (Ade.mass_pos _).le,map_mul,Complex.ofReal_mul]
    ring

lemma gain_def (h : (Ade L)ˣ) : b.gain h = Real.sqrt (Ade.mass h) * b.χ h := by rfl

lemma continuous_gain : Continuous b.gain :=
  (Complex.continuous_ofReal.comp Ade.continuous_mass.sqrt).mul b.cont

lemma gain_prin (a : Lˣ) : b.gain (Ade.diagU a) = 1 := by
  simp [gain_def,Ade.mass_diag,b.prin]

lemma gain_ne (h : (Ade L)ˣ) : b.gain h ≠ 0 :=
  ((Group.isUnit _).map b.gain).ne_zero

variable [CFT.Post]


def string (g : GL2 (Ade K)) (h : (Ade L)ˣ) (x : L) :=
  b.gain h * b.packet g (h.val * Ade.diag x)

lemma string_def (g : GL2 (Ade K)) (h : (Ade L)ˣ) (x : L) :
    b.string g h x = b.gain h * b.packet g (h.val * Ade.diag x) := by rfl

def harp (g : GL2 (Ade K)) (h : (Ade L)ˣ) :=
  ∑' x, b.string g h x

lemma harp_def (g : GL2 (Ade K)) (h : (Ade L)ˣ) :
    b.harp g h = ∑' x, b.string g h x := by rfl


lemma score {X : Type} [TopologicalSpace X] {g : X → GL2 (Ade K)} {h : X → (Ade L)ˣ}
    (cg : Continuous g) (ch : Continuous h) :
    Score (fun x z => b.string (g z) (h z) x) :=
  ((b.feather.comp cg).scale ch).score.mul (b.continuous_gain.comp ch)

lemma summable_string (g : GL2 (Ade K)) (h : (Ade L)ˣ) :
    Summable (b.string g h) :=
  (b.score continuous_fst continuous_snd).summable (g,h)

lemma cont_harp : Continuous (Function.uncurry b.harp) :=
  (b.score continuous_fst continuous_snd).continuous

lemma continuous_harp {X : Type} [TopologicalSpace X]
    {g : X → GL2 (Ade K)} {h : X → (Ade L)ˣ} (cg : Continuous g) (ch : Continuous h) :
    Continuous fun z => b.harp (g z) (h z) :=
  continuous_def.mpr fun U hU => (cg.prodMk ch).isOpen_preimage _ (b.cont_harp.isOpen_preimage U hU)

lemma harp_prin (g : GL2 (Ade K)) (h : (Ade L)ˣ) (a : Lˣ) :
    b.harp g (h * Ade.diagU a) = b.harp g h := by
  rw [harp_def,harp_def,← (Equiv.mulLeft₀ a.val a.ne_zero).tsum_eq (b.string g h)]
  refine tsum_congr fun x => ?_
  rw [string_def,string_def,map_mul,gain_prin,mul_one]
  change _ = _ * b.packet g (h.val * Ade.diag (a.val * x))
  rw [map_mul,← mul_assoc]
  rfl


def theta (g : GL2 (Ade K)) :=
  t.pickup (det g) (b.harp g)

variable {g : GL2 (Ade K)} {h : (Ade L)ˣ}

lemma continuous_theta [CFT.Global] : Continuous b.theta :=
  t.continuous_pickup b.cont_harp b.harp_prin GL2.continuous_det

lemma hit (m : t.Hit (det g) h) :
    b.theta g = t.beat (fun u => b.harp g (h * u.val)) :=
  t.pickup_hit (b.continuous_harp continuous_const continuous_id') (b.harp_prin g) m

lemma miss (n : ¬ ∃ h, t.Hit (det g) h) : b.theta g = 0 :=
  t.pickup_miss n _

lemma together {j : GL2 (Ade K)} {ε : (Ade K)ˣ} {u : (Ade L)ˣ}
    (d : det j = det g * ε) (m : t.Hit ε u)
    (H : ∀ h, t.Hit (det g) h → b.harp j (u * h) = b.harp g h) :
    b.theta j = b.theta g := by
  by_cases e : ∃ h, t.Hit (det g) h
  · obtain ⟨h,n⟩ := e
    rw [b.hit n,b.hit (d.symm ▸ n.mul m),mul_comm h u]
    refine congrArg t.beat (funext fun z => ?_)
    rw [mul_assoc,H _ (n.right z)]
  · rw [b.miss e,b.miss]
    rwa [d,m.exists_mul_iff]

lemma together_det {j : GL2 (Ade K)} (d : det j = det g)
    (H : ∀ h, t.Hit (det g) h → b.harp j h = b.harp g h) :
    b.theta j = b.theta g :=
  b.together (by rw [d,map_one,mul_one]) (t.hit_norm 1) (by simpa)

lemma together_packet {j : GL2 (Ade K)} {u : (Ade L)ˣ}
    (d : det j = det g * t.NAU u)
    (H : ∀ x, b.gain u * b.packet j (u.val * x) = b.packet g x) :
    b.theta j = b.theta g := by
  refine b.together d (t.hit_norm u) (fun h _ => ?_)
  rw [harp_def,harp_def]
  refine tsum_congr fun x => ?_
  rw [string_def,string_def,map_mul,Units.val_mul,mul_assoc u.val,← H]
  ring

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Stile -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}


namespace Theta.Duet

open MeasureTheory

variable {t : Duet K L}

private lemma Note.zero_lower {v : Spot K r} (n : t.Note v)
    (g : GL2 v.F) (s : v.F) (u : t.J v) :
    (∫ x, Ade.ψ (t.send v (x*u)) *
       (n.play (lower s * g) x - v.ψ (s * (- (det g : v.F) * t.q v u)) * n.play g x)
       ∂(t.breath v)) = 0 := by
  let y := t.ι v (- (det g : v.F)) * t.bar v u
  have e x : Ade.ψ (t.send v (x*u)) = t.ping v (det g) y x := by
    have z := t.ψ_cross_slot v x (t.bar v u)
    rw [bar_bar] at z
    rw [← z,ping_comm,ping_def]
    unfold y
    rw [cross_right,neg_mul,neg_neg,mul_div_cancel_left₀ _ (det g).ne_zero]
  set c := v.ψ (s * (- (det g : v.F) * t.q v u))
  simp_rw [e, mul_sub,mul_left_comm _ c]
  have i k : Integrable (fun x => t.ping v (det g) y x * n.play k x) (t.breath v) :=
    (n.integrable k).mono
      (((t.continuous_ping v _ continuous_const continuous_id').mul
        (n.continuous_play continuous_const continuous_id')).aestronglyMeasurable)
      (.of_forall (fun _ => by simp [norm_ping]))
  rw [integral_sub (i _) ((i g).const_mul _),integral_const_mul,
      ← whirl_def,← whirl_def,n.play_lower, sub_eq_zero]
  have m : t.q v (t.bar v u) = t.q v u := by
    apply t.ι_inj v
    rw [ι_q,ι_q,bar_bar,mul_comm]
  have p : -s * t.q v y / (det g : v.F) = s * (- (det g : v.F) * t.q v u) := by
    rw [map_mul,q_ι,m]
    apply (div_eq_iff (det g).ne_zero).mpr
    ring
  rw [p]

namespace Baton

variable (b : t.Baton)
variable [CFT.Post]
variable (g : GL2 (Ade K)) (h : (Ade L)ˣ)

def lull (x : Ade L) := b.packet g (h.val * x)

lemma print : Print (b.lull g h) :=
  (b.feather.scale (continuous_const (y:=h))).print g

lemma harp_leaf :
    b.harp g h = b.gain h * leaf (b.lull g h) 0 := by
  rw [harp_def,leaf,← tsum_mul_left]
  exact tsum_congr fun _ => by rw [string_def,zero_add,lull]

private lemma factor (v : Spot K r) (s : v.F) (X : Ade L) (y : t.J v) :
    b.packet (lower (v.place.send s) * g) (X + t.send v y) =
      b.rest v g X * (b.note v).play (lower s * v.place.readG g) (t.ear v X + y) := by
  rw [b.packet_at v,map_add,ear_send,map_mul,map_lower,Place.read_send]
  congr 1
  refine b.rest_congr v fun w hw => ?_
  rw [map_add,t.ear_send_ne (v':=w.spot) hw,map_mul,map_lower,Place.read_send_of_ne hw]
  simp


lemma pitch_slot (a : L) (v : Spot K r) (s : v.F) :
    pitch (b.lull (lower (v.place.send s) * g) h) a =
      v.ψ (s * v.place.read (-(det g).val * t.NA (Ade.diag a * h⁻¹.val))) *
        pitch (b.lull g h) a := by
  set c := v.ψ _
  let n := b.note v
  let k := v.place.readG g
  let j x := n.play (lower s * k) x - c * n.play k x
  have cc l := n.continuous_play (continuous_const (y:=l)) continuous_id'
  rw [← (b.print g h).pitch_const_mul,← sub_eq_zero, ← (b.print _ h).pitch_sub
      ((b.print g h).const_mul c)]
  let τ : t.J v →+ Ade L :=
    { toFun := fun y => h⁻¹.val * t.send v y
      map_zero' := by simp
      map_add' := fun _ _ => by rw [map_add,mul_add] }
  have e x y : h.val * (x + τ y) = h.val * x + t.send v y := by
    simp [τ,mul_add]
  refine ((b.print _ h).sub ((b.print g h).const_mul c)).mute_pitch (j:=j) a τ
    (continuous_const.mul (t.continuous_send v))
    (z:=fun x => t.ear v (h.val*x))
    ((t.continuous_ear v).comp (continuous_const.mul continuous_id'))
    (fun x y => by rw [e,map_add,ear_send])
    ((cc _).sub (continuous_const.mul (cc _)))
    ((n.integrable _).sub ((n.integrable _).const_mul _)) ?_ ?_
  · let u := Ade.diag a * h⁻¹.val
    have m y : Ade.diag a * τ y = t.send v (y * t.ear v u) := by
      change _ * (_ * t.send v y) = _
      rw [← mul_assoc,mul_comm,t.send_mul]
    have cval : c = v.ψ (s * (- (det k : v.F) * t.q v (t.ear v u))) := by
      unfold c k
      rw [q_ear,det_map,map_mul v.place.read,map_neg]
      rfl
    simp_rw [m,j,cval]
    exact n.zero_lower ..
  · intro x
    refine ⟨b.rest v g (h.val * x), fun y => ?_⟩
    have f := b.factor g v 0 (h.val * x) y
    rw [map_zero,lower_zero,lower_zero,one_mul,one_mul] at f
    unfold lull
    rw [e,b.factor,f,mul_left_comm c, ← mul_sub]

end Baton
end Theta.Duet
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Resolve -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


lemma continuous_pitch (h : (Ade L)ˣ) (a : L) :
    Continuous fun g => pitch (b.lull g h) a := by
  simp_rw [pitch_def]
  refine (holoMean L).continuous (F:=fun g x =>
    Ade.ψ (Ade.diag a * x) * leaf (b.lull g h) x) ?_
  refine (Ade.continuous_ψ.comp (continuous_const.mul continuous_snd)).mul ?_
  exact (((b.feather.scale (continuous_const (y:=h))).comp
    continuous_fst).slide continuous_snd).score.continuous

omit [CFT.Post] in
private lemma spot_mul (v : Place K) (x : v.F) (y : Ade K) :
    v.send x * y = v.send (x * v.read y) := by
  refine Ade.ext_place fun w => ?_
  rw [map_mul]
  by_cases h : w = v
  · subst w
    rw [Place.read_send,Place.read_send]
  rw [Place.read_send_of_ne h,Place.read_send_of_ne h,zero_mul]

open Multiplicative in
lemma pitch_lower (h : (Ade L)ˣ) (a : L) (s : Ade K) (g : GL2 (Ade K)) :
    pitch (b.lull (lower s * g) h) a =
      Ade.ψ (s * (-(det g).val * t.NA (Ade.diag a * h⁻¹.val))) *
        pitch (b.lull g h) a := by
  let c (g : GL2 (Ade K)) := -(det g).val * t.NA (Ade.diag a * h⁻¹.val)
  let F g := pitch (b.lull g h) a
  refine (Ade.placeA K).induct
    (P:=fun x => ∀ j, F (lower x.toAdd * j) = Ade.ψ (x.toAdd * c j) * F j)
    ?_ ?_ ?_ ?_ (ofAdd s) g
  · simp
  · intro v x j
    change _ = Ade.ψ (v.send x.toAdd * _) * _
    rw [spot_mul,Place.ψ_send]
    exact b.pitch_slot j h a v.spot x.toAdd
  · intro x y hx hy j
    have cc : c (lower y.toAdd * j) = c j := by simp [c]
    rw [toAdd_mul,lower_add,mul_assoc,hx,hy,cc,add_mul,AddChar.map_add_eq_mul,mul_assoc]
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun j => ?_
    have v : Continuous (fun x : Multiplicative (Ade K) => x.toAdd) := continuous_id'
    exact isClosed_eq
      ((b.continuous_pitch h a).comp ((continuous_lower.comp v).mul continuous_const))
      ((Ade.continuous_ψ.comp (v.mul continuous_const)).mul continuous_const)

end Theta.Duet.Baton

namespace Theta.Duet

variable {t : Duet K L}


def frequency (t : Duet K L) (δ : (Ade K)ˣ) (h : (Ade L)ˣ) (x : L) :=
  t.NA (h.val * Ade.diag x) * δ⁻¹.val

variable {δ : (Ade K)ˣ} {h : (Ade L)ˣ}

lemma Hit.frequency (m : t.Hit δ h) (x : L) :
    ∃ c, t.frequency δ h x = Ade.diag c := by
  obtain ⟨a,e⟩ := m
  refine ⟨normMap t.i x * a.val, ?_⟩
  rw [Duet.frequency,map_mul,mul_comm (t.NA _),mul_assoc,map_mul Ade.diag,
    ← Ade.normMap_diag]
  change _ = _ * (Ade.diagU a).val
  rw [e,div_eq_mul_inv]
  rfl

lemma frequency_zero (x : L) : t.frequency δ h x = 0 ↔ x = 0 := by
  constructor
  · intro e
    by_contra n
    let u := h * Ade.diagU (Units.mk0 x n)
    exact (t.NAU u * δ⁻¹).ne_zero e
  · rintro rfl
    rw [frequency,map_zero,mul_zero]
    suffices t.NA 0 = 0 by rw [this,zero_mul]
    apply Ade.ext_place
    intro w
    rw [map_zero w.read,show w = w.spot.place by rfl, ← q_ear, map_zero,q_zero]


namespace Baton

variable (b : t.Baton)
variable [CFT.Post]

lemma string_up (g : GL2 (Ade K)) (h : (Ade L)ˣ) (x : L) (s : Ade K) :
    b.string (upper s * g) h x = Ade.ψ (s * t.frequency (det g) h x) * b.string g h x := by
  rw [frequency,string_def,string_def,b.packet_upper,mul_left_comm]

variable (g : GL2 (Ade K))

lemma up (s : K) : b.theta (upper (Ade.diag s) * g) = b.theta g := by
  refine b.together_det (by simp) fun h m => ?_
  rw [harp_def,harp_def]
  refine tsum_congr fun x => ?_
  obtain ⟨c,e⟩ := m.frequency x
  rw [string_up,e,← map_mul,Ade.ψ_diag,one_mul]

lemma down (s : K) : b.theta (lower (Ade.diag s) * g) = b.theta g := by
  refine b.together_det (by simp) fun h m => ?_
  rw [harp_leaf,harp_leaf]
  rw [(b.print _ h).leaf_eq (b.print g h)]
  intro a
  obtain ⟨c,e⟩ := m.inv.frequency a
  rw [frequency, inv_inv,mul_comm _ (Ade.diag a),mul_comm _ (det g).val] at e
  rw [pitch_lower,neg_mul,e,← map_neg,← map_mul,Ade.ψ_diag,one_mul]

lemma diag (a : Kˣ) : b.theta (diagA (Ade.diagU a) * g) = b.theta g := by
  refine b.together (by simp [mul_comm]) (t.hit_prin a) fun h _ => ?_
  rw [one_mul,harp_def,harp_def]
  exact tsum_congr fun _ => by rw [string_def,string_def,packet_diagA]

lemma rational (x : GL2 K) (g : GL2 (Ade K)) :
    b.theta (map Ade.diag x * g) = b.theta g := by
  refine GL.induct (P:=fun x => ∀ g, b.theta (map Ade.diag x * g) = b.theta g)
    ?_ ?_ ?_ ?_ x g
  · intro z j
    rw [map_diagA]
    exact b.diag j z
  · intro s j
    rw [map_upper,b.up]
  · intro j
    rw [GL.turn_factor,map_mul,map_mul,map_upper,map_lower,
      mul_assoc,mul_assoc,b.up,b.down,b.up]
  · intro a c ha hc j
    rw [map_mul,mul_assoc,ha,hc]

end Baton
end Theta.Duet
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Opening -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


omit [CFT.Post] in
private lemma orth (a : K) :
    holoMean K (fun x => Ade.ψ (x * Ade.diag a)) = if Ade.diag a = 0 then 1 else 0 := by
  split
  next e => simp [e,holoMean_const]
  next ne =>
    let f x := Ade.ψ (x * Ade.diag a)
    have c : Continuous f :=
      Ade.continuous_ψ.comp (continuous_id'.mul continuous_const)
    have p : HoloPeriodic f := fun b x => by
      unfold f
      rw [add_mul,AddChar.map_add_eq_mul,← map_mul Ade.diag,Ade.ψ_diag,one_mul]
    by_contra h
    refine ne (Ade.zero_of_ψ _ (fun y => ?_))
    apply mul_right_cancel₀ (show holoMean K f ≠ 0 from h)
    rw [one_mul,mul_comm (Ade.diag a),← (holoMean K).eval_left _ c,
        ← holoMean_shift c p y]
    congr 1; funext x
    unfold f
    rw [add_mul,AddChar.map_add_eq_mul]

private def curl (a : K) (g : GL2 (Ade K)) (h : (Ade L)ˣ) :=
  holoMean K (fun x => Ade.ψ (x * - Ade.diag a) * b.harp (upper x * g) h)

private lemma cont_curl (a : K) (g : GL2 (Ade K)) :
    Continuous (b.curl a g) :=
  (holoMean K).continuous (F:=fun h x => Ade.ψ (x * - Ade.diag a) * b.harp (upper x * g) h)
    ((Ade.continuous_ψ.comp (continuous_snd.mul continuous_const)).mul
      (b.continuous_harp ((GL2.continuous_upper.comp continuous_snd).mul continuous_const) continuous_fst))

variable {g : GL2 (Ade K)} {h : (Ade L)ˣ}

private lemma turn (a : K) (m : t.Hit (det g) h) :
    holoMean K (fun x => Ade.ψ (x * - Ade.diag a) * b.theta (upper x * g)) =
      t.beat (fun u => b.curl a g (h*u.val)) := by
  unfold curl
  rw [← (holoMean K).swap t.beat (F:=fun x u =>
    Ade.ψ (x * - Ade.diag a) * b.harp (upper x * g) (h*u.val))]
  · refine congrArg (holoMean K) (funext fun x => ?_)
    have e : t.Hit (det (upper x * g)) h := by simpa
    rw [b.hit e,t.beat.eval_left]
    exact b.continuous_harp continuous_const (continuous_const.mul continuous_subtype_val)
  · exact (Ade.continuous_ψ.comp (continuous_fst.mul continuous_const)).mul
      (b.continuous_harp ((GL2.continuous_upper.comp continuous_fst).mul continuous_const)
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))

private lemma curl_sum (a : K) (m : t.Hit (det g) h) :
    b.curl a g h = ∑' y,
      if t.frequency (det g) h y = Ade.diag a then b.string g h y else 0 := by
  unfold curl
  simp_rw [harp_def,← tsum_mul_left]
  have c : Continuous (fun x => Ade.ψ (x * - Ade.diag a)) :=
    Ade.continuous_ψ.comp (continuous_id.mul continuous_const)
  rw [((b.score (g:=fun x => upper x * g) (GL2.continuous_upper.mul continuous_const)
    (continuous_const (y:=h))).mul c).eval]
  refine tsum_congr fun y => ?_
  obtain ⟨z,e⟩ := m.frequency y
  simp_rw [string_up,e,← mul_assoc,← AddChar.map_add_eq_mul,
    ← mul_add,← map_neg,← map_add]
  rw [Amp.eval_right,orth]
  · rw [map_add,map_neg,neg_add_eq_zero]
    split
    next eq => rw [ite_eq_left eq.symm,one_mul]
    next ne => rw [ite_eq_right (Ne.symm ne),zero_mul]
  · exact Ade.continuous_ψ.comp (continuous_id.mul continuous_const)

omit [CFT.Post] in
private lemma beat_gain :
    t.beat (fun u => b.gain u.val) = 0 := by
  let f (u : t.circle) := b.gain u.val
  have c : Continuous f := b.continuous_gain.comp continuous_subtype_val
  have d : t.Round f := fun u a => by
    change b.gain (u.val * Ade.diagU a) = _
    rw [map_mul,gain_prin,mul_one]
  obtain ⟨x,hx,ne⟩ := b.nt
  have m : x ∈ t.circle := by
    change t.NAU x ∈ Ade.diagU.range
    rw [hx]
    exact one_mem _
  let u : t.circle := ⟨x,m⟩
  have e : b.gain u.val = b.χ x := by simp [gain_def,(t.hit_circle u).mass,u]
  change t.beat f = 0
  by_contra z
  apply ne
  apply mul_right_cancel₀ z
  rw [← e, ← t.beat.eval_left _ c, one_mul,← t.halo.shift c d u]
  refine congrArg t.beat (funext fun v => ?_)
  exact (map_mul b.gain u.val v.val).symm

lemma beat_string_zero (g : GL2 (Ade K)) (h : (Ade L)ˣ) :
    t.beat (fun u => b.string g (h*u.val) 0) = 0 := by
  simp only [string_def,map_mul,map_zero,mul_zero]
  rw [t.beat.eval_right,t.beat.eval_left,b.beat_gain,mul_zero,zero_mul]
  · exact b.continuous_gain.comp continuous_subtype_val
  · exact continuous_const.mul (b.continuous_gain.comp continuous_subtype_val)


lemma cusp : Cuspidal b.theta := by
  intro g
  by_cases e : ∃ h, t.Hit (det g) h
  · obtain ⟨h,m⟩ := e
    have c (u : t.circle) : b.curl 0 g (h*u.val) = b.string g (h*u.val) 0 := by
      rw [b.curl_sum 0 (m.right u)]
      simp [frequency_zero]
    simpa [c,b.beat_string_zero] using b.turn 0 m
  · have z x : b.theta (upper x * g) = 0 := b.miss (by simpa using e)
    simp [z]

private lemma curl_one (u : t.circle) :
    b.curl 1 1 u.val = ∑' y : L,
      if t.NA (u.val.val * Ade.diag y) = 1 then b.string 1 u.val y else 0 := by
  simpa [frequency] using b.curl_sum 1 (g:=1) (by simpa using t.hit_circle u)

private lemma string_nonneg (u : t.circle) (y : L)
    (e : t.NA (u.val.val * Ade.diag y) = 1) : 0 ≤ b.string 1 u.val y := by
  have ne : y ≠ 0 := by
    intro z
    have h := (frequency_zero (t:=t) (h:=u.val) (δ:=1) y).mpr z
    simp [frequency,e] at h
  let a := Units.mk0 y ne
  let v := u.val * Ade.diagU a
  have n : t.NAU v = 1 := Units.ext e
  rw [string_def,gain_def,(t.hit_circle u).mass]
  by_cases h : b.packet 1 v.val = 0
  · change 0 ≤ _ * b.packet 1 v.val
    rw [h,mul_zero]

  have z : b.χ u.val = 1 := by
    simpa [v,b.prin] using b.χ_packet v n h
  simpa [z] using b.packet_nonneg (u.val.val * Ade.diag y)

private lemma curl_nonneg (u : t.circle) : 0 ≤ b.curl 1 1 u.val := by
  rw [b.curl_one u]
  refine tsum_nonneg fun y => ?_
  split
  next e => exact b.string_nonneg u y e
  exact le_rfl

private lemma curl_pos : 0 < b.curl 1 1 1 := by
  rw [show 1 = (1 : t.circle).val by rfl,b.curl_one]
  let S := {y : L | t.NA ((1 : t.circle).val.val * Ade.diag y) = 1}
  have s := (b.summable_string 1 (1 : t.circle).val).indicator S
  apply s.tsum_pos
  · intro y
    rw [Set.indicator_apply]
    split
    next e => exact b.string_nonneg 1 y e
    exact le_rfl
  · rw [Set.indicator_of_mem (a:=1) (show 1 ∈ S from by simp [S])]
    simpa [string_def] using b.packet_pos

lemma nonzero : b.theta ≠ 0 := by
  have r : t.Round (fun u => b.curl 1 1 u.val) := by
    intro u a
    change b.curl _ _ _ = b.curl _ _ _
    unfold curl
    refine congrArg (holoMean K) (funext fun x => ?_)
    exact congrArg (Ade.ψ (x * -Ade.diag 1) * ·) (b.harp_prin _ u.val a)
  have p := t.halo.pos ((b.cont_curl 1 1).comp continuous_subtype_val)
    r (fun u => (b.curl_nonneg u).1) ⟨1,b.curl_pos.1⟩
  intro h
  have m : t.Hit (det 1) 1 := by simpa using t.hit_norm 1
  have e : t.beat (fun u => b.curl 1 1 u.val) = 0 := by
    simpa [h] using (b.turn 1 m).symm
  simp [Function.comp_def,e] at p

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Reply -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}


namespace Spot
open IsUltrametricDist

lemma reply (v : Spot K (some p)) (gp : Good K p) {x : v.F} (hx : ‖x‖ ≤ 1) :
    ∑ s ∈ v.reps, v.ψ (x / v.pi.val * s) = if ‖x‖ < 1 then (v.size : ℂ) else 0 := by
  have t : ‖x‖ < 1 ↔ ∀ y, ‖y‖ ≤ 1 → v.ψ (x / v.pi.val * y) = 1 := by
    rw [gp.conductor, gp.bound,norm_div,Spot.coe_pi,div_le_one v.norm_p_pos]
  split
  next h =>
    rw [Finset.sum_congr rfl (fun s hs => (t.mp h) s (v.reps_norm hs))]
    simp [v.card_reps gp]
  next h =>
    rw [t] at h
    push Not at h
    obtain ⟨y,hy,ne⟩ := h
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    rw [mul_zero,sub_mul,one_mul,sub_eq_zero,Finset.mul_sum]
    have m (k : v.F) (hk : ‖k‖ ≤ 1) s (hs : s ∈ v.reps) : v.round (k+s) ∈ v.reps :=
      v.round_mem ((norm_add_le_max _ _).trans (max_le hk (v.reps_norm hs)))
    have e (k l : v.F) (hl : k = -l) s (hs : s ∈ v.reps) :
        v.round (k + v.round (l+s)) = s := by
      apply v.round_eq_of_mem hs
      rw [Metric.mem_ball,← dist_add_left l,← add_assoc,hl,add_neg_cancel,zero_add,dist_comm]
      exact v.round_ball _
    refine Finset.sum_nbij' _ _ (m y hy) (m (-y) (by simpa))
      (e _ _ rfl) (e _ _ (neg_neg y).symm) fun s _ => ?_
    rw [← AddChar.map_add_eq_mul,← mul_add, ← div_eq_one_iff_eq (v.ψ.val_isUnit _).ne_zero,
        ← AddChar.map_sub_eq_div,← mul_sub,div_mul_eq_mul_div]
    apply v.ψ_of_norm_le_one
    rw [norm_div,norm_mul,coe_pi,div_le_one v.norm_p_pos]
    refine (mul_le_of_le_one_left (norm_nonneg _) hx).trans ?_
    rw [← gp.bound, ← dist_eq_norm]
    exact v.round_ball _

end Spot
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Peal -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

open Auto GL2 MeasureTheory
open scoped ComplexOrder
variable (v : Spot K (some p))

lemma pit (gp : Good L p) (x : t.J v) :
    ‖t.ι v v.pi.val⁻¹ * x‖ ≤ 1 ↔ ‖x‖ < 1 := by
  rw [norm_ι_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr v.pi.ne_zero),
      mul_one,Spot.coe_pi,v.norm_p]
  obtain ⟨w⟩ := t.over_nonempty v
  rw [t.norm_twins v w,max_le_iff,max_lt_iff,gp.bound,gp.bound,Spot.norm_p,Spot.norm_p]

lemma pit_one (gp : Good L p) (hs : t.Split v) (w : t.Over v) (x : t.J v) :
    ‖(t.pip v w)⁻¹.val * x‖ ≤ 1 ↔
      ‖x w‖ < 1 ∧ ‖x (t.twin v w)‖ ≤ 1 := by
  have ne := t.twin_ne v hs w
  rw [pip,← map_inv]
  change ‖t.pick v w w.val.pi⁻¹.val * x‖ ≤ 1 ↔ _
  rw [t.norm_twins v w,max_le_iff,Pi.mul_apply,Pi.mul_apply,pick_self,t.pick_ne v ne,
      one_mul,norm_mul,Units.val_inv_eq_inv_val,norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr w.val.pi.ne_zero),mul_one,gp.bound,Spot.coe_pi]

private lemma flags (q : ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (if max a b ≤ 1 ∧ a*b < 1 then q else 0) +
      q * (if max a b < 1 then 1 else 0) =
    q * ((if a < 1 ∧ b ≤ 1 then 1 else 0) + (if b < 1 ∧ a ≤ 1 then 1 else 0)) := by
  have e : max a b ≤ 1 ∧ a*b < 1 ↔ (a < 1 ∧ b ≤ 1) ∨ (b < 1 ∧ a ≤ 1) := by
    rw [max_le_iff]
    constructor
    · rintro ⟨⟨u,v⟩,w⟩
      rcases u.eq_or_lt with rfl | h
      · exact .inr ⟨by simpa using w,le_rfl⟩
      exact .inl ⟨h,v⟩
    · rintro (⟨u,v⟩ | ⟨v,u⟩)
      · exact ⟨⟨u.le,v⟩,(mul_le_of_le_one_right ha v).trans_lt u⟩
      · exact ⟨⟨u,v.le⟩,(mul_le_of_le_one_left hb u).trans_lt v⟩
  have e' : max a b < 1 ↔ (a < 1 ∧ b ≤ 1) ∧ (b < 1 ∧ a ≤ 1) :=
    max_lt_iff.trans ⟨fun ⟨u,v⟩ => ⟨⟨u,v.le⟩,v,u.le⟩, fun h => ⟨h.1.1,h.2.1⟩⟩
  simp only [e,e']
  by_cases h : a < 1 ∧ b ≤ 1 <;> by_cases k : b < 1 ∧ a ≤ 1 <;> simp [h,k,mul_add]

def peal (g : GL2 v.F) (x : t.J v) :=
  (∑ s ∈ v.reps, t.clang v (g * (upper s * diagA v.pi)) x) +
    t.clang v (g * diagD v.pi) x

variable [CFT.Post]

lemma law_peal : t.Law v v.pi (t.peal v) := by
  have h := t.law_clang v
  unfold peal
  apply Law.add
  · refine law_sum v.reps (fun s g => t.clang v (g * (upper s * diagA v.pi))) ?_
    intro s
    simpa only [map_mul,det_upper,det_diagA,one_mul,mul_one] using h.right (upper s * diagA v.pi)
  simpa only [det_diagD,mul_one] using h.right (diagD v.pi)

lemma hueSign_pi (gp : Good L p) : t.hueSign v v.pi = if t.Split v then 1 else -1 := by
  unfold hueSign
  split_ifs with h s s
  · rfl
  · have top : (t.qU v).range = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨n,u,hu,rfl⟩ := (gp.under t.i).factor v x
      obtain ⟨w,e,-⟩ := t.lift_unit v gp u hu
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ h n) ⟨w,e⟩
    have := t.shade_index v
    rw [top,Subgroup.index_top,ite_eq_right s] at this
    contradiction
  · exact (h (by rw [t.shade_split v s]; trivial)).elim
  · rfl

lemma peal_one (gp : Good L p) (x : t.J v) :
    t.peal v 1 x =
      (if ‖x‖ ≤ 1 ∧ ‖t.q v x‖ < 1 then (v.size : ℂ) else 0) +
        ((if t.Split v then 1 else -1) * v.size) * (if ‖x‖ < 1 then 1 else 0) := by
  have h (s : v.F) :
      t.clang v (upper s * diagA v.pi) x = v.ψ (t.q v x / v.pi.val * s) * t.bell v x := by
    have d : t.wail v (t.bell v) (diagA v.pi) = t.bell v := by
      simpa only [mul_one,wail_one] using t.wail_diag v (t.bell v) v.pi 1
    rw [clang,wail_up,d,det_diagA,chirp]
    congr 2
    ring
  simp only [peal,one_mul,h,← Finset.sum_mul]
  congr 1
  · rw [bell_def]
    by_cases hx : ‖x‖ ≤ 1
    · rw [v.reply (gp.under t.i) ((t.norm_q_le v x).trans (pow_le_one₀ (norm_nonneg _) hx))]
      simp [hx]
    · simp [hx]
  · rw [clang,wail_diagD,bell_def,swell_unit,t.hueSign_pi v gp,Spot.pi_mass]
    simp only [t.pit v gp,Complex.ofReal_inv,Complex.ofReal_natCast,div_inv_eq_mul]

lemma peal_nonsplit (gp : Good L p) (hs : ¬ t.Split v) :
    t.peal v = (fun _ _ => 0) := by
  apply (t.law_peal v).uniq (t.law_zero v _)
  funext x
  rw [peal_one _ _ gp,ite_eq_right hs]
  have e : ‖x‖ ≤ 1 ∧ ‖t.q v x‖ < 1 ↔ ‖x‖ < 1 := by
    rw [t.anisotropic v hs]
    exact ⟨fun h => by nlinarith [h.2], fun h => ⟨h.le,pow_lt_one₀ (norm_nonneg _) h (by decide)⟩⟩
  simp only [e]
  split <;> ring

lemma peal_split (gp : Good L p) (hs : t.Split v) (w : t.Over v) :
    t.peal v =
      (fun g x => v.size *
        (t.clang v g ((t.pip v w)⁻¹.val * x) +
         t.clang v g ((t.pip v (t.twin v w))⁻¹.val * x))) := by
  have h (w : t.Over v) := (t.law_clang v).scale (t.pip v w)⁻¹ (b:=v.pi)
      (by rw [map_inv,t.qU_pip v hs,mul_inv_cancel])
  apply (t.law_peal v).uniq (((h w).add (h (t.twin v w))).const_mul _)
  funext x
  simp only [clang,wail_one,bell_def,t.peal_one v gp, ite_eq_left hs, one_mul,t.pit_one v gp hs]
  rw [t.norm_twins v w,t.norm_q_twins v hs w,
      congrArg (fun u => ‖x u‖) (t.twin_twin v w)]
  exact flags _ _ _ (norm_nonneg _) (norm_nonneg _)

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Balance -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


omit [CFT.Post] in
lemma gain_post (v : Spot K r) (u : (t.J v)ˣ) :
    b.gain (t.postU v u) =
      Real.sqrt (v.mass (t.qU v u)) * b.χ (t.postU v u) := by
  rw [gain_def,(t.hit_norm _).mass,NAU_postU,Ade.mass_spot]

private lemma together_slot (v : Spot K r) (k : GL2 v.F) (u : (t.J v)ˣ)
    (d : t.qU v u = det k)
    (cov : ∀ g x, b.gain (t.postU v u) * (b.note v).play (g*k) (u.val * x) =
      (b.note v).play g x) (g : GL2 (Ade K)) :
    b.theta (g * v.place.postG k) = b.theta g := by
  refine b.together_packet (u:=t.postU v u) ?_ (fun x => ?_)
  · rw [map_mul,NAU_postU,d,Place.det_postG]
  · rw [show (t.postU v u).val = t.post v u by rfl,b.packet_right,b.packet_at v,
        mul_left_comm,cov]

variable {b}

lemma Clean.fixed (h : b.Clean p) (v : Spot K (some p))
    (g : GL2 (Ade K)) (k : GL2 v.F) (m : k ∈ v.ballG) :
    b.theta (g * v.place.postG k) = b.theta g := by
  have n := (Spot.mem_ballG.mp m).2.2.2.2
  obtain ⟨u,d,z⟩ := t.lift_unit v h.good _ n
  refine b.together_slot v k u d (fun j x => ?_) g
  rw [h.note,t.clang_right v h.good k m u d z,gain_post,h.postU v u z,d]
  simp [Spot.mass,n]

private lemma scalar_pi (h : b.Clean p) (v : Spot K (some p))
    (g : GL2 (Ade K)) :
    b.theta (g * scalar (v.place.postU v.pi)) = b.theta g := by
  let u := t.ιU v v.pi
  have d : t.qU v u = v.pi^2 := Units.ext (t.q_ι v _)
  rw [← Place.postG_scalar]
  refine b.together_slot v _ u (by rw [d,det_scalar]) (fun j x => ?_) g
  have e : b.gain (t.postU v u) * t.swell v v.pi = 1 := by
    have p0 : 0 < v.mass v.pi := by
      rw [← Ade.mass_spot]
      exact Ade.mass_pos _
    have vp : v.mass (v.pi^2 : v.Fˣ).val = (v.mass v.pi)^2 := by
      rw [← Ade.mass_spot,map_pow,sq,Ade.mass_mul,Ade.mass_spot,sq]
    have pu : t.postU v u = Ade.mapU t.i v.P := Units.ext (t.post_ι v _)
    rw [gain_post,d,vp,Real.sqrt_sq p0.le,pu,h.res,swell_unit,t.hueSign_pi v h.good]
    split <;> field_simp
  rw [h.note,clang, show u.val = t.ι v v.pi by rfl, wail_scalar (t.reed_bell v),
      ← mul_assoc,e,one_mul]

variable (b)

private def balance : Subgroup (Ade K)ˣ where
  carrier := {z | ∀ g, b.theta (g * scalar z) = b.theta g}
  one_mem' g := by simp
  mul_mem' {x y} hx hy g := by rw [map_mul,← mul_assoc,hy,hx]
  inv_mem' {x} hx g := by rw [← hx (g * _),mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

private lemma balance_late :
    ∀ᶠ r in cofinite, ∀ (v : Spot K r) u, v.place.postU u ∈ b.balance := by
  rw [cofinite_row]
  filter_upwards [b.clean] with p h v a
  obtain ⟨n,u,m,rfl⟩ := (h.good.under t.i).factor v a
  rw [map_mul,map_zpow]
  refine b.balance.mul_mem (b.balance.zpow_mem (scalar_pi h v) n) (fun g => ?_)
  rw [← Place.postG_scalar]
  exact h.fixed v g _ (Spot.scalar_mem_ballG.mpr m)

omit [CFT.Post] in
private lemma weak (H : Subgroup (Ade K)ˣ)
    (c : IsClosed (H : Set (Ade K)ˣ))
    (d : ∀ a, Ade.diagU a ∈ H)
    (late : ∀ᶠ r in cofinite, ∀ (v : Spot K r) u, v.place.postU u ∈ H)
    (z : (Ade K)ˣ) : z ∈ H := by
  let S := {r | ∀ (v : Spot K r) u, v.place.postU u ∈ H}
  let bank := Ade.rowU K
  have tail (x) : bank.clip S x ∈ H := by
    refine (Ade.placeU K).induct_at (P:=fun a => a ∈ H) H.one_mem
      (fun _ _ => H.mul_mem) c _ ?_
    rintro ⟨r,v⟩
    by_cases hr : r ∈ S
    · exact hr v _
    change v.place.postU (v.readU (bank.get r _)) ∈ H
    rw [bank.get_clip_of_notMem hr,map_one,map_one]
    exact H.one_mem
  rw [← bank.clip_mul_compl S z]
  apply H.mul_mem (tail _)
  let l := comap (fun a : Kˣ => fun r => B.diagU r a)
    (𝓝 (fun r => bank.get r z))
  have : l.NeBot := comap_neBot fun _ h => (Ade.weakU K).mem_nhds h
  have ap (r) : Tendsto (fun a => bank.get r (Ade.diagU a)) l (𝓝 (bank.get r z)) := by
    have e (a) : bank.get r (Ade.diagU a) = B.diagU r a :=
      Units.ext (Ade.diag_apply ..)
    simp_rw [e]
    exact tendsto_pi_nhds.mp
      (show Tendsto (fun a => fun r => B.diagU r a) l _ from tendsto_comap) r
  have tnd : Tendsto (fun a => bank.clip Sᶜ (Ade.diagU a)) l (𝓝 (bank.clip Sᶜ z)) := by
    refine bank.tendsto.mpr ⟨fun r => ?_,?_⟩
    · by_cases hr : r ∈ Sᶜ
      · simpa only [bank.get_clip_of_mem hr] using ap r
      simp only [bank.get_clip_of_notMem hr]
      exact tendsto_const_nhds
    · filter_upwards [tendsto_snd.eventually late] with x hx
      rw [bank.get_clip_of_notMem (show x.2 ∉ Sᶜ from fun h => h hx)]
      exact one_mem _
  refine c.mem_of_tendsto tnd (.of_forall fun a => ?_)
  have h := H.mul_mem (H.inv_mem (tail (Ade.diagU a)))
    (show bank.clip S (Ade.diagU a) * bank.clip Sᶜ (Ade.diagU a) ∈ H from
      by rw [bank.clip_mul_compl]; exact d a)
  rw [inv_mul_cancel_left] at h
  exact h

lemma center [CFT.Global] (z : (Ade K)ˣ) (g : GL2 (Ade K)) :
    b.theta (g * scalar z) = b.theta g := by
  refine weak b.balance ?_ ?_ b.balance_late z g
  · change IsClosed {x | ∀ g, b.theta (g * scalar x) = b.theta g}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (b.continuous_theta.comp (continuous_const.mul GL2.continuous_scalar)) continuous_const
  · intro a j
    rw [← (scalar_commute j _).eq]
    simpa only [map_scalar] using! b.rational (scalar a) j

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Dais -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


omit [CFT.Post] in
private lemma dial_norm (t : Duet K L) (r : ℝ) :
    t.NAU (Ade.dial L r) = Ade.dial K (r+r) := by
  have i : (Ade.dial L r).val = Ade.map t.i (Ade.dial K r).val := by
    change Ade.post none (algebraMap ℝ (B L none) _) =
      Ade.map t.i (Ade.post none (algebraMap ℝ (B K none) _))
    refine Ade.ext ?_
    rintro (_|p)
    · rw [Ade.map_apply,Ade.post_apply,Ade.post_apply]
      apply B.ext; intro a; simp
    · rw [Ade.map_apply,Ade.post_apply_of_ne (by simp),
          Ade.post_apply_of_ne (by simp),map_one]
  refine Units.ext ?_
  change t.NA _ = _
  rw [i, Flight.NA_i,t.two,sq,Ade.dial_add,Units.val_mul]

omit [CFT.Post] in
private lemma dial_gain (r : ℝ) :
    ‖b.gain (Ade.dial L r)‖ = Real.exp r ^ Module.finrank ℚ K := by
  have e : b.χ (Ade.dial L r) = 1 := by
    simpa using (b.lc.comp_continuous (Ade.continuous_dial L)).apply_eq_of_preconnectedSpace r 0
  rw [gain_def,e,mul_one,(t.hit_norm _).mass,dial_norm,Ade.mass_dial,Real.exp_add,
      mul_pow,← sq, Real.sqrt_sq (by positivity),Complex.norm_real,Real.norm_of_nonneg (by positivity)]

private lemma bound_high {G : Set (GL2 (Ade K))} {H : Set (Ade L)ˣ}
    (kg : IsCompact G) (kh : IsCompact H) :
    ∃ C, ∀ g ∈ G, ∀ h ∈ H, ∀ r : ℝ, 0 ≤ r →
      let j := diagA (Ade.dial K (r+r)) * g
      let v := Ade.dial L r * h
      ‖b.harp j v - b.string j v 0‖ ≤ C := by
  obtain ⟨D,d⟩ := kh.exists_bound_of_continuousOn b.continuous_gain.continuousOn
  obtain ⟨C,c⟩ := ((b.feather.comp continuous_fst).scale continuous_snd).scaled_sum
      _ (kg.prod kh) (Module.finrank ℚ K)
  refine ⟨D * C, fun g hg h hh r hr => ?_⟩
  dsimp only
  simp_rw [harp_def,string_def,b.packet_diagA]
  rw [mul_comm _ h,tsum_mul_left,← mul_sub,map_mul,mul_assoc,norm_mul,norm_mul,dial_gain]
  have dd := d h hh
  refine mul_le_mul dd ?_ (by positivity) ((norm_nonneg _).trans dd)
  simpa only [Units.val_mul,mul_assoc,map_zero,mul_zero] using c (g,h) ⟨hg,hh⟩ r hr

open Kernel

lemma bounded [CFT.Global] [GroundFloor] :
    ∃ C, ∀ g, ‖b.theta g‖ ≤ C := by
  have period : Kernel.Periodic 2 b.theta := periodic_of b.rational (fun g => by
    rw [(scalar_commute g _).eq,b.center])
  obtain ⟨G,kg,red⟩ := (floorAt K (s:=2) (by norm_num)).siegel
  obtain ⟨H,kh,lift⟩ := t.lift_hits (kg.image continuous_det)
  obtain ⟨S,ks,bd⟩ := t.halo.bound
  obtain ⟨C,c⟩ := b.bound_high kg ((kh.prod ks).image
    (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))
  refine ⟨max C 0, fun x => ?_⟩
  obtain ⟨γ,n,g,hg,rfl⟩ := red x
  have pow (a : ℕ) : Ade.dial K 2 ^ a = Ade.dial K (a+a) := by
    induction a with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,ih,← Ade.dial_add,Nat.cast_succ]
      congr 1; ring
  rw [mul_assoc,period,pow]
  set j := diagA (Ade.dial K (n+n)) * g
  have detj : det j = det g * t.NAU (Ade.dial L n) := by
    simp [j,dial_norm,mul_comm]
  by_cases m : ∃ h, t.Hit (det j) h
  swap
  · rw [b.miss m,norm_zero]
    exact le_max_right ..
  rw [detj,(t.hit_norm _).exists_mul_iff] at m
  obtain ⟨h,hh,e⟩ := lift _ ⟨g,hg,rfl⟩ m

  let v := Ade.dial L n * h
  have mv : t.Hit (det j) v := by
    rw [detj,mul_comm]
    exact (t.hit_norm _).mul e
  rw [b.hit mv, ← sub_zero (t.beat _), ← b.beat_string_zero j v, ← Amp.eval_sub]
  · rw [← one_mul (max C 0)]
    refine bd.le ((b.continuous_harp continuous_const (by fun_prop)).sub
      ((b.score continuous_const (by fun_prop)).cont _))
      (le_max_right ..) fun u hu => ?_
    change ‖b.harp j (v * u.val) - b.string j (v * u.val) 0‖ ≤ _
    unfold v
    rw [mul_assoc]
    exact le_max_of_le_left (c g hg _ ⟨(h,u),⟨hh,hu⟩,rfl⟩ n (by positivity))
  · exact b.continuous_harp continuous_const (continuous_const.mul continuous_subtype_val)
  · exact (b.score continuous_const (continuous_const.mul continuous_subtype_val)).cont _

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Coda -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


private lemma dampen
    {X : Type} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    (δ : (Ade K)ˣ) {g : X → GL2 (Ade K)} {s : X → (Ade L)ˣ} {w : X → ℂ}
    (cg : Continuous g) (cs : Continuous s) (cw : Continuous w)
    (d : ∀ x, det (g x) = δ * t.NAU (s x))
    (D : Amp X)
    (sound : ∀ h y, D (fun x => w x * b.string (g x) (s x * h) y) = 0) :
    D (fun x => w x * b.theta (g x)) = 0 := by
  by_cases e : ∃ h, t.Hit δ h
  swap
  · have z x : b.theta (g x) = 0 :=
      b.miss (by rwa [d,(t.hit_norm _).exists_mul_iff])
    simp [z]
  have zero h : D (fun x => w x * b.harp (g x) (s x * h)) = 0 := by
    simp_rw [harp_def, ← tsum_mul_left]
    rw [((b.score (h:=fun x => s x * h) cg (by fun_prop)).mul cw).eval]
    simp [sound]
  obtain ⟨h,n⟩ := e
  have form x :
      w x * b.theta (g x) =
      t.beat (fun u => w x * b.harp (g x) (s x * (h * u.val))) := by
    rw [b.hit (show t.Hit (det (g x)) (h * s x) from
        (d x).symm ▸ n.mul (t.hit_norm _)),mul_comm h, t.beat.eval_left]
    · simp only [mul_assoc]
    · exact b.continuous_harp continuous_const (continuous_const.mul (continuous_const.mul continuous_subtype_val))
  simp_rw [form]
  rw [D.swap t.beat (F:=fun x u => w x * b.harp (g x) (s x * (h * u.val)))]
  · simp [zero]
  · exact (cw.comp continuous_fst).mul
      (b.continuous_harp (cg.comp continuous_fst)
        ((cs.comp continuous_fst).mul (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))

open Clarina

variable (v : Spot K none)

private lemma quiet (g : GL2 (Ade K)) (D : Amp (GL2 ℂ)) (hd : Quiet D) :
    D (fun k => b.theta (g * v.place.postG (pull v (b.tc v) k)) / weight k) = 0 := by
  let j := pull v (b.tc v)
  have cj : Continuous j := continuous_pull ..
  obtain ⟨U,c,q,z⟩ := t.clarina_shift v (b.tc v)
  simp_rw [div_eq_inv_mul]
  refine b.dampen (det g)
    (w:=fun k => (weight k)⁻¹) (g:=fun k => g * v.place.postG (j k)) (s:=fun k => t.postU v (U k))
    (continuous_const.mul (v.place.continuous_postG.comp cj))
    ((t.continuous_postU v).comp c) (continuous_weight.inv₀ weight_ne) ?_ D ?_
  · intro k
    rw [map_mul,Place.det_postG,NAU_postU,q]
  have gainU k : b.gain (t.postU v (U k)) = weight k := by
    rw [gain_post,q,Spot.mass,b.tc,b.arch,mul_one,Real.sqrt_sq (norm_nonneg _),
      ← v.norm_cplx (b.tc v),project_det,project_pull]
    rfl
  intro h y
  let x := h.val * Ade.diag y
  let f k := (b.note v).play (v.place.readG g * j k) ((U k).val * t.ear v x)
  have cf : Continuous f := (b.note v).continuous_play
    (continuous_const.mul cj) ((Units.continuous_val.comp c).mul continuous_const)
  have tok k : (weight k)⁻¹ * b.string (g * v.place.postG (j k))
      (t.postU v (U k) * h) y = b.gain h * b.rest v g x * f k := by
    rw [string_def,map_mul,gainU,mul_assoc (weight k),
      inv_mul_cancel_left₀ (weight_ne k),Units.val_mul,mul_assoc _ _ (Ade.diag y)]
    change b.gain h * b.packet _ (t.post v _ * x) = _
    rw [b.packet_right, mul_assoc]
  have eq : D f = 0 := z D hd _ _
  simp_rw [tok]
  rw [D.eval_left _ cf, eq, mul_zero]

lemma knob [CFT.Global] (A : Knob) : (A.ade v).act b.theta = b.theta := by
  funext g
  let ins k := v.place.postG (pull v (b.tc v) k)
  have ci : Continuous ins := v.place.continuous_postG.comp (continuous_pull ..)
  have c : Continuous (fun x => b.theta (g * x)) := b.continuous_theta.comp (continuous_const.mul continuous_id)
  rw [Amp.act_eq,A.ade_complex v (b.tc v)]
  change (A.complex.push ins) _ = _
  rw [Amp.push_apply _ ci c]
  have m : A.complex (fun k => weight k / R k) = 1 := by
    simpa [Amp.act_eq,Arch.globe,Arch.rowSize,weight,R] using congrFun A.globe_fixed 1
  have e : A.complex (fun k => b.theta (g * ins k)) = b.theta (g * ins 1) := by
    refine calm A.complex (fun _ => A.point_complex) m (F:=fun k => b.theta (g * ins k))
      (c.comp ci) (fun z => ?_) (b.quiet v g)
    unfold ins
    rw [map_one,map_one,mul_one,map_scalar,Place.postG_scalar,b.center]
  exact e.trans (by simp [ins])

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Render -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}


namespace Theta.Duet



structure Render (t : Duet K L) (δ : (Ade K)ˣ)
    (f : (Ade L)ˣ → L → ℂ) (a : ℂ) : Prop where
  summable (h) : Summable (f h)
  cont : Continuous (fun h => ∑' x, f h x)
  hit {h} : t.Hit δ h → t.beat (fun u => ∑' x, f (h*u.val) x) = a
  miss : (¬ ∃ h, t.Hit δ h) → a = 0

variable {t : Duet K L} {δ : (Ade K)ˣ}
variable {f g : (Ade L)ˣ → L → ℂ} {a c : ℂ}

lemma render_zero : t.Render δ (fun _ _ => 0) 0 where
  summable _ := summable_zero
  cont := by simp; exact continuous_const
  hit _ := by simp
  miss _ := rfl

lemma Render.cont_left (p : t.Render δ f a) (h : (Ade L)ˣ) :
    Continuous (fun u : t.circle => ∑' x, f (h*u.val) x) :=
  p.cont.comp (continuous_const.mul continuous_subtype_val)

lemma Render.add (p : t.Render δ f a) (q : t.Render δ g c) :
    t.Render δ (fun h x => f h x + g h x) (a+c) where
  summable h := (p.summable h).add (q.summable h)
  cont := by simp_rw [(p.summable _).tsum_add (q.summable _)]; exact p.cont.add q.cont

  hit m := by
    simp_rw [(p.summable _).tsum_add (q.summable _)]
    rw [Amp.eval_add _ (p.cont_left _) (q.cont_left _),p.hit m,q.hit m]
  miss n := by rw [p.miss n,q.miss n,add_zero]

lemma Render.mul (p : t.Render δ f a) (c : ℂ) :
    t.Render δ (fun h x => c * f h x) (c*a) where
  summable h := (p.summable h).mul_left c
  cont := by simp_rw [tsum_mul_left]; exact continuous_const.mul p.cont
  hit m := by
    simp_rw [tsum_mul_left]
    rw [Amp.eval_left _ _ (p.cont_left _),p.hit m]
  miss n := by rw [p.miss n,mul_zero]

lemma render_sum {I : Type} (S : Finset I)
    {f : I → (Ade L)ˣ → L → ℂ} {a : I → ℂ} (p : ∀ i, t.Render δ (f i) (a i)) :
    t.Render δ (fun h x => ∑ i ∈ S, f i h x) (∑ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (show t.Render δ (fun _ _ => 0) 0 from render_zero)
  | @insert i S hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (p i).add ih

lemma Render.change (p : t.Render δ f a) (e : ∀ h x, f h x = g h x) (eq : a = c) :
    t.Render δ g c := by
  rwa [← show f = g from funext fun h => funext (e h), ← eq]

lemma Render.compare (p : t.Render δ f a) (q : t.Render δ g c)
    (e : ∀ h x, f h x = g h x) : a = c := by
  by_cases m : ∃ h, t.Hit δ h
  · obtain ⟨h,m⟩ := m
    rw [← (p.change e rfl).hit m, q.hit m]
  rw [p.miss m,q.miss m]

lemma Render.transmit (p : t.Render δ f a) (ε : (Ade K)ˣ) (s : (Ade L)ˣ)
    (n : t.Hit ε s) :
    t.Render (δ*ε) (fun h => f (s⁻¹ * h)) a where
  summable _ := p.summable _
  cont := p.cont.comp (continuous_const.mul continuous_id')
  hit {h} m := by
    have m' := m.mul n.inv
    rw [mul_inv_cancel_right,mul_comm h] at m'
    simp_rw [← mul_assoc]
    exact p.hit m'
  miss ne := p.miss (mt (n.exists_mul_iff δ).mpr ne)

lemma Baton.render [CFT.Post] (b : t.Baton) (j : GL2 (Ade K)) :
    t.Render (det j) (b.string j) (b.theta j) where
  summable := b.summable_string j
  cont := (b.score continuous_const continuous_id').continuous
  hit m := by simpa only [Baton.harp_def] using (b.hit m).symm
  miss := fun n => b.miss n

end Theta.Duet
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Chime -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


variable {b} (h : b.Clean p) (v : Spot K (some p)) (g : GL2 (Ade K))
include h

lemma Clean.sph [CFT.Global] : v.eK.act b.theta = b.theta :=
  (v.eK_act_fixed b.continuous_theta).mpr (h.fixed v)

variable (b) in
private def tuck (z : t.J v → ℂ) (u : (Ade L)ˣ) (x : L) :=
  b.gain u * b.rest v g (u.val * Ade.diag x) * z (t.ear v (u.val * Ade.diag x))

private lemma render_peal [CFT.Global] :
    t.Render (det g * v.P) (b.tuck v g
      (fun y => v.rootQ⁻¹ * t.peal v (v.place.readG g) y))
      (v.T.act b.theta g) := by
  have piece (k : GL2 v.F) (d : det k = v.pi) :
      t.Render (det g * v.P)
        (b.tuck v g (t.clang v (v.place.readG g * k)))
        (b.theta (g * v.place.postG k)) := by
    have r := b.render (g * v.place.postG k)
    rw [map_mul,Place.det_postG,d] at r
    refine r.change (fun u x => ?_) rfl
    rw [string_def,b.packet_tune,h.note,tuck,mul_assoc]
  refine (((render_sum v.reps (fun s => piece (upper s * diagA v.pi) (by simp))).add
    (piece (diagD v.pi) (by simp))).mul v.rootQ⁻¹).change ?_ ?_

  · intro u x
    simp only [tuck,peal,← Finset.mul_sum,← mul_add]
    rw [mul_left_comm]
  · rw [v.T_act (h.good.under t.i) b.continuous_theta (h.sph v)]
    simp only [map_mul,mul_assoc,← Place.postG_diagA,← Place.postG_diagD,Spot.P]

private lemma render_pip (s : t.Split v) (w : t.Over v) :
    t.Render (det g * v.P)
      (b.tuck v g (fun y => v.rootQ * t.clang v (v.place.readG g)
        ((t.pip v w)⁻¹.val * y)))
      (b.χ w.val.P * b.theta g) := by
  let P := t.pip v w
  let W := t.postU v P
  have d : t.qU v P = v.pi := t.qU_pip v s w
  have n : t.Hit v.P W := by
    have := t.hit_norm W
    rwa [NAU_postU,d] at this
  have scale : v.rootQ * b.gain W = b.χ w.val.P := by
    rw [gain_post,d,v.pi_mass,Real.sqrt_inv,postU_pip,← mul_assoc, Complex.ofReal_inv]
    change v.rootQ * v.rootQ⁻¹ * _ = _
    rw [mul_inv_cancel₀ v.rootQ_ne_zero,one_mul]
  rw [← scale]
  refine (((b.render g).transmit v.P W n).mul (v.rootQ * b.gain W)).change
    (fun u x => ?_) rfl
  have Wm : W⁻¹.val = t.post v P⁻¹.val := by
    unfold W
    rw [← map_inv]; rfl
  rw [string_def,Units.val_mul,Wm,mul_assoc (t.post v _),b.packet_post,
      h.note,mul_assoc,← mul_assoc (b.gain W),← map_mul,mul_inv_cancel_left]
  unfold tuck

  dsimp only [P]
  ring

omit [CFT.Post] in
private lemma twin_pitch (s : t.Split v) (w : t.Over v) :
    b.χ (t.twin v w).val.P = (b.χ w.val.P)⁻¹ := by
  have e : w.val.P * (t.twin v w).val.P = Ade.mapU t.i v.P := by
    rw [← t.postU_pip v,← t.postU_pip v,← map_mul,t.pip_mul v s]
    exact Units.ext (t.post_ι v _)
  apply mul_left_cancel₀ (b.χ_ne w.val.P)
  rw [← map_mul,e,h.res,ite_eq_left s,mul_inv_cancel₀ (b.χ_ne _)]

lemma Clean.hears [CFT.Global] (w : t.Over v) :
    v.T.act b.theta = (if t.Split v then b.χ w.val.P + (b.χ w.val.P)⁻¹ else 0) • b.theta := by
  funext x
  rw [Pi.smul_apply,smul_eq_mul]
  have r := render_peal h v x
  split
  next s =>
    rw [← twin_pitch h v s w,add_mul]
    refine r.compare ((render_pip h v x s w).add (render_pip h v x s _)) ?_
    intro u y
    simp only [tuck,t.peal_split v h.good s w]
    rw [← v.rootQ_sq,sq,mul_assoc v.rootQ, inv_mul_cancel_left₀ v.rootQ_ne_zero]
    ring
  next s =>
    rw [zero_mul]
    refine r.compare render_zero ?_
    intro u y
    simp [tuck,t.peal_nonsplit v h.good s]

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Encore -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open scoped Classical

open Theta

theorem Theta.dihedral [CFT.Post] [CFT.Global] [Kernel.GroundFloor] : Dihedral where
  occurs {K L} _ _ _ _ flight two tc χ cont fin prin nt res := by
    let t : Duet K L := ⟨flight,two⟩
    let b : t.Baton := ⟨tc,χ,cont,fin,prin,nt,res⟩
    obtain ⟨x,hx⟩ := Function.ne_iff.mp b.nonzero
    let z : Tones K := fun _ v => v.T.act b.theta x / b.theta x
    have f p (h : b.Clean p) (v : Spot K (some p)) (w : t.Over v) :
        z p v = if t.Split v then b.χ w.val.P + (b.χ w.val.P)⁻¹ else 0 := by
      unfold z
      rw [h.hears v w, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hx]
    refine ⟨{p | b.Clean p}, b.clean, z, ⟨b.theta, ?_, b.nonzero⟩, fun p hp v w e =>
      f p hp v ⟨w,e⟩⟩
    exact {
      continuous := b.continuous_theta
      bounded := b.bounded
      rational := b.rational
      center := fun _ _ => by rw [b.center]; simp
      knob := fun v => b.knob v
      sph := fun _ hp v => (show b.Clean _ from hp).sph v
      tone := fun p hp v => by
        change b.Clean _ at hp
        obtain ⟨w⟩ := t.over_nonempty v
        rw [f p hp v w]
        exact hp.hears v w
      cusp := b.cusp }

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Voice -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

def voice (f : GL2 (Ade K) → ℂ) (g : GL2 (Ade K)) : ℂ :=
  holoMean K (fun x => Ade.ψ (-x) * f (upper x * g))

def LyricRoot (f : GL2 (Ade K) → ℂ) : Prop :=
  ∀ (g : GL2 K) x, f (map Ade.diag g * x) = f x

variable {f f' : GL2 (Ade K) → ℂ}

lemma continuous_voice (hf : Continuous f) : Continuous (voice f) :=
  (holoMean K).continuous (F := fun g x => Ade.ψ (-x) * f (upper x * g))
    ((Ade.continuous_ψ.comp continuous_snd.neg).mul
      (hf.comp ((GL2.continuous_upper.comp continuous_snd).mul continuous_fst)))

lemma voice_shift (f : GL2 (Ade K) → ℂ) (x g) :
    voice (fun y => f (y * x)) g = voice f (g*x) := by simp [voice, mul_assoc]

lemma voice_zero : voice (K := K) 0 = 0 := by
  ext g
  simp [voice]

lemma voice_smul (c : ℂ) (hf : Continuous f) : voice (c • f) = c • voice f := by
  funext x
  simp only [voice, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact Amp.eval_left _ _ ((Ade.continuous_ψ.comp continuous_neg).mul (hf.comp (GL2.continuous_upper.mul continuous_const)))

lemma voice_sub (hf : Continuous f) (hf' : Continuous f') :
    voice (f - f') = voice f - voice f' := by
  funext x
  simp only [voice, Pi.sub_apply, mul_sub]
  exact Amp.eval_sub _ ((Ade.continuous_ψ.comp continuous_neg).mul (hf.comp (GL2.continuous_upper.mul continuous_const))) ((Ade.continuous_ψ.comp continuous_neg).mul (hf'.comp (GL2.continuous_upper.mul continuous_const)))

lemma voice_act (A : Amp (GL2 (Ade K))) (hf : Continuous f) :
    voice (A.act f) = A.act (voice f) := by
  funext x
  simp only [voice, Amp.act, mul_assoc]
  rw [A.swap _ ((Ade.continuous_ψ.comp continuous_snd.neg).mul
    (hf.comp ((GL2.continuous_upper.comp continuous_snd).mul (continuous_const.mul continuous_fst))))]
  refine congrArg (holoMean K) (funext fun z => ?_)
  rw [A.eval_left _ (show Continuous (fun y => f (upper z * (x * y))) from hf.comp (continuous_const.mul (continuous_const.mul continuous_id)))]

lemma LyricRoot.periodic (rf : LyricRoot f) (g) : HoloPeriodic fun x => f (upper x * g) := by
  intro a x
  dsimp only
  rw [upper_add, mul_assoc, ← map_upper, rf]

lemma LyricRoot.wrap (rf : LyricRoot f) (g) :
    HoloPeriodic fun x => Ade.ψ (-x) * f (upper x * g) := by
  intro a x
  dsimp only
  rw [upper_add, mul_assoc, ← map_upper, rf, neg_add, ← map_neg, AddChar.map_add_eq_mul, Ade.ψ_diag, one_mul]

lemma voice_upper (hf : Continuous f) (rf : LyricRoot f) (x g) :
    voice f (upper x * g) = Ade.ψ x * voice f g := by
  unfold voice
  have h1 : Continuous (fun y => Ade.ψ (-y) * f (upper y * g)) :=
    (Ade.continuous_ψ.comp continuous_neg).mul (hf.comp (GL2.continuous_upper.mul continuous_const))
  have h2 : Continuous (fun y => Ade.ψ (-(x + y)) * f (upper (x + y) * g)) :=
    h1.comp (continuous_const.add continuous_id)
  rw [← holoMean_shift h1 (rf.wrap g) x, ← Amp.eval_left _ _ h2]
  refine congrArg (holoMean K) (funext fun y => ?_)
  rw [← mul_assoc, ← upper_add, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add, add_neg_cancel_left, add_comm y]

lemma voice_diagonal (hf : Continuous f) (rf : LyricRoot f) (a : Kˣ) (g) :
    voice f (diagA (Ade.diagU a) * g) =
      holoMean K (fun x => Ade.ψ (-(Ade.diag a.val * x)) * f (upper x * g)) := by
  unfold voice
  rw [← holoMean_scale (show Continuous (fun x => Ade.ψ (-x) * f (upper x * (diagA (Ade.diagU a) * g))) from (Ade.continuous_ψ.comp continuous_neg).mul (hf.comp (GL2.continuous_upper.mul continuous_const))) (rf.wrap _) a.ne_zero]
  refine congrArg (holoMean K) (funext fun x => ?_)
  have : upper (Ade.diag a.val * x) * diagA (Ade.diagU a) =
      map Ade.diag (diagA a) * upper x := by
    apply GL2.ext <;> simp
  rw [← mul_assoc, this, mul_assoc, rf]

lemma voice_detect_at (hf : Continuous f) (rf : LyricRoot f)
    (cf : Cuspidal f) (g)
    (h : ∀ a, voice f (diagA (Ade.diagU a) * g) = 0) :
    f g = 0 := by
  suffices ∀ x, f (upper x * g) = 0 by simpa using this 0
  refine holo_zero_of_coeff (hf.comp (GL2.continuous_upper.mul continuous_const)) (rf.periodic g) ?_
  intro a
  obtain rfl|ha := eq_or_ne a 0
  · simpa using cf g
  have := h (Units.mk0 (-a) (neg_ne_zero.mpr ha))
  rw [voice_diagonal hf rf] at this
  simpa only [Units.val_mk0, map_neg, neg_mul, neg_neg] using this

lemma voice_bound (hf : Continuous f) (b : ∃ C, ∀ g, ‖f g‖ ≤ C) :
    ∃ C, ∀ g, ‖voice f g‖ ≤ C := by
  obtain ⟨c, h⟩ := b
  obtain ⟨C, s, _, B⟩ := (holoMean K).bounded
  refine ⟨C*c, fun g => B.le (show Continuous (fun x => Ade.ψ (-x) * f (upper x * g)) from (Ade.continuous_ψ.comp continuous_neg).mul (hf.comp (GL2.continuous_upper.mul continuous_const))) ((norm_nonneg _).trans (h 1)) fun x _ => ?_⟩
  rw [norm_mul, Ade.norm_ψ, one_mul]
  exact h _
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Detect -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

def sky (K : Type) [Field K] [NumberField K] : Set (Place K) :=
  {v | v.row = none}

lemma whit_conj_root {S : Set (Place K)} {g} (hg : Rooted S g) (x) :
    Rooted S (x⁻¹*g*x) := by
  intro v hv
  rw [map_mul, map_mul, map_inv, hg v hv, mul_one, inv_mul_cancel]

namespace VoiceDetection

def Zero (f : GL2 (Ade K) → ℂ) (g : GL2 (Ade K)) : Prop :=
  ∀ a, Rooted (sky K) a → f (a*g) = 0

variable {f : GL2 (Ade K) → ℂ} {g : GL2 (Ade K)}

private lemma rational (rf : LyricRoot f)
    (h : Zero f g) (q : GL2 K) : Zero f (map Ade.diag q * g) := by
  intro a ha
  rw [← mul_inv_cancel_left (map Ade.diag q) (a * _), rf, ← mul_assoc a, ← mul_assoc, ← mul_assoc]
  exact h _ (whit_conj_root ha _)

private lemma upper_left (hf : Continuous f) (rf : LyricRoot f)
    (h : Zero f g) (x) : Zero f (upper x * g) := by
  intro a ha
  refine (Ade.strong K).induction_on x (isClosed_eq (hf.comp (continuous_const.mul (GL2.continuous_upper.mul continuous_const))) continuous_const) ?_
  rintro ⟨b, y⟩
  dsimp only
  have yroot : Rooted (sky K) (upper (Ade.send none y)) := by
    intro v hv
    rw [map_upper]
    change upper (v.spot.read ((Ade.send none y).ap v.row)) = _
    rw [Ade.send_apply_of_ne hv, map_zero, upper_zero]
  rw [add_comm, upper_add, ← map_upper, mul_assoc, ← mul_assoc a]
  exact rational rf h _ _ (ha.mul yroot)

private lemma lower_left (hf : Continuous f) (rf : LyricRoot f)
    (h : Zero f g) (x) : Zero f (lower x * g) := by
  rw [GL.lower_factor, ← map_turn (Ade.diag (K := K)), ← map_mul, ← map_mul, mul_assoc, mul_assoc]
  exact rational rf (upper_left hf rf (rational rf h _) _) _

lemma complete (hf : Continuous f) (rf : LyricRoot f)
    (zero : ∀ t, Zero f (diagA t)) : f = 0 := by
  let Z (x) := ∀ t, Zero f (diagA t * x)
  have U (x g) (h : Z g) : Z (upper x * g) := by
    intro t
    have : diagA t * upper x = upper (t.val * x) * diagA t := by apply GL2.ext <;> simp
    rw [← mul_assoc, this, mul_assoc]
    exact upper_left hf rf (h t) _
  have L (x g) (h : Z g) : Z (lower x * g) := by
    intro t
    have : diagA t * lower x = lower (x * (t⁻¹).val) * diagA t := by apply GL2.ext <;> simp
    rw [← mul_assoc, this, mul_assoc]
    exact lower_left hf rf (h t) _
  have H (x) : ∀ g, Z g → Z (x*g) := by
    refine GL.induct (P := fun x => ∀ g, Z g → Z (x*g)) ?_ U ?_ ?_ x
    · intro t g h s; rw [← mul_assoc, ← map_mul]; exact h _
    · intro g h
      rw [GL.turn_factor, mul_assoc, mul_assoc]
      exact U _ _ (L _ _ (U _ _ h))
    intro x y ix iy g h; rw [mul_assoc]; exact ix _ (iy _ h)
  have z : Z 1 := fun t => by rw [mul_one]; exact zero t
  exact funext fun x => by simpa using H x 1 z 1 1 (Rooted.one _)

end VoiceDetection

lemma voice_detect {f : GL2 (Ade K) → ℂ}
    (hf : Continuous f) (rf : LyricRoot f) (cf : Cuspidal f)
    (h : ∀ t a, Rooted (sky K) a → voice f (diagA t * a) = 0) : f = 0 := by
  refine VoiceDetection.complete hf rf (fun t a ha => voice_detect_at hf rf cf _ fun u => ?_)
  have := h (Ade.diagU u*t) _ (whit_conj_root ha (diagA t))
  rwa [map_mul, mul_assoc, mul_assoc (diagA t)⁻¹, mul_inv_cancel_left] at this
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Act -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

namespace Singer

theorem sub (hf : Singer S ω t f) (hg : Singer S ω t g) :
    Singer S ω t (f - g) where
  continuous := hf.continuous.sub hg.continuous
  bounded := by
    obtain ⟨C, h⟩ := hf.bounded
    obtain ⟨D, k⟩ := hg.bounded
    exact ⟨_, fun _ => (norm_sub_le ..).trans (add_le_add (h _) (k _))⟩
  rational := by intros; simp only [Pi.sub_apply, hf.rational, hg.rational]
  center := by intros; rw [Pi.sub_apply, hf.center, hg.center, ← mul_sub]; rfl
  knob := by intros; rw [Amp.act_sub _ hf.continuous hg.continuous, hf.knob, hg.knob]
  sph p hp v := by rw [Amp.act_sub _ hf.continuous hg.continuous, hf.sph p hp, hg.sph p hp]
  tone p hp v := by rw [Amp.act_sub _ hf.continuous hg.continuous, hf.tone p hp, hg.tone p hp, smul_sub]
  cusp := by
    intro x
    simp only [Pi.sub_apply]
    have := hf.continuous
    have := hg.continuous
    rw [Amp.eval_sub _ (show Continuous (fun y => f (upper y * x)) from hf.continuous.comp (GL2.continuous_upper.mul continuous_const))
      (show Continuous (fun y => g (upper y * x)) from hg.continuous.comp (GL2.continuous_upper.mul continuous_const)), hf.cusp, hg.cusp, sub_self]

theorem sky_bad (K : Type) [Field K] [NumberField K] (S : Set Primes) :
    Disjoint (sky K) (badPlaces K S) := by
  refine Set.disjoint_left.mpr ?_
  rintro v (h : v.row = _) ⟨_, _, e⟩
  rw [h] at e; cases e

private lemma ade_sky (v : Spot K none) (h : Knob) :
    (h.ade v).Local (sky K) :=
  ((h.loc v).within_univ.push _).mono (by
    rintro _ ⟨x, -, rfl⟩ w hw
    have : w ≠ v.place := by rintro rfl; exact hw rfl
    exact Place.readG_postG_of_ne this x)

lemma good_bad {p : Primes} (hp : p ∈ S) (v : Spot K (some p)) :
    Disjoint {v.place} (badPlaces K S) := by
  refine Set.disjoint_singleton_left.mpr ?_
  rintro ⟨q, hq, e⟩; cases e
  exact hq hp

open Amp
theorem act (hf : Singer S ω t f) {A : Amp (GL2 (Ade K))} (hA : A.Local (badPlaces K S)) :
    Singer S ω t (A.act f) where
  continuous := A.continuous_act hf.continuous
  bounded := by
    obtain ⟨C, h⟩ := hf.bounded
    obtain ⟨B, u, _, k⟩ := A.bounded
    exact ⟨_, fun x => k.le (hf.continuous.comp (by fun_prop))
      ((norm_nonneg _).trans (h 1)) (fun _ _ => h _)⟩
  rational := by simp [Amp.act, mul_assoc, hf.rational]
  center z x := by
    have := hf.continuous
    unfold Amp.act
    rw [← eval_left _ _ (show Continuous (fun y => f (x * y)) from hf.continuous.comp (continuous_const.mul continuous_id))]
    refine congrArg A (funext fun y => ?_)
    rw [mul_assoc, (scalar_commute y _).eq, ← mul_assoc, hf.center]
  knob v h := by
    rw [← mul_act _ _ hf.continuous, ((ade_sky v h).commute hA (sky_bad ..)).eq,
      mul_act _ _ hf.continuous, hf.knob]
  sph p hp v := by
    rw [← mul_act _ _ hf.continuous, (v.eK_local.commute hA (good_bad hp _)).eq,
      mul_act _ _ hf.continuous, hf.sph p hp]
  tone p hp v := by
    rw [← mul_act _ _ hf.continuous, (v.T_local.commute hA (good_bad hp _)).eq,
      mul_act _ _ hf.continuous, hf.tone p hp, act_smul _ _ hf.continuous]
  cusp := by
    have := hf.continuous
    intro g
    simp only [Amp.act, mul_assoc]
    rw [swap _ _ (hf.continuous.comp ((GL2.continuous_upper.comp continuous_fst).mul (continuous_const.mul continuous_snd)))]
    simp [hf.cusp _]

theorem smul (hf : Singer S ω t f) (c : ℂ) : Singer S ω t (c • f) := by
  simpa only [smul_act, one_act hf.continuous] using hf.act ((Local.one _).smul c)

theorem shift (hf : Singer S ω t f) {y} (hy : Rooted (badPlaces K S) y) :
    Singer S ω t (fun x => f (x*y)) := by
  rw [← funext (point_act y hf.continuous)]
  exact hf.act (.point hy)

lemma root (hf : Singer S ω t f) : LyricRoot f := hf.rational

lemma vv_upper (hf : Singer S ω t f) (x g) :
    voice f (upper x * g) = Ade.ψ x * voice f g :=
  voice_upper hf.continuous hf.root ..

lemma vv_fixed (hf : Singer S ω t f) {A : Amp (GL2 (Ade K))} (h : A.act f = f) :
    A.act (voice f) = voice f := by rw [← voice_act _ hf.continuous, h]

lemma vv_tone (hf : Singer S ω t f) (p) (hp : p ∈ S) (v) :
    (v : Spot K (some p)).T.act (voice f) = t p v • voice f := by
  rw [← voice_act _ hf.continuous, hf.tone p hp, voice_smul _ hf.continuous]

lemma vv_center (hf : Singer S ω t f) (z x) :
    voice f (x * scalar z) = ω z * voice f x := by
  rw [← voice_shift, show (fun y => f (y * scalar z)) = ω z • f from funext (hf.center z),
    voice_smul _ hf.continuous]
  rfl

lemma vv_ball (hf : Singer S ω t f) {p} (hp : p ∈ S) (v : Spot K (some p)) :
    ∀ g, ∀ k ∈ v.ballG, voice f (g * v.place.postG k) = voice f g :=
  (v.eK_act_fixed (continuous_voice hf.continuous)).mp (hf.vv_fixed (hf.sph _ hp v))
end Singer
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Bessel -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace VoiceScale
open Amp Finset
open scoped Classical

def mode (a : K) (x : Ade K) : ℂ := Ade.ψ (Ade.diag a * x)

lemma continuous_mode (a : K) : Continuous (mode a) :=
  Ade.continuous_ψ.comp (continuous_const.mul continuous_id)
@[simp] lemma norm_mode (a : K) (x) : ‖mode a x‖ = 1 := Ade.norm_ψ _
lemma periodic (a : K) : HoloPeriodic (mode a) := by
  intro b x
  rw [mode, mul_add, AddChar.map_add_eq_mul, ← map_mul Ade.diag, Ade.ψ_diag, one_mul]
  rfl

lemma mode_mean (a : K) : holoMean K (mode a) = if a = 0 then 1 else 0 := by
  rcases eq_or_ne a 0 with rfl|n
  · unfold mode; simp [holoMean_const]
  rw [ite_eq_right n]
  by_contra h
  apply n
  apply Ade.diag.injective
  rw [map_zero]
  apply Ade.zero_of_ψ
  intro x
  apply mul_right_cancel₀ h
  rw [one_mul]
  rw [← eval_left _ _ (continuous_mode _)]
  convert holoMean_shift (continuous_mode a) (periodic a) x using 2
  funext y
  simp [mode, mul_add, AddChar.map_add_eq_mul]

def coeff (a : K) (f : Ade K → ℂ) : ℂ :=
  holoMean K fun x => star (mode a x) * f x

lemma star_mode (a : K) (x) : star (mode a x) = Ade.ψ (-(Ade.diag a*x)) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (Ade.norm_ψ _)]
  rfl

lemma coeff_mode (a b : K) :
    coeff a (mode b) = if a = b then 1 else 0 := by
  have e (x) : star (mode a x)*mode b x = mode (b-a) x := by
    rw [star_mode, mode, mode, ← AddChar.map_add_eq_mul, map_sub, sub_mul]
    rw [neg_add_eq_sub]
  simp only [coeff, e, mode_mean, sub_eq_zero]
  rw [eq_comm (a := a)]

variable {I : Type*}
def wave (r : I → K) (c : I → ℂ) (s : Finset I) (x) :=
  ∑ i ∈ s, c i * mode (r i) x

lemma continuous_wave (r : I → K) (c) (s) : Continuous (wave r c s) := by
  unfold wave
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (continuous_const.mul (continuous_mode (r i))).add ih

lemma coeff_wave (a : K) (r : I → K) (c) (s) :
    coeff a (wave r c s) = ∑ i ∈ s, if a = r i then c i else 0 := by
  simp only [coeff, wave, mul_sum, mul_left_comm _ (c _)]
  rw [eval_sum _ s (F := fun i x => c i * (star (mode a x)*mode (r i) x)) (fun i _ => continuous_const.mul ((continuous_star.comp (continuous_mode a)).mul (continuous_mode (r i))))]
  refine sum_congr rfl (fun i _ => ?_)
  rw [eval_left _ _ (show Continuous (fun x => star (mode a x) * mode (r i) x) from (continuous_star.comp (continuous_mode a)).mul (continuous_mode (r i)))]
  change c i * coeff a (mode (r i)) = _
  rw [coeff_mode, mul_ite, mul_one, mul_zero]

private lemma mix {f : Ade K → ℂ} (hf : Continuous f) (r : I → K) (c) (s)
    (h : ∀ i ∈ s, coeff (r i) f = c i) :
    (holoMean K (fun x => star (wave r c s x)*f x)).re = ∑ i ∈ s, ‖c i‖^2 := by
  simp only [wave, star_sum, star_mul', sum_mul, mul_assoc]
  rw [eval_sum _ s (F := fun i x => star (c i) * (star (mode (r i) x)*f x)) (fun i _ => continuous_const.mul ((continuous_star.comp (continuous_mode (r i))).mul hf)), Complex.re_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [eval_left _ _ (show Continuous (fun x => star (mode (r i) x) * f x) from (continuous_star.comp (continuous_mode (r i))).mul hf)]
  change (star (c i) * coeff (r i) f).re = _
  rw [h i hi, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma cplx (a b : ℂ) (C : ℝ) (h : ‖b‖ ≤ C) :
    0 ≤ ((C^2 : ℝ) + star a * a - (star a*b + star a*b) : ℂ).re := by
  have u : (star a*b).re ≤ ‖a‖*C := (Complex.re_le_norm (star a*b)).trans (by
    rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
    Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [Complex.star_def] at u
  linarith [sq_nonneg (‖a‖-C)]

lemma bessel {f : Ade K → ℂ} (hf : Continuous f) (C : ℝ) (b : ∀ x, ‖f x‖ ≤ C)
    {r : I → K} (inj : Function.Injective r) (s : Finset I) :
    ∑ i ∈ s, ‖coeff (r i) f‖^2 ≤ C^2 := by
  let c (i) := coeff (r i) f
  have cw : Continuous (wave r c s) := continuous_wave r c s
  have h1 : Continuous (fun x => star (wave r c s x) * wave r c s x) := (continuous_star.comp cw).mul cw
  have h2 : Continuous (fun x => star (wave r c s x) * f x) := (continuous_star.comp cw).mul hf
  have h1' : Continuous (fun x => ((C^2 : ℝ) : ℂ) + star (wave r c s x) * wave r c s x) := continuous_const.add h1
  have h2' : Continuous (fun x => star (wave r c s x) * f x + star (wave r c s x) * f x) := h2.add h2
  have n := (holoMean_spec K).nonneg (f := fun x =>
    (C^2 : ℝ) + star (wave r c s x)*wave r c s x -
      (star (wave r c s x)*f x + star (wave r c s x)*f x))
    (h1'.sub h2') (fun x => cplx _ _ _ (b x))
  rw [eval_sub _ h1' h2', eval_add _ continuous_const h1,
    eval_add _ h2 h2, holoMean_const,
    Complex.sub_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
    mix hf _ _ _ (by intros; rfl),
    mix (continuous_wave ..) _ _ _ (by intro i hi; simp [coeff_wave, inj.eq_iff, hi])] at n
  change ∑ i ∈ s, ‖c i‖^2 ≤ _
  linarith

lemma series {f : Ade K → ℂ} (hf : Continuous f) (pf : HoloPeriodic f)
    (r : I → K) (c : I → ℂ)
    (form : ∀ y, HasSum (fun i => c i * mode (r i) (Ade.send none y)) (f (Ade.send none y)))
    (a : K) :
    coeff a f = ∑' i, if a = r i then c i else 0 := by
  have sm : Summable c := by simpa [mode] using (form 0).summable
  let g (x) := ∑' i, c i * mode (r i) x
  have t : TendstoUniformly (wave r c) g atTop :=
    tendstoUniformly_tsum sm.norm (fun i x => by simp)
  have eq : g = f := by
    have cg := t.continuous (Eventually.of_forall (fun _ => continuous_wave ..)).frequently
    funext x
    refine (Ade.strong K).induction_on x (isClosed_eq cg hf) ?_
    rintro ⟨b, y⟩
    dsimp only [g]
    simp only [periodic _ _ _, pf b, (form y).tsum_eq]
  rw [eq] at t
  symm
  apply HasSum.tsum_eq
  change Tendsto (fun s => ∑ i ∈ s, _) atTop _
  simp_rw [← coeff_wave]
  rw [Metric.tendsto_nhds]
  obtain ⟨_, _, b⟩ := (holoMean_spec K).bound
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp t (ε/2) (half_pos hε)] with s hs
  have hcm : Continuous (fun x => star (mode a x) * wave r c s x) :=
    (continuous_star.comp (continuous_mode a)).mul (continuous_wave r c s)
  have hcf : Continuous (fun x => star (mode a x) * f x) :=
    (continuous_star.comp (continuous_mode a)).mul hf
  rw [dist_comm, dist_eq_norm_sub, coeff, coeff, ← eval_sub _ hcf hcm]
  refine lt_of_le_of_lt (b.le (show Continuous (fun x => star (mode a x) * f x - star (mode a x) * wave r c s x) from hcf.sub hcm) (half_pos hε).le ?_) (by simpa)
  intro x _
  rw [← mul_sub, norm_mul, norm_star, norm_mode, one_mul, ← dist_eq_norm_sub]
  exact (hs x).le

lemma diagonal {f : GL2 (Ade K) → ℂ} (hf : Continuous f) (rf : LyricRoot f)
    (a : Kˣ) (x) :
    voice f (diagA (Ade.diagU a)*x) = coeff a.val (fun y => f (upper y * x)) := by
  simp only [voice_diagonal hf rf, coeff, star_mode]
end VoiceScale
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Meter -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse

def zen : Spot ℚ none := default

def crown : GL2 ℝ →* GL2 (Ade ℚ) :=
  zen.place.postG.comp (GL2.map (algebraMap ℝ zen.F))

def crest : ℝˣ →* (Ade ℚ)ˣ :=
  zen.place.postU.comp (Units.map (algebraMap ℝ zen.F))

abbrev liftU : ℚˣ →* ℝˣ := Units.map (Rat.castHom ℝ)

lemma crown_diagA (u) : crown (diagA u) = diagA (crest u) := by simp [crown, crest]

lemma arch_unique {w : Place ℚ} (e : w.row = none) : w = zen.place := by
  rcases w with ⟨_, v⟩; cases e
  exact congrArg Spot.place (Subsingleton.elim v zen)

lemma crown_root (x) : Rooted (sky ℚ) (crown x) := by
  intro w hw
  exact Place.readG_postG_of_ne (show w ≠ zen.place by rintro rfl; exact hw rfl) _

lemma real_alg (x : ℝ) : (zen.real zen.deg_rat).symm x = algebraMap ℝ _ x := by
  rw [Spot.real_def]; exact Spot.ground_symm ..

lemma alg_real (x) : algebraMap ℝ _ (zen.real zen.deg_rat x) = x := by
  rw [← real_alg, RingEquiv.symm_apply_apply]

lemma crown_full {g} (h : Rooted (sky ℚ) g) : ∃ x, crown x = g := by
  let y := zen.place.readG g
  refine ⟨GL2.map (zen.real zen.deg_rat).toRingHom y, Ade.ext_readG fun w => ?_⟩
  by_cases hw : w ∈ sky ℚ
  · rw [arch_unique hw, crown, MonoidHom.comp_apply, Place.readG_postG]
    apply GL2.ext <;> exact alg_real _
  · exact (crown_root _ w hw).trans (h w hw).symm

lemma continuous_crown : Continuous crown :=
  zen.place.continuous_postG.comp (GL2.continuous_map (continuous_algebraMap ℝ _))

def staff : ℚˣ →* (Ade ℚ)ˣ := Ade.diagU / crest.comp liftU

lemma split (a : ℚˣ) : Ade.diagU a = staff a * crest (liftU a) := by simp [staff]

lemma crest_zen (u) :
    (zen.place.readU (crest u)).val = algebraMap ℝ zen.F u.val := by
  simp [crest]

lemma staff_zen (a) : zen.place.readU (staff a) = 1 := by
  simp [staff, crest, liftU, div_eq_one]
  ext; simp

lemma not_zen {p} (v : Spot ℚ (some p)) : v.place ≠ zen.place :=
  fun h => by cases congrArg Place.row h

lemma staff_fin {p : Primes} (v : Spot ℚ (some p)) (a) :
    (v.place.readU (staff a)).val = (a.val : v.F) := by
  simp [staff, crest, Place.read_post_of_ne (not_zen v)]

def chime (x : ℝ) := zen.place.send (algebraMap ℝ _ x)

lemma chime_full (y : B ℚ none) : ∃ x, Ade.send none y = chime x := by
  refine ⟨zen.real zen.deg_rat (zen.read y), ?_⟩
  rw [chime, alg_real, Place.send_def]
  congr 1
  refine B.ext_spot (fun v => ?_)
  rw [Subsingleton.elim v zen]
  exact (zen.read_send _).symm

lemma crown_upper (x) : crown (upper x) = upper (chime x) := by simp [crown, chime]

lemma mode_chime (x) (n : ℕ) :
    VoiceScale.mode (K := ℚ) n (chime x) =
      Complex.exp (2*Real.pi*Complex.I*n*x) := by
  rw [VoiceScale.mode, chime, map_natCast, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul,
    Place.ψ_send]
  have := zen.ψ_scalar (n • x)
  rw [zen.deg_rat, Nat.cast_one, one_mul, Ground.ψ_none] at this
  refine this.trans ?_
  push_cast
  ring_nf

def note (f : GL2 (Ade ℚ) → ℂ) (a : ℚˣ) (g) :=
  voice f (diagA (staff a) * crown g)

lemma note_coeff {f : GL2 (Ade ℚ) → ℂ} (hf : Continuous f) (rf : LyricRoot f) (a) (g) :
    note f a (diagA (liftU a) * g) =
      VoiceScale.coeff a.val (fun y => f (upper y * crown g)) := by
  rw [← VoiceScale.diagonal hf rf, note, split, map_mul, map_mul, crown_diagA, mul_assoc]

lemma note_one (f) (g) : note f 1 g = voice f (crown g) := by simp [note]

lemma staff_crown (a : ℚˣ) (g) : Commute (diagA (staff a)) (crown g) := by
  apply Rooted.commute (S := (sky ℚ)ᶜ) _ (crown_root _) disjoint_compl_left
  intro w hw
  rw [arch_unique (Classical.byContradiction hw), map_diagA]
  change diagA (zen.place.readU (staff a)) = 1
  rw [staff_zen, map_one]
end Verse
end OAI.NumberTheory.RankCircuits.LT
end
end
end

