import Conjectures.Bsd.LfunctionRational.Part103
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part91
import Conjectures.Bsd.LfunctionRational.Part92
import Conjectures.Bsd.LfunctionRational.Part93
import Conjectures.Bsd.LfunctionRational.Part94
import Conjectures.Bsd.LfunctionRational.Part95
import Conjectures.Bsd.LfunctionRational.Part97
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Group.Units

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Pulse -/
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

abbrev flip := Ade.map t.job

lemma flip_flip (x : Ade L) : t.flip (t.flip x) = x := by
  have h := t.jobA_d x
  rw [t.two] at h
  exact h

lemma i_NA₂ (x : Ade L) :
    Ade.map t.i (t.NA x) = x * t.flip x := by
  rw [t.i_NA,t.two,Finset.prod_range_succ,Finset.prod_range_one]
  rfl

variable (v : Spot K r)

def twin (w : t.Over v) : t.Over v :=
  ⟨w.val.under t.job, (t.under_job_i _).trans w.property⟩

lemma twin_twin (w : t.Over v) : t.twin v (t.twin v w) = w := by
  have h := t.under_job_d w.val
  rw [t.two] at h
  exact Subtype.ext h

def bar : t.J v →+* t.J v :=
  RingHom.pi fun w =>
    (Spot.map t.job (show w.val.under _ = (t.twin v w).val by rfl)).comp
      (Pi.evalRingHom _ (t.twin v w))

lemma bar_apply (x : t.J v) (w : t.Over v) :
    t.bar v x w = Spot.map t.job (show w.val.under _ = (t.twin v w).val by rfl)
      (x (t.twin v w)) := by rfl

lemma bar_ear (x : Ade L) :
    t.bar v (t.ear v x) = t.ear v (t.flip x) := by
  funext w
  rw [bar_apply,ear_apply,ear_apply,Place.read_def,Place.read_def,flip,Ade.map_apply]
  exact Spot.map_read ..

lemma bar_bar (x : t.J v) : t.bar v (t.bar v x) = x := by
  obtain ⟨x,rfl⟩ := t.ear_surj v x
  rw [bar_ear,bar_ear,flip_flip]

lemma norm_bar (x : t.J v) : ‖t.bar v x‖ = ‖x‖ := by
  have h y : ‖t.bar v y‖ ≤ ‖y‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro w
    rw [bar_apply,Spot.map_norm]
    exact norm_le_pi_norm ..
  exact (h _).antisymm (by simpa only [bar_bar] using h (t.bar v x))

lemma bar_ι (x : v.F) : t.bar v (t.ι v x) = t.ι v x := by
  rw [← v.place.read_post x,ι_ear,bar_ear,flip,Flight.jobA_i]

def q : t.J v →* v.F :=
  v.place.read.toMonoidHom.comp (t.NA.comp (t.post v))

lemma q_def (x : t.J v) : t.q v x = v.place.read (t.NA (t.post v x)) := by rfl

lemma continuous_q : Continuous (t.q v) :=
  v.place.continuous_read.comp ((Ade.continuous_normMap _).comp (t.continuous_post v))

lemma ι_q (x : t.J v) : t.ι v (t.q v x) = x * t.bar v x := by
  rw [q_def,ι_ear,i_NA₂,map_mul, ← bar_ear,ear_post]

lemma q_ear (x : Ade L) :
    t.q v (t.ear v x) = v.place.read (t.NA x) := by
  apply t.ι_inj v
  rw [ι_q,ι_ear,i_NA₂,map_mul,bar_ear]

lemma q_ι (x : v.F) : t.q v (t.ι v x) = x ^ 2 := by
  apply t.ι_inj v
  rw [ι_q,bar_ι,map_pow,sq]

lemma norm_q_le (x : t.J v) : ‖t.q v x‖ ≤ ‖x‖^2 := by
  rw [← t.norm_ι v (t.q v x),ι_q,sq]
  simpa only [norm_bar] using norm_mul_le x (t.bar v x)

lemma q_zero : t.q v 0 = 0 :=
  norm_eq_zero.mp (le_antisymm (by simpa using t.norm_q_le v 0) (norm_nonneg _))

lemma q_neg (x : t.J v) : t.q v (-x) = t.q v x := by
  apply t.ι_inj v
  rw [ι_q,ι_q,map_neg,neg_mul_neg]

lemma NA_post (x : t.J v) :
    t.NA (t.post v x) = v.place.post (t.q v x) := by
  apply Ade.ext_place
  intro w
  by_cases h : w = v.place
  · subst w; rw [Place.read_post,q_def]
  · rw [Place.read_post_of_ne h]
    change w.spot.place.read _ = _
    rw [← q_ear,t.ear_post_ne (v':=w.spot) h,map_one]

lemma q_prod (x : t.J v) :
    t.q v x = ∏ w : t.Over v, t.NSpot w.property (x w) := by
  rw [q_def,post_def,map_prod,map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Flight.NA, Ade.normMap_spot _ w.property,Place.read_post]

abbrev qU := Units.map (t.q v)

lemma NAU_postU (x : (t.J v)ˣ) :
    t.NAU (t.postU v x) = v.place.postU (t.qU v x) :=
  Units.ext (t.NA_post ..)

def cross (x y : t.J v) :=
  t.q v (x+y) - t.q v x - t.q v y

lemma q_add (x y : t.J v) :
    t.q v (x+y) = t.q v x + t.q v y + t.cross v x y := by
  unfold cross; ring

lemma continuous_cross {X : Type} [TopologicalSpace X]
    {x y : X → t.J v} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => t.cross v (x z) (y z)) := by
  unfold cross
  exact (((t.continuous_q v).comp (hx.add hy)).sub ((t.continuous_q v).comp hx)).sub
    ((t.continuous_q v).comp hy)

lemma ι_cross (x y : t.J v) :
    t.ι v (t.cross v x y) = x * t.bar v y + t.bar v x * y := by
  simp only [cross,map_sub,ι_q,map_add]
  ring

lemma cross_comm (x y : t.J v) : t.cross v x y = t.cross v y x := by
  unfold cross
  rw [add_comm]; ring

lemma cross_add (x y z : t.J v) :
    t.cross v x (y+z) = t.cross v x y + t.cross v x z := by
  apply t.ι_inj v
  simp only [ι_cross,map_add]
  ring

lemma cross_zero (x : t.J v) : t.cross v x 0 = 0 := by simp [cross,q_zero]

lemma cross_right (x : t.J v) (a : v.F) (y : t.J v) :
    t.cross v x (t.ι v a * y) = a * t.cross v x y := by
  apply t.ι_inj v
  simp only [ι_cross,map_mul,bar_ι]
  ring

lemma cross_left (a : v.F) (x y : t.J v) :
    t.cross v (t.ι v a * x) y = a * t.cross v x y := by
  rw [cross_comm,cross_right,cross_comm]

lemma cross_mul (h x y : t.J v) :
    t.cross v (h*x) (h*y) = t.q v h * t.cross v x y := by
  rw [cross, ← mul_add, map_mul,map_mul,map_mul,cross]
  ring

lemma cross_ear (x y : Ade L) :
    t.cross v (t.ear v x) (t.ear v y) =
      v.place.read (t.NA (x+y) - t.NA x - t.NA y) := by
  rw [cross,← map_add,q_ear,q_ear,q_ear,map_sub,map_sub]

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Tremolo -/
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


lemma ψ_trace {x : Ade L} {a : Ade K}
    (h : Ade.map t.i a = x + t.flip x) : Ade.ψ a = Ade.ψ x := by
  rw [Ade.ψ_rows,Ade.ψ_rows]
  congr 1
  funext r
  rw [B.ψ_def,B.ψ_def]
  exact congrArg _ (t.trace_eq (by
    rw [t.two,Finset.sum_range_succ,Finset.sum_range_one]
    have e := congrArg (fun z : Ade L => z r) h
    simpa only [Function.iterate_zero_apply,Function.iterate_one,flip, Ade.add_apply,Ade.map_apply] using e))

lemma ψ_cross (x y : Ade L) (d : Ade K) :
    Ade.ψ (d * (t.NA (x+y) - t.NA x - t.NA y)) =
      Ade.ψ (x * (Ade.map t.i d * t.flip y)) := by
  apply t.ψ_trace
  simp only [map_mul,map_sub,i_NA₂,map_add,flip_flip]
  rw [show t.flip (Ade.map t.i d) = _ from t.jobA_i d]
  ring

variable (v : Spot K r)

lemma ψ_send (x : t.J v) :
    Ade.ψ (t.send v x) = ∏ w : t.Over v, w.val.ψ (x w) := by
  rw [send_def]
  induction (Finset.univ : Finset (t.Over v)) using Finset.induction_on with
  | empty => simp
  | @insert w s h ih =>
      rw [Finset.sum_insert h, Finset.prod_insert h,
          AddChar.map_add_eq_mul,Place.ψ_send,ih]


lemma ψ_cross_slot (x y : t.J v) :
    v.ψ (t.cross v x y) = Ade.ψ (t.send v (x * t.bar v y)) := by
  obtain ⟨y,rfl⟩ := t.ear_surj v y
  have e : t.NA (t.send v x + y) - t.NA (t.send v x) - t.NA y =
      v.place.send (t.cross v x (t.ear v y)) := by
    apply Ade.ext_place
    intro w
    by_cases hw : w = v.place
    · subst w
      rw [Place.read_send,← cross_ear,ear_send]
    · rw [Place.read_send_of_ne hw]
      change w.spot.place.read _ = _
      rw [← cross_ear, t.ear_send_ne (v':=w.spot) hw,cross_comm,cross_zero]
  have h := t.ψ_cross (t.send v x) y 1
  rw [one_mul,e, Place.ψ_send,map_one,one_mul,send_mul,← bar_ear] at h
  exact h

lemma zero_of_ψ_cross (x : t.J v) (h : ∀ y, v.ψ (t.cross v x y) = 1) : x = 0 := by
  have z : t.send v x = 0 := Ade.zero_of_ψ _ fun y => by
    have := h (t.bar v (t.ear v y))
    rw [ψ_cross_slot,bar_bar,← send_mul] at this
    exact this
  rw [← t.ear_send v x,z,map_zero]

lemma test_cross (x : t.J v) (C : ℝ)
    (h : ∀ y, ‖y‖ ≤ C → v.ψ (t.cross v x y) = 1)
    (w : t.Over v) (z : w.val.F) (hz : ‖z‖ ≤ C) :
    w.val.ψ (x w * z) = 1 := by
  let y : t.J v := Pi.single w z
  have hy : ‖y‖ ≤ C := by
    have hc := (norm_nonneg _).trans hz
    rw [pi_norm_le_iff_of_nonneg hc]
    intro a
    by_cases e : a = w
    · subst a; simpa [y]
    · simpa [y,e]
  have := h (t.bar v y) (by rwa [norm_bar])
  rw [ψ_cross_slot,bar_bar, ψ_send,Finset.prod_eq_single w] at this
  · simpa [y] using this
  · intro b _ ne
    simp [y,ne]
  · simp

lemma bounded_dual {S : Set (t.J v)} (hS : S ∈ 𝓝 0) :
    ∃ C, ∀ x, (∀ y ∈ S, v.ψ (t.cross v x y) = 1) → ‖x‖ ≤ C := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  choose c hc using fun w : t.Over v =>
    w.val.bounded_dual (Metric.closedBall_mem_nhds (0 : w.val.F) hr)
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨max C 0, fun x hx => (pi_norm_le_iff_of_nonneg (le_max_right ..)).mpr ?_⟩
  intro w
  refine (hc w _ ?_).trans ((hC (Set.mem_range_self _)).trans (le_max_left ..))
  intro z hz
  exact t.test_cross v x r (fun y hy => hx y (hs (by simpa))) w z (by simpa using hz)

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Sustain -/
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


open MeasureTheory
open scoped ENNReal

variable (v : Spot K r)

def breath : Measure (t.J v) := Measure.pi (fun _ => Measure.addHaar)

instance : Measure.IsAddHaarMeasure (t.breath v) :=
  inferInstanceAs (Measure.IsAddHaarMeasure (Measure.pi (fun _ : t.Over v => (Measure.addHaar : Measure _))))

lemma slot_mass (x : t.J v) :
    v.mass (t.q v x) = ∏ w : t.Over v, w.val.mass (x w) := by
  rw [q_prod, Spot.mass,norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun w _ => Spot.normMap_mass ..

lemma eval_unit (u : (t.J v)ˣ) (w : t.Over v) : u.val w ≠ 0 :=
  (u.isUnit.map (Pi.evalRingHom (fun a : t.Over v => a.val.F) w)).ne_zero

lemma q_unit (u : (t.J v)ˣ) : t.q v u.val ≠ 0 := (t.qU v u).ne_zero

lemma mass_unit (u : (t.J v)ˣ) : 0 < v.mass (t.q v u.val) :=
  pow_pos (norm_pos_iff.mpr (t.q_unit v u)) _

lemma scale (u : (t.J v)ˣ) :
    t.breath v = ENNReal.ofReal (v.mass (t.q v u.val)) • (t.breath v).map (u.val * ·) := by
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop)
      (MeasurableSet.univ_pi hs)]
  have : (u.val * ·) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun w => (u.val w * ·) ⁻¹' s w) := rfl
  rw [this,breath,Measure.pi_pi,slot_mass,ENNReal.ofReal_prod_of_nonneg,
      ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Spot.measure_mul _ _ (t.eval_unit v u w),
      Set.image_preimage_eq _]
    exact mul_left_surjective₀ (t.eval_unit v u w)
  intro w _
  exact pow_nonneg (norm_nonneg _) _

lemma scale_setIntegral (u : (t.J v)ˣ) (S : Set (t.J v)) (f : t.J v → ℂ) :
    (∫ x in S, f x ∂(t.breath v)) =
      v.mass (t.q v u.val) * ∫ x in (u.val * ·) ⁻¹' S, f (u.val * x) ∂(t.breath v) := by
  have hm : MeasurableEmbedding (u.val * ·) :=
    (Homeomorph.smul (α:=t.J v) u).measurableEmbedding
  conv_lhs => rw [t.scale v u]
  rw [Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (t.mass_unit v u).le, Complex.real_smul,
      hm.setIntegral_map]

lemma scale_integral (u : (t.J v)ˣ) (f : t.J v → ℂ) :
    (∫ x, f x ∂(t.breath v)) =
      v.mass (t.q v u.val) * ∫ x, f (u.val * x) ∂(t.breath v) := by
  simpa using t.scale_setIntegral v u Set.univ f

lemma scale_integrable (u : (t.J v)ˣ) {f : t.J v → ℂ}
    (hf : Integrable f (t.breath v)) :
    Integrable (fun x => f (u.val*x)) (t.breath v) := by
  have hm : MeasurableEmbedding (u.val * ·) :=
    (Homeomorph.smul (α:=t.J v) u).measurableEmbedding
  rw [t.scale v u,integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (t.mass_unit v u)).ne' ENNReal.ofReal_ne_top,
    hm.integrable_map_iff] at hf
  exact hf

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Note -/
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
variable (v : Spot K r)

def ping (d : v.F) (y x : t.J v) := v.ψ (- t.cross v y x / d)

lemma ping_def (d : v.F) (y x : t.J v) :
    t.ping v d y x = v.ψ (- t.cross v y x / d) := by rfl

lemma continuous_ping (d : v.F)
    {X : Type} [TopologicalSpace X] {y x : X → t.J v}
    (hy : Continuous y) (hx : Continuous x) :
    Continuous fun z => t.ping v d (y z) (x z) := by
  unfold ping
  exact v.continuous_ψ.comp ((t.continuous_cross v hy hx).neg.div_const _)

lemma norm_ping (d : v.F) (y x : t.J v) : ‖t.ping v d y x‖ = 1 := v.norm_ψ _

lemma ping_comm (d : v.F) (y x : t.J v) : t.ping v d y x = t.ping v d x y := by
  rw [ping_def,ping_def,cross_comm]

lemma ping_add (d : v.F) (y x z : t.J v) :
    t.ping v d y (x+z) = t.ping v d y x * t.ping v d y z := by
  simp only [ping_def,cross_add,neg_add,add_div, AddChar.map_add_eq_mul]

def whirl (d : v.F) (f : t.J v → ℂ) (y : t.J v) :=
  ∫ x, t.ping v d y x * f x ∂(t.breath v)

lemma whirl_def (d : v.F) (f : t.J v → ℂ) (y : t.J v) :
    t.whirl v d f y = ∫ x, t.ping v d y x * f x ∂(t.breath v) := by rfl


structure Note where
  play : GL2 v.F → t.J v → ℂ
  cont : Continuous (Function.uncurry play)
  integrable (g : GL2 v.F) : Integrable (play g) (t.breath v)
  play_diagA (u : v.Fˣ) (g : GL2 v.F) (x : t.J v) : play (diagA u * g) x = play g x
  play_upper (u : v.F) (g : GL2 v.F) (x : t.J v) :
    play (upper u * g) x = v.ψ (u * t.q v x / (det g : v.F)) * play g x
  play_lower (u : v.F) (g : GL2 v.F) (y : t.J v) :
    t.whirl v (det g) (play (lower u * g)) y =
      v.ψ (-u * t.q v y / (det g : v.F)) * t.whirl v (det g) (play g) y
  nonneg (x : t.J v) : 0 ≤ play 1 x
  pos : 0 < play 1 1

lemma Note.continuous_play {t : Duet K L} {v : Spot K r} (n : t.Note v)
    {X : Type} [TopologicalSpace X] {g : X → GL2 v.F} {x : X → t.J v}
    (hg : Continuous g) (hx : Continuous x) :
    Continuous (fun z => n.play (g z) (x z)) :=
  n.cont.comp (hg.prodMk hx)

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Reed -/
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

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {Z : Type}


lemma lc_eventually {f : X → Y → Z} (hf : IsLocallyConstant (Function.uncurry f))
    {s : Set Y} (hs : IsCompact s) (x : X) :
    ∀ᶠ w in 𝓝 x, ∀ y ∈ s, f w y = f x y := by
  apply hs.eventually_forall_of_forall_eventually
  intro y _
  filter_upwards [hf.eventually_eq (x,y), (hf.comp_continuous
    (continuous_const (y:=x) |>.prodMk (continuous_snd (X:=X)))).eventually_eq (x,y)]
    with z e h
  exact e.trans h.symm
end

structure Reed (f : t.J v → ℂ) : Prop where
  lc : IsLocallyConstant f
  supp : HasCompactSupport f

lemma reed_zero : t.Reed v (fun _ => 0) := ⟨.zero, .zero⟩

lemma reed_ind {C : Set (t.J v)} (hc : IsCompact C) (ho : IsOpen C) :
    t.Reed v (C.indicator 1) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_,
    .of_support_subset_isCompact hc Set.support_indicator_subset⟩
  by_cases h : x ∈ C
  · filter_upwards [ho.mem_nhds h] with y hy using by simp [hy,h]
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h] with y hy
  rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem h]

lemma ping_lc (d : v.F) : IsLocallyConstant (Function.uncurry (t.ping v d)) := by
  unfold Function.uncurry
  simp only [ping_def]
  exact v.isLocallyConstant_ψ.comp_continuous <|
    (t.continuous_cross v continuous_fst continuous_snd).neg.div_const d

lemma whirl_zero (d : v.F) :
    t.whirl v d (fun _ => 0) = (fun _ => 0) := by
  ext1; simp [whirl_def]

lemma whirl_const_mul (d : v.F) (c : ℂ) (f : t.J v → ℂ) (y : t.J v) :
    t.whirl v d (fun x => c * f x) y = c * t.whirl v d f y := by
  rw [whirl_def,whirl_def, ← integral_const_mul]
  congr 1; ext1; ring

variable {t v} {f g : t.J v → ℂ}

lemma Reed.cont (hf : t.Reed v f) : Continuous f := hf.lc.continuous

lemma Reed.integ (hf : t.Reed v f) : Integrable f (t.breath v) :=
  hf.cont.integrable_of_hasCompactSupport hf.supp

lemma Reed.mul (hf : t.Reed v f) (hg : IsLocallyConstant g) :
    t.Reed v (fun x => g x * f x) :=
  ⟨hg.mul hf.lc,hf.supp.mul_left⟩

lemma Reed.const_mul (hf : t.Reed v f) (c : ℂ) :
    t.Reed v (fun x => c * f x) := hf.mul (.const _)

lemma Reed.scale (hf : t.Reed v f) (u : (t.J v)ˣ) :
    t.Reed v (fun x => f (u.val * x)) :=
  ⟨hf.lc.comp_continuous (continuous_const.mul continuous_id'),
   hf.supp.comp_homeomorph (Homeomorph.smul u)⟩

lemma Reed.ping (hf : t.Reed v f) (d : v.F) (y : t.J v) :
    t.Reed v (fun x => t.ping v d y x * f x) :=
  hf.mul (by
    have h : t.ping v d y = fun x => v.ψ (-t.cross v y x / d) := funext fun x => t.ping_def v d y x
    rw [h]
    exact v.isLocallyConstant_ψ.comp_continuous ((t.continuous_cross v continuous_const continuous_id).neg.div_const d))

lemma Reed.add (hf : t.Reed v f) (hg : t.Reed v g) :
    t.Reed v (fun x => f x + g x) :=
  ⟨hf.lc.add hg.lc, hf.supp.add hg.supp⟩

lemma Reed.periods (hf : t.Reed v f) :
    ∀ᶠ z in 𝓝 0, ∀ x, f (x+z) = f x := by
  have h := lc_eventually (f := fun z x => f (x+z))
      (hf.lc.comp_continuous (continuous_snd.add continuous_fst)) hf.supp 0
  simp only [add_zero] at h
  have n : Tendsto (fun z : t.J v => -z) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : t.J v)
  filter_upwards [h, n.eventually h]
    with z hp hn x
  by_cases e : f x = 0
  · by_cases e' : f (x+z) = 0
    · rw [e',e]
    simpa using (hn (x+z) (subset_tsupport _ e')).symm
  exact hp x (subset_tsupport _ e)

lemma whirl_add (hf : t.Reed v f) (hg : t.Reed v g) (d : v.F) (y : t.J v) :
    t.whirl v d (fun x => f x + g x) y = t.whirl v d f y + t.whirl v d g y := by
  simp only [whirl_def,mul_add]
  exact integral_add (hf.ping ..).integ (hg.ping ..).integ


lemma ping_period {d : v.F} {y : t.J v} (hy : t.whirl v d f y ≠ 0)
    (z : t.J v) (hz : ∀ x, f (x+z) = f x) :
    t.ping v d y z = 1 := by
  refine mul_right_cancel₀ hy ?_
  rw [one_mul,whirl_def,← integral_const_mul]
  conv_rhs => rw [← integral_add_right_eq_self _ z]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [ping_add,hz]
  ring

lemma ping_shift {d : v.F} (hd : d ≠ 0) (y z : t.J v) :
    t.ping v d y (t.ι v (-d) * z) = v.ψ (t.cross v y z) := by
  rw [ping_def,cross_right]
  congr 1
  field_simp

set_option maxHeartbeats 600000 in
lemma Reed.whirl (hf : t.Reed v f) {d : v.F} (hd : d ≠ 0) :
    t.Reed v (t.whirl v d f) := by
  constructor
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_
    filter_upwards [lc_eventually (t.ping_lc v d) hf.supp y] with w hw
    rw [whirl_def,whirl_def]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    by_cases e : f x = 0
    · simp [e]
    rw [hw x (subset_tsupport _ e)]
  have n : Tendsto (fun z => t.ι v (-d) * z) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_const_nhds (x:= t.ι v (-d)) |>.mul (tendsto_id (α:=t.J v) (x:=𝓝 0))
  obtain ⟨C,hC⟩ := t.bounded_dual v (show {z | ∀ x, f (x+t.ι v (-d)*z) = f x} ∈ 𝓝 0
    from n.eventually hf.periods)
  refine .of_support_subset_isCompact (isCompact_closedBall 0 C) fun y hy => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hC y fun z hz => (ping_shift hd y z).symm.trans (ping_period hy _ hz)


lemma whirl_inj (hf : t.Reed v f) (hg : t.Reed v g) {d : v.F} (hd : d ≠ 0)
    (h : t.whirl v d f = t.whirl v d g) : f = g := by
  let P := fun φ => ∃ y, φ = t.ping v d y
  have cont y : Continuous (t.ping v d y) := t.continuous_ping v d continuous_const continuous_id'
  have z x : t.ping v d x 0 = 1 := by simp [ping_def,cross_zero]
  have nz x y : t.ping v d x y ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ping]; exact one_ne_zero)
  have T : Amp.Tests P := by
    constructor
    · rintro _ ⟨y,rfl⟩; exact cont y
    · exact ⟨0,funext fun x => by rw [ping_comm,z]⟩
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a+b,funext fun x => by rw [ping_comm,ping_comm _ _ _ b,
        ← ping_add,ping_comm]⟩
    · rintro _ ⟨a,rfl⟩
      refine ⟨-a, funext fun x => ?_⟩
      rw [ping_comm,ping_comm _ _ _ (-a)]
      apply mul_left_cancel₀ (nz x a)
      rw [← ping_add,add_neg_cancel,z,Complex.star_def,Complex.mul_conj,
          Complex.normSq_eq_norm_sq,norm_ping]
      simp
  have sep x y (e : ∀ φ, P φ → φ x = φ y) : x = y := by
    refine sub_eq_zero.mp <| t.zero_of_ψ_cross v _ fun z => ?_
    rw [← ping_shift hd,ping_comm]
    apply mul_right_cancel₀ (nz (t.ι v (-d) * z) y)
    rw [← ping_add,sub_add_cancel,one_mul]
    exact e _ ⟨_,rfl⟩
  have F := Amp.density_ofDensity (t.breath v) hf.cont hf.supp
  have G := Amp.density_ofDensity (t.breath v) hg.cont hg.supp
  have e : Amp.ofDensity (t.breath v) f = Amp.ofDensity (t.breath v) g := by
    apply T.ext_amp sep
    rintro _ ⟨y,rfl⟩
    rw [F.eval (cont y),G.eval (cont y)]
    simpa only [whirl_def,mul_comm] using congrFun h y
  rw [e] at F
  exact F.unique G

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Gauss -/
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

open scoped IsUltrametricDist

scoped instance : IsUltrametricDist (t.J v) where
  dist_triangle_max x y z := by
    simp only [dist_eq_norm]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro w
    have := IsUltrametricDist.dist_triangle_max (x w) (y w) (z w)
    simp only [dist_eq_norm] at this
    exact this.trans (max_le_max (norm_le_pi_norm (x-y) w) (norm_le_pi_norm (y-z) w))

def disk {X : Type} [NormedAddCommGroup X] [IsUltrametricDist X] (r : ℝ) (h : 0 ≤ r) :
          AddSubgroup X where
        carrier := Metric.closedBall 0 r
        zero_mem' := Metric.mem_closedBall_self h
  /- -/ add_mem' := by
          intro a b ha hb
          simp only [Metric.mem_closedBall,dist_zero_right] at *
          exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
        neg_mem' := by simp

lemma canvas {s : Set (t.J v)} (hs : IsCompact s) :
    ∃ C : AddSubgroup (t.J v), IsCompact (C : Set (t.J v)) ∧ s ⊆ C := by
  obtain ⟨r,h⟩ := hs.isBounded.subset_closedBall 0
  exact ⟨disk (max 0 r) (le_max_left ..),isCompact_closedBall ..,
    Set.Subset.trans h (Metric.closedBall_subset_closedBall (le_max_right ..))⟩


lemma slide {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [Measure.IsAddRightInvariant μ] (C : AddSubgroup X) {z : X}
    (hz : z ∈ C) (f : X → ℂ) :
    (∫ x in (C : Set X), f (x+z) ∂μ) = ∫ x in (C : Set X), f x ∂μ := by
  have pre : (· + z) ⁻¹' (C : Set X) = C := Set.ext fun _ => C.add_mem_cancel_right hz
  simpa only [pre] using
    (measurePreserving_add_right μ z).setIntegral_preimage_emb
      (Homeomorph.addRight z).measurableEmbedding f (C : Set X)

def chirp (a : v.F) (x : t.J v) := v.ψ (a * t.q v x)

lemma chirp_lc (a : v.F) : IsLocallyConstant (t.chirp v a) :=
  v.isLocallyConstant_ψ.comp_continuous (continuous_const.mul (t.continuous_q v))

lemma chirp_ne (a : v.F) (x : t.J v) : t.chirp v a x ≠ 0 := (v.ψ.val_isUnit _).ne_zero

def stroke (C : AddSubgroup (t.J v)) (a : v.F) :=
  ∫ x in (C : Set (t.J v)), t.chirp v a x ∂(t.breath v)

lemma hue {a : v.F} (ha : a ≠ 0) (c d : v.F) (z y x : t.J v) :
    let b := t.ι v d⁻¹ * z + t.ι v c⁻¹ * y
    t.ping v d z x * (t.chirp v a x * t.ping v c x y) =
      t.chirp v a (x + t.ι v (-a⁻¹) * b) * t.chirp v (-a⁻¹) b := by
  intro b
  simp only [ping_def,chirp,← AddChar.map_add_eq_mul]
  congr 1
  rw [q_add,map_mul,q_ι,cross_right,t.cross_comm v z x]
  have : t.cross v x b = d⁻¹ * t.cross v x z + c⁻¹ * t.cross v x y := by
    rw [show b = _ from rfl,cross_add,cross_right,cross_right]
  rw [this,div_eq_mul_inv,div_eq_mul_inv]
  generalize d⁻¹ = D
  generalize c⁻¹ = E
  field_simp; ring

private lemma stroke_master_hF {f : t.J v → ℂ} (hf : t.Reed v f) (c d a : v.F) (z : t.J v) :
    Continuous (Function.uncurry fun x y => t.ping v d z x * (t.chirp v a x * (t.ping v c x y * f y))) := by
  have h1 : Continuous (fun p : t.J v × t.J v => t.ping v d z p.1) := t.continuous_ping v d continuous_const continuous_fst
  have h2 : Continuous (fun p : t.J v × t.J v => t.chirp v a p.1) :=
    continuous_def.mpr fun U hU => continuous_fst.isOpen_preimage _ ((t.chirp_lc v a).continuous.isOpen_preimage U hU)
  have h3 : Continuous (fun p : t.J v × t.J v => t.ping v c p.1 p.2) := t.continuous_ping v c continuous_fst continuous_snd
  have h4 : Continuous (fun p : t.J v × t.J v => f p.2) :=
    continuous_def.mpr fun U hU => continuous_snd.isOpen_preimage _ (hf.cont.isOpen_preimage U hU)
  exact h1.mul (h2.mul (h3.mul h4))

private lemma stroke_master_hi {f : t.J v → ℂ} (hf : t.Reed v f) (c d a : v.F) (z : t.J v)
    (C : AddSubgroup (t.J v)) (hC : IsCompact (C : Set (t.J v))) :
    Integrable (Function.uncurry fun x y => t.ping v d z x * (t.chirp v a x * (t.ping v c x y * f y))) (((t.breath v).restrict (C : Set (t.J v))).prod (t.breath v)) := by
  have i : Integrable (fun _ => (1 : ℂ)) ((t.breath v).restrict (C : Set (t.J v))) := continuous_const.continuousOn.integrableOn_compact hC
  apply (i.mul_prod hf.integ).mono (t.stroke_master_hF v hf c d a z).aestronglyMeasurable
  filter_upwards with p
  simp [Function.uncurry,norm_ping,chirp,Spot.norm_ψ]

private lemma stroke_master_step3 {f : t.J v → ℂ} {c : v.F} (d : v.F) (z : t.J v) (C : AddSubgroup (t.J v)) (a : v.F) (ha : a ≠ 0)
    (hsub : ∀ y, f y ≠ 0 → t.ι v (-a⁻¹) * (t.ι v d⁻¹ * z + t.ι v c⁻¹ * y) ∈ C) :
    (∫ y, ∫ x, t.ping v d z x * (t.chirp v a x * (t.ping v c x y * f y)) ∂((t.breath v).restrict (C : Set (t.J v))) ∂(t.breath v)) =
    t.stroke v C a * ∫ y, t.chirp v (-a⁻¹) (t.ι v d⁻¹ * z + t.ι v c⁻¹ * y) * f y ∂(t.breath v) := by
  let b y := t.ι v d⁻¹ * z + t.ι v c⁻¹ * y
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases e : f y = 0
  · simp [e]
  have h : t.ι v (-a⁻¹) * b y ∈ C := hsub y e
  rw [stroke, ← slide (t.breath v) C h (t.chirp v a), ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  simpa only [b, mul_assoc] using congrArg (· * f y) (t.hue v ha c d z y x)

private lemma stroke_master_css (c d : v.F) (z : t.J v) :
    Continuous (fun u : v.F × t.J v => t.ι v (-u.1) * (t.ι v d⁻¹ * z + t.ι v c⁻¹ * u.2)) :=
  continuous_pi fun w =>
    ((Spot.continuous_map t.i w.property).comp continuous_fst.neg).mul
      (continuous_const.add (continuous_const.mul ((continuous_apply w).comp continuous_snd)))

private lemma stroke_master_step1 {f : t.J v → ℂ} (c d a : v.F) (z : t.J v) (C : AddSubgroup (t.J v))
    (hsub : tsupport (t.whirl v c f) ⊆ (C : Set (t.J v))) :
    t.whirl v d (fun x => t.chirp v a x * t.whirl v c f x) z =
    ∫ x, ∫ y, t.ping v d z x * (t.chirp v a x * (t.ping v c x y * f y)) ∂(t.breath v) ∂((t.breath v).restrict (C : Set (t.J v))) := by
  have hinner (x : t.J v) : (∫ y, t.ping v d z x * (t.chirp v a x * (t.ping v c x y * f y)) ∂(t.breath v)) =
      t.ping v d z x * (t.chirp v a x * t.whirl v c f x) := by
    rw [integral_const_mul, integral_const_mul, ← whirl_def]
  trans (∫ x in (C : Set (t.J v)), t.ping v d z x * (t.chirp v a x * t.whirl v c f x) ∂(t.breath v))
  · rw [whirl_def]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have e : t.whirl v c f x = 0 := by
      by_contra ne
      exact hx (hsub (subset_tsupport _ ne))
    simp [e]
  · exact integral_congr_ae (.of_forall fun x => (hinner x).symm)

lemma stroke_master {s : Set v.F} (hs : IsCompact s) {f : t.J v → ℂ}
    (hf : t.Reed v f) {c : v.F} (hc : c ≠ 0) (d : v.F) (z : t.J v) :
    ∃ S : Set (t.J v), IsCompact S ∧
      ∀ C : AddSubgroup (t.J v), IsCompact (C : Set (t.J v)) → S ⊆ C →
        ∀ a : v.F, a ≠ 0 → a⁻¹ ∈ s →
          t.whirl v d (fun x => t.chirp v a x * t.whirl v c f x) z =
          t.stroke v C a * ∫ y,
            t.chirp v (-a⁻¹) (t.ι v d⁻¹ * z + t.ι v c⁻¹ * y) * f y ∂(t.breath v) := by
  refine ⟨_, (hf.whirl hc).supp.union ((hs.prod hf.supp).image (t.stroke_master_css v c d z)), ?_⟩
  intro C hC sub a ha hs'
  exact (t.stroke_master_step1 v c d a z C (Set.subset_union_left.trans sub)).trans
    ((integral_integral_swap (t.stroke_master_hi v hf c d a z C hC)).trans
      (t.stroke_master_step3 v d z C a ha fun y hy =>
        sub (Or.inr ⟨(a⁻¹, y), ⟨hs', subset_tsupport _ hy⟩, rfl⟩)))

lemma stroke_stable {s : Set v.F} (hs : IsCompact s) :
    ∃ R : v.F → ℂ, ∃ S : Set (t.J v), IsCompact S ∧
      ∀ C : AddSubgroup (t.J v), IsCompact (C : Set (t.J v)) → S ⊆ C →
        ∀ a : v.F, a ≠ 0 → a⁻¹ ∈ s → t.stroke v C a = R a := by
  have h := lc_eventually (f := fun y b => v.ψ (-b * t.q v y))
    (v.isLocallyConstant_ψ.comp_continuous <|
      continuous_snd.neg.mul ((t.continuous_q v).comp continuous_fst)) hs 0
  simp only [q_zero,mul_zero,AddChar.map_zero_eq_one] at h
  obtain ⟨r,hr,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let D := Metric.closedBall (0 : t.J v) r
  have hc : IsCompact D := isCompact_closedBall ..
  have ho : IsOpen D := IsUltrametricDist.isOpen_closedBall _ hr.ne'
  let μ := t.breath v
  have m : (μ.real D : ℂ) ≠ 0 := by
    have : 0 < μ.real D :=
      ENNReal.toReal_pos (ho.measure_pos μ ⟨0,Metric.mem_closedBall_self hr.le⟩).ne'
        (hc.measure_ne_top)
    exact_mod_cast this.ne'
  let f : t.J v → ℂ := D.indicator 1
  obtain ⟨S,k,g⟩ := t.stroke_master v hs (f:=f) (t.reed_ind v hc ho) one_ne_zero 1 0
  refine ⟨fun a => t.whirl v 1 (fun x => t.chirp v a x * t.whirl v 1 f x) 0 / μ.real D,
    S,k, fun C hC sub a ha ah => (eq_div_iff m).mpr ?_⟩
  rw [g C hC sub a ha ah]
  congr 1
  have : (fun y => t.chirp v (-a⁻¹) y * f y) = D.indicator 1 := by
    funext y
    by_cases hy : y ∈ D
    · rw [chirp, hs' hy _ ah,one_mul]
    · simp [f,hy]
  simp only [mul_zero,zero_add,inv_one,map_one,one_mul,this]
  rw [integral_indicator ho.measurableSet]
  simp [μ]

def strike (a : v.F) : ℂ :=
  (t.stroke_stable v (isCompact_singleton (x:=a⁻¹))).choose a

lemma strike_stableInv {s : Set v.F} (hs : IsCompact s) :
    ∃ S : Set (t.J v), IsCompact S ∧
      ∀ C : AddSubgroup (t.J v), IsCompact (C : Set (t.J v)) → S ⊆ C →
        ∀ a : v.F, a ≠ 0 → a⁻¹ ∈ s → t.stroke v C a = t.strike v a := by
  obtain ⟨R,S,k,g⟩ := t.stroke_stable v hs
  refine ⟨S,k, fun C hC sub a ha ah => ?_⟩
  obtain ⟨T,hT,h⟩ := (t.stroke_stable v (isCompact_singleton (x:=a⁻¹))).choose_spec
  obtain ⟨D,hD,sub'⟩ := t.canvas v (k.union hT)
  rw [g C hC sub a ha ah, ← g D hD (fun _ p => sub' (Or.inl p)) a ha ah]
  exact h D hD (fun _ p => sub' (Or.inr p)) a ha rfl

lemma strike_stable {s : Set v.F} (hs : IsCompact s) (hn : ∀ a ∈ s, a ≠ 0) :
    ∃ S : Set (t.J v), IsCompact S ∧
      ∀ C : AddSubgroup (t.J v), IsCompact (C : Set (t.J v)) → S ⊆ C →
        ∀ a ∈ s, t.stroke v C a = t.strike v a := by
  obtain ⟨S,k,h⟩ := t.strike_stableInv v (hs.image_of_continuousOn (continuousOn_id.inv₀ hn))
  exact ⟨S,k,fun C hC sub a ha => h C hC sub a (hn a ha) ⟨a,ha,rfl⟩⟩

lemma strike_stable1 {a : v.F} (ha : a ≠ 0) :
    ∃ S : Set (t.J v), IsCompact S ∧
      ∀ C : AddSubgroup (t.J v), IsCompact (C : Set (t.J v)) → S ⊆ C →
        t.stroke v C a = t.strike v a := by
  obtain ⟨S,k,h⟩ := t.strike_stableInv v (isCompact_singleton (x:=a⁻¹))
  exact ⟨S,k,fun C hC sub => h C hC sub a ha rfl⟩

lemma master {a : v.F} (ha : a ≠ 0) {f : t.J v → ℂ} (hf : t.Reed v f)
    {c : v.F} (hc : c ≠ 0) (d : v.F) (z : t.J v) :
    t.whirl v d (fun x => t.chirp v a x * t.whirl v c f x) z =
      t.strike v a * ∫ y,
        t.chirp v (-a⁻¹) (t.ι v d⁻¹ * z + t.ι v c⁻¹ * y) * f y ∂(t.breath v) := by
  obtain ⟨_,k,h⟩ := t.stroke_master v (isCompact_singleton (x:=a⁻¹)) hf hc d z
  obtain ⟨_,i,g⟩ := t.strike_stable1 v ha
  obtain ⟨C,hC,sub⟩ := t.canvas v (k.union i)
  rw [h C hC (fun _ p => sub (Or.inl p)) a ha rfl,
      g C hC (fun _ p => sub (Or.inr p))]

lemma strike_ne {a : v.F} (ha : a ≠ 0) : t.strike v a ≠ 0 := by
  intro h
  let D := Metric.closedBall (0 : t.J v) 1
  let f : t.J v → ℂ := D.indicator 1
  have hf : t.Reed v f := t.reed_ind v (isCompact_closedBall ..)
    (IsUltrametricDist.isOpen_closedBall _ one_ne_zero)
  have g : (fun x => t.chirp v a x * t.whirl v 1 f x) = (fun _ => 0) := by
    apply whirl_inj ((hf.whirl one_ne_zero).mul (t.chirp_lc v a)) (t.reed_zero v) one_ne_zero
    rw [whirl_zero]
    funext z
    rw [t.master v ha hf one_ne_zero,h,zero_mul]
  have e : f = (fun _ => 0) := by
    apply whirl_inj hf (t.reed_zero v) one_ne_zero
    rw [whirl_zero]
    exact funext fun z => (mul_eq_zero.mp (congrFun g z)).resolve_left (t.chirp_ne v a z)
  simpa [f,D] using congrFun e 0

lemma strike_scale {a : v.F} (ha : a ≠ 0) (u : (t.J v)ˣ) :
    v.mass (t.q v u.val) * t.strike v (a * t.q v u.val) = t.strike v a := by
  obtain ⟨_,k,h⟩ := t.strike_stable1 v ha
  obtain ⟨T,i,g⟩ := t.strike_stable1 v (mul_ne_zero ha (t.q_unit v u))
  let e := Homeomorph.smul (α:=t.J v) u
  obtain ⟨C,hC,sub⟩ := t.canvas v (k.union (i.image e.continuous))
  let D := C.comap (AddMonoidHom.mulLeft u.val)
  have hD : IsCompact (D : Set (t.J v)) := e.isCompact_preimage.mpr hC
  have subD : T ⊆ D := fun x hx => sub (Or.inr (Set.mem_image_of_mem e hx))
  rw [← g D hD subD, ← h C hC (fun _ p => sub (Or.inl p)),stroke,stroke]
  conv_rhs => rw [t.scale_setIntegral v u]
  simp only [chirp,map_mul,mul_assoc]
  rfl

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Baton -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Bank

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X)


lemma induct_at {P : G → Prop} (one : P 1)
    (mul : ∀ x y, P x → P y → P (x*y))
    (closed : IsClosed {x | P x}) (g : G) (send : ∀ i, P (b.send i (b.get i g))) :
    P g := by
  refine closed.mem_of_tendsto (b.finite_clip g) (Eventually.of_forall fun s => ?_)
  change P _
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s h ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, b.clip_union (by simpa), clip_singleton]
    exact mul _ _ (send _) ih

end Bank

namespace Theta.Duet

structure Baton (t : Duet K L) where
  tc : AllComplex K
  χ : (Ade L)ˣ →* ℂ
  cont : Continuous χ
  fin : (Set.range χ).Finite
  prin : ∀ a, χ (Ade.diagU a) = 1
  nt : ∃ u, t.NAU u = 1 ∧ χ u ≠ 1
  res : ∀ᶠ p in cofinite, ∀ v : Spot K (some p),
    χ (Ade.mapU t.i v.P) = if t.Split v then 1 else -1

namespace Baton
variable {t : Duet K L} (b : t.Baton)

lemma χ_ne (h : (Ade L)ˣ) : b.χ h ≠ 0 :=
  ((Group.isUnit _).map b.χ).ne_zero

lemma lc : IsLocallyConstant b.χ := by
  have := b.fin.fintype
  exact (IsLocallyConstant.of_discrete Subtype.val).comp_continuous b.cont.rangeFactorization

lemma arch_spot (w : Spot L none) (u : w.Fˣ) : b.χ (w.place.postU u) = 1 := by
  have d := t.deg (w:=w) rfl
  rw [b.tc] at d
  have h : w.deg = 2 := by rcases w.arch_cases with a|a <;> omega
  let f := w.cplx h
  let g := Units.map (f.symm : ℂ →+* w.F).toMonoidHom
  have c : Continuous g := by
    apply Units.continuous_map
    change Continuous f.symm
    rw [(w.cplx_isometry h).isEmbedding.continuous_iff]
    simpa [Function.comp_def,f] using (@continuous_id' ℂ _)

  let x := Units.map (f : w.F →+* ℂ).toMonoidHom u
  have e : g x = u := Units.ext (f.symm_apply_apply _)
  have := (b.lc.comp_continuous
    (w.place.continuous_postU.comp c)).apply_eq_of_preconnectedSpace x 1
  simpa [e] using this

structure Clean (p : Primes) : Prop where
  good : Good L p
  res : ∀ v : Spot K (some p),
    b.χ (Ade.mapU t.i v.P) = if t.Split v then 1 else -1
  unram : ∀ (w : Spot L (some p)) (u : w.Fˣ), ‖u.val‖ = 1 → b.χ (w.place.postU u) = 1

lemma clean : ∀ᶠ p in cofinite, b.Clean p := by
  let bank := Ade.placeU L
  obtain ⟨W,⟨hw,late⟩,sub⟩ :=
    (bank.basis_box 1).mem_iff.mp ((b.lc {1}).mem_nhds (map_one _))
  rw [Place.cofinite_iff, cofinite_row] at late
  filter_upwards [late, b.res, good_late L] with p hp hr hg
  refine ⟨hg,hr,fun w u h => sub (a:=bank.send w.place u) ?_⟩
  intro i
  by_cases hi : i = w.place
  · subst i
    rw [bank.get_send,hp]
    change u ∈ w.ballU
    rwa [Spot.ballU_some, Spot.intU_iff]
  · rw [bank.get_send_of_ne hi]
    simpa using mem_of_mem_nhds (hw i)

private lemma radius_aux (p : Primes) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ (b.Clean p → R = 1) ∧
      ∀ (w : Spot L (some p)) (u : w.Fˣ), ‖u.val‖ = 1 → dist u.val 1 ≤ R →
      b.χ (w.place.postU u) = 1 := by
  by_cases h : b.Clean p
  · exact ⟨1,one_pos,le_rfl,fun _ => rfl,fun w u hu _ => h.unram w u hu⟩
  have e (w : Spot L (some p)) : ∀ᶠ R in 𝓝 (0 : ℝ), ∀ u : w.Fˣ, dist u.val 1 ≤ R →
      b.χ (w.place.postU u) = 1 := by
    have k := ((b.lc {1}).preimage w.place.continuous_postU).mem_nhds (x:=1) (by simp)
    rw [Units.isOpenEmbedding_val.isEmbedding.isInducing.nhds_eq_comap] at k
    obtain ⟨δ,d,s⟩ := (Metric.nhds_basis_closedBall.comap _).mem_iff.mp k
    filter_upwards [ge_mem_nhds d] with R l u hu
    exact s (a:=u) (hu.trans l)
  obtain ⟨R,⟨k,l⟩,d⟩ := (((eventually_all.mpr e).and
    (ge_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s:=Set.Ioi 0))).exists
  exact ⟨R,d,l,(fun hh => (h hh).elim),fun w u _ => k w u⟩

def radius (p : Primes) := (b.radius_aux p).choose

lemma radius_pos (p : Primes) : 0 < b.radius p := (b.radius_aux p).choose_spec.1

variable {b} in
lemma Clean.radius (h : b.Clean p) : b.radius p = 1 := (b.radius_aux p).choose_spec.2.2.1 h

lemma small (u : (Ade L)ˣ) (hu : t.NAU u = 1)
    (h : ∀ (p : Primes) (v : Spot K (some p)), dist (t.ear v u) 1 ≤ b.radius p) :
    b.χ u = 1 := by
  refine (Ade.placeU L).induct_at (P:=fun x => b.χ x = 1) (map_one _)
    (fun x y hx hy => by rw [map_mul,hx,hy,one_mul])
    (isClosed_eq b.cont continuous_const) u ?_
  rintro ⟨_|p,w⟩
  · exact b.arch_spot ..
  let v := w.under t.i
  let i : t.Over v := ⟨w,rfl⟩
  obtain ⟨-,l,-,rad⟩ := (b.radius_aux p).choose_spec
  have e : (w.place.readU u).val = t.ear v u i := (t.ear_apply v u i).symm
  refine rad w (w.place.readU u) ?_ (by rw [e]; exact (dist_le_pi_dist _ _ i).trans (h p v))
  have k : ‖t.ear v u‖ ≤ 1 := by
    simpa using (IsUltrametricDist.dist_triangle_max (t.ear v u) 1 0).trans
      (max_le ((h p v).trans l) (by simp))
  have mul : t.ear v u * t.bar v (t.ear v u) = 1 := by
    have n : t.NA u = 1 := congrArg Units.val hu
    rw [← ι_q,q_ear,n,map_one,map_one]
  rw [e]
  apply le_antisymm ((norm_le_pi_norm _ i).trans k)
  change 1 ≤ ‖t.ear v u i‖
  calc
    1 = ‖t.ear v u i * t.bar v (t.ear v u) i‖ := by rw [← Pi.mul_apply,mul]; simp
    _ ≤ _ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm _ i).trans
        (by rwa [norm_bar]))


lemma postU_triv (v : Spot K r) (u : (t.J v)ˣ)
    (h : ∀ (w : t.Over v) (a : w.val.Fˣ), a.val = u.val w →
      b.χ (w.val.place.postU a) = 1) :
    b.χ (t.postU v u) = 1 := by
  let a (w : t.Over v) : w.val.Fˣ :=
    Units.map (Pi.evalMonoidHom _ w) u
  have e : t.postU v u = ∏ w : t.Over v, w.val.place.postU (a w) := by
    refine Units.ext ?_
    change _ = Units.coeHom _ _
    rw [map_prod]
    exact t.post_def v u
  rw [e,map_prod]
  exact Finset.prod_eq_one (fun w _ => h w _ rfl)

lemma arch (v : Spot K none) (u : (t.J v)ˣ) : b.χ (t.postU v u) = 1 :=
  b.postU_triv v u (fun _ _ _ => b.arch_spot ..)

variable {b} in
lemma Clean.postU (h : b.Clean p) (v : Spot K (some p))
    (u : (t.J v)ˣ) (hu : ∀ w, ‖u.val w‖ = 1) :
    b.χ (t.postU v u) = 1 :=
  b.postU_triv v u (fun w _ e => h.unram _ _ (by rw [e]; exact hu w))

end Baton
end Theta.Duet
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Twin -/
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

variable (v : Spot K r)

def pick (w : t.Over v) : w.val.F →* t.J v :=
  MonoidHom.mulSingle (fun u : t.Over v => u.val.F) w

lemma pick_self (w : t.Over v) (x : w.val.F) :
    t.pick v w x w = x := by simp [pick]

lemma pick_ne {w u : t.Over v} (h : u ≠ w) (x : w.val.F) :
    t.pick v w x u = 1 := by simp [pick,h]

lemma post_pick (w : t.Over v) (x : w.val.F) :
    t.post v (t.pick v w x) = w.val.place.post x := by
  rw [post_def, Finset.prod_eq_single w, pick_self]
  · intro u _ h
    rw [pick_ne _ _ h, map_one]
  · simp

lemma q_pick (w : t.Over v) (x : w.val.F) :
    t.q v (t.pick v w x) = t.NSpot w.property x := by
  rw [q_prod, Finset.prod_eq_single w,pick_self]
  · intro u _ h
    rw [pick_ne _ _ h,map_one]
  · simp

abbrev pickU (w : t.Over v) := Units.map (t.pick v w)

lemma singleton (h : ¬ t.Split v) (u w : t.Over v) : u = w :=
  Subtype.ext (t.nonsplit_unique w.property h u.property)

lemma lone (h : ¬ t.Split v) (w : t.Over v) (x : t.J v) :
    t.pick v w (x w) = x := by
  funext u
  rw [t.singleton v h u w,pick_self]

lemma norm_lone (h : ¬ t.Split v) (w : t.Over v) (x : t.J v) :
    ‖x‖ = ‖x w‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun u => ?_)
    (norm_le_pi_norm ..)
  rw [t.singleton v h u w]

lemma anisotropic (h : ¬ t.Split v) (x : t.J v) :
    ‖t.q v x‖ = ‖x‖^2 := by
  obtain ⟨w⟩ := t.over_nonempty v
  rw [t.norm_lone v h w x]
  conv_lhs =>
    rw [← t.lone v h w x,q_pick,Flight.norm_NSpot,Flight.stretch,ite_eq_right h,t.two]

lemma qU_range (w : t.Over v) :
    (t.qU v).range = (t.NSpotU w.property).range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    by_cases h : t.Split v
    · refine ⟨Units.map (Spot.map t.i w.property).toMonoidHom (t.qU v x), Units.ext ?_⟩
      change t.NSpot w.property (Spot.map t.i w.property _) = _
      rw [Flight.NSpot_map,Flight.stretch,ite_eq_left h,pow_one]
    · let g : t.J v →+* w.val.F := Pi.evalRingHom _ w
      refine ⟨Units.map g.toMonoidHom x, Units.ext ?_⟩
      change t.NSpot w.property (x.val w) = t.q v x
      rw [← q_pick,lone _ _ h]
  · rintro _ ⟨x,rfl⟩
    exact ⟨t.pickU v w x,Units.ext (t.q_pick v w _)⟩

lemma twin_ne (hs : t.Split v) (w : t.Over v) : t.twin v w ≠ w :=
  fun h => (t.split_iff w.property).mp hs (congrArg Subtype.val h)

lemma twins (w u : t.Over v) : u = w ∨ u = t.twin v w := by
  obtain ⟨j,hj,e⟩ := t.under_trans (w.property.trans u.property.symm)
  rw [t.two] at hj
  interval_cases j
  · rw [Flight.deck_zero, Spot.under_id] at e
    exact Or.inl (Subtype.ext e.symm)
  · rw [Flight.deck_one] at e
    exact Or.inr (Subtype.ext e.symm)

lemma univ_twins (w : t.Over v) :
    Finset.univ = {w, t.twin v w} := by
  ext u; simp [twins]

lemma norm_twins (w : t.Over v) (x : t.J v) :
    ‖x‖ = max ‖x w‖ ‖x (t.twin v w)‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun u => ?_)
    (max_le (norm_le_pi_norm ..) (norm_le_pi_norm ..))
  rcases t.twins v w u with h | h <;> rw [h]
  · exact le_max_left ..
  · exact le_max_right ..

lemma q_twins (hs : t.Split v) (w : t.Over v) (x : t.J v) :
    t.q v x = t.NSpot w.property (x w) *
      t.NSpot (t.twin v w).property (x (t.twin v w)) := by
  rw [q_prod,t.univ_twins v w, Finset.prod_pair (t.twin_ne v hs w).symm]

lemma norm_q_twins (hs : t.Split v) (w : t.Over v) (x : t.J v) :
    ‖t.q v x‖ = ‖x w‖ * ‖x (t.twin v w)‖ := by
  rw [t.q_twins v hs w,norm_mul,Flight.norm_NSpot,Flight.norm_NSpot,
      Flight.stretch, ite_eq_left hs,pow_one,pow_one]

variable (v : Spot K (some p))

def pip (w : t.Over v) := t.pickU v w w.val.pi

lemma postU_pip (w : t.Over v) : t.postU v (t.pip v w) = w.val.P :=
  Units.ext (t.post_pick ..)

lemma qU_pip (hs : t.Split v) (w : t.Over v) : t.qU v (t.pip v w) = v.pi := by
  have : t.qU v (t.pip v w) = _ :=
    Units.ext (show _ = (t.NSpotU w.property w.val.pi : v.F) from t.q_pick ..)
  rw [this, Flight.NSpotU_pi,Flight.stretch,ite_eq_left hs,pow_one]

lemma pip_mul (hs : t.Split v) (w : t.Over v) :
    t.pip v w * t.pip v (t.twin v w) = t.ιU v v.pi := by
  apply Units.ext
  change t.pick v w w.val.pi * t.pick v (t.twin v w) (t.twin v w).val.pi = t.ι v v.pi
  funext u
  rw [Pi.mul_apply, ι_apply]
  have ne := t.twin_ne v hs w
  rcases t.twins v w u with h | h <;> rw [h]
  · rw [pick_self, pick_ne _ _ ne.symm]
    simp
  · rw [pick_self, pick_ne _ _ ne]
    simp

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Frame -/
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

open MeasureTheory
open scoped NNReal

variable (v : Spot K none) (h : v.deg = 2)

include h in
lemma split_arch : t.Split v := by
  obtain ⟨w⟩ := t.over_nonempty v
  by_contra hs
  have e := t.deg w.property
  rw [h, Flight.stretch,ite_eq_right hs,t.two] at e
  have := w.val.arch_cases
  omega

def glass (w : t.Over v) : w.val.F ≃+* ℂ :=
  (t.splitEquiv w.property (t.split_arch v h)).symm.trans (v.cplx h)

lemma glass_apply (w : t.Over v) (x : w.val.F) :
    t.glass v h w x = v.cplx h (t.NSpot w.property x) :=
  congrArg (v.cplx h) (t.splitEquiv_symm w.property (t.split_arch v h) x)

lemma norm_glass (w : t.Over v) (x : w.val.F) :
    ‖t.glass v h w x‖ = ‖x‖ := by
  rw [glass_apply,Spot.norm_cplx,Flight.norm_NSpot,Flight.stretch,ite_eq_left (t.split_arch v h),pow_one]

def pane (w : t.Over v) : t.J v →+* ℂ :=
  (t.glass v h w).toRingHom.comp (Pi.evalRingHom _ w)

def origin : t.Over v := Classical.choice (t.over_nonempty v)

def frame : t.J v →+* ℂ × ℂ :=
  (t.pane v h (t.origin v)).prod
    (t.pane v h (t.twin v (t.origin v)))

lemma frame_apply (x : t.J v) :
    t.frame v h x =
      (t.glass v h (t.origin v) (x (t.origin v)),
       t.glass v h (t.twin v (t.origin v)) (x (t.twin v (t.origin v)))) := by rfl

lemma frame_norm (x : t.J v) : ‖t.frame v h x‖ = ‖x‖ := by
  rw [frame_apply,Prod.norm_def]
  dsimp only
  rw [norm_glass,norm_glass,norm_twins t v (t.origin v) x]

lemma frame_iso : Isometry (t.frame v h) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm,← map_sub,frame_norm,dist_eq_norm]

lemma frame_surj : Function.Surjective (t.frame v h) := by
  let w := t.origin v
  let w' := t.twin v w
  have ne := t.twin_ne v (t.split_arch v h) w
  rintro ⟨x,y⟩
  obtain ⟨x,rfl⟩ := (t.glass v h w).surjective x
  obtain ⟨y,rfl⟩ := (t.glass v h w').surjective y
  use t.pick v w x * t.pick v w' y
  rw [frame_apply]
  change (t.glass v h w (_ * _), t.glass v h w' (_ * _)) = _
  rw [pick_self,pick_self,pick_ne _ _ ne.symm,pick_ne _ _ ne,mul_one,one_mul]

lemma continuous_frame : Continuous (t.frame v h) :=
  (t.frame_iso v h).continuous

lemma frame_emb : IsClosedEmbedding (t.frame v h) := (t.frame_iso v h).isClosedEmbedding

lemma frame_q (x : t.J v) :
    v.cplx h (t.q v x) = (t.frame v h x).1 * (t.frame v h x).2 := by
  rw [frame_apply]
  dsimp only
  rw [glass_apply,glass_apply,t.q_twins v (t.split_arch v h) (t.origin v),map_mul]

lemma frame_cross (x y : t.J v) :
    v.cplx h (t.cross v x y) =
      (t.frame v h x).1 * (t.frame v h y).2 + (t.frame v h x).2 * (t.frame v h y).1 := by
  have e : t.cross v x y = t.q v (x+y) - t.q v x - t.q v y := by rw [q_add]; ring
  rw [e,map_sub,map_sub,frame_q,frame_q,frame_q,map_add,Prod.fst_add,Prod.snd_add]
  ring

lemma frame_vol : ∃ c : ℝ≥0, (t.breath v).map (t.frame v h) = c • volume := by
  have : Measure.IsAddHaarMeasure ((t.breath v).map (t.frame v h)) :=
    Measure.isAddHaarMeasure_map _ (t.frame v h).toAddMonoidHom
      (t.continuous_frame v h) (t.frame_surj v h) (t.frame_emb v h).tendsto_cocompact
  rw [Measure.volume_eq_prod]
  exact ⟨_,Measure.isAddLeftInvariant_eq_smul ..⟩

lemma frame_shift :
    ∃ U : ℂˣ → (t.J v)ˣ, Continuous U ∧ ∀ z, t.frame v h (U z) = ((z : ℂ),1) := by
  choose f hf using fun z : ℂˣ => t.frame_surj v h ((z : ℂ),1)
  have cf : Continuous f := by
    apply (t.frame_emb v h).isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def,hf]
    fun_prop
  have hx (z z' : ℂˣ) (e : z*z'=1) : f z * f z' = 1 := by
    apply (t.frame_iso v h).injective
    rw [map_mul,map_one,hf,hf]
    exact Prod.ext (congrArg Units.val e) (one_mul _)
  exact ⟨fun z => ⟨f z, f z⁻¹,hx _ _ (mul_inv_cancel _),hx _ _ (inv_mul_cancel _)⟩,
    Units.continuous_iff.mpr ⟨cf,cf.comp continuous_inv⟩,hf⟩

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Oval -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Filter Topology XL.Auto GL2
open scoped Real ComplexConjugate ComplexOrder
namespace Theta.Clarina


def e : AddChar ℂ ℂ where
  toFun z := Complex.exp (z.re * (4 * π * Complex.I))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    simp [add_mul,Complex.exp_add]

lemma e_def (z : ℂ) : e z = Complex.exp (z.re * (4 * π * Complex.I)) := rfl

lemma continuous_e : Continuous e :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp Complex.continuous_re).mul continuous_const)

lemma norm_e (z : ℂ) : ‖e z‖ = 1 := by simp [e_def, Complex.norm_exp]

def G (x : ℝ) : ℝ := Real.exp (-2 * π * x)

lemma continuous_G : Continuous G := by unfold G; fun_prop

lemma G_pos (x : ℝ) : 0 < G x := Real.exp_pos _

lemma G_add (x y : ℝ) : G (x+y) = G x * G y := by rw [G,mul_add,Real.exp_add]; rfl

lemma G_antitone : Antitone G :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by have := Real.pi_pos; linarith))

open scoped FourierTransform

lemma wave_mathlib (f : ℂ → ℂ) (s : ℂ) :
    (∫ y, e (s*y) * f y) = 𝓕 f (-2 * conj s) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [e_def,smul_eq_mul]
  congr 2
  norm_num [Complex.inner, Complex.mul_re]
  ring

lemma wave_zero {f : ℂ → ℂ} (hf : Continuous f) (hi : Integrable f)
    (h : ∀ s, (∫ y, e (s*y) * f y) = 0) : f = 0 := by
  have hz : 𝓕 f = 0 := by
    funext s
    rw [show s = -2 * conj (conj s / (-2)) by simp [map_ofNat]; ring, ← wave_mathlib, h]
    rfl
  rw [← hf.fourierInv_fourier_eq hi (by rw [hz]; exact integrable_zero ..), hz]
  funext s
  simp [Real.fourierInv_eq_fourier_neg, Real.fourier_eq']

lemma oval {d : ℝ} (hd : 0 < d) (s : ℂ) :
    (∫ y : ℂ, e (s*y) * (G (‖y‖^2 / d) : ℂ)) = d/2 * G (d * ‖s‖^2) := by
  rw [wave_mathlib (fun y => G (‖y‖^2 / d))]
  have hb : 0 < ((↑(2 * π / d) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
  have hg : (fun y : ℂ => (G (‖y‖^2 / d) : ℂ)) =
      fun y => Complex.exp (- (↑(2 * π / d) : ℂ) * (‖y‖ : ℂ)^2) := by
    funext y
    rw [G,Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hg, fourier_gaussian_innerProductSpace hb]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  norm_num [norm_mul,G]
  congr 1
  · field_simp
  congr 1
  field_simp

lemma oval_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (fun y : ℂ => G (‖y‖^2 / d)) := by
  by_contra h
  have he := oval hd 0
  simp only [zero_mul,e.map_zero_eq_one,one_mul] at he
  rw [integral_complex_ofReal, integral_undef h, Complex.ofReal_zero] at he
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  exact mul_ne_zero (div_ne_zero hd' two_ne_zero)
    (Complex.ofReal_ne_zero.mpr (G_pos _).ne') he.symm

end Theta.Clarina
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Wind -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Filter Topology XL.Auto GL2
open scoped Real ComplexConjugate ComplexOrder
namespace Theta.Clarina

def size (v : ℂ × ℂ) := ‖v.1‖^2 + ‖v.2‖^2

def row (v : ℂ × ℂ) (g : GL2 ℂ) : ℂ × ℂ :=
  (v.1*g.a + v.2*g.c, v.1*g.b + v.2*g.d)

def R (g : GL2 ℂ) := ‖g.c‖^2 + ‖g.d‖^2

def Z (g : GL2 ℂ) : ℂ :=
  (g.a*conj g.c + g.b*conj g.d) / (det g : ℂ) / R g

lemma continuous_size : Continuous size := by unfold size; fun_prop

lemma continuous_R : Continuous R := (GL2.continuous_c.norm.pow 2).add (GL2.continuous_d.norm.pow 2)

lemma continuous_row {X : Type} [TopologicalSpace X]
    {v : X → ℂ × ℂ} {g : X → GL2 ℂ} (hv : Continuous v) (hg : Continuous g) :
    Continuous fun x => row (v x) (g x) :=
  ((hv.fst.mul (GL2.continuous_a.comp hg)).add (hv.snd.mul (GL2.continuous_c.comp hg))).prodMk
    ((hv.fst.mul (GL2.continuous_b.comp hg)).add (hv.snd.mul (GL2.continuous_d.comp hg)))

lemma cmul_conj (z : ℂ) : z * conj z = ((‖z‖^2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma R_conj (g : GL2 ℂ) : (R g : ℂ) = g.c * conj g.c + g.d * conj g.d := by
  rw [R,Complex.ofReal_add,cmul_conj,cmul_conj]

lemma size_pos {v : ℂ × ℂ} (hv : v ≠ 0) : 0 < size v := by
  unfold size
  by_cases hz : v.1 = 0
  · have : v.2 ≠ 0 := fun h => hv (Prod.ext hz h)
    positivity
  · positivity

lemma R_pos (g : GL2 ℂ) : 0 < R g := by
  refine size_pos (v:=(g.c,g.d)) fun h => (det g).ne_zero ?_
  change (g.c, g.d) = (0,0) at h
  rw [Prod.mk.injEq] at h
  rw [val_det,h.1,h.2]
  simp

lemma R_ne (g : GL2 ℂ) : (R g : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (R_pos _).ne'

lemma continuous_Z : Continuous Z :=
  (((GL2.continuous_a.mul (Complex.continuous_conj.comp GL2.continuous_c)).add
    (GL2.continuous_b.mul (Complex.continuous_conj.comp GL2.continuous_d))).div
    (Units.continuous_val.comp GL2.continuous_det) (fun g => (det g).ne_zero)).div
    (Complex.continuous_ofReal.comp continuous_R) R_ne

lemma row_mul (v : ℂ × ℂ) (g h : GL2 ℂ) :
    row v (g*h) = row (row v g) h := by
  apply Prod.ext <;> simp [row] <;> ring

lemma size_scalar (v : ℂ × ℂ) (z : ℂˣ) :
    size (row v (scalar z)) = size v * ‖(z:ℂ)‖^2 := by
  simp [row,size]; ring

lemma lagrange (v : ℂ × ℂ) (g : GL2 ℂ) :
    size v * R g = ‖v.1*g.d - v.2*g.c‖^2 + ‖v.1*conj g.c + v.2*conj g.d‖^2 := by
  rw [← Complex.ofReal_inj,Complex.ofReal_mul,R_conj]
  simp only [size,Complex.ofReal_add, ← cmul_conj,map_add,map_sub,map_mul,starRingEnd_self_apply]
  ring

lemma size_row (g : GL2 ℂ) (x s : ℂ) :
    size (row (x / (det g : ℂ), s) g) =
      ‖x‖^2 / R g + R g * ‖s + Z g * x‖^2 := by
  let v := row (x / (det g : ℂ), s) g
  have h₁ : v.1*g.d - v.2*g.c = x := by
    rw [← div_mul_cancel₀ x (det g).ne_zero]
    dsimp [v,row]
    rw [val_det]
    ring
  have h₂ : v.1*conj g.c + v.2*conj g.d = (s + Z g * x) * R g := by
    dsimp [v,row]
    rw [add_mul s, mul_right_comm (Z g), Z,div_mul_cancel₀ _ (R_ne _), R_conj]
    ring
  apply mul_right_cancel₀ (R_pos g).ne'
  rw [lagrange,h₁,h₂,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (R_pos _),
/- -/ add_mul, div_mul_cancel₀ _ (R_pos _).ne']
  ring


lemma turn (v : ℂ × ℂ) :
    ∃ k ∈ Arch.orth ℂ, ∀ g, size (row v (k*g)) = size v * R g := by
  by_cases hz : v = 0
  · subst v
    exact ⟨_,one_mem _,by simp [size,row]⟩
  let r := (√(size v) : ℂ)
  have rn : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (size_pos hz)).ne'
  have rs : r^2 = v.1 * conj v.1 + v.2 * conj v.2 := by
    rw [cmul_conj,cmul_conj,← Complex.ofReal_add]
    unfold r
    rw [← Complex.ofReal_pow, Real.sq_sqrt (size_pos hz).le]
    rfl
  let k : GL2 ℂ := ⟨v.2/r,conj v.1/r,-v.1/r,conj v.2/r, by
    have : v.2/r*(conj v.2/r) - conj v.1/r*(-v.1/r) = 1 := by
      field_simp
      rw [rs]
      ring
    rw [this]; exact isUnit_one⟩
  refine ⟨k, ?_, fun g => ?_⟩
  · rw [Arch.orth_iff]
    have rc : conj r = r := Complex.conj_ofReal _
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [k,Matrix.mul_apply, Fin.sum_univ_two, rc] <;> field_simp
    all_goals try rw [rs]
    all_goals ring
  · have hk : row v k = (0,r) := by
      apply Prod.ext <;> dsimp [row,k] <;> field_simp
      · ring
      · rw [rs]
    have rr : ‖r‖^2 = size v := by simp [r,Real.sq_sqrt (size_pos hz).le]
    rw [row_mul,hk]
    simp [size,row,R,mul_pow,rr]
    ring

def rise (g : GL2 ℂ) : ℂˣ :=
  Units.mk0 _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (R_pos g)).ne')

lemma continuous_rise : Continuous rise :=
  Units.isEmbedding_val₀.continuous_iff.mpr (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_R))

lemma rise_norm (g : GL2 ℂ) : ‖(rise g : ℂ)‖^2 = R g := by
  simp [rise, Real.sq_sqrt (R_pos g).le]

lemma R_diagA (g : GL2 ℂ) (u : ℂˣ) : R (diagA u * g) = R g := by simp [R]

lemma Z_diagA (g : GL2 ℂ) (u : ℂˣ) : Z (diagA u * g) = Z g := by
  simp [Z,R_diagA]
  field_simp

lemma R_upper (g : GL2 ℂ) (t : ℂ) : R (upper t * g) = R g := by simp [R]

lemma Z_upper (g : GL2 ℂ) (t : ℂ) :
    Z (upper t * g) = t / (det g : ℂ) + Z g := by
  simp [Z,R_upper]
  have := R_ne g
  field_simp
  rw [R_conj]
  ring

end Theta.Clarina
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Packet -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Filter Topology XL.Auto GL2
open scoped Real ComplexConjugate ComplexOrder
namespace Theta.Clarina

def tone (g : GL2 ℂ) (v : ℂ × ℂ) : ℂ :=
  e (Z g * v.1 * v.2) * G (size v / R g) / R g

lemma continuous_tone {X : Type} [TopologicalSpace X]
    {g : X → GL2 ℂ} {v : X → ℂ × ℂ} (hg : Continuous g) (hv : Continuous v) :
    Continuous fun x => tone (g x) (v x) :=
  ((continuous_e.comp (((continuous_Z.comp hg).mul hv.fst).mul hv.snd)).mul
    (Complex.continuous_ofReal.comp (continuous_G.comp
      ((continuous_size.comp hv).div (continuous_R.comp hg) (fun x => (R_pos _).ne'))))).div
    (Complex.continuous_ofReal.comp (continuous_R.comp hg)) (fun x => R_ne _)

lemma tone_one (v : ℂ × ℂ) : 0 < tone 1 v := by
  simp [tone,Z,R,G_pos]

lemma tone_diagA (g : GL2 ℂ) (u : ℂˣ) (v : ℂ × ℂ) :
    tone (diagA u * g) v = tone g v := by rw [tone,tone,Z_diagA,R_diagA]

lemma tone_upper (g : GL2 ℂ) (u : ℂ) (v : ℂ × ℂ) :
    tone (upper u * g) v = e (u * (v.1 * v.2) / (det g : ℂ)) * tone g v := by
  rw [tone,tone,Z_upper,R_upper,add_mul,add_mul,e.map_add_eq_mul,
      show u / (det g : ℂ) * v.1 * v.2 = u * (v.1 * v.2) / (det g : ℂ) by ring]
  ring

lemma norm_tone (g : GL2 ℂ) (v : ℂ × ℂ) :
    ‖tone g v‖ = G (size v / R g) / R g := by
  simp [tone,norm_e,Real.norm_of_nonneg (G_pos _).le,Real.norm_of_nonneg (R_pos _).le]

lemma integrable_tone (g : GL2 ℂ) : Integrable (tone g) := by
  apply (integrable_norm_iff (continuous_tone continuous_const continuous_id).aestronglyMeasurable).mp
  simp_rw [norm_tone,size,add_div,G_add]
  exact ((oval_integrable (R_pos g)).mul_prod (oval_integrable (R_pos g))).div_const _

lemma tone_wave (g : GL2 ℂ) (x s : ℂ) :
    (∫ y, e (s*y) * tone g (x,y)) =
      (G (size (row (x / (det g : ℂ), s) g)) : ℂ) / 2 := by
  calc
    _ = (G (‖x‖^2 / R g) : ℂ) / R g *
        ∫ y : ℂ, e ((s + Z g * x)*y) * G (‖y‖^2 / R g) := by
      rw [← integral_const_mul]
      congr 1
      funext y
      rw [tone,size,add_div,G_add,Complex.ofReal_mul,add_mul,e.map_add_eq_mul]
      ring
    _ = _ := by
      rw [oval (R_pos _),size_row,G_add,Complex.ofReal_mul]
      have := R_ne g
      field_simp

private lemma full_wave (g : GL2 ℂ) (a b D : ℂ) :
    (∫ v : ℂ × ℂ, e (-(a*v.2 + b*v.1) / D) * tone g v) =
      ∫ x, e (-b*x / D) *
        ((G (size (row (x / (det g : ℂ), -a/D) g)) : ℂ) / 2) := by
  rw [Measure.volume_eq_prod,integral_prod]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [← tone_wave,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [show -(a*y + b*x) / D = -b*x / D + -a / D * y by ring,
      e.map_add_eq_mul,mul_assoc]
  · exact (integrable_tone g).mono (((continuous_e.comp (((continuous_const.mul continuous_snd).add (continuous_const.mul continuous_fst)).neg.div_const D)).mul (continuous_tone continuous_const continuous_id)).aestronglyMeasurable) (by simp [norm_e])

lemma tone_lower (g : GL2 ℂ) (u a b : ℂ) :
    (∫ v : ℂ × ℂ, e (-(a*v.2 + b*v.1) / (det g : ℂ)) * tone (lower u * g) v) =
      e (-u * (a*b) / (det g : ℂ)) *
      ∫ v : ℂ × ℂ, e (-(a*v.2 + b*v.1) / (det g : ℂ)) * tone g v := by
  rw [full_wave, full_wave, ← integral_const_mul,
    ← integral_add_left_eq_self _ (u*a)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [show -b * (u*a + x) / (det g : ℂ) =
    -u * (a*b) / (det g : ℂ) + -b*x / (det g : ℂ) by ring,
    e.map_add_eq_mul,mul_assoc,row_mul,map_mul,det_lower,one_mul]
  rw [show row ((u*a+x) / (det g : ℂ), -a / (det g : ℂ)) (lower u) =
    (x / (det g : ℂ), -a / (det g : ℂ)) by simp [row]; ring]

lemma envelope {K : Set (GL2 ℂ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ K, ∀ v, ‖tone g v‖ ≤ G (‖v‖^2 / C) * C := by
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn continuous_R.continuousOn
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn
    (continuous_R.inv₀ (fun g => (R_pos _).ne')).continuousOn
  let C := max (max a b) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine ⟨C,hC,fun g hg v => ?_⟩
  rw [norm_tone,div_eq_mul_inv _ (R g)]
  refine mul_le_mul (G_antitone ?_) ?_ (inv_nonneg.mpr (R_pos _).le) (G_pos _).le
  · have hsize : ‖v‖^2 ≤ size v := by
      rw [Prod.norm_def,size,max_def]
      split <;> nlinarith
    exact div_le_div₀ ((sq_nonneg _).trans hsize) hsize (R_pos _)
      (((le_abs_self _).trans (ha _ hg)).trans
        ((le_max_left ..).trans (le_max_left ..)))
  · exact ((le_abs_self _).trans (hb _ hg)).trans
      ((le_max_right ..).trans (le_max_left ..))

lemma rapid {K : Set (GL2 ℂ)} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ K, ∀ v, ‖v‖^n * ‖tone g v‖ ≤ C := by
  obtain ⟨a,ha,h⟩ := envelope hK
  refine ⟨n.factorial * Real.exp a * a, by positivity, fun g hg v => ?_⟩
  calc
    _ ≤ (Real.exp ‖v‖ * n.factorial) * (G (‖v‖^2 / a) * a) :=
      mul_le_mul ((div_le_iff₀ (by positivity)).mp
        (Real.pow_div_factorial_le_exp _ (norm_nonneg _) n))
        (h g hg v) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_comm (Real.exp _), ← mul_assoc, mul_assoc _ (Real.exp _),G, ← Real.exp_add]
      gcongr
      rw [← mul_div_assoc]
      apply (add_le_of_le_sub_left ?_)
      rw [div_le_iff₀ ha]
      nlinarith [sq_nonneg (‖v‖ - a/2),
        mul_nonneg (show 0 ≤ 2*π-1 by linarith [Real.two_le_pi]) (sq_nonneg ‖v‖)]

end Theta.Clarina
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Quiet -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Filter Topology XL.Auto GL2
open scoped Real ComplexConjugate ComplexOrder
namespace Theta.Clarina


def weight (g : GL2 ℂ) : ℂ := ‖(det g : ℂ)‖

lemma continuous_weight : Continuous weight := Complex.continuous_ofReal.comp (Units.continuous_val.comp GL2.continuous_det).norm

lemma weight_ne (g : GL2 ℂ) : weight g ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Arch.det_norm_pos g).ne'

lemma weight_scalar (g : GL2 ℂ) : weight (scalar (rise g)) = R g := by
  simp [weight,rise_norm]

def Quiet (D : Amp (GL2 ℂ)) : Prop :=
  ∀ v, D (fun k => G (size (row v k))) = 0




lemma calm (A : Amp (GL2 ℂ)) (hs : ∀ k ∈ Arch.orth ℂ, Amp.point k * A = A)
    (hm : A (fun g => weight g / R g) = 1)
    {F : GL2 ℂ → ℂ} (hF : Continuous F)
    (hc : ∀ z, F (scalar z) = F 1)
    (hz : ∀ D, Quiet D → D (fun g => F g / weight g) = 0) :
    A F = F 1 := by
  let B := A.weigh weight
  let p g := scalar (rise g)
  have hp : Continuous p := GL2.continuous_scalar.comp continuous_rise
  let D := B - B.push p
  have cmp {f : GL2 ℂ → ℂ} (hf : Continuous f) :
      D f = 0 ↔
      A (fun g => weight g * f g) = A (fun g => weight g * f (p g)) := by
    dsimp only [D,B]
    rw [Amp.sub_apply,sub_eq_zero,Amp.push_apply _ hp hf,
      Amp.weigh_apply _ continuous_weight hf,
      Amp.weigh_apply _ continuous_weight (show Continuous (fun x => f (p x)) from hf.comp hp)]
  have q : Quiet D := by
    intro v
    obtain ⟨k,hk,hr⟩ := turn v
    have hG : Continuous (fun g : GL2 ℂ => (G (size (row v g)) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_G.comp (continuous_size.comp (continuous_row continuous_const continuous_id)))
    rw [cmp hG]
    conv_lhs =>
      rw [← hs k hk, Amp.mul_apply _ _ (show Continuous (fun g => weight g * (G (size (row v g)) : ℂ)) from continuous_weight.mul hG),
          Amp.point_apply _ (show Continuous (fun x => A (fun y => weight (x * y) * (G (size (row v (x * y))) : ℂ))) from A.continuous ((continuous_weight.comp continuous_mul).mul (hG.comp continuous_mul)))]
    refine congrArg _ (funext fun g => ?_)
    simp [hr,p,size_scalar,rise_norm,weight,Arch.orth_det hk]
  have hf : Continuous (fun g => F g / weight g) := hF.div continuous_weight weight_ne
  have hw : Continuous (fun g => weight g / R g) :=
    continuous_weight.div (Complex.continuous_ofReal.comp continuous_R) R_ne
  calc
    _ = A (fun g => weight g * (F g / weight g)) := by
        refine congrArg _ (funext fun g => ?_)
        have := weight_ne g
        field_simp
    _ = _ := (cmp hf).mp (hz D q)
    _ = F 1 * A (fun g => weight g / R g) := by
        rw [← Amp.eval_left _ _ hw]
        refine congrArg _ (funext fun g => ?_)
        simp only [p,hc,weight_scalar]
        ring
    _ = F 1 := by rw [hm,mul_one]

end Theta.Clarina
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Rest -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Filter Topology XL.Auto GL2
open scoped Real ComplexConjugate ComplexOrder
namespace Theta.Clarina

lemma Quiet.tone_zero {D : Amp (GL2 ℂ)} (h : Quiet D)
    (g : GL2 ℂ) (x y : ℂ) :
    D (fun k => tone (g*k) ((det k : ℂ)*x,y)) = 0 := by
  let F k b := tone (g*k) ((det k : ℂ)*x,b)
  have fc : Continuous (fun z : GL2 ℂ × ℂ => F z.1 z.2) :=
    continuous_tone (continuous_const.mul continuous_fst) (((Units.continuous_val.comp (GL2.continuous_det.comp continuous_fst)).mul continuous_const).prodMk continuous_snd)
  have hd (s : ℂ) : Amp.Dominated volume (fun k b => e (s*b) * F k b) := by
    refine ⟨(continuous_e.comp (continuous_const.mul continuous_snd)).mul fc,
      fun K hK => ?_⟩
    obtain ⟨C,hC,bound⟩ := envelope (hK.image (continuous_const (y:=g) |>.mul continuous_id))
    refine ⟨_, (oval_integrable hC).mul_const C, .of_forall (fun b k hk => ?_)⟩
    rw [norm_mul,norm_e,one_mul]
    apply (bound (g*k) ⟨k,hk,rfl⟩ _).trans
    refine mul_le_mul_of_nonneg_right (G_antitone ?_) hC.le
    rw [Prod.norm_def]
    gcongr
    exact le_max_right ..
  have cf (b) : Continuous (fun k => F k b) :=
    continuous_tone (continuous_const.mul continuous_id) (((Units.continuous_val.comp GL2.continuous_det).mul continuous_const).prodMk continuous_const)
  have c : Continuous (fun b => D (fun k => F k b)) :=
    D.continuous (continuous_tone (continuous_const.mul continuous_snd) (((Units.continuous_val.comp (GL2.continuous_det.comp continuous_snd)).mul continuous_const).prodMk continuous_fst))
  have i : Integrable (fun b => D (fun k => F k b)) := by
    simpa using ((hd 0).fubini D).1
  refine congrFun (wave_zero c i ?_) y
  intro s
  simp only [← D.eval_left _ (cf _)]
  rw [← D.integral_swap (hd s)]
  let v := row (x / (det g : ℂ), s) g
  calc
    _ = D (fun k => G (size (row v k))) * 2⁻¹ := by
      rw [← D.eval_right _ (show Continuous (fun k => (G (size (row v k)) : ℂ)) from Complex.continuous_ofReal.comp (continuous_G.comp (continuous_size.comp (continuous_row continuous_const continuous_id))))]
      refine congrArg _ (funext fun k => ?_)
      have e : (det k : ℂ)*x / (det (g*k) : ℂ) = x / (det g : ℂ) := by
        rw [map_mul,Units.val_mul]; field_simp
      unfold F
      rw [tone_wave, e,row_mul]
      rfl
    _ = 0 := by rw [h v,zero_mul]

end Theta.Clarina
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Clarina.Overlay -/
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
open Clarina
open scoped NNReal

variable (v : Spot K none) (h : v.deg = 2)

lemma frame_ψ (x : v.F) : v.ψ x = e (v.cplx h x) := v.ψ_cplx ..

abbrev project := GL2.map (v.cplx h).toRingHom

lemma continuous_project : Continuous (project v h) :=
  GL2.continuous_map (v.cplx_isometry h).continuous

lemma project_det (g : GL2 v.F) :
    v.cplx h (det g : v.F) = (det (project v h g) : ℂ) := by
  rw [project,det_map]; rfl

lemma frame_sign (u : v.F) (g : GL2 v.F) (x : t.J v) :
    v.ψ (u * t.q v x / (det g : v.F)) =
      e (v.cplx h u * ((t.frame v h x).1 * (t.frame v h x).2) /
        (det (project v h g) : ℂ)) := by
  rw [frame_ψ v h,map_div₀,map_mul,frame_q,project_det]

private lemma frame_whirl {c : ℝ≥0} (hc : (t.breath v).map (t.frame v h) = c • volume)
    (f : ℂ × ℂ → ℂ) (g : GL2 v.F) (y : t.J v) :
    t.whirl v (det g) (fun x => f (t.frame v h x)) y = c • ∫ z : ℂ × ℂ,
      e (-((t.frame v h y).1 * z.2 + (t.frame v h y).2 * z.1)
         / (det (project v h g) : ℂ)) * f z := by
  rw [← integral_smul_nnreal_measure, ← hc,(t.frame_emb v h).measurableEmbedding.integral_map,
    whirl_def]
  simp only [ping_def, frame_ψ v h,map_div₀,map_neg,frame_cross,project_det]

def clarina : t.Note v where
  play g x := tone (project v h g) (t.frame v h x)
  cont := continuous_tone ((continuous_project v h).comp continuous_fst)
    ((t.continuous_frame v h).comp continuous_snd)
  integrable g := by
    obtain ⟨c,hc⟩ := t.frame_vol v h
    change Integrable (tone (project v h g) ∘ t.frame v h) _
    refine (t.frame_emb v h).measurableEmbedding.integrable_map_iff.mp ?_
    rw [hc]
    exact (integrable_tone _).smul_measure_nnreal
  play_diagA u g x := by rw [project,map_mul,map_diagA,tone_diagA]
  play_upper u g x := by
    rw [t.frame_sign v h,project,map_mul,map_upper,tone_upper]
    rfl
  play_lower u g y := by
    obtain ⟨c,hc⟩ := t.frame_vol v h
    rw [frame_whirl t v h hc, frame_whirl t v h hc,t.frame_sign v h,map_neg,
        project,map_mul,map_lower,tone_lower,mul_smul_comm]
    rfl
  nonneg x := by rw [map_one]; exact (tone_one _).le
  pos := by rw [map_one]; exact tone_one _

lemma clarina_play (g : GL2 v.F) (x : t.J v) :
    (t.clarina v h).play g x = tone (project v h g) (t.frame v h x) := by rfl

lemma clarina_rapid {S : Set (GL2 v.F)} (hc : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ S, ∀ x, ‖x‖^n * ‖(t.clarina v h).play g x‖ ≤ C := by
  obtain ⟨C,hC,b⟩ := rapid (hc.image (continuous_project v h)) n
  refine ⟨C,hC,fun g hg x => ?_⟩
  rw [clarina_play,← t.frame_norm v h x]
  exact b _ ⟨g,hg,rfl⟩ _

abbrev pull := GL2.map (v.cplx h).symm.toRingHom

lemma continuous_pull : Continuous (pull v h) := by
  apply GL2.continuous_map
  apply (v.cplx_isometry h).isEmbedding.continuous_iff.mpr
  change Continuous (fun z => v.cplx h ((v.cplx h).symm z))
  simp; exact continuous_id

lemma project_pull (k : GL2 ℂ) : project v h (pull v h k) = k := by
  apply GL2.ext <;> simp [project,pull]

lemma clarina_shift :
    ∃ U : GL2 ℂ → (t.J v)ˣ, Continuous U ∧
      (∀ k, t.qU v (U k) = det (pull v h k)) ∧
      ∀ D : Amp (GL2 ℂ), Quiet D → ∀ g x,
        D (fun k => (t.clarina v h).play (g * pull v h k) ((U k : t.J v) * x)) = 0 := by
  obtain ⟨U,c,r⟩ := t.frame_shift v h
  refine ⟨fun k => U (det k), c.comp GL2.continuous_det, fun k => ?_, fun D hd g x => ?_⟩
  · refine Units.ext ((v.cplx h).injective ?_)
    change (v.cplx h) (t.q v _) = _
    rw [frame_q,r,project_det,project_pull]
    exact mul_one _
  · simp only [clarina_play,map_mul,project_pull,r]
    obtain ⟨a,b⟩ := t.frame v h x
    simp only [Prod.mk_mul_mk,one_mul]
    exact hd.tone_zero _ _ _

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Law -/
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





structure Law (d : v.Fˣ) (F : GL2 v.F → t.J v → ℂ) : Prop where
  reed (g : GL2 v.F) : t.Reed v (F g)
  dia (a : v.Fˣ) (g : GL2 v.F) : F (diagA a * g) = F g
  up (a : v.F) (g : GL2 v.F) (x : t.J v) :
    F (upper a * g) x = t.chirp v (a / (det g * d : v.Fˣ).val) x * F g x
  flip (g : GL2 v.F) (y : t.J v) :
    t.whirl v (det g * d : v.Fˣ).val (F g) y =
      t.strike v (det g * d : v.Fˣ).val⁻¹ * F (turn * g) y

lemma law_zero (d : v.Fˣ) : t.Law v d (fun _ _ => 0) :=
  ⟨fun _ => t.reed_zero v, fun _ _ => rfl, by simp, by simp [whirl_zero]⟩

variable {t v} {d : v.Fˣ} {F G : GL2 v.F → t.J v → ℂ}

lemma Law.add (h : t.Law v d F) (k : t.Law v d G) :
    t.Law v d (fun g x => F g x + G g x) where
  reed g := (h.reed g).add (k.reed g)
  dia _ _ := by rw [h.dia,k.dia]
  up _ _ _ := by rw [h.up,k.up,mul_add]
  flip g _ := by rw [whirl_add (h.reed g) (k.reed g),h.flip,k.flip,mul_add]

lemma Law.const_mul (h : t.Law v d F) (c : ℂ) :
    t.Law v d (fun g x => c * F g x) where
  reed g := (h.reed g).const_mul c
  dia _ _ := by rw [h.dia]
  up _ _ _ := by rw [h.up,mul_left_comm]
  flip _ _ := by rw [whirl_const_mul,h.flip,mul_left_comm]

lemma law_sum {ι : Type} (s : Finset ι) (P : ι → GL2 v.F → t.J v → ℂ)
    (h : ∀ i, t.Law v d (P i)) : t.Law v d (fun g x => ∑ i ∈ s, P i g x) := by
  induction s using Finset.induction_on with
  | empty => simpa using t.law_zero v d
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma Law.low (h : t.Law v d F) (a : v.F) (g : GL2 v.F) (y : t.J v) :
    t.whirl v (det g * d : v.Fˣ).val (F (lower a * g)) y =
      t.chirp v (-a / (det g * d : v.Fˣ).val) y *
      t.whirl v (det g * d : v.Fˣ).val (F g) y := by
  have e : turn * lower a = upper (-a) * turn := by apply GL2.ext <;> simp
  have z := h.flip (lower a * g) y
  rw [map_mul,det_lower,one_mul,← mul_assoc,e,mul_assoc,h.up,map_mul,det_turn,one_mul] at z
  rw [z,h.flip,mul_left_comm]

lemma Law.uniq (h : t.Law v d F) (k : t.Law v d G) (e : F 1 = G 1) : F = G := by
  have step (g : GL2 v.F) : ∀ a, F a = G a → F (g*a) = G (g*a) := by
    induction g using GL.induct with
    | diag => intro a ha; rw [h.dia,k.dia,ha]
    | unip => intro a ha; ext1; rw [h.up,k.up,ha]
    | s =>
      intro a ha
      funext y
      apply mul_left_cancel₀ (t.strike_ne v (inv_ne_zero (det a * d).ne_zero))
      rw [← h.flip,← k.flip,ha]
    | mul _ _ ih jh =>
      intro a ha
      rw [mul_assoc]
      exact ih _ (jh a ha)
  funext g
  simpa using step g 1 e

lemma Law.right (h : t.Law v d F) (k : GL2 v.F) :
    t.Law v (det k * d) (fun g => F (g*k)) where
  reed _ := h.reed _
  dia _ _ := by rw [mul_assoc,h.dia]
  up _ _ _ := by rw [mul_assoc,h.up,map_mul,mul_assoc]
  flip _ _ := by rw [← mul_assoc _ _ d, ← map_mul,h.flip,mul_assoc turn]

lemma Law.fixed (h : t.Law v d F) (k : GL2 v.F) (hk : det k = 1) (e : F k = F 1)
    (g : GL2 v.F) : F (g*k) = F g := by
  have r := h.right k
  rw [hk,one_mul] at r
  exact congrFun (r.uniq h (by simpa)) g


lemma Law.scale (h : t.Law v d F) (u : (t.J v)ˣ) {b : v.Fˣ} (e : b * t.qU v u = d) :
    t.Law v b (fun g x => F g (u.val * x)) := by
  have val (g) : (det g * d : v.Fˣ).val =
      (det g * b : v.Fˣ).val * t.q v u.val := by
    rw [← e,← mul_assoc]; rfl
  have nz := t.q_unit v u
  refine ⟨fun g => (h.reed g).scale u, fun _ _ => by rw [h.dia], ?_, ?_⟩
  · intro a g x
    rw [h.up,chirp,chirp,val,map_mul (t.q v)]
    refine congrArg (· * F g (u.val * x)) (congrArg v.ψ ?_)
    field_simp
  intro g y
  have eq : (det g * b : v.Fˣ).val⁻¹ = (det g * d : v.Fˣ).val⁻¹ * t.q v u.val := by
    rw [val]
    field_simp
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (t.mass_unit v u).ne')
  rw [← mul_assoc _ (t.strike v _),eq,
      t.strike_scale v (inv_ne_zero (det g * d).ne_zero) u, ← h.flip,whirl_def,whirl_def]
  conv_rhs => rw [t.scale_integral v u]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun x => ?_))
  dsimp only
  rw [ping_def,ping_def,cross_mul,val]
  refine congrArg (· * F g (u.val * x)) (congrArg v.ψ ?_)
  field_simp


end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Damp -/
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

variable {t v} {d : v.Fˣ} {F : GL2 v.F → t.J v → ℂ}

def Still (F : GL2 v.F → t.J v → ℂ) (a : v.F) : Prop :=
  (∀ g, F (g * upper a) = F g) ∧ (∀ g, F (g * lower a) = F g)

lemma Law.still (h : t.Law v d F) (a : v.F)
    (u : ∀ x, F 1 x ≠ 0 → t.chirp v (a / d.val) x = 1)
    (l : ∀ x, t.whirl v d.val (F 1) x ≠ 0 → t.chirp v (-a / d.val) x = 1) :
    Still F a := by
  constructor
  · apply h.fixed _ (det_upper a)
    conv_lhs => rw [← mul_one (upper a)]
    funext x
    rw [h.up,map_one,one_mul]
    by_cases e : F 1 x = 0
    · rw [e,mul_zero]
    rw [u x e,one_mul]
  apply h.fixed _ (det_lower a)
  apply whirl_inj (h.reed _) (h.reed _) d.ne_zero
  funext x
  have := h.low a 1 x
  rw [mul_one,map_one,one_mul] at this
  rw [this]
  by_cases e : t.whirl v d.val (F 1) x = 0
  · rw [e,mul_zero]
  rw [l x e,one_mul]

lemma Reed.gag {f : t.J v → ℂ} (hf : t.Reed v f) (b : v.F) :
    ∀ᶠ a in 𝓝 0, ∀ x, f x ≠ 0 → t.chirp v (a / b) x = 1 := by
  have g := lc_eventually (f := fun a x => t.chirp v (a / b) x)
    (v.isLocallyConstant_ψ.comp_continuous
      ((continuous_fst.div_const b).mul ((t.continuous_q v).comp continuous_snd))) hf.supp 0
  filter_upwards [g] with a ha x hx
  rw [ha x (subset_tsupport _ hx)]
  simp [chirp]

lemma Law.tiny (h : t.Law v d F) : ∀ᶠ a in 𝓝 0, Still F a := by
  have n : Tendsto (fun z : v.F => -z) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : v.F)
  filter_upwards [(h.reed 1).gag d.val,n.eventually (((h.reed 1).whirl d.ne_zero).gag d.val)] with a u l
  exact h.still a u l

lemma Law.clear (h : t.Law v d F) (g : GL2 v.F) (r z y : v.F)
    (ez : g.c + g.d * z = r) (ey : r * y + g.d = 1)
    (lz : Still F z) (uy : Still F y) (lr : Still F (-r))
    (ux : Still F ((g * lower z * upper y).b / (det g).val)) : F g = F 1 := by
  let j := g * lower z * upper y
  have c : j.c = r := by simpa [j] using ez
  have d' : j.d = 1 := by simp [j,ez,ey]
  have dt : det j = det g := by simp [j]
  have e : j * lower (-r) = diagA (det g) * upper (j.b / (det g).val) := by
    apply GL2.ext <;> simp [c,d']
    · rw [← dt,val_det,d',c]
      ring
    · field_simp
  rw [← lz.2 g, ← uy.1 (g * lower z), ← lr.2 j,e,ux.1]
  simpa using h.dia (det g) 1


lemma Law.lc_one (h : t.Law v d F) : ∀ᶠ g in 𝓝 1, F g = F 1 := by
  obtain ⟨R,hR,quiet⟩ := Metric.mem_nhds_iff.mp h.tiny
  obtain ⟨r,rpos,rlt⟩ := NormedField.exists_norm_lt v.F hR
  have rn := norm_pos_iff.mp rpos
  let g₀ : GL2 v.F := 1
  let z (g : GL2 v.F) := (r - g.c) / g.d
  let y (g : GL2 v.F) := (1 - g.d) / r
  let x (g : GL2 v.F) := (g * lower (z g) * upper (y g)).b / (det g).val
  have hd : g₀.d ≠ 0 := one_ne_zero
  have cz : ContinuousAt z g₀ :=
    ((continuous_const.sub continuous_c).continuousAt).div continuous_d.continuousAt hd
  have cy : ContinuousAt y g₀ := ((continuous_const.sub continuous_d).div_const _).continuousAt
  have cx : ContinuousAt x g₀ :=
    (continuous_b.continuousAt.comp
      ((continuousAt_id.mul (continuous_lower.continuousAt.comp cz)).mul
        (continuous_upper.continuousAt.comp cy))).div
      (Units.continuous_val.comp continuous_det).continuousAt (det g₀).ne_zero

  have q {f : GL2 v.F → v.F} (c : ContinuousAt f g₀) (m : ‖f g₀‖ < R) :
      ∀ᶠ g in 𝓝 g₀, Still F (f g) :=
    (c.norm.eventually (gt_mem_nhds m)).mono fun _ k =>
      quiet (by simpa [Set.mem_Iio] using k)
  filter_upwards [q cz (by simp [z,g₀,rlt]), q cy (by simp [y,g₀,hR]),
      q cx (by simp [x,y,g₀,hR]),continuous_d.continuousAt.eventually_ne hd]
      with g qz qy qx ng
  apply h.clear g r _ _ _ _ qz qy (quiet (by simpa)) qx
  · dsimp only [z]
    rw [mul_div_cancel₀ _ ng]
    ring
  · dsimp only [y]
    rw [mul_div_cancel₀ _ rn]
    ring

lemma Law.lc (h : t.Law v d F) : IsLocallyConstant F := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  have n : Tendsto (· * g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (show Continuous (· * g⁻¹) from continuous_id'.mul continuous_const).tendsto g
  simpa using n.eventually (h.right g).lc_one

lemma Law.both (h : t.Law v d F) : IsLocallyConstant (Function.uncurry F) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_
  filter_upwards [(continuous_fst.tendsto p).eventually (h.lc.eventually_eq p.1),
    (continuous_snd.tendsto p).eventually ((h.reed p.1).lc.eventually_eq p.2)]
    with z e k
  rw [Function.uncurry_apply_pair,e]
  exact k

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Rim -/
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

lemma mass_pos {x : v.F} (hx : x ≠ 0) : 0 < v.mass x :=
  pow_pos (norm_pos_iff.mpr hx) _

lemma mass_mul (x y : v.F) : v.mass (x*y) = v.mass x * v.mass y := by
  simp [Spot.mass, mul_pow]

lemma wash {b : v.F} (hb : b ≠ 0) (S : Set v.F) (f : v.F → ℂ) :
    (∫ x in (b * ·) '' S, f x ∂Measure.addHaar) =
      v.mass b * ∫ x in S, f (b*x) ∂Measure.addHaar := by
  have e : MeasurableEmbedding (b * ·) :=
    (Homeomorph.smul (α:=v.F) (Units.mk0 b hb)).measurableEmbedding
  have h := e.setIntegral_map (μ:=Measure.addHaar) f ((b * ·) '' S)
  have m := mass_pos v hb
  rw [Set.preimage_image_eq _ e.injective, Spot.map_mul_measure _ _ hb,Measure.restrict_smul,
      integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr m).le,Complex.real_smul,
      Complex.ofReal_inv] at h
  exact (inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.mpr m.ne')).mp h

def pulse (S : Set v.F) (a : v.F) (x : t.J v) :=
  ∫ y in S, t.chirp v (a*y) x ∂Measure.addHaar

lemma pulse_scale (S : Set v.F) (u : (t.J v)ˣ) (a : v.F) :
    t.pulse v ((t.q v u.val * ·) '' S) a =
      (fun x => v.mass (t.q v u.val) * t.pulse v S a (u.val * x)) := by
  funext x
  rw [pulse,pulse,wash _ (t.q_unit v u)]
  simp only [chirp,map_mul]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun y => ?_))
  dsimp only
  apply congrArg v.ψ
  ring

lemma pulse_compact (hs : ¬ t.Split v) (D : AddSubgroup v.F)
    (hD : (D : Set v.F) ∈ 𝓝 0) {a : v.F} (ha : a ≠ 0) :
    HasCompactSupport (t.pulse v D a) := by
  obtain ⟨C,h⟩ := v.bounded_dual hD
  refine .of_support_subset_isCompact (isCompact_closedBall 0 (Real.sqrt (C / ‖a‖)))
    fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀' (norm_pos_iff.mpr ha)).mpr ?_)
  rw [← t.anisotropic v hs, ← norm_mul]
  apply h
  intro y hy
  apply mul_right_cancel₀ hx
  rw [one_mul,pulse,← integral_const_mul]
  conv_rhs => rw [← slide _ D hy]
  congr 1
  funext z
  rw [chirp,chirp,← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma wash_pulse (S : Set v.F) (hS : IsCompact S) (a : v.F) (C : AddSubgroup (t.J v))
    (hC : IsCompact (C : Set (t.J v))) (sub : tsupport (t.pulse v S a) ⊆ C) :
    IntegrableOn (fun x => t.stroke v C (a*x)) S Measure.addHaar ∧
    (∫ x in S, t.stroke v C (a*x) ∂Measure.addHaar) =
      ∫ y, t.pulse v S a y ∂(t.breath v) := by
  have hi : Integrable (Function.uncurry (fun x y => t.chirp v (a*x) y))
      ((Measure.addHaar.restrict S).prod ((t.breath v).restrict (C : Set (t.J v)))) := by
    rw [Measure.prod_restrict]
    exact (v.continuous_ψ.comp ((continuous_const.mul continuous_fst).mul
      ((t.continuous_q v).comp continuous_snd))).continuousOn.integrableOn_compact (hS.prod hC)
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).trans ?_⟩
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (f := t.pulse v S a)
    fun x hx => by_contra fun h => hx (sub (subset_tsupport _ h))

lemma rim (hs : ¬ t.Split v) :
    ∃ A : Set v.F, IsCompact A ∧ IsOpen A ∧ 1 ∈ A ∧ (∀ x ∈ A, x ≠ 0) ∧
      ∀ a : v.F, a ≠ 0 →
        IntegrableOn (fun x => t.strike v (a*x)) A Measure.addHaar ∧
        (∫ x in A, t.strike v (a*x) ∂Measure.addHaar) = 0 := by
  obtain ⟨y,hy,hy'⟩ := NormedField.exists_norm_lt v.F one_pos
  let u := t.ιU v (Units.mk0 y (norm_pos_iff.mp hy))
  let b := t.q v u.val
  have bn : b ≠ 0 := t.q_unit v u
  have hb : ‖b‖ < 1 := by
    change ‖t.q v (t.ι v y)‖ < _
    rw [q_ι,norm_pow]
    exact pow_lt_one₀ hy.le hy' (by decide)
  let S := Metric.closedBall (0 : v.F) 1
  let T := (b * ·) '' S
  have k : IsCompact S := isCompact_closedBall ..
  have o : IsOpen S := IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have k' : IsCompact T := k.image (continuous_const.mul continuous_id')
  have o' : IsOpen T :=
    (Homeomorph.smul (α:=v.F) (Units.mk0 b bn)).isOpenMap _ o
  have tiny : ∀ x ∈ T, ‖x‖ < 1 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa [S] using hx)).trans_lt hb
  have sub : T ⊆ S := fun x hx => by simpa [S] using (tiny x hx).le
  let A := S \ T
  have z : ∀ x ∈ A, x ≠ 0 := by
    rintro _ ⟨-,hx⟩ rfl
    exact hx ⟨0,by simp [S],mul_zero _⟩
  have hA : IsCompact A := k.diff o'
  refine ⟨A,hA,o.sdiff k'.isClosed, ⟨by simp [S], fun h => by simpa using tiny 1 h⟩,
    z, fun a ha => ?_⟩
  obtain ⟨W,hW,g⟩ := t.strike_stable v (hA.image (f:=(a * ·)) (by fun_prop)) (by
    rintro _ ⟨x,hx,rfl⟩
    exact mul_ne_zero ha (z _ hx))
  have P : HasCompactSupport (t.pulse v S a) :=
    t.pulse_compact v hs (disk 1 zero_le_one) (Metric.closedBall_mem_nhds _ one_pos) ha
  have st : t.pulse v T a = _ := t.pulse_scale v S u a
  have Q : HasCompactSupport (t.pulse v T a) := by
    rw [st]
    exact (P.comp_homeomorph (Homeomorph.smul u)).mul_left
  obtain ⟨C,hC,sub'⟩ := t.canvas v (hW.union (IsCompact.union P Q))
  have e : Set.EqOn (fun x => t.stroke v C (a*x)) (fun x => t.strike v (a*x)) A :=
    fun x hx => g C hC (fun _ p => sub' (Or.inl p)) _ ⟨x,hx,rfl⟩
  obtain ⟨i,p⟩ := t.wash_pulse v S k a C hC (fun _ h => sub' (Or.inr (Or.inl h)))
  obtain ⟨-,q⟩ := t.wash_pulse v T k' a C hC (fun _ h => sub' (Or.inr (Or.inr h)))
  refine ⟨(i.mono_set Set.sdiff_subset).congr_fun e hA.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun hA.measurableSet e]
  dsimp only [A]
  rw [setIntegral_sdiff k'.measurableSet i sub,p,q,st,integral_const_mul,
      ← t.scale_integral v u, sub_self]

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Shade -/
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

def hueSign (a : v.Fˣ) : ℂ := if a ∈ (t.qU v).range then 1 else -1

def swell (a : v.F) : ℂ := t.strike v a / t.strike v 1

lemma swell_one : t.swell v 1 = 1 := div_self (t.strike_ne v one_ne_zero)

lemma strike_swell (a : v.F) : t.strike v a = t.swell v a * t.strike v 1 :=
  (div_mul_cancel₀ _ (t.strike_ne v one_ne_zero)).symm

lemma swell_ne {a : v.F} (ha : a ≠ 0) : t.swell v a ≠ 0 :=
  div_ne_zero (t.strike_ne v ha) (t.strike_ne v one_ne_zero)

variable [CFT.Post]

lemma shade_index : (t.qU v).range.index = if t.Split v then 1 else 2 := by
  obtain ⟨w⟩ := t.over_nonempty v
  rw [t.qU_range v w,CFT.Post.index,Flight.stretch,t.two]

lemma shade_split (hs : t.Split v) : (t.qU v).range = ⊤ := by
  rw [← Subgroup.index_eq_one,shade_index,ite_eq_left hs]

lemma shade_mul (a b : v.Fˣ) : a * b ∈ (t.qU v).range ↔
    (a ∈ (t.qU v).range ↔ b ∈ (t.qU v).range) := by
  by_cases hs : t.Split v
  · simp [t.shade_split v hs]
  exact Subgroup.mul_mem_iff_of_index_two (by rw [t.shade_index,ite_eq_right hs])

lemma hueSign_mul (a b : v.Fˣ) : t.hueSign v (a*b) = t.hueSign v a * t.hueSign v b := by
  by_cases h : a ∈ (t.qU v).range <;> by_cases k : b ∈ (t.qU v).range <;>
    simp [-MonoidHom.mem_range,hueSign,shade_mul,h,k]

def overtone (a : v.Fˣ) := v.mass a * t.strike v a

lemma overtone_congr {a b : v.Fˣ} (h : a ∈ (t.qU v).range ↔ b ∈ (t.qU v).range) :
    t.overtone v a = t.overtone v b := by
  have : b⁻¹ * a ∈ (t.qU v).range := by rwa [shade_mul,Subgroup.inv_mem_iff,iff_comm]
  obtain ⟨u,e⟩ := this
  rw [show a = b * t.qU v u by rw [e,mul_inv_cancel_left], overtone,overtone,Units.val_mul,
      mass_mul,Complex.ofReal_mul,mul_assoc]
  exact congrArg (_ * ·) (t.strike_scale v b.ne_zero u)

lemma overtone_opposite (d : v.Fˣ) (hd : d ∉ (t.qU v).range) :
    t.overtone v 1 + t.overtone v d = 0 := by
  have ns : ¬ t.Split v := fun hs => hd (by rw [t.shade_split v hs]; trivial)
  have fixed (u : v.Fˣ) :
      t.overtone v u + t.overtone v (d*u) = t.overtone v 1 + t.overtone v d := by
    by_cases h : u ∈ (t.qU v).range
    · congr 1 <;> apply overtone_congr <;> simp [-MonoidHom.mem_range,shade_mul,h]
    rw [add_comm]
    congr 1 <;> apply overtone_congr <;> simp [-MonoidHom.mem_range,shade_mul,h,hd]
  obtain ⟨A,k,o,h1,z,g⟩ := t.rim v ns
  obtain ⟨i,e⟩ := g _ one_ne_zero
  simp only [one_mul] at i e
  obtain ⟨j,h⟩ := g _ d.ne_zero
  have pos : 0 < ∫ x in A, (v.mass x)⁻¹ ∂Measure.addHaar := by
    have cont : Continuous v.mass := continuous_norm.pow _
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · refine (o.measure_pos Measure.addHaar ⟨1,h1⟩).trans_le (measure_mono fun x hx => ?_)
      exact ⟨inv_ne_zero (mass_pos v (z x hx)).ne',hx⟩
    · exact .of_forall fun _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)
    · exact (cont.continuousOn.inv₀ (fun x hx => (mass_pos v (z x hx)).ne')).integrableOn_compact k
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne')
  rw [mul_zero, ← integral_complex_ofReal, ← integral_mul_const]
  have eq : Set.EqOn (fun x => ((v.mass x)⁻¹ : ℝ) * (t.overtone v 1 + t.overtone v d))
      (fun x => t.strike v x + v.mass d * t.strike v (d.val * x)) A := by
    intro x hx
    dsimp only
    rw [← fixed (Units.mk0 x (z x hx)),overtone,overtone,Units.val_mul,Units.val_mk0,
        mass_mul,Complex.ofReal_mul,Complex.ofReal_inv,
        inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.mpr (mass_pos v (z x hx)).ne')]
    ring
  rw [setIntegral_congr_fun k.measurableSet eq, integral_add i (j.integrable.const_mul _),
      integral_const_mul, e,h,mul_zero,zero_add]

lemma swell_unit (a : v.Fˣ) : t.swell v a = t.hueSign v a / v.mass a := by
  rw [swell, div_eq_div_iff (t.strike_ne v one_ne_zero)
    (Complex.ofReal_ne_zero.mpr (mass_pos v a.ne_zero).ne'),mul_comm]
  change t.overtone v a = _
  have : t.overtone v 1 = t.strike v 1 := by simp [overtone,Spot.mass]
  rw [← this,hueSign]
  split
  next h =>
    rw [one_mul]
    exact t.overtone_congr v (iff_of_true h (Subgroup.one_mem _))
  next h =>
    rw [neg_one_mul]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact t.overtone_opposite v a h)

lemma swell_mul {a b : v.F} (ha : a ≠ 0) (hb : b ≠ 0) :
    t.swell v (a*b) = t.swell v a * t.swell v b := by
  obtain ⟨a,rfl⟩ := isUnit_iff_ne_zero.mpr ha
  obtain ⟨b,rfl⟩ := isUnit_iff_ne_zero.mpr hb
  rw [← Units.val_mul,swell_unit,swell_unit,swell_unit,hueSign_mul,Units.val_mul,mass_mul,
      Complex.ofReal_mul,div_mul_div_comm]

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Wail -/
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

variable (f : t.J v → ℂ)

def wail (g : GL2 v.F) (x : t.J v) :=
  let δ := (det g).val
  if g.c = 0 then
    t.swell v g.d * (t.chirp v (g.b / g.d / δ) x * f (t.ι v g.d⁻¹ * x))
  else
    (t.swell v g.c / t.strike v 1) * (t.chirp v (g.a / g.c / δ) x *
      t.whirl v g.c (fun y => t.chirp v (g.d / g.c) y * f y) x)

lemma wail_small {g : GL2 v.F} (hc : g.c = 0) :
    t.wail v f g = fun x =>
      t.swell v g.d * (t.chirp v (g.b / g.d / (det g).val) x * f (t.ι v g.d⁻¹ * x)) :=
  funext fun _ => ite_eq_left hc

lemma wail_big {g : GL2 v.F} (hc : g.c ≠ 0) :
    t.wail v f g = fun x =>
      (t.swell v g.c / t.strike v 1) * (t.chirp v (g.a / g.c / (det g).val) x *
        t.whirl v g.c (fun y => t.chirp v (g.d / g.c) y * f y) x) :=
  funext fun _ => ite_eq_right hc

lemma wail_one : t.wail v f 1 = f := by
  rw [wail_small _ _ _ one_c]
  simp [chirp,swell_one]

lemma wail_diag (u : v.Fˣ) (g : GL2 v.F) :
    t.wail v f (diagA u * g) = t.wail v f g := by
  have e (a b : v.F) : u.val * a / b / (u.val * (det g).val) = a / b / (det g).val := by
    field_simp
  funext x
  simp [wail,e]

lemma bottom_ne {g : GL2 v.F} (hc : g.c = 0) : g.d ≠ 0 := by
  intro h
  exact (det g).ne_zero (by rw [val_det,h,hc]; ring)

lemma wail_up (u : v.F) (g : GL2 v.F) (x : t.J v) :
    t.wail v f (upper u * g) x = t.chirp v (u / (det g).val) x * t.wail v f g x := by
  have e (a b : v.F) (hb : b ≠ 0) :
      t.chirp v ((a + u * b) / b / (det g).val) x =
        t.chirp v (u / (det g).val) x * t.chirp v (a / b / (det g).val) x := by
    simp only [chirp,← AddChar.map_add_eq_mul]
    congr 1
    field_simp; ring
  by_cases hc : g.c = 0
  · simp [wail,hc,e _ _ (bottom_ne _ hc)]
    ring
  · simp [wail,hc,e _ _ hc]
    ring

variable {t v f}

lemma Reed.wail (hf : t.Reed v f) (g : GL2 v.F) : t.Reed v (t.wail v f g) := by
  by_cases hc : g.c = 0
  · rw [wail_small _ _ _ hc]
    let u := t.ιU v (Units.mk0 _ (inv_ne_zero (bottom_ne _ hc)))
    exact ((hf.scale u).mul (t.chirp_lc v _)).const_mul _
  rw [wail_big _ _ _ hc]
  exact (((hf.mul (t.chirp_lc v _)).whirl hc).mul (t.chirp_lc v _)).const_mul _


lemma phase_big {g : GL2 v.F} (hc : g.c ≠ 0) (ha : g.a ≠ 0) (z y : t.J v) :
    let δ := (det g).val
    t.chirp v (-(g.a / g.c / δ)⁻¹) (t.ι v δ⁻¹ * z + t.ι v g.c⁻¹ * y) *
      t.chirp v (g.d / g.c) y =
    t.chirp v (-g.c / g.a / δ) z * (t.ping v g.a z y * t.chirp v (g.b / g.a) y) := by
  intro δ
  simp only [chirp,ping_def,← AddChar.map_add_eq_mul]
  apply congrArg v.ψ
  rw [q_add,cross_left,cross_right,map_mul,map_mul,q_ι,q_ι]
  have hn : δ ≠ 0 := (det g).ne_zero
  field_simp
  unfold δ
  rw [val_det]
  ring

lemma phase_small {g : GL2 v.F} (hc : g.c = 0) (ha : g.a ≠ 0) (z y : t.J v) :
    let δ := (det g).val
    t.ping v δ z (t.ι v g.d * y) * t.chirp v (g.b / g.d / δ) (t.ι v g.d * y) =
      t.ping v g.a z y * t.chirp v (g.b / g.a) y := by
  simp only [val_det,hc,mul_zero,sub_zero,chirp,ping_def,← AddChar.map_add_eq_mul]
  apply congrArg v.ψ
  rw [cross_right,map_mul,q_ι]
  have hd := bottom_ne _ hc
  field_simp

variable [CFT.Post] (t v)

lemma prefactor_big {g : GL2 v.F} (hc : g.c ≠ 0) (ha : g.a ≠ 0) :
    t.swell v g.c / t.strike v 1 * t.strike v (g.a / g.c / (det g).val) =
      t.strike v (det g).val⁻¹ * (t.swell v g.a / t.strike v 1) := by
  rw [strike_swell _ _ (g.a / _ / _), strike_swell _ _ (det g).val⁻¹, div_mul_eq_mul_div,
      ← mul_assoc, ← swell_mul _ _ hc (div_ne_zero (div_ne_zero ha hc) (det g).ne_zero)]
  rw [show g.c * (g.a / g.c / (det g).val) = g.a * (det g).val⁻¹ by field_simp,
      swell_mul _ _ ha (inv_ne_zero (det g).ne_zero)]
  ring

lemma prefactor_small {g : GL2 v.F} (hc : g.c = 0) (ha : g.a ≠ 0) :
    t.swell v g.d * v.mass (g.d ^ 2) =
      t.strike v (det g).val⁻¹ * (t.swell v g.a / t.strike v 1) := by
  have hd := bottom_ne _ hc
  have h := t.strike_scale v (inv_ne_zero hd) (t.ιU v (Units.mk0 _ hd))
  change v.mass (t.q v (t.ι v g.d)) * t.strike v (g.d⁻¹ * t.q v (t.ι v g.d)) = _ at h
  rw [q_ι,show g.d⁻¹ * g.d^2 = g.d by field_simp,strike_swell _ _ g.d] at h
  rw [← mul_div_assoc, eq_div_iff (t.strike_ne v one_ne_zero),mul_comm (t.swell _ _),mul_assoc,
      h,strike_swell _ _ (det g).val⁻¹, mul_right_comm,
      ← swell_mul _ _ (inv_ne_zero (det g).ne_zero) ha,
      show (det g).val⁻¹ * g.a = g.d⁻¹ by rw [val_det,hc,mul_zero,sub_zero]; field_simp,
      ← strike_swell]

variable {t v}

lemma wail_flip_aux (hf : t.Reed v f) {g : GL2 v.F} (ha : g.a ≠ 0) (z : t.J v) :
    t.whirl v (det g).val (t.wail v f g) z =
      t.strike v (det g).val⁻¹ * t.wail v f (turn * g) z := by
  rw [wail_big _ _ _ (g:=turn*g) (by simpa)]
  simp only [mul_a,mul_c,mul_d,turn_a,turn_b,turn_c,turn_d,
    zero_mul,neg_one_mul,one_mul,zero_add,add_zero,map_mul,det_turn]
  rw [← mul_assoc]
  by_cases hc : g.c = 0
  · have hd := bottom_ne _ hc
    rw [← prefactor_small _ _ hc ha,wail_small _ _ _ hc,whirl_const_mul,
        hc,neg_zero,zero_div,zero_div,chirp,zero_mul,AddChar.map_zero_eq_one,one_mul,
        mul_assoc,whirl_def,whirl_def]
    conv_lhs => rw [t.scale_integral v (t.ιU v (Units.mk0 _ hd))]
    rw [show (t.ιU v (Units.mk0 _ hd)).val = t.ι v g.d by rfl,q_ι]
    refine congrArg (t.swell v g.d * ·) (congrArg ((v.mass (g.d ^ 2) : ℂ) * ·) (integral_congr_ae (.of_forall fun y => ?_)))
    dsimp only
    rw [← mul_assoc (t.ι v g.d⁻¹), ← map_mul,inv_mul_cancel₀ hd,map_one,one_mul,
        ← mul_assoc, phase_small hc ha, mul_assoc]
  rw [wail_big _ _ _ hc,whirl_const_mul,
      master _ _ (div_ne_zero (div_ne_zero ha hc) (det g).ne_zero)
        (hf.mul (t.chirp_lc v _)) hc,
      ← mul_assoc,prefactor_big _ _ hc ha,whirl_def]
  conv_rhs => rw [← integral_const_mul]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun y => ?_))
  rw [← mul_assoc,phase_big hc ha]
  ring


lemma wail_flip (hf : t.Reed v f) (g : GL2 v.F) (z : t.J v) :
    t.whirl v (det g).val (t.wail v f g) z =
      t.strike v (det g).val⁻¹ * t.wail v f (turn * g) z := by
  by_cases ha : g.a = 0
  swap
  · exact wail_flip_aux hf ha z
  have hc : g.c ≠ 0 := fun h => (det g).ne_zero (by rw [val_det,ha,h]; ring)
  have tiny (k : GL2 v.F) : ∀ᶠ a in 𝓝 0, t.wail v f (upper a * k) = t.wail v f k := by
    filter_upwards [(hf.wail k).gag (det k).val] with a h
    funext x
    rw [wail_up]
    by_cases e : t.wail v f k x = 0
    · rw [e,mul_zero]
    rw [h x e,one_mul]
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ((tiny g).and (tiny (turn * (turn * g))))
  obtain ⟨a,p,h⟩ := NormedField.exists_norm_lt v.F hr
  obtain ⟨w,q⟩ := sub (show a ∈ Metric.ball 0 r from by simpa)
  let j := upper a * g
  have detj : det j = det g := by simp [j]
  have ej : j.a ≠ 0 := by simpa [j,ha] using mul_ne_zero (norm_pos_iff.mp p) hc
  have ec : j.c ≠ 0 := by simpa [j]
  have jj : turn * (turn * j) = upper a * (turn * (turn * g)) := by
    apply GL2.ext <;> simp [j] <;> ring
  have e : t.wail v f (turn * j) = t.wail v f (turn * g) := by
    apply whirl_inj (hf.wail _) (hf.wail _) (det g).ne_zero
    funext y
    have s := wail_flip_aux hf (g:=turn * j) (by simpa) y
    have s' := wail_flip_aux hf (g:=turn * g) (by simpa) y
    rw [map_mul,det_turn,one_mul,detj,jj,q] at s
    rw [map_mul,det_turn,one_mul] at s'
    exact s.trans s'.symm
  simpa only [detj,e,show t.wail v f j = _ from w] using wail_flip_aux hf ej z

lemma Reed.law (hf : t.Reed v f) : t.Law v 1 (t.wail v f) where
  reed := hf.wail
  dia := t.wail_diag v f
  up a g x := by rw [mul_one,wail_up]
  flip g y := by rw [mul_one,wail_flip hf]

lemma wail_scalar (hf : t.Reed v f) (a : v.Fˣ) (g : GL2 v.F) (x : t.J v) :
    t.wail v f (g * scalar a) (t.ι v a * x) = t.swell v a * t.wail v f g x := by
  have h := (hf.law.right (scalar a)).scale (t.ιU v a) (b:=1)
    (by rw [one_mul,mul_one,det_scalar]; exact Units.ext (t.q_ι v a))
  have e := h.uniq (hf.law.const_mul (t.swell v a))
  refine congrFun (congrFun (e ?_) g) x
  funext y
  change t.wail v f (1 * scalar a) (t.ι v a * y) = t.swell v a * t.wail v f 1 y
  rw [one_mul,wail_one,wail_small _ _ _ (scalar_c _),scalar_b,scalar_d]
  dsimp only
  rw [← mul_assoc (t.ι v _),← map_mul,inv_mul_cancel₀ a.ne_zero,map_one]
  simp [chirp]

omit [CFT.Post] in
lemma wail_diagD (a : v.Fˣ) (x : t.J v) :
    t.wail v f (diagD a) x = t.swell v a * f (t.ι v a.val⁻¹ * x) := by
  rw [wail_small _ _ _ (diagD_c _)]
  simp [chirp]

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Conductor -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Good
variable (g : Good K p) (v : Spot K (some p))
include g

lemma ψ_inv_pi : v.ψ ((v.pi : v.F)⁻¹) ≠ 1 := by
  have hc : ¬ p.val ∣ v.deg :=
    fun h => (v.deg_le.trans_lt g.large).not_ge (Nat.le_of_dvd v.deg_pos h)
  have hd : ‖(v.deg : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (p.prop.coprime_iff_not_dvd.mpr hc)
  have : (v.pi : v.F)⁻¹ =
      algebraMap (Ground (some p)) v.F ((p.val : Ground (some p))⁻¹) := by simp
  rw [this,v.ψ_scalar,Ne,Ground.ψ_some_one]
  change ¬ ‖(v.deg : ℚ_[p]) * (p.val : ℚ_[p])⁻¹‖ ≤ 1
  rw [norm_mul,hd,one_mul,norm_inv,
    inv_le_one₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.prop.ne_zero))]
  exact Padic.norm_p_lt_one.not_ge

lemma conductor (x : v.F) :
    (∀ y, ‖y‖ ≤ 1 → v.ψ (x*y) = 1) ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h
    by_contra! hx
    have nx := norm_pos_iff.mp (zero_lt_one.trans hx)
    have i : ‖x⁻¹‖ ≤ ‖(v.pi : v.F)‖ := by
      rw [Spot.coe_pi,← g.bound,norm_inv]
      exact inv_lt_one_of_one_lt₀ hx
    have := h (x⁻¹ / (v.pi : v.F))
      (by rw [norm_div]; exact div_le_one_of_le₀ i (norm_nonneg _))
    rw [← mul_div_assoc,mul_inv_cancel₀ nx,one_div] at this
    exact g.ψ_inv_pi v this
  · intro hx y hy
    apply v.ψ_of_norm_le_one
    rw [norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy

end Good
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Bell -/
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

open IsUltrametricDist

def bell : t.J v → ℂ := (Metric.closedBall 0 1).indicator 1

lemma bell_def (x : t.J v) : t.bell v x = if ‖x‖ ≤ 1 then 1 else 0 := by
  simp [bell,Set.indicator_apply]

lemma bell_ne {x : t.J v} : t.bell v x ≠ 0 ↔ ‖x‖ ≤ 1 := by simp [bell_def]

lemma reed_bell : t.Reed v (t.bell v) :=
  t.reed_ind v (isCompact_closedBall ..) (isOpen_closedBall _ one_ne_zero)

lemma whirl_bell (gp : Good L p) {y : t.J v} (hy : t.whirl v 1 (t.bell v) y ≠ 0) :
    ‖y‖ ≤ 1 := by
  have period (z : t.J v) (hz : ‖z‖ ≤ 1) (x : t.J v) : t.bell v (x+z) = t.bell v x := by
    have h := (disk 1 zero_le_one).add_mem_cancel_right
      (x:=z) (y:=x) (show z ∈ Metric.closedBall 0 1 by simpa)
    change x + z ∈ Metric.closedBall 0 1 ↔ x ∈ Metric.closedBall 0 1 at h
    simp only [Metric.mem_closedBall, dist_zero_right] at h
    simp [bell_def,h]
  have test (z : t.J v) (hz : ‖z‖ ≤ 1) : v.ψ (t.cross v y z) = 1 := by
    rw [← ping_shift one_ne_zero]
    exact ping_period hy _ (period _ (by rw [norm_ι_mul,norm_neg,norm_one,one_mul]; exact hz))
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun w => (gp.conductor _ _).mp (t.test_cross v y 1 test w)

lemma chirp_int {x : t.J v} (hx : ‖x‖ ≤ 1) {a : v.F} (ha : ‖a‖ ≤ 1) :
    t.chirp v a x = 1 := by
  apply v.ψ_of_norm_le_one
  rw [norm_mul]
  exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right ha (norm_nonneg _) ((t.norm_q_le v x).trans (pow_le_one₀ (norm_nonneg _) hx))

lemma Law.ring {t : Duet K L} {v : Spot K (some p)} {F : GL2 v.F → t.J v → ℂ}
    {d : v.Fˣ} (h : t.Law v d F) (st : ∀ a, ‖a‖ ≤ 1 → Still F a)
    (g : GL2 v.F) (hg : g ∈ v.ballG) : F g = F 1 := by
  have main (g : GL2 v.F) (hg : g ∈ v.ballG) (hd : ‖g.d‖ = 1) : F g = F 1 := by
    obtain ⟨-,-,hc,-,ht⟩ := Spot.mem_ballG.mp hg
    let z := (1-g.c) / g.d
    let y := 1-g.d
    have zy : ‖y‖ ≤ 1 := by
      simpa [y,sub_eq_add_neg,hd] using norm_add_le_max 1 (-g.d)
    have zz : ‖z‖ ≤ 1 := by
      simp only [z,norm_div,hd,div_one,sub_eq_add_neg]
      exact (norm_add_le_max _ _).trans (by simpa)
    have ab := Spot.mem_ballG.mp (v.ballG.mul_mem
      (v.ballG.mul_mem hg (Spot.lower_mem_ballG.mpr zz)) (Spot.upper_mem_ballG.mpr zy))
    refine h.clear g 1 z y ?_ (by dsimp [y]; ring) (st _ zz) (st _ zy)
      (st _ (by simp)) (st _ (by rw [norm_div,ht,div_one]; exact ab.2.1))
    dsimp only [z]
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero))]
    ring
  obtain ⟨ha,hb,hc,hd,ht⟩ := Spot.mem_ballG.mp hg
  rcases hd.eq_or_lt with e | e
  · exact main g hg e
  have ad : ‖g.a * g.d‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt e
  have c : ‖g.c‖ = 1 := by
    by_contra ne
    have bc : ‖-(g.b * g.c)‖ < 1 := by
      rw [norm_neg,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt (lt_of_le_of_ne hc ne)
    rw [val_det,sub_eq_add_neg] at ht
    exact (norm_add_le_max .. |>.trans_lt (max_lt ad bc)).ne ht
  let x := (1-g.d)/g.c
  have xx : ‖x‖ ≤ 1 := by
    simp only [x,norm_div,c,div_one,sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (by simpa)
  rw [← (st x xx).1 g]
  apply main _ (v.ballG.mul_mem hg (Spot.upper_mem_ballG.mpr xx))
  simp only [mul_d,upper_b,upper_d,mul_one,x]
  rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [c]; exact one_ne_zero)),
      sub_add_cancel,norm_one]

abbrev clang := t.wail v (t.bell v)

variable [CFT.Post]

lemma law_clang : t.Law v 1 (t.clang v) := (t.reed_bell v).law

lemma clang_int (gp : Good L p) (g : GL2 v.F) (hg : g ∈ v.ballG) :
    t.clang v g = t.bell v := by
  have st (a : v.F) (ha : ‖a‖ ≤ 1) : Still (t.clang v) a := by
    apply (t.law_clang v).still
    · simp only [clang,wail_one,Units.val_one,div_one]
      exact fun _ h => t.chirp_int v ((t.bell_ne v).mp h) ha
    · simp only [clang,wail_one,Units.val_one,div_one]
      exact fun _ h => t.chirp_int v (t.whirl_bell v gp h) (by simpa)
  rw [(t.law_clang v).ring st g hg]
  exact t.wail_one ..

lemma lift_unit (gp : Good L p) (a : v.Fˣ) (ha : ‖a.val‖ = 1) :
    ∃ u : (t.J v)ˣ, t.qU v u = a ∧ ∀ w, ‖u.val w‖ = 1 := by
  obtain ⟨w⟩ := t.over_nonempty v
  obtain ⟨x,h,z⟩ := CFT.Post.unit t.toFlight w.property gp a ha
  refine ⟨t.pickU v w (Units.mk0 x (norm_ne_zero_iff.mp (by simp [z]))),
    Units.ext ((t.q_pick v w x).trans h), ?_⟩
  intro y
  change ‖t.pick v w x y‖ = 1
  by_cases e : y = w
  · rw [e,pick_self,z]
  · rw [t.pick_ne v e,norm_one]

lemma clang_right (gp : Good L p) (k : GL2 v.F) (hk : k ∈ v.ballG)
    (u : (t.J v)ˣ) (hu : t.qU v u = det k) (z : ∀ w, ‖u.val w‖ = 1)
    (g : GL2 v.F) (x : t.J v) :
    t.clang v (g*k) (u.val * x) = t.clang v g x := by
  have a := t.law_clang v
  have b := (a.right k).scale u (b:=1) (by rw [hu,one_mul,mul_one])
  refine congrFun (congrFun (b.uniq a ?_) g) x
  funext y
  simp only [one_mul,t.clang_int v gp k hk,t.clang_int v gp 1 v.ballG.one_mem,
    bell_def,pi_norm_le_iff_of_nonneg zero_le_one, Pi.mul_apply,norm_mul,z,one_mul]

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Refrain -/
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

open IsUltrametricDist

def reedBall (R : ℝ) : t.J v → ℂ := (Metric.closedBall 1 R).indicator 1

lemma reed_reedBall (R : ℝ) (h : 0 < R) : t.Reed v (t.reedBall v R) :=
  t.reed_ind v (isCompact_closedBall ..) (isOpen_closedBall _ h.ne')

variable [CFT.Post] (R : ℝ) (h : 0 < R)

def shawm (h : 0 < R) : t.Note v where
  play := t.wail v (t.reedBall v R)
  cont := (t.reed_reedBall v R h).law.both.continuous
  integrable g := ((t.reed_reedBall v R h).wail g).integ
  play_diagA u g x := by rw [wail_diag]
  play_upper u g x := by rw [wail_up,chirp,div_mul_eq_mul_div]
  play_lower u g y := by
    have k := (t.reed_reedBall v R h).law.low u g y
    rw [mul_one,chirp,div_mul_eq_mul_div] at k
    exact k
  nonneg x := by rw [wail_one,reedBall,Set.indicator_apply]; split <;> simp
  pos := by simp [wail_one,reedBall,h.le]

lemma shawm_one {x : t.J v} :
    (t.shawm v R h).play 1 x ≠ 0 ↔ dist x 1 ≤ R := by
  unfold shawm
  simp [wail_one,reedBall,Set.indicator_apply]

lemma shawm_clang (e : R = 1) : (t.shawm v R h).play = t.clang v := by
  subst R
  change t.wail v (t.reedBall v 1) = t.wail v (t.bell v)
  rw [reedBall,bell]
  rw [show (Metric.closedBall (1 : t.J v) 1) = Metric.closedBall 0 1 from
    closedBall_eq_of_mem (by simp)]

lemma shawm_support {S : Set (GL2 v.F)} (k : IsCompact S) :
    ∃ C : Set (t.J v), IsCompact C ∧
      ∀ g ∈ S, ∀ x, (t.shawm v R h).play g x ≠ 0 → x ∈ C := by
  let F := (t.shawm v R h).play
  have law : t.Law v 1 F := (t.reed_reedBall v R h).law
  have := isCompact_iff_compactSpace.mp k
  have fin : (F '' S).Finite := by
    rw [← Set.range_domRestrict]
    exact (law.lc.comp_continuous continuous_subtype_val).range_finite
  refine ⟨_,fin.isCompact_biUnion (f:=tsupport) ?_, fun g hg x hx => ?_⟩
  · rintro _ ⟨g,-,rfl⟩; exact (law.reed g).supp
  · exact Set.mem_biUnion (Set.mem_image_of_mem F hg) (subset_tsupport (F g) hx)

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
end
end
end

