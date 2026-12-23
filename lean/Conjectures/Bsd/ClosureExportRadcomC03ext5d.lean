import Conjectures.Bsd.ClosureExportRadcomC03ext4
import Conjectures.Bsd.ClosureExportRadcomC03ext3
import Conjectures.Bsd.ClosureExportRadcomC03ext2
import Conjectures.Bsd.ClosureExportRadcomC03ext
import Conjectures.Bsd.ClosureExportRadcomC04b
import Conjectures.Bsd.ClosureExportRadcomC06Ext3
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Goldbach.BsdClosureExportRadcomC02
import Conjectures.Bsd.ClosureExportRadcomC03ext5a
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1
import Conjectures.Bsd.ClosureExportRadcomC03ext5b2
import Conjectures.Bsd.ClosureExportRadcomC03ext5c

/-
BSD desk C03 extension 5d export: C04/Eval/Here (restriction of evaluations along
place-preserving maps), C04/Eval/Base (evalBase) and ShaFiniteness/Flags/Simple
(Simple flags and layer integral; module path ShaFiniteness.Flags.Simple, names in
ShaFiniteness.Simple).  Built over verified C03ext5c/5b2/5b1/5a + C03ext4/ext3/ext2/ext
+ C04b/C06Ext3/C07C08/C03V2/C02.  Carrier: C04/Jet/Generation.lean left_bound.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal BigOperators
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07

namespace Conjectures.Bsd

theorem ClosureExportRadcomC03ext5d (f g : ℝ → ℝ) (hf : Antitone f) {T : ℝ}
    (hT : 0 ≤ T) (inc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → g b - g a ≤ (b - a) * f a) :
    g T - g 0 ≤ ∫ t in (0 : ℝ)..T, f t := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (T * (f 0 - f T) / ε))
  have np : 0 < (n : ℝ) := (le_max_left ..).trans_lt hn
  let δ := T / n
  let x (i : ℕ) := i * δ
  have hd : 0 ≤ δ := by unfold δ; positivity
  have mono : Monotone x := by intro i j hij; unfold x; gcongr
  have xt : x n = T := by unfold x δ; field_simp
  have step (i : ℕ) (hi : i ≤ n) :
      g (x i) - g 0 ≤ (∫ t in (0 : ℝ)..x i, f t) + δ * (f 0 - f (x i)) := by
    induction i with
    | zero => simp [x]
    | succ i ih =>
      have hp : 0 ≤ x i := by unfold x; positivity
      have le := mono i.le_succ
      have d : x (i + 1) - x i = δ := by simp [x, add_mul]
      have h1 : (∫ _ in x i..x (i + 1), f (x (i + 1))) ≤ ∫ t in x i..x (i + 1), f t :=
        intervalIntegral.integral_mono_on le intervalIntegrable_const hf.intervalIntegrable
          (fun t h => hf h.2)
      rw [intervalIntegral.integral_const, d, smul_eq_mul] at h1
      have h2 := inc _ _ hp le ((mono hi).trans_eq xt)
      rw [d] at h2
      have hx : x (i + 1) = x i + δ := by simp [x, add_mul]
      calc
        g (x (i + 1)) - g 0 = (g (x i) - g 0) + (g (x (i + 1)) - g (x i)) := by ring
        _ ≤ ((∫ t in (0 : ℝ)..x i, f t) + δ * (f 0 - f (x i))) + δ * f (x i) :=
          (add_le_add (ih (Nat.le_of_succ_le hi)) h2)
        _ = (∫ t in (0 : ℝ)..x i, f t) + δ * f 0 := by ring
        _ ≤ ((∫ t in (0 : ℝ)..x i, f t) + ∫ t in x i..x (i + 1), f t) +
              δ * (f 0 - f (x (i + 1))) := by
          have : δ * f (x (i + 1)) ≤ ∫ t in x i..x (i + 1), f t := by
            simpa using h1
          linarith
        _ = (∫ t in (0 : ℝ)..x (i + 1), f t) + δ * (f 0 - f (x (i + 1))) := by
          rw [intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := x i)
            (c := x (i + 1)) hf.intervalIntegrable hf.intervalIntegrable]
  have H := step n le_rfl
  rw [xt] at H
  refine H.trans (add_le_add le_rfl ?_)
  rw [show δ = T / n from rfl, div_mul_eq_mul_div, div_le_iff₀' np, ← div_le_iff₀ he]
  exact (le_max_right ..).trans hn.le

end Conjectures.Bsd

noncomputable section

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval

variable {X : Type*} [Flags X] {x y : X}

/-- A flag is simple when it takes only finitely many cuts. -/
def Simple (x : X) : Prop := (range (cut x)).Finite

/-- Spread a function on cuts to flags by layer integration. Used for
functions vanishing at bottom. -/
def spread (f : Obj X → ℝ) (x : X) : ℝ := ∫ t, layer f x t

theorem Simple.finite (h : Simple x) : (range (cut x)).Finite := h

@[simp] theorem simple_zero : Simple (0 : X) :=
  (finite_singleton (⊤ : Obj X)).insert (⊥ : Obj X) |>.subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_zero]; split <;> simp)

@[simp] theorem simple_ind (U : Obj X) : Simple (ind U) :=
  ((finite_singleton U).insert ⊤ |>.insert ⊥).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_ind]; split_ifs <;> simp)

theorem Simple.shift (h : Simple x) (a : ℝ) : Simple (shift x a) :=
  h.finite.subset (by rintro _ ⟨t,rfl⟩; rw [cut_shift]; exact mem_range_self _)

@[simp] theorem simple_anchor (a : ℝ) : Simple (anchor a : X) := simple_zero.shift a

theorem Simple.dil (h : Simple x) (a : ℝ) : Simple (dil a x) := by
  rcases le_or_gt a 0 with ha|ha
  · rw [dil_nonpos ha]; exact simple_zero
  · exact h.finite.subset (by rintro _ ⟨t,rfl⟩; rw [cut_dil ha]; exact mem_range_self _)

variable [CutTheory X]

theorem Simple.inf (hx : Simple x) (hy : Simple y) : Simple (x ⊓ y) :=
  (hx.finite.image2 (· ⊓ ·) hy.finite).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_inf]
    exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))

theorem Simple.sup (hx : Simple x) (hy : Simple y) : Simple (x ⊔ y) :=
  (hx.finite.image2 (· ⊔ ·) hy.finite).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_sup]
    exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))

theorem Simple.top_mem (hx : Simple x) : ⊤ ∈ range (cut x) :=
  hx.finite.isClosed.mem_of_tendsto (tendsto_cut_bot x) (.of_forall mem_range_self)

theorem Simple.bot_mem (hx : Simple x) : ⊥ ∈ range (cut x) :=
  hx.finite.isClosed.mem_of_tendsto (tendsto_cut_top x) (.of_forall mem_range_self)

theorem Simple.capped (h : Simple x) : Capped x := by
  obtain ⟨a,ha⟩ := h.top_mem
  obtain ⟨b,hb⟩ := h.bot_mem
  exact ⟨a,b, anchor_le_iff.mpr ha, le_anchor_iff.mpr fun _ ht =>
    le_bot_iff.mp ((antitone_cut x ht.le).trans hb.le)⟩

def Simple.cutFunc (hx : Simple x) : SimpleFunc ℝ (Obj X) :=
  ⟨cut x, fun _ => (measurable_cut x).measurableSet_eq_fun stronglyMeasurable_const, hx⟩

@[simp] theorem Simple.cutFunc_apply (hx : Simple x) (t : ℝ) :
    hx.cutFunc t = cut x t := rfl

theorem Simple.integrableOn (hx : Simple x) (f : Obj X → ℝ) {a b : ℝ} :
    IntegrableOn (fun t => f (cut x t)) (Ioc a b) volume :=
  (hx.cutFunc.map f).integrable_of_isFiniteMeasure

theorem Simple.integrable₂ (hx : Simple x) (hy : Simple y)
    {f : Obj X → Obj X → ℝ} (hb : f ⊥ ⊥ = 0) (ht : f ⊤ ⊤ = 0) :
    Integrable (fun t => f (cut x t) (cut y t)) := by
  obtain ⟨a,b,l,h⟩ := hx.capped
  obtain ⟨c,d,m,k⟩ := hy.capped
  have i : IntegrableOn (fun t => f (cut x t) (cut y t)) (Ioc (min a c) (max b d)) volume :=
    ((hx.cutFunc.pair hy.cutFunc).map (Function.uncurry f)).integrable_of_isFiniteMeasure
  apply i.integrable_of_forall_notMem_eq_zero
  intro t ht'
  rcases not_and_or.mp ht' with lt|gt
  · obtain ⟨lt₁, lt₂⟩ := le_min_iff.mp (not_lt.mp lt)
    rw [anchor_le_iff.mp ((anchor_mono lt₁).trans l),
      anchor_le_iff.mp ((anchor_mono lt₂).trans m), ht]
  · obtain ⟨gt₁, gt₂⟩ := max_lt_iff.mp (not_le.mp gt)
    rw [le_anchor_iff.mp h _ gt₁, le_anchor_iff.mp k _ gt₂, hb]

theorem Simple.integrable (hx : Simple x)
    {f : Obj X → ℝ} (hb : f ⊥ = 0) (ht : f ⊤ = 0) :
    Integrable (fun t => f (cut x t)) :=
  hx.integrable₂ hx (f := fun a _ => f a) hb ht

omit [CutTheory X] in
theorem layer_eq {f : Obj X → ℝ} (hb : f ⊥ = 0) (x : X) (t : ℝ) :
    layer f x t = f (cut x t) - f (cut 0 t) := by
  simp [layer, cut_zero, apply_ite f, hb]

theorem Simple.integrable_layer (hx : Simple x)
    {f : Obj X → ℝ} (hb : f ⊥ = 0) : Integrable (layer f x) := by
  rw [funext (layer_eq hb x)]
  exact hx.integrable₂ simple_zero (f := fun a b => f a - f b) (sub_self _) (sub_self _)

end Conjectures.Bsd.SeedC03.ShaFiniteness

noncomputable section
namespace Conjectures.Bsd.SeedC03.Coh

variable [EvalTheory] {W V : Coh} [W.Here] [V.Here]

namespace Map
variable (F : W.Map V) [F.Here] (r : RP)

/-- Restriction of evaluations at rational places. -/
abbrev eval : (V.place r).Ev → (W.place r).Ev :=
  (F.place r).toPlaces.eval

theorem continuous_eval : Continuous (F.eval r) := (F.place r).toPlaces.continuous_eval

theorem measurable_eval : Measurable (F.eval r) := (F.place r).toPlaces.measurable_eval

theorem map_eval : (V.place r).law.map (F.eval r) = (W.place r).law :=
  (F.place r).toPlaces.map_eval

theorem eval_surjective : Function.Surjective (F.eval r) :=
  (F.place r).toPlaces.eval_surjective

theorem len_eval (ω : (V.place r).Ev) {X U} (hx : (W.place r).Local X) (hu : U ≤ X.full) :
    (F.eval r ω).len U = ω.len (F.c.cut U) :=
  (F.place r).toPlaces.len_eval ω hx hu

theorem len_eval_obj (ω : (V.place r).Ev) {X} (hx : (W.place r).Local X) :
    (F.eval r ω).len.obj X = ω.len.obj (F.c.ob X) :=
  (F.place r).toPlaces.len_eval_obj ω hx

end Map
end Conjectures.Bsd.SeedC03.Coh

noncomputable section
namespace Conjectures.Bsd.SeedC03.Coh

abbrev evalBase [EvalTheory] (W : Coh) [W.Here] (P : GoodSet) : EvalBase where
  good := P
  cofinite := P.cofinite
  Ω p := (W.place (some p.val)).Ev
  μ p := (W.place (some p.val)).law
  prob _ := inferInstance

end Conjectures.Bsd.SeedC03.Coh
