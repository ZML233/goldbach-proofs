import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d

/-!
# Density criterion for tilted tensor compatibility

This is the provider theorem `Coh.TiltCompat.of_dense` from OpenAI math
(Apache-2.0), adapted to the exported Goldbach definitions.  The analytic
estimate and its extension from dense subsets follow the verified local
module `Conjectures.Bsd.ClosureTiltOfSimple`, specialized there to simple
flags and generalized here to the arbitrary dense subsets in the task.
-/

noncomputable section

namespace TiltOfDenseProof

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness.F (atCut_le)

section CutMul

variable {C : Sheet} [C.Tensor] [C.Rectangle]

private lemma mul_mono_left {U V W : C.Cut} (h : U ≤ V) : U * W ≤ V * W := by
  have hs : U ⊔ V = V := sup_eq_right.mpr h
  have h1 : U * W ⊔ V * W = V * W := by rw [← Rectangle.sup_mul, hs]
  exact sup_eq_right.mp h1

private lemma mul_mono_right {U V W : C.Cut} (h : V ≤ W) : U * V ≤ U * W := by
  have hs : V ⊔ W = W := sup_eq_right.mpr h
  have h1 : U * V ⊔ U * W = U * W := by rw [← Rectangle.mul_sup, hs]
  exact sup_eq_right.mp h1

private lemma gap_eq_sup_sub {L : Type*} [ValLat L] (a b : L) :
    HeckeWeil.AR.gap a b = len (a ⊔ b) - len b := by
  have hval := len_val a b
  unfold HeckeWeil.AR.gap
  linarith

variable [C.Length] [C.ProductLength]

private lemma gap_mul_right {X Y : C.Ob} {U V : C.Cut}
    (hU : U ≤ X.full) (hV : V ≤ X.full) :
    HeckeWeil.AR.gap (U * Y.full) (V * Y.full) = len Y.full * HeckeWeil.AR.gap U V := by
  rw [gap_eq_sup_sub, gap_eq_sup_sub, ← Rectangle.sup_mul,
    ProductLength.len_mul (sup_le hU hV) le_rfl,
    ProductLength.len_mul hV le_rfl]
  ring

private lemma gap_mul_left {X Y : C.Ob} {U V : C.Cut}
    (hU : U ≤ Y.full) (hV : V ≤ Y.full) :
    HeckeWeil.AR.gap (X.full * U) (X.full * V) = len X.full * HeckeWeil.AR.gap U V := by
  rw [gap_eq_sup_sub, gap_eq_sup_sub, ← Rectangle.mul_sup,
    ProductLength.len_mul le_rfl (sup_le hU hV),
    ProductLength.len_mul le_rfl hV]
  ring

private lemma d1_mul_right {X Y : C.Ob} {U V : C.Cut}
    (hU : U ≤ X.full) (hV : V ≤ X.full) :
    d1 (U * Y.full) (V * Y.full) = len Y.full * d1 U V := by
  unfold d1
  rw [gap_mul_right hU hV, gap_mul_right hV hU]
  ring

private lemma d1_mul_left {X Y : C.Ob} {U V : C.Cut}
    (hU : U ≤ Y.full) (hV : V ≤ Y.full) :
    d1 (X.full * U) (X.full * V) = len X.full * d1 U V := by
  unfold d1
  rw [gap_mul_left hU hV, gap_mul_left hV hU]
  ring

variable [C.Complete]

private lemma isFil_lFlag (X Y : C.Ob) (x : X.Flag) :
    IsFil (fun t => (X * Y).full.bound (atCut x t * Y.full)) := by
  have hle : ∀ t, atCut x t * Y.full ≤ (X * Y).full := fun t => by
    rw [Rectangle.full_mul]
    exact mul_mono_left (atCut_le x t)
  have hval : ∀ t, ((X * Y).full.bound (atCut x t * Y.full) : C.Cut) = atCut x t * Y.full :=
    fun t => inf_eq_left.mpr (hle t)
  refine ⟨?_, ?_, ?_⟩
  · intro s t hst
    change ((X * Y).full.bound (atCut x t * Y.full) : C.Cut) ≤
      ((X * Y).full.bound (atCut x s * Y.full) : C.Cut)
    rw [hval, hval]
    exact mul_mono_left (atCut_antitone x hst)
  · intro t
    have hcont : Continuous (fun u : Set.Iic X.full =>
        (X * Y).full.bound ((u : C.Cut) * Y.full)) := by
      refine (LipschitzWith.of_dist_le_mul (K := ⟨len Y.full, Cut.len_nonneg _⟩) fun u v => ?_).continuous
      change dist ((X * Y).full.bound ((u : C.Cut) * Y.full) : C.Cut)
          ((X * Y).full.bound ((v : C.Cut) * Y.full) : C.Cut) ≤
        len Y.full * dist (u : C.Cut) (v : C.Cut)
      have hu : (u : C.Cut) * Y.full ≤ (X * Y).full := by
        rw [Rectangle.full_mul]; exact mul_mono_left u.2
      have hv : (v : C.Cut) * Y.full ≤ (X * Y).full := by
        rw [Rectangle.full_mul]; exact mul_mono_left v.2
      have hu' : ((X * Y).full.bound ((u : C.Cut) * Y.full) : C.Cut) = (u : C.Cut) * Y.full :=
        inf_eq_left.mpr hu
      have hv' : ((X * Y).full.bound ((v : C.Cut) * Y.full) : C.Cut) = (v : C.Cut) * Y.full :=
        inf_eq_left.mpr hv
      rw [hu', hv', Cut.dist_eq, Cut.dist_eq, d1_mul_right u.2 v.2]
    exact (hcont.continuousAt.continuousWithinAt).comp (isFil_cut x |>.left t) (mapsTo_univ _ _)
  · have htot : total (Set.Iic (X * Y).full) = len Y.full * total (Set.Iic X.full) := by
      change len (X * Y).full = len Y.full * len X.full
      rw [Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl, mul_comm]
    have hEq : (fun t => (1 + |t|) * tailLen (fun s => (X * Y).full.bound (atCut x s * Y.full)) t) =
        fun t => len Y.full * ((1 + |t|) * tailLen (cut x) t) := by
      funext t
      unfold tailLen
      change (1 + |t|) * (len (((X * Y).full.bound (atCut x t * Y.full) : C.Cut)) -
          if t ≤ 0 then total (Set.Iic (X * Y).full) else 0) =
        len Y.full * ((1 + |t|) * (len (atCut x t) - if t ≤ 0 then total (Set.Iic X.full) else 0))
      rw [hval, ProductLength.len_mul (atCut_le x t) le_rfl, htot]
      split_ifs <;> ring
    rw [hEq]
    exact (isFil_cut x).tail.const_mul _

private lemma isFil_rFlag (X Y : C.Ob) (y : Y.Flag) :
    IsFil (fun t => (X * Y).full.bound (X.full * atCut y t)) := by
  have hle : ∀ t, X.full * atCut y t ≤ (X * Y).full := fun t => by
    rw [Rectangle.full_mul]
    exact mul_mono_right (atCut_le y t)
  have hval : ∀ t, ((X * Y).full.bound (X.full * atCut y t) : C.Cut) = X.full * atCut y t :=
    fun t => inf_eq_left.mpr (hle t)
  refine ⟨?_, ?_, ?_⟩
  · intro s t hst
    change ((X * Y).full.bound (X.full * atCut y t) : C.Cut) ≤
      ((X * Y).full.bound (X.full * atCut y s) : C.Cut)
    rw [hval, hval]
    exact mul_mono_right (atCut_antitone y hst)
  · intro t
    have hcont : Continuous (fun u : Set.Iic Y.full =>
        (X * Y).full.bound (X.full * (u : C.Cut))) := by
      refine (LipschitzWith.of_dist_le_mul (K := ⟨len X.full, Cut.len_nonneg _⟩) fun u v => ?_).continuous
      change dist ((X * Y).full.bound (X.full * (u : C.Cut)) : C.Cut)
          ((X * Y).full.bound (X.full * (v : C.Cut)) : C.Cut) ≤
        len X.full * dist (u : C.Cut) (v : C.Cut)
      have hu : X.full * (u : C.Cut) ≤ (X * Y).full := by
        rw [Rectangle.full_mul]; exact mul_mono_right u.2
      have hv : X.full * (v : C.Cut) ≤ (X * Y).full := by
        rw [Rectangle.full_mul]; exact mul_mono_right v.2
      have hu' : ((X * Y).full.bound (X.full * (u : C.Cut)) : C.Cut) = X.full * (u : C.Cut) :=
        inf_eq_left.mpr hu
      have hv' : ((X * Y).full.bound (X.full * (v : C.Cut)) : C.Cut) = X.full * (v : C.Cut) :=
        inf_eq_left.mpr hv
      rw [hu', hv', Cut.dist_eq, Cut.dist_eq, d1_mul_left u.2 v.2]
    exact (hcont.continuousAt.continuousWithinAt).comp (isFil_cut y |>.left t) (mapsTo_univ _ _)
  · have htot : total (Set.Iic (X * Y).full) = len X.full * total (Set.Iic Y.full) := by
      change len (X * Y).full = len X.full * len Y.full
      rw [Rectangle.full_mul, ProductLength.len_mul le_rfl le_rfl]
    have hEq : (fun t => (1 + |t|) * tailLen (fun s => (X * Y).full.bound (X.full * atCut y s)) t) =
        fun t => len X.full * ((1 + |t|) * tailLen (cut y) t) := by
      funext t
      unfold tailLen
      change (1 + |t|) * (len (((X * Y).full.bound (X.full * atCut y t) : C.Cut)) -
          if t ≤ 0 then total (Set.Iic (X * Y).full) else 0) =
        len X.full * ((1 + |t|) * (len (atCut y t) - if t ≤ 0 then total (Set.Iic Y.full) else 0))
      rw [hval, ProductLength.len_mul le_rfl (atCut_le y t), htot]
      split_ifs <;> ring
    rw [hEq]
    exact (isFil_cut y).tail.const_mul _

private lemma cut_lFlag (X Y : C.Ob) (x : X.Flag) (t : ℝ) :
    cut (X.lFlag Y x) t = (X * Y).full.bound (atCut x t * Y.full) :=
  congrFun (cut_assemble (isFil_lFlag X Y x)) t

private lemma cut_rFlag (X Y : C.Ob) (y : Y.Flag) (t : ℝ) :
    cut (X.rFlag Y y) t = (X * Y).full.bound (X.full * atCut y t) :=
  congrFun (cut_assemble (isFil_rFlag X Y y)) t

private lemma call_lFlag (X Y : C.Ob) (x x' : X.Flag) (s : ℝ) :
    HeckeWeil.AR.call (X.lFlag Y x) (X.lFlag Y x') s = len Y.full * HeckeWeil.AR.call x x' s := by
  change HeckeWeil.AR.gap (X.lFlag Y x') (shift (X.lFlag Y x) s) =
    len Y.full * HeckeWeil.AR.gap x' (shift x s)
  rw [← integral_gap_cut, ← integral_gap_cut, ← integral_const_mul]
  congr 1
  funext t
  rw [cut_shift, cut_shift, cut_lFlag, cut_lFlag]
  have h1 : atCut x' t * Y.full ≤ (X * Y).full := by
    rw [Rectangle.full_mul]; exact mul_mono_left (atCut_le x' _)
  have h2 : atCut x (t - s) * Y.full ≤ (X * Y).full := by
    rw [Rectangle.full_mul]; exact mul_mono_left (atCut_le x _)
  have hv1 : ((X * Y).full.bound (atCut x' t * Y.full) : C.Cut) = atCut x' t * Y.full :=
    inf_eq_left.mpr h1
  have hv2 : ((X * Y).full.bound (atCut x (t - s) * Y.full) : C.Cut) = atCut x (t - s) * Y.full :=
    inf_eq_left.mpr h2
  change HeckeWeil.AR.gap (((X * Y).full.bound (atCut x' t * Y.full) : C.Cut))
      (((X * Y).full.bound (atCut x (t - s) * Y.full) : C.Cut)) =
    len Y.full * HeckeWeil.AR.gap (atCut x' t) (atCut x (t - s))
  rw [hv1, hv2]
  exact gap_mul_right (atCut_le x' _) (atCut_le x _)

private lemma call_rFlag (X Y : C.Ob) (y y' : Y.Flag) (s : ℝ) :
    HeckeWeil.AR.call (X.rFlag Y y) (X.rFlag Y y') s = len X.full * HeckeWeil.AR.call y y' s := by
  change HeckeWeil.AR.gap (X.rFlag Y y') (shift (X.rFlag Y y) s) =
    len X.full * HeckeWeil.AR.gap y' (shift y s)
  rw [← integral_gap_cut, ← integral_gap_cut, ← integral_const_mul]
  congr 1
  funext t
  rw [cut_shift, cut_shift, cut_rFlag, cut_rFlag]
  have h1 : X.full * atCut y' t ≤ (X * Y).full := by
    rw [Rectangle.full_mul]; exact mul_mono_right (atCut_le y' _)
  have h2 : X.full * atCut y (t - s) ≤ (X * Y).full := by
    rw [Rectangle.full_mul]; exact mul_mono_right (atCut_le y _)
  have hv1 : ((X * Y).full.bound (X.full * atCut y' t) : C.Cut) = X.full * atCut y' t :=
    inf_eq_left.mpr h1
  have hv2 : ((X * Y).full.bound (X.full * atCut y (t - s)) : C.Cut) = X.full * atCut y (t - s) :=
    inf_eq_left.mpr h2
  change HeckeWeil.AR.gap (((X * Y).full.bound (X.full * atCut y' t) : C.Cut))
      (((X * Y).full.bound (X.full * atCut y (t - s)) : C.Cut)) =
    len X.full * HeckeWeil.AR.gap (atCut y' t) (atCut y (t - s))
  rw [hv1, hv2]
  exact gap_mul_left (atCut_le y' _) (atCut_le y _)

private lemma dist_lFlag_le (X Y : C.Ob) (x x' : X.Flag) :
    dist (X.lFlag Y x) (X.lFlag Y x') ≤ Real.sqrt (len Y.full) * dist x x' := by
  have hsq : dist (X.lFlag Y x) (X.lFlag Y x') ^ 2 = len Y.full * dist x x' ^ 2 := by
    rw [(BT.areaMetric _).dist_sq, (BT.areaMetric _).dist_sq]
    simp_rw [call_lFlag, integral_const_mul]
    ring
  have hle : dist (X.lFlag Y x) (X.lFlag Y x') ^ 2 ≤ (Real.sqrt (len Y.full) * dist x x') ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Cut.len_nonneg _), hsq]
  exact le_of_sq_le_sq hle (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)

private lemma dist_rFlag_le (X Y : C.Ob) (y y' : Y.Flag) :
    dist (X.rFlag Y y) (X.rFlag Y y') ≤ Real.sqrt (len X.full) * dist y y' := by
  have hsq : dist (X.rFlag Y y) (X.rFlag Y y') ^ 2 = len X.full * dist y y' ^ 2 := by
    rw [(BT.areaMetric _).dist_sq, (BT.areaMetric _).dist_sq]
    simp_rw [call_rFlag, integral_const_mul]
    ring
  have hle : dist (X.rFlag Y y) (X.rFlag Y y') ^ 2 ≤ (Real.sqrt (len X.full) * dist y y') ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Cut.len_nonneg _), hsq]
  exact le_of_sq_le_sq hle (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)

private lemma dist_tensorFlag_le (X Y : C.Ob) (x x' : X.Flag) (y y' : Y.Flag) :
    dist (X.tensorFlag Y x y) (X.tensorFlag Y x' y') ≤
      Real.sqrt (len Y.full) * dist x x' + Real.sqrt (len X.full) * dist y y' := by
  unfold Ob.tensorFlag
  exact (dist_cadd_le _ _ _ _).trans (add_le_add (dist_lFlag_le X Y x x') (dist_rFlag_le X Y y y'))

end CutMul

section TiltSlope

variable {W : Coh}

private lemma eta_ob_mul [W.Strict] (A B : W.C.Ob) : W.η.ob (A * B) = W.η.ob A * W.η.ob B := by
  have h1 : (W.η.split A B).src = W.η.ob (A * B) := (W.η.splits.split_on A B).1
  have h2 := Map.StrictMul.split_id (F := W.η) A B (Map.Total.all A) (Map.Total.all B)
  rw [← h1, h2]
  rfl

private lemma reg_bot {A : W.C.Ob} (hA : W.Bundle A) : W.Reg A ⊥ :=
  ⟨⟨hA, bot_le⟩, ⟨⊥, bot_le, Map.PP.bot⟩⟩

private lemma reg_full {A : W.C.Ob} (hA : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  ⟨⟨hA, le_rfl⟩, ⟨A.full, le_rfl, Map.PP.full A (Map.Total.all A)⟩⟩

private lemma deg_bot {A : W.C.Ob} (hA : W.Bundle A) : W.deg A ⊥ = 0 := by
  have hex : ∃ U, W.Saturated A U ∧ W.η.cut U = ⊥ := by
    obtain ⟨U, hU1, hU2, hU3⟩ := W.exists_torsion A
    exact ⟨U, ⟨hU1, hU3⟩, hU2⟩
  have hspec := Classical.epsilon_spec hex
  have hsat : W.sat A ⊥ = ⊥ := (W.bundle_iff A).mp hA hspec.1.le hspec.2
  change W.charge (W.sat A ⊥) = 0
  rw [hsat]
  exact W.charge.zero

variable [W.Metric]

private lemma pair_indic_bot {U : W.G.Cut} (x : U.Flag) :
    pair x (indic (U.bound ⊥)) = 0 := by
  have hb : U.bound ⊥ = (⊥ : Set.Iic U) := Subtype.ext (bot_inf_eq U)
  rw [hb, indic, ind_bot, pair_zero_right]

private lemma size_indic_le {U : W.G.Cut} (X : W.G.Cut) :
    size (indic (U.bound X)) ≤ Real.sqrt (len U) := by
  have hsq : size (indic (U.bound X)) ^ 2 = len (U.bound X) := cutTheory_size_sq_ind _
  have hle : len (U.bound X) ≤ len U := by
    change len (X ⊓ U) ≤ len U
    exact len_mono inf_le_right
  have h2 : size (indic (U.bound X)) ^ 2 ≤ Real.sqrt (len U) ^ 2 := by
    rw [hsq, Real.sq_sqrt (Cut.len_nonneg U)]
    exact hle
  exact le_of_sq_le_sq h2 (Real.sqrt_nonneg _)

private lemma size_indic_eq_sqrt {U : W.G.Cut} (X : W.G.Cut) :
    size (indic (U.bound X)) = Real.sqrt (len (X ⊓ U)) := by
  have hsq : size (indic (U.bound X)) ^ 2 = len (X ⊓ U) := cutTheory_size_sq_ind _
  rw [← hsq, Real.sqrt_sq (size_nonneg _)]

private lemma tilt_deg_bot {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut} {n : ℕ}
    (x : Fin n → U.Flag) : ((W.D A).tilt x).deg ⊥ = 0 := by
  rw [Deg.deg_tilt, Coh.D_deg, deg_bot hA]
  simp [pair_indic_bot]

private lemma tilt_bdd {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut} {n : ℕ}
    (x : Fin n → U.Flag) :
    ∃ B : ℝ, ∀ ⦃X⦄, W.Reg A X → ((W.D A).tilt x).deg X ≤ B := by
  obtain ⟨c, hc⟩ := Coh.Metric.bdd (W := W) hA
  refine ⟨c + ∑ i, size (x i) * Real.sqrt (len U), fun X hX => ?_⟩
  rw [Deg.deg_tilt, Coh.D_deg]
  refine add_le_add (hc hX) (Finset.sum_le_sum fun i _ => ?_)
  exact (pair_le _ _).trans (mul_le_mul_of_nonneg_left (size_indic_le X) (size_nonneg _))

private lemma tilt_score_bddAbove {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut} {n : ℕ}
    (x : Fin n → U.Flag) (t : ℝ) :
    BddAbove (((W.D A).tilt x).score t '' {X | ((W.D A).tilt x).Reg X}) := by
  obtain ⟨B, hB⟩ := tilt_bdd hA x
  refine ⟨B + |t| * len (W.η.ob A).full, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  have hX' : W.Reg A X := hX
  have hlen : len X ≤ len (W.η.ob A).full := len_mono hX'.le
  have h1 : ((W.D A).tilt x).deg X ≤ B := hB hX'
  have h2 : -(t * len X) ≤ |t| * len (W.η.ob A).full := by
    calc -(t * len X) ≤ |t * len X| := neg_le_abs _
      _ = |t| * |len X| := abs_mul _ _
      _ = |t| * len X := by rw [abs_of_nonneg (Cut.len_nonneg X)]
      _ ≤ |t| * len (W.η.ob A).full := mul_le_mul_of_nonneg_left hlen (abs_nonneg t)
  unfold Deg.score
  linarith

private lemma tilt_pricePair {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut}
    (hU : U = (W.η.ob A).full) {n : ℕ} (x : Fin n → U.Flag) :
    let E := (W.D A).tilt x
    let R := len U
    let m := E.deg U
    PricePair E.H (fun t => E.H (-t) - (m + R * t)) R m := by
  intro E R m
  have hreg_bot : E.Reg ⊥ := reg_bot hA
  have hreg_U : E.Reg U := hU ▸ reg_full hA
  have hbdd : ∀ t, BddAbove (E.score t '' {X | E.Reg X}) := tilt_score_bddAbove hA x
  have hne : ∀ t, (E.score t '' {X | E.Reg X}).Nonempty := fun t => ⟨E.score t ⊥, ⊥, hreg_bot, rfl⟩
  have hdeg_bot : E.deg ⊥ = 0 := tilt_deg_bot hA x
  have hXle : ∀ ⦃X⦄, E.Reg X → X ≤ U := fun X hX => hU ▸ hX.le
  have hXlen : ∀ ⦃X⦄, E.Reg X → len X ≤ R := fun X hX => len_mono (hXle hX)
  have hH_ge : ∀ t X, E.Reg X → E.score t X ≤ E.H t := fun t X hX =>
    le_csSup (hbdd t) ⟨X, hX, rfl⟩
  have hH_le : ∀ t a, (∀ X, E.Reg X → E.score t X ≤ a) → E.H t ≤ a := fun t a ha =>
    csSup_le (hne t) (by rintro _ ⟨X, hX, rfl⟩; exact ha X hX)
  refine
    { rate := Cut.len_nonneg U
      call_nonneg := fun t => by
        have h0 := hH_ge t ⊥ hreg_bot
        simpa [Deg.score, hdeg_bot] using h0
      put_nonneg := fun t => by
        change 0 ≤ E.H (-t) - (m + R * t)
        have h0 := hH_ge (-t) U hreg_U
        have : E.score (-t) U = m + R * t := by unfold Deg.score m R; ring
        linarith
      anti_call := fun s t hst => hH_le t (E.H s) fun X hX => by
        have h1 : E.score t X ≤ E.score s X := by
          unfold Deg.score
          nlinarith [Cut.len_nonneg X]
        exact h1.trans (hH_ge s X hX)
      anti_put := fun s t hst => by
        have : E.H (-t) ≤ E.H (-s) + R * (t - s) := hH_le (-t) _ fun X hX => by
          have h1 : E.score (-t) X ≤ E.score (-s) X + R * (t - s) := by
            unfold Deg.score
            nlinarith [hXlen hX]
          exact h1.trans (add_le_add (hH_ge (-s) X hX) le_rfl)
        linarith
      parity := fun s => by ring
      cont := by
        refine (LipschitzWith.of_dist_le_mul (K := ⟨R, Cut.len_nonneg U⟩) fun s t => ?_).continuous
        change |E.H s - E.H t| ≤ R * |s - t|
        rw [abs_le]
        have step : ∀ a b, E.H a - E.H b ≤ R * |a - b| := fun a b => by
          have : E.H a ≤ E.H b + R * |a - b| := hH_le a _ fun X hX => by
            have h1 : E.score a X - E.score b X ≤ R * |a - b| := by
              unfold Deg.score
              calc E.deg X - a * len X - (E.deg X - b * len X)
                  = (b - a) * len X := by ring
                _ ≤ |b - a| * len X := mul_le_mul_of_nonneg_right (le_abs_self _) (Cut.len_nonneg X)
                _ = |a - b| * len X := by rw [abs_sub_comm]
                _ ≤ |a - b| * R := mul_le_mul_of_nonneg_left (hXlen hX) (abs_nonneg _)
                _ = R * |a - b| := mul_comm _ _
            linarith [hH_ge b X hX]
          linarith
        have hts := step t s
        rw [abs_sub_comm] at hts
        exact ⟨by linarith, step s t⟩
      convex := ⟨convex_univ, fun s _ t _ a b ha hb hab => by
        apply hH_le (a * s + b * t)
        intro X hX
        have hs := hH_ge s X hX
        have ht := hH_ge t X hX
        have heq : E.score (a * s + b * t) X = a * E.score s X + b * E.score t X := by
          unfold Deg.score
          calc E.deg X - (a * s + b * t) * len X
              = (a + b) * E.deg X - (a * s + b * t) * len X := by rw [hab, one_mul]
            _ = a * (E.deg X - s * len X) + b * (E.deg X - t * len X) := by ring
        rw [heq]
        exact add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb)⟩
      call_tail := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hnot : (⊥, ε / 4) ∉ {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1} := by
          rintro ⟨_, hle⟩
          rw [deg_bot hA] at hle
          linarith
        have hopen : IsOpen {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1}ᶜ :=
          (Coh.Metric.closed (W := W) hA).isOpen_compl
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hopen (⊥, ε / 4) hnot
        let Sx := ∑ i, size (x i)
        have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ => size_nonneg _
        let δ := min δ₁ ((ε / (4 * (Sx + 1))) ^ 2)
        have hδ : 0 < δ := lt_min hδ₁ (sq_pos_of_pos (div_pos hε (by linarith)))
        obtain ⟨B, hB⟩ := tilt_bdd hA x
        refine ⟨max 0 (B / δ), fun t ht => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
          have := hH_ge t ⊥ hreg_bot; simpa [Deg.score, hdeg_bot] using this)]
        have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
        have htB : B / δ ≤ t := (le_max_right _ _).trans ht
        have hle_eps : E.H t ≤ ε / 2 := by
          apply hH_le t
          intro X hX
          by_cases hlen : len X < δ
          · have hdist : dist (X, ε / 4) (⊥, ε / 4) < δ₁ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              dsimp only
              have hdX : dist X ⊥ = len X := by
                rw [Cut.dist_eq]
                unfold d1 HeckeWeil.AR.gap
                simp [Cut.len_bot]
              rw [hdX]
              exact hlen.trans_le (min_le_left _ _)
            have hWdeg : W.deg A X < ε / 4 := by
              by_contra hge
              exact hball hdist ⟨hX, not_lt.mp hge⟩
            have hsum : ∑ i, pair (x i) (indic (U.bound X)) ≤ ε / 4 := by
              calc ∑ i, pair (x i) (indic (U.bound X))
                  ≤ ∑ i, size (x i) * size (indic (U.bound X)) :=
                    Finset.sum_le_sum fun i _ => pair_le _ _
                _ = Sx * size (indic (U.bound X)) := by rw [Finset.sum_mul]
                _ = Sx * Real.sqrt (len (X ⊓ U)) := by rw [size_indic_eq_sqrt]
                _ ≤ Sx * Real.sqrt (len X) :=
                    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (len_mono inf_le_left)) hSx
                _ ≤ Sx * Real.sqrt δ :=
                    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlen.le) hSx
                _ ≤ Sx * (ε / (4 * (Sx + 1))) := by
                    refine mul_le_mul_of_nonneg_left ?_ hSx
                    have hsub : δ ≤ (ε / (4 * (Sx + 1))) ^ 2 := min_le_right _ _
                    exact (Real.sqrt_le_sqrt hsub).trans_eq
                      (Real.sqrt_sq (div_nonneg hε.le (by linarith)))
                _ ≤ (Sx + 1) * (ε / (4 * (Sx + 1))) := by
                    gcongr; linarith
                _ = ε / 4 := by field_simp
            have hE : E.deg X < ε / 2 := by
              rw [Deg.deg_tilt, Coh.D_deg]; linarith
            unfold Deg.score
            nlinarith [Cut.len_nonneg X]
          · have hlen' : δ ≤ len X := not_lt.mp hlen
            have h1 : B ≤ t * len X := by
              have := (div_le_iff₀ hδ).mp htB
              nlinarith
            have h2 : E.deg X ≤ B := hB hX
            unfold Deg.score
            linarith
        linarith
      put_tail := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hnot : (U, W.deg A U + ε / 4) ∉ {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1} := by
          rintro ⟨_, hle⟩
          linarith
        have hopen : IsOpen {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1}ᶜ :=
          (Coh.Metric.closed (W := W) hA).isOpen_compl
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hopen (U, W.deg A U + ε / 4) hnot
        let Sx := ∑ i, size (x i)
        have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ => size_nonneg _
        let δ₂ := (ε / (4 * (Sx + 1))) ^ 2
        have hδ₂ : 0 < δ₂ := sq_pos_of_pos (div_pos hε (by linarith))
        let δ := min δ₁ δ₂
        have hδ : 0 < δ := lt_min hδ₁ hδ₂
        obtain ⟨B, hB⟩ := tilt_bdd hA x
        refine ⟨max 0 ((B - m) / δ), fun t ht => ?_⟩
        have hnn : 0 ≤ E.H (-t) - (m + R * t) := by
          have h0 := hH_ge (-t) U hreg_U
          have : E.score (-t) U = m + R * t := by unfold Deg.score m R; ring
          linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
        have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
        have htB : (B - m) / δ ≤ t := (le_max_right _ _).trans ht
        have hle_eps : E.H (-t) - (m + R * t) ≤ ε / 2 := by
          have : E.H (-t) ≤ m + R * t + ε / 2 := by
            apply hH_le (-t)
            intro X hX
            by_cases hgap : R - len X < δ
            · have hdXU : dist X U = R - len X := by
                rw [Cut.dist_eq]
                unfold d1 HeckeWeil.AR.gap
                rw [inf_eq_left.mpr (hXle hX), inf_eq_right.mpr (hXle hX)]
                unfold R; ring
              have hdist1 : dist (X, W.deg A U + ε / 4) (U, W.deg A U + ε / 4) < δ₁ := by
                rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, hdXU]
                exact hgap.trans_le (min_le_left _ _)
              have hWdeg : W.deg A X < W.deg A U + ε / 4 := by
                by_contra hge
                exact hball hdist1 ⟨hX, not_lt.mp hge⟩
              have hd_ind : dist (indic (U.bound X)) (indic (U.bound U)) ≤ Real.sqrt (R - len X) := by
                have hsq : dist (indic (U.bound X)) (indic (U.bound U)) ^ 2 = R - len X := by
                  rw [dist_sq_ind]
                  change dist (X ⊓ U) (U ⊓ U) = R - len X
                  rw [inf_eq_left.mpr (hXle hX), inf_idem, hdXU]
                have h2 : dist (indic (U.bound X)) (indic (U.bound U)) ^ 2 ≤ Real.sqrt (R - len X) ^ 2 := by
                  rw [hsq, Real.sq_sqrt (sub_nonneg.mpr (hXlen hX))]
                exact le_of_sq_le_sq h2 (Real.sqrt_nonneg _)
              have htilt_diff : ∑ i, pair (x i) (indic (U.bound X)) -
                  ∑ i, pair (x i) (indic (U.bound U)) ≤ ε / 4 := by
                rw [← Finset.sum_sub_distrib]
                calc ∑ i, (pair (x i) (indic (U.bound X)) - pair (x i) (indic (U.bound U)))
                    ≤ ∑ i, |pair (x i) (indic (U.bound X)) - pair (x i) (indic (U.bound U))| :=
                      Finset.sum_le_sum fun i _ => le_abs_self _
                  _ ≤ ∑ i, size (x i) * dist (indic (U.bound X)) (indic (U.bound U)) :=
                      Finset.sum_le_sum fun i _ => by
                        simpa [mul_comm] using abs_pair_sub_right (x i) (indic (U.bound X)) (indic (U.bound U))
                  _ = Sx * dist (indic (U.bound X)) (indic (U.bound U)) := by rw [Finset.sum_mul]
                  _ ≤ Sx * Real.sqrt (R - len X) := mul_le_mul_of_nonneg_left hd_ind hSx
                  _ ≤ Sx * Real.sqrt δ₂ :=
                      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hgap.le.trans (min_le_right _ _))) hSx
                  _ = Sx * (ε / (4 * (Sx + 1))) := by
                      rw [Real.sqrt_sq (div_nonneg hε.le (by linarith))]
                  _ ≤ (Sx + 1) * (ε / (4 * (Sx + 1))) := by gcongr; linarith
                  _ = ε / 4 := by field_simp
              have hE : E.deg X < m + ε / 2 := by
                have hm : m = W.deg A U + ∑ i, pair (x i) (indic (U.bound U)) := rfl
                rw [Deg.deg_tilt, Coh.D_deg]
                linarith
              unfold Deg.score
              nlinarith [hXlen hX]
            · have hgap' : δ ≤ R - len X := not_lt.mp hgap
              have h1 : B - m ≤ t * (R - len X) := by
                have := (div_le_iff₀ hδ).mp htB
                nlinarith
              have h2 : E.deg X ≤ B := hB hX
              unfold Deg.score
              linarith
          linarith
        linarith }

private lemma tilt_slope_call {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut}
    (hU : U = (W.η.ob A).full) {n : ℕ} (x : Fin n → U.Flag) :
    ((W.D A).tilt x).slope.call = ((W.D A).tilt x).H := by
  have hp := tilt_pricePair hA hU x
  let σ : SLaw := ⟨PricePair.law ((W.D A).tilt x).H (len U), hp.int⟩
  have hσ : σ.call = ((W.D A).tilt x).H := funext fun s => hp.call s
  exact Classical.epsilon_spec (p := fun τ : SLaw => τ.call = ((W.D A).tilt x).H) ⟨σ, hσ⟩

private lemma tilt_slope_mass {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut}
    (hU : U = (W.η.ob A).full) {n : ℕ} (x : Fin n → U.Flag) :
    ((W.D A).tilt x).slope.mass = len U := by
  have hp := tilt_pricePair hA hU x
  have hcall := tilt_slope_call hA hU x
  have hμ : ((W.D A).tilt x).slope.μ = PricePair.law ((W.D A).tilt x).H (len U) := by
    apply Strike.ext ((W.D A).tilt x).slope.integrable hp.int
    intro s
    exact (congrFun hcall s).trans (hp.call s).symm
  unfold SLaw.mass
  rw [hμ]
  exact hp.mass

private lemma tilt_H_dist_le {A : W.C.Ob} (hA : W.Bundle A) {U : W.G.Cut}
    {n : ℕ} (x x' : Fin n → U.Flag) (t : ℝ) :
    |((W.D A).tilt x).H t - ((W.D A).tilt x').H t| ≤
      (∑ i, dist (x i) (x' i)) * Real.sqrt (len U) := by
  set D := (∑ i, dist (x i) (x' i)) * Real.sqrt (len U)
  have hdeg : ∀ X, |((W.D A).tilt x).deg X - ((W.D A).tilt x').deg X| ≤ D := fun X => by
    rw [Deg.deg_tilt, Deg.deg_tilt, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    calc |∑ i, (pair (x i) (indic (U.bound X)) - pair (x' i) (indic (U.bound X)))|
        ≤ ∑ i, |pair (x i) (indic (U.bound X)) - pair (x' i) (indic (U.bound X))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, dist (x i) (x' i) * size (indic (U.bound X)) :=
          Finset.sum_le_sum fun i _ => abs_pair_sub_left (x i) (x' i) (indic (U.bound X))
      _ ≤ ∑ i, dist (x i) (x' i) * Real.sqrt (len U) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (size_indic_le X) dist_nonneg
      _ = D := by rw [← Finset.sum_mul]
  have step : ∀ (u v : Fin n → U.Flag),
      (∀ X, ((W.D A).tilt u).deg X - ((W.D A).tilt v).deg X ≤ D) →
      ((W.D A).tilt u).H t - ((W.D A).tilt v).H t ≤ D := fun u v huv => by
    have hne : (((W.D A).tilt u).score t '' {X | ((W.D A).tilt u).Reg X}).Nonempty :=
      ⟨((W.D A).tilt u).score t ⊥, ⊥, reg_bot hA, rfl⟩
    have hle : ((W.D A).tilt u).H t ≤ ((W.D A).tilt v).H t + D := by
      refine csSup_le hne ?_
      rintro _ ⟨X, hX, rfl⟩
      have h1 : ((W.D A).tilt v).score t X ≤ ((W.D A).tilt v).H t :=
        le_csSup (tilt_score_bddAbove hA v t) ⟨X, hX, rfl⟩
      have h2 := huv X
      unfold Deg.score at h1 ⊢
      linarith
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 := step x' x fun X => by linarith [(abs_le.mp (hdeg X)).1]
    linarith
  · exact step x x' fun X => (abs_le.mp (hdeg X)).2

private lemma slaw_mul_call (a b : SLaw) (t : ℝ) :
    (a * b).call t = ∫ u, b.call (t - u) ∂a.μ := by
  unfold SLaw.call
  rw [SLaw.μ_mul, Measure.conv]
  have hint : Integrable (fun p : ℝ × ℝ => max ((p.1 + p.2) - t) 0) (a.μ.prod b.μ) := by
    have h1 : Integrable (fun p : ℝ × ℝ => p.1 + p.2 - t) (a.μ.prod b.μ) :=
      ((a.integrable.comp_fst b.μ).add (b.integrable.comp_snd a.μ)).sub (integrable_const t)
    exact h1.sup (integrable_const 0)
  rw [integral_map (by fun_prop) (by
    have h1 : Integrable (fun x : ℝ => max (x - t) 0) ((a.μ.prod b.μ).map fun p : ℝ × ℝ => p.1 + p.2) :=
      Strike.payoff (a * b).integrable t
    exact h1.aestronglyMeasurable)]
  rw [integral_prod _ hint]
  congr 1
  funext u
  congr 1
  funext v
  ring_nf

private lemma slaw_call_integrable (a b : SLaw) (t : ℝ) :
    Integrable (fun u => b.call (t - u)) a.μ := by
  have hbound : ∀ u, ‖b.call (t - u)‖ ≤ b.call 0 + b.mass * (|t| + |u|) := fun u => by
    have hnn : 0 ≤ b.call (t - u) := Strike.nonneg b.μ (t - u)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hlip : |b.call (t - u) - b.call 0| ≤ b.mass * |(t - u) - 0| := by
      have h1 := Strike.strike_sub b.integrable (t - u) 0
      change |strike b.μ (t - u) - strike b.μ 0| ≤ b.mass * |(t - u) - 0|
      rw [h1, ← Real.norm_eq_abs]
      calc ‖∫ x, Strike.spread (t - u) 0 x ∂b.μ‖
          ≤ ∫ x, ‖Strike.spread (t - u) 0 x‖ ∂b.μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, |0 - (t - u)| ∂b.μ := integral_mono (Strike.spread_int _ _).norm
            (integrable_const _) fun x => (Real.norm_eq_abs _).trans_le (Strike.abs_spread _ _ _)
        _ = b.mass * |(t - u) - 0| := by
            rw [integral_const, smul_eq_mul, abs_sub_comm]; rfl
    have habs : |(t - u) - 0| ≤ |t| + |u| := by
      simpa using abs_sub t u
    have hle := (abs_le.mp hlip).2
    have hmb : 0 ≤ b.mass := measureReal_nonneg
    nlinarith
  have hc : Continuous (fun u => b.call (t - u)) :=
    (Strike.continuous b.integrable).comp (continuous_const.sub continuous_id)
  have hdom : Integrable (fun u => b.call 0 + b.mass * (|t| + |u|)) a.μ :=
    (integrable_const _).add ((integrable_const _).add a.integrable.abs |>.const_mul _)
  exact hdom.mono' hc.aestronglyMeasurable (Eventually.of_forall hbound)

private lemma slaw_mul_call_sub_le (a b b' : SLaw) (t δ : ℝ)
    (hδ : ∀ s, |b.call s - b'.call s| ≤ δ) :
    |(a * b).call t - (a * b').call t| ≤ a.mass * δ := by
  rw [slaw_mul_call, slaw_mul_call]
  have hint1 := slaw_call_integrable a b t
  have hint2 := slaw_call_integrable a b' t
  rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
  calc ‖∫ u, (b.call (t - u) - b'.call (t - u)) ∂a.μ‖
      ≤ ∫ u, ‖b.call (t - u) - b'.call (t - u)‖ ∂a.μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _u, δ ∂a.μ := integral_mono (hint1.sub hint2).norm (integrable_const _)
        fun u => (Real.norm_eq_abs _).trans_le (hδ (t - u))
    _ = a.mass * δ := by rw [integral_const, smul_eq_mul]; rfl

private lemma tilt_call_eq_of_dense [W.Strict]
    {A B : W.C.Ob} (hA : W.Bundle A) (hB : W.Bundle B)
    (SA : Set (W.η.ob A).Flag) (SB : Set (W.η.ob B).Flag)
    (hdA : Dense SA) (hdB : Dense SB)
    {n : ℕ} (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag)
    (h : ∀ (u : Fin n → (W.η.ob A).Flag) (v : Fin n → (W.η.ob B).Flag),
      (∀ i, u i ∈ SA) → (∀ i, v i ∈ SB) →
      ((W.D (A * B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (u i) (v i))).slope =
        ((W.D A).tilt u).slope * ((W.D B).tilt v).slope)
    (t : ℝ) :
    ((W.D (A * B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope.call t =
      (((W.D A).tilt x).slope * ((W.D B).tilt y).slope).call t := by
  have hAB : W.Bundle (A * B) := hA.mul hB
  have hU : (W.η.ob A * W.η.ob B).full = (W.η.ob (A * B)).full := by rw [eta_ob_mul]
  let RA := len (W.η.ob A).full
  let RB := len (W.η.ob B).full
  let RAB := len (W.η.ob A * W.η.ob B).full
  have hRA : 0 ≤ RA := Cut.len_nonneg _
  have hRB : 0 ≤ RB := Cut.len_nonneg _
  have hRAB : 0 ≤ RAB := Cut.len_nonneg _
  let K1 := (n : ℝ) * (Real.sqrt RB + Real.sqrt RA) * Real.sqrt RAB + 1
  let K2 := RA * ((n : ℝ) * Real.sqrt RB) + RB * ((n : ℝ) * Real.sqrt RA) + 1
  have hK1 : 0 < K1 := by positivity
  have hK2 : 0 < K2 := by positivity
  apply eq_of_abs_sub_le_all
  intro ε hε
  let δ := min (ε / (2 * K1)) (ε / (2 * K2))
  have hδ : 0 < δ := lt_min (div_pos hε (by linarith)) (div_pos hε (by linarith))
  have hexA : ∀ i : Fin n, ∃ u ∈ SA, dist (x i) u < δ := fun i =>
    let ⟨u, hu1, hu2⟩ := Metric.dense_iff.mp hdA (x i) δ hδ
    ⟨u, hu2, Metric.mem_ball'.mp hu1⟩
  have hexB : ∀ i : Fin n, ∃ v ∈ SB, dist (y i) v < δ := fun i =>
    let ⟨v, hv1, hv2⟩ := Metric.dense_iff.mp hdB (y i) δ hδ
    ⟨v, hv2, Metric.mem_ball'.mp hv1⟩
  let u : Fin n → (W.η.ob A).Flag := fun i => (hexA i).choose
  let v : Fin n → (W.η.ob B).Flag := fun i => (hexB i).choose
  have hu_mem : ∀ i, u i ∈ SA := fun i => (hexA i).choose_spec.1
  have hv_mem : ∀ i, v i ∈ SB := fun i => (hexB i).choose_spec.1
  have hu_dist : ∀ i, dist (u i) (x i) < δ := fun i => by
    rw [dist_comm]; exact (hexA i).choose_spec.2
  have hv_dist : ∀ i, dist (v i) (y i) < δ := fun i => by
    rw [dist_comm]; exact (hexB i).choose_spec.2
  set Lxy := ((W.D (A * B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope
  set Luv := ((W.D (A * B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (u i) (v i))).slope
  set ax := ((W.D A).tilt x).slope
  set au := ((W.D A).tilt u).slope
  set by_ := ((W.D B).tilt y).slope
  set bv := ((W.D B).tilt v).slope
  have hmid : Luv.call t = (au * bv).call t :=
    congrArg (fun σ : SLaw => σ.call t) (h u v hu_mem hv_mem)
  have hsum_uv : ∑ i : Fin n, dist ((W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))
      ((W.η.ob A).tensorFlag (W.η.ob B) (u i) (v i)) ≤
      (n : ℝ) * (Real.sqrt RB + Real.sqrt RA) * δ := by
    calc ∑ i : Fin n, dist ((W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))
            ((W.η.ob A).tensorFlag (W.η.ob B) (u i) (v i))
        ≤ ∑ i : Fin n, (Real.sqrt RB * dist (x i) (u i) + Real.sqrt RA * dist (y i) (v i)) :=
          Finset.sum_le_sum fun i _ => dist_tensorFlag_le (W.η.ob A) (W.η.ob B) _ _ _ _
      _ ≤ ∑ _i : Fin n, (Real.sqrt RB * δ + Real.sqrt RA * δ) :=
          Finset.sum_le_sum fun i _ => add_le_add
            (mul_le_mul_of_nonneg_left (dist_comm (u i) (x i) ▸ (hu_dist i).le) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left (dist_comm (v i) (y i) ▸ (hv_dist i).le) (Real.sqrt_nonneg _))
      _ = (n : ℝ) * (Real.sqrt RB + Real.sqrt RA) * δ := by simp; ring
  have hL : |Lxy.call t - Luv.call t| ≤ ε / 2 := by
    rw [congrFun (tilt_slope_call hAB hU _) t, congrFun (tilt_slope_call hAB hU _) t]
    calc |((W.D (A * B)).tilt _).H t - ((W.D (A * B)).tilt _).H t|
        ≤ (∑ i, dist ((W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))
            ((W.η.ob A).tensorFlag (W.η.ob B) (u i) (v i))) * Real.sqrt RAB :=
          tilt_H_dist_le hAB _ _ t
      _ ≤ ((n : ℝ) * (Real.sqrt RB + Real.sqrt RA) * δ) * Real.sqrt RAB :=
          mul_le_mul_of_nonneg_right hsum_uv (Real.sqrt_nonneg _)
      _ = δ * ((n : ℝ) * (Real.sqrt RB + Real.sqrt RA) * Real.sqrt RAB) := by ring
      _ ≤ δ * K1 := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ ≤ (ε / (2 * K1)) * K1 := mul_le_mul_of_nonneg_right (min_le_left _ _) hK1.le
      _ = ε / 2 := by field_simp
  have hsumA : ∑ i : Fin n, dist (u i) (x i) ≤ (n : ℝ) * δ := by
    calc ∑ i : Fin n, dist (u i) (x i)
        ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => (hu_dist i).le
      _ = (n : ℝ) * δ := by simp
  have hsumB : ∑ i : Fin n, dist (v i) (y i) ≤ (n : ℝ) * δ := by
    calc ∑ i : Fin n, dist (v i) (y i)
        ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => (hv_dist i).le
      _ = (n : ℝ) * δ := by simp
  have hδA : ∀ s, |au.call s - ax.call s| ≤ (n : ℝ) * δ * Real.sqrt RA := fun s => by
    rw [congrFun (tilt_slope_call hA rfl u) s, congrFun (tilt_slope_call hA rfl x) s]
    exact (tilt_H_dist_le hA u x s).trans (mul_le_mul_of_nonneg_right hsumA (Real.sqrt_nonneg _))
  have hδB : ∀ s, |bv.call s - by_.call s| ≤ (n : ℝ) * δ * Real.sqrt RB := fun s => by
    rw [congrFun (tilt_slope_call hB rfl v) s, congrFun (tilt_slope_call hB rfl y) s]
    exact (tilt_H_dist_le hB v y s).trans (mul_le_mul_of_nonneg_right hsumB (Real.sqrt_nonneg _))
  have hmau : au.mass = RA := tilt_slope_mass hA rfl u
  have hmby : by_.mass = RB := tilt_slope_mass hB rfl y
  have hR1 : |(au * bv).call t - (au * by_).call t| ≤ RA * ((n : ℝ) * δ * Real.sqrt RB) := by
    simpa [hmau] using slaw_mul_call_sub_le au bv by_ t _ hδB
  have hR2 : |(au * by_).call t - (ax * by_).call t| ≤ RB * ((n : ℝ) * δ * Real.sqrt RA) := by
    rw [mul_comm au by_, mul_comm ax by_]
    simpa [hmby] using slaw_mul_call_sub_le by_ au ax t _ hδA
  have hR : |(au * bv).call t - (ax * by_).call t| ≤ ε / 2 := by
    calc |(au * bv).call t - (ax * by_).call t|
        = |((au * bv).call t - (au * by_).call t) + ((au * by_).call t - (ax * by_).call t)| := by ring_nf
      _ ≤ |(au * bv).call t - (au * by_).call t| + |(au * by_).call t - (ax * by_).call t| := abs_add_le _ _
      _ ≤ RA * ((n : ℝ) * δ * Real.sqrt RB) + RB * ((n : ℝ) * δ * Real.sqrt RA) := add_le_add hR1 hR2
      _ = δ * (RA * ((n : ℝ) * Real.sqrt RB) + RB * ((n : ℝ) * Real.sqrt RA)) := by ring
      _ ≤ δ * K2 := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ ≤ (ε / (2 * K2)) * K2 := mul_le_mul_of_nonneg_right (min_le_right _ _) hK2.le
      _ = ε / 2 := by field_simp
  calc |Lxy.call t - (ax * by_).call t|
      = |(Lxy.call t - Luv.call t) + ((au * bv).call t - (ax * by_).call t)| := by rw [hmid]; ring_nf
    _ ≤ |Lxy.call t - Luv.call t| + |(au * bv).call t - (ax * by_).call t| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hL hR
    _ = ε := by ring

end TiltSlope

end TiltOfDenseProof


namespace TiltOfSimpleProof

open Set Filter Topology
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

private lemma dense_simple_local {X : Type*} [Flags X] [CutTheory X] :
    Dense {x : X | Simple x} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨z, hz_ball, hz_cap⟩ := Metric.dense_iff.mp ((BT.areaMetric X).dense) x (ε / 2) (by linarith)
  obtain ⟨a, b, ha, hb⟩ := hz_cap
  let b' := max a b
  have hab : a ≤ b' := le_max_left a b
  have hz_inCap : InCap a b' z := ⟨ha, hb.trans (anchor_mono (le_max_right a b))⟩
  let h := ε / (4 * (Real.sqrt (rate X) + 1))
  have hh : 0 < h := div_pos hε (by positivity)
  let g : ℝ → Obj X := fun t =>
    if t ≤ a then ⊤
    else if b' < t then ⊥
    else cut z (min b' (a + (Nat.ceil ((t - a) / h) : ℝ) * h))
  have hg_anti : Antitone g := by
    intro s t hst
    unfold g
    by_cases hsa : s ≤ a
    · rw [if_pos hsa]; exact le_top
    · rw [if_neg hsa]
      have hta : ¬ t ≤ a := fun h1 => hsa (hst.trans h1)
      rw [if_neg hta]
      by_cases htb : b' < t
      · rw [if_pos htb]; exact bot_le
      · rw [if_neg htb]
        have hsb : ¬ b' < s := fun h1 => htb (h1.trans_le hst)
        rw [if_neg hsb]
        apply antitone_cut z
        apply min_le_min le_rfl
        have hceil : Nat.ceil ((s - a) / h) ≤ Nat.ceil ((t - a) / h) :=
          Nat.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub_right hst a) hh.le)
        have hceilR : (Nat.ceil ((s - a) / h) : ℝ) ≤ (Nat.ceil ((t - a) / h) : ℝ) := by
          exact_mod_cast hceil
        nlinarith
  have hg_left : ∀ t, ContinuousWithinAt g (Iic t) t := by
    intro t
    refine tendsto_const_nhds.congr' ?_
    by_cases hta : t ≤ a
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      have hsa : s ≤ a := hs.trans hta
      simp only [g, if_pos hta, if_pos hsa]
    · by_cases htb : b' < t
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htb)] with s _ (hs : b' < s)
        have hsa : ¬ s ≤ a := fun h1 => (hab.trans_lt hs).not_ge h1
        simp only [g, if_neg hta, if_pos htb, if_neg hsa, if_pos hs]
      · have hpos : 0 < (t - a) / h := div_pos (sub_pos.mpr (lt_of_not_ge hta)) hh
        set k := Nat.ceil ((t - a) / h)
        have hk_pos : 0 < k := Nat.ceil_pos.mpr hpos
        have hk_gt : (k - 1 : ℝ) < (t - a) / h := by
          have h1 : ¬ (t - a) / h ≤ ((k - 1 : ℕ) : ℝ) := by
            intro hle
            have := Nat.ceil_le.mpr hle
            omega
          push Not at h1
          rwa [Nat.cast_sub hk_pos, Nat.cast_one] at h1
        have hlow : a + (k - 1 : ℝ) * h < t := by
          have := (lt_div_iff₀ hh).mp hk_gt
          linarith
        let lo := max a (a + (k - 1 : ℝ) * h)
        have hlo_lt : lo < t := max_lt (lt_of_not_ge hta) hlow
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlo_lt)] with s (hst : s ≤ t) (hs_lo : lo < s)
        have hsa : ¬ s ≤ a := not_le.mpr ((le_max_left _ _).trans_lt hs_lo)
        have hsb : ¬ b' < s := fun h1 => htb (h1.trans_le hst)
        have hs_ceil : Nat.ceil ((s - a) / h) = k := by
          apply le_antisymm
          · exact Nat.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub_right hst a) hh.le)
          · have hgt : (k - 1 : ℝ) < (s - a) / h := by
              rw [lt_div_iff₀ hh]
              have := (le_max_right a _).trans_lt hs_lo
              linarith
            have hgt' : ((k - 1 : ℕ) : ℝ) < (s - a) / h := by
              rwa [Nat.cast_sub hk_pos, Nat.cast_one]
            have hnotle : ¬ Nat.ceil ((s - a) / h) ≤ k - 1 := by
              intro hle
              exact hgt'.not_ge ((Nat.le_ceil _).trans (by exact_mod_cast hle))
            omega
        simp only [g, ite_eq_right hta, ite_eq_right htb, ite_eq_right hsa, ite_eq_right hsb, hs_ceil]
        rfl
  have hg_fil : IsFil g := isFil_bounded g hg_anti hg_left a b'
    (fun t ht => by unfold g; rw [ite_eq_left ht])
    (fun t ht => by unfold g; rw [ite_eq_right (fun h1 => (hab.trans_lt ht).not_ge h1), ite_eq_left ht])
  let y := assemble X g
  have hy_cut : cut y = g := cut_assemble hg_fil
  have hy_simple : Simple y := by
    unfold Simple
    rw [hy_cut]
    let N := Nat.ceil ((b' - a) / h) + 1
    let S : Set (Obj X) := {⊥, ⊤} ∪ (fun k : Fin N => cut z (min b' (a + (k : ℝ) * h))) '' univ
    have hfin : S.Finite := ((Set.finite_singleton ⊤).insert ⊥ |>.union ((Set.finite_univ).image _))
    refine hfin.subset ?_
    rintro _ ⟨t, rfl⟩
    unfold g
    by_cases hta : t ≤ a
    · rw [if_pos hta]; left; simp
    · rw [if_neg hta]
      by_cases htb : b' < t
      · rw [if_pos htb]; left; simp
      · rw [if_neg htb]; right
        have hle_N : Nat.ceil ((t - a) / h) < N := by
          have : Nat.ceil ((t - a) / h) ≤ Nat.ceil ((b' - a) / h) :=
            Nat.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub_right (not_lt.mp htb) a) hh.le)
          omega
        exact ⟨⟨Nat.ceil ((t - a) / h), hle_N⟩, trivial, rfl⟩
  have hy_le_z : y ≤ z := by
    rw [le_iff_cut]
    intro t
    rw [hy_cut]
    unfold g
    by_cases hta : t ≤ a
    · rw [if_pos hta, hz_inCap.cut_top hta]
    · rw [if_neg hta]
      by_cases htb : b' < t
      · rw [if_pos htb]; exact bot_le
      · rw [if_neg htb]
        apply antitone_cut z
        refine le_min (not_lt.mp htb) ?_
        have h1 : (t - a) / h ≤ (Nat.ceil ((t - a) / h) : ℝ) := Nat.le_ceil _
        have h2 := (div_le_iff₀ hh).mp h1
        linarith
  have hshift_le_y : shift z (-h) ≤ y := by
    rw [le_iff_cut]
    intro t
    rw [hy_cut, cut_shift, sub_neg_eq_add]
    unfold g
    by_cases hta : t ≤ a
    · rw [if_pos hta]; exact le_top
    · rw [if_neg hta]
      by_cases htb : b' < t
      · rw [if_pos htb, hz_inCap.cut_bot (by linarith)]
      · rw [if_neg htb]
        apply antitone_cut z
        refine (min_le_right _ _).trans ?_
        have hnn : 0 ≤ (t - a) / h := div_nonneg (sub_nonneg.mpr (le_of_not_ge hta)) hh.le
        have h1 : (Nat.ceil ((t - a) / h) : ℝ) < (t - a) / h + 1 := Nat.ceil_lt_add_one hnn
        have h2 : (Nat.ceil ((t - a) / h) : ℝ) * h ≤ t - a + h := by
          have := mul_lt_mul_of_pos_right h1 hh
          rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at this
          linarith
        linarith
  have hdist_yz : dist y z < ε / 2 := by
    have hchain := dist_sq_chain hshift_le_y hy_le_z
    have hsq : dist y z ^ 2 ≤ dist (shift z (-h)) z ^ 2 := by
      nlinarith [sq_nonneg (dist (shift z (-h)) y)]
    have hle : dist y z ≤ dist (shift z (-h)) z := le_of_sq_le_sq hsq dist_nonneg
    rw [dist_to_shift, abs_neg, abs_of_pos hh] at hle
    have hlt : Real.sqrt (rate X) * h < ε / 2 := by
      calc Real.sqrt (rate X) * h
          < (Real.sqrt (rate X) + 1) * h := mul_lt_mul_of_pos_right (by linarith) hh
        _ = ε / 4 := by unfold h; field_simp
        _ < ε / 2 := by linarith
    exact hle.trans_lt hlt
  refine ⟨y, ?_, hy_simple⟩
  rw [Metric.mem_ball]
  have hzx : dist z x < ε / 2 := Metric.mem_ball.mp hz_ball
  calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
    _ < ε / 2 + ε / 2 := add_lt_add hdist_yz hzx
    _ = ε := by ring

end TiltOfSimpleProof

theorem Conjectures.Bsd.ClosureTiltOfDense
    {W : Conjectures.Bsd.SeedC03.Coh} [W.Strict] [W.Metric]
    (S : (A : W.C.Ob) → Set (W.η.ob A).Flag)
    (hd : ∀ ⦃A⦄, W.Bundle A → Dense (S A))
    (h : ∀ {A B} (_ : W.Bundle A) (_ : W.Bundle B) {n : ℕ}
      (x : Fin n → (W.η.ob A).Flag) (y : Fin n → (W.η.ob B).Flag),
      (∀ i, x i ∈ S A) → (∀ i, y i ∈ S B) →
      ((W.D (A * B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope =
        ((W.D A).tilt x).slope * ((W.D B).tilt y).slope) :
    W.TiltCompat := by
  refine ⟨fun {A B} hA hB {n} x y => ?_⟩
  apply Conjectures.Bsd.SeedC03.SLaw.ext
  apply Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strike.ext
    ((W.D (A * B)).tilt (fun i => (W.η.ob A).tensorFlag (W.η.ob B) (x i) (y i))).slope.integrable
    (((W.D A).tilt x).slope * ((W.D B).tilt y).slope).integrable
  intro t
  exact TiltOfDenseProof.tilt_call_eq_of_dense hA hB
    (S A) (S B) (hd hA) (hd hB)
    x y (fun u v hu hv => h hA hB u v hu hv) t
