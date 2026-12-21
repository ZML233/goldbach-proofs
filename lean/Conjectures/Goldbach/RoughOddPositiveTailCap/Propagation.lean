import Conjectures.Goldbach.RoughOddPositiveTailCap.Definitions
import Conjectures.Goldbach.RoughOddPositiveTailCap.Nodes
import Conjectures.Goldbach.RoughOddPositiveTailCap.Tails

/-! # Integrating the triangle and propagating cumulative bounds -/

section OCRecPart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail

open scoped ENNReal
namespace OC

namespace Grid

def massAcc (f : ℝ → ℝ) (u t : ℝ) := ∫ x in u..t, f x

lemma massDeriv {f : ℝ → ℝ} (hc : Continuous f) (u t : ℝ) :
    HasDerivAt (massAcc f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma massCont {f : ℝ → ℝ} (hc : Continuous f) (u : ℝ) : Continuous (massAcc f u) :=
  continuous_iff_continuousAt.mpr fun t => (massDeriv hc u t).continuousAt

lemma massIntegral {f : ℝ → ℝ} (hc : Continuous f) (u t : ℝ) :
    (∫ x in u..t, f x * massAcc f u x) = (massAcc f u t)^2 / 2 := by
  have ha : ∀ x ∈ Set.uIcc u t, HasDerivAt (fun y => (massAcc f u y)^2 / 2)
      (f x * massAcc f u x) x := by
    intro x _
    convert ((massDeriv hc u x).fun_pow 2).div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt ha
    ((hc.mul (massCont hc u)).intervalIntegrable _ _)]
  simp [massAcc]

lemma num_nn (z : ℕ) : 0 ≤ num z := by unfold num; positivity

lemma up (x : ℕ) :
    (x:ℝ) / (2*scale) / scale ≤ num (1 + x / (2*scale)) := by
  have hg : 0 < 2 * scale := by unfold scale; positivity
  have h : (x:ℝ) < (2*(scale:ℝ))*(((x / (2*scale):ℕ):ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ x hg
  unfold num
  rw [Nat.cast_add,Nat.cast_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by unfold scale; positivity : (0:ℝ)<2*scale)]
  linarith

lemma jump_ge (w : ℕ × ℕ) (v r : ℕ) :
    num v * num w.1 + (num w.2 * num r) * (1/2) ≤ num (jump w v r) := by
  refine le_trans (le_of_eq ?_) (up _)
  push_cast
  unfold num
  ring

lemma slope_ge (w : ℕ × ℕ) (v r : ℕ) :
    num v * num w.2 + (num w.2 * num r) * (1/2) ≤ num (slope w v r) := by
  refine le_trans (le_of_eq ?_) (up _)
  push_cast
  unfold num
  ring

end Grid

end OC

namespace OC
open scoped ENNReal

namespace Grid

variable {q : Bool} {a b : Node}

def Inner (q : Bool) (a b : Node) (ps : List ℕ) (v r : ℕ) : Prop :=
  ∀ t ∈ Icc (a.cut q) (b.cut q),
    ord q ps t ≤ ENNReal.ofReal (num v + num r * massAcc (normF q a b) (a.cut q) t)

lemma mass_range (h : Valid q a b) {t : ℝ} (ht : t ∈ Icc (a.cut q) (b.cut q)) :
    massAcc (normF q a b) (a.cut q) t ∈ Icc (0:ℝ) 1 := by
  rcases h with ⟨_,hn,hc,hu,_⟩
  exact ⟨intervalIntegral.integral_nonneg ht.1 fun u _ => hn u,
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall hn) (hc.intervalIntegrable _ _)).trans hu⟩

lemma extend_ord {u t : ℝ} {c x : ℕ} {ps : List ℕ} {g : ℝ → ℝ}
    (hut : u ≤ t) (h0 : ord q (c::ps) u ≤ ENNReal.ofReal (num x))
    (hg : IntervalIntegrable g volume u t)
    (hn : ∀ y ∈ Icc u t, 0 ≤ g y)
    (hp : ∀ y ∈ Icc u t, ENNReal.ofReal (F q c y)*ord q ps y ≤ ENNReal.ofReal (g y)) :
    ord q (c::ps) t ≤ ENNReal.ofReal (num x + ∫ y in u..t, g y) := by
  rw [ord, ← Iic_union_Ioc_eq_Iic hut,
    lintegral_union measurableSet_Ioc (disjoint_left.mpr (fun y hy ha => (not_lt.mpr hy) ha.1)),
    ENNReal.ofReal_add (num_nn x) (intervalIntegral.integral_nonneg hut hn)]
  refine add_le_add h0 ?_
  rw [intervalIntegral.integral_of_le hut, ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hut).mp hg)
    ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => hn y (Ioc_subset_Icc_self hy))]
  exact setLIntegral_mono' measurableSet_Ioc fun y hy => hp y (Ioc_subset_Icc_self hy)

lemma bound_inner (h : Valid q a b) {c x v r : ℕ} {ps : List ℕ}
    (hi : Inner q a b ps v r)
    (hx : ord q (c::ps) (a.cut q) ≤ ENNReal.ofReal (num x))
    {t : ℝ} (ht : t ∈ Icc (a.cut q) (b.cut q)) :
    ord q (c::ps) t ≤ ENNReal.ofReal (num x +
      (num v * (∫ u in a.cut q..t, F q c u) +
        num (cell q a b c).2 * num r * ((massAcc (normF q a b) (a.cut q) t)^2 / 2))) := by
  let u := a.cut q
  let m := num (cell q a b c).2
  let f := normF q a b
  let g := fun y => num v * F q c y + (m * num r) * (f y * massAcc f u y)
  have hc : Continuous f := h.2.2.1
  have hf : IntervalIntegrable (F q c) volume u t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact (h.2.2.2.2 c).1.mono (Icc_subset_Icc le_rfl ht.2)
  have hf₁ := hf.const_mul (num v)
  have hf₂ := ((show Continuous (fun y => f y * massAcc f u y) from hc.mul (massCont hc u)).intervalIntegrable (μ:=volume) u t).const_mul (m * num r)
  have haux (y : ℝ) (hy : y ∈ Icc u t) :
      0 ≤ g y ∧ ENNReal.ofReal (F q c y)*ord q ps y ≤ ENNReal.ofReal (g y) := by
    have hy' := Icc_subset_Icc le_rfl ht.2 hy
    have hmass : 0 ≤ massAcc f u y := (mass_range h hy').1
    have hm : 0 ≤ m := num_nn _
    have hfy : 0 ≤ f y := h.2.1 _
    have hnr := num_nn r
    have hnv := num_nn v
    have hc0 := Fnn q c y
    refine ⟨by unfold g; positivity, ?_⟩
    refine (mul_le_mul_right (hi y hy') _).trans ?_
    rw [← ENNReal.ofReal_mul hc0]
    apply ENNReal.ofReal_le_ofReal
    have hw : F q c y ≤ m * f y := (h.2.2.2.2 c).2.2 y hy'
    unfold g
    linarith only [mul_le_mul_of_nonneg_right hw (mul_nonneg hnr hmass)]
  have he := extend_ord (g:=g) ht.1 hx (hf₁.add hf₂) (fun y hy => (haux y hy).1)
    (fun y hy => (haux y hy).2)
  change ord q (c::ps) t ≤ ENNReal.ofReal (num x + ∫ y in u..t, g y) at he
  unfold g at he
  rw [intervalIntegral.integral_add hf₁ hf₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,massIntegral hc] at he
  exact he
end Grid

end OC

namespace OC
open scoped ENNReal

namespace Grid

variable {q : Bool} {a b : Node}

lemma both (h : Valid q a b) {c x v r : ℕ} {ps : List ℕ}
    (hi : Inner q a b ps v r)
    (hx : ord q (c::ps) (a.cut q) ≤ ENNReal.ofReal (num x)) :
    ord q (c::ps) (b.cut q) ≤ ENNReal.ofReal (num (x+jump (cell q a b c) v r)) ∧
      Inner q a b (c::ps) x (slope (cell q a b c) v r) := by
  have hp := num_nn (cell q a b c).2
  have hv := num_nn v
  have hr := num_nn r
  have hwr := mul_nonneg hp hr
  constructor
  · have he : b.cut q ∈ Icc (a.cut q) (b.cut q) := ⟨h.1.le,le_rfl⟩
    refine (bound_inner h hi hx he).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show num (x + jump (cell q a b c) v r) =
          num x + num (jump (cell q a b c) v r) by unfold num; rw [Nat.cast_add, add_div]]
    refine add_le_add le_rfl ((add_le_add (mul_le_mul_of_nonneg_left (h.2.2.2.2 c).2.1 hv)
      (mul_le_mul_of_nonneg_left ?_ hwr)).trans (jump_ge _ _ _))
    rcases mass_range h he with ⟨h₁,h₂⟩
    nlinarith
  · intro t ht
    have hf : IntervalIntegrable (F q c) volume (a.cut q) t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact (h.2.2.2.2 c).1.mono (Icc_subset_Icc le_rfl ht.2)
    have hμ := mass_range h ht
    have hM : (∫ y in a.cut q..t, F q c y) ≤
        num (cell q a b c).2 * massAcc (normF q a b) (a.cut q) t := by
      unfold massAcc
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht.1 hf
        ((h.2.2.1.intervalIntegrable _ _).const_mul _)
        (fun y hy => (h.2.2.2.2 c).2.2 y (Icc_subset_Icc le_rfl ht.2 hy))
    refine (bound_inner h hi hx ht).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (slope_ge _ _ _) hμ.1)
    rw [add_mul,mul_assoc (num v),mul_assoc (_ * num r)]
    exact add_le_add (mul_le_mul_of_nonneg_left hM hv)
      (mul_le_mul_of_nonneg_left (by nlinarith [hμ.1, hμ.2]) hwr)

lemma row_ind (h : Valid q a b) (cs : List ℕ) :
    ∀ (ps xs : List ℕ) (v r : ℕ), Inner q a b ps v r → Bounds q (a.cut q) ps cs xs →
      Bounds q (b.cut q) ps cs (row (cell q a b) cs xs v r) := by
  induction cs with
  | nil => intro ps xs v r _ _; cases xs <;> simp [row,Bounds]
  | cons c cs ih =>
    intro ps xs v r hi hx
    cases xs with
    | nil => simp [Bounds] at hx
    | cons x xs =>
      rw [Bounds] at hx
      rw [row,Bounds]
      have hh := both h hi hx.1
      exact ⟨hh.1,ih _ _ _ _ hh.2 hx.2⟩

lemma row_ok (h : Valid q a b) (cs xs : List ℕ) (hx : Bounds q (a.cut q) [] cs xs) :
    Bounds q (b.cut q) [] cs (row (cell q a b) cs xs scale 0) := by
  refine row_ind h cs [] xs scale 0 ?_ hx
  intro t _
  have hs : num scale = 1 := div_self (by unfold scale; positivity)
  simp [ord,hs, show num 0 = 0 by simp [num]]
end Grid

end OC

end OTail
end

end OCRecPart

section OCLinkPart

open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace OTail

open scoped ENNReal
namespace OC

def LocalLaw : Prop :=
  ∀ (q : Bool) (a b : Node), Accurate q a → Accurate q b →
    (if q then b.t < a.t else a.t < b.t) →
    0 < (if q then m0 b a else m0 a b) → Valid q a b

def EndLaw : Prop :=
  ∀ (q : Bool) (k : ℕ) (a : Node) (xs : List ℕ), 8 ≤ k → 0 < a.t →
    (q = false → 18 ≤ a.val) → Bounds q (a.cut q) [] (powers q k) xs →
      Cert q k (num (lastVal q a.t (powers q k) xs scale))

lemma run_ok (law : LocalLaw) (q : Bool) (cs : List ℕ) (bs : List Node) :
    ∀ (a : Node) (xs : List ℕ), nodeTest q a = true → Tests q a bs = true →
      Bounds q (a.cut q) [] cs xs →
        Bounds q ((far a bs).cut q) [] cs (run q cs a bs xs) := by
  induction bs with
  | nil => intro a xs _ _ hx; rw [far,run]; exact hx
  | cons b bs ih =>
    intro a xs ha ht hx
    rw [far,run]
    simp only [Tests,Bool.and_eq_true,decide_eq_true_eq] at ht
    rcases ht with ⟨⟨⟨ho,hm⟩,hb⟩,ht⟩
    have hc := law q a b (N.node_accurate _ _ ha) (N.node_accurate _ _ hb)
      (by cases q <;> simpa using ho) hm
    exact ih b _ hb ht (Grid.row_ok hc _ _ hx)

lemma segment_ok (law : LocalLaw) {q : Bool} {a b : Node} {cs xs ys : List ℕ}
    (hs : Segment q a b cs xs ys) (hx : Bounds q (a.cut q) [] cs xs) :
    Bounds q (b.cut q) [] cs ys := by
  rcases hs with ⟨bs,ha,ht,rfl,rfl⟩
  exact run_ok law _ _ _ a xs ha ht hx

lemma start_ok {q : Bool} {k : ℕ} {a : Node} {xs : List ℕ} (hk : 8 ≤ k)
    (ha : 0 < a.t) (he : initial q a.t (powers q k) 0 scale = xs) :
    Bounds q (a.cut q) [] (powers q k) xs := by
  rw [← he]
  exact start_bound q k a hk ha

lemma finish_ok (ends : EndLaw) {q : Bool} {k : ℕ} {a : Node} {xs : List ℕ}
    {z : ℕ} (hk : 8 ≤ k) (ha : 0 < a.t) (hr : q = false → 18 * D ≤ a.x)
    (hz : lastVal q a.t (powers q k) xs scale = z)
    (hx : Bounds q (a.cut q) [] (powers q k) xs) : Cert q k (num z) := by
  rw [← hz]
  exact ends q k a xs hk ha (fun h => (le_div_iff₀ N.dpos).mpr (by exact_mod_cast hr h)) hx
end OC

end OTail
end

end OCLinkPart
