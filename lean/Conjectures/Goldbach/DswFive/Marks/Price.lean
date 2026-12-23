import Conjectures.Goldbach.DswFive.Marks.Switch
-- SPDX-License-Identifier: Apache-2.0

/-! ## Grid -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Geometry in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


def mesh (j : ℕ) := 7198-2*j
def speed (m j : ℕ) := HatDensity.gap m (mesh j)
def line (m j : ℕ) (r : Fin m) := ((r.val:ℝ)+1) * speed m j
def depth (m j : ℕ) := HatDensity.D m (mesh j)
def coef (m j : ℕ) := HatDensity.α m (mesh j)

def block (i j a b m : ℕ) :=
  Hat.major i j a b (low j) (HatDensity.cut j) (speed m j) (line m j) (depth m j) (coef m j)

def avg {F : Type} [Field F] [Fintype F] (i j a b m : ℕ)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  (Hat.joint κ n s h (block i j a b m n) +
    Hat.joint κ n s h (fun x y => block i j a b m n y x)) / 2

def price (fine : Bool) (i j : ℕ) :=
  3*(71/125)*7200^2 * HatDensity.profile fine i (mesh j) *
    (1/(j:ℝ)) / (mesh j:ℝ)^2

lemma mesh_eq (j : ℕ) : mesh j = 7200-2*(j+1) := by unfold mesh; omega

variable {i j m : ℕ}

lemma Territory.valid (h : Territory i j) : Buch.Valid i j := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  unfold Buch.Valid
  omega

lemma Territory.scale (h : Territory i j) (hm : 0 < m) :
    0 < speed m j ∧
    (∀ r, speed m j ≤ line m j r ∧ line m j r < low i) ∧
    (∑ r, coef m j r) = 1 ∧
    (∀ r t, 0 < max (depth m j r) (depth m j t) ∧
      max (depth m j r) (depth m j t) < (j:ℝ)/7200 ∧
      max (depth m j r) (depth m j t) + 2*(((j:ℝ)+1)/7200+line m j r+line m j t) < 1) := by
  obtain ⟨hj,hji,hi,h6,h3,h4⟩ := h.valid
  have hx : HatDensity.slack < ((7200-2*(j+1):ℕ):ℝ)/7200 := by
    rw [← mesh_eq]
    exact sub_pos.mp (low_pos (h.j2.trans (by decide : 2954 ≤ 3272)))
  have hAB : 5*HatDensity.slack <
      (6*((7200-2*(i+1):ℕ):ℝ)-((7200-2*(j+1):ℕ):ℝ))/7200 := by
    have he : ((7200-2*(j+1):ℕ):ℝ)+1 ≤ 6*((7200-2*(i+1):ℕ):ℝ) := by exact_mod_cast h6
    unfold HatDensity.slack
    linarith only [he]
  have hh := Hat.geometry i j hj hji hi h6 h3 h4 m hm _ (by unfold HatDensity.slack; norm_num) hx hAB
  rw [← mesh_eq,← mesh_eq] at hh
  obtain ⟨_,_,hg,_,_,_,_,hh',_,ha,hd⟩ := hh
  exact ⟨hg,fun r => ⟨height_ge hg r,(hh' r).2⟩,ha,hd⟩

theorem transfer (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (h : Territory i j) (hm : 0 < m) (a b : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in atTop, ∀ (s : Fˣ) (H : Polynomial F), Hat.good n s H →
        |Hat.D κ n s H (plain i a 0 n) (plain j b 0 n)| ≤ avg i j a b m κ n s H + ε := by
  obtain ⟨hj,hji,hi,_⟩ := h.valid
  obtain ⟨hg,hh,ha,hd⟩ := h.scale hm
  have hv := sum_steps F h2 i j a b h (speed m j) (line m j) (depth m j) (coef m j) hg hh ha hd
  exact Hat.final F h2 i j a b hj hji hi _ _ (Hat.signed_bound i j a b (low j)
    (HatDensity.cut j) (speed m j) (line m j) (depth m j) (coef m j)) hv

end DswMarks
end
end

/-! ## Model -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatLayerDensity in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks

lemma same_if {p q : Prop} {d : Decidable p} {e : Decidable q} {x y : ℝ}
    (h : p ↔ q) : @ite ℝ p d x y = @ite ℝ q e x y := by
  cases propext h
  rw [Subsingleton.elim d e]


variable {i j n m : ℕ}

lemma px_sel (n i a : ℕ) (L : ℝ) (X : Multiset ℕ) :
    PX i a L n X = HatDensity.sel n i a L X := by
  rw [HatDensity.sel_eq,PX]
  refine sum_congr rfl fun S _ => ?_
  exact same_if Iff.rfl

def both (i j a b m : ℕ) (κ : ℝ) (n : ℕ) :=
  model κ n (fun X => model κ n (block i j a b m n X))

lemma block_part (i j a b m n : ℕ) (X Y : Multiset ℕ) :
    block i j a b m n X Y = HatDensity.sel n i a (low j) X *
      HatLayers.partSum n j b (HatDensity.cut j) (speed m j)
        (gate (depth m j) (coef m j) n X) Y := by
  rw [block,major,px_sel,HatLayers.partSum]
  congr 1

lemma both_le (h : Territory i j) (hm : 0 < m) (hn : 0 < n) (a b : ℕ) (κ : ℝ) :
    both i j a b m κ n ≤
      (∑ v ∈ range (n+1), HatLayers.score n j b (HatDensity.cut j) v) *
        HatLayers.trunc n (Hat.y κ n) (HatDensity.val n i (mesh j) a m) := by
  obtain ⟨_,hji,hi,_⟩ := h.valid
  have he : block i j a b m n = fun X Y => HatDensity.sel n i a (low j) X *
      HatLayers.partSum n j b (HatDensity.cut j) (speed m j)
        (gate (depth m j) (coef m j) n X) Y :=
    funext fun X => funext (block_part i j a b m n X)
  rw [both,he]
  exact HatLayers.outer hn (hji.trans_lt hi) b (Hat.y κ n) _ (h.scale hm).1
    (gate (depth m j) (coef m j) n) (HatDensity.sel n i a (low j)) (HatDensity.sel_nn n i a _)

lemma model_price (h : Territory i j) (hm : 10000 ≤ m) (hn : 7200000000000 ≤ n)
    (a b : ℕ) (fine : Bool) (κ : ℝ) :
    both i j a b m κ n ≤ price fine i j := by
  have hw : 1000000000 ≤ HatDensity.w n := by
    have : (7200000000000:ℝ) ≤ n := by exact_mod_cast hn
    unfold HatDensity.w
    linarith
  obtain ⟨hj,hji,hi,_,_,h4⟩ := h.valid
  have hd : 360 ≤ mesh j := by unfold mesh; omega
  have he : 360 ≤ j := by omega
  have hx : HatDensity.profile fine j j = 1/(j:ℝ) := by
    have hh : j+1 ≤ 2*j := by omega
    cases fine <;> simp only [HatDensity.profile,↓reduceIte,hh,Bool.false_eq_true]
  rw [← mesh_eq] at h4
  refine (both_le h (by omega : 0 < m) (by omega : 0 < n) a b κ).trans ?_
  rw [price, ← hx]
  exact HatDensity.conclusion hw hd he hm (by omega) hi (by omega) (hji.trans_lt hi)
    h4 a b (Hat.y κ n) fine

end DswMarks
end
end

/-! ## Bundles -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatUnsignedAverage in goldbach-proofs. -/
open scoped Classical
open Finset Filter
noncomputable section
namespace DswMarks

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open Conjectures.Goldbach.DswCubic.Prop26Bridge
open DswCubicOT.WeightedBox MinimalCell
open HatBox

variable {i j m : ℕ}

def wleft (i j a m : ℕ) (t : Fin m × Fin m) (n : ℕ) (x : Multiset ℕ) :=
  Hat.PX i a (low j) n x *
    (Hat.gate (depth m j) (coef m j) n x t.1 * Hat.gate (depth m j) (coef m j) n x t.2)

def wright (j b m : ℕ) (t : Fin m × Fin m) (n : ℕ) :=
  bundle (wtMark j b (HatDensity.cut j) n)
    (probe (line m j t.1) (speed m j) n) (probe (line m j t.2) (speed m j) n)

lemma bound_gate (n j : ℕ) (x : Multiset ℕ) (r : Fin m) :
    |Hat.gate (depth m j) (coef m j) n x r| ≤ |coef m j r| := by
  unfold Hat.gate
  split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

lemma bound_px (n i a : ℕ) (c : ℝ) (x : Multiset ℕ) : |Hat.PX i a c n x| ≤ 2^x.card := by
  have hx : Hat.PX i a c n x =
      ∑ U : Finset ↥(TPLowSq.marks x), wtMark i a c n (U.val.map (TPLowSq.len x)) := by
    unfold Hat.PX
    simp only [wt_eq]
    refine sum_congr rfl fun S _ => ?_
    exact same_if Iff.rfl
  rw [hx]
  exact px_bd _ _ _ _ _

lemma bound_left (i j a m : ℕ) (t : Fin m × Fin m) (n : ℕ) (x : Multiset ℕ) :
    |wleft i j a m t n x| ≤ (|coef m j t.1| * |coef m j t.2|)*2^x.card := by
  rw [wleft,abs_mul,abs_mul,mul_comm (|Hat.PX _ _ _ _ _|)]
  exact mul_le_mul (mul_le_mul (bound_gate n j x _) (bound_gate n j x _)
    (abs_nonneg _) (abs_nonneg _)) (bound_px _ _ _ _ _) (abs_nonneg _) (by positivity)

lemma block_eq (i j a b m n : ℕ) (x y : Multiset ℕ) :
    block i j a b m n x y =
      ∑ t, wleft i j a m t n x * wright j b m t n y := by
  have h := HatBox.expand (Hat.PX i a (low j) n x)
    (fun U : Finset ↥(TPLowSq.marks y) =>
      wtMark j b (HatDensity.cut j) n (U.val.map (TPLowSq.len y)))
    (Hat.gate (depth m j) (coef m j) n x)
    (fun U r => Hat.P (line m j r) (speed m j) n y U)
  refine Eq.trans ?_ (h.trans ?_)
  · unfold block Hat.major
    congr 1
    simp only [wt_eq,Hat.hat,ite_mul,zero_mul]
    refine sum_congr rfl fun S _ => ?_
    exact same_if Iff.rfl
  · refine sum_congr rfl fun t _ => ?_
    rw [wright,bundle_eq]
    apply congrArg (wleft i j a m t n x * ·)
    refine sum_congr rfl fun S _ => ?_
    simp only [tr_eq]
    rfl

end DswMarks
end
end

/-! ## Convergence -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatUnsignedAverage in goldbach-proofs. -/
open scoped Classical
open Finset Filter
noncomputable section
namespace DswMarks

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open Conjectures.Goldbach.DswCubic.Prop26Bridge
open DswCubicOT.WeightedBox MinimalCell
open HatBox

variable {i j m : ℕ}

lemma cut_wide (h : Territory i j) (hm : 0 < m) :
    let H := HatDensity.H m (mesh j)
    ((j:ℝ)+1)/7200 + (H+H) < 1/2 ∧ (∀ r, line m j r ≤ H) := by
  let H := HatDensity.H m (mesh j)
  have hx := low_pos (h.j2.trans (by decide : 2954 ≤ 3272))
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  constructor
  · have hh : H < low j / 4 := by
      change low j / (2*(3+1/(m:ℝ))) < _
      exact div_lt_div_of_pos_left hx (by norm_num) (by linarith [show 0 < 1/(m:ℝ) by positivity])
    linarith only [hh,low_fit (h.j2.trans (by decide : 2954 ≤ 3272))]
  · intro r
    have hr : (r.val:ℝ)+1 ≤ m := by exact_mod_cast r.isLt
    exact (mul_le_mul_of_nonneg_right hr (h.scale hm).1.le).trans_eq (mul_div_cancel₀ _ hm'.ne')

lemma total_convergence {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (h : Territory i j) (hm : 0 < m) (a b : ℕ) :
    VanishesUniformly (F:=F) (fun κ n s h =>
      ∑ t, (empRaw κ n s h (wright j b m t n) (wleft i j a m t n) -
        modelMeasure κ n (wright j b m t n) * modelMeasure κ n (wleft i j a m t n))) := by
  have hp : 3 ≤ ringChar F := by
    have hp2 := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at heq
      simpa using heq
    omega
  have hq3 : 3 ≤ Fintype.card F := by
    have hdvd : ringChar F ∣ Fintype.card F := by
      have hord : addOrderOf (1 : F) = ringChar F := CharP.eq F (CharP.addOrderOf_one F) inferInstance
      rw [← hord]
      exact addOrderOf_dvd_card
    exact hp.trans (Nat.le_of_dvd Fintype.card_pos hdvd)


  let H := HatDensity.H m (mesh j)
  let R := ((j:ℝ)+1)/7200 + (H+H)
  have hg := (h.scale hm).1
  have hH : 0 < H := by
    have hc := low_pos (h.j2.trans (by decide : 2954 ≤ 3272))
    change 0 < low j / (2*(3+1/(m:ℝ)))
    positivity
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨hR',hht⟩ := cut_wide h hm
  exact vanishSum (fun t κ n (s : Fˣ) h =>
      empRaw κ n s h (wright j b m t n) (wleft i j a m t n) -
      modelMeasure κ n (wright j b m t n) * modelMeasure κ n (wleft i j a m t n))
    (fun t => vanishBundle hq3 hR hR' (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (wright j b m t) (wleft i j a m t)
      (fun n => bundle_high n _ _ _ _ _ (wt_sup j b (HatDensity.cut j) n)
        (probe_sup (hht t.1) (speed m j) n) (probe_sup (hht t.2) (speed m j) n))
      (fun n => bundle_bd _ _ _ (wt_bd j b (HatDensity.cut j) n)
        (probe_bd _ (speed m j) hg n) (probe_bd _ (speed m j) hg n))
      (bound_left i j a m t)) univ

end DswMarks
end
end

/-! ## Mean -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatUnsignedAverage in goldbach-proofs. -/
open scoped Classical
open Finset Filter
noncomputable section
namespace DswMarks

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open Conjectures.Goldbach.DswCubic.Prop26Bridge
open DswCubicOT.WeightedBox MinimalCell
open HatBox

variable {i j m : ℕ}

theorem average_le (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (ht : Territory i j) (hm : 0 < m) (a b : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in atTop, ∀ (s : Fˣ) (h : Polynomial F), Hat.good n s h →
        avg i j a b m κ n s h ≤ both i j a b m κ n + ε := by
  have hp : 3 ≤ ringChar F := by
    have hp2 := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at heq
      simpa using heq
    omega

  let f := wright j b m
  let g := wleft i j a m
  let major := block i j a b m
  have he (n : ℕ) (x y : Multiset ℕ) :
      major n x y = ∑ t, g t n x * f t n y := block_eq i j a b m n x y
  have hv := total_convergence h2 ht hm a b
  intro ε hε
  obtain ⟨k,hk,hv'⟩ := hv ε hε
  refine ⟨k,hk, fun κ hk0 hk' => ?_⟩
  filter_upwards [hv' κ hk0 hk'] with n hn s h hh
  have hjt (z : Fin m × Fin m → Multiset ℕ → Multiset ℕ → ℝ) :
      Hat.joint κ n s h (fun x y => ∑ t, z t x y) = ∑ t, Hat.joint κ n s h (z t) := by
    dsimp only [Hat.joint]
    rw [← Finset.mul_sum,Finset.sum_comm (s := univ) (t := univ) (f := fun t x => _)]
    apply congrArg
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> simp only [*,Finset.sum_const_zero]
  have hj₁ : Hat.joint κ n s h (major n) =
      ∑ t, empRaw κ n s⁻¹ (-Polynomial.C ((s:F)⁻¹)*h) (f t n) (g t n) := by
    rw [show major n = _ from funext (fun x => funext (he n x))]
    rw [hjt (fun t x y => g t n x * f t n y)]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact empRaw_inverse hp κ n s h (g t n) (f t n) hh
  have hj₂ : Hat.joint κ n s h (fun x y => major n y x) =
      ∑ t, empRaw κ n s h (f t n) (g t n) := by
    simp only [he,mul_comm (g _ n _)]
    exact hjt (fun t x y => f t n x * g t n y)
  have hms (z : Fin m × Fin m → Multiset ℕ → ℝ) :
      Hat.model κ n (fun x => ∑ t, z t x) = ∑ t, Hat.model κ n (z t) := by
    dsimp only [Hat.model]
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hmc (z : Multiset ℕ → ℝ) (c : ℝ) :
      Hat.model κ n (fun x => c * z x) = c * Hat.model κ n z := by
    dsimp only [Hat.model]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hmd : both i j a b m κ n = ∑ t, modelMeasure κ n (f t n) * modelMeasure κ n (g t n) := by
    have hi' (x : Multiset ℕ) : Hat.model κ n (major n x) =
        ∑ t, Hat.model κ n (f t n) * g t n x := by
      rw [show major n x = _ from funext (he n x),hms (fun t y => g t n x * f t n y)]
      exact Finset.sum_congr rfl fun t _ => (hmc (f t n) (g t n x)).trans (mul_comm _ _)
    change Hat.model κ n (fun x => Hat.model κ n (major n x)) = _
    simp only [hi']
    rw [hms (fun t x => Hat.model κ n (f t n) * g t n x)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hd (z : Multiset ℕ → ℝ) : Hat.model κ n z = modelMeasure κ n z := model_bridge κ n z
    rw [hmc,hd,hd]
  have h₁ := (abs_le.mp (hn s h hh)).2
  have h₂ := (abs_le.mp (hn s⁻¹ (-Polynomial.C ((s:F)⁻¹)*h) (good_inverse s h hh))).2
  rw [Finset.sum_sub_distrib] at h₁ h₂
  change (Hat.joint κ n s h (major n) + Hat.joint κ n s h (fun x y => major n y x))/2 ≤ _
  change ∑ t, empRaw κ n s h (f t n) (g t n) - ∑ t, modelMeasure κ n (f t n) * modelMeasure κ n (g t n) ≤ ε at h₁
  change ∑ t, empRaw κ n s⁻¹ (-Polynomial.C ((s:F)⁻¹)*h) (f t n) (g t n) -
    ∑ t, modelMeasure κ n (f t n) * modelMeasure κ n (g t n) ≤ ε at h₂
  rw [hj₁,hj₂,hmd]
  linarith only [h₁,h₂]

end DswMarks
end
end

/-! ## HatUp -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer and SpectralBuchstabEnvelope in goldbach-proofs. -/
open scoped Classical
open Finset Filter Buch MCellEnv
open scoped Polynomial
noncomputable section
namespace DswPrime

private lemma left_if {p : Prop} {d : Decidable p} {x y : ℝ}
    (h : p) : x = @ite ℝ p d x y := by
  exact (ite_eq_left h).symm

private lemma right_if {p : Prop} {d : Decidable p} {x y : ℝ}
    (h : ¬p) : y = @ite ℝ p d x y := by
  exact (ite_eq_right h).symm


def mass (n : ℕ) (X : Multiset ℕ) (S : Finset ↥(labels X)) := ∑ x ∈ S, wt n X x

lemma Z_eq (n k v : ℕ) (hk : k < 3420) :
    Z n (box k) (hat k v) = Hat.plain k v 0 n := by
  funext X
  dsimp only [Z, Hat.plain]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hlo : ∀ x ∈ S, (0:ℝ) ≤ (x.1.1:ℝ)/n := fun _ _ => by positivity
  by_cases ht : mass n X S ∈ box k
  · have hu : ((k:ℝ)+1)/7200 < 1/2 := by
      have hk' : (k:ℝ) < 3420 := by exact_mod_cast hk
      linarith only [hk']
    have he : mass n X S ≠ 1/2 := ne_of_lt (ht.2.trans hu)
    have ht' : (∀ x ∈ S, (0:ℝ) ≤ (x.1.1:ℝ)/n) ∧ Hat.mass n X S ∈ Hat.box k := ⟨hlo, ht⟩
    dsimp only [mass] at ht he
    rw [ite_eq_left ht, ite_eq_right he, one_mul]
    exact left_if ht'
  · have ht' : ¬ ((∀ x ∈ S, (0:ℝ) ≤ (x.1.1:ℝ)/n) ∧ Hat.mass n X S ∈ Hat.box k) :=
      fun ha => ht ha.2
    dsimp only [mass] at ht
    rw [ite_eq_right ht]
    exact right_if ht'

lemma major_price (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (fine : Bool) (i j : ℕ) (h : DswMarks.Territory i j) (a b : ℕ)
    {m : ℕ} (hm : 10000 ≤ m) :
    Up (F:=F) (pair i j (hat i a) (hat j b)) (DswMarks.price fine i j) := by
  intro ε hε
  have hm' : 0 < m := by omega
  obtain ⟨k,hk,ht⟩ := DswMarks.transfer F h2 h hm' a b (ε/2) (half_pos hε)
  obtain ⟨l,hl,ha⟩ := DswMarks.average_le F h2 h hm' a b (ε/2) (half_pos hε)
  refine ⟨min k l,lt_min hk hl,fun κ hκ hle => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hle
  filter_upwards [ht κ hκ h₁,ha κ hκ h₂,eventually_ge_atTop (7200000000000:ℕ)]
    with n htn han hn s H hh
  obtain ⟨_,hji,hi,_⟩ := h.valid
  rw [pair,Z_eq n i a hi,Z_eq n j b (hji.trans_lt hi)]
  refine (htn s H hh).trans ?_
  linarith only [han s H hh,DswMarks.model_price h hm hn a b fine κ]

theorem hat_up (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (fine : Bool) (i j : ℕ) (h : DswMarks.Territory i j) (a b : ℕ) :
    Up (F:=F) (pair i j (hat i a) (hat j b)) (DswMarks.price fine i j) :=
  major_price F h2 fine i j h a b (le_refl 10000)

end DswPrime
end
end
