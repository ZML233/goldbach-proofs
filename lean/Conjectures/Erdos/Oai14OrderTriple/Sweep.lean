import Conjectures.Erdos.Oai14OrderTriple.JetTile
import Conjectures.Erdos.Oai14OrderTriple.Transport
import Conjectures.Erdos.Oai14Beal.BosePart03
import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.ConePart03
import Conjectures.Erdos.Oai14Beal.CyclicPart01
import Conjectures.Erdos.Oai14Beal.GaussPart02
import Conjectures.Erdos.Oai14Beal.PowerPricePart01
import Conjectures.Erdos.Oai14Beal.ProfilePart04
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Erdos.Oai14Beal.SensorPart02
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithGauge2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Modular
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith

/-
SPDX-License-Identifier: Apache-2.0
The cost of coordinate tests on independent panels separates exactly.
-/
noncomputable section
namespace OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {P Q : J → Panel K q I} {x : W.Val (fun _ => Points P)} {y : W.Val (fun _ => Points Q)}
variable {M : Matrix A J (𝓞 K)} {d : A → ℝ} {c : 𝓞 K}

def Panel.inspect (p : Panel K q I) (m : ℕ) (u H : ℝ) : Test K p.env :=
  p.watch + inspectAt p.typed m u H

lemma inspect_iff {p : Panel K q I} {z : W.Val (fun _ => p.X)} :
    W.Sees ((p.inspect m t H).read Z) z ↔ W.Sees ((p.prior m H).read Z) z ∧
      W.At (up t) (fun i w => p.out (z i w)) := by
  rw [Panel.inspect,inspectAt,Panel.prior]
  simp only [Test.read_add,World.sees_sup,literal_read,World.sees_tap]
  exact ⟨fun ⟨h,⟨_,ha⟩,hb⟩ => ⟨⟨h,hb⟩,ha⟩,fun ⟨⟨h,hb⟩,ha⟩ => ⟨h,⟨h.assigns,ha⟩,hb⟩⟩

omit [NumberField K] in
lemma form_one (i : J) (x : J → Fin q → 𝓞 K) :
    form ((1 : Matrix J J (𝓞 K)) i) x = x i := by
  simp [form,Matrix.one_apply,ite_smul]

lemma survey_id (P : J → Panel K q I) (d : J → ℝ) :
    (survey P m H 1 d).read Z =
      gather (fun i => ((P i).inspect m (d i) H).read Z) := by
  refine Read.ext fun W x _ => ?_
  rw [survey_iff]
  refine Iff.trans ?_ (sees_gather (P:=fun i => ((P i).inspect m (d i) H).read Z)).symm
  simp only [inspect_iff,Sampled,form_one,sample,forall_and]

lemma split_price (pr : Profiles) {C : TestPrice K} (hc : C.At v κ) (P : J → Panel K q I) (d : J → ℝ) :
    C.cost (survey P m H 1 d) = ∑ i, C.cost ((P i).inspect m (d i) H) := by
  refine TestPrice.transferEq hc (fun C => C.cost (survey P m H 1 d))
    (fun C => ∑ i, C.cost ((P i).inspect m (d i) H))
    (.cost _) (.sum _ fun _ _ => .cost _) ?_
  intro Z
  let _ := pr.laws Z
  rw [← Asymptotic.const_inj (u:=Z.U),Z.const_testPrice,survey_id,map_sum]
  simp only [Z.const_testPrice]
  exact cost_gather _

end OrderTriple.Hall
end

/-
SPDX-License-Identifier: Apache-2.0
Centering by a second independent copy. The flip identity is from Oai14Beal.SectorTapPart01.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
variable {X : Type}
section Moment
variable [Fintype X]

private theorem flip_pair (f g : X → ℂ) (e : X ≃ X)
    (hf : ∀ x, f (e x) = f x) (hg : ∀ x, g (e x) = -g x) :
    (𝔼 x, ‖g x + f x‖^2) = (𝔼 x, ‖g x‖^2) + 𝔼 x, ‖f x‖^2 := by
  simp_rw [add_comm (g _) (f _)]
  rw [add_comm]
  have h : (𝔼 x, ‖f x - g x‖^2) = (𝔼 x, ‖f x + g x‖^2) :=
    Fintype.expect_equiv e _ _ fun x => by rw [hf, hg, sub_eq_add_neg]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  nth_rw 2 [← h]
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib, Finset.mul_expect]
  exact Finset.expect_congr rfl fun x _ => parallelogram_law_with_norm ℝ (f x) (g x)

omit [Fintype A] in
private theorem flip_sum (f : X → A → ℂ)
    (hf : ∀ a, ∃ e : X ≃ X, (∀ x, f (e x) a = -f x a) ∧
      (∀ x b, b ≠ a → f (e x) b = f x b)) (s : Finset A) :
    (𝔼 x, ‖∑ a ∈ s, f x a‖^2) = ∑ a ∈ s, 𝔼 x, ‖f x a‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨e,he,h⟩ := hf a
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact flip_pair _ _ e (fun x => Finset.sum_congr rfl fun b hb =>
      h x b (ne_of_mem_of_not_mem hb ha)) he


end Moment

variable {Y : J → Type}
def swapOne (j : J) (x : (∀ k, Y k) × (∀ k, Y k)) :=
  ((fun k => if k=j then x.2 k else x.1 k), fun k => if k=j then x.1 k else x.2 k)

def flipOne (j : J) : ((∀ k, Y k) × (∀ k, Y k)) ≃ ((∀ k, Y k) × (∀ k, Y k)) :=
  (show Function.Involutive (swapOne (Y:=Y) j) from by
    intro x
    ext k <;> by_cases h : k=j <;> simp [swapOne,h]).toPerm

lemma center [Fintype (∀ k, Y k)] [Nonempty (∀ k, Y k)] (f : ∀ j, Y j → ℂ)
    (g : J → ℝ) (hb : ∀ j x y, ‖f j x - f j y‖^2 ≤ g j) :
    ∃ c : ℂ, (𝔼 x : ∀ k, Y k, ‖(∑ j, f j (x j)) - c‖^2) ≤ ∑ j, g j := by
  let a (x : (∀ k, Y k) × (∀ k, Y k)) (j : J) := f j (x.1 j) - f j (x.2 j)
  have ha : (𝔼 x, ‖∑ j, a x j‖^2) ≤ ∑ j, g j := by
    rw [flip_sum a]
    · exact sum_le_sum fun j _ => expect_le univ_nonempty fun _ _ => hb j _ _
    intro j
    refine ⟨flipOne j,fun x => ?_,fun x k h => ?_⟩
    · change a (swapOne j x) j = _
      simp [a,swapOne]
    · change a (swapOne j x) k = _
      simp [a,swapOne,h]
  rw [← univ_product_univ,expect_product] at ha
  obtain ⟨x,_,hx⟩ := exists_le_of_expect_le univ_nonempty ha
  refine ⟨∑ j, f j (x j),?_⟩
  refine le_trans (expect_le_expect fun y _ => le_of_eq ?_) hx
  dsimp [a]
  rw [sum_sub_distrib,norm_sub_rev]

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Variance of a projected tensor row without a factor for the number of packets.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
def column (P : J → Panel K q I) (i : Fin q) (x : Points P) (a : J) :=
  (P a).out (x a) i
def row (P : J → Panel K q I) (B : Matrix J J (𝓞 K)) (i : Fin q) (j : J)
    (x : Points P) : 𝓞 K := (B *ᵥ column P i x) j

omit [NumberField K] in
lemma row_eq (x : Points P) : row P B i j x = form (B j) (sample P x) i := by
  simp [row,column,Matrix.mulVec,dotProduct,form,Finset.sum_apply,sample]

def Envelope (P : J → Panel K q I) (w : J → ℝ) (d : ℝ) : Prop :=
  ∀ j x i (σ : K →+* ℂ), ‖σ ((P j).out x i)‖ ≤ exp (w j + d)

lemma moment [Fintype (Points P)] (hw : Envelope P w d) (R : Residual B h' w len)
    (i : Fin q) (j : J) (σ : K →+* ℂ) :
    ∃ c : ℂ, (𝔼 x, ‖R.value j σ (column P i x) - c‖^2) ≤ 4*exp (len σ j+d)^2 := by
  let u := fun a => (R.lo σ * B.map (fun x => σ x)) j a
  let f := fun a (x : (P a).X) => u a * σ ((P a).out x i)
  let g := fun a => 4*exp (2*d)*(‖u a‖^2*exp (2*w a))
  have hf (a) (x y : (P a).X) : ‖f a x - f a y‖^2 ≤ g a := by
    dsimp [f,g]
    rw [← mul_sub,norm_mul]
    have h₁ := (norm_sub_le (σ ((P a).out x i : 𝓞 K)) (σ ((P a).out y i : 𝓞 K))).trans
      (add_le_add (hw a x i σ) (hw a y i σ))
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)) _) ?_
    rw [exp_add,two_mul,two_mul,exp_add,exp_add]
    ring_nf
    exact le_rfl
  obtain ⟨c,hc⟩ := center f g hf
  refine ⟨c,?_⟩
  simp_rw [Residual.value_eq_sum]
  refine hc.trans ?_
  unfold g
  rw [← mul_sum]
  have hs : ∑ a, ‖u a‖^2*exp (2*w a) ≤ exp (2*len σ j) := R.norm_sq σ j
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by
    rw [← exp_nat_mul,Nat.cast_ofNat,mul_add,exp_add]; ring)

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Coding the translated projected residual after division by the known initial segment.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
variable {X Y : Type}
lemma noise_moment [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {f : X → ℂ} {g : Y → ℂ} {A : ℝ} (hm : 0 < m)
    (hf : (𝔼 x, ‖f x‖^2) ≤ 4*exp A^2)
    (hg : ∀ y, ‖g y‖ ≤ exp (A-log m)) :
    (𝔼 z : X × Y, ‖f z.1 / (m:ℂ) + g z.2‖^2) ≤ exp (A-log m+3)^2 := by
  have hp : (0:ℝ) < m := by positivity
  have h₀ : (𝔼 x, ‖f x/(m:ℂ)‖^2) ≤ 4*exp (A-log m)^2 := by
    simp_rw [norm_div,Complex.norm_natCast,div_pow]
    rw [← expect_div,exp_sub,exp_log hp,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hf (by positivity)
  have h₁ : (𝔼 z : X × Y, ‖f z.1/(m:ℂ) + g z.2‖^2) ≤
      2*(𝔼 x, ‖f x/(m:ℂ)‖^2) + 2*exp (A-log m)^2 := by
    rw [← univ_product_univ,expect_product,← expect_const (univ_nonempty (α:=X)) (2*exp (A-log m)^2),
      mul_expect,← expect_add_distrib]
    refine expect_le_expect fun x _ => expect_le univ_nonempty fun y _ => ?_
    refine le_trans (pow_le_pow_left₀ (by positivity) ((norm_add_le _ _).trans
      (add_le_add le_rfl (hg y))) 2) ?_
    nlinarith [sq_nonneg (‖f x/(m:ℂ)‖ - exp (A-log m))]
  have h₂ : 4 ≤ exp 3 := by linarith only [add_one_le_exp 3]
  rw [exp_add,mul_pow]
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₂ 2)
    (sq_nonneg (exp (A-log m)))
  linarith only [h₀,h₁,h₃,sq_nonneg (exp (A-log m))]

def transmitted (m : ℕ) (P : J → Panel K q I) (R : Residual B h' w len) (i : Fin q)
    (j : J) (c : (K →+* ℂ) → ℂ) (g : Y → 𝓞 K) (σ : K →+* ℂ)
    (z : Points P × Y) :=
  (R.value j σ (column P i z.1) - c σ)/(m:ℂ) + σ (g z.2)

def encode (z : ℂ) := ⌊z.re+z.im⌋

lemma noise [Fintype (Points P)] [Fintype Y] [Nonempty Y] (hm : 0 < m)
    (hw : Envelope P w d) (R : Residual B h' w len)
    (g : Y → 𝓞 K) (hg : ∀ y (σ : K →+* ℂ), ‖σ (g y)‖ ≤ exp (len σ j+d-log m)) :
    ∃ c, ∀ σ, (𝔼 z, ‖transmitted m P R i j c g σ z‖^2) ≤ exp (len σ j+d-log m+3)^2 := by
  choose c hc using moment hw R i j
  exact ⟨c,fun σ => noise_moment (X:=Points P) (Y:=Y) (A:=len σ j+d) (f:=fun x => R.value j σ (column P i x) - c σ) (g:=fun y => σ (g y)) hm (hc σ) (fun y => hg y σ)⟩

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Lattice separation after division by the initial segment. The norm argument adapts Oai14Beal.SectorTapPart01.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
private theorem lattice {x : 𝓞 K} (hx : ∀ σ : K →+* ℂ, |(σ x).re + (σ x).im| < 1) :
    x = 0 := by
  by_contra hn
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm hn
  have hp := abs_lt.mp (hx σ)
  have hn := abs_lt.mp (hx ((starRingEnd ℂ).comp σ))
  simp only [RingHom.comp_apply, Complex.conj_re, Complex.conj_im] at hn
  refine (hσ.trans (Complex.norm_le_abs_re_add_abs_im _)).not_gt ?_
  rw [abs_eq_max_neg, abs_eq_max_neg, max_add, add_max, add_max, max_lt_iff, max_lt_iff,
    max_lt_iff]
  exact ⟨⟨hp.2,hn.2⟩,⟨by linarith, by linarith⟩⟩


lemma resolve {x y a b : 𝓞 K} (hm : 0 < m) (h : modO m x = modO m y)
    (he : ∀ σ : K →+* ℂ,
      |(σ (x-y : 𝓞 K) / (m:ℂ) + σ (a-b : 𝓞 K)).re +
        (σ (x-y : 𝓞 K) / (m:ℂ) + σ (a-b : 𝓞 K)).im| < 1) :
    x + (m:𝓞 K)*a = y + (m:𝓞 K)*b := by
  obtain ⟨z,hz⟩ := modO_eq_zero.mp (show modO m (x-y) = 0 by rw [map_sub,h,sub_self])
  have h₀ : z+(a-b) = 0 := by
    apply lattice
    intro σ
    have hσ := he σ
    rw [hz] at hσ
    have ht : σ (↑m * z : 𝓞 K) / (m:ℂ) = σ z := by
      simp only [map_mul,map_natCast]
      have : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp
    rw [ht] at hσ
    simpa using hσ
  rw [← sub_eq_zero,add_sub_add_comm,hz,← mul_sub,← mul_add,h₀,mul_zero]

lemma value_diff (R : Residual B h' w len) (σ : K →+* ℂ) (x y : Points P)
    (h : ∀ a, R.rank a < R.rank j → h' j ≤ h' a → row P B i a x = row P B i a y) :
    R.value j σ (column P i x) - R.value j σ (column P i y) =
      σ (row P B i j x - row P B i j y : 𝓞 K) := by
  rw [Residual.value,Residual.value,← sum_sub_distrib,sum_eq_single j]
  · simp [R.diag,row]
  · intro a _ ha
    by_cases ht : R.lo σ j a = 0
    · simp [ht]
    obtain ⟨h₁,h₂⟩ := (R.tri σ j a ht).resolve_left ha.symm
    have he := h a h₁ h₂
    unfold row at he
    rw [he,sub_self]
  · simp

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Reading a translate from rounded residuals together with the previous rows.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
variable {Y : Type} {R : Residual B h' w len} {c : (K →+* ℂ) → ℂ} {g : Y → 𝓞 K}
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

def Prior (W : World L) (R : Residual B h' w len) (m : ℕ) (P : J → Panel K q I)
    (i : Fin q) (j : J) (t : ℝ) (x : W.Val (fun _ => Points P)) :=
  W.At (up t) (fun k v => row P B i j (x k v)) ∧
  W.At (up (h' j)) (fun k v => modO m (row P B i j (x k v))) ∧
  ∀ a, R.rank a < R.rank j → h' j ≤ h' a →
    W.At (up (h' j)) (fun k v => row P B i a (x k v))

def translated (P : J → Panel K q I) (B : Matrix J J (𝓞 K)) (i : Fin q) (j : J)
    (m : ℕ) (g : Y → 𝓞 K) (z : Points P × Y) :=
  row P B i j z.1 + (m:𝓞 K) * g z.2

lemma recover_row (hm : 0 < m) {z : W.Val (fun _ => Points P × Y)}
    (hp : Prior W R m P i j t (fun k v => (z k v).1))
    (hc : ∀ σ, W.At (up (h' j)) (fun k v => encode (transmitted m P R i j c g σ (z k v)))) :
    W.At (up (h' j)) (fun k v => translated P B i j m g (z k v)) := by
  have hc' : W.At (up (h' j)) (fun k v σ =>
      encode (transmitted m P R i j c g σ (z k v))) := World.at_pi.mpr hc
  have ha : W.At (up (h' j)) (fun k v (a : {a // R.rank a < R.rank j ∧ h' j ≤ h' a}) =>
      row P B i a.val (z k v).1) :=
    World.at_pi.mpr fun a => hp.2.2 _ a.property.1 a.property.2
  refine (hp.2.1.pair (ha.pair hc')).of_factors (.of_forall fun k v w he => ?_)
  obtain ⟨he,ha,hc⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  apply resolve hm he
  intro σ
  have hv := value_diff (j:=j) (i:=i) R σ (z k v).1 (z k w).1
    (fun a h h' => congrFun ha ⟨a,h,h'⟩)
  have hd := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hc σ)
  rw [← hv]
  unfold transmitted at hd
  rw [← sub_add_sub_comm,← Complex.sub_re,← Complex.sub_im] at hd
  rw [add_sub_add_comm,← sub_div,sub_sub_sub_cancel_right,← map_sub,← map_sub] at hd
  exact hd

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Comparison of row taps with the integer codes on the product context.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
variable {Y : Type} {R : Residual B h' w len} {c : (K →+* ℂ) → ℂ} {g : Y → 𝓞 K}
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable [Finite Y] [Nonempty Y] {A₀ : Env Y}
variable {E : Bill L (floorEnv P)}

def Reached (E : Bill L (floorEnv P)) (R : Residual B h' w len) (m : ℕ)
    (i : Fin q) (j : J) (t : ℝ) :=
  ∀ (W : World L) (x : W.Val (fun _ => Points P)), W.Sees E x → Prior W R m P i j t x

def cipher (L : Series u) (A₀ : Env Y) (m : ℕ) (P : J → Panel K q I)
    (R : Residual B h' w len) (i : Fin q) (j : J) (c : (K →+* ℂ) → ℂ)
    (g : Y → 𝓞 K) (t : ℝ) : Bill L ((floorEnv P).prod A₀) :=
  univ.sup fun σ => Read.tap (up t) (fun _ z => encode (transmitted m P R i j c g σ z))

def pairUp (E : Bill L (floorEnv P)) (A₀ : Env Y) (t : ℝ) :=
  Read.prod E (heat L A₀ t)

def plusTap (L : Series u) (A₀ : Env Y) (P : J → Panel K q I) (B : Matrix J J (𝓞 K))
    (i : Fin q) (j : J) (m : ℕ) (g : Y → 𝓞 K) (h : ℝ) :
    Bill L ((floorEnv P).prod A₀) :=
  Read.tap (up h) (fun _ => translated P B i j m g)

lemma Reached.right (hp : Reached E R m i j t) (hm : 0 < m) :
    plusTap L A₀ P B i j m g (h' j) ≤
      pairUp E A₀ t ⊔ cipher L A₀ m P R i j c g (h' j) := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hx,hc⟩ := World.sees_sup.mp hz
  have hx' := (World.sees_left.mp (World.sees_sup.mp hx).1).2
  refine World.sees_tap.mpr ⟨hz.assigns,recover_row (g:=g) (c:=c) hm (hp W _ hx') ?_⟩
  intro σ
  exact (World.sees_tap.mp ((World.sees_finset_sup.mp hc).2 σ (mem_univ _))).2

lemma Reached.left (hp : Reached E R m i j t) (ht : t ≤ h' j) :
    cipher L A₀ m P R i j c g t ≤ pairUp E A₀ t := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hx,hy⟩ := World.sees_sup.mp hz
  have hp' := hp W _ (World.sees_left.mp hx).2
  have hy' := (World.sees_tap.mp (World.sees_right.mp hy).2).2
  have hr : W.At (up t) (fun k v (a : {a // R.rank a < R.rank j ∧ h' j ≤ h' a}) =>
      row P B i a.val (z k v).1) := World.at_pi.mpr fun a =>
    (hp'.2.2 _ a.property.1 a.property.2).cool (fun _ => by simpa using ht)
  refine World.sees_finset_sup.mpr ⟨hz.assigns,fun σ _ =>
    World.sees_tap.mpr ⟨hz.assigns,?_⟩⟩
  refine (hp'.1.pair (hr.pair hy')).of_factors (.of_forall fun k v w he => ?_)
  obtain ⟨he,hr,hy⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  have hv := value_diff (j:=j) (i:=i) R σ (z k v).1 (z k w).1
    (fun a h h' => congrFun hr ⟨a,h,h'⟩)
  rw [he,sub_self] at hv
  have hh := sub_eq_zero.mp (hv.trans (by simp))
  change (z k v).2 = (z k w).2 at hy
  unfold transmitted
  rw [hh,hy]

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
An entropy bound for increasing the depth of a translated row.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
variable {Y : Type} {R : Residual B h' w len} {c : (K →+* ℂ) → ℂ} {g : Y → 𝓞 K}
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable [Finite Y] [Nonempty Y] {A₀ : Env Y}
variable {E : Bill L (floorEnv P)}

def price (I : Sector) (m : ℕ) (f : (K →+* ℂ) → ℝ) (d t h : ℝ) :=
  I.mass*(h-t)*((∑ σ, f σ) + finrank ℚ K * (d-log m+10))

lemma cipher_bound (L : Series u) (hg : A₀.Typed I g) (hm : 0 < m)
    (hw : Envelope P w d) (R : Residual B h' w len)
    (hb : ∀ y (σ : K →+* ℂ), ‖σ (g y)‖ ≤ exp (len σ j+d-log m))
    (hl : ∀ σ, log m ≤ len σ j+d) (ht : t ≤ h' j) (i : Fin q) :
    ∃ c, (cipher L A₀ m P R i j c g (h' j)).Bound (cipher L A₀ m P R i j c g t)
      (Asymptotic.const u (price I m (fun σ => len σ j) d t (h' j))) := by
  let _ := Fintype.ofFinite (Points P)
  let _ := Fintype.ofFinite Y
  obtain ⟨c,hc⟩ := noise (i:=i) hm hw R g hb
  refine ⟨c,?_⟩
  have eq : price I m (fun σ => len σ j) d t (h' j) =
      ∑ σ, I.mass*(h' j-t)*(len σ j+d-log m+3+7) := by
    rw [price,← mul_sum]
    simp_rw [show ∀ a : ℝ, a+d-log m+3+7 = a+(d-log m+10) by intro a; ring]
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Embeddings.card]
  rw [eq,map_sum]
  apply Read.bound_finset_sup
  intro σ _
  have hy : ((floorEnv P).prod A₀).Typed I (transmitted m P R i j c g σ) := by
    intro x y h
    have he := sample_typed P h.1
    have he' : column P i x.1 = column P i y.1 :=
      funext fun a => congrFun (congrFun he a) i
    unfold transmitted
    rw [he',hg h.2]
  exact tap_floor_bound L ht (by linarith only [hl σ]) _ hy (hc σ)

lemma translated_cost (hp : Reached E R m i j t) (hg : A₀.Typed I g) (hm : 0 < m)
    (hw : Envelope P w d) (hb : ∀ y (σ : K →+* ℂ), ‖σ (g y)‖ ≤ exp (len σ j+d-log m))
    (hl : ∀ σ, log m ≤ len σ j+d) (ht : t ≤ h' j) :
    (pairUp E A₀ t ⊔ plusTap L A₀ P B i j m g (h' j)).cost ≤
      E.cost + (heat L A₀ t).cost +
        Asymptotic.const u (price I m (fun σ => len σ j) d t (h' j)) := by
  obtain ⟨c,hc⟩ := cipher_bound L hg hm hw R hb hl ht i
  have hv := (hc.sup_left (pairUp E A₀ t)).mono (sup_le le_sup_left (hp.right hm))
    (sup_le le_rfl (hp.left ht))
  rw [← Read.cost_prod]
  exact hv.cost

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Subtract readings on the independent fresh factor from the entropy bound.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
variable {Y : Type} {R : Residual B h' w len} {c : (K →+* ℂ) → ℂ} {g : Y → 𝓞 K}
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable [Finite Y] [Nonempty Y] {A₀ : Env Y}
variable {E : Bill L (floorEnv P)}

def watch (E : Bill L (floorEnv P)) (B : Matrix J J (𝓞 K)) (i : Fin q) (j : J) (h : ℝ) :=
  E ⊔ Read.tap (up h) (fun _ => row P B i j)

def Pays (E : Bill L (floorEnv P)) (A₀ : Env Y) (B : Matrix J J (𝓞 K)) (i : Fin q)
    (j : J) (m : ℕ) (g : Y → 𝓞 K) (t h : ℝ) (T : Bill L A₀) :=
  ∀ (W : World L) (x : W.Val (fun _ => Points P)) (y : W.Val (fun _ => Y)),
    W.Sees E x → W.Assigns (fun _ => A₀) y → W.At (up t) y →
    W.At (up h) (fun k v => row P B i j (x k v) + (m:𝓞 K)*g (y k v)) →
    (W.shift (-up t)).Sees T y

omit [NumberField K] in
lemma Pays.saving {T : Bill L A₀} (hs : Pays E A₀ B i j m g t h T) (ht : 0 ≤ t) :
    (watch E B i j h).cost + (T.cost + (heat L A₀ t).cost) ≤
      (pairUp E A₀ t ⊔ plusTap L A₀ P B i j m g h).cost := by
  have he : T.cost + (heat L A₀ t).cost = (T.raise t).cost := (Read.cost_raise _ ht).symm
  rw [he]
  refine Read.cost_decouple ?_ (heat L A₀ h) ?_
  · refine Read.le_iff.mpr fun W z hz => ?_
    obtain ⟨⟨hx,hy⟩,h₀⟩ := (World.sees_sup.mp hz).imp_left World.sees_sup.mp
    obtain ⟨haz,hy'⟩ := World.sees_right.mp hy
    obtain ⟨ha,hy''⟩ := World.sees_tap.mp hy'
    exact World.sees_right.mpr ⟨haz,(World.sees_raise ht).mpr
      (hs W _ _ (World.sees_left.mp hx).2 ha hy'' (World.sees_tap.mp h₀).2)⟩
  · refine Read.le_iff.mpr fun W z hz => ?_
    obtain ⟨h₀,hy⟩ := World.sees_sup.mp hz
    obtain ⟨hb,hc⟩ := World.sees_sup.mp h₀
    obtain ⟨ha,hx⟩ := World.sees_left.mp (World.sees_sup.mp hb).1
    have hn := (World.sees_tap.mp (World.sees_right.mp hy).2).2
    refine World.sees_left.mpr ⟨ha,World.sees_sup.mpr
      ⟨hx,World.sees_tap.mpr ⟨hx.assigns,?_⟩⟩⟩
    have hu := (World.sees_tap.mp hc).2.map₂ hn (fun _ b a => b - (m:𝓞 K)*g a)
    simpa [translated] using hu

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Subtract the value of any admissible list of supplies from a one-row sweep.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
variable {Y : Type} {R : Residual B h' w len} {c : (K →+* ℂ) → ℂ} {g : Y → 𝓞 K}
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable [Finite Y] [Nonempty Y] {A₀ : Env Y}
variable {E : Bill L (floorEnv P)}

def Earns (E : Bill L (floorEnv P)) (_R : Residual B h' w len) (i : Fin q) (j : J)
    (m : ℕ) (d t a : ℝ) :=
  ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (A : Env Y) (g : Y → 𝓞 K)
    (T : Bill L A), A.Typed I g ∧
    (∀ y (σ : K →+* ℂ), ‖σ (g y)‖ ≤ exp (len σ j+d-log m)) ∧
    Pays E A B i j m g t (h' j) T ∧ Asymptotic.const u (I.mass*a) ≤ T.cost

def unitCost (I : Sector) (m : ℕ) (len : (K →+* ℂ) → ℝ) (d t h a : ℝ) :=
  price I m len d t h - I.mass*a

lemma one_row (hp : Reached E R m i j t) (hm : 0 < m) (hw : Envelope P w d)
    (hl : ∀ σ, log m ≤ len σ j+d) (h₀ : 0 ≤ t) (ht : t ≤ h' j) {a : ℝ}
    (he : Earns E R i j m d t a) :
    (watch E B i j (h' j)).cost ≤ E.cost +
      Asymptotic.const u (unitCost I m (fun σ => len σ j) d t (h' j) a) := by
  obtain ⟨Y,_,_,A,g,T,hg,hb,hs,he⟩ := he
  have hc := (hs.saving h₀).trans (translated_cost hp hg hm hw hb hl ht)
  rw [unitCost,map_sub,← add_sub_assoc,le_sub_iff_add_le]
  apply le_trans (add_le_add le_rfl he)
  apply le_of_add_le_add_right (a:=(heat L A t).cost)
  simpa only [add_assoc,add_comm,add_left_comm] using hc

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Add the price bounds in increasing order of the triangular projection rank.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
variable {Y : Type} {R : Residual B h' w len} {c : (K →+* ℂ) → ℂ} {g : Y → 𝓞 K}
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable [Finite Y] [Nonempty Y] {A₀ : Env Y}
variable {E : Bill L (floorEnv P)}

variable {X : Type} [Finite X] [Nonempty X] {D : Env X} {β : Type}
lemma assemble (E : Bill L D) (r : β → ℕ) (f : β → Bill L D) (a : β → ℝ)
    (s : Finset β) (closed : ∀ i ∈ s, ∀ j, r j < r i → j ∈ s)
    (h : ∀ i (E' : Bill L D), E ≤ E' → (∀ j, r j < r i → f j ≤ E') →
      (E' ⊔ f i).cost ≤ E'.cost + Asymptotic.const u (a i)) :
    (E ⊔ s.sup f).cost ≤ E.cost + Asymptotic.const u (∑ i ∈ s, a i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp
    obtain ⟨i,hi,hm⟩ := exists_max_image s r hs
    have he (k) (hk : k ∈ s) (j) (hj : r j < r k) : j ∈ s.erase i :=
      mem_erase.mpr ⟨fun hj' => (hj.trans_le (hm k hk)).ne (congrArg r hj'),closed k hk j hj⟩
    have h₀ := ih (s.erase i) (erase_ssubset hi) (fun k hk => he k (mem_of_mem_erase hk))
    have hc := h i _ (le_sup_left (b:=(s.erase i).sup f))
      (fun j hj => le_sup_of_le_right (le_sup (f:=f) (he _ hi j hj)))
    rw [← insert_erase hi,sup_insert,sum_insert (notMem_erase _ _),map_add,
      sup_comm (f i),← sup_assoc]
    exact hc.trans ((add_le_add h₀ le_rfl).trans_eq (by ac_rfl))

def taps (P : J → Panel K q I) (B : Matrix J J (𝓞 K)) (h : J → ℝ)
    (L : Series u) (a : J × Fin q) : Bill L (floorEnv P) :=
  Read.tap (up (h a.1)) (fun _ => row P B a.2 a.1)

lemma word_read (P : J → Panel K q I) (B : Matrix J J (𝓞 K)) (h : J → ℝ) :
    (recordRows P B h).read Z = univ.sup (taps P B h Z.series) := by
  refine Read.ext fun W z hz => ?_
  rw [rows_iff hz,World.sees_finset_sup]
  simp only [Sampled,taps,World.sees_tap,mem_univ,forall_true_left,hz,true_and,Prod.forall]
  exact forall_congr' fun j => World.at_pi.trans (by simp only [row_eq])

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Prior information at each coordinate in a sweep of the mixed rows.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
variable {Y : Type} {R : Residual B h' w len} {c : (K →+* ℂ) → ℂ} {g : Y → 𝓞 K}
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable [Finite Y] [Nonempty Y] {A₀ : Env Y}
variable {E : Bill L (floorEnv P)}

variable {start : J → ℝ}
lemma row_prefix {W : World Z.series} (x : W.Val (fun _ => Points P))
    (hp : ∀ j, W.Sees (((P j).prior m H).read Z) (fun k v => x k v j)) :
    W.At (up H) (fun k v => modO m (row P B i j (x k v))) := by
  have he : W.At (up H) (fun k v a => modO m (column P i (x k v) a)) :=
    World.at_pi.mpr fun a => (prior_iff.mp (hp a)).2.map (fun _ z => z i)
  refine he.of_factors (.of_forall fun k v w eq => ?_)
  simp only [row,Matrix.mulVec,dotProduct,map_sum,map_mul]
  exact sum_congr rfl fun a _ => by rw [congrFun eq a]

def ordered (L : Series u) (P : J → Panel K q I) (R : Residual B h' w len)
    (j : J) (i : Fin q) (E : Bill L (floorEnv P)) : Prop :=
  ∀ k, R.rank k < R.rank j → taps P B h' L (k,i) ≤ E

variable {D : Bill Z.series (floorEnv P)}
lemma reached_at (hp : (survey P m H B start).read Z ≤ D)
    (ho : ordered Z.series P R j i D) (ht : h' j ≤ H) :
    Reached D R m i j (start j) := by
  intro W x hx
  obtain ⟨hp',hs⟩ := survey_iff.mp (hx.mono hp)
  refine ⟨?_,(row_prefix (i:=i) (B:=B) (j:=j) x hp').cool (fun _ => by simpa using ht),?_⟩
  · simpa only [row_eq] using (hs j).map (fun _ z => z i)
  · intro a ha he
    exact (World.sees_tap.mp (hx.mono (ho a ha))).2.cool (fun _ => by simpa using he)

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Cost of sweeping all rows when the fresh readings certify their savings.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
variable {Y : Type} {R : Residual B h' w len} {c : (K →+* ℂ) → ℂ} {g : Y → 𝓞 K}
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable [Finite Y] [Nonempty Y] {A₀ : Env Y}
variable {E : Bill L (floorEnv P)}

variable {start a : J → ℝ} {D : Bill Z.series (floorEnv P)}

def due (K : Type) [Field K] [NumberField K] (I : Sector) (q m : ℕ)
    (len : (K →+* ℂ) → J → ℝ) (d : ℝ) (start h' a : J → ℝ) :=
  q*I.mass*∑ j, ((h' j-start j)*((∑ σ, len σ j)+finrank ℚ K*(d-log m+10))-a j)

lemma due_eq (I : Sector) :
    due K I q m len d start h' a = ∑ y : J × Fin q,
      unitCost I m (fun σ => len σ y.1) d (start y.1) (h' y.1) (a y.1) := by
  rw [due,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [unitCost,price,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

structure Surveyed (Z : ScaledModel v κ) (P : J → Panel K q I) (R : Residual B h' w len)
    (m : ℕ) (H d : ℝ) (start a : J → ℝ) (D : Bill Z.series (floorEnv P)) : Prop where
  modulus : 0 < m
  prior : (survey P m H B start).read Z ≤ D
  size : Envelope P w d
  length (j : J) (σ : K →+* ℂ) : log m ≤ len σ j+d
  pos (j : J) : 0 ≤ start j
  inc (j : J) : start j ≤ h' j
  ceiling (j : J) : h' j ≤ H
  pays (j : J) (i : Fin q) (E : Bill Z.series (floorEnv P)) :
    D ≤ E → ordered Z.series P R j i E → Earns E R i j m d (start j) (a j)

lemma cost_sweep (hc : Surveyed Z P R m H d start a D) :
    (D ⊔ (recordRows P B h').read Z).cost ≤ D.cost +
      Asymptotic.const Z.U (due K I q m len d start h' a) := by
  rw [word_read,due_eq]
  apply assemble D (fun y : J × Fin q => R.rank y.1) _ _ _ (fun _ _ _ _ => mem_univ _)
  rintro ⟨j,i⟩ E he hi
  have ho : ordered Z.series P R j i E := fun k hk => hi (k,i) hk
  exact one_row (reached_at (hc.prior.trans he) ho (hc.ceiling _)) hc.modulus hc.size
    (hc.length _) (hc.pos _) (hc.inc _) (hc.pays _ _ _ he ho)

lemma cost_base (hc : Surveyed Z P R m H d start a ((survey P m H B start).read Z))
    [Z.WindowLaws] :
    Z.testPrice.cost (survey P m H B h') ≤
      Z.testPrice.cost (survey P m H B start) + due K I q m len d start h' a := by
  rw [← Asymptotic.const_le (u:=Z.U),map_add,Z.const_testPrice,Z.const_testPrice]
  refine le_trans (Read.cost_mono ?_) (cost_sweep hc)
  simp only [survey,Test.read_add]
  exact sup_le_sup_right le_sup_left _

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Zero-scale sweep bound by sending the positive frequency scale to zero.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open scoped Topology
variable {start a : J → ℝ} {R : Residual B h' w len}
lemma zero_sweep (pr : Profiles) (C : PriceSystem K) (v : FinPlace K)
    (hp : ∀ j, (P j).watch.Pure)
    (hc : ∀ κ : ℝ, 0 < κ → ∀ Z : ScaledModel v κ,
      Surveyed Z P R m H d start a ((survey P m H B start).read Z)) :
    C.C.cost (survey P m H B h') ≤
      C.C.cost (survey P m H B start) + due K I q m len d start h' a := by
  have hf := fun κ => fun hk : 0 < κ =>
    settle (v:=v) (l:=0) (r:=due K I q m len d start h' a)
      C hk (pure_survey (m:=m) (H:=H) (M:=B) (d:=h') hp)
      (pure_survey (m:=m) (H:=H) (M:=B) (d:=start) hp)
      (fun Z => let _ := pr.laws Z; by simpa using cost_base (hc κ hk Z))
  have ht := (tendsto_const_nhds (x:=C.C.cost (survey P m H B start) + due K I q m len d start h' a)
    (f:=𝓝[>] (0:ℝ))).add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const
    ((survey P m H B h').fee / v.place.weight))
  simpa using ge_of_tendsto ht (eventually_mem_nhdsWithin.mono hf)

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
A family of separately heated independent reductions.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Finset Real
variable {M : β → ℕ} [∀ r, NeZero (M r)] {d : β → ℝ} {n : ℕ} {r₀ : β}
lemma residue_cost (K : Type) [Field K] [NumberField K] (L : Series u)
    (m : ℕ) [NeZero m] {t : ℝ} (ht : 0 ≤ t) :
    (Read.tap (up t) (fun _ => id) :
      Read L (fun _ => Env.atom I (ModO K m))).cost =
      scale u I (Module.finrank ℚ K * (log m * t)) := by
  rw [Read.cost_tap_atom]
  simp only [temp_up,max_eq_left ht,Sector.width_const,ModO.card,Nat.cast_pow,log_pow,
    Asymptotic.mk_const, scale_apply]
  congr 1
  ring

abbrev Pack (K : Type) [Field K] (M : β → ℕ) := ∀ r, ModO K (M r)

def stack (K : Type) [Field K] [NumberField K] (L : Series u)
    (M : β → ℕ) [∀ r, NeZero (M r)] (d : β → ℝ) :
    Read L (fun _ => Env.atom I (Pack K M)) :=
  univ.sup fun r => Read.tap (up (d r)) (fun _ x => x r)

lemma stack_price (K : Type) [Field K] [NumberField K] (L : Series u)
    (hd : ∀ r, 0 ≤ d r) :
    (stack I K L M d).cost = scale u I (∑ r, Module.finrank ℚ K * (log (M r) * d r)) := by
  have he : Env.atom I (Pack K M) = Env.pi (fun r => Env.atom I (ModO K (M r))) := by
    exact Env.ext fun _ x y => ⟨fun h r hr => congrFun (h hr) r,
      fun h hr => funext fun r => h r hr⟩
  unfold stack
  rw [he]
  let A := fun r (_ : ι) => Env.atom I (ModO K (M r))
  let V := fun r => (Read.tap (up (d r)) (fun _ => id) : Read L (A r))
  have hm (r : β) : ∀ᶠ i in u, (Env.pi fun k => A k i).Local (A r i)
      (fun x => x r) := .of_forall fun _ _ _ _ h => h r
  rw [show (univ.sup (fun r => Read.tap (up (d r)) (fun _ x => x r)) :
      Read L (fun i => Env.pi fun k => A k i)) =
      univ.sup (fun r => (V r).comap (fun _ x => x r)) from
    Finset.sup_congr rfl (fun r _ => (Read.comap_tap (hm r) (up (d r)) (fun _ => id)).symm)]
  rw [Read.cost_pi,map_sum]
  exact sum_congr rfl fun r _ => residue_cost I K L (M r) (hd r)

end OAI.NumberTheory.Beal.Jets.Frame
end

/-
SPDX-License-Identifier: Apache-2.0
The prime-power coordinate contributes independently above the other residue taps.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Finset Real
variable {M : β → ℕ} [∀ r, NeZero (M r)] {d : β → ℝ} {n : ℕ} {r₀ : β}
lemma stack_split {g : Pack K M → 𝓞 K} (hd : ∀ r, 0 ≤ d r) (hz : d r₀ = 0)
    (hm : M r₀ = p.val ^ n) (hg : ∀ y r, modO (M r) (g y) = y r) :
    Split I (stack I K L M d) p n g := by
  intro t ht
  let f r := d r + if r = r₀ then t else 0
  have hf : ∀ r, 0 ≤ f r := by
    intro r
    apply add_nonneg (hd r)
    split <;> simp [ht]
  apply le_trans (b:=(stack I K L M f).cost)
  · rw [stack_price I K L hd,stack_price I K L hf,← map_add,scale_le]
    simp only [f,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,
      hm,Nat.cast_pow,log_pow]
    exact le_of_eq (by ring)
  apply Read.cost_mono
  rw [← hm]
  refine Finset.sup_le fun r hr => ?_
  by_cases he : r = r₀
  · subst r
    simp only [f,hz,ite_true,zero_add,hg]
    exact le_sup_right
  · simp only [f,he,ite_false,add_zero]
    exact le_sup_of_le_left (Finset.le_sup (f:=fun s => Read.tap (up (d s))
        (fun _ (x : Pack K M) => x s)) hr)

end OAI.NumberTheory.Beal.Jets.Frame
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous small representatives in the fixed integral basis.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open scoped Classical Matrix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]

namespace Frame
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {b : Budget p} (T : Frame L P b) (I : Sector)
  {s : κ → Slot p K} {q : κ → ℕ} {g : Strip b} {D : Band}

open Finset Real
variable {M : β → ℕ} [∀ r, NeZero (M r)] {d : β → ℝ} {n : ℕ} {r₀ : β}
omit [NumberField K] [∀ r, NeZero (M r)] in
lemma represent (hc : Pairwise (fun i j => (M i).Coprime (M j))) (y : Pack K M) :
    ∃ z : 𝓞 K, ∀ r, modO (M r) z = y r := by
  let w (i : β) := ∏ j ∈ univ.erase i, (M j : 𝓞 K)
  have h (i : β) : IsCoprime (w i) (M i : 𝓞 K) :=
    IsCoprime.prod_left fun j hj => (hc (mem_erase.mp hj).1).cast
  choose a b ha using h
  choose v hv using fun i => modO_surjective (y i)
  refine ⟨∑ i, a i*w i*v i,fun r => ?_⟩
  rw [map_sum,Finset.sum_eq_single r]
  · have he := congrArg (modO (M r)) (ha r)
    rw [map_add,map_mul _ (b r),map_natCast,ModO.cast_self,mul_zero,add_zero,map_one] at he
    rw [map_mul,he,one_mul,hv]
  · intro i _ hi
    exact modO_eq_zero.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_prod_of_mem _ (mem_erase.mpr ⟨Ne.symm hi,mem_univ _⟩)) _) _)
  · simp

lemma representatives (hc : Pairwise (fun i j => (M i).Coprime (M j))) (K : Type)
    [Field K] [NumberField K] :
    ∃ g : Pack K M → 𝓞 K, (∀ y r, modO (M r) (g y) = y r) ∧
      ∀ y (σ : K →+* ℂ), ‖σ (g y)‖ ≤
        ModO.repConstant (RingOfIntegers.basis K) * ∏ i, (M i : ℝ) := by
  choose v hv using represent (K:=K) hc
  let N := ∏ i, M i
  have : NeZero N := ⟨prod_ne_zero_iff.mpr fun i _ => NeZero.ne (M i)⟩
  let b := RingOfIntegers.basis K
  refine ⟨fun y => ModO.rep b (modO N (v y)),fun y r => ?_,fun y σ => ?_⟩
  · have he : (N : ModO K (M r)) = 0 := by
      obtain ⟨t,ht⟩ := dvd_prod_of_mem M (mem_univ r)
      simp only [N,ht,Nat.cast_mul,ModO.cast_self,zero_mul]
    rw [← ModO.lift_modO (modO (M r)) he,ModO.modO_rep,ModO.lift_modO,hv]
  · simpa only [N,Nat.cast_prod] using ModO.norm_rep_le b (modO N (v y)) σ

end OAI.NumberTheory.Beal.Jets.Frame
end

/-
SPDX-License-Identifier: Apache-2.0
Readings on a single layer and band are closed under integral combinations and local units.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}

def Given (W : World Z.series) (T : Jets.Frame Z.series U b) (I : Sector)
    (s : Jets.Slot v.resPrime K) (a : ℕ) (D : Band) (h : ℝ)
    (x : W.Val (fun _ => 𝓞 K)) :=
  ∀ f : Strip b, f.On D → f.Ceil h → W.Has (T.jet I s a f).raw (T.push W x)

namespace Given

lemma mono (hx : Given W T I s a D h x) (ht : t ≤ h) : Given W T I s a D t x :=
  fun f hf hc => hx f hf (hc.mono ht)

lemma add (hx : Given W T I s a D h x) (hy : Given W T I s a D h y) :
    Given W T I s a D h (x+y) := by
  intro f hf hc
  rw [map_add]
  exact (hx f hf hc).add (hy f hf hc)

lemma sub (hx : Given W T I s a D h x) (hy : Given W T I s a D h y) :
    Given W T I s a D h (x-y) := by
  intro f hf hc
  rw [map_sub]
  exact (hx f hf hc).sub (hy f hf hc)

lemma smul (hx : Given W T I s a D h x) (z : 𝓞 K) :
    Given W T I s a D h (z • x) := by
  intro f hf hc
  exact World.supplies_full.mp (Jets.Frame.supply_smul (T.stable_jet _ _ _ _)
    (World.supplies_full.mpr (hx f hf hc)) z)

lemma of_at (hx : W.Typed I x) (hy : W.At (up h) x) :
    Given W T I s a D h x := by
  intro f _ hc
  refine World.Has.mono (World.has_tap.mpr ?_) (T.ceil_jet I s a hc)
  exact ⟨hx.map (fun i => T.global i),hy.map (fun i => T.global i)⟩

lemma cancel {c : 𝓞 K} (hc : ‖U.ev s (U.of c)‖ = 1) (hs : s.1 ≤ b.shifts) (ha : a ≤ b.n)
    (ht : W.Typed I x) (hz : W.At 0 x) (hx : Given W T I s a D h (c • x)) :
    Given W T I s a D h x := by
  intro f hf he
  have hi := hx f hf he
  rw [Jets.Frame.push_smul] at hi
  rw [← T.unit_any I hs ha hc f,Coeff.star,raw_pull,World.has_pull]
  refine ⟨World.has_tap.mpr ⟨ht.map (fun i => T.global i),hz.map (fun i => T.global i)⟩,?_⟩
  refine hi.congr <| (T.compatible c).mono fun i hi => ?_
  exact funext fun w => congrArg (· * T.push W x i w) hi.symm

end Given

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Subtract a known row and lower the recovered jet to its extra depth.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}

lemma Given.after (hx : Given W T I s a D (t+d) x)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (he : D.hi*(t+d) ≤ b.energy)
    (h₀ : W.Typed I x) (h₁ : W.At (up t) x) :
    (W.shift (-up t)).Has (T.jet I s a (Strip.rect b D d)).raw (T.push W x) := by
  let f := Strip.rect b D (t+d)
  have hf : f.Flat D (t+d) := Strip.rect_flat (add_nonneg ht hd) he
  have hg : (Strip.rect b D d).Flat D d := Strip.rect_flat hd
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) D.hi_pos.le).trans he)
  have hh : f.cool t = Strip.rect b D d := by
    refine Strip.ext_pos fun r _ => ?_
    rw [Strip.cool_apply _ ht]
    by_cases hr : r ∈ D
    · rw [hf.of_mem hr,hg.of_mem hr,add_sub_cancel_left,max_eq_right hd]
    · rw [hf.onBand hr,hg.onBand hr,max_eq_left (sub_nonpos.mpr ht)]
  rw [← hh,← T.jet_cool _ _ _ _ ht,raw_cool _ ht,World.has_sup,World.has_shift,World.has_tap,
    World.shift_typed,World.shift_at,zero_sub,neg_neg]
  exact ⟨hx f hf.onBand hf.ceil,h₀.map (fun i => T.global i),h₁.map (fun i => T.global i)⟩

lemma recover_jet {c : 𝓞 K} (hc : ‖U.ev s (U.of c)‖ = 1)
    (hs : s.1 ≤ b.shifts) (ha : a ≤ b.n) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (he : D.hi*(t+d) ≤ b.energy) (hh : t+d ≤ H)
    (hx : W.Typed I x) (hy : W.Typed I y) (hz : W.At (up t) y)
    (hr : Given W T I s a D (t+d) x) (hp : W.At (up H) (x+c • y)) :
    (W.shift (-up t)).Has (T.jet I s a (Strip.rect b D d)).raw (T.push W y) := by
  have h₀ : W.At 0 y := hz.cool (by simpa using fun _ : ℝ => ht)
  have h₁ : W.Typed I (x+c • y) := hx.add (hy.map fun _ z => c*z)
  have h₂ : Given W T I s a D (t+d) (x+c • y) := (Given.of_at h₁ hp).mono hh
  have h₃ := h₂.sub hr
  rw [add_sub_cancel_left] at h₃
  exact (h₃.cancel hc hs ha hy h₀).after ht hd he hy hz

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Reading the free residue labels from an integral translate.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
open Jets.Frame
variable {α δ β : Type} [Fintype α] [Fintype δ] [Fintype β]
  {D₁ : α → Band} {μ : α → δ → ℕ → ℝ} {n : ℕ} {D₀ : Band}
  {e : δ → (K →+* ℂ_[v.resPrime])} {m₀ : α → ℕ}
  {M : β → ℕ} [∀ r, NeZero (M r)] {r₀ : β} {l : β → ℝ}

lemma recover_residue {N : ℕ} (hc : m.Coprime N) (hh : t+d ≤ H)
    (hr : W.At (up (t+d)) (fun i w => modO N (x i w)))
    (hp : W.At (up H) (x + (m:𝓞 K) • y)) :
    (W.shift (-up t)).At (up d) (fun i w => modO N (y i w)) := by
  obtain ⟨a,c,hac⟩ := hc.cast (R:=𝓞 K)
  have he := congrArg (modO N) hac
  simp only [map_add,map_mul,map_natCast,ModO.cast_self,mul_zero,add_zero,map_one] at he
  have hf : W.At (up (t+d)) (x + (m:𝓞 K) • y) := hp.cool (by simpa using fun _ : ℝ => hh)
  have hg := hf.map₂ hr (fun _ u v => modO N a * (modO N u-v))
  rw [World.shift_at,sub_neg_eq_add,add_comm,← up_add]
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_natCast, add_sub_cancel_left,← mul_assoc,he,one_mul] using hg

lemma assign_after {Y : Type} [Finite Y] [Nonempty Y] {z : W.Val (fun _ => Y)}
    (hy : W.Assigns (fun _ => Env.atom I Y) z) (hz : W.At (up t) z) :
    (W.shift (-up t)).Assigns (fun _ => Env.atom I Y) z := by
  rw [World.assigns_atom,World.shift_typed,World.shift_at,zero_sub,neg_neg]
  exact ⟨(World.assigns_atom.mp hy).1,hz⟩

lemma recover_stack {z : W.Val (fun _ => Pack K M)} {g : Pack K M → 𝓞 K}
    (hg : ∀ y r, modO (M r) (g y) = y r)
    (hy : W.Assigns (fun _ => Env.atom I (Pack K M)) z) (hz : W.At (up t) z)
    (hd : ∀ r, l r = 0 ∨ m.Coprime (M r) ∧ t+l r ≤ H ∧
      W.At (up (t+l r)) (fun i w => modO (M r) (x i w)))
    (hp : W.At (up H) (x + (m:𝓞 K) • (fun i w => g (z i w)))) :
    (W.shift (-up t)).Sees (stack I K Z.series M l) z := by
  have ha := assign_after hy hz
  refine World.sees_finset_sup.mpr ⟨ha,fun r _ => World.sees_tap.mpr ⟨ha,?_⟩⟩
  rcases hd r with h|⟨hc,hm,hr⟩
  · rw [h,up_zero]
    exact ha.zero.map fun _ y => y r
  · simpa only [hg] using recover_residue hc hm hr hp

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Joint recovery of all charged jet layers at the shifted floor.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
open Jets.Frame
variable {α δ β : Type} [Fintype α] [Fintype δ] [Fintype β]
  {D₁ : α → Band} {μ : α → δ → ℕ → ℝ} {n : ℕ} {D₀ : Band}
  {e : δ → (K →+* ℂ_[v.resPrime])} {m₀ : α → ℕ}
  {M : β → ℕ} [∀ r, NeZero (M r)] {r₀ : β} {l : β → ℝ}

lemma recover_list {Y : Type} [Finite Y] [Nonempty Y]
    {z : W.Val (fun _ => Y)} {g : Y → 𝓞 K}
    (hc : ‖(m:ℂ_[v.resPrime])‖ = 1) (hm : ∀ i, m₀ i ≤ b.shifts) (hn : n ≤ b.n)
    (ht : 0 ≤ t) (he : ∀ i, (D₁ i).hi*H ≤ b.energy)
    (hd : ∀ i j k, k < n → μ i j k ∈ Set.Icc 0 (H-t))
    (hy : W.Assigns (fun _ => Env.atom I Y) z) (hz : W.At (up t) z)
    (hx : W.Typed I x)
    (hr : ∀ i j k, k < n → Given W T I (m₀ i,e j) (k+1) (D₁ i) (t+μ i j k) x)
    (hp : W.At (up H) (x + (m:𝓞 K) • (fun i w => g (z i w)))) :
    (W.shift (-up t)).Sees (T.audition I e m₀ n (sheet b D₁ μ 1) g) z := by
  let y := fun i w => g (z i w)
  have ha := assign_after hy hz
  have h₀ : (W.shift (-up t)).Typed I y := (World.assigns_atom.mp ha).1.map (fun _ => g)
  have h₁ : (W.shift (-up t)).At 0 y := ha.zero.map (fun _ => g)
  have hf : (W.shift (-up t)).Supplies (.full I) (⊥ : BProbe Z.series I T.X)
      (T.push W y) :=
    World.supplies_bot.mpr (World.has_tap.mpr ⟨h₀.map (fun i => T.global i),
      h₁.map (fun i => T.global i)⟩)
  rw [audition,BProbe.sees_read]
  refine ⟨ha,World.supplies_full.mp (Jets.Frame.supply_lit h₀ h₁ ?_)⟩
  refine (World.supplies_finset_sup hf).mpr fun i _ =>
    (World.supplies_finset_sup hf).mpr fun j _ => (World.supplies_finset_sup hf).mpr fun k hk => ?_
  have hk' := mem_range.mp hk
  have h₄ : t+μ i j k ≤ H := by linarith [(hd i j k hk').2]
  simp only [sheet,one_mul]
  apply World.supplies_full.mpr
  exact recover_jet (by simpa only [map_natCast] using hc) (hm i) (by omega) ht
    (hd i j k hk').1 ((mul_le_mul_of_nonneg_left h₄ (D₁ i).hi_pos.le).trans (he i)) h₄
    hx ((World.assigns_atom.mp hy).1.map (fun _ => g)) (hz.map (fun _ => g))
    (hr i j k hk') hp

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Layer and residue hypotheses for recovering a fresh letter.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
open Jets.Frame
variable {α δ β : Type} [Fintype α] [Fintype δ] [Fintype β]
  {D₁ : α → Band} {μ : α → δ → ℕ → ℝ} {n : ℕ} {D₀ : Band}
  {e : δ → (K →+* ℂ_[v.resPrime])} {m₀ : α → ℕ}
  {M : β → ℕ} [∀ r, NeZero (M r)] {r₀ : β} {l : β → ℝ}
variable {E : Bill Z.series (floorEnv P)} {R : Residual B h' w len}
  {g : Pack K M → 𝓞 K}

def Joint (T : Jets.Frame Z.series U b) (I : Sector)
    (e : δ → (K →+* ℂ_[v.resPrime])) (m₀ : α → ℕ) (n : ℕ)
    (D₁ : α → Band) (μ : α → δ → ℕ → ℝ) (l : β → ℝ)
    (g : Pack K M → 𝓞 K) :=
  stack I K Z.series M l ⊔ T.audition I e m₀ n (sheet b D₁ μ 1) g

def Saved (K : Type) [Field K] [NumberField K] (D₁ : α → Band)
    (n : ℕ) (μ : α → δ → ℕ → ℝ) (M : β → ℕ) (l : β → ℝ) :=
  (∑ r, finrank ℚ K * (log (M r) * l r)) +
    ∑ i, ∑ j, ∑ k ∈ range n, (D₁ i).len * μ i j k

lemma joint_price (I : Sector) (T : Jets.Frame Z.series U b)
    (h : Charted D₀ D₁ μ H n b)
    (he : Function.Injective e) (hu : ‖(discr K : ℂ_[v.resPrime])‖ = 1)
    (hm : ∀ i, m₀ i ≤ b.shifts) (hn : 2*n ≤ b.n) (hn' : 0 < n)
    (hd : ∀ r, 0 ≤ l r) (hz : l r₀ = 0) (hM : M r₀ = v.resPrime.val^n)
    (hg : ∀ y r, modO (M r) (g y) = y r) :
    BProbe.scale Z.U I (Saved K D₁ n μ M l) ≤ (Joint T I e m₀ n D₁ μ l g).cost := by
  rw [Saved,map_add,← stack_price I K Z.series hd]
  exact T.rectangle_price I h he hu hm hn hn' (stack_split I hd hz hM hg)

lemma typed_row {x : W.Val (fun _ => Points P)} (hx : W.Assigns (fun _ => floorEnv P) x) :
    W.Typed I (fun k v => row P B i j (x k v)) := by
  simp only [row_eq]
  exact hx.typed (.of_forall fun _ => (sample_typed P).post (fun u => form (B j) u i))

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Sufficient criteria for joint savings from positive additional depths.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
open Jets.Frame
variable {α δ β : Type} [Fintype α] [Fintype δ] [Fintype β]
  {D₁ : α → Band} {μ : α → δ → ℕ → ℝ} {n : ℕ} {D₀ : Band}
  {e : δ → (K →+* ℂ_[v.resPrime])} {m₀ : α → ℕ}
  {M : β → ℕ} [∀ r, NeZero (M r)] {r₀ : β} {l : β → ℝ}
variable {E : Bill Z.series (floorEnv P)} {R : Residual B h' w len}
  {g : Pack K M → 𝓞 K}

def Credit (T : Jets.Frame Z.series U b) (E : Bill Z.series (floorEnv P))
    (B : Matrix J J (𝓞 K)) (i : Fin q) (j : J) (t : ℝ)
    (e : δ → (K →+* ℂ_[v.resPrime])) (m₀ : α → ℕ) (n : ℕ)
    (D₁ : α → Band) (μ : α → δ → ℕ → ℝ) (m : ℕ) (H : ℝ) (M : β → ℕ) (l : β → ℝ) :=
  ∀ (W : World Z.series) (z : W.Val (fun _ => Points P)), W.Sees E z →
    (∀ u r k, k < n → 0 < μ u r k →
      Given W T I (m₀ u,e r) (k+1) (D₁ u) (t+μ u r k)
        (fun a w => row P B i j (z a w))) ∧
    ∀ r, 0 < l r → m.Coprime (M r) ∧ t+l r ≤ H ∧
      W.At (up (t+l r)) (fun k w => modO (M r) (row P B i j (z k w)))

lemma pay_joint (hg : ∀ y r, modO (M r) (g y) = y r)
    (hc : ‖(m:ℂ_[v.resPrime])‖ = 1) (hm : ∀ i, m₀ i ≤ b.shifts) (hn : n ≤ b.n)
    (ht : 0 ≤ t) (he : ∀ i, (D₁ i).hi*H ≤ b.energy)
    (hd : ∀ i j k, k < n → μ i j k ∈ Set.Icc 0 (H-t))
    (hl : ∀ r, 0 ≤ l r)
    (hp : Reached E R m i j t) (h : Credit T E B i j t e m₀ n D₁ μ m H M l) :
    Pays E (Env.atom I (Pack K M)) B i j m g t H (Joint T I e m₀ n D₁ μ l g) := by
  intro W z y hx hy hz ha
  obtain ⟨hjet,hres⟩ := h W z hx
  have hu := typed_row (B:=B) (i:=i) (j:=j) hx.assigns
  let x := fun a w => row P B i j (z a w)
  refine World.sees_sup.mpr ⟨recover_stack (x:=x) hg hy hz (fun r => ?_) ha,
    recover_list hc hm hn ht he hd hy hz hu (fun u r k hk => ?_) ha⟩
  · exact (hl r).eq_or_lt.elim (fun h => .inl h.symm) fun h => .inr (hres r h)
  · rcases (hd u r k hk).1.eq_or_lt with h₀|h₀
    · rw [← h₀,add_zero]
      exact Given.of_at hu (hp W z hx).1
    · exact hjet u r k hk h₀

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Complete savings certificate on a row, with algebraic and residue readings collected together.
-/
noncomputable section
namespace OrderTriple.Sweep
open OrderTriple.Hall
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix
variable {K : Type} [Field K] [NumberField K] {q m : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
open SectorTap Module
variable {B : Matrix J J (𝓞 K)} {h' w : J → ℝ} {len : (K →+* ℂ) → J → ℝ}
variable {P : J → Panel K q I} {d : ℝ} {j : J} {i : Fin q}
open Jets Profile ProbeCalculus.BProbe
variable {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {x y : W.Val (fun _ => 𝓞 K)} {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
open Jets.Frame
variable {α δ β : Type} [Fintype α] [Fintype δ] [Fintype β]
  {D₁ : α → Band} {μ : α → δ → ℕ → ℝ} {n : ℕ} {D₀ : Band}
  {e : δ → (K →+* ℂ_[v.resPrime])} {m₀ : α → ℕ}
  {M : β → ℕ} [∀ r, NeZero (M r)] {r₀ : β} {l : β → ℝ}
variable {E : Bill Z.series (floorEnv P)} {R : Residual B h' w len}
  {g : Pack K M → 𝓞 K}

lemma earns_joint (hp : Reached E R m i j t)
    (hc : ‖(m:ℂ_[v.resPrime])‖ = 1) (hm : ∀ i, m₀ i ≤ b.shifts)
    (hn : 2*n ≤ b.n) (hn' : 0 < n)
    (ht : 0 ≤ t) (hi : t ≤ h' j)
    (he : Function.Injective e) (hu : ‖(discr K : ℂ_[v.resPrime])‖ = 1)
    (hf : Charted D₀ D₁ μ (h' j-t) n b) (h₀ : D₀.hi*h' j ≤ b.energy)
    (hl : ∀ r, 0 ≤ l r) (hz : l r₀ = 0) (hM : M r₀ = v.resPrime.val^n)
    (hpair : Pairwise (fun i j => (M i).Coprime (M j)))
    (hsize : ∀ σ, ModO.repConstant (RingOfIntegers.basis K) * ∏ r, (M r : ℝ) ≤
        exp (len σ j+d-log m))
    (h : Credit T E B i j t e m₀ n D₁ μ m (h' j) M l) :
    Earns E R i j m d t (Saved K D₁ n μ M l) := by
  obtain ⟨g,hg,hs⟩ := representatives hpair K
  refine ⟨Pack K M,inferInstance,inferInstance,Env.atom I _,g,
    Joint T I e m₀ n D₁ μ l g,fun _ _ h => congrArg g (h le_rfl),fun y σ => (hs y σ).trans (hsize σ),?_,
    joint_price I T hf he hu hm hn hn' hl hz hM hg⟩
  exact pay_joint hg hc hm (by omega) ht (fun i =>
    (mul_le_mul_of_nonneg_right (Band.le_iff.mp (hf.within i)).2 (ht.trans hi)).trans h₀)
    hf.bound hl hp h

lemma Earns.mono {a a' : ℝ} (h : Earns E R i j m d t a) (ha : a' ≤ a) :
    Earns E R i j m d t a' := by
  obtain ⟨Y,hf,hn,A,g,V,hg,hs,hp,hv⟩ := h
  exact ⟨Y,hf,hn,A,g,V,hg,hs,hp,(Asymptotic.const_le.mpr
    (mul_le_mul_of_nonneg_left ha I.mass_pos.le)).trans hv⟩

end OrderTriple.Sweep
end

/-
SPDX-License-Identifier: Apache-2.0
Separating a row factor in integral tensor tests.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
section
variable {R : Type} [CommSemiring R]
lemma act_left (U : Matrix J J R) (V : Matrix A A R) (c : J → R) (i : A) (x : J × A) :
    ((fun y : J × A => if y.2 = i then c y.1 else 0) ᵥ* (U ⊗ₖ V)) x =
      (c ᵥ* U) x.1 * V i x.2 := by
  obtain ⟨a,b⟩ := x
  simp only [Matrix.vecMul_apply,dotProduct,Fintype.sum_prod_type,Matrix.col_apply,
    Matrix.kronecker_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,sum_mul,mul_assoc]

lemma act_right (U : Matrix J J R) (V : Matrix A A R) (c : A → R) (j : J) (x : J × A) :
    ((fun y : J × A => if y.1 = j then c y.2 else 0) ᵥ* (U ⊗ₖ V)) x =
      U j x.1 * (c ᵥ* V) x.2 := by
  obtain ⟨a,b⟩ := x
  rw [Matrix.vecMul_apply,dotProduct,Fintype.sum_prod_type,sum_eq_single j]
  · simp only [Matrix.col_apply,ite_true,Matrix.kronecker_apply,Matrix.vecMul_apply,dotProduct,
      mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  · intro y _ hy
    simp [hy]
  · simp
end

def paired {R : Type} [Add R] (f : J → R) (g : A → R) := fun y : J × A => f y.1 + g y.2

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Factorization of the archimedean error along two tensor coordinates.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
omit [NumberField K] [Fintype J] [Fintype A] in
lemma map_prod (σ : K →+* ℂ) (B : Matrix J J (𝓞 K)) (C : Matrix A A (𝓞 K)) :
    (B ⊗ₖ C).map (fun x => σ x) =
      (B.map (fun x => σ x)) ⊗ₖ (C.map (fun x => σ x)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp

def energy (M : Matrix J J ℂ) (u : J → ℝ) (j : J) :=
  ∑ k, ‖M j k‖ ^ 2 * exp (2*u k)

lemma energy_prod (M : Matrix J J ℂ) (N : Matrix A A ℂ) (j : J) (i : A) :
    energy (M ⊗ₖ N) (paired u w) (j,i) = energy M u j * energy N w i := by
  unfold energy
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.kronecker_apply,norm_mul,mul_pow]
  unfold paired
  rw [mul_add,exp_add]
  ring

lemma energy_nonneg (M : Matrix J J ℂ) (j : J) : 0 ≤ energy M u j :=
  sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (exp_pos _).le)

lemma energy_le (M : Matrix J J ℂ) (N : Matrix A A ℂ)
    (hb : energy M u j ≤ exp (2*h)) (hc : energy N w i ≤ exp (2*t)) :
    energy (M ⊗ₖ N) (paired u w) (j,i) ≤ exp (2*(h+t)) := by
  rw [energy_prod,mul_add,exp_add]
  exact mul_le_mul hb hc (energy_nonneg _ _) (exp_pos _).le

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
An ordered integral basis with triangular residual estimates, allowing arbitrary additive shifts.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
structure RowData (K J : Type) [Field K] [NumberField K] where
  mat : Matrix J J (𝓞 K)
  depth : J → ℝ
  rank : J → ℕ
  size : J → ℝ
  len : (K →+* ℂ) → J → ℝ
  lo : (K →+* ℂ) → Matrix J J ℂ

namespace RowData
variable (X : RowData K J) (Y : RowData K A)

structure Valid [DecidableEq J] : Prop where
  unit : IsUnit X.mat
  diag (σ) (a) : X.lo σ a a = 1
  tri (σ) (a b) : X.lo σ a b ≠ 0 → a = b ∨ X.rank b < X.rank a ∧ X.depth a ≤ X.depth b
  norm (σ) (a) : energy (X.lo σ * X.mat.map (fun z => σ z)) X.size a ≤ exp (2 * X.len σ a)

def prod : RowData K (J × A) where
  mat := X.mat ⊗ₖ Y.mat
  depth := paired X.depth Y.depth
  rank := paired X.rank Y.rank
  size := paired X.size Y.size
  len σ := paired (X.len σ) (Y.len σ)
  lo σ := X.lo σ ⊗ₖ Y.lo σ

variable {X Y}
lemma Valid.prod [DecidableEq J] [DecidableEq A] (hx : X.Valid) (hy : Y.Valid) : (X.prod Y).Valid where
  unit := by
    simp only [RowData.prod]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
    exact (((Matrix.isUnit_iff_isUnit_det _).mp hx.unit).pow _).mul
      (((Matrix.isUnit_iff_isUnit_det _).mp hy.unit).pow _)
  diag := by rintro σ ⟨a,i⟩; simp [RowData.prod,hx.diag,hy.diag]
  tri := by
    rintro σ ⟨a,i⟩ ⟨b,j⟩ h
    simp only [RowData.prod,paired,Matrix.kronecker_apply] at h ⊢
    rcases hx.tri σ a b (left_ne_zero_of_mul h) with rfl|⟨hl,he⟩ <;>
      rcases hy.tri σ i j (right_ne_zero_of_mul h) with rfl|⟨hl',he'⟩
    · exact .inl rfl
    · exact .inr ⟨by omega,add_le_add_right he' _⟩
    · exact .inr ⟨by omega,add_le_add_left he _⟩
    · exact .inr ⟨by omega,add_le_add he he'⟩
  norm := by
    rintro σ ⟨a,i⟩
    simp only [RowData.prod,map_prod,← Matrix.mul_kronecker_mul]
    exact energy_le _ _ (hx.norm σ a) (hy.norm σ i)

end RowData

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Apply a common log-size shift and an order-preserving change to the target depths.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}

def raised (a : ℝ) (u : J → ℝ) (j : J) := a + u j

def Respects (f g : J → ℝ) := ∀ {j k}, f j ≤ f k → g j ≤ g k

omit [Fintype J] in
lemma respects_raised (a : ℝ) (u : J → ℝ) : Respects u (raised a u) :=
  fun h => add_le_add_right h _

lemma energy_shift (M : Matrix J J ℂ) (t : ℝ) (j : J) :
    energy M (raised t u) j = exp (2*t) * energy M u j := by
  simp only [energy,raised,mul_add,exp_add,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

def RowData.Valid.residual [DecidableEq J] (hx : X.Valid)
    (h : Respects X.depth u)
    (ht : ∀ σ j, 0 ≤ t + X.len σ j) :
    Residual X.mat u (raised t X.size) (fun σ => raised t (X.len σ)) where
  rank := X.rank
  lo := X.lo
  diag := hx.diag
  tri := fun σ j k hn => (hx.tri σ j k hn).imp_right (fun p => p.imp_right h)
  nonneg := ht
  norm_sq := by
    intro σ j
    change energy _ (raised t X.size) j ≤ exp (2*(t+X.len σ j))
    rw [energy_shift,mul_add,exp_add]
    exact mul_le_mul_of_nonneg_left (hx.norm σ j) (exp_pos _).le

def RowData.blank (K : Type) [Field K] [NumberField K] [DecidableEq J]
    (u : J → ℝ) : RowData K J where
  mat := 1
  depth := 0
  size := u
  len := fun _ => u
  lo := fun _ => 1
  rank := 0

lemma blank_valid [DecidableEq J] (u : J → ℝ) : (RowData.blank K u).Valid where
  unit := isUnit_one
  diag := by simp [RowData.blank]
  tri := by
    intro σ i j h
    by_cases he : i = j
    · exact .inl he
    · simp [RowData.blank,he] at h
  norm := by
    intro σ i
    simp [RowData.blank,energy,Matrix.one_apply,apply_ite]

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/Calibration/Selection. Reuse the moment estimate for the tensor alphabet with a common shift.
-/
noncomputable section
namespace OrderTriple.Tensor
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Calibration.Tree
open Real Finset
open scoped Classical BigOperators
variable {g : Rate} {A A' : Type} [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A']
theorem mgf_product (f : A → ℝ) (h : A' → ℝ) :
    mgf g (fun i : A × A' => f i.1 + h i.2) = mgf g f * mgf g h := by
  unfold mgf
  simp only [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib,
    Fintype.expect_const]
  simp only [add_sub_add_comm (𝔼 i, f i), mul_add, exp_add]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]
private theorem mgf_point {x y : ℝ} (hx : |x| ≤ g.r 1) (hy : |y| ≤ g.r 1) :
    exp (g.r (-5200) * (x-y)) ≤ g.r (-10100) + 1 + g.r (-5200) * (x-y) := by
  have h : |g.r (-5200) * (x-y)| ≤ g.r (-5200 + 2) := by
    rw [abs_mul, abs_of_pos (g.r_pos _), g.r_add (-5200) 2]
    apply mul_le_mul_of_nonneg_left _ (g.r_pos _).le
    exact (abs_sub x y).trans ((add_le_add hx hy).trans (step_sum (by decide) (by decide)).le)
  have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (h.trans (g.r_zero ▸ g.r_strictMono.monotone (by decide))))).2
  rw [← sq_abs] at hh
  have h2 := hh.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
  rw [g.r_pow] at h2
  rw [add_right_comm, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
  exact h2.trans (g.r_strictMono.monotone (by decide))

theorem mgf_small (f : A → ℝ) (h : ∀ i, |f i| ≤ g.r 1) :
    mgf g f ≤ exp (g.r (-10100)) := by
  have ha : |𝔼 i, f i| ≤ g.r 1 := (Finset.abs_expect_le ..).trans
    (Finset.expect_le Finset.univ_nonempty (fun i _ => h i))
  refine le_trans (Finset.expect_le_expect (fun i _ => mgf_point ha (h i))) ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_const, sub_self, mul_zero, add_zero]
  exact add_one_le_exp _


theorem mgf_shift (f : A → ℝ) (d : ℝ) :
    mgf g (fun i => d + f i) = mgf g f := by
  simp only [mgf,Finset.expect_add_distrib,Fintype.expect_const,add_sub_add_left_eq_sub]
end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Regrouping an array tested on just one factor of its two indices.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
variable {J A : Type} [Fintype J] [Fintype A]
variable {B : Matrix J J (𝓞 K)} {C : Matrix A A (𝓞 K)}
  {r : J → ℕ} {s : A → ℕ} {u : J → ℝ} {w : A → ℝ} {j : J} {i : A}
  {τ : Gal(K/ℚ)}
variable {X : RowData K J} {Y : RowData K A} {α β : Type} [Fintype α] [Fintype β]
  {d : ℝ} {P : J → Panel K q I} {i₀ : Fin q}

variable (P₀ : J × A → Panel K q I)

def slice (i : A) := fun j => P₀ (j,i)
def cursor : Points P₀ ≃ ∀ i, Points (slice P₀ i) where
  toFun x i j := x (j,i)
  invFun x p := x p.2 p.1

omit [NumberField K] in
lemma cursor_iso :
    (floorEnv P₀).IsIso (Env.pi fun i => floorEnv (slice P₀ i)) (cursor P₀) := by
  intro _ _ _
  exact ⟨fun h i j => h (j,i),fun h p => h p.2 p.1⟩

variable [DecidableEq A]
omit [NumberField K] in
lemma slice_form (x : J × A → Fin q → 𝓞 K) (j : J) (i : A) :
    form ((B ⊗ₖ (1 : Matrix A A (𝓞 K))) (j,i)) x = form (B j) (fun k => x (k,i)) := by
  rw [form,form,Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  simp [Matrix.one_apply,mul_ite,ite_smul]

lemma slice_read (u : J × A → ℝ) (Z : ScaledModel v κ) :
    (survey P₀ m H (B ⊗ₖ (1 : Matrix A A (𝓞 K))) u).read Z =
    (gather (fun i => (survey (slice P₀ i) m H B (fun j => u (j,i))).read Z)).comap
      (fun _ => cursor P₀) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_comap (.of_forall fun _ => (cursor_iso P₀).local),and_iff_right hx,sees_gather,
    survey_iff]
  simp only [survey_iff,Sampled,Prod.forall,slice_form,forall_and]
  exact and_congr forall_comm forall_comm

end OrderTriple.Tensor
end
