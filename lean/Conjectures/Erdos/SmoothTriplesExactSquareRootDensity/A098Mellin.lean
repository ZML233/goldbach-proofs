import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A076Lift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A078Terminal
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A084MarkedArithmetic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Mellin.Cofactor
/-! # Uniform cofactor bounds at all grid frequencies

Removing an ordered tuple uses at most j logarithmic prime ranges.
Two further ranges cover the large prime band and the small common
divisor of a residue class with its modulus.
-/
noncomputable section
open Finset Real
namespace ArrayChowla.Mellin
open Ladder Terminal MarkedArithmetic LogWeight

variable {S : Finset ℕ} {X D Q P H s : ℝ} {j g q A k : ℕ}

theorem divisor_size (hS : BandBounds S P D H) (hDQ : D ≤ Q)
    (v : Fin j → ↥S) :
    0 < divisor v ∧ (divisor v:ℝ) ≤ (2*Q)^j := by
  refine ⟨prod_pos (fun i _ => (hS.prime _ (v i).property).pos), ?_⟩
  rw [divisor,Nat.cast_prod]
  have hh : (∏ _i : Fin j, (2*Q)) = (2*Q)^j := by
    rw [prod_const,card_univ,Fintype.card_fin]
  refine le_trans ?_ hh.le
  exact prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ =>
    (hS.span _ (v i).property).2.le.trans
      (mul_le_mul_of_nonneg_left hDQ (by norm_num)))

/-- The logarithmic window after four sharp truncations. -/
theorem divided_window (hX : 0 < X) (hg : 1 ≤ g)
    (hg' : (g:ℝ) ≤ Q) (hL : ((j:ℝ)+2)*log (2*Q) + 8 ≤ A * R X)
    (hA : A * R X ≤ log X) {d : ℕ}
    (hd : 0 < d) (hd' : (d:ℝ) ≤ (2*Q)^j) :
    8 ≤ X / g / Q / d ∧
      ∀ y : ℝ, X / g / Q / d / 8 ≤ y → y ≤ 4*(X / g / Q / d) →
        |log y - log X| ≤ A * R X := by
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hq := hg₁.trans hg'
  have hq' := zero_lt_one.trans_le hq
  have hg₀ := zero_lt_one.trans_le hg₁
  have hd₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hlog := log_le_log (by positivity) hd'
  rw [log_pow] at hlog
  have hlow : 8 ≤ log (X / g / Q / d) := by
    rw [log_div (by positivity) (by positivity), log_div (by positivity) hq'.ne',
        log_div hX.ne' hg₀.ne']
    linarith [log_le_log hg₀ hg',log_le_log hq' (show Q ≤ 2*Q by linarith)]
  have h₈ : 8 ≤ X / g / Q / d := by
    linarith [log_le_sub_one_of_pos (show 0 < X / g / Q / d by positivity)]
  refine ⟨h₈,fun y hl hu => ?_⟩
  have hy : 0 < y := by linarith
  have h₁ := log_le_log (by positivity) hl
  have h₂ := log_le_log hy hu
  rw [log_div (by positivity) (by norm_num)] at h₁
  rw [log_mul (by norm_num) (by positivity)] at h₂
  rw [log_div (by positivity) (by positivity), log_div (by positivity) hq'.ne',
      log_div hX.ne' hg₀.ne'] at h₁ h₂
  have h₃ := log_nonneg (by linarith : 1 ≤ 2*Q)
  rw [abs_le]
  constructor
  · linarith [log_le_log hg₀ hg',log_le_log hq' (show Q ≤ 2*Q by linarith),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  linarith [log_nonneg hg₁,log_nonneg hq,log_nonneg hd₁,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h₃]

theorem cofactor_bound {rowTag : ℕ} [σ₀ : Signal rowTag] (ht : TestsAt A X) (hk : k+1 ≤ A)
    (hX : 0 < X) (hr : 4 ≤ log (R X))
    (hS : BandBounds S P D H) (hDQ : D ≤ Q) (act : Acts S)
    (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ Q)
    (hL : ((j:ℝ)+2)*log (2*Q) + 8 ≤ A * R X) (hA : A * R X ≤ log X)
    [NeZero q] (χ : DirichletCharacter ℂ q) (hq : log q ≤ A * R X)
    (hs : |s| ≤ X^A) :
    ‖cofactor S (X/g/Q) j χ s‖ ≤ 8*(X/g/Q)/(rate X k)^4 := by
  have hg₀ : 0 < g := hg
  have hq₀ : 0 < Q := lt_of_lt_of_le (by positivity) hg'
  have hw (v : Fin j → ↥S) :=
    divided_window hX hg hg' hL hA (divisor_size hS hDQ v).1 (divisor_size hS hDQ v).2
  refine marked χ s (by positivity) (pow_pos (rate_pos X k) 4) act
    (fun v => (divisor_size hS hDQ v).1) (fun v => (hw v).1) ?_
  intro v y hl hu
  have hy : 0 < y := by linarith [(hw v).1]
  have hh := ht.twist _ hk q hq χ s hs y hy ((hw v).2 y hl hu)
  exact (mul_le_mul_of_nonneg_left
    (rate_nat_pow (by simpa using hr) (by linarith) k) (norm_nonneg _)).trans hh

end ArrayChowla.Mellin
end

-- Chowla.Mellin.Controls
/-! # The fixed logarithmic budget required by the Mellin reduction -/
noncomputable section
open Finset Filter Real
namespace ArrayChowla.Mellin
open Ladder Terminal ArrayChowla.PrimeTwist.Spectrum

/-- A sufficient budget for all the divisors, moduli and frequencies
attached to one family of windows. -/
structure Control {rowTag : ℕ} [σ₀ : Signal rowTag] (X C B : ℝ) (j k A : ℕ) : Prop where
  tests : TestsAt A X
  base : 2 ≤ X
  rad : 1 ≤ R X
  logs : 4 ≤ log (R X)
  height : X^(C+3) ≤ X^A
  depth : k+1 ≤ A
  width : A*R X ≤ log X
  power : (rate X k)^14 ≤ (log X)^44
  room : ∀ Q : ℝ, 1 ≤ Q → log Q ≤ B * R X →
    ((j:ℝ)+2)*log (2*Q) + 8 ≤ A*R X

theorem eventual_control (C B : ℝ) (j k : ℕ) :
    ∀ᶠ d in arrays, ∃ A, @Control _ d.sig d.x C B j k A := by
  let A := max (k+1) (max ⌈C+3⌉₊ ⌈((j:ℝ)+2)*(B+1)+8⌉₊)
  have h₁ : C+3 ≤ (A:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (le_max_left ..) (le_max_right ..)))
  have h₂ : ((j:ℝ)+2)*(B+1)+8 ≤ (A:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (le_max_right ..) (le_max_right ..)))
  filter_upwards [tests_eventually A,base_large.eventually_ge_atTop 2,
      (R_tendsto.comp base_large).eventually_ge_atTop 1,
      (tendsto_log_R.comp base_large).eventually_ge_atTop 4,
      base_large.eventually (log_room A),
      base_large.eventually (rate_lt_exp k (by norm_num : (0:ℝ)<1))]
      with d ht hx hr hl he hp
  let _ : Signal 0 := d.sig
  let X := d.x
  have hx : 2 ≤ X := by exact hx
  have hr : 1 ≤ R X := by exact hr
  have hl : 4 ≤ log (R X) := by exact hl
  have hx₁ : 1 < X := by linarith
  refine ⟨A,ht,hx,hr,hl,?_,le_max_left ..,he,?_,?_⟩
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx₁.le h₁
  · rw [one_mul,show exp (R X) = log X from exp_log (log_pos hx₁)] at hp
    exact (pow_le_pow_left₀ (rate_pos ..).le hp.le 14).trans
      (pow_le_pow_right₀ (by unfold R at hr; linarith [log_le_sub_one_of_pos (log_pos hx₁)] : 1 ≤ log X)
        (by decide))
  intro Q hQ hq
  rw [log_mul (by norm_num) (by linarith)]
  have hh : log 2 + log Q ≤ (B+1)*R X := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ R X),
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (j:ℝ)+2)]

theorem grid_difference {X Y : ℝ} {m : ℕ} (hx : 2 ≤ X) (hy : Y ≤ X)
    (hm : (m:ℝ) ≤ 2*Y) {i z : ℕ × ℕ} (hi : i ∈ grid m) (hz : z ∈ grid m) :
    |time i - time z| ≤ X^(3:ℝ) := by
  have ht (r : ℕ × ℕ) (hr : r ∈ grid m) : |time r| ≤ X := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hr
    rw [time,abs_le]
    constructor <;> linarith [Nat.cast_lt (α := ℝ) |>.mpr (mem_range.mp h₁),
      Nat.cast_lt (α := ℝ) |>.mpr (mem_range.mp h₂),
      Nat.cast_nonneg (α:=ℝ) r.1,Nat.cast_nonneg (α:=ℝ) r.2]
  rw [Real.rpow_ofNat]
  refine (abs_sub _ _).trans ((add_le_add (ht _ hi) (ht _ hz)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ X^2 by nlinarith) (by linarith : 0 ≤ X)]

end ArrayChowla.Mellin
end

-- Chowla.Mellin.Target
/-! # The uniform periodic and Archimedean estimate -/

noncomputable section
open Finset
namespace ArrayChowla.Mellin
open MarkedArithmetic PrimeTwist

/-- The interval family and each periodic weight may be selected after X.
The Archimedean parameter τ is common to every interval in the family. -/
def Target {rowTag : ℕ} [σ₀ : Signal rowTag] (ι : Type*) (X C B U : ℝ) (j : ℕ) : Prop :=
  ∀ {S : Finset ℕ} {P D Q H K τ : ℝ},
    BandBounds S P D H → BandBounds (dyadicPrimes Q) P Q H →
    D ≤ Q → Disjoint S (dyadicPrimes Q) →
    (Real.log X)^44 ≤ Q → Q ≤ X^((1:ℝ)/10) →
    Real.log Q ≤ B * Ladder.R X →
    3*(H*(2+2*((j:ℝ)+1)))^(j+1) ≤ U →
    1 ≤ K → K < P → K ≤ U → |τ| ≤ X^C →
    ∀ {A : Finset ι} {B : ι → Finset ℕ}, Windows A B X → A.card * Q^5 * K ≤ X →
    ∀ (q : ι → ℕ) (ψ : ι → ℕ → ℂ),
      (∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K) →
      (∀ i ∈ A, Function.Periodic (ψ i) (q i)) →
      (∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) →
      ∑ i ∈ A, ‖∑ n ∈ B i, tagged S (dyadicPrimes Q) j n * ψ i n *
        (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤ X*(10^20 / U)*K^2

end ArrayChowla.Mellin
end

-- Chowla.Mellin.Scales
/-! # The common observation scale and the height of the finite grid -/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace ArrayChowla.Mellin

variable {X C Q U H Y K : ℝ} {j g m : ℕ}

theorem budget_lower (hH : 1 ≤ H)
    (h : 3*(H*(2+2*((j:ℝ)+1)))^(j+1) ≤ U) :
    H ≤ U ∧ 3*(H*(2+2*(j:ℝ)))^j ≤ U := by
  let a := H*(2+2*((j:ℝ)+1))
  have h₁ : H ≤ a := by
    unfold a
    exact le_mul_of_one_le_right (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h₂ := hH.trans h₁
  have hp : 0 ≤ a^(j+1) := pow_nonneg (zero_le_one.trans h₂) _
  have hh : 0 ≤ H := zero_le_one.trans hH
  constructor
  · refine h₁.trans ?_
    have hle : a ≤ a^(j+1) := by
      simpa using pow_le_pow_right₀ h₂ (show 1 ≤ j+1 by omega)
    exact hle.trans ((le_mul_of_one_le_left hp (by norm_num : (1:ℝ) ≤ 3)).trans h)
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith : 2+2*(j:ℝ) ≤ 2+2*((j:ℝ)+1)) hh) j).trans
    (pow_le_pow_right₀ h₂ (by omega))

theorem cofactor_scale (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hQ' : Q ≤ X^((1:ℝ)/10))
    (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ Q) :
    X^((1:ℝ)/2) ≤ X / g / Q ∧ X / g / Q ≤ X := by
  have hx := zero_lt_one.trans_le hX
  have hq := zero_lt_one.trans_le hQ
  have hg₀ : 0 < g := hg
  constructor
  · rw [le_div_iff₀ hq, le_div_iff₀ (by positivity)]
    calc
      _ ≤ X^((1:ℝ)/2) * X^((1:ℝ)/10) * X^((1:ℝ)/10) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQ' (by positivity)) (hg'.trans hQ')
          (by positivity) (by positivity)
      _ ≤ X := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
        exact Real.rpow_le_self_of_one_le hX (by norm_num)
  exact (div_le_self (by positivity) hQ).trans
    (div_le_self hx.le (by exact_mod_cast hg))

theorem grid_height {τ : ℝ} (hX : 2 ≤ X) (hC : 0 ≤ C) (hτ : |τ| ≤ X^C)
    (hY : Y ≤ X) (hm : (m:ℝ) ≤ 2*Y) {z : ℕ × ℕ} (hz : z ∈ grid m) :
    |τ + time z| ≤ X^(C+3) := by
  have hx : 0 < X := by linarith
  obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
  have h₁ : (z.1:ℝ) < m := Nat.cast_lt.mpr (mem_range.mp hz₁)
  have h₂ : (z.2:ℝ) < m := Nat.cast_lt.mpr (mem_range.mp hz₂)
  have hs : |time z| ≤ 2*X := by
    rw [time, abs_le]
    have h₃ := Nat.cast_nonneg (α := ℝ) z.1
    have h₄ := Nat.cast_nonneg (α := ℝ) z.2
    constructor <;> linarith
  have hc := Real.one_le_rpow (by linarith : 1 ≤ X) hC
  calc
    _ ≤ X^C + 2*X := (abs_add_le _ _).trans (add_le_add hτ hs)
    _ ≤ X^C * X^3 := by
      have h₅ : 1 + 2*X ≤ X^3 := by
        nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ X^2 by nlinarith) hx.le]
      have h₆ : 2*X ≤ X^C*(2*X) := le_mul_of_one_le_left (by positivity) hc
      linarith only [h₆, mul_le_mul_of_nonneg_left h₅ (zero_le_one.trans hc)]
    _ = X^(C+3) := by rw [Real.rpow_add hx, Real.rpow_ofNat]

end ArrayChowla.Mellin
end

-- Chowla.Archimedean.Scales
/-! # The input ranges after moving to the integer center -/

noncomputable section
noncomputable section
open Real

namespace ArrayChowla.Terminal.ArchSpace
open Scene Ladder

variable {D : Scene} {a b B C : ℝ} {k : ℕ}
  (h : ArchSpace D.x D.j k a B C)
include h

theorem positive : 1 < (D.X:ℝ) :=
  lt_of_lt_of_le (by linarith [h.start] : 1 < D.x) (Nat.le_ceil _)

theorem log_lower : log D.x ≤ log (D.X:ℝ) :=
  log_le_log (by linarith [h.start]) (Nat.le_ceil _)

theorem r_lower : R D.x ≤ R D.X :=
  log_le_log (log_pos (by linarith [h.start])) h.log_lower

theorem r_upper : R D.X ≤ 2*R D.x := by
  have hx : 1 < D.x := by linarith [h.start]
  have h₁ : (D.X:ℝ) ≤ 2*D.x := by
    unfold X
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ D.x)]
  have h₂ := log_le_log (zero_lt_one.trans h.positive) h₁
  rw [log_mul (by norm_num) (by linarith)] at h₂
  have h₃ : log (D.X:ℝ) ≤ 2*log D.x := by
    linarith [log_le_log (by norm_num) h.start]
  have h₄ := log_le_log (log_pos h.positive) h₃
  rw [log_mul (by norm_num) (log_pos hx).ne'] at h₄
  change R D.X ≤ log 2 + R D.x at h₄
  linarith [h.scale,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem save : rate D.x (k+2) ≤ rate D.X (k+2) :=
  exp_le_exp.mpr (pow_le_pow_left₀ (log_nonneg h.scale)
    (log_le_log (by linarith [h.scale]) h.r_lower) _)

theorem period_le : rate D.x k ≤ rate D.X (k+2) := by
  have he := rate_ge_one h.scale k
  exact (le_self_pow₀ he (by decide : 3 ≠ 0)).trans
    ((le_mul_of_one_le_left (pow_nonneg (rate_pos _ _).le _) (by norm_num)).trans
     (h.saving.trans h.save))

theorem budget :
    (D.X:ℝ)*(10^20 / rate D.X (k+2))*rate D.x k ^ 2 ≤ D.X / rate D.x k := by
  have he : 0 < rate D.X (k+2) := rate_pos ..
  have ht := rate_pos D.x k
  field_simp
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.saving.trans h.save) (Nat.cast_nonneg _)

variable (hw : D.Window a b B C)
include hw

omit h in
theorem posP : 0 < (D.P:ℝ) := by exact_mod_cast (show 0 < D.P by have := hw.posP; omega)
omit h in
theorem posQ : 0 < (D.Q:ℝ) := by exact_mod_cast (show 0 < D.Q by have := hw.posQ; omega)

theorem small : D.h ≤ D.X := by
  have hh : 0 < D.h := lt_of_lt_of_le (by have : 0 < D.Q := Nat.cast_pos.mp (posQ hw); positivity) hw.length
  have ht : log (D.h:ℝ) ≤ log (D.X:ℝ) :=
    hw.upper.trans (h.length.trans h.log_lower)
  exact_mod_cast (log_le_log_iff (by positivity) (zero_lt_one.trans h.positive)).mp ht

theorem period_lt : rate D.x k < D.P :=
  h.period.trans_le ((exp_le_exp.mpr hw.lowerP).trans_eq (exp_log (posP hw)))

theorem q_upper : (D.Q:ℝ) ≤ (D.X:ℝ)^((1:ℝ)/10) := by
  have hp := zero_lt_one.trans h.positive
  apply (log_le_log_iff (posQ hw) (by positivity)).mp
  rw [log_rpow hp]
  linarith [hw.upperQ,h.upper,h.log_lower]

theorem q_lower (hb : 100 ≤ b) : (log (D.X:ℝ))^44 ≤ D.Q := by
  have hl := log_pos h.positive
  apply (log_le_log_iff (by positivity) (posQ hw)).mp
  rw [log_pow]
  norm_num
  change 44*R D.X ≤ log D.Q
  linarith [h.r_upper,hw.lowerQ,mul_le_mul_of_nonneg_right hb
    (show 0 ≤ R D.x by linarith [h.scale]),h.scale]

theorem gap (hb : 100 ≤ b) : 2*(D.P:ℝ) ≤ D.Q := by
  have hp := posP hw
  apply (log_le_log_iff (by positivity) (posQ hw)).mp
  rw [log_mul (by norm_num) hp.ne']
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),h.scale,
    hw.upperP,hw.lowerQ,mul_le_mul_of_nonneg_right hb
      (show 0 ≤ R D.x by linarith [h.scale])]

end ArrayChowla.Terminal.ArchSpace
end
end

-- Chowla.Adapted.Many
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Uniform adaptation across a family of terminal windows -/

noncomputable section
open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace ArrayChowla.Adapted


open Direct Terminal Filter Ladder

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {h u : ℕ} {p q T : ℝ}

def rebased (G : Geometry s d) (A : Control G.model p d) : Geometry s d :=
  { L := G.L, model := A.model }

theorem vertical (A : Control G.model p d) (t : Nil G) :
    VerticalTest (G := rebased G A) (A.rebase t) ↔ VerticalTest (G := G) t := Iff.rfl

theorem intrinsic (A : Control G.model p d) {t : Nil G} {f : ℕ → ℂ}
    (ht : Native G h p u f t) :
    Native (rebased G A) h ((p+12)^12) u f (A.rebase t) := by
  obtain ⟨l,r,m,hl,hr,hu,hm,hb,hw⟩ := ht.data
  have hp := A.nonneg
  have hle : p ≤ (p+12)^12 :=
    (le_add_of_nonneg_right (show 0 ≤ (p+3)^11 by positivity)).trans (enlarged_budget hp)
  exact ⟨A.rebase_complexity ht.complexity, ht.norm, l,r,m,hl,hr,hu,hm,
    hb.trans (exp_le_exp.mpr hle),hw⟩

theorem geometry_of_many (hy : 0 < D.Y) (h : D.Many T (NativeTest G D.h p)) :
    G.model.GeometryComplexityLE p := by
  obtain ⟨V,_,hV,hg⟩ := h.data
  have hne : V.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero, mul_zero] at hV
    exact hy.not_ge hV
  obtain ⟨u,hu⟩ := hne
  obtain ⟨_,⟨t,ht⟩,_⟩ := hg u hu
  exact ht.complexity.1

theorem many (hy : 0 < D.Y) (h : D.Many T (NativeTest G D.h p))
    (hp : 0 ≤ p) (hq : (p+12)^12 ≤ q) {R : ℝ} (hR : T ≤ R) :
    ∃ G' : Geometry s d, (∃ w : Fin d → ℕ, ∀ j,
      G'.model.filtration.layer j = Submodule.span ℚ (G'.model.basis '' {i | j ≤ w i})) ∧
      D.Many R (NativeTest G' D.h q) := by
  obtain ⟨A⟩ := exists_control G.model hp (geometry_of_many hy h)
  refine ⟨rebased G A, ⟨A.weight, A.model_layers⟩, h.transfer hR ?_⟩
  rintro u f hl ⟨t,ht⟩
  exact ⟨f,⟨A.rebase t,(intrinsic A ht).mono hq⟩,hl.mono hR⟩

/-- The common adapted geometry costs a single fixed change in the
exponent, independently of the scene, dimensions, degree or input model. -/
theorem eventually_bad (a b B C : ℝ) (j s d k : ℕ) :
    ∀ᶠ D in scenes a b B C j, ∀ G : Geometry s d, Bad D G k →
      ∃ G' : Geometry s d, (∃ w : Fin d → ℕ, ∀ i,
        G'.model.filtration.layer i = Submodule.span ℚ (G'.model.basis '' {r | i ≤ w r})) ∧
        Bad D G' ((k+1)*12) := by
  filter_upwards [window, large_x.eventually (boost_comp k 12),
    tempo_tendsto.eventually_ge_atTop 1] with D hw hq hr
  intro G h
  have hy : 0 < D.Y := by
    have hx : 0 < D.X := Nat.ceil_pos.mpr (zero_lt_one.trans hw.1.large)
    have hp : 0 < D.Q := lt_of_lt_of_le (by decide : 0 < 2) hw.1.posQ
    have hh : 0 < D.h := (pow_pos hp 20).trans_le hw.1.length
    unfold Scene.Y MarkedGraph.height MarkedGraph.position
    positivity
  have he : log (boost D.x k) + 12 = log (boost D.x k) + (↑(12:ℕ):ℝ) := by norm_num
  exact many hy h (log_nonneg (boost_ge_one hw.1.scale k))
    (by rw [he]; exact hq) (boost_mono hr (by omega))

theorem eventually_many (a b B C : ℝ) (j s d k : ℕ) :
    ∃ k' : ℕ, ∀ᶠ D in scenes a b B C j, ∀ G : Geometry s d,
      D.Many (boost D.x k) (NativeTest G D.h (log (boost D.x k))) →
      ∃ G' : Geometry s d, (∃ w : Fin d → ℕ, ∀ i,
        G'.model.filtration.layer i = Submodule.span ℚ (G'.model.basis '' {r | i ≤ w r})) ∧
        D.Many (boost D.x k') (NativeTest G' D.h (log (boost D.x k'))) :=
  ⟨(k+1)*12, eventually_bad a b B C j s d k⟩

end ArrayChowla.Adapted
end

-- Chowla.Vertical.Statement
/-! # The three outcomes of vertical frequency extraction -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace ArrayChowla.Vertical
open Terminal Levels MarkedGraph Direct

/-- The original model is retained in the third branch. The smaller
model in the second branch is common to all retained locations. -/
def Reduction (s C : ℕ) : Prop :=
  ∀ {d : ℕ} {G : Geometry s d} {D : Scene} {p : ℝ},
    1 ≤ p → 0 < D.h → 0 < D.Y → G.model.GeometryComplexityLE p →
    D.Many (exp p) (NativeTest G D.h p) →
    let q := (p+C)^C
    D.Many (exp q) (fun u f => ∃ P, ArrayChowla.Abelian.Test s D.h u (exp q) P f) ∨
    (∃ n < d, ∃ E : Geometry s n, E.model.GeometryComplexityLE q ∧
      D.Many (exp q) (NativeTest E D.h q)) ∨
    (¬(∀ x y : G.L, ⁅x,y⁆ = 0) ∧ Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Terminal.VerticalTest t))

end ArrayChowla.Vertical
end
end

-- Chowla.PeriodicTwists.Bound
/-! # Uniform periodic twists from the character estimate

Divide each residue class by its greatest common divisor with its
period. Orthogonality gives the same bound on each class. The only
loss is the sum over possible moduli and residues. -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset
open scoped BigOperators Classical

namespace ArrayChowla.PeriodicTwists
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {S T : Finset ℕ} {j : ℕ}
  {X Q K E τ : ℝ}

theorem single_class_bound (act : ∀ g : ℕ, 0 < g → (g:ℝ) ≤ K → Dilates g)
    (hS : LargePrimes S K) (hT : LargePrimes T K)
    (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hW : Windows A B X)
    (hsize : A.card * Q^5 * K ≤ X)
    (hχ : ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ K → CharBound ι S T j (X/g) Q K τ E)
    (q : ℕ) (hq : 0 < q) (hq' : (q:ℝ) ≤ K) (a : ℕ) :
    ∑ i ∈ A, ‖residueSum (B i) q a (wave S T j τ)‖ ≤ X*E := by
  obtain ⟨g,m,r,hg,hgq,hm,hmq,hr,he,ha⟩ := reduced_class hq a
  have hg' : (g:ℝ) ≤ K := (Nat.cast_le.mpr hgq).trans hq'
  have hm' : (m:ℝ) ≤ K := (Nat.cast_le.mpr hmq).trans hq'
  have hp : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hcnt : (A.card:ℝ)*Q^5 ≤ X/g :=
    (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hg' (by positivity)).trans hsize)
  have hx : 0 ≤ X := (mul_nonneg (by positivity) (hp.le.trans hg')).trans hsize
  let : NeZero m := ⟨hm.ne'⟩
  simp only [he,ha,residue_wave_norm (act g hg hg') hS hT hg hg']
  refine (residue_norm_sum_le (R := X/g*E) hr ?_).trans ?_
  · intro χ
    have h := hχ g hg hg' A _ (scaled_windows hg hW) hcnt m hm' χ
    simpa only [wave, mul_right_comm (tagged S T j _) _ (χ _)] using h
  · exact mul_le_mul_of_nonneg_right (div_le_self hx (by exact_mod_cast hg)) hE

/-- The periodic multiplier may be selected separately on each window.
In particular this covers all choices of subintervals and periods made
after inspecting a given family of exponential sums. -/
theorem periodic_bound (act : ∀ g : ℕ, 0 < g → (g:ℝ) ≤ K → Dilates g)
    (hS : LargePrimes S K) (hT : LargePrimes T K)
    (hK : 1 ≤ K) (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hW : Windows A B X)
    (hsize : A.card * Q^5 * K ≤ X)
    (hχ : ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ K → CharBound ι S T j (X/g) Q K τ E)
    (q : ι → ℕ) (ψ : ι → ℕ → ℂ)
    (hq : ∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K)
    (hψ : ∀ i ∈ A, Function.Periodic (ψ i) (q i))
    (hb : ∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) :
    ∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * ψ i n * (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤
      X*E*K^2 := by
  have hk := zero_le_one.trans hK
  have hx : 0 ≤ X := (show 0 ≤ (A.card:ℝ) * Q^5 * K by positivity).trans hsize
  have h := aggregate_periods hk (mul_nonneg hx hE)
    (single_class_bound act hS hT hQ hE hW hsize hχ) q ψ hq hψ hb
  simpa only [wave,mul_right_comm (tagged S T j _) _ (ψ _ _)] using h

end ArrayChowla.PeriodicTwists
end
end

-- Chowla.Mellin.Archimedean
/-! # Uniform Archimedean estimate for the two marked prime bands

The preceding finite Mellin analysis gives a sum of maximal subinterval
norms, with a common polynomial-height Archimedean twist and a separately
chosen periodic multiplier on each interval.

* `Mellin.Nodes` gives an exact partition of unity by equally spaced
  Fejér kernels, with the corresponding coefficient energy identity.
* `Mellin.Localization` labels each node by a value of the interval test.
  Only sites within distance `16*Q^2` of a boundary and the kernel tails
  contribute to the smoothing error.
* `Mellin.Products` extends the coefficients outside the target windows
  by truncating only the cofactor, preserving an exact factorization on
  the finite grid.
* `Mellin.GridEstimate` eliminates the prime phases by Cauchy–Schwarz.
  The squared kernel is summable. `Mellin.Cofactor` uses the array
  hypothesis at every grid frequency, with the full ordered divisor.
-/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace ArrayChowla.Mellin

open PrimeTwist Levels.Band MarkedArithmetic PeriodicTwists Filter

/-- Archimedean estimate with all character and period costs included. -/
theorem eventually_target (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ι : Type*) (C B : ℝ) (hC : 0 ≤ C) (j k : ℕ) :
    ∀ᶠ d in Ladder.arrays, @Target _ d.sig ι d.x C B (Terminal.rate d.x k) j := by
  filter_upwards [eventual_control C B j k, Ladder.base_large.eventually
    (prime_bound hGRH 3 (by norm_num))] with d h hprime
  let _ : Signal 0 := d.sig
  let X := d.x
  obtain ⟨A,h⟩ := h
  have hX : 2 ≤ X := h.base
  intro S P D Q H K τ hS hT hDQ hd hQ hQ' hlog hb hK hKP hKU hτ I J w hw
  have hX₁ : 1 ≤ X := by linarith
  have hq := hT.ppos.trans hT.ple
  have hq₀ := zero_lt_one.trans_le hq
  have hq' := hQ'.trans (Real.rpow_le_self_of_one_le hX₁ (by norm_num))
  have hU := Terminal.rate_ge_one h.rad k
  have hu := zero_lt_one.trans_le hU
  have hU₁₄ := h.power.trans hQ
  have hUQ : Terminal.rate X k ^ 2 ≤ Q :=
    (pow_le_pow_right₀ hU (by decide : 2 ≤ 14)).trans hU₁₄
  have hU' : Terminal.rate X k ≤ Terminal.rate X k^2 := by nlinarith
  have hKQ := hKU.trans (hU'.trans hUQ)
  have hL := h.room Q hq hlog
  have hr : Real.log (2*Q) ≤ A * Ladder.R X := by
    have h₀ := Real.log_nonneg (show 1 ≤ 2*Q by linarith)
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h₀]
  have ha (q : ℕ) (hq' : 0 < q) (hq'' : (q:ℝ) ≤ 2*Q) : Real.log q ≤ A * Ladder.R X :=
    (Real.log_le_log (by positivity) hq'').trans hr
  have actT : Acts (dyadicPrimes Q) := fun p hp => h.tests.acts p (hT.prime p hp)
    (ha p (hT.prime p hp).pos (hT.span p hp).2.le)
  have actS : Acts S := fun p hp => h.tests.acts p (hS.prime p hp)
    (ha p (hS.prime p hp).pos ((hS.span p hp).2.le.trans (by linarith)))
  obtain ⟨hH,hb'⟩ := budget_lower hS.hpos hb
  have hS' : LargePrimes S K :=
    fun p hp => ⟨hS.prime p hp, hKP.trans_le (hS.ple.trans (hS.span p hp).1)⟩
  have hT' : LargePrimes (dyadicPrimes Q) K :=
    fun p hp => ⟨hT.prime p hp, hKP.trans_le (hT.ple.trans (hT.span p hp).1)⟩
  have actK : ∀ g : ℕ, 0 < g → (g:ℝ) ≤ K → Dilates g :=
    fun g hg hg' => h.tests.dilates g hg (ha g hg (hg'.trans (by linarith)))
  refine periodic_bound actK hS' hT' hK hq₀.le (by positivity :
    0 ≤ 10^20 / Terminal.rate X k) w hw ?_
  intro g hg hg'
  let Y := X / g / Q
  have hyx : Q*Y = X/g := mul_div_cancel₀ _ hq₀.ne'
  obtain ⟨hY₀,hY'⟩ := cofactor_scale hX₁ hq hQ' hg
    (hg'.trans (hKU.trans (hU'.trans hUQ)))
  have hY : 1 ≤ Y := (Real.one_le_rpow hX₁ (by norm_num : (0:ℝ) ≤ 1/2)).trans hY₀
  let m := ⌈Y⌉₊
  have hm : Y ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 2*Y := by
    dsimp only [m]
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hY)]
  have hν := second_nu hS hY hb'
  have hw' := second_joint hS hT hd hDQ (one_le_mul_of_one_le_of_one_le hq hY) hb
  rw [← hyx]
  intro I' J' win hs q _ hχ χ
  have hχ' := ha q (NeZero.pos _) (hχ.trans (by linarith))
  refine windowed_character actT hS hT hd hY hU hUQ hm hm' χ hν hw' ?_ ?_ win hs
  · intro i hi z hz
    have hh := hprime hT (pow_pos hu 2) (hH.trans hU')
      (by rw [← pow_mul]; exact hU₁₄) hQ hq'
      (q:=1) (by simpa using Real.one_le_rpow hX₁ (by norm_num : (0:ℝ) ≤ 3)) 1 _
      (grid_difference hX hY' hm' hi hz)
    rwa [← pow_mul,show 2*2 = 4 by rfl] at hh
  intro z hz
  exact cofactor_bound h.tests h.depth (by linarith) h.logs hS hDQ actS hg
    (hg'.trans hKQ) hL h.width χ hχ' ((grid_height hX hC hτ hY' hm' hz).trans h.height)

end ArrayChowla.Mellin
end

-- Chowla.Ladder.Envelope
/-! # A common envelope from the dyadic bounds -/

noncomputable section
noncomputable section
open Filter

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The majorant at a start can be chosen simultaneously for all
dyadic intervals of starts that contain it. -/
theorem onDyadic_estimate {W : Waves} {f : Word} {Y ε : ℝ} {h : ℕ} (hy : 0 < Y)
    (he : ∀ x : ℝ, Y/16 ≤ x → x ≤ 4*Y →
      OnDyadic W f x h ∧ 1/R x ≤ ε) :
    Sliding.Estimate W f Y h ε := by
  let bounds (u : ℕ) := {v : ℝ | 0 ≤ v ∧ Sliding.Envelope W f u h v}
  let m (u : ℕ) := max 0 (sInf (bounds u))
  refine ⟨m,fun _ => le_max_left _ _,?_,?_⟩
  · intro u hu
    obtain ⟨hl,hu⟩ := mem_points.mp hu
    let x := min (u:ℝ) (4*Y)
    have hx : Y/16 ≤ x := le_min hl (by linarith)
    have hx' : u ∈ points x (2*x) := by
      refine mem_points.mpr ⟨min_le_left _ _,?_⟩
      unfold x
      rcases le_total (u:ℝ) (4*Y) with h|h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith
    obtain ⟨M,hn,hb,_⟩ := (he x hx (min_le_right _ _)).1
    have hn' : (bounds u).Nonempty := ⟨M u,hn u hx',hb u hx'⟩
    intro a ha l r hl hr
    exact (le_csInf hn' (fun v hv => hv.2 a ha l r hl hr)).trans (le_max_right _ _)
  · intro x hx hx'
    obtain ⟨⟨M,hn,hb,hs⟩,hh⟩ := he x hx hx'
    have hm : ∑ u ∈ points x (2*x), m u ≤ ∑ u ∈ points x (2*x), M u := by
      refine Finset.sum_le_sum fun u hu => max_le (hn u hu) ?_
      exact csInf_le (show BddBelow (bounds u) from ⟨0,fun _ hv => hv.1⟩)
        ⟨hn u hu,hb u hu⟩
    have hx'' : 0 < x := lt_of_lt_of_le (by positivity) hx
    exact hm.trans (hs.trans (mul_le_mul_of_nonneg_left hh (by positivity)))

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.TerminalRanges
/-! # Terminal positions, powers and masses for every pair of bands -/

noncomputable section
noncomputable section
open Filter

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {X x Z b a A B ξ : ℝ} {J H i k : ℕ}

theorem strip_full (q : ℕ) : strip q 1 = Law.primes q := by
  ext p
  rw [Law.mem_primes]
  constructor
  · intro hp
    exact ⟨strip_dyadic _ _ _ hp,strip_prime _ _ _ hp⟩
  · rintro ⟨⟨hl,hu⟩,hp⟩
    refine (mem_strip le_rfl).mpr ⟨hp,by exact_mod_cast hl,?_⟩
    rw [Real.rpow_one,mul_comm]
    exact_mod_cast hu

theorem row_full_eq (k : ℕ) : row 1 k = Law.primes (2^k) := strip_full _

namespace FixedBands
variable (d : FixedBands X b a A B ξ)
include d

theorem qbounds (hk : k ∈ lateBins A B (R X)) :
    A * R X ≤ Real.log ((2^k:ℕ):ℝ) ∧ Real.log ((2^k:ℕ):ℝ) ≤ B * R X := by
  have hl : 2^k < (2:ℕ)^(k+1) :=
    pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  refine ⟨(d.in_second hk ⟨le_rfl,hl⟩).1,?_⟩
  push_cast
  rw [Real.log_pow]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg k)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans
    (d.late_bounds hk).2

theorem qmass (h : Nearby X x) (hd : 32*(128*B) ≤ R X) (hk : k ∈ lateBins A B (R X)) :
    1/(R x)^5 ≤ mass (Law.primes (2^k)) := by
  have hb := d.B_pos
  have hr : 1 ≤ R X := by linarith [d.positive]
  have hk' : 0 < k := lt_of_lt_of_le (by decide) (d.second.large k hk)
  rw [← row_full_eq]
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (d.second.broad_mass hk)
  have hu := (d.late_bounds hk).2.trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : 2 ≠ 0)) hb.le)
  exact le_trans (by linarith) (mass_budget h hr hd)

theorem window (e : Space X J) (h : Nearby X x)
    (hd : 32*4096 ≤ R X) (hd' : 32*(128*B) ≤ R X)
    (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hh : 0 < H) (hh' : H ≤ height X)
    (hi : i ∈ (make a A B (R X) ξ).s) (hk : k ∈ lateBins A B (R X)) :
    TerminalWindow x i (2^k) (3*(H*i^(J-1))) (narrow ξ i)
      (a/2) (A/2) (2*B) (2*((J:ℝ)+4)) := by
  obtain ⟨hl,hu⟩ := d.edge_bounds hi
  obtain ⟨h₁,h₂⟩ := d.qbounds hk
  have hi' := (d.edge_even hi).2
  have hp : 0 < i := by omega
  have hk' := d.second.large k hk
  have hq : 2 ≤ (2:ℕ)^k :=
    (Nat.pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hx := h.lo
  have ha := d.exponents.pos
  have hr := d.pos
  refine ⟨h.gt,by linarith [e.large],by omega,hq,?_,by linarith,?_,?_,
    long_enough hh hp (by positivity) hr.le hl h₂ hj,?_,?_,?_,d.qmass h hd' hk⟩
  · linarith [mul_le_mul_of_nonneg_left h.hi ha.le]
  · linarith [mul_le_mul_of_nonneg_left h.hi d.A_pos.le]
  · linarith [mul_le_mul_of_nonneg_left h.lo d.B_pos.le]
  · apply le_trans (b:=2*((J:ℝ)+4)*R x)
    · linarith [e.log_length hp hu hh hh',mul_le_mul_of_nonneg_left h.lo
        (by positivity : 0 ≤ (J:ℝ)+4)]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith [e.large] : 1 ≤ R x) (by decide : 2 ≠ 0)) (by positivity)
  · intro p hp
    exact Law.mem_primes.mpr ⟨strip_dyadic _ _ _ hp,strip_prime _ _ _ hp⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity)
      (mass_budget h (by linarith [e.large]) hd)) (d.edge_mass hi)

end FixedBands
end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Apply
/-! # From the dyadic estimate to the final sliding estimate -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Filter

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The analytic input needed for a specific pair of powers and depth. -/
def AtDepth {rowTag : ℕ} [σ₀ : Signal rowTag] (W : Waves) (a A B : ℝ) (J : ℕ) (x : ℝ) : Prop :=
  ∀ (P Q h : ℕ) (S : Finset ℕ),
    TerminalWindow x P Q h S (a/2) (A/2) (2*B) (2*((J:ℝ)+4)) →
    OnDyadic W (fun n => (F S (mark (Law.primes Q)) J n : ℂ)) x h

variable {W : Waves} {X Z b a A B ξ : ℝ} {J H i k : ℕ}

theorem Marked.choose (hm : Marked W) (b : ℝ) :
    ∃ a A B : ℝ, ∃ J : ℕ, Powers b a A B ∧ 2 ≤ J ∧ 20*B ≤ ((J-1:ℕ):ℝ)*a ∧
      ∀ᶠ d in arrays, @AtDepth _ d.sig W a A B J d.x := by
  obtain ⟨B₀,hB₀,h⟩ := hm
  obtain ⟨a,B,hp⟩ := choose_powers b (show 1 ≤ 2*B₀ by linarith)
  have ha := hp.pos
  have h₁ := h (a/2) (2*B) (by positivity) (by linarith [hp.wide])
  obtain ⟨J,⟨hJ,hJ'⟩,h₂⟩ := ((levels_eventually ha B).and h₁).exists
  refine ⟨a,2*B₀,B,J,hp,hJ,hJ',?_⟩
  unfold AtDepth
  rw [show 2*B₀ / 2 = B₀ by ring]
  exact h₂ _ (by positivity)

/-- The upper bases stay within a fixed logarithmic window of the
initial base, even when the number of earlier changes of length grows. -/
theorem Space.close (e : Space X J) (hp : 0 < i) (hi : Real.log i ≤ R X / 3)
    (hz : 2*X ≤ Z) (hz' : Z ≤ 2*X*height X)
    {x : ℝ} (hx : Z*(i:ℝ)^(J-1)/16 ≤ x) (hx' : x ≤ 4*(Z*(i:ℝ)^(J-1))) :
    |Real.log x - Real.log X| ≤ ((J:ℝ)+10)*R X := by
  have h := e.nearby hp hi hz hz' hx hx'
  have hX' := zero_lt_one.trans e.gt
  have hpos := zero_lt_one.trans h.gt
  have ht := e.height_pos
  have h₁ : x ≤ (8*X*(height X:ℝ))*(i:ℝ)^(J-1) := by
    have h₂ := mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ (i:ℝ)^(J-1))
    linarith
  have h₂ := Real.log_le_log hpos h₁
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h₂
  have h₃ := Real.log_le_log hX' (show X ≤ 8*x by linarith [h.far])
  rw [Real.log_mul (by norm_num) (by positivity)] at h₃
  have hp' := log_power_bound (J := J) e.pos.le hi
  have h₄ := mul_nonneg (Nat.cast_nonneg (α := ℝ) J) e.pos.le
  rw [abs_le]
  constructor <;> linarith [e.large,e.log_height,
    Real.log_le_self (by norm_num : (0:ℝ)≤8)]

theorem FixedBands.sliding {rowTag : ℕ} [σ₀ : Signal rowTag] (d : FixedBands X b a A B ξ)
    (e : Space X J)
    (hd : 32*4096 ≤ R X) (hd' : 32*(128*B) ≤ R X)
    (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hh : 0 < H) (hh' : H ≤ height X)
    (hz : 2*X ≤ Z) (hz' : Z ≤ 2*X*height X)
    (hr : ∀ x : ℝ, X/8 ≤ x → R x ≤ 2 * R X →
      |Real.log x - Real.log X| ≤ ((J:ℝ)+10)*R X → AtDepth W a A B J x)
    (hi : i ∈ (make a A B (R X) ξ).s) (hk : k ∈ lateBins A B (R X)) :
    Sliding.Estimate W (fun n => (F (narrow ξ i) (mark (row 1 k)) J n : ℂ))
      (Z*(i:ℝ)^(J-1)) (3*(H*i^(J-1))) (1*(Real.log i)^(-(1:ℝ))) := by
  have hx := e.gt
  have hZ : 0 < Z := by linarith
  have hp : 0 < i := lt_of_lt_of_le (by decide) (d.edge_even hi).2
  obtain ⟨hl,hu⟩ := d.edge_bounds hi
  rw [row_full_eq]
  apply onDyadic_estimate (by positivity)
  intro x hx hx'
  have h := e.nearby hp hu hz hz' hx hx'
  refine ⟨hr x h.far h.hi (e.close hp hu hz hz' hx hx') _ _ _ _ (d.window e h hd hd' hj hh hh' hi hk),?_⟩
  rw [one_mul,Real.rpow_neg_one,← one_div]
  exact one_div_le_one_div_of_le ((mul_pos d.exponents.pos d.pos).trans_le hl)
    (by linarith [h.lo,d.positive])

end ArrayChowla.Ladder
end
end

-- Chowla.Archimedean.Blocks
/-! # Separation and the Mellin interval budget -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.MarkedGraph.Blocks

variable {X h : ℕ} {V : Finset ℕ} {l r : ℕ → ℕ} {Q K : ℝ}
  (b : Blocks X h (fun x : V => x.val))
include b

theorem endpoints {i : ℕ} (hi : i ∈ V) : X ≤ i ∧ i < 2*X :=
  b.extent ⟨i,hi⟩

theorem separate_windows {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j) :
    Disjoint (Ico i (i+h)) (Ico j (j+h)) := by
  have hs : i+100*h ≤ j ∨ j+100*h ≤ i :=
    b.sep ⟨i,hi⟩ ⟨j,hj⟩ (fun e => hij (congrArg Subtype.val e))
  intro t ht ht' n hn
  have h₁ := mem_Ico.mp (ht hn)
  have h₂ := mem_Ico.mp (ht' hn)
  omega

theorem volume (hh : h ≤ X) : V.card*h ≤ 2*X := by
  have hd : Set.PairwiseDisjoint (↑V) (fun i => Ico i (i+h)) :=
    fun _ hi _ hj hij => b.separate_windows hi hj hij
  have hu : V.biUnion (fun i => Ico i (i+h)) ⊆ Ico X (3*X) := by
    intro n hn
    obtain ⟨i,hi,hni⟩ := mem_biUnion.mp hn
    obtain ⟨hi₁,hi₂⟩ := b.endpoints hi
    rw [mem_Ico] at hni ⊢
    omega
  have hcard := card_le_card hu
  rw [card_biUnion hd] at hcard
  simpa [Nat.card_Ico, show 3*X-X = 2*X by omega] using hcard

theorem windows (hh : h ≤ X) (hr : ∀ i ∈ V, i ≤ l i ∧ r i ≤ i+h) :
    Mellin.Windows V (fun i => Ico (l i) (r i)) X := by
  constructor
  · intro i hi j hj hij
    exact Disjoint.mono (Ico_subset_Ico (hr i hi).1 (hr i hi).2)
      (Ico_subset_Ico (hr j hj).1 (hr j hj).2) (b.separate_windows hi hj hij)
  · intro i _
    simpa only [coe_Ico] using (Set.ordConnected_Ico (a := l i) (b := r i))
  · intro i hi n hn
    have h₁ := b.endpoints hi
    have h₂ := hr i hi
    rw [mem_Ico] at hn
    exact ⟨by exact_mod_cast (show X ≤ n by omega),by exact_mod_cast (show n ≤ 3*X by omega)⟩

theorem volume_mul (hh : h ≤ X) (hq : 2 ≤ Q) (hk : K ≤ Q) (hl : Q^20 ≤ h) :
    V.card * Q^5 * K ≤ (X:ℝ) := by
  have h₁ : 2 * (Q^5 * K) ≤ (h:ℝ) := by
    have h₀ : 1 ≤ Q := by linarith
    have h₂ : Q^5*K ≤ Q^6 := by rw [pow_succ Q 5]; gcongr
    calc
      _ ≤ 2*Q^6 := by gcongr
      _ ≤ Q*Q^6 := by gcongr
      _ = Q^7 := (pow_succ' Q 6).symm
      _ ≤ Q^20 := pow_le_pow_right₀ h₀ (by decide)
      _ ≤ _ := hl
  have h₂ : (V.card:ℝ)*h ≤ 2*X := by exact_mod_cast b.volume hh
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg V.card)]

end ArrayChowla.MarkedGraph.Blocks
end
end

-- Chowla.Archimedean.Transfer
/-! # Application of the periodic Mellin estimate -/

noncomputable section
noncomputable section
open Filter Finset

namespace ArrayChowla.Terminal
open Ladder Levels.Band PrimeTwist MarkedArithmetic

variable {a b B C : ℝ} {D : Scene} {j k : ℕ}

theorem outer_band (D : Scene) : D.U = dyadicPrimes D.Q := by
  ext p
  rw [Scene.U,Law.mem_primes,mem_dyadicPrimes]
  exact ⟨fun ⟨⟨hl,hu⟩,hp⟩ => ⟨by exact_mod_cast hl,by exact_mod_cast hu,hp⟩,
    fun ⟨hl,hu,hp⟩ => ⟨⟨by exact_mod_cast hl,by exact_mod_cast hu⟩,hp⟩⟩

theorem dyadic_bounds {P Q : ℕ} {H : ℝ} {S : Finset ℕ}
    (hp : 2 ≤ P) (hpq : (P:ℝ) ≤ Q) (hh : 1 ≤ H)
    (hs : S ⊆ Law.primes Q) (hm : 1/H ≤ mass S) :
    BandBounds S P Q H := by
  refine ⟨fun _ hv => (Law.mem_primes.mp (hs hv)).2,?_,hm,
    by exact_mod_cast (show 1 ≤ P by omega),hpq,hh⟩
  intro p hv
  obtain ⟨hl,hu⟩ := (Law.mem_primes.mp (hs hv)).1
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem tagged_eq (D : Scene) :
    @Mellin.tagged _ D.sig D.S (dyadicPrimes D.Q) D.j =
    fun n => (@F _ D.sig D.S (mark D.U) D.j n : ℂ) := by
  let _ : Signal 0 := D.sig
  ext1 n
  rw [← outer_band, Mellin.tagged, F, mul_right_comm]

theorem terminal_archimedean (hw : D.Window a b B C)
    (h : ArchSpace D.x D.j k a B C) (hb : 100 ≤ b)
    (ht : @Mellin.Target _ D.sig ℕ D.X k |B| (rate D.X (k+2)) D.j) :
    D.Archimedean k := by
  have hpg := ArchSpace.posP hw
  have hgap := h.gap hw hb
  have hpq : (D.P:ℝ) ≤ D.Q := by linarith
  have hH : 1 ≤ (R D.x)^5 := one_le_pow₀ hw.scale
  have h₁ := dyadic_bounds hw.posP le_rfl hH hw.primes hw.massP
  have h₂ : BandBounds (dyadicPrimes D.Q) D.P D.Q ((R D.x)^5) := by
    rw [← outer_band]
    exact dyadic_bounds hw.posP hpq hH (Finset.Subset.refl _) hw.massQ
  have hd : Disjoint D.S (dyadicPrimes D.Q) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hl := (Law.mem_primes.mp (hw.primes hp)).1.2
    have hu := (mem_dyadicPrimes.mp hq).1
    exact (show (p:ℝ) < 2*D.P by exact_mod_cast hl).not_ge (hgap.trans hu)
  intro V hv t ht' l r q ψ hl hq hψ hf
  have hht := h.small hw
  have ht'' : |t| ≤ (D.X:ℝ)^(k:ℝ) := by rwa [Real.rpow_natCast]
  have hm := hv.volume_mul hht (by exact_mod_cast hw.posQ)
    ((h.period_lt hw).le.trans hpq) (by exact_mod_cast hw.length)
  have hlog : Real.log D.Q ≤ |B| * R D.X :=
    hw.upperQ.trans (mul_le_mul (le_abs_self _) h.r_lower (by linarith [hw.scale]) (abs_nonneg _))
  have hi := ht h₁ h₂ hpq hd (h.q_lower hw hb) (h.q_upper hw)
    hlog (h.coeff.trans h.save) (rate_ge_one h.scale k)
    (h.period_lt hw) h.period_le ht'' (hv.windows hht hl) hm q ψ hq hψ hf
  rw [tagged_eq D] at hi
  exact hi.trans h.budget

/-- Uniform in the two dyadic prime ranges and lengths at each fixed
depth and rate exponent. -/
theorem archimedean_of_target (ha : 0 < a) (hb : 100 ≤ b)
    (ht : ∀ᶠ d in arrays, @Mellin.Target _ d.sig ℕ d.x k |B| (rate d.x (k+2)) j) :
    ∀ᶠ D in scenes a b B C j, D.Archimedean k := by
  filter_upwards [window,large_x.eventually (arch_space ha B C j k),
    large_spot.eventually (shift_arrays ht 1)] with D hw h hu
  have hh : ArchSpace D.x D.j k a B C := hw.2.symm ▸ h
  have hx := hw.1.large
  have hX : D.x ≤ D.X := Nat.le_ceil _
  have hx' : (D.X:ℝ) ≤ 2*D.x := by
    unfold Scene.X
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ D.x)]
  have hlog : |Real.log D.X - Real.log D.x| ≤ 1 * R D.x := by
    have h₁ := Real.log_le_log (zero_lt_one.trans hh.positive) hx'
    rw [Real.log_mul (by norm_num) (by linarith)] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr hh.log_lower)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hh.scale]
  refine terminal_archimedean hw.1 hh hb ?_
  rw [hw.2]
  exact hu D.X (show D.x/8 ≤ D.X by linarith) hh.r_upper hlog

end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Twist
/-! # Exclusion of a common Archimedean frequency -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph


variable {a b B C : ℝ} {j : ℕ}

theorem archimedean (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 100 ≤ b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, D.Archimedean k :=
  archimedean_of_target ha hb (Mellin.eventually_target hGRH ℕ k |B| (Nat.cast_nonneg _) j (k+2))

end ArrayChowla.Terminal
end
end

-- Chowla.Pair.Center
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

variable {s d : ℕ} (G : Geometry s d)

/-- Project a lifted group element before reduction modulo the lattice. -/
def see (i : Bool) : (square G).RealGroup →* G.model.RealGroup :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := (square G).filtration.lowerCentralSeries_eq_bot)
    (hM := G.model.filtration.lowerCentralSeries_eq_bot)
    (liePiEval (M := fun _ : Bool => G.L) i)

/-- Lift a central translation on just one coordinate. -/
def put (i : Bool) (z : G.model.RealGroup) : (square G).RealGroup :=
  ⟨(LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord⟩

theorem see_put (i : Bool) (z : G.model.RealGroup) : see G i (put G i z) = z := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)
    ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord) = z.coord
  generalize z.coord = v
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] ((Pi.single i x : Bool → G.L) i) = r ⊗ₜ[ℚ] x
    rw [Pi.single_eq_same]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem see_other {i j : Bool} (hij : j ≠ i) (z : G.model.RealGroup) :
    see G j (put G i z) = 1 := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (liePiEval (M := fun _ : Bool => G.L) j)
    ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord) = 0
  generalize z.coord = v
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] ((Pi.single i x : Bool → G.L) j) = 0
    rw [Pi.single_eq_of_ne hij,TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem coordinate_ext {g g' : (square G).RealGroup}
    (h : ∀ i, see G i g = see G i g') : g = g' := by
  have proj (v : ℝ ⊗[ℚ] (Bool → G.L)) (i : Bool) :
      TensorProduct.piRight ℚ ℝ ℝ (fun _ : Bool => G.L) v i =
        realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i) v := by
    induction v using TensorProduct.inductionOn with
    | tmul r x => rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  apply NilpotentLieBCHGroup.ext
  apply (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Bool => G.L)).injective
  funext i
  rw [proj,proj]
  exact congrArg (fun x : G.model.RealGroup => x.coord) (h i)

theorem put_commute (i : Bool) (z : G.model.RealGroup) (hz : ∀ x, Commute z x)
    (x : (square G).RealGroup) : Commute (put G i z) x := by
  apply coordinate_ext G
  intro j
  rw [map_mul,map_mul]
  by_cases h : j = i
  · subst j
    rw [see_put]
    exact hz _
  · rw [see_other G h,one_mul,mul_one]

theorem put_mem (i : Bool) (K : LieSubalgebra ℚ (Bool → G.L))
    (hK : ∀ x : G.L, x ∈ LieAlgebra.center ℚ G.L → (Pi.single i x : Bool → G.L) ∈ K)
    (z : G.model.RealGroup)
    (hz : z.coord ∈ (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ) :
    (put G i z).coord ∈ realificationLieSubalgebra K := by
  have hm : (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ ≤
      (K.toSubmodule.baseChange ℝ).comap
        ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ) := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 (show Pi.single i x ∈ K.toSubmodule from hK x hx)
  exact hm hz

/-- The nontrivial vertical character at either endpoint rules out the
corresponding rational coordinate center in the comparison subgroup.
No relation is needed between the two characters. -/
theorem central_excludes {A D : Nil G} (hA : VerticalTest A) (hD : VerticalTest D)
    (K : LieSubalgebra ℚ (Bool → G.L))
    (view : Bool → (square G).Space → G.model.Space)
    (hview : ∀ i z x, view i (z • x) = see G i z • view i x)
    (F : (square G).Space → ℂ)
    (hF : ∀ x, F x = A.observable (view false x) * star (D.observable (view true x)))
    (hAvoid : ∀ z : (square G).RealGroup, z.coord ∈ realificationLieSubalgebra K →
      (∀ x, Commute z x) → ∀ c : ℂ, (∀ x, F (z • x) = c * F x) → c = 1) :
    Excludes K := by
  intro i hK
  cases i with
  | false =>
    obtain ⟨z,hz,hz',c,hc,he⟩ := hA
    apply hc
    apply hAvoid (put G false z) (put_mem G false K hK z hz) (put_commute G false z hz')
    intro x
    rw [hF,hF,hview,hview,see_put,see_other G (by decide : true ≠ false),one_smul,he,mul_assoc]
  | true =>
    obtain ⟨z,hz,hz',c,hc,he⟩ := hD
    have hc' : star c ≠ 1 := by
      intro h
      exact hc (by simpa using congrArg star h)
    apply hc'
    apply hAvoid (put G true z) (put_mem G true K hK z hz) (put_commute G true z hz')
    intro x
    rw [hF,hF,hview,hview,see_put,see_other G (by decide : false ≠ true),one_smul,he,star_mul]
    ring

end ArrayChowla.Pair
end
end

-- Chowla.Pair.Reduction
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

variable {s d : ℕ}

/-- The fixed product topology; the rational basis is the product
basis used for Small and Split. -/
def doubled (G : Geometry s d) : Geometry s (Fintype.card (Σ _ : Bool, Fin d)) := by
  let : FiniteDimensional ℚ (Bool → G.L) := (square G).basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Bool → G.L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Bool → G.L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (Bool → G.L)) := by
    let B := (square G).basis.baseChange ℝ
    have hc : Continuous B.equivFun :=
      IsModuleTopology.continuous_of_linearMap B.equivFun.toLinearMap
    exact T2Space.of_injective_continuous B.equivFun.injective hc
  exact { L := Bool → G.L, model := square G }

/-- The part of product formation used here. In particular, the orbit
identity is coefficientwise, and the observable identity holds at all
points of the product space. -/
def Products (s a : ℕ) : Prop :=
  ∀ {d : ℕ} (G : Geometry s d) {r : ℝ} (A D : Nil G), 2 ≤ r →
  A.ComplexityLE r → D.ComplexityLE r → A.normBound ≤ 1 → D.normBound ≤ 1 →
  ∃ (T : Nil (doubled G)) (view : Bool → (square G).Space → G.model.Space),
    T.ComplexityLE ((r+a)^a) ∧
    (∀ i z x, view i (z • x) = see G i z • view i x) ∧
    (∀ x, T.observable x = A.observable (view false x) * star (D.observable (view true x))) ∧
    (∀ x, T.eval x = A.eval x * star (D.eval x)) ∧
    (∀ i, VectorPolynomial.map
      ((realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)).toLinearMap.restrictScalars ℚ)
      T.orbit.log = (if i then D.orbit else A.orbit).log)

/-- In the range of the product theorem, this budget also dominates
both periods and the density loss from the residue-class selection. -/
theorem period_budget {r : ℝ} {a : ℕ} (hr : 2 ≤ r) (ha : 2 ≤ a) :
    4*r ≤ (r+a)^a := by
  have ha' : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  exact (show 4*r ≤ (r+a)^2 by nlinarith [sq_nonneg r]).trans
    (pow_le_pow_right₀ (by linarith) ha)

def sample {G : Geometry s d} (A : Nil G) (n : ℕ) : ℂ := A.eval (fun _ => n)

theorem sample_bound {G : Geometry s d} (A : Nil G) (hA : A.normBound ≤ 1) (n : ℕ) :
    ‖sample A n‖ ≤ 1 :=
  (A.norm_eval_le _).trans (by exact_mod_cast hA)

theorem sample_progression {G : Geometry s d} (A : Nil G) (b q t : ℕ) :
    (StepDrop.restrict G.model A (↑(q*b)) q).eval (fun _ => t) = sample A (q*(b+t)) := by
  rw [restrict_eval]
  simp [sample,mul_add]

theorem path_aligned {G : Geometry s d} (g : JointPath G) (i : Bool) (A : Nil G)
    (b q : ℕ)
    (he : VectorPolynomial.map
      ((realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)).toLinearMap.restrictScalars ℚ)
        g.coord.val = (StepDrop.restrict G.model A (↑(q*b)) q).orbit.log) :
    Aligned G g i b q A := by
  unfold Aligned
  rw [he]
  change (pull G.model.filtration.realification (((q*b : ℕ) : ℤ) : ℚ)
    q (traj G.model A)).coord.val = _
  rw [Int.cast_natCast]

/-- The full output before assuming either endpoint has a vertical
character.  We keep the biased progression and the precise test on
which the central-direction criterion was applied. -/
def Factored (G : Geometry s d) (h u v p q : ℕ) (A D : Nil G) (H R : ℝ) : Prop :=
  ∃ b : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
    ∃ (K : LieSubalgebra ℚ (Bool → G.L)) (T : Nil (doubled G))
      (view : Bool → (square G).Space → G.model.Space),
      Small (square G) K R ∧ Avoids (doubled G).model T K ∧
      Split (square G) (traj (doubled G).model T) K H R ∧
      Aligned G (traj (doubled G).model T) false b q A ∧
      Aligned G (traj (doubled G).model T) true b p D ∧
      (∀ i z x, view i (z • x) = see G i z • view i x) ∧
      (∀ x, T.observable x = A.observable (view false x) * star (D.observable (view true x))) ∧
      ∃ (ρ : ℝ) (m n : ℕ), ρ ≤ R ∧ T.ComplexityLE ρ ∧ 0 < m ∧ (m:ℝ) ≤ exp ρ ∧
        exp (-ρ)*H ≤ n ∧ (n:ℝ) ≤ exp ρ*H ∧ Bias (doubled G).model T 0 m n ρ

theorem Factored.compared {G : Geometry s d} {h u v p q : ℕ} {A D : Nil G} {H R : ℝ}
    (hf : Factored G h u v p q A D H R) (hA : VerticalTest A) (hD : VerticalTest D) :
    Compared G h u v p q A D H R := by
  obtain ⟨b,h₁,h₂,h₃,h₄,K,T,view,hK,hAvoid,hS,hL,hU,hview,hobs,_⟩ := hf
  have hE := central_excludes G hA hD K view hview T.observable hobs hAvoid
  exact ⟨b,h₁,h₂,h₃,h₄,K,_,hK,hE,hS,hL,hU⟩

def Factorization (s C : ℕ) : Prop :=
  ∀ {d h u v N p q : ℕ} {Q r δ : ℝ} {G : Geometry s d} {f g : Word} {A D : Nil G},
    ∀ (w : Fin d → ℕ),
    (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
    Native G h r u f A → Native G h r v g D →
    0 < Q → Q ≤ q → 2 ≤ r → exp (-r) ≤ δ → exp ((r+C)^C) ≤ width h Q →
    δ * width h Q ≤ ‖overlap N f g p q‖ →
    Factored G h u v p q A D (width h Q) ((r+C)^C)

theorem Factorization.comparison {C : ℕ} (h : Factorization s C) : Comparison s C := by
  intro d h₀ u v N p q Q r δ G f g A D w hw hf hg hA hD hQ hq hr hδ hH he
  exact (h w hw hf hg hQ hq hr hδ hH he).compared hA hD

/-- The one-edge comparison from a product construction and the
univariate central-direction criterion. -/
theorem factor_of_products {a c : ℕ} (ha : 2 ≤ a) (product : Products s a)
    (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Factorization s C := by
  obtain ⟨C,hC,hcost⟩ := StepDrop.compose a c
  refine ⟨C,hC,?_⟩
  intro d h₀ u v N p q Q r δ G f g A D w hw hf hg hQ hq hr hδ hH he
  let R := (r+a)^a
  let H := width h₀ Q
  have hr₀ : 0 ≤ r := by linarith
  have hR : 4*r ≤ R := period_budget hr ha
  have hR₁ : 1 ≤ R := by linarith
  have hcost' : (R+c)^c ≤ (r+C)^C := hcost r hr₀
  have hH' : exp ((R+c)^c) ≤ H := (exp_le_exp.mpr hcost').trans hH
  have hH₁ : 1 ≤ H := (one_le_exp_iff.mpr (show 0 ≤ (R+c)^c from
    (zero_le_one.trans hR₁).trans (StepDrop.growth hc (zero_le_one.trans hR₁)))).trans hH'
  have hH₀ : 0 < H := zero_lt_one.trans_le hH₁
  have hδ₀ : 0 < δ := (exp_pos _).trans_le hδ
  obtain ⟨b,m,n,h₁,h₂,h₃,h₄,hm,hm',hn,hn',hs⟩ :=
    cofactor (A := sample A) (D := sample D) (r := r) (u := u) (v := v)
      hf.data hg.data hQ hq hH₁ (mul_pos hδ₀ hH₀) he
  have hb (i : ℕ) : ‖pair (sample A) (sample D) p q (b+m*i)‖ ≤ 1 := by
    rw [MarkedGraph.pair,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sample_bound A hf.norm _)).trans
      (sample_bound D hg.norm _)
  obtain ⟨hmR,hnL,hnR,hbias⟩ := density (by linarith : 1 ≤ r) hR hδ hH₀ hm' hn hn' hb hs
  let A' := StepDrop.restrict G.model A (↑(q*b)) q
  let D' := StepDrop.restrict G.model D (↑(p*b)) p
  obtain ⟨T,view,hT,hview,hobs,hev,horb⟩ := product G A' D' hr
    hf.complexity hg.complexity hf.norm hg.norm
  have hB : Bias (doubled G).model T 0 m n R := by
    have heq (i : ℕ) : T.eval (fun _ => (0:ℤ)+m*i) =
        pair (sample A) (sample D) p q (b+m*i) := by
      rw [hev,zero_add,← Nat.cast_mul]
      unfold A' D'
      rw [sample_progression,sample_progression]
      rfl
    unfold Bias
    simp_rw [heq]
    exact hbias
  obtain ⟨W,hW⟩ := adapted (fun _ : Bool => G.model) (fun _ => w) (fun _ => hw)
  obtain ⟨K,hK,hAvoid,hS⟩ := h (doubled G).model W hW T 0 m n R H hR₁ hT hH'
    (by simpa using (mul_pos (exp_pos R) hH₀).le) hm hmR hnL hnR hB
  let y := traj (doubled G).model T
  have hL : Aligned G y false b q A := path_aligned (G:=G) y false A b q (horb false)
  have hU : Aligned G y true b p D := path_aligned (G:=G) y true D b p (horb true)
  exact ⟨b,h₁,h₂,h₃,h₄,K,T,view,hK.mono _ hcost',hAvoid,hS.mono _ hH₀ hcost',hL,hU,
    hview,hobs,R,m,n,(StepDrop.growth hc (zero_le_one.trans hR₁)).trans hcost',
    hT,hm,hmR,hnL,hnR,hB⟩

theorem of_products {a c : ℕ} (ha : 2 ≤ a) (product : Products s a)
    (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Comparison s C := by
  obtain ⟨C,hC,hr⟩ := factor_of_products ha product hc h
  exact ⟨C,hC,hr.comparison⟩

end ArrayChowla.Pair
end
end

-- Chowla.Abelian.Local
/-! # From a synchronized polynomial to a logarithmic twist

The rational phase is periodic on all integers. After absorbing the
constant phase, the smooth part is removed by summation by parts with
a freely chosen right endpoint for each vertex.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Finset Polynomial

namespace ArrayChowla.Abelian

open Sieve (ePhase norm_ePhase)
open Lift.Poly (integerPart Local)
open MarkedGraph (score)
open Levels.Band (F mark)

variable {k h z l r b : ℕ} {B M T : ℝ} {P : ℝ[X]} {f : ℕ → ℂ}

def frequency (T : ℝ) := 2 * Real.pi * T

lemma frequency_bound (T : ℝ) : |frequency T| ≤ 8 * |T| := by
  rw [frequency,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

lemma center_mem (h₁ : z ≤ l) (h₂ : l ≤ z+h) :
    |(l:ℝ) - z| ≤ 100*h := by
  have hl : (z:ℝ) ≤ l := by exact_mod_cast h₁
  have hu : (l:ℝ) ≤ (z:ℝ) + h := by exact_mod_cast h₂
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith [Nat.cast_nonneg (α := ℝ) h]

lemma variation_local (hh : 0 < h) (hl : z ≤ l) (hr : r ≤ z+h)
    (hM : 0 ≤ M) (g : ℝ → ℝ)
    (hg : ∀ u v : ℝ, |u-z| ≤ 100*h → |v-z| ≤ 100*h →
      |g v-g u| ≤ M * |v-u| / (100*h)) :
    ∑ i ∈ range (r-l), ‖ePhase (g (↑(l+(i+1):ℕ))) - ePhase (g (↑(l+i:ℕ)))‖ ≤ 8*M := by
  have hp : 0 < (h:ℝ) := by positivity
  calc
    _ ≤ ∑ _i ∈ range (r-l), 8 * (M/(100*h)) := by
      refine sum_le_sum fun i hi => (phase_lip _ _).trans ?_
      have hi' := mem_range.mp hi
      have hc := hg (l+i:ℕ) (l+(i+1):ℕ) (center_mem (by omega) (by omega))
        (center_mem (by omega) (by omega))
      rw [show (↑(l+(i+1):ℕ):ℝ)-↑(l+i:ℕ) = 1 by push_cast;ring, abs_one,mul_one] at hc
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = (↑(r-l:ℕ):ℝ) * (8 * (M/(100*h))) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (100*h:ℝ) * (8 * (M/(100*h))) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (show r-l ≤ 100*h by omega)
    _ = _ := by field_simp

lemma local_identity (hz : 0 < z) (hn : z ≤ l) (c t : ℝ) (R : ℤ[X]) (g : ℝ → ℝ)
    (he : P.eval (l:ℝ) = c + (integerPart R).eval (l:ℝ) / b +
      t * Real.log ((l:ℝ)/z) + g l) :
    ePhase (P.eval (l:ℝ)) = ePhase (g l) *
      (ePhase (c - t * Real.log z) * ePhase ((integerPart R).eval (l:ℝ) / b)) *
      (l:ℂ)^(((frequency t):ℂ)*Complex.I) := by
  have hl := hz.trans_le hn
  have h : P.eval (l:ℝ) = g l + (c - t * Real.log z) +
      (integerPart R).eval (l:ℝ) / b + t * Real.log l := by
    rw [he,Real.log_div (by positivity) (by positivity)]
    ring
  rw [h,phase_add,phase_add,phase_add,log_phase t hl,frequency]
  ring

/-- The initial interval and its period are both free to depend on the
vertex. Only the frequency of the resulting logarithmic twist is fixed. -/
theorem Test.local_score {rowTag : ℕ} [σ₀ : Signal rowTag] (hf : Test k h z B P f) (hz : 0 < z) (hh : 0 < h)
    (hb : 0 < b) (hM : 0 ≤ M)
    (hloc : Local P k b z (100*h) T M) (S U : Finset ℕ) (j : ℕ) :
    ∃ (l r d : ℕ) (ψ : ℕ → ℂ), z ≤ l ∧ r ≤ z+h ∧ 0 < d ∧ (d:ℝ) ≤ B*b ∧
      Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ‖score S U j h z f‖ ≤ (1+8*M) * ‖∑ n ∈ Ico l r,
        (F S (mark U) j n : ℂ) * ψ n * (n:ℂ)^(((frequency T):ℂ)*Complex.I)‖ := by
  obtain ⟨l,r,d,hl,hlr,hr,hd,hdB,φ,hper,hu,he⟩ := hf.data
  obtain ⟨c,R,g,_,hdec,hg⟩ := hloc
  let ψ (n : ℕ) := φ n * (ePhase (c-T * Real.log z) *
    ePhase ((integerPart R).eval (n:ℝ) / b))
  let v (n : ℕ) := ePhase (g n)
  let a (n : ℕ) := (F S (mark U) j n : ℂ) * ψ n * (n:ℂ)^(((frequency T):ℂ)*Complex.I)
  have hs : score S U j h z f = ∑ n ∈ Ico l r, v n * a n := by
    have hcut : score S U j h z f = ∑ n ∈ Ico l r, (F S (mark U) j n : ℂ)*f n := by
      symm
      refine sum_subset (Ico_subset_Ico hl hr) fun n _ hn => ?_
      rw [he,ite_eq_right hn,mul_zero]
    rw [hcut]
    refine sum_congr rfl fun n hn => ?_
    have h₁ := hl.trans (mem_Ico.mp hn).1
    have h₂ := (mem_Ico.mp hn).2.le.trans hr
    have hid := local_identity (P := P) (b := b) hz h₁ c T R g
      (hdec n (center_mem h₁ h₂)).1
    rw [he,ite_eq_left hn,hid]
    unfold v a ψ
    ring
  obtain ⟨r',_,hr',hp⟩ := prefix_interval a v hlr (fun n => (norm_ePhase _).le)
    (variation_local hh hl hr hM g hg)
  rw [← hs] at hp
  refine ⟨l,r',d*b,ψ,hl,hr'.trans hr,Nat.mul_pos hd hb,?_,?_,?_,hp⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hdB (Nat.cast_nonneg _)
  · have h₁ := periodic_multiple hper (dvd_mul_right d b)
    have h₂ := periodic_multiple (periodic_rational R hb) (dvd_mul_left b d)
    intro n
    unfold ψ integerPart
    rw [h₁ n]
    exact congrArg (fun u => φ n * (ePhase (c-T*Real.log z) * u)) (h₂ n)
  · intro n
    simp only [ψ,norm_mul,norm_ePhase,mul_one]
    exact hu n

end ArrayChowla.Abelian

end

/-! # Summing the synchronized local estimates on separated blocks -/

noncomputable section
open Finset Polynomial
open scoped Classical

namespace ArrayChowla.Abelian
open MarkedGraph
open Lift (Edges Positions countEdges)
open Lift.Poly (LipschitzConclusion Local)
open Terminal (Scene rate)
open Levels (Word)
open Levels.Band (F mark)

variable {D : Scene} {V : Finset ℕ} {k s b : ℕ} {B M R T : ℝ}
  {P : V → ℝ[X]} {f : V → Word} {E : Edges V}

lemma count_vertices (hp : 0 < D.U.card)
    (hpos : Positions E (fun x => position D.h x.val) D.U D.Y D.Q)
    {S : Finset V} (he : D.Y*(D.U.card:ℝ)^2/M ≤ countEdges E S S) :
    D.Y/M ≤ S.card := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (D.U.card:ℝ)^2)
  rw [div_mul_eq_mul_div]
  refine he.trans ?_
  rw [Lift.count_rows]
  calc
    _ ≤ ∑ _i ∈ S, (D.U.card:ℝ)^2 :=
      sum_le_sum fun i _ => by exact_mod_cast hpos.labelling.row_le S i
    _ = _ := by simp

lemma blocks_subset {W : Finset ℕ} (hv : Blocks D.X D.h (fun x : V => x.val))
    (hw : W ⊆ V) : Blocks D.X D.h (fun x : W => x.val) := by
  let g : W → V := fun u => ⟨u.val,hw u.property⟩
  refine ⟨fun u => hv.extent (g u),fun u v huv => hv.sep (g u) (g v) ?_⟩
  exact fun he => huv (Subtype.ext (congrArg (fun i : V => i.val) he))

/-- A large common subgraph contradicts the Archimedean estimate once
the single scalar inequality on the loss is satisfied. -/
theorem synchronized_impossible
    (ha : Scale D.X D.h D.Q) (har : D.Archimedean s) (hp : 0 < D.U.card)
    (hv : Blocks D.X D.h (fun x : V => x.val))
    (hf : ∀ i, Test k D.h i.val B (P i) (f i))
    (hlarge : ∀ i, D.Large B i.val (f i))
    (hpos : Positions E (fun x => position D.h x.val) D.U D.Y D.Q)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hfreq : 8*(M*R*D.Y^(k+1)) ≤ (D.X:ℝ)^s)
    (hloss : 100*B*M*(1+8*(M*R)) < rate D.x s)
    (h : LipschitzConclusion E (fun x => position D.h x.val) P D.U k D.Y
      (100*D.h) R M) : False := by
  let _ : Signal 0 := D.sig
  obtain ⟨S,b,T,he,hb,hbM,hT,hloc⟩ := h
  let W := S.image fun i => i.val
  have hsub : W ⊆ V := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact i.property
  have hc : D.Y/M ≤ W.card := by
    rw [show W.card = S.card from card_image_of_injective S Subtype.val_injective]
    exact count_vertices hp hpos he
  have hperiod : B*M ≤ rate D.x s := by
    have h₁ := one_le_mul_of_one_le_of_one_le hM hR
    nlinarith only [hloss, h₁, one_le_mul_of_one_le_of_one_le hB hM,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ B*M by positivity)]
  have hdata : ∀ u ∈ W, ∃ (l r d : ℕ) (ψ : ℕ → ℂ),
      u ≤ l ∧ r ≤ u+D.h ∧ 0 < d ∧ (d:ℝ) ≤ rate D.x s ∧
      Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      (D.h:ℝ) ≤ B*(1+8*(M*R)) * ‖∑ n ∈ Ico l r,
        (F D.S (mark D.U) D.j n : ℂ) * ψ n * (n:ℂ)^(((frequency T):ℂ)*Complex.I)‖ := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hz := ha.xpos.trans_le (hv.extent i).1
    have hl : Local (P i) k b i.val (100*D.h) T (M*R) := by
      have h' := hloc i hi
      have h₁ : 0 < (D.h:ℝ) := ha.hpos
      change Local (P i) k b ((100*D.h:ℝ)*position D.h i.val) (100*D.h) T (M*R) at h'
      rw [position,mul_div_cancel₀ _ (by positivity : (100:ℝ)*D.h ≠ 0)] at h'
      exact h'
    obtain ⟨l,r,d,ψ,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
      (hf i).local_score hz ha.pos hb (by positivity) hl D.S D.U D.j
    refine ⟨l,r,d,ψ,h₁,h₂,h₃,(h₄.trans
      (mul_le_mul_of_nonneg_left hbM (by positivity))).trans hperiod,h₅,h₆,?_⟩
    rw [mul_assoc]
    exact (hlarge i).corr.trans (mul_le_mul_of_nonneg_left h₇ (by positivity))
  choose! l r q ψ h₁ h₂ h₃ h₄ h₅ h₆ h₇ using hdata
  have ht := (frequency_bound T).trans ((mul_le_mul_of_nonneg_left hT
    (by norm_num : (0:ℝ) ≤ 8)).trans hfreq)
  have hu := har W (blocks_subset (D := D) hv hsub) (frequency T) ht l r q ψ
    (fun u hu => ⟨h₁ u hu,h₂ u hu⟩) (fun u hu => ⟨h₃ u hu,h₄ u hu⟩) h₅ h₆
  have hl := sum_le_sum h₇
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hl
  have hn : 0 < (D.h:ℝ) := ha.hpos
  have hX : 0 < (D.X:ℝ) := by exact_mod_cast ha.xpos
  have hend : (D.X:ℝ)/(100*M) ≤ B*(1+8*(M*R))*(D.X/rate D.x s) := by
    calc
      _ = D.Y/M*(D.h:ℝ) := by rw [Scene.Y,height,position];field_simp
      _ ≤ W.card*(D.h:ℝ) := mul_le_mul_of_nonneg_right hc hn.le
      _ ≤ _ := hl.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (Terminal.rate_pos ..)] at hend
  linarith only [mul_lt_mul_of_pos_left hloss hX,hend]

end ArrayChowla.Abelian
end
end
