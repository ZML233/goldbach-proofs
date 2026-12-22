import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.SieveParity.KloostermanGeneralWeilBound

/- Translate the affine progression to an interval and subtract its exact
zero frequency. The nonzero-frequency estimate adapts the proof of
BettinChandee.incomplete_kloosterman_basic by zhilizeng6648 in the verified
module IncompleteKloosterman (lines 621–669). The original mean and the
translated zero coefficient agree by multiplication and inversion on units. -/

section
noncomputable section
namespace Phi
open Finset
def E (q : ℕ) (z : ℤ) :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (q : ℂ))
def C (q : ℕ) [NeZero q] (A : ℤ) := (∑ x : (ZMod q)ˣ, E q (A * ((x : ZMod q).val : ℤ))) / (q : ℂ)
def V (L : ℕ) (w : ℕ → ℂ) := ‖w 0‖ + ∑ i ∈ Finset.range (L-1), ‖w (i+1) - w i‖
def F (q : ℕ) [NeZero q] (k : ℕ) (A b : ℤ) (j : ℕ) :=
  let z : ZMod q := (k : ZMod q) * (j : ZMod q) + (b : ZMod q)
  if IsUnit z then E q (A * (z⁻¹.val : ℤ)) else 0
def B (q : ℕ) := 2 * ((q.divisors.card : ℝ)^2) * (Real.log q + 1) * Real.sqrt q
end Phi
end
end

section
noncomputable section
namespace Phi
open Finset BettinChandee Conjectures.SieveParity.KloostermanGeneralWeilBound_aux
open private gcd_sub_right_of_dvd sum_Ico_sqrt_gcd_div_le from Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman

lemma sumz (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    ∑ u : ZMod q, f u = ∑ k ∈ Finset.range q, f (k : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm

theorem centered {q : ℕ} [NeZero q] (hq : 1 ≤ q) (α L : ℤ) (N : ℕ) :
    ‖incompleteReciprocal q α L N - (N:ℂ) * (completeKloosterman q 0 α / (q:ℂ))‖ ≤ B q := by
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    set g : ℕ := Nat.gcd α.natAbs q
    have hgq : g ∣ q := Nat.gcd_dvd_right α.natAbs q
    have hnonzero :
        (q : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 q,
            ‖intervalFourier q (L : ℤ) N (k : ZMod q)‖ * ‖completeKloosterman q (-(k : ZMod q)) α‖ ≤
          2 * ((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ) := by
      have hterm : ∀ k ∈ Finset.Ico 1 q,
          ‖intervalFourier q (L : ℤ) N (k : ZMod q)‖ * ‖completeKloosterman q (-(k : ZMod q)) α‖ ≤
            (q : ℝ) * ((Nat.divisors q).card : ℝ) * Real.sqrt (q : ℝ) *
              (((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) * Real.sqrt (Nat.gcd k g : ℝ)) := by
        intro k hk
        obtain ⟨hk1, hkq⟩ := Finset.mem_Ico.mp hk
        have hif := intervalFourier_norm_le_reciprocals (q := q) (L : ℤ) N k (by omega) hkq
        have hweil := completeKloosterman_weil_bound q (-(k : ZMod q)) α
        have hval : (-(k : ZMod q)).val = q - k := by
          have h1 : (-(k : ZMod q)) = ((q - k : ℕ) : ZMod q) := by
            have : ((k : ZMod q) + ((q - k : ℕ) : ZMod q)) = 0 := by
              rw [← Nat.cast_add, Nat.add_sub_of_le hkq.le, ZMod.natCast_self]
            exact (eq_neg_of_add_eq_zero_right this).symm
          rw [h1, ZMod.val_natCast_of_lt (by omega)]
        have hgcd_eq : Nat.gcd (Nat.gcd (-(k : ZMod q)).val α.natAbs) q = Nat.gcd k g := by
          rw [hval, Nat.gcd_assoc]; exact gcd_sub_right_of_dvd hkq.le hgq
        rw [hgcd_eq, Real.sqrt_mul (Nat.cast_nonneg _)] at hweil
        calc _ ≤ _ := mul_le_mul hif hweil (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hrefl :
          ∑ k ∈ Finset.Ico 1 q, (((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) * Real.sqrt (Nat.gcd k g : ℝ)) =
            2 * ∑ k ∈ Finset.Ico 1 q, (k : ℝ)⁻¹ * Real.sqrt (Nat.gcd k g : ℝ) := by
        simp_rw [add_mul]; rw [Finset.sum_add_distrib]
        have heq : ∑ k ∈ Finset.Ico 1 q, ((q - k : ℕ) : ℝ)⁻¹ * Real.sqrt (Nat.gcd k g : ℝ) =
            ∑ k ∈ Finset.Ico 1 q, ((q - k : ℕ) : ℝ)⁻¹ * Real.sqrt (Nat.gcd (q - k) g : ℝ) :=
          Finset.sum_congr rfl fun k hk => by rw [gcd_sub_right_of_dvd (Finset.mem_Ico.mp hk).2.le hgq]
        have hsr := Finset.sum_Ico_reflect (fun n : ℕ => (n : ℝ)⁻¹ * Real.sqrt (Nat.gcd n g : ℝ)) 1
          (m := q) (n := q) (by omega)
        simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hsr
        rw [heq, hsr]; ring
      have hqne : (q : ℝ) ≠ 0 := by positivity
      calc
        _ ≤ (q : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 q,
              (q : ℝ) * ((Nat.divisors q).card : ℝ) * Real.sqrt (q : ℝ) *
              (((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) * Real.sqrt (Nat.gcd k g : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = ((Nat.divisors q).card : ℝ) * Real.sqrt (q : ℝ) *
              (2 * ∑ k ∈ Finset.Ico 1 q, (k : ℝ)⁻¹ * Real.sqrt (Nat.gcd k g : ℝ)) := by
            rw [← Finset.mul_sum, hrefl]; field_simp [hqne]
        _ ≤ ((Nat.divisors q).card : ℝ) * Real.sqrt (q : ℝ) *
              (2 * (((Nat.divisors q).card : ℝ) * (Real.log (q : ℝ) + 1))) := by
            gcongr; exact sum_Ico_sqrt_gcd_div_le q g hq hgq
        _ = _ := by ring
    let f := fun m : ZMod q => intervalFourier q L N m * completeKloosterman q (-m) α
    have h0 : f 0 = (N:ℂ) * completeKloosterman q 0 α := by
      simp [f,intervalFourier]
    have he : incompleteReciprocal q α L N - (N:ℂ) * (completeKloosterman q 0 α / (q:ℂ)) =
        (q:ℂ)⁻¹ * ∑ k ∈ Ico 1 q, f k := by
      rw [incompleteReciprocal_completion,sumz q f,Finset.sum_range_eq_add_Ico _ hq,Nat.cast_zero,h0]
      ring
    rw [he,norm_mul,norm_inv,Complex.norm_natCast]
    refine le_trans ?_ hnonzero
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun _ _ => le_of_eq (norm_mul _ _)
end Phi
end
end

section
noncomputable section
namespace Phi
open Finset Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

lemma eval_E {q : ℕ} [NeZero q] (A : ℤ) (x : ZMod q) :
    E q (A * (x.val:ℤ)) = ZMod.stdAddChar ((A:ZMod q)*x) := by
  have h : (A:ZMod q)*x = ((A * (x.val:ℤ) : ℤ):ZMod q) := by
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [h,ZMod.stdAddChar_coe,E]

theorem reduce {q k : ℕ} [NeZero q] (hk : k.Coprime q) (A b : ℤ) :
    ∃ (d a : ℤ), (∀ j : ℕ, F q k A b j = reciprocalPhase q d ((a:ZMod q)+(j:ZMod q))) ∧
      C q A = completeKloosterman q 0 d / (q:ℂ) := by
  let u := ZMod.unitOfCoprime k hk
  let d : ℤ := ((A:ZMod q) * (↑u⁻¹ : ZMod q)).val
  let a : ℤ := ((↑u⁻¹ : ZMod q) * (b:ZMod q)).val
  have hd : (d:ZMod q) = (A:ZMod q) * (↑u⁻¹ : ZMod q) := by
    unfold d; rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have ha : (a:ZMod q) = (↑u⁻¹ : ZMod q) * (b:ZMod q) := by
    unfold a; rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hu : (u:ZMod q) = k := ZMod.coe_unitOfCoprime k hk
  refine ⟨d,a,?_,?_⟩
  · intro j
    have hz : (k:ZMod q)*j+b = (u:ZMod q)*((a:ZMod q)+j) := by
      rw [ha,mul_add,←mul_assoc,Units.mul_inv,one_mul,hu,add_comm]
    simp only [F,hz,reciprocalPhase]
    generalize ((a:ZMod q)+j) = x
    by_cases hx : IsUnit x
    · rw [ite_eq_left (u.isUnit.mul hx),ite_eq_left hx,eval_E,hd]
      obtain ⟨v,rfl⟩ := hx
      rw [← Units.val_mul,ZMod.inv_coe_unit,ZMod.inv_coe_unit,mul_inv,Units.val_mul,mul_assoc]
    · rw [ite_eq_right hx,ite_eq_right (fun h => hx (isUnit_of_mul_isUnit_right h))]
  · rw [C,completeKloosterman_eq_sum_units]
    apply congrArg (fun x : ℂ => x / (q:ℂ))
    symm
    refine Fintype.sum_equiv ((Equiv.inv (ZMod q)ˣ).trans (Equiv.mulLeft u⁻¹)) _ _ ?_
    intro x
    change _ = E q (A * (((↑(u⁻¹*x⁻¹) : ZMod q).val):ℤ))
    rw [eval_E,hd,zero_mul,zero_add,Units.val_mul,mul_assoc]
end Phi
end
end

section
namespace Phi
open Finset

theorem variation {q L : ℕ} (hq : 2 ≤ q) (w a : ℕ → ℂ)
    (h : ∀ n, ‖∑ j ∈ Finset.range n, a j‖ ≤ B q) :
    ‖∑ j ∈ Finset.range L, w j * a j‖ ≤
      4 * ((q.divisors.card:ℝ)^2) * Real.sqrt q * (1+Real.log q) * V L w := by
  have hb : 0 ≤ B q := by
    have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega) : (1:ℝ) ≤ q)
    unfold B
    positivity
  have hw (n : ℕ) : ‖w n‖ ≤ ‖w 0‖ + ∑ i ∈ range n, ‖w (i+1) - w i‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,← add_assoc]
      calc
        _ = ‖w n + (w (n+1) - w n)‖ := by rw [add_comm (w n),sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add ih le_rfl)
  have ht : ‖w (L-1)‖ ≤ V L w := hw _
  have hs : (∑ i ∈ range (L-1), ‖w (i+1) - w i‖) ≤ V L w :=
    le_add_of_nonneg_left (norm_nonneg _)
  have he := sum_range_by_parts w a L
  simp only [smul_eq_mul] at he
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ V L w * B q + V L w * B q := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul ht (h L) (norm_nonneg _) ((norm_nonneg _).trans ht)
      · refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs hb))
        rw [sum_mul]
        refine sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
    _ = _ := by unfold B; ring
end Phi
end

section
theorem Conjectures.Goldbach.RoughCenteredInversePhasesWithBoundedVariation : (by
  classical
  exact
    ∀ (q k L : ℕ) [NeZero q] (A b : ℤ) (w : ℕ → ℂ),
    2 ≤ q → k.Coprime q →
    let E := fun z : ℤ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (q : ℂ))
    let C := (∑ x : (ZMod q)ˣ, E (A * ((x : ZMod q).val : ℤ))) / (q : ℂ)
    let V := ‖w 0‖ + ∑ i ∈ Finset.range (L-1), ‖w (i+1) - w i‖
    let F := fun j : ℕ =>
      let z : ZMod q := (k : ZMod q) * (j : ZMod q) + (b : ZMod q)
      if IsUnit z then E (A * (z⁻¹.val : ℤ)) else 0
    ‖∑ j ∈ Finset.range L, w j * (F j - C)‖ ≤
      4 * ((q.divisors.card : ℝ)^2) * Real.sqrt q * (1 + Real.log q) * V) := by
  classical
  intro q k L hq A b w h hk E C V F
  refine Phi.variation h w (fun j => Phi.F q k A b j - Phi.C q A) ?_
  obtain ⟨d,a,hf,hc⟩ := Phi.reduce hk A b
  intro n
  simp_rw [hf,hc]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact Phi.centered (by omega : 1 ≤ q) d a n
end
