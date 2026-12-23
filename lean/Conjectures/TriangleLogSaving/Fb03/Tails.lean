import Conjectures.TriangleLogSaving.Fb03.Layers
import Conjectures.TriangleLogSaving.Fb03.Local
import Conjectures.TriangleLogSaving.Fb03.Mass
import Conjectures.TriangleLogSaving.Fb03.TailBound
import Conjectures.TriangleLogSaving.Fb03.Line
import Conjectures.TriangleLogSaving.Fb03.Lift
import Conjectures.TriangleLogSaving.Fb03.Schur

noncomputable section
namespace Rect
open Finset Filter Real
open scoped Classical BigOperators

variable {X U : ℕ}

private theorem subsize (X : ℕ) : ((E X).card:ℝ) ≤ X := by
  have h : (E X).card ≤ X := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico];omega
  exact_mod_cast h

private theorem line_total (h : Prepared X)
    {q r : ℕ} (hq : q ∈ Ioc U (limitQ X)) (hr : r ∈ Ioc U (limitQ X)) :
    (∑ n ∈ E X, ∑ a ∈ pool X, ∑ b ∈ pool X, |massLine X q r n a b|) ≤
      Y X * (1000 * X * ((Y X:ℝ)/log X)^2) * mass q r +
      (X:ℝ) * ((pool X).card:ℝ)^2 * Y X/(log X)^2000 := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hq
  obtain ⟨h3,h4⟩ := mem_Ioc.mp hr
  have h5 := line_bound h q r (by omega) h2 (by omega) h4
  have h6 := gram_lift h q r (by omega) h2 (by omega) h4
  have h7 : 0 < log X := zero_lt_one.trans_le h.1
  refine (sum_le_sum (fun n _ => sum_le_sum (fun a _ => sum_le_sum (fun b _ => h5 n a b)))).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [mul_assoc (Y X:ℝ)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left h6 (by positivity)
  calc
    _ = ((E X).card:ℝ)*((pool X).card:ℝ)^2 * Y X/(log X)^2000 := by ring
    _ ≤ _ := by gcongr; exact_mod_cast subsize X

private theorem sum_budget (h : Prepared X) {δ : ℝ} (hδ : 0 < δ)
    (hm : (∑ q ∈ Ioc U (limitQ X), ∑ r ∈ Ioc U (limitQ X), mass q r) ≤ δ)
    (hl : 1/δ ≤ log X) :
    (∑ n ∈ E X, budget U X n) ≤ 1100 * X * (Y X:ℝ)^3 * δ / (log X)^2 := by
  let I := Ioc U (limitQ X)
  have hL := zero_lt_one.trans_le h.1
  have hsz : (I.card:ℝ)^2 ≤ (log X)^1000 := by
    refine le_trans ?_ h.2.2.1
    exact_mod_cast (Nat.pow_le_pow_left (show I.card ≤ limitQ X by
      unfold I; rw [Nat.card_Ioc];omega) 2)
  have hp : ((pool X).card:ℝ) ≤ 8*Y X/log X :=
    (le_div_iff₀ hL).mpr h.2.2.2.2.2.2.2.1
  have hi : 1/(log X)^1000 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    exact ((div_le_iff₀' hδ).mp hl).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ h.1 (by decide)) hδ.le)
  unfold budget
  rw [sum_comm]
  simp_rw [sum_comm (s := E X) (t := Ioc U (limitQ X))]
  refine (sum_le_sum fun q hq => sum_le_sum fun r hr => line_total h hq hr).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [← mul_assoc (I.card:ℝ), ← sq]
  have he : (I.card:ℝ)^2 * ((X:ℝ) * ((pool X).card:ℝ)^2 * Y X/(log X)^2000) ≤
      64 * X * (Y X:ℝ)^3 * δ / (log X)^2 := by
    calc
      _ ≤ (log X)^1000 * ((X:ℝ)*(8*Y X/log X)^2 * Y X/(log X)^2000) := by gcongr
      _ = 64 * X * (Y X:ℝ)^3 * (1/(log X)^1000) / (log X)^2 := by field_simp; ring
      _ ≤ _ := by gcongr
  have ht := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (Y X:ℝ) * (1000 * X * ((Y X:ℝ)/log X)^2) by positivity)
  refine (add_le_add ht he).trans ?_
  have hmain :
      (Y X:ℝ) * (1000*X*((Y X:ℝ)/log X)^2) * δ =
        1000 * X * (Y X:ℝ)^3 * δ / (log X)^2 := by ring
  rw [hmain, ← add_div]
  exact div_le_div_of_nonneg_right
    (by nlinarith only [show 0 ≤ (X:ℝ) * (Y X:ℝ)^3*δ by positivity]) (by positivity)

private theorem schur_sum (h : Prepared X) (U : ℕ) :
    (∑ n ∈ E X, normCut n (tail U X n))^2 * log X ≤
       (X:ℝ) * ((pool X).card * 4 * ∑ n ∈ E X, budget U X n) := by
  have hl := zero_le_one.trans h.1
  rw [mul_sum]
  have hp := sum_le_sum fun n hn => cut_bound h U n hn
  have hz := sq_sum_le_card_mul_sum_sq (s := E X) (f := fun n => normCut n (tail U X n))
  calc
    _ ≤ ((E X).card * ∑ n ∈ E X, normCut n (tail U X n)^2) * log X :=
         mul_le_mul_of_nonneg_right hz hl
    _ ≤ _ := by
      rw [mul_assoc, sum_mul]
      exact mul_le_mul (subsize _) hp
        (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) hl) (by positivity)

private theorem pay {x m l y δ : ℝ} (hl : 0 < l)
    (hm' : m*l ≤ 8*y) (hy : 0 ≤ y) (hs : y^2 ≤ 8*x) (hδ : 0 ≤ δ) :
    l^3 * (x * (m*4 * (1100*x*y^3*δ/l^2))) ≤ 3000000 * δ * (x^2)^2 := by
  calc
    _ = 4400*x^2*δ*y^3*(m*l) := by field_simp; ring
    _ ≤ 4400*x^2*δ*y^3*(8*y) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = 35200*δ*x^2*(y^2)^2 := by ring
    _ ≤ 35200*δ*x^2*(8*x)^2 := by gcongr
    _ ≤ _ := by nlinarith only [show 0 ≤ δ*x^4 by positivity]

theorem small_tail (prepare_pool : ∀ᶠ X : ℕ in atTop, Prepared X) : TailSmall := by
  intro ε hε
  let δ := ε^2 / 3000000
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨U,hu⟩ := tail_mass mass_mul mass_prime δ hd
  refine ⟨U,?_⟩
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [prepare_pool, ht.eventually (eventually_ge_atTop (1/δ))] with X h hL
  have hl := zero_lt_one.trans_le h.1
  have he := sum_budget h hd (hu (limitQ X)) hL
  have h1 := schur_sum h U
  apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) (by positivity)
  calc
    _ = (log X)^3 * ((∑ n ∈ E X, normCut n (tail U X n))^2 * log X) := by ring
    _ ≤ (log X)^3 * (X * ((pool X).card * 4 * ∑ n ∈ E X, budget U X n)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (log X)^3 * (X * ((pool X).card * 4 * (1100*X*(Y X:ℝ)^3*δ/(log X)^2))) := by gcongr
    _ ≤ 3000000 * δ * ((X:ℝ)^2)^2 := pay
      hl h.2.2.2.2.2.2.2.1 (by positivity) h.2.2.2.2.1 hd.le
    _ = _ := by unfold δ; ring

end Rect
end
