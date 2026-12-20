import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Family

open Filter Finset Topology
noncomputable section
namespace ProductiveT70


lemma tend_log_nat : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

variable {m : ℕ}

def mass (m X : ℕ) : ℝ :=
  ((box m (Real.log X)).card : ℝ) * (allQ X).card

lemma mass_nonneg (m X : ℕ) : 0 ≤ mass m X := by unfold mass; positivity

lemma allQ_lb (sw : SW) : ∀ᶠ X : ℕ in atTop,
    (X:ℝ)/80 ≤ ((allQ X).card:ℝ) * Real.log X ∧ 0 < ((allQ X).card:ℝ) := by
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (ap_lower sw (b:=1.1) (by norm_num) (by norm_num))
  filter_upwards [he, eventually_ge_atTop 1] with X h hX
  have hp : (0:ℝ) < X := by exact_mod_cast hX
  have hs : (ap X (1.1 * (X:ℝ))).card ≤ (allQ X).card :=
    card_le_card (filter_subset _ _)
  have hL := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
  have hq : (X:ℝ)/80 ≤ ((allQ X).card:ℝ) * Real.log X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hL)
    linarith
  refine ⟨hq,?_⟩
  by_contra! hn
  linarith [mul_nonpos_of_nonpos_of_nonneg hn hL]


lemma box_prod {L c : ℝ} (hm : 1 ≤ m) (hc : 0 < c) (hL : 2 ≤ L)
    (hs : ∀ i : Fin m,
      c * Y m L i ≤ ((T m L i).card:ℝ) * ((exponent m i.val:ℝ) * Real.log L)) :
    c^m * L ^ total m ≤ ((box m L).card:ℝ) *
      ((∏ i : Fin m, (exponent m i.val:ℝ)) * Real.log L ^ m) := by
  have h : (∏ i, c * Y m L i) ≤
      ∏ i, ((T m L i).card:ℝ) * ((exponent m i.val:ℝ) * Real.log L) :=
    prod_le_prod₀ (fun i _ => mul_nonneg hc.le ((by norm_num : (0:ℝ) ≤ 2).trans
      (le_Y hm hL i))) (fun i _ => hs i)
  rw [prod_mul_distrib, prod_Y, prod_const, card_univ, Fintype.card_fin,
    prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h
  rw [box,Fintype.card_piFinset,Nat.cast_prod]
  exact h

lemma box_ap (sw : SW) (hm : 1 ≤ m) :
    ∀ᶠ L : ℝ in atTop, ∀ i : Fin m,
      ((width m - 1)/8) * Y m L i ≤
        ((T m L i).card:ℝ) * ((exponent m i.val:ℝ) * Real.log L) := by
  obtain ⟨hw,hw'⟩ := width_bounds hm
  apply Filter.eventually_all.mpr
  intro i
  have hy : Tendsto (fun L => Y m L i) atTop atTop :=
    tendsto_pow_atTop (n := exponent m i.val) (by unfold exponent; positivity)
  filter_upwards [hy.eventually (ap_lower sw hw hw')] with L h
  rw [← Real.log_pow]
  exact h

lemma move_factor {x y c P R : ℝ} (hc : 0 < c)
    (h : c * x ≤ y * (P * R)) : x ≤ P/c * y * R := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith only [h]

lemma box_lb (sw : SW) (hm : 1 ≤ m) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℝ in atTop,
      L ^ total m ≤ B * (box m L).card * Real.log L ^ m := by
  obtain ⟨hw,hw'⟩ := width_bounds hm
  let c : ℝ := (width m - 1)/8
  let P : ℝ := ∏ i : Fin m, (exponent m i.val : ℝ)
  have hc : 0 < c := by unfold c; linarith
  have hp : 0 < P := prod_pos fun i _ => by unfold exponent; positivity
  refine ⟨P/c^m, by positivity, ?_⟩
  filter_upwards [box_ap sw hm,eventually_ge_atTop 2] with L hs hL
  exact move_factor (pow_pos hc m) (box_prod hm hc hL hs)

lemma density (sw : SW) (hm : 1 ≤ m) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop,
      paramX m X ≤ B * mass m X * Real.log X * Real.log (Real.log X) ^ m := by
  obtain ⟨B,hB,h⟩ := box_lb sw hm
  refine ⟨(4 * 2^m) * B * 80,by positivity,?_⟩
  filter_upwards [tend_log_nat.eventually h,allQ_lb sw,
    tend_log_nat.eventually_ge_atTop 2] with X hb hq hL
  have hll := Real.log_nonneg (show 1 ≤ Real.log X by linarith)
  have hx : (X:ℝ) ≤ 80 * ((allQ X).card:ℝ) * Real.log X := by linarith [hq.1]
  unfold paramX mass
  have hm' := mul_le_mul hb hx (by positivity) (by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ (4:ℝ) * 2^m)).trans ?_
  exact le_of_eq (by ring)

end ProductiveT70
