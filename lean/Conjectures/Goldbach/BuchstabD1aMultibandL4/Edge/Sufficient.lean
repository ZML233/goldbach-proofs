import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Panels
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Cell

/- Every dyadic window eventually has its rough cutoff below the
   small-prime band, and the total cost of the panel bounds is negligible. -/
noncomputable section
namespace L4Edge
open Finset Filter Goldbach.Dyadic2k.HighModulus

private theorem rough_small {H N : ℕ} {m : ℝ} (h : Window H N m)
    (hlog : 10 ≤ Real.log (Real.log H)) :
    SmallCut N m (ablRoughPrimeBound H) := by
  intro p hp hp'
  have hl := zero_lt_one.trans_le h.log
  have he : (p:ℝ) ≤ ablRoughCutoff H :=
    (Nat.cast_le.mpr hp').trans (Nat.floor_le (Real.exp_pos _).le)
  have he' := Real.log_le_log (Nat.cast_pos.mpr hp.pos) he
  rw [ablRoughCutoff,Real.log_exp] at he'
  have hu : expo H p ≤ 1/100 := by
    apply (div_le_iff₀ hl).mpr
    apply he'.trans
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hl.le (by norm_num) (by nlinarith)
  rw [h.link] at hu
  have ht := (mul_le_mul_of_nonneg_left h.near.1 (expo_nn N p)).trans hu
  have hf := floor_gt h.level
  unfold delta at ht
  linarith

private theorem panel_cost {k : ℕ} {ε : ℝ} (P : ℕ) (he : 0 < ε) (hk : 3 ≤ k)
    (h₁ : 1 ≤ Real.log (2^k:ℕ))
    (h₂ : 4 / Real.log 2 ^ 3 / ε ≤ Real.log (2^k:ℕ)) :
    let H := (2^k:ℕ)
    ((k:ℝ)+3)*((k:ℝ)*k*mesh H P*((H:ℝ)/Real.log H^(P+6))) ≤ ε * (H:ℝ)/Real.log H^2 := by
  let H := (2^k:ℕ)
  let t := Real.log H
  have ht : 0 < t := zero_lt_one.trans_le h₁
  have hd : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : (k:ℝ)+3 ≤ 2*k := by linarith [show (3:ℝ) ≤ k by exact_mod_cast hk]
  have hy : (mesh H P:ℝ) ≤ 2*t^P := (mesh_bounds h₁ P).2.2
  have hz : (k:ℝ) = t / Real.log 2 := by
    rw [eq_div_iff hd.ne']
    unfold t H
    push_cast
    rw [Real.log_pow]
  have hw : 4 / Real.log 2 ^ 3 / t ≤ ε := by
    rw [div_le_iff₀ ht,mul_comm]
    exact (div_le_iff₀ he).mp h₂
  calc
    _ ≤ (2*(k:ℝ))*((k:ℝ)*k*(2*t^P)*((H:ℝ)/t^(P+6))) := by gcongr
    _ = 4 / Real.log 2 ^ 3 / t * ((H:ℝ)/t^2) := by
      rw [hz,pow_add]
      field_simp
      ring
    _ ≤ ε * ((H:ℝ)/t^2) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := (mul_div_assoc _ _ _).symm

theorem sufficient (P : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, let H:= (2^k:ℕ)
    (∀ (N : ℕ) (m : ℝ), H ≤ 2*N → N ≤ H → 1/3 < m → m ≤ 0.361 →
      Window H N m ∧ SmallCut N m (ablRoughPrimeBound (H:ℝ))) ∧
    (∀ n : ℕ, 0 < n → (H:ℝ)/Real.log H^P < (n:ℝ) → 1-delta ≤ expo H n) ∧
    ((k:ℝ)+3)*((k:ℝ)*k*mesh H P*((H:ℝ)/Real.log H^(P+6))) ≤ ε * (H:ℝ)/Real.log H^2 := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hx := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
  have hl := Real.tendsto_log_atTop.comp hx
  have hd : 0 < delta := by norm_num [delta]
  filter_upwards [ht.eventually_ge_atTop 3,eventually_ge_atTop 3,
    hl.eventually_ge_atTop 1,hl.eventually_ge_atTop (Real.log 2 / delta),
    hl.eventually_ge_atTop (4 / Real.log 2 ^ 3 / ε),
    (Real.tendsto_log_atTop.comp hl).eventually_ge_atTop 10,
    hx.eventually (abl_eventually_logPower_mul_le_rpow P (C:=1) one_pos hd)]
    with k hH hk hlog htiny hcost hcut hpow
  let H := (2^k:ℕ)
  have h₀ : 0 < Real.log H := zero_lt_one.trans_le hlog
  refine ⟨?_,?_,panel_cost P he hk hlog hcost⟩
  · intro N m hlo hu hm hm'
    have h : Window H N m := by
      refine ⟨⟨by omega,hm,hm'⟩,hlo,hu,hlog,?_⟩
      rw [expo,Nat.cast_ofNat,div_le_iff₀ h₀,mul_comm]
      exact (div_le_iff₀ hd).mp htiny
    exact ⟨h,rough_small h hcut⟩
  intro n hn hsize
  have hh : 1 < H := by unfold H;omega
  have hz : 0 < (H:ℝ) := by exact_mod_cast (zero_lt_one.trans hh)
  have hp : Real.log H^P ≤ (H:ℝ)^delta := by
    simpa only [Function.comp_apply,one_mul] using hpow
  apply (expo_rpow hh hn _).mpr
  rw [Real.rpow_sub hz,Real.rpow_one]
  exact (div_le_div_of_nonneg_left hz.le (by positivity) hp).trans hsize.le

end L4Edge
end
