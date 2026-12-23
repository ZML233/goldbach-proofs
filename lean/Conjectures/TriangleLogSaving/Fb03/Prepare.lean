import Conjectures.TriangleLogSaving.Fb03.Layers
import Conjectures.TriangleLogSaving.Pf17.MajorArcs

noncomputable section
namespace Rect
open Finset Filter
open scoped Classical BigOperators
open Real (log)

/- Both endpoints of the pool are in the range of PF17 arc_sw at
   scale X. This lets us keep the same logarithm at both endpoints. -/

private theorem endpoints {X : ℕ} (hx : 128^3 ≤ X) :
    PF.cut X ≤ Y X / 8 ∧ Y X ≤ X ∧ (Y X)^2 ≤ 4*X := by
  let r := Nat.nthRoot 3 X
  have hr : 128 ≤ r := (Nat.le_nthRoot_iff (by decide)).mpr hx
  have hr3 : r^3 ≤ X := (Nat.le_nthRoot_iff (by decide)).mp le_rfl
  have h1 : PF.cut X ≤ Y X / 8 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    refine (Nat.le_sqrt'.mpr ?_).trans (Nat.le_succ _)
    calc
      (PF.cut X * 8)^2 ≤ (16 * r)^2 := by
        change ((r+1)*8)^2 ≤ _
        exact Nat.pow_le_pow_left (by omega) _
      _ = 2 * (128 * r^2) := by ring
      _ ≤ 2 * (r * r^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
      _ = 2 * r^3 := by ring
      _ ≤ 2 * X := Nat.mul_le_mul_left _ hr3
  have h2 : Y X ≤ X := by
    apply Nat.sqrt_lt'.mpr
    nlinarith
  have h3 : 3 ≤ Nat.sqrt (2*X) := Nat.le_sqrt'.mpr (by omega)
  refine ⟨h1,h2,?_⟩
  unfold Y
  nlinarith only [h3, Nat.sqrt_le' (2*X)]

private theorem log_sizes {X : ℕ} (hx : 2 ≤ X) (hl : 2 ≤ log X) :
    1 ≤ limitQ X ∧ (limitQ X:ℝ)^2 ≤ (log X)^1000 := by
  have hx0 : (0:ℝ) < X := by positivity
  have h2 : log 2 ≤ log X :=
    Real.log_le_log (by norm_num) (show (2:ℝ) ≤ X by exact_mod_cast hx)
  have hlog : log (2*(X:ℝ)) = log 2 + log X := Real.log_mul (by norm_num) hx0.ne'
  have hlow : 1 ≤ log (2*(X:ℝ)) := by linarith [Real.log_two_gt_d9]
  have hup : log (2*(X:ℝ)) ≤ (log X)^2 := by nlinarith
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_pow₀ hlow
  have hm : (limitQ X:ℝ) ≤ (log (2*(X:ℝ)))^240 :=
    Nat.floor_le (pow_nonneg (zero_le_one.trans hlow) _)
  calc
    _ ≤ ((log (2*(X:ℝ)))^240)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm _
    _ ≤ (((log X)^2)^240)^2 := by
      have hh := pow_le_pow_left₀ (zero_le_one.trans hlow) hup 240
      exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hlow) _) hh 2
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by decide)

private theorem enters_pool {X n p : ℕ} (hy : (Y X)^2 ≤ 4*X) (hn : n ∈ E X)
    (hp : p.Prime) (hnp : n < 9*p^2) (hpn : p^2 ≤ n) : p ∈ pool X := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have h1 : p ≤ Y X :=
    (Nat.le_sqrt'.mpr (hpn.trans hu.le)).trans (Nat.le_succ _)
  have h2 : Y X / 8 < p := by
    by_contra! he
    have h3 : 8*p ≤ Y X := by omega
    have h4 := Nat.pow_le_pow_left h3 2
    nlinarith only [h4, hy, hl, hnp]
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2,h1⟩,hp⟩

private theorem common_pool {X : ℕ} (hy : (Y X)^2 ≤ 4*X) :
    ∀ n ∈ E X, P n ⊆ pool X ∧ M n ⊆ pool X := by
  intro n hn
  constructor
  · intro p hp
    obtain ⟨_,hp,hlo,hhi⟩ := mem_filter.mp hp
    exact enters_pool hy hn hp hlo (by omega)
  · intro m hm
    obtain ⟨_,hm,hlo,hhi⟩ := mem_filter.mp hm
    exact enters_pool hy hn hm (by omega) hhi

private theorem in_pool_log {X : ℕ} (hx : 0 < X) (hc : PF.cut X ≤ Y X / 8)
    (hq : (limitQ X)^2 < PF.cut X) :
    ∀ p ∈ pool X, (limitQ X)^2 < p ∧ log X ≤ 4 * log p := by
  intro p hp
  have hp' := hc.trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have h3 := (PF.cut_lower X).le.trans (Nat.pow_le_pow_left hp' 3)
  have hh := Real.log_le_log (Nat.cast_pos.mpr hx)
    (show (X:ℝ) ≤ (p:ℝ)^3 by exact_mod_cast h3)
  rw [Real.log_pow] at hh
  norm_num at hh
  exact ⟨hq.trans_le hp', by linarith [Real.log_natCast_nonneg p]⟩

private theorem split_mass {X d a : ℕ} (ha : a < d) :
    unitMass X d a = PF.θap (Y X) d a - PF.θap (Y X / 8) d a := by
  have hlim := Nat.div_le_self (Y X) 8
  have he : unitMass X d a =
      ∑ x ∈ Ioc (Y X / 8) (Y X), if x ≡ a [MOD d] then PF.theta x else 0 := by
    rw [unitMass, pool, sum_filter, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    have hm : x ≡ a [MOD d] ↔ x % d = a := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt ha]
    by_cases hp : x.Prime <;> simp [hp, hm, PF.theta]
  rw [he, eq_sub_iff_add_eq, add_comm]
  exact sum_Ioc_consecutive _ (Nat.zero_le _) hlim

private theorem endpoint_errors {L y u : ℝ} (D : ℕ)
    (hl : 2 ≤ L) (hy : 0 ≤ y) (hu : u ≤ y) :
    y / L^(D+1) + u / L^(D+1) ≤ y / L^D := by
  have hl' : 0 < L := by linarith
  rw [← add_div, pow_succ]
  field_simp
  nlinarith only [hu, mul_le_mul_of_nonneg_left hl hy]

private theorem mass_bound {D X d a : ℕ} (hl : 2 ≤ log X)
    (hc : PF.cut X ≤ Y X / 8) (hy : Y X ≤ X) (ha : a < d)
    (hs : ∀ t : ℕ, PF.cut X - 1 ≤ t → t ≤ X →
      |PF.θap t d a - (t:ℝ)/d.totient| ≤ (t:ℝ)/(log X)^(D+1)) :
    |unitMass X d a - (((Y X - Y X/8:ℕ):ℝ)/d.totient)| ≤ (Y X:ℝ)/(log X)^D := by
  have hu := Nat.div_le_self (Y X) 8
  have h₁ := hs (Y X) (by omega) hy
  have h₂ := hs (Y X / 8) (by omega) (hu.trans hy)
  rw [split_mass ha, Nat.cast_sub hu, sub_div, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans
    (endpoint_errors D hl (Nat.cast_nonneg _) (Nat.cast_le.mpr hu)))

private theorem class_count {X d a : ℕ} (hl : 2 ≤ log X)
    (hp : ∀ p ∈ pool X, (limitQ X)^2 < p ∧ log X ≤ 4*log p)
    (hd : 1 ≤ d) (hd' : (d:ℝ) ≤ (log X)^1000)
    (hs : |unitMass X d a - (((Y X - Y X/8:ℕ):ℝ)/d.totient)| ≤ (Y X:ℝ)/(log X)^3000) :
    (((pool X).filter (fun p => p % d = a)).card:ℝ) * (d.totient:ℝ) * log X ≤ 8*Y X := by
  have ht : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have ht' : (d.totient:ℝ) ≤ (log X)^3000 :=
    (Nat.cast_le.mpr (Nat.totient_le d)).trans
      (hd'.trans (pow_le_pow_right₀ (by linarith) (by decide)))
  have he : unitMass X d a ≤ (Y X:ℝ)/d.totient + (Y X:ℝ)/d.totient := by
    apply le_trans (sub_le_iff_le_add.mp ((le_abs_self _).trans hs))
    exact add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht ht')
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) ht.le)
  have he' : unitMass X d a * d.totient ≤ 2 * (Y X:ℝ) := by
    rw [← add_div, ← two_mul] at he
    exact (le_div_iff₀ ht).mp he
  let A := (pool X).filter (fun p => p % d = a)
  have hcount : (A.card:ℝ) * log X ≤ 4 * unitMass X d a := by
    rw [unitMass, mul_sum]
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp' => (hp p (mem_filter.mp hp').1).2
  calc
    _ = ((A.card:ℝ) * log X) * d.totient := mul_right_comm _ _ _
    _ ≤ (4 * unitMass X d a) * d.totient := mul_le_mul_of_nonneg_right hcount ht.le
    _ ≤ _ := by linarith only [he']

private theorem below_cut (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ (log X)^K → n < PF.cut X := by
  filter_upwards [PF.log_pow_lt_cut K] with X h n hn
  exact Nat.cast_lt.mp (hn.trans_lt h)

theorem prepare_pool : ∀ᶠ X : ℕ in atTop, Prepared X := by
  filter_upwards [eventually_ge_atTop (128^3 : ℕ), below_cut 1000,
    PF.arc_sw 1000 (3000+1),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)] with X hx hsmall hsw hl
  change 2 ≤ log X at hl
  obtain ⟨hc,hy,hy2⟩ := endpoints hx
  obtain ⟨hq,hq2⟩ := log_sizes (by omega) hl
  have hcut := hsmall ((limitQ X)^2) (by rw [Nat.cast_pow]; exact hq2)
  have hp := in_pool_log (by omega : 0 < X) hc hcut
  have hall : ∀ d : ℕ, 1 ≤ d → d ≤ (limitQ X)^2 → ∀ a ∈ reduced d,
      |unitMass X d a - (((Y X - Y X/8:ℕ):ℝ)/d.totient)| ≤ (Y X:ℝ)/(log X)^3000 ∧
      (((pool X).filter (fun p => p % d = a)).card:ℝ) * (d.totient:ℝ) * log X ≤ 8*Y X := by
    intro d hd hd' a ha
    obtain ⟨ha,hcop⟩ := mem_filter.mp ha
    have hdl : (d:ℝ) ≤ (log X)^1000 :=
      (show (d:ℝ) ≤ (limitQ X:ℝ)^2 by exact_mod_cast hd').trans hq2
    have hbound := mass_bound (D := 3000) (d := d) hl hc hy (mem_range.mp ha)
      (fun t ht htX => hsw t d a ht htX hd hdl hcop)
    exact ⟨hbound, class_count hl hp hd hdl hbound⟩
  have hcount := (hall 1 le_rfl (one_le_pow₀ hq) 0 (by simp [reduced])).2
  have hY : (Y X:ℝ)^2 ≤ 8*X := by
    exact_mod_cast (show (Y X)^2 ≤ 8*X by omega)
  exact ⟨by linarith only [hl], hq, hq2, by omega, hY, common_pool hy2, hp, by simpa [Nat.mod_one] using hcount, hall⟩

end Rect
end
