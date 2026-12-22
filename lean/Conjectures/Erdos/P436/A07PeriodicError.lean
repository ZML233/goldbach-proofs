import Mathlib
import Conjectures.Erdos.P436.A04MaximalBlocks
import Conjectures.Erdos.P436.A06WideSeparation

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- AffineElliott.PeriodicError
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {q : ℕ} {I : Finset ℕ} {w : ℕ → ℂ} {X u v : ℝ} {χ : DirichletCharacter ℂ q}

theorem periodic_sums (hq : 0 < q) (hw : Weight q w) (m n : ℕ) (h : m ≤ n) :
    ‖∑ x ∈ Ico m n, (w x - cycle q w)‖ ≤ 4*q := by
  have e (x) : w x - cycle q w = discrepancy q w (x+1) - discrepancy q w x := by
    rw [discrepancy_next,add_sub_cancel_left]
  simp_rw [e]
  rw [sum_Ico_sub _ h]
  exact (norm_sub_le _ _).trans ((add_le_add (discrepancy_bound hq hw n)
    (discrepancy_bound hq hw m)).trans_eq (by ring))

theorem periodic_count (hq : 0 < q) (hw : Weight q w) (hi : InScale X I) :
    ‖(∑ n ∈ I, w n) - (I.card:ℂ) * cycle q w‖ ≤ 4*q := by
  have he : I.card * cycle q w = ∑ _ ∈ I, cycle q w := by rw [sum_const,nsmul_eq_mul]
  rw [he,← sum_sub_distrib]
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨m,n,h,e⟩ := hi.endpoints h
  rw [e]
  exact periodic_sums hq hw _ _ h.le

theorem periodic_window (hq : 0 < q) (hw : Weight q w) (hx : 0 ≤ X)
    (hu : X ≤ u) (hv : v ≤ 2*X) (huv : u ≤ v) (hi : IntervalPoints u v I) :
    ‖(∑ n ∈ I, w n) - ((v-u:ℝ):ℂ) * cycle q w‖ ≤ 4*q + 2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (I.card * cycle q w) _).trans
    (add_le_add (periodic_count hq hw (hi.inScale hu hv)) ?_)
  rw [← sub_mul,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cycle_norm hq hw.2)).trans
    (count_endpoints hx hu hv huv hi)

theorem char_cycle_zero [NeZero q] (hχ : χ ≠ 1) : cycle q (fun n => χ n) = 0 := by
  rw [cycle,← sum_zmod]
  simp only [ZMod.natCast_zmod_val,MulChar.sum_eq_zero_of_ne_one hχ,zero_div]

theorem char_prefix [NeZero q] (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, χ n‖ ≤ 4*q := by
  have hw : Weight q (fun n => χ n) := ⟨fun n => by simp,fun n => χ.norm_le_one _⟩
  have h := periodic_sums (NeZero.pos _) hw 1 (N+1) (by omega)
  rw [show Ioc 0 N = Ico 1 (N+1) by ext; simp; omega]
  simpa only [char_cycle_zero hχ,sub_zero] using h

end
end AffineElliott
end

-- AffineElliott.PrimeSums
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
open Chowla.PrimeTwist (conductorLog two_le_conductorLog)

theorem conductor_polynomial {q : ℕ} [NeZero q] {t D A X : ℝ} (hX : 2 ≤ X)
    (hA : 0 ≤ A) (hD : 2 ≤ D) (hd : D ≤ X^2)
    (hq : (q:ℝ) ≤ X^A) (ht : |t| ≤ X^A) :
    conductorLog q t (2*D) ≤ (2*A+7)*log X := by
  have hx : 0 < X := by linarith
  have ha := one_le_rpow (show 1 ≤ X by linarith) hA
  have hq' : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hd' : 2*D+6 ≤ 4*X^2 := by nlinarith
  unfold conductorLog
  calc
    _ ≤ log (4 * X^A * (2*X^A) * (4*X^2)) := by
      apply log_le_log (by positivity)
      gcongr
      linarith
    _ = log (2^5 * (X^A)^2 * X^2) := by congr 1; ring
    _ = 5*log 2 + 2*(A*log X) + 2*log X := by
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow,log_pow,log_rpow hx]
      norm_num
    _ ≤ _ := by linarith [log_le_log (by norm_num) hX]

theorem prime_sums (hGRH : DirichletLNonvanishingRightOfHalf)
    {A X D a b t : ℝ} (hA : 0 ≤ A) (hX : 2 ≤ X) (hD : 2 ≤ D) (hd : D ≤ X^2)
    (ha : D ≤ a) (hab : a ≤ b) (hb : b ≤ 2*D) {S : Finset ℕ}
    (hS : IntervalPoints a b S) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : (q:ℝ) ≤ X^A) (ht : |t| ≤ X^A) :
    ‖(∑ p ∈ S with p.Prime, χ p * (p:ℂ)^((t:ℂ)*Complex.I)) -
      (if χ = 1 then (1:ℂ) else 0) *
        (∫ v in a..b, (v:ℂ)^((t:ℂ)*Complex.I) / (log v:ℂ))‖ ≤
      144012 * (2*A+7)^3 * √D * (log X)^3 := by
  have hC := two_le_conductorLog (N:=q) t (show 1 ≤ 2*D by linarith)
  refine (prime_interval hGRH χ t hD ha hab hb hS).trans ?_
  calc
    _ ≤ 144012 * √D * ((2*A+7)*log X)^3 := by
      have : 0 ≤ conductorLog q t (2*D) := by linarith
      gcongr
      exact conductor_polynomial hX hA hD hd hq ht
    _ = _ := by ring

def PrimeSumsStatement : Prop :=
  ∀
    {A X D a b t : ℝ} (_hA : 0 ≤ A) (_hX : 2 ≤ X) (_hD : 2 ≤ D) (_hd : D ≤ X^2)
    (_ha : D ≤ a) (_hab : a ≤ b) (_hb : b ≤ 2*D) {S : Finset ℕ}
    (_hS : IntervalPoints a b S) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (_hq : (q:ℝ) ≤ X^A) (_ht : |t| ≤ X^A),
    ‖(∑ p ∈ S with p.Prime, χ p * (p:ℂ)^((t:ℂ)*Complex.I)) -
      (if χ = 1 then (1:ℂ) else 0) *
        (∫ v in a..b, (v:ℂ)^((t:ℂ)*Complex.I) / (log v:ℂ))‖ ≤
      144012 * (2*A+7)^3 * √D * (log X)^3

theorem prime_sums_input (hGRH : DirichletLNonvanishingRightOfHalf) :
    PrimeSumsStatement :=
  @prime_sums hGRH

end
end AffineElliott
end

-- AffineElliott.LiouvilleBand
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH ArithmeticFunction

variable {n p q : ℕ} {t D b A X : ℝ} {S : Finset ℕ}

def liou (n : ℕ) : ℂ := ArithmeticFunction.liouville n

theorem liou_prime (hp : p.Prime) : liou p = -1 := by
  simp [liou,liouville_apply hp.ne_zero,cardFactors_apply_prime hp]

theorem liou_mul (m n : ℕ) : liou (m*n) = liou m * liou n := by
  simp only [liou,liouville_apply_mul,Int.cast_mul]

theorem liou_unit (hn : 0 < n) : ‖liou n‖ = 1 := by
  simp [liou,liouville_apply hn.ne',norm_pow]

theorem liou_phase : Phase liou :=
  ⟨⟨by simp [liou,liouville_apply_one],fun _ h => (liou_unit h).le,fun m n _ _ => liou_mul m n⟩,
    fun _ h => liou_unit h⟩

theorem liou_charge (hp : p.Prime) (g : ℕ → ℂ) :
    charge liou g p = (1+(g p).re) / p := by
  simp [charge,liou_prime hp]

def principalFlag (χ : DirichletCharacter ℂ q) : ℝ := if χ = 1 then 1 else 0

theorem flag_range (χ : DirichletCharacter ℂ q) :
    0 ≤ principalFlag χ ∧ principalFlag χ ≤ 1 := by
  unfold principalFlag
  split <;> simp

def primeError (A X D : ℝ) := 144012 * (2*A+7)^3 * √D * (log X)^3

theorem band_liou_lower (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 ≤ A) (hx : 2 ≤ X) (hd : 2 ≤ D) (hd' : D ≤ X^2) (hb : D ≤ b) (hb' : b ≤ 2*D)
    (hs : IntervalPoints D b S) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : (q:ℝ) ≤ X^A) (ht : |t| ≤ X^A) :
    bandPrimitive D (principalFlag χ) t b - bandPrimitive D (principalFlag χ) t D ≤
      b * (∑ p ∈ S with p.Prime, charge liou (twist χ t) p) + 2 * primeError A X D := by
  have h₁ := prime_sums hGRH hA hx hd hd' le_rfl hb hb' hs χ hq ht
  have h₂ := prime_sums hGRH hA hx hd hd' le_rfl hb hb' hs
    (1 : DirichletCharacter ℂ 1) (by simpa using one_le_rpow (by linarith : 1 ≤ X) hA)
    (show |(0:ℝ)| ≤ X^A by simp; positivity)
  have e (p : ℕ) : (1 : DirichletCharacter ℂ 1) p = 1 := by
    rw [Subsingleton.elim (p:ZMod 1) 1,map_one]
  let T := S.filter Nat.Prime
  let J (t : ℝ) := ∫ x in D..b, primeDensity t x
  have h₃ : ‖J 0 - T.card‖ ≤ primeError A X D := by
    rw [norm_sub_rev]
    simpa [T,J,primeError,primeDensity,powerPhase,e] using h₂
  have h₄ : ‖(principalFlag χ:ℂ)*J t - (∑ p ∈ T, twist χ t p)‖ ≤ primeError A X D := by
    rw [norm_sub_rev]
    simp only [principalFlag,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
    exact h₁
  have h₅ := (Complex.re_le_norm _).trans (norm_add_le _ _ |>.trans (add_le_add h₃ h₄))
  rw [sub_add_sub_comm,Complex.sub_re,Complex.add_re (T.card:ℂ),Complex.natCast_re,
    Complex.re_sum] at h₅
  have he : (T.card:ℝ) + ∑ p ∈ T, (twist χ t p).re ≤ b * ∑ p ∈ T, charge liou (twist χ t) p := by
    rw [← show ∑ _p ∈ T, (1:ℝ) = T.card by simp,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun p hp => ?_
    have pr := (mem_filter.mp hp).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs.1 _ (mem_filter.mp hp).1).2
      (charge_nonneg liou_phase.1 (twist_disk χ t) pr))
    rw [liou_charge pr,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr pr.ne_zero)]
  apply (cosine_integral (by linarith : 1 < D) hb (flag_range χ).1 (flag_range χ).2 t).trans
  change (J 0 + (principalFlag χ:ℂ) * J t).re ≤ b * (∑ p ∈ T, charge liou (twist χ t) p) + _
  linarith

end
end AffineElliott
end

-- AffineElliott.GeometricBudget
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {D b A X η : ℝ}

theorem lower_log_fraction {x : ℝ} (hx : 0 < x) : (x-1)/x ≤ log x := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at h
  rw [sub_div,div_self hx.ne',one_div]
  linarith

theorem loglog_band_lower (hD : 1 ≤ log D) (hd : 0 < D) (he : 0 < η) (he' : η ≤ 1) :
    η / (4 * log D) ≤ log (log ((1+η)*D)) - log (log D) := by
  have h₁ := zero_lt_one.trans_le hD
  have h₂ : 0 < log (1+η) := log_pos (by linarith)
  have hh : log (1+η) ≤ 1 := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h₃ : η/2 ≤ log (1+η) := by
    apply le_trans _ (lower_log_fraction (by positivity))
    rw [add_sub_cancel_left]
    gcongr
    linarith
  rw [log_mul (by positivity) hd.ne',← log_div (by positivity) h₁.ne']
  apply le_trans _ (lower_log_fraction (by positivity))
  rw [show ((log (1+η)+log D)/log D - 1) / ((log (1+η)+log D)/log D) =
    log (1+η)/(log (1+η)+log D) by field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem prime_error_budget (he : 0 < η) (he' : η ≤ 1) (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, (log X)^10 ≤ D → D ≤ X →
      2 * primeError A X D ≤ D * (η * (log (log ((1+η)*D)) - log (log D))) := by
  let K := 8 * (144012 * (2*A+7)^3)
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop (K/η^2),
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop |>.eventually
      (tendsto_log_atTop.eventually_ge_atTop 1)]
    with X hl hK hh D hD hx
  have hl' := zero_lt_one.trans_le hl
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  change 1 ≤ log ((log X)^10) at hh
  have hu : 1 ≤ log D := hh.trans (log_le_log (by positivity) hD)
  have h₁ : (log X)^5 ≤ √D := (le_sqrt (by positivity) hd.le).mpr (by convert hD using 1; ring)
  have h₂ : K * (log X)^4 ≤ η^2 * √D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg η))
    exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos he)).mp hK)
      (by positivity : 0 ≤ log X ^ 4)).trans_eq (by ring)
  have h₃ := log_le_log hd hx
  have hm := mul_le_mul_of_nonneg_left (loglog_band_lower hu hd he he') he.le
  apply le_trans _ (mul_le_mul_of_nonneg_left hm hd.le)
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < 4 * log D)]
  by_cases h : 0 ≤ primeError A X D
  · apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃
      (by norm_num : (0:ℝ) ≤ 4)) (mul_nonneg (by norm_num) h))
    unfold K at h₂
    unfold primeError
    have hb := mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg D)
    rw [mul_assoc (η^2),← sq,sq_sqrt hd.le] at hb
    linarith only [hb]
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans (by positivity)

end
end AffineElliott
end

-- AffineElliott.LiouvilleSum
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {q p : ℕ} {D b A X η t y : ℝ}

def signPotential (η c t x : ℝ) :=
  (1-η) * log (log x) + c * cosMinor (|t| * log x)

theorem geometric_points (D b : ℝ) : IntervalPoints D b (Ico ⌈D⌉₊ ⌈b⌉₊) := by
  simp only [IntervalPoints,mem_Ico,Nat.ceil_le,Nat.lt_ceil]
  exact ⟨fun _ h => ⟨h.1,h.2.le⟩,fun _ h h' => ⟨h.le,h'⟩⟩

theorem split_geometric (hb : b ≤ y) (hy : 0 ≤ y) (h : D ≤ b) (f : ℕ → ℝ) :
    ∑ p ∈ highPrimes D y, f p = (∑ p ∈ Ico ⌈D⌉₊ ⌈b⌉₊ with p.Prime, f p) +
      ∑ p ∈ highPrimes b y, f p := by
  have he : highPrimes D y = (Ico ⌈D⌉₊ ⌈b⌉₊).filter Nat.Prime ∪ highPrimes b y := by
    ext p
    rw [mem_union,mem_filter,mem_Ico,Nat.ceil_le,Nat.lt_ceil,high_mem hy,high_mem hy]
    constructor
    · rintro ⟨pr,h₁,h₂⟩
      rcases lt_or_ge (p:ℝ) b with e|e
      · exact Or.inl ⟨⟨h₂,e⟩,pr⟩
      exact Or.inr ⟨pr,h₁,e⟩
    · rintro (⟨⟨a,r⟩,c⟩|⟨a,r,c⟩)
      · exact ⟨c,r.le.trans hb,a⟩
      exact ⟨a,r,h.trans c⟩
  rw [he,sum_union]
  refine disjoint_left.mpr fun p hp hg => ?_
  have e := (mem_Ico.mp (mem_filter.mp hp).1).2
  exact (Nat.lt_ceil.mp e).not_ge ((high_mem hy).mp hg).2.2

theorem sign_step (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 ≤ A) (he : 0 < η) (he' : η ≤ 1) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, (log X)^10 ≤ D → D ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      |t| ≤ X^A →
      signPotential η (principalFlag χ) t ((1+η)*D) - signPotential η (principalFlag χ) t D ≤
        (1+η) * ∑ p ∈ Ico ⌈D⌉₊ ⌈(1+η)*D⌉₊ with p.Prime, charge liou (twist χ t) p := by
  filter_upwards [prime_error_budget he he' A,eventually_ge_atTop 2,
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop |>.eventually_ge_atTop 2]
    with X herr hx hp D hd hl q hq hq' χ t ht
  have hD : 2 ≤ D := hp.trans hd
  have hD' : 0 < D := by linarith
  have h := band_liou_lower hGRH hA hx hD
    (hl.trans (le_self_pow₀ (by linarith) (by decide)))
    (show D ≤ (1+η)*D by nlinarith) (by nlinarith) (geometric_points _ _) χ hq' ht
  apply le_of_mul_le_mul_left _ hD'
  unfold bandPrimitive at h
  unfold signPotential
  linarith only [h,herr D hd hl]

theorem sign_short {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (t : ℝ)
    (he : 0 < η) (hd : 0 < D) (hl : 1 ≤ log D) (hy : D ≤ y) (hs : y < 2*D) :
    signPotential η c t y - signPotential η c t D ≤ 5 := by
  have hl₁ := zero_lt_one.trans_le hl
  have h := log_le_log hd hy
  have hy' := hl₁.trans_le h
  have h₁ : log (log y) - log (log D) ≤ 1 := by
    have hh := log_le_log (hd.trans_le hy) hs.le
    rw [log_mul (by norm_num) hd.ne'] at hh
    rw [← log_div hy'.ne' hl₁.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    have hg : log y / log D ≤ 2 := (div_le_iff₀ hl₁).mpr
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    linarith
  have hd' := cosMinor_range (mul_nonneg (abs_nonneg t) hl₁.le)
  have hy'' := cosMinor_range (mul_nonneg (abs_nonneg t) hy'.le)
  unfold signPotential
  nlinarith [log_le_log hl₁ h, mul_nonneg hc hd'.1,
    mul_le_mul hc' hy''.2 hy''.1 zero_le_one]

end
end AffineElliott
end

-- AffineElliott.LiouvilleDistance
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {q : ℕ} {D P A X η t y α δ : ℝ}

theorem sign_telescope (hη : 0 < η) (he : η ≤ 1) (hp : 0 < P) (hl : 1 ≤ log P)
    (hy : P ≤ y) (χ : DirichletCharacter ℂ q) (t : ℝ)
    (h : ∀ D : ℝ, P ≤ D → D ≤ y →
      signPotential η (principalFlag χ) t ((1+η)*D) - signPotential η (principalFlag χ) t D ≤
        (1+η) * ∑ p ∈ Ico ⌈D⌉₊ ⌈(1+η)*D⌉₊ with p.Prime, charge liou (twist χ t) p) :
    signPotential η (principalFlag χ) t y - signPotential η (principalFlag χ) t P ≤
      5 + (1+η) * ∑ p ∈ highPrimes P y, charge liou (twist χ t) p := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (y/P) (by linarith : 1 < 1+η)
  have hx := (div_lt_iff₀ hp).mp hn
  clear hn
  have hy' := (hp.trans_le hy).le
  induction n generalizing P with
  | zero => simp only [pow_zero,one_mul] at hx; exact (hx.not_ge hy).elim
  | succ n ih =>
    rcases lt_or_ge y ((1+η)*P) with hb|hb
    · have h₁ := sign_short (flag_range χ).1 (flag_range χ).2 t hη hp hl hy
        (hb.trans_le (by nlinarith))
      exact h₁.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (sum_nonneg fun p hg => charge_nonneg liou_phase.1 (twist_disk χ t) ((high_mem hy').mp hg).1)))
    have ha : P ≤ (1+η)*P := by nlinarith
    rw [pow_succ,mul_assoc] at hx
    have hh := ih (P:=(1+η)*P) (by positivity) (hl.trans (log_le_log hp ha)) hb
      (fun _ hd => h _ (ha.trans hd)) hx
    rw [split_geometric hb hy' ha]
    linarith only [h P le_rfl hy,hh]

theorem sign_high (hGRH : DirichletLNonvanishingRightOfHalf) (hA : 0 ≤ A)
    (hη : 0 < η) (he : η ≤ 1) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, 1 < y → y ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      |t| ≤ X^A →
      (1-η) * (log (log y) - log (log ((log X)^10))) ≤
        9 + (1+η) * distSq liou (twist χ t) y := by
  have hg : Tendsto (fun x => (log x)^10) atTop atTop :=
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop
  filter_upwards [sign_step hGRH hA hη he,hg.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hg).eventually_ge_atTop 1] with X h hp hl
  intro y hy hu q hq hq' χ t ht
  let P := (log X)^10
  have hl₁ : 0 < log P := zero_lt_one.trans_le hl
  have hy' := log_pos hy
  have hs (p : ℕ) (hp : p ∈ primes y) := charge_nonneg liou_phase.1 (twist_disk χ t) (mem_filter.mp hp).2
  change (1-η) * (log (log y) - log (log P)) ≤ 9 + (1+η) * ∑ p ∈ primes y, charge liou (twist χ t) p
  rcases le_total y P with hh|hh
  · have hy₀ := zero_lt_one.trans hy
    have h₁ := log_le_log hy' (log_le_log hy₀ hh)
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr h₁)).trans
      (add_nonneg (by norm_num) (mul_nonneg (by positivity) (sum_nonneg hs)))
  have h₁ := sign_telescope hη he hp hl hh χ t
    (fun D hd hu' => h D hd (hu'.trans hu) q hq' χ t ht)
  have h₂ : ∑ p ∈ highPrimes P y, charge liou (twist χ t) p ≤
      ∑ p ∈ primes y, charge liou (twist χ t) p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p h _ => hs p h
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  obtain ⟨hc,hc'⟩ := flag_range χ
  have hd := cosMinor_range (mul_nonneg (abs_nonneg t) hl₁.le)
  have hb := cosMinor_range (mul_nonneg (abs_nonneg t) hy'.le)
  unfold signPotential at h₁
  linarith only [h₁,mul_le_mul hc' hd.2 hd.1 zero_le_one,mul_nonneg hc hb.1]

theorem liouville_distance (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 ≤ A) (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^α) ≤ y → y ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      |t| ≤ X^A → (α-δ)*log (log X) ≤ distSq liou (twist χ t) y := by
  let η := min 1 (δ/(4*α))
  have hη : 0 < η := by unfold η; positivity
  have he : η ≤ 1 := min_le_left _ _
  have h₁ := (le_div_iff₀ (by positivity : 0 < 4*α)).mp (min_le_right 1 (δ/(4*α)))
  have hm : (1+η)*(α-δ) + δ/2 ≤ (1-η)*α := by
    change η*(4*α) ≤ δ at h₁
    nlinarith
  filter_upwards [sign_high hGRH hA hη he,
    loglog_grows.eventually (loglog_little (half_pos hδ) (log 10 + 9)),
    loglog_grows.eventually_ge_atTop 1,tendsto_log_atTop.eventually_gt_atTop 1]
    with X hs he' hR hl y hy hu q hq hq' χ t ht
  have hp := zero_lt_one.trans hl
  have hL := rpow_pos_of_pos hp α
  have h₂ := hs y ((one_lt_exp_iff.mpr hL).trans_le hy) hu q hq' χ t ht
  have h₃ := log_le_log (exp_pos _) hy
  rw [log_exp] at h₃
  have h₄ := log_le_log hL h₃
  rw [log_rpow hp] at h₄
  have h₅ : 0 < log (log X) := log_pos hl
  rw [log_pow,Nat.cast_ofNat,log_mul (by norm_num : (10:ℝ) ≠ 0) h₅.ne'] at h₂
  have h₆ := add_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 10)) (log_nonneg hR)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+η)
  linarith only [h₂,he',mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_right hm h₅.le,mul_nonneg hη.le h₆]

end
end AffineElliott
end

-- AffineElliott.CylinderTests
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory

structure Probe (E : Type) [MetricSpace E] where
  test : E → ℝ
  K : ℝ
  nonneg : 0 ≤ K
  lip : RLip K test
  bounded : ∀ x, test x ∈ unitInterval

variable {E : Type} [MetricSpace E] {k : ℕ}

theorem Probe.abs (A : Probe E) (x : E) : |A.test x| ≤ 1 := by
  rw [abs_of_nonneg (A.bounded x).1]
  exact (A.bounded x).2

def unitProbe (E : Type) [MetricSpace E] : Probe E where
  test _ := 1
  K := 0
  nonneg := le_rfl
  lip _ _ := by simp
  bounded _ := ⟨zero_le_one, le_rfl⟩

def Probe.times (A B : Probe E) : Probe E where
  test x := A.test x * B.test x
  K := A.K+B.K
  nonneg := add_nonneg A.nonneg B.nonneg
  lip x y := by
    rw [show A.test x * B.test x - A.test y * B.test y =
        (A.test x-A.test y)*B.test x + A.test y*(B.test x-B.test y) by ring, add_mul A.K]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (B.abs x)).trans (A.lip _ _)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (A.abs y)).trans (B.lip _ _)
  bounded x := ⟨mul_nonneg (A.bounded _).1 (B.bounded _).1,
    (mul_le_of_le_one_right (A.bounded _).1 (B.bounded _).2).trans (A.bounded x).2⟩

def ballProbe (z : E) (r : ℝ) (hr : 0 < r) : Probe E where
  test x := max (min (2 - 2/r*dist x z) 1) 0
  K := 2/r
  nonneg := by positivity
  lip x y := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans
      (max_le ?_ ?_))
    · rw [show 2-2/r*dist x z-(2-2/r*dist y z) = 2/r*(dist y z-dist x z) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2/r), abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) (by positivity)
    · rw [sub_self, abs_zero]
      positivity
  bounded x := ⟨le_max_right _ _,max_le (min_le_right _ _) zero_le_one⟩

def cylinder (A : Fin k → Probe E) (x : Fin k → E) := ∏ j, (A j).test (x j)

theorem cylinder_bound (A : Fin k → Probe E) (x : Fin k → E) : cylinder A x ∈ unitInterval :=
  ⟨prod_nonneg (fun i _ => ((A i).bounded _).1),
    prod_le_one₀ (fun i _ => ((A i).bounded _).1) (fun i _ => ((A i).bounded _).2)⟩

theorem cylinder_continuous (A : Fin k → Probe E) : Continuous (cylinder A) :=
  continuous_finsetProd _ fun i _ => (A i).lip.cont.comp (continuous_apply i)

theorem cylinder_on (z x : Fin k → E) {r : ℝ} (hr : 0 < r)
    (h : x ∈ Metric.ball z (r/2)) :
    cylinder (fun j => ballProbe (z j) r hr) x = 1 := by
  refine prod_eq_one fun j _ => ?_
  have hd := (dist_pi_lt_iff (half_pos hr)).mp (Metric.mem_ball.mp h) j
  have he : 1 ≤ 2-2/r*dist (x j) (z j) := by
    rw [div_mul_eq_mul_div, le_sub_comm, div_le_iff₀ hr]
    linarith
  simp only [ballProbe, min_eq_right he, max_eq_left zero_le_one]

theorem cylinder_off (z x : Fin k → E) {r : ℝ} (hr : 0 < r)
    (h : x ∉ Metric.ball z r) :
    cylinder (fun j => ballProbe (z j) r hr) x = 0 := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  have he : 2-2/r*dist (x j) (z j) ≤ 0 := by
    rw [sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith
  exact prod_eq_zero (mem_univ j) (max_eq_right (min_le_of_left_le he))

variable {ι : Type}

def uncovered (A : ι → Fin k → Probe E) (s : Finset ι) (x : Fin k → E) :=
  ∏ i ∈ s, (1 - cylinder (A i) x)

theorem uncovered_bound (A : ι → Fin k → Probe E) (s : Finset ι) (x : Fin k → E) :
    uncovered A s x ∈ unitInterval :=
  ⟨prod_nonneg fun _ _ => sub_nonneg.mpr (cylinder_bound _ x).2,
    prod_le_one₀ (fun _ _ => sub_nonneg.mpr (cylinder_bound _ x).2)
      (fun _ _ => sub_le_self _ (cylinder_bound _ x).1)⟩

theorem uncovered_continuous (A : ι → Fin k → Probe E) (s : Finset ι) :
    Continuous (uncovered A s) :=
  continuous_finsetProd _ fun i _ => continuous_const.sub (cylinder_continuous (A i))

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem probe_integrable {D : Type} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] (μ : ProbabilityMeasure D) {f : D → ℝ} (hf : Continuous f)
    (h : ∀ x, f x ∈ unitInterval) : Integrable f (μ : Measure D) :=
  (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]
      exact (h x).2)

def windowMean (A : ι → Fin k → Probe E) (s : Finset ι) (B : Fin k → Probe E)
    (μ : ProbabilityMeasure (Fin k → E)) :=
  ∫ x, cylinder B x * uncovered A s x ∂(μ : Measure (Fin k → E))

theorem window_factor (A : ι → Fin k → Probe E) (s : Finset ι) (B : Fin k → Probe E)
    (μ : ProbabilityMeasure (Fin k → E)) :
    Integrable (fun x => cylinder B x * uncovered A s x) (μ : Measure (Fin k → E)) := by
  apply probe_integrable μ ((cylinder_continuous _).mul (uncovered_continuous _ _))
  intro x
  have h := cylinder_bound B x
  have h' := uncovered_bound A s x
  exact ⟨mul_nonneg h.1 h'.1,(mul_le_of_le_one_right h.1 h'.2).trans h.2⟩

theorem window_insert (A : ι → Fin k → Probe E) {s : Finset ι} {i : ι} (hi : i ∉ s)
    (B : Fin k → Probe E) (μ : ProbabilityMeasure (Fin k → E)) :
    windowMean A (insert i s) B μ =
      windowMean A s B μ - windowMean A s (fun j => (B j).times (A i j)) μ := by
  unfold windowMean
  rw [← integral_sub (window_factor _ _ _ _) (window_factor _ _ _ _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [uncovered, prod_insert hi, cylinder, Probe.times, prod_mul_distrib]
  ring

end
end AffineElliott
end

-- AffineElliott.ProductCriterion
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory TopologicalSpace
open scoped NNReal ENNReal

variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {k : ℕ} {ι D : Type} {l : Filter D}
  {μ : D → ProbabilityMeasure (Fin k → E)} {ν : ProbabilityMeasure (Fin k → E)}

def CylinderLimit (μ : D → ProbabilityMeasure (Fin k → E)) (l : Filter D)
    (ν : ProbabilityMeasure (Fin k → E)) : Prop :=
  ∀ B : Fin k → Probe E,
    Tendsto (fun i => ∫ x, cylinder B x ∂(μ i : Measure (Fin k → E)))
      l (𝓝 (∫ x, cylinder B x ∂(ν : Measure (Fin k → E))))

theorem window_tendsto (h : CylinderLimit μ l ν) (A : ι → Fin k → Probe E)
    (s : Finset ι) (B : Fin k → Probe E) :
    Tendsto (fun i => windowMean A s B (μ i)) l (𝓝 (windowMean A s B ν)) := by
  induction s using Finset.induction_on generalizing B with
  | empty => simpa [windowMean, uncovered] using h B
  | @insert i s hi ih =>
    simp_rw [window_insert A hi]
    exact (ih _).sub (ih _)

theorem cover_tendsto (h : CylinderLimit μ l ν) (A : ι → Fin k → Probe E)
    (s : Finset ι) :
    Tendsto (fun i => ∫ x, 1-uncovered A s x ∂(μ i : Measure (Fin k → E)))
      l (𝓝 (∫ x, 1-uncovered A s x ∂(ν : Measure (Fin k → E)))) := by
  have he (m : ProbabilityMeasure (Fin k → E)) :
      (∫ x, 1-uncovered A s x ∂(m : Measure (Fin k → E))) =
        1-windowMean A s (fun _ => unitProbe E) m := by
    rw [integral_sub (integrable_const _) (probe_integrable m (uncovered_continuous _ _)
      (uncovered_bound _ _))]
    simp [windowMean, cylinder, unitProbe]
  simp_rw [he]
  exact tendsto_const_nhds.sub (window_tendsto h A s _)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cylinder_sandwich {C G : Set (Fin k → E)} (hc : IsCompact C) (hg : IsOpen G)
    (hcg : C ⊆ G) :
    ∃ (A : C → Fin k → Probe E) (s : Finset C), ∀ x,
      C.indicator (1 : (Fin k → E) → ℝ) x ≤ 1-uncovered A s x ∧
      1-uncovered A s x ≤ G.indicator (1 : (Fin k → E) → ℝ) x := by
  choose r hr hs using fun z : C => Metric.isOpen_iff.mp hg _ (hcg z.property)
  obtain ⟨s,h⟩ := hc.elim_finite_subcover
    (fun z : C => Metric.ball (z:Fin k → E) (r z/2)) (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (hr _))⟩)
  let A (z : C) (j : Fin k) := ballProbe (z.val j) (r z) (hr z)
  refine ⟨A,s,fun x => ?_⟩
  have hb := uncovered_bound A s x
  constructor
  · by_cases hx : x ∈ C
    · obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (h hx)
      obtain ⟨hmem,hin⟩ := Set.mem_iUnion.mp hz
      have he : uncovered A s x = 0 :=
        prod_eq_zero hmem (sub_eq_zero.mpr (cylinder_on _ _ (hr z) hin).symm)
      simp [hx,he]
    rw [Set.indicator_of_notMem hx]
    exact sub_nonneg.mpr hb.2
  · by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
      exact sub_le_self _ hb.1
    have he : uncovered A s x = 1 := prod_eq_one fun z _ => by
      have ho : x ∉ Metric.ball (z:Fin k → E) (r z) := fun ht => hx (hs z ht)
      exact sub_eq_self.mpr (cylinder_off _ _ (hr z) ho)
    simp [he,hx]

theorem cylinder_limit [CompleteSpace E] [l.IsCountablyGenerated] (h : CylinderLimit μ l ν) :
    Tendsto μ l (𝓝 ν) := by
  rcases l.eq_or_neBot with rfl|hl
  · simp
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) l (by simp))
    (by isBoundedDefault)).mpr (fun r hr => ?_)
  have hr' : (r : ℝ≥0∞) < (ν : Measure (Fin k → E)) G := by
    simpa using (ENNReal.coe_lt_coe.mpr hr)
  obtain ⟨C,hcg,hc,hrc⟩ := hG.exists_lt_isCompact hr'
  obtain ⟨A,s,hs⟩ := cylinder_sandwich hc hG hcg
  have hi (m : ProbabilityMeasure (Fin k → E)) :
      Integrable (fun x => 1 - uncovered A s x) (m : Measure (Fin k → E)) :=
    (integrable_const _).sub (probe_integrable m (uncovered_continuous _ _) (uncovered_bound _ _))
  have hlow : (r:ℝ) < ∫ x, 1-uncovered A s x ∂(ν : Measure (Fin k → E)) := by
    have hh : (r:ℝ) < (ν : Measure (Fin k → E)).real C := by
      simpa [measureReal_def] using
        (ENNReal.toReal_lt_toReal (by simp) (measure_ne_top _ _)).mpr hrc
    rw [← integral_indicator_one hc.measurableSet] at hh
    exact hh.trans_le (integral_mono ((integrable_const _).indicator hc.measurableSet)
      (hi ν) (fun x => (hs x).1))
  filter_upwards [(cover_tendsto h A s).eventually (lt_mem_nhds hlow)] with i hi'
  apply NNReal.coe_lt_coe.mp
  change (r:ℝ) < (μ i : Measure (Fin k → E)).real G
  rw [← integral_indicator_one hG.measurableSet]
  exact lt_of_lt_of_le hi' (integral_mono (hi (μ i))
    ((integrable_const _).indicator hG.measurableSet) (fun x => (hs x).2))

end
end AffineElliott
end

-- AffineElliott.LogDecay
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {T X B C : ℝ} {I : Finset ℕ}

def integralPower (k : ℕ) := 2*lossPower k + 2

theorem lossPower_pos (k : ℕ) : 0 < lossPower k := Nat.succ_pos _

theorem first_integral_budget (hx : 0 < X) (ht : 1 ≤ T) (hc : C ≤ T)
    (hb : T^(integralPower k) ≤ B) :
    2 / slopeFloor X T B k 0 + 2*X * ((C*B/X^2) / (slopeFloor X T B k 0)^2) ≤
      4 * (X/T) := by
  have ht' := zero_lt_one.trans_le ht
  have hb' : 0 < B := (by positivity : 0 < T^(integralPower k)).trans_le hb
  have he : 2*T^(lossPower k)*T + 2*C*(T^(lossPower k))^2*T ≤ 4*B := by
    have h₁ : T^(lossPower k)*T ≤ B := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ ht (by unfold integralPower; omega)).trans hb
    have h₂ : C*(T^(lossPower k))^2*T ≤ B := by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
        (sq_nonneg _)) ht'.le).trans
      rwa [← pow_mul,← pow_succ',← pow_succ,mul_comm (lossPower k) 2]
    linarith only [h₁,h₂]
  rw [slopeFloor,pow_one]
  field_simp
  linarith only [he]

theorem integral_saving (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (ht : 1 ≤ T) (hc : slopeMajorant (beta a b) 0 ≤ T)
    (hp : packingCost (beta a b) 0 < T) (hs : T^(lossPower k) ≤ X)
    (t : Fin k → ℝ) (hb : T^(integralPower k) ≤ momentSize (beta a b) t X)
    (hi : InScale X I) :
    ‖cellIntegral (logPhase a b t) I‖ ≤ 7*k*(X/T) := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx := zero_lt_one.trans_le h₀
  have ht' := zero_lt_one.trans_le ht
  have hb' : 0 < momentSize (beta a b) t X :=
    (by positivity : 0 < T^(integralPower k)).trans_le hb
  have hh : T ≤ X := (le_self_pow₀ ht (lossPower_pos k).ne').trans hs
  have he := slope_packing ha.2.2 hX hi hb' ht hs 0 hp
  apply le_trans _ (show (k:ℝ)*(4*(X/T)+(X/T+2)) ≤ 7*k*(X/T) by
    have e := (one_le_div ht').mpr hh
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)])
  apply sparse_sum hi (by positivity) (by positivity) he (cell_bound _)
  intro J _ hJ hg
  have h := regular_log ha hX hJ t T 0 hg
  have hl : 0 < slopeFloor X T (momentSize (beta a b) t X) k 0 := by
    unfold slopeFloor; positivity
  have hc' := zero_lt_one.trans_le (slopeMajorant_ge (beta a b) 0)
  exact (h.integral hJ hl).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (hJ.card_le h₀) (by positivity))).trans (first_integral_budget hx ht hc hb))

theorem log_decay (ha : Forms a b) : LogDecay a b := by
  intro δ hδ
  obtain ⟨T,ht,hc,hp,he⟩ : ∃ T : ℝ, 1 ≤ T ∧ slopeMajorant (beta a b) 0 ≤ T ∧
      packingCost (beta a b) 0 < T ∧ 7*k/δ < T := by
    have h : ∀ᶠ T : ℝ in atTop, 1 ≤ T ∧ slopeMajorant (beta a b) 0 ≤ T ∧
        packingCost (beta a b) 0 < T ∧ 7*k/δ < T :=
      (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
        ((eventually_gt_atTop _).and (eventually_gt_atTop _)))
    exact h.exists
  have ht' := zero_lt_one.trans_le ht
  refine ⟨_,one_le_pow₀ (n:=integralPower k) ht,?_⟩
  filter_upwards [eventually_ge_atTop (2*shiftRadius (beta a b)),
    eventually_ge_atTop (T^lossPower k),eventually_gt_atTop 0] with X hx hs he' t I hi hl
  apply resonance_size he'
  by_contra! hb
  have h := hl.trans (integral_saving ha hx ht hc hp hs t hb.le hi)
  rw [← mul_div_assoc,div_eq_mul_inv,mul_right_comm] at h
  have hu : 7*k < T*δ := (div_lt_iff₀ hδ).mp he
  have hg := le_of_mul_le_mul_right h he'
  rw [← div_eq_mul_inv,le_div_iff₀ ht'] at hg
  linarith

end
end AffineElliott
end

-- AffineElliott.GridCancellation
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {I : Finset ℕ} {X L U V T : ℝ} {H W P d : ℕ} {φ : ℝ → ℝ} {w : ℕ → ℂ}

def pairWeight (w : ℕ → ℂ) (n : ℕ) := w n * conj (w n)

theorem pair_period (hw : Weight P w) : Weight P (pairWeight w) := by
  refine ⟨fun n => by simp only [pairWeight,hw.1 n],fun n => ?_⟩
  rw [pairWeight,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw.2 _)).trans (hw.2 _)

theorem wave_pair (hw : Weight P w) (I : Finset ℕ) (φ : ℝ → ℝ) {h : ℕ} (hd : P ∣ h) :
    shiftSum I (fun n => w n * wave φ n) h =
      ∑ n ∈ overlap I h, pairWeight w n * wave (forward φ h) n := by
  refine sum_congr rfl fun n _ => ?_
  simp only [periodic_enlarge hw.1 hd n,Nat.cast_add,wave_forward,pairWeight,map_mul]
  ring

theorem save_step (hx : 1 ≤ X) (ht : 1 ≤ T) (hh : T^2 ≤ H)
    {S : ℝ} (hs : S^2 ≤ 3*X * (2*X/H + 9*X/T^2)) : S ≤ 9*X/T := by
  have hx' := zero_lt_one.trans_le hx
  have ht' := zero_lt_one.trans_le ht
  have he := div_le_div_of_nonneg_left (show 0 ≤ 2*X by positivity) (sq_pos_of_pos ht') hh
  have h : S^2 ≤ (9*X/T)^2 := by
    refine hs.trans ((mul_le_mul_of_nonneg_left (add_le_add_left he _) (by positivity)).trans ?_)
    field_simp
    nlinarith
  exact le_of_sq_le_sq h (by positivity)

def GridBound (X T L U V : ℝ) (P W H d : ℕ) :=
  ∀ r : ℝ, (W:ℝ)^d ≤ r → r ≤ ((H:ℝ)*W)^d →
    4*P + (2*X)*((2*P+1)*(U*r)) + (2/(L*r) + (2*X)*((V*r)/(L*r)^2)) ≤ 9*X/T^(2^d)

theorem GridBound.step (hb : GridBound X T L U V P W H (d+1))
    {h : ℕ} (hl : W ≤ h) (hu : h ≤ H*W) :
    GridBound X (T^2) (L*h) (U*h) (V*h) P W H d := by
  intro r hr hr₂
  have hr' : 0 ≤ r := (by positivity : (0:ℝ) ≤ W^d).trans hr
  have e := hb ((h:ℝ)*r) (by rw [pow_succ']; exact mul_le_mul (Nat.cast_le.mpr hl) hr (by positivity) (by positivity)) (by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast hu) hr₂ hr' (by positivity))
  rw [pow_succ' (2:ℕ) d,pow_mul] at e
  simpa only [mul_assoc] using e

theorem grid_cancellation (hi : InScale X I) (hx : 1 ≤ X)
    (hw : Weight P w) (hp : 0 < P) (hd : P ∣ W) (hW : 0 < W)
    (h₀ : (↑(H*W):ℝ) ≤ X) (ht : 1 ≤ T) (hH : T^(2^d) ≤ H)
    (hφ : Jet I φ d L U V) (hl : 0 < L) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hb : GridBound X T L U V P W H d) :
    ‖∑ n ∈ I, w n * wave φ n‖ ≤ 9*X/T := by
  induction d generalizing I φ L U V T w with
  | zero =>
    have e := hb 1 (by simp) (by simp)
    simp only [pow_zero,pow_one,mul_one] at e
    exact (hφ.sum hi hl hp hw).trans (le_trans (by gcongr <;> exact hi.card_le hx) e)
  | succ d ih =>
    have ht' := zero_lt_one.trans_le ht
    have hH' : 0 < H := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hH)
    have ht₂ : T^2 ≤ H := (pow_le_pow_right₀ ht (show 2 ≤ 2^(d+1) from
      le_self_pow₀ (by decide) (by omega))).trans hH
    apply save_step hx ht ht₂
    apply shift_square hi hx (fun n => by rw [norm_mul,wave_norm,mul_one]; exact hw.2 n)
      hH' h₀ (by positivity)
    intro h h₁ h₂
    rw [wave_pair hw I φ (dvd_mul_of_dvd_right hd h)]
    have h₃ := Nat.mul_pos h₁ hW
    rw [pow_succ',pow_mul] at hH
    exact ih (hi.overlap _) (pair_period hw) (one_le_pow₀ ht) hH (hφ.difference hi _)
      (by positivity) (by positivity) (by positivity)
      (hb.step (Nat.le_mul_of_pos_left _ h₁) (Nat.mul_le_mul_right _ h₂))

end
end AffineElliott
end

-- AffineElliott.GridChoice
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X B Z T : ℝ} {P W H k d : ℕ}

theorem last_grid_step (hd : 0 < d) (hx : 0 < X) (hz : 0 < Z) (hb : Z ≤ B)
    (hH : 0 < H) (hP : 0 < P) (h : B * ((H:ℝ)*P)^d ≤ Z*X^d) :
    ∃ W : ℕ, 0 < W ∧ P ∣ W ∧ (↑(H*W):ℝ) ≤ X ∧
      B * ((H:ℝ)*W)^d ≤ Z*X^d ∧ Z*X^d ≤ B * (2*H*W:ℝ)^d := by
  let p (i : ℕ) := Z*X^d < B * ((H:ℝ)*P*i)^d
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have he : ∃ i, p i := by
    obtain ⟨i,hi⟩ := exists_nat_gt X
    have hu := hi.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg i) (hh.trans (le_mul_of_one_le_right (by positivity) hp)))
    exact ⟨i,(mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hu hx.le hd.ne') hz).trans_le
      (mul_le_mul_of_nonneg_right hb (by positivity))⟩
  have h₁ : 1 < Nat.find he := by
    by_contra! hu
    have hh' := Nat.find_spec he
    apply (not_le.mpr hh')
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (hz.le.trans hb)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast hu)
  let i := Nat.find he - 1
  have hi : 0 < i := by unfold i; omega
  have hi' := not_lt.mp (show ¬p i from Nat.find_min he (by unfold i; omega))
  have hu : B * ((H:ℝ)*↑(P*i))^d ≤ Z*X^d := by
    rw [Nat.cast_mul,← mul_assoc]
    exact hi'
  have hv : (↑(H*(P*i)):ℝ) ≤ X := by
    rw [Nat.cast_mul]
    exact le_of_pow_le_pow_left₀ hd.ne' hx.le (le_of_mul_le_mul_left
      (hu.trans (mul_le_mul_of_nonneg_right hb (by positivity))) (hz.trans_le hb))
  refine ⟨P*i,Nat.mul_pos hP hi,dvd_mul_right _ _,hv,hu,?_⟩
  apply (le_of_lt (Nat.find_spec he)).trans
  apply mul_le_mul_of_nonneg_left _ (hz.le.trans hb)
  apply pow_le_pow_left₀ (by positivity)
  have hh' : (Nat.find he:ℝ) ≤ 2*i := by exact_mod_cast (show Nat.find he ≤ 2*i by unfold i; omega)
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hh' (show 0 ≤ (H:ℝ)*P by positivity)).trans_eq (by ring)

def spreadPower (d : ℕ) := (2^d+3)*d

def minPower (k d : ℕ) := 2*lossPower k + 2^d + 1

def switchPower (k d : ℕ) := spreadPower d + minPower k d

def requiredPower (k d : ℕ) := switchPower k d + 2^d + 3

theorem grid_size (ht : 2 ≤ T) (d : ℕ) :
    ∃ H : ℕ, 0 < H ∧ T^(2^d) ≤ H ∧ 2*(H:ℝ) ≤ T^(2^d+2) := by
  have ht₁ : 1 ≤ T := by linarith
  have h : 1 ≤ T^(2^d) := one_le_pow₀ ht₁
  have hp := zero_lt_one.trans_le h
  refine ⟨_,Nat.ceil_pos.mpr hp,Nat.le_ceil _,?_⟩
  rw [pow_add]
  have he := Nat.ceil_lt_add_one hp.le
  linarith [mul_le_mul_of_nonneg_left (show 4 ≤ T^2 by nlinarith) hp.le]

theorem grid_choice (hd : 0 < d) (hx : 0 < X) (ht : 2 ≤ T)
    (hP : 0 < P) (hp : (P:ℝ) ≤ T) (hb : T^(switchPower k d) ≤ B) (hu : B ≤ X^d) :
    ∃ H W : ℕ, 0 < W ∧ P ∣ W ∧ T^(2^d) ≤ H ∧ (↑(H*W):ℝ) ≤ X ∧
      ∀ r : ℝ, (W:ℝ)^d ≤ r → r ≤ ((H:ℝ)*W)^d →
        T^(minPower k d) ≤ B*r/X^d ∧ B*r/X^d ≤ T^(switchPower k d) := by
  have ht₁ : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hb₀ := (by positivity : 0 < T^(switchPower k d)).trans_le hb
  obtain ⟨H,hH,he,hc⟩ := grid_size ht d
  have hs : 2*(H:ℝ) ≤ T^(2^d+3) :=
    hc.trans (pow_le_pow_right₀ ht₁ (by omega))
  have hm : (H:ℝ)*P ≤ T^(2^d+3) := by
    rw [show 2^d+3=2^d+2+1 by omega,pow_succ]
    exact mul_le_mul (by linarith) hp (by positivity) (by positivity)
  have hg : ((H:ℝ)*P)^d ≤ T^(switchPower k d) := by
    apply (pow_le_pow_left₀ (by positivity) hm _).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht₁ (Nat.le_add_right _ _)
  obtain ⟨W,hW,hPW,hHW,h₁,h₂⟩ := last_grid_step hd hx (by positivity) hb hH hP
    ((mul_le_mul hu hg (by positivity) (by positivity)).trans_eq (mul_comm _ _))
  refine ⟨H,W,hW,hPW,he,hHW,fun r hl hr => ⟨?_,?_⟩⟩
  · rw [le_div_iff₀ (by positivity)]
    have h₃ : (2*(H:ℝ))^d ≤ T^(spreadPower d) := by
      rw [spreadPower,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hs d
    rw [switchPower,pow_add,mul_assoc,mul_pow (2*(H:ℝ))] at h₂
    apply le_of_mul_le_mul_left _ (show 0 < T^(spreadPower d) by positivity)
    exact h₂.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul h₃ hl (by positivity) (by positivity)) hb₀.le).trans_eq (by ring))
  · rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hr hb₀.le).trans h₁

end
end AffineElliott
end

-- AffineElliott.GridBudget
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X B C T : ℝ} {P W H k d : ℕ}

theorem scale_hierarchy (k d : ℕ) :
    lossPower k ≤ integralPower k ∧ integralPower k ≤ minPower k d ∧
    minPower k d ≤ switchPower k d ∧ switchPower k d ≤ requiredPower k d := by
  have : 1 ≤ 2^d := Nat.one_le_pow d 2 (by omega)
  unfold requiredPower switchPower minPower integralPower
  omega

theorem comparison_budget (ht : 2 ≤ T) (hp : (P:ℝ) ≤ T)
    (hc : C ≤ T) (hb : 0 ≤ B) (hu : B ≤ T^(switchPower k d))
    (hx : T^(requiredPower k d) ≤ X) :
    4*P + 2*X*((2*P+1)*(C*B/X)) ≤ 5*X/T^(2^d) := by
  have ht₁ : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hx₀ := (by positivity : 0 < T^(requiredPower k d)).trans_le hx
  let Z := T^(switchPower k d)
  have hz : 1 ≤ Z := one_le_pow₀ ht₁
  have hz₀ := zero_lt_one.trans_le hz
  have he : 2*(P:ℝ)+1 ≤ 3*T := by linarith
  have h : 4*P + 2*X*((2*P+1)*(C*B/X)) ≤ 10*T^2*Z := by
    have h₁ : (P:ℝ) ≤ T^2*Z := hp.trans ((le_self_pow₀ ht₁ (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) hz))
    have h₂ : 2*X*((2*P+1)*(C*B/X)) ≤ 6*T^2*Z := by
      calc
        _ ≤ 2*X*((3*T)*(T*Z/X)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul hc hu hb ht₀.le) hx₀.le) (by positivity)).trans
          exact mul_le_mul_of_nonneg_right he (by positivity)
        _ = _ := by field_simp; ring
    linarith
  refine h.trans ?_
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 5))
  rw [requiredPower,pow_add,pow_add]
  change 10*T^2*Z*T^(2^d) ≤ 5*(Z*T^(2^d)*T^3)
  have hr := mul_le_mul_of_nonneg_right ht (show 0 ≤ 5*Z*T^(2^d)*T^2 by positivity)
  linarith only [hr]

theorem difference_integral_budget (hx : 0 < X) (ht : 1 ≤ T) (hc : C ≤ T)
    (hb : T^(minPower k d) ≤ B) :
    2 / (B/(X*T^(lossPower k))) + 2*X * ((C*B/X^2) / (B/(X*T^(lossPower k)))^2) ≤
      4*X/T^(2^d) := by
  have ht' := zero_lt_one.trans_le ht
  have hb' : 0 < B := (by positivity : 0 < T^(minPower k d)).trans_le hb
  have h₁ : T^(lossPower k)*T^(2^d) ≤ B := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ ht (by unfold minPower; omega)).trans hb
  have h₂ : C*(T^(lossPower k))^2*T^(2^d) ≤ B := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (sq_nonneg _)) (by positivity)).trans
    rw [← pow_mul,← pow_succ',← pow_add]
    exact (pow_le_pow_right₀ ht (by unfold minPower; omega)).trans hb
  field_simp
  linarith only [h₁,h₂]

theorem tuned_grid (ht : 2 ≤ T) (hp : (P:ℝ) ≤ T)
    (hc : C ≤ T) (hx : T^(requiredPower k d) ≤ X)
    (h : ∀ r : ℝ, (W:ℝ)^d ≤ r → r ≤ ((H:ℝ)*W)^d →
        T^(minPower k d) ≤ B*r/X^d ∧ B*r/X^d ≤ T^(switchPower k d)) :
    GridBound X T (slopeFloor X T B k d) (C*B/X^(d+1)) (C*B/X^(d+2)) P W H d := by
  have ht₁ : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hx₀ := (by positivity : 0 < T^(requiredPower k d)).trans_le hx
  intro r hl hu
  obtain ⟨h₁,h₂⟩ := h r hl hu
  have he := comparison_budget ht hp hc ((by positivity : 0 ≤ T^(minPower k d)).trans h₁) h₂ hx
  have hh := difference_integral_budget hx₀ ht₁ hc h₁
  rw [show C*B/X^(d+1)*r = C*(B*r/X^d)/X by rw [pow_succ]; ring,
    show C*B/X^(d+2)*r = C*(B*r/X^d)/X^2 by rw [pow_add]; ring,
    show slopeFloor X T B k d * r = B*r/X^d/(X*T^(lossPower k)) by rw [slopeFloor,pow_succ]; ring]
  exact (add_le_add he hh).trans_eq (by ring)

end
end AffineElliott
end

-- AffineElliott.FrequencyRanges
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k d P : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {t : Fin k → ℝ}
    {T X : ℝ} {I : Finset ℕ} {w : ℕ → ℂ}

theorem log_low (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hi : InScale X I) (ht : 2 ≤ T) (hc : slopeCost (beta a b) 0 ≤ T)
    (hx : T^(requiredPower k d) ≤ X) (hb : momentSize (beta a b) t X ≤ T^(switchPower k d))
    (hP : 0 < P) (hp : (P:ℝ) ≤ T) (hw : Weight P w) :
    ‖(∑ n ∈ I, w n * wave (logPhase a b t) n) -
      cycle P w * cellIntegral (logPhase a b t) I‖ ≤ 5 * (X/T) := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx₀ := zero_lt_one.trans_le h₀
  have hb₀ := momentSize_nonneg (beta a b) t hx₀.le
  have hc₀ := slopeCost_nonneg (beta a b) 0
  have hf : Differentiates I (logPhase a b t) (logSlope (beta a b) t 0) :=
    fun x h => logPhase_deriv ha t (translate_pos hX (h.bounds hi h₀).1)
  have he := periodic_approx hi hP hw hf (fun x h => slope_upper ha.2.2 hX (h.bounds hi h₀).1 t 0)
  rw [pow_one] at he
  have hl := he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (hi.card_le h₀)
    (by positivity))).trans (comparison_budget ht hp hc hb₀ hb hx))
  have ht' : 1 ≤ T := by linarith
  rw [← mul_div_assoc]
  exact hl.trans (div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le ht')
    (le_self_pow₀ ht' (by positivity : (2:ℕ)^d ≠ 0)))

theorem log_high_sum (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hi : InScale X I) (ht : 2 ≤ T) (hd : 0 < d)
    (hc : slopeMajorant (beta a b) d ≤ T) (hs : packingCost (beta a b) d < T)
    (hx : T^(requiredPower k d) ≤ X) (hb : T^(switchPower k d) ≤ momentSize (beta a b) t X)
    (hu : momentSize (beta a b) t X ≤ X^d)
    (hP : 0 < P) (hp : (P:ℝ) ≤ T) (hw : Weight P w) :
    ‖∑ n ∈ I, w n * wave (logPhase a b t) n‖ ≤ 12*k*(X/T) := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx₀ := zero_lt_one.trans_le h₀
  have ht₁ : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hb₀ := (by positivity : 0 < T^(switchPower k d)).trans_le hb
  have hc₀ := zero_lt_one.trans_le (slopeMajorant_ge (beta a b) d)
  obtain ⟨l,r,s,u⟩ := scale_hierarchy k d
  have hL := (pow_le_pow_right₀ ht₁ (((l.trans r).trans s).trans u)).trans hx
  have hh : T ≤ X := (le_self_pow₀ ht₁ (lossPower_pos k).ne').trans hL
  obtain ⟨H,W,hW,hPW,hH,hHW,he⟩ := grid_choice hd hx₀ ht hP hp hb hu
  have h := slope_packing ha.2.2 hX hi hb₀ ht₁ hL d hs
  apply le_trans _ (show (k:ℝ)*(9*X/T+(X/T+2)) ≤ 12*k*(X/T) by
    rw [mul_div_assoc]
    have e := (one_le_div ht₀).mpr hh
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)])
  apply sparse_sum hi (by positivity) (by positivity) h
    (fun n => by rw [norm_mul,wave_norm,mul_one]; exact hw.2 n)
  intro J _ hJ hg
  have hj := regular_log ha hX hJ t T d hg
  exact grid_cancellation hJ h₀ hw hP hPW hW hHW ht₁ hH hj
    (by unfold slopeFloor; positivity) (by positivity) (by positivity) (tuned_grid ht hp hc hx he)

theorem log_high (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hi : InScale X I) (ht : 2 ≤ T) (hd : 0 < d)
    (hc : slopeMajorant (beta a b) d ≤ T) (hs : packingCost (beta a b) d < T)
    (hc' : slopeMajorant (beta a b) 0 ≤ T) (hs' : packingCost (beta a b) 0 < T)
    (hx : T^(requiredPower k d) ≤ X) (hb : T^(switchPower k d) ≤ momentSize (beta a b) t X)
    (hu : momentSize (beta a b) t X ≤ X^d)
    (hP : 0 < P) (hp : (P:ℝ) ≤ T) (hw : Weight P w) :
    ‖(∑ n ∈ I, w n * wave (logPhase a b t) n) -
      cycle P w * cellIntegral (logPhase a b t) I‖ ≤ 19*k*(X/T) := by
  have ht₁ : 1 ≤ T := by linarith
  obtain ⟨l,r,s,u⟩ := scale_hierarchy k d
  have hg := integral_saving ha hX ht₁ hc' hs'
    ((pow_le_pow_right₀ ht₁ (((l.trans r).trans s).trans u)).trans hx)
    t ((pow_le_pow_right₀ ht₁ (r.trans s)).trans hb) hi
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (log_high_sum ha hX hi ht hd hc hs hx hb hu hP hp hw)
    ((mul_le_of_le_one_left (norm_nonneg _) (cycle_norm hP hw.2)).trans hg)).trans_eq (by ring)

end
end AffineElliott
end

-- AffineElliott.LogShort
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X A η : ℝ}

theorem select_exponent (k d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ X : ℝ, 0 < X → ((X^η)^3)^(requiredPower k d) = X := by
  have hn : 0 < requiredPower k d := Nat.add_pos_right _ (by decide : 0 < 3)
  refine ⟨(3*(requiredPower k d:ℝ))⁻¹,by positivity,fun X hx => ?_⟩
  rw [← pow_mul,← rpow_mul_natCast hx.le,Nat.cast_mul]
  rw [show ((3:ℕ):ℝ) = 3 by norm_num,inv_mul_cancel₀ (by positivity),rpow_one]

theorem log_short (ha : Forms a b) : LogShort a b := by
  intro A hA
  obtain ⟨d,hd⟩ := exists_nat_gt (A+1)
  have hd₀ : 0 < d := Nat.cast_pos.mp (by linarith : (0:ℝ) < d)
  obtain ⟨η,hη,he⟩ := select_exponent k d
  have h := tendsto_rpow_atTop hη
  let v := beta a b
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2*shiftRadius v),
    h.eventually_ge_atTop 2,h.eventually_ge_atTop (19*k+5),
    h.eventually_ge_atTop (slopeMajorant v d),h.eventually_gt_atTop (packingCost v d),
    h.eventually_ge_atTop (slopeMajorant v 0),h.eventually_gt_atTop (packingCost v 0),
    momentSize_eventually v A] with X hx hX h₂ hk hc hs hc' hs' hB
  intro t ht I hi P hP hp w hw
  let T := (X^η)^3
  have h₁ : 1 ≤ X^η := by linarith
  have hx' := zero_lt_one.trans_le hx
  have ht' : X^η ≤ T := le_self_pow₀ h₁ (by decide)
  have ht₂ := h₂.trans ht'
  have hT := (he X hx').le
  have hb : momentSize v t X ≤ X^d :=
    (hB t ht).trans ((rpow_le_rpow_of_exponent_le hx hd.le).trans_eq (rpow_natCast X d))
  have hlim : (19*k+5)*(X/T) ≤ X/(X^η)^2 := by
    apply (mul_le_mul_of_nonneg_right hk (by unfold T; positivity)).trans_eq
    unfold T
    field_simp
  refine le_trans ?_ hlim
  rcases le_total (momentSize v t X) (T^switchPower k d) with hl|hl
  · have hm : slopeCost v 0 ≤ T := by
      apply le_trans _ (hc'.trans ht')
      unfold slopeMajorant
      linarith [slopeCost_nonneg v 1]
    exact (log_low ha hX hi ht₂ hm hT hl hP (hp.trans ht') hw).trans
      (mul_le_mul_of_nonneg_right (by simp) (by unfold T; positivity))
  exact (log_high ha hX hi ht₂ hd₀ (hc.trans ht') (hs.trans_le ht') (hc'.trans ht')
    (hs'.trans_le ht') hT hl hb hP (hp.trans ht') hw).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by unfold T; positivity))

end
end AffineElliott
end

-- AffineElliott.Billingsley
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X K : ℝ} {f : Profile → ℝ}

theorem list_long (hX : 1 < X) (hl : 256 ≤ log X)
    (hi : ∀ p ∈ ⌊X⌋₊.primesLE, ListApprox (X/p)) (hk : 0 ≤ K)
    (hf : RLip K f) (h0 : f 0 = 0) :
    listRate X * |listMean X f - pdMean f| ≤ 64*K := by
  let A := ∑ p ∈ ⌊X⌋₊.primesLE, logWeight p * listMean (X/p) (f ∘ stick (log p/log X))
  let B := primeQuadrature X (fun u => pdMean (f ∘ stick u))
  have ha : |log X * listMean X f - A| ≤ 14*K := listMean_rec hX hf hk h0
  have hb : |B - log X * pdMean f| ≤ 42*K := pd_quadrature hX (by linarith) hk hf h0
  have hd : listRate X * |A-B| ≤ 64*K*((7/8)*log X) :=
    list_discount_total hX hl hi hk hf
  have hr : listRate X ≤ log X / 7 := by
    rw [listRate, sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have hx := log_pos hX
  apply le_of_mul_le_mul_left _ hx
  rw [mul_left_comm, ← abs_of_pos hx, ← abs_mul, mul_sub, abs_of_pos hx]
  have htriangle := (abs_sub_le (log X * listMean X f) A (log X * pdMean f)).trans
    (add_le_add ha ((abs_sub_le A B _).trans (add_le_add le_rfl hb)))
  apply (mul_le_mul_of_nonneg_left htriangle (listRate_pos hX.le).le).trans
  linarith [mul_le_mul_of_nonneg_right hr hk]

theorem list_approx (hX : 1 ≤ X) : ListApprox X := by
  generalize he : ⌊X⌋₊ = N
  induction N using Nat.strong_induction_on generalizing X with
  | ind N ih =>
    intro K f hk hf
    let g := fun x => f x - f 0
    have hg : RLip K g := by
      intro x y
      simpa [g] using hf x y
    have h0 : g 0 = 0 := sub_self _
    rw [← list_center hX hk hf]
    rcases lt_or_ge (log X) 256 with hl|hl
    · exact list_short hX hl hk hg h0
    have hx : 1 < X := lt_of_le_of_ne hX (by rintro rfl; norm_num at hl)
    apply list_long hx hl _ hk hg h0
    intro p hp
    have h := prime_subscale hX hp
    intro C g hc hg
    exact ih _ (he ▸ h.2) h.1 rfl hc hg

theorem billingsley_bound (hX : 1 ≤ X) (hk : 0 ≤ K) (hf : RLip K f) :
    |listMean X f - pdMean f| ≤ 64*K / √(1+log X) :=
  (le_div_iff₀ (listRate_pos hX)).mpr (by rw [mul_comm]; exact list_approx hX hk hf)

theorem listRate_tendsto : Tendsto listRate atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_log_atTop)

theorem billingsley (hk : 0 ≤ K) (hf : RLip K f) :
    Tendsto (fun X => listMean X f) atTop (𝓝 (pdMean f)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ (tendsto_const_nhds.div_atTop (a := 64*K) listRate_tendsto)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  rw [Real.dist_eq]
  exact billingsley_bound hX hk hf

end
end AffineElliott
end
