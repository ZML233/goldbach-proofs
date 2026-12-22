import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A027PrimeTwist
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A030Affine

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- AffineElliott.Repel
/-! # Repulsion of different twists on a dyadic prime band -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla.PrimeTwist
open ErdosGRH

theorem dyadic_count_grows (hGRH : DirichletLNonvanishingRightOfHalf) :
    Tendsto (fun Q => ((dyadicPrimes Q).card:ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun A => ?_
  filter_upwards [eventually_dyadic_lower hGRH,eventually_ge_atTop 2,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (16*A)] with Q hQ h hA
  have h₀ : 0 < Q := by linarith
  have h₁ := log_pos (show 1 < Q by linarith)
  have h₂ := sqrt_pos_of_pos h₀
  have e := log_pow (√Q) 2
  rw [sq_sqrt h₀.le,Nat.cast_ofNat] at e
  have hl : log Q ≤ 2*√Q := by linarith [log_le_self h₂.le]
  have hk : √Q / 2 ≤ Q / log Q := by
    rw [div_le_div_iff₀ (by norm_num) h₁]
    nlinarith [sq_sqrt h₀.le,mul_le_mul_of_nonneg_left hl h₂.le]
  linarith

theorem dyadic_small_error : ∀ᶠ n : ℝ in atTop, 576000 * n ^ ((2:ℝ)/3) ≤ n/4 := by
  filter_upwards [eventually_ge_atTop ((576000*4:ℝ)^3)] with n hn
  have hn' : 0 ≤ n := (by norm_num : (0:ℝ) ≤ (576000*4:ℝ)^3).trans hn
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  apply (pow_le_pow_iff_left₀ (by positivity) hn' (by decide : 3 ≠ (0:ℕ))).mp
  rw [mul_pow,mul_pow,← rpow_mul_natCast hn',show (2:ℝ)/3 * (↑(3:ℕ):ℝ) = 2 by norm_num,rpow_two]
  linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg n)]

theorem dyadic_small (hGRH : DirichletLNonvanishingRightOfHalf) {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, (log X)^44 ≤ D → D ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^A → ∀ (χ : DirichletCharacter ℂ q) (u : ℝ),
    |u| ≤ X^A → (χ ≠ 1 ∨ 400 ≤ |u|) →
    ‖∑ p ∈ dyadicPrimes D, twist χ u p‖ ≤ ((dyadicPrimes D).card:ℝ)/2 := by
  have hg : Tendsto (fun X => log X ^ 44) atTop atTop :=
    (tendsto_pow_atTop (by decide : 44 ≠ 0)).comp tendsto_log_atTop
  obtain ⟨D₀,hD⟩ := eventually_atTop.mp ((dyadic_count_grows hGRH).eventually dyadic_small_error)
  filter_upwards [eventually_norm_twisted_prime_expansion hGRH A hA,
    hg.eventually_ge_atTop D₀] with X h e
  intro D hd hl q hq hq' χ u hu hex
  have he := hD D (e.trans hd)
  have h₀ : 0 ≤ ((dyadicPrimes D).card:ℝ) := by positivity
  apply (h D hd hl q hq' χ u hu).trans
  split
  · rename_i hχ
    have ht := hex.resolve_left (not_not.mpr hχ)
    have ht' : 96 * ((dyadicPrimes D).card:ℝ)/(1+|u|) ≤ ((dyadicPrimes D).card:ℝ)/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith

def charge (f g : ℕ → ℂ) (p : ℕ) : ℝ := (1-(f p * conj (g p)).re) / p

theorem charge_nonneg {f g : ℕ → ℂ} (hf : CompleteDisk f) (hg : CompleteDisk g)
    {p : ℕ} (hp : p.Prime) : 0 ≤ charge f g p := by
  refine div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)) (by positivity)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 p hp.pos)).trans (hf.2.1 p hp.pos)

/-- Unweighted cancellation on a dyadic prime interval suffices. Bounding
the denominator above and below saves a summation by parts. -/
theorem dyadic_repulsion {D : ℝ} (hD : 0 < D) {f g : ℕ → ℂ} (hf : CompleteDisk f)
    (hg : CompleteDisk g) (h : ‖∑ p ∈ dyadicPrimes D, f p * conj (g p)‖ ≤
    ((dyadicPrimes D).card:ℝ)/2) :
    ∑ p ∈ dyadicPrimes D, 1/(p:ℝ) ≤ 4 * ∑ p ∈ dyadicPrimes D, charge f g p := by
  have e := (Complex.re_le_norm _).trans h
  rw [Complex.re_sum] at e
  have u : D * ∑ p ∈ dyadicPrimes D, 1/(p:ℝ) ≤ ((dyadicPrimes D).card:ℝ) := by
    rw [mul_sum]
    apply (sum_le_card_nsmul _ _ 1 ?_).trans (by simp)
    intro p hp
    have l := (mem_dyadicPrimes.mp hp).1
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one (hD.trans_le l)).mpr l
  have v : ∑ p ∈ dyadicPrimes D, (1-(f p * conj (g p)).re) ≤
      2*D * ∑ p ∈ dyadicPrimes D, charge f g p := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨l,r,pr⟩ := mem_dyadicPrimes.mp hp
    have h₀ := (hD.trans_le l).ne'
    exact le_trans (le_of_eq (show 1-(f p * conj (g p)).re = (p:ℝ) * charge f g p by
      rw [charge,mul_div_cancel₀ _ h₀])) (mul_le_mul_of_nonneg_right r.le (charge_nonneg hf hg pr))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at v
  apply le_of_mul_le_mul_left _ hD
  linarith

end
end ShiftAffine
end

-- AffineElliott.RepelBand
/-! # From dyadic repulsion to separation on the common range -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla.PrimeTwist

def highPrimes (P y : ℝ) := (primes y).filter fun p : ℕ => P ≤ p

theorem high_mem {P y : ℝ} (hy : 0 ≤ y) {p : ℕ} :
    p ∈ highPrimes P y ↔ p.Prime ∧ (p:ℝ) ≤ y ∧ P ≤ p := by
  rw [highPrimes,mem_filter,primes_mem hy,and_assoc]

theorem high_small {P y : ℝ} (hP : 1 ≤ P) (hy : 0 ≤ y) (h : y < 2*P) :
    ∑ p ∈ highPrimes P y, 1/(p:ℝ) ≤ 3 := by
  have hp := zero_lt_one.trans_le hP
  have he : ((highPrimes P y).card:ℝ) ≤ (⌊y⌋₊:ℝ)+1 := by
    have hs : highPrimes P y ⊆ range (⌊y⌋₊+1) :=
      Subset.trans (filter_subset _ _) (filter_subset _ _)
    exact_mod_cast (card_le_card hs).trans (card_range _).le
  apply (sum_le_card_nsmul _ _ (1/P) ?_).trans
  · rw [nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hp]
    linarith [Nat.floor_le hy]
  intro p hq
  exact one_div_le_one_div_of_le hp ((high_mem hy).mp hq).2.2

theorem high_split {P y : ℝ} (hy : 0 ≤ y) (h : 2*P ≤ y) (f : ℕ → ℝ) :
    ∑ p ∈ highPrimes P y, f p =
      ∑ p ∈ dyadicPrimes P, f p + ∑ p ∈ highPrimes (2*P) y, f p := by
  have he : highPrimes P y = dyadicPrimes P ∪ highPrimes (2*P) y := by
    ext p
    rw [mem_union,mem_dyadicPrimes,high_mem hy,high_mem hy]
    constructor
    · rintro ⟨pr,h₁,h₂⟩
      rcases lt_or_ge (p:ℝ) (2*P) with e|e
      · exact Or.inl ⟨h₂,e,pr⟩
      exact Or.inr ⟨pr,h₁,e⟩
    · rintro (⟨a,b,c⟩|⟨a,b,c⟩)
      · exact ⟨c,b.le.trans h,a⟩
      exact ⟨a,b,by linarith [Nat.cast_nonneg (α:=ℝ) p]⟩
  rw [he,sum_union]
  exact disjoint_left.mpr fun p h₁ h₂ =>
    (mem_dyadicPrimes.mp h₁).2.1.not_ge ((high_mem hy).mp h₂).2.2

theorem high_repel {P y : ℝ} (hP : 1 ≤ P) (hy : 0 ≤ y)
    {f g : ℕ → ℂ} (hf : CompleteDisk f) (hg : CompleteDisk g)
    (h : ∀ D : ℝ, P ≤ D → 2*D ≤ y →
      ‖∑ p ∈ dyadicPrimes D, f p * conj (g p)‖ ≤ ((dyadicPrimes D).card:ℝ)/2) :
    ∑ p ∈ highPrimes P y, 1/(p:ℝ) ≤ 3 + 4 * ∑ p ∈ highPrimes P y, charge f g p := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt y (show (1:ℝ) < 2 by norm_num)
  have he : y < 2^n * P := hn.trans_le (le_mul_of_one_le_right (by positivity) hP)
  clear hn
  induction n generalizing P with
  | zero =>
    rw [pow_zero,one_mul] at he
    exact (high_small hP hy (by linarith)).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (sum_nonneg fun _ hp => charge_nonneg hf hg ((high_mem hy).mp hp).1)))
  | succ n ih =>
    rcases lt_or_ge y (2*P) with h₁|h₁
    · exact (high_small hP hy h₁).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (sum_nonneg fun _ hp => charge_nonneg hf hg ((high_mem hy).mp hp).1)))
    rw [pow_succ,mul_assoc] at he
    have hw := ih (P:=2*P) (by linarith) (fun D hD => h D (by linarith)) he
    have hk := dyadic_repulsion (zero_lt_one.trans_le hP) hf hg (h _ le_rfl h₁)
    rw [high_split hy h₁,high_split hy h₁ (charge f g)]
    linarith

theorem high_difference {P y : ℝ} (hy : 0 ≤ y) {f g : ℕ → ℂ} (hf : CompleteDisk f)
    (hg : CompleteDisk g) (h : ∀ p ∈ primes y, f p = g p)
    {q b : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) (s t : ℝ) :
    ∑ p ∈ highPrimes P y, charge (twist χ s) (twist ψ t) p ≤
    2*distSq f (twist χ s) y + 2*distSq g (twist ψ t) y := by
  have sub : highPrimes P y ⊆ primes y := filter_subset _ _
  change _ ≤ 2*∑ p ∈ primes y, charge f (twist χ s) p + 2*∑ p ∈ primes y, charge g (twist ψ t) p
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sub ?_)
  · intro p hp
    have pr := ((high_mem hy).mp hp).1
    simp only [charge,← h p (sub hp),← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (discrepancy_triangle (hf.2.1 p pr.pos)
      (twist_norm χ s pr.pos) (twist_norm ψ t pr.pos)) (by positivity)
  intro p hp _
  have pr := (mem_filter.mp hp).2
  exact add_nonneg (mul_nonneg (by norm_num) (charge_nonneg hf (twist_disk _ _) pr))
    (mul_nonneg (by norm_num) (charge_nonneg hg (twist_disk _ _) pr))

theorem high_mass : ∃ C : ℝ, 0 ≤ C ∧ ∀ P y : ℝ, 2 ≤ P → P ≤ y →
    log (log y) - log (log P) - C ≤ ∑ p ∈ highPrimes P y, 1/(p:ℝ) := by
  obtain ⟨C,hC,h⟩ := band_mertens
  refine ⟨C,hC,fun P y hp hy => ?_⟩
  have e := (abs_le.mp (h P y hp hy)).1
  refine le_trans (by linarith only [e] :
    log (log y)-log (log P)-C ≤ ∑ p ∈ primes y \ primes P, 1/(p:ℝ))
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
  intro p hg
  obtain ⟨a,b⟩ := mem_sdiff.mp hg
  refine mem_filter.mpr ⟨a,le_of_not_ge ?_⟩
  exact fun hle => b ((primes_mem (by linarith : 0 ≤ P)).mpr ⟨(mem_filter.mp a).2,hle⟩)

end
end ShiftAffine
end

-- AffineElliott.Separation
/-! # Uniform separation without primitivity in the dyadic estimate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH ArrayChowla.PrimeTwist

variable {A γ : ℝ}

theorem loglog_little (hγ : 0 < γ) (C : ℝ) :
    ∀ᶠ r : ℝ in atTop, log r + C < γ*r := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).def
    (show 0 < γ/2 by positivity)
  filter_upwards [h,eventually_gt_atTop (2*C/γ),eventually_ge_atTop 0] with r h₁ h₂ h₃
  change ‖log r‖ ≤ γ/2 * ‖r ^ (1:ℝ)‖ at h₁
  rw [rpow_one,norm_of_nonneg h₃] at h₁
  linarith [(div_lt_iff₀ hγ).mp h₂,Real.le_norm_self (log r)]

theorem loglog_grows : Tendsto (fun x => log (log x)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop

theorem log_power_grows (hγ : 0 < γ) : Tendsto (fun x => (log x)^γ) atTop atTop :=
  (tendsto_rpow_atTop hγ).comp tendsto_log_atTop

/-- The primes below any fixed power of log X occupy a vanishing fraction
of the harmonic mass of primes up to exp((log X)^γ). -/
theorem high_supply (hγ : 0 < γ) (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^γ) ≤ y →
    γ/2 * log (log X) + 3 < ∑ p ∈ highPrimes ((log X)^A) y, 1/(p:ℝ) := by
  obtain ⟨C,hC,h⟩ := high_mass
  filter_upwards [(log_power_grows hA).eventually_ge_atTop 2,
    loglog_grows.eventually (loglog_little (show 0 < γ/2 by positivity) (log A + C + 3)),
    loglog_grows.eventually_gt_atTop 0,tendsto_log_atTop.eventually_gt_atTop 0] with X hp he hr hx
  intro y hy
  have hl := log_le_log (exp_pos _) hy
  rw [log_exp] at hl
  have hl' := log_le_log (rpow_pos_of_pos hx _) hl
  rw [log_rpow hx] at hl'
  have e : log (log ((log X)^A)) = log A + log (log (log X)) := by
    rw [log_rpow hx,log_mul hA.ne' (by exact ne_of_gt hr)]
  have hP : (log X)^A ≤ y := by
    have h₁ : log (log ((log X)^A)) ≤ log (log y) := by linarith [mul_pos hγ hr]
    exact (log_le_log_iff (by linarith : 0 < (log X)^A) ((exp_pos _).trans_le hy)).mp
      ((log_le_log_iff (log_pos (by linarith)) ((rpow_pos_of_pos hx _).trans_le hl)).mp h₁)
  exact lt_of_lt_of_le (by linarith) (h _ _ hp hP)

theorem logarithm_box (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ q b : ℕ, (q:ℝ) ≤ (log X)^A → (b:ℝ) ≤ (log X)^A →
    (↑(q*b):ℝ) ≤ X^(A+A) ∧ (↑(q*b):ℝ) < (log X)^(2*A+44) := by
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1,eventually_gt_atTop 1] with X h hx
  intro q b hq hb
  have hp : 0 < X := by linarith
  have hn : 0 ≤ log X := by linarith
  have hk : (↑(q*b):ℝ) ≤ (log X)^(A+A) := by
    rw [Nat.cast_mul,rpow_add (by linarith : 0 < log X)]
    gcongr
  exact ⟨hk.trans (rpow_le_rpow hn (log_le_self hp.le) (by linarith)),
    hk.trans_lt (rpow_lt_rpow_of_exponent_lt h (by linarith))⟩

theorem difference_box {X s t : ℝ} (hX : 2 ≤ X) (hA : 1 ≤ A)
    (hs : |s| ≤ X^A) (ht : |t| ≤ X^A) : |s-t| ≤ X^(A+A) := by
  have hx : 0 < X := by linarith
  have he : 2 ≤ X^A := hX.trans (self_le_rpow_of_one_le (by linarith) hA)
  rw [rpow_add hx]
  exact (abs_sub _ _).trans (by nlinarith)

/-- On any common prime range up to exp((log X)^γ), two good fits must agree
at the product level. Their heights differ by less than an absolute constant. -/
theorem separate_twists (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) (hγ : 0 < γ) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^γ) ≤ y → y ≤ X →
    ∀ f g : ℕ → ℂ, CompleteDisk f → CompleteDisk g → (∀ p ∈ primes y, f p = g p) →
    ∀ (q b : ℕ) [NeZero q] [NeZero b], (q:ℝ) ≤ (log X)^A → (b:ℝ) ≤ (log X)^A →
    ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) (s t : ℝ),
    |s| ≤ X^A → |t| ≤ X^A →
    distSq f (twist χ s) y + distSq g (twist ψ t) y ≤ γ/16 * log (log X) →
    Aligned χ ψ ∧ |s-t| < 400 := by
  let E := 2*A+44
  have he : 44 ≤ E := by unfold E; linarith
  filter_upwards [eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 1,
    high_supply hγ (show 0 < E by linarith),logarithm_box hA,
    dyadic_small hGRH (show 0 ≤ A+A by linarith)] with X hx hl h high hdyad
  intro y hy hyX f g hf hg hag q b hq hb h₁ h₂ χ ψ s t hs ht hd
  by_contra! hbad
  have hor : quotientChar χ ψ ≠ 1 ∨ 400 ≤ |s-t| := by
    by_cases hχ : quotientChar χ ψ = 1
    · exact Or.inr (hbad (quotient_principal.mp hχ))
    exact Or.inl hχ
  obtain ⟨hm,hP⟩ := high q b h₁ h₂
  let P := (log X)^E
  have hy₀ := ((exp_pos _).trans_le hy).le
  have hc : 1 ≤ P := one_le_rpow hl (by linarith)
  have hu : (log X)^44 ≤ P := by
    rw [← rpow_natCast]
    norm_num only [Nat.cast_ofNat]
    exact rpow_le_rpow_of_exponent_le hl he
  have rep := high_repel hc hy₀ (twist_disk χ s) (twist_disk ψ t) (by
    intro D hd hD
    have hd' : D ≤ X := by linarith
    have hw := hdyad D (hu.trans hd) hd' (q*b) hm (quotientChar χ ψ) (s-t)
      (difference_box hx hA hs ht) hor
    refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl ?_))) hw
    intro p hp
    obtain ⟨l,_,pr⟩ := mem_dyadicPrimes.mp hp
    have e : (q*b:ℕ) < p := by exact_mod_cast (hP.trans_le (hd.trans l))
    exact (twist_quotient χ ψ s t pr.pos (Nat.coprime_of_lt_prime (NeZero.ne _) e pr)).symm)
  have hv := high_difference (P:=P) hy₀ hf hg hag χ ψ s t
  have hm' := h y hy
  change γ/2 * log (log X) + 3 < ∑ p ∈ highPrimes P y, 1/(p:ℝ) at hm'
  linarith

end
end ShiftAffine
end

-- AffineElliott.PrimitiveFit
/-! # Bounded loss on primes at a polylogarithmic level -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open DirichletCharacter
variable {q : ℕ} {A ε : ℝ} {f : ℕ → ℂ}

theorem prefix_mertens : ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    |(∑ p ∈ primes y, 1/(p:ℝ)) - log (log y)| ≤ C := by
  obtain ⟨C,h⟩ := OAI.TwoPointCorrelations.primeReciprocalInput
  exact ⟨C,fun y hy => by rw [primes_sieve]; exact h y hy⟩

theorem low_cost (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∑ p ∈ primes ((log X)^A), 1/(p:ℝ) ≤ ε*log (log X) := by
  obtain ⟨C,h⟩ := prefix_mertens
  filter_upwards [(log_power_grows hA).eventually_ge_atTop 2,loglog_grows.eventually_gt_atTop 0,
    loglog_grows.eventually (loglog_little hε (log A + C)),
    tendsto_log_atTop.eventually_gt_atTop 0] with X hx hr he hl
  have hv := (abs_le.mp (h _ hx)).2
  rw [log_rpow hl,log_mul hA.ne' hr.ne'] at hv
  linarith

/-- Uniform cost for arbitrary changes to the low primes. -/
theorem distance_edited {y Y : ℝ} (hY : 0 ≤ Y) (hf : CompleteDisk f)
    {g h : ℕ → ℂ} (hg : CompleteDisk g) (hh : CompleteDisk h)
    (he : ∀ p : ℕ, p.Prime → Y < p → g p = h p) :
    distSq f h y ≤ distSq f g y + 2 * ∑ p ∈ primes Y, 1/(p:ℝ) := by
  let T := (primes y).filter fun p : ℕ => (p:ℝ) ≤ Y
  have hs : T ⊆ primes Y := fun p hp =>
    (primes_mem hY).mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  have hv := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)) hs
    (fun p _ _ => by positivity)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hv
    (show (0:ℝ) ≤ 2 by norm_num)) _)
  unfold T
  rw [distSq,distSq,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have pr := (mem_filter.mp hp).2
  split
  · refine le_add_of_nonneg_of_le (charge_nonneg hf hg pr) ?_
    rw [← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h₁ := Complex.abs_re_le_norm (f p * conj (h p))
    rw [norm_mul,Complex.norm_conj] at h₁
    have h₂ := h₁.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (hh.2.1 p pr.pos)).trans (hf.2.1 p pr.pos))
    linarith [(abs_le.mp h₂).1]
  · rename_i l
    rw [he p pr (lt_of_not_ge l),mul_zero,add_zero]

theorem replace_primitive (hf : CompleteDisk f) [NeZero q] (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hq : (q:ℝ) ≤ Y) (t y : ℝ) :
    distSq f (twist χ.primitiveCharacter t) y ≤
      distSq f (twist χ t) y + 2 * ∑ p ∈ primes Y, 1/(p:ℝ) := by
  refine distance_edited ((Nat.cast_nonneg _).trans hq) hf (twist_disk _ _) (twist_disk _ _) ?_
  intro p hp h
  have e : q < p := by exact_mod_cast hq.trans_lt h
  rw [twist,twist,primitive_value χ (Nat.coprime_of_lt_prime (NeZero.ne q) e hp)]

/-- Paper's candidate condition with an explicit exponent for the box. -/
def HasFit (f : ℕ → ℂ) (X y A ε : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (log X)^A ∧ ∃ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive ∧ ∃ t : ℝ, |t| ≤ X^A ∧ distSq f (twist χ t) y ≤ ε * log (log X)

theorem primitive_fit {y X t : ℝ} (hf : CompleteDisk f) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : (q:ℝ) ≤ (log X)^A) (ht : |t| ≤ X^A)
    (hd : distSq f (twist χ t) y + 2 * ∑ p ∈ primes ((log X)^A), 1/(p:ℝ) ≤ ε * log (log X)) :
    HasFit f X y A ε :=
  ⟨χ.conductor,Nat.pos_of_ne_zero χ.conductor_ne_zero,
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)).trans hq,
    χ.primitiveCharacter,χ.primitiveCharacter_isPrimitive,t,ht,
    (replace_primitive hf χ hq t y).trans hd⟩

end
end ShiftAffine
end

-- AffineElliott.WideSeparation
/-! # Twist separation for polynomially large moduli -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH ArrayChowla.PrimeTwist

variable {A γ : ℝ} {q b : ℕ}

theorem char_nonunit (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : ¬n.Coprime q) :
    χ n = 0 := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hn)

/-- Both sides vanish on nonunits, so the product level need not be below the band. -/
theorem twist_quotient_all [NeZero q] [NeZero b] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ b) (s t : ℝ) {n : ℕ} (hn : 0 < n) :
    twist (quotientChar χ ψ) (s-t) n = twist χ s n * conj (twist ψ t n) := by
  by_cases hc : n.Coprime (q*b)
  · exact twist_quotient χ ψ s t hn hc
  have h₀ := char_nonunit (quotientChar χ ψ) hc
  by_cases hq : n.Coprime q
  · have hb := char_nonunit ψ (fun e => hc (hq.mul_right e))
    simp [twist,h₀,hb]
  simp [twist,h₀,char_nonunit χ hq]

theorem polynomial_separation (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) (hγ : 0 < γ) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^γ) ≤ y → y ≤ X →
    ∀ f g : ℕ → ℂ, CompleteDisk f → CompleteDisk g → (∀ p ∈ primes y, f p = g p) →
    ∀ (q b : ℕ) [NeZero q] [NeZero b], (q:ℝ) ≤ X^A → (b:ℝ) ≤ X^A →
    ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) (s t : ℝ),
    |s| ≤ X^A → |t| ≤ X^A →
    distSq f (twist χ s) y + distSq g (twist ψ t) y ≤ γ/16 * log (log X) →
    Aligned χ ψ ∧ |s-t| < 400 := by
  filter_upwards [eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 1,
    high_supply hγ (show (0:ℝ) < 44 by norm_num),
    dyadic_small hGRH (show 0 ≤ A+A by linarith)] with X hx hl h hdyad
  intro y hy hyX f g hf hg hag q b hq hb h₁ h₂ χ ψ s t hs ht hd
  by_contra! hbad
  have hor : quotientChar χ ψ ≠ 1 ∨ 400 ≤ |s-t| := by
    by_cases hχ : quotientChar χ ψ = 1
    · exact Or.inr (hbad (quotient_principal.mp hχ))
    exact Or.inl hχ
  have hm : (↑(q*b):ℝ) ≤ X^(A+A) := by
    rw [Nat.cast_mul,rpow_add (by linarith : 0 < X)]
    have hx₀ : 0 ≤ X := by linarith
    gcongr
  let P := (log X)^44
  have hy₀ := ((exp_pos _).trans_le hy).le
  have hc : 1 ≤ P := one_le_pow₀ hl
  have rep := high_repel hc hy₀ (twist_disk χ s) (twist_disk ψ t) (by
    intro D hd hD
    have hd' : D ≤ X := by linarith
    have hw := hdyad D hd hd' (q*b) hm (quotientChar χ ψ) (s-t)
      (difference_box hx hA hs ht) hor
    refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl ?_))) hw
    intro p hp
    exact (twist_quotient_all χ ψ s t (mem_dyadicPrimes.mp hp).2.2.pos).symm)
  have hv := high_difference (P:=P) hy₀ hf hg hag χ ψ s t
  have hm' := h y hy
  rw [show (44:ℝ) = (↑(44:ℕ):ℝ) by norm_num,rpow_natCast] at hm'
  change γ/2 * log (log X) + 3 < ∑ p ∈ highPrimes P y, 1/(p:ℝ) at hm'
  linarith

end
end ShiftAffine
end

-- AffineElliott.PrimePole
/-! # Keeping the principal residue through sharp differencing and removal of prime powers -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/- The initialSegment calculation adapts Vojdanovski's norm_log_prime_sum and
norm_twisted_sum and the higher prime power estimate in Uniform.lean.
The pole is retained as a complex number. See NOTICE. -/

open ErdosGRH ArrayChowla.PrimeTwist
open scoped ArithmeticFunction.vonMangoldt

/-- Unit smoothing of the primitive of the phase costs at most one.
The bound is independent of the frequency, even when it dwarfs x. -/
theorem pole_discrepancy (t : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(kernel x 1 ((t:ℂ)*Complex.I+1) - 1/((t:ℂ)*Complex.I+1)) -
      ∫ v in (1:ℝ)..x, powerPhase t v‖ ≤ 1 := by
  let s : ℂ := (t:ℂ)*Complex.I+1
  have hs : 0 < s.re := by simp [s]
  have hu : ∀ w ∈ Set.uIoc x (x+1),
      ‖1/s * (w:ℂ)^s - 1/s * (x:ℂ)^s‖ ≤ 1 := by
    rw [Set.uIoc_of_le (by linarith)]
    intro w hw
    rw [show 1/s * (w:ℂ)^s - 1/s * (x:ℂ)^s = ∫ v in x..w, powerPhase t v by
      rw [powerPhase_integral]
      dsimp [s]
      ring]
    exact (powerPhase_integral_norm t (by linarith) hw.1.le).trans (by linarith [hw.2])
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hu
  rw [intervalIntegral.integral_sub
    ((intervalIntegral.intervalIntegrable_cpow' (by linarith : -1 < s.re)).const_mul _)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const, add_sub_cancel_left,one_smul,abs_one,mul_one] at h
  rw [kernel_eq_integral (by linarith) one_pos hs,Complex.ofReal_one,one_mul,
    powerPhase_integral,Complex.ofReal_one,Complex.one_cpow]
  change ‖1/s * (∫ w in x..x+1, (w:ℂ)^s) - 1/s - ((x:ℂ)^s-1)/s‖ ≤ 1
  convert h using 2
  ring

theorem remove_powers {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ Λ n)
    {x : ℕ} (hx : 1 ≤ x) (z : ℂ) :
    ‖(∑ n ∈ Icc 1 x with n.Prime, c n) - z‖ ≤
      ‖(∑ n ∈ Icc 1 x, c n) - z‖ + 2 * √x * log x := by
  have h := Chebyshev.psi_sub_theta_le (x := (x : ℝ)) (by exact_mod_cast hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  rw [eq_sub_of_add_eq (sum_filter_add_sum_filter_not (Icc 1 x) Nat.Prime c), sub_right_comm]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  exact (norm_sum_le_of_le _ fun n _ => hc n).trans h

variable {q : ℕ} [NeZero q]

/-- A log-weighted prime initialSegment with its principal integral subtracted. -/
theorem sharp_prime_prefix (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ q) (t : ℝ) {x : ℕ} {X : ℝ} (hx : 1 ≤ x) (hxX : (x:ℝ) ≤ X) :
    ‖(∑ n ∈ Icc 1 x with n.Prime, ShiftAffine.twist χ t n * (log n:ℂ)) -
      (if χ = 1 then (1:ℂ) else 0) * (∫ v in (1:ℝ)..(x:ℝ), powerPhase t v)‖ ≤
      1 + 9000 * √(X + 1) * (conductorLog q t X) ^ 3 * log (X + 6) := by
  have hI := bridgeInput_entireL χ (fun _ hs => entireL_ne_zero_of_GRH hGRH χ hs)
  have hx' : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have hL := two_le_conductorLog (N := q) t (hx'.trans hxX)
  have hδ : 0 < (conductorLog q t X)⁻¹ := inv_pos.mpr (by linarith)
  have hδ₂ : (conductorLog q t X)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hL
  have hest := twistedEngine hI t hx' one_pos hδ hδ₂
  rw [psi1_diff_one,Complex.ofReal_one,div_one,div_one] at hest
  let a := fun n : ℕ => χ n * (Λ n : ℂ)
  have heq : (∑ n ∈ Icc 1 x with n.Prime, ShiftAffine.twist χ t n * (log n:ℂ)) =
      ∑ n ∈ Icc 1 x with n.Prime, ArrayChowla.PrimeTwist.twist a t n := by
    refine sum_congr rfl (fun n hn => ?_)
    simp only [ShiftAffine.twist, ArrayChowla.PrimeTwist.twist, phase, a,
      ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
    ring
  rw [heq]
  refine (remove_powers (coeff_twist hI.coeff_le t) hx _).trans ?_
  rw [add_comm 1 (9000 * _ * _ * _)]
  let pole := (if χ = 1 then (1:ℂ) else 0) *
    (kernel x 1 ((t:ℂ)*Complex.I+1) - 1/((t:ℂ)*Complex.I+1))
  refine (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ pole _) le_rfl).trans ?_
  rw [add_right_comm]
  refine add_le_add ((add_le_add hest le_rfl).trans (conductorLog_prefix t hx' hxX)) ?_
  unfold pole
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by split <;> simp)).trans (pole_discrepancy t hx')

end
end ShiftAffine
end

-- AffineElliott.PrimeCells
/-! # Abel summation with the pole subtracted on every unit interval -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla.PrimeTwist ErdosGRH

/-- Discrete derivative of the continuous main term. -/
def poleCell (t : ℝ) (n : ℕ) := ∫ v in ((n:ℝ)-1)..(n:ℝ), powerPhase t v

theorem poleCell_succ (t : ℝ) (n : ℕ) :
    poleCell t (n+1) = ∫ v in (n:ℝ)..(n:ℝ)+1, powerPhase t v := by
  simp [poleCell]

/-- The weighted unit-cell errors have bounded total variation. -/
theorem prime_cells (t : ℝ) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ‖(∑ n ∈ Icc (a+1) b, (((log n)⁻¹:ℝ):ℂ) * poleCell t n) -
      ∫ v in (a:ℝ)..(b:ℝ), primeDensity t v‖ ≤ (log a)⁻¹ - (log b)⁻¹ := by
  have ha' : 1 < (a:ℝ) := by exact_mod_cast (show 1 < a by omega)
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n han ih =>
    have hn : 1 < (n:ℝ) := ha'.trans_le (by exact_mod_cast han)
    rw [sum_Icc_succ_top (by omega),poleCell_succ,Nat.cast_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (primeDensity_integrable t ha' hn)
        (primeDensity_integrable t hn (by linarith)), add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add ih (primeDensity_cell t hn)).trans (by linarith))

/-- Complex discrepancy before removal of the log weight. -/
def cellDiscrepancy (c : ℕ → ℂ) (t : ℝ) (z : ℂ) (n : ℕ) :=
  (if n.Prime then c n * (log n:ℂ) else 0) - z * poleCell t n

theorem cell_prefix (c : ℕ → ℂ) (t : ℝ) (z : ℂ) {b : ℕ} (hb : 1 ≤ b) :
    (∑ n ∈ Icc 1 b, cellDiscrepancy c t z n) =
      (∑ n ∈ Icc 1 b with n.Prime, c n * (log n:ℂ)) -
        z * (∫ v in (1:ℝ)..(b:ℝ), powerPhase t v) - z * poleCell t 1 := by
  induction b, hb using Nat.le_induction with
  | base => simp [sum_filter,cellDiscrepancy]
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_filter,sum_filter,sum_Icc_succ_top (by omega),
      cellDiscrepancy,poleCell_succ t n,Nat.cast_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (powerPhase_integrable t 1 n)
        (powerPhase_integrable t n (n+1))]
    ring

theorem norm_cell_interval (c : ℕ → ℂ) (t : ℝ) (z : ℂ) {a b : ℕ} {E : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b)
    (h : ∀ m, a ≤ m → m ≤ b →
      ‖(∑ n ∈ Icc 1 m with n.Prime, c n * (log n:ℂ)) -
       z * (∫ v in (1:ℝ)..(m:ℝ), powerPhase t v)‖ ≤ E) :
    ‖∑ n ∈ Icc (a+1) b, cellDiscrepancy c t z n‖ ≤ 2*E := by
  have hc : (∑ n ∈ Icc 1 a, cellDiscrepancy c t z n) +
      (∑ n ∈ Icc (a+1) b, cellDiscrepancy c t z n) =
      ∑ n ∈ Icc 1 b, cellDiscrepancy c t z n := by
    rw [show Icc (a+1) b = Ioc a b by ext; simp,
      show Icc 1 a = Ioc 0 a by rfl, show Icc 1 b = Ioc 0 b by rfl]
    exact sum_Ioc_consecutive _ (Nat.zero_le _) hab
  rw [eq_sub_of_add_eq' hc,cell_prefix c t z (by omega : 1 ≤ b),
    cell_prefix c t z (by omega : 1 ≤ a), sub_sub_sub_cancel_right,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h b hab le_rfl) (h a le_rfl hab))

theorem norm_prime_discrepancy (c : ℕ → ℂ) (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    {a b : ℕ} {E : ℝ} (ha : 2 ≤ a) (hab : a < b)
    (h : ∀ m, a ≤ m → m ≤ b →
      ‖(∑ n ∈ Icc 1 m with n.Prime, c n * (log n:ℂ)) -
       z * (∫ v in (1:ℝ)..(m:ℝ), powerPhase t v)‖ ≤ E) :
    ‖(∑ n ∈ Icc (a+1) b with n.Prime, c n) -
      z * (∫ v in (a:ℝ)..(b:ℝ), primeDensity t v)‖ ≤
      2 * E / log (↑(a+1:ℕ)) + (log a)⁻¹ := by
  have hp : ∀ n : ℕ, a ≤ n → 1 < (n:ℝ) := by
    intro n hn
    exact_mod_cast (show 1 < n by omega)
  have hw := norm_sum_Icc_antitone (cellDiscrepancy c t z) (fun n => (log n)⁻¹)
    (B := 2*E) (show a+1 ≤ b from hab) (inv_nonneg.mpr (log_pos (hp b hab.le)).le)
    (fun n hn _ => log_inv_anti (hp n (by omega)) (by exact_mod_cast Nat.le_succ _))
    (fun n hn hnb => norm_cell_interval c t z ha (by omega)
      (fun m hm hmn => h m hm (hmn.trans hnb)))
  let U := ∑ n ∈ Icc (a+1) b, (((log n)⁻¹:ℝ):ℂ) * poleCell t n
  have he : (∑ n ∈ Icc (a+1) b with n.Prime, c n) - z * U =
      ∑ n ∈ Icc (a+1) b, (((log n)⁻¹:ℝ):ℂ) * cellDiscrepancy c t z n := by
    unfold U
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun n hn => ?_)
    have hlog := Complex.ofReal_ne_zero.mpr (log_pos (hp n (by have := (mem_Icc.mp hn).1; omega))).ne'
    rw [cellDiscrepancy,Complex.ofReal_inv]
    split <;> field_simp
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z*U) _).trans (add_le_add ?_ ?_)
  · rw [he,div_eq_inv_mul]
    exact hw
  · rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans
      ((prime_cells t ha hab.le).trans
        (sub_le_self _ (inv_nonneg.mpr (log_pos (hp b hab.le)).le)))

end
end ShiftAffine
end

-- AffineElliott.PrimeInterval
/-! # A cubic error for arbitrary prime intervals, uniform in conductor and height -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH
open ArrayChowla.PrimeTwist (conductorLog two_le_conductorLog dyadic_error_le)

theorem inv_log_two : (log 2)⁻¹ ≤ 2 := by
  rw [inv_le_iff_one_le_mul₀ (log_pos (by norm_num : (1:ℝ)<2))]
  linarith [Real.log_two_gt_d9]

variable {q : ℕ} [NeZero q]

theorem prime_rounded (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ q) (t : ℝ) {D : ℝ} (hD : 2 ≤ D)
    {l r : ℕ} (hl : 2 ≤ l) (hlD : D ≤ (↑(l+1:ℕ):ℝ)) (hlr : l ≤ r) (hr : (r:ℝ) ≤ 2*D) :
    ‖(∑ n ∈ Icc (l+1) r with n.Prime, twist χ t n) -
      (if χ = 1 then (1:ℂ) else 0) * (∫ v in (l:ℝ)..(r:ℝ), primeDensity t v)‖ ≤
      144000 * √D * (conductorLog q t (2*D))^3 + 6 := by
  have hlog := log_pos (show 1<D by linarith)
  have hcon := two_le_conductorLog (N:=q) t (show 1 ≤ 2*D by linarith)
  have hcon' : 0 ≤ conductorLog q t (2*D) := by linarith
  rcases hlr.eq_or_lt with e|h
  · subst r
    simp only [Icc_eq_empty_of_lt (Nat.lt_succ_self _),filter_empty,sum_empty,
      intervalIntegral.integral_same,mul_zero,sub_zero,norm_zero]
    positivity
  let E := 9000 * √(2*D+1) * (conductorLog q t (2*D))^3 * log (2*D+6)
  have hE : 0 ≤ E := by
    have hlog' := log_nonneg (show 1 ≤ 2*D+6 by linarith)
    unfold E
    positivity
  have hp := norm_prime_discrepancy (twist χ t) t
    (if χ = 1 then (1:ℂ) else 0) (by split <;> simp) (E:=1+E) hl h
    (fun m hm hmr => sharp_prime_prefix hGRH χ t (by omega)
      ((show (m:ℝ) ≤ r by exact_mod_cast hmr).trans hr))
  refine hp.trans ?_
  have h₁ := div_le_div_of_nonneg_left (show 0 ≤ 2*(1+E) by positivity)
    hlog (log_le_log (by linarith) hlD)
  have h₂ := (log_inv_anti (show (1:ℝ)<2 by norm_num) hD).trans inv_log_two
  have h₃ := (log_inv_anti (show (1:ℝ)<2 by norm_num)
    (show (2:ℝ) ≤ l by exact_mod_cast hl)).trans inv_log_two
  refine (add_le_add h₁ h₃).trans ?_
  rw [mul_add,mul_one,add_div,div_eq_mul_inv 2]
  have he : 2*E / log D ≤ 144000 * √D * (conductorLog q t (2*D))^3 :=
    dyadic_error_le hD t q
  linarith

/-- Uniform prime interval estimate with the principal integral retained.
No polynomial restriction on either the modulus or the frequency is needed. -/
theorem prime_interval (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ q) (t : ℝ) {D a b : ℝ} (hD : 2 ≤ D)
    (ha : D ≤ a) (hab : a ≤ b) (hb : b ≤ 2*D) {S : Finset ℕ} (hS : IntervalPoints a b S) :
    ‖(∑ n ∈ S with n.Prime, twist χ t n) -
      (if χ = 1 then (1:ℂ) else 0) * (∫ v in a..b, primeDensity t v)‖ ≤
      144012 * √D * (conductorLog q t (2*D))^3 := by
  have h₁ := prime_end_change (twist χ t) (fun n hn => twist_norm χ t hn.pos)
    (by linarith) hab hS
  have h₂ := prime_rounded hGRH χ t hD
    (Nat.le_floor (show ((2:ℕ):ℝ) ≤ a by push_cast; linarith))
    (by simpa using (ha.trans (Nat.lt_floor_add_one a).le)) (Nat.floor_mono hab)
    ((Nat.floor_le (by linarith)).trans hb)
  let z : ℂ := if χ = 1 then 1 else 0
  have h₃ : ‖z * (∫ v in (⌊a⌋₊:ℝ)..(⌊b⌋₊:ℝ), primeDensity t v) -
      z * (∫ v in a..b, primeDensity t v)‖ ≤ 4 := by
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by unfold z; split <;> simp)).trans
      ((prime_end_integral t (hD.trans ha) hab).trans (by linarith [inv_log_two]))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add h₂ h₃))).trans ?_)
  have h₄ := two_le_conductorLog (N:=q) t (show 1 ≤ 2*D by linarith)
  have h₅ : 1 ≤ √D * (conductorLog q t (2*D))^3 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith))
      (one_le_pow₀ (by linarith))
  linarith

end
end ShiftAffine
end

-- AffineElliott.PrimeSums
/-! # Lemma 3.1 with a cubic logarithm and explicit constants -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH
open ArrayChowla.PrimeTwist (conductorLog two_le_conductorLog)

/-- A polynomial range for the modulus and frequency incurs only a constant
factor inside the enlarged logarithm. -/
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

/-- Lemma 3.1. The complex main term is present precisely for principal
characters, including imprimitive ones. Both endpoints can be chosen
independently. This version saves one power of log X. -/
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

/-- The prime-sum assertion in isolation, without any zero hypothesis. -/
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
end ShiftAffine
end

-- AffineElliott.LiouvilleBand
/-! # Liouville repulsion from two applications of the prime estimate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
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
end ShiftAffine
end

-- AffineElliott.GeometricBudget
/-! # Absorbing both prime-sum errors on short geometric bands -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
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
end ShiftAffine
end

-- AffineElliott.LiouvilleSum
/-! # Summing the Liouville charge by telescoping geometric bands -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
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
end ShiftAffine
end

-- AffineElliott.LiouvilleDistance
/-! # The sharp logarithmic lower bound for Liouville in polynomial boxes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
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

/-- Equation (liou) with an enlarged modulus range. For any positive
loss δ this bound is uniform in all the remaining parameters. -/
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
end ShiftAffine
end
