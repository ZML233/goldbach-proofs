import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTBoundaryMean
import Conjectures.Erdos.P436.A00Model
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C018PrimeTwist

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

-- AffineElliott.Halasz
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open OAI.TwoPointCorrelations

def CompleteDisk (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ n, 0 < n → ‖f n‖ ≤ 1) ∧
    ∀ n m, 0 < n → 0 < m → f (n*m) = f n*f m

def Phase (f : ℕ → ℂ) : Prop :=
  CompleteDisk f ∧ ∀ n, 0 < n → ‖f n‖ = 1

def arch (t : ℝ) (n : ℕ) := Complex.exp (↑(t * log (n:ℝ)) * Complex.I)

theorem CompleteDisk.disk {f : ℕ → ℂ} (hf : CompleteDisk f) : MultiplicativeDisk f :=
  ⟨hf.1,hf.2.1,fun n m hn hm _ => hf.2.2 n m hn hm⟩

theorem CompleteDisk.mul {f g : ℕ → ℂ} (hf : CompleteDisk f) (hg : CompleteDisk g) :
    CompleteDisk (fun n => f n * g n) := by
  refine ⟨by simp [hf.1,hg.1],fun n hn => ?_,fun n m hn hm => ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 n hn)).trans (hf.2.1 n hn)
  · simp only [hf.2.2 n m hn hm,hg.2.2 n m hn hm]
    ring

theorem arch_eq {n : ℕ} (hn : 0 < n) (t : ℝ) :
    arch t n = (n:ℂ)^((t:ℂ)*Complex.I) := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero h,← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n),arch,Complex.ofReal_mul]
  congr 1
  ring

theorem arch_phase (t : ℝ) : Phase (arch t) := by
  have hu (n : ℕ) : ‖arch t n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨⟨by simp [arch],fun n _ => (hu n).le,fun n m hn hm => ?_⟩,fun n _ => hu n⟩
  simp only [arch,Nat.cast_mul,log_mul (by positivity : (n:ℝ) ≠ 0)
    (by positivity : (m:ℝ) ≠ 0),mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem twist_disk {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) :
    CompleteDisk (twist χ s) := by
  refine ⟨by simp [twist],fun n hn => twist_norm χ s hn,fun n m hn hm => ?_⟩
  unfold twist
  rw [← arch_eq (Nat.mul_pos hn hm),← arch_eq hn,← arch_eq hm,
    (arch_phase s).1.2.2 n m hn hm,Nat.cast_mul,map_mul]
  ring

theorem twist_dist {q : ℕ} (χ : DirichletCharacter ℂ q) (s t : ℝ) (f : ℕ → ℂ) (Y : ℝ) :
    distSq (fun n => f n * twist χ s n) (arch t) Y =
    distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) Y := by
  refine sum_congr rfl fun p hp => ?_
  have h := (mem_filter.mp hp).2.pos
  have e : arch s p * conj (arch t p) = conj (arch (t-s) p) := by
    simp only [arch,← Complex.exp_conj,← Complex.exp_add,map_mul,
      Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_sub,map_sub]
    congr 1
    ring
  simp only [twist,← arch_eq h,MulChar.ringHomComp_apply,starRingEnd_self_apply,
    map_mul,starRingEnd_self_apply,← e]
  ring_nf

theorem primes_sieve (Y : ℝ) : primes Y = sievePrimesUpTo Y := by
  ext p
  simp only [primes,sievePrimesUpTo,mem_filter,mem_range,mem_Iic,Nat.lt_succ_iff]

theorem band_mertens : ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
    |(∑ p ∈ primes Q \ primes P, 1 / (p:ℝ)) - (log (log Q) - log (log P))| ≤ C := by
  simpa only [primes_sieve,mrtPrimeBand] using mrt_prime_band_mertens

theorem complete_halasz : ∃ C N₀ : ℝ, 0 < C ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ f, CompleteDisk f → ∀ M : ℝ, 0 ≤ M →
      (∀ t : ℝ, |t| ≤ (log N)^8 → M ≤ distSq f (arch t) N) →
      ‖∑ n ∈ Ioc 0 N, f n‖ ≤ C * N *
        ((M+1) * exp (-M) + log (log N) / log N) := by
  obtain ⟨C,N₀,hC,h⟩ := halasz_mean_value
  refine ⟨C,N₀,hC,fun N hN f hf M hM hd => ?_⟩
  rw [show Ioc 0 N = Icc 1 N by ext n; simp; omega]
  apply h N hN f hf.1 hf.2.2 hf.2.1 M hM
  intro t ht
  have e := hd t (abs_le.mpr ht)
  simpa only [distSq,primes,Nat.floor_natCast,squaredDistance,primesUpTo,arch,mrtArchimedeanTwist] using e

end
end AffineElliott
end

-- AffineElliott.Agreement
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open DirichletCharacter
open Chowla.PrimeTwist.Spectrum (conj_char)

variable {q b : ℕ} {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}

def Aligned (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) : Prop :=
  changeLevel (dvd_mul_right q b) χ = changeLevel (dvd_mul_left b q) ψ

def quotientChar (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) :
    DirichletCharacter ℂ (q*b) :=
  changeLevel (dvd_mul_right q b) χ * (changeLevel (dvd_mul_left b q) ψ)⁻¹

theorem quotient_principal : quotientChar χ ψ = 1 ↔ Aligned χ ψ :=
  mul_inv_eq_one

theorem Aligned.conductors [NeZero q] [NeZero b] (h : Aligned χ ψ) :
    χ.conductor = ψ.conductor := by
  rw [← χ.conductor_changeLevel (dvd_mul_right q b),h,
      ψ.conductor_changeLevel (dvd_mul_left b q)]

theorem Aligned.descend [NeZero q] [NeZero b] (h : Aligned χ ψ) (hχ : χ.IsPrimitive) :
    ∃ hd : q ∣ b, changeLevel hd χ = ψ := by
  have hd : q ∣ b := by rw [← (isPrimitive_def χ).mp hχ,h.conductors]; exact ψ.conductor_dvd_level
  refine ⟨hd,changeLevel_injective (dvd_mul_left b q) ?_⟩
  rw [← changeLevel_trans]
  exact h

theorem Aligned.unique [NeZero q] (h : Aligned χ ψ) (hχ : χ.IsPrimitive)
    [NeZero b] (hψ : ψ.IsPrimitive) : q = b ∧ HEq χ ψ := by
  have e : q = b := ((isPrimitive_def χ).mp hχ).symm.trans
    (h.conductors.trans ((isPrimitive_def ψ).mp hψ))
  subst b
  exact ⟨rfl,heq_of_eq (changeLevel_injective (dvd_mul_left q q) h)⟩

theorem changed_value (χ : DirichletCharacter ℂ q) (hd : q ∣ b) {n : ℕ} (hn : n.Coprime b) :
    changeLevel hd χ n = χ n := by
  have h := χ.changeLevel_eq_cast_of_dvd hd (ZMod.unitOfCoprime n hn)
  rwa [ZMod.coe_unitOfCoprime,ZMod.cast_natCast hd] at h

theorem primitive_value (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : n.Coprime q) :
    χ.primitiveCharacter n = χ n := by
  rw [← changed_value _ χ.conductor_dvd_level hn,χ.changeLevel_primitiveCharacter]

theorem arch_quotient (s t : ℝ) (n : ℕ) : arch (s-t) n = arch s n * conj (arch t n) := by
  simp only [arch,← Complex.exp_conj,← Complex.exp_add,map_mul,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_sub]
  congr 1
  ring

theorem twist_quotient [NeZero q] [NeZero b] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b)
    (s t : ℝ) {n : ℕ} (hn : 0 < n) (hc : n.Coprime (q*b)) :
    twist (quotientChar χ ψ) (s-t) n = twist χ s n * conj (twist ψ t n) := by
  have h := conj_char (changeLevel (dvd_mul_left b q) ψ) (n : ZMod (q*b))
  simp only [twist,← arch_eq hn,quotientChar,MulChar.mul_apply,← h,
    changed_value _ _ hc,arch_quotient,map_mul]
  ring

theorem discrepancy_triangle {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    1-(b*conj c).re ≤ 2*(1-(a*conj b).re) + 2*(1-(a*conj c).re) := by
  have hn (z : ℂ) (hz : ‖z‖ ≤ 1) : z.re*z.re + z.im*z.im ≤ 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) hz
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith only [hn a ha,hn b hb,hn c hc,sq_nonneg (2*a.re-b.re-c.re),
    sq_nonneg (2*a.im-b.im-c.im)]

theorem discrepancy_symm (a b : ℂ) : (a * conj b).re = (b * conj a).re := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

end
end AffineElliott
end

-- AffineElliott.Repel
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla.PrimeTwist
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
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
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
end AffineElliott
end

-- AffineElliott.RepelBand
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla.PrimeTwist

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
end AffineElliott
end

-- AffineElliott.SmoothTest
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {N q : ℕ} {f : ℕ → ℂ} {y U : ℝ}

def truncateAt (y : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if smooth y n = n then f n else 0

theorem complete_truncate (y : ℝ) (hf : CompleteDisk f) :
    CompleteDisk (truncateAt y f) := by
  refine ⟨by simp [truncateAt,smooth,hf.1],fun n hn => ?_,fun n m hn hm => ?_⟩
  · unfold truncateAt
    split
    · exact hf.2.1 n hn
    simp
  simp only [truncateAt,smooth_mul_eq_self hn hm,hf.2.2 n m hn hm]
  by_cases e : smooth y n = n <;> by_cases g : smooth y m = m <;> simp [e,g]

theorem sum_truncate (f w : ℕ → ℂ) (y : ℝ) (v : ℕ) :
    ∑ n ∈ Ioc 0 v, truncateAt y f n * w n =
    ∑ n ∈ (Ioc 0 v).filter (fun n => smooth y n = n), f n * w n := by
  simp only [truncateAt,sum_filter,ite_mul,zero_mul]

theorem truncate_distance (hf : CompleteDisk f) (hy : 1 ≤ y)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    distSq f (twist χ t) (min y N) ≤ distSq (truncateAt y f) (twist χ t) N := by
  have he : distSq f (twist χ t) (min y N) =
      distSq (truncateAt y f) (twist χ t) (min y N) := by
    refine sum_congr rfl fun p hp => ?_
    have e := (primes_mem (show 0 ≤ min y N from le_min (zero_le_one.trans hy) (by positivity))).mp hp
    simp only [truncateAt,smooth_of_le e.1.pos (le_min_iff.mp e.2).1,ite_true]
  rw [he]
  exact distance_mono (complete_truncate _ hf).disk _ _ (min_le_right _ _)

theorem band_distance (hf : CompleteDisk f) (χ : DirichletCharacter ℂ q)
    (t : ℝ) {z : ℝ} (h : z ≤ y) :
    distSq f (twist χ t) y ≤ distSq f (twist χ t) z +
    2 * ∑ p ∈ primes y \ primes z, 1/(p:ℝ) := by
  rw [add_comm,← sub_le_iff_le_add,distSq,distSq,← sum_sdiff_eq_sub (primes_mono h),mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (summand_budget hf.disk χ t
    (mem_filter.mp (mem_sdiff.mp hp).1).2).2 (by positivity)

theorem truncate_cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ U y : ℝ, 2 ≤ U → 1 ≤ y → 2*U ≤ log y →
    ∀ v : ℕ, log y / U - 1 ≤ log v → ∀ f, CompleteDisk f →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s t : ℝ),
    distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) y ≤
    distSq (fun n => truncateAt y f n * twist χ s n) (arch t) v +
      2 * log U + C := by
  obtain ⟨B,hB,h⟩ := band_mertens
  refine ⟨2*B+2,by positivity,?_⟩
  intro U y hU hy hs v hv f hf q χ s t
  rw [twist_dist]
  let ξ := χ.ringHomComp (starRingEnd ℂ)
  have hx := truncate_distance (N:=v) hf hy ξ (t-s)
  have hu : 0 < U := by linarith
  have hlog := log_nonneg (show 1 ≤ U by linarith)
  rcases le_total y (v:ℝ) with l|l
  · rw [min_eq_left l] at hx
    linarith
  rw [min_eq_right l] at hx
  have h₁ : log y ≤ U*(log v+1) := (div_le_iff₀' hu).mp (show log y / U ≤ log v + 1 by linarith)
  have h₂ : 1 ≤ log v := by nlinarith
  have h₃ : 2 ≤ (v:ℝ) := by
    by_contra! r
    have e : v ≤ 1 := by have : v < 2 := by exact_mod_cast r
                         omega
    interval_cases v <;> norm_num at h₂
  have h₄ := (abs_le.mp (h _ _ h₃ l)).2
  have h₅ := log_le_log (show 0 < log y by linarith) (show log y ≤ 2*U*log v by nlinarith)
  rw [log_mul (by positivity) (by linarith),log_mul (by norm_num) hu.ne'] at h₅
  have h₆ := band_distance hf ξ (t-s) l
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end
end AffineElliott
end

-- AffineElliott.PrimeIntegral
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory
open intervalIntegral

def powerPhase (t v : ℝ) : ℂ := (v:ℂ)^((t:ℂ)*Complex.I)

def primeDensity (t v : ℝ) : ℂ := powerPhase t v / (log v:ℂ)

theorem powerPhase_norm (t : ℝ) {v : ℝ} (hv : 0 < v) : ‖powerPhase t v‖ = 1 := by
  rw [powerPhase, Complex.norm_cpow_eq_rpow_re_of_pos hv]
  simp

theorem powerPhase_integrable (t : ℝ) (a b : ℝ) :
    IntervalIntegrable (powerPhase t) volume a b :=
  intervalIntegrable_cpow' (by simp)

theorem powerPhase_integral (t a b : ℝ) :
    (∫ v in a..b, powerPhase t v) =
      ((b:ℂ)^((t:ℂ)*Complex.I+1) - (a:ℂ)^((t:ℂ)*Complex.I+1)) /
        ((t:ℂ)*Complex.I+1) :=
  integral_cpow (Or.inl (by simp))

theorem powerPhase_integral_norm (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ v in a..b, powerPhase t v‖ ≤ b-a := by
  have h : ∀ v ∈ Set.uIoc a b, ‖powerPhase t v‖ ≤ 1 := by
    rw [Set.uIoc_of_le hab]
    exact fun v hv => (powerPhase_norm t (ha.trans hv.1)).le
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using norm_integral_le_of_norm_le_const h

theorem primeDensity_integrable (t : ℝ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (primeDensity t) volume a b := by
  have h : ∀ v ∈ Set.uIcc a b, 1 < v := fun _ hv => (lt_min ha hb).trans_le hv.1
  have hc : ContinuousOn (fun v => ((log v:ℝ):ℂ)⁻¹) (Set.uIcc a b) := by
    refine ContinuousOn.inv₀ ?_ (fun v hv => Complex.ofReal_ne_zero.mpr (log_pos (h v hv)).ne')
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_log.mono (fun v hv => (zero_lt_one.trans (h v hv)).ne'))
  unfold primeDensity
  simpa only [div_eq_mul_inv, Complex.ofReal_inv] using
    (powerPhase_integrable t a b).mul_continuousOn hc

theorem primeDensity_norm (t : ℝ) {v : ℝ} (hv : 1 < v) :
    ‖primeDensity t v‖ = (log v)⁻¹ := by
  rw [primeDensity,norm_div,powerPhase_norm t (by linarith),Complex.norm_real,
    Real.norm_of_nonneg (log_pos hv).le,one_div]

theorem log_inv_anti {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (log b)⁻¹ ≤ (log a)⁻¹ :=
  by simpa only [one_div] using one_div_le_one_div_of_le (log_pos ha) (log_le_log (by linarith) hab)

theorem primeDensity_short (t : ℝ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (h : b ≤ a+1) : ‖∫ v in a..b, primeDensity t v‖ ≤ (log 2)⁻¹ := by
  have hc : ∀ v ∈ Set.uIoc a b, ‖primeDensity t v‖ ≤ (log 2)⁻¹ := by
    rw [Set.uIoc_of_le hab]
    intro v hv
    rw [primeDensity_norm t (by linarith [hv.1])]
    exact log_inv_anti (by norm_num) (ha.trans hv.1.le)
  refine (norm_integral_le_of_norm_le_const hc).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (log_pos (by norm_num : (1:ℝ) < 2)).le)
    (by linarith)

theorem primeDensity_cell (t : ℝ) {x : ℝ} (hx : 1 < x) :
    ‖((log (x+1))⁻¹:ℝ) * (∫ v in x..x+1, powerPhase t v) -
      ∫ v in x..x+1, primeDensity t v‖ ≤ (log x)⁻¹ - (log (x+1))⁻¹ := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((powerPhase_integrable t x (x+1)).const_mul _)
    (primeDensity_integrable t hx (by linarith))]
  have hc : ∀ v ∈ Set.uIoc x (x+1),
      ‖(((log (x+1))⁻¹:ℝ):ℂ) * powerPhase t v - primeDensity t v‖ ≤
        (log x)⁻¹ - (log (x+1))⁻¹ := by
    rw [Set.uIoc_of_le (by linarith)]
    intro v hv
    have h := hx.trans hv.1
    rw [primeDensity,div_eq_mul_inv,mul_comm (powerPhase t v),← Complex.ofReal_inv,
      ← sub_mul,← Complex.ofReal_sub,norm_mul,powerPhase_norm t (by linarith),mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (log_inv_anti h hv.2)),
      neg_sub]
    exact sub_le_sub (log_inv_anti hx hv.1.le) le_rfl
  simpa using norm_integral_le_of_norm_le_const hc

end
end AffineElliott
end

-- AffineElliott.TwistKernel
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory intervalIntegral
variable {x y : ℝ}

def waveAverage (t x : ℝ) := powerPhase t x / ((t:ℂ)*Complex.I+1)

theorem power_exp (t : ℝ) (hx : 0 < x) :
    powerPhase t x = Complex.exp ((↑(t*log x):ℂ) * Complex.I) := by
  rw [powerPhase,Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le,Complex.ofReal_mul]
  congr 1
  ring

theorem power_nat (t : ℝ) {n : ℕ} (hn : 0 < n) : powerPhase t n = arch t n :=
  power_exp t (Nat.cast_pos.mpr hn)

theorem power_mul (t : ℝ) (hx : 0 < x) (hy : 0 < y) :
    powerPhase t (x*y) = powerPhase t x * powerPhase t y := by
  rw [power_exp t (mul_pos hx hy),power_exp t hx,power_exp t hy,log_mul hx.ne' hy.ne',
    mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_scale (t : ℝ) {d : ℕ} (hd : 0 < d) (hx : 0 < x) :
    arch t d * waveAverage t (x/d) = waveAverage t x := by
  have h : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rw [waveAverage,← mul_div_assoc,← power_nat _ hd,← power_mul t h (by positivity),
    mul_div_cancel₀ _ h.ne']
  rfl

theorem wave_average_bound (t : ℝ) (hx : 0 < x) : ‖waveAverage t x‖ ≤ 1 := by
  have h : 1 ≤ ‖(t:ℂ)*Complex.I+1‖ := by
    simpa using Complex.re_le_norm ((t:ℂ)*Complex.I+1)
  rw [waveAverage,norm_div,powerPhase_norm t hx]
  exact one_div_le_one_div_of_le zero_lt_one h |>.trans (by norm_num)

theorem wave_zero (hx : 0 < x) : waveAverage 0 x = 1 := by
  simp [waveAverage,power_exp _ hx]

theorem wave_primitive (t : ℝ) (a : ℝ) (hx : 0 < x) :
    (∫ v in a..x, powerPhase t v) =
      (x:ℂ) * waveAverage t x - (a:ℂ)^((t:ℂ)*Complex.I+1)/((t:ℂ)*Complex.I+1) := by
  rw [powerPhase_integral,sub_div,Complex.cpow_add _ _
    (by exact_mod_cast hx.ne' : (x:ℂ) ≠ 0),Complex.cpow_one,waveAverage,powerPhase]
  ring

theorem power_difference (t : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    ‖powerPhase t y - powerPhase t x‖ ≤ |t| * (log y - log x) := by
  have hy := hx.trans_le hxy
  have he : powerPhase t y - powerPhase t x =
      (Complex.exp (Complex.I * (↑(t*(log y-log x)):ℂ)) - 1) * powerPhase t x := by
    rw [sub_mul,one_mul,power_exp t hx,power_exp t hy,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,powerPhase_norm t hx,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (log_le_log hx hxy))]

theorem power_cell (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖arch t (n+1) - ∫ v in (n:ℝ)..↑(n+1:ℕ), powerPhase t v‖ ≤
      |t| * (log (n+1:ℕ)-log n) := by
  let y : ℝ := ↑(n+1:ℕ)
  have h : y = n+1 := by simp [y]
  have hl : (n:ℝ) ≤ y := by linarith
  have he : (∫ _ in (n:ℝ)..y, powerPhase t y) = arch t (n+1) := by
    rw [intervalIntegral.integral_const,show y - n = 1 by linarith,one_smul]
    exact power_nat t (Nat.succ_pos n)
  have hb : ∀ v ∈ Set.uIoc (n:ℝ) y, ‖powerPhase t y - powerPhase t v‖ ≤ |t| * (log y-log n) := by
    rw [Set.uIoc_of_le hl]
    intro v hv
    have hv' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    exact (power_difference t (hv'.trans hv.1) hv.2).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (log_le_log hv' hv.1.le) _) (abs_nonneg _))
  rw [← he,← integral_sub (intervalIntegrable_const) (powerPhase_integrable _ _ _)]
  exact (norm_integral_le_of_norm_le_const hb).trans_eq (by
    rw [show (y - n : ℝ) = 1 by linarith,abs_one,mul_one])

theorem power_sum (t : ℝ) (hx : 1 ≤ x) :
    ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, arch t n) - (x:ℂ) * waveAverage t x‖ ≤ 3 + |t| * log x := by
  have hi (n : ℕ) (hn : 0 < n) :
      ‖(∑ j ∈ Ioc 0 n, arch t j) - ∫ v in (1:ℝ)..n, powerPhase t v‖ ≤ 1 + |t| * log n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · simp [h,arch]
      have h₀ := Nat.pos_of_ne_zero h
      rw [sum_Ioc_succ_top (Nat.zero_le n),
        ← integral_add_adjacent_intervals (powerPhase_integrable t 1 n)
          (powerPhase_integrable t n (↑(n+1:ℕ))),add_sub_add_comm]
      exact (norm_add_le _ _).trans ((add_le_add (ih h₀) (power_cell t h₀)).trans_eq (by ring))
  have hN : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hP : 0 < (⌊x⌋₊:ℝ) := Nat.cast_pos.mpr hN
  have ha := Nat.floor_le (zero_le_one.trans hx)
  have hw := powerPhase_integral_norm t hP ha
  have hh : ‖∫ v in (⌊x⌋₊:ℝ)..x, powerPhase t v‖ ≤ 1 := hw.trans (by linarith [Nat.lt_floor_add_one x])
  have h₁ := wave_primitive t 1 (zero_lt_one.trans_le hx)
  rw [← integral_add_adjacent_intervals (powerPhase_integrable t 1 ⌊x⌋₊)
    (powerPhase_integrable t ⌊x⌋₊ x),Complex.ofReal_one,Complex.one_cpow] at h₁
  have h₂ : ‖1/((t:ℂ)*Complex.I+1)‖ ≤ 1 := by
    simpa [waveAverage,powerPhase] using wave_average_bound t (x:=1) zero_lt_one
  have h₃ := (hi _ hN).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (log_le_log hP ha) (abs_nonneg t)) (1:ℝ))
  rw [← sub_add_cancel ((x:ℂ)*waveAverage t x) (1/((t:ℂ)*Complex.I+1)),← h₁,
    ← sub_sub,← sub_sub]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h₃ hh)) h₂).trans_eq (by ring))

end
end AffineElliott
end

-- AffineElliott.CosinePrimitive
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory intervalIntegral

variable {u x a b t D c : ℝ}

def cosMinor (u : ℝ) := (3 + sin u)/(1+u)
def cosSlope (u : ℝ) := (cos u * (1+u) - (3+sin u))/(1+u)^2

theorem cosMinor_range (hu : 0 ≤ u) : 0 ≤ cosMinor u ∧ cosMinor u ≤ 4 := by
  unfold cosMinor
  exact ⟨div_nonneg (by linarith [neg_one_le_sin u]) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith [sin_le_one u])⟩

theorem cosMinor_deriv (hu : 0 ≤ u) : HasDerivAt cosMinor (cosSlope u) u := by
  have h := (((hasDerivAt_sin u).const_add 3).div ((hasDerivAt_id' u).const_add 1) (by dsimp; positivity))
  simp only [mul_one] at h
  exact h

theorem cosSlope_bound (hu : 0 ≤ u) : u * cosSlope u ≤ cos u := by
  rw [cosSlope,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh : -(1+u) * cos u ≤ u * (3+sin u) := by
    rcases le_total u 1 with h|h
    · have h' : 0 ≤ cos u := cos_nonneg_of_mem_Icc ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) h').trans
        (mul_nonneg hu (by linarith [neg_one_le_sin u]))
    nlinarith [neg_one_le_cos u,neg_one_le_sin u]
  linarith only [hh]

def bandPrimitive (D c t x : ℝ) :=
  D * (log (log x) + c * cosMinor (|t| * log x))

def bandSlope (D c t x : ℝ) :=
  D / (x * log x) * (1 + c * (|t| * log x * cosSlope (|t| * log x)))

theorem band_deriv (hx : 1 < x) (D c t : ℝ) :
    HasDerivAt (bandPrimitive D c t) (bandSlope D c t x) x := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  have h := hasDerivAt_log hp.ne'
  have h₁ := h.const_mul |t|
  have h₂ := (cosMinor_deriv (mul_nonneg (abs_nonneg t) hl.le)).comp x h₁
  convert ((h.log hl.ne').add (h₂.const_mul c)).const_mul D using 1
  all_goals first | rfl | (unfold bandSlope; field_simp)

theorem bandSlope_le (hD : 1 < D) (hd : D ≤ x) (hc : 0 ≤ c) (hc' : c ≤ 1) (t : ℝ) :
    bandSlope D c t x ≤ (1+c*cos (t * log x))/log x := by
  have hl := log_pos (hD.trans_le hd)
  have hp := zero_lt_one.trans (hD.trans_le hd)
  have he : cos (|t| * log x) = cos (t * log x) := by
    rw [← abs_of_pos hl,← abs_mul,cos_abs,abs_of_pos hl]
  have h := cosSlope_bound (mul_nonneg (abs_nonneg t) hl.le)
  rw [he] at h
  have hs : 0 ≤ 1+c*cos (t*log x) := by nlinarith [neg_one_le_cos (t*log x)]
  unfold bandSlope
  calc
    _ ≤ D / (x*log x) * (1 + c*cos (t*log x)) := by
      have : 0 < D := by linarith
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hc))
        (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hl]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hs) hl.le]

end
end AffineElliott
end

-- AffineElliott.PrimeEnds
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def IntervalPoints (a b : ℝ) (S : Finset ℕ) :=
  (∀ n ∈ S, a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b) ∧
    ∀ n : ℕ, a < n → (n:ℝ) < b → n ∈ S

theorem norm_single_cut (c : ℕ → ℂ) (hc : ∀ n : ℕ, n.Prime → ‖c n‖ ≤ 1)
    {S T : Finset ℕ} (h : #(S \ T) ≤ 1) :
    ‖(∑ n ∈ S with n.Prime, c n) - ∑ n ∈ S ∩ T with n.Prime, c n‖ ≤ 1 := by
  rw [sum_filter,sum_filter,← sum_sdiff_eq_sub (inter_subset_left),sdiff_inter_self_left]
  refine le_trans (b := ∑ _n ∈ S \ T, (1:ℝ)) (norm_sum_le_of_le _ ?_) ?_
  · intro n _
    split
    · exact hc n ‹_›
    · simp
  · simpa using (show ((#(S \ T)):ℝ) ≤ 1 by exact_mod_cast h)

theorem prime_end_change (c : ℕ → ℂ) (hc : ∀ n : ℕ, n.Prime → ‖c n‖ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {S : Finset ℕ} (hS : IntervalPoints a b S) :
    ‖(∑ n ∈ S with n.Prime, c n) -
      ∑ n ∈ Icc (⌊a⌋₊+1) ⌊b⌋₊ with n.Prime, c n‖ ≤ 2 := by
  let T := Icc (⌊a⌋₊+1) ⌊b⌋₊
  have hl : ∀ n ∈ S \ T, (n:ℝ) = a := by
    intro n hn
    obtain ⟨hm,ht⟩ := mem_sdiff.mp hn
    obtain ⟨hnl,hnr⟩ := hS.1 n hm
    exact le_antisymm (le_of_not_gt (fun h =>
      ht (mem_Icc.mpr ⟨(Nat.floor_lt ha).mpr h,Nat.le_floor hnr⟩))) hnl
  have hr : ∀ n ∈ T \ S, (n:ℝ) = b := by
    intro n hn
    obtain ⟨ht,hm⟩ := mem_sdiff.mp hn
    obtain ⟨hnl,hnr⟩ := mem_Icc.mp ht
    exact le_antisymm ((show (n:ℝ) ≤ ⌊b⌋₊ by exact_mod_cast hnr).trans
      (Nat.floor_le (ha.trans hab))) (le_of_not_gt (fun h =>
      hm (hS.2 n ((Nat.floor_lt ha).mp hnl) h)))
  have h₁ := norm_single_cut c hc (S:=S) (T:=T)
    (card_le_one.mpr fun i hi j hj => Nat.cast_injective (R:=ℝ) ((hl i hi).trans (hl j hj).symm))
  have h₂ := norm_single_cut c hc (S:=T) (T:=S)
    (card_le_one.mpr fun i hi j hj => Nat.cast_injective (R:=ℝ) ((hr i hi).trans (hr j hj).symm))
  rw [inter_comm T S,norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans (by norm_num))

theorem prime_end_integral (t : ℝ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ‖(∫ v in (⌊a⌋₊:ℝ)..(⌊b⌋₊:ℝ), primeDensity t v) -
      ∫ v in a..b, primeDensity t v‖ ≤ 2*(log 2)⁻¹ := by
  have hc : ∀ {x : ℝ}, 2 ≤ x → 2 ≤ (⌊x⌋₊:ℝ) := fun {x} hx => by
    exact_mod_cast (Nat.le_floor (show ((2:ℕ):ℝ) ≤ x by simpa using hx))
  have ha' := hc ha
  have hb' := hc (ha.trans hab)
  have hsa := primeDensity_short t ha' (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one _).le
  have hsb := primeDensity_short t hb' (Nat.floor_le (by linarith)) (Nat.lt_floor_add_one _).le
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (primeDensity_integrable t (show 1 < (⌊a⌋₊:ℝ) by linarith) (show 1 < a by linarith))
    (primeDensity_integrable t (show 1 < a by linarith) (show 1 < b by linarith))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (primeDensity_integrable t (show 1 < (⌊a⌋₊:ℝ) by linarith) (show 1 < (⌊b⌋₊:ℝ) by linarith))
    (primeDensity_integrable t (show 1 < (⌊b⌋₊:ℝ) by linarith) (show 1 < b by linarith))
  rw [two_mul]
  apply le_trans _ (add_le_add hsa hsb)
  refine le_trans (le_of_eq (congrArg norm ?_)) (norm_sub_le _ _)
  linear_combination (norm:=abel) h2 - h1

end
end AffineElliott
end

-- AffineElliott.PrimePole
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH Chowla.PrimeTwist
open scoped ArithmeticFunction.vonMangoldt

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

theorem sharp_prime_prefix (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ q) (t : ℝ) {x : ℕ} {X : ℝ} (hx : 1 ≤ x) (hxX : (x:ℝ) ≤ X) :
    ‖(∑ n ∈ Icc 1 x with n.Prime, AffineElliott.twist χ t n * (log n:ℂ)) -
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
  have heq : (∑ n ∈ Icc 1 x with n.Prime, AffineElliott.twist χ t n * (log n:ℂ)) =
      ∑ n ∈ Icc 1 x with n.Prime, Chowla.PrimeTwist.twist a t n := by
    refine sum_congr rfl (fun n hn => ?_)
    simp only [AffineElliott.twist, Chowla.PrimeTwist.twist, phase, a,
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
end AffineElliott
end

-- AffineElliott.CosineBand
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory intervalIntegral
variable {D b t c x : ℝ}

theorem powerPhase_re (t : ℝ) (hx : 0 < x) :
    (powerPhase t x).re = cos (t * log x) := by
  rw [powerPhase,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le,← Complex.exp_ofReal_mul_I_re,Complex.ofReal_mul]
  congr 2
  ring

def cosinePair (c t x : ℝ) := primeDensity 0 x + (c:ℂ) * primeDensity t x

theorem cosinePair_re (c t : ℝ) (hx : 0 < x) :
    (cosinePair c t x).re = (1 + c*cos (t*log x))/log x := by
  rw [cosinePair,Complex.add_re,Complex.re_ofReal_mul,primeDensity,primeDensity,
    Complex.div_ofReal_re,Complex.div_ofReal_re,powerPhase_re 0 hx,powerPhase_re t hx,
    zero_mul,cos_zero,add_div,mul_div_assoc]

theorem cosine_integral (hD : 1 < D) (hb : D ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1) (t : ℝ) :
    bandPrimitive D c t b - bandPrimitive D c t D ≤
      ((∫ x in D..b, primeDensity 0 x) + (c:ℂ) * ∫ x in D..b, primeDensity t x).re := by
  have h₀ := primeDensity_integrable 0 hD (hD.trans_le hb)
  have h₁ := primeDensity_integrable t hD (hD.trans_le hb)
  have hi : IntervalIntegrable (cosinePair c t) volume D b :=
    h₀.add (h₁.const_mul _)
  have he : (∫ x in D..b, (cosinePair c t x).re) =
      ((∫ x in D..b, primeDensity 0 x) + (c:ℂ) * ∫ x in D..b, primeDensity t x).re := by
    have hI : IntegrableOn (cosinePair c t) (Set.Ioc D b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hi
    have hre := integral_re (f := cosinePair c t)
      (μ := volume.restrict (Set.Ioc D b)) hI
    trans (∫ x in D..b, cosinePair c t x).re
    · rw [integral_of_le hb, integral_of_le hb]
      exact hre
    · simp only [cosinePair, intervalIntegral.integral_add h₀ (h₁.const_mul (c:ℂ)),
        intervalIntegral.integral_const_mul]
  rw [← he]
  apply sub_le_integral_of_hasDeriv_right_of_le (g':=bandSlope D c t) hb
  · exact fun x hx => (band_deriv (hD.trans_le hx.1) _ _ _).continuousAt.continuousWithinAt
  · exact fun x hx => (band_deriv (hD.trans hx.1) _ _ _).hasDerivWithinAt
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hb).mp hi).re
  intro x hx
  rw [cosinePair_re _ _ (zero_lt_one.trans (hD.trans hx.1))]
  exact bandSlope_le hD hx.1.le hc hc' t

end
end AffineElliott
end

-- AffineElliott.PrimeCells
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla.PrimeTwist ErdosGRH

def poleCell (t : ℝ) (n : ℕ) := ∫ v in ((n:ℝ)-1)..(n:ℝ), powerPhase t v

theorem poleCell_succ (t : ℝ) (n : ℕ) :
    poleCell t (n+1) = ∫ v in (n:ℝ)..(n:ℝ)+1, powerPhase t v := by
  simp [poleCell]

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
end AffineElliott
end

-- AffineElliott.PrimeInterval
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
open Chowla.PrimeTwist (conductorLog two_le_conductorLog dyadic_error_le)

theorem inv_log_two : (log 2)⁻¹ ≤ 2 := by
  rw [inv_le_iff_one_le_mul₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  linarith [Real.log_two_gt_d9]

variable {q : ℕ} [NeZero q]

theorem prime_rounded (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ q) (t : ℝ) {D : ℝ} (hD : 2 ≤ D)
    {l r : ℕ} (hl : 2 ≤ l) (hlD : D ≤ (↑(l+1:ℕ):ℝ)) (hlr : l ≤ r) (hr : (r:ℝ) ≤ 2*D) :
    ‖(∑ n ∈ Icc (l+1) r with n.Prime, twist χ t n) -
      (if χ = 1 then (1:ℂ) else 0) * (∫ v in (l:ℝ)..(r:ℝ), primeDensity t v)‖ ≤
      144000 * √D * (conductorLog q t (2*D))^3 + 6 := by
  have hlog := log_pos (show 1 < D by linarith)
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
  have h₂ := (log_inv_anti (show (1:ℝ) < 2 by norm_num) hD).trans inv_log_two
  have h₃ := (log_inv_anti (show (1:ℝ) < 2 by norm_num)
    (show (2:ℝ) ≤ l by exact_mod_cast hl)).trans inv_log_two
  refine (add_le_add h₁ h₃).trans ?_
  rw [mul_add,mul_one,add_div,div_eq_mul_inv 2]
  have he : 2*E / log D ≤ 144000 * √D * (conductorLog q t (2*D))^3 :=
    dyadic_error_le hD t q
  linarith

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
end AffineElliott
end

-- AffineElliott.Hyperbola
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {N : ℕ} {y : ℝ}

theorem hyperbola {E : Type*} [AddCommMonoid E] (N : ℕ) (F : ℕ → ℕ → E) :
    ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, F d (n/d) =
      ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N/d), F d m := by
  rw [sum_sigma',sum_sigma']
  symm
  refine sum_bij (fun a _ => ⟨a.1*a.2,a.1⟩) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hd,hm⟩ := mem_sigma.mp ha
    obtain ⟨h,_⟩ := mem_Ioc.mp hd
    obtain ⟨l,r⟩ := mem_Ioc.mp hm
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos h l, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le h).mp r⟩,Nat.mem_divisors.mpr
        ⟨dvd_mul_right _ _,(Nat.mul_pos h l).ne'⟩⟩
  · rintro ⟨a,u⟩ ha ⟨b,v⟩ _ h
    have h₀ := (mem_Ioc.mp (mem_sigma.mp ha).1).1
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun i : Σ _ : ℕ, ℕ => i.snd) h
    change 0 < a at h₀
    change a*u = b*v at h₁
    change a = b at h₂
    subst b
    rw [Nat.eq_of_mul_eq_mul_left h₀ h₁]
  · rintro ⟨n,d⟩ hn
    obtain ⟨e,g⟩ := mem_sigma.mp hn
    obtain ⟨h,l⟩ := mem_Ioc.mp e
    have hd := Nat.pos_of_mem_divisors g
    have hdvd := (Nat.mem_divisors.mp g).1
    have he := Nat.le_of_dvd h hdvd
    refine ⟨⟨d,n/d⟩,mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hd,he.trans l⟩,
      mem_Ioc.mpr ⟨Nat.div_pos he hd,Nat.div_le_div_right l⟩⟩,?_⟩
    simp [Nat.mul_div_cancel' hdvd]
  · intro a ha
    have h := (mem_Ioc.mp (mem_sigma.mp ha).1).1
    simp only [Nat.mul_div_cancel_left _ h]

theorem harmonic_prefix (N : ℕ) : ∑ n ∈ Ioc 0 N, 1 / (n:ℝ) = harmonic N := by
  rw [show Ioc 0 N = Icc 1 N by ext n; simp; omega]
  simp [harmonic_eq_sum_Icc]

theorem large_harmonic_aux (y : ℝ) (N : ℕ) :
    (∑ d ∈ largeParts y N, 1 / (d:ℝ)) * (harmonic ⌊y⌋₊ : ℝ) ≤ harmonic (N*⌊y⌋₊) := by
  let M := N*⌊y⌋₊
  have h (d : ℕ) (hd : d ∈ largeParts y N) :
      Ioc 0 ⌊y⌋₊ ⊆ smallParts y (M/d) := by
    obtain ⟨⟨e,l⟩,_⟩ := mem_large.mp hd
    intro n hn
    obtain ⟨r,s⟩ := mem_Ioc.mp hn
    refine mem_small.mpr ⟨⟨r,(Nat.le_div_iff_mul_le e).mpr ?_⟩,smooth_of_le r ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul l s
    · exact (Nat.le_floor_iff (Nat.floor_pos.mp (r.trans_le s) |>.trans' zero_le_one)).mp s
  have hmass := cofactor_sum y M (fun d m => 1 / ((d:ℝ)*m))
  simp only [← Nat.cast_mul,mul_comm (rough y _) (smooth y _)] at hmass
  have e : ∑ n ∈ Ioc 0 M, 1 / ((smooth y n * rough y n : ℕ):ℝ) = harmonic M :=
    (sum_congr rfl fun n hn => by rw [parts_mul y (mem_Ioc.mp hn).1]).trans (harmonic_prefix M)
  rw [e] at hmass
  rw [hmass,← harmonic_prefix,sum_mul]
  by_cases hy : 1 ≤ ⌊y⌋₊
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show largeParts y N ⊆ largeParts y M from fun d hd => mem_large.mpr
      ⟨⟨(mem_large.mp hd).1.1,(mem_large.mp hd).1.2.trans (Nat.le_mul_of_pos_right N hy)⟩,
        (mem_large.mp hd).2⟩) (fun d _ _ => by positivity))
    refine sum_le_sum fun d hd => ?_
    rw [mul_sum]
    simp only [Nat.cast_mul,one_div,mul_inv_rev,mul_comm (d:ℝ)⁻¹]
    exact sum_le_sum_of_subset_of_nonneg (h d hd) (fun _ _ _ => by positivity)
  · simp [show ⌊y⌋₊ = 0 by omega,M,largeParts]

theorem large_harmonic (hy : 1 ≤ y) (hN : y ≤ N) (hl : 1 ≤ log y) :
    (∑ d ∈ largeParts y N, 1 / (d:ℝ)) * log y ≤ 3 * log N := by
  have hk : (0:ℝ) < N := zero_lt_one.trans_le (hy.trans hN)
  have hq : (0:ℝ) < ⌊y⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hy
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_harmonic_floor y (by linarith)) (by positivity)
    _ ≤ _ := large_harmonic_aux y N
    _ ≤ _ := harmonic_le_one_add_log _
    _ ≤ _ := by
      rw [Nat.cast_mul,log_mul hk.ne' hq.ne']
      linarith [log_le_log hq (Nat.floor_le (zero_le_one.trans hy)),
        log_le_log (zero_lt_one.trans_le hy) hN]

end
end AffineElliott
end
