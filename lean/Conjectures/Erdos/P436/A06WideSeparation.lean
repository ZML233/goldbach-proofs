import Mathlib
import Conjectures.Erdos.P436.A05TwistedMean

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

-- AffineElliott.WideSeparation
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH Chowla.PrimeTwist

variable {A γ : ℝ} {q b : ℕ}

theorem char_nonunit (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : ¬n.Coprime q) :
    χ n = 0 := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hn)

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
end AffineElliott
end

-- AffineElliott.ExceptionalPrimes
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {q Q p : ℕ} {X ε : ℝ} {f : ℕ → ℂ}

def CharacterAway (Q : ℕ) (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬p ∣ Q → f p = χ p

theorem CharacterAway.unit {χ : DirichletCharacter ℂ q} [NeZero q]
    (hf : CharacterAway Q χ f) (h : CompleteDisk f) {n : ℕ} (hn : 0 < n) (hc : n.Coprime Q) :
    f n = χ n := by
  have hh : CompleteDisk (fun d : ℕ => χ d) :=
    ⟨by simp,fun _ _ => χ.norm_le_one _,fun _ _ _ _ => by simp⟩
  refine h.agree hh hn (fun p hp => ?_)
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  exact hf _ pr (pr.coprime_iff_not_dvd.mp (hc.of_dvd_left dvd))

theorem exceptional_cost (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ X →
    ∑ p ∈ Q.primeFactors, 1/(p:ℝ) ≤ ε * log (log X) := by
  filter_upwards [low_cost (by norm_num : (0:ℝ) < 1) (half_pos hε),
    loglog_grows.eventually_ge_atTop (2/ε),loglog_grows.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with X he hl hr' hh
  rw [rpow_one] at he
  have hr : 2 ≤ log (log X)*ε := (div_le_iff₀ hε).mp hl
  intro Q hq hq'
  let S := Q.primeFactors.filter fun p : ℕ => (p:ℝ) ≤ log X
  have h₁ : ∑ p ∈ S, 1/(p:ℝ) ≤ ε/2 * log (log X) := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)).trans he
    intro p hp
    exact (primes_mem (zero_le_one.trans hh)).mpr
      ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have h₂ : ∑ p ∈ Q.primeFactors \ S, 1/(p:ℝ) ≤ 1 := by
    rw [← mul_le_mul_iff_left₀ (zero_lt_one.trans_le hh),one_mul,sum_mul]
    apply le_trans _ (log_le_log (Nat.cast_pos.mpr hq) hq')
    rw [← sum_factor_log hq]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset) (fun p hp _ => mul_nonneg (by positivity) (log_nonneg
        (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le))))
    intro p hp
    obtain ⟨hp,h⟩ := mem_sdiff.mp hp
    have h₃ := lt_of_not_ge fun k => h (mem_filter.mpr ⟨hp,k⟩)
    have h₄ : 1 ≤ (Q.factorization p:ℝ) := by exact_mod_cast prime_power_pos hp
    have h₅ := log_le_log (zero_lt_one.trans_le hh) h₃.le
    have h₆ : 1 ≤ log p := by linarith
    rw [div_mul_eq_mul_div,one_mul]
    exact ((div_le_one (zero_lt_one.trans_le (hh.trans h₃.le))).mpr h₃.le).trans (one_le_mul_of_one_le_of_one_le h₄ h₆)
  rw [sum_sdiff_eq_sub (show S ⊆ Q.primeFactors from filter_subset _ _)] at h₂
  linarith

theorem exceptional_distance (hQ : 0 < Q) (hf : Phase f)
    {χ : DirichletCharacter ℂ q} (he : CharacterAway Q χ f) (X : ℝ) :
    distSq f (twist χ 0) X ≤ 2 * ∑ p ∈ Q.primeFactors, 1/(p:ℝ) := by
  let S := (primes X).filter fun p => p ∣ Q
  have hs : S ⊆ Q.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2,hQ.ne'⟩
  have e : ∑ p ∈ S, charge f (twist χ 0) p = distSq f (twist χ 0) X := by
    refine sum_subset (filter_subset _ _) fun p hp h => ?_
    have hh := he p (mem_filter.mp hp).2 (fun hd => h (mem_filter.mpr ⟨hp,hd⟩))
    simp [charge,twist,← hh,hf.cancel (mem_filter.mp hp).2.pos]
  rw [← e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity)) (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [charge,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right
    (summand_budget hf.1.disk χ _ (mem_filter.mp (mem_filter.mp hp).1).2).2 (by positivity)

end
end AffineElliott
end

-- AffineElliott.Cap
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {Q q R J n m : ℕ} {f : ℕ → ℂ}

def BelowCap (Q J n : ℕ) := ∀ p ∈ Q.primeFactors, ¬p^J ∣ n

theorem BelowCap.coprime (h : BelowCap Q J n) (hQ : 0 < Q) (hn : 0 < n) :
    (n / n.gcd (Q^J)).Coprime Q := by
  refine Nat.coprime_of_dvd fun p hp hd hq => ?_
  have h₂ := h p (Nat.mem_primeFactors.mpr ⟨hp,hq,hQ.ne'⟩)
  rw [hp.pow_dvd_iff_le_factorization hn.ne'] at h₂
  have h₃ : n.factorization p ≤ (Q^J).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (pow_pos hQ J).ne']
    exact dvd_trans (pow_dvd_pow _ (by omega : n.factorization p ≤ J)) (pow_dvd_pow_of_dvd hq J)
  have hd' := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n (Q^J)))
    (Nat.gcd_pos_of_pos_left _ hn)
  have h₄ := hp.factorization_pos_of_dvd hd'.ne' hd
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd hn.ne' (pow_pos hQ J).ne',Finsupp.inf_apply,inf_eq_left.mpr h₃,
    tsub_self] at h₄
  exact (lt_irrefl _ h₄)

theorem CharacterAway.stable [NeZero q] {χ : DirichletCharacter ℂ q}
    (he : CharacterAway Q χ f) (hf : CompleteDisk f) (hQ : 0 < Q) (hq : q ∣ Q)
    (hn : 0 < n) (hm : 0 < m) (hc : BelowCap Q J n) (h : n ≡ m [MOD Q^(J+1)]) :
    f n = f m := by
  let d := n.gcd (Q^J)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hd' : d ∣ Q^J := Nat.gcd_dvd_right _ _
  have hdiv : d*Q ∣ Q^(J+1) := by rw [pow_succ]; exact Nat.mul_dvd_mul hd' (dvd_refl Q)
  have hn' : d ∣ n := Nat.gcd_dvd_left _ _
  have hm' : d ∣ m := (h.dvd_iff ((dvd_mul_right d Q).trans hdiv)).mp hn'
  have hg : n/d ≡ m/d [MOD Q] := by
    apply Nat.ModEq.mul_left_cancel' hd.ne'
    rw [Nat.mul_div_cancel' hn',Nat.mul_div_cancel' hm']
    exact h.of_dvd hdiv
  have h₁ := Nat.div_pos (Nat.le_of_dvd hn hn') hd
  have h₂ := Nat.div_pos (Nat.le_of_dvd hm hm') hd
  have h₃ : (n/d).Coprime Q := hc.coprime hQ hn
  have h₄ : (m/d).Coprime Q := hg.gcd_eq.symm.trans h₃
  have e := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (hg.of_dvd hq)
  have ha := hf.2.2 _ _ hd h₁
  have hb := hf.2.2 _ _ hd h₂
  rw [Nat.mul_div_cancel' hn'] at ha
  rw [Nat.mul_div_cancel' hm'] at hb
  rw [ha,hb,he.unit hf h₁ h₃,he.unit hf h₂ h₄,e]

def periodicLift (R : ℕ) (f : ℕ → ℂ) (n : ℕ) := f (n % R+R)

theorem lift_periodic (R : ℕ) (f : ℕ → ℂ) : Function.Periodic (periodicLift R f) R := by
  intro x
  simp [periodicLift]

theorem lift_disk (hR : 0 < R) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) :
    Weight R (periodicLift R f) :=
  ⟨lift_periodic _ _,fun _ => hf _ (by omega)⟩

theorem CharacterAway.lift [NeZero q] {χ : DirichletCharacter ℂ q}
    (he : CharacterAway Q χ f) (hf : CompleteDisk f) (hQ : 0 < Q) (hq : q ∣ Q)
    (hn : 0 < n) (hc : BelowCap Q J n) :
    periodicLift (Q^(J+1)) f n = f n := by
  have h₀ := pow_pos hQ (J+1)
  exact (he.stable hf hQ hq hn (by positivity : 0 < n % (Q^(J+1)) + Q^(J+1)) hc
    (by simp [Nat.ModEq])).symm

end
end AffineElliott
end

-- AffineElliott.CapTail
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {W Q n N : ℕ} {P : Finset ℕ} {f g : ℕ → ℂ}

theorem square_reciprocal_tail (hW : 0 < W)
    (hp : ∀ p ∈ P, W < p) : ∑ p ∈ P, 1/(p:ℝ)^2 ≤ 1/(W:ℝ) := by
  let B := P.sup id + W
  have hs : P ⊆ Ioc W B :=
    fun p h => mem_Ioc.mpr ⟨hp p h,(show p ≤ P.sup id from le_sup (f:=id) h).trans (by simp [B])⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  have he : Ioc W B = (Ico W B).image (·+1) := by
    ext x
    rw [mem_Ioc,mem_image]
    constructor
    · rintro ⟨l,r⟩
      exact ⟨x-1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    rintro ⟨x,h,rfl⟩
    rw [mem_Ico] at h
    omega
  rw [he,sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h)]
  have hw : W ≤ B := by simp [B]
  calc
    _ ≤ ∑ i ∈ Ico W B, (1/(i:ℝ)-1/((i+1:ℕ):ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      have h := hW.trans_le (mem_Ico.mp hi).1
      rw [Nat.cast_add,Nat.cast_one]
      field_simp
      linarith
    _ = 1/(W:ℝ)-1/(B:ℝ) := by
      have h := sum_Ico_sub (fun n : ℕ => 1/(n:ℝ)) hw
      rw [← neg_sub,← h,← sum_neg_distrib]
      simp only [neg_sub]
    _ ≤ _ := sub_le_self _ (by positivity)

theorem high_power_cost (Q J : ℕ) :
    ∑ p ∈ Q.primeFactors, 1/(p:ℝ)^(J+2) ≤ 1/(2:ℝ)^J := by
  have h := square_reciprocal_tail one_pos
    (P:=Q.primeFactors) (fun _ hp => (Nat.mem_primeFactors.mp hp).1.one_lt)
  calc
    _ ≤ (∑ p ∈ Q.primeFactors, 1/(p:ℝ)^2) / 2^J := by
      rw [sum_div]
      refine sum_le_sum fun p hp => ?_
      rw [div_div,pow_add,mul_comm]
      have he : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      gcongr
    _ ≤ _ := div_le_div_of_nonneg_right (by simpa using h) (by positivity)

theorem multiples_card (N : ℕ) (hn : 0 < n) :
    ((Ioc 0 N).filter fun m => n ∣ m).card ≤ N/n := by
  have h : (Ioc 0 (N/n)).card = N/n := by simp
  rw [← h]
  refine card_le_card_of_injOn (fun m => m/n) ?_ ?_
  · intro m hm
    obtain ⟨h,e⟩ := mem_filter.mp hm
    obtain ⟨hp,hh⟩ := mem_Ioc.mp h
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp e) hn,Nat.div_le_div_right hh⟩
  · intro i hi j hj h
    exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans
      ((congrArg (· * n) h).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))

theorem multiples_sum (N : ℕ) (hn : 0 < n) :
    (∑ m ∈ Ioc 0 N, if n ∣ m then (1:ℝ) else 0) ≤ N/(n:ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (multiples_card N hn)).trans (nat_div_cast_le _ _)

theorem cap_error (Q J N : ℕ) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (he : ∀ n, 0 < n → BelowCap Q (J+2) n → f n = g n) :
    ∑ n ∈ Ioc 0 N, ‖f n-g n‖ ≤ 2*N / (2:ℝ)^J := by
  let A (p n : ℕ) : ℝ := if p^(J+2) ∣ n then 1 else 0
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, 2 * ∑ p ∈ Q.primeFactors, A p n := by
      refine sum_le_sum fun n hn => ?_
      have h := (mem_Ioc.mp hn).1
      have hz (p) : 0 ≤ A p n := by unfold A; split <;> simp
      by_cases hc : BelowCap Q (J+2) n
      · rw [he n h hc,sub_self,norm_zero]
        exact mul_nonneg (by norm_num) (sum_nonneg fun p _ => hz p)
      unfold BelowCap at hc
      push Not at hc
      obtain ⟨p,hp,e⟩ := hc
      have h₁ : 1 ≤ ∑ p ∈ Q.primeFactors, A p n :=
        (by simp [A,e] : 1 ≤ A p n).trans (single_le_sum (fun q _ => hz q) hp)
      linarith [norm_sub_le (f n) (g n),hf n h,hg n h]
    _ ≤ 2 * ((N:ℝ) * ∑ p ∈ Q.primeFactors, 1/(p:ℝ)^(J+2)) := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      simpa [A,div_eq_mul_inv] using multiples_sum N (pow_pos (Nat.mem_primeFactors.mp hp).1.pos (J+2))
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (high_power_cost Q J)
      (Nat.cast_nonneg N)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end AffineElliott
end

-- AffineElliott.CofactorWindow
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {x x' y t K U : ℝ} {B : ℕ → ℂ} {d : ℕ}

def observe (y : ℝ) (B : ℕ → ℂ) (n : ℕ) := B (rough y n)

theorem observe_mean (B : ℕ → ℂ) (t y : ℝ) (hx : 0 < x) :
    tmean t x (observe y B) =
      ∑ d ∈ largeParts y ⌊x⌋₊, outerTerm B (smoothTest y) t x d := by
  have e : tmean t x (observe y B) = tmean t x (marked y (fun _ => 1) B) :=
    tmean_congr t x fun n hn => by simp [observe,marked,positivePart,hn.ne']
  exact e.trans (marked_tmean _ hx _ _ _)

theorem observe_bound (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (t y : ℝ) (hx : 0 < x) (hd : 0 < d) :
    ‖outerTerm B (smoothTest y) t x d‖ ≤
      ((smallParts y (⌊x⌋₊/d)).card:ℝ)/x := by
  rw [outer_norm _ _ _ _ hd]
  have hd' := show (0:ℝ) < d by positivity
  refine (mul_le_mul (div_le_div_of_nonneg_right (hB d hd) hd'.le)
    (smooth_size _ _ _ (show 0 < x/d by positivity)) (norm_nonneg _)
    (by positivity : (0:ℝ) ≤ 1/d)).trans_eq ?_
  rw [Nat.floor_div_natCast]
  field_simp

def commonWindow (x' y K U : ℝ) : Finset ℕ :=
  (largeParts y ⌊x'⌋₊).filter fun d : ℕ =>
    3*K ≤ log x' - log d ∧ log x' - log d ≤ 2*U*log y

theorem window_sub (hx : 0 < x) (hK : 1 ≤ K) (he : |log x - log x'| ≤ K) :
    commonWindow x' y K U ⊆ largeParts y ⌊x⌋₊ := by
  intro d hd
  obtain ⟨e,l,_⟩ := mem_filter.mp hd
  obtain ⟨⟨h,_⟩,r⟩ := mem_large.mp e
  exact mem_large.mpr ⟨⟨h,(log_floor_iff h hx).mpr (by linarith [(abs_le.mp he).1])⟩,r⟩

theorem window_weight (hy : 1 ≤ y) (hly : 1 ≤ log y) (hU : 2 ≤ U)
    (hx' : 1 ≤ x') (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) (K : ℝ) :
    ∑ d ∈ commonWindow x' y K U, ‖B d‖/d ≤ 200*U := by
  have hx := Nat.floor_pos.mpr hx'
  have h₀ := zero_lt_one.trans_le hly
  have h₁ : 0 < U := by linarith
  have h : ∑ d ∈ commonWindow x' y K U, 1/(d:ℝ) ≤ 1 + 64*(1+2*U*log y)/log y := by
    refine rough_window hy hly hx (by positivity) fun d hd => ?_
    obtain ⟨e,_,k⟩ := mem_filter.mp hd
    exact ⟨e,by linarith [log_le_log (Nat.cast_pos.mpr hx) (Nat.floor_le (zero_le_one.trans hx'))]⟩
  refine le_trans (sum_le_sum ?_) (h.trans ?_)
  · intro d hd
    exact div_le_div_of_nonneg_right (hB d (mem_large.mp (mem_filter.mp hd).1).1.1) (by positivity)
  field_simp
  nlinarith

theorem window_missed (hly : 1 ≤ log y) (hK : 1 ≤ K) (hk : K ≤ log y)
    (hU : 2 ≤ U) (hx : 1 ≤ x) (hx' : 1 ≤ x') (he : |log x-log x'| ≤ K)
    (h : d ∈ largeParts y ⌊x⌋₊ \ commonWindow x' y K U) :
    log x - log d < 4*K ∨ U*log y ≤ log ⌊x⌋₊ - log d := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  obtain ⟨⟨hd,_⟩,l⟩ := mem_large.mp h
  rw [abs_le] at he
  by_contra! e
  have hm := (log_floor_lower hx).2
  have hg : K + 1 ≤ U * log y := by nlinarith only [hk,hly,hU]
  exact h' (mem_filter.mpr ⟨mem_large.mpr ⟨⟨hd,
    (log_floor_iff hd (zero_lt_one.trans_le hx')).mpr (by linarith)⟩,l⟩,by
    exact ⟨by linarith,by linarith⟩⟩)

theorem window_restrict (hy : 1 ≤ y) (hly : 1 ≤ log y) (hK : 1 ≤ K) (hk : K ≤ log y)
    (hU : 2 ≤ U) (hx : 0 < x) (hx' : 0 < x') (hxx : 4*K ≤ log x)
    (he : |log x-log x'| ≤ K) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) (t : ℝ) :
    ‖tmean t x (observe y B) -
      ∑ d ∈ commonWindow x' y K U, outerTerm B (smoothTest y) t x d‖ ≤
        320*K/log y + 6/U := by
  let T := largeParts y ⌊x⌋₊ \ commonWindow x' y K U
  let f (d : ℕ) := outerTerm B (smoothTest y) t x d
  have h₁ := (log_nonneg_iff hx).mp (by linarith)
  have h₂ := (log_nonneg_iff hx').mp (by linarith [(abs_le.mp he).2])
  have hu : 0 < U := by linarith
  rw [observe_mean _ _ _ hx]
  apply (sum_restrict (f:=f) (window_sub hx hK he)).trans
  rw [← sum_filter_add_sum_filter_not T (fun d : ℕ => log x - log d < 4*K)]
  apply add_le_add
  · let S := T.filter fun d : ℕ => log x - log d < 4*K
    have hb : ∑ d ∈ S, 1/(d:ℝ) ≤ 64*(1+4*K)/log y := by
      refine sum_rough_late hy hly h₁ (by linarith) fun d hd => ?_
      obtain ⟨e,r⟩ := mem_filter.mp hd
      refine ⟨(mem_sdiff.mp e).1,?_,r.le⟩
      rintro rfl
      rw [Nat.cast_one,log_one,sub_zero] at r
      exact r.not_ge hxx
    refine le_trans (sum_le_sum ?_) (hb.trans (div_le_div_of_nonneg_right (by linarith)
      (by linarith)))
    intro d hd
    have hp := (mem_large.mp (mem_sdiff.mp (mem_filter.mp hd).1).1).1.1
    refine (outer_bound (g:=B) (h:=smoothTest y) t hx hp (fun n _ => ?_)).trans
      (div_le_div_of_nonneg_right (hB d hp) (by positivity))
    unfold smoothTest
    split <;> simp
  · let S := T.filter fun d : ℕ => ¬ log x - log d < 4*K
    have hb : ∑ d ∈ S, ((smallParts y (⌊x⌋₊/d)).card:ℝ) ≤ 6/U*⌊x⌋₊ := by
      refine long_tail (Nat.floor_pos.mpr h₁) hy hly hu fun d hd => ?_
      obtain ⟨e,r⟩ := mem_filter.mp hd
      exact ⟨(mem_sdiff.mp e).1,
        (window_missed hly hK hk hU h₁ h₂ he e).resolve_left r⟩
    have hh := hb.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by positivity))
    rw [← div_le_iff₀ hx,sum_div] at hh
    exact le_trans (sum_le_sum fun d hd => observe_bound hB t y hx
      (mem_large.mp (mem_sdiff.mp (mem_filter.mp hd).1).1).1.1) hh

end
end AffineElliott
end

-- AffineElliott.CofactorDrift
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {x x' y t K U : ℝ} {B : ℕ → ℂ}

def CofactorRoom (t x y K U : ℝ) :=
  (3+|t| * log x)*log y ≤ exp K ∨ (3+|t| * (K+2*U*log y))*log y ≤ exp K

theorem CofactorRoom.shrink {v : ℝ} (ht : CofactorRoom t x y K U) (hy : 1 ≤ y)
    (hv : 0 < v) (he : v ≤ x) : CofactorRoom t v y K U := by
  apply Or.imp_left _ ht
  intro h
  have hn := log_nonneg hy
  apply le_trans _ h
  gcongr

theorem cofactor_drift_room (hy : 1 ≤ y) (hly : 1 ≤ log y) (hK : 1 ≤ K) (hk : K ≤ log y)
    (hU : 2 ≤ U) (hx : 0 < x) (hx' : 0 < x') (hxx : 4*K ≤ log x) (hxx' : 4*K ≤ log x')
    (he : |log x-log x'| ≤ K) (ht : CofactorRoom t x y K U)
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) :
    ‖tmean t x (observe y B) - waveAverage t x * tmean 0 x' (observe y B)‖ ≤
      81000*U*K/log y + 12/U := by
  have ha := window_restrict hy hly hK hk hU hx hx' hxx he hB t
  have hb := window_restrict hy hly hK hk hU hx' hx' hxx' (by simp; linarith) hB 0
  let T := commonWindow x' y K U
  have h₁ : ∀ d ∈ T, 0 < d ∧ ‖tmean t (x/d) (smoothTest y) -
      waveAverage t (x/d) * tmean 0 (x'/d) (smoothTest y)‖ ≤ 400*K/log y := by
    intro d hd
    obtain ⟨hd,h,h'⟩ := mem_filter.mp hd
    have hd' := (mem_large.mp hd).1.1
    have h₀ : (0:ℝ) < d := by positivity
    refine ⟨hd',smooth_drift hy hly hK (by positivity) (by positivity) ?_ ?_ ?_⟩
    · rw [log_div hx'.ne' h₀.ne']; linarith
    · rwa [log_div hx'.ne' h₀.ne',log_div hx.ne' h₀.ne',sub_sub_sub_cancel_right]
    · have hy' : 0 ≤ log y := by linarith
      rcases ht with ht | ht
      · refine le_trans ?_ ht
        gcongr
        exact div_le_self hx.le (by exact_mod_cast hd')
      refine le_trans ?_ ht
      have hs : log (x/d) ≤ K+2*U*log y := by
        rw [log_div hx.ne' h₀.ne']
        linarith [(abs_le.mp he).2]
      gcongr
  have hh := compare_main (g:=B) hx h₁
  have h₂ := window_weight hy hly hU ((log_nonneg_iff hx').mp (by linarith)) hB K
  have h₃ := zero_lt_one.trans_le hly
  have h₄ : 0 ≤ K := by linarith
  have hw := hh.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  refine (compare_three (wave_average_bound _ hx) ha hw hb).trans ?_
  have hc : 640*K/log y ≤ 1000*U*K/log y := div_le_div_of_nonneg_right (by nlinarith) h₃.le
  convert add_le_add_left hc (80000*U*K/log y + 12/U) using 1 <;> ring

theorem cofactor_drift (hy : 1 ≤ y) (hly : 1 ≤ log y) (hK : 1 ≤ K) (hk : K ≤ log y)
    (hU : 2 ≤ U) (hx : 0 < x) (hx' : 0 < x') (hxx : 4*K ≤ log x) (hxx' : 4*K ≤ log x')
    (he : |log x-log x'| ≤ K) (ht : (3+|t| * log x)*log y ≤ exp K)
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) :
    ‖tmean t x (observe y B) - waveAverage t x * tmean 0 x' (observe y B)‖ ≤
      81000*U*K/log y + 12/U :=
  cofactor_drift_room hy hly hK hk hU hx hx' hxx hxx' he (Or.inl ht) hB

theorem cofactor_rate_room {V : ℝ} (hv : 2 ≤ V) (hy : 1 ≤ y) (hly : V^120 ≤ log y)
    (hx : 0 < x) (hx' : 0 < x') (hxx : 4*V^60 ≤ log x) (hxx' : 4*V^60 ≤ log x')
    (he : |log x-log x'| ≤ V^60) (ht : CofactorRoom t x y (V^60) (V^25))
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) :
    ‖tmean t x (observe y B) - waveAverage t x * tmean 0 x' (observe y B)‖ ≤
      82000/V^25 := by
  have hv₁ : 1 ≤ V := by linarith
  have hk := one_le_pow₀ hv₁ (n:=60)
  have hk' := (pow_le_pow_right₀ hv₁ (show 60 ≤ 120 by decide)).trans hly
  have hU : 2 ≤ V^25 := hv.trans (le_self_pow₀ hv₁ (by decide))
  have ha := cofactor_drift_room hy (hk.trans hk') hk hk' hU hx hx' hxx hxx' he ht hB
  have hv₀ := zero_lt_one.trans_le hv₁
  have hu : 0 < log y := by linarith
  have hc : 81000*V^25*V^60/log y ≤ 81000/V^25 := by
    rw [div_le_div_iff₀ hu (by positivity)]
    calc
      _ = 81000*V^110 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hv₁ (by decide : 110 ≤ 120)).trans hly) (by norm_num)
  refine ha.trans ((add_le_add_left hc _).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem cofactor_rate {V : ℝ} (hv : 2 ≤ V) (hy : 1 ≤ y) (hly : V^120 ≤ log y)
    (hx : 0 < x) (hx' : 0 < x') (hxx : 4*V^60 ≤ log x) (hxx' : 4*V^60 ≤ log x')
    (he : |log x-log x'| ≤ V^60) (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) :
    ‖tmean t x (observe y B) - waveAverage t x * tmean 0 x' (observe y B)‖ ≤
      82000/V^25 :=
  cofactor_rate_room hv hy hly hx hx' hxx hxx' he (Or.inl ht) hB

end
end AffineElliott
end

-- AffineElliott.MiddleDrift
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {x X y V t : ℝ} {B f g : ℕ → ℂ}

def coreDivisors (X V : ℝ) : Finset ℕ := Ioc 0 ⌊exp (log X-6*V^60)⌋₊

theorem mem_core {d : ℕ} :
    d ∈ coreDivisors X V ↔ 0 < d ∧ log d ≤ log X - 6*V^60 := by
  rw [coreDivisors,mem_Ioc]
  exact and_congr_right fun hd => by rw [log_floor_iff hd (exp_pos _),log_exp]

theorem core_sub (hx : 0 < x) (he : |log x - log X| ≤ V^60) :
    coreDivisors X V ⊆ Ioc 0 ⌊x⌋₊ := by
  intro d hd
  obtain ⟨a,b⟩ := mem_core.mp hd
  have h₁ : 0 ≤ V^60 := by positivity
  exact mem_Ioc.mpr ⟨a,(log_floor_iff a hx).mpr (by linarith [(abs_le.mp he).1])⟩

theorem log_margin (hv : 2 ≤ V) (hX : V^120 ≤ log X) :
    12*V^60 ≤ log X := by
  have he : 12 ≤ V^60 := le_trans (by norm_num : (12:ℝ) ≤ 2^60)
    (pow_le_pow_left₀ (by norm_num) hv 60)
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ V^60)).trans
    ((by ring : V^60*V^60 = V^120).le.trans hX)

theorem core_restrict (t : ℝ) (hv : 2 ≤ V) (hX : V^120 ≤ log X)
    (hx : 0 < x) (he : |log x-log X| ≤ V^60) (hf : Phase f) (hm : MassBound f V)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) :
    ‖(∑ d ∈ Ioc 0 ⌊x⌋₊, outerTerm (diffCoeff f) g t x d) -
      ∑ d ∈ coreDivisors X V, outerTerm (diffCoeff f) g t x d‖ ≤ 512/V^24 := by
  have hv₁ : 1 ≤ V := by linarith
  have hv₀ := zero_lt_one.trans_le hv₁
  have h₁ := log_margin hv hX
  have h₂ := one_le_pow₀ hv₁ (n:=60)
  have h₃ : 0 < log X := by linarith
  have h₄ : 1 ≤ x := (log_nonneg_iff hx).mp (by linarith [(abs_le.mp he).1])
  have hN := Nat.floor_pos.mpr h₄
  have hl := log_le_log (Nat.cast_pos.mpr hN) (Nat.floor_le hx.le)
  apply (sum_restrict (core_sub hx he)).trans
  refine (sum_le_sum (fun d hd => outer_bound t hx
    (mem_Ioc.mp (mem_sdiff.mp hd).1).1 hg)).trans ?_
  refine (diff_band hf hm hv₀.le h₃ (show 0 ≤ 7*V^60 by positivity) hN ?_).trans ?_
  · intro d hd
    obtain ⟨a,b⟩ := mem_sdiff.mp hd
    rcases lt_or_ge (log X - 6*V^60) (log (d:ℝ)) with hk | hk
    · exact ⟨a,by linarith,by linarith [(abs_le.mp he).2]⟩
    · exact (b (mem_core.mpr ⟨(mem_Ioc.mp a).1,hk⟩)).elim
  rw [le_div_iff₀ (by positivity : 0 < V^24)]
  calc
    _ ≤ 2 * (32*V/log X) * (8*V^60) * V^24 := by gcongr; linarith
    _ = 512 * V^85 / log X := by ring
    _ ≤ _ := (div_le_iff₀ h₃).mpr (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hv₁ (by decide : 85 ≤ 120)).trans hX) (by norm_num))

theorem middle_drift_room (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X)
    (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60) (ht : CofactorRoom t x y (V^60) (V^25))
    (hf : Phase f) (hm : MassBound f V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hc : Convolves (diffCoeff f) (observe y B) g) :
    ‖tmean t x g - waveAverage t x * tmean 0 X g‖ ≤ 84000/V^24 := by
  have hv₀ : 0 < V := by linarith
  have h₀' : 0 ≤ V^60 := by positivity
  have hog (n : ℕ) (hn : 0 < n) : ‖observe y B n‖ ≤ 1 := hB _ (parts_pos y hn).2
  have ha := core_restrict t hv hL hx he hf hm hog
  have hb := core_restrict 0 hv hL hX (by simp; positivity) hf hm hog
  have h₁ : ∀ d ∈ coreDivisors X V, 0 < d ∧
      ‖tmean t (x/d) (observe y B) - waveAverage t (x/d) * tmean 0 (X/d) (observe y B)‖ ≤
        82000/V^25 := by
    intro d hd
    obtain ⟨hd,hl⟩ := mem_core.mp hd
    have h₀ : (0:ℝ) < d := by positivity
    refine ⟨hd,cofactor_rate_room hv hy hly (by positivity) (by positivity) ?_ ?_ ?_ ?_ hB⟩
    · rw [log_div hx.ne' h₀.ne']; linarith [(abs_le.mp he).1]
    · rw [log_div hX.ne' h₀.ne']; linarith
    · rw [log_div hx.ne' h₀.ne',log_div hX.ne' h₀.ne']
      rw [show log x - log d - (log X - log d) = log x - log X by ring]
      exact he
    · exact ht.shrink hy (by positivity) (div_le_self hx.le (by exact_mod_cast hd))
  have hh := compare_main (g:=diffCoeff f) hx h₁
  have h₂ : (∑ d ∈ coreDivisors X V, ‖diffCoeff f d‖/d) ≤ V := hm _
  have hw := hh.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [tmean_convolution t hx hc,tmean_convolution 0 hX hc]
  refine (compare_three (wave_average_bound _ hx) ha hw hb).trans ?_
  rw [show V*(82000/V^25) = 82000/V^24 by field_simp,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem middle_drift (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X)
    (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60) (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hf : Phase f) (hm : MassBound f V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hc : Convolves (diffCoeff f) (observe y B) g) :
    ‖tmean t x g - waveAverage t x * tmean 0 X g‖ ≤ 84000/V^24 :=
  middle_drift_room hv hX hL hy hly hx he (Or.inl ht) hf hm hB hc

end
end AffineElliott
end

-- AffineElliott.TruncatedPhase
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {n p d : ℕ} {f g : ℕ → ℂ} {y z : ℝ}

def lowPart (z : ℝ) (f : ℕ → ℂ) (n : ℕ) := f (smooth z n)

def middlePart (z y : ℝ) (f : ℕ → ℂ) (n : ℕ) := f (smooth y (rough z n))

theorem smooth_one (y : ℝ) : smooth y 1 = 1 := by simp [smooth]

theorem rough_one (y : ℝ) : rough y 1 = 1 := by simp [rough]

theorem smooth_prime (y : ℝ) (hp : p.Prime) : smooth y p = if (p:ℝ) ≤ y then p else 1 := by
  by_cases h : (p:ℝ) ≤ y
  · rw [ite_eq_left h,smooth_of_le hp.pos h]
  simp [smooth,hp.primeFactors,h]

theorem rough_prime (y : ℝ) (hp : p.Prime) : rough y p = if y < (p:ℝ) then p else 1 := by
  by_cases h : y < (p:ℝ)
  · rw [ite_eq_left h,rough_of_large hp.pos (by rw [smooth_prime _ hp,ite_eq_right (not_le.mpr h)])]
  rw [ite_eq_right h,rough_of_small hp.pos (smooth_of_le hp.pos (le_of_not_gt h))]

theorem low_phase (z : ℝ) (hf : Phase f) : Phase (lowPart z f) := by
  have he (n : ℕ) (hn : 0 < n) : ‖lowPart z f n‖ = 1 := hf.2 _ (parts_pos z hn).1
  refine ⟨⟨by rw [lowPart,smooth_one,hf.1.1],fun n hn => (he n hn).le,?_⟩,he⟩
  intro n m hn hm
  simp only [lowPart,smooth_mul z hn hm,hf.1.2.2 _ _ (parts_pos z hn).1 (parts_pos z hm).1]

theorem middle_phase (z y : ℝ) (hf : Phase f) : Phase (middlePart z y f) := by
  have hg := low_phase y hf
  have he (n : ℕ) (hn : 0 < n) : ‖middlePart z y f n‖ = 1 := hg.2 _ (parts_pos z hn).2
  refine ⟨⟨by rw [middlePart,rough_one,smooth_one,hf.1.1],fun n hn => (he n hn).le,?_⟩,he⟩
  intro n m hn hm
  change lowPart y f (rough z (n*m)) = lowPart y f (rough z n) * lowPart y f (rough z m)
  rw [rough_mul z hn hm,hg.1.2.2 _ _ (parts_pos z hn).2 (parts_pos z hm).2]

theorem low_prime (hf : Phase f) (z : ℝ) (hp : p.Prime) :
    lowPart z f p = if (p:ℝ) ≤ z then f p else 1 := by
  rw [lowPart,smooth_prime _ hp]
  split <;> simp [hf.1.1]

theorem middle_prime (hf : Phase f) (z y : ℝ) (hp : p.Prime) :
    middlePart z y f p = if z < p ∧ (p:ℝ) ≤ y then f p else 1 := by
  rw [middlePart,rough_prime _ hp]
  split
  · rw [smooth_prime _ hp]
    split_ifs <;> first | rfl | exact hf.1.1 | tauto
  · rw [smooth_one,hf.1.1]
    split <;> tauto

theorem low_split (hf : Phase f) (hzy : z ≤ y) (hn : 0 < n) :
    f (smooth y n) = lowPart z f n * middlePart z y f n := by
  have h := (low_phase y hf).1.2.2 _ _ (parts_pos z hn).1 (parts_pos z hn).2
  rw [parts_mul _ hn] at h
  simp only [lowPart,smooth_smooth y z hn,min_eq_right hzy] at h
  exact h

def FlatOn (y : ℝ) (g : ℕ → ℂ) : Prop :=
  ∀ d, 0 < d → smooth y d = d → ∀ n, 0 < n → g (d*n) = g n

theorem observe_flat (hzy : z ≤ y) (g : ℕ → ℂ) : FlatOn z (observe y g) := by
  intro d hd he n hn
  have h : smooth y d = d := by
    have e := smooth_smooth y z hd
    rw [min_eq_right hzy,he] at e
    exact e
  simp [observe,rough_mul _ hd hn,rough_of_small hd h]

theorem middle_flat (f : ℕ → ℂ) (z y : ℝ) : FlatOn z (middlePart z y f) := by
  intro d hd he n hn
  simp [middlePart,rough_mul z hd hn,rough_of_small hd he]

theorem smooth_of_support (hd : 0 < d) (hs : ∀ p ∈ d.primeFactors, (p:ℝ) ≤ y) :
    smooth y d = d := by
  unfold smooth
  rw [filter_eq_self.mpr hs]
  exact (Nat.prod_primeFactors_pow_factorization hd.ne').symm

theorem flat_convolution (hf : Phase f) (hs : ∀ p : ℕ, p.Prime → y < p → f p = 1)
    (hg : FlatOn y g) : Convolves (diffCoeff f) g (fun n => f n * g n) := by
  intro n hn
  change f n * g n = _
  rw [← diff_sum f hn,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  by_cases he : diffCoeff f d = 0
  · rw [he,zero_mul,zero_mul]
  have h := Nat.pos_of_mem_divisors hd
  have hr := (Nat.mem_divisors.mp hd).1
  have hd' : smooth y d = d := smooth_of_support h fun p hp =>
    le_of_not_gt fun hl => diff_support hf h he hp (hs p (Nat.mem_primeFactors.mp hp).1 hl)
  have k := hg d h hd' (n/d) (Nat.div_pos (Nat.le_of_dvd hn hr) h)
  rw [Nat.mul_div_cancel' hr] at k
  rw [k]

end
end AffineElliott
end

-- AffineElliott.PDPartition
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory

def pieces : ℕ → Breaks → List ℝ
  | 0, _ => []
  | d+1, ω => (ω 0 : ℝ) :: (pieces d (dropBreak ω)).map (fun t => (1-(ω 0:ℝ))*t)

@[simp] theorem pieces_length (d : ℕ) (ω : Breaks) : (pieces d ω).length = d := by
  induction d generalizing ω <;> simp_all [pieces]

theorem pieces_entry {i d : ℕ} (hi : i < d) (ω : Breaks) :
    (pieces d ω)[i]'(by simpa) = (ω i : ℝ) * ∏ j ∈ range i, (1-(ω j:ℝ)) := by
  induction d generalizing i ω with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => simp [pieces]
    | succ i =>
      simp only [pieces, List.getElem_cons_succ, List.getElem_map, ih (Nat.lt_of_succ_lt_succ hi)]
      rw [prod_range_succ']
      simp only [dropBreak]
      ring

theorem pieces_nonneg (d : ℕ) (ω : Breaks) : ∀ x ∈ pieces d ω, 0 ≤ x := by
  induction d generalizing ω with
  | zero => simp [pieces]
  | succ d ih =>
    rw [pieces, List.forall_mem_cons]
    refine ⟨(ω 0).property.1, ?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (sub_nonneg.mpr (ω 0).property.2) (ih _ _ hy)

theorem sticks_ranked (d : ℕ) (ω : Breaks) : sticks d ω = ranked (pieces d ω) := by
  induction d generalizing ω with
  | zero => simp [sticks, pieces]
  | succ d ih =>
    have hn := pieces_nonneg (d+1) ω
    rw [pieces, List.forall_mem_cons] at hn
    rw [sticks, stick, pieces, ranked_cons hn.1 hn.2,
      ranked_smul (pieces_nonneg _ _) (sub_nonneg.mpr (ω 0).property.2), ih]

theorem ranked_pieces_tendsto (ω : Breaks) :
    Tendsto (fun d => ranked (pieces d ω)) atTop (𝓝 (pd ω)) := by
  simp_rw [← sticks_ranked]
  exact sticks_tendsto ω

theorem sticks_mass (u : unitInterval) (d : ℕ) (ω : Breaks) :
    ‖stick u (sticks d ω)‖ = (u:ℝ) + (1-u:ℝ)*‖sticks d ω‖ := by
  let v : Breaks := fun i => Nat.casesOn i u ω
  have h : dropBreak v = ω := rfl
  have h' : v 0 = u := rfl
  have e : stick u (sticks d ω) = sticks (d+1) v := by rw [sticks, h, h']
  rw [e, sticks_ranked, ranked_norm (pieces_nonneg _ _), pieces, List.sum_cons,
    List.sum_map_mul_left _ (fun t : ℝ => t), h, h', sticks_ranked, ranked_norm (pieces_nonneg _ _)]
  simp

theorem pd_mass (u : unitInterval) (ω : Breaks) :
    ‖stick u (pd ω)‖ = (u:ℝ) + (1-u:ℝ)*‖pd ω‖ := by
  have hp : Tendsto (fun d => ((u:ℝ), sticks d ω)) atTop (𝓝 ((u:ℝ), pd ω)) :=
    tendsto_const_nhds.prodMk_nhds (sticks_tendsto ω)
  have h := stick_continuous.continuousAt.tendsto.comp hp
  change Tendsto (fun d => stick u (sticks d ω)) atTop (𝓝 (stick u (pd ω))) at h
  apply tendsto_nhds_unique h.norm
  simp_rw [sticks_mass]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul (sticks_tendsto ω).norm)

theorem pd_norm_ae : ∀ᵐ ω ∂uniforms, ‖pd ω‖ = 1 := by
  let F : Profile → ℝ := fun x => 1 - ‖x‖
  have hi : Integrable (fun ω => F (pd ω)) uniforms :=
    (integrable_const (1:ℝ)).mono' (measurable_const.sub pd_measurable.norm).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        change |1 - ‖pd ω‖| ≤ 1
        rw [abs_of_nonneg (sub_nonneg.mpr (pd_bound _))]
        exact sub_le_self _ (norm_nonneg _))
  have hm (u : unitInterval) : pdMean (F ∘ stick u) = (1-(u:ℝ))*pdMean F := by
    unfold pdMean
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, F, pd_mass]
    ring
  have hr := pdMean_rec (f := F) (C := 1) (by unfold F; fun_prop) (fun x hx => by
    rw [show F x = 1-‖x‖ from rfl, abs_of_nonneg (sub_nonneg.mpr hx)]
    exact sub_le_self _ (norm_nonneg _))
  rw [← uniform_interval] at hr
  have h : pdMean F = ((1:ℝ)/2) * pdMean F := by
    conv_lhs => rw [hr]
    simp_rw [hm]
    rw [integral_mul_const, uniform_interval (fun u => 1-u), intervalIntegral.integral_sub (g := fun u => u)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const,
      integral_id]
    norm_num
  have he : pdMean F = 0 := by linarith
  have hz := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.mpr (pd_bound ω)) hi).mp he
  filter_upwards [hz] with ω hω
  exact (sub_eq_zero.mp hω).symm

theorem pdLaw_norm : ∀ᵐ z ∂(pdLaw : Measure Profile), ‖z‖ = 1 :=
  (ae_map_iff pd_measurable.aemeasurable
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr pd_norm_ae

end
end AffineElliott
end

-- AffineElliott.PrimeMesh
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory

def logWeight (p : ℕ) := log p / (p:ℝ)

def weightPrefix (n : ℕ) := ∑ p ∈ n.primesLE, logWeight p

def primeQuadrature (X : ℝ) (g : ℝ → ℝ) :=
  ∑ p ∈ ⌊X⌋₊.primesLE, logWeight p * g (log p / log X)

variable {X K W : ℝ} {n p : ℕ} {g : ℝ → ℝ}

theorem weight_mertens (hX : 1 ≤ X) : |weightPrefix ⌊X⌋₊ - log X| ≤ 8 := by
  rw [weightPrefix, Nat.primesLE_eq_filter_Ioc_zero]
  apply (Erdos970.Mertens.sum_log_prime_div_eq_log hX).trans
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

theorem logWeight_range (hp : p.Prime) : logWeight p ∈ unitInterval := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have h' := zero_lt_one.trans_le h
  exact ⟨div_nonneg (log_nonneg h) h'.le, (div_le_one h').mpr
    ((log_le_sub_one_of_pos h').trans (sub_le_self _ zero_le_one))⟩

theorem weight_succ (n : ℕ) :
    weightPrefix (n+1) = weightPrefix n + if (n+1).Prime then logWeight (n+1) else 0 := by
  unfold weightPrefix
  rw [Nat.primesLE_succ]
  split_ifs
  · rw [sum_insert (by simp [Nat.mem_primesLE]), add_comm]
  · simp

theorem primeHeight (hX : 1 < X) (hp : p ∈ ⌊X⌋₊.primesLE) : log p / log X ∈ unitInterval := by
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
  have hx := zero_lt_one.trans hX
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hc : (p:ℝ) ≤ X := (Nat.le_floor_iff hx.le).mp hle
  exact ⟨div_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (log_pos hX).le,
    (div_le_one (log_pos hX)).mpr (log_le_log hp' hc)⟩

theorem weight_cell (hX : 1 < X) (hW : 0 < W) (hw : |W-log X| ≤ 8)
    (hp : n+1 ∈ ⌊X⌋₊.primesLE) {t : ℝ}
    (ht : t ∈ Set.Ioc (weightPrefix n / W) (weightPrefix (n+1) / W)) :
    W * |log (n+1:ℕ) / log X - t| ≤ 17 := by
  have hh := primeHeight hX hp
  have he := weight_mertens (show (1:ℝ) ≤ (n+1:ℕ) by exact_mod_cast Nat.succ_pos n)
  rw [Nat.floor_natCast] at he
  have hb : |(W-log X) * (log (n+1:ℕ) / log X)| ≤ 8 := by
    rw [abs_mul, abs_of_nonneg hh.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hh.2).trans hw
  have e : log X * (log (n+1:ℕ) / log X) = log (n+1:ℕ) :=
    mul_div_cancel₀ _ (log_pos hX).ne'
  have h₁ := (div_lt_iff₀ hW).mp ht.1
  have h₂ := (le_div_iff₀ hW).mp ht.2
  have hp' := (Nat.mem_primesLE.mp hp).2
  have had := weight_succ n
  rw [ite_eq_left hp'] at had
  rw [← abs_of_pos hW, ← abs_mul, abs_le]
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  obtain ⟨hl',hu'⟩ := abs_le.mp he
  constructor <;> linarith [(logWeight_range hp').2]

theorem weight_integral_cell (hX : 1 < X) (hW : 0 < W) (hw : |W-log X| ≤ 8)
    (hp : n+1 ∈ ⌊X⌋₊.primesLE) (hg : RLip K g) (hk : 0 ≤ K) :
    |logWeight (n+1) * g (log (n+1:ℕ)/log X) -
      W * ∫ t in weightPrefix n / W..weightPrefix (n+1) / W, g t| ≤
      17*K*(weightPrefix (n+1) / W - weightPrefix n / W) := by
  let a := weightPrefix n / W
  let b := weightPrefix (n+1) / W
  let u := log (n+1:ℕ) / log X
  have hp' := (Nat.mem_primesLE.mp hp).2
  have hw' := weight_succ n
  rw [ite_eq_left hp'] at hw'
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith [(logWeight_range hp').1]) hW.le
  have hb : W * (b-a) = logWeight (n+1) := by
    unfold a b
    rw [← sub_div, mul_div_cancel₀ _ hW.ne', hw', add_sub_cancel_left]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 17*K)
    (f := fun t => W * (g u - g t)) (by
      intro t ht
      rw [Set.uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hW]
      calc
        _ ≤ W * (K * |u-t|) := mul_le_mul_of_nonneg_left (by
          simpa [Real.dist_eq] using hg u t) hW.le
        _ = W * |u-t| * K := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (weight_cell hX hW hw hp ht) hk)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hg.cont.intervalIntegrable a b),
    intervalIntegral.integral_const, smul_eq_mul, mul_sub, ← mul_assoc, hb,
    abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

end
end AffineElliott
end

-- AffineElliott.PrimeQuadrature
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X W K B : ℝ} {g : ℝ → ℝ}

theorem prime_integral_prefix (hX : 1 < X) (hW : 0 < W) (hw : |W-log X| ≤ 8)
    (hg : RLip K g) (hk : 0 ≤ K) (n : ℕ) (hn : n ≤ ⌊X⌋₊) :
    |(∑ p ∈ n.primesLE, logWeight p * g (log p / log X)) -
      W * ∫ t in (0:ℝ)..weightPrefix n / W, g t| ≤ 17*K*(weightPrefix n / W) := by
  induction n with
  | zero => simp [weightPrefix]
  | succ n ih =>
    specialize ih (by omega)
    rw [Nat.primesLE_succ]
    split_ifs with hp
    · have hs := weight_integral_cell hX hW hw (Nat.mem_primesLE.mpr ⟨hn,hp⟩) hg hk
      rw [sum_insert (by simp [Nat.mem_primesLE]),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hg.cont.intervalIntegrable 0 (weightPrefix n / W))
          (hg.cont.intervalIntegrable _ _), mul_add, add_comm (logWeight _ * _), add_sub_add_comm]
      exact (abs_add_le _ _).trans ((add_le_add ih hs).trans_eq (by ring))
    · simpa [weight_succ, hp] using ih

theorem prime_quadrature (hX : 1 < X) (hl : 8 < log X) (hg : RLip K g) (hk : 0 ≤ K)
    (hb : ∀ u ∈ unitInterval, |g u| ≤ B) :
    |primeQuadrature X g - log X * ∫ t in (0:ℝ)..1, g t| ≤ 17*K + 8*B := by
  let W := weightPrefix ⌊X⌋₊
  have hw : |W-log X| ≤ 8 := weight_mertens hX.le
  have hw' : 0 < W := by linarith [(abs_le.mp hw).1]
  have hh := prime_integral_prefix hX hw' hw hg hk _ le_rfl
  change |primeQuadrature X g - W * ∫ t in (0:ℝ)..W/W, g t| ≤ 17*K*(W/W) at hh
  rw [div_self hw'.ne', mul_one] at hh
  have hi : |∫ t in (0:ℝ)..1, g t| ≤ B := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1) (C := B) (f := g) (by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact hb t ⟨ht.1.le,ht.2⟩)
  apply (abs_sub_le _ (W * ∫ t in (0:ℝ)..1, g t) _).trans
  apply add_le_add hh
  rw [← sub_mul, abs_mul]
  exact mul_le_mul hw hi (abs_nonneg _) (by norm_num)

theorem prime_discount (hX : 1 < X) (hl : 256 ≤ log X) :
    primeQuadrature X (fun u => 1-u/2) ≤ (7/8) * log X := by
  have hg : RLip 1 (fun u : ℝ => 1-u/2) := by
    intro x y
    rw [Real.dist_eq, one_mul, show 1-x/2-(1-y/2) = (y-x)/2 by ring, abs_div,
      abs_sub_comm y x, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg (x-y)]
  have hb : ∀ u ∈ unitInterval, |1-u/2| ≤ 1 := fun u hu =>
    abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h := (abs_le.mp (prime_quadrature hX (by linarith) hg zero_le_one hb)).2
  have hi : ∫ t in (0:ℝ)..1, 1-t/2 = 3/4 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((show Continuous (fun t : ℝ => t/2) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
    norm_num
  rw [hi] at h
  linarith

theorem pd_quadrature {f : Profile → ℝ} (hX : 1 < X) (hl : 8 < log X) (hk : 0 ≤ K)
    (hf : RLip K f) (h0 : f 0 = 0) :
    |primeQuadrature X (fun u => pdMean (f ∘ stick u)) - log X * pdMean f| ≤ 42*K := by
  have hb (x : Profile) (hx : ‖x‖ ≤ 1) : |f x| ≤ K := by simpa [h0] using hf.ball hk hx
  have hh (u : ℝ) (hu : u ∈ unitInterval) : |pdMean (f ∘ stick u)| ≤ K := by
    have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := uniforms)
      (f := fun ω => f (stick u (pd ω))) (C := K)
      (Eventually.of_forall fun _ => hb _ (stick_norm hu (pd_bound _)))
    simpa [pdMean, Function.comp_def] using h
  rw [pdMean_rec hf.cont.measurable hb]
  exact (prime_quadrature hX hl (hf.pd_stick hk) (by positivity) hh).trans_eq (by ring)

end
end AffineElliott
end

-- AffineElliott.LogDivisors
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def radLog (n : ℕ) := ∑ p ∈ n.primeFactors, log p

def prefixR (X : ℝ) (f : ℕ → ℝ) :=
  (∑ n ∈ Ioc 0 ⌊X⌋₊, f n) / (⌊X⌋₊:ℝ)

variable {X K : ℝ} {n p : ℕ} {f : ℕ → ℝ}

theorem radLog_le (hn : 0 < n) : radLog n ≤ log n := by
  have hp : 0 < ∏ p ∈ n.primeFactors, p :=
    prod_pos (fun _ h => (Nat.mem_primeFactors.mp h).1.pos)
  have h := log_le_log (show (0:ℝ) < ↑(∏ p ∈ n.primeFactors, p) by exact_mod_cast hp)
    (Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))
  rw [Nat.cast_prod, log_prod (by
    intro q hq
    have := (Nat.mem_primeFactors.mp hq).1.pos
    positivity)] at h
  exact h

theorem radLog_split (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 0 N, radLog n * f n =
      ∑ p ∈ N.primesLE, log p * ∑ m ∈ Ioc 0 (N/p), f (p*m) := by
  let F (p m : ℕ) := if p.Prime then log p * f (p*m) else 0
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, F d (n/d) := by
      refine sum_congr rfl fun n _ => ?_
      have h : n.primeFactors = n.divisors.filter Nat.Prime := by
        ext p
        simp only [Nat.mem_primeFactors, Nat.mem_divisors, mem_filter]
        exact and_comm
      rw [radLog, h, sum_mul, sum_filter]
      refine sum_congr rfl fun p hp => ?_
      simp only [F, Nat.mul_div_cancel' (Nat.mem_divisors.mp hp).1]
    _ = _ := by
      rw [hyperbola, Nat.primesLE_eq_filter_Ioc_zero, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p.Prime <;> simp [F,hp,mul_sum]

theorem rounded_weight (X : ℝ) (hp : p.Prime) :
    |logWeight p * ⌊X⌋₊ - log p * ↑(⌊X⌋₊/p)| ≤ log p := by
  have h := Nat.lt_floor_add_one ((⌊X⌋₊:ℝ) / p)
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at h
  have h' : (((⌊X⌋₊ / p):ℕ):ℝ) ≤ ⌊X⌋₊ / (p:ℝ) := Nat.cast_div_le
  have hlog := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_le)
  rw [logWeight, div_mul_eq_mul_div, mul_div_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg hlog, abs_of_nonneg (sub_nonneg.mpr h')]
  exact mul_le_of_le_one_right hlog (by linarith)

theorem theta_crude (N : ℕ) : ∑ p ∈ N.primesLE, log p ≤ 3*(N:ℝ) := by
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) N)
  rw [Chebyshev.theta, Nat.floor_natCast, ← Nat.primesLE_eq_filter_Ioc_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]) (Nat.cast_nonneg _))

theorem radLog_loss (hX : 1 ≤ X) :
    ∑ n ∈ Ioc 0 ⌊X⌋₊, (log X - radLog n) ≤ 11 * (⌊X⌋₊:ℝ) := by
  let N := ⌊X⌋₊
  have h₁ : weightPrefix N * N - (∑ n ∈ Ioc 0 N, radLog n) ≤ 3 * (N:ℝ) := by
    have he := radLog_split N (fun _ => 1)
    simp only [mul_one, sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul] at he
    rw [he, weightPrefix, sum_mul, ← sum_sub_distrib]
    apply le_trans _ (theta_crude _)
    exact sum_le_sum fun p hp => (le_abs_self _).trans (rounded_weight X (Nat.mem_primesLE.mp hp).2)
  have h₂ : log X - weightPrefix N ≤ 8 := by linarith [(abs_le.mp (weight_mertens hX)).1]
  rw [sum_sub_distrib, sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul]
  change N * log X - (∑ n ∈ Ioc 0 N, radLog n) ≤ 11 * (N:ℝ)
  linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) N)]

theorem prefixR_bound (hX : 1 ≤ X) (hf : ∀ n ∈ Ioc 0 ⌊X⌋₊, |f n| ≤ K) :
    |prefixR X f| ≤ K := by
  rw [prefixR, abs_div, Nat.abs_cast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.floor_pos.mpr hX))]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans_eq ?_)
  rw [sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul, mul_comm]

theorem prime_subscale (hX : 1 ≤ X) (hp : p ∈ ⌊X⌋₊.primesLE) :
    1 ≤ X / p ∧ ⌊X/p⌋₊ < ⌊X⌋₊ := by
  obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
  have h' := (Nat.le_floor_iff (zero_le_one.trans hX)).mp h
  rw [Nat.floor_div_natCast]
  exact ⟨(one_le_div (Nat.cast_pos.mpr hp.pos)).mpr h', Nat.div_lt_self
    (Nat.floor_pos.mpr hX) hp.one_lt⟩

theorem subscale_bound (hX : 1 ≤ X) (hp : p ∈ ⌊X⌋₊.primesLE)
    (hf : ∀ n ∈ Ioc 0 ⌊X⌋₊, |f n| ≤ K) :
    |prefixR (X/p) (fun m => f (p*m))| ≤ K := by
  apply prefixR_bound (prime_subscale hX hp).1
  intro m hm
  rw [Nat.floor_div_natCast] at hm
  have h := (Nat.mem_primesLE.mp hp).2.pos
  exact hf _ (mem_Ioc.mpr ⟨Nat.mul_pos h (mem_Ioc.mp hm).1,
    by rw [mul_comm]; exact (Nat.le_div_iff_mul_le h).mp (mem_Ioc.mp hm).2⟩)

end
end AffineElliott
end

-- AffineElliott.PrimeRecursion
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X K : ℝ} {p m : ℕ} {f : ℕ → ℝ}

theorem prefixR_clear (hX : 1 ≤ X) (f : ℕ → ℝ) :
    (⌊X⌋₊:ℝ) * prefixR X f = ∑ n ∈ Ioc 0 ⌊X⌋₊, f n :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.floor_pos.mpr hX)).ne'

theorem radLog_error (hX : 1 ≤ X) (hk : 0 ≤ K) (hf : ∀ n ∈ Ioc 0 ⌊X⌋₊, |f n| ≤ K) :
    |(⌊X⌋₊:ℝ) * (log X * prefixR X f) - ∑ n ∈ Ioc 0 ⌊X⌋₊, radLog n * f n| ≤
      11 * (⌊X⌋₊:ℝ) * K := by
  rw [mul_left_comm, prefixR_clear hX, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (radLog_loss hX) hk))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hu,hv⟩ := mem_Ioc.mp hn
  have h : 0 ≤ log X - radLog n := sub_nonneg.mpr
    ((radLog_le hu).trans (log_le_log (by positivity)
      ((Nat.le_floor_iff (zero_le_one.trans hX)).mp hv)))
  rw [← sub_mul, abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hf n hn) h

theorem prime_round_error (hX : 1 ≤ X) (hk : 0 ≤ K) (hf : ∀ n ∈ Ioc 0 ⌊X⌋₊, |f n| ≤ K) :
    |(⌊X⌋₊:ℝ) * (∑ p ∈ ⌊X⌋₊.primesLE, logWeight p * prefixR (X/p) (fun m => f (p*m))) -
      ∑ n ∈ Ioc 0 ⌊X⌋₊, radLog n * f n| ≤ 3 * (⌊X⌋₊:ℝ) * K := by
  rw [radLog_split, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (theta_crude _) hk))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  have h := prefixR_clear (prime_subscale hX hp).1 (fun m => f (p*m))
  rw [Nat.floor_div_natCast] at h
  rw [← h, ← mul_assoc, mul_comm (⌊X⌋₊:ℝ), ← mul_assoc, ← sub_mul, abs_mul]
  exact mul_le_mul (rounded_weight X (Nat.mem_primesLE.mp hp).2) (subscale_bound hX hp hf)
    (abs_nonneg _) (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))

theorem weighted_prime_step (hX : 1 ≤ X) (hk : 0 ≤ K) (hf : ∀ n ∈ Ioc 0 ⌊X⌋₊, |f n| ≤ K) :
    |log X * prefixR X f -
      ∑ p ∈ ⌊X⌋₊.primesLE, logWeight p * prefixR (X/p) (fun m => f (p*m))| ≤ 14*K := by
  have h : (0:ℝ) < ⌊X⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hX)
  apply le_of_mul_le_mul_left _ h
  rw [← abs_of_pos h, ← abs_mul, mul_sub]
  apply (abs_sub_le _ (∑ n ∈ Ioc 0 ⌊X⌋₊, radLog n * f n) _).trans
  rw [abs_sub_comm (∑ n ∈ Ioc 0 ⌊X⌋₊, radLog n * f n), abs_of_pos h]
  exact (add_le_add (radLog_error hX hk hf) (prime_round_error hX hk hf)).trans_eq (by ring)

theorem primeProfile_break (hX : 1 < X) (hp : p ∈ ⌊X⌋₊.primesLE) (hm : m ∈ Ioc 0 ⌊X/p⌋₊) :
    primeProfile X (p*m) = stick (log p / log X) (primeProfile (X/p) m) := by
  have h₁ := (Nat.mem_primesLE.mp hp).2
  have h₂ := (prime_subscale hX.le hp).1
  rw [primeProfile_mul hX.le h₁ (mem_Ioc.mp hm).1, stick]
  rcases h₂.eq_or_lt with h|h
  · rw [← h, Nat.floor_one] at hm
    have hm' : m = 1 := by simp at hm; omega
    simp [hm']
  · have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr h₁.pos
    have e : log (X/p) / log X = 1 - log p / log X := by
      rw [log_div (by linarith) hp'.ne', sub_div, div_self (log_pos hX).ne']
    rw [primeProfile_rescale h X, e]

def listMean (X : ℝ) (F : Profile → ℝ) := prefixR X (fun n => F (primeProfile X n))

theorem listMean_bound (hX : 1 < X) {F : Profile → ℝ} (hf : RLip K F) (hk : 0 ≤ K)
    (h0 : F 0 = 0) : |listMean X F| ≤ K := by
  apply prefixR_bound hX.le
  intro n hn
  obtain ⟨h,h'⟩ := mem_Ioc.mp hn
  simpa [h0] using hf.ball hk (primeProfile_small hX h
    ((Nat.le_floor_iff (by linarith : 0 ≤ X)).mp h'))

theorem listMean_rec (hX : 1 < X) {F : Profile → ℝ} (hf : RLip K F) (hk : 0 ≤ K)
    (h0 : F 0 = 0) :
    |log X * listMean X F - ∑ p ∈ ⌊X⌋₊.primesLE,
      logWeight p * listMean (X/p) (F ∘ stick (log p/log X))| ≤ 14*K := by
  have h := weighted_prime_step (f := fun n => F (primeProfile X n)) hX.le hk (by
    intro n hn
    obtain ⟨h,h'⟩ := mem_Ioc.mp hn
    simpa [h0] using hf.ball hk (primeProfile_small hX h
      ((Nat.le_floor_iff (by linarith : 0 ≤ X)).mp h')))
  unfold listMean
  convert h using 3
  refine sum_congr rfl fun p hp => congrArg (logWeight p * ·) ?_
  unfold prefixR
  refine congrArg (· / (⌊X/p⌋₊:ℝ)) (sum_congr rfl fun m hm => ?_)
  exact congrArg F (primeProfile_break hX hp hm).symm

end
end AffineElliott
end

-- AffineElliott.PrimeDiscount
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory

def listRate (X : ℝ) := √(1+log X)

def ListApprox (X : ℝ) : Prop := ∀ {K : ℝ} {f : Profile → ℝ},
  0 ≤ K → RLip K f → listRate X * |listMean X f - pdMean f| ≤ 64*K

variable {X K : ℝ} {p : ℕ} {f : Profile → ℝ}

theorem listRate_pos (hX : 1 ≤ X) : 0 < listRate X :=
  sqrt_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hX))

theorem listRate_discount (hX : 1 < X) (hp : p ∈ ⌊X⌋₊.primesLE) :
    listRate X * (1-log p/log X) ≤ (1-log p/log X/2)*listRate (X/p) := by
  let r := 1 - log p/log X
  have hu := primeHeight hX hp
  have hr : 0 ≤ r := sub_nonneg.mpr hu.2
  have hr' : r ≤ 1 := sub_le_self _ hu.1
  have hs : √r ≤ 1-log p/log X/2 := by
    rw [sqrt_le_iff]
    exact ⟨by linarith [hu.2], by unfold r; nlinarith [sq_nonneg (log p/log X)]⟩
  have h : listRate X * √r ≤ listRate (X/p) := by
    have h₁ := (Nat.mem_primesLE.mp hp).2.pos
    have h₂ := log_pos hX
    unfold listRate
    rw [← sqrt_mul (by linarith : 0 ≤ 1+log X)]
    apply sqrt_le_sqrt
    rw [log_div (by linarith) (by positivity)]
    have he : log X*r = log X - log p := by
      unfold r
      rw [mul_sub, mul_one, mul_div_cancel₀ _ h₂.ne']
    linarith
  calc
    _ = √r * (listRate X * √r) := by rw [mul_left_comm, mul_self_sqrt hr]
    _ ≤ _ := mul_le_mul hs h (by unfold listRate; positivity) (by linarith [hu.2])

theorem list_discount_site (hX : 1 < X) (hp : p ∈ ⌊X⌋₊.primesLE)
    (hi : ListApprox (X/p)) (hk : 0 ≤ K) (hf : RLip K f) :
    listRate X * |listMean (X/p) (f ∘ stick (log p/log X)) -
      pdMean (f ∘ stick (log p/log X))| ≤ 64*K*(1-log p/log X/2) := by
  have hu := primeHeight hX hp
  have h := hi (mul_nonneg hk (sub_nonneg.mpr hu.2)) (hf.stick_comp hk hu.2)
  apply le_of_mul_le_mul_left _ (listRate_pos (prime_subscale hX.le hp).1)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h (listRate_pos hX.le).le).trans
  have ht := mul_le_mul_of_nonneg_left (listRate_discount hX hp)
    (show 0 ≤ 64*K by positivity)
  linarith

theorem list_discount_total (hX : 1 < X) (hl : 256 ≤ log X)
    (hi : ∀ p ∈ ⌊X⌋₊.primesLE, ListApprox (X/p)) (hk : 0 ≤ K) (hf : RLip K f) :
    listRate X * |(∑ p ∈ ⌊X⌋₊.primesLE, logWeight p * listMean (X/p) (f ∘ stick (log p/log X))) -
      primeQuadrature X (fun u => pdMean (f ∘ stick u))| ≤ 64*K*((7/8)*log X) := by
  rw [primeQuadrature, ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (listRate_pos hX.le).le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (prime_discount hX hl) (by positivity)))
  rw [primeQuadrature, mul_sum, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hw := (logWeight_range (Nat.mem_primesLE.mp hp).2).1
  rw [← mul_sub, abs_mul, abs_of_nonneg hw, mul_left_comm, mul_left_comm (64*K)]
  exact mul_le_mul_of_nonneg_left (list_discount_site hX hp (hi p hp) hk hf) hw

theorem list_center (hX : 1 ≤ X) (hk : 0 ≤ K) (hf : RLip K f) :
    listMean X (fun x => f x - f 0) - pdMean (fun x => f x - f 0) =
      listMean X f - pdMean f := by
  have h : (⌊X⌋₊:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.floor_pos.mpr hX)).ne'
  simp only [listMean, prefixR, pdMean, sum_sub_distrib, sum_const, Nat.card_Ioc,
    tsub_zero, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ h,
    integral_sub (hf.integrable_pd hk) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_sub_sub_cancel_right]

theorem list_short (hX : 1 ≤ X) (hl : log X < 256) (hk : 0 ≤ K) (hf : RLip K f)
    (h0 : f 0 = 0) : listRate X * |listMean X f - pdMean f| ≤ 64*K := by
  have hr : listRate X ≤ 32 := (sqrt_le_left (by norm_num : (0:ℝ) ≤ 32)).mpr (by linarith)
  have hu : |listMean X f| ≤ K := by
    rcases hX.eq_or_lt with rfl|h
    · simpa [listMean, prefixR, primeProfile, h0] using hk
    exact listMean_bound h hf hk h0
  have hb := (abs_sub _ _).trans (add_le_add hu (hf.pd_bound hk h0))
  exact (mul_le_mul hr hb (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end
end AffineElliott
end
