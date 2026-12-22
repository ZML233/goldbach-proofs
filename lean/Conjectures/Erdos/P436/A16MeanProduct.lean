import Mathlib
import Conjectures.Erdos.P436.A15MixedArrays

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

-- AffineElliott.MeanProduct
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M R S : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {F G : Fin k → ℕ → ℂ}

theorem finiteMean_mul (ha : Forms a b) (hM : 0 < M)
    (hR : 0 < R) (hS : 0 < S) (hc : (M*R).Coprime S)
    (hw : Weight M w) (hF : ∀ j, BasedOn R (F j)) (hG : ∀ j, BasedOn S (G j))
    (hFG : ∀ j, BasedOn (R*S) (fun n => F j n * G j n)) :
    finiteMean a b M (R*S) w (fun j n => F j n * G j n) =
      finiteMean a b M R w F * finiteMean a b 1 S (fun _ => 1) G := by
  have hf := finiteMean_limit ha hM hR hw hF
  have hg := finiteMean_limit ha one_pos hS (Weight.unit 1) hG
  have h := finiteMean_limit ha hM (Nat.mul_pos hR hS) hw hFG
  have ht := ((hf.mul hg).sub h).norm
  have h₀ := (capCost_zero a b).const_mul 3
  rw [mul_zero] at h₀
  symm
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto ht h₀
  refine Eventually.of_forall fun J => ?_
  let N := capPeriod M (R*S) J * formSize a b
  have hN : formSize a b ≤ N := Nat.le_mul_of_pos_left _
    (capPeriod_pos hM (Nat.mul_pos hR hS) _)
  have hd : capPeriod M R J * capPeriod 1 S J ∣ N := by
    have he : capPeriod M R J * capPeriod 1 S J = capPeriod M (R*S) J := by
      simp [capPeriod,mul_pow,mul_assoc]
    rw [he]
    exact dvd_mul_right _ _
  have hu := independent_cost ha hM hR hS hc hw hF hG J hN hd
  have hv := block_sample ha hM (Nat.mul_pos hR hS) hw hFG J hN (dvd_mul_right _ _)
  rw [norm_sub_rev] at hv
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hu hv).trans_eq (by ring))

theorem finiteMean_change (ha : Forms a b) (hM : 0 < M)
    (hR : 0 < R) (hS : 0 < S)
    (hw : Weight M w) (hF : ∀ j, BasedOn R (F j)) (hG : ∀ j, BasedOn S (G j))
    (he : ∀ j n, 0 < n → F j n = G j n) :
    finiteMean a b M R w F = finiteMean a b M S w G := by
  have ht := ((finiteMean_limit ha hM hR hw hF).sub (finiteMean_limit ha hM hS hw hG)).norm
  have h₀ := (capCost_zero a b).const_mul 2
  rw [mul_zero] at h₀
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto ht h₀
  refine Eventually.of_forall fun J => ?_
  let N := capPeriod M R J * capPeriod M S J * formSize a b
  have hN : formSize a b ≤ N := Nat.le_mul_of_pos_left _
    (Nat.mul_pos (capPeriod_pos hM hR _) (capPeriod_pos hM hS _))
  have h₁ := block_sample ha hM hR hw hF J hN (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h₂ := block_sample ha hM hS hw hG J hN (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hn : dyadicAverage a b N w F = dyadicAverage a b N w G := by
    have hfg : (fun j => positivePart (F j)) = (fun j => positivePart (G j)) := by
      funext j n
      simp only [positivePart]
      split
      · rfl
      · exact he j n (by omega)
    rw [dyadicAverage,dyadicAverage,hfg]
  rw [hn] at h₁
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end
end AffineElliott
end

-- AffineElliott.PrimePacket
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M Q p : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {u : ℂ}
    {f g : ℕ → ℂ} {w : ℕ → ℂ} {F Z : Fin k → ℕ → ℂ} {S : Finset ℕ}

def valuationPhase (p : ℕ) (u : ℂ) (n : ℕ) := u^(n.factorization p)

def packet (S : Finset ℕ) (z : ℕ → ℂ) (n : ℕ) :=
  ∏ p ∈ S, valuationPhase p (z p) n

def modulus (Q : ℕ) (S : Finset ℕ) := Q * ∏ p ∈ S, p

theorem valuation_phase (p : ℕ) (hu : ‖u‖ = 1) : Phase (valuationPhase p u) := by
  have e (n : ℕ) : ‖valuationPhase p u n‖ = 1 := by simp [valuationPhase,hu]
  refine ⟨⟨by simp [valuationPhase],fun n _ => (e n).le,fun n m hn hm => ?_⟩,fun n _ => e n⟩
  simp [valuationPhase,Nat.factorization_mul hn.ne' hm.ne',pow_add]

theorem valuation_based (p : ℕ) (hu : ‖u‖ = 1) : BasedOn p (valuationPhase p u) := by
  refine ⟨valuation_phase _ hu,1,one_pos,one_dvd _,1,?_⟩
  intro r hr h
  have he : r.factorization p = 0 := by
    rw [hr.factorization]
    have hh : r ≠ p := by rintro rfl; exact h (dvd_refl _)
    simp [Ne.symm hh]
  rw [valuationPhase,he,pow_zero,Subsingleton.elim (r:ZMod 1) 1,map_one]

theorem packet_prime (S : Finset ℕ) (z : ℕ → ℂ) (hp : p.Prime) :
    packet S z p = if p ∈ S then z p else 1 := by
  have e (r : ℕ) (h : r ≠ p) : valuationPhase r (z r) p = 1 := by
    simp [valuationPhase,hp.factorization,h]
  by_cases h : p ∈ S
  · rw [packet,prod_eq_single_of_mem p h (fun r _ => e r),valuationPhase,hp.factorization_self,
      pow_one,ite_eq_left h]
  rw [ite_eq_right h,packet]
  exact prod_eq_one fun r hr => e r (by rintro rfl; contradiction)

theorem packet_phase {z : ℕ → ℂ} (hz : ∀ p ∈ S, ‖z p‖ = 1) : Phase (packet S z) := by
  have h (n : ℕ) (hn : 0 < n) : ‖packet S z n‖ = 1 := by
    rw [packet,norm_prod]
    exact prod_eq_one fun p hp => (valuation_phase _ (hz p hp)).2 n hn
  refine ⟨⟨?_,fun n hn => (h n hn).le,fun n m hn hm => ?_⟩,h⟩
  · exact prod_eq_one fun p hp => (valuation_phase _ (hz p hp)).1.1
  rw [packet,packet,packet,← prod_mul_distrib]
  exact prod_congr rfl fun p hp => (valuation_phase _ (hz p hp)).1.2.2 n m hn hm

theorem extend_packet (hf : BasedOn Q f) (hg : ∀ p ∈ S, ‖g p‖ = 1) :
    BasedOn (modulus Q S) (fun n => f n * packet S g n) := by
  obtain ⟨h,q,hq,hd,χ,he⟩ := hf
  refine ⟨h.mul (packet_phase hg),q,hq,dvd_mul_of_dvd_left hd _,χ,?_⟩
  intro p hp h
  have hm : p ∉ S := fun e => h (dvd_mul_of_dvd_right (dvd_prod_of_mem id e) _)
  simp only [packet_prime S g hp,ite_eq_right hm,mul_one]
  exact he _ hp (fun k => h (dvd_mul_of_dvd_left k _))

theorem modulus_pos (hQ : 0 < Q) (hs : ∀ p ∈ S, p.Prime) : 0 < modulus Q S :=
  Nat.mul_pos hQ (prod_pos fun p hp => (hs p hp).pos)

theorem modulus_coprime (h : ∀ r ∈ S, r.Prime) (hp : p.Prime) (he : ¬p ∣ M*Q)
    (hn : p ∉ S) : (M*modulus Q S).Coprime p := by
  rw [modulus,← mul_assoc]
  apply Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.mpr he).symm
  exact Nat.coprime_prod_left_iff.mpr fun r hr =>
    (Nat.coprime_primes (h r hr) hp).mpr (by rintro rfl; contradiction)

def primeMean (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ) (Z : Fin k → ℕ → ℂ) :=
  finiteMean a b 1 p (fun _ => 1) (fun j => valuationPhase p (Z j p))

theorem finiteMean_packet (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q)
    (hw : Weight M w) (hF : ∀ j, BasedOn Q (F j))
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ M*Q) (hz : ∀ j, ∀ p ∈ S, ‖Z j p‖ = 1) :
    finiteMean a b M (modulus Q S) w (fun j n => F j n * packet S (Z j) n) =
      finiteMean a b M Q w F * ∏ p ∈ S, primeMean a b p Z := by
  induction S using Finset.induction_on with
  | empty => simp [modulus,packet]
  | @insert p S hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have h (r) (hr : r ∈ S) := hs r (mem_insert_of_mem hr)
    have h' (j) (r) (hr : r ∈ S) := hz j r (mem_insert_of_mem hr)
    have hu (j) := hz j p (mem_insert_self _ _)
    have ht : modulus Q (insert p S) = modulus Q S * p := by rw [modulus,modulus,prod_insert hn]; ring
    have eg (j) (n) : F j n * packet (insert p S) (Z j) n =
        F j n * packet S (Z j) n * valuationPhase p (Z j p) n := by
      rw [packet,packet,prod_insert hn]; ring
    have hfg (j) := extend_packet (hF j) (hz j)
    simp_rw [ht,eg] at hfg ⊢
    rw [finiteMean_mul ha hM (modulus_pos hQ (fun r hr => (h r hr).1)) hp.1.pos
      (modulus_coprime (fun r hr => (h r hr).1) hp.1 hp.2 hn) hw
      (fun j => extend_packet (hF j) (h' j)) (fun j => valuation_based p (hu j)) hfg,
      ih h h',prod_insert hn]
    unfold primeMean
    ring

end
end AffineElliott
end

-- AffineElliott.FirstDigit
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k p n : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {Z : Fin k → ℕ → ℂ} {u : ℂ}

def digit (p : ℕ) (u : ℂ) (n : ℕ) := if p ∣ n then u else 1

theorem digit_weight (p : ℕ) (hu : ‖u‖ = 1) : Weight p (digit p u) := by
  constructor
  · intro n
    simp [digit]
  intro n
  unfold digit
  split <;> simp [hu]

theorem valuation_digit (hp : p.Prime) (hn : 0 < n) (he : ¬p^2 ∣ n) (u : ℂ) :
    valuationPhase p u n = digit p u n := by
  rw [hp.pow_dvd_iff_le_factorization hn.ne'] at he
  rw [valuationPhase,digit]
  split
  · rename_i hd
    have h := hp.factorization_pos_of_dvd hn.ne' hd
    rw [show n.factorization p = 1 by omega,pow_one]
  · rename_i hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]

theorem digit_loss (hp : p.Prime) (hu : ‖u‖ = 1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖digit p u n - positivePart (valuationPhase p u) n‖ ≤
      2 * (N:ℝ)/(p:ℝ)^2 := by
  have h := multiples_sum N (pow_pos hp.pos 2)
  rw [Nat.cast_pow] at h
  rw [mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn' := (mem_Ioc.mp hn).1
  rw [positivePart,ite_eq_right hn'.ne']
  split
  · exact (norm_sub_le _ _).trans ((add_le_add ((digit_weight p hu).2 n)
      ((valuation_phase p hu).2 _ hn').le).trans_eq (by norm_num))
  · rename_i he
    rw [valuation_digit hp hn' he,sub_self,norm_zero,mul_zero]

def digitMean (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ) (Z : Fin k → ℕ → ℂ) :=
  cycle p (periodicProduct p a b (fun _ => 1) (fun j => digit p (Z j p)))

theorem digit_sample (ha : Forms a b) (hp : p.Prime)
    (hz : ∀ j, ‖Z j p‖ = 1) {N : ℕ} (hN : formSize a b ≤ N) (hd : p ∣ N) :
    ‖digitMean a b p Z - dyadicAverage a b N (fun _ => 1)
      (fun j => valuationPhase p (Z j p))‖ ≤ (2*k*formSize a b)/(p:ℝ)^2 := by
  let F := fun j => digit p (Z j p)
  let w : ℕ → ℂ := fun _ => 1
  have h₀ := (formSize_pos a b).trans_le hN
  have hN' : (0:ℝ) < N := by positivity
  have h := lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N)
  have he : digitMean a b p Z = joint a b F w (Ico N (N+N)) / N := by
    rw [← periodicProduct_joint hp.pos (fun j => (digit_weight p (hz j)).1) w
      (fun n hn j => (mem_Ioc.mp (h n hn j)).1)]
    rw [cycle_Ico (product_periodic (Weight.unit p).1 (fun j => (digit_weight p (hz j)).1) a b)
      hp.pos N hd,mul_div_cancel_left₀ _ (by exact_mod_cast h₀.ne')]
    rfl
  rw [he,dyadicAverage,← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ hN']
  rw [← Nat.cast_mul,Nat.floor_natCast] at h
  apply (joint_change ha (Weight.unit 1) h (F:=F)
    (fun j n _ => (digit_weight p (hz j)).2 n) (fun j n hn => by
      rw [positivePart,ite_eq_right hn.ne']; exact (valuation_phase p (hz j)).1.2.1 n hn)).trans
  refine (sum_le_sum (fun j _ => digit_loss hp (hz j) (formSize a b*N))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  ring

theorem digit_error (ha : Forms a b) (hp : p.Prime) (hz : ∀ j, ‖Z j p‖ = 1) :
    ‖primeMean a b p Z - digitMean a b p Z‖ ≤ (2*k*formSize a b)/(p:ℝ)^2 := by
  have hf (j) := valuation_based p (hz j)
  have ht := ((finiteMean_limit ha one_pos hp.pos (Weight.unit 1) hf).sub
    (tendsto_const_nhds (x:=digitMean a b p Z))).norm
  have hu := (capCost_zero a b).add (tendsto_const_nhds (x:=(2*k*formSize a b)/(p:ℝ)^2))
  rw [zero_add] at hu
  apply le_of_tendsto_of_tendsto ht hu
  refine Eventually.of_forall fun J => ?_
  let N := capPeriod 1 p J * formSize a b
  have hN : formSize a b ≤ N := Nat.le_mul_of_pos_left _ (capPeriod_pos one_pos hp.pos _)
  have h₁ := block_sample ha one_pos hp.pos (Weight.unit 1) hf J hN (dvd_mul_right _ _)
  have hd : p ∣ N := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self p (by omega : J+3 ≠ 0)) 1) _
  have h₂ := digit_sample ha hp hz hN hd
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

end
end AffineElliott
end

-- AffineElliott.PacketLaw
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {S : Finset ℕ}
    {Z : Fin k → ℕ → ℂ} {y z : ℝ} {n : ℕ}

theorem one_based (q : ℕ) : BasedOn q (fun _ => 1) :=
  ⟨unit_phase,1,one_pos,one_dvd _,1,fun p _ _ => by rw [Subsingleton.elim (p:ZMod 1) 1,map_one]⟩

theorem trivial_average (ha : Forms a b) :
    finiteMean a b 1 1 (fun _ => 1) (fun _ _ => 1) = 1 := by
  apply tendsto_nhds_unique (finiteMean_limit ha one_pos one_pos (Weight.unit 1)
    (fun _ => one_based 1))
  simp [blockAverage,cycle,capPeriod,periodicProduct,onForm,capWeight,periodicLift]

theorem packet_residue (ha : Forms a b) (hs : ∀ p ∈ S, p.Prime)
    (hz : ∀ j, ∀ p ∈ S, ‖Z j p‖ = 1) :
    ResidueMean a b (fun _ => 1) (fun j => packet S (Z j))
      (∏ p ∈ S, primeMean a b p Z) := by
  have he := finiteMean_packet ha one_pos one_pos (Weight.unit 1)
    (fun _ => one_based 1) (fun p hp => ⟨hs p hp,by simp [(hs p hp).ne_one]⟩) hz
  have hh := finiteMean_residue ha one_pos (modulus_pos one_pos hs) (Weight.unit 1)
    (fun j => extend_packet (one_based 1) (hz j))
  rw [he,trivial_average ha,one_mul] at hh
  simpa only [one_mul] using hh

def roughWave (y t : ℝ) := positivePart (fun n => arch t (rough y n))

def smoothPacket (y t : ℝ) := packet (primes y) (arch (-t))

def waveProduct (a : Fin k → ℕ) (b : Fin k → ℤ) (y : ℝ) (t : Fin k → ℝ) :=
  ∏ p ∈ primes y, primeMean a b p (fun i => arch (-t i))

theorem arch_neg (t : ℝ) (n : ℕ) : arch (-t) n = conj (arch t n) := by
  simp only [arch,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    neg_mul,Complex.ofReal_neg,mul_neg]

theorem roughWave_bound (y t : ℝ) (n : ℕ) : ‖roughWave y t n‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with h|h
  · simp [roughWave,positivePart,h]
  rw [roughWave,positivePart,ite_eq_right h.ne',(arch_phase t).2 _ (parts_pos _ h).2]

theorem smoothPacket_phase (y t : ℝ) : Phase (smoothPacket y t) :=
  packet_phase fun _ hp => (arch_phase _).2 _ (mem_filter.mp hp).2.pos

theorem smoothPacket_eq (hy : 0 ≤ y) (t : ℝ) (hn : 0 < n) :
    smoothPacket y t n = arch (-t) (smooth y n) := by
  apply (smoothPacket_phase y t).1.agree (low_phase y (arch_phase (-t))).1 hn
  intro p hp
  have h := (Nat.mem_primeFactors.mp hp).1
  rw [smoothPacket,packet_prime _ _ h,low_prime (arch_phase _) _ h]
  simp only [primes_mem hy,h,true_and]

theorem roughWave_factor (hy : 0 ≤ y) (t : ℝ) (hn : 0 < n) :
    roughWave y t n = smoothPacket y t n * arch t n := by
  obtain ⟨hu,hv⟩ := parts_pos y hn
  have h := (arch_phase t).1.2.2 _ _ hu hv
  rw [parts_mul _ hn] at h
  rw [roughWave,positivePart,ite_eq_right hn.ne',smoothPacket_eq hy _ hn,arch_neg,h,
    ← mul_assoc,mul_comm (conj _),(arch_phase t).cancel hu,one_mul]

theorem smoothPacket_match (hy : 0 ≤ y) (hyz : y ≤ z) (t : ℝ) :
    MatchesAbove (1:DirichletCharacter ℂ 1) (smoothPacket y t) z := by
  have hf := smoothPacket_phase y t
  refine ⟨hf.1.disk,fun p hp he l => ?_⟩
  have hn : p ∉ primes y := fun h => he.not_ge (((primes_mem hy).mp h).2.trans hyz)
  rw [hf.1.pow hp.pos,smoothPacket,packet_prime _ _ hp,ite_eq_right hn,one_pow,
    Subsingleton.elim ((↑(p^l : ℕ)):ZMod 1) 1,map_one]

theorem waveProduct_residue (ha : Forms a b) (y : ℝ) (t : Fin k → ℝ) :
    ResidueMean a b (fun _ => 1) (fun j => smoothPacket y (t j)) (waveProduct a b y t) :=
  packet_residue ha (fun _ hp => (mem_filter.mp hp).2)
    (fun _ _ hp => (arch_phase _).2 _ (mem_filter.mp hp).2.pos)

theorem waveProduct_bound (ha : Forms a b) (y : ℝ) (t : Fin k → ℝ) :
    ‖waveProduct a b y t‖ ≤ 1 := by
  rw [waveProduct,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ hp =>
    finiteMean_bound ha one_pos (mem_filter.mp hp).2.pos (Weight.unit 1)
      (fun _ => valuation_based _ ((arch_phase _).2 _ (mem_filter.mp hp).2.pos))

end
end AffineElliott
end

-- AffineElliott.ResidueRoots
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M p : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

def SimpleRoots (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ) :=
  ∃ r : Fin k → ZMod p, Function.Injective r ∧
    ∀ i n, p ∣ residueArg p (a i) (b i) n ↔ r i = (n:ZMod p)

theorem roots_of_cross (hp : p.Prime) (hs : ∀ j, ¬p ∣ a j)
    (hc : ∀ i j, i ≠ j → ¬(p:ℤ) ∣ (a i:ℤ)*b j - (a j:ℤ)*b i) :
    SimpleRoots a b p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h₀ (i) : (a i : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (hs i)
  refine ⟨fun i => -(b i:ZMod p)/(a i:ZMod p),?_,?_⟩
  · intro i j h
    by_contra e
    have h' := (div_eq_div_iff (h₀ i) (h₀ j)).mp h
    apply hc i j e
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination h'
  · intro i n
    rw [← ZMod.natCast_eq_zero_iff,residue_cast hp.pos,div_eq_iff (h₀ i),mul_comm (n:ZMod p),
      neg_eq_iff_add_eq_zero,add_comm]

theorem roots_eventually (ha : Forms a b) :
    ∀ᶠ p : ℕ in atTop, p.Prime → SimpleRoots a b p := by
  have hl : ∀ᶠ p : ℕ in atTop, ∀ j, a j < p :=
    eventually_all.mpr fun j => eventually_gt_atTop _
  have hc : ∀ᶠ p : ℕ in atTop, ∀ i j, ((a i:ℤ)*b j - (a j:ℤ)*b i).natAbs < p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [hl,hc] with p he hk hp
  refine roots_of_cross hp (fun j => Nat.not_dvd_of_pos_of_lt (ha.2.1 j) (he j)) ?_
  intro i j h hd
  have e : p ∣ ((a i:ℤ)*b j-(a j:ℤ)*b i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (sub_ne_zero.mpr (ha.cross h))) (hk i j) e

theorem roots_outside (ha : Forms a b) (hM : 0 < M) :
    ∃ B : ℕ, 0 < B ∧ M ∣ B ∧ ∀ p : ℕ, p.Prime → ¬p ∣ B → SimpleRoots a b p := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (roots_eventually ha)
  refine ⟨M*L.factorial,Nat.mul_pos hM (Nat.factorial_pos _),dvd_mul_right _ _,?_⟩
  intro p hp h
  exact hL p (le_of_not_gt fun e => h (dvd_mul_of_dvd_right (hp.dvd_factorial.mpr e.le) _)) hp

theorem root_product {ι : Type*} [DecidableEq ι] {r : Fin k → ι}
    (hr : Function.Injective r) (v : Fin k → ℂ) (n : ι) :
    (∏ i, if r i = n then v i else 1) = 1 + ∑ i, if r i = n then v i - 1 else 0 := by
  by_cases h : ∃ i, r i = n
  · obtain ⟨j,rfl⟩ := h
    rw [prod_eq_single_of_mem j (mem_univ _) (fun i _ hi =>
      ite_eq_right (hr.ne hi)),sum_eq_single_of_mem j (mem_univ _) (fun i _ hi =>
        ite_eq_right (hr.ne hi))]
    simp
  push Not at h
  simp [h]

theorem digit_formula (hp : p.Prime) (hr : SimpleRoots a b p) (Z : Fin k → ℕ → ℂ) :
    digitMean a b p Z = 1 + (∑ j, (Z j p - 1)) / p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r,hr,he⟩ := hr
  have h (n : ℕ) : periodicProduct p a b (fun _ => 1) (fun j => digit p (Z j p)) n =
      1 + ∑ j, if r j = (n:ZMod p) then Z j p - 1 else 0 := by
    simp only [periodicProduct,one_mul,onForm,digit,he]
    exact root_product hr (fun j => Z j p) (n:ZMod p)
  rw [digitMean,cycle,← sum_zmod]
  simp only [h,ZMod.natCast_zmod_val,sum_add_distrib,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,mul_one]
  rw [sum_comm]
  simp [add_div,hp.ne_zero]

end
end AffineElliott
end

-- AffineElliott.PrimeLoss
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k p : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {Z : Fin k → ℕ → ℂ}
    {S : Finset ℕ} {δ : ℝ}

theorem norm_one_add_quadratic (u : ℂ) : ‖1+u‖ ≤ 1 + u.re + ‖u‖^2/2 := by
  have h : ‖1+u‖^2 = 1 + 2*u.re + ‖u‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,
      Complex.add_im,Complex.one_im]
    ring
  linarith [sq_nonneg (‖1+u‖-1)]

theorem norm_sum_defect {u : Fin k → ℂ} (hu : ∀ i, ‖u i‖ = 1) :
    ‖∑ i, (u i - 1)‖ ≤ 2*k := by
  apply (norm_sum_le _ _).trans
  exact (sum_le_card_nsmul _ _ 2 (fun i _ =>
    (norm_sub_le _ _).trans (by rw [hu i,norm_one]; norm_num))).trans_eq (by simp [mul_comm])

theorem digit_norm (hp : p.Prime) (hr : SimpleRoots a b p)
    (hz : ∀ j, ‖Z j p‖ = 1) (j : Fin k) :
    ‖digitMean a b p Z‖ ≤ 1 - (1-(Z j p).re)/p + 2*(k:ℝ)^2/(p:ℝ)^2 := by
  have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hl (i) : 0 ≤ 1-(Z i p).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hz i))
  have h : (∑ i, ((Z i p).re - 1)) ≤ (Z j p).re - 1 := by
    have hv := single_le_sum (f:=fun i => 1-(Z i p).re) (fun i _ => hl i) (mem_univ j)
    rw [sum_sub_distrib] at hv ⊢
    linarith
  rw [digit_formula hp hr]
  apply (norm_one_add_quadratic _).trans
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp₀]
  simp only [Complex.sub_re,Complex.one_re]
  refine add_le_add ?_ ?_
  · rw [sub_eq_add_neg,← neg_div,neg_sub]
    exact add_le_add_right (div_le_div_of_nonneg_right h hp₀.le) _
  · calc
      _ ≤ (2*k/(p:ℝ))^2/2 := by
        gcongr
        exact norm_sum_defect (u:=fun i => Z i p) hz
      _ = _ := by ring

def lossConstant (a : Fin k → ℕ) (b : Fin k → ℤ) : ℝ :=
  2*(k:ℝ)^2 + 2*k*formSize a b

theorem prime_exp (ha : Forms a b) (hp : p.Prime) (hr : SimpleRoots a b p)
    (hz : ∀ j, ‖Z j p‖ = 1) (j : Fin k) :
    ‖primeMean a b p Z‖ ≤ exp (lossConstant a b * (1/(p:ℝ)^2) - (1-(Z j p).re)/p) := by
  apply le_trans _ (add_one_le_exp _)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (digit_error ha hp hz)
    (digit_norm hp hr hz j)).trans_eq ?_)
  unfold lossConstant
  ring

theorem good_product (ha : Forms a b) (hs : ∀ p ∈ S, p.Prime ∧ SimpleRoots a b p)
    (hz : ∀ j, ∀ p ∈ S, ‖Z j p‖ = 1) (j : Fin k) :
    ‖∏ p ∈ S, primeMean a b p Z‖ ≤
    exp (lossConstant a b - ∑ p ∈ S, (1-(Z j p).re)/p) := by
  have h := square_reciprocal_tail one_pos (P:=S) (fun p hp => (hs p hp).1.one_lt)
  have h₁ : 0 ≤ lossConstant a b := by unfold lossConstant; positivity
  rw [norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun p hp => prime_exp ha (hs p hp).1 (hs p hp).2 (fun l => hz l p hp) j)).trans ?_
  rw [← exp_sum,exp_le_exp,sum_sub_distrib,← mul_sum]
  gcongr
  exact mul_le_of_le_one_right h₁ (by simpa using h)

theorem good_distance (ha : Forms a b) (hδ : 0 < δ)
    (hs : ∀ p ∈ S, p.Prime ∧ SimpleRoots a b p)
    (hz : ∀ j, ∀ p ∈ S, ‖Z j p‖ = 1)
    (hm : δ ≤ ‖∏ p ∈ S, primeMean a b p Z‖) (j : Fin k) :
    ∑ p ∈ S, (1-(Z j p).re)/p ≤ lossConstant a b - log δ := by
  linarith only [(log_le_iff_le_exp hδ).mpr (hm.trans (good_product ha hs hz j))]

end
end AffineElliott
end

-- AffineElliott.FiniteModel
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k Q B p n : ℕ} {c : Fin k → Candidate} {z : ℝ}

def Candidate.errorPhase (c : Candidate) (s : PhaseSite) := ratio s.f c.H

def Candidate.finitePart (c : Candidate) (s : PhaseSite) (z : ℝ) (n : ℕ) :=
  extendedChar c.χ n * lowPart z (c.errorPhase s) n

theorem Candidate.error_phase (c : Candidate) (s : PhaseSite) : Phase (c.errorPhase s) :=
  ratio_phase s.phase c.phase

theorem Candidate.finite_phase (c : Candidate) (s : PhaseSite) (z : ℝ) :
    Phase (c.finitePart s z) := (extendedChar_phase _).mul (low_phase _ (c.error_phase s))

theorem Candidate.assemble (c : Candidate) (s : PhaseSite) (z : ℝ) (n : ℕ) :
    s.model z c.H n = c.finitePart s z n * arch c.t n := by
  unfold PhaseSite.model Candidate.finitePart Candidate.errorPhase
  rw [show c.H n = extendedChar c.χ n * arch c.t n from rfl]
  ring

def blockLevel (B : ℕ) (c : Fin k → Candidate) := B * ∏ j, (c j).q

theorem blockLevel_pos (hB : 0 < B) (c : Fin k → Candidate) :
    0 < blockLevel B c := Nat.mul_pos hB (prod_pos fun i _ => (c i).pos)

theorem candidate_dvd (B : ℕ) (c : Fin k → Candidate) (j : Fin k) :
    (c j).q ∣ blockLevel B c :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => (c i).q) (mem_univ j)) _

def otherPrimes (z : ℝ) (Q : ℕ) := (primes z).filter fun p => ¬p ∣ Q

def modelLevel (Q : ℕ) (z : ℝ) := modulus Q (otherPrimes z Q)

theorem other_mem (hz : 0 ≤ z) :
    p ∈ otherPrimes z Q ↔ p.Prime ∧ (p:ℝ) ≤ z ∧ ¬p ∣ Q := by
  rw [otherPrimes,mem_filter,primes_mem hz,and_assoc]

theorem other_prime (h : p ∈ otherPrimes z Q) : p.Prime :=
  (mem_filter.mp (mem_filter.mp h).1).2

theorem modelLevel_pos (hQ : 0 < Q) (z : ℝ) : 0 < modelLevel Q z :=
  modulus_pos hQ (fun _ h => other_prime h)

def Candidate.basePart (c : Candidate) (s : PhaseSite) (z : ℝ) (Q : ℕ) :=
  fromPrimes fun p => if p ∣ Q then c.finitePart s z p else c.χ p

theorem Candidate.base_away (c : Candidate) (s : PhaseSite) (z : ℝ) (Q : ℕ) :
    CharacterAway Q c.χ (c.basePart s z Q) := by
  intro p hp h
  rw [Candidate.basePart,fromPrimes_prime _ hp,ite_eq_right h]

theorem Candidate.base_based (c : Candidate) (s : PhaseSite) (z : ℝ) (hd : c.q ∣ Q) :
    BasedOn Q (c.basePart s z Q) := by
  refine ⟨fromPrimes_phase ?_,c.q,c.pos,hd,c.χ,c.base_away _ _ _⟩
  intro p hp
  split
  · exact (c.finite_phase _ _).2 _ hp.pos
  · rename_i h
    exact char_unit c.χ (hp.coprime_iff_not_dvd.mpr (fun he => h (he.trans hd)))

theorem Candidate.finite_split (c : Candidate) (s : PhaseSite) (hz : 0 ≤ z) (hd : c.q ∣ Q)
    (hn : 0 < n) :
    c.finitePart s z n =
      c.basePart s z Q n * packet (otherPrimes z Q) (c.errorPhase s) n := by
  have hg := c.error_phase s
  have hh := extend_packet (c.base_based s z hd)
    (fun p (hp : p ∈ otherPrimes z Q) => hg.2 _ (other_prime hp).pos)
  refine (c.finite_phase s z).1.agree hh.1.1 hn ?_
  intro p hp
  have pr := (Nat.mem_primeFactors.mp hp).1
  simp only [Candidate.basePart,fromPrimes_prime _ pr,packet_prime _ _ pr,other_mem hz,pr,true_and]
  by_cases h : p ∣ Q
  · simp [h]
  have hq : ¬p ∣ c.q := fun e => h (e.trans hd)
  simp [Candidate.finitePart,extendedChar_prime _ pr,low_prime hg z pr,hq,h]

theorem Candidate.finite_based (c : Candidate) (s : PhaseSite) (z : ℝ) (hd : c.q ∣ Q) :
    BasedOn (modelLevel Q z) (c.finitePart s z) := by
  refine ⟨c.finite_phase _ _,c.q,c.pos,dvd_mul_of_dvd_left hd _,c.χ,?_⟩
  intro p hp h
  have hq : ¬p ∣ Q := fun e => h (dvd_mul_of_dvd_left e _)
  have h' : ¬p ∣ c.q := fun e => hq (e.trans hd)
  have he : z < p := lt_of_not_ge fun e => h (dvd_mul_of_dvd_right
    (dvd_prod_of_mem id ((other_mem ((Nat.cast_nonneg p).trans e)).mpr ⟨hp,e,hq⟩)) _)
  simp [Candidate.finitePart,extendedChar_prime _ hp,low_prime (c.error_phase s) z hp,
    h',not_le.mpr he]

end
end AffineElliott
end

-- AffineElliott.FiniteSplit
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M B Q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {s : Fin k → PhaseSite} {c : Fin k → Candidate} {w : ℕ → ℂ} {z δ : ℝ}

def arithmeticMean (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (s : Fin k → PhaseSite)
    (c : Fin k → Candidate) (w : ℕ → ℂ) (z : ℝ) :=
  finiteMean a b M (modelLevel (blockLevel M c) z) w (fun j => (c j).finitePart (s j) z)

theorem arithmetic_bound (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (s : Fin k → PhaseSite) (c : Fin k → Candidate) (z : ℝ) :
    ‖arithmeticMean a b M s c w z‖ ≤ 1 :=
  finiteMean_bound ha hM (modelLevel_pos (blockLevel_pos hM _) z) hw
    (fun j => (c j).finite_based (s j) z (candidate_dvd _ c j))

theorem arithmetic_split (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (s : Fin k → PhaseSite) (c : Fin k → Candidate) (hz : 0 ≤ z)
    (hQ : 0 < Q) (hMQ : M ∣ Q) (hd : ∀ i, (c i).q ∣ Q) :
    arithmeticMean a b M s c w z =
      finiteMean a b M Q w (fun j => (c j).basePart (s j) z Q) *
      ∏ p ∈ otherPrimes z Q, primeMean a b p (fun j => (c j).errorPhase (s j)) := by
  have hf (j) := (c j).base_based (s j) z (hd j)
  have hg (j) (p) (hp : p ∈ otherPrimes z Q) :=
    ((c j).error_phase (s j)).2 p (other_prime hp).pos
  have hs (p) (hp : p ∈ otherPrimes z Q) : p.Prime ∧ ¬p ∣ M*Q := by
    obtain ⟨pr,_,e⟩ := (other_mem hz).mp hp
    exact ⟨pr,fun h => e ((pr.dvd_mul.mp h).elim (fun he => he.trans hMQ) id)⟩
  rw [← finiteMean_packet ha hM hQ hw hf hs hg]
  exact finiteMean_change ha hM (modelLevel_pos (blockLevel_pos hM _) z) (modelLevel_pos hQ z) hw
    (fun j => (c j).finite_based (s j) z (candidate_dvd _ c j))
    (fun j => extend_packet (hf j) (hg j)) (fun j _ hn => (c j).finite_split (s j) hz (hd j) hn)

theorem factors_large (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hz : 0 ≤ z) (hQ : 0 < Q) (hMQ : M ∣ Q) (hd : ∀ i, (c i).q ∣ Q)
    (h : δ ≤ ‖arithmeticMean a b M s c w z‖) :
    δ ≤ ‖finiteMean a b M Q w (fun j => (c j).basePart (s j) z Q)‖ ∧
    δ ≤ ‖∏ p ∈ otherPrimes z Q, primeMean a b p (fun j => (c j).errorPhase (s j))‖ := by
  rw [arithmetic_split ha hM hw s c hz hQ hMQ hd,norm_mul] at h
  refine ⟨h.trans (mul_le_of_le_one_right (norm_nonneg _) ?_),
    h.trans (mul_le_of_le_one_left (norm_nonneg _) (finiteMean_bound ha hM hQ hw
      (fun j => (c j).base_based (s j) z (hd j))))⟩
  refine prod_unit_bound (fun p hp => finiteMean_bound ha one_pos (other_prime hp).pos
    (Weight.unit 1) (fun j => valuation_based p ?_))
  exact ((c j).error_phase (s j)).2 p (other_prime hp).pos

theorem level_upper {i : Fin k} (hB : B ≤ (c i).q) (he : ∀ j, (c j).q ≤ (c i).q) :
    blockLevel B c ≤ (c i).q ^ (k+1) := by
  rw [blockLevel,pow_succ']
  apply Nat.mul_le_mul hB
  have hov : (∏ j, (c j).q) ≤ ∏ _j : Fin k, (c i).q :=
    prod_le_prod₀ (fun j _ => Nat.zero_le _) (fun j _ => he j)
  simpa using hov

end
end AffineElliott
end

-- AffineElliott.Amplitude
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {α δ X z y : ℝ} {s : PhaseSite} {f g : ℕ → ℂ}

theorem middle_supported (hf : Phase f) (z y : ℝ) {n : ℕ} (hn : 0 < n) :
    middlePart z y f (smooth y n) = middlePart z y f n := by
  have hh := middle_phase z y hf
  refine (low_phase y hh).1.agree hh.1 hn ?_
  intro p hp
  have pr := (Nat.mem_primeFactors.mp hp).1
  rw [low_prime hh _ pr]
  split
  · rfl
  · rename_i h
    rw [middle_prime hf _ _ pr,ite_eq_right (fun e => h e.2)]

theorem amplitude_expression (s : PhaseSite) (c : Candidate) (X z : ℝ) :
    s.amplitude X z c.H = tmean 0 X
      (marked s.cutoff (middlePart z s.cutoff (c.errorPhase s)) (ratio s.B c.H)) := by
  refine tmean_congr _ _ fun n hn => ?_
  rw [marked,positivePart,ite_eq_right hn.ne',middle_supported (c.error_phase s) _ _ hn]
  rfl

theorem amplitude_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (hα : 0 < α) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ (s : PhaseSite) (c : Candidate),
      s.admissible X α → δ ≤ ‖s.amplitude X (splitScale X α) c.H‖ →
      ∃ τ : ℝ, |τ| < 400 ∧
        distSq (middlePart (splitScale X α) s.cutoff (c.errorPhase s)) (arch τ) s.cutoff ≤ C := by
  obtain ⟨C,hC,h⟩ := fixed_mean_inverse hα hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [h,pin_correction hGRH (show 0 < α/3 by positivity) C,
    tendsto_log_atTop.eventually_ge_atTop 1] with X he hp hl
  intro s c hs hd
  rw [amplitude_expression] at hd
  have hg := middle_phase (splitScale X α) s.cutoff (c.error_phase s)
  obtain ⟨τ,hτ,hf⟩ := he _ hs.1 hs.2 _ _ hg.1 (s.ratio_bound c.phase) hd
  have hz : splitScale X α ≤ s.cutoff :=
    (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ α))).trans hs.1
  refine ⟨τ,hp _ _ le_rfl hz hs.2 _ hg.1 ?_ τ hτ hf,hf⟩
  intro p hq
  obtain ⟨pr,h₁⟩ := (primes_mem (by unfold splitScale; positivity : 0 ≤ splitScale X α)).mp hq
  rw [middle_prime (c.error_phase s) _ _ pr,ite_eq_right (fun e => not_lt.mpr h₁ e.1)]

theorem distance_triangle {h : ℕ → ℂ} (hf : CompleteDisk f) (hg : CompleteDisk g)
    (hh : CompleteDisk h) (y : ℝ) :
    distSq f h y ≤ 2*distSq g f y + 2*distSq g h y := by
  rw [distSq,distSq,distSq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have pr := (mem_filter.mp hp).2.pos
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right
    (discrepancy_triangle (hg.2.1 p pr) (hf.2.1 p pr) (hh.2.1 p pr)) (by positivity)

theorem middle_gap (hf : Phase f) (hz : 0 ≤ z) (hzy : z ≤ y) :
    distSq (middlePart z y f) f y = distSq f (fun _ => 1) z := by
  have h : (primes y).filter (fun p : ℕ => (p:ℝ) ≤ z) = primes z := by
    ext p
    rw [mem_filter,primes_mem (hz.trans hzy),primes_mem hz]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hzy⟩,h.2⟩⟩
  rw [distSq,distSq,← h,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨pr,hp'⟩ := (primes_mem (hz.trans hzy)).mp hp
  rw [middle_prime hf _ _ pr]
  by_cases he : (p:ℝ) ≤ z
  · simp [he,not_lt.mpr he]
  simp [he,hp',lt_of_not_ge he,hf.cancel pr.pos]

theorem recover_distance (hf : Phase f) (hz : 0 ≤ z) (hzy : z ≤ y) (t : ℝ) :
    distSq f (arch t) y ≤ 2*distSq f (fun _ => 1) z +
      2*distSq (middlePart z y f) (arch t) y := by
  rw [← middle_gap hf hz hzy]
  exact distance_triangle hf.1 (middle_phase _ _ hf).1 (arch_phase _).1 y

end
end AffineElliott
end

-- AffineElliott.FiniteInverse
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {k M B Q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {s : Fin k → PhaseSite} {c : Fin k → Candidate} {w : ℕ → ℂ} {z δ : ℝ}

theorem omitted_cost {S : Finset ℕ} (hQ : 0 < Q) (hs : ∀ p ∈ S, p ∣ Q)
    {f : ℕ → ℝ} (he : ∀ p ∈ S, f p ≤ 2) : ∑ p ∈ S, f p ≤ 2*(Q:ℝ) := by
  have h : S ⊆ Ioc 0 Q := by
    intro p hp
    exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos (hs p hp) hQ,Nat.le_of_dvd hQ (hs p hp)⟩
  have hc : S.card ≤ Q := by simpa using card_le_card h
  exact (sum_le_card_nsmul _ _ _ he).trans (by
    rw [nsmul_eq_mul,mul_comm]; gcongr)

theorem fill_omitted {f : ℕ → ℂ} (hf : Phase f) (hQ : 0 < Q) (z : ℝ) :
    distSq f (fun _ => 1) z ≤
      (∑ p ∈ otherPrimes z Q, (1-(f p).re)/p) + 2*(Q:ℝ) := by
  have he := sum_sdiff_eq_sub (f:=fun p => (1-(f p).re)/p)
    (show otherPrimes z Q ⊆ primes z from filter_subset _ _)
  simp only [distSq,map_one,mul_one]
  rw [add_comm,← sub_le_iff_le_add,← he]
  refine omitted_cost hQ ?_ ?_
  · intro p hp
    obtain ⟨e,h⟩ := mem_sdiff.mp hp
    exact by_contra fun k => h (mem_filter.mpr ⟨e,k⟩)
  · intro p hp
    have pr := (mem_filter.mp (mem_sdiff.mp hp).1).2
    have h : |(f p).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (hf.2 p pr.pos)
    rw [div_le_iff₀ (Nat.cast_pos.mpr pr.pos)]
    linarith [(abs_le.mp h).1,show (1:ℝ) ≤ p by exact_mod_cast pr.one_le]

theorem block_level_bound (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) (hB : 0 < B) (hd : M ∣ B) :
    ∃ C : ℕ, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ),
      Weight M w → ∀ z : ℝ, 0 ≤ z → δ ≤ ‖arithmeticMean a b M s c w z‖ →
      blockLevel B c ≤ C := by
  obtain ⟨T,hT⟩ := conductor_bound hGRH ha hM hδ (k+1)
  let L := max B T
  refine ⟨B*L^k,?_⟩
  intro s c w hw z hz hl
  have hq (i : Fin k) : (c i).q ≤ L := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => (c j).q) ⟨i,mem_univ i⟩
    have he (l) := hj l (mem_univ l)
    apply (he i).trans
    rcases le_total (c j).q B with h|h
    · exact h.trans (le_max_left _ _)
    have hQ := blockLevel_pos hB c
    have hMQ : M ∣ blockLevel B c := hd.trans (dvd_mul_right _ _)
    have h₁ := (factors_large ha hM hw hz hQ hMQ (candidate_dvd _ _) hl).1
    apply le_trans _ (le_max_right _ _)
    exact hT _ _ (c j).pos (Nat.le_of_dvd hQ (candidate_dvd B c j)) (level_upper h he)
      w hw _ (fun l => (c l).base_based (s l) z (candidate_dvd B c l))
      (c j).χ (c j).primitive j ((c j).base_away _ _ _) h₁
  apply Nat.mul_le_mul_left
  have e : (∏ j, (c j).q) ≤ ∏ _j : Fin k, L :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => hq j)
  simpa using e

theorem finite_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ),
      Weight M w → ∀ z : ℝ, 0 ≤ z → δ ≤ ‖arithmeticMean a b M s c w z‖ →
      ∀ j, ((c j).q:ℝ) ≤ C ∧ distSq ((c j).errorPhase (s j)) (fun _ => 1) z ≤ C := by
  obtain ⟨B,hB,hM',h⟩ := roots_outside ha hM
  obtain ⟨C,hC⟩ := block_level_bound hGRH ha hM hδ hB hM'
  let U := lossConstant a b - log δ + 2*C
  refine ⟨max (max 1 (C:ℝ)) U,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro s c w hw z hz hl j
  let Q := blockLevel B c
  have hQ := blockLevel_pos hB c
  have hq := hC s c w hw z hz hl
  have he : M ∣ Q := hM'.trans (dvd_mul_right _ _)
  have hp := (factors_large ha hM hw hz hQ he (candidate_dvd _ _) hl).2
  have hs (p : ℕ) (hp : p ∈ otherPrimes z Q) : p.Prime ∧ SimpleRoots a b p :=
    ⟨other_prime hp,h p (other_prime hp)
      (fun e => (mem_filter.mp hp).2 (dvd_mul_of_dvd_left e _))⟩
  have hh := good_distance ha hδ hs (Z:=fun i => (c i).errorPhase (s i))
    (fun i p hp => ((c i).error_phase (s i)).2 p (other_prime hp).pos) hp j
  refine ⟨le_trans (Nat.cast_le.mpr ((Nat.le_of_dvd hQ (candidate_dvd _ _ j)).trans hq))
    ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  apply le_trans _ (le_max_right _ _)
  exact (fill_omitted ((c j).error_phase (s j)) hQ z).trans
    (add_le_add hh (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) (by norm_num)))

end
end AffineElliott
end

-- AffineElliott.GeneralArithmetic
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M Q n p : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {z : ℝ}

theorem smooth_power (z : ℝ) (hn : 0 < n) (l : ℕ) :
    smooth z (n^l) = smooth z n ^ l := by
  induction l with
  | zero => simp [smooth_one]
  | succ l ih => rw [pow_succ,pow_succ,smooth_mul z (pow_pos hn l) hn,ih]

theorem modelLevel_covers (Q : ℕ) (hp : p.Prime) (hz : (p:ℝ) ≤ z) : p ∣ modelLevel Q z := by
  by_cases he : p ∣ Q
  · exact dvd_mul_of_dvd_left he _
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem id
    ((other_mem ((Nat.cast_nonneg _).trans hz)).mpr ⟨hp,hz,he⟩)) _

def GeneralSite.finitePart (s : GeneralSite) (c : Candidate) (z : ℝ) (n : ℕ) :=
  extendedChar c.χ n * lowPart z (ratio s.f c.H) n

theorem GeneralSite.finite_disk (s : GeneralSite) (c : Candidate) (z : ℝ) :
    MultiplicativeDisk (s.finitePart c z) :=
  (extendedChar_phase c.χ).1.disk.mul ((s.mult.ratio c.phase).low z)

theorem GeneralSite.finite_match (s : GeneralSite) (c : Candidate) (hz : (c.q:ℝ) ≤ z) :
    MatchesAbove c.χ (s.finitePart c z) z := by
  refine ⟨s.finite_disk _ _,fun p hp he l => ?_⟩
  have hq : ¬p ∣ c.q := fun e => not_le.mpr he ((Nat.cast_le.mpr (Nat.le_of_dvd c.pos e)).trans hz)
  rw [finitePart,(extendedChar_phase c.χ).1.pow hp.pos,extendedChar_prime _ hp,ite_eq_right hq,
    lowPart,smooth_power z hp.pos,smooth_prime _ hp,ite_eq_right (not_le.mpr he),one_pow,
    (s.mult.ratio c.phase).1,mul_one,Nat.cast_pow,map_pow]

theorem GeneralSite.assemble (s : GeneralSite) (c : Candidate) (z : ℝ) (n : ℕ) :
    s.model z c.H n = s.finitePart c z n * arch c.t n := by
  unfold GeneralSite.model GeneralSite.finitePart
  rw [show c.H n = extendedChar c.χ n * arch c.t n from rfl]
  ring

def generalArithmetic (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (z : ℝ) :=
  finiteMean a b M (modelLevel (blockLevel M c) z) w (fun j => (s j).finitePart (c j) z)

variable {s : Fin k → GeneralSite} {c : Fin k → Candidate}

theorem general_stable (hq : ∀ i, ((c i).q:ℝ) ≤ z) (M : ℕ) (s : Fin k → GeneralSite)
    (j : Fin k) : StableAt (modelLevel (blockLevel M c) z) ((s j).finitePart (c j) z) :=
  ((s j).finite_match (c j) (hq j)).stableAt (dvd_mul_of_dvd_left (candidate_dvd M c j) _)
    (fun _ hp h => modelLevel_covers _ hp h)

theorem general_arithmetic_limit (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (s : Fin k → GeneralSite) (hq : ∀ i, ((c i).q:ℝ) ≤ z) :
    Tendsto (fun J => blockAverage a b M (modelLevel (blockLevel M c) z) J w
      (fun j => (s j).finitePart (c j) z)) atTop (𝓝 (generalArithmetic a b M s c w z)) :=
  stable_finiteMean_limit ha hM (modelLevel_pos (blockLevel_pos hM c) z) hw (general_stable hq M s)

theorem general_arithmetic_bound (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (s : Fin k → GeneralSite) (hq : ∀ i, ((c i).q:ℝ) ≤ z) :
    ‖generalArithmetic a b M s c w z‖ ≤ 1 :=
  stable_finiteMean_bound ha hM (modelLevel_pos (blockLevel_pos hM c) z) hw (general_stable hq M s)

theorem general_arithmetic_residue (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (s : Fin k → GeneralSite) (hq : ∀ i, ((c i).q:ℝ) ≤ z) :
    ResidueMean a b w (fun j => (s j).finitePart (c j) z) (generalArithmetic a b M s c w z) :=
  stable_finiteMean_residue ha hM (modelLevel_pos (blockLevel_pos hM c) z) hw (general_stable hq M s)

end
end AffineElliott
end

-- AffineElliott.PrimeBand
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {n p W : ℕ} {z : ℝ} {f : ℕ → ℂ} {s : GeneralSite} {c : Candidate}

def primeBand (W : ℕ) (z : ℝ) := primes z \ primes W

theorem mem_primeBand (hz : (W:ℝ) ≤ z) :
    p ∈ primeBand W z ↔ p.Prime ∧ W < p ∧ (p:ℝ) ≤ z := by
  simp only [primeBand,Finset.mem_sdiff,primes_mem ((Nat.cast_nonneg W).trans hz),primes_mem (Nat.cast_nonneg W),
    Nat.cast_le]
  grind

theorem lowPart_product (hf : MultiplicativeDisk f) (hn : 0 < n) (hz : 0 ≤ z) :
    lowPart z f n = ∏ p ∈ primes z, f (p^n.factorization p) := by
  have hs : (smooth z n).primeFactors ⊆ primes z := by
    intro p hp
    have h := prime_power_pos hp
    rw [factor_smooth] at h
    exact (primes_mem hz).mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      le_of_not_gt fun e => by simp [not_le.mpr e] at h⟩
  rw [lowPart,mult_prime_product hf (parts_pos z hn).1,prod_subset hs]
  · refine prod_congr rfl fun p hp => ?_
    rw [factor_smooth,ite_eq_left ((primes_mem hz).mp hp).2]
  intro p _ hp
  have he : (smooth z n).factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  rw [he,pow_zero,hf.1]

def bandReading (W : ℕ) (z : ℝ) (f : ℕ → ℂ) (n : ℕ) :=
  ∏ p ∈ primeBand W z, digit p (f p) n

theorem digit_disk {u : ℂ} (hu : ‖u‖ ≤ 1) (p : ℕ) : Weight p (digit p u) := by
  refine ⟨fun n => by simp [digit], fun n => ?_⟩
  unfold digit
  split
  · exact hu
  exact norm_one.le

theorem bandReading_bound (hf : MultiplicativeDisk f) (W : ℕ) (z : ℝ) (n : ℕ) :
    ‖bandReading W z f n‖ ≤ 1 := by
  exact prod_unit_bound fun p hp => (digit_disk (hf.2.1 _
    ((mem_filter.mp (mem_sdiff.mp hp).1).2 : p.Prime).pos) p).2 n

theorem lowPart_band (hf : MultiplicativeDisk f) (hn : 0 < n) (hz : (W:ℝ) ≤ z)
    (hs : NoLargeSquare W n) :
    lowPart z f n = lowPart W f n * bandReading W z f n := by
  rw [lowPart_product hf hn ((Nat.cast_nonneg _).trans hz), lowPart_product hf hn (Nat.cast_nonneg _),
    ← prod_sdiff (primes_mono hz),mul_comm]
  refine congrArg (_ * ·) (prod_congr rfl fun p hp => ?_)
  obtain ⟨hp',hw,_⟩ := (mem_primeBand hz).mp hp
  have h := hs.pow_le hn hp' hw
  unfold digit
  split
  · rename_i hd
    have he := hp'.factorization_pos_of_dvd hn.ne' hd
    rw [show n.factorization p = 1 by omega,pow_one]
  · rename_i hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero,hf.1]

theorem GeneralSite.finite_band (s : GeneralSite) (c : Candidate) (hn : 0 < n)
    (hz : (W:ℝ) ≤ z) (hs : NoLargeSquare W n) :
    s.finitePart c z n = s.finitePart c W n * bandReading W z (ratio s.f c.H) n := by
  rw [finitePart,finitePart,lowPart_band (s.mult.ratio c.phase) hn hz hs,mul_assoc]

theorem GeneralSite.band_error (s : GeneralSite) (c : Candidate) (hn : 0 < n)
    (hz : (W:ℝ) ≤ z) :
    ‖s.finitePart c z n - s.finitePart c W n * bandReading W z (ratio s.f c.H) n‖ ≤
      2 * squareLoss W n := by
  rw [squareLoss]
  split
  · rename_i h
    rw [s.finite_band c hn hz h,sub_self,norm_zero,mul_zero]
  · rw [mul_one]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact (add_le_add ((s.finite_disk _ _).2.1 n hn)
      ((mul_le_of_le_one_right (norm_nonneg _)
        (bandReading_bound (s.mult.ratio c.phase) _ _ _)).trans
          ((s.finite_disk _ _).2.1 n hn))).trans_eq (by norm_num)

theorem GeneralSite.factorial_stable (s : GeneralSite) (hq : c.q ≤ W) :
    StableAt W.factorial (s.finitePart c W) :=
  (s.finite_match c (Nat.cast_le.mpr hq)).stableAt
    (Nat.dvd_factorial c.pos hq) fun _ hp he => Nat.dvd_factorial hp.pos (Nat.cast_le.mp he)

theorem GeneralSite.band_total (s : GeneralSite) (hW : 0 < W)
    (hz : (W:ℝ) ≤ z) (hq : c.q ≤ W) (N J : ℕ) :
    (∑ n ∈ Ioc 0 N, ‖positivePart (s.finitePart c z) n -
      capWeight W.factorial J (s.finitePart c W) n * bandReading W z (ratio s.f c.H) n‖) ≤
      2*(N/W:ℝ) + 2*N/(2:ℝ)^J := by
  have he := (s.factorial_stable hq).loss (Nat.factorial_pos _) J N
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (squareLoss_total hW N)
    (by norm_num : (0:ℝ) ≤ 2)) he)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have hn' := (mem_Ioc.mp hn).1
  simp only [positivePart, ite_eq_right hn'.ne']
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine add_le_add (s.band_error c hn' hz) ?_
  rw [← sub_mul,norm_mul,norm_sub_rev]
  exact mul_le_of_le_one_right (norm_nonneg _) (bandReading_bound (s.mult.ratio c.phase) _ _ _)

end
end AffineElliott
end

-- AffineElliott.LocalLoss
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k p N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {u : ℂ} {Z : Fin k → ℕ → ℂ}
    {δ : ℝ}

theorem pow_loss (hu : ‖u‖ ≤ 1) (m : ℕ) : ‖u^m-1‖ ≤ m * ‖u-1‖ := by
  simpa [nsmul_eq_mul] using prod_change (range m) (f:=fun _ => u) (g:=fun _ => 1)
    (fun _ _ => hu) (fun _ _ => norm_one.le)

theorem valuation_loss (hp : p.Prime) (hu : ‖u‖ = 1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖positivePart (valuationPhase p u) n - 1‖ ≤
      2*(N:ℝ)/p * ‖u-1‖ := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (valuation_budget hp N) (norm_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne']
  exact pow_loss hu.le _

def localCost (a : Fin k → ℕ) (b : Fin k → ℤ) : ℝ := k * (2*formSize a b:ℝ)

theorem localCost_pos (ha : Forms a b) : 0 < localCost a b := by
  unfold localCost
  have := ha.1
  have := formSize_pos a b
  positivity

theorem prime_average_loss (ha : Forms a b) (hp : p.Prime)
    (hz : ∀ i, ‖Z i p‖ = 1) (he : ∀ i, ‖Z i p - 1‖ ≤ δ) (hN : formSize a b ≤ N) :
    ‖dyadicAverage a b N (fun _ => 1) (fun i => valuationPhase p (Z i p)) - 1‖ ≤
      localCost a b * δ / p := by
  have hn := (formSize_pos a b).trans_le hN
  have h := lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N)
  have hh := joint_change ha (Weight.unit 1) h
    (F:=fun i => positivePart (valuationPhase p (Z i p))) (G:=fun _ _ => 1)
    (fun i n hn => by rw [positivePart,ite_eq_right hn.ne']; exact ((valuation_phase _ (hz i)).2 n hn).le)
    (fun _ _ _ => norm_one.le)
  have eg : joint a b (fun _ _ => 1) (fun _ => 1) (Ico N (N+N)) = (N:ℂ) := by simp [joint]
  rw [eg,← Nat.cast_mul,Nat.floor_natCast] at hh
  rw [dyadicAverage,div_sub' (by exact_mod_cast hn.ne' : (N:ℂ) ≠ 0),mul_one,
    norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr hn)]
  refine hh.trans ?_
  have e (i : Fin k) : ∑ n ∈ Ioc 0 (formSize a b*N), ‖positivePart (valuationPhase p (Z i p)) n - 1‖ ≤
      2*((formSize a b*N:ℕ):ℝ)/p * δ :=
    (valuation_loss hp (hz i) _).trans (mul_le_mul_of_nonneg_left (he i) (by positivity))
  refine (sum_le_sum fun i _ => e i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,localCost]
  ring

theorem prime_mean_loss (ha : Forms a b) (hp : p.Prime)
    (hz : ∀ i, ‖Z i p‖ = 1) (he : ∀ i, ‖Z i p - 1‖ ≤ δ) :
    ‖primeMean a b p Z - 1‖ ≤ localCost a b * δ / p := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨P,hP,h⟩ := finiteMean_residue ha one_pos hp.pos (Weight.unit 1)
    (fun i => valuation_based p (hz i)) ε hε
  have hn := Nat.le_mul_of_pos_left (formSize a b) hP
  have he' := h _ hn (dvd_mul_right _ _)
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he' (prime_average_loss ha hp hz he hn))

theorem prime_wave_loss (ha : Forms a b) (hp : p.Prime) {t : Fin k → ℝ}
    (he : ∀ i, ‖arch (t i) p - 1‖ ≤ δ) :
    ‖primeMean a b p (fun i => arch (-t i)) - 1‖ ≤ localCost a b * δ / p := by
  apply prime_mean_loss ha hp (fun i => (arch_phase _).2 _ hp.pos)
  intro i
  rw [arch_neg,show conj (arch (t i) p) - 1 = conj (arch (t i) p - 1) by simp,Complex.norm_conj]
  exact he i

end
end AffineElliott
end
