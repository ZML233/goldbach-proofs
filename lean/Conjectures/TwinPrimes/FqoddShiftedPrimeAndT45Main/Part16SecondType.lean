import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part15Inversion
-- SPDX-License-Identifier: Apache-2.0

-- SecondType
namespace ShiftFactor.Vaughan
open Polynomial Finset Filter ExtractAux FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k b u : ℕ} {c : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

lemma long_shell (hn : a+j=n) (r : Regime p (Fintype.card K)) (s : K) (h : K[X])
    (lam : Bool) (u : ℕ) :
    (∑ D ∈ monics K a, above u (signs false) D *
      ∑ F ∈ monics K j, dsum (above u (rho n)) F * weighted r n s h lam (D*F)) =
    pair a j (sift (obstacle (shift s h) (r.zone n)) (above u (signs false)))
      (sift (obstacle (shift s h) (r.zone n)) (longLog n u)) (r.hitSign n lam s h) := by
  refine sum_congr rfl fun D _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨hm,he⟩ := mem_monics.mp hF
  simp only [weighted,sift,rough_mul (obstacle_set _ _)]
  rw [longLog_eq u hm (show F.natDegree ≤ n by omega)]
  by_cases hD : Rough (obstacle (shift s h) (r.zone n)) D <;>
    by_cases hF' : Rough (obstacle (shift s h) (r.zone n)) F <;> simp [hD,hF',mul_assoc]

lemma long_bound (t : Chamber r c n) (h0 : shape 0 n 0 s h) (hn : a+j=n) (lam : Bool) :
    |∑ D ∈ monics K a, above (n/8) (signs false) D *
      ∑ F ∈ monics K j, dsum (above (n/8) (rho n)) F * weighted r n s h lam (D*F)| ≤
    r.charge n a := by
  rw [long_shell hn]
  let U := obstacle (shift s h) (r.zone n)
  by_cases ha : a ≤ n/8
  · rw [pair,sum_eq_zero,abs_zero]
    · exact r.charge_nonneg n a
    intro D hD
    refine sum_eq_zero fun F _ => ?_
    simp [sift,above,(mem_monics.mp hD).2,not_lt.mpr ha]
  by_cases hj : j ≤ n/8
  · rw [pair,sum_eq_zero,abs_zero]
    · exact r.charge_nonneg n a
    intro D _
    refine sum_eq_zero fun F hF => ?_
    simp [sift,longLog_zero ((mem_monics.mp hF).2.le.trans hj) n]
  have he : pair a j (sift U (above (n/8) (signs false)))
      (sift U (longLog n (n/8))) (r.hitSign n lam s h) =
      pair a j (sift U (signs false)) (sift U (longLog n (n/8))) (r.hitSign n lam s h) := by
    rw [pair,pair]
    refine sum_congr rfl fun D hD => ?_
    simp only [sift,above,(mem_monics.mp hD).2,ite_eq_left (lt_of_not_ge ha)]
  rw [he]
  exact t.charge_pair h0 hn (by omega) (by omega)
    (sift_screen r n _ _) (sift_screen r n _ _) (sift_small (sign_small false) _)
    (sift_small (longLog_small t.pos _) _) (t.ready_left h0 (by omega)) lam

lemma second_type (t : Chamber r c n) (h0 : shape 0 n 0 s h) (lam : Bool) :
    |triple n (above (n/8) (signs false)) (above (n/8) (rho n)) (weighted r n s h lam)| ≤
      (1+12*(r.order n:ℝ)^12)*volume (Fintype.card K) n := by
  rw [triple_shell]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a ha =>
    long_bound t h0 (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp ha))) lam).trans
    (t.charges t.reach_small))

end
end ShiftFactor.Vaughan

-- WeightedBound
namespace ShiftFactor.Vaughan
open Polynomial Finset Filter ExtractAux FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k b u : ℕ} {c : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

theorem weighted_bound (t : Chamber r c n) (h0 : shape 0 n 0 s h) (lam : Bool) :
    |∑ F ∈ monics K n, rho n F * weighted r n s h lam F| ≤
      (3+12*(r.order n:ℝ)^12)*volume (Fintype.card K) n := by
  rw [decomposition (show n/8 < n by have := t.pos;omega)]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add (short_log t h0 (by omega) lam)
      (short_two t h0 (by omega) lam))) (second_type t h0 lam)).trans_eq ?_)
  ring

lemma to_primes (hn : 0 < n) (hu : ∀ F, |φ F| ≤ 1) :
    |∑ P ∈ primeLayer K n, φ P| ≤
      |∑ F ∈ monics K n, rho n F * φ F| + ((powBoxes K n).card:ℝ) := by
  rw [primeLayer,sum_filter]
  refine sum_compare fun F hf hne => ?_
  by_cases hp : Irreducible F
  · have he := lambda_prime (show F ∈ primeLayer K n from mem_filter.mpr ⟨hf,hp⟩)
    exact (hne (by rw [ite_eq_left hp,rho,he,div_self (by positivity),one_mul])).elim
  rw [ite_eq_right hp] at hne ⊢
  have hl : Λ F ≠ 0 := fun hl => hne (by rw [rho,hl,zero_div,zero_mul])
  obtain ⟨hm,hd⟩ := mem_monics.mp hf
  refine ⟨(in_boxes hf hn hl hp).1,?_⟩
  rw [zero_sub,abs_neg,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hu F)).trans (rho_bounded hm hd.le hn)

lemma weighted_small (r : Regime p (Fintype.card K)) (n : ℕ) (s : K) (h : K[X])
    (lam : Bool) (F : K[X]) : |weighted r n s h lam F| ≤ 1 :=
  sift_small (hit_le r n lam s h) _ _

end
end ShiftFactor.Vaughan

-- TailVolume
namespace ShiftFactor
open Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {p : Plan} {q a n j : ℕ} {r : Regime p q} {X Y Z : ℝ}

namespace WideStage
variable (t : WideStage r n)
include t

lemma zone_price : ((n:ℝ)+1)^5 ≤ (q:ℝ)^r.zone n :=
  (pow_le_pow_left₀ (by positivity) t.n_size _).trans
    ((pow_le_pow_right₀ t.factor_one (by decide : (5:ℕ) ≤ 10000000)).trans t.zone_factor)

lemma sparse_volume : ((n:ℝ)+1)*((q:ℝ)^n/(q:ℝ)^r.zone n) ≤ volume q n := by
  have hn := t.pos
  rw [←mul_div_assoc,mul_comm _ ((q:ℝ)^n)]
  refine le_trans ?_ (vol_large q hn)
  exact scaled_le (by simp) (by positivity)
    ((pow_le_pow_right₀ (by simp) (by decide : (1:ℕ)+2≤5)).trans t.zone_price)
    (by rw [pow_one])

lemma small_volume : (q:ℝ)^n/r.factor n^100018 ≤ volume q n := by
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    (vol_large q t.pos)
  exact (pow_le_pow_left₀ (by positivity) t.n_size _).trans (pow_le_pow_right₀
    t.factor_one (by decide))

lemma lower_half : (q:ℝ)^(n/2) ≤ (q:ℝ)^n/(q:ℝ)^r.zone n := by
  have h := r.rq1
  rw [le_div_iff₀ (by positivity),←pow_add]
  exact pow_le_pow_right₀ h (by have := t.small_zone;omega)

lemma boxes_tiny : (n:ℝ)*(q:ℝ)^(n/2) ≤ volume q n :=
  (mul_le_mul (le_add_of_nonneg_right zero_le_one) t.lower_half (by positivity)
    (by positivity)).trans t.sparse_volume

lemma power_tiny : 2*((n:ℝ)^2*(q:ℝ)^(n/2)) ≤ (q:ℝ)^n := by
  have hn := t.pos
  have hq := r.rq1
  have hh : 2*(n:ℝ)^2 ≤ (q:ℝ)^r.zone n := by
    refine le_trans ?_ t.zone_price
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    calc
      _ ≤ ((n:ℝ)+1)*((n:ℝ)+1)^2 := by gcongr <;> linarith
      _ ≤ _ := by rw [←pow_succ'];exact pow_le_pow_right₀ (by simp) (by decide)
  rw [←mul_assoc]
  exact (mul_le_mul hh t.lower_half (by positivity) (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end WideStage

end
end ShiftFactor

-- RecoverSigns
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

open Vaughan

def raw (lam : Bool) (s : K) (h F : K[X]) := signs lam (C s*F+h)

def Regime.missing {q : ℕ} (r : Regime p q) (n : ℕ) :=
  2*(q:ℝ)^n/((r.zone n:ℝ)+1) * ((p.unit:ℝ)^2 * (n:ℝ)^(-(1:ℝ)/2+p.ε))

lemma hit_formula (r : Regime p (Fintype.card K)) (n : ℕ) (lam : Bool) (s : K) (h F : K[X]) :
    r.hitSign n lam s h F =
      if r.order n ≤ (hits (p.inventory (shift s h) n) (F-shift s h)).card
      then raw lam s h F else 0 := by
  simp only [Regime.hitSign,Plan.entry,Plan.hit,mask,Plan.Sparse,few,kernel,one_mul,not_lt,raw]

lemma recover_point (r : Regime p (Fintype.card K)) (n : ℕ) (lam : Bool) (s : K) (h : K[X])
    (hF : F ∈ hard (smallPrimes K (r.zone n)) n)
    (hne : raw lam s h F ≠ weighted r n s h lam F) :
    F ∈ Twin.missed (shift s h) (r.zone n) n (p.inventory (shift s h) n) (r.order n) ∪
      exceptions (shift s h) (r.zone n) n ∧ |raw lam s h F-weighted r n s h lam F| ≤ 1 := by
  have hh : |raw lam s h F| ≤ 1 := sign_small ..
  rw [weighted,sift,hit_formula] at hne ⊢
  by_cases h1 : Rough (obstacle (shift s h) (r.zone n)) F
  · rw [ite_eq_left h1] at hne ⊢
    split at hne
    · exact (hne rfl).elim
    rename_i h2
    rw [ite_eq_right h2,sub_zero]
    exact ⟨mem_union_left _ (mem_filter.mpr ⟨hF,lt_of_not_ge h2⟩),hh⟩
  rw [ite_eq_right h1,sub_zero]
  exact ⟨mem_union_right _ (mem_filter.mpr ⟨hF,h1⟩),hh⟩

lemma FieldStage.recover_signs (t : FieldStage r n) (h0 : shape 0 n 0 s h)
    {T : Finset (K[X])} (hT : T ⊆ hard (smallPrimes K (r.zone n)) n) (lam : Bool) :
    |∑ F ∈ T, raw lam s h F| ≤ |∑ F ∈ T, weighted r n s h lam F| +
      (r.missing n + volume (Fintype.card K) n) := by
  obtain ⟨hh,hd⟩ := h0.shift_degree
  refine (sum_compare (fun F hF => recover_point r n lam s h (hT hF))).trans ?_
  refine add_le_add le_rfl (le_trans ?_ (add_le_add (t.few_missing hh hd)
    ((t.exception_bound hh hd n).trans t.small_volume)))
  exact_mod_cast card_union_le _ _

end
end ShiftFactor

-- PrimeBound
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

open Vaughan
namespace FieldStage
variable (t : FieldStage r n)
include t

lemma prime_count : (Fintype.card K:ℝ)^n ≤ 2*((primeLayer K n).card:ℝ)*n := by
  have hf := free_lower (one_ne_zero (α:=K[X])) t.pos
  rw [natDegree_one,Nat.cast_zero,add_zero] at hf
  have hs : ((freeLayer (1:K[X]) n).card:ℝ) ≤ (primeLayer K n).card :=
    Nat.cast_le.mpr (card_filter_le ..)
  linarith only [hf,t.power_tiny,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) n)]

lemma prime_positive : 0 < ((primeLayer K n).card:ℝ) := by
  by_contra! hh
  have hn := t.prime_count.trans (show 2*((primeLayer K n).card:ℝ)*n ≤ 0 by
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hh)
      (Nat.cast_nonneg _))
  exact (by positivity : 0 < (Fintype.card K:ℝ)^n).not_ge hn

lemma sieved_primes : primeLayer K n ⊆ hard (smallPrimes K (r.zone n)) n := by
  intro P hp
  obtain ⟨hm,hd,hi⟩ := mem_primeLayer.mp hp
  refine mem_hard.mpr ⟨hm,hd,?_⟩
  intro D hD h
  obtain ⟨h₁,h₂⟩ := mem_smallPrimes.mp hD
  have he := eq_of_prime_dvd h₁.1 hm hi h₁.2.not_isUnit h
  rw [he,hd] at h₂
  have := t.pos
  have := t.small_zone
  omega

end FieldStage

theorem Chamber.prime_bound (t : Chamber r c n) (h0 : shape 0 n 0 s h) (lam : Bool) :
    |∑ F ∈ primeLayer K n, raw lam s h F| ≤ r.missing n +
      (5+12*(r.order n:ℝ)^12)*volume (Fintype.card K) n := by
  refine (t.recover_signs h0 t.sieved_primes lam).trans ?_
  have hb : ((powBoxes K n).card:ℝ) ≤ volume (Fintype.card K) n :=
    le_trans (by exact_mod_cast card_powBoxes K n) t.boxes_tiny
  have hh := (to_primes t.pos (weighted_small r n s h lam)).trans
    (add_le_add (weighted_bound t h0 lam) hb)
  exact (add_le_add hh le_rfl).trans_eq (by ring)

end
end ShiftFactor
