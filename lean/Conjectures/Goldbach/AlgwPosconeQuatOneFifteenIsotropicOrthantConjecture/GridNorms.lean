import Main
import Conjectures.Goldbach.BwSphereMeanSquare.Prime.Twists
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedCharacterCenteredParseval
import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.BwSphereMeanSquare.Prime.Harmonic

namespace Pos15Input
open SpBWA SpBWA.Tw SpBWA.FrontierTwist

theorem gr : GR := LFunction_eq_zero_re

theorem vm {q n : ℕ} [NeZero q] {Y : ℝ}
    (hY : 16 ≤ Y) (hQ : (q:ℝ) ≤ Y) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ Y)
    (χ : DirichletCharacter ℂ q) :
    ‖mv (fun m => χ (m : ZMod q)) n 0 - (if χ = 1 then mainTw n 0 else 0)‖ ≤
      (2 + 98 * primTwistedConst) * Real.sqrt n * Real.log Y ^ 2 :=
  character_est gr hY hQ hn hN (by rw [abs_zero]; linarith) χ

end Pos15Input

namespace Pos15Add
open Finset
open scoped ComplexConjugate
noncomputable section
variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
abbrev wave (x : ZMod q) : ℂ := ZMod.stdAddChar x

lemma wave_sub (x y : ZMod q) : wave x * conj (wave y) = wave (x-y) := by
  have he : ‖wave y‖ = 1 := by simp only [wave,ZMod.stdAddChar_apply,Circle.norm_coe]
  have hc : conj (wave y) = wave (-y) := by
    apply mul_left_cancel₀ (show wave y ≠ 0 by exact norm_ne_zero_iff.mp (by rw [he]; norm_num))
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
    simp [wave, ← AddChar.map_add_eq_mul]
  rw [hc,sub_eq_add_neg]
  exact (ZMod.stdAddChar.map_add_eq_mul _ _).symm

theorem isometry (f : ι → ZMod q) (hf : Function.Injective f) (v : ι → ℂ) :
    ∑ b : ZMod q, ‖∑ i, v i * wave (b * f i)‖^2 =
    (q:ℝ) * ∑ i, ‖v i‖^2 := by
  classical
  have aux (z : ℂ) : (↑(‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have inner (i j : ι) : (∑ b : ZMod q, wave (b*f i) * conj (wave (b*f j))) =
      if i=j then (q:ℂ) else 0 := by
    simp_rw [wave_sub, ← mul_sub]
    simp only [wave,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),sub_eq_zero,
      hf.eq_iff,ZMod.card]
    split <;> simp
  have regroup (a b c d : ℂ) : a*b*conj (c*d) = a*conj c*(b*conj d) := by
    rw [map_mul]; ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,aux,map_sum,
    sum_mul,mul_sum]
  simp_rw [regroup]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [← mul_sum,inner]
  simp [mul_comm]
end
end Pos15Add


namespace Pos15Center
open Finset ArithmeticFunction GoldbachDensity
noncomputable section

lemma average {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (p : G →* H) (hp : Function.Surjective p) (f : H → ℂ) :
    (∑ x : G, f (p x)) / (Fintype.card G:ℂ) = (∑ y : H, f y) / (Fintype.card H:ℂ) := by
  have h1 (y : H) : (∑ x : G, f (p x * y)) = ∑ x : G, f (p x) := by
    obtain ⟨z,rfl⟩ := hp y
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight z) (fun x => f (p x))
  have h2 (x : G) : (∑ y : H, f (p x * y)) = ∑ y : H, f y :=
    Equiv.sum_comp (Equiv.mulLeft (p x)) f
  have he := sum_comm (s:=univ) (t:=univ) (f:=fun (x:G) (y:H) => f (p x * y))
  simp only [h1,h2,sum_const,card_univ,nsmul_eq_mul] at he
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_pos.ne') (by exact_mod_cast Fintype.card_pos.ne')]
  linear_combination -he

variable {q k : ℕ} [NeZero q] [NeZero k]

def coeff (k : ℕ) : ℂ := ((moebius k:ℤ):ℂ)/(k.totient:ℂ)
def mean (q b : ℕ) [NeZero q] : ℂ :=
  (∑ r : (ZMod q)ˣ, rationalAdditivePhase q b r) / (q.totient:ℂ)

lemma lift_mean (hd : k ∣ q) (b a : ℕ) (h : b*k = a*q) :
    mean q b = mean k a := by
  have he (r : (ZMod q)ˣ) : rationalAdditivePhase q b r =
      rationalAdditivePhase k a (ZMod.unitsMap hd r) := by
    have hu := rationalAdditivePhase_nat q b (r:ZMod q).val
    rw [ZMod.natCast_zmod_val] at hu
    rw [hu, ZMod.unitsMap_val,← ZMod.natCast_val, rationalAdditivePhase_nat]
    congr 1
    have hd' : (b:ℂ)*k = (a:ℂ)*q := by exact_mod_cast h
    have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hk : (k:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
    field_simp
    linear_combination ((r:ZMod q).val:ℂ) * hd'
  unfold mean
  simp_rw [he]
  simpa only [ZMod.card_units_eq_totient] using
    average (ZMod.unitsMap hd) (ZMod.unitsMap_surjective hd)
      (fun r => rationalAdditivePhase k a r)

theorem center_eq (hd : k ∣ q) (b a : ℕ) (h : b*k = a*q) (ha : a.Coprime k) :
    mean q b = coeff k := by
  rw [lift_mean hd b a h]
  simpa [mean,coeff,charCoefficient] using rationalAdditive_principal k a ha

def den (q b : ℕ) := q / b.gcd q
def num (q b : ℕ) := b / b.gcd q

lemma reduced (q b : ℕ) [NeZero q] :
    0 < den q b ∧ den q b ∣ q ∧ b * den q b = num q b * q ∧
    (num q b).Coprime (den q b) := by
  have hq := NeZero.pos q
  have hp : 0 < b.gcd q := Nat.gcd_pos_of_pos_right b hq
  have hd := Nat.gcd_dvd_right b q
  have hb := Nat.gcd_dvd_left b q
  refine ⟨Nat.div_pos (Nat.le_of_dvd hq hd) hp,Nat.div_dvd_of_dvd hd,?_,
    Nat.coprime_div_gcd_div_gcd hp⟩
  unfold den num
  rw [← Nat.mul_div_assoc _ hd, mul_comm (b / _) q, ← Nat.mul_div_assoc _ hb, mul_comm b q]

theorem reduced_mean (q b : ℕ) [NeZero q] :
    mean q b = coeff (den q b) := by
  obtain ⟨hp,hd,he,hc⟩ := reduced q b
  let _ : NeZero (den q b) := ⟨hp.ne'⟩
  exact center_eq hd _ _ he hc

lemma num_lt {b : ℕ} (hb : b < q) : num q b < den q b := by
  obtain ⟨hp,_,he,_⟩ := reduced q b
  apply Nat.lt_of_mul_lt_mul_right (a:=q)
  rw [← he, mul_comm (den q b)]
  exact Nat.mul_lt_mul_of_pos_right hb hp

lemma level_card (k : ℕ) :
    ((range q).filter (fun b => den q b = k)).card ≤ k.totient := by
  rw [Nat.totient_eq_card_coprime]
  apply card_le_card_of_injOn (num q)
  · intro b hb
    obtain ⟨hi,he⟩ := mem_filter.mp hb
    rw [← he]
    exact mem_filter.mpr ⟨mem_range.mpr (num_lt (mem_range.mp hi)), (reduced q b).2.2.2.symm⟩
  · intro b hb c hc h
    have hd := (mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm
    have he := (reduced q b).2.2.1
    rw [h,← (reduced q c).2.2.1,← hd] at he
    exact Nat.eq_of_mul_eq_mul_right (reduced q b).1 he

lemma size {k : ℕ} (hk : k ∣ q) (hp : 0 < k) :
    k ≤ q.divisors.card * k.totient := by
  calc
    k = ∑ d ∈ k.divisors, d.totient := (Nat.sum_totient k).symm
    _ ≤ ∑ _d ∈ k.divisors, k.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr hp)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      apply card_le_card
      intro d hd
      exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) hk,NeZero.ne q⟩

lemma coeff_le (k : ℕ) : ‖coeff k‖ ≤ 1/(k.totient:ℝ) := by
  rw [coeff,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_moebius_le k) (by positivity)

theorem tail (q : ℕ) [NeZero q] (R : ℝ) (hr : 0 < R) :
    ∑ b ∈ range q, (if R < den q b then ‖mean q b‖^2 else 0) ≤
      (q.divisors.card:ℝ)^2/R := by
  have hm (i : ℕ) (_hi : i ∈ range q) : den q i ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨(reduced q i).2.1, NeZero.ne q⟩
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _k ∈ q.divisors, (q.divisors.card:ℝ)/R := by
      apply sum_le_sum
      intro k hk
      have kp := Nat.pos_of_mem_divisors hk
      have kt : 0 < (k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr kp
      let S := (range q).filter (fun b => den q b = k)
      have he (b : ℕ) (hb : b ∈ S) :
          (if R < den q b then ‖mean q b‖^2 else 0) =
          (if R < k then ‖coeff k‖^2 else 0) := by
        rw [reduced_mean,(mem_filter.mp hb).2]
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
      split
      next h =>
        have hs : R ≤ (q.divisors.card:ℝ) * k.totient :=
          h.le.trans (by exact_mod_cast size (Nat.dvd_of_mem_divisors hk) kp)
        calc
          _ ≤ (k.totient:ℝ)*(1/(k.totient:ℝ))^2 :=
            mul_le_mul (by exact_mod_cast level_card (q:=q) k)
              (pow_le_pow_left₀ (norm_nonneg _) (coeff_le k) _) (by positivity) (by positivity)
          _ = 1 / (k.totient:ℝ) := by field_simp
          _ ≤ _ := (div_le_div_iff₀ kt hr).mpr (by rwa [one_mul])
      next => rw [mul_zero]; positivity
    _ = _ := by rw [sum_const,nsmul_eq_mul,sq,mul_div_assoc]

end
end Pos15Center



namespace Pos15Model
open Finset
noncomputable section

def root (q b : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I*b/q)

lemma root_norm (q b : ℕ) : ‖root q b‖ = 1 := by
  unfold root
  by_cases hq : q = 0
  · simp [hq]
  rw [show (2*Real.pi*Complex.I*b/q:ℂ) = ↑(2*Real.pi*(b:ℝ)/q)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma root_std (q b : ℕ) [NeZero q] : root q b = ZMod.stdAddChar (b:ZMod q) := by
  simpa [root] using (ZMod.stdAddChar_coe (N:=q) (b:ℤ)).symm

lemma root_pow (q b : ℕ) (h : 0 < q) : (root q b)^q = 1 := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [root,← Complex.exp_nat_mul,show (q:ℂ)*(2*Real.pi*Complex.I*b/q)=
    ↑(b:ℤ)*(2*Real.pi*Complex.I) by push_cast; field_simp]
  exact Complex.exp_int_mul_two_pi_mul_I _

lemma enlarge {q d : ℕ} (hd : 0 < d) (b : ℕ) :
    root (q*d) (b*d) = root q b := by
  have h : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold root
  congr 1
  push_cast
  rw [← mul_assoc, mul_div_mul_right _ _ h]

lemma same {q b d a : ℕ} (hb : b < q) (ha : a < d) :
    root q b = root d a ↔ b*d = a*q := by
  have hq : 0 < q := by omega
  have hd : 0 < d := by omega
  let _ : NeZero (q*d) := ⟨by positivity⟩
  rw [← enlarge (q:=q) hd b, ← enlarge (q:=d) hq a, mul_comm d q,root_std,root_std,
    ZMod.injective_stdAddChar.eq_iff]
  constructor
  · intro h
    have hi := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right hb hd),
      ZMod.val_natCast_of_lt (by rw [mul_comm q d]; exact Nat.mul_lt_mul_of_pos_right ha hq)] at hi
    exact hi
  · intro h
    rw [h]

lemma cycle {M : ℕ} (hm : 0 < M) {r : ℂ} (hr : r^M = 1) (hu : ‖r‖ = 1)
    (hne : r ≠ 1) (n : ℕ) : ‖∑ m ∈ Icc 1 n, r^m‖ ≤ M := by
  have he (k : ℕ) : (∑ i ∈ Icc 1 k, r^i) = ∑ i ∈ range k, r^(i+1) := by
    refine sum_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; simp only [mem_Icc,mem_range] at *; first | omega | congr 1; omega
  have hp : r^(n % M) = r^n := by
    conv_rhs => rw [← Nat.mod_add_div n M,pow_add,pow_mul,hr,one_pow,mul_one]
  have hs : (∑ i ∈ range n, r^i) = ∑ i ∈ range (n % M), r^i := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [geom_sum_mul,geom_sum_mul,hp]
  have hc : (∑ i ∈ Icc 1 n, r^i) = ∑ i ∈ Icc 1 (n % M), r^i := by
    rw [he,he]
    simp_rw [pow_succ,← sum_mul,hs]
  rw [hc]
  apply (norm_sum_le ..).trans
  simpa [hu,Nat.card_Icc] using (show (↑(n % M):ℝ) ≤ M by exact_mod_cast (Nat.mod_lt n hm).le)

lemma rational_cycle {q b d a : ℕ} (hb : b < q) (ha : a < d) (hne : b*d ≠ a*q)
    (n : ℕ) : ‖∑ m ∈ Icc 1 n, (root q b/root d a)^m‖ ≤ ((q*d:ℕ):ℝ) := by
  have hq : 0 < q := by omega
  have hd : 0 < d := by omega
  have hr : root d a ≠ 0 := norm_ne_zero_iff.mp (by rw [root_norm]; norm_num)
  refine cycle (by positivity) ?_ (by rw [norm_div,root_norm,root_norm,div_one])
    (mt (div_eq_one_iff_eq hr).mp (mt (same hb ha).mp hne)) n
  rw [div_pow,pow_mul,root_pow _ _ hq,one_pow,mul_comm q d,pow_mul,root_pow _ _ hd,one_pow,div_one]

end
end Pos15Model


/- SPDX-License-Identifier: Apache-2.0
   Based on SpBWA.Tw.prime_discrepancy (Goldbach-Proofs, BwSphereMeanSquare).
   The character may vanish off the units, so only an upper bound is imposed. -/
namespace Pos15Prime
open SpBWA SpBWA.Tw SpBWA.FrontierTwist Finset ArithmeticFunction
noncomputable section

lemma discrepancy {n : ℕ} (hn : 1 ≤ n)
    (g : ℕ → ℂ) (hg : ∀ m, ‖g m‖ ≤ 1) :
    ‖(∑ m ∈ Icc 1 n, (w m : ℂ) * g m) - mv g n 0‖ ≤
    2 * Real.sqrt n * Real.log n := by
  have hi : Icc 1 n = Ioc 0 n := by ext; simp; omega
  have h0 : vonMangoldt 0 = 0 := ArithmeticFunction.map_zero
  unfold mv
  rw [Nat.range_eq_Icc_zero_sub_one _ (by omega), Nat.add_sub_cancel,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n), h0, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_add, hi, ← sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_
    (Chebyshev.psi_sub_theta_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
  apply sum_le_sum
  intro m hm
  by_cases hp : Nat.Prime m
  · simp [w, hp, vonMangoldt_apply_prime hp, mul_comm (g m), phase]
  · simp [w, hp, phase, abs_of_nonneg (vonMangoldt_nonneg (n:=m))]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (hg m)

theorem prime_est (gr : GR) {q n : ℕ} [NeZero q] {Y : ℝ}
    (hY : 16 ≤ Y) (hQ : (q:ℝ) ≤ Y) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ Y)
    (χ : DirichletCharacter ℂ q) :
    ‖(∑ m ∈ Icc 1 n, (w m : ℂ) * χ (m : ZMod q)) - (if χ = 1 then (n : ℂ) else 0)‖ ≤
      (4 + 98 * primTwistedConst) * Real.sqrt n * Real.log Y ^ 2 := by
  have h := character_est gr hY hQ hn hN (t:=0) (by rw [abs_zero]; linarith) χ
  simp [mainTw] at h
  have hL := log_large hY
  have herr : 2 * Real.sqrt n * Real.log n ≤ 2 * Real.sqrt n * Real.log Y ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Real.log_le_log (by positivity) hN).trans (by nlinarith)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (mv (fun m => χ (m:ZMod q)) n 0) _).trans
  exact (add_le_add ((discrepancy hn _ (fun m => χ.norm_le_one _)).trans herr) h).trans_eq
    (by ring)


lemma abel {n : ℕ} {B : ℝ} (hb : 0 ≤ B) (g : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (h : ∀ k, 1 ≤ k → k ≤ n → ‖∑ m ∈ Icc 1 k, g m‖ ≤ B) (hn : 1 ≤ n) :
    ‖∑ m ∈ Icc 1 n, z^m * g m‖ ≤ (1+n*‖z-1‖)*B := by
  let f := fun k : ℕ => z^(k+1)
  let u := fun k : ℕ => g (k+1)
  have eq (k : ℕ) (v : ℕ → ℂ) : ∑ i ∈ Icc 1 k, v i = ∑ i ∈ range k, v (i+1) := by
    refine sum_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; simp only [mem_Icc,mem_range] at *; first | omega | congr 1; omega
  have hs (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n) : ‖∑ i ∈ range k, u i‖ ≤ B := by
    rw [← eq k g]
    exact h k hk hk'
  rw [eq]
  change ‖∑ i ∈ range n, f i • u i‖ ≤ _
  rw [sum_range_by_parts]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,show ‖f (n-1)‖ = 1 by simp [f,hz],one_mul]
  refine (add_le_add (hs _ hn le_rfl) ((norm_sum_le ..).trans ?_)).trans
    (show B + (n:ℝ)*(‖z-1‖*B) ≤ _ by exact le_of_eq (by ring))
  calc
    _ ≤ ∑ _i ∈ range (n-1), ‖z-1‖ * B := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      have hf : f (i+1) - f i = z^(i+1)*(z-1) := by simp [f, pow_succ, mul_sub]
      rw [norm_smul, hf, norm_mul, norm_pow, hz, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (hs _ (by omega) (by omega)) (norm_nonneg _)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity)

def err (Y : ℝ) (n : ℕ) (z : ℂ) :=
  (1+n*‖z-1‖)*((4 + 98 * primTwistedConst) * Real.sqrt n * Real.log Y ^ 2)

theorem twisted (gr : GR) {q n : ℕ} [NeZero q] {Y : ℝ}
    (hY : 16 ≤ Y) (hQ : (q:ℝ) ≤ Y) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ Y)
    (z : ℂ) (hz : ‖z‖ = 1) (χ : DirichletCharacter ℂ q) :
    ‖(∑ m ∈ Icc 1 n, z^m * ((w m : ℂ) * χ (m:ZMod q))) -
      (if χ = 1 then ∑ m ∈ Icc 1 n, z^m else 0)‖ ≤ err Y n z := by
  let g := fun m : ℕ => (w m : ℂ) * χ (m:ZMod q) - (if χ = 1 then 1 else 0)
  have he : ∀ k, (∑ m ∈ Icc 1 k, g m) = (∑ m ∈ Icc 1 k, (w m : ℂ) * χ (m:ZMod q)) -
      (if χ = 1 then (k:ℂ) else 0) := by
    intro k
    by_cases hc : χ = 1 <;> simp [g,hc,sum_sub_distrib,Nat.card_Icc]
  have hp := primTwistedConst_pos
  have hsum : (∑ m ∈ Icc 1 n, z^m * g m) =
      (∑ m ∈ Icc 1 n, z^m * ((w m : ℂ) * χ (m:ZMod q))) -
      (if χ = 1 then ∑ m ∈ Icc 1 n, z^m else 0) := by
    by_cases hc : χ = 1 <;> simp [g,hc,mul_sub,sum_sub_distrib]
  rw [← hsum]
  unfold err
  refine abel (by positivity) g z hz ?_ hn
  intro k hk hk'
  rw [he]
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk'
  refine (prime_est gr hY hQ hk (hkn.trans hN) χ).trans ?_
  gcongr


variable {q : ℕ} [NeZero q]

def classSum (n : ℕ) (z : ℂ) (r : (ZMod q)ˣ) : ℂ :=
  ∑ m ∈ Icc 1 n, if (r:ZMod q) = (m:ZMod q) then z^m * (w m : ℂ) else 0

lemma class_transform (n : ℕ) (z : ℂ) (χ : DirichletCharacter ℂ q) :
    (∑ r : (ZMod q)ˣ, χ (r:ZMod q) * classSum n z r) =
    ∑ m ∈ Icc 1 n, z^m * ((w m : ℂ) * χ (m:ZMod q)) := by
  unfold classSum
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  by_cases hm : IsUnit (m:ZMod q)
  · have he (r : (ZMod q)ˣ) : (r:ZMod q) = (m:ZMod q) ↔ r = hm.unit :=
      ⟨fun h => Units.ext h, fun h => by rw [h]; rfl⟩
    simp_rw [he]
    rw [sum_ite_eq',ite_eq_left (mem_univ _), IsUnit.unit_spec]
    ring
  · have he (r : (ZMod q)ˣ) : (r:ZMod q) ≠ (m:ZMod q) :=
      fun e => hm (e ▸ r.isUnit)
    simp [he, MulChar.map_nonunit χ hm]

theorem unit_energy (gr : GR) {n : ℕ} {Y : ℝ}
    (hY : 16 ≤ Y) (hQ : (q:ℝ) ≤ Y) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ Y)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ r : (ZMod q)ˣ, ‖classSum n z r - (∑ m ∈ Icc 1 n, z^m) / (q.totient:ℂ)‖^2 ≤
      err Y n z ^ 2 := by
  classical
  rw [Conjectures.Goldbach.StepWindowOwnedCharacterCenteredParseval]
  have ht : 0 < (q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [div_le_iff₀ ht]
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  refine (sum_le_sum (g:=fun _ => err Y n z ^ 2) ?_).trans_eq ?_
  · intro χ _
    rw [class_transform]
    exact pow_le_pow_left₀ (norm_nonneg _) (twisted gr hY hQ hn hN z hz χ) _
  · rw [sum_const,card_univ,hc,nsmul_eq_mul,mul_comm]

end
end Pos15Prime




namespace Pos15Model
open Finset Pos15Center Pos15Prime
noncomputable section
variable {q b n R : ℕ} [NeZero q]

def primitive (d : ℕ) := (range d).filter (fun a => d.Coprime a)

lemma prim_card (d : ℕ) : (primitive d).card = d.totient :=
  (Nat.totient_eq_card_coprime d).symm

lemma unique {a d : ℕ} (hd : 0 < d) (ha : d.Coprime a) (h : b*d = a*q) :
    den q b = d ∧ num q b = a := by
  obtain ⟨hp,_,he,hc⟩ := reduced q b
  have hh : num q b * d = a * den q b := by
    apply Nat.eq_of_mul_eq_mul_right (NeZero.pos q)
    linear_combination den q b*h - d*he
  have eq : den q b = d := by
    apply Nat.dvd_antisymm
    · apply hc.symm.dvd_of_dvd_mul_left
      rw [hh]
      exact dvd_mul_left _ _
    · apply ha.dvd_of_dvd_mul_left
      rw [← hh]
      exact dvd_mul_left _ _
  rw [eq] at hh
  exact ⟨eq,Nat.eq_of_mul_eq_mul_right hd hh⟩

def mass (n : ℕ) (z : ℂ) := ∑ m ∈ Icc 1 n, z^m

def piece (q b d a n : ℕ) (z : ℂ) : ℂ :=
  coeff d * ∑ m ∈ Icc 1 n, z^m * (root q b / root d a)^m

def main (q b d a n : ℕ) (z : ℂ) : ℂ :=
  if den q b = d then (if num q b = a then coeff d * mass n z else 0) else 0

def approx (R q b n : ℕ) (z : ℂ) :=
  ∑ d ∈ Icc 1 R, ∑ a ∈ primitive d, piece q b d a n z

def loss (n : ℕ) (z : ℂ) := 1+(n:ℝ)*‖z-1‖

lemma piece_error (hb : b < q) (hn : 1 ≤ n) (z : ℂ) (hz : ‖z‖ = 1)
    {d a : ℕ} (hd : 0 < d) (ha : a ∈ primitive d) :
    ‖piece q b d a n z - main q b d a n z‖ ≤
      (1 / (d.totient:ℝ)) * (loss n z * (q*d:ℝ)) := by
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  have ha' := mem_range.mp ha
  unfold piece main
  by_cases he : b*d = a*q
  · obtain ⟨hk,hi⟩ := unique hd hc he
    have hr : root d a ≠ 0 := norm_ne_zero_iff.mp (by rw [root_norm]; norm_num)
    rw [ite_eq_left hk,ite_eq_left hi,(same hb ha').mpr he, div_self hr]
    simp only [one_pow,mul_one,mass,sub_self,norm_zero]
    unfold loss
    positivity
  have hm : (if den q b = d then (if num q b = a then coeff d * mass n z else 0) else 0) = 0 := by
    split_ifs with hk hi
    · exact (he (by rw [← hk,← hi]; exact (reduced q b).2.2.1)).elim
    all_goals rfl
  rw [hm,sub_zero,norm_mul]
  refine mul_le_mul (coeff_le d) ?_ (by positivity) (by positivity)
  have h := abel (by positivity : 0 ≤ ((q*d:ℕ):ℝ))
    (fun m => (root q b/root d a)^m) z hz (fun k _ _ => rational_cycle hb ha' he k) hn
  simpa only [Nat.cast_mul,loss] using h

lemma main_sum (hb : b < q) (R n : ℕ) (z : ℂ) :
    (∑ d ∈ Icc 1 R, ∑ a ∈ primitive d, main q b d a n z) =
      if den q b ≤ R then mean q b * mass n z else 0 := by
  obtain ⟨hp,_,_,hc⟩ := reduced q b
  have hi : num q b ∈ primitive (den q b) :=
    mem_filter.mpr ⟨mem_range.mpr (num_lt hb),hc.symm⟩
  rw [reduced_mean]
  simp only [main,← ite_sum_zero,sum_ite_eq,hi,mem_Icc,show 1 ≤ den q b from hp,true_and,
    ite_true]

theorem approximation (hb : b < q) (hn : 1 ≤ n) (R : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖approx R q b n z - (if den q b ≤ R then mean q b * mass n z else 0)‖ ≤
      loss n z * q * (R:ℝ)^2 := by
  rw [← main_sum hb,approx,← sum_sub_distrib]
  have hl : 0 ≤ loss n z := by unfold loss; positivity
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _d ∈ Icc 1 R, loss n z * q * R := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,hR⟩ := mem_Icc.mp hd
      rw [← sum_sub_distrib]
      refine (norm_sum_le ..).trans ((sum_le_sum (fun a ha => piece_error hb hn z hz hd ha)).trans ?_)
      rw [sum_const,prim_card,nsmul_eq_mul]
      have ht : (d.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
      calc
        _ = loss n z * q * d := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hR) (by positivity)
    _ = _ := by simp [Nat.card_Icc]; ring

def weight (R m : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 R, ∑ a ∈ primitive d, coeff d * (root d a)⁻¹^m

def transform (f : ℕ → ℂ) (n : ℕ) (u : ℂ) := ∑ m ∈ Icc 1 n, f m * u^m

lemma eval_approx (R q b n : ℕ) (z : ℂ) :
    transform (weight R) n (z * root q b) = approx R q b n z := by
  simp only [transform,weight,sum_mul,approx,piece,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro m _
  rw [mul_pow,div_pow,inv_pow,div_eq_mul_inv]
  ring

lemma mass_norm (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : ‖mass n z‖ ≤ n := by
  apply (norm_sum_le ..).trans
  simp [hz,Nat.card_Icc]

lemma sq_split (x y z : ℂ) : ‖x-z‖^2 ≤ 2*‖x-y‖^2 + 2*‖y-z‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x y z) 2).trans
  nlinarith [sq_nonneg (‖x-y‖-‖y-z‖)]

def bound (q R n : ℕ) (z : ℂ) : ℝ :=
  2*q*(loss n z * q * (R:ℝ)^2)^2 + 2*(n:ℝ)^2*((q.divisors.card:ℝ)^2/R)

theorem model_grid (q : ℕ) [NeZero q] (hn : 1 ≤ n) (hR : 1 ≤ R) (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ b ∈ range q, ‖transform (weight R) n (z * root q b) - mean q b * mass n z‖^2
      ≤ bound q R n z := by
  let U := loss n z * q * (R:ℝ)^2
  let T := fun b => if (R:ℝ) < den q b then ‖mean q b‖^2 else 0
  have ht : ∑ b ∈ range q, T b ≤ (q.divisors.card:ℝ)^2/R :=
    tail q R (by positivity)
  calc
    _ ≤ ∑ b ∈ range q, (2*U^2 + 2*(n:ℝ)^2*T b) := by
      apply sum_le_sum
      intro b hb
      let c := mean q b * mass n z
      let v := if den q b ≤ R then c else 0
      rw [eval_approx]
      refine (sq_split _ v _).trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (approximation (mem_range.mp hb) hn R z hz) _) (by norm_num)
      · by_cases h : den q b ≤ R
        · simp [v,c,T,h,not_lt.mpr h]
        · have h' : (R:ℝ) < den q b := by exact_mod_cast lt_of_not_ge h
          simp only [v,T,h,h',ite_false,ite_true,zero_sub,norm_neg,norm_mul,mul_pow]
          rw [mul_comm (‖mean q b‖^2),← mul_assoc]
          gcongr
          exact mass_norm n z hz
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
      unfold bound
      exact add_le_add (le_of_eq (by unfold U; ring)) (mul_le_mul_of_nonneg_left ht (by positivity))

end
end Pos15Model



namespace Pos15Prime
open Finset Pos15Add SpBWA ArithmeticFunction GoldbachDensityProgression
noncomputable section
variable {q : ℕ} [NeZero q]

def primes (n : ℕ) (z : ℂ) (b : ZMod q) :=
  ∑ m ∈ Icc 1 n, z^m * (w m : ℂ) * wave (b*(m:ZMod q))

def center (n : ℕ) (z : ℂ) (b : ZMod q) :=
  (∑ m ∈ Icc 1 n, z^m) / (q.totient:ℂ) * ∑ r : (ZMod q)ˣ, wave (b*(r:ZMod q))

def unitsPart (n : ℕ) (z : ℂ) (b : ZMod q) :=
  ∑ r : (ZMod q)ˣ, classSum n z r * wave (b*(r:ZMod q))

lemma units_formula (n : ℕ) (z : ℂ) (b : ZMod q) :
    unitsPart n z b = ∑ m ∈ Icc 1 n,
      if m.Coprime q then z^m * (w m : ℂ) * wave (b*(m:ZMod q)) else 0 := by
  unfold unitsPart classSum
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  by_cases hm : IsUnit (m:ZMod q)
  · have he (r : (ZMod q)ˣ) : (r:ZMod q) = (m:ZMod q) ↔ r = hm.unit :=
      ⟨fun h => Units.ext h, fun h => by rw [h]; rfl⟩
    simp_rw [he]
    rw [sum_ite_eq',ite_eq_left (mem_univ _),IsUnit.unit_spec,
        ite_eq_left ((ZMod.isUnit_iff_coprime m q).mp hm)]
  · have he (r : (ZMod q)ˣ) : (r:ZMod q) ≠ (m:ZMod q) :=
      fun e => hm (e ▸ r.isUnit)
    simp [he,mt (ZMod.isUnit_iff_coprime m q).mpr hm]

def bad (q n : ℕ) := Real.log q / Real.log 2 * Real.log n

lemma nonunits {n : ℕ} (hn : 1 ≤ n) (z : ℂ) (hz : ‖z‖ = 1) (b : ZMod q) :
    ‖primes n z b - unitsPart n z b‖ ≤ bad q n := by
  rw [primes,units_formula,← sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_
    (sum_vonMangoldt_not_coprime_le_logs q n (NeZero.pos q) hn))
  rw [sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show Icc 1 n ⊆ range (n+1) from fun i hi => by
      simp only [mem_range,mem_Icc] at *; omega)
    (fun i _ _ => by split; exact vonMangoldt_nonneg; exact le_rfl))
  apply sum_le_sum
  intro i _
  by_cases hc : i.Coprime q
  · split_ifs; simp_all
  by_cases hp : i.Prime
  · have hw : ‖wave (b*(i:ZMod q))‖ = 1 := by simp only [wave,ZMod.stdAddChar_apply,Circle.norm_coe]
    have hl : 0 ≤ Real.log (i:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    rw [ite_eq_right hc,sub_zero,norm_mul,hw,mul_one,norm_mul,norm_pow,hz,one_pow,one_mul,
      w,ite_eq_left hp,Complex.norm_of_nonneg hl,ite_eq_left hc,vonMangoldt_apply_prime hp]
  · simp [hc,hp,w]

theorem grid (gr : GR) {n : ℕ} {Y : ℝ}
    (hY : 16 ≤ Y) (hQ : (q:ℝ) ≤ Y) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ Y)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ b : ZMod q, ‖primes n z b - center n z b‖^2 ≤
      2 * q * (bad q n ^ 2 + err Y n z ^ 2) := by
  have hu : ∑ b : ZMod q, ‖unitsPart n z b - center n z b‖^2 ≤
      q * err Y n z ^ 2 := by
    let v := fun r : (ZMod q)ˣ => classSum n z r - (∑ m ∈ Icc 1 n, z^m) / (q.totient:ℂ)
    have he := isometry (fun r : (ZMod q)ˣ => (r:ZMod q)) (fun _ _ h => Units.ext h) v
    simp only [v,sub_mul,sum_sub_distrib,← mul_sum] at he
    unfold unitsPart center
    rw [he]
    exact mul_le_mul_of_nonneg_left (unit_energy gr hY hQ hn hN z hz) (by positivity)
  calc
    _ ≤ ∑ b : ZMod q, (2 * bad q n ^ 2 + 2 * ‖unitsPart n z b - center n z b‖^2) := by
      apply sum_le_sum
      intro b _
      have h := (norm_sub_le_norm_sub_add_norm_sub (primes n z b) (unitsPart n z b)
        (center n z b)).trans (add_le_add (nonunits hn z hz b) le_rfl)
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
        (by nlinarith [sq_nonneg (bad q n - ‖unitsPart n z b - center n z b‖)])
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_sum]
      linarith
end
end Pos15Prime


namespace Pos15Model
open Finset Pos15Prime Pos15Center GoldbachDensity
noncomputable section

def primeWeight (n : ℕ) : ℂ := SpBWA.w n
def diff (R : ℕ) (m : ℕ) := primeWeight m - weight R m

lemma prime_phase (q b n : ℕ) [NeZero q] (z : ℂ) :
    transform primeWeight n (z * root q b) = primes n z (b:ZMod q) := by
  apply sum_congr rfl
  intro m _
  have he : Pos15Add.wave ((b:ZMod q)*(m:ZMod q)) = root q b ^ m := by
    change rationalAdditivePhase q b (m:ZMod q) = _
    rw [rationalAdditivePhase_nat,root,← Complex.exp_nat_mul]
    congr 1
    ring
  rw [he,mul_pow,primeWeight]
  ring

lemma center_phase (q b n : ℕ) [NeZero q] (z : ℂ) :
    mean q b * mass n z = center n z (b:ZMod q) := by
  unfold mean mass center rationalAdditivePhase Pos15Add.wave
  ring

def gridCost (Y : ℝ) (q R n : ℕ) (z : ℂ) :=
  2*(2*q*(bad q n ^ 2 + err Y n z ^ 2)) + 2*bound q R n z

theorem difference (gr : SpBWA.GR) {q R n : ℕ} [NeZero q] {Y : ℝ}
    (hY : 16 ≤ Y) (hQ : (q:ℝ) ≤ Y) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ Y)
    (hR : 1 ≤ R) (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ b ∈ range q, ‖transform (diff R) n (z * root q b)‖^2 ≤ gridCost Y q R n z := by
  let F := fun b => transform primeWeight n (z * root q b)
  let G := fun b => transform (weight R) n (z * root q b)
  let H := fun b => mean q b * mass n z
  have hp : ∑ b ∈ range q, ‖F b - H b‖^2 ≤ 2*q*(bad q n ^ 2 + err Y n z ^ 2) := by
    refine le_trans (le_of_eq ?_) (grid gr hY hQ hn hN z hz)
    refine sum_bij' (fun b _ => (b:ZMod q)) (fun b _ => b.val) ?_ ?_ ?_ ?_ ?_
    · intro b _
      exact mem_univ _
    · intro b _
      exact mem_range.mpr b.val_lt
    · intro b hb
      exact ZMod.val_natCast_of_lt (mem_range.mp hb)
    · intro b _
      exact ZMod.natCast_zmod_val b
    · intro b _
      unfold F H
      rw [prime_phase,center_phase]
  calc
    _ ≤ ∑ b ∈ range q, (2*‖F b - H b‖^2 + 2*‖G b - H b‖^2) := by
      apply sum_le_sum
      intro b _
      have he : transform (diff R) n (z * root q b) = F b - G b := by
        simp only [F,G,transform,diff,sub_mul,sum_sub_distrib]
      rw [he,norm_sub_rev (G b)]
      exact sq_split _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
        (mul_le_mul_of_nonneg_left (model_grid q hn hR z hz) (by norm_num))

end
end Pos15Model


namespace Pos15Model
open Finset
theorem fixed {q R n : ℕ} [NeZero q] {Y : ℝ}
    (hY : 16 ≤ Y) (hQ : (q:ℝ) ≤ Y) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ Y)
    (hR : 1 ≤ R) (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ b ∈ range q, ‖transform (diff R) n (z * root q b)‖^2 ≤ gridCost Y q R n z :=
  difference Pos15Input.gr hY hQ hn hN hR z hz
end Pos15Model


namespace Pos15Model
open Finset Pos15Center
open scoped ComplexConjugate
noncomputable section

lemma near_value {n R d a : ℕ} (hn : 1 ≤ n) (hd : d ∈ Icc 1 R) (ha : a ∈ primitive d) :
    ‖transform (weight R) n (root d a)‖ ≤
      1/(d.totient:ℝ)*n + (R:ℝ)^3 := by
  obtain ⟨hd,hR⟩ := mem_Icc.mp hd
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  let _ : NeZero d := ⟨by omega⟩
  have h := approximation (mem_range.mp ha) hn R 1 norm_one
  have he := (unique (b:=a) (q:=d) hd hc rfl).1
  have hx := center_eq (dvd_refl d) a a rfl hc.symm
  rw [he,ite_eq_left hR,hx,← eval_approx,one_mul] at h
  apply (norm_le_norm_sub_add _ (coeff d * mass n 1)).trans
  rw [add_comm,norm_mul]
  refine add_le_add (mul_le_mul (coeff_le _) (mass_norm _ _ norm_one) (by positivity) (by positivity))
    (h.trans ?_)
  simp only [loss,sub_self,norm_zero,mul_zero,add_zero,one_mul]
  rw [show (R:ℝ)^3 = R*(R:ℝ)^2 by ring]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (by positivity)

lemma pairing (R n : ℕ) :
    (↑(∑ m ∈ Icc 1 n, ‖weight R m‖^2 : ℝ) : ℂ) =
    ∑ d ∈ Icc 1 R, ∑ a ∈ primitive d, conj (coeff d) * transform (weight R) n (root d a) := by
  have hroot (d a : ℕ) : (conj (root d a))⁻¹ = root d a := by
    have h : root d a * conj (root d a) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,root_norm]
      norm_num
    exact inv_eq_of_mul_eq_one_left h
  have h (m : ℕ) : (↑(‖weight R m‖^2 : ℝ) : ℂ) =
      ∑ d ∈ Icc 1 R, ∑ a ∈ primitive d, conj (coeff d) * (weight R m * root d a ^ m) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    conv_lhs => rhs; unfold weight
    simp only [map_sum,map_mul,map_pow,map_inv₀,hroot,mul_sum]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro a _
    ring
  rw [Complex.ofReal_sum]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  simp only [transform,mul_sum]

theorem energy {R n : ℕ} (hr : 0 < R) (hn : 1 ≤ n) :
    ∑ m ∈ Icc 1 n, ‖weight R m‖^2 ≤
      Real.exp 1 * (1+Real.log (R:ℝ)) * n + (R:ℝ)^4 := by
  have hn0 : 0 ≤ ∑ m ∈ Icc 1 n, ‖weight R m‖^2 := by positivity
  have he := congrArg Norm.norm (pairing R n)
  rw [Complex.norm_real,Real.norm_of_nonneg hn0] at he
  rw [he]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ d ∈ Icc 1 R, (1/(d.totient:ℝ)*n + (R:ℝ)^3) := by
      apply sum_le_sum
      intro d hd
      have ht : 0 < (d.totient:ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hd).1
      refine (norm_sum_le ..).trans ?_
      calc
        _ ≤ ∑ _a ∈ primitive d, 1/(d.totient:ℝ)*(1/(d.totient:ℝ)*n + (R:ℝ)^3) := by
          apply sum_le_sum
          intro a ha
          rw [norm_mul,Complex.norm_conj]
          exact mul_le_mul (coeff_le _) (near_value hn hd ha) (norm_nonneg _) (by positivity)
        _ = _ := by rw [sum_const,prim_card,nsmul_eq_mul]; field_simp
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_right (SpBWA.harmonicBound R hr) (by positivity)) ?_
      simp [Nat.card_Icc]; exact le_of_eq (by ring)

end
end Pos15Model


namespace Pos15Model
open Finset Pos15Center Pos15Prime
noncomputable section

lemma mean_energy (q n : ℕ) [NeZero q] (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ b ∈ range q, ‖mean q b * mass n z‖^2 ≤ 2*(n:ℝ)^2*(q.divisors.card:ℝ)^2 := by
  have ht := tail q (1/2) (by norm_num)
  have hh (b : ℕ) : (1:ℝ)/2 < den q b := by
    have h : (1:ℝ) ≤ den q b := by exact_mod_cast (reduced q b).1
    linarith
  simp only [hh,ite_true] at ht
  simp only [norm_mul,mul_pow,← sum_mul]
  exact (mul_le_mul ht (pow_le_pow_left₀ (norm_nonneg _) (mass_norm n z hz) 2)
    (by positivity) (by positivity)).trans_eq (by ring)

lemma sum_norm {q : ℕ} (F G : ℕ → ℂ) {B C : ℝ}
    (h : ∑ b ∈ range q, ‖F b-G b‖^2 ≤ B) (g : ∑ b ∈ range q, ‖G b‖^2 ≤ C) :
    ∑ b ∈ range q, ‖F b‖^2 ≤ 2*B+2*C := by
  have h' := add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum,mul_sum,← sum_add_distrib] at h'
  refine le_trans (sum_le_sum ?_) h'
  intro b _
  simpa only [sub_zero] using sq_split (F b) (G b) 0

theorem weight_grid {q R n : ℕ} [NeZero q] (hn : 1 ≤ n) (hR : 1 ≤ R)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ b ∈ range q, ‖transform (weight R) n (z * root q b)‖^2 ≤
      2*bound q R n z + 2*(2*(n:ℝ)^2*(q.divisors.card:ℝ)^2) :=
  sum_norm _ _ (model_grid q hn hR z hz) (mean_energy q n z hz)

theorem prime_grid {q R n : ℕ} [NeZero q] {Y : ℝ}
    (hY : 16 ≤ Y) (hQ : (q:ℝ) ≤ Y) (hn : 1 ≤ n) (hN : (n:ℝ) ≤ Y)
    (hR : 1 ≤ R) (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ b ∈ range q, ‖transform primeWeight n (z * root q b)‖^2 ≤
      2*gridCost Y q R n z + 2*(2*bound q R n z + 2*(2*(n:ℝ)^2*(q.divisors.card:ℝ)^2)) := by
  refine sum_norm _ _ ?_ (weight_grid hn hR z hz)
  have h := fixed hY hQ hn hN hR z hz
  simpa only [transform,diff,sub_mul,sum_sub_distrib] using h

theorem prime_energy (n : ℕ) :
    ∑ i ∈ Icc 1 n, ‖primeWeight i‖^2 ≤ n * Real.log n ^ 2 := by
  calc
    _ ≤ ∑ _i ∈ Icc 1 n, Real.log n ^ 2 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,h⟩ := mem_Icc.mp hi
      by_cases hp : i.Prime
      · have hl : 0 ≤ Real.log (i:ℝ) := Real.log_nonneg (by exact_mod_cast hi)
        rw [primeWeight,SpBWA.w,ite_eq_left hp,Complex.norm_of_nonneg hl]
        exact pow_le_pow_left₀ hl (Real.log_le_log (by positivity) (by exact_mod_cast h)) _
      · simp only [primeWeight,SpBWA.w,ite_eq_right hp,Complex.ofReal_zero,norm_zero]
        exact pow_le_pow_left₀ le_rfl (Real.log_nonneg (by exact_mod_cast hi.trans h)) _
    _ = _ := by simp [Nat.card_Icc]

end
end Pos15Model
