import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Window
import Conjectures.Goldbach.BuchstabD1aMultibandL1.LocalTiles

/- The rough indicator is zeta convolved with Moebius on smooth
integers. Outside the exceptional set the smooth divisor is small.
The remaining variable then necessarily lies in the long range. -/
noncomputable section
namespace L4Edge
open Finset ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped Classical ArithmeticFunction.zeta ArithmeticFunction.Moebius

variable {H N n d f : ℕ} {m : ℝ}

private def smoothMu (H : ℕ) : Ar := (μ : Ar).pmul (smoothMask (r3Primes H : Set ℕ))
private def littleMu (H : ℕ) : Ar := clip (smoothMu H) fun f => (f:ℝ) ≤ r3Y H

private theorem back_eq (H : ℕ) :
    back (ablRoughPrimeBound (H:ℝ)) = smoothMu H * (ζ : Ar) := by
  rw [smoothMu,mul_comm,zeta_moebius_smoothMask]
  ext n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  rw [back,ar_apply hn,roughMask_apply]
  apply if_congr _ rfl rfl
  constructor
  · intro h
    refine ⟨hn.ne',fun p hp hd hu => ?_⟩
    exact (h p (hp.mem_primeFactors hd hn.ne')).not_ge (Nat.mem_primesLE.mp hu).1
  · intro h p hp
    exact lt_of_not_ge fun hu =>
      h.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        (Nat.mem_primesLE.mpr ⟨hu,Nat.prime_of_mem_primeFactors hp⟩)

private theorem mu_bound (H f : ℕ) : |littleMu H f| ≤ 1 := by
  rw [littleMu,clip_eq,smoothMu,pmul_apply,smoothMask_apply]
  split_ifs <;> simp only [mul_zero,mul_one,abs_zero]
  all_goals try exact zero_le_one
  change |((μ f : ℤ) : ℝ)| ≤ 1
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=f)

private theorem zeta_long_bound (H n : ℕ) : |WangS7.r7Long H (ζ : Ar) n| ≤ 1 := by
  by_cases hn : n ≤ WangS7.r7Cut H
  · simp [WangS7.r7Long,hn]
  have hn' := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge hn))
  simp [WangS7.r7Long,hn,hn']

private theorem conv_bound {a b : Ar} {c : ℝ} (ha : ∀ d ∈ n.divisors, |a d| ≤ c)
    (hb : ∀ f, |b f| ≤ 1) : |(a*b) n| ≤ (n.divisors.card:ℝ) * c := by
  rw [conv_apply]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hu (d : ℕ) (hd : d ∈ n.divisors) : |a d * b (n/d)| ≤ c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (ha d hd)
  exact (sum_le_sum hu).trans_eq (by rw [sum_const,nsmul_eq_mul])

private theorem small_factor (h : Window H N m) (hn : n ∈ Ioc 0 H) (hr : n ∉ r3Rare H)
    (hf : 0 < f) (hfn : f ∣ n) (hu : smoothMu H f ≠ 0) :
    littleMu H f = smoothMu H f ∧ expo H f ≤ 1/1000000 := by
  have hs : smoothMask (r3Primes H : Set ℕ) f ≠ 0 := by
    intro ht
    exact hu (by rw [smoothMu,pmul_apply,ht,mul_zero])
  have hb : (f:ℝ) ≤ r3Y H := le_of_not_gt fun ht =>
    hr (abl_mem_highSmoothModuli_of_smoothFactor hn hfn ht hs)
  refine ⟨by rw [littleMu,clip_eq,ite_eq_left hb],?_⟩
  have hh : (1:ℝ) < H := by exact_mod_cast h.big
  have he := Real.log_le_log (by positivity : (0:ℝ) < f) hb
  rw [r3Y,Real.log_rpow (by positivity)] at he
  exact (div_le_iff₀ (Real.log_pos hh)).mpr he

private theorem tiny_eq (h : Window H N m) (hn : n ∈ Ioc 0 H) (hr : n ∉ r3Rare H)
    (he : 1-delta ≤ expo H n) :
    let z := ablRoughPrimeBound (H:ℝ)
    (front N m z * littleMu H * WangS7.r7Long H (ζ : Ar)) n =
      (front N m z * back z) n := by
  dsimp only
  rw [back_eq,mul_assoc,conv_apply,conv_apply]
  refine sum_congr rfl fun d hd => ?_
  by_cases hfront : front N m (ablRoughPrimeBound (H:ℝ)) d = 0
  · rw [hfront,zero_mul,zero_mul]
  have ht : expo N d < m := by
    by_contra ht
    exact hfront (by simp [front,ar_eq,ht])
  congr 1
  rw [conv_apply,conv_apply]
  refine sum_congr rfl fun f hf => ?_
  by_cases hu : smoothMu H f = 0
  · simp [littleMu,clip_eq,hu]
  have hd' := Nat.pos_of_mem_divisors hd
  have hf' := Nat.pos_of_mem_divisors hf
  have hn' := (mem_Ioc.mp hn).1
  have heq : d*f*(n/d/f) = n := by
    rw [Nat.mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hf),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have hfn : f ∣ n := heq ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨hmu,hsize⟩ := small_factor h hn hr hf' hfn hu
  have hx : 0 < n/d/f := Nat.pos_of_mul_pos_left (show 0 < d*f*(n/d/f) by rwa [heq])
  have hlong := h.long hd' hf' ht hsize (n:=n/d/f) (by rwa [heq]) hx
  have hcut : WangS7.r7Cut H < n/d/f :=
    (Nat.cast_lt (α:=ℝ)).mp ((Nat.floor_le (by positivity)).trans_lt hlong)
  rw [hmu]
  exact congrArg (smoothMu H f * ·) (ite_eq_right hcut.not_ge)

theorem tiny_front {H N : ℕ} {m : ℝ} (h : Window H N m) :
    let z := ablRoughPrimeBound (H:ℝ)
    ∃ B : Ar, R3Cofactor N B 2 ∧
      (∀ n : ℕ, 0 < n → |(B * WangS7.r7Long H (ζ : Ar)) n| ≤ (n.divisors.card:ℝ)^2) ∧
      (∀ n : ℕ, n ∈ Ioc 0 H → n ∉ r3Rare H → 1-delta ≤ expo H n →
        (B * WangS7.r7Long H (ζ : Ar)) n = (front N m z * back z) n) := by
  let z := ablRoughPrimeBound (H:ℝ)
  let B := front N m z * littleMu H
  have hb (n : ℕ) : |B n| ≤ (n.divisors.card:ℝ) :=
    (conv_bound (n:=n) (fun d _ => front_abs h.level z d) (mu_bound H)).trans_eq (mul_one _)
  refine ⟨B,?_,?_,fun _ hn hr he => tiny_eq h hn hr he⟩
  · intro n hn _
    have ht := tau_one hn
    refine (hb n).trans ?_
    exact (le_self_pow₀ ht (by decide : (2:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (Real.log_natCast_nonneg N)))
  · intro n hn
    rw [sq]
    refine conv_bound ?_ (zeta_long_bound H)
    intro d hd
    exact (hb d).trans (Nat.cast_le.mpr
      (card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.dvd_of_mem_divisors hd))))

end L4Edge
end
