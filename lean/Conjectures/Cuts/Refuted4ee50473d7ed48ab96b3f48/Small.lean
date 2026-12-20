import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.SmallSieve

/-!
An AP window of length 2^(t²) survives any eight forbidden classes per
prime in [11,t^100]. The truncation depth is t and the two errors are
each at most the window length divided by 1024 t.
-/

namespace Drift.Small

open Finset Filter
variable {t H E y r : ℕ} {P : Finset ℕ} {B : ℕ → Finset ℕ}

theorem third_bound (h : 105 * t^100 ≤ 2^(t / 32)) (ht : 1 ≤ t) :
    105 * (t^100)^t ≤ 2^(t^2/16) := by
  calc
    _ ≤ 105^t * (t^100)^t := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
    _ = (105 * t^100)^t := (mul_pow ..).symm
    _ ≤ (2^(t/32))^t := Nat.pow_le_pow_left h _
    _ = 2^((t/32)*t) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      ((Nat.mul_comm (t/32) t).le.trans
        ((Nat.mul_div_le_mul_div_assoc t t 32).trans (by rw [sq]; omega)))

theorem first_error (ht : 32 ≤ t) (hm : 105 * t^100 ≤ 2^(t/32))
    (hr : 1024 * t^2 ≤ 2^t) (hp : P.card ≤ t^100) :
    1024 * t * (2^(t^2 - t^2/8) * (1+8*P.card)^t) ≤ 2^(t^2) := by
  have h₁ : 1+8*P.card ≤ 2^(t/32) := by
    have hx : 1 ≤ t^100 := Nat.one_le_pow 100 _ (by omega)
    omega
  have h₂ : 1024*t ≤ 2^t := (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans hr
  have h₃ : (t/32)*t ≤ t^2/32 := by
    rw [sq, Nat.mul_comm (t/32) t]
    exact Nat.mul_div_le_mul_div_assoc _ _ _
  have h₄ : 32*t ≤ t^2 := by rw [sq]; exact Nat.mul_le_mul_right _ ht
  calc
    _ ≤ 2^t * (2^(t^2 - t^2/8) * (2^(t/32))^t) :=
      Nat.mul_le_mul h₂ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
    _ = 2^(t + ((t^2 - t^2/8) + (t/32)*t)) := by
      rw [pow_add, pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem error_bound (hr : 1024 * t^2 ≤ 2^t) (hp : cost P ≤ t)
    (he : 1024 * t * (E * (1+8*P.card)^t) ≤ H) :
    1024 * (t:ℝ) * errors H E 105 t P ≤ 2 * H := by
  have h₁ : 1024 * (t:ℝ) * ((E:ℝ) * (1+8*(P.card:ℝ))^t) ≤ H := by
    exact_mod_cast he
  have hH : (H:ℝ) / (Nat.totient 105:ℝ) ≤ (H:ℝ) :=
    div_le_self (by positivity) (by exact_mod_cast Nat.totient_pos.mpr (by decide : 0 < 105))
  have h₂ : 1024 * (t:ℝ) * ((H:ℝ) / (Nat.totient 105:ℝ) * cost P / 2^t) ≤ H := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ ≤ 1024 * (t:ℝ) * ((H:ℝ)*t) := mul_le_mul_of_nonneg_left
        (mul_le_mul hH hp (zero_le_one.trans (cost_ge P)) (by positivity)) (by positivity)
      _ = (H:ℝ) * (1024 * (t:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by positivity)
  rw [errors, mul_add, two_mul]
  exact add_le_add h₁ h₂

theorem main_bound (hp : ∀ q ∈ P, q.Prime ∧ 11 ≤ q ∧ (B q).card ≤ 8)
    (hc : cost P ≤ t) (H : ℕ) :
    (H:ℝ) ≤ 105 * (t:ℝ) * model H 105 B P := by
  obtain ⟨hn,_,hu⟩ := clean_bounds hp
  have ht := hu.trans (mul_le_mul_of_nonneg_left hc hn)
  have he : (H:ℝ) ≤ 105 * ((H:ℝ) / (Nat.totient 105:ℝ)) := by
    rw [mul_div_left_comm]
    have hh : (1:ℝ) ≤ 105 / (Nat.totient 105:ℝ) := by
      apply (one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by decide)))).mpr
      exact_mod_cast Nat.totient_le 105
    exact le_mul_of_one_le_right (by positivity) hh
  calc
    _ ≤ (H:ℝ) * (clean B P * t) := le_mul_of_one_le_right (by positivity) ht
    _ ≤ 105 * ((H:ℝ) / (Nat.totient 105:ℝ)) * (clean B P * t) :=
      mul_le_mul_of_nonneg_right he (zero_le_one.trans ht)
    _ = _ := by rw [model]; ring

theorem count_mass (ht : 1 ≤ t) (hy : y ≤ 2^(400*t^2)) (P : Finset ℕ)
    (r : ℕ) (B : ℕ → Finset ℕ) :
    mass y (2^(t^2)) r 105 B P ≤
      401 * (t:ℝ)^2 * ((vals y (2^(t^2)) r 105 B P).card:ℝ) := by
  have ht' : 1 ≤ t^2 := Nat.one_le_pow _ _ ht
  have hbound (p : ℕ) (h : p ∈ vals y (2^(t^2)) r 105 B P) :
      Real.log p ≤ 401 * (t:ℝ)^2 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hu : p ≤ 2^(401*t^2) := by
      calc
        _ ≤ y + 2^(t^2) := (mem_Ioc.mp h₁).2
        _ ≤ 2^(400*t^2) + 2^(400*t^2) :=
          Nat.add_le_add hy (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2^(400*t^2 + 1) := by rw [pow_succ 2 (400*t^2), mul_two]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ Real.log ((2:ℝ)^(401*t^2)) :=
        Real.log_le_log (Nat.cast_pos.mpr h₂.1.pos) (by exact_mod_cast hu)
      _ = ((401*t^2:ℕ):ℝ) * Real.log 2 := Real.log_pow ..
      _ ≤ ((401*t^2:ℕ):ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _)
          ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
      _ = _ := by push_cast; rfl
  rw [mass]
  exact (sum_le_sum hbound).trans (by rw [sum_const, nsmul_eq_mul, mul_comm])

theorem coprime_initial {q : ℕ} (hp : q.Prime) (h₁ : 11 ≤ q) : Nat.Coprime 105 q := by
  rw [show (105:ℕ) = 3*5*7 by decide]
  exact ((Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)).mul_left
    ((Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (by omega)) |>.mul_left
    ((Nat.coprime_primes (by decide : Nat.Prime 7) hp).mpr (by omega))

set_option maxHeartbeats 600000 in
theorem many : ∀ᶠ t : ℕ in atTop, Supply t := by
  filter_upwards [eventually_ge_atTop 100, exp_dom 105 100 32 (by decide),
    exp_dom 1024 2 1 (by decide), cost_bound] with t ht h₁ h₂ h₃
  rw [Nat.div_one] at h₂
  intro y r hlow hhigh hr hap B hb
  let P := (Icc 11 (t^100)).filter Nat.Prime
  let H := (2:ℕ)^(t^2)
  have hp (q : ℕ) (h : q ∈ P) : q.Prime ∧ 11 ≤ q ∧ q ≤ t^100 := by
    obtain ⟨hd,hq⟩ := mem_filter.mp h
    exact ⟨hq,mem_Icc.mp hd⟩
  have hc := h₃ P (fun q h => ⟨(hp q h).1,(hp q h).2.2⟩)
  have hcard : P.card ≤ t^100 :=
    (card_le_card (filter_subset ..)).trans (by rw [Nat.card_Icc]; omega)
  have h4 (q : ℕ) (h : q ∈ P) := hb q (hp q h).1 (hp q h).2.1 (hp q h).2.2
  have hmain := main_bound (fun q h => ⟨(hp q h).1, (hp q h).2.1,h4 q h⟩) hc H
  have herr := error_bound h₂ hc (first_error (by omega) h₁ h₂ hcard)
  have ht₁ : 1 ≤ t := by omega
  have hdev := truncation (B := B) (Q := P) hap (Nat.one_le_pow _ _ ht₁) (by decide)
    (third_bound h₁ ht₁) hr (fun q h => by
      obtain ⟨a,b,c⟩ := hp q h
      exact ⟨a,b,c.trans hlow.le,c,coprime_initial a b,h4 q h⟩)
  unfold dev at hdev
  have hdev' := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hdev).2
    (show (0:ℝ) ≤ 1024 * (t:ℝ) by positivity)
  have hgood : (H:ℝ) ≤ 512 * (t:ℝ) * mass y H r 105 B P := by
    change 1024 * (t:ℝ) * errors H (2^(t^2-t^2/8)) 105 t P ≤ 2 * H at herr
    linarith only [hmain, herr, hdev', Nat.cast_nonneg (α := ℝ) H]
  let v := (vals y H r 105 B P).card
  change H ≤ t^6 * v
  have hu : (H:ℝ) ≤ (512*401) * (t:ℝ)^3 * (v:ℝ) := by
    refine hgood.trans ?_
    calc
      _ ≤ 512 * (t:ℝ) * (401 * (t:ℝ)^2 * (v:ℝ)) :=
        mul_le_mul_of_nonneg_left (count_mass ht₁ hhigh P r B) (by positivity)
      _ = _ := by ring
  have hnu : H ≤ 512*401*t^3*v := by exact_mod_cast hu
  have hw : 512*401 ≤ t^3 := (show 512*401 ≤ 100^3 by decide).trans (Nat.pow_le_pow_left ht 3)
  refine hnu.trans (Nat.mul_le_mul_right _ ?_)
  exact (Nat.mul_le_mul_right _ hw).trans (by rw [← pow_add])

end Drift.Small
