import Mathlib

/- Finite Fourier lemmas adapted from jinyouzhi, FerrCenteredPrimeFejerLeakage
   (Goldbach-Proofs, commit fd851672a3cb57fcbdda171c7b8ff0ab212b592b). -/

section
noncomputable section
namespace FejerLeak
open Finset

def m (n : ℕ) := 4*n+1
def J (n : ℕ) := Finset.range (m n)
def P (n : ℕ) := (Finset.range n).filter Nat.Prime
def w (p : ℕ) := Real.log (p : ℝ)
def e (t : ℝ) := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
def x (n p : ℕ) := (2 * (p : ℝ) - (n : ℝ)) / (m n : ℝ)
def Z (n k : ℕ) := ∑ p ∈ P n, (w p : ℂ) * e (x n p * (k : ℝ))

end FejerLeak
end
end

section
noncomputable section
namespace FejerLeak
open Finset
open scoped ComplexConjugate

lemma e_form (x : ℝ) :
    e x = Complex.exp ((x : ℂ) * (2 * Real.pi * Complex.I)) := by
  unfold e
  push_cast
  congr 1
  ring

@[simp] lemma e_zero : e 0 = 1 := by simp [e]
lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e_form, Complex.ofReal_add, add_mul, Complex.exp_add]
lemma e_neg (x : ℝ) : e (-x) = conj (e x) := by
  rw [e_form, e_form, ← Complex.exp_conj]; simp [map_ofNat]
lemma e_nat (x : ℝ) (k : ℕ) : e (x*k) = e x ^ k := by
  rw [e_form, e_form, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma orth (M : ℕ) (H : ℤ) (hm : 0 < M) (hl : -(M:ℤ) < H) (hu : H < M) :
    (∑ k ∈ range M, e ((H:ℝ) / (M:ℝ) * k)) = if H = 0 then (M:ℂ) else 0 := by
  by_cases hh : H = 0
  · simp [hh]
  rw [ite_eq_right hh]
  let a := (H:ℝ) / M
  have hne : e a ≠ 1 := by
    rw [ne_eq,e_form, Complex.exp_eq_one_iff]
    rintro ⟨z,hz⟩
    have ha : a = (z:ℝ) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast]
      exact mul_right_cancel₀ Complex.two_pi_I_ne_zero hz
    have hl' : (-1:ℝ) < a := (lt_div_iff₀ (by positivity : (0:ℝ) < M)).mpr
      (by rw [neg_one_mul]; exact_mod_cast hl)
    have hu' : a < 1 := (div_lt_iff₀ (by positivity : (0:ℝ) < M)).mpr
      (by rw [one_mul]; exact_mod_cast hu)
    rw [ha] at hl' hu'
    have hz1 : -1 < z := by exact_mod_cast hl'
    have hz2 : z < 1 := by exact_mod_cast hu'
    have hz0 : z = 0 := by omega
    simp [hz0,a,hm.ne'] at ha
    exact hh ha
  have hpow : e a ^ M = 1 := by
    rw [← e_nat, show a * M = H by unfold a; field_simp, e_form, Complex.ofReal_intCast]
    exact Complex.exp_int_mul_two_pi_mul_I _
  simp_rw [e_nat]
  exact (mul_eq_zero.mp ((geom_sum_mul (e a) M).trans (sub_eq_zero.mpr hpow))).resolve_right
    (sub_ne_zero.mpr hne)

end FejerLeak
end
end

section
noncomputable section
namespace FejerLeak
open Finset
open scoped ComplexConjugate

lemma triple8 {V : Type*} [AddCommMonoid V] {f : ℕ → ℕ → ℕ → V} (s t : Finset ℕ) :
    (∑ k ∈ s, ∑ i ∈ t, ∑ j ∈ t, f k i j) =
    ∑ i ∈ t, ∑ j ∈ t, ∑ k ∈ s, f k i j := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => Finset.sum_comm

lemma fct_cnt_nat (H M d : ℕ) :
    (∑ i ∈ range H, ∑ j ∈ range H, if (i:ℤ) - j + d = 0 then (M:ℂ) else 0) =
      (M:ℂ) * ((max 0 ((H:ℝ) - d) : ℝ):ℂ) := by
  have he (i j : ℕ) : (i:ℤ) - j + d = 0 ↔ i + d = j := by omega
  have hr : (range H).filter (fun i => i+d ∈ range H) = range (H-d) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp_rw [he,sum_ite_eq]
  rw [← sum_filter,hr,sum_const,card_range,nsmul_eq_mul,mul_comm]
  by_cases hd : d ≤ H
  · rw [max_eq_right (sub_nonneg.mpr (by exact_mod_cast hd)),Nat.cast_sub hd]
    push_cast
    rfl
  · have hx : (H:ℝ) ≤ d := by exact_mod_cast (by omega : H ≤ d)
    rw [max_eq_left (sub_nonpos.mpr hx),Nat.sub_eq_zero_of_le (by omega : H ≤ d)]
    simp

lemma fct_cnt (H M : ℕ) (d : ℤ) :
    (∑ i ∈ range H, ∑ j ∈ range H, if (i:ℤ) - j + d = 0 then (M:ℂ) else 0) =
      (M:ℂ) * ((max 0 ((H:ℝ) - |(d:ℝ)|) : ℝ):ℂ) := by
  by_cases hd : 0 ≤ d
  · have hx : (0:ℝ) ≤ d := by exact_mod_cast hd
    rw [abs_of_nonneg hx]
    have hh : (d.toNat:ℝ) = (d:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hd
    have hh' := fct_cnt_nat H M d.toNat
    rw [Int.toNat_of_nonneg hd,hh] at hh'
    exact hh'
  · have hx : (d:ℝ) ≤ 0 := by exact_mod_cast (show d ≤ 0 by omega)
    have he (i j : ℕ) : (j:ℤ) - i + d = 0 ↔ (i:ℤ) - j + ↑(-d).toNat = 0 := by omega
    rw [Finset.sum_comm,abs_of_nonpos hx]
    simp_rw [he]
    have hh : ((-d).toNat:ℝ) = ((-d:ℤ):ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -d)
    rw [fct_cnt_nat,hh,Int.cast_neg]

def fk8 (n H k : ℕ) : ℝ :=
  ‖∑ j ∈ range H, e ((j:ℝ)*(k:ℝ)/(m n:ℝ))‖^2

lemma fct_norm (n H k : ℕ) : (fk8 n H k:ℂ) =
    ∑ i ∈ range H, ∑ j ∈ range H,
      e ((i:ℝ)*(k:ℝ)/(m n:ℝ)) * e (-((j:ℝ)*(k:ℝ)/(m n:ℝ))) := by
  rw [fk8, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
  simp_rw [← e_neg]

end FejerLeak
end

noncomputable section
namespace FejerLeak
open Finset

lemma fct_pair (n H p q : ℕ) (hp : p < n) (hq : q < n) (hH : H ≤ n) :
    (∑ k ∈ J n, (fk8 n H k:ℂ) * (e (x n p * k) * e (x n q * k))) =
      (m n:ℂ) * ((max 0 ((H:ℝ) - 2 * |(p:ℝ) + q - n|) : ℝ):ℂ) := by
  let d := (2:ℤ) * ((p:ℤ) + q - n)
  have ha : |(d:ℝ)| = 2 * |(p:ℝ) + q - n| := by
    unfold d
    push_cast
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← ha, ← fct_cnt]
  simp_rw [fct_norm,sum_mul]
  rw [triple8]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rw [← orth (m n) ((i:ℤ) - j + d) (by unfold m;omega)
      (by unfold m d;omega) (by unfold m d;omega)]
  refine sum_congr rfl fun k _ => ?_
  simp only [← e_add]
  congr 1
  unfold x d
  push_cast
  ring

lemma fct_main (n H : ℕ) (hH : H ≤ n) :
    (∑ k ∈ J n, (fk8 n H k : ℂ) * (Z n k)^2) =
      (((m n:ℝ) * ∑ p ∈ P n, ∑ q ∈ P n, w p * w q *
        max 0 ((H:ℝ) - 2 * |(p:ℝ) + q - n|) : ℝ):ℂ) := by
  have hx (k : ℕ) : (fk8 n H k : ℂ) * (Z n k)^2 =
      ∑ p ∈ P n, ∑ q ∈ P n, ((w p * w q : ℝ):ℂ) *
        ((fk8 n H k:ℂ) * (e (x n p * k) * e (x n q * k))) := by
    rw [sq, Z, sum_mul_sum]
    simp only [mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by push_cast;ring
  simp_rw [hx]
  rw [triple8,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [← mul_sum, fct_pair n H p q (mem_range.mp (mem_filter.mp hp).1)
    (mem_range.mp (mem_filter.mp hq).1) hH, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [Complex.ofReal_mul]
  ring

end FejerLeak
end


noncomputable section
namespace FejerLeak
open Finset

private theorem normalized (n h : ℕ) (hh : 2 * h ≤ n) :
    (∑ k ∈ J n, fk8 n (2*h) k * ((Z n k)^2).re) / (2*(m n:ℝ)) =
      ∑ p ∈ P n, ∑ q ∈ P n,
        w p * w q * max 0 ((h:ℝ) - |(p:ℝ) + q - n|) := by
  have hf := congrArg Complex.re (fct_main n (2*h) hh)
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, Nat.cast_mul, Nat.cast_ofNat] at hf
  rw [hf]
  have hscale (a b : ℝ) : max 0 (2*a - 2*b) = 2 * max 0 (a-b) := by
    by_cases hab : a ≤ b
    · rw [max_eq_left (by linarith), max_eq_left (by linarith : a-b ≤ 0)]
      ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith : 0 ≤ a-b)]
      ring
  simp_rw [hscale]
  have hsum :
      (∑ p ∈ P n, ∑ q ∈ P n,
         w p * w q * (2 * max 0 ((h:ℝ) - |(p:ℝ) + q - n|))) =
       2 * ∑ p ∈ P n, ∑ q ∈ P n,
         w p * w q * max 0 ((h:ℝ) - |(p:ℝ) + q - n|) := by
    simp only [mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    ring
  rw [hsum]
  have hm : (0:ℝ) < m n := by unfold m; positivity
  field_simp

private theorem abs_is_nat (p q n : ℕ) : ∃ d : ℕ, (d:ℝ) = |(p:ℝ)+q-n| := by
  let z : ℤ := (p:ℤ)+q-n
  have hz : (z:ℝ) = (p:ℝ)+q-n := by simp [z]
  rw [← hz]
  by_cases h : 0 ≤ z
  · refine ⟨z.toNat, ?_⟩
    rw [abs_of_nonneg (by exact_mod_cast h)]
    exact_mod_cast (Int.toNat_of_nonneg h)
  · have h' : 0 ≤ -z := by omega
    refine ⟨(-z).toNat, ?_⟩
    rw [abs_of_nonpos (by exact_mod_cast (show z ≤ 0 by omega))]
    exact_mod_cast (Int.toNat_of_nonneg h')

end FejerLeak

namespace FejerLeak

private theorem tent_leak (h H d : ℕ) (hh : 1 ≤ h) (hH : h < H) :
    ((H:ℝ)-1)*max 0 ((h:ℝ)-(d:ℝ)) - ((h:ℝ)-1)*max 0 ((H:ℝ)-(d:ℝ)) ≤
      if (d:ℝ) = 0 then (H:ℝ)-(h:ℝ) else 0 := by
  by_cases hz : d = 0
  · subst d
    simp only [Nat.cast_zero, sub_zero, ite_true]
    rw [max_eq_right (Nat.cast_nonneg h), max_eq_right (Nat.cast_nonneg H)]
    exact le_of_eq (by ring)
  · have hd_pos : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    rw [ite_eq_right (by linarith : (d:ℝ) ≠ 0)]
    by_cases hd : d < h
    · have hd₁ : (d:ℝ) ≤ (h:ℝ) := by exact_mod_cast hd.le
      have hd₂ : (d:ℝ) ≤ (H:ℝ) := by exact_mod_cast (hd.trans hH).le
      have hdiff : (h:ℝ) ≤ (H:ℝ) := by exact_mod_cast hH.le
      rw [max_eq_right (sub_nonneg.mpr hd₁), max_eq_right (sub_nonneg.mpr hd₂)]
      calc
        _ = ((H:ℝ)-(h:ℝ))*(1-(d:ℝ)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hdiff) (sub_nonpos.mpr hd_pos)
    · have hd₁ : (h:ℝ) ≤ (d:ℝ) := by exact_mod_cast (Nat.le_of_not_gt hd)
      have hh₁ : (1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
      rw [max_eq_left (sub_nonpos.mpr hd₁), mul_zero, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hh₁) (le_max_left _ _))

end FejerLeak

open Finset

theorem Conjectures.Goldbach.FerrNextFejerScaleLeakageCertificate : (by
  classical
  exact ∀ n : ℕ, 4 ≤ n → Even n →
    let m := 4*n+1
    let J := Finset.range m
    let P := (Finset.range n).filter Nat.Prime
    let w := fun p : ℕ => Real.log (p:ℝ)
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let Z := fun k : ℕ => ∑ p ∈ P, (w p : ℂ) * e ((2*(p:ℝ)-(n:ℝ))*(k:ℝ)/(m:ℝ))
    let D := fun k : ℕ => ((Z k)^2).re
    let K := fun (h k : ℕ) => ‖∑ j ∈ Finset.range (2*h), e ((j:ℝ)*(k:ℝ)/(m:ℝ))‖^2
    let A := fun h : ℕ => (∑ k ∈ J, K h k * D k) / (2*(m:ℝ))
    let R := fun d : ℕ => ∑ p ∈ P, ∑ q ∈ P, if |(p:ℝ)+(q:ℝ)-(n:ℝ)| = (d:ℝ) then w p * w q else 0
    ∀ h H : ℕ, 1 ≤ h → h < H → 2*H ≤ n →
    ((H:ℝ)-1)*A h - ((h:ℝ)-1)*A H ≤ ((H:ℝ)-(h:ℝ))*R 0) := by
  classical
  intro n _ _ m J P w e Z D K A R h H hh hlt hH
  have hz (k : ℕ) : Z k = FejerLeak.Z n k := by
    apply Finset.sum_congr rfl
    intro p _
    apply congrArg (fun z => (w p : ℂ) * e z)
    dsimp [FejerLeak.x,FejerLeak.m,m]
    ring
  have hA (u : ℕ) (hu : 2*u ≤ n) :
      A u = ∑ p ∈ P, ∑ q ∈ P,
        w p * w q * max 0 ((u:ℝ) - |(p:ℝ)+q-n|) := by
    dsimp only [A,D]
    simp only [hz]
    exact FejerLeak.normalized n u hu
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ w p := by
    apply Real.log_nonneg
    exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
  rw [hA h (by omega), hA H hH]
  simp only [R, Nat.cast_zero, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
  obtain ⟨d,hd⟩ := FejerLeak.abs_is_nat p q n
  rw [← hd]
  have hc := mul_le_mul_of_nonneg_left (FejerLeak.tent_leak h H d hh hlt)
    (mul_nonneg (hw p hp) (hw q hq))
  convert hc using 1
  · ring
  · split_ifs <;> ring
