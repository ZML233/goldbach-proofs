import Mathlib

section
noncomputable section
namespace FC
open Finset

def m (n : ℕ) := 4*n+1
def J (n : ℕ) := Finset.range (m n)
def P (n : ℕ) := (Finset.range n).filter Nat.Prime
def w (p : ℕ) := if p.Prime then Real.log (p : ℝ) else (0 : ℝ)
def e (t : ℝ) := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
def x (n p : ℕ) := (2 * (p : ℝ) - (n : ℝ)) / (m n : ℝ)
def Z (n k : ℕ) := ∑ p ∈ P n, (w p : ℂ) * e (x n p * (k : ℝ))

end FC
end
end

section
noncomputable section
namespace FC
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

end FC
end
end

section
noncomputable section
namespace FC
open Finset

lemma orth_shift (n i : ℕ) (H : ℤ) (hl : -(m n:ℤ) < H) (hu : H < m n) :
    (∑ k ∈ J n, e ((H:ℝ) / (m n:ℝ) * ((k+i : ℕ):ℝ))) =
      if H = 0 then (m n:ℂ) else 0 := by
  simp_rw [Nat.cast_add, mul_add, e_add, ← sum_mul]
  rw [J, orth _ _ (by unfold m; omega) hl hu]
  by_cases hh : H = 0 <;> simp [hh]

lemma orth_plus (n i p q : ℕ) (hp : p ∈ P n) (hq : q ∈ P n) :
    (∑ k ∈ J n, e ((x n p + x n q) * ((k+i : ℕ):ℝ))) =
      if q = n-p then (m n:ℂ) else 0 := by
  obtain ⟨hp,_⟩ := mem_filter.mp hp
  obtain ⟨hq,_⟩ := mem_filter.mp hq
  rw [mem_range] at hp hq
  let H : ℤ := 2*(p+q-(n:ℤ))
  have he : x n p + x n q = (H:ℝ) / m n := by
    unfold x H
    push_cast
    ring
  rw [he, orth_shift n i H (by unfold H m; omega) (by unfold H m; omega)]
  simp only [show H = 0 ↔ q = n-p by unfold H; omega]

lemma lag_shift (n i h : ℕ) :
    (∑ k ∈ J n, Z n (k+i) * Z n (k+i+h)) =
      (m n : ℂ) * ∑ p ∈ P n, ((w p * w (n-p) : ℝ) : ℂ) * e (x n p * (h : ℝ)) := by
  have hterm (k p q : ℕ) :
      ((w p:ℂ) * e (x n p * ((k+i+h : ℕ):ℝ))) * ((w q:ℂ) * e (x n q * ((k+i:ℕ):ℝ))) =
        ((w p * w q : ℝ) : ℂ) * e (x n p * (h:ℝ)) * e ((x n p + x n q) * ((k+i:ℕ):ℝ)) := by
    rw [Nat.cast_add (k+i), mul_add, e_add, add_mul, e_add, Complex.ofReal_mul]
    ring
  simp_rw [show ∀ k, Z n (k+i) * Z n (k+i+h) = Z n (k+i+h) * Z n (k+i) from
    fun k => mul_comm _ _]
  unfold Z
  simp_rw [sum_mul_sum,hterm]
  rw [Finset.sum_comm, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm]
  simp_rw [← mul_sum]
  have hterm' (q : ℕ) (hq : q ∈ P n) :
      (∑ k ∈ J n, e ((x n p + x n q) * ((k+i : ℕ):ℝ))) =
        if q = n-p then (m n:ℂ) else 0 := orth_plus n i p q hp hq
  simp_rw [sum_congr rfl (fun q hq => congrArg
    (fun c => ((w p * w q : ℝ) : ℂ) * e (x n p * (h:ℝ)) * c) (hterm' q hq))]
  simp_rw [mul_ite, mul_zero]
  rw [sum_ite_eq']
  split
  · ring
  · rename_i hh
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    rw [mem_range] at hp
    have hq : ¬ (n-p).Prime := fun h => hh
      (mem_filter.mpr ⟨mem_range.mpr (by have := hpr.pos; omega),h⟩)
    simp [w,hq]

theorem lag (n : ℕ) (_hn : 4 ≤ n) (h : ℕ) : (∑ k ∈ J n, Z n k * Z n (k+h)) =
    (m n : ℂ) * ∑ p ∈ P n, ((w p * w (n-p) : ℝ) : ℂ) * e (x n p * (h : ℝ)) := by
  simpa only [Nat.add_zero] using lag_shift n 0 h

theorem sq_shift (n : ℕ) (_hn : 4 ≤ n) (i : ℕ) :
    (∑ k ∈ J n, Z n (k+i) * Z n (k+i)) =
      (m n : ℂ) * ∑ p ∈ P n, ((w p * w (n-p) : ℝ) : ℂ) := by
  simpa only [Nat.add_zero, Nat.cast_zero, mul_zero, e_zero, mul_one] using lag_shift n i 0

end FC
end
end

section
open Finset
namespace FC

lemma sector (A : Finset ℕ) (h : 0 ∈ A) (z : ℕ → ℂ) (u t : ℝ) (ht : t < 1)
    (hu : ∑ k ∈ A, (z k ^ 2).re = u) :
    let D := fun k => (z k ^ 2).re
    let E := fun k => ‖z k‖^2
    let B := A.erase 0
    let G := B.filter (fun k => D k < -(t * E k))
    (max 0 (D 0 - u - t * ∑ k ∈ B, E k))^2 ≤
      (G.card : ℝ) * (1-t)^2 * ∑ k ∈ G, (E k)^2 := by
  intro D E B G
  have he : D 0 - u - t * ∑ k ∈ B, E k = ∑ k ∈ B, (-D k - t*E k) := by
    rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum]
    have hs : (∑ k ∈ B, D k) + D 0 = u := (sum_erase_add A D h).trans hu
    linarith
  have hx : D 0 - u - t * ∑ k ∈ B, E k ≤ (1-t) * ∑ k ∈ G, E k := by
    rw [he, mul_sum]
    unfold G
    rw [sum_filter]
    refine sum_le_sum fun k _ => ?_
    split
    · have hw := (abs_le.mp (Complex.abs_re_le_norm (z k^2))).1
      rw [norm_pow] at hw
      dsimp [D,E];linarith
    · rename_i hlt
      linarith
  have hp : 0 ≤ (1-t) * ∑ k ∈ G, E k :=
    mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
  refine (pow_le_pow_left₀ (le_max_left _ _) (max_le hp hx) 2).trans ?_
  have hc : (∑ k ∈ G, E k)^2 ≤ (G.card:ℝ) * ∑ k ∈ G, (E k)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq G (fun _ => (1:ℝ)) E
  rw [mul_pow, mul_comm (G.card:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
end FC
end

section
open FC Finset

theorem Conjectures.Goldbach.FerrCenteredPrimeSectorParticipation : (by
  classical
  exact ∀ n : ℕ, 4 ≤ n → Even n →
    let m := 4*n+1
    let J := Finset.range m
    let P := (Finset.range n).filter Nat.Prime
    let w := fun p : ℕ => if p.Prime then Real.log (p : ℝ) else (0 : ℝ)
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let x := fun p : ℕ => (2 * (p : ℝ) - (n : ℝ)) / (m : ℝ)
    let Z := fun k : ℕ => ∑ p ∈ P, (w p : ℂ) * e (x p * (k : ℝ))
    let R := ∑ p ∈ P, w p * w (n-p)
    let D := fun k : ℕ => ((Z k)^2).re
    let E := fun k : ℕ => ‖Z k‖^2
    let B := J.erase 0
    ∀ t : ℝ, 0 ≤ t → t < 1 →
      let F := B.filter (fun k => D k < -(t * E k))
      (max 0 (D 0 - (m : ℝ)*R - t * ∑ k ∈ B, E k))^2 ≤
        (F.card : ℝ) * (1-t)^2 * ∑ k ∈ F, (E k)^2) := by
  intro n hn _ m' J' P' w' e' x' Z' R D E B t _ ht
  refine FC.sector (J n) (mem_range.mpr (by unfold m;omega)) (Z n) _ t ht ?_
  have hh := congrArg Complex.re (FC.sq_shift n hn 0)
  simpa only [Nat.add_zero, Complex.re_sum, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re, sq] using! hh
end
