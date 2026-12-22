import Mathlib

/- Detect two distinct prime pairs by positivity of the moment determinant. -/

section
noncomputable section
namespace Defect
open Finset

def X (N : ℕ) := Ico 1 (N/2)
def K (N : ℕ) := range N
def P (x : ℕ) := if x.Prime then (1:ℝ) else 0
def d (N x : ℕ) := P x - P (N-x)
def sn (N k x : ℕ) := Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / N)
def S (N : ℕ) (w : ℕ → ℝ) (k : ℕ) := ∑ x ∈ X N, w x * d N x * sn N k x
def F (N : ℕ) (A : Finset ℕ) (k : ℕ) := S N (fun x => if x ∈ A then 1 else 0) k
def D (N : ℕ) (A : Finset ℕ) := ∑ x ∈ A, (d N x)^2
def M (N : ℕ) (A : Finset ℕ) := ∑ x ∈ A, (P x + P (N-x))
def H (N : ℕ) (A : Finset ℕ) := ∑ x ∈ A, P x * P (N-x)

lemma F_eq {N : ℕ} {A : Finset ℕ} (hA : A ⊆ X N) (k : ℕ) :
    F N A k = ∑ x ∈ A, d N x * sn N k x := by
  unfold F S
  rw [← sum_subset hA]
  · exact sum_congr rfl fun x hx => by simp [hx]
  · exact fun x _ hx => by simp [hx]
end Defect
end
end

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
namespace Defect
open Finset Real

lemma sin_orth (N : ℕ) (hN : 8 ≤ N) (x y : ℕ) (hx : x ∈ X N) (hy : y ∈ X N) :
    (∑ k ∈ K N, sn N k x * sn N k y) = if x=y then (N:ℝ)/2 else 0 := by
  obtain ⟨x1,x2⟩ := mem_Ico.mp hx
  obtain ⟨y1,y2⟩ := mem_Ico.mp hy
  let c (k : ℕ) (H : ℤ) := cos (2 * π * ((H:ℝ)/N*k))
  have hc (H : ℤ) (hl : -(N:ℤ) < H) (hu : H < N) :
      (∑ k ∈ K N, c k H) = if H = 0 then (N:ℝ) else 0 := by
    have h := congrArg Complex.re (FC.orth N H (by omega) hl hu)
    simpa only [K,c,Complex.re_sum,FC.e,Complex.exp_ofReal_mul_I_re,apply_ite Complex.re,
      Complex.natCast_re,Complex.zero_re] using h
  have he (k : ℕ) :
      sn N k x * sn N k y = (c k ((x:ℤ)-y) - c k ((x:ℤ)+y)) / 2 := by
    unfold sn c
    push_cast
    rw [show 2 * π * (((x:ℝ)-y)/N*k) =
          2*π*k*x/(N:ℝ) - 2*π*k*y/(N:ℝ) by ring,
        show 2 * π * (((x:ℝ)+y)/N*k) =
          2*π*k*x/(N:ℝ) + 2*π*k*y/(N:ℝ) by ring,cos_sub,cos_add]
    ring
  simp_rw [he]
  rw [← sum_div, sum_sub_distrib, hc _ (by omega) (by omega), hc _ (by omega) (by omega)]
  simp [show (x:ℤ)-y = 0 ↔ x=y by omega, show (x:ℤ)+y ≠ 0 by omega,ite_div]

end Defect
end
end

section
noncomputable section
namespace Defect
open Finset
def supp (N : ℕ) := (X N).filter (fun x => x.Prime ∧ (N-x).Prime)
def loss (N : ℕ) (B : Finset ℕ) (u v : ℕ → ℝ) :=
  (∑ x ∈ X N, u x * v x * (P x + P (N-x))) -
  2 / (N:ℝ) * ∑ k ∈ K N \ B, S N u k * S N v k
lemma base (N : ℕ) (hN : 8 ≤ N) (u v : ℕ → ℝ) :
    (∑ x ∈ X N, u x * v x * (P x + P (N-x))) -
      2/(N:ℝ) * ∑ k ∈ K N, S N u k * S N v k =
      2 * ∑ x ∈ supp N, u x * v x := by
  have hh : (∑ k ∈ K N, S N u k * S N v k) =
      ∑ x ∈ X N, (N:ℝ)/2 * (u x * v x) * d N x ^ 2 := by
    unfold S
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    simp_rw [mul_sum]
    rw [sum_comm]
    have hi (y : ℕ) (hy : y ∈ X N) :
        (∑ k ∈ K N, u x * d N x * sn N k x * (v y * d N y * sn N k y)) =
          if x = y then (N:ℝ)/2 * (u x * v x) * d N x ^ 2 else 0 := by
      calc
        _ = u x * d N x * (v y * d N y) * ∑ k ∈ K N, sn N k x * sn N k y := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by
          rw [sin_orth N hN x y hx hy]
          split
          · rename_i h; rw [h]; ring
          · ring
    exact (sum_congr rfl hi).trans (by simp [hx])
  rw [hh,supp,sum_filter,mul_sum,←sum_sub_distrib,mul_sum]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  refine sum_congr rfl fun x _ => ?_
  unfold d P
  by_cases hp : x.Prime <;> by_cases hq : (N-x).Prime <;> simp [hp,hq] <;> field_simp <;> ring
lemma erase (N : ℕ) (hN : 8 ≤ N) (B : Finset ℕ) (h : B ⊆ K N) (u v : ℕ → ℝ) :
    loss N B u v = 2 * (∑ x ∈ supp N, u x*v x) + 2/(N:ℝ) * ∑ k ∈ B, S N u k*S N v k := by
  rw [loss,←base N hN,←sum_sdiff h (f:=fun k => S N u k*S N v k)]
  ring
end Defect
end
end

section
open Finset
lemma det_sq (H : Finset ℕ) (u v : ℕ → ℝ) :
    (∑ x ∈ H, ∑ y ∈ H, (u x * v y - v x * u y)^2) =
    2*((∑ x ∈ H, u x*u x)*(∑ x ∈ H, v x*v x)-(∑ x ∈ H, u x*v x)^2) := by
  have he (x y : ℕ) : (u x * v y - v x * u y)^2 =
      u x*u x*(v y*v y)+v x*v x*(u y*u y)-2*(u x*v x)*(u y*v y) := by ring
  simp_rw [he, sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul,←mul_sum]
  ring
lemma det_w (N : ℕ) (hn : 8 ≤ N) (u v : ℕ → ℝ) :
    (2*∑ x ∈ Defect.supp N,u x*u x)*(2*∑ x ∈ Defect.supp N,v x*v x) -
      (2*∑ x ∈ Defect.supp N,u x*v x)^2 =
      2*∑ x ∈ Defect.supp N, ∑ y ∈ Defect.supp N, (u x*v y-v x*u y)^2 := by
  rw [det_sq];ring
end

section
theorem Conjectures.Goldbach.FerrNextDeficitTwoWitness : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let M := fun x : ℕ => P x + P (N-x)
    let H := X.filter (fun x => x.Prime ∧ (N-x).Prime)
    let S := fun (u : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, u x * (P x - P (N-x)) * Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ))
    let D := fun (u v : ℕ → ℝ) => (∑ x ∈ X, u x * v x * M x) - 2 / (N:ℝ) * ∑ k ∈ K, S u k * S v k
    let u := fun _ : ℕ => (1 : ℝ)
    let v := fun x : ℕ => (x : ℝ)
    (0 < D u u * D v v - (D u v)^2 ↔ 2 ≤ H.card)) := by

  classical
  intro N hn _ X K P M H S D
  have hD (u v : ℕ → ℝ) : D u v = 2 * ∑ x ∈ H, u x*v x := Defect.base N hn u v
  intro u v
  rw [hD,hD,hD]
  have hw : (2*∑ x ∈ H,u x*u x)*(2*∑ x ∈ H,v x*v x) -
      (2*∑ x ∈ H,u x*v x)^2 =
      2*∑ x ∈ H, ∑ y ∈ H, (u x*v y-v x*u y)^2 := det_w N hn u v
  rw [hw]
  simp only [u,v,one_mul,mul_one]
  constructor
  · intro hp
    by_contra! h
    have eq (x : ℕ) (hx : x ∈ H) (y : ℕ) (hy : y ∈ H) : x=y :=
      by_contra fun hne => (show ¬ 1 < H.card by omega)
        (Finset.one_lt_card.mpr ⟨x,hx,y,hy,hne⟩)
    have hz : (∑ x ∈ H, ∑ y ∈ H, ((y:ℝ) - x)^2) = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by rw [eq x hx y hy];simp
    rw [hz,mul_zero] at hp
    exact lt_irrefl _ hp
  intro h
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h
  refine mul_pos (by norm_num) (Finset.sum_pos' (fun i _ => Finset.sum_nonneg
    (fun j _ => sq_nonneg _)) ⟨x,hx,?_⟩)
  exact Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨y,hy,sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hxy.symm))⟩
end
