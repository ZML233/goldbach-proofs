import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/- The untwisted character orthogonality and index counting arguments
adapt the repository's FerrCenteredPrimeFejerLeakage at
commit 0104b18cdd95544c18bb5b5ad34af613e5abc406 (Apache-2.0). -/
noncomputable section
namespace FerrGridEnergy
open Finset
open scoped ComplexConjugate

def e (t : ℝ) := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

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

lemma triple8 {α : Type*} [AddCommMonoid α] {f : ℕ → ℕ → ℕ → α} (s t : Finset ℕ) :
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

def K (M H k : ℕ) (t : ℝ) : ℝ :=
  ‖∑ j ∈ range H, e ((j:ℝ)*((k:ℝ)/(M:ℝ)+t/2))‖^2

lemma K_expand (M H k : ℕ) (t : ℝ) : (K M H k t : ℂ) =
    ∑ i ∈ range H, ∑ j ∈ range H,
      e ((i:ℝ)*((k:ℝ)/(M:ℝ)+t/2)) * e (-((j:ℝ)*((k:ℝ)/(M:ℝ)+t/2))) := by
  rw [K, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
  simp_rw [← e_neg]

lemma pair_expand (M H : ℕ) (d : ℤ) (t : ℝ)
    (hm : 0 < M) (hlo : -(M:ℤ) < d - H) (hhi : d + H < M) :
    (∑ k ∈ range M, (K M H k t : ℂ) * e ((d:ℝ)*(k:ℝ)/(M:ℝ))) =
      e (-(d:ℝ)*t/2) * ((M:ℂ) * ((max 0 ((H:ℝ)-|(d:ℝ)|) : ℝ):ℂ)) := by
  conv_rhs => rw [← fct_cnt H M d]
  simp_rw [K_expand, sum_mul, mul_sum]
  rw [triple8]
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
  have hil := mem_range.mp hi
  have hjl := mem_range.mp hj
  have hsw : (∑ k ∈ range M, e ((i:ℝ)*((k:ℝ)/(M:ℝ)+t/2)) *
      e (-((j:ℝ)*((k:ℝ)/(M:ℝ)+t/2))) * e ((d:ℝ)*(k:ℝ)/(M:ℝ))) =
      e (((i:ℝ)-(j:ℝ))*t/2) *
        ∑ k ∈ range M, e ((((i:ℤ)-j+d:ℤ):ℝ)/(M:ℝ)*k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [← e_add]
    congr 1
    push_cast
    ring
  rw [hsw, orth M ((i:ℤ)-j+d) hm (by omega) (by omega)]
  split
  · rename_i he
    have he' : ((i:ℝ)-(j:ℝ)) = -(d:ℝ) := by
      have heq : (i:ℤ)-(j:ℤ) = -d := by omega
      exact_mod_cast heq
    rw [he']
  · simp

end FerrGridEnergy

noncomputable section
namespace FerrGridEnergy
open Finset

def P (n : ℕ) := (range n).filter Nat.Prime
def r (n p q : ℕ) : ℝ := (p:ℝ)+(q:ℝ)-(n:ℝ)
def w (p : ℕ) : ℝ := Real.log (p:ℝ)
def Z (n k : ℕ) : ℂ :=
  ∑ p ∈ P n, (w p : ℂ) * e ((2*(p:ℝ)-(n:ℝ))*(k:ℝ)/((4*n+1:ℕ):ℝ))
def B (n h : ℕ) (t : ℝ) : ℝ :=
  (∑ k ∈ range (4*n+1), K (4*n+1) (2*h) k t * ((Z n k)^2).re) /
    (2*((4*n+1:ℕ):ℝ))
def R (n d : ℕ) : ℝ :=
  ∑ p ∈ P n, ∑ q ∈ P n, if |r n p q| = (d:ℝ) then w p * w q else 0
def c (x t : ℝ) : ℝ := Real.cos (2 * Real.pi * x * t)

lemma e_re (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  exact Complex.exp_ofReal_mul_I_re _

lemma c_abs (x t : ℝ) : c |x| t = c x t := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · unfold c
    rw [abs_of_neg (lt_of_not_ge hx), mul_neg, neg_mul, Real.cos_neg]

lemma B_pair (n h : ℕ) (t : ℝ) (hh : 2*h ≤ n) :
    B n h t =
      ∑ p ∈ P n, ∑ q ∈ P n,
        w p * w q * (max 0 ((h:ℝ)-|r n p q|)) * c |r n p q| t := by
  let M : ℕ := 4*n+1
  let d := fun p q : ℕ => (2:ℤ)*((p:ℤ)+(q:ℤ)-(n:ℤ))
  let A := fun p q : ℕ => max 0 (((2*h:ℕ):ℝ)-|((d p q):ℝ)|)
  have hm : 0 < M := by dsimp [M]; omega
  have H : ∀ k, (K M (2*h) k t : ℂ) * (Z n k)^2 =
      ∑ p ∈ P n, ∑ q ∈ P n, (↑(w p * w q) : ℂ) *
        ((K M (2*h) k t : ℂ) * e (((d p q):ℝ)*(k:ℝ)/(M:ℝ))) := by
    intro k
    rw [sq, Z, sum_mul_sum]
    simp only [mul_sum]
    refine sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => ?_))
    have he : e ((2*(p:ℝ)-(n:ℝ))*(k:ℝ)/(M:ℝ)) *
        e ((2*(q:ℝ)-(n:ℝ))*(k:ℝ)/(M:ℝ)) = e (((d p q):ℝ)*(k:ℝ)/(M:ℝ)) := by
      rw [← e_add]
      congr 1
      dsimp [d]
      push_cast
      ring
    change (K M (2*h) k t : ℂ) *
      ((↑(w p) * e ((2*(p:ℝ)-(n:ℝ))*(k:ℝ)/(M:ℝ))) *
       (↑(w q) * e ((2*(q:ℝ)-(n:ℝ))*(k:ℝ)/(M:ℝ)))) = _
    rw [← he]
    push_cast
    ring
  have hC :
      (∑ k ∈ range M, (K M (2*h) k t : ℂ) * (Z n k)^2) =
        ∑ p ∈ P n, ∑ q ∈ P n, (↑(w p*w q) : ℂ) *
          (e (-((d p q):ℝ)*t/2) * ((M:ℂ) * (A p q:ℂ))) := by
    simp_rw [H]
    rw [triple8]
    refine sum_congr rfl (fun p hp => sum_congr rfl (fun q hq => ?_))
    have hn1 : p < n := mem_range.mp (mem_filter.mp hp).1
    have hn2 : q < n := mem_range.mp (mem_filter.mp hq).1
    rw [← mul_sum, pair_expand M (2*h) (d p q) t hm
      (by dsimp [M,d]; omega) (by dsimp [M,d]; omega)]
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add,
    ← Complex.ofReal_natCast] at hre
  change (∑ k ∈ range M, K M (2*h) k t * ((Z n k)^2).re) /
    (2*(M:ℝ)) = _
  rw [hre]
  simp only [sum_div]
  refine sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => ?_))
  have hd : ((d p q):ℝ) = 2*r n p q := by simp [d,r]
  have ha : A p q = 2 * max 0 ((h:ℝ)-|r n p q|) := by
    dsimp [A]
    rw [hd, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    rw [← mul_sub, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    simp
  have he : (e (-((d p q):ℝ)*t/2)).re = c |r n p q| t := by
    rw [hd, e_re, c_abs, c]
    have harg : 2 * Real.pi * (-(2*r n p q)*t/2) =
        -(2*Real.pi*r n p q*t) := by ring
    rw [harg,Real.cos_neg]
  rw [he,ha]
  field_simp [show (M:ℝ) ≠ 0 by positivity]

end FerrGridEnergy

noncomputable section
namespace FerrGridEnergy
open Finset

lemma entry (n h p q : ℕ) (t : ℝ) :
    w p * w q * (max 0 ((h:ℝ)-|r n p q|)) * c |r n p q| t =
      ∑ d ∈ range h, ((h:ℝ)-(d:ℝ)) *
        (if |r n p q| = (d:ℝ) then w p * w q else 0) * c (d:ℝ) t := by
  let u : ℤ := (p:ℤ)+(q:ℤ)-(n:ℤ)
  let j := u.natAbs
  have hj : (j:ℝ) = |r n p q| := by
    rw [show r n p q = (u:ℝ) by simp [r,u]]
    change (u.natAbs:ℝ) = |(u:ℝ)|
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [← hj]
  have he (d : ℕ) :
      ((h:ℝ)-(d:ℝ)) * (if (j:ℝ)=(d:ℝ) then w p*w q else 0) * c (d:ℝ) t =
      if j=d then ((h:ℝ)-(d:ℝ))*(w p*w q)*c (d:ℝ) t else 0 := by
    simp only [Nat.cast_inj]
    split <;> simp
  simp_rw [he]
  rw [sum_ite_eq]
  by_cases hf : j < h
  · rw [ite_eq_left (mem_range.mpr hf), max_eq_right (by
        apply sub_nonneg.mpr; exact_mod_cast (le_of_lt hf))]
    ring
  · rw [ite_eq_right (by simpa only [mem_range] using hf), max_eq_left (by
        apply sub_nonpos.mpr; exact_mod_cast (le_of_not_gt hf)),mul_zero,zero_mul]

lemma B_poly (n h : ℕ) (t : ℝ) (hh : 2*h ≤ n) :
    B n h t = ∑ d ∈ range h, ((h:ℝ)-(d:ℝ))*R n d*c (d:ℝ) t := by
  rw [B_pair n h t hh]
  simp_rw [entry]
  rw [← triple8]
  refine sum_congr rfl (fun d _ => ?_)
  simp only [R, mul_sum, sum_mul]

lemma B_center (n h : ℕ) (t : ℝ) (hp : 1 ≤ h) (hh : 2*h ≤ n) :
    B n h t - (h:ℝ)*R n 0 =
      ∑ d ∈ Ico 1 h, (((h:ℝ)-(d:ℝ))*R n d)*c (d:ℝ) t := by
  rw [B_poly n h t hh]
  have he : (range h).erase 0 = Ico 1 h := by
    ext d
    simp only [mem_erase,mem_range,mem_Ico]
    omega
  rw [← he]
  let f := fun d : ℕ => ((h:ℝ)-(d:ℝ))*R n d*c (d:ℝ) t
  have hx := sum_erase_add (range h) f (mem_range.mpr (by omega : 0 < h))
  change (∑ d ∈ range h, f d) - (h:ℝ)*R n 0 = _
  rw [← hx]
  simp [f,c]

lemma sum_c (L : ℕ) (d : ℤ) (hL : 0 < L) (hl : -(L:ℤ) < d) (hu : d < L) :
    (∑ a ∈ range L, c (d:ℝ) ((a:ℝ)/(L:ℝ))) = if d = 0 then (L:ℝ) else 0 := by
  have ho := congrArg Complex.re (orth L d hL hl hu)
  simp only [Complex.re_sum,e_re] at ho
  calc
    _ = ∑ a ∈ range L, Real.cos (2*Real.pi*((d:ℝ)/(L:ℝ)*(a:ℝ))) := by
      apply sum_congr rfl
      intro a _
      unfold c
      congr 1
      ring
    _ = _ := by rw [ho]; split <;> simp

lemma cos_pair (h L d f : ℕ) (_hh : 1 ≤ h) (hL : 2*h ≤ L)
    (hd : d ∈ Ico 1 h) (hf : f ∈ Ico 1 h) :
    2 * (∑ a ∈ range L, c (d:ℝ) ((a:ℝ)/(L:ℝ))*c (f:ℝ) ((a:ℝ)/(L:ℝ))) =
      if d=f then (L:ℝ) else 0 := by
  obtain ⟨hda,hdb⟩ := mem_Ico.mp hd
  obtain ⟨hfa,hfb⟩ := mem_Ico.mp hf
  have ht (t : ℝ) : 2*(c (d:ℝ) t*c (f:ℝ) t) =
      c (((d:ℤ)-(f:ℤ):ℤ):ℝ) t + c (((d:ℤ)+(f:ℤ):ℤ):ℝ) t := by
    unfold c
    push_cast
    rw [show 2*Real.pi*((d:ℝ)-(f:ℝ))*t =
      2*Real.pi*d*t-2*Real.pi*f*t by ring,
      show 2*Real.pi*((d:ℝ)+(f:ℝ))*t =
      2*Real.pi*d*t+2*Real.pi*f*t by ring, Real.cos_sub,Real.cos_add]
    ring
  rw [mul_sum]
  simp_rw [ht]
  rw [sum_add_distrib,
    sum_c L ((d:ℤ)-(f:ℤ)) (by omega) (by omega) (by omega),
    sum_c L ((d:ℤ)+(f:ℤ)) (by omega) (by omega) (by omega)]
  have hn : (d:ℤ)+(f:ℤ) ≠ 0 := by omega
  have he : (d:ℤ)-(f:ℤ) = 0 ↔ d=f := by omega
  simp only [ite_eq_right hn,add_zero,he]

lemma grid_parseval (h L : ℕ) (hh : 1 ≤ h) (hL : 2*h ≤ L) (f : ℕ → ℝ) :
    2 * (∑ a ∈ range L, (∑ d ∈ Ico 1 h, f d*c (d:ℝ) ((a:ℝ)/(L:ℝ)))^2) =
      (L:ℝ)*∑ d ∈ Ico 1 h, (f d)^2 := by
  have he (a : ℕ) :
      (∑ d ∈ Ico 1 h, f d*c (d:ℝ) ((a:ℝ)/(L:ℝ)))^2 =
      ∑ d ∈ Ico 1 h, ∑ v ∈ Ico 1 h, (f d*f v) *
        (c (d:ℝ) ((a:ℝ)/(L:ℝ))*c (v:ℝ) ((a:ℝ)/(L:ℝ))) := by
    rw [sq,sum_mul_sum]
    exact sum_congr rfl fun d _ => sum_congr rfl fun v _ => by ring
  simp_rw [he]
  rw [triple8,mul_sum,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum]
  calc
    _ = ∑ v ∈ Ico 1 h, (f d*f v) * (if d=v then (L:ℝ) else 0) := by
      refine sum_congr rfl fun v hv => ?_
      rw [← mul_sum, ← cos_pair h L d v hh hL hd hv]
      ring
    _ = _ := by
      simp_rw [mul_ite,mul_zero]
      rw [sum_ite_eq, ite_eq_left hd]
      ring

end FerrGridEnergy

theorem Conjectures.Goldbach.FerrNextFejerGridEnergy : (by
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
    let B := fun (h : ℕ) (t : ℝ) => (∑ k ∈ J, ‖∑ j ∈ Finset.range (2*h), e ((j:ℝ)*((k:ℝ)/(m:ℝ)+t/2))‖^2 * D k) / (2*(m:ℝ))
    ∀ h L : ℕ, 1 ≤ h → 2*h ≤ n → 2*h ≤ L →
    2 * (∑ a ∈ Finset.range L, (B h ((a:ℝ)/(L:ℝ)) - (h:ℝ)*R 0)^2) =
    (L:ℝ)*∑ d ∈ Finset.Ico 1 h, (((h:ℝ)-(d:ℝ))*R d)^2) := by
  classical
  intro n _ _
  dsimp only
  intro h L hh hhn hhL
  change 2 * (∑ a ∈ Finset.range L, (FerrGridEnergy.B n h ((a:ℝ)/(L:ℝ)) -
    (h:ℝ)*FerrGridEnergy.R n 0)^2) =
    (L:ℝ)*∑ d ∈ Finset.Ico 1 h, (((h:ℝ)-(d:ℝ))*FerrGridEnergy.R n d)^2
  simp_rw [FerrGridEnergy.B_center n h _ hh hhn]
  exact FerrGridEnergy.grid_parseval h L hh hhL _
end
