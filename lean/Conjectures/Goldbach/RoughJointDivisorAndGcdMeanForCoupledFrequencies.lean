import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset
namespace JointGcd

def R (S : ℕ) := Icc 1 S

theorem mem_R {S d : ℕ} : d ∈ R S ↔ 0 < d ∧ d ≤ S := by
  simp [R, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

theorem harmonicR (S : ℕ) : (∑ d ∈ R S, (d : ℝ)⁻¹) ≤ 1 + Real.log S := by
  simpa only [R, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log S

theorem sum_dvd_const (N d : ℕ) (c : ℝ) :
    ∑ i ∈ R N, (if d ∣ i then c else 0) = ((N/d : ℕ) : ℝ) * c := by
  classical
  have hR : R N = Ioc 0 N := by ext i; simp [mem_R]
  rw [← sum_filter, hR, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

theorem reduce_dvd {d : ℕ} (hd : 0 < d) (f i : ℕ) :
    d ∣ f*i ↔ d / d.gcd f ∣ i := by
  let e := d.gcd f
  have he : 0 < e := Nat.gcd_pos_of_pos_left f hd
  have h : e * (d/e) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d f)
  calc
    d ∣ f*i ↔ d ∣ e*i := Nat.dvd_gcd_mul_iff_dvd_mul.symm
    _ ↔ e * (d/e) ∣ e*i := by rw [h]
    _ ↔ d/e ∣ i := ⟨Nat.dvd_of_mul_dvd_mul_left he, fun h' => Nat.mul_dvd_mul_left e h'⟩

def mulEmb (d : ℕ) (hd : 0 < d) : ℕ ↪ ℕ :=
  ⟨fun i => d*i, fun _ _ h => (Nat.mul_right_inj hd.ne').mp h⟩

theorem filter_dvd_eq_map (S d : ℕ) (hd : 0 < d) :
    (R S).filter (d ∣ ·) = (R (S/d)).map (mulEmb d hd) := by
  ext w
  simp only [mem_filter, mem_map, mem_R, mulEmb]
  constructor
  · rintro ⟨⟨hw, hS⟩, i, rfl⟩
    exact ⟨i, ⟨Nat.pos_of_ne_zero (by intro hi; simp [hi] at hw),
      (Nat.le_div_iff_mul_le hd).2 (by simpa [Nat.mul_comm] using hS)⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hS⟩, rfl⟩
    have hS' : d*i ≤ S := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hS
    exact ⟨⟨Nat.mul_pos hd hi, hS'⟩, dvd_mul_right d i⟩

theorem reciprocal_dvd (S d : ℕ) (hd : 0 < d) :
    (∑ x ∈ R S, (if d ∣ x then (d : ℝ)/(x : ℝ) else 0)) ≤ 1 + Real.log S := by
  classical
  rw [← sum_filter, filter_dvd_eq_map _ _ hd, sum_map]
  have Eq : (∑ x ∈ R (S/d), (d : ℝ)/((mulEmb d hd x : ℕ) : ℝ)) =
      ∑ x ∈ R (S/d), (x : ℝ)⁻¹ := by
    apply sum_congr rfl
    intro x hx
    change (d : ℝ)/((d*x : ℕ) : ℝ) = _
    push_cast
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast (mem_R.mp hx).1.ne'
    field_simp
  rw [Eq]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity))
    (harmonicR S)
  intro i hi
  exact mem_R.mpr ⟨(mem_R.mp hi).1, (mem_R.mp hi).2.trans (Nat.div_le_self _ _)⟩

theorem weighted_gcd (S f : ℕ) (hf : 0 < f) :
    (∑ d ∈ R S, (d.gcd f : ℝ)/(d : ℝ)) ≤ (f.divisors.card : ℝ) * (1 + Real.log S) := by
  classical
  calc
    _ ≤ ∑ d ∈ R S, ∑ e ∈ f.divisors, (if e ∣ d then (e : ℝ)/(d : ℝ) else 0) := by
      apply sum_le_sum
      intro d hd
      have hdf : d.gcd f ∈ f.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hf.ne'⟩
      simpa only [ite_eq_left (Nat.gcd_dvd_left d f)] using
        (single_le_sum (f := fun e : ℕ => if e ∣ d then (e : ℝ)/(d : ℝ) else 0)
          (fun e _ => by split <;> positivity) hdf)
    _ = ∑ e ∈ f.divisors, ∑ d ∈ R S, (if e ∣ d then (e : ℝ)/(d : ℝ) else 0) := sum_comm
    _ ≤ ∑ e ∈ f.divisors, (1 + Real.log S) := by
      apply sum_le_sum
      exact fun e he => reciprocal_dvd _ _ (Nat.pos_of_mem_divisors he)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem rectangular_gcd (S H f : ℕ) (hf : 0 < f) :
    (∑ a ∈ R S, ∑ i ∈ R H, ((f*i).gcd a : ℝ)) ≤
      (S : ℝ) * H * (f.divisors.card : ℝ) * (1 + Real.log S) := by
  classical
  calc
    _ ≤ ∑ a ∈ R S, ∑ i ∈ R H, ∑ d ∈ R S,
      (if d ∣ a then if d ∣ f*i then (d : ℝ) else 0 else 0) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro i hi
      have h := mem_R.mp ha
      have hg : (f*i).gcd a ∈ R S :=
        mem_R.mpr ⟨Nat.gcd_pos_of_pos_right _ h.1, (Nat.gcd_le_right _ h.1).trans h.2⟩
      simpa only [ite_eq_left (Nat.gcd_dvd_right (f*i) a), ite_eq_left (Nat.gcd_dvd_left (f*i) a)]
        using (single_le_sum (f := fun d : ℕ =>
          if d ∣ a then if d ∣ f*i then (d : ℝ) else 0 else 0)
          (fun d _ => by split <;> (first | positivity | split <;> positivity)) hg)
    _ = ∑ d ∈ R S, ∑ a ∈ R S, ∑ i ∈ R H,
      (if d ∣ a then if d ∣ f*i then (d : ℝ) else 0 else 0) := by
      calc
        _ = ∑ a ∈ R S, ∑ d ∈ R S, ∑ i ∈ R H, _ := by
          apply sum_congr rfl
          intro a ha
          exact sum_comm
        _ = _ := sum_comm
    _ = ∑ d ∈ R S, ((S/d : ℕ) : ℝ) * ((H/(d/d.gcd f) : ℕ) : ℝ) * d := by
      apply sum_congr rfl
      intro d hd
      have hd0 := (mem_R.mp hd).1
      simp_rw [reduce_dvd hd0 f]
      have help (a : ℕ) : (∑ i ∈ R H,
          if d ∣ a then if d / d.gcd f ∣ i then (d : ℝ) else 0 else 0) =
          if d ∣ a then ((H/(d/d.gcd f) : ℕ) : ℝ) * d else 0 := by
        by_cases ha : d ∣ a
        · simpa only [ite_eq_left ha] using sum_dvd_const H (d/d.gcd f) (d : ℝ)
        · simp only [ite_eq_right ha, sum_const_zero]
      simp_rw [help, sum_dvd_const, mul_assoc]
    _ ≤ ∑ d ∈ R S, ((S : ℝ) * H) * ((d.gcd f : ℝ)/(d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hdn := (mem_R.mp hd).1
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast hdn
      have he0 : 0 < (d.gcd f : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left f hdn
      have hq : ((d/d.gcd f : ℕ) : ℝ) = (d : ℝ)/(d.gcd f : ℝ) := by
        exact Nat.cast_div (Nat.gcd_dvd_left d f) (by positivity)
      calc
        _ ≤ ((S : ℝ)/d) * ((H : ℝ)/((d/d.gcd f : ℕ) : ℝ)) * d := by
          gcongr <;> exact Nat.cast_div_le
        _ = _ := by rw [hq]; field_simp
    _ = (S : ℝ) * H * (∑ d ∈ R S, (d.gcd f : ℝ)/(d : ℝ)) := by rw [mul_sum]
    _ ≤ _ := by
      rw [mul_assoc ((S : ℝ)*H)]
      exact mul_le_mul_of_nonneg_left (weighted_gcd S f hf) (by positivity)

end JointGcd

open scoped BigOperators
open Finset JointGcd

namespace JointTau

noncomputable def T (n : ℕ) : ℝ := n.divisors.card

theorem T_nonneg (n : ℕ) : 0 ≤ T n := by unfold T; positivity

theorem divisor_filter (N n : ℕ) (hn : 0 < n) (h : n ≤ N) :
    n.divisors = (R N).filter (· ∣ n) := by
  ext d
  constructor
  · intro hd
    exact mem_filter.mpr ⟨mem_R.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)).trans h⟩, Nat.dvd_of_mem_divisors hd⟩
  · intro hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn.ne'⟩

theorem submult (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : T (a*b) ≤ T a * T b := by
  classical
  have hh : (a*b).divisors.card ≤ (a.divisors ×ˢ b.divisors).card := by
    let split (d : ℕ) (hd : d ∈ (a*b).divisors) :=
      Nat.dvdProdDvdOfDvdProd (Nat.dvd_of_mem_divisors hd)
    apply card_le_card_of_injOn (s := (a*b).divisors) (t := a.divisors ×ˢ b.divisors)
      (fun d => if hd : d ∈ (a*b).divisors then ((split d hd).val.1.val, (split d hd).val.2.val)
        else (0,0))
    · intro d hd
      simp only [SetLike.mem_coe] at hd ⊢
      rw [dite_eq_left hd, mem_product]
      exact ⟨Nat.mem_divisors.mpr ⟨(split d hd).val.1.property, ha.ne'⟩,
        Nat.mem_divisors.mpr ⟨(split d hd).val.2.property, hb.ne'⟩⟩
    · intro d hd c hc h
      simp only [SetLike.mem_coe] at hd hc
      simp only [dite_eq_left hd, dite_eq_left hc] at h
      have h' := congrArg (fun p : ℕ×ℕ => p.1*p.2) h
      exact (split d hd).property.trans (h'.trans (split c hc).property.symm)
  rw [card_product] at hh
  unfold T
  exact_mod_cast hh

theorem arithmetic (N : ℕ) :
    (∑ n ∈ R N, T n) ≤ (N : ℝ) * (1+Real.log N) := by
  classical
  calc
    _ = ∑ n ∈ R N, ∑ d ∈ R N, (if d∣n then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro n hn
      rw [T, divisor_filter _ _ (mem_R.mp hn).1 (mem_R.mp hn).2, ← sum_filter, sum_const,
        nsmul_eq_mul, mul_one]
    _ = ∑ d ∈ R N, ∑ n ∈ R N, (if d∣n then (1:ℝ) else 0) := sum_comm
    _ ≤ ∑ d ∈ R N, (N : ℝ)*(d : ℝ)⁻¹ := by
      apply sum_le_sum
      intro d hd
      rw [sum_dvd_const, mul_one, ← div_eq_mul_inv]
      exact Nat.cast_div_le
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (harmonicR N) (by positivity)

theorem reciprocal (N : ℕ) :
    (∑ n ∈ R N, T n / (n : ℝ)) ≤ (1+Real.log N)^2 := by
  classical
  calc
    _ = ∑ n ∈ R N, ∑ d ∈ R N, (if d∣n then (n : ℝ)⁻¹ else 0) := by
      apply sum_congr rfl
      intro n hn
      rw [T, divisor_filter _ _ (mem_R.mp hn).1 (mem_R.mp hn).2, ← sum_filter, sum_const,
        nsmul_eq_mul, div_eq_mul_inv]
    _ = ∑ d ∈ R N, ∑ n ∈ R N, (if d∣n then (n : ℝ)⁻¹ else 0) := sum_comm
    _ ≤ ∑ d ∈ R N, (d : ℝ)⁻¹ * (1+Real.log N) := by
      apply sum_le_sum
      intro d hd
      have hd0 := (mem_R.mp hd).1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_dvd N d hd0) (by positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      by_cases h : d ∣ n
      · simp only [ite_eq_left h]
        have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
        field_simp; exact le_rfl
      · simp [h]
    _ ≤ _ := by
      rw [← sum_mul, pow_two]
      exact mul_le_mul_of_nonneg_right (harmonicR N) (by
        have h := harmonicR N
        exact (sum_nonneg (fun n _ => by positivity)).trans h)

def box3 (N : ℕ) := R N ×ˢ (R N ×ˢ R N)

def p3 (x : ℕ × ℕ × ℕ) : ℕ := x.1*x.2.1*x.2.2

def triple (a b : ℕ) : ℕ × ℕ × ℕ := (a.gcd b, a/a.gcd b, b/a.gcd b)

theorem p3_triple {a b : ℕ} (ha : 0 < a) : p3 (triple a b) = a.lcm b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  apply (Nat.mul_right_inj hg.ne').1
  calc
    a.gcd b * p3 (triple a b)
      = (a.gcd b * (a/a.gcd b))*(a.gcd b*(b/a.gcd b)) := by unfold p3 triple; dsimp; ring
    _ = a*b := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    _ = a.gcd b * a.lcm b := (Nat.gcd_mul_lcm _ _).symm

theorem square_card (N n : ℕ) (hn : n ∈ R N) :
    n.divisors.card ^ 2 ≤ #((box3 N).filter (fun t => p3 t ∣ n)) := by
  classical
  rw [pow_two, ← card_product]
  apply card_le_card_of_injOn (fun p : ℕ×ℕ => triple p.1 p.2)
  · intro p hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have ha0 := Nat.pos_of_mem_divisors ha
    have hb0 := Nat.pos_of_mem_divisors hb
    have hNg := mem_R.mp hn
    have haN := (Nat.le_of_dvd hNg.1 (Nat.dvd_of_mem_divisors ha)).trans hNg.2
    have hbN := (Nat.le_of_dvd hNg.1 (Nat.dvd_of_mem_divisors hb)).trans hNg.2
    refine mem_filter.mpr ⟨mem_product.mpr ?_, ?_⟩
    · exact ⟨mem_R.mpr ⟨Nat.gcd_pos_of_pos_left _ ha0, (Nat.gcd_le_left _ ha0).trans haN⟩,
        mem_product.mpr ⟨mem_R.mpr ⟨Nat.div_gcd_pos_of_pos_left _ ha0,
          (Nat.div_le_self _ _).trans haN⟩, mem_R.mpr ⟨Nat.div_gcd_pos_of_pos_right _ hb0,
          (Nat.div_le_self _ _).trans hbN⟩⟩⟩
    · rw [p3_triple ha0]
      exact Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
  · intro a ha b hb h
    apply Prod.ext
    · have := congrArg (fun t : ℕ×ℕ×ℕ => t.1*t.2.1) h
      simpa only [triple, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using this
    · have := congrArg (fun t : ℕ×ℕ×ℕ => t.1*t.2.2) h
      simpa only [triple, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] using this

theorem square_sum (N : ℕ) :
    (∑ n ∈ R N, T n ^ 2) ≤ (N : ℝ) * (1+Real.log N)^3 := by
  classical
  calc
    _ ≤ ∑ n ∈ R N, ∑ t ∈ box3 N, (if p3 t ∣ n then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro n hn
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      unfold T
      exact_mod_cast square_card N n hn
    _ = ∑ t ∈ box3 N, ∑ n ∈ R N, (if p3 t ∣ n then (1:ℝ) else 0) := sum_comm
    _ ≤ ∑ t ∈ box3 N, (N : ℝ)/(p3 t : ℝ) := by
      apply sum_le_sum
      intro t ht
      rw [sum_dvd_const, mul_one]
      exact Nat.cast_div_le
    _ = (N : ℝ) * (∑ a ∈ R N, (a : ℝ)⁻¹)^3 := by
      simp only [box3, sum_product, p3, Nat.cast_mul, div_eq_mul_inv, mul_inv]
      simp_rw [mul_assoc, ← mul_sum]
      repeat' rw [← sum_mul]
      ring
    _ ≤ _ := by
      gcongr
      exact harmonicR N

end JointTau

namespace JointCoupled

def D (e : ℤ) (A B i j : ℕ) := ((i : ℤ) * B - e*j*A).natAbs

theorem mulD (e : ℤ) (g A B i j : ℕ) :
    D e (g*A) (g*B) i j = g * D e A B i j := by
  unfold D
  push_cast
  rw [show (i : ℤ) * (g*B) - e*j*(g*A) =
    g*((i:ℤ)*B-e*j*A) by ring, Int.natAbs_mul, Int.natAbs_natCast]

theorem gcdA (e : ℤ) (f A B i j : ℕ) (hc : A.Coprime B) :
    (f*D e A B i j).gcd A = (f*i).gcd A := by
  have H : Int.gcd ((f:ℤ)*((i:ℤ)*B-e*j*A)) A = Int.gcd ((↑(f*i):ℤ)*B) A := by
    rw [show (f:ℤ)*((i:ℤ)*B-e*j*A) = (↑(f*i):ℤ)*B-(↑f*e*↑j)*↑A by push_cast; ring,
      Int.gcd_sub_mul_right_left]
  simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at H
  rw [D, H, Nat.gcd_comm, mul_comm (f*i) B, Nat.gcd_mul_right_right_of_gcd_eq_one hc,
    Nat.gcd_comm]

theorem gcdB (e : ℤ) (f A B i j : ℕ) (he : e = 1 ∨ e = -1)
    (hc : A.Coprime B) : (f*D e A B i j).gcd B = (f*j).gcd B := by
  have H : Int.gcd ((f:ℤ)*((i:ℤ)*B-e*j*A)) B =
      Int.gcd (e*(↑(f*j):ℤ)*A) B := by
    rw [show (f:ℤ)*((i:ℤ)*B-e*j*A) = (↑(f*i):ℤ)*B-e*(↑(f*j):ℤ)*↑A
        by push_cast; ring, Int.gcd_mul_right_sub_left]
  have he1 : e.natAbs = 1 := by rcases he with rfl|rfl <;> decide
  simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, he1, one_mul] at H
  rw [D, H, Nat.gcd_comm, mul_comm (f*j) A,
    Nat.gcd_mul_right_right_of_gcd_eq_one hc.symm, Nat.gcd_comm]

theorem gcd_upper (e : ℤ) (f g A B i j : ℕ) (hg : 0 < g) (hA : 0 < A) (hB : 0 < B)
    (he : e = 1 ∨ e = -1) (hc : A.Coprime B) :
    (f*D e (g*A) (g*B) i j).gcd ((g*A)*(g*B)) ≤ g^2 * ((f*i).gcd A * (f*j).gcd B) := by
  rw [mulD, show f*(g*D e A B i j) = g*(f*D e A B i j) by ring,
    show g*A*(g*B) = g*(g*(A*B)) by ring, Nat.gcd_mul_left]
  have hd₁ : (f*D e A B i j).gcd (A*B) ∣ (f*i).gcd A * (f*j).gcd B := by
    rw [← gcdA e f A B i j hc, ← gcdB e f A B i j he hc]
    exact Nat.gcd_mul_right_dvd_mul_gcd _ _ _
  have hd₂ := (Nat.gcd_mul_right_dvd_mul_gcd (f*D e A B i j) g (A*B)).trans
    (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) hd₁)
  have hp : 0 < g * ((f*i).gcd A * (f*j).gcd B) :=
    Nat.mul_pos hg (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hA) (Nat.gcd_pos_of_pos_right _ hB))
  have hh := Nat.mul_le_mul_left g (Nat.le_of_dvd hp hd₂)
  simpa only [pow_two, Nat.mul_assoc] using hh

theorem sqrt_upper (e : ℤ) (f g A B i j : ℕ) (hg : 0 < g) (hA : 0 < A) (hB : 0 < B)
    (he : e = 1 ∨ e = -1) (hc : A.Coprime B) :
    Real.sqrt ((f*D e (g*A) (g*B) i j).gcd ((g*A)*(g*B)) : ℝ) ≤
      (g : ℝ) * Real.sqrt ((f*i).gcd A * ((f*j).gcd B) : ℝ) := by
  have h := gcd_upper e f g A B i j hg hA hB he hc
  have h' : (((f*D e (g*A) (g*B) i j).gcd ((g*A)*(g*B)) : ℕ) : ℝ) ≤
      (g:ℝ)^2 * (↑((f*i).gcd A) * ↑((f*j).gcd B)) := by exact_mod_cast h
  refine (Real.sqrt_le_sqrt h').trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg (g : ℝ)), Real.sqrt_sq (by positivity)]
end JointCoupled

open scoped BigOperators
open Finset

namespace JointGroupIndependent

def R (S : ℕ) := Icc 1 S
lemma mem_R {S x : ℕ} : x ∈ R S ↔ 0 < x ∧ x ≤ S := by
  simp [R, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

def groupPair (p : ℕ×ℕ) : Σ _ : ℕ, ℕ×ℕ :=
  ⟨p.1.gcd p.2,(p.1/p.1.gcd p.2,p.2/p.1.gcd p.2)⟩

theorem regroup (S : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    (∑ a ∈ R S, ∑ b ∈ R S, f a b) ≤
      ∑ g ∈ R S, ∑ A ∈ R (S/g), ∑ B ∈ R (S/g),
        if A.Coprime B then f (g*A) (g*B) else 0 := by
  classical
  rw [← sum_product (R S) (R S) (fun p => f p.1 p.2)]
  have hr (g : ℕ) : (∑ A ∈ R (S/g), ∑ B ∈ R (S/g),
      if A.Coprime B then f (g*A) (g*B) else 0) =
      ∑ p ∈ R (S/g) ×ˢ R (S/g), if p.1.Coprime p.2 then f (g*p.1) (g*p.2) else 0 :=
    (sum_product (R (S/g)) (R (S/g)) (fun p : ℕ × ℕ =>
      if p.1.Coprime p.2 then f (g*p.1) (g*p.2) else 0)).symm
  simp_rw [hr]
  rw [sum_sigma']
  apply sum_le_sum_of_injOn groupPair
  · intro a _ b _ h
    apply Prod.ext
    · have h' := congrArg (fun p : Σ _ : ℕ, ℕ×ℕ => p.1*p.2.1) h
      simpa only [groupPair, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using h'
    · have h' := congrArg (fun p : Σ _ : ℕ, ℕ×ℕ => p.1*p.2.2) h
      simpa only [groupPair, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] using h'
  · apply image_subset_iff.mpr
    intro p hp
    obtain ⟨a,b⟩ := p
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨ha0,haS⟩ := mem_R.mp ha
    obtain ⟨hb0,hbS⟩ := mem_R.mp hb
    have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha0
    refine mem_sigma.mpr ⟨mem_R.mpr ⟨hg,(Nat.gcd_le_left b ha0).trans haS⟩, mem_product.mpr ⟨?_,?_⟩⟩
    · exact mem_R.mpr ⟨Nat.div_gcd_pos_of_pos_left _ ha0, Nat.div_le_div_right haS⟩
    · exact mem_R.mpr ⟨Nat.div_gcd_pos_of_pos_right _ hb0, Nat.div_le_div_right hbS⟩
  · intro p hp
    obtain ⟨a,b⟩ := p
    have ha := (mem_R.mp (mem_product.mp hp).1).1
    have hc : (a/a.gcd b).Coprime (b/a.gcd b) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha)
    simp only [groupPair, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
    rw [ite_eq_left hc]
  · intro p _ _
    split
    · exact hf _ _
    · exact le_rfl

end JointGroupIndependent

open scoped BigOperators
open Finset JointGcd JointTau JointCoupled

namespace JointEnergy

def P (H S : ℕ) := R H ×ˢ R S

def val (u : ℕ×ℕ) := u.1*u.2

noncomputable def r (H S n : ℕ) : ℝ := ((P H S).filter (fun u => val u = n)).card

theorem r0 (H S n : ℕ) : 0 ≤ r H S n := by unfold r; positivity

theorem mem_val {H S : ℕ} {u : ℕ×ℕ} (hu : u ∈ P H S) : val u ∈ R (H*S) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  exact mem_R.mpr ⟨Nat.mul_pos (mem_R.mp ha).1 (mem_R.mp hb).1,
    Nat.mul_le_mul (mem_R.mp ha).2 (mem_R.mp hb).2⟩

theorem r_le (H S n : ℕ) (hn : 0 < n) : r H S n ≤ T n := by
  unfold r T
  exact_mod_cast (show #((P H S).filter (fun u => val u = n)) ≤ n.divisors.card from by
    apply card_le_card_of_injOn Prod.fst
    · intro u hu
      exact Nat.mem_divisors.mpr ⟨⟨u.2,(mem_filter.mp hu).2.symm⟩,hn.ne'⟩
    · intro u hu v hv h
      apply Prod.ext h
      have hu0 := (mem_R.mp (mem_product.mp (mem_filter.mp hu).1).1).1
      apply (Nat.mul_right_inj hu0.ne').mp
      change val u = u.1*v.2
      rw [h, (mem_filter.mp hu).2]
      exact (mem_filter.mp hv).2.symm)

theorem collect (H S : ℕ) (w : ℕ → ℝ) :
    (∑ u ∈ P H S, w (val u)) = ∑ n ∈ R (H*S), r H S n * w n := by
  rw [← sum_fiberwise_of_maps_to (fun u hu => @mem_val H S u hu) (fun u => w (val u))]
  apply sum_congr rfl
  intro n hn
  have hr : ∀ u ∈ (P H S).filter (fun u => val u = n), w (val u) = w n :=
    fun u hu => congrArg w (mem_filter.mp hu).2
  rw [sum_congr rfl hr, sum_const, nsmul_eq_mul, r]

theorem energy (H S : ℕ) (L : ℝ) (hH : 1 + Real.log H ≤ L) (hS : 1 + Real.log S ≤ L) :
    (∑ n ∈ R (H*S), r H S n ^ 2) ≤ (H : ℝ)*S*L^2 := by
  calc
    _ ≤ ∑ n ∈ R (H*S), r H S n * T n := by
      apply sum_le_sum
      intro n hn
      exact (pow_two _).trans_le (mul_le_mul_of_nonneg_left (r_le H S n (mem_R.mp hn).1) (r0 H S n))
    _ = ∑ u ∈ P H S, T (val u) := (collect H S T).symm
    _ ≤ ∑ u ∈ P H S, T u.1 * T u.2 := by
      apply sum_le_sum
      intro u hu
      obtain ⟨hi,hj⟩ := mem_product.mp hu
      exact submult _ _ (mem_R.mp hi).1 (mem_R.mp hj).1
    _ = (∑ i ∈ R H, T i) * (∑ j ∈ R S, T j) := by rw [P, sum_product, sum_mul]; simp only [mul_sum]
    _ ≤ ((H:ℝ)*L)*((S:ℝ)*L) := by
      have aN : 0 ≤ ∑ i ∈ R H, T i := sum_nonneg (fun i _ => T_nonneg i)
      have bN : 0 ≤ ∑ j ∈ R S, T j := sum_nonneg (fun j _ => T_nonneg j)
      have ha := (arithmetic H).trans (mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ (H:ℝ)))
      have hb := (arithmetic S).trans (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ (S:ℝ)))
      exact mul_le_mul ha hb bN (aN.trans ha)
    _ = _ := by ring

def Q (X : ℕ) := R X ×ˢ R X

def shift (e : ℤ) (x : ℕ×ℕ) := (x.1 : ℤ) - e*x.2

def fiber (X : ℕ) (e z : ℤ) := (Q X).filter (fun p => shift e p = z)

theorem fiber_cap (X : ℕ) (e z : ℤ) (he : e = 1 ∨ e = -1) (b : ℕ → ℝ) :
    (∑ p ∈ fiber X e z, b p.1 * b p.2) ≤ ∑ n ∈ R X, b n^2 := by
  have hp₁ : (fiber X e z).image (fun u : ℕ×ℕ => u.1) ⊆ R X := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    have hQ : u ∈ R X ×ˢ R X := (mem_filter.mp hu).1
    exact (mem_product.mp hQ).1
  have hp₂ : (fiber X e z).image (fun u : ℕ×ℕ => u.2) ⊆ R X := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    have hQ : u ∈ R X ×ˢ R X := (mem_filter.mp hu).1
    exact (mem_product.mp hQ).2
  have hi₁ : Set.InjOn (fun u : ℕ×ℕ => u.1) (fiber X e z : Set (ℕ×ℕ)) := by
    intro u hu v hv h
    change u ∈ fiber X e z at hu
    change v ∈ fiber X e z at hv
    change u.1 = v.1 at h
    apply Prod.ext h
    have hu' : shift e u = z := (mem_filter.mp hu).2
    have hv' : shift e v = z := (mem_filter.mp hv).2
    unfold shift at hu' hv'
    rcases he with rfl|rfl <;> omega
  have hi₂ : Set.InjOn (fun u : ℕ×ℕ => u.2) (fiber X e z : Set (ℕ×ℕ)) := by
    intro u hu v hv h
    change u ∈ fiber X e z at hu
    change v ∈ fiber X e z at hv
    change u.2 = v.2 at h
    apply Prod.ext _ h
    have hu' : shift e u = z := (mem_filter.mp hu).2
    have hv' : shift e v = z := (mem_filter.mp hv).2
    unfold shift at hu' hv'
    rcases he with rfl|rfl <;> omega
  have h₁ : (∑ p ∈ fiber X e z, (b p.1)^2) ≤ ∑ n ∈ R X, b n^2 := by
    exact sum_le_sum_of_injOn Prod.fst hi₁ hp₁ (fun i _ => le_rfl) (fun i _ _ => sq_nonneg (b i))
  have h₂ : (∑ p ∈ fiber X e z, (b p.2)^2) ≤ ∑ n ∈ R X, b n^2 := by
    exact sum_le_sum_of_injOn Prod.snd hi₂ hp₂ (fun i _ => le_rfl) (fun i _ _ => sq_nonneg (b i))
  have hm : (∑ p ∈ fiber X e z, 2 * (b p.1 * b p.2)) ≤
      ∑ p ∈ fiber X e z, ((b p.1)^2 + (b p.2)^2) := by
    apply sum_le_sum
    intro p _
    nlinarith [sq_nonneg (b p.1 - b p.2)]
  rw [← mul_sum, sum_add_distrib] at hm
  linarith

theorem absFiber_cap (X n : ℕ) (hn : 0 < n) (e : ℤ) (he : e = 1 ∨ e = -1)
    (b : ℕ → ℝ) :
    (∑ p ∈ (Q X).filter (fun p => (shift e p).natAbs = n), b p.1 * b p.2) ≤
      (if e = 1 then 2 else 1) * ∑ t ∈ R X, b t^2 := by
  classical
  rcases he with rfl|rfl
  · have hh : (Q X).filter (fun p => (shift 1 p).natAbs = n) =
        fiber X 1 n ∪ fiber X 1 (-(n : ℤ)) := by
      ext p
      simp only [fiber, mem_filter, mem_union]
      rw [Int.natAbs_eq_iff, and_or_left]
    have hd : Disjoint (fiber X 1 n) (fiber X 1 (-(n : ℤ))) := by
      refine disjoint_left.mpr ?_
      intro p h₁ h₂
      have h₁' := (mem_filter.mp h₁).2
      have h₂' := (mem_filter.mp h₂).2
      omega
    rw [hh,sum_union hd, ite_eq_left rfl]
    linarith [fiber_cap X 1 n (Or.inl rfl) b, fiber_cap X 1 (-(n:ℤ)) (Or.inl rfl) b]
  · have hh : (Q X).filter (fun p => (shift (-1) p).natAbs = n) = fiber X (-1) n := by
      ext p
      simp only [fiber, mem_filter]
      have h : 0 ≤ shift (-1) p := by unfold shift; omega
      constructor
      · rintro ⟨hp,habs⟩
        exact ⟨hp, (Int.natAbs_eq_iff.mp habs).resolve_right (by omega)⟩
      · rintro ⟨hp,hz⟩
        exact ⟨hp, by simp [hz]⟩
    rw [hh, ite_eq_right (by decide : (-1:ℤ) ≠ 1), one_mul]
    exact fiber_cap _ _ _ (Or.inr rfl) _

theorem abs_bound (X : ℕ) (e : ℤ) (he : e = 1 ∨ e = -1) {p : ℕ×ℕ} (hp : p ∈ Q X) :
    (shift e p).natAbs ≤ if e = 1 then X else 2*X := by
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have hi := (mem_R.mp ha).2
  have hj := (mem_R.mp hb).2
  rcases he with rfl|rfl <;> simp [shift] <;> omega

theorem tau_quadratic (H S : ℕ) (hp : 0 < H*S) (e : ℤ) (he : e = 1 ∨ e = -1)
    (L : ℝ) (hL : 1 ≤ L) (hH : 1+Real.log H ≤ L) (hS : 1+Real.log S ≤ L)
    (hZ : 1+Real.log (2*(H*S) : ℕ) ≤ L) :
    (∑ u ∈ P H S, ∑ v ∈ P H S,
      if (shift e (val u,val v)).natAbs = 0 then 0
      else T (shift e (val u,val v)).natAbs ^ 2) ≤ (2*(H : ℝ)*S*L^3)^2 := by
  classical
  let X := H*S
  let w := fun j : ℕ => T j ^ 2
  let b := r H S
  let k := fun p => (shift e p).natAbs
  let U := if e=1 then X else 2*X
  let c : ℝ := if e=1 then 2 else 1
  have hc : 0 ≤ c := by unfold c; split <;> positivity
  have hU : 0 < U := by unfold U X; split <;> omega
  have hU' : U ≤ 2*X := by unfold U; split <;> omega
  have hcU : c * (U : ℝ) = (2*(X : ℝ)) := by
    rcases he with rfl|rfl <;> simp [U,c] 
  have hlog : (1+Real.log U : ℝ) ≤ L := by
    apply le_trans _ hZ
    gcongr
  have hLG : 0 ≤ 1 + Real.log (U : ℝ) := by
    have h : (1:ℝ) ≤ U := by exact_mod_cast show 1 ≤ U from hU
    linarith [Real.log_nonneg h]
  have hb := energy H S L hH hS
  calc
    _ = ∑ x ∈ R X, ∑ y ∈ R X,
        b x * b y * (if k (x,y) = 0 then 0 else w (k (x,y))) := by
      calc
        _ = ∑ u ∈ P H S, ∑ y ∈ R X, b y * (if k (val u,y) = 0 then 0 else w (k (val u,y))) := by
          apply sum_congr rfl
          intro u hu
          exact collect H S (fun y => if k (val u,y)=0 then 0 else w (k (val u,y)))
        _ = ∑ x ∈ R X, b x * (∑ y ∈ R X, b y * (if k (x,y)=0 then 0 else w (k (x,y)))) :=
          collect H S (fun x => ∑ y ∈ R X, b y * (if k (x,y)=0 then 0 else w (k (x,y))))
        _ = _ := by
          apply sum_congr rfl
          intro x hx
          rw [mul_sum]
          apply sum_congr rfl
          intro y hy
          ring
    _ = ∑ p ∈ Q X, b p.1 * b p.2 * (if k p = 0 then 0 else w (k p)) := by rw [Q,sum_product]
    _ = ∑ t ∈ R U, (∑ p ∈ (Q X).filter (fun p => k p = t), b p.1 * b p.2) * w t := by
      have hk (p) (hp : p ∈ Q X) : k p ∈ R U ↔ k p ≠ 0 :=
        ⟨fun h => (mem_R.mp h).1.ne', fun h => mem_R.mpr ⟨Nat.pos_of_ne_zero h, abs_bound X e he hp⟩⟩
      rw [show (∑ p ∈ Q X, b p.1 * b p.2 * (if k p = 0 then 0 else w (k p))) =
          ∑ p ∈ (Q X).filter (fun p => k p ∈ R U), b p.1*b p.2*w (k p) by
        rw [sum_filter]
        apply sum_congr rfl
        intro p hp
        by_cases ht : k p=0
        · have hp0 : ¬ k p ∈ R U := fun h => (hk p hp).1 h ht
          rw [ite_eq_right hp0, ite_eq_left ht, mul_zero]
        · rw [ite_eq_left ((hk p hp).2 ht), ite_eq_right ht]]
      rw [← sum_fiberwise_eq_sum_filter (Q X) (R U) k]
      apply sum_congr rfl
      intro t ht
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ ≤ ∑ t ∈ R U, (c * ((H : ℝ)*S*L^2)) * w t := by
      apply sum_le_sum
      intro t ht
      exact mul_le_mul_of_nonneg_right
        ((absFiber_cap X t (mem_R.mp ht).1 e he b).trans (mul_le_mul_of_nonneg_left hb hc))
        (by unfold w; positivity)
    _ ≤ (c * ((H : ℝ)*S*L^2)) * ((U : ℝ) * L^3) := by
      rw [← mul_sum]
      have hs := (square_sum U).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hLG hlog 3) (by positivity : 0 ≤ (U:ℝ)))
      exact mul_le_mul_of_nonneg_left hs
        (mul_nonneg hc (by positivity : 0 ≤ (H:ℝ)*S*L^2))
    _ = 2*(H : ℝ)^2*S^2*L^5 := by
      calc
        _ = (c * (U : ℝ)) * ((H : ℝ)*S*L^5) := by ring
        _ = _ := by rw [hcU]; simp only [X,Nat.cast_mul]; ring
    _ ≤ _ := by
      have hpow : L^5 ≤ L^6 := pow_le_pow_right₀ hL (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2*(H:ℝ)^2*S^2),
        (show 0 ≤ (H:ℝ)^2*S^2*L^6 by positivity)]

end JointEnergy

open scoped BigOperators
open Finset JointGcd JointTau JointCoupled JointEnergy

namespace JointFinal

noncomputable def weight (e : ℤ) (f a b i j : ℕ) : ℝ :=
  if D e a b i j = 0 then 0 else (T (f*D e a b i j))*Real.sqrt ((f*D e a b i j).gcd (a*b) : ℝ)

theorem weight_nonneg (e : ℤ) (f a b i j : ℕ) : 0 ≤ weight e f a b i j := by
  unfold weight
  split
  · exact le_rfl
  · exact mul_nonneg (T_nonneg _) (Real.sqrt_nonneg _)

def gFac (f i a : ℕ) : ℝ := (f*i).gcd a

theorem gFac_nonneg (f i a : ℕ) : 0 ≤ gFac f i a := by unfold gFac; positivity

theorem gcd_product (f H Y : ℕ) :
    (∑ x ∈ P H Y ×ˢ P H Y, gFac f x.1.1 x.2.2 * gFac f x.2.1 x.1.2) =
      (∑ a ∈ R Y, ∑ i ∈ R H, gFac f i a)^2 := by
  rw [sum_product]
  simp only [P,sum_product]
  have h (i : ℕ) :
    (∑ b ∈ R Y, ∑ j ∈ R H, ∑ a ∈ R Y, gFac f i a * gFac f j b) =
      ∑ a ∈ R Y, ∑ b ∈ R Y, ∑ j ∈ R H, gFac f i a * gFac f j b := by
    calc
      _ = ∑ b ∈ R Y, ∑ a ∈ R Y, ∑ j ∈ R H, gFac f i a * gFac f j b := by
        apply sum_congr rfl
        intro b hb
        exact sum_comm
      _ = _ := sum_comm
  simp_rw [h, ← mul_sum]
  rw [sum_comm, pow_two]; simp only [sum_mul]

theorem cauchy_square (e : ℤ) (he : e=1 ∨ e= -1) (f H Y : ℕ) (hf:0<f) (hHY:0<H*Y)
    (L : ℝ) (hL : 1 ≤ L) (hH : 1+Real.log H ≤ L) (hY : 1+Real.log Y ≤ L)
    (hZ : 1+Real.log (2*(H*Y):ℕ) ≤ L) :
    (∑ x ∈ P H Y ×ˢ P H Y,
      (if D e x.2.2 x.1.2 x.1.1 x.2.1 = 0 then 0 else T (D e x.2.2 x.1.2 x.1.1 x.2.1)) *
      Real.sqrt (gFac f x.1.1 x.2.2 * gFac f x.2.1 x.1.2)) ≤
        2*(H:ℝ)^2*Y^2*T f*L^4 := by
  let w : (ℕ×ℕ)×(ℕ×ℕ) → ℝ := fun x =>
    if D e x.2.2 x.1.2 x.1.1 x.2.1 = 0 then 0 else T (D e x.2.2 x.1.2 x.1.1 x.2.1)
  let z : (ℕ×ℕ)×(ℕ×ℕ) → ℝ := fun x =>
    Real.sqrt (gFac f x.1.1 x.2.2 * gFac f x.2.1 x.1.2)
  have hD (x : (ℕ×ℕ)×(ℕ×ℕ)) : D e x.2.2 x.1.2 x.1.1 x.2.1 =
      (shift e (JointEnergy.val x.1,JointEnergy.val x.2)).natAbs := by
    unfold D shift JointEnergy.val
    push_cast
    congr 1
    ring
  have hX : (∑ x ∈ P H Y ×ˢ P H Y, w x^2) ≤ (2*(H:ℝ)*Y*L^3)^2 := by
    rw [sum_product]
    simp only [w,hD]
    grw [← tau_quadratic H Y hHY e he L hL hH hY hZ]
    apply sum_le_sum
    intro u hu
    apply sum_le_sum
    intro v hv
    by_cases h : (shift e (JointEnergy.val u,JointEnergy.val v)).natAbs=0 <;> simp [h]
  have hYbound : (∑ x ∈ P H Y ×ˢ P H Y, z x^2) ≤ ((H:ℝ)*Y*T f*L)^2 := by
    have hZ' (x : (ℕ×ℕ)×(ℕ×ℕ)) :
      z x ^ 2 = gFac f x.1.1 x.2.2 * gFac f x.2.1 x.1.2 :=
      Real.sq_sqrt (mul_nonneg (gFac_nonneg ..) (gFac_nonneg ..))
    simp_rw [hZ']
    rw [gcd_product]
    apply pow_le_pow_left₀ (sum_nonneg (fun a _ => sum_nonneg fun i _ => gFac_nonneg ..))
    have h := rectangular_gcd Y H f hf
    change (∑ a ∈ R Y, ∑ i ∈ R H, gFac f i a) ≤ (Y:ℝ)*H*T f*(1+Real.log Y) at h
    calc
      _ ≤ _ := h
      _ ≤ (Y:ℝ)*H*T f*L := mul_le_mul_of_nonneg_left hY (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (T_nonneg _))
      _ = _ := by ring
  change (∑ x ∈ P H Y ×ˢ P H Y, w x*z x) ≤ _
  calc
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ w z
    _ ≤ Real.sqrt ((2*(H:ℝ)*Y*L^3)^2) * Real.sqrt (((H:ℝ)*Y*T f*L)^2) :=
      mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hYbound) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    _ = _ := by
      have h0 : 0 ≤ L := by linarith
      rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (mul_nonneg
        (mul_nonneg (by positivity) (T_nonneg _)) h0)]
      ring

theorem strip (e : ℤ) (he : e=1 ∨ e= -1) (f g H Y : ℕ) (hf:0<f) (hg:0<g) (hHY:0<H*Y)
    (L : ℝ) (hL : 1 ≤ L) (hH : 1+Real.log H ≤ L) (hY : 1+Real.log Y ≤ L)
    (hZ : 1+Real.log (2*(H*Y):ℕ) ≤ L) :
    (∑ A ∈ R Y, ∑ B ∈ R Y, ∑ i ∈ R H, ∑ j ∈ R H,
      if A.Coprime B then weight e f (g*A) (g*B) i j else 0) ≤
        (g:ℝ)*T g * (2*(H:ℝ)^2*Y^2*(T f)^2*L^4) := by
  classical
  let X := fun (A B i j : ℕ) => (if D e A B i j = 0 then 0 else T (D e A B i j)) *
      Real.sqrt (gFac f i A * gFac f j B)
  have hc : 0 ≤ (g:ℝ)*T g*T f := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (T_nonneg _)) (T_nonneg _)
  have hX0 (A B i j) : 0 ≤ X A B i j := by
    unfold X
    apply mul_nonneg _ (Real.sqrt_nonneg _)
    split
    · exact le_rfl
    · exact T_nonneg _
  calc
    _ ≤ ∑ A ∈ R Y, ∑ B ∈ R Y, ∑ i ∈ R H, ∑ j ∈ R H, ((g:ℝ)*T g*T f)*X A B i j := by
      apply sum_le_sum
      intro A hA
      apply sum_le_sum
      intro B hB
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      by_cases hab : A.Coprime B
      · rw [ite_eq_left hab]
        by_cases hz : D e A B i j = 0
        · simp [X,weight,mulD,hz]
        · have hn : 0 < D e A B i j := Nat.pos_of_ne_zero hz
          have h' : D e (g*A) (g*B) i j ≠ 0 := by rw [mulD]; exact Nat.mul_ne_zero hg.ne' hz
          simp only [weight,ite_eq_right h', X,ite_eq_right hz]
          have hτ : T (f*D e (g*A) (g*B) i j) ≤ T f * (T g * T (D e A B i j)) := by
            rw [mulD]
            exact (submult _ _ hf (Nat.mul_pos hg hn)).trans
              (mul_le_mul_of_nonneg_left (submult _ _ hg hn) (T_nonneg _))
          calc
            _ ≤ (T f * (T g * T (D e A B i j))) *
                ((g:ℝ)*Real.sqrt (gFac f i A * gFac f j B)) :=
              mul_le_mul hτ (sqrt_upper e f g A B i j hg (mem_R.mp hA).1 (mem_R.mp hB).1 he hab)
                (Real.sqrt_nonneg _) (mul_nonneg (T_nonneg _) (mul_nonneg (T_nonneg _) (T_nonneg _)))
            _ = _ := by ring
      · rw [ite_eq_right hab]
        exact mul_nonneg hc (hX0 ..)
    _ = ((g:ℝ)*T g*T f)*∑ x ∈ P H Y ×ˢ P H Y, X x.2.2 x.1.2 x.1.1 x.2.1 := by
      simp only [P,sum_product,mul_sum]
      calc
        _ = ∑ A ∈ R Y, ∑ i ∈ R H, ∑ B ∈ R Y, ∑ j ∈ R H,
            ((g:ℝ)*T g*T f)*X A B i j := by
          apply sum_congr rfl
          exact fun _ _ => sum_comm
        _ = ∑ i ∈ R H, ∑ A ∈ R Y, ∑ B ∈ R Y, ∑ j ∈ R H,
            ((g:ℝ)*T g*T f)*X A B i j := sum_comm
        _ = ∑ i ∈ R H, ∑ B ∈ R Y, ∑ A ∈ R Y, ∑ j ∈ R H,
            ((g:ℝ)*T g*T f)*X A B i j := by
          apply sum_congr rfl
          exact fun _ _ => sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro i hi
          apply sum_congr rfl
          exact fun _ _ => sum_comm
    _ ≤ ((g:ℝ)*T g*T f)*(2*(H:ℝ)^2*Y^2*T f*L^4) :=
      mul_le_mul_of_nonneg_left (cauchy_square e he f H Y hf hHY L hL hH hY hZ) hc
    _ = _ := by ring

theorem regroup (S H f : ℕ) (e : ℤ) :
    (∑ a ∈ R S, ∑ b ∈ R S, ∑ i ∈ R H, ∑ j ∈ R H, weight e f a b i j) ≤
      ∑ g ∈ R S, ∑ A ∈ R (S/g), ∑ B ∈ R (S/g), ∑ i ∈ R H, ∑ j ∈ R H,
          if A.Coprime B then weight e f (g*A) (g*B) i j else 0 := by
  have hsplit (g A B : ℕ) :
      (if A.Coprime B then (∑ i ∈ R H, ∑ j ∈ R H, weight e f (g*A) (g*B) i j) else 0) =
      ∑ i ∈ R H, ∑ j ∈ R H, if A.Coprime B then weight e f (g*A) (g*B) i j else 0 := by
    by_cases h : A.Coprime B <;> simp [h]
  simp_rw [← hsplit]
  exact JointGroupIndependent.regroup S (fun a b => ∑ i ∈ R H, ∑ j ∈ R H, weight e f a b i j)
      (fun a b => sum_nonneg (fun i _ => sum_nonneg (fun j _ => weight_nonneg _ _ _ _ _ _)))

set_option maxHeartbeats 1000000 in
theorem main_bound (F H S : ℕ) (hF : 0<F) (hH : 0<H) (hS : 0<S)
    (e : ℤ) (he : e=1 ∨ e= -1) :
    let L := 1 + Real.log (2*(F:ℝ)*H*S)
    (∑ f ∈ R F, ∑ a ∈ R S, ∑ b ∈ R S, ∑ i ∈ R H, ∑ j ∈ R H, weight e f a b i j) ≤
      2*(F:ℝ)*(H:ℝ)^2*(S:ℝ)^2*L^9 := by
  let L := 1 + Real.log (2*(F:ℝ)*H*S)
  change _ ≤ 2*(F:ℝ)*H^2*S^2*L^9
  have hFr : (1:ℝ) ≤ F := by exact_mod_cast hF
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hSr : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hBase : (1:ℝ) ≤ 2*(F:ℝ)*H*S := by
    calc
      _ ≤ 2*(1:ℝ)*1*1 := by norm_num
      _ ≤ _ := by gcongr
  have hL : 1 ≤ L := by unfold L; linarith [Real.log_nonneg hBase]
  have logL {X : ℕ} (hX : 0 < X) (h'X : (X:ℝ) ≤ 2*(F:ℝ)*H*S) :
      1 + Real.log X ≤ L := by
    unfold L
    exact add_le_add (le_refl (1:ℝ)) (Real.log_le_log (by exact_mod_cast hX) h'X)
  have fL : 1 + Real.log (F:ℝ) ≤ L := logL hF (by
    calc
      (F:ℝ) ≤ 2*(F:ℝ)*1*1 := by nlinarith
      _ ≤ _ := by gcongr)
  have hL' : 1 + Real.log (H:ℝ) ≤ L := logL hH (by
    calc
      (H:ℝ) ≤ 2*(1:ℝ)*H*1 := by nlinarith
      _ ≤ _ := by gcongr)
  have sL : 1 + Real.log (S:ℝ) ≤ L := logL hS (by
    calc
      (S:ℝ) ≤ 2*(1:ℝ)*1*S := by nlinarith
      _ ≤ _ := by gcongr)
  have hG {f g : ℕ} (hf : 0 < f) (hg : g ∈ R S) :
    (∑ A ∈ R (S/g), ∑ B ∈ R (S/g), ∑ i ∈ R H, ∑ j ∈ R H,
      if A.Coprime B then weight e f (g*A) (g*B) i j else 0) ≤
    (2*(H:ℝ)^2*S^2*L^4)*(T f)^2*(T g/(g:ℝ)) := by
    have hgn := (mem_R.mp hg).1
    have hY : 0<S/g := (Nat.le_div_iff_mul_le hgn).mpr (by simpa using (mem_R.mp hg).2)
    have hYn : (S/g : ℕ) ≤ S := Nat.div_le_self _ _
    have hYr : ((S/g : ℕ):ℝ) ≤ S := by exact_mod_cast hYn
    have hY' : 1+Real.log ((S/g : ℕ):ℝ) ≤ L :=
      (add_le_add (le_refl (1:ℝ)) (Real.log_le_log (by exact_mod_cast hY) hYr)).trans sL
    have hZ' : 1+Real.log ((2*(H*(S/g)):ℕ):ℝ) ≤ L := logL (by positivity) (by
      push_cast
      calc
        2*((H:ℝ)*((S/g:ℕ):ℝ)) ≤ 2*((H:ℝ)*(S:ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYr (Nat.cast_nonneg H)) (by norm_num)
        _ = 2*(1:ℝ)*H*S := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFr (by norm_num))
            (Nat.cast_nonneg H)) (Nat.cast_nonneg S))
    refine (strip e he f g H (S/g) hf hgn (Nat.mul_pos hH hY) L hL hL' hY' hZ').trans ?_
    have hg0 : 0 < (g:ℝ) := by exact_mod_cast hgn
    have ht : ((S/g : ℕ) : ℝ) ≤ (S:ℝ)/g := Nat.cast_div_le
    calc
      _ ≤ (g:ℝ)*T g*(2*(H:ℝ)^2*((S:ℝ)/g)^2*(T f)^2*L^4) := by
        have hY2 : (((S/g : ℕ) : ℝ)^2) ≤ ((S:ℝ)/g)^2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2
        have h2H : 0 ≤ 2*(H:ℝ)^2 := by positivity
        have hL4 : 0 ≤ L^4 := pow_nonneg (by linarith : 0 ≤ L) _
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY2 h2H) (sq_nonneg (T f)))
            hL4) (mul_nonneg (Nat.cast_nonneg g) (T_nonneg g))
      _ = _ := by field_simp [hg0.ne'] <;> ring
  have hτF : (∑ f ∈ R F, (T f)^2) ≤ (F:ℝ)*L^3 := by
    refine (square_sum F).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hFr]) fL 3
  have hτS : (∑ g ∈ R S, T g/(g:ℝ)) ≤ L^2 := by
    refine (reciprocal S).trans ?_
    exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hSr]) sL 2
  calc
    _ ≤ ∑ f ∈ R F, ∑ g ∈ R S, (2*(H:ℝ)^2*S^2*L^4)*(T f)^2*(T g/(g:ℝ)) := by
      apply sum_le_sum
      intro f hf
      exact (regroup S H f e).trans (sum_le_sum fun g hg => hG (mem_R.mp hf).1 hg)
    _ = (2*(H:ℝ)^2*S^2*L^4)*(∑ f ∈ R F, (T f)^2)*(∑ g ∈ R S, T g/(g:ℝ)) := by
      simp only [mul_sum, sum_mul]
      exact sum_comm
    _ ≤ (2*(H:ℝ)^2*S^2*L^4)*((F:ℝ)*L^3)*L^2 := by
      have hL0 : 0 ≤ L := by linarith
      have hC : 0 ≤ 2*(H:ℝ)^2*S^2*L^4 := by positivity
      have hG0 : 0 ≤ ∑ g ∈ R S, T g/(g:ℝ) :=
        sum_nonneg (fun g _ => div_nonneg (T_nonneg _) (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hτF hC) hτS hG0
        (mul_nonneg hC (by positivity))
    _ = _ := by ring

end JointFinal


open scoped BigOperators in
theorem Conjectures.Goldbach.RoughJointDivisorAndGcdMeanForCoupledFrequencies : (by
  classical
  exact
    ∀ F H S : ℕ, 0 < F → 0 < H → 0 < S →
    ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
    let R := fun M : ℕ => Finset.Icc 1 M
    let k := fun a b i j : ℕ => ((i : ℤ) * b - ε * j * a).natAbs
    let L := 1 + Real.log (2 * (F : ℝ) * H * S)
    (∑ f ∈ R F, ∑ a ∈ R S, ∑ b ∈ R S, ∑ i ∈ R H, ∑ j ∈ R H,
      if k a b i j = 0 then (0 : ℝ) else
        ((f * k a b i j).divisors.card : ℝ) *
          Real.sqrt (Nat.gcd (f * k a b i j) (a * b) : ℝ)) ≤
      2 * (F : ℝ) * (H : ℝ)^2 * (S : ℝ)^2 * L^9) := by
  exact JointFinal.main_bound
