import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Bilinear

open Finset Filter KcShiftP71 KcShiftP71.TypeI
noncomputable section
namespace OppositeT75

def supported75 (x : ℝ) (N : ℤ) (A Q : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ q ∈ Q, (nq N a q : ℤ) = (a:ℤ)*q+N ∧
    4*x^(3/4:ℝ) ≤ (nq N a q : ℝ) ∧ (nq N a q : ℝ) ≤ x

def hits75 (N : ℤ) (A Q : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ a ∈ A, ∑ q ∈ Q, if nq N a q = n then (1:ℝ) else 0

def weight75 (N : ℤ) (k : ℕ) (l : ℕ → ℝ) (A Q : Finset ℕ) (n : ℕ) : ℝ :=
  1 / Vmass71 k l * hits75 N A Q n

def cap75 (x : ℝ) (A : Finset ℕ) (a : ℕ) : ℝ :=
  if a ∈ A then x else 1/2

def coef75 (Q : Finset ℕ) (q : ℕ) : ℂ := if q ∈ Q then 1 else 0

section
variable {N : ℤ} {x : ℝ} {k : ℕ} {l : ℕ → ℝ} {A Q : Finset ℕ}

lemma support75 (hx : 1 ≤ x) (hb : ∀ a ∈ A, ∀ q ∈ Q,
    4*x^(3/4:ℝ) ≤ (a:ℝ)*q + N ∧ (a:ℝ)*q + N ≤ x) :
    supported75 x N A Q := by
  intro a ha q hq
  have hh := hb a ha q hq
  have ht : 0 ≤ (a:ℝ)*q + N := (by positivity : 0 ≤ 4*x^(3/4:ℝ)).trans hh.1
  have ht' : (0:ℤ) ≤ (a:ℤ)*q + N := by exact_mod_cast ht
  have he : (nq N a q : ℤ) = (a:ℤ)*q+N := Int.toNat_of_nonneg ht'
  have hr : (nq N a q : ℝ) = (a:ℝ)*q + N := by exact_mod_cast he
  exact ⟨he, by rw [hr]; exact hh⟩

lemma row75 (hx : 1 ≤ x) (hb : supported75 x N A Q) (hQ : ∀ q ∈ Q, 1 ≤ q)
    (n a : ℕ) (ha1 : 1 ≤ a) :
    (if a ∈ A then ∑ q ∈ Q, if nq N a q = n then (1:ℂ) else 0 else 0) =
    if 0 < (n:ℤ)-N ∧ a ∣ ((n:ℤ)-N).toNat ∧ (1:ℝ)/2 ≤ n ∧ (n:ℝ) ≤ cap75 x A a
      then coef75 Q (((n:ℤ)-N).toNat / a) else 0 := by
  classical
  by_cases ha : a ∈ A
  swap
  · have hbad : ¬ ((1:ℝ)/2 ≤ n ∧ (n:ℝ) ≤ (1:ℝ)/2) := by
      rcases Nat.eq_zero_or_pos n with h|h
      · simp [h]
      · have hn : (1:ℝ) ≤ n := by exact_mod_cast h
        intro hc
        linarith [hc.2]
    rw [if_neg ha, if_neg]
    intro hc
    exact hbad ⟨hc.2.2.1, by simpa only [cap75,if_neg ha] using hc.2.2.2⟩
  rw [if_pos ha]
  let r := ((n:ℤ)-N).toNat / a
  have hit (q : ℕ) (hq : q ∈ Q) (he : nq N a q = n) :
      q = r ∧ 0 < (n:ℤ)-N ∧ a ∣ ((n:ℤ)-N).toNat ∧
         (1:ℝ)/2 ≤ n ∧ (n:ℝ) ≤ cap75 x A a := by
    obtain ⟨h1,h2,h3⟩ := hb a ha q hq
    rw [he] at h1 h2 h3
    have h4 : (n:ℤ)-N = ((a*q:ℕ):ℤ) := by rw [h1]; push_cast; ring
    have h5 : ((n:ℤ)-N).toNat = a*q := by rw [h4, Int.toNat_natCast]
    have h6 : (0:ℤ) < (n:ℤ)-N := by
      rw [h4]
      exact_mod_cast Nat.mul_pos ha1 (hQ q hq)
    have hp := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 3/4)
    refine ⟨?_, h6, by rw [h5]; exact dvd_mul_right _ _, by linarith, by simpa [cap75, ha]⟩
    unfold r
    rw [h5, Nat.mul_div_cancel_left _ ha1]
  by_cases hr : r ∈ Q
  swap
  · have hz : (∑ q ∈ Q, if nq N a q = n then (1:ℂ) else 0) = 0 := by
      refine sum_eq_zero fun q hq => if_neg fun he => hr ?_
      rwa [← (hit q hq he).1]
    simp [hz, coef75, show ((n:ℤ)-N).toNat / a ∉ Q from hr]
  rw [sum_eq_single_of_mem r hr]
  · unfold coef75
    rw [if_pos (show ((n:ℤ)-N).toNat / a ∈ Q from hr)]
    by_cases he : nq N a r = n
    · rw [if_pos he, if_pos (hit r hr he).2]
    · rw [if_neg he, if_neg]
      rintro ⟨h1,h2,-,-⟩
      apply he
      have hh := Nat.mul_div_cancel' h2
      have heq : (a:ℤ) * r = (n:ℤ)-N := by
        rw [← Int.natCast_mul, show a*r = _ from hh, Int.toNat_of_nonneg h1.le]
      unfold nq
      rw [heq, sub_add_cancel]
      simp
  · intro q hq hqr
    exact if_neg fun he => hqr (hit q hq he).1

lemma match75 (hx : 1 ≤ x) (hb : supported75 x N A Q) (hQ : ∀ q ∈ Q, 1 ≤ q)
    (hA : A ⊆ Aset71 k l) :
    KcShiftP71.T2.Matches75 N k l (fun _ => 1/2) (cap75 x A) (coef75 Q) (weight75 N k l A Q) := by
  classical
  intro n
  unfold weight75 hits75
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  congr 1
  have hf : (Aset71 k l).filter (· ∈ A) = A := by
    ext a
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun ha => hA ha
  conv_lhs => enter [1]; rw [← hf]
  rw [sum_filter, sum_filter]
  exact sum_congr rfl fun a ha => row75 hx hb hQ n a (mem_Icc.mp (mem_filter.mp ha).1).1

lemma hits75_support (hb : supported75 x N A Q) {n : ℕ} (hn : hits75 N A Q n ≠ 0) :
    4*x^(3/4:ℝ) ≤ n ∧ (n:ℝ) ≤ x := by
  by_contra hc
  apply hn
  unfold hits75
  refine sum_eq_zero fun a ha => sum_eq_zero fun q hq => if_neg ?_
  intro he
  apply hc
  rw [← he]
  exact (hb a ha q hq).2

lemma weight75_support (hb : supported75 x N A Q) {n : ℕ}
    (hn : weight75 N k l A Q n ≠ 0) :
    4*x^(3/4:ℝ) ≤ n ∧ (n:ℝ) ≤ x :=
  hits75_support hb (right_ne_zero_of_mul hn)

lemma hits75_bound (hb : supported75 x N A Q) (hA : A ⊆ Aset71 k l) (n : ℕ) :
    0 ≤ hits75 N A Q n ∧ hits75 N A Q n ≤ (A.card:ℝ) := by
  classical
  constructor
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  · calc
      _ ≤ ∑ _a ∈ A, (1:ℝ) := by
        apply sum_le_sum
        intro a ha
        rw [sum_boole, Nat.cast_le_one]
        rw [Finset.card_le_one]
        intro p hp q hq
        obtain ⟨hp',ep⟩ := mem_filter.mp hp
        obtain ⟨hq',eq⟩ := mem_filter.mp hq
        have e1 := (hb a ha p hp').1
        have e2 := (hb a ha q hq').1
        rw [ep] at e1
        rw [eq] at e2
        have ha1 := (mem_Icc.mp (mem_filter.mp (hA ha)).1).1
        have ha0 : (a:ℤ) ≠ 0 := by omega
        exact_mod_cast mul_left_cancel₀ ha0 (add_right_cancel (e1.symm.trans e2))
      _ = _ := by simp

lemma state75 (hx : 1 ≤ x) (hb : supported75 x N A Q) {n : ℕ}
    (hn : weight75 N k l A Q n ≠ 0) :
    x ^ (1/10:ℝ) < (n:ℝ) ∧ 1 ≤ n ∧ n ≤ ⌊x⌋₊ := by
  obtain ⟨hl,hu⟩ := weight75_support hb hn
  have he := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/10:ℝ) ≤ 3/4)
  have he' := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/10)
  exact ⟨by linarith, by exact_mod_cast (by linarith : (1:ℝ) ≤ n), Nat.le_floor hu⟩

lemma sum75 (hx : 1 ≤ x) (hb : supported75 x N A Q) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, f n * hits75 N A Q n =
      ∑ a ∈ A, ∑ q ∈ Q, f (nq N a q) := by
  simp only [hits75, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have hh := (hb a ha q hq).2
  have h1 := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 3/4)
  have hm : nq N a q ∈ Icc 1 ⌊x⌋₊ :=
    mem_Icc.mpr ⟨by exact_mod_cast (by linarith [hh.1] : (1:ℝ) ≤ nq N a q), Nat.le_floor hh.2⟩
  rw [sum_eq_single_of_mem _ hm]
  · simp
  · intro i _ hi
    rw [if_neg (Ne.symm hi), mul_zero]

lemma scale75 (hV : Vmass71 k l ≠ 0) (f : ℕ → ℝ) :
    Vmass71 k l * (∑ n ∈ Icc 1 ⌊x⌋₊, f n * weight75 N k l A Q n) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, f n * hits75 N A Q n := by
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  unfold weight75
  field_simp

end
end OppositeT75
end
