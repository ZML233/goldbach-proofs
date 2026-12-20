import Conjectures.Goldbach.KusminLandau1927FirstDerivativeExponentialSum
import Conjectures.Goldbach.VanDerCorput1922SecondDerivativeExponentialSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

noncomputable section
namespace Pos15Quad
open Finset
open scoped ComplexConjugate

def exp1 (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
def phase (a b x : ℝ) := a*x^2+b*x
def S (N : ℕ) (a b : ℝ) : ℂ := ∑ n ∈ Icc 1 N, exp1 (phase a b n)

lemma deriv1 (a b : ℝ) : deriv (phase a b) = fun x => 2*a*x+b := by
  ext x
  have h := (((hasDerivAt_id' x).pow 2).const_mul a).add ((hasDerivAt_id' x).const_mul b)
  unfold phase
  exact h.deriv.trans (by ring)

lemma deriv2 (a b x : ℝ) : deriv (deriv (phase a b)) x = 2*a := by
  rw [deriv1]
  simp

lemma int_sum (N : ℕ) (a b : ℝ) :
    S N a b = ∑ n ∈ Ioc (0:ℤ) (N:ℤ), exp1 (phase a b n) := by
  unfold S
  refine sum_bij' (fun n _ => (n:ℤ)) (fun n _ => n.toNat) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_Icc,mem_Ioc] at *
    omega
  · intro n hn
    simp only [mem_Icc,mem_Ioc] at *
    omega
  · intro n _
    simp
  · intro n hn
    rw [mem_Ioc] at hn
    omega
  · intro n _
    simp

lemma trivial (N : ℕ) (a b : ℝ) : ‖S N a b‖ ≤ N := by
  apply (norm_sum_le _ _).trans
  have h (t : ℝ) : ‖exp1 t‖ = 1 := by
    rw [exp1,Complex.norm_exp]
    simp
  simp [h, Nat.card_Icc]

theorem second :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (a b : ℝ), 1 ≤ N → a ≠ 0 →
    ‖S N a b‖ ≤ C * (N * Real.sqrt |2*a| + 1 / Real.sqrt |2*a|) := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.VanDerCorput1922SecondDerivativeExponentialSum
  refine ⟨C,hC,?_⟩
  intro N a b hN ha
  have ht : 0 < |2*a| := abs_pos.mpr (mul_ne_zero (by norm_num) ha)
  have hf : ContDiff ℝ 2 (phase a b) := by unfold phase; fun_prop
  have H := h 0 N (by omega) _ 1 ht le_rfl _ hf.contDiffOn
    (fun x _ => by rw [deriv2]; simp)
  rw [int_sum]
  simpa [exp1] using H

lemma periodic (N : ℕ) (a b : ℝ) (k : ℤ) : S N a (b-k) = S N a b := by
  apply sum_congr rfl
  intro n _
  unfold exp1 phase
  have he : (2 * Real.pi * Complex.I * ((↑(a * (n : ℝ)^2 + (b-k)*n)) : ℂ)) =
      2 * Real.pi * Complex.I * ((↑(a * (n : ℝ)^2 + b*n)) : ℂ) +
        ↑(-k*(n:ℤ)) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma reflect (N : ℕ) (a b : ℝ) : ‖S N (-a) (-b)‖ = ‖S N a b‖ := by
  rw [← Complex.norm_conj (S N a b)]
  congr 1
  unfold S
  rw [map_sum]
  apply sum_congr rfl
  intro n _
  unfold exp1 phase
  rw [← Complex.exp_conj]
  push_cast
  simp [map_ofNat]
  ring_nf

theorem first :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (a b l₀ : ℝ) (k : ℤ),
    1 ≤ N → 0 ≤ a → 0 < l₀ → l₀ ≤ 1/2 →
    l₀ ≤ b-k → b-k + 2*a*N ≤ 1-l₀ →
    ‖S N a b‖ ≤ C / l₀ := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.KusminLandau1927FirstDerivativeExponentialSum
  refine ⟨C,hC,?_⟩
  intro N a b l k hN ha hl hl' hlo hhi
  rw [← periodic N a b k]
  apply h 1 N hN (phase a (b-k)) (by unfold phase; fun_prop) _ _ hl hl'
  · intro t ht ht'
    rw [deriv1]
    have ht0 : 0 ≤ t := by norm_num at ht; linarith
    have h1 : 0 ≤ 2*a*t := by positivity
    have h2 := mul_le_mul_of_nonneg_left ht' (show 0 ≤ 2*a by positivity)
    constructor <;> linarith
  · rw [deriv1]
    intro i _ j _ hij
    exact add_le_add (mul_le_mul_of_nonneg_left hij (by positivity)) le_rfl

theorem uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : ℝ) (N : ℕ) (a b : ℝ),
    1 ≤ X → 1 ≤ N → (N:ℝ) ≤ 2*X → |a| * X ≤ 15 →
    ‖S N a b‖ * Real.sqrt (1 + |a| * X^2) ≤ K*X := by
  obtain ⟨C,hC,h⟩ := second
  refine ⟨4+61*C, by positivity, ?_⟩
  intro X N a b hX hN hn ha
  have hxp : 0 < X := by linarith
  by_cases hsmall : |a| * X^2 ≤ 1
  · have hs : Real.sqrt (1+|a| * X^2) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      constructor <;> linarith
    exact (mul_le_mul ((trivial N a b).trans hn) hs (by positivity) (by positivity)).trans
      (by nlinarith)
  have hne : a ≠ 0 := by intro e; simp [e] at hsmall
  have h2 : |2*a|=2*|a| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hroot : 0 < Real.sqrt |2*a| := Real.sqrt_pos.2 (abs_pos.mpr (by positivity))
  have hs : Real.sqrt (1+|a| * X^2) ≤ Real.sqrt |2*a| * X := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (abs_nonneg _), h2]
    exact ⟨by positivity, by linarith⟩
  have hc : (N:ℝ)*|2*a| ≤ 60 := by
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_right hn (abs_nonneg a)]
  have hb : ‖S N a b‖ * Real.sqrt |2*a| ≤ C*61 := by
    refine (mul_le_mul_of_nonneg_right (h N a b hN hne) hroot.le).trans ?_
    rw [mul_assoc, add_mul, div_mul_cancel₀ _ hroot.ne', mul_assoc,
      ← sq, Real.sq_sqrt (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  refine (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hxp.le

theorem far :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (a b D : ℝ),
      1 ≤ N → 0 < D → (∀ k : ℤ, D ≤ |b-k|) → 4*|a| * N ≤ D →
      ‖S N a b‖ ≤ K / D := by
  obtain ⟨C,hC,h⟩ := first
  refine ⟨2*C,by positivity,?_⟩
  intro N a b D hN hD hsep ha
  have aux (r s : ℝ) (hr : 0 ≤ r) (ht : 4*r*N ≤ D)
      (hd : ∀ k : ℤ, D ≤ |s-k|) : ‖S N r s‖ ≤ 2*C / D := by
    have h1 := hd ⌊s⌋
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))] at h1
    have h2 := hd (⌊s⌋+1)
    push_cast at h2
    rw [abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one _))] at h2
    refine (h N r s (D/2) ⌊s⌋ hN hr (by linarith) (by linarith)
      (by linarith) (by linarith)).trans_eq ?_
    ring
  rcases le_total 0 a with hp|hn
  · exact aux a b hp (by rwa [abs_of_nonneg hp] at ha) hsep
  · rw [← reflect]
    apply aux (-a) (-b) (by linarith) (by rwa [abs_of_nonpos hn] at ha)
    intro k
    rw [show -b - (k:ℝ) = -(b-↑(-k)) by push_cast; ring, abs_neg]
    exact hsep (-k)

end Pos15Quad
end

namespace Pos15Quad
open Finset
noncomputable section

def rank (q i : ℕ) : ℝ := min ((i:ℝ)+1) ((q:ℝ)-i)

lemma rank_pos {q i : ℕ} (hi : i < q) : 0 < rank q i := by
  unfold rank
  exact lt_min (by positivity) (sub_pos.mpr (by exact_mod_cast hi))

lemma rankSum (q : ℕ) :
    ∑ i ∈ range q, (rank q i)⁻¹ ≤ 2*(1 + Real.log q) := by
  have h : ∑ d ∈ Icc 1 q, (d:ℝ)⁻¹ ≤ 1 + Real.log q := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log q
  have hl : ∑ i ∈ range q, ((i:ℝ)+1)⁻¹ = ∑ d ∈ Icc 1 q, (d:ℝ)⁻¹ := by
    refine sum_bij' (fun i _ => i+1) (fun i _ => i-1) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; simp only [mem_Icc,mem_range] at *; first | omega | simp
  have hr : ∑ i ∈ range q, ((q:ℝ)-i)⁻¹ = ∑ d ∈ Icc 1 q, (d:ℝ)⁻¹ := by
    refine sum_bij' (fun i _ => q-i) (fun i _ => q-i) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; simp only [mem_Icc,mem_range] at *; first | omega | rw [Nat.cast_sub hi.le]
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hl.le.trans h) (hr.le.trans h))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hp : 0 < (q:ℝ)-i := sub_pos.mpr (by exact_mod_cast mem_range.mp hi)
  unfold rank
  rcases le_total ((i:ℝ)+1) ((q:ℝ)-i) with he|he
  · rw [min_eq_left he]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right he]
    exact le_add_of_nonneg_left (by positivity)

lemma separated {q i : ℕ} (hi : i < q) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hr : 4 ≤ rank q i) (k : ℤ) :
    rank q i / (2*q) ≤ |((i:ℝ)-u)/q - k| := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hl : rank q i ≤ (i:ℝ)+1 := min_le_left _ _
  have ht : rank q i ≤ (q:ℝ)-i := min_le_right _ _
  rcases le_or_gt k 0 with hk|hk
  · have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast hk
    apply le_trans _ (le_abs_self _)
    have h : rank q i / (2*q) ≤ ((i:ℝ)-u)/q :=
      (div_le_div_iff₀ (by positivity) hq).mpr (by nlinarith)
    linarith
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    apply le_trans _ (neg_le_abs _)
    have h : rank q i / (2*q) ≤ ((q:ℝ)-((i:ℝ)-u))/q :=
      (div_le_div_iff₀ (by positivity) hq).mpr (by nlinarith)
    rw [sub_div,div_self hq.ne'] at h
    linarith

theorem envelope :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : ℝ) (N q i : ℕ) (a u : ℝ),
    1 ≤ X → 1 ≤ N → (N:ℝ) ≤ 2*X → i < q → |a| * X*q ≤ 15 →
    (q:ℝ) ≤ X → 0 ≤ u → u ≤ 1 →
    ‖S N a (((i:ℝ)-u)/q)‖ * Real.sqrt (1 + |a| * X^2) ≤ K*X*(rank q i)⁻¹ := by
  obtain ⟨C,hC,h⟩ := uniform
  obtain ⟨B,hB,g⟩ := far
  refine ⟨256*C+32*B,by positivity,?_⟩
  intro X N q i a u hX hN hn hi ha hq hu hu'
  have hp : 0 < X := by linarith
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqp : 0 < (q:ℝ) := by linarith
  have hr := rank_pos hi
  rw [← div_eq_mul_inv,le_div_iff₀ hr]
  by_cases hm : rank q i ≤ 256
  · have hs : |a| * X ≤ 15 :=
      (le_mul_of_one_le_right (by positivity) hq1).trans ha
    refine (mul_le_mul (h X N _ _ hX hN hn hs) hm hr.le (by positivity)).trans ?_
    nlinarith
  have hd : 4*|a| * N ≤ rank q i / (2*q) := by
    rw [le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ |a| * q by positivity)
    linarith
  have hg := g N a _ _ hN (by positivity) (separated hi hu hu' (by linarith)) hd
  have hh : ‖S N a (((i:ℝ)-u)/q)‖ * rank q i ≤ 2*B*q := by
    rw [div_div_eq_mul_div, le_div_iff₀ hr] at hg
    linarith
  have hr' : (q:ℝ)*Real.sqrt (1+|a| * X^2) ≤ 16*X := by
    have hle : Real.sqrt (1+|a| * X^2) ≤ 1+|a| * X^2 :=
      by
        have hh : 1 ≤ 1+|a| * X^2 := by simp; positivity
        exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    refine (mul_le_mul_of_nonneg_left hle hqp.le).trans ?_
    linarith [mul_le_mul_of_nonneg_right ha hp.le]
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hr' hB.le, mul_pos hC hp]

lemma shift_sum (N q : ℕ) [NeZero q] (a t : ℝ) :
    (∑ h : ZMod q, ‖S N a (h.val/(q:ℝ)-t)‖) =
    ∑ i ∈ range q, ‖S N a (((i:ℝ)-Int.fract (q*t))/q)‖ := by
  let k := ⌊(q:ℝ)*t⌋
  let f := fun h : ZMod q => ‖S N a (h.val/(q:ℝ)-t)‖
  change ∑ h, f h = _
  rw [← Equiv.sum_comp (Equiv.addRight (k : ZMod q)) f]
  refine sum_bij' (fun h _ => h.val) (fun i _ => (i:ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro h _
    exact mem_range.mpr h.val_lt
  · intro i _
    exact mem_univ _
  · intro h _
    exact ZMod.natCast_zmod_val h
  · intro i hi
    exact ZMod.val_natCast_of_lt (mem_range.mp hi)
  intro h _
  have hd : (q:ℤ) ∣ (h.val:ℤ)+k-((h+(k:ZMod q)).val:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,sub_self]
  obtain ⟨l,hl⟩ := hd
  have hr : (h.val:ℝ) + k - ((h+(k:ZMod q)).val:ℝ) = q*(l:ℝ) := by exact_mod_cast hl
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have he : ((h+(k:ZMod q)).val:ℝ)/q - t =
      ((h.val:ℝ)-Int.fract (q*t))/q - l := by
    rw [Int.fract]
    change _ = ((h.val:ℝ)-(q*t-(k:ℝ)))/q-l
    field_simp
    linarith
  change ‖S N a (((h+(k:ZMod q)).val:ℝ)/q - t)‖ = _
  rw [he,periodic]

theorem total :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : ℝ) (N q : ℕ) [NeZero q] (a t : ℝ),
    1 ≤ X → 1 ≤ N → (N:ℝ) ≤ 2*X → |a| * X*q ≤ 15 → (q:ℝ) ≤ X →
    (∑ h : ZMod q, ‖S N a (h.val/(q:ℝ)-t)‖) * Real.sqrt (1 + |a| * X^2)
      ≤ K*X*(1 + Real.log q) := by
  obtain ⟨C,hC,h⟩ := envelope
  refine ⟨2*C,by positivity,?_⟩
  intro X N q _ a t hX hN hn ha hq
  have hx : 0 < X := by linarith
  rw [shift_sum,sum_mul]
  calc
    _ ≤ ∑ i ∈ range q, C*X*(rank q i)⁻¹ := by
      apply sum_le_sum
      intro i hi
      exact h X N q i a _ hX hN hn (mem_range.mp hi) ha hq (Int.fract_nonneg _)
        (Int.fract_lt_one _).le
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (rankSum q) (by positivity : 0 ≤ C*X)).trans_eq
        (by ring)

theorem total_far :
    ∃ K : ℝ, 0 < K ∧ ∀ (N q : ℕ) [NeZero q] (a t D : ℝ),
      1 ≤ N → 0 < D → (∀ k : ℤ, D*q ≤ |t*q-k|) → 4*|a| * N ≤ D →
      (∑ h : ZMod q, ‖S N a (h.val/(q:ℝ)-t)‖) ≤ q*(K/D) := by
  obtain ⟨C,hC,h⟩ := far
  refine ⟨C,hC,?_⟩
  intro N q _ a t D hn hd ht ha
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  refine (sum_le_sum (g:=fun _ => C/D) ?_).trans_eq (by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul])
  intro i _
  refine h _ _ _ _ hn hd ?_ ha
  intro k
  apply le_of_mul_le_mul_right _ hq
  have he : |(i.val:ℝ)/q-t-k| * q = |t*q-↑((i.val:ℤ)-k*q)| := by
    conv_lhs => rhs; rw [← abs_of_pos hq]
    rw [← abs_mul,← abs_neg (t*q-_)]
    congr 1
    push_cast
    field_simp
    ring
  rw [he]
  exact ht _

end
end Pos15Quad



namespace Pos15Gauss
open Finset
variable {m : ℕ} [NeZero m]

def zeros (a : ZMod m) := (univ.filter (fun h : ZMod m => h*a = 0)).card

lemma multiples_le (d : ℕ) (hd : d ∣ m) :
    (univ.filter (fun x : ZMod m => d ∣ x.val)).card ≤ m / d := by
  have hd0 := Nat.pos_of_dvd_of_pos hd (NeZero.pos m)
  rw [← card_range (m/d)]
  apply card_le_card_of_injOn (fun x : ZMod m => x.val / d)
  · intro x hx
    change x.val / d ∈ range (m/d)
    rw [mem_range, Nat.div_lt_iff_lt_mul hd0, Nat.div_mul_cancel hd]
    exact x.val_lt
  · intro x hx y hy h
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    apply ZMod.val_injective
    simpa only [Nat.div_mul_cancel hx', Nat.div_mul_cancel hy'] using
      congrArg (fun u : ℕ => u*d) h

theorem zeros_cast (a : ℕ) : zeros (a : ZMod m) ≤ m.gcd a := by
  let g := m.gcd a
  have hg : g ∣ m := Nat.gcd_dvd_left _ _
  have hp := Nat.pos_of_dvd_of_pos hg (NeZero.pos m)
  have hd : m/g ∣ m := ⟨g,(Nat.div_mul_cancel hg).symm⟩
  refine le_trans (card_le_card ?_) ((multiples_le (m/g) hd).trans ?_)
  · intro x hx
    have h := (mem_filter.mp hx).2
    have hax : m ∣ a * x.val := by
      apply (ZMod.natCast_eq_zero_iff _ m).mp
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm, h]
    refine mem_filter.mpr ⟨mem_univ _, (Nat.div_dvd_iff_dvd_mul hg hp).mpr ?_⟩
    change m ∣ m.gcd a * x.val
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right _ _) hax
  · have hpos := Nat.pos_of_dvd_of_pos hd (NeZero.pos m)
    have hh := Nat.div_mul_le_self m (m/g)
    apply le_of_mul_le_mul_right _ hpos
    exact hh.trans_eq (Nat.mul_div_cancel' hg).symm

theorem zeros_sum : ∑ a : ZMod m, zeros a ≤ m.divisors.card * m := by
  have hmem : ∀ x ∈ (univ : Finset (ZMod m)), m.gcd x.val ∈ m.divisors :=
    fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne m⟩
  rw [← sum_fiberwise_of_maps_to (g := fun x : ZMod m => m.gcd x.val) hmem zeros]
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro d hd
  let S := univ.filter fun x : ZMod m => m.gcd x.val = d
  have hc : S.card ≤ m/d := by
    refine le_trans (card_le_card ?_) (multiples_le d (Nat.mem_divisors.mp hd).1)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2 ▸ Nat.gcd_dvd_right m x.val⟩
  calc
    _ ≤ ∑ _x ∈ S, d := by
      apply sum_le_sum
      intro x hx
      have hh := zeros_cast (m:=m) x.val
      rw [ZMod.natCast_zmod_val, (mem_filter.mp hx).2] at hh
      exact hh
    _ ≤ m := by
      rw [sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self _ _)

lemma affine_sum (a b : ZMod m) (f : ZMod m → ℕ) :
    ∑ x : ZMod m, f (x*a+b) ≤ zeros a * ∑ y, f y := by
  rw [← sum_fiberwise univ (fun x => x*a+b) (fun x => f (x*a+b)), mul_sum]
  apply sum_le_sum
  intro y _
  let S := univ.filter fun x : ZMod m => x*a+b=y
  have hc : S.card ≤ zeros a := by
    by_cases h : S.Nonempty
    · obtain ⟨z,hz⟩ := h
      apply card_le_card_of_injOn (fun x : ZMod m => x-z)
      · intro x hx
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        change (x-z)*a=0
        linear_combination (mem_filter.mp hx).2 - (mem_filter.mp hz).2
      · exact fun _ _ _ _ he => sub_left_inj.mp he
    · simp [not_nonempty_iff_eq_empty.mp h]
  calc
    _ = ∑ _x ∈ S, f y := sum_congr rfl (fun x hx => congrArg f (mem_filter.mp hx).2)
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hc

lemma zeros_mul (a b : ZMod m) : zeros (a*b) ≤ zeros a * zeros b := by
  have h := affine_sum a 0 (fun x => if x*b = 0 then 1 else 0)
  simpa only [add_zero, mul_assoc, ← sum_filter, sum_const, smul_eq_mul, mul_one, zeros] using h

lemma zeros_mono (a b : ZMod m) : zeros a ≤ zeros (b*a) := by
  apply card_le_card
  intro h hh
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [mul_left_comm, (mem_filter.mp hh).2, mul_zero]

lemma zeros_two : zeros (2 : ZMod m) ≤ 2 := by
  have h := (zeros_cast (m:=m) 2).trans (Nat.gcd_le_right m (by decide))
  simpa using h

theorem triple_sum (A : ZMod m) :
    (∑ d : ZMod m, ∑ x : ZMod m, ∑ y : ZMod m,
      zeros (2*A*d*(y-x)*(x+y+d))) ≤
    4 * zeros A * (m.divisors.card * m)^3 := by
  let T := m.divisors.card * m
  have inner (d r : ZMod m) :
      (∑ x : ZMod m, zeros (2*A*d*r*(x+(r+x)+d))) ≤
        4 * zeros A * zeros d * zeros r * T := by
    calc
      _ ≤ ∑ x : ZMod m, zeros (2*A*d*r) * zeros (x*2+(r+d)) := by
        apply sum_le_sum
        intro x _
        rw [show x+(r+x)+d=x*2+(r+d) by ring]
        exact zeros_mul _ _
      _ ≤ zeros (2*A*d*r) * (zeros 2 * T) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ ((affine_sum 2 (r+d) zeros).trans
          (Nat.mul_le_mul_left _ zeros_sum))
      _ ≤ _ := by
        have h := (zeros_mul (2*A*d) r).trans (Nat.mul_le_mul_right _
          ((zeros_mul (2*A) d).trans (Nat.mul_le_mul_right _
            ((zeros_mul 2 A).trans (Nat.mul_le_mul_right _ zeros_two)))))
        exact (Nat.mul_le_mul h (Nat.mul_le_mul_right T zeros_two)).trans_eq (by ring)
  calc
    _ ≤ ∑ d : ZMod m, 4 * zeros A * zeros d * T * T := by
      apply sum_le_sum
      intro d _
      calc
        _ = ∑ r : ZMod m, ∑ x : ZMod m, zeros (2*A*d*r*(x+(r+x)+d)) := by
          rw [sum_comm (s := univ) (t := univ) (f := fun r x : ZMod m =>
            zeros (2*A*d*r*(x+(r+x)+d)))]
          apply sum_congr rfl
          intro x _
          symm
          apply Fintype.sum_equiv (Equiv.addRight x)
          intro r
          simp
        _ ≤ ∑ r : ZMod m, 4 * zeros A * zeros d * zeros r * T := by
          exact sum_le_sum fun r _ => inner d r
        _ ≤ _ := by
          rw [← sum_mul, ← mul_sum]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ zeros_sum)
    _ ≤ _ := by
      rw [← sum_mul, ← sum_mul, ← mul_sum]
      exact (Nat.mul_le_mul_right T (Nat.mul_le_mul_right T
        (Nat.mul_le_mul_left (4 * zeros A) (zeros_sum (m:=m))))).trans_eq (by unfold T; ring)

end Pos15Gauss


namespace Pos15Gauss
noncomputable section
open Finset
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

abbrev E (x : ZMod m) : ℂ := ZMod.stdAddChar x

lemma unitE (x : ZMod m) : ‖E x‖ = 1 := by
  simp only [E, ZMod.stdAddChar_apply, Circle.norm_coe]

lemma eSub (x y : ZMod m) : E x * conj (E y) = E (x-y) := by
  have hc : conj (E y) = E (-y) := by
    apply mul_left_cancel₀ (show E y ≠ 0 by exact norm_ne_zero_iff.mp (by rw [unitE]; norm_num))
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unitE]
    simp [E, ← AddChar.map_add_eq_mul]
  rw [hc,sub_eq_add_neg]
  exact (ZMod.stdAddChar.map_add_eq_mul _ _).symm

lemma translate_sum (f : ZMod m → ℂ) (a : ZMod m) :
    ∑ r, f (r+a) = ∑ r, f r :=
  Equiv.sum_comp (Equiv.addRight a) f

def G (a b : ZMod m) : ℂ := ∑ r : ZMod m, E (a*r^2+b*r)


lemma gauss_identity (a b : ZMod m) :
    G a b * conj (G a b) =
      ∑ h : ZMod m, E (a*h^2+b*h) * (if h*(2*a) = 0 then (m:ℂ) else 0) := by
  unfold G
  rw [map_sum, mul_sum]
  calc
    _ = ∑ r : ZMod m, ∑ h : ZMod m,
        E (a*(h+r)^2+b*(h+r)) * conj (E (a*r^2+b*r)) := by
      apply sum_congr rfl
      intro r _
      rw [← sum_mul, translate_sum (fun t => E (a*t^2+b*t))]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      have hh := AddChar.sum_mulShift (h*(2*a)) (ZMod.isPrimitive_stdAddChar m)
      rw [ZMod.card, apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_zero] at hh
      rw [← hh, mul_sum]
      apply sum_congr rfl
      intro r _
      rw [eSub]
      unfold E
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring

theorem gauss_sq_bound (a b : ZMod m) :
    ‖G a b‖^2 ≤ (zeros (2*a) : ℝ) * m := by
  have hv : ‖G a b * conj (G a b)‖ = ‖G a b‖^2 := by
    rw [norm_mul, Complex.norm_conj, sq]
  rw [← hv, gauss_identity]
  refine le_trans (norm_sum_le _ _) ?_
  simp only [norm_mul, unitE, one_mul]
  simp [apply_ite norm, ← sum_filter, zeros]

def H (l t a j h : ZMod m) : ℂ :=
  ∑ r : ZMod m, E (l*(a*r^2-2*j*t*r+j*t^2)-h*r)

theorem complete_shift (l t a j h u : ZMod m) (hu : a*u=1) :
    H l t a j h =
      E (l*j*t^2 - (l*t^2*j^2+h*t*j)*u) * G (l*a) (-h) := by
  unfold H G
  rw [← translate_sum (fun r => E (l*(a*r^2-2*j*t*r+j*t^2)-h*r)) (j*t*u), mul_sum]
  apply sum_congr rfl
  intro r _
  unfold E
  rw [← AddChar.map_add_eq_mul]
  congr 1
  linear_combination (l*j^2*t^2*u + 2*l*j*t*r) * hu

def curvature (u : ZMod m → ZMod m) (d x y : ZMod m) : ZMod m :=
  u x - u y - (u (x+d) - u (y+d))

omit [NeZero m] in
theorem curvature_num (u : ZMod m → ZMod m) (d x y : ZMod m)
    (hx : x*u x=1) (hy : y*u y=1) (hx' : (x+d)*u (x+d)=1) (hy' : (y+d)*u (y+d)=1) :
    x*y*(x+d)*(y+d)*curvature u d x y = d*(y-x)*(x+y+d) := by
  unfold curvature
  linear_combination y*(x+d)*(y+d)*hx - x*(x+d)*(y+d)*hy -
    x*y*(y+d)*hx' + x*y*(x+d)*hy'

def entry (c : ZMod m → ℂ) (u : ZMod m → ZMod m) (A B j x : ZMod m) : ℂ :=
  c x * E ((A*j^2+B*j)*u x)

def corr (c : ZMod m → ℂ) (u : ZMod m → ZMod m) (A B d x y : ZMod m) :=
  ∑ j : ZMod m, (entry c u A B j x * conj (entry c u A B (j+d) (x+d))) *
      conj (entry c u A B j y * conj (entry c u A B (j+d) (y+d)))

theorem corr_eval (c : ZMod m → ℂ) (u : ZMod m → ZMod m) (A B d x y : ZMod m) :
    corr c u A B d x y =
      ((c x * conj (c (x+d))) * conj (c y * conj (c (y+d)))) *
      E (-(A*d^2+B*d)*(u (x+d)-u (y+d))) *
      G (A*curvature u d x y) (B*curvature u d x y-2*A*d*(u (x+d)-u (y+d))) := by
  unfold corr G
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have regroup (v w a b : ℂ) : v*a*conj (w*b) = v*conj w*(a*conj b) := by
    rw [map_mul]
    ring
  unfold entry
  rw [regroup (c x) (c (x+d)), regroup (c y) (c (y+d)), regroup]
  rw [eSub,eSub,eSub,mul_assoc ((c x * _) * _)]
  congr 1
  unfold E
  rw [← AddChar.map_add_eq_mul]
  congr 1
  unfold curvature
  ring

theorem corr_sq_le (c : ZMod m → ℂ) (u : ZMod m → ZMod m) (A B d x y : ZMod m)
    (hc : ∀ x, ‖c x‖ ≤ 1) :
    ‖corr c u A B d x y‖^2 ≤ (zeros (2*(A*curvature u d x y)) : ℝ) * m := by
  rw [corr_eval,norm_mul,norm_mul,unitE,mul_one]
  refine le_trans (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left
    (norm_nonneg _) ?_) 2) (gauss_sq_bound _ _)
  simp only [norm_mul, Complex.norm_conj]
  have step (x y : ZMod m) : ‖c x‖ * ‖c y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)).trans (by simpa using hc y)
  exact (mul_le_mul_of_nonneg_right (step _ _) (by positivity)).trans (by simpa using step y (y+d))

end
end Pos15Gauss


namespace Pos15Moment
noncomputable section
open Finset
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι]

def energy (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖^2

lemma cs (a b : ι → ℂ) :
    ‖∑ i, a i * b i‖^2 ≤ energy a * energy b := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

def gram (M : ι → ι → ℂ) (j k : ι) := ∑ i, M i j * conj (M i k)

def mv (M : ι → ι → ℂ) (b : ι → ℂ) (i : ι) := ∑ j, M i j * b j

lemma expand (M : ι → ι → ℂ) (b : ι → ℂ) :
    (energy (mv M b) : ℂ) =
      ∑ j, ∑ k, gram M j k * (b j * conj (b k)) := by
  have aux (z : ℂ) : (↑(‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold energy mv gram
  rw [Complex.ofReal_sum]
  simp only [aux,map_sum,map_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem fourth (M : ι → ι → ℂ) (a b : ι → ℂ) :
    ‖∑ i, a i * mv M b i‖^4 ≤
      (energy a)^2 * (energy b)^2 * (∑ j, ∑ k, ‖gram M j k‖^2) := by
  have en (v : ι → ℂ) : 0 ≤ energy v := by unfold energy; positivity
  have hb : energy (mv M b) ^ 2 ≤ (∑ j, ∑ k, ‖gram M j k‖^2) * (energy b)^2 := by
    have hh := cs (fun r : ι × ι => gram M r.1 r.2) (fun r => b r.1 * conj (b r.2))
    unfold energy at hh
    simp only [Fintype.sum_prod_type, norm_mul, Complex.norm_conj, mul_pow] at hh
    rw [← expand, Complex.norm_real, Real.norm_of_nonneg (en _)] at hh
    simpa only [energy, sq (∑ i, ‖b i‖^2), sum_mul_sum] using hh
  calc
    _ = (‖∑ i, a i * mv M b i‖^2)^2 := by ring
    _ ≤ (energy a * energy (mv M b))^2 := pow_le_pow_left₀ (sq_nonneg _) (cs a _) _
    _ = (energy a)^2 * energy (mv M b)^2 := mul_pow _ _ _
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hb (sq_nonneg (energy a))).trans_eq ?_
      ring

variable {q : ℕ} [NeZero q]
def shifted (F : ZMod q → ZMod q → ℂ) (i j : ZMod q) := F j (i+j)

theorem reindex (F : ZMod q → ZMod q → ℂ) :
    (↑(∑ j, ∑ k, ‖gram (shifted F) j k‖^2 : ℝ) : ℂ) =
    ∑ d : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q, ∑ j : ZMod q,
       (F j x * conj (F (j+d) (x+d))) * conj (F j y * conj (F (j+d) (y+d))) := by
  have key (j d : ZMod q) :
      gram (shifted F) j (j+d) = ∑ x, F j x * conj (F (j+d) (x+d)) := by
    rw [← Equiv.sum_comp (Equiv.addRight j) (fun x => F j x * conj (F (j+d) (x+d)))]
    simp only [gram, shifted, Equiv.coe_addRight, add_assoc]
  have aux (z : ℂ) : (↑(‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ j : ZMod q, ∑ d : ZMod q,
        gram (shifted F) j (j+d) * conj (gram (shifted F) j (j+d)) := by
      apply sum_congr rfl
      intro j _
      rw [Complex.ofReal_sum, ← Equiv.sum_comp (Equiv.addLeft j)
        (fun k => (↑(‖gram (shifted F) j k‖^2 : ℝ) : ℂ))]
      simp only [aux, Equiv.coe_addLeft]
    _ = _ := by
      simp only [key,map_sum,sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      exact sum_comm

end
end Pos15Moment

namespace Pos15Gauss
open Pos15Moment Finset
noncomputable section
variable {m : ℕ} [NeZero m]

theorem corr_all (c : ZMod m → ℂ) (u : ZMod m → ZMod m) (A B d x y : ZMod m)
    (hc : ∀ x, ‖c x‖ ≤ 1) (hs : ∀ x, c x ≠ 0 → x*u x=1) :
    ‖corr c u A B d x y‖^2 ≤ (zeros (2*A*d*(y-x)*(x+y+d)) : ℝ) * m := by
  by_cases h : c x = 0 ∨ c y = 0 ∨ c (x+d) = 0 ∨ c (y+d) = 0
  · rw [corr_eval]
    rcases h with h|h|h|h <;> simp [h] <;> positivity
  push Not at h
  apply (corr_sq_le c u A B d x y hc).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  have hn := curvature_num u d x y (hs _ h.1) (hs _ h.2.1) (hs _ h.2.2.1) (hs _ h.2.2.2)
  have hh := zeros_mono (2*(A*curvature u d x y)) (x*y*(x+d)*(y+d))
  apply hh.trans_eq
  congr 1
  linear_combination 2*A*hn

lemma sum_sq {ι : Type} [Fintype ι] (f : ι → ℝ) :
    (∑ i, f i)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, (f i)^2 := by
  simpa using (sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) f)

theorem gram_sq (c : ZMod m → ℂ) (u : ZMod m → ZMod m) (A B : ZMod m)
    (hc : ∀ x, ‖c x‖ ≤ 1) (hs : ∀ x, c x ≠ 0 → x*u x=1) :
    let M := shifted (entry c u A B)
    (∑ j, ∑ k, ‖gram M j k‖^2)^2 ≤
      4 * (m:ℝ)^7 * (m.divisors.card : ℝ)^3 * (zeros A : ℝ) := by
  let F := entry c u A B
  let M := shifted F
  let S := ∑ j, ∑ k, ‖gram M j k‖^2
  let J := ZMod m × ZMod m × ZMod m
  let R : J → ℂ := fun r => corr c u A B r.1 r.2.1 r.2.2
  let Z : J → ℕ := fun r =>
    zeros (2*A*r.1*(r.2.2-r.2.1)*(r.2.1+r.2.2+r.1))
  have hS : 0 ≤ S := by unfold S; positivity
  have hid : (S:ℂ) = ∑ r : J, R r := by
    simp only [J,R,Fintype.sum_prod_type]
    exact reindex F
  have hsum : S ≤ ∑ r : J, ‖R r‖ := by
    have he := norm_sum_le (univ : Finset J) R
    rw [← hid,Complex.norm_real,Real.norm_of_nonneg hS] at he
    exact he
  have hz : ∑ r : J, Z r ≤ 4 * zeros A * (m.divisors.card * m)^3 := by
    simp only [J,Z,Fintype.sum_prod_type]
    exact triple_sum A
  have hcard : (Fintype.card J : ℝ) = (m:ℝ)^3 := by
    simp only [J,Fintype.card_prod,ZMod.card,Nat.cast_mul]
    ring
  change S^2 ≤ _
  calc
    S^2 ≤ (∑ r : J, ‖R r‖)^2 := pow_le_pow_left₀ hS hsum _
    _ ≤ (Fintype.card J : ℝ) * ∑ r : J, ‖R r‖^2 := sum_sq _
    _ ≤ (Fintype.card J : ℝ) * ∑ r : J, (Z r:ℝ) * m := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun r _ => corr_all c u A B _ _ _ hc hs
    _ ≤ (m:ℝ)^3 * ((↑(4 * zeros A * (m.divisors.card * m)^3 : ℕ) : ℝ) * m) := by
      rw [hcard, ← sum_mul, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz) (by positivity)) (by positivity)
    _ = _ := by push_cast; ring

theorem bilinear_eighth (c : ZMod m → ℂ) (u : ZMod m → ZMod m) (A B : ZMod m)
    (hc : ∀ x, ‖c x‖ ≤ 1) (hs : ∀ x, c x ≠ 0 → x*u x=1)
    (a b : ZMod m → ℂ) :
    ‖∑ i, a i * ∑ j, entry c u A B j (i+j) * b j‖^8 ≤
      (energy a)^4 * (energy b)^4 *
        (4 * (m:ℝ)^7 * (m.divisors.card : ℝ)^3 * (zeros A : ℝ)) := by
  let M := shifted (entry c u A B)
  have h := pow_le_pow_left₀ (by positivity) (fourth M a b) 2
  rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h
  have he : 0 ≤ (energy a)^4 * (energy b)^4 := by positivity
  exact h.trans (mul_le_mul_of_nonneg_left (gram_sq c u A B hc hs) he)

end
end Pos15Gauss

namespace Pos15Gauss
open Finset Pos15Moment
noncomputable section
variable {m : ℕ} [NeZero m]

lemma boundG (l : ℕ) (hl : 0 < l) (a u h : ZMod m) (hu : a*u=1) :
    ‖G ((l : ZMod m)*a) (-h)‖ ^ 2 ≤ (2*l : ℝ)*m := by
  apply (gauss_sq_bound _ _).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h1 := zeros_mono (2*((l : ZMod m)*a)) u
  rw [show u*(2*((l : ZMod m)*a))=((2*l:ℕ):ZMod m) by
        push_cast; linear_combination 2*(l:ZMod m)*hu] at h1
  have h2 := h1.trans (zeros_cast _)
  exact_mod_cast h2.trans (Nat.gcd_le_right m (by omega))

def amp (a h k r s : ZMod m) : ℂ :=
  G (1*a) (-h) * G (1*a) (-k) * G (15*a) (-r) * G (15*a) (-s)

lemma amp_bound (a u h k r s : ZMod m) (hu : a*u=1) :
    ‖amp a h k r s‖ ≤ 60*(m:ℝ)^2 := by
  have h1 := boundG 1 (by decide) a u h hu
  have h2 := boundG 1 (by decide) a u k hu
  have h3 := boundG 15 (by decide) a u r hu
  have h4 := boundG 15 (by decide) a u s hu
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3 h4
  apply le_of_sq_le_sq _ (by positivity)
  unfold amp
  simp only [norm_mul, mul_pow]
  refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) (by positivity))
    h3 (sq_nonneg _) (by positivity)) h4 (sq_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)

def form (w x y z : ZMod m) := w^2+x^2+15*y^2+15*z^2
def dot (w x y z h k r s : ZMod m) := h*w+k*x+r*y+s*z
def four (w x y z h k r s a j : ZMod m) : ℂ :=
  H 1 w a j h * H 1 x a j k * H 15 y a j r * H 15 z a j s

lemma four_eval (w x y z h k r s a j u : ZMod m) (hu : a*u=1) :
    four w x y z h k r s a j =
      amp a h k r s * E (-(form w x y z)*j^2*u + (-(dot w x y z h k r s))*j*u) *
      E (j*form w x y z) := by
  have he (a b : ZMod m) : E a * E b = E (a+b) :=
    (ZMod.stdAddChar.map_add_eq_mul _ _).symm
  have aux (l t p q : ZMod m) (a b c d : ℂ) :
      E l*a*(E t*b)*(E p*c)*(E q*d) = a*b*c*d*(E l*E t*E p*E q) := by ring
  unfold four amp
  rw [complete_shift _ _ _ _ _ u hu,complete_shift _ _ _ _ _ u hu,
      complete_shift _ _ _ _ _ u hu,complete_shift _ _ _ _ _ u hu,aux,
      mul_assoc (_ * _ * _ * _ : ℂ) (E _) (E _)]
  simp only [he]
  congr 2
  unfold form dot
  ring

theorem complete_bound (w x y z h k r s : ZMod m) (cut : ZMod m → ℂ)
    (hc : ∀ a, ‖cut a‖ ≤ 1) (hs : ∀ a, cut a ≠ 0 → IsUnit a)
    (a b : ZMod m → ℂ) :
    ‖∑ i, a i * ∑ j, cut (i+j) * four w x y z h k r s (i+j) j * b j‖^8 ≤
      (60*(m:ℝ)^2)^8 * ((energy a)^4 * (energy b)^4 *
        (4 * (m:ℝ)^7 * (m.divisors.card : ℝ)^3 * (zeros (-(form w x y z)) : ℝ))) := by
  let L : ℝ := 60*(m:ℝ)^2
  have hm := NeZero.pos m
  have hL : 0 < L := by unfold L; positivity
  let u := fun t : ZMod m => t⁻¹
  let c := fun t : ZMod m => cut t * amp t h k r s / (L:ℂ)
  let A := -(form w x y z)
  let B := -(dot w x y z h k r s)
  let v := fun j : ZMod m => E (j*form w x y z) * b j
  have hunit (t : ZMod m) (hn : cut t ≠ 0) : t * u t = 1 :=
    ZMod.mul_inv_of_unit t (hs t hn)
  have hsup (t : ZMod m) : ‖c t‖ ≤ 1 := by
    by_cases ht : cut t = 0
    · simp [c,ht]
    unfold c
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_le_iff₀ hL,
      norm_mul, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc t)).trans
      (amp_bound _ _ _ _ _ _ (hunit t ht))
  have he (j t : ZMod m) : cut t * four w x y z h k r s t j * b j =
      L * (entry c u A B j t * v j) := by
    by_cases ht : cut t = 0
    · simp [ht,entry,c]
    rw [four_eval _ _ _ _ _ _ _ _ _ _ _ (hunit t ht)]
    unfold entry c v A B
    rw [add_mul (-(form w x y z) * j^2)]
    have hl : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  have hh : ∑ i, a i * ∑ j, cut (i+j) * four w x y z h k r s (i+j) j * b j =
      (L:ℂ) * ∑ i, a i * ∑ j, entry c u A B j (i+j) * v j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [he, ← mul_sum]
    ring
  rw [hh, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, mul_pow]
  have hv : energy v = energy b := by simp only [energy,v,norm_mul,unitE,one_mul]
  have hb := bilinear_eighth c u A B hsup (fun t ht =>
    hunit t (fun h0 => ht (by simp [c,h0]))) a v
  rw [hv] at hb
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end
end Pos15Gauss

namespace Pos15Block
open Finset Pos15Gauss Pos15Quad
noncomputable section
variable {q : ℕ} [NeZero q]

def block (l t : ℕ) (α β : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 (t-1), exp1 (l*(α*n^2+β*((t:ℝ)-n)^2))

lemma exp_add (x y : ℝ) : exp1 (x+y) = exp1 x * exp1 y := by
  rw [exp1,exp1,exp1,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma rational (q : ℕ) [NeZero q] (b : ℤ) : exp1 ((b:ℝ)/q) = E (b:ZMod q) := by
  rw [exp1,E,ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

lemma inverse (l t a j n : ZMod q) :
    (∑ h, H l t a j h * E (h*n)) =
      E (l*(a*n^2-2*j*t*n+j*t^2)) * q := by
  simp only [H,E,sum_mul,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  have he (r h : ZMod q) :
      l*(a*r^2-2*j*t*r+j*t^2)-h*r+h*n =
      l*(a*r^2-2*j*t*r+j*t^2)+h*(n-r) := by ring
  simp_rw [he,AddChar.map_add_eq_mul,← mul_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp [sub_eq_zero,ZMod.card,mul_ite]

def residual (l t : ℕ) (δ u : ℝ) (h : ZMod q) :=
  S (t-1) (l*δ) (h.val/(q:ℝ)-2*l*u*t)

def phase0 (l t : ℕ) (u : ℝ) := exp1 (l*u*t^2)

lemma expand_term (l t n : ℕ) (i j : ZMod q) (δ u : ℝ) :
    exp1 (l*((i.val/(q:ℝ)+δ-u)*n^2+(j.val/(q:ℝ)+u)*((t:ℝ)-n)^2)) =
    phase0 l t u * exp1 (phase (l*δ) (-2*l*u*t) n) *
      E ((l:ZMod q)*((i+j)*(n:ZMod q)^2-2*j*(t:ZMod q)*(n:ZMod q)+j*(t:ZMod q)^2)) := by
  let b : ℤ := l*(((i.val:ℤ)+j.val)*n^2-2*j.val*t*n+j.val*(t:ℤ)^2)
  have he : (b:ZMod q) =
      (l:ZMod q)*((i+j)*(n:ZMod q)^2-2*j*(t:ZMod q)*(n:ZMod q)+j*(t:ZMod q)^2) := by
    unfold b
    push_cast
    simp
  rw [← he,← rational,phase0,← exp_add,← exp_add]
  congr 1
  unfold b phase
  push_cast
  ring

lemma residual_term (l t n : ℕ) (δ u : ℝ) (h : ZMod q) :
    exp1 (phase (l*δ) (h.val/(q:ℝ)-2*l*u*t) n) =
    exp1 (phase (l*δ) (-2*l*u*t) n) * E (h*(n:ZMod q)) := by
  have he : h*(n:ZMod q) = ↑((h.val:ℤ)*n) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [he,← rational,← exp_add]
  congr 1
  unfold phase
  push_cast
  ring

theorem completion (l t : ℕ) (i j : ZMod q) (δ u : ℝ) :
    block l t (i.val/(q:ℝ)+δ-u) (j.val/(q:ℝ)+u) * q =
      phase0 l t u * ∑ h : ZMod q, H l t (i+j) j h * residual l t δ u h := by
  simp only [block,residual,S,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [expand_term,mul_assoc _ (E _) _,← inverse]
  simp only [mul_sum,residual_term]
  apply sum_congr rfl
  intro h _
  ring

end
end Pos15Block


namespace Pos15Block
open Finset Pos15Gauss Pos15Quad Pos15Moment
noncomputable section
variable {q : ℕ} [NeZero q]

abbrev Four (q : ℕ) := ZMod q × ZMod q × ZMod q × ZMod q

def tensor (f g h k : ZMod q → ℂ) (r : Four q) :=
  f r.1 * g r.2.1 * h r.2.2.1 * k r.2.2.2

lemma tensor_sum (f g h k : ZMod q → ℂ) :
    (∑ i, f i) * (∑ i, g i) * (∑ i, h i) * (∑ i, k i) = ∑ r, tensor f g h k r := by
  simp only [tensor, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

def mass (f : ZMod q → ℂ) := ∑ h, ‖f h‖

lemma tensor_norm (f g h k : ZMod q → ℂ) :
    ∑ r, ‖tensor f g h k r‖ = mass f * mass g * mass h * mass k := by
  simp only [tensor,norm_mul,Fintype.sum_prod_type,mass,← mul_sum,← sum_mul]

def kernel (w x y z : ℕ) (α β : ℝ) :=
  block 1 w α β * block 1 x α β * block 15 y α β * block 15 z α β

def residual4 (w x y z : ℕ) (δ u : ℝ) (r : Four q) :=
  tensor (residual 1 w δ u) (residual 1 x δ u) (residual 15 y δ u) (residual 15 z δ u) r

def constant4 (w x y z : ℕ) (u : ℝ) :=
  phase0 1 w u * phase0 1 x u * phase0 15 y u * phase0 15 z u

lemma const_norm (w x y z : ℕ) (u : ℝ) : ‖constant4 w x y z u‖ = 1 := by
  have hn (t : ℝ) : ‖exp1 t‖ = 1 := by rw [exp1,Complex.norm_exp]; simp
  simp [constant4,phase0,hn]

def full (w x y z : ℕ) (r : Four q) (i j : ZMod q) :=
  four w x y z r.1 r.2.1 r.2.2.1 r.2.2.2 (i+j) j

lemma expand (w x y z : ℕ) (i j : ZMod q) (δ u : ℝ) :
    kernel w x y z (i.val/(q:ℝ)+δ-u) (j.val/(q:ℝ)+u) * (q:ℂ)^4 =
      constant4 w x y z u *
        ∑ r : Four q, residual4 w x y z δ u r * full w x y z r i j := by
  have regroup (a b c d e : ℂ) : a*b*c*d*e^4 = (a*e)*(b*e)*(c*e)*(d*e) := by ring
  have regroup' (a b c d e f g h : ℂ) :
      (a*e)*(b*f)*(c*g)*(d*h) = (a*b*c*d)*(e*f*g*h) := by ring
  rw [kernel,regroup,completion,completion,completion,completion,regroup',tensor_sum]
  refine congrArg (fun p : ℂ => constant4 w x y z u * p) ?_
  apply sum_congr rfl
  intro r _
  simp only [tensor,residual4,full,four,Nat.cast_one,Nat.cast_ofNat]
  rw [regroup',mul_comm]

def bil (a b cut : ZMod q → ℂ) (M : ZMod q → ZMod q → ℂ) :=
  ∑ i, a i * ∑ j, cut (i+j) * M i j * b j

lemma bil_expansion {ι : Type*} [Fintype ι] (a b cut : ZMod q → ℂ)
    (M : ZMod q → ZMod q → ℂ) (t s : ℂ) (c : ι → ℂ)
    (A : ι → ZMod q → ZMod q → ℂ) (h : ∀ i j, M i j * t = s * ∑ r, c r * A r i j) :
    bil a b cut M * t = s * ∑ r, c r * bil a b cut (A r) := by
  unfold bil
  simp only [sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [show a i * (cut (i+j) * M i j * b j) * t = a i * cut (i+j) * b j * (M i j * t)
    by ring,h]
  simp only [mul_sum]
  apply sum_congr rfl
  intro r _
  ring

def shiftedKernel (w x y z : ℕ) (δ u : ℝ) (i j : ZMod q) :=
  kernel w x y z (i.val/(q:ℝ)+δ-u) (j.val/(q:ℝ)+u)

def productMass (q : ℕ) [NeZero q] (w x y z : ℕ) (δ u : ℝ) :=
  mass (q:=q) (residual 1 w δ u) * mass (q:=q) (residual 1 x δ u) *
  mass (q:=q) (residual 15 y δ u) * mass (q:=q) (residual 15 z δ u)

theorem transfer (w x y z : ℕ) (δ u : ℝ) (a b cut : ZMod q → ℂ)
    (B : ℝ) (h : ∀ r : Four q, ‖bil a b cut (full w x y z r)‖ ≤ B) :
    ‖bil a b cut (shiftedKernel w x y z δ u)‖ * (q:ℝ)^4 ≤
      productMass q w x y z δ u * B := by
  have he := bil_expansion a b cut (shiftedKernel w x y z δ u) ((q:ℂ)^4)
    (constant4 w x y z u) (residual4 w x y z δ u) (full w x y z)
    (fun i j => expand w x y z i j δ u)
  rw [← Complex.norm_natCast q,← norm_pow,← norm_mul,he,norm_mul,const_norm,one_mul]
  apply (norm_sum_le ..).trans
  unfold productMass
  rw [← tensor_norm,sum_mul]
  apply sum_le_sum
  intro r _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h r) (norm_nonneg _)

end
end Pos15Block


namespace Pos15Block
open Finset Pos15Gauss Pos15Moment
noncomputable section
variable {q : ℕ} [NeZero q]

def Q (w x y z : ℕ) : ℕ := w^2+x^2+15*y^2+15*z^2

lemma count_gcd (q : ℕ) [NeZero q] (w x y z : ℕ) :
    zeros (-form (w:ZMod q) x y z) ≤ q.gcd (Q w x y z) := by
  have h : -form (w:ZMod q) x y z = -((Q w x y z : ℕ):ZMod q) := by
    simp [form,Q]
  have he (a : ZMod q) : zeros (-a) = zeros a := by simp [zeros]
  rw [h,he]
  exact zeros_cast _

lemma full_bound (w x y z : ℕ) (r : Four q) (i j : ZMod q) (ha : IsUnit (i+j)) :
    ‖full w x y z r i j‖ ≤ 60 * (q:ℝ)^2 := by
  have he := ZMod.mul_inv_of_unit _ ha
  unfold full
  rw [four_eval _ _ _ _ _ _ _ _ _ _ _ he,norm_mul,norm_mul,unitE,unitE,mul_one,mul_one]
  exact amp_bound _ _ _ _ _ _ he

theorem pointwise (w x y z : ℕ) (δ u : ℝ) (i j : ZMod q) (ha : IsUnit (i+j)) :
    ‖shiftedKernel w x y z δ u i j‖ * (q:ℝ)^2 ≤ 60 * productMass q w x y z δ u := by
  have he := congrArg Norm.norm (expand w x y z i j δ u)
  rw [norm_mul,norm_pow,Complex.norm_natCast,norm_mul,const_norm,one_mul] at he
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hq)
  unfold shiftedKernel
  rw [mul_assoc,← pow_add,show 2+2=4 from rfl,he]
  apply (norm_sum_le ..).trans
  rw [mul_comm 60,mul_assoc]
  unfold productMass
  rw [← tensor_norm,sum_mul]
  apply sum_le_sum
  intro r _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (full_bound w x y z r i j ha) (norm_nonneg _)

theorem bilinear (w x y z : ℕ) (δ u : ℝ) (a b cut : ZMod q → ℂ)
    (hc : ∀ v, ‖cut v‖ ≤ 1) (hs : ∀ v, cut v ≠ 0 → IsUnit v) :
    (‖bil a b cut (shiftedKernel w x y z δ u)‖ * (q:ℝ)^2)^8 ≤
      (60*productMass q w x y z δ u)^8 * ((energy a)^4 * (energy b)^4 *
        (4*(q:ℝ)^7*(q.divisors.card:ℝ)^3*(q.gcd (Q w x y z):ℝ))) := by
  let F := fun r : Four q => ‖bil a b cut (full w x y z r)‖
  obtain ⟨r,_,hr⟩ := exists_max_image univ F univ_nonempty
  have h := transfer w x y z δ u a b cut (F r) (fun p => hr p (mem_univ _))
  have hc' := complete_bound (w:ZMod q) x y z r.1 r.2.1 r.2.2.1 r.2.2.2 cut hc hs a b
  change (F r)^8 ≤ _ at hc'
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  apply le_of_mul_le_mul_right _ (show 0 < ((q:ℝ)^2)^8 by positivity)
  rw [← mul_pow,mul_assoc _ ((q:ℝ)^2),← pow_add,show 2+2=4 from rfl]
  refine (pow_le_pow_left₀ (by positivity) h 8).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hc' (by positivity)).trans ?_
  have hg := count_gcd q w x y z
  rw [show ((productMass q w x y z δ u)^8 * ((60*(q:ℝ)^2)^8 *
      (energy a ^ 4 * energy b ^ 4 * (4*(q:ℝ)^7*(q.divisors.card:ℝ)^3*
        (zeros (-form (w:ZMod q) x y z):ℝ))))) =
      (60*productMass q w x y z δ u)^8 * (energy a ^ 4 * energy b ^ 4 *
        (4*(q:ℝ)^7*(q.divisors.card:ℝ)^3*(zeros (-form (w:ZMod q) x y z):ℝ))) *
        ((q:ℝ)^2)^8 by ring]
  gcongr

end
end Pos15Block
