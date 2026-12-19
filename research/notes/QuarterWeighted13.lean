import QuarterLimit12
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace QuarterFifth.Dyadic11
open Finset Mass12 Filter
open scoped Classical
noncomputable section

def delta13 (N X q : ℕ) :=
  massAP12 N (canonical12 N X) (N : ZMod q) - invPhi q * total N (canonical12 N X)

def moment13 (T : Finset ℕ) :=
  ∑ q ∈ T, (9:ℝ)^q.primeFactors.card * invPhi q

theorem countAP13 (N q : ℕ)  :
    ((Icc 1 N).filter (fun n : ℕ => (N : ZMod q) = n)).card ≤ N/q+1 := by
  have hs : (Icc 1 N).filter (fun n : ℕ => (N : ZMod q) = n) ⊆
      (range (N/q+1)).image (fun j => N-q*j) := by
    intro n hn
    obtain ⟨h,he⟩ := mem_filter.mp hn
    have hu := (mem_Icc.mp h).2
    have hd := (Nat.modEq_iff_dvd' hu).mp ((ZMod.natCast_eq_natCast_iff n N q).mp he.symm)
    refine mem_image.mpr ⟨(N-n)/q,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.sub_le N n))),?_⟩
    rw [Nat.mul_div_cancel' hd]
    omega
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

theorem point13 {N : ℕ} (hn : 0 < N) (hb : N^3 ≤ base12 N ^ 50)
    (hm : (base12 N-1)^50 ≤ N^3) (X q : ℕ) (hq : 0 < q) (hu : q ≤ N) :
    |delta13 N X q| ≤ 210*N*invPhi q := by
  have hc (n : ℕ) : canonical12 N X n ≤ 105 := by
    by_cases h : canonical12 N X n = 0
    · simp [h]
    exact (coeff_spec12 (X := X) (D := Icc 1 N ×ˢ Icc 1 N) hn hb hm
      (fun z hz => (mem_Icc.mp (mem_product.mp hz).2).1) n h).1
  have hz (n : ℕ) : 0 ≤ canonical12 N X n := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hs (S : Finset ℕ) : ∑ n ∈ S, canonical12 N X n ≤ (S.card : ℝ)*105 := by
    exact (sum_le_sum (fun n _ => hc n)).trans_eq (by simp)
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hw : 0 ≤ invPhi q := by unfold invPhi; positivity
  have ht : total N (canonical12 N X) ≤ (N:ℝ)*105 := by simpa [total] using hs (Icc 1 N)
  have hcq : ((N/q+1 : ℕ) : ℝ) * q.totient ≤ 2*(N:ℝ) := by
    have h1 := (Nat.mul_le_mul_left (N/q) (Nat.totient_le q)).trans (Nat.div_mul_le_self N q)
    have h2 := (Nat.totient_le q).trans hu
    exact_mod_cast (show (N/q+1)*q.totient ≤ 2*N by rw [add_mul,one_mul]; omega)
  unfold delta13
  rw [abs_le]
  constructor
  · have ha : 0 ≤ massAP12 N (canonical12 N X) (N : ZMod q) := sum_nonneg fun n _ => hz n
    linarith [mul_le_mul_of_nonneg_left ht hw, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hw]
  · refine (sub_le_self _ (mul_nonneg hw (sum_nonneg fun n _ => hz n))).trans ?_
    refine (hs _).trans ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (countAP13 N q)) (by norm_num : (0:ℝ) ≤ 105)).trans ?_)
    rw [invPhi, ← mul_div_assoc, le_div_iff₀ hp]
    linarith

def weighted13 (N X : ℕ) (T : Finset ℕ) :=
  ∑ q ∈ T, (3:ℝ)^q.primeFactors.card * |delta13 N X q|

theorem cauchy13 {N : ℕ} (hn : 0 < N) (hb : N^3 ≤ base12 N ^ 50)
    (hm : (base12 N-1)^50 ≤ N^3) (X : ℕ) (T : Finset ℕ) (ht : T ⊆ Icc 1 N) :
    weighted13 N X T ^ 2 ≤ error12 N X T * (210*N*moment13 T) := by
  unfold weighted13 moment13
  rw [mul_sum]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul T (fun q _ => abs_nonneg _)
    (fun q _ => by unfold invPhi; positivity) ?_
  intro q h
  obtain ⟨hl,hu⟩ := mem_Icc.mp (ht h)
  change _ ≤ |delta13 N X q| * _
  have he := point13 hn hb hm X q hl hu
  rw [mul_pow, ← pow_mul, mul_comm q.primeFactors.card, pow_mul]
  rw [show (3:ℝ)^2 = 9 by norm_num]
  exact le_trans (le_of_eq (by ring : _ = (9:ℝ)^q.primeFactors.card *
    |delta13 N X q| * |delta13 N X q|))
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

theorem weightedGRH13 (hg : Goldbach.GRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ (X : ℕ) (T : Finset ℕ),
      T ⊆ Icc 1 (level12 N) → (∀ q ∈ T, N.Coprime q) →
      weighted13 N X T ^ 2 ≤ K*N^2*moment13 T / Real.log N^25 := by
  obtain ⟨K,hK,h⟩ := grhBV12 hg
  refine ⟨210*K,by positivity,?_⟩
  filter_upwards [h, parameters12] with N he hp
  obtain ⟨hn,_,_,hb,hm,_,_,hu,_⟩ := hp
  intro X T ht hc
  have ht' : T ⊆ Icc 1 N := fun q hq =>
    mem_Icc.mpr ⟨(mem_Icc.mp (ht hq)).1,(mem_Icc.mp (ht hq)).2.trans hu⟩
  have hm' : 0 ≤ moment13 T := sum_nonneg fun q _ => by unfold invPhi; positivity
  refine (cauchy13 hn hb hm X T ht').trans ?_
  exact (mul_le_mul_of_nonneg_right (he X T ht hc) (by positivity)).trans_eq (by ring)

theorem signed13 {N X : ℕ} {T : Finset ℕ} (b : ℕ → ℝ)
    (hb : ∀ q ∈ T, |b q| ≤ (3:ℝ)^q.primeFactors.card) :
    |∑ q ∈ T, b q * delta13 N X q| ≤ weighted13 N X T := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q h => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb q h) (abs_nonneg _)

theorem conditional13 (hg : Goldbach.GRH) (M : ℝ) (hm : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (X : ℕ) (T : Finset ℕ) (b : ℕ → ℝ),
      T ⊆ Icc 1 (level12 N) → (∀ q ∈ T, N.Coprime q) →
      (∀ q ∈ T, |b q| ≤ (3:ℝ)^q.primeFactors.card) →
      moment13 T ≤ M * Real.log N ^ 9 →
      |∑ q ∈ T, b q * delta13 N X q| ≤ C*N / Real.log N^8 := by
  obtain ⟨K,hK,h⟩ := weightedGRH13 hg
  refine ⟨Real.sqrt (K*M),by positivity,?_⟩
  filter_upwards [h,parameters12] with N he hp
  have hl : 0 < Real.log N := zero_lt_one.trans_le hp.2.1
  intro X T b ht hc hb hw
  refine (signed13 b hb).trans ?_
  have hs := (he X T ht hc).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity))
  have eq : K*N^2*(M*Real.log N^9)/Real.log N^25 =
      (Real.sqrt (K*M)*N/Real.log N^8)^2 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  exact le_of_sq_le_sq (hs.trans_eq eq) (by positivity)

#print axioms point13
#print axioms weightedGRH13
#print axioms conditional13
end
end QuarterFifth.Dyadic11
