import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis
namespace Wedge
open Finset Filter AxisProof
open scoped Classical
noncomputable section
structure Band where
  lo : ℝ
  hi : ℝ
  f : ℝ → ℝ
  pos : 0 < lo
  cap : hi ≤ 19/40

def Band.ok (c : Band) := ∀ x ∈ Set.Ico c.lo c.hi, |c.f x| ≤ 1
def Band.fit (c : Band) (p : ℕ) := (p = 5 ∨ p = 7) ∧
    (p:ℝ) * c.hi + 1/7200 ≤ 1 + ((p:ℝ)-2) * c.lo

def φ (c : Band) (t : ℝ) : ℝ := if t ∈ Set.Ico c.lo c.hi then c.f t else 0
lemma φ_bound (c : Band) (hc : c.ok) (t : ℝ) : |φ c t| ≤ 1 := by
  unfold φ
  split
  · exact hc t (by assumption)
  · norm_num

def B (n : ℕ) (c : Band) (m : Multiset ℕ) : ℝ :=
  (-1:ℝ)^m.card * TPLowSq.A m (fun i => φ c ((i:ℝ)/n))

open OddCarrier OddGoldbach OddGoldbach.Pattern OddGoldbach.Pattern.Degree
open OddGoldbach.Pattern.Degree.Assembly DswLeastPrime Polynomial

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

def kernel (n : ℕ) (c : Band) (h : Poly) : Poly → Poly → ℝ :=
  twist h (scalar (normDeg n) (φ c))

private lemma B_finset {α : Type} [DecidableEq α] (n : ℕ) (c : Band)
    (d : α → ℕ) (V : Finset α) :
    B n c (V.val.map d) =
      (-1 : ℝ)^V.card * ∑ S ∈ V.powerset,
        (-1 : ℝ)^S.card * φ c (∑ i ∈ S, (d i : ℝ) / n) := by
  rw [B, Multiset.card_map, ← TPLowSq.as_labels]
  simp only [Finset.card, Nat.cast_sum, ← Finset.sum_div]

theorem B_typ {baseChar : ℕ} [ctx : OddCarrier.Data baseChar] (n : ℕ) (c : Band)
    (F : Poly) (hsq : Squarefree F) (hne : F ≠ 0) :
    B n c (EmptyPair.typ F) = signed (scalar (normDeg n) (φ c)) (factors F) := by
  have hdup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hne).mp hsq
  have hval : (factors F).val.map Polynomial.natDegree = EmptyPair.typ F := by
    rw [factors, Multiset.toFinset_val, hdup.dedup]
    rfl
  rw [← hval, B_finset]
  rfl


lemma B_as (n : ℕ) (c : Band) (m : Multiset ℕ) :
    B n c m = ∑ S : Finset ↥(TPLowSq.marks m),
      (-1:ℝ)^Sᶜ.card * φ c (∑ x ∈ S, (x.1.1:ℝ)/n) := by
  have hB := B_finset n c (TPLowSq.len m) (univ : Finset ↥(TPLowSq.marks m))
  rw [TPLowSq.stored, Finset.powerset_univ] at hB
  rw [hB, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  have hsign := OddGoldbach.Pattern.sign_sdiff (subset_univ S)
  change (-1 : ℝ)^Sᶜ.card =
    (-1 : ℝ)^(univ : Finset ↥(TPLowSq.marks m)).card * (-1 : ℝ)^S.card at hsign
  rw [← mul_assoc _ _ (φ c _), ← hsign] <;> rfl
end
end Wedge
namespace Wedge
open Finset AxisProof Filter PowerSeries
open scoped Classical
noncomputable section
private def zeroMark (j : ℕ) : ℝ := if j = 0 then 1 else 0

private lemma zeroMark_sum (m : Multiset ℕ) (hm : ∀ j ∈ m, 0 < j) :
    TPLowSq.A m zeroMark = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp [TPLowSq.A, zeroMark]
  | @cons j m ih =>
    have hj := hm j (Multiset.mem_cons_self j m)
    have shift : (fun i => zeroMark i - zeroMark (i+j)) = zeroMark := by
      funext i
      have hij : i + j ≠ 0 := by omega
      simp only [zeroMark, ite_eq_right hij, sub_zero]
    rw [TPLowSq.A_cons, shift]
    exact ih (fun i hi => hm i (Multiset.mem_cons_of_mem hi))

private lemma modelB_coeff (n y : ℕ) (c : Band) :
    model n y (B n c) =
      (n : ℝ) * coeff n (RoughDecay.Z y (fun i => φ c ((i : ℝ)/n)) zeroMark) := by
  unfold model
  rw [Finset.sum_filter, RoughDecay.Z, coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [zeroMark_sum _ (fun j hj => a.parts_pos hj), mul_one]
  by_cases ha : ∀ j ∈ a.parts, y < j
  · rw [ite_eq_left ha, RoughDecay.sign, ite_eq_left ha, B]
    simp only [TPLowSq.weight, mul_assoc]
  · rw [ite_eq_right ha, RoughDecay.sign, ite_eq_right ha, mul_zero, zero_mul, mul_zero]

private lemma modelB_bound {c : Band} (hc : c.ok) {n y k : ℕ} (hy : 0 < y)
    (hn : 20 ≤ n) (hk : 4*((k+1)*y) ≤ n) :
    |model n y (B n c)| * k.factorial ≤ 2 * (1 + 3 / (y : ℝ)) ^ n := by
  rw [modelB_coeff]
  refine RoughDecay.Z_bound (r := n/2) hy (by omega) (by omega)
    (fun _ => φ_bound c hc _) (fun j => ?_) ?_
  · unfold zeroMark
    split <;> simp
  · intro i j hij
    by_cases hj : j = 0
    · subst j
      left
      have hi : 19 * (n : ℝ) ≤ 40 * i := by exact_mod_cast (show 19*n ≤ 40*i by omega)
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have lo : 19/40 ≤ (i : ℝ)/n := by
        rw [le_div_iff₀ hn']
        linarith
      exact ite_eq_right (fun h => (not_lt.mpr (c.cap.trans lo)) h.2)
    · exact Or.inr (ite_eq_right hj)

private lemma modelB_exp {c : Band} (hc : c.ok) {n y k : ℕ} (hy : 0 < y)
    (hn : 20 ≤ n) (hk : 4*((k+1)*y) ≤ n) (hu : n < 4*y*(k+2)) :
    |model n y (B n c)| ≤ (2 * Real.exp 24) * (Real.exp 12 ^ k / k.factorial) := by
  have l : (n : ℝ) < 4*y*(k+2 : ℝ) := by exact_mod_cast hu
  have h : (1 + 3 / (y : ℝ)) ^ n ≤ Real.exp 24 * Real.exp 12 ^ k := by
    have yp : (0 : ℝ) < y := by exact_mod_cast hy
    calc
      _ ≤ Real.exp (3 / (y : ℝ)) ^ n := by
        gcongr
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp,
          ← mul_div_assoc, div_le_iff₀ yp]
        linarith
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < k.factorial), mul_assoc]
  exact (modelB_bound hc hy hn hk).trans (mul_le_mul_of_nonneg_left h (by norm_num))

theorem modelB_limit (c : Band) (ε : ℝ) (hc : c.ok) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ δ →
    ∀ᶠ n : ℕ in atTop, |model n (min ⌊κ*n⌋₊ (n-1)) (B n c)| ≤ ε := by
  have t := ((Real.summable_pow_div_factorial (Real.exp 12)).tendsto_atTop_zero).const_mul
    (2 * Real.exp 24)
  rw [mul_zero] at t
  obtain ⟨N, hN⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds he))
  refine ⟨1 / (((N : ℝ) + 1) * 4), by positivity, ?_⟩
  intro κ hκ hk
  obtain ⟨A, hA⟩ := exists_nat_gt (1/κ)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop 20] with n hn hn'
  let y := min ⌊κ*n⌋₊ (n-1)
  have hy : 0 < y := by
    have e : 1 ≤ ⌊κ*n⌋₊ := by
      apply Nat.le_floor
      have u : 1/κ < (n : ℝ) := hA.trans_le (by exact_mod_cast hn)
      rw [div_lt_iff₀ hκ] at u
      rw [Nat.cast_one, mul_comm]
      exact u.le
    exact lt_min (by omega) (by omega)
  have e : (y : ℝ) ≤ κ*n :=
    le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by positivity))
  have k0 : N+1 ≤ n/(4*y) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have u := (le_div_iff₀ (by positivity : (0 : ℝ) < ((N : ℝ)+1)*4)).mp hk
    have v := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) n)
    have w := mul_le_mul_of_nonneg_left e (by positivity : (0 : ℝ) ≤ (N : ℝ)+1)
    exact_mod_cast (show ((N : ℝ)+1)*(4*y) ≤ n by linarith)
  let k := n/(4*y)-1
  have kp : k+1 = n/(4*y) := by unfold k; omega
  have kl : 4*((k+1)*y) ≤ n := by
    rw [kp, show 4*(n/(4*y)*y) = n/(4*y)*(4*y) by ring]
    exact Nat.div_mul_le_self _ _
  have ku : n < 4*y*(k+2) := by
    rw [show k+2 = n/(4*y)+1 by omega]
    exact Nat.lt_mul_div_succ _ (by positivity)
  exact (modelB_exp hc hy hn' kl ku).trans (hN k (by omega)).le

end
end Wedge
