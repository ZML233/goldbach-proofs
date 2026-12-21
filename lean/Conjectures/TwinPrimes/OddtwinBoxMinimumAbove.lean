import Conjectures.TwinPrimes.OddtwinBoxMinimumAbove.Body
import Mathlib.Tactic.IntervalCases

namespace Above.Main

open OddGoldbach DswLeastPrime Polynomial Finset
open scoped Classical

noncomputable section

def knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]

def lower (i : ℕ) := knots[i]?.getD 0

def upper (i : ℕ) := knots[i+1]?.getD 0

def cutoff (i : ℕ) := min (1-2*upper i) ((1+lower i)/4) - 1/10000

private lemma least_le_of_not_all (m : Multiset ℕ) (r : ℝ)
    (h : ¬ ∀ j ∈ m, r < (j : ℝ)) : (least m : ℝ) ≤ r := by
  obtain ⟨j, hj⟩ := not_forall.mp h
  have hjm : j ∈ m := by
    by_contra h'
    exact hj fun hs => False.elim (h' hs)
  have hjr : (j : ℝ) ≤ r := le_of_not_gt (fun hr => hj fun _ => hr)
  have hm : m.toFinset.Nonempty := ⟨j, Multiset.mem_toFinset.mpr hjm⟩
  unfold least
  rw [dite_eq_left hm]
  exact le_trans (Nat.cast_le.mpr (Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hjm))) hjr

private lemma above_indices (i j n : ℕ) (hi : i < 4) (hj : j ≤ i)
    (m : Multiset ℕ)
    (hsmall : ¬ ∀ k ∈ m, cutoff i * (n : ℝ) < (k : ℝ))
    (u : ℝ) (hu : u ∈ Set.Ico (lower i) (upper i))
    (hgap : 0 < (least m : ℝ) - u * n) :
    i = 0 ∧ j = 0 := by
  have hmin := least_le_of_not_all m _ hsmall
  have hlt : lower i < cutoff i := by
    by_contra he
    have hle := (le_of_not_gt he).trans hu.1
    have hmul := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) n)
    exact (not_lt_of_ge (hmin.trans hmul)) (sub_pos.mp hgap)
  have he : lower i < 1 - 2 * upper i := by
    unfold cutoff at hlt
    linarith [min_le_left (1 - 2 * upper i) ((1 + lower i) / 4)]
  interval_cases i <;> norm_num [lower, upper, knots] at he
  omega

def weight (i j n : ℕ) (r m : Multiset ℕ) : ℝ :=
  if ∀ k ∈ m, cutoff i * (n : ℝ) < (k : ℝ) then 0 else
    Zc n {u | u ∈ Set.Ico (lower i) (upper i) ∧
      ¬ ((least m : ℝ) - u * n)^2 < (n : ℝ) ∧ 0 < (least m : ℝ) - u * n} r *
    Zc n (Set.Ico (lower j) (upper j)) m

lemma weight_first : weight 0 0 = fun n r m => test n m r := by
  have hd : cutoff 0 = 3099 / 10000 := by
    norm_num [cutoff, lower, upper, knots, min_def]
  funext n r m
  unfold weight test
  rw [hd] <;> rfl

lemma weight_other (i j : ℕ) (hi : i < 4) (hj : j ≤ i) (hne : ¬ (i = 0 ∧ j = 0)) :
    weight i j = fun _ _ _ => 0 := by
  funext n r m
  unfold weight
  split
  · rfl
  next hs =>
    have he : {u : ℝ | u ∈ Set.Ico (lower i) (upper i) ∧
        ¬ ((least m : ℝ) - u * n)^2 < (n : ℝ) ∧ 0 < (least m : ℝ) - u * n} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hne (above_indices i j n hi hj m hs u hu.1 hu.2.2)
    rw [he]
    simp [Zc]

variable {F : Type} [Field F]

lemma good_inverse {n : ℕ} (s : Fˣ) (h : Polynomial F)
    (hh : h ≠ 0 ∧ h - C (1 - (s : F)) * X^n ∈ degreeLT F n) :
    -C ((s : F)⁻¹) * h ≠ 0 ∧
    -C ((s : F)⁻¹) * h - C (1 - (↑(s⁻¹) : F)) * X^n ∈ degreeLT F n := by
  refine ⟨mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero s.ne_zero))) hh.1, ?_⟩
  have hm := (degreeLT F n).smul_mem (-(s : F)⁻¹) hh.2
  have coeff : -(s : F)⁻¹ * (1 - (s : F)) = 1 - (↑(s⁻¹) : F) := by
    rw [neg_mul, mul_sub, mul_one, inv_mul_cancel₀ s.ne_zero, neg_sub]
    simp
  rw [Polynomial.smul_eq_C_mul, mul_sub, ← mul_assoc, ← map_mul, coeff, map_neg] at hm
  exact hm

variable [Fintype F]

private lemma series_inverse (s : Fˣ) (h : Polynomial F) :
    TubeSieve.series (-C ((s : F)⁻¹) * h) = TubeSieve.series h := by
  have hu : IsUnit (-C ((s : F)⁻¹) : Polynomial F) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero s.ne_zero))).neg
  unfold TubeSieve.series
  refine tprod_congr fun π => ?_
  simp only [hu.dvd_mul_left]

private def summand (n y : ℕ) (f : Multiset ℕ → Multiset ℕ → ℝ) (P Q : Polynomial F) :=
  if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
      (∀ j ∈ TubeSieve.shape P, y < j) ∧ (∀ j ∈ TubeSieve.shape Q, y < j)
  then f (TubeSieve.shape P) (TubeSieve.shape Q) else 0

private def empirical (n y : ℕ) (s : Fˣ) (h : Polynomial F) (f : Multiset ℕ → Multiset ℕ → ℝ) :=
  (n : ℝ)^2 / (FqtShort.orderF F ^ n * TubeSieve.series h) *
    ∑ x : Fin n → F, summand n y f (TubeSieve.enc n x) (C (s : F) * TubeSieve.enc n x + h)

private lemma emp_inverse {p : ℕ} [CharP F p] (hp : 3 ≤ p) {n : ℕ} (y : ℕ)
    (s : Fˣ) (h : Polynomial F)
    (f : Multiset ℕ → Multiset ℕ → ℝ)
    (hh : h ≠ 0 ∧ h - C (1 - (s : F)) * X^n ∈ degreeLT F n) :
    empirical n y s h (fun r m => f m r) = empirical n y s⁻¹ (-C ((s : F)⁻¹) * h) f := by
  let _ : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hv := mem_vectors.mpr (mem_degreeLT.mp hh.2)
  have hv' := mem_vectors.mpr (mem_degreeLT.mp (good_inverse s h hh).2)
  unfold empirical
  rw [series_inverse]
  congr 1
  let a := dswG (s : F) h
  let b := dswG (↑(s⁻¹) : F) (-C ((s : F)⁻¹) * h)
  have hi : (↑(s⁻¹) : F) = (s : F)⁻¹ := by simp
  have ba (P : Polynomial F) : b (a P) = P := by
    dsimp only [a, b, dswG]
    rw [hi, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ s.ne_zero, map_one,
      one_mul, neg_mul, add_neg_cancel_right]
  have ab (P : Polynomial F) : a (b P) = P := by
    dsimp only [a, b, dswG]
    rw [hi, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ s.ne_zero,
      map_one, one_mul, sub_add_cancel]
  refine (TubeSieve.mon_sum n (fun P => summand n y (fun r m => f m r) P (a P))).trans
    (Eq.trans ?_ (TubeSieve.mon_sum n (fun Q => summand n y f Q (b Q))).symm)
  rw [← EightSecondProof.monics_eq_mon hp n]
  refine Finset.sum_bij' (fun P _ => a P) (fun Q _ => b Q)
    (fun _ hP => G_mem_monics hv hP) (fun _ hQ => G_mem_monics hv' hQ)
    (fun P _ => ba P) (fun Q _ => ab Q) ?_
  intro P hP
  have hm := mem_monics.mp hP
  have ha : (a P).Monic ∧ (a P).natDegree = n := mem_monics.mp (G_mem_monics hv hP)
  rw [ba, summand, summand, mul_comm (a P) P]
  exact if_congr
    ⟨fun t => ⟨hm.1, hm.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩,
     fun t => ⟨ha.1, ha.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩⟩ rfl rfl

lemma transfer {p : ℕ} [CharP F p] (hp : 3 ≤ p) (n y : ℕ) (ε : ℝ)
    (bound : ∀ (s : Fˣ) (h : Polynomial F),
      h ≠ 0 ∧ h - C (1 - (s : F)) * X^n ∈ degreeLT F n →
      |empirical n y s h (test n)| ≤ ε) :
    ∀ (s : Fˣ) (h : Polynomial F),
      h ≠ 0 ∧ h - C (1 - (s : F)) * X^n ∈ degreeLT F n →
      |empirical n y s h (fun r m => test n m r)| ≤ ε := by
  intro s h hh
  rw [emp_inverse hp y s h (test n) hh]
  exact bound s⁻¹ _ (good_inverse s h hh)

end
end Above.Main

set_option maxHeartbeats 2000000 in
theorem Conjectures.TwinPrimes.OddtwinBoxMinimumAbove : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let both := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f : Multiset ℕ → Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    let least := fun (m : Multiset ℕ) =>
      if hm : m.toFinset.Nonempty then m.toFinset.min' hm else 0
    let gap := fun (n : ℕ) (u : ℝ) (m : Multiset ℕ) => (least m:ℝ) - u*n
    vanish (fun κ n s h => both κ n s h (fun r m =>
      if ∀ j ∈ m, dY*(n:ℝ) < (j:ℝ) then 0 else
      Zc n c {u | u ∈ Set.Ico a b ∧ ¬ (gap n u m)^2 < (n:ℝ) ∧ 0 < gap n u m} r * Zc n c (Set.Ico l e) m))) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z Zc y typ both vanish knots
  intro i j hi hj a b l e c dY least gap
  let mark : ℕ → Multiset ℕ → Multiset ℕ → ℝ := fun n r m =>
    if ∀ k ∈ m, dY * (n : ℝ) < (k : ℝ) then 0 else
      Zc n c {u | u ∈ Set.Ico a b ∧ ¬ (gap n u m)^2 < (n : ℝ) ∧ 0 < gap n u m} r *
      Zc n c (Set.Ico l e) m
  have hz (n : ℕ) : Zc n c = Above.Zc n := by
    funext I m
    dsimp only [Zc, Z, labels, wt, c, Above.Zc, EightSecondProof.mWt, EightSecondProof.mLabels]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : (∑ x ∈ A, (x.1.1 : ℝ) / n) ∈ I <;> simp only [h, ↓reduceIte] <;> rfl
  have hw : mark = Above.Main.weight i j := by
    funext n r m
    dsimp only [mark]
    rw [hz n] <;> rfl
  change vanish (fun κ n s h => both κ n s h (mark n))
  rw [hw]
  by_cases hij : i = 0 ∧ j = 0
  · rw [hij.1, hij.2, Above.Main.weight_first]
    have hp : 3 ≤ ringChar F := by
      have h := (CharP.char_is_prime F (ringChar F)).two_le
      have hn : ringChar F ≠ 2 := by
        intro h'
        apply h2
        have heq := CharP.cast_eq_zero F (ringChar F)
        rw [h'] at heq
        simpa using heq
      omega
    have estimate : vanish (fun κ n s h => both κ n s h (Above.test n)) := Above.body F h2
    intro ε hε
    obtain ⟨k, hk, hb⟩ := estimate ε hε
    refine ⟨k, hk, fun κ hκ hκk => ?_⟩
    filter_upwards [hb κ hκ hκk] with n hn
    exact Above.Main.transfer (F := F) hp n (y κ n) ε hn
  · rw [Above.Main.weight_other i j hi hj hij]
    intro ε hε
    refine ⟨1, one_pos, fun _ _ _ => Filter.Eventually.of_forall ?_⟩
    intro n s h _
    simp only [both, ite_self, Finset.sum_const_zero, mul_zero, abs_zero]
    exact hε.le
