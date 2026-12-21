import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Body
import Mathlib.Tactic.IntervalCases

namespace EightSecondProof

open OddGoldbach DswLeastPrime Polynomial Finset
open scoped Classical

noncomputable section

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

private def summand (n y : ℕ) (f g : Multiset ℕ → ℝ) (P Q : Polynomial F) :=
  if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
      (∀ j ∈ TubeSieve.shape P, y < j) ∧ (∀ j ∈ TubeSieve.shape Q, y < j)
  then f (TubeSieve.shape P) * g (TubeSieve.shape Q) else 0

private def empirical (n y : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :=
  (n : ℝ)^2 / (FqtShort.orderF F ^ n * TubeSieve.series h) *
    ∑ x : Fin n → F, summand n y f g (TubeSieve.enc n x) (C (s : F) * TubeSieve.enc n x + h)

private lemma emp_sub (n y : ℕ) (s : Fˣ) (h : Polynomial F) (f g t : Multiset ℕ → ℝ) :
    empirical n y s h f g - empirical n y s h f t =
      empirical n y s h f (fun m => g m - t m) := by
  unfold empirical
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold summand
  rw [ite_sub_ite, sub_self, mul_sub]

private lemma emp_inverse {p : ℕ} [CharP F p] (hp : 3 ≤ p) {n : ℕ} (y : ℕ)
    (s : Fˣ) (h : Polynomial F)
    (f g : Multiset ℕ → ℝ)
    (hh : h ≠ 0 ∧ h - C (1 - (s : F)) * X^n ∈ degreeLT F n) :
    empirical n y s h f g = empirical n y s⁻¹ (-C ((s : F)⁻¹) * h) g f := by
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
  refine (TubeSieve.mon_sum n (fun P => summand n y f g P (a P))).trans
    (Eq.trans ?_ (TubeSieve.mon_sum n (fun Q => summand n y g f Q (b Q))).symm)
  rw [← monics_eq_mon hp n]
  refine Finset.sum_bij' (fun P _ => a P) (fun Q _ => b Q)
    (fun _ hP => G_mem_monics hv hP) (fun _ hQ => G_mem_monics hv' hQ)
    (fun P _ => ba P) (fun Q _ => ab Q) ?_
  intro P hP
  have hm := mem_monics.mp hP
  have ha : (a P).Monic ∧ (a P).natDegree = n := mem_monics.mp (G_mem_monics hv hP)
  rw [ba, summand, summand, mul_comm (a P) P, mul_comm (g (TubeSieve.shape (a P)))]
  exact if_congr
    ⟨fun t => ⟨hm.1, hm.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩,
     fun t => ⟨ha.1, ha.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩⟩ rfl rfl

private lemma transfer {p : ℕ} [CharP F p] (hp : 3 ≤ p) (n y : ℕ)
    (f g t : Multiset ℕ → ℝ) (ε : ℝ)
    (bound : ∀ (s : Fˣ) (h : Polynomial F),
      h ≠ 0 ∧ h - C (1 - (s : F)) * X^n ∈ degreeLT F n →
      |empirical n y s h (fun m => g m - t m) f| ≤ ε) :
    ∀ (s : Fˣ) (h : Polynomial F),
      h ≠ 0 ∧ h - C (1 - (s : F)) * X^n ∈ degreeLT F n →
      |empirical n y s h f g - empirical n y s h f t| ≤ ε := by
  intro s h hh
  rw [emp_sub, emp_inverse hp y s h f (fun m => g m - t m) hh]
  exact bound s⁻¹ _ (good_inverse s h hh)

end

lemma interval_bounds (i : ℕ) (hi : i < 4) :
    let knots : List ℝ := [240/1000, 309/1000, 400/1000, 455/1000, 475/1000]
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    0 < a ∧ a < b ∧ b < 1/2 ∧ b ≤ 475/1000 := by
  interval_cases i <;> norm_num

private lemma cutoff_bounds (a b : ℝ) (ha : 0 < a) (hb : b ≤ 475/1000) :
    let d := min (1-2*b) ((1+a)/4) - 1/10000
    0 < d ∧ 4*d < 1+a ∧ d+2*b < 1 := by
  dsimp only
  refine ⟨sub_pos.mpr (lt_min (by linarith only [hb]) (by linarith only [ha])), ?_, ?_⟩
  · linarith only [min_le_right (1-2*b) ((1+a)/4)]
  · linarith only [min_le_left (1-2*b) ((1+a)/4)]

end EightSecondProof

set_option maxHeartbeats 1800000 in
theorem Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable : (by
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
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let minGe := fun (n : ℕ) (d : ℝ) (f : Multiset ℕ → ℝ) (m : Multiset ℕ) =>
      if ∀ x ∈ m, d * (n:ℝ) < (x:ℝ) then f m else 0
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    vanish (fun κ n slope h => emp κ n slope h (Zc n c (Set.Ico a b)) (Zc n c (Set.Ico l e)) - emp κ n slope h (Zc n c (Set.Ico a b)) (minGe n dY (Zc n c (Set.Ico l e))))) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z Zc y typ emp vanish minGe knots
  intro i j hi hj a b l e c dY
  have hp : 3 ≤ ringChar F := by
    have h := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at heq
      simpa using heq
    omega
  obtain ⟨ha, hab, hb, hb'⟩ := (show 0 < a ∧ a < b ∧ b < 1/2 ∧ b ≤ 475/1000 from
    EightSecondProof.interval_bounds i hi)
  obtain ⟨hl, hle, he, _⟩ := (show 0 < l ∧ l < e ∧ e < 1/2 ∧ e ≤ 475/1000 from
    EightSecondProof.interval_bounds j (hj.trans_lt hi))
  obtain ⟨hdY, h4d, hd2⟩ := EightSecondProof.cutoff_bounds a b ha hb'
  have estimate : vanish (fun κ n s h => emp κ n s h
      (fun m => Zc n c (Set.Ico l e) m - minGe n dY (Zc n c (Set.Ico l e)) m)
      (Zc n c (Set.Ico a b))) :=
    EightSecondProof.body F h2 a b l e dY ha hab hb hl hle he hdY h4d hd2
  intro ε hε
  obtain ⟨k, hk, hbound⟩ := estimate ε hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [hbound κ hκ hκk] with n hn
  let f := Zc n c (Set.Ico a b)
  let g := Zc n c (Set.Ico l e)
  exact EightSecondProof.transfer (F := F) hp n (y κ n) f g (minGe n dY g) ε hn
