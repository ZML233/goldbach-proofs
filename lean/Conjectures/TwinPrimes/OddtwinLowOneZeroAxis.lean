import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis.Joint

namespace AxisProof

open OddCarrier OddGoldbach DswLeastPrime Polynomial Finset Filter
open scoped Classical

noncomputable section

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma reverse_good {n : ℕ} (s : 𝓚ˣ) (h : Poly)
    (hh : h ≠ 0 ∧ h - C (1 - (s : 𝓚)) * X^n ∈ degreeLT 𝓚 n) :
    -C ((s : 𝓚)⁻¹) * h ≠ 0 ∧
    -C ((s : 𝓚)⁻¹) * h - C (1 - (↑(s⁻¹) : 𝓚)) * X^n ∈ degreeLT 𝓚 n := by
  refine ⟨mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero s.ne_zero))) hh.1, ?_⟩
  have hm := (degreeLT 𝓚 n).smul_mem (-(s : 𝓚)⁻¹) hh.2
  have coeff : -(s : 𝓚)⁻¹ * (1 - (s : 𝓚)) = 1 - (↑(s⁻¹) : 𝓚) := by
    rw [neg_mul, mul_sub, mul_one, inv_mul_cancel₀ s.ne_zero, neg_sub]
    simp
  rw [Polynomial.smul_eq_C_mul, mul_sub, ← mul_assoc, ← map_mul, coeff, map_neg] at hm
  exact hm

private lemma reverse_series (s : 𝓚ˣ) (h : Poly) :
    EmptyPair.series (-C ((s : 𝓚)⁻¹) * h) = EmptyPair.series h := by
  have hu : IsUnit (-C ((s : 𝓚)⁻¹) : Poly) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero s.ne_zero))).neg
  unfold EmptyPair.series
  refine tprod_congr fun π => ?_
  simp only [hu.dvd_mul_left]

private lemma reverse_empirical {n : ℕ} (y : ℕ) (s : 𝓚ˣ) (h : Poly)
    (f g : Multiset ℕ → ℝ)
    (hh : h ≠ 0 ∧ h - C (1 - (s : 𝓚)) * X^n ∈ degreeLT 𝓚 n) :
    empirical n y (s : 𝓚) h f g =
    empirical n y (↑(s⁻¹) : 𝓚) (-C ((s : 𝓚)⁻¹) * h) g f := by
  have hv := mem_vectors.mpr (mem_degreeLT.mp hh.2)
  have hv' := mem_vectors.mpr (mem_degreeLT.mp (reverse_good s h hh).2)
  rw [empirical_eq n y _ _ _ _ hv, empirical_eq n y _ _ _ _ hv', reverse_series]
  congr 1
  let a := dswG (s : 𝓚) h
  let b := dswG (↑(s⁻¹) : 𝓚) (-C ((s : 𝓚)⁻¹) * h)
  have ba (F : Poly) : b (a F) = F := by
    have hi : (↑(s⁻¹) : 𝓚) = (s : 𝓚)⁻¹ := by simp
    dsimp only [a, b, dswG]
    rw [hi, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ s.ne_zero, map_one,
      one_mul, neg_mul, add_neg_cancel_right]
  have ab (F : Poly) : a (b F) = F := by
    have hi : (↑(s⁻¹) : 𝓚) = (s : 𝓚)⁻¹ := by simp
    dsimp only [a, b, dswG]
    rw [hi, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ s.ne_zero,
      map_one, one_mul, sub_add_cancel]
  refine Finset.sum_bij (fun F _ => a F)
    (fun _ hf => G_mem_monics hv hf)
    (fun _ _ _ _ eq => G_inj s.ne_zero h eq)
    (fun F hf => ⟨b F, G_mem_monics hv' hf, ab F⟩) ?_
  intro F _
  rw [show dswG (↑(s⁻¹) : 𝓚) (-C ((s : 𝓚)⁻¹) * h) (a F) = F from ba F]
  rw [mul_comm (a F) F, mul_comm (g (EmptyPair.typ (a F)))]

private lemma model_distribute (n y : ℕ) (c : ℝ) (hc : 0 < c) :
    model n y (L n c) = EmptyPair.model n y c + (c+1) * model n y (B n c) := by
  unfold model EmptyPair.model
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [L_eq n c hc]
  ring

private def axisDir (n y : ℕ) (a : 𝓚) (h : Poly) (f g : Multiset ℕ → ℝ) :=
  empirical n y a h f g - model n y f * model n y g

private lemma reverse_dir {n : ℕ} (y : ℕ) (s : 𝓚ˣ) (h : Poly)
    (f g : Multiset ℕ → ℝ)
    (hh : h ≠ 0 ∧ h - C (1 - (s : 𝓚)) * X^n ∈ degreeLT 𝓚 n) :
    axisDir n y (s : 𝓚) h f g =
    axisDir n y (↑(s⁻¹) : 𝓚) (-C ((s : 𝓚)⁻¹) * h) g f := by
  unfold axisDir
  rw [reverse_empirical y s h f g hh, mul_comm (model n y f)]

private lemma forward_dir {n : ℕ} (hn : 0 < n) (y : ℕ) (c : ℝ) (hc : 0 < c)
    (s : 𝓚ˣ) (h : Poly)
    (hh : h ≠ 0 ∧ h - C (1 - (s : 𝓚)) * X^n ∈ degreeLT 𝓚 n) :
    axisDir n y (s : 𝓚) h (L n c) (EmptyPair.E n c) -
    axisDir n y (s : 𝓚) h (EmptyPair.E n c) (EmptyPair.E n c) =
    (n:ℝ)^2 / ((𝓺:ℝ)^n * EmptyPair.series h) * (-c*(c+1) * rawB n y c (s:𝓚) h) -
      (c+1) * model n y (B n c) * EmptyPair.model n y c := by
  have ev := emp_shift hn y c hc (s : 𝓚) h (mem_vectors.mpr (mem_degreeLT.mp hh.2))
  have hm : model n y (EmptyPair.E n c) = EmptyPair.model n y c := rfl
  have he : empirical n y (s : 𝓚) h (EmptyPair.E n c) (EmptyPair.E n c) =
      EmptyPair.empirical n y c (s : 𝓚) h := rfl
  unfold axisDir
  rw [model_distribute n y c hc, hm, he, ← ev]
  ring

private lemma sym_bound (a b d ε : ℝ) (ha : |a-d| ≤ ε) (hb : |b-d| ≤ ε) :
    |(a+b)/2 - (d+d)/2| ≤ ε := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem axis (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ (s : 𝓚ˣ) (h : Poly),
        h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n →
        let y := min ⌊κ*(n:ℝ)⌋₊ (n-1)
        let r := axisDir n y (s : 𝓚) h
        let e := EmptyPair.E n c
        let l := L n c
        |(r e l + r l e)/2 - (r e e + r e e)/2| ≤ ε := by
  obtain ⟨k, hk, hbound⟩ := joint (baseChar := baseChar) c ε hc he
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [hbound κ hκ hκk] with n hn
  have hf (s : 𝓚ˣ) (h : Poly)
      (hh : h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n) :
      let y := min ⌊κ*(n:ℝ)⌋₊ (n-1)
      |axisDir n y (s : 𝓚) h (L n c) (EmptyPair.E n c) -
        axisDir n y (s : 𝓚) h (EmptyPair.E n c) (EmptyPair.E n c)| ≤ ε := by
    dsimp only
    rw [forward_dir hn.1 _ c hc s h hh]
    exact hn.2 s h hh
  intro s h hh
  dsimp only
  refine sym_bound _ _ _ ε ?_ (hf s h hh)
  rw [reverse_dir _ s h _ _ hh, reverse_dir _ s h _ _ hh]
  exact hf s⁻¹ _ (reverse_good s h hh)

end
end AxisProof

set_option maxHeartbeats 1600000 in
theorem Conjectures.TwinPrimes.OddtwinLowOneZeroAxis : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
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
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let L := fun (n : ℕ) => Zc n c (Set.Ico 0 (6/25))
    let E0 := fun (n : ℕ) => Zc n c ({0} : Set ℝ)
    vanish (fun κ n s h => D κ n s h (E0 n) (L n) - D κ n s h (E0 n) (E0 n))) := by
  classical
  intro F _ _ h2 c hc q sing enc good labels wt Z Zc y typ emp vanish model dir D L E0 ε he
  have hp : 3 ≤ ringChar F := by
    have h := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at heq
      simpa using heq
    omega
  let _ : OddCarrier.Data (ringChar F) := DswRoughEmpty.mkOddData3 F _ hp
  have hl : L = fun n => AxisProof.L n c := by
    funext n m
    dsimp only [L, Zc, Z, labels, wt, AxisProof.L, TPLowSq.marks]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : (∑ x ∈ A, (x.1.1 : ℝ) / n) ∈ Set.Ico 0 (6/25 : ℝ) <;>
      simp only [h, ↓reduceIte]
    rfl
  rw [hl]
  exact AxisProof.axis (baseChar := ringChar F) c ε hc he
