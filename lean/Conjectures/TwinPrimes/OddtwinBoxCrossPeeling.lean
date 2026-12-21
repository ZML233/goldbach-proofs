import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary
import Conjectures.TwinPrimes.OddtwinBoxDoubleAuxiliary

namespace OddtwinBoxCrossPeelingAux

open Finset
open scoped Classical

private lemma sq_sub_one_eq {α : Type} [Fintype α] [DecidableEq α]
    (U : Finset α) (R : ℝ) (hR : 0 ≤ R / 2)
    (mass : Finset α → ℝ) (hm0 : mass ∅ = 0)
    (val : Finset α → ℝ) (hv0 : val ∅ = 1) :
    (∑ V : Finset α, if Disjoint V U ∧ mass V ≤ R / 2 then (-1 : ℝ) ^ V.card * val V else 0) ^ 2 - 1 =
      2 * (∑ V : Finset α, if V.Nonempty ∧ Disjoint V U ∧ mass V ≤ R / 2 then (-1 : ℝ) ^ V.card * val V else 0) +
      (∑ V : Finset α, if V.Nonempty ∧ Disjoint V U ∧ mass V ≤ R / 2 then (-1 : ℝ) ^ V.card * val V else 0) ^ 2 := by
  have hsplit :
      (∑ V : Finset α, if Disjoint V U ∧ mass V ≤ R / 2 then (-1 : ℝ) ^ V.card * val V else 0) =
      1 + ∑ V : Finset α, if V.Nonempty ∧ Disjoint V U ∧ mass V ≤ R / 2 then (-1 : ℝ) ^ V.card * val V else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset α))]
    have h0 : (if Disjoint (∅ : Finset α) U ∧ mass ∅ ≤ R / 2 then (-1 : ℝ) ^ (∅ : Finset α).card * val ∅ else 0) = 1 := by
      simp [hm0, hv0, hR]
    rw [h0]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset α))]
    have h0' : (if (∅ : Finset α).Nonempty ∧ Disjoint (∅ : Finset α) U ∧ mass ∅ ≤ R / 2 then (-1 : ℝ) ^ (∅ : Finset α).card * val ∅ else 0) = 0 := by
      simp
    rw [h0', zero_add]
    refine Finset.sum_congr rfl fun V hV => ?_
    have hne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hV).1
    simp [hne]
  rw [hsplit]
  ring

private lemma emp_bilinear_sub {ι : Type} [Fintype ι] (C : ℝ) (P : ι → Prop) [DecidablePred P]
    (a b t t0 p1 p2 : ι → ℝ)
    (hdiff : ∀ x, t x - t0 x = p1 x + p2 x) :
    C * (∑ x, if P x then a x * t x else 0) - C * (∑ x, if P x then b x * t x else 0) -
      (C * (∑ x, if P x then a x * t0 x else 0) - C * (∑ x, if P x then b x * t0 x else 0)) =
    (C * (∑ x, if P x then a x * p1 x else 0) - C * (∑ x, if P x then b x * p1 x else 0)) +
      (C * (∑ x, if P x then a x * p2 x else 0) - C * (∑ x, if P x then b x * p2 x else 0)) := by
  rw [← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub, ← mul_add]
  congr 1
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hP : P x
  · simp only [ite_eq_left hP]
    linear_combination (a x - b x) * hdiff x
  · simp only [ite_eq_right hP]
    ring

end OddtwinBoxCrossPeelingAux

set_option maxHeartbeats 1600000 in
theorem Conjectures.TwinPrimes.OddtwinBoxCrossPeeling : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    let R := min ((1-2*e)/6) (199/100*dY)
    let dX := min l (1-2*e-2*R) - 1/10000
    let refl := 17 ≤ 50*l ∧ 0 < 2*a+3*l-2 ∧ 0 < 4*a+3*l-3 ∧ 0 < 9*a+2*l-5 ∧ 0 < 1-3*b+2*l
    ¬ (e ≤ dY ∨ refl) →
    ∀ lam : ℝ → ℕ → ℕ → ℝ, (∀ κ n, lam κ n 0 = 1) →
    (∀ κ n j, 0 ≤ lam κ n j ∧ lam κ n j ≤ 1) →
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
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
    let mass := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) => ∑ x ∈ U, wt n m x
    let valid := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Ico l e
    let sq := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∑ V : Finset ↥(labels m),
        if Disjoint V U ∧ mass n m V ≤ R/2 then
          (-1:ℝ)^V.card * lam κ n (∑ x ∈ V, x.1.1) else 0)^2
    let T := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) =>
      ∑ U : Finset ↥(labels m), if valid n m U then
        (mass n m U-c) * (-1:ℝ)^Uᶜ.card * sq κ n m U else 0
    let T0 := fun (n : ℕ) (m : Multiset ℕ) =>
      ∑ U : Finset ↥(labels m), if valid n m U then
        (mass n m U-c) * (-1:ℝ)^Uᶜ.card else 0
    let X := fun n : ℕ => Zc n c (Set.Ico a b)
    let raw := fun (n : ℕ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m), if mass n m S ∈ Set.Ico a b then
        (mass n m S-c) * (-1:ℝ)^S.card else 0
    let changed := fun (n : ℕ) (m : Multiset ℕ) => X n m - w * raw n m
    let cut := fun n : ℕ => minGe n dX (changed n)
    vanish (fun κ n s h => emp κ n s h (changed n) (T κ n) - emp κ n s h (cut n) (T κ n) - (emp κ n s h (changed n) (T0 n) - emp κ n s h (cut n) (T0 n)))) := by
  classical
  intro F _ _ h2 knots i j hi hj a b l e c dY R dX refl hcond lam hlam0 hlam w hw0 hw1
  intro q sing enc good labels wt Z Zc y typ emp vanish minGe mass valid sq T T0 X raw changed cut
  let Vsum := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
    ∑ V : Finset ↥(labels m),
      if V.Nonempty ∧ Disjoint V U ∧ mass n m V ≤ R/2 then
        (-1:ℝ)^V.card * lam κ n (∑ x ∈ V, x.1.1) else 0
  let p1 := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) =>
    ∑ U : Finset ↥(labels m), if valid n m U then
      (mass n m U-c) * (-1:ℝ)^Uᶜ.card * (2 * Vsum κ n m U) else 0
  let p2 := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) =>
    ∑ U : Finset ↥(labels m), if valid n m U then
      (mass n m U-c) * (-1:ℝ)^Uᶜ.card * ((Vsum κ n m U)^2) else 0
  have hR : 0 ≤ R / 2 := by
    have hab : 0 < a ∧ b ≤ 475/1000 := by
      dsimp only [a, b, knots]
      interval_cases i <;> norm_num
    have he : e ≤ 475/1000 := by
      have hj4 : j < 4 := hj.trans_lt hi
      dsimp only [e, knots]
      interval_cases j <;> norm_num
    have hdY : 0 < dY := sub_pos.mpr (lt_min (by linarith [hab.2]) (by linarith [hab.1]))
    have hRpos : 0 < R := lt_min (by linarith [he]) (by positivity)
    linarith
  have hTdiff : ∀ κ n m, T κ n m - T0 n m = p1 κ n m + p2 κ n m := by
    intro κ n m
    dsimp only [T, T0, p1, p2]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs with hv
    · have hsq := OddtwinBoxCrossPeelingAux.sq_sub_one_eq U R hR (mass n m)
        (by simp [mass]) (fun V => lam κ n (∑ x ∈ V, x.1.1)) (by simp [hlam0])
      dsimp only [sq, Vsum]
      calc (mass n m U - c) * (-1 : ℝ) ^ Uᶜ.card *
              (∑ V : Finset ↥(labels m), if Disjoint V U ∧ mass n m V ≤ R / 2 then (-1 : ℝ) ^ V.card * lam κ n (∑ x ∈ V, x.1.1) else 0) ^ 2 -
            (mass n m U - c) * (-1 : ℝ) ^ Uᶜ.card
          = (mass n m U - c) * (-1 : ℝ) ^ Uᶜ.card *
              ((∑ V : Finset ↥(labels m), if Disjoint V U ∧ mass n m V ≤ R / 2 then (-1 : ℝ) ^ V.card * lam κ n (∑ x ∈ V, x.1.1) else 0) ^ 2 - 1) := by ring
        _ = (mass n m U - c) * (-1 : ℝ) ^ Uᶜ.card *
              (2 * (∑ V : Finset ↥(labels m), if V.Nonempty ∧ Disjoint V U ∧ mass n m V ≤ R / 2 then (-1 : ℝ) ^ V.card * lam κ n (∑ x ∈ V, x.1.1) else 0) +
               (∑ V : Finset ↥(labels m), if V.Nonempty ∧ Disjoint V U ∧ mass n m V ≤ R / 2 then (-1 : ℝ) ^ V.card * lam κ n (∑ x ∈ V, x.1.1) else 0) ^ 2) := by rw [hsq]
        _ = _ := by ring
    · ring
  have hemp_eq : ∀ κ n s h,
      emp κ n s h (changed n) (T κ n) - emp κ n s h (cut n) (T κ n) -
        (emp κ n s h (changed n) (T0 n) - emp κ n s h (cut n) (T0 n)) =
      (emp κ n s h (changed n) (p1 κ n) - emp κ n s h (cut n) (p1 κ n)) +
        (emp κ n s h (changed n) (p2 κ n) - emp κ n s h (cut n) (p2 κ n)) := by
    intro κ n s h
    exact OddtwinBoxCrossPeelingAux.emp_bilinear_sub
      ((n : ℝ) ^ 2 / (q ^ n * sing h))
      (fun x : Fin n → F =>
        let X0 := enc n x
        let Y0 := Polynomial.C (s : F) * X0 + h
        Y0.Monic ∧ Y0.natDegree = n ∧ Squarefree (X0 * Y0) ∧
          (∀ j ∈ typ X0, y κ n < j) ∧ (∀ j ∈ typ Y0, y κ n < j))
      (fun x => changed n (typ (enc n x)))
      (fun x => cut n (typ (enc n x)))
      (fun x => T κ n (typ (Polynomial.C (s : F) * enc n x + h)))
      (fun x => T0 n (typ (Polynomial.C (s : F) * enc n x + h)))
      (fun x => p1 κ n (typ (Polynomial.C (s : F) * enc n x + h)))
      (fun x => p2 κ n (typ (Polynomial.C (s : F) * enc n x + h)))
      (fun x => hTdiff κ n (typ (Polynomial.C (s : F) * enc n x + h)))
  have h1 := Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary F h2 i j hi hj hcond lam hlam0 hlam w hw0 hw1
  have h2' := Conjectures.TwinPrimes.OddtwinBoxDoubleAuxiliary F h2 i j hi hj hcond lam hlam0 hlam w hw0 hw1
  intro ε hε
  obtain ⟨k₁, hk₁, hb₁⟩ := h1 (ε / 2) (by linarith)
  obtain ⟨k₂, hk₂, hb₂⟩ := h2' (ε / 2) (by linarith)
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, fun κ hκ0 hκle => ?_⟩
  filter_upwards [hb₁ κ hκ0 (hκle.trans (min_le_left _ _)),
    hb₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hn₁ hn₂
  intro s h hgood
  rw [hemp_eq κ n s h]
  have hb1 : |emp κ n s h (changed n) (p1 κ n) - emp κ n s h (cut n) (p1 κ n)| ≤ ε / 2 := by
    convert hn₁ s h hgood
  have hb2 : |emp κ n s h (changed n) (p2 κ n) - emp κ n s h (cut n) (p2 κ n)| ≤ ε / 2 := by
    convert hn₂ s h hgood
  exact (abs_add_le _ _).trans (by linarith only [hb1, hb2])
