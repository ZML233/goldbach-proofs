import Mathlib
import Conjectures.Goldbach.DswCartierPelletOddRows.ScaleClosure

section

open scoped Classical

namespace DswCartierPellet

set_option maxHeartbeats 2000000 in
theorem dsw_cartier_pellet_odd_rows_proof :
    ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], 5 ≤ p →
      let q : ℝ := Fintype.card K
      let V := fun d : ℕ => (Finset.univ : Finset (Fin d → K)).image
        (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)
      let M := fun d : ℕ => (V d).image (fun x => (Polynomial.X : Polynomial K) ^ d + x)
      let upto := fun d : ℕ => (Finset.range (d + 1)).biUnion M
      let rough := fun (y : ℕ) (F : Polynomial K) => Squarefree F ∧
        ∀ P ∈ upto y, Irreducible P → ¬ P ∣ F
      let mu := fun F : Polynomial K => (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card
      let density := fun (y : ℕ) (h : Polynomial K) =>
        ∏ P ∈ (upto y).filter Irreducible, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
      ∀ δ : ℝ, 0 < δ → ∀ L : ℕ, 1 ≤ L → ∃ B : ℝ, 0 < B ∧ ∃ k : ℝ, 0 < k ∧
      ∀ κ : ℝ, 0 < κ → κ < k → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let y := ⌊κ * n⌋₊
      ∀ (a : K), a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ V n →
      ∀ u v : ℕ, u ≤ v → 2 * v ≤ n → n ≤ (v - u) ^ 2 →
      let m := n - u - v
      (((p : ℝ) - 1) * (v - u : ℕ) + δ * n ≤ (m : ℝ) ∨
        4 * (v : ℝ) + δ * n ≤ (n : ℝ) + u) →
      ∀ R : Finset (Polynomial K × Polynomial K),
      (∀ r ∈ R, r.1 ∈ M v ∧ r.2 ∈ M u ∧ rough y (r.1 * r.2) ∧ IsCoprime (r.1 * r.2) h) →
      ∀ A₀ C₀ : Polynomial K × Polynomial K → Polynomial K,
      (∀ r ∈ R, A₀ r ∈ M (n - v) ∧ C₀ r ∈ M (n - u) ∧
        r.2 * C₀ r = Polynomial.C a * r.1 * A₀ r + h) →
      ∀ b : Polynomial K → Polynomial K → ℂ, (∀ A J, ‖b A J‖ ≤ 1) →
      ∀ χ : Polynomial K × Polynomial K → Polynomial K → ℂ,
      (∀ r ∈ R, (∀ x ∈ V m, ‖χ r x‖ = 1) ∧
        ∀ x ∈ V m, ∀ z ∈ V m, χ r (x + z) = χ r x * χ r z) →
      (∑ r ∈ R, ‖∑ x ∈ V m,
        let A := A₀ r + r.2 * x
        let C := C₀ r + Polynomial.C a * r.1 * x
        if rough y (A * C) then b A r.2 * mu C * χ r x else 0‖) / q ^ n ≤
        B * κ ^ L * R.card * density y h / q ^ (u + v) +
        Real.rpow q (-(c * Real.rpow (n : ℝ) (1 / 10 : ℝ))) := by
  intro K _ _ p _ hp
  letI : OddCarrier.Data p := mkOddData K p hp
  have hp_char : OddCarrier.𝓹 = p := OddCarrier.char_eq
  have hp5 : 5 ≤ OddCarrier.𝓹 := by
    rw [hp_char]
    exact hp
  intro q V M upto rough mu density
  have hV : ∀ d : ℕ, V d = (dswV d : Finset (Polynomial K)) := fun d => by
    ext f
    simp only [V, dswV, Finset.mem_image, Finset.mem_univ, true_and]
    rfl
  have hM : ∀ d : ℕ, M d = (dswM d : Finset (Polynomial K)) := fun d => by
    ext f
    simp only [M, dswM, hV, Finset.mem_image]
    rfl
  have hUpto : ∀ d : ℕ, upto d = (dswUpto d : Finset (Polynomial K)) := fun d => by
    ext f
    simp only [upto, dswUpto, hM, Finset.mem_biUnion]
  have hRough : ∀ (y : ℕ) (F : Polynomial K), rough y F ↔ dswRough y F := fun y F => by
    simp only [rough, dswRough, hUpto]
    rfl
  have hMu : ∀ F : Polynomial K, mu F = dswMu F := fun _ => rfl
  have hDensity : ∀ (y : ℕ) (h : Polynomial K), density y h = dswDensity y h := fun y h => by
    have hfilt : (upto y).filter Irreducible =
        ((dswUpto y : Finset (Polynomial K)).filter Irreducible) := by
      ext P
      simp only [hUpto]
    dsimp only [density, dswDensity, q]
    refine Finset.prod_congr hfilt fun P _ => ?_
    by_cases hd : P ∣ h
    · rw [ite_eq_left hd]
      rfl
    · rw [ite_eq_right hd]
      rfl
  intro δ hδ L hL
  obtain ⟨B, hB, k, hk, hmain⟩ := dsw_main_odd_carrier hp5 δ hδ L hL
  refine ⟨B, hB, k, hk, fun κ hκ0 hκk => ?_⟩
  obtain ⟨c, hc, N, hN⟩ := hmain κ hκ0 hκk
  refine ⟨c, hc, N, fun n hn => ?_⟩
  intro y a ha h hh0 hh_top u v huv h2v hsep m hbranch R hR A₀ C₀ hAC b hb χ hχ
  have hh_top' : h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ dswV n := by
    rw [hV n] at hh_top
    exact hh_top
  have hbranch' : ((OddCarrier.𝓹 : ℝ) - 1) * (v - u : ℕ) + δ * n ≤ (m : ℝ) ∨
      4 * (v : ℝ) + δ * n ≤ (n : ℝ) + u := by
    rw [hp_char]
    exact hbranch
  have hR' : ∀ r ∈ R, r.1 ∈ dswM v ∧ r.2 ∈ dswM u ∧
      dswRough y (r.1 * r.2) ∧ IsCoprime (r.1 * r.2) h := by
    intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := hR r hr
    rw [hM v] at h1
    rw [hM u] at h2
    exact ⟨h1, h2, (hRough y _).mp h3, h4⟩
  have hAC' : ∀ r ∈ R, A₀ r ∈ dswM (n - v) ∧ C₀ r ∈ dswM (n - u) ∧
      r.2 * C₀ r = Polynomial.C a * r.1 * A₀ r + h := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := hAC r hr
    rw [hM (n - v)] at h1
    rw [hM (n - u)] at h2
    exact ⟨h1, h2, h3⟩
  have hχ' : ∀ r ∈ R, (∀ x ∈ dswV m, ‖χ r x‖ = 1) ∧
      ∀ x ∈ dswV m, ∀ z ∈ dswV m, χ r (x + z) = χ r x * χ r z := by
    intro r hr
    obtain ⟨h1, h2⟩ := hχ r hr
    refine ⟨fun x hx => h1 x ?_, fun x hx z hz => h2 x ?_ z ?_⟩
    · rw [hV m]; exact hx
    · rw [hV m]; exact hx
    · rw [hV m]; exact hz
  have hres :
      (∑ r ∈ R, ‖∑ x ∈ (dswV m : Finset (Polynomial K)),
        let A : Polynomial K := A₀ r + r.2 * x
        let C : Polynomial K := C₀ r + Polynomial.C a * r.1 * x
        if dswRough y (A * C) then b A r.2 * dswMu C * χ r x else 0‖) / q ^ n ≤
        B * κ ^ L * R.card * dswDensity y h / q ^ (u + v) +
        Real.rpow q (-(c * Real.rpow (n : ℝ) (1 / 10 : ℝ))) :=
    hN n hn a ha h hh0 hh_top' u v huv h2v hsep hbranch' R hR' A₀ C₀ hAC' b hb χ hχ'
  have hsum_eq :
      (∑ r ∈ R, ‖∑ x ∈ V m,
        let A : Polynomial K := A₀ r + r.2 * x
        let C : Polynomial K := C₀ r + Polynomial.C a * r.1 * x
        if rough y (A * C) then b A r.2 * mu C * χ r x else 0‖) =
      (∑ r ∈ R, ‖∑ x ∈ (dswV m : Finset (Polynomial K)),
        let A : Polynomial K := A₀ r + r.2 * x
        let C : Polynomial K := C₀ r + Polynomial.C a * r.1 * x
        if dswRough y (A * C) then b A r.2 * dswMu C * χ r x else 0‖) := by
    refine Finset.sum_congr rfl fun r _ => congrArg norm ?_
    rw [hV m]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    by_cases h1 : rough y ((A₀ r + r.2 * x) * (C₀ r + Polynomial.C a * r.1 * x))
    · have h2 : dswRough y ((A₀ r + r.2 * x) * (C₀ r + Polynomial.C a * r.1 * x)) :=
        (hRough y _).mp h1
      rw [ite_eq_left h1, ite_eq_left h2, hMu]
    · have h2 : ¬ dswRough y ((A₀ r + r.2 * x) * (C₀ r + Polynomial.C a * r.1 * x)) :=
        fun h0 => h1 ((hRough y _).mpr h0)
      rw [ite_eq_right h1, ite_eq_right h2]
  rw [hsum_eq, hDensity y h]
  exact hres

end DswCartierPellet

end
