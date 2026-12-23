import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.TriangleLogSaving.Bi02.Bound
import Conjectures.TriangleLogSaving.Bi02.Growth
import Conjectures.TriangleLogSaving.Bi02.Series
import Conjectures.TriangleLogSaving.P031

open VariationBI Finset

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

private lemma log_four_ge_one : (1 : ℝ) ≤ Real.log 4 := by
  have h2 := log_two_ge_half
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

private lemma psi_error_all
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ m : ℕ, 1 ≤ m →
      |∑ b ∈ Finset.Icc 1 m, ((ArithmeticFunction.vonMangoldt b : ℝ) - 1)| ≤
        C1 * Real.sqrt (m : ℝ) * (Real.log (2 * (m : ℝ))) ^ 2 := by
  obtain ⟨C0, hC0, hAP⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨max C0 4, lt_of_lt_of_le hC0 (le_max_left _ _), ?_⟩
  intro m hm
  by_cases hm1 : m = 1
  · subst hm1
    have hsum : (∑ b ∈ Finset.Icc 1 1, ((ArithmeticFunction.vonMangoldt b : ℝ) - 1)) = -1 := by
      simp [ArithmeticFunction.vonMangoldt_apply_one]
    rw [hsum, abs_neg, abs_one]
    have hC4 : (4 : ℝ) ≤ max C0 4 := le_max_right _ _
    have hlog2 := log_two_ge_half
    have hsq : (1 / 4 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith
    have hmul : (1 : ℝ) ≤ max C0 4 * (Real.log 2) ^ 2 := by nlinarith
    simpa [Real.sqrt_one] using hmul
  · have hm2 : 2 ≤ m := by omega
    have hspec := hAP 1 1 m (by decide) (by decide) hm2
    have hfilt : (Finset.range (m + 1)).filter (fun k => k % 1 = 1 % 1) = Finset.range (m + 1) := by
      ext k
      simp [Nat.mod_one]
    have hsplit : (∑ k ∈ Finset.range (m + 1), (ArithmeticFunction.vonMangoldt k : ℝ)) =
        ∑ b ∈ Finset.Icc 1 m, (ArithmeticFunction.vonMangoldt b : ℝ) := by
      have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    have hsub : (∑ b ∈ Finset.Icc 1 m, ((ArithmeticFunction.vonMangoldt b : ℝ) - 1)) =
        (∑ b ∈ Finset.Icc 1 m, (ArithmeticFunction.vonMangoldt b : ℝ)) - (m : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
      simp
    rw [hfilt, hsplit] at hspec
    simp only [Nat.totient_one, Nat.cast_one, div_one, mul_one] at hspec
    rw [hsub]
    refine hspec.trans ?_
    have hC : C0 ≤ max C0 4 := le_max_left _ _
    have hnn : 0 ≤ Real.sqrt (m : ℝ) * (Real.log (2 * (m : ℝ))) ^ 2 := by positivity
    calc
      C0 * Real.sqrt (m : ℝ) * (Real.log (2 * (m : ℝ))) ^ 2
          = C0 * (Real.sqrt (m : ℝ) * (Real.log (2 * (m : ℝ))) ^ 2) := by ring
      _ ≤ max C0 4 * (Real.sqrt (m : ℝ) * (Real.log (2 * (m : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_right hC hnn
      _ = max C0 4 * Real.sqrt (m : ℝ) * (Real.log (2 * (m : ℝ))) ^ 2 := by ring

private theorem bn06_of_grh
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    (open scoped Classical in
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let J : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℂ → ℂ := fun P s =>
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), J P s x)
let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
let L := fun (P : ℕ → Bool) (n : ℕ) =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let regular := fun (P : ℕ → Bool) (θ C : ℝ) =>
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) ∧
    ∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (J P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s
let eqOrd := fun P (s : ℂ) => analyticOrderAt (F P) s = analyticOrderAt Z s
let same := fun P (θ : ℝ) => ∀ s : ℂ, θ < s.re → eqOrd P s
∀ (P : ℕ → Bool) (θ C : ℝ), θ < 1/4 → regular P θ C → same P θ →
  let S := fun (f : ℕ → ℝ) (N : ℕ) =>
    ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), (f a - 1) * (f b - 1)
  let Λ := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ)
  ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
    |S (L P) N - S Λ N| ≤ B * (N:ℝ) * (Real.log (2*(N:ℝ)))^2) := by
  intro d A J F Z L regular eqOrd same P θ C hθ' hreg hsame S Λ
  obtain ⟨hθ, hC, hA, hF0⟩ := hreg
  have hF : ∀ s : ℂ, θ < s.re →
      MeasureTheory.IntegrableOn (J P s) (Set.Ici (1 : ℝ)) ∧
      AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s ∧
      analyticOrderAt (F P) s = analyticOrderAt Z s := by
    intro s hs
    exact ⟨(hF0 s hs).1, (hF0 s hs).2.1, (hF0 s hs).2.2, hsame s hs⟩
  let σ : ℝ := (θ + 1 / 4) / 2
  have hσ : θ < σ := by unfold σ; linarith
  have hσ' : σ < 1 / 4 := by unfold σ; linarith
  obtain ⟨H, K, hK, hH, hb⟩ := growthBI P θ C σ hθ hθ' hC hA hF hσ hσ'
  obtain ⟨hsum, heq⟩ := seriesBI P θ C hθ hθ' hC hA H hH
  let D : ℂ → ℂ := fun s => -(deriv H s / H s)
  have hd (s : ℂ) (hs : σ ≤ s.re) (_ : s.re ≤ 4) : DifferentiableAt ℂ D s := by
    obtain ⟨ha, hn, _⟩ := hH s (hσ.trans_le hs)
    exact (ha.deriv.differentiableAt.div ha.differentiableAt hn).neg
  have hg (s : ℂ) (hs : σ ≤ s.re) (hs' : s.re ≤ 4) : ‖D s‖ ≤ K * height |s.im| := by
    rw [show D s = -(deriv H s / H s) from rfl, norm_neg]
    exact hb s hs hs'
  obtain ⟨B1, hB1, hTV⟩ := variationBI P D σ K (hθ.trans hσ) hσ' hK hd hg hsum heq
  obtain ⟨C1, hC1, hPsi⟩ := psi_error_all hGRH
  refine ⟨2 * C1 * B1 + B1 ^ 2, by positivity, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hP031 := Conjectures.TriangleLogSaving.P031 Λ (fun n => L P n - Λ n) C1 N hC1.le hN1
    (fun m hm _ => hPsi m hm)
  have hSP : (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
      ((Λ a - 1) + (L P a - Λ a)) * ((Λ b - 1) + (L P b - Λ b))) = S (L P) N := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hSP] at hP031
  let Aval : ℝ := ∑ a ∈ Finset.Icc 1 N, |L P a - Λ a|
  have hA_nonneg : 0 ≤ Aval := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA_le : Aval ≤ B1 * Real.sqrt (N : ℝ) := hTV N hN
  have hlog1 : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
    exact log_four_ge_one.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlogsq : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 2 := one_le_pow₀ hlog1
  have hterm1 : 2 * C1 * Aval * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 ≤
      2 * C1 * B1 * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hA_le
      (show 0 ≤ 2 * C1 * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 by positivity)
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt hNpos.le
    calc
      2 * C1 * Aval * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2
          = Aval * (2 * C1 * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2) := by ring
      _ ≤ (B1 * Real.sqrt (N : ℝ)) * (2 * C1 * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2) := hmul
      _ = 2 * C1 * B1 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (Real.log (2 * (N : ℝ))) ^ 2 := by ring
      _ = 2 * C1 * B1 * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := by rw [hsqN]
  have hterm2 : Aval ^ 2 ≤ B1 ^ 2 * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := by
    have hsq1 : Aval ^ 2 ≤ (B1 * Real.sqrt (N : ℝ)) ^ 2 := pow_le_pow_left₀ hA_nonneg hA_le 2
    rw [mul_pow, Real.sq_sqrt hNpos.le] at hsq1
    exact hsq1.trans (le_mul_of_one_le_right (by positivity) hlogsq)
  have hmain : |S (L P) N - S Λ N| ≤
      2 * C1 * Aval * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 + Aval ^ 2 := hP031
  calc
    |S (L P) N - S Λ N|
        ≤ 2 * C1 * Aval * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 + Aval ^ 2 := hmain
    _ ≤ 2 * C1 * B1 * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 +
          B1 ^ 2 * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := add_le_add hterm1 hterm2
    _ = (2 * C1 * B1 + B1 ^ 2) * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := by ring

theorem Conjectures.TriangleLogSaving.Bn06 : (open scoped Classical in
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let J : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℂ → ℂ := fun P s =>
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), J P s x)
let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
let L := fun (P : ℕ → Bool) (n : ℕ) =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let regular := fun (P : ℕ → Bool) (θ C : ℝ) =>
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) ∧
    ∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (J P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s
let eqOrd := fun P (s : ℂ) => analyticOrderAt (F P) s = analyticOrderAt Z s
let same := fun P (θ : ℝ) => ∀ s : ℂ, θ < s.re → eqOrd P s
∀ (P : ℕ → Bool) (θ C : ℝ), θ < 1/4 → regular P θ C → same P θ →
  let S := fun (f : ℕ → ℝ) (N : ℕ) =>
    ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), (f a - 1) * (f b - 1)
  let Λ := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ)
  ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
    |S (L P) N - S Λ N| ≤ B * (N:ℝ) * (Real.log (2*(N:ℝ)))^2) :=
  bn06_of_grh LFunction_eq_zero_re
