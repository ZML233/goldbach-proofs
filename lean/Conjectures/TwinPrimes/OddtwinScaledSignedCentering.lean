import Mathlib
import Conjectures.TwinPrimes.OddpairScaledFiber

open Polynomial Finset

theorem Conjectures.TwinPrimes.OddtwinScaledSignedCentering : (
by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) → (1087 ≤ Fintype.card F ∨ Fintype.card F = 625) →
    let q : ℝ := Fintype.card F
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let near := fun (τ : ℝ) (n N m d : ℕ) =>
      0 < N ∧ N ≤ n ∧ n ≤ 2*N ∧ 2 ≤ m ∧ m ≤ N ∧ d < m ∧
      ∃ u v : ℝ, (1/3 ≤ u ∧ u ≤ v ∧ v ≤ 4*u-1 ∧ v ≤ (3-2*u)/5 ∧
        (if Fintype.card F = 625 then 1 ≤ 5*v-3*u else 3/8 ≤ v)) ∧
        |(d:ℝ)/N-u| ≤ τ ∧ |1-(m:ℝ)/N-v| ≤ τ
    let μ := fun Y : Polynomial F => UniqueFactorizationMonoid.moebius Y
    let gap := fun (N m d : ℕ) (g a : Polynomial F) =>
      let wt := fun Y : Polynomial F =>
        ∑ x : Fin (N-d) → F, if enc _ x ∣ Y then (μ (enc _ x):ℝ) else 0
      let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter (fun r =>
        IsCoprime (∑ i : Fin m, Polynomial.C (r i) * Polynomial.X^(i:ℕ)) g)).card
      let main := ∑ x : Fin N → F, if g ∣ enc _ x - a then wt (enc _ x) else 0
      let avg := ∑ x : Fin N → F, if IsCoprime (enc _ x) g then wt (enc _ x) else 0
      |main - avg / phi| / q^(N-m)
    let mean := fun (N m d : ℕ) (g : Polynomial F) =>
      let wt := fun Y : Polynomial F =>
        ∑ x : Fin (N-d) → F, if enc _ x ∣ Y then (μ (enc _ x):ℝ) else 0
      let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter (fun r =>
        IsCoprime (∑ i : Fin m, Polynomial.C (r i) * Polynomial.X^(i:ℕ)) g)).card
      let avg := ∑ x : Fin N → F, if IsCoprime (enc _ x) g then wt (enc _ x) else 0
      |avg / phi| / q^(N-m)
    let raw := fun (N m d : ℕ) (g h T K : Polynomial F) =>
      (∑ J : Fin d → F, ∑ C : Fin (N-d) → F,
        if g ∣ T*K*(enc _ J * enc _ C)-h then (μ (enc _ C) : ℝ) else 0) / q^(N-m)
    ∀ (τ ε U : ℝ) (n : ℕ) (h : Polynomial F), 0 < τ → 0 < ε →
      (∀ (N m d : ℕ) (g : Polynomial F),
        0 < N → N ≤ n → n ≤ 2*N → 2 ≤ m → m ≤ N → 2*d ≤ N →
        g.Monic → Squarefree g → g.natDegree=m → U * mean N m d g ≤ ε) →
      ∀ (I : ℕ) (N m d : Fin I → ℕ) (g T L : Fin I → Polynomial F) (c : Fin I → ℝ),
            (∀ i, near τ n (N i) (m i) (d i) ∧ 2*d i ≤ N i ∧ (g i).Monic ∧ Squarefree (g i) ∧
              (g i).natDegree=m i ∧ IsCoprime (T i * L i) (g i) ∧ IsCoprime h (g i)) →
            (∑ i, |c i|) ≤ U →
            ∃ a : Fin I → Polynomial F, (∀ i, IsCoprime (a i) (g i) ∧
              g i ∣ T i * L i * a i - h) ∧
            |∑ i, c i * raw (N i) (m i) (d i) (g i) h (T i) (L i)| ≤ ε +
              ∑ i, |c i| * gap (N i) (m i) (d i) (g i) (a i)) := by
  classical
  intro F _ _ ho _hq q enc near μ gap mean raw τ ε U n h hτ hε hU I N m d g T L c hi hc
  have hqpos : (0:ℝ) < q := by
    simp only [q]
    exact_mod_cast Fintype.card_pos
  have hex : ∀ i, ∃ a : Polynomial F, IsCoprime a (g i) ∧ g i ∣ T i * L i * a - h ∧
      (∑ J : Fin (d i) → F, ∑ C : Fin (N i - d i) → F,
        if g i ∣ T i * L i * (enc _ J * enc _ C) - h then (μ (enc _ C) : ℝ) else 0) =
      ∑ Y : Fin (N i) → F, if g i ∣ enc _ Y - a then
        (∑ x : Fin (N i - d i) → F, if enc _ x ∣ enc _ Y then (μ (enc _ x) : ℝ) else 0) else 0 := by
    intro i
    have hii := hi i
    simp only [near] at hii
    obtain ⟨-, hd2, -, -, -, hTL, hh⟩ := hii
    exact Conjectures.TwinPrimes.OddpairScaledFiber F ho (N i) (d i) (g i) h (T i) (L i)
      (by omega) hTL hh
  choose a ha using hex
  refine ⟨a, fun i => ⟨(ha i).1, (ha i).2.1⟩, ?_⟩
  have key : ∀ (S Mn Av P : ℝ), 0 < P → S = Mn → |S / P| ≤ |Mn - Av| / P + |Av| / P := by
    intro S Mn Av P hP hS
    rw [hS, abs_div, abs_of_pos hP, ← add_div]
    apply div_le_div_of_nonneg_right _ hP.le
    have := abs_sub_le Mn Av 0
    simpa only [sub_zero] using this
  have hraw : ∀ i, |raw (N i) (m i) (d i) (g i) h (T i) (L i)| ≤
      gap (N i) (m i) (d i) (g i) (a i) + mean (N i) (m i) (d i) (g i) := by
    intro i
    have hP : (0:ℝ) < q ^ (N i - m i) := pow_pos hqpos _
    simp only [raw, gap, mean]
    exact key _ _ _ _ hP (ha i).2.2
  have hmn : ∀ i, 0 ≤ mean (N i) (m i) (d i) (g i) := by
    intro i
    simp only [mean]
    exact div_nonneg (abs_nonneg _) (pow_nonneg hqpos.le _)
  have hmean : ∑ i, |c i| * mean (N i) (m i) (d i) (g i) ≤ ε := by
    rcases Nat.eq_zero_or_pos I with hI | hI
    · subst hI
      simpa using hε.le
    · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ
        (fun i => mean (N i) (m i) (d i) (g i)) ⟨⟨0, hI⟩, Finset.mem_univ _⟩
      have hii := hi i0
      simp only [near] at hii
      obtain ⟨⟨h1, h2, h3, h4, h5, -⟩, hd2, hmo, hsq, hdeg, -, -⟩ := hii
      calc ∑ i, |c i| * mean (N i) (m i) (d i) (g i)
          ≤ ∑ i, |c i| * mean (N i0) (m i0) (d i0) (g i0) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hi0 i (Finset.mem_univ _)) (abs_nonneg _)
        _ = (∑ i, |c i|) * mean (N i0) (m i0) (d i0) (g i0) := by rw [Finset.sum_mul]
        _ ≤ U * mean (N i0) (m i0) (d i0) (g i0) := mul_le_mul_of_nonneg_right hc (hmn i0)
        _ ≤ ε := hU _ _ _ _ h1 h2 h3 h4 h5 hd2 hmo hsq hdeg
  calc |∑ i, c i * raw (N i) (m i) (d i) (g i) h (T i) (L i)|
      ≤ ∑ i, |c i * raw (N i) (m i) (d i) (g i) h (T i) (L i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |raw (N i) (m i) (d i) (g i) h (T i) (L i)| :=
        Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i, |c i| * (gap (N i) (m i) (d i) (g i) (a i) + mean (N i) (m i) (d i) (g i)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hraw i) (abs_nonneg _)
    _ = ∑ i, |c i| * gap (N i) (m i) (d i) (g i) (a i) +
          ∑ i, |c i| * mean (N i) (m i) (d i) (g i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
    _ ≤ ε + ∑ i, |c i| * gap (N i) (m i) (d i) (g i) (a i) := by linarith
