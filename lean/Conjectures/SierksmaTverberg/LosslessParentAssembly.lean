import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals
import Conjectures.SierksmaTverberg.CommonRootJoinAndGrowthRate
import Conjectures.SierksmaTverberg.CoincidentAndCollinearReductions

theorem Conjectures.SierksmaTverberg.LosslessParentAssembly : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  let TverbergMin : (ℕ → ℕ → ℕ) :=
    fun d r =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), TverbergCount d r P = m}
  let MixedConfig :
      (∀ (d r a b : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → Prop) :=
    fun d r a b P =>
      (∀ (t : Fin a), ∃ c : Fin d → ℝ,
        ∀ (u : Fin (r - 1)) (h : t.1 * (r - 1) + u.1 < (r - 1) * (d + 1) + 1),
          P ⟨t.1 * (r - 1) + u.1, h⟩ = c) ∧
      (∀ (s : Fin b), ∃ p0 v0 : Fin d → ℝ,
        ∀ (v : Fin (2 * (r - 1)))
          (h : (a + 2 * s.1) * (r - 1) + v.1 < (r - 1) * (d + 1) + 1),
          ∃ τ : ℝ, P ⟨(a + 2 * s.1) * (r - 1) + v.1, h⟩ = p0 + τ • v0)
  let MixedMin : (ℕ → ℕ → ℕ → ℕ → ℕ) :=
    fun d r a b =>
      sInf {m : ℕ | ∃ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        MixedConfig d r a b P ∧ TverbergCount d r P = m}
  let FullConjecture : Prop :=
    ∀ (d r : ℕ), 1 ≤ d → 2 ≤ r →
      ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        (r - 1).factorial ^ d ≤ TverbergCount d r P
  exact
    ((∀ (d r : ℕ), 2 ≤ d → 3 ≤ r → ¬ (d = 2 ∧ r = 3) →
        ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
          (r - 1).factorial ^ d ≤ TverbergCount d r P) → FullConjecture) ∧
    ((∀ (r : ℕ), 3 ≤ r → ∀ c : ℝ, 0 < c → c < 1 → ∀ D0 : ℕ, ∃ d : ℕ, D0 ≤ d ∧
        c ^ d * ((r - 1).factorial : ℝ) ^ d ≤ (TverbergMin d r : ℝ)) → FullConjecture) ∧
    ((∀ (d r : ℕ), 1 ≤ d → 2 ≤ r → MixedMin d r 1 0 ≤ TverbergMin d r) → FullConjecture) ∧
    ((∀ P : Fin 13 → (Fin 2 → ℝ), 576 ≤ TverbergCount 2 5 P) →
      (∀ d : ℕ, 2 ≤ d → MixedMin d 5 (d - 2) 0 = 24 ^ d) ∧
      MixedMin 3 5 1 0 = 13824 ∧ MixedMin 4 5 0 1 = 331776) ∧
    ((∀ P : Fin 9 → (Fin 3 → ℝ), 8 ≤ TverbergCount 3 3 P) →
      (∀ (d : ℕ), 4 ≤ d →
        ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ), 2 ^ d ≤ TverbergCount d 3 P) →
      (∀ (d : ℕ), 1 ≤ d →
        ∀ P : Fin ((3 - 1) * (d + 1) + 1) → (Fin d → ℝ), 2 ^ d ≤ TverbergCount d 3 P)) ∧
    (FullConjecture ↔
      (∀ (d r : ℕ), 1 ≤ r →
        ∀ x : Fin ((r - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d),
          r.factorial * (r - 1).factorial ^ d ≤
            Set.ncard {Q : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)) |
              (∀ i, (Q i).Nonempty) ∧
              (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
              (∀ k, ∃ i, k ∈ Q i) ∧
              ∃ z : EuclideanSpace ℝ (Fin d), ∀ i,
                z ∈ convexHull ℝ (x '' (Q i : Set (Fin ((r - 1) * (d + 1) + 1))))}))) := by
  have hF := Conjectures.SierksmaTverberg.FoundationsClosureAndExtremals
  have hJ := Conjectures.SierksmaTverberg.CommonRootJoinAndGrowthRate
  have hC := Conjectures.SierksmaTverberg.CoincidentAndCollinearReductions
  have hOrd := hF.1
  have hZero := hF.2.2.2.1
  have hOne := hF.2.2.2.2.1
  have hExt := hF.2.2.2.2.2.1
  have hR2 := hF.2.2.2.2.2.2.1
  have hD1 := hF.2.2.2.2.2.2.2.1
  have h23 := hF.2.2.2.2.2.2.2.2
  have hGrowth := hJ.2.2.2
  have hMixed := hC.2.1
  have hCoinc := hC.2.2.1
  dsimp only at hOrd hZero hOne hExt hR2 hD1 h23 hGrowth hMixed hCoinc ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: residual (d ≥ 2, r ≥ 3, ≠ (2, 3)) implies FullConjecture
    intro hres d r hd hr P
    by_cases hr2 : r = 2
    · subst hr2
      simpa using hR2 d P hd
    · by_cases hd1 : d = 1
      · subst hd1
        simpa using hD1 r P hr
      · by_cases hcase : d = 2 ∧ r = 3
        · rcases hcase with ⟨rfl, rfl⟩
          simpa using h23 P
        · exact hres d r (by omega) (by omega) hcase P
  · -- Clause 2: lossless growth rate for r ≥ 3 implies FullConjecture
    intro hgr d r hd hr P
    by_cases hr2 : r = 2
    · subst hr2
      simpa using hR2 d P hd
    · have hmin : (r - 1).factorial ^ d ≤
          sInf {m : ℕ | ∃ Q : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
            Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) //
              F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
              (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
              ∃ y : Fin d → ℝ, ∀ B ∈ F,
                y ∈ convexHull ℝ (Q '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))} = m} :=
        ((hGrowth r hr).mpr (hgr r (by omega))) d hd
      exact hmin.trans (Nat.sInf_le ⟨P, rfl⟩)
  · -- Clause 3: single-coincidence minimality implies FullConjecture
    intro hcm
    have hind : ∀ d : ℕ, ∀ r : ℕ, 2 ≤ r →
        (r - 1).factorial ^ d ≤
          sInf {m : ℕ | ∃ Q : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
            Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) //
              F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
              (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
              ∃ y : Fin d → ℝ, ∀ B ∈ F,
                y ∈ convexHull ℝ (Q '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))} = m} := by
      intro d
      induction d with
      | zero =>
        intro r hr
        rw [pow_zero, (hZero r (by omega)).2]
      | succ d ih =>
        intro r hr
        have hstep1 := hcm (d + 1) r (Nat.succ_pos d) hr
        have hstep2 := hCoinc (d + 1) r 1 (Nat.succ_pos d) hr (Nat.succ_pos d)
        have hsub : d + 1 - 1 = d := Nat.add_sub_cancel d 1
        rw [hsub, pow_one] at hstep2
        rw [hstep2] at hstep1
        have hmul : (r - 1).factorial ^ (d + 1) ≤ (r - 1).factorial *
            sInf {m : ℕ | ∃ Q : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
              Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) //
                F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
                (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
                ∃ y : Fin d → ℝ, ∀ B ∈ F,
                  y ∈ convexHull ℝ (Q '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))} = m} := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left _ (ih r hr)
        exact hmul.trans hstep1
    intro d r _ hr P
    exact (hind d r hr).trans (Nat.sInf_le ⟨P, rfl⟩)
  · -- Clause 4: planar (2, 5) ≥ 576 yields exact 24^d, 13824, 331776
    intro h25
    have hmin25_le : sInf {m : ℕ | ∃ P : Fin ((5 - 1) * (2 + 1) + 1) → (Fin 2 → ℝ),
        Nat.card {F : Finset (Finset (Fin ((5 - 1) * (2 + 1) + 1))) //
          F.card = 5 ∧ (∀ B ∈ F, B.Nonempty) ∧
          (∀ i : Fin ((5 - 1) * (2 + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
          ∃ y : Fin 2 → ℝ, ∀ B ∈ F,
            y ∈ convexHull ℝ (P '' (B : Set (Fin ((5 - 1) * (2 + 1) + 1))))} = m} ≤ 576 := by
      have h := (hExt 2 5 (by omega) (by omega)).2
      exact h.trans (by decide)
    have hmin25_ge : 576 ≤ sInf {m : ℕ | ∃ P : Fin ((5 - 1) * (2 + 1) + 1) → (Fin 2 → ℝ),
        Nat.card {F : Finset (Finset (Fin ((5 - 1) * (2 + 1) + 1))) //
          F.card = 5 ∧ (∀ B ∈ F, B.Nonempty) ∧
          (∀ i : Fin ((5 - 1) * (2 + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
          ∃ y : Fin 2 → ℝ, ∀ B ∈ F,
            y ∈ convexHull ℝ (P '' (B : Set (Fin ((5 - 1) * (2 + 1) + 1))))} = m} := by
      refine le_csInf ⟨_, fun _ => 0, rfl⟩ ?_
      rintro m ⟨P, rfl⟩
      exact h25 P
    have hmin25 : sInf {m : ℕ | ∃ P : Fin ((5 - 1) * (2 + 1) + 1) → (Fin 2 → ℝ),
        Nat.card {F : Finset (Finset (Fin ((5 - 1) * (2 + 1) + 1))) //
          F.card = 5 ∧ (∀ B ∈ F, B.Nonempty) ∧
          (∀ i : Fin ((5 - 1) * (2 + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
          ∃ y : Fin 2 → ℝ, ∀ B ∈ F,
            y ∈ convexHull ℝ (P '' (B : Set (Fin ((5 - 1) * (2 + 1) + 1))))} = m} = 576 :=
      le_antisymm hmin25_le hmin25_ge
    have hall : ∀ d : ℕ, 2 ≤ d →
        sInf {m : ℕ | ∃ P : Fin ((5 - 1) * (d + 1) + 1) → (Fin d → ℝ),
          ((∀ (t : Fin (d - 2)), ∃ c : Fin d → ℝ,
              ∀ (u : Fin (5 - 1)) (h : t.1 * (5 - 1) + u.1 < (5 - 1) * (d + 1) + 1),
                P ⟨t.1 * (5 - 1) + u.1, h⟩ = c) ∧
            ∀ (s : Fin 0), ∃ p0 v0 : Fin d → ℝ,
              ∀ (v : Fin (2 * (5 - 1)))
                (h : (d - 2 + 2 * s.1) * (5 - 1) + v.1 < (5 - 1) * (d + 1) + 1),
                ∃ τ : ℝ, P ⟨(d - 2 + 2 * s.1) * (5 - 1) + v.1, h⟩ = p0 + τ • v0) ∧
          Nat.card {F : Finset (Finset (Fin ((5 - 1) * (d + 1) + 1))) //
            F.card = 5 ∧ (∀ B ∈ F, B.Nonempty) ∧
            (∀ i : Fin ((5 - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
            ∃ y : Fin d → ℝ, ∀ B ∈ F,
              y ∈ convexHull ℝ (P '' (B : Set (Fin ((5 - 1) * (d + 1) + 1))))} = m} = 24 ^ d := by
      intro d hd
      have hc := hCoinc d 5 (d - 2) (by omega) (by omega) (by omega)
      have hsub : d - (d - 2) = 2 := by omega
      rw [hsub, hmin25] at hc
      rw [hc]
      have hfac : (5 - 1).factorial = 24 := by decide
      rw [hfac]
      have h576 : (576 : ℕ) = 24 ^ 2 := by norm_num
      rw [h576, ← pow_add, show d - 2 + 2 = d by omega]
    refine ⟨hall, ?_, ?_⟩
    · simpa using hall 3 (by omega)
    · have hm := hMixed 4 5 0 1 (by omega) (by omega) (by omega)
      have hsub : 4 - 0 - 2 * 1 = 2 := by omega
      rw [hsub, hmin25] at hm
      rw [hm]
      decide
  · -- Clause 5: (3, 3) ≥ 8 and d ≥ 4 for r = 3 closes all d ≥ 1 for r = 3
    intro h33 hge4 d hd P
    by_cases hd1 : d = 1
    · subst hd1
      simpa using hD1 3 P (by omega)
    · by_cases hd2 : d = 2
      · subst hd2
        simpa using h23 P
      · by_cases hd3 : d = 3
        · subst hd3
          simpa using h33 P
        · exact hge4 d (by omega) P
  · -- Clause 6: bidirectional equivalence with ordered Euclidean formulation
    constructor
    · intro hFull d r hr x
      rw [hOrd d r x hr]
      refine Nat.mul_le_mul_left r.factorial ?_
      by_cases hr1 : r = 1
      · subst hr1
        rw [(hOne d).1 _]
        simp
      · by_cases hd0 : d = 0
        · subst hd0
          rw [(hZero r hr).1 _]
          simp
        · exact hFull d r (by omega) (by omega) _
    · intro hEuc d r hd hr P
      let x : Fin ((r - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d) :=
        fun k => (WithLp.equiv 2 (Fin d → ℝ)).symm (P k)
      have hx : (fun k => (WithLp.equiv 2 (Fin d → ℝ)) (x k)) = P := by
        funext k
        exact (WithLp.equiv 2 (Fin d → ℝ)).apply_symm_apply (P k)
      have h1 := hEuc d r (by omega) x
      rw [hOrd d r x (by omega), hx] at h1
      exact Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos r)
