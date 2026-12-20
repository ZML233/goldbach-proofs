import Mathlib

private noncomputable def recPoly {n q : ℕ}
    (c : Fin q → Finset (Fin n) → ZMod 2) (j : Fin q) :
    MvPolynomial (Fin n) (ZMod 2) :=
  ∑ I : Finset (Fin n), MvPolynomial.C (c j I) * ∏ i ∈ I, MvPolynomial.X i

private lemma recPoly_eval {n q : ℕ}
    (c : Fin q → Finset (Fin n) → ZMod 2) (j : Fin q)
    (y : Fin n → ZMod 2) :
    MvPolynomial.eval y (recPoly c j)
      = ∑ I : Finset (Fin n), c j I * ∏ i ∈ I, y i := by
  classical
  simp [recPoly]

private lemma recPoly_totalDegree_le {n q : ℕ}
    (c : Fin q → Finset (Fin n) → ZMod 2) (d : Fin q → ℕ)
    (hdeg : ∀ j (I : Finset (Fin n)), d j < I.card → c j I = 0)
    (j : Fin q) :
    (recPoly c j).totalDegree ≤ d j := by
  classical
  unfold recPoly
  apply MvPolynomial.totalDegree_finsetSum_le
  intro I _
  by_cases hcard : I.card ≤ d j
  · have hprod : (∏ i ∈ I, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree
        ≤ I.card := by
      calc (∏ i ∈ I, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree
          ≤ ∑ i ∈ I, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree :=
            MvPolynomial.totalDegree_finsetProd I _
        _ = ∑ i ∈ I, (1:ℕ) := by simp
        _ = I.card := by simp
    calc (MvPolynomial.C (c j I) *
              ∏ i ∈ I, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree
        ≤ (MvPolynomial.C (c j I) : MvPolynomial (Fin n) (ZMod 2)).totalDegree
            + (∏ i ∈ I, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ = (∏ i ∈ I, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))).totalDegree := by
            rw [MvPolynomial.totalDegree_C, zero_add]
      _ ≤ I.card := hprod
      _ ≤ d j := hcard
  · have hgt : d j < I.card := Nat.lt_of_not_ge hcard
    have hc0 : c j I = 0 := hdeg j I hgt
    rw [hc0, MvPolynomial.C_0, zero_mul]
    simp

theorem Conjectures.Goldbach.Hpz80sFaces : (by
  classical
  exact
    ∀ (n D : ℕ), D ≤ n →
    let X := Fin n → ZMod 2
    let evenFace := fun (A : Finset X) => ∀ (S : Finset (Fin n)), S.card = D+1 →
      ∀ x : X, Even (A.filter fun y => ∀ i, i ∉ S → y i = x i).card
    let record := fun (A : Finset X) =>
      ∃ (q : ℕ) (d : Fin q → ℕ) (c : Fin q → Finset (Fin n) → ZMod 2),
        (∑ j, d j) ≤ D ∧
        (∀ j (I : Finset (Fin n)), d j < I.card → c j I = 0) ∧
        (∀ x : X, x ∈ A ↔ ∀ j, (∑ I : Finset (Fin n), c j I * ∏ i ∈ I, x i) = 0)
    ∀ A : Finset X, record A → evenFace A) := by
  classical
  intro n D hDn
  dsimp only
  intro A hrecord S hScard x
  obtain ⟨q, d, c, hsum, hdeg, hzero⟩ := hrecord
  let τ := {i : Fin n // i ∉ S}
  let p : Fin q → MvPolynomial (Fin n) (ZMod 2) := fun j => recPoly c j
  let f : Fin q ⊕ τ → MvPolynomial (Fin n) (ZMod 2) := fun a =>
    match a with
    | Sum.inl j => p j
    | Sum.inr i => MvPolynomial.X i.1 - MvPolynomial.C (x i.1)
  have hpd : ∀ j : Fin q, (p j).totalDegree ≤ d j := by
    intro j
    exact recPoly_totalDegree_le c d hdeg j
  have hlin : ∀ i : Fin n,
      (MvPolynomial.X i - MvPolynomial.C (x i) : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 := by
    intro i
    calc (MvPolynomial.X i - MvPolynomial.C (x i) : MvPolynomial (Fin n) (ZMod 2)).totalDegree
        ≤ max (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree
              (MvPolynomial.C (x i) : MvPolynomial (Fin n) (ZMod 2)).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp
  have hτcard : Fintype.card τ = n - S.card := by
    have h := Fintype.card_subtype_compl (α := Fin n) (p := fun i : Fin n => i ∈ S)
    simp [τ]
  have hsumdeg : (∑ a : Fin q ⊕ τ, (f a).totalDegree)
      ≤ (∑ j : Fin q, d j) + Fintype.card τ := by
    rw [Fintype.sum_sum_type]
    have h1 : (∑ j : Fin q, (f (Sum.inl j)).totalDegree) ≤ ∑ j : Fin q, d j := by
      apply Finset.sum_le_sum
      intro j _
      simpa [f, p] using hpd j
    have h2 : (∑ i : τ, (f (Sum.inr i)).totalDegree) ≤ Fintype.card τ := by
      calc (∑ i : τ, (f (Sum.inr i)).totalDegree)
          ≤ ∑ i : τ, (1:ℕ) := by
              apply Finset.sum_le_sum
              intro i _
              simpa [f] using hlin i.1
        _ = Fintype.card τ := by simp
    exact add_le_add h1 h2
  have hD1 : D + 1 ≤ n := by
    have hc := Finset.card_le_univ S
    rw [Fintype.card_fin, hScard] at hc
    exact hc
  have hsum_lt : (∑ a : Fin q ⊕ τ, (f a).totalDegree) < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have hτD : Fintype.card τ = n - (D + 1) := by
      rw [hτcard, hScard]
    omega
  let cond : (Fin n → ZMod 2) → Prop := fun y =>
    ∀ a : Fin q ⊕ τ, MvPolynomial.eval y (f a) = 0
  have hChev : 2 ∣ Fintype.card { y : Fin n → ZMod 2 // cond y } := by
    simpa [cond] using (char_dvd_card_solutions_of_fintype_sum_lt (σ := Fin n) (K := ZMod 2)
      (ι := Fin q ⊕ τ) (p := 2) (f := f) hsum_lt)
  have hcond_iff : ∀ y : Fin n → ZMod 2,
      ((∀ j : Fin q, (∑ I : Finset (Fin n), c j I * ∏ i ∈ I, y i) = 0) ∧
        (∀ i : Fin n, i ∉ S → y i = x i)) ↔ cond y := by
    intro y
    constructor
    · rintro ⟨hzero_y, hface_y⟩ a
      cases a with
      | inl j =>
          have h1 : MvPolynomial.eval y (f (Sum.inl j)) =
              ∑ I : Finset (Fin n), c j I * ∏ i ∈ I, y i := by
            simpa [f, p] using recPoly_eval c j y
          rw [h1]
          exact hzero_y j
      | inr i =>
          have h1 : MvPolynomial.eval y (f (Sum.inr i)) = y i.1 - x i.1 := by
            simp [f]
          rw [h1]
          exact sub_eq_zero.mpr (hface_y i.1 i.2)
    · intro hc
      constructor
      · intro j
        have h1 : MvPolynomial.eval y (f (Sum.inl j)) =
            ∑ I : Finset (Fin n), c j I * ∏ i ∈ I, y i := by
          simpa [f, p] using recPoly_eval c j y
        have := hc (Sum.inl j)
        rw [h1] at this
        exact this
      · intro i hi
        have h1 : MvPolynomial.eval y (f (Sum.inr ⟨i, hi⟩)) = y i - x i := by
          simp [f]
        have := hc (Sum.inr ⟨i, hi⟩)
        rw [h1] at this
        exact sub_eq_zero.mp this
  have hfilter_eq : A.filter (fun y : Fin n → ZMod 2 => ∀ i, i ∉ S → y i = x i)
      = Finset.univ.filter cond := by
    apply Finset.ext
    intro y
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hyA, hyface⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hcond_iff y]
      exact ⟨fun j => (hzero y).mp hyA j, hyface⟩
    · rintro ⟨_, hycond⟩
      have hh := (hcond_iff y).mpr hycond
      exact ⟨(hzero y).mpr hh.1, hh.2⟩
  have hcardeq : Fintype.card { y : Fin n → ZMod 2 // cond y }
      = (A.filter (fun y : Fin n → ZMod 2 => ∀ i, i ∉ S → y i = x i)).card := by
    rw [Fintype.card_subtype, ← hfilter_eq]
  have hEven : Even (A.filter (fun y : Fin n → ZMod 2 => ∀ i, i ∉ S → y i = x i)).card := by
    rw [← hcardeq]
    rw [even_iff_two_dvd]
    exact hChev
  exact hEven
