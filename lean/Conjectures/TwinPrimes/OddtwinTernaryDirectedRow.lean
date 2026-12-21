import Mathlib
import Conjectures.Goldbach.DswCubic.Prop33Bridge

private lemma oddtwin_enc_monic {F : Type} [Field F] (n : ℕ) (x : Fin n → F) :
    (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).Monic := by
  have hdeg : (∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).degree <
      (Polynomial.X ^ n : Polynomial F).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i _ => ?_
    exact (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (x i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
  rw [add_comm]
  exact (Polynomial.monic_X_pow n).add_of_right hdeg

private lemma oddtwin_enc_natDegree {F : Type} [Field F] (n : ℕ) (x : Fin n → F) :
    (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).natDegree = n := by
  have hdeg : (∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).degree <
      (Polynomial.X ^ n : Polynomial F).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i _ => ?_
    exact (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (x i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
  rw [add_comm, Polynomial.natDegree_add_eq_right_of_degree_lt hdeg, Polynomial.natDegree_X_pow]

private lemma oddtwin_enc_coeff {F : Type} [Field F] (n : ℕ) (x : Fin n → F) (j : Fin n) :
    (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).coeff (j : ℕ) = x j := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right_iff.2 (fun h => absurd h (ne_of_lt j.isLt)),
    zero_add]
  have hsum : (∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).coeff (j : ℕ) =
      ∑ i : Fin n, (Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).coeff (j : ℕ) :=
    map_sum (Polynomial.lcoeff F (j : ℕ)) _ _
  rw [hsum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact ite_eq_right_iff.2 (fun h => absurd (Fin.ext h.symm) hij)
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private noncomputable def oddtwin_encEquiv {F : Type} [Field F] (n : ℕ) :
    (Fin n → F) ≃ DswCubicOT.M F n :=
  Equiv.ofBijective
    (fun x => ⟨Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ),
      ⟨oddtwin_enc_monic n x, oddtwin_enc_natDegree n x⟩⟩)
    ⟨fun x y hxy => by
      funext j
      have hc := congrArg (fun p : DswCubicOT.M F n => p.val.coeff (j : ℕ)) hxy
      simpa only [oddtwin_enc_coeff] using hc,
     fun p => by
      refine ⟨fun i => p.val.coeff (i : ℕ), Subtype.ext ?_⟩
      ext k
      by_cases hk : k < n
      · exact oddtwin_enc_coeff n (fun i => p.val.coeff (i : ℕ)) ⟨k, hk⟩
      · have hk' : n ≤ k := Nat.le_of_not_lt hk
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
        have hsum : (∑ i : Fin n, Polynomial.C (p.val.coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ)).coeff k =
            ∑ i : Fin n, (Polynomial.C (p.val.coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ)).coeff k :=
          map_sum (Polynomial.lcoeff F k) _ _
        rw [hsum]
        have hsum0 : ∑ i : Fin n, (Polynomial.C (p.val.coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ)).coeff k = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          exact ite_eq_right_iff.2 (fun h => by omega)
        rw [hsum0, add_zero]
        by_cases hkn : k = n
        · subst hkn
          rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]
          have hdeg : p.val.natDegree = k := p.property.2
          have hlc : p.val.leadingCoeff = 1 := p.property.1
          rw [← hlc, Polynomial.leadingCoeff, hdeg]
        · rw [ite_eq_right_iff.2 (fun h => absurd h hkn)]
          have hdeg : p.val.natDegree = n := p.property.2
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.val.natDegree < k)).symm⟩

private lemma oddtwin_encEquiv_val {F : Type} [Field F] (n : ℕ) (x : Fin n → F) :
    (oddtwin_encEquiv n x : Polynomial F) =
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ) := rfl

open Classical in
private lemma oddtwin_sing_eq {F : Type} [Field F] [Fintype F] (h : Polynomial F) :
    (∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - ((Fintype.card F : ℝ) ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - (((Fintype.card F : ℝ) ^ π.val.natDegree) - 1)⁻¹ ^ 2) =
      DswCubicOT.singularSeries F h := by
  unfold DswCubicOT.singularSeries DswCubicOT.singularLocalFactor DswCubicOT.polyNorm
  refine tprod_congr fun π => ?_
  have hne : π.val ≠ 0 := π.property.2.ne_zero
  simp only [hne, ite_false, Nat.cast_pow]

open Classical in
private lemma oddtwin_Z_eq (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) :
    (let labels : Finset (ℕ × ℕ) :=
       m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d, i)
     let wt : ↥labels → ℝ := fun x => (x.1.1 : ℝ) / (n : ℝ)
     ∑ S : Finset ↥labels,
       let t : ℝ := ∑ a ∈ S, wt a
       if t ∈ I then f t * (-1 : ℝ) ^ Sᶜ.card else 0) =
      DswCubicOT.Char3ConcreteUnsigned.ZRawType n I f m := by
  unfold DswCubicOT.Char3ConcreteUnsigned.ZRawType DswCubicOT.Char3ClosureAssembly.ZRaw
    DswCubicOT.Mark.mass DswCubicOT.Mark.mobiusSign
    DswCubicOT.RoughDiscrepancy.partWeight DswCubicOT.RoughDiscrepancy.partLabels
  convert rfl

open Classical in
private lemma oddtwin_mem_rough_iff {F : Type} [Field F] {n y : ℕ} {P : Polynomial F}
    (hM : P ∈ DswCubicOT.M F n) (hsq : Squarefree P) :
    (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors P).map Polynomial.natDegree, y < j) ↔
      P ∈ DswCubicOT.Rough F n y := by
  rw [DswCubicOT.AsymmetricRough.mem_rough_iff_factors n y]
  constructor
  · intro h
    refine ⟨hM, hsq, fun p hp => h p.natDegree ?_⟩
    exact Multiset.mem_map.mpr ⟨p, Multiset.mem_toFinset.mp hp, rfl⟩
  · rintro ⟨_, _, h⟩ j hj
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hj
    exact h p (Multiset.mem_toFinset.mpr hp)

theorem Conjectures.TwinPrimes.OddtwinTernaryDirectedRow : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 3],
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
        if t ∈ I then f t * (-1:ℝ)^Sᶜ.card else 0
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
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ), 0 < δ → (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) → (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) → (∀ t ∈ I, |f t| ≤ 1) → (∀ t ∈ J, |g t| ≤ 1) → (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi → 0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) → vanish (fun κ n slope h => dir κ n slope h (Z n I f) (Z n J g))) := by
  classical
  intro F _ _ _
  dsimp only
  intro uLo uHi vLo vHi δ I J f g hδ hI hJ hf hg hM
  have hmain := Conjectures.Goldbach.DswCubic.Prop33Bridge.concrete_prop33_single_row_proof
    (F := F) uLo uHi vLo vHi δ I J f g hδ hI hJ hf hg hM
  intro ε hε
  obtain ⟨κ₀, hκ₀, hκ⟩ := hmain ε hε
  refine ⟨κ₀, hκ₀, fun κ hκpos hκle => ?_⟩
  filter_upwards [hκ κ hκpos hκle] with n hn slope h hh
  have hh' : h ∈ DswCubicOT.admissibleShift F n slope := hh
  have hbd := hn slope h hh'
  have heq :
      ((n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n *
          (∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
            if π.val ∣ h then (1 - ((Fintype.card F : ℝ) ^ π.val.natDegree)⁻¹)⁻¹
            else 1 - (((Fintype.card F : ℝ) ^ π.val.natDegree) - 1)⁻¹ ^ 2)) *
        ∑ x : Fin n → F,
          let X := Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)
          let Y := Polynomial.C (slope : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
                min ⌊κ * n⌋₊ (n - 1) < j) ∧
              (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree,
                min ⌊κ * n⌋₊ (n - 1) < j)
          then (let labels := ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree).toFinset.biUnion
                  fun d => (Finset.range (((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree).count d)).image fun i => (d, i)
                ∑ S : Finset ↥labels,
                  let t := ∑ a ∈ S, (a.1.1 : ℝ) / n
                  if t ∈ I then f t * (-1 : ℝ) ^ Sᶜ.card else 0) *
               (let labels := ((UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree).toFinset.biUnion
                  fun d => (Finset.range (((UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree).count d)).image fun i => (d, i)
                ∑ S : Finset ↥labels,
                  let t := ∑ a ∈ S, (a.1.1 : ℝ) / n
                  if t ∈ J then g t * (-1 : ℝ) ^ Sᶜ.card else 0)
          else 0) -
      (∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun a => ∀ j ∈ a.parts, min ⌊κ * n⌋₊ (n - 1) < j),
        ((n : ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j : ℝ) ^ (a.parts.count j) * ((a.parts.count j).factorial : ℝ))⁻¹) *
        (let labels := a.parts.toFinset.biUnion fun d => (Finset.range (a.parts.count d)).image fun i => (d, i)
         ∑ S : Finset ↥labels,
           let t := ∑ a ∈ S, (a.1.1 : ℝ) / n
           if t ∈ I then f t * (-1 : ℝ) ^ Sᶜ.card else 0)) *
      (∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun a => ∀ j ∈ a.parts, min ⌊κ * n⌋₊ (n - 1) < j),
        ((n : ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j : ℝ) ^ (a.parts.count j) * ((a.parts.count j).factorial : ℝ))⁻¹) *
        (let labels := a.parts.toFinset.biUnion fun d => (Finset.range (a.parts.count d)).image fun i => (d, i)
         ∑ S : Finset ↥labels,
           let t := ∑ a ∈ S, (a.1.1 : ℝ) / n
           if t ∈ J then g t * (-1 : ℝ) ^ Sᶜ.card else 0)) =
      DswCubicOT.RoughDiscrepancy.directedRoughDiscrepancy F κ n slope h
        (DswCubicOT.Char3ConcreteUnsigned.ZRawType n I f)
        (DswCubicOT.Char3ConcreteUnsigned.ZRawType n J g) := by
    unfold DswCubicOT.RoughDiscrepancy.directedRoughDiscrepancy
      DswCubicOT.RoughDiscrepancy.empiricalPairMeasure
      DswCubicOT.AsymmetricRough.pairSum
    congr 1
    rw [oddtwin_sing_eq h]
    congr 1
    refine Fintype.sum_equiv (oddtwin_encEquiv n) _ _ fun x => ?_
    set X : Polynomial F := Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)
    set Y : Polynomial F := Polynomial.C (slope : F) * X + h
    have hXval : (oddtwin_encEquiv n x : Polynomial F) = X := rfl
    have hXM : X ∈ DswCubicOT.M F n := ⟨oddtwin_enc_monic n x, oddtwin_enc_natDegree n x⟩
    have hiff :
        (Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
            min ⌊κ * n⌋₊ (n - 1) < j) ∧
          (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree,
            min ⌊κ * n⌋₊ (n - 1) < j)) ↔
        (X ∈ DswCubicOT.Rough F n (DswCubicOT.RoughDiscrepancy.roughCutoff κ n) ∧
          DswCubicOT.affine F slope h X ∈ DswCubicOT.Rough F n (DswCubicOT.RoughDiscrepancy.roughCutoff κ n) ∧
          Squarefree (X * DswCubicOT.affine F slope h X)) := by
      constructor
      · rintro ⟨hYm, hYd, hsq, hX, hY⟩
        have hYM : Y ∈ DswCubicOT.M F n := ⟨hYm, hYd⟩
        exact ⟨(oddtwin_mem_rough_iff hXM hsq.of_mul_left).mp hX,
          (oddtwin_mem_rough_iff hYM hsq.of_mul_right).mp hY, hsq⟩
      · rintro ⟨hXR, hYR, hsq⟩
        exact ⟨hYR.1.1, hYR.1.2, hsq,
          (oddtwin_mem_rough_iff hXM hsq.of_mul_left).mpr hXR,
          (oddtwin_mem_rough_iff hYR.1 hsq.of_mul_right).mpr hYR⟩
    dsimp only
    split_ifs with h1 h2 h3
    · rw [hXval]
      change _ * _ = DswCubicOT.Char3ConcreteUnsigned.ZRawType n I f
          ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) *
        DswCubicOT.Char3ConcreteUnsigned.ZRawType n J g
          ((UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree)
      rw [oddtwin_Z_eq, oddtwin_Z_eq]
    · exact absurd (hiff.mp h1) (by simpa only [hXval] using h2)
    · exact absurd (hiff.mpr (by simpa only [hXval] using h3)) h1
    · rfl
  simpa only [heq] using hbd
