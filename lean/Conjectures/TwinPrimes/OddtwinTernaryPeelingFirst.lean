import Mathlib
import Conjectures.Goldbach.DswCubic.MinPrimeBridge

section OddtwinTernaryPeelingFirstBridge

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open Conjectures.Goldbach.DswCubic.ModelDecay
open Conjectures.Goldbach.DswCubic.MinPrimeBridge

private lemma sing_eq_singularSeries (F : Type) [Field F] [Fintype F] (h : Polynomial F) :
    (∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - ((Fintype.card F : ℝ) ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - (((Fintype.card F : ℝ) ^ π.val.natDegree) - 1)⁻¹ ^ 2) =
    DswCubicOT.singularSeries F h := by
  unfold DswCubicOT.singularSeries
  congr 1
  funext π
  unfold DswCubicOT.singularLocalFactor DswCubicOT.polyNorm
  have hne : π.val ≠ 0 := π.2.1.ne_zero
  simp [hne]

private lemma enc_tail_mem_degreeLT (F : Type) [Field F] (n : ℕ) (x : Fin n → F) :
    (∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)) ∈ Polynomial.degreeLT F n := by
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Polynomial.mem_degreeLT]
  calc
    (Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).degree
      ≤ (Polynomial.C (x i)).degree + (Polynomial.X ^ (i : ℕ)).degree := Polynomial.degree_mul_le _ _
    _ ≤ 0 + (i : ℕ) := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
    _ = (i : ℕ) := zero_add _
    _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr i.isLt

private lemma enc_mem_M (F : Type) [Field F] (n : ℕ) (x : Fin n → F) :
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ) ∈
      DswCubicOT.M F n := by
  rw [DswCubicOT.mem_M_iff_sub_X_pow_mem_V]
  simpa [add_sub_cancel_left] using enc_tail_mem_degreeLT F n x

private lemma coeff_enc_tail (F : Type) [Field F] (n : ℕ) (x : Fin n → F) (k : ℕ) :
    (∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)).coeff k =
      if hk : k < n then x ⟨k, hk⟩ else 0 := by
  change (Polynomial.lcoeff F k) (∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)) = _
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hne
      have hne' : k ≠ (b : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne' : k ≠ (b : ℕ) := fun h => hk (h ▸ b.isLt)
    simp [hne']

private noncomputable def encEquivM (F : Type) [Field F] (n : ℕ) :
    (Fin n → F) ≃ DswCubicOT.M F n where
  toFun x := ⟨Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ),
    enc_mem_M F n x⟩
  invFun A i := A.1.coeff (i : ℕ)
  left_inv x := by
    funext i
    dsimp only
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_enc_tail]
    simp [i.isLt.ne, i.isLt]
  right_inv A := by
    apply Subtype.ext
    ext k
    dsimp only
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_enc_tail]
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · simp [hlt.ne, hlt]
    · have hlc : A.1.coeff k = 1 := by
        calc A.1.coeff k = A.1.coeff A.1.natDegree := congrArg A.1.coeff A.2.2.symm
          _ = A.1.leadingCoeff := Polynomial.coeff_natDegree
          _ = 1 := A.2.1.leadingCoeff
      simp [hlc]
    · have hnot : ¬(k < n) := not_lt.mpr hgt.le
      have hne : k ≠ n := hgt.ne'
      have hzero : A.1.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (A.2.2.symm ▸ hgt)
      simp [hne, hnot, hzero]

private lemma forall_typ_iff {F : Type} [Field F] {P : Polynomial F} (hP : P.Monic) (y : ℕ) :
    (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors P).map Polynomial.natDegree, y < j) ↔
      (∀ π ∈ ({π : Polynomial F | π.Monic ∧ Irreducible π}), π ∣ P → y < π.natDegree) := by
  have hP0 : P ≠ 0 := hP.ne_zero
  constructor
  · intro h π hπ hdvd
    obtain ⟨q, hq, hassoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hP0 hπ.2 hdvd
    have hq_deg : y < q.natDegree := h q.natDegree (Multiset.mem_map.mpr ⟨q, hq, rfl⟩)
    have hdeg_eq : q.natDegree = π.natDegree := by
      have hq0 : q ≠ 0 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero
      have hπ0 : π ≠ 0 := hπ.1.ne_zero
      exact le_antisymm (Polynomial.natDegree_le_of_dvd hassoc.symm.dvd hπ0)
        (Polynomial.natDegree_le_of_dvd hassoc.dvd hq0)
    exact hdeg_eq ▸ hq_deg
  · intro h j hj
    rcases Multiset.mem_map.mp hj with ⟨q, hq, rfl⟩
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
    have hq_dvd : q ∣ P := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
    have hq_norm : normalize q = q := UniqueFactorizationMonoid.normalize_normalized_factor q hq
    have hq_monic : q.Monic :=
      (Polynomial.normalize_eq_self_iff_monic hq_irr.ne_zero).mp hq_norm
    exact h q ⟨hq_monic, hq_irr⟩ hq_dvd

private lemma emp_eq_empiricalPairMeasure (F : Type) [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :
    ((n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n *
        (∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
          if π.val ∣ h then (1 - ((Fintype.card F : ℝ) ^ π.val.natDegree)⁻¹)⁻¹
          else 1 - (((Fintype.card F : ℝ) ^ π.val.natDegree) - 1)⁻¹ ^ 2)) *
      ∑ x : Fin n → F,
        let X := Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
              min ⌊κ * n⌋₊ (n - 1) < j) ∧
            (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree,
              min ⌊κ * n⌋₊ (n - 1) < j)
        then f ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) *
          g ((UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree)
        else 0) =
    DswCubicOT.RoughDiscrepancy.empiricalPairMeasure F κ n s h f g := by
  rw [sing_eq_singularSeries]
  unfold DswCubicOT.RoughDiscrepancy.empiricalPairMeasure DswCubicOT.AsymmetricRough.pairSum
  congr 1
  refine Fintype.sum_equiv (encEquivM F n) _ _ fun x => ?_
  dsimp only [encEquivM, Equiv.coe_fn_mk, DswCubicOT.affine,
    DswCubicOT.AsymmetricRough.factorDegreeType, DswCubicOT.RoughDiscrepancy.roughCutoff]
  set X : Polynomial F :=
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)
  set Y : Polynomial F := Polynomial.C (s : F) * X + h
  set y : ℕ := min ⌊κ * (n : ℝ)⌋₊ (n - 1)
  have hXM : X ∈ DswCubicOT.M F n := enc_mem_M F n x
  have hiff :
      (Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
        (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree, y < j) ∧
        (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree, y < j)) ↔
      (X ∈ DswCubicOT.Rough F n y ∧ Y ∈ DswCubicOT.Rough F n y ∧ Squarefree (X * Y)) := by
    constructor
    · rintro ⟨hYm, hYd, hsq, hXt, hYt⟩
      refine ⟨⟨hXM, Squarefree.of_mul_left hsq, (forall_typ_iff hXM.1 y).mp hXt⟩,
        ⟨⟨hYm, hYd⟩, Squarefree.of_mul_right hsq, (forall_typ_iff hYm y).mp hYt⟩, hsq⟩
    · rintro ⟨⟨_, _, hXr⟩, ⟨⟨hYm, hYd⟩, _, hYr⟩, hsq⟩
      exact ⟨hYm, hYd, hsq, (forall_typ_iff hXM.1 y).mpr hXr, (forall_typ_iff hYm y).mpr hYr⟩
  change (if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
      (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree, y < j) ∧
      (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree, y < j)
    then f ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) *
      g ((UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree)
    else 0) =
    (if X ∈ DswCubicOT.Rough F n y ∧ Y ∈ DswCubicOT.Rough F n y ∧ Squarefree (X * Y)
    then f ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) *
      g ((UniqueFactorizationMonoid.normalizedFactors Y).map Polynomial.natDegree)
    else 0)
  by_cases hc : X ∈ DswCubicOT.Rough F n y ∧ Y ∈ DswCubicOT.Rough F n y ∧ Squarefree (X * Y)
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

private lemma peeled_eq_minDeleted1a (n : ℕ) (m : Multiset ℕ) :
    (if ∃ i : ↥(partLabels m), partWeight n m i < 61 / 200 then
      let T := ∑ S : Finset ↥(partLabels m),
        let t := ∑ a ∈ S, partWeight n m a
        if 0 < t ∧ t ≤ 79 / 200 then (-1 : ℝ) ^ S.card else 0
      6 * (if m.card = 1 then (1 : ℝ) else 0) - (1 - (-1 : ℝ) ^ m.card) * (3 + T)
    else 0) =
    tagWeight n .minDeleted1a m := by
  change _ = minDeleted1aType n m
  unfold minDeleted1aType
  by_cases h : ∃ i : ↥(partLabels m), partWeight n m i < 61 / 200
  · simp only [h, ↓reduceIte]
    have hp1 : DswCubicOT.Mark.p1 ↥(partLabels m) = if m.card = 1 then (1 : ℝ) else 0 := by
      unfold DswCubicOT.Mark.p1
      rw [Fintype.card_coe, card_partLabels]
    have hts : DswCubicOT.Mark.totalSign ↥(partLabels m) = (-1 : ℝ) ^ m.card := by
      unfold DswCubicOT.Mark.totalSign DswCubicOT.Mark.mobiusSign
      rw [Finset.card_univ, Fintype.card_coe, card_partLabels]
    have hcs : DswCubicOT.Mark.cutoffSigned (partWeight n m) (79 / 200) =
        ∑ S : Finset ↥(partLabels m),
          if 0 < ∑ a ∈ S, partWeight n m a ∧ ∑ a ∈ S, partWeight n m a ≤ 79 / 200
          then (-1 : ℝ) ^ S.card else 0 := by
      unfold DswCubicOT.Mark.cutoffSigned DswCubicOT.Mark.mass DswCubicOT.Mark.mobiusSign
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> rfl
    rw [hp1, hts, hcs]
  · simp only [h, ↓reduceIte]

private lemma vanishes_model_prod_minDeleted1a (F : Type) [Field F] [Fintype F] :
    VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (tagWeight n .minDeleted1a) *
        modelMeasure κ n (ZRawType n (Set.Ioc 0 (17 / 50)) id)) := by
  have hI_top : ∀ t ∈ Set.Ioc (0 : ℝ) (17 / 50), t ≤ 1 - (1 / 2 : ℝ) :=
    fun t ht => by linarith [ht.2]
  have hf_id : ∀ t ∈ Set.Ioc (0 : ℝ) (17 / 50), |id t| ≤ 1 := fun t ht => by
    rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨C_mod, hCmod_pos, κ_mod, hκmod_pos, hmod_bd⟩ :=
    abs_modelMeasure_ZRawType_le (by norm_num : (0 : ℝ) < 1 / 2)
      (Set.Ioc (0 : ℝ) (17 / 50)) id hI_top hf_id 3
  intro ε hε
  let κ₀ : ℝ := min (min κ_mod (1 / 2)) (ε / (20 * C_mod))
  have hκ₀_pos : 0 < κ₀ := lt_min (lt_min hκmod_pos (by norm_num)) (by positivity)
  refine ⟨κ₀, hκ₀_pos, fun κ hκ0 hκle => ?_⟩
  have hκ_mod : κ ≤ κ_mod := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_lt1 : κ < 1 := lt_of_le_of_lt (hκle.trans ((min_le_left _ _).trans (min_le_right _ _))) (by norm_num)
  have hκ_ε : κ ≤ ε / (20 * C_mod) := hκle.trans (min_le_right _ _)
  filter_upwards [hmod_bd κ hκ0 hκ_mod, Filter.eventually_ge_atTop 1] with n hMI hn1 _ _ _
  have hnpos : 0 < n := by omega
  have ht_le : |modelMeasure κ n (tagWeight n .minDeleted1a)| ≤ 20 / κ ^ 2 := by
    have h1 : |modelMeasure κ n (tagWeight n .minDeleted1a)| ≤
        modelMeasure κ n (fun m => |tagWeight n .minDeleted1a m|) := by
      unfold modelMeasure
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [abs_mul, abs_of_nonneg (by
        unfold lambdaWeight
        exact mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts))]
    exact h1.trans (modelMeasure_abs_tagWeight_le hκ0 hκ_lt1 hnpos .minDeleted1a)
  rw [abs_mul]
  calc
    |modelMeasure κ n (tagWeight n .minDeleted1a)| *
        |modelMeasure κ n (ZRawType n (Set.Ioc 0 (17 / 50)) id)|
      ≤ (20 / κ ^ 2) * (C_mod * κ ^ 3) :=
        mul_le_mul ht_le hMI (abs_nonneg _) (by positivity)
    _ = 20 * C_mod * κ := by field_simp [hκ0.ne']
    _ ≤ ε := by
        have := (le_div_iff₀ (by positivity : 0 < 20 * C_mod)).mp hκ_ε
        linarith

end OddtwinTernaryPeelingFirstBridge

set_option maxHeartbeats 800000 in
theorem Conjectures.TwinPrimes.OddtwinTernaryPeelingFirst : (by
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
    let p1 := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
    let peeled := fun (n : ℕ) (m : Multiset ℕ) =>
      if ∃ i : ↥(labels m), wt n m i < 61/200 then
        let T := ∑ S : Finset ↥(labels m),
          let t := ∑ a ∈ S, wt n m a
          if 0<t ∧ t≤79/200 then (-1:ℝ)^S.card else 0
        6*p1 m - (1-(-1:ℝ)^m.card)*(3+T)
      else 0
    (∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ), 0 < δ → (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) → (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) → (∀ t ∈ I, |f t| ≤ 1) → (∀ t ∈ J, |g t| ≤ 1) → (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi → 0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) → vanish (fun κ n slope h => dir κ n slope h (Z n I f) (Z n J g))) →
    vanish (fun κ n s h => emp κ n s h (peeled n) (Z n (Set.Ioc 0 (17/50)) id))) := by
  classical
  intro F _ _ _ q sing enc good labels wt Z y typ emp vanish model dir p1 peeled _
  have hdir : DswCubicOT.Char3ClosureAssembly.VanishesUniformly (F := F) (fun κ n slope h =>
      DswCubicOT.RoughDiscrepancy.directedRoughDiscrepancy F κ n slope h
        (DswCubicOT.RoughDiscrepancy.tagWeight n .minDeleted1a)
        (DswCubicOT.Char3ConcreteUnsigned.ZRawType n (Set.Ioc 0 (17 / 50)) id)) := by
    have h1 := (Conjectures.Goldbach.DswCubic.MinPrimeBridge.char3_min_prime_deletion_proof F).1
      (1 / 100) (by norm_num) (fun u hu0 hu1 => by
        dsimp only [DswCubicOT.Certs.Char3.d₁]
        constructor <;> [exact hu0; constructor <;> [linarith; constructor <;> linarith]])
    intro ε hε
    obtain ⟨k, hk, H⟩ := h1 ε hε
    refine ⟨k, hk, fun κ hκ0 hκle => ?_⟩
    filter_upwards [H κ hκ0 hκle] with n hn slope h hh
    have hval := hn slope h hh
    simpa [DswCubicOT.RoughDiscrepancy.tagDDir, DswCubicOT.RoughDiscrepancy.tagWeight,
      DswCubicOT.Char3ConcreteUnsigned.char3ZL1aType_eq_ZRawType] using hval
  have hmod := vanishes_model_prod_minDeleted1a F
  intro ε hε
  obtain ⟨k₁, hk₁, H₁⟩ := hdir (ε / 2) (by linarith)
  obtain ⟨k₂, hk₂, H₂⟩ := hmod (ε / 2) (by linarith)
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H₁ κ hκ0 (hκle.trans (min_le_left _ _)),
    H₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hn₁ hn₂ s h hh
  have hh' : h ∈ DswCubicOT.admissibleShift F n s := hh
  have h1 := hn₁ s h hh'
  have h2 := hn₂ s h hh'
  have hbound :
      |DswCubicOT.RoughDiscrepancy.empiricalPairMeasure F κ n s h
          (DswCubicOT.RoughDiscrepancy.tagWeight n .minDeleted1a)
          (DswCubicOT.Char3ConcreteUnsigned.ZRawType n (Set.Ioc 0 (17 / 50)) id)| ≤ ε := by
    have hsplit :
        DswCubicOT.RoughDiscrepancy.empiricalPairMeasure F κ n s h
          (DswCubicOT.RoughDiscrepancy.tagWeight n .minDeleted1a)
          (DswCubicOT.Char3ConcreteUnsigned.ZRawType n (Set.Ioc 0 (17 / 50)) id) =
        DswCubicOT.RoughDiscrepancy.directedRoughDiscrepancy F κ n s h
          (DswCubicOT.RoughDiscrepancy.tagWeight n .minDeleted1a)
          (DswCubicOT.Char3ConcreteUnsigned.ZRawType n (Set.Ioc 0 (17 / 50)) id) +
        DswCubicOT.RoughDiscrepancy.modelMeasure κ n (DswCubicOT.RoughDiscrepancy.tagWeight n .minDeleted1a) *
          DswCubicOT.RoughDiscrepancy.modelMeasure κ n
            (DswCubicOT.Char3ConcreteUnsigned.ZRawType n (Set.Ioc 0 (17 / 50)) id) := by
      unfold DswCubicOT.RoughDiscrepancy.directedRoughDiscrepancy
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  have hpeel_fn : peeled n = DswCubicOT.RoughDiscrepancy.tagWeight n .minDeleted1a := by
    funext m
    exact peeled_eq_minDeleted1a n m
  have hZ_fn : Z n (Set.Ioc 0 (17 / 50)) id =
      DswCubicOT.Char3ConcreteUnsigned.ZRawType n (Set.Ioc 0 (17 / 50)) id := by
    funext m
    dsimp only [Z, labels, wt]
    unfold DswCubicOT.Char3ConcreteUnsigned.ZRawType DswCubicOT.Char3ClosureAssembly.ZRaw
      DswCubicOT.Mark.mass DswCubicOT.Mark.mobiusSign DswCubicOT.RoughDiscrepancy.partWeight
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> first | rfl | contradiction
  have hemp_eq : emp κ n s h (peeled n) (Z n (Set.Ioc 0 (17 / 50)) id) =
      DswCubicOT.RoughDiscrepancy.empiricalPairMeasure F κ n s h
        (DswCubicOT.RoughDiscrepancy.tagWeight n .minDeleted1a)
        (DswCubicOT.Char3ConcreteUnsigned.ZRawType n (Set.Ioc 0 (17 / 50)) id) := by
    rw [hpeel_fn, hZ_fn]
    exact emp_eq_empiricalPairMeasure F κ n s h _ _
  rw [hemp_eq]
  exact hbound
