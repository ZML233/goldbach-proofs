import Mathlib

private lemma finite_prime_pow_le (M : ℝ) :
    Set.Finite {q : Nat.Primes × ℕ+ | (q.2.val : ℝ) * Real.log (q.1.val : ℝ) ≤ M} := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : {q : Nat.Primes × ℕ+ | (q.2.val : ℝ) * Real.log (q.1.val : ℝ) ≤ M} ⊆
      {p : Nat.Primes | p.val ≤ Nat.floor (Real.exp (max M 0))} ×ˢ
      {k : ℕ+ | k.val ≤ Nat.floor (max M 0 / Real.log 2)} := by
    rintro ⟨p, k⟩ hle
    have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := Nat.cast_le.mpr p.prop.two_le
    have hlogp : Real.log 2 ≤ Real.log (p.val : ℝ) := Real.log_le_log (by norm_num) hp2
    have hlogp_pos : 0 < Real.log (p.val : ℝ) := lt_of_lt_of_le hlog2 hlogp
    have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := Nat.one_le_cast.mpr k.pos
    constructor
    · change p.val ≤ Nat.floor (Real.exp (max M 0))
      have h1 : Real.log (p.val : ℝ) ≤ max M 0 := by
        have : Real.log (p.val : ℝ) ≤ (k.val : ℝ) * Real.log (p.val : ℝ) :=
          le_mul_of_one_le_left hlogp_pos.le hk1
        exact this.trans (hle.trans (le_max_left M 0))
      have h2 : (p.val : ℝ) ≤ Real.exp (max M 0) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (p.val : ℝ))]
        exact Real.exp_le_exp.mpr h1
      exact Nat.le_floor h2
    · change k.val ≤ Nat.floor (max M 0 / Real.log 2)
      have h1 : (k.val : ℝ) * Real.log 2 ≤ max M 0 := by
        have : (k.val : ℝ) * Real.log 2 ≤ (k.val : ℝ) * Real.log (p.val : ℝ) :=
          mul_le_mul_of_nonneg_left hlogp (by positivity)
        exact this.trans (hle.trans (le_max_left M 0))
      have h2 : (k.val : ℝ) ≤ max M 0 / Real.log 2 := (le_div_iff₀ hlog2).mpr h1
      exact Nat.le_floor h2
  refine Set.Finite.subset (Set.Finite.prod ?_ ?_) hsub
  · exact (Set.finite_le_nat _).preimage Subtype.val_injective.injOn
  · exact (Set.finite_le_nat _).preimage Subtype.val_injective.injOn

private lemma max_sub_zero_lipschitz (x z y : ℝ) :
    |max (|x| - y) 0 - max (|z| - y) 0| ≤ |x - z| := by
  have h1 : abs (|x| - |z|) ≤ |x - z| := abs_abs_sub_abs_le_abs_sub x z
  have h2 : |max (|x| - y) 0 - max (|z| - y) 0| ≤ abs (|x| - |z|) := by
    rw [abs_le]
    rcases le_total (|x| - y) 0 with hx | hx <;> rcases le_total (|z| - y) 0 with hz | hz
    · rw [max_eq_right hx, max_eq_right hz, sub_self]
      constructor <;> linarith [abs_nonneg (|x| - |z|)]
    · rw [max_eq_right hx, max_eq_left hz]
      have : |z| - |x| ≤ abs (|x| - |z|) := by rw [abs_sub_comm]; exact le_abs_self (|z| - |x|)
      constructor <;> linarith [abs_nonneg (|x| - |z|)]
    · rw [max_eq_left hx, max_eq_right hz]
      have : |x| - |z| ≤ abs (|x| - |z|) := le_abs_self _
      constructor <;> linarith [abs_nonneg (|x| - |z|)]
    · rw [max_eq_left hx, max_eq_left hz]
      have hsub : (|x| - y) - (|z| - y) = |x| - |z| := by ring
      rw [hsub]
      exact ⟨neg_abs_le _, le_abs_self _⟩
  exact h2.trans h1

theorem Conjectures.Bsd.ClosureCoarseRamps : (by
  classical
  exact
    ∀ (S : Set Nat.Primes) (A : Nat.Primes × ℕ+ → ℝ) (h : Nat.Primes → ℕ → ℝ)
        (G : ℝ → ℝ) (C : ℝ), 0 ≤ C →
      let l : Nat.Primes → ℝ := fun p => Real.log (p.val : ℝ)
      let y : Nat.Primes × ℕ+ → ℝ := fun q => (q.2.val : ℝ) * l q.1
      let U : Nat.Primes → ℕ → ℝ := fun p j =>
        l p * Real.exp (-((j : ℝ) * l p) / 2) * h p j
      let K : Nat.Primes × ℕ+ → ℝ := fun q =>
        if q.1 ∈ S ∧ q.2.val ≤ 2 then U q.1 q.2.val else 0
      let T : ℝ → ℝ := fun x => ∑' q, A q * max (|x| - y q) 0
      let R : ℝ → ℝ := fun x => ∑' p : S, ∑ j ∈ Finset.Icc (1 : ℕ) 2,
        U p.val j * max (|x| - (j : ℝ) * l p.val) 0
      Summable (fun q => |K q - A q|) →
      (∀ x z, |(T x - G x) - (T z - G z)| ≤ C * (1 + |x - z|)) →
      ∀ x z, |(R x - G x) - (R z - G z)| ≤
        (C + ∑' q, |K q - A q|) * (1 + |x - z|)) := by
  classical
  intro S A h G C hC l y U K T R hsum hTG x z
  have hfin_supp : ∀ (f : Nat.Primes × ℕ+ → ℝ) (u : ℝ),
      (Function.support (fun q => f q * max (|u| - y q) 0)).Finite := by
    intro f u
    refine (finite_prime_pow_le |u|).subset ?_
    intro q hq
    simp only [Function.mem_support, ne_eq] at hq
    change y q ≤ |u|
    by_contra hlt
    push Not at hlt
    have h0 : max (|u| - y q) 0 = 0 := max_eq_right (by linarith)
    exact hq (by rw [h0, mul_zero])
  have hR_eq : ∀ u : ℝ, R u = ∑' q, K q * max (|u| - y q) 0 := by
    intro u
    have hfinK := hfin_supp K u
    let F : Finset (Nat.Primes × ℕ+) := hfinK.toFinset
    have hK_tsum : ∑' q, K q * max (|u| - y q) 0 = ∑ q ∈ F, K q * max (|u| - y q) 0 := by
      refine tsum_eq_sum fun q hq => ?_
      by_contra hne
      exact hq (hfinK.mem_toFinset.mpr hne)
    let P : Finset S := F.biUnion fun q =>
      if hq : q.1 ∈ S then {⟨q.1, hq⟩} else ∅
    have hR_tsum : R u = ∑ p ∈ P, ∑ j ∈ Finset.Icc (1 : ℕ) 2,
        U p.val j * max (|u| - (j : ℝ) * l p.val) 0 := by
      refine tsum_eq_sum fun p hp => ?_
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj2 : j ≤ 2 := (Finset.mem_Icc.mp hj).2
      by_contra hne
      have hqF : (p.val, ⟨j, hj1⟩) ∈ F := by
        rw [hfinK.mem_toFinset]
        simpa [Function.mem_support, K, y, p.prop, hj2] using hne
      have hpP : p ∈ P := by
        simp only [P, Finset.mem_biUnion]
        exact ⟨(p.val, ⟨j, hj1⟩), hqF, by simp [p.prop]⟩
      exact hp hpP
    rw [hK_tsum, hR_tsum]
    let e : S × Finset.Icc (1 : ℕ) 2 → Nat.Primes × ℕ+ :=
      fun pj => (pj.1.val, ⟨pj.2.val, (Finset.mem_Icc.mp pj.2.prop).1⟩)
    have hsum1 : ∑ p ∈ P, ∑ j ∈ Finset.Icc (1 : ℕ) 2, U p.val j * max (|u| - (j : ℝ) * l p.val) 0 =
        ∑ q ∈ P.biUnion (fun p => (Finset.Icc (1 : ℕ) 2).attach.image (fun j => e (p, j))),
          K q * max (|u| - y q) 0 := by
      rw [Finset.sum_biUnion (s := P)]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_image]
        · rw [← Finset.sum_attach (Finset.Icc (1 : ℕ) 2)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj2 : j.val ≤ 2 := (Finset.mem_Icc.mp j.prop).2
          simp [e, K, y, p.prop, hj2]
        · intro j₁ _ j₂ _ heq
          apply Subtype.ext
          have := congr_arg (fun q : Nat.Primes × ℕ+ => q.2.val) heq
          exact this
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        simp only [Finset.mem_image] at hq₁ hq₂
        obtain ⟨j₁, _, rfl⟩ := hq₁
        obtain ⟨j₂, _, heq⟩ := hq₂
        have hp_eq : p₁.val = p₂.val := (congr_arg Prod.fst heq).symm
        exact hne (Subtype.ext hp_eq)
    rw [hsum1]
    refine (Finset.sum_subset_zero_on_sdiff (s₁ := F) ?_ ?_ ?_).symm
    · intro q hq
      have hq_ne : K q * max (|u| - y q) 0 ≠ 0 := hfinK.mem_toFinset.mp hq
      have hK_ne : K q ≠ 0 := left_ne_zero_of_mul hq_ne
      have hcond : q.1 ∈ S ∧ q.2.val ≤ 2 := by
        by_contra hc
        exact hK_ne (if_neg hc)
      simp only [Finset.mem_biUnion, Finset.mem_image]
      refine ⟨⟨q.1, hcond.1⟩, ?_, ⟨q.2.val, Finset.mem_Icc.mpr ⟨q.2.pos, hcond.2⟩⟩,
        Finset.mem_attach _ _, ?_⟩
      · simp only [P, Finset.mem_biUnion]
        exact ⟨q, hq, by simp [hcond.1]⟩
      · rfl
    · intro q hq
      have hnotF : q ∉ F := (Finset.mem_sdiff.mp hq).2
      by_contra hne
      exact hnotF (hfinK.mem_toFinset.mpr hne)
    · intro _ _; rfl
  have hRT : |(R x - R z) - (T x - T z)| ≤ (∑' q, |K q - A q|) * |x - z| := by
    rw [hR_eq x, hR_eq z]
    have hfinKx := hfin_supp K x
    have hfinKz := hfin_supp K z
    have hfinAx := hfin_supp A x
    have hfinAz := hfin_supp A z
    let F : Finset (Nat.Primes × ℕ+) :=
      hfinKx.toFinset ∪ hfinKz.toFinset ∪ hfinAx.toFinset ∪ hfinAz.toFinset
    have htsum_eq : ∀ (f : Nat.Primes × ℕ+ → ℝ) (u : ℝ) (hfin : (Function.support (fun q => f q * max (|u| - y q) 0)).Finite),
        hfin.toFinset ⊆ F →
        (∑' q, f q * max (|u| - y q) 0) = ∑ q ∈ F, f q * max (|u| - y q) 0 := by
      intro f u hfin hsub
      refine tsum_eq_sum fun q hq => ?_
      by_contra hne
      exact hq (hsub (hfin.mem_toFinset.mpr hne))
    have h1 := htsum_eq K x hfinKx (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
    have h2 := htsum_eq K z hfinKz (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
    have h3 := htsum_eq A x hfinAx (Finset.subset_union_right.trans Finset.subset_union_left)
    have h4 := htsum_eq A z hfinAz Finset.subset_union_right
    change |(∑' q, K q * max (|x| - y q) 0) - (∑' q, K q * max (|z| - y q) 0) -
      ((∑' q, A q * max (|x| - y q) 0) - (∑' q, A q * max (|z| - y q) 0))| ≤ _
    rw [h1, h2, h3, h4]
    have hcomb : (∑ q ∈ F, K q * max (|x| - y q) 0) - (∑ q ∈ F, K q * max (|z| - y q) 0) -
        ((∑ q ∈ F, A q * max (|x| - y q) 0) - (∑ q ∈ F, A q * max (|z| - y q) 0)) =
        ∑ q ∈ F, (K q - A q) * (max (|x| - y q) 0 - max (|z| - y q) 0) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hcomb]
    calc |∑ q ∈ F, (K q - A q) * (max (|x| - y q) 0 - max (|z| - y q) 0)|
        ≤ ∑ q ∈ F, |(K q - A q) * (max (|x| - y q) 0 - max (|z| - y q) 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ F, |K q - A q| * |x - z| := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (max_sub_zero_lipschitz x z (y q)) (abs_nonneg _)
      _ = (∑ q ∈ F, |K q - A q|) * |x - z| := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' q, |K q - A q|) * |x - z| :=
          mul_le_mul_of_nonneg_right (hsum.sum_le_tsum F (fun _ _ => abs_nonneg _)) (abs_nonneg _)
  have htsum_nonneg : 0 ≤ ∑' q, |K q - A q| := tsum_nonneg fun _ => abs_nonneg _
  have hsplit : (R x - G x) - (R z - G z) =
      ((T x - G x) - (T z - G z)) + ((R x - R z) - (T x - T z)) := by ring
  rw [hsplit]
  calc |((T x - G x) - (T z - G z)) + ((R x - R z) - (T x - T z))|
      ≤ |(T x - G x) - (T z - G z)| + |(R x - R z) - (T x - T z)| := abs_add_le _ _
    _ ≤ C * (1 + |x - z|) + (∑' q, |K q - A q|) * |x - z| := add_le_add (hTG x z) hRT
    _ ≤ C * (1 + |x - z|) + (∑' q, |K q - A q|) * (1 + |x - z|) := by
        nlinarith [abs_nonneg (x - z)]
    _ = (C + ∑' q, |K q - A q|) * (1 + |x - z|) := by ring
