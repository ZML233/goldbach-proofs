import Mathlib

theorem Conjectures.Goldbach.Hpx24sCutDisjoint : (by
  classical
  exact
    ∀ (X : Finset ℕ) (w : Finset ℕ → ℚ),
      let f := fun T : Finset ℕ => ∑ A ∈ X.powerset.filter (fun A => Disjoint A T), w A
      ∀ S ⊆ X, (∑ T ∈ S.powerset, (-1 : ℚ) ^ (S \ T).card * f (X \ T)) = w S) := by
  classical
  intro X w
  let f : Finset ℕ → ℚ := fun T =>
    ∑ A ∈ X.powerset.filter (fun A => Disjoint A T), w A
  change ∀ S ⊆ X,
    (∑ T ∈ S.powerset, (-1 : ℚ) ^ (S \ T).card * f (X \ T)) = w S
  intro S hSX
  have hf_T : ∀ T ∈ S.powerset,
      f (X \ T) = ∑ A ∈ S.powerset.filter (fun A => A ⊆ T), w A := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    dsimp only [f]
    have hfilt : X.powerset.filter (fun A => Disjoint A (X \ T)) =
        S.powerset.filter (fun A => A ⊆ T) := by
      apply Finset.ext
      intro A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hAX, hdisj⟩
        have hAT : A ⊆ T := by
          intro x hxA
          by_contra hxT
          have hxX : x ∈ X := hAX hxA
          exact (Finset.disjoint_left.mp hdisj hxA)
            (Finset.mem_sdiff.mpr ⟨hxX, hxT⟩)
        exact ⟨fun x hx => hTS (hAT hx), hAT⟩
      · rintro ⟨hAS, hAT⟩
        refine ⟨fun x hx => hSX (hAS hx), ?_⟩
        rw [Finset.disjoint_left]
        intro x hxA hxDiff
        exact (Finset.mem_sdiff.mp hxDiff).2 (hAT hxA)
    rw [hfilt]
  have hU_sum : ∀ U : Finset ℕ,
      (∑ B ∈ U.powerset, (-1 : ℚ) ^ (U \ B).card) = if U = ∅ then 1 else 0 := by
    intro U
    by_cases hU : U = ∅
    · subst U
      simp
    · obtain ⟨x, hxU⟩ := Finset.nonempty_iff_ne_empty.mpr hU
      let V : Finset ℕ := U.erase x
      have hxV : x ∉ V := Finset.notMem_erase x U
      have hUins : U = insert x V := (Finset.insert_erase hxU).symm
      rw [hUins, if_neg (by simp)]
      rw [Finset.sum_powerset_insert hxV]
      have hset1 : ∀ B ∈ V.powerset,
          insert x V \ B = insert x (V \ B) := by
        intro B hB
        have hxnotB : x ∉ B := fun hxB => hxV (Finset.mem_powerset.mp hB hxB)
        ext y
        by_cases hyx : y = x
        · subst y
          simp [Finset.mem_sdiff, hxnotB]
        · simp [Finset.mem_sdiff, Finset.mem_insert, hyx]
      have hset2 : ∀ B ∈ V.powerset,
          insert x V \ insert x B = V \ B := by
        intro B hB
        ext y
        by_cases hyx : y = x
        · subst y
          simp [Finset.mem_sdiff, hxV]
        · simp [Finset.mem_sdiff, Finset.mem_insert, hyx]
      have hterm1 : ∀ B ∈ V.powerset,
          (-1 : ℚ) ^ (insert x V \ B).card = - ((-1 : ℚ) ^ (V \ B).card) := by
        intro B hB
        have hnotmem : x ∉ V \ B := fun hx => hxV (Finset.mem_sdiff.mp hx).1
        calc
          (-1 : ℚ) ^ (insert x V \ B).card
              = (-1 : ℚ) ^ (insert x (V \ B)).card := by rw [hset1 B hB]
          _ = (-1 : ℚ) ^ ((V \ B).card + 1) := by
                rw [Finset.card_insert_of_notMem hnotmem]
          _ = - ((-1 : ℚ) ^ (V \ B).card) := by
                rw [pow_succ]
                ring
      have hterm2 : ∀ B ∈ V.powerset,
          (-1 : ℚ) ^ (insert x V \ insert x B).card = (-1 : ℚ) ^ (V \ B).card := by
        intro B hB
        rw [hset2 B hB]
      rw [Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm2]
      rw [Finset.sum_neg_distrib]
      ring
  have hG : ∀ A ∈ S.powerset,
      (∑ T ∈ S.powerset.filter (fun T => A ⊆ T), (-1 : ℚ) ^ (S \ T).card) =
        if A = S then 1 else 0 := by
    intro A hA
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    let U : Finset ℕ := S \ A
    have hU_eq_empty : U = ∅ ↔ A = S := by
      constructor
      · intro hU
        apply Finset.Subset.antisymm hAS
        intro x hxS
        by_contra hxA
        have hxU : x ∈ U := by
          dsimp only [U]
          exact Finset.mem_sdiff.mpr ⟨hxS, hxA⟩
        rw [hU] at hxU
        exact Finset.notMem_empty x hxU
      · intro hAeq
        subst A
        simp [U]
    have hsum_bij : (∑ T ∈ S.powerset.filter (fun T => A ⊆ T),
          (-1 : ℚ) ^ (S \ T).card)
        = ∑ B ∈ U.powerset, (-1 : ℚ) ^ (U \ B).card := by
      refine Finset.sum_bij (fun T hT => T \ A) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter] at hT
        obtain ⟨hTpow, hAT⟩ := hT
        rw [Finset.mem_powerset] at hTpow ⊢
        intro y hy
        rw [Finset.mem_sdiff] at hy
        dsimp only [U]
        exact Finset.mem_sdiff.mpr ⟨hTpow hy.1, hy.2⟩
      · intro T1 hT1 T2 hT2 heq
        rw [Finset.mem_filter] at hT1 hT2
        have h1 : A ∪ (T1 \ A) = T1 := Finset.union_sdiff_of_subset hT1.2
        have h2 : A ∪ (T2 \ A) = T2 := Finset.union_sdiff_of_subset hT2.2
        calc
          T1 = A ∪ (T1 \ A) := h1.symm
          _ = A ∪ (T2 \ A) := by rw [heq]
          _ = T2 := h2
      · intro B hB
        have hBsub : B ⊆ S \ A := by
          dsimp only [U] at hB
          exact Finset.mem_powerset.mp hB
        refine ⟨A ∪ B, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · intro x hx
            rw [Finset.mem_union] at hx
            rcases hx with hxA | hxB
            · exact hAS hxA
            · exact (Finset.mem_sdiff.mp (hBsub hxB)).1
          · exact Finset.subset_union_left
        · ext x
          constructor
          · intro hx
            rw [Finset.mem_sdiff, Finset.mem_union] at hx
            rcases hx.1 with hxA | hxB
            · exact absurd hxA hx.2
            · exact hxB
          · intro hxB
            have hxU : x ∈ S \ A := hBsub hxB
            have hxA : x ∉ A := (Finset.mem_sdiff.mp hxU).2
            rw [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨Or.inr hxB, hxA⟩
      · intro T hT
        rw [Finset.mem_filter] at hT
        obtain ⟨hTpow, hAT⟩ := hT
        have hTS : T ⊆ S := Finset.mem_powerset.mp hTpow
        have hdiff : S \ T = U \ (T \ A) := by
          dsimp only [U]
          ext x
          constructor
          · intro hx
            obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, ?_⟩, ?_⟩
            · intro hxA
              exact hxT (hAT hxA)
            · intro hxTA
              exact hxT (Finset.mem_sdiff.mp hxTA).1
          · intro hx
            obtain ⟨hxSA, hxnotTA⟩ := Finset.mem_sdiff.mp hx
            obtain ⟨hxS, hxA⟩ := Finset.mem_sdiff.mp hxSA
            refine Finset.mem_sdiff.mpr ⟨hxS, ?_⟩
            intro hxT
            exact hxnotTA (Finset.mem_sdiff.mpr ⟨hxT, hxA⟩)
        rw [hdiff]
    rw [hsum_bij, hU_sum]
    by_cases hAeq : A = S
    · have hUeq : U = ∅ := hU_eq_empty.mpr hAeq
      simp [hAeq, hUeq]
    · have hUne : ¬ U = ∅ := fun hU => hAeq (hU_eq_empty.mp hU)
      simp [hAeq, hUne]
  calc
    (∑ T ∈ S.powerset, (-1 : ℚ) ^ (S \ T).card * f (X \ T))
        = ∑ T ∈ S.powerset, (-1 : ℚ) ^ (S \ T).card *
            (∑ A ∈ S.powerset.filter (fun A => A ⊆ T), w A) := by
              apply Finset.sum_congr rfl
              intro T hT
              rw [hf_T T hT]
    _ = ∑ T ∈ S.powerset,
          ∑ A ∈ S.powerset.filter (fun A => A ⊆ T),
            (-1 : ℚ) ^ (S \ T).card * w A := by
              apply Finset.sum_congr rfl
              intro T hT
              rw [Finset.mul_sum]
    _ = ∑ T ∈ S.powerset, ∑ A ∈ S.powerset,
          (if A ⊆ T then (-1 : ℚ) ^ (S \ T).card * w A else 0) := by
              apply Finset.sum_congr rfl
              intro T hT
              rw [Finset.sum_filter]
    _ = ∑ A ∈ S.powerset, ∑ T ∈ S.powerset,
          (if A ⊆ T then (-1 : ℚ) ^ (S \ T).card * w A else 0) :=
            Finset.sum_comm
    _ = ∑ A ∈ S.powerset, w A *
          (∑ T ∈ S.powerset.filter (fun T => A ⊆ T), (-1 : ℚ) ^ (S \ T).card) := by
              apply Finset.sum_congr rfl
              intro A hA
              conv_rhs => rw [Finset.sum_filter, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro T hT
              by_cases hAT : A ⊆ T
              · simp [hAT]
                ring
              · simp [hAT]
    _ = ∑ A ∈ S.powerset, w A * (if A = S then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro A hA
              rw [hG A hA]
    _ = w S := by
              have hSmem : S ∈ S.powerset := Finset.mem_powerset.mpr (fun x hx => hx)
              rw [Finset.sum_eq_single S]
              · simp
              · intro A hA hAS
                simp [hAS]
              · intro hnot
                exact (hnot hSmem).elim

