import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz43sEnds : (by
  classical
  exact
    ∀ (n : ℕ) (p q : ℕ → ℚ),
      let T := Finset.range (n+1)
      (∀ i ∈ T, 0 ≤ p i ∧ 0 ≤ q i) →
      let W := fun a b : Bool =>
        ∑ S ∈ T.powerset.filter (fun S =>
          (∀ i ∈ S, i+1 ∉ S) ∧ decide (0 ∈ S) = a ∧ decide (n ∈ S) = b),
          (∏ i ∈ S, p i) * ∏ j ∈ T \ S, q j
      W false false * W true true - W false true * W true false =
        (-1 : ℚ)^n * ∏ i ∈ T, (p i * q i)) := by
  classical
  intro n p q T _ W
  let F : ℕ → Bool → Bool → Finset (Finset ℕ) := fun m a b =>
    (Finset.range (m + 1)).powerset.filter (fun S =>
      (∀ i ∈ S, i + 1 ∉ S) ∧ (0 ∈ S ↔ a = true) ∧ (m ∈ S ↔ b = true))
  let G : ℕ → Bool → Bool → ℚ := fun m a b =>
    ∑ S ∈ F m a b, (∏ i ∈ S, p i) * ∏ j ∈ Finset.range (m + 1) \ S, q j
  have hWG : ∀ a b : Bool, W a b = G n a b := by
    intro a b
    dsimp only [W, G, F, T]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset]
    cases a <;> cases b <;> simp
  have hstep_false : ∀ (m : ℕ) (a : Bool),
      G (m + 1) a false = q (m + 1) * (G m a false + G m a true) := by
    intro m a
    dsimp only [G]
    have hdisj : Disjoint (F m a false) (F m a true) := by
      refine Finset.disjoint_left.mpr ?_
      intro S h1 h2
      simp only [F, Finset.mem_filter] at h1 h2
      have hff : m ∉ S := by simpa using h1.2.2.2
      have htt : m ∈ S := by simpa using h2.2.2.2
      exact hff htt
    have hunion : F (m + 1) a false = F m a false ∪ F m a true := by
      ext S
      simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hSsub, hno, h0, hnotm1⟩
        have hnot : m + 1 ∉ S := by simpa using hnotm1
        have hSsub' : S ⊆ Finset.range (m + 1) := by
          intro x hx
          have hlt := Finset.mem_range.mp (hSsub hx)
          have hne : x ≠ m + 1 := fun heq => hnot (heq ▸ hx)
          exact Finset.mem_range.mpr (by omega)
        by_cases hm : m ∈ S
        · exact Or.inr ⟨hSsub', hno, h0, by simp [hm]⟩
        · exact Or.inl ⟨hSsub', hno, h0, by simp [hm]⟩
      · rintro (⟨hSsub, hno, h0, _⟩ | ⟨hSsub, hno, h0, _⟩)
        · have hnot : m + 1 ∉ S := fun hm1 => by
            have := Finset.mem_range.mp (hSsub hm1)
            omega
          refine ⟨hSsub.trans (Finset.range_mono (by omega)), hno, h0, by simp [hnot]⟩
        · have hnot : m + 1 ∉ S := fun hm1 => by
            have := Finset.mem_range.mp (hSsub hm1)
            omega
          refine ⟨hSsub.trans (Finset.range_mono (by omega)), hno, h0, by simp [hnot]⟩
    rw [hunion, Finset.sum_union hdisj, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hterm : ∀ b : Bool,
        (∑ S ∈ F m a b, (∏ i ∈ S, p i) * ∏ j ∈ Finset.range (m + 2) \ S, q j) =
          ∑ S ∈ F m a b, q (m + 1) * ((∏ i ∈ S, p i) * ∏ j ∈ Finset.range (m + 1) \ S, q j) := by
      intro b
      refine Finset.sum_congr rfl ?_
      intro S hS
      simp only [F, Finset.mem_filter, Finset.mem_powerset] at hS
      have hnotS : m + 1 ∉ S := fun hm1 => by
        have := Finset.mem_range.mp (hS.1 hm1)
        omega
      have hsdiff : Finset.range (m + 2) \ S = insert (m + 1) (Finset.range (m + 1) \ S) := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_range]
        constructor
        · rintro ⟨hj, hjS⟩
          by_cases hjm : j = m + 1
          · exact Or.inl hjm
          · exact Or.inr ⟨by omega, hjS⟩
        · rintro (rfl | ⟨hj, hjS⟩)
          · exact ⟨by omega, hnotS⟩
          · exact ⟨by omega, hjS⟩
      have hnotrest : m + 1 ∉ Finset.range (m + 1) \ S := by
        simp only [Finset.mem_sdiff, Finset.mem_range]
        omega
      rw [hsdiff, Finset.prod_insert hnotrest]
      ring
    rw [hterm false, hterm true]
  have hstep_true : ∀ (m : ℕ) (a : Bool),
      G (m + 1) a true = p (m + 1) * G m a false := by
    intro m a
    dsimp only [G]
    have himg : F (m + 1) a true = (F m a false).image (insert (m + 1)) := by
      ext S
      simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hSsub, hno, h0, hm1⟩
        have hm1in : m + 1 ∈ S := by simpa using hm1
        refine ⟨S.erase (m + 1), ⟨?_, ?_, ?_, ?_⟩, Finset.insert_erase hm1in⟩
        · intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
          have hlt := Finset.mem_range.mp (hSsub hxS)
          exact Finset.mem_range.mpr (by omega)
        · intro i hi hi1
          exact hno i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hi1)
        · have h0ne : (0 : ℕ) ≠ m + 1 := by omega
          simpa [Finset.mem_erase, h0ne] using h0
        · have hmn : m ∉ S := fun hmS => hno m hmS hm1in
          simp [Finset.mem_erase, hmn]
      · rintro ⟨R, ⟨hRsub, hno, h0, hnotm⟩, rfl⟩
        have hmnot : m ∉ R := by simpa using hnotm
        have hm1not : m + 1 ∉ R := fun hm1 => by
          have := Finset.mem_range.mp (hRsub hm1)
          omega
        refine ⟨?_, ?_, ?_, by simp⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxR
          · exact Finset.mem_range.mpr (by omega)
          · have hlt := Finset.mem_range.mp (hRsub hxR)
            exact Finset.mem_range.mpr (by omega)
        · intro i hi hi1
          rcases Finset.mem_insert.mp hi with him1 | hiR
          · rcases Finset.mem_insert.mp hi1 with heq | hi1R
            · omega
            · have hlt := Finset.mem_range.mp (hRsub hi1R)
              omega
          · rcases Finset.mem_insert.mp hi1 with heq | hi1R
            · have him : i = m := by omega
              exact hmnot (him ▸ hiR)
            · exact hno i hiR hi1R
        · have h0ne : (0 : ℕ) ≠ m + 1 := by omega
          simpa [Finset.mem_insert, h0ne] using h0
    have hinj : ∀ R₁ ∈ F m a false, ∀ R₂ ∈ F m a false,
        insert (m + 1) R₁ = insert (m + 1) R₂ → R₁ = R₂ := by
      intro R₁ hR₁ R₂ hR₂ heq
      simp only [F, Finset.mem_filter, Finset.mem_powerset] at hR₁ hR₂
      have h1 : m + 1 ∉ R₁ := fun hm => by
        have := Finset.mem_range.mp (hR₁.1 hm)
        omega
      have h2 : m + 1 ∉ R₂ := fun hm => by
        have := Finset.mem_range.mp (hR₂.1 hm)
        omega
      have := congrArg (fun U => U.erase (m + 1)) heq
      simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [himg, Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro R hR
    simp only [F, Finset.mem_filter, Finset.mem_powerset] at hR
    have hm1not : m + 1 ∉ R := fun hm => by
      have := Finset.mem_range.mp (hR.1 hm)
      omega
    have hsdiff : Finset.range (m + 2) \ insert (m + 1) R = Finset.range (m + 1) \ R := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨hj, hnot⟩
        have hjne : j ≠ m + 1 := fun h => hnot (Or.inl h)
        have hjR : j ∉ R := fun h => hnot (Or.inr h)
        exact ⟨by omega, hjR⟩
      · rintro ⟨hj, hjR⟩
        refine ⟨by omega, ?_⟩
        rintro (rfl | hjR')
        · omega
        · exact hjR hjR'
    rw [Finset.prod_insert hm1not, hsdiff]
    ring
  have hmain : ∀ m : ℕ,
      G m false false * G m true true - G m false true * G m true false =
        (-1 : ℚ) ^ m * ∏ i ∈ Finset.range (m + 1), (p i * q i) := by
    intro m
    induction m with
    | zero =>
      have h00 : F 0 false false = {∅} := by
        ext S
        simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, _, h0, _⟩
          have h0n : 0 ∉ S := by simpa using h0
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          have hlt := Finset.mem_range.mp (hsub hx)
          have hx0 : x = 0 := by omega
          exact h0n (hx0 ▸ hx)
        · rintro rfl
          simp
      have h11 : F 0 true true = {{0}} := by
        ext S
        simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, _, h0, _⟩
          have h0in : 0 ∈ S := by simpa using h0
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            have hlt := Finset.mem_range.mp (hsub hx)
            omega
          · rintro rfl
            exact h0in
        · rintro rfl
          simp
      have h01 : F 0 false true = ∅ := by
        ext S
        simp only [F, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, h0, h1⟩
        have h0n : 0 ∉ S := by simpa using h0
        have h0y : 0 ∈ S := by simpa using h1
        exact h0n h0y
      have h10 : F 0 true false = ∅ := by
        ext S
        simp only [F, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, h0, h1⟩
        have h0y : 0 ∈ S := by simpa using h0
        have h0n : 0 ∉ S := by simpa using h1
        exact h0n h0y
      dsimp only [G]
      rw [h00, h11, h01, h10]
      simp [Finset.range_one]
      ring
    | succ m ih =>
      rw [hstep_false m false, hstep_true m true, hstep_true m false, hstep_false m true]
      have hcalc :
          q (m + 1) * (G m false false + G m false true) * (p (m + 1) * G m true false) -
            p (m + 1) * G m false false * (q (m + 1) * (G m true false + G m true true)) =
            -(p (m + 1) * q (m + 1)) *
              (G m false false * G m true true - G m false true * G m true false) := by
        ring
      rw [hcalc, ih, pow_succ]
      rw [Finset.prod_range_succ (fun i => p i * q i) (m + 1)]
      ring
  rw [hWG false false, hWG true true, hWG false true, hWG true false]
  exact hmain n
