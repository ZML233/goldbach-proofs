import Mathlib

private noncomputable def truncZ (t : ℝ) : ℤ :=
  if 0 ≤ t then ⌊t⌋ else -⌊-t⌋

private lemma truncZ_neg (t : ℝ) : truncZ (-t) = -truncZ t := by
  by_cases h0 : t = 0
  · subst h0
    simp [truncZ]
  · rcases le_or_gt 0 t with h | h
    · have hgt : 0 < t := lt_of_le_of_ne h (Ne.symm h0)
      have hn : ¬ (0 ≤ -t) := by linarith
      unfold truncZ
      rw [if_pos h, if_neg hn]
      ring
    · have hn : ¬ (0 ≤ t) := by linarith
      have hneg : 0 ≤ -t := by linarith
      unfold truncZ
      rw [if_neg hn, if_pos hneg]
      ring

private lemma truncZ_intCast (k : ℤ) : truncZ (k : ℝ) = k := by
  by_cases hk : 0 ≤ k
  · have hkr : 0 ≤ (k : ℝ) := by exact_mod_cast hk
    unfold truncZ
    rw [if_pos hkr, Int.floor_intCast]
  · have hklt : k < 0 := lt_of_not_ge hk
    have hkr : ¬ (0 ≤ (k : ℝ)) := by exact_mod_cast (not_le.mpr hklt)
    have hcast : -((k : ℝ)) = ((-k : ℤ) : ℝ) := by push_cast; ring
    unfold truncZ
    rw [if_neg hkr, hcast, Int.floor_intCast]
    omega

private lemma floor_sub_le {D : ℤ} {a b : ℝ} (h : a - b ≤ (D : ℝ)) :
    ⌊a⌋ - ⌊b⌋ ≤ D := by
  have h1 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  have h2 : b < (⌊b⌋ : ℝ) + 1 := Int.lt_floor_add_one b
  have h3 : ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) < ((D + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h4 : ⌊a⌋ - ⌊b⌋ < D + 1 := by exact_mod_cast h3
  omega

private lemma truncZ_sub_le {D : ℤ} (hD : 0 ≤ D) {x y : ℝ} (h : x - y ≤ (D : ℝ)) :
    truncZ x - truncZ y ≤ D := by
  unfold truncZ
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [if_pos hx, if_pos hy]
      exact floor_sub_le h
    · rw [if_pos hx, if_neg hy]
      have hfx : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
      have hfy : (⌊-y⌋ : ℝ) ≤ -y := Int.floor_le (-y)
      have hsum : ((⌊x⌋ + ⌊-y⌋ : ℤ) : ℝ) ≤ (D : ℝ) := by
        push_cast
        linarith
      have hle : ⌊x⌋ + ⌊-y⌋ ≤ D := by exact_mod_cast hsum
      linarith
  · by_cases hy : 0 ≤ y
    · rw [if_neg hx, if_pos hy]
      have h1 : -⌊-x⌋ ≤ 0 := by
        have : 0 ≤ ⌊-x⌋ := Int.floor_nonneg.mpr (by linarith)
        omega
      have h2 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy
      omega
    · rw [if_neg hx, if_neg hy]
      have h' : (-y) - (-x) ≤ (D : ℝ) := by linarith
      have hfl := floor_sub_le (a := -y) (b := -x) (D := D) h'
      linarith

theorem Conjectures.Goldbach.Hpz78aExtend : (by
  classical
  exact
    ∀ (n : ℕ) (s : Fin n → Fin n) (d : Fin n → Fin n → ℕ),
      Function.Involutive s →
      (∀ i, d i i = 0) → (∀ i j, d i j = d j i) →
      (∀ i j k, d i k ≤ d i j + d j k) → (∀ i j, d (s i) (s j) = d i j) →
      ∀ (A : Finset (Fin n)) (x : Fin n → ℤ),
        (∀ i ∈ A, s i ∈ A ∧ x (s i) = -x i) →
        (∀ i ∈ A, ∀ j ∈ A, |x i - x j| ≤ (d i j : ℤ)) →
        ∃ y : Fin n → ℤ, (∀ i ∈ A, y i = x i) ∧
          (∀ i, y (s i) = -y i) ∧ ∀ i j, |y i - y j| ≤ (d i j : ℤ)) := by
  classical
  intro n s d hs hdiag hsym htri hiso A x hAanti hAlip
  by_cases hA : A.Nonempty
  · let hne : ∀ a : Fin n, (A.image (fun c => x c + (d a c : ℤ))).Nonempty := fun a => by
      obtain ⟨c, hc⟩ := hA
      exact ⟨_, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
    let F : Fin n → ℤ := fun a =>
      (A.image (fun c => x c + (d a c : ℤ))).min' (hne a)
    have hF_le : ∀ (a c : Fin n), c ∈ A → F a ≤ x c + (d a c : ℤ) := by
      intro a c hc
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
    have hF_int : ∀ c ∈ A, F c = x c := by
      intro c hc
      apply le_antisymm
      · have h1 := hF_le c c hc
        simp only [hdiag c, Nat.cast_zero, add_zero] at h1
        exact h1
      · have hmem : F c ∈ A.image (fun b => x b + (d c b : ℤ)) :=
          Finset.min'_mem _ _
        obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hmem
        have hlip := hAlip c hc b hb
        have hle : x c ≤ x b + (d c b : ℤ) := by
          have h2 := (abs_le.mp hlip).2
          linarith
        calc x c ≤ x b + (d c b : ℤ) := hle
          _ = F c := hbeq
    have hF_lip : ∀ a b : Fin n, |F a - F b| ≤ (d a b : ℤ) := by
      intro a b
      have hmem : F b ∈ A.image (fun c => x c + (d b c : ℤ)) :=
        Finset.min'_mem _ _
      obtain ⟨c0, hc0, hc0eq⟩ := Finset.mem_image.mp hmem
      have hstep : F a ≤ F b + (d a b : ℤ) := by
        have h1 := hF_le a c0 hc0
        have h2 := htri a b c0
        have h2z : (d a c0 : ℤ) ≤ (d a b : ℤ) + (d b c0 : ℤ) := by exact_mod_cast h2
        linarith [hc0eq]
      have hstep2 : F b ≤ F a + (d a b : ℤ) := by
        have hmem2 : F a ∈ A.image (fun c => x c + (d a c : ℤ)) :=
          Finset.min'_mem _ _
        obtain ⟨c1, hc1, hc1eq⟩ := Finset.mem_image.mp hmem2
        have h2 : F b ≤ x c1 + (d b c1 : ℤ) := hF_le b c1 hc1
        have h3 : (d b c1 : ℕ) ≤ d b a + d a c1 := htri b a c1
        have h4 : d b a = d a b := hsym b a
        rw [h4] at h3
        have h3z : (d b c1 : ℤ) ≤ (d a b : ℤ) + (d a c1 : ℤ) := by exact_mod_cast h3
        linarith [hc1eq]
      rw [abs_le]
      constructor <;> linarith
    let ystar : Fin n → ℝ := fun a =>
      (((F a : ℤ) : ℝ) - ((F (s a) : ℤ) : ℝ)) / 2
    have hstar_anti : ∀ a, ystar (s a) = -ystar a := by
      intro a
      dsimp only [ystar]
      rw [hs a]
      ring
    have hstar_int : ∀ c ∈ A, ystar c = ((x c : ℤ) : ℝ) := by
      intro c hc
      have hsc : s c ∈ A := (hAanti c hc).1
      have hxsc : x (s c) = -x c := (hAanti c hc).2
      dsimp only [ystar]
      rw [hF_int c hc, hF_int (s c) hsc, hxsc]
      push_cast
      ring
    have hstar_lip : ∀ a b : Fin n, |ystar a - ystar b| ≤ ((d a b : ℤ) : ℝ) := by
      intro a b
      have hdab : (0 : ℤ) ≤ (d a b : ℤ) := Int.natCast_nonneg _
      have hFa := hF_lip a b
      have hFb := hF_lip (s b) (s a)
      have his : d (s b) (s a) = d a b := by
        rw [hiso b a, hsym b a]
      rw [his] at hFb
      have h1 : ((F a : ℤ) : ℝ) - ((F b : ℤ) : ℝ) ≤ (((d a b : ℤ)) : ℝ) := by
        exact_mod_cast (abs_le.mp hFa).2
      have h2 : ((F (s b) : ℤ) : ℝ) - ((F (s a) : ℤ) : ℝ) ≤ (((d a b : ℤ)) : ℝ) := by
        exact_mod_cast (abs_le.mp hFb).2
      have h3 : ((F b : ℤ) : ℝ) - ((F a : ℤ) : ℝ) ≤ (((d a b : ℤ)) : ℝ) := by
        have h := (abs_le.mp hFa).1
        have h' : F b - F a ≤ (d a b : ℤ) := by linarith
        exact_mod_cast h'
      have h4 : ((F (s a) : ℤ) : ℝ) - ((F (s b) : ℤ) : ℝ) ≤ (((d a b : ℤ)) : ℝ) := by
        have h := (abs_le.mp hFb).1
        have h' : F (s a) - F (s b) ≤ (d a b : ℤ) := by linarith
        exact_mod_cast h'
      rw [abs_le]
      constructor
      · dsimp only [ystar]; linarith
      · dsimp only [ystar]; linarith
    let y : Fin n → ℤ := fun a => truncZ (ystar a)
    refine ⟨y, ?_, ?_, ?_⟩
    · intro c hc
      dsimp only [y]
      rw [hstar_int c hc, truncZ_intCast]
    · intro a
      dsimp only [y]
      rw [hstar_anti a, truncZ_neg]
    · intro a b
      have hlip := hstar_lip a b
      have hD : (0 : ℤ) ≤ (d a b : ℤ) := Int.natCast_nonneg _
      have hab1 := (abs_le.mp hlip).1
      have hab2 := (abs_le.mp hlip).2
      have hxy : ystar a - ystar b ≤ ((d a b : ℤ) : ℝ) := by linarith
      have hyx : ystar b - ystar a ≤ ((d a b : ℤ) : ℝ) := by linarith
      have h1 : y a - y b ≤ (d a b : ℤ) :=
        truncZ_sub_le hD hxy
      have h2 : y b - y a ≤ (d a b : ℤ) :=
        truncZ_sub_le hD hyx
      rw [abs_le]
      constructor <;> linarith
  · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro i hi
      rw [hempty] at hi
      exact absurd hi (Finset.notMem_empty i)
    · intro i
      simp
    · intro i j
      rw [sub_zero, abs_zero]
      exact Int.natCast_nonneg _
