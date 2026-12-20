import Mathlib

theorem Conjectures.Goldbach.Hpz71aSwitches : (by
  classical
  exact
    ∀ (k h D : ℕ) (f : Fin k → ℕ → ℕ) (p : Fin k → ℕ),
      let n := 2*h+1
      let e := fun (t : Fin k) (i : ℕ) => f t i * f t (i+1)
      (∀ t, (∀ i ≤ n, Nat.Prime (f t i)) ∧ Set.InjOn (f t) (Set.Iic n) ∧
        D < f t 0 ∧ D < f t n ∧ Nat.Prime (p t) ∧ D < p t) →
      Function.Injective p →
      (∀ t, ∀ i < n, D < e t i) →
      (∀ t u, ∀ i < n, ∀ j < n, e t i = e u j → t = u ∧ i = j) →
      let X := fun S : Finset (Fin k) => Finset.univ.biUnion fun t : Fin k =>
        if t ∈ S then insert (p t) ((Finset.range h).image fun i => e t (2*i+1))
        else (Finset.range (h+1)).image fun i => e t (2*i)
      ∀ S, ((X S).filter Nat.Prime).card = S.card ∧
        ∀ d : ℕ, 0 < d → d ≤ D →
          ((X S).filter fun a => d ∣ a).card = ((X ∅).filter fun a => d ∣ a).card) := by
  intro k h D f p n e hyp hpinj hDe heinj X S
  have hn : n = 2*h+1 := rfl
  have he : ∀ t i, e t i = f t i * f t (i+1) := fun _ _ => rfl
  have hnp : ∀ t, ∀ j < n, ¬ (e t j).Prime := by
    intro t j hj
    rw [he]
    have h1 := (hyp t).1 j (by omega)
    have h2 := (hyp t).1 (j+1) (by omega)
    exact Nat.not_prime_mul h1.one_lt.ne' h2.one_lt.ne'
  have hblock : ∀ (S' : Finset (Fin k)) t a, a ∈ (if t ∈ S' then insert (p t) ((Finset.range h).image fun i => e t (2*i+1)) else (Finset.range (h+1)).image fun i => e t (2*i)) → a = p t ∨ ∃ j < n, a = e t j := by
    intro S' t a ha
    split_ifs at ha with htS
    · rcases Finset.mem_insert.mp ha with h1 | h1
      · exact Or.inl h1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        rw [Finset.mem_range] at hi
        exact Or.inr ⟨2*i+1, by omega, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.mem_range] at hi
      exact Or.inr ⟨2*i, by omega, rfl⟩
  refine ⟨?_, ?_⟩
  · have hP : (X S).filter Nat.Prime = S.image p := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨ha, hpa⟩
        obtain ⟨t, _, hat⟩ := Finset.mem_biUnion.mp ha
        rcases hblock S t a hat with h1 | ⟨j, hj, h1⟩
        · refine ⟨t, ?_, h1.symm⟩
          by_contra htS
          rw [if_neg htS] at hat
          obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp hat
          rw [Finset.mem_range] at hi
          exact hnp t (2*i) (by omega) (hie ▸ hpa)
        · exact absurd (h1 ▸ hpa) (hnp t j hj)
      · rintro ⟨t, htS, rfl⟩
        refine ⟨Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ?_⟩, (hyp t).2.2.2.2.1⟩
        rw [if_pos htS]
        exact Finset.mem_insert_self _ _
    rw [hP, Finset.card_image_of_injective _ hpinj]
  · intro d hd0 hdD
    have hcardX : ∀ S' : Finset (Fin k), ((X S').filter (fun a => d ∣ a)).card = ∑ t, ((if t ∈ S' then insert (p t) ((Finset.range h).image fun i => e t (2*i+1)) else (Finset.range (h+1)).image fun i => e t (2*i)).filter (fun a => d ∣ a)).card := by
      intro S'
      show ((Finset.univ.biUnion fun t : Fin k => if t ∈ S' then insert (p t) ((Finset.range h).image fun i => e t (2*i+1)) else (Finset.range (h+1)).image fun i => e t (2*i)).filter (fun a => d ∣ a)).card = _
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro t _ u _ htu
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha hb
      have ha' := hblock S' t a (Finset.mem_filter.mp ha).1
      have hb' := hblock S' u a (Finset.mem_filter.mp hb).1
      rcases ha' with h1 | ⟨j, hj, h1⟩ <;> rcases hb' with h2 | ⟨j', hj', h2⟩
      · exact htu (hpinj (h1.symm.trans h2))
      · exact hnp u j' hj' (h2 ▸ h1 ▸ (hyp t).2.2.2.2.1)
      · exact hnp t j hj (h1 ▸ h2 ▸ (hyp u).2.2.2.2.1)
      · exact htu (heinj t u j hj j' hj' (h1.symm.trans h2)).1
    rw [hcardX S, hcardX ∅]
    apply Finset.sum_congr rfl
    intro t _
    by_cases htS : t ∈ S
    · rw [if_pos htS, if_neg (Finset.notMem_empty t), Finset.filter_insert]
      have hpt := (hyp t).2.2.2.2.1
      have hpD := (hyp t).2.2.2.2.2
      have hpO : p t ∉ (Finset.range h).image fun i => e t (2*i+1) := by
        intro hm
        obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_range] at hi
        exact hnp t (2*i+1) (by omega) (hie ▸ hpt)
      have hinjO : Set.InjOn (fun i => e t (2*i+1)) (Finset.range h : Set ℕ) := by
        intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        have := (heinj t t (2*i+1) (by omega) (2*j+1) (by omega) hij).2
        omega
      have hinjE : Set.InjOn (fun i => e t (2*i)) (Finset.range (h+1) : Set ℕ) := by
        intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        have := (heinj t t (2*i) (by omega) (2*j) (by omega) hij).2
        omega
      split_ifs with hdp
      · have hd1 : d = 1 := by
          rcases (Nat.Prime.eq_one_or_self_of_dvd hpt d hdp) with h1 | h1
          · exact h1
          · omega
        subst hd1
        rw [Finset.filter_true_of_mem (fun a _ => one_dvd a), Finset.filter_true_of_mem (fun a _ => one_dvd a),
          Finset.card_insert_of_notMem hpO, Finset.card_image_of_injOn hinjO, Finset.card_image_of_injOn hinjE,
          Finset.card_range, Finset.card_range]
      · have hd2 : 2 ≤ d := by
          by_contra hlt
          have : d = 1 := by omega
          subst this
          exact hdp (one_dvd _)
        have hdiv : ∀ j < n, (d ∣ e t j ↔ f t j = d ∨ f t (j+1) = d) := by
          intro j hj
          have hpj := (hyp t).1 j (by omega)
          have hpj1 := (hyp t).1 (j+1) (by omega)
          constructor
          · intro hdv
            rw [he] at hdv
            obtain ⟨d1, d2, h1, h2, hd12⟩ := Nat.dvd_mul.mp hdv
            rcases Nat.Prime.eq_one_or_self_of_dvd hpj d1 h1 with e1 | e1 <;>
              rcases Nat.Prime.eq_one_or_self_of_dvd hpj1 d2 h2 with e2 | e2
            · subst e1 e2
              omega
            · subst e1 e2
              right
              omega
            · subst e1 e2
              left
              omega
            · subst e1 e2
              have := hDe t j hj
              rw [he] at this
              omega
          · rintro (h1 | h1)
            · rw [he, ← h1]
              exact dvd_mul_right _ _
            · rw [he, ← h1]
              exact dvd_mul_left _ _
        rw [Finset.filter_image, Finset.filter_image, Finset.card_image_of_injOn (hinjO.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))), Finset.card_image_of_injOn (hinjE.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
        have hf0 := (hyp t).2.2.1
        have hfn := (hyp t).2.2.2.1
        by_cases hex : ∃ m, m ≤ n ∧ f t m = d
        · obtain ⟨m, hmn, hfm⟩ := hex
          have hfd : ∀ j ≤ n, (f t j = d ↔ j = m) := by
            intro j hj
            constructor
            · intro hj'
              exact (hyp t).2.1 (Set.mem_Iic.mpr hj) (Set.mem_Iic.mpr hmn) (hj'.trans hfm.symm)
            · rintro rfl
              exact hfm
          have hm0 : m ≠ 0 := by
            rintro rfl
            omega
          have hmn' : m ≠ n := by
            rintro rfl
            omega
          have hO : (Finset.range h).filter (fun i => d ∣ e t (2*i+1)) = {(m-1)/2} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨hi, hdv⟩
              rcases (hdiv (2*i+1) (by omega)).mp hdv with h1 | h1
              · rw [hfd _ (by omega)] at h1
                omega
              · rw [hfd _ (by omega)] at h1
                omega
            · intro hi
              refine ⟨by omega, (hdiv (2*i+1) (by omega)).mpr ?_⟩
              rw [hfd (2*i+1) (by omega), hfd (2*i+1+1) (by omega)]
              omega
          have hE : (Finset.range (h+1)).filter (fun i => d ∣ e t (2*i)) = {m/2} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨hi, hdv⟩
              rcases (hdiv (2*i) (by omega)).mp hdv with h1 | h1
              · rw [hfd _ (by omega)] at h1
                omega
              · rw [hfd _ (by omega)] at h1
                omega
            · intro hi
              refine ⟨by omega, (hdiv (2*i) (by omega)).mpr ?_⟩
              rw [hfd (2*i) (by omega), hfd (2*i+1) (by omega)]
              omega
          rw [hO, hE, Finset.card_singleton, Finset.card_singleton]
        · push_neg at hex
          rw [Finset.filter_false_of_mem, Finset.filter_false_of_mem]
          · intro i hi hdv
            rw [Finset.mem_range] at hi
            rcases (hdiv (2*i) (by omega)).mp hdv with h1 | h1
            · exact hex _ (by omega) h1
            · exact hex _ (by omega) h1
          · intro i hi hdv
            rw [Finset.mem_range] at hi
            rcases (hdiv (2*i+1) (by omega)).mp hdv with h1 | h1
            · exact hex _ (by omega) h1
            · exact hex _ (by omega) h1
    · rw [if_neg htS, if_neg (Finset.notMem_empty t)]
