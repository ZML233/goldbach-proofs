import Mathlib

theorem Conjectures.Goldbach.Hpz71mSurvival : (by
  classical
  exact
    ∀ (n m : ℕ) (B : Fin m → Finset (Fin n × Bool)) (q : Fin m → ℚ),
      (∀ i, (B i).card = 2 ∧ ((B i).image Prod.fst).card = 2 ∧ 0 ≤ q i ∧ q i ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      let W := (∑ w : Fin n → Bool, ∏ i, if ∀ p ∈ B i, w p.1 = p.2 then q i else 1) / (2:ℚ)^n
      let D := ∏ i, (3 + q i) / 4
      W ≤ D ∧ ((∀ i j, i ≠ j → Disjoint ((B i).image Prod.fst) ((B j).image Prod.fst)) → W = D)) := by
  intro n m B q hB hdisj W D
  classical
  let f : Fin m → (Fin n → Bool) → ℚ := fun i w => if ∀ p ∈ B i, w p.1 = p.2 then q i else 1
  have hf01 : ∀ i w, 0 ≤ f i w ∧ f i w ≤ 1 := by
    intro i w; simp only [f]; split_ifs
    · exact ⟨(hB i).2.2.1, (hB i).2.2.2⟩
    · norm_num
  let flip : Fin n → (Fin n → Bool) → (Fin n → Bool) := fun u w t => if t = u then !w t else w t
  have flip_inv : ∀ u w, flip u (flip u w) = w := by
    intro u w; funext t; simp only [flip]; split_ifs <;> simp
  have sum_flip : ∀ u (F : (Fin n → Bool) → ℚ), ∑ w, F (flip u w) = ∑ w, F w := by
    intro u F
    exact Equiv.sum_comp (Function.Involutive.toPerm _ (flip_inv u)) F
  have four : ∀ (u v : Fin n) (G : (Fin n → Bool) → ℚ), u ≠ v → (∀ w, G (flip u w) = G w) →
      (∀ w, G (flip v w) = G w) → ∀ α β : Bool,
      ∑ w, (if w u = α ∧ w v = β then G w else 0) = (∑ w, G w) / 4 := by
    intro u v G huv hGu hGv α β
    have S1 : ∀ α β : Bool, ∑ w, (if w u = α ∧ w v = β then G w else 0) =
        ∑ w, (if w u = !α ∧ w v = β then G w else 0) := by
      intro α β
      rw [← sum_flip u]
      apply Finset.sum_congr rfl; intro w _
      have h1 : flip u w u = !w u := by simp [flip]
      have h2 : flip u w v = w v := by simp [flip, Ne.symm huv]
      rw [h1, h2, hGu]
      cases w u <;> cases α <;> simp
    have S2 : ∀ α β : Bool, ∑ w, (if w u = α ∧ w v = β then G w else 0) =
        ∑ w, (if w u = α ∧ w v = !β then G w else 0) := by
      intro α β
      rw [← sum_flip v]
      apply Finset.sum_congr rfl; intro w _
      have h1 : flip v w v = !w v := by simp [flip]
      have h2 : flip v w u = w u := by simp [flip, huv]
      rw [h1, h2, hGv]
      cases w v <;> cases β <;> simp
    have tot : ∑ w, G w = ∑ w, (if w u = α ∧ w v = β then G w else 0) +
        ∑ w, (if w u = !α ∧ w v = β then G w else 0) +
        ∑ w, (if w u = α ∧ w v = !β then G w else 0) +
        ∑ w, (if w u = !α ∧ w v = !β then G w else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro w _
      cases w u <;> cases w v <;> cases α <;> cases β <;> simp
    have e1 := S1 α β
    have e2 := S2 α β
    have e3 := S1 α (!β)
    linarith
  have main : ∀ I : Finset (Fin m),
      (∑ w, ∏ i ∈ I, f i w) ≤ 2^n * ∏ i ∈ I, (3 + q i) / 4 ∧
      ((∀ i j, i ≠ j → Disjoint ((B i).image Prod.fst) ((B j).image Prod.fst)) →
        (∑ w, ∏ i ∈ I, f i w) = 2^n * ∏ i ∈ I, (3 + q i) / 4) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      simp [Finset.card_univ]
    | insert j I hj ih =>
      obtain ⟨x, y, hxy, hBj⟩ := Finset.card_eq_two.mp (hB j).1
      have hxy1 : x.1 ≠ y.1 := by
        intro h
        have himg := (hB j).2.1
        rw [hBj, Finset.image_insert, Finset.image_singleton, h] at himg
        simp at himg
      have hX : ∀ w : Fin n → Bool, (∀ p ∈ B j, w p.1 = p.2) ↔ (w x.1 = x.2 ∧ w y.1 = y.2) := by
        intro w; rw [hBj]; simp
      let inv : Fin m → Prop := fun i => x.1 ∈ (B i).image Prod.fst ∨ y.1 ∈ (B i).image Prod.fst
      let f' : Fin m → (Fin n → Bool) → ℚ := fun i w => if inv i then 1 else f i w
      have hff' : ∀ i w, f i w ≤ f' i w := by
        intro i w; simp only [f']; split_ifs
        · exact (hf01 i w).2
        · exact le_refl _
      have hsat : ∀ i ∈ I, ∀ w, (w x.1 = x.2 ∧ w y.1 = y.2) → inv i → f i w = 1 := by
        intro i hi w hw hinv
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        have hd := hdisj i j hij
        simp only [f]
        rw [if_neg]
        intro hall
        rcases hinv with h1 | h1
        · obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp h1
          have hpx : p ≠ x := by
            intro hc; rw [hc] at hp
            exact Finset.disjoint_left.mp hd hp (by rw [hBj]; simp)
          have := hall p hp
          rw [hp1, hw.1] at this
          exact hpx (Prod.ext hp1 this.symm)
        · obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp h1
          have hpy : p ≠ y := by
            intro hc; rw [hc] at hp
            exact Finset.disjoint_left.mp hd hp (by rw [hBj]; simp)
          have := hall p hp
          rw [hp1, hw.2] at this
          exact hpy (Prod.ext hp1 this.symm)
      have hinvar : ∀ (u : Fin n), (u = x.1 ∨ u = y.1) → ∀ i w, f' i (flip u w) = f' i w := by
        intro u hu i w
        simp only [f']
        split_ifs with hinv
        · rfl
        · simp only [f]
          have : ∀ p ∈ B i, flip u w p.1 = w p.1 := by
            intro p hp
            have hne : p.1 ≠ u := by
              intro hc
              apply hinv
              rcases hu with hu | hu
              · left; exact Finset.mem_image.mpr ⟨p, hp, hc.trans hu⟩
              · right; exact Finset.mem_image.mpr ⟨p, hp, hc.trans hu⟩
            simp [flip, hne]
          have hiff : (∀ p ∈ B i, flip u w p.1 = p.2) ↔ (∀ p ∈ B i, w p.1 = p.2) := by
            constructor
            · intro H p hp; rw [← this p hp]; exact H p hp
            · intro H p hp; rw [this p hp]; exact H p hp
          simp only [hiff]
      let G := fun w => ∏ i ∈ I, f i w
      let G' := fun w => ∏ i ∈ I, f' i w
      have hG0 : ∀ w, 0 ≤ G w := fun w => Finset.prod_nonneg (fun i _ => (hf01 i w).1)
      have hGG' : ∀ w, G w ≤ G' w := fun w =>
        Finset.prod_le_prod₀ (fun i _ => (hf01 i w).1) (fun i _ => hff' i w)
      have hXG : ∀ w, (w x.1 = x.2 ∧ w y.1 = y.2) → G w = G' w := by
        intro w hw
        apply Finset.prod_congr rfl
        intro i hi
        simp only [f']
        split_ifs with hinv
        · exact hsat i hi w hw hinv
        · rfl
      have hG'u : ∀ w, G' (flip x.1 w) = G' w := fun w =>
        Finset.prod_congr rfl (fun i _ => hinvar x.1 (Or.inl rfl) i w)
      have hG'v : ∀ w, G' (flip y.1 w) = G' w := fun w =>
        Finset.prod_congr rfl (fun i _ => hinvar y.1 (Or.inr rfl) i w)
      have hK : ∑ w, (if (w x.1 = x.2 ∧ w y.1 = y.2) then G w else 0) = (∑ w, G' w) / 4 := by
        rw [← four x.1 y.1 G' hxy1 hG'u hG'v x.2 y.2]
        apply Finset.sum_congr rfl; intro w _
        split_ifs with hw
        · exact hXG w hw
        · rfl
      have hsplit : ∑ w, ∏ i ∈ insert j I, f i w =
          ∑ w, G w - (1 - q j) * ∑ w, (if (w x.1 = x.2 ∧ w y.1 = y.2) then G w else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro w _
        rw [Finset.prod_insert hj]
        simp only [f, hX]
        split_ifs <;> simp only [G, f] <;> ring
      have hq1 : 0 ≤ 1 - q j := by linarith [(hB j).2.2.2]
      have hq2 : 0 ≤ (3 + q j) / 4 := by linarith [(hB j).2.2.1]
      have hsumGG' : ∑ w, G w ≤ ∑ w, G' w := Finset.sum_le_sum (fun w _ => hGG' w)
      rw [Finset.prod_insert hj, hsplit, hK]
      have ihG : ∑ w, G w ≤ 2^n * ∏ i ∈ I, (3 + q i) / 4 := ih.1
      constructor
      · have hK' : (∑ w, G w) / 4 ≤ (∑ w, G' w) / 4 := by linarith
        have a := mul_le_mul_of_nonneg_left hK' hq1
        have b := mul_le_mul_of_nonneg_right ihG hq2
        nlinarith
      · intro hvd
        have hGeq : ∀ w, G' w = G w := by
          intro w
          apply Finset.prod_congr rfl
          intro i hi
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          have hd := hvd i j hij
          have hninv : ¬ inv i := by
            rintro (h1 | h1)
            · exact Finset.disjoint_left.mp hd h1 (by rw [hBj]; simp)
            · exact Finset.disjoint_left.mp hd h1 (by rw [hBj]; simp)
          simp only [f', if_neg hninv]
        simp only [hGeq]
        have := ih.2 hvd
        have hG : ∑ w, G w = 2^n * ∏ i ∈ I, (3 + q i) / 4 := this
        rw [hG]; ring
  have hW : W = (∑ w, ∏ i, f i w) / (2:ℚ)^n := rfl
  have hD : D = ∏ i, (3 + q i) / 4 := rfl
  rw [hW, hD]
  obtain ⟨m1, m2⟩ := main Finset.univ
  have hpos : (0:ℚ) < 2^n := by positivity
  constructor
  · rw [div_le_iff₀ hpos]; linarith
  · intro hvd; rw [div_eq_iff hpos.ne', m2 hvd]; ring
