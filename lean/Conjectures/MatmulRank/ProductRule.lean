import Mathlib

theorem Conjectures.MatmulRank.ProductRule : (by
  exact
    let MM : (R : Type) → [CommRing R] → ℕ → ℕ → ℕ → ℕ → Prop :=
      fun R _ n m p r => ∃ (U : Fin r → Fin n → Fin m → R) (V : Fin r → Fin m → Fin p → R) (W : Fin r → Fin n → Fin p → R),
        ∀ (i i' : Fin n) (j j' : Fin m) (k k' : Fin p),
          ∑ q : Fin r, U q i j * V q j' k * W q i' k' = if i = i' ∧ j = j' ∧ k = k' then 1 else 0
    ∀ (R : Type) [CommRing R] (n m p r n' m' p' r' : ℕ), MM R n m p r → MM R n' m' p' r' → MM R (n * n') (m * m') (p * p') (r * r')) := by
  dsimp only
  intro R _ n m p r n' m' p' r' h₁ h₂
  rcases h₁ with ⟨U, V, W, h⟩
  rcases h₂ with ⟨U', V', W', h'⟩
  let dn : Fin (n * n') ≃ Fin n × Fin n' := finProdFinEquiv.symm
  let dm : Fin (m * m') ≃ Fin m × Fin m' := finProdFinEquiv.symm
  let dp : Fin (p * p') ≃ Fin p × Fin p' := finProdFinEquiv.symm
  let dr : Fin (r * r') ≃ Fin r × Fin r' := finProdFinEquiv.symm
  refine ⟨fun q i j => U (dr q).1 (dn i).1 (dm j).1 *
      U' (dr q).2 (dn i).2 (dm j).2,
    fun q j k => V (dr q).1 (dm j).1 (dp k).1 *
      V' (dr q).2 (dm j).2 (dp k).2,
    fun q i k => W (dr q).1 (dn i).1 (dp k).1 *
      W' (dr q).2 (dn i).2 (dp k).2, ?_⟩
  intro i i' j j' k k'
  let f : Fin r → R := fun q => U q (dn i).1 (dm j).1 * V q (dm j').1 (dp k).1 * W q (dn i').1 (dp k').1
  let g : Fin r' → R := fun q => U' q (dn i).2 (dm j).2 * V' q (dm j').2 (dp k).2 * W' q (dn i').2 (dp k').2
  calc
    _ = ∑ q : Fin (r * r'), f (dr q).1 * g (dr q).2 := by
      apply Finset.sum_congr rfl
      intro q _
      dsimp [f, g]
      ring
    _ = ∑ z : Fin r × Fin r', f z.1 * g z.2 := by
      exact Fintype.sum_equiv dr _ _ (fun _ => rfl)
    _ = (∑ q, f q) * ∑ q, g q := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by
      dsimp [f, g]
      rw [h, h']
      have hn : (dn i).1 = (dn i').1 ∧ (dn i).2 = (dn i').2 ↔ i = i' :=
        ⟨fun H => dn.injective (Prod.ext H.1 H.2), fun H => H ▸ ⟨rfl, rfl⟩⟩
      have hm : (dm j).1 = (dm j').1 ∧ (dm j).2 = (dm j').2 ↔ j = j' :=
        ⟨fun H => dm.injective (Prod.ext H.1 H.2), fun H => H ▸ ⟨rfl, rfl⟩⟩
      have hp : (dp k).1 = (dp k').1 ∧ (dp k).2 = (dp k').2 ↔ k = k' :=
        ⟨fun H => dp.injective (Prod.ext H.1 H.2), fun H => H ▸ ⟨rfl, rfl⟩⟩
      by_cases hA : (dn i).1 = (dn i').1 ∧ (dm j).1 = (dm j').1 ∧ (dp k).1 = (dp k').1
      · by_cases hB : (dn i).2 = (dn i').2 ∧ (dm j).2 = (dm j').2 ∧ (dp k).2 = (dp k').2
        · simp [hA, hB, hn.mp ⟨hA.1, hB.1⟩, hm.mp ⟨hA.2.1,hB.2.1⟩,hp.mp ⟨hA.2.2,hB.2.2⟩]
        · have H : ¬(i = i' ∧ j = j' ∧ k = k') := by rintro ⟨rfl,rfl,rfl⟩; exact hB ⟨rfl,rfl,rfl⟩
          simp [hA,hB,H]
      · have H : ¬(i = i' ∧ j = j' ∧ k = k') := by rintro ⟨rfl,rfl,rfl⟩; exact hA ⟨rfl,rfl,rfl⟩
        simp [hA,H]
