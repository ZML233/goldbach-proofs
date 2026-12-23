import Mathlib

theorem Conjectures.MatmulRank.Flattening : (by
  exact
    let MM : (R : Type) → [CommRing R] → ℕ → ℕ → ℕ → ℕ → Prop :=
      fun R _ n m p r => ∃ (U : Fin r → Fin n → Fin m → R) (V : Fin r → Fin m → Fin p → R) (W : Fin r → Fin n → Fin p → R),
        ∀ (i i' : Fin n) (j j' : Fin m) (k k' : Fin p),
          ∑ q : Fin r, U q i j * V q j' k * W q i' k' = if i = i' ∧ j = j' ∧ k = k' then 1 else 0
    ∀ (F : Type) [Field F] (n m p r : ℕ), 1 ≤ n → 1 ≤ m → 1 ≤ p → MM F n m p r → n * m ≤ r ∧ m * p ≤ r ∧ n * p ≤ r) := by
  classical
  dsimp only
  rintro F _ n m p r hn hm hp ⟨U,V,W,h⟩
  let i0 : Fin n := ⟨0,hn⟩
  let j0 : Fin m := ⟨0,hm⟩
  let k0 : Fin p := ⟨0,hp⟩
  have lower {a b : ℕ} (A : Matrix (Fin a × Fin b) (Fin r) F)
      (B : Matrix (Fin r) (Fin a × Fin b) F) (hentry : ∀ x y, (∑ q, A x q * B q y) = if x = y then 1 else 0) : a*b ≤ r := by
    have he : A*B = 1 := by ext x y; rw [Matrix.mul_apply,Matrix.one_apply]; exact hentry x y
    have hr := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
    rw [he,Matrix.rank_one] at hr
    simpa using hr
  refine ⟨lower (fun x q => U q x.1 x.2) (fun q x => V q x.2 k0 * W q x.1 k0) ?_,
    lower (fun x q => V q x.1 x.2) (fun q x => U q i0 x.1 * W q i0 x.2) ?_,
    lower (fun x q => U q x.1 j0 * V q j0 x.2) (fun q x => W q x.1 x.2) ?_⟩
  · rintro ⟨i,j⟩ ⟨u,v⟩
    simpa [Prod.mk.injEq,← mul_assoc] using h i u j v k0 k0
  · rintro ⟨j,k⟩ ⟨v,w⟩
    simpa [Prod.mk.injEq,mul_comm,mul_left_comm,mul_assoc,show (v=j) = (j=v) from propext eq_comm] using
      h i0 i0 v j k w
  · rintro ⟨i,k⟩ ⟨u,w⟩
    simpa [Prod.mk.injEq] using h i u j0 j0 k w
