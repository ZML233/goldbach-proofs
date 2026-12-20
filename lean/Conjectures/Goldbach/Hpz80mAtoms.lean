import Mathlib

namespace Hpz80mAtomsAux

private def Phi (u v : ℤ) : Fin 5 → ℤ
  | ⟨0, _⟩ => -u - 3 * v
  | ⟨1, _⟩ => 3 * u + 8 * v
  | ⟨2, _⟩ => -3 * u - 6 * v
  | ⟨3, _⟩ => u
  | ⟨4, _⟩ => v

private lemma Phi_zero : Phi 0 0 = 0 := by
  funext i
  fin_cases i <;> rfl

private lemma Phi_neg (u v : ℤ) : Phi (-u) (-v) = -Phi u v := by
  funext i
  fin_cases i <;> dsimp [Phi] <;> ring

private lemma Phi_eq_iff (u₁ v₁ u₂ v₂ : ℤ) : Phi u₁ v₁ = Phi u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    exact ⟨congr_fun h 3, congr_fun h 4⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma K_iff_eq_Phi (x : Fin 5 → ℤ) :
    (∀ j : ℕ, j ≤ 2 → ∑ i : Fin 5, (i.val : ℤ) ^ j * x i = 0) ↔ x = Phi (x 3) (x 4) := by
  constructor
  · intro hx
    have h0 := hx 0 (by decide)
    have h1 := hx 1 (by decide)
    have h2 := hx 2 (by decide)
    simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one] at h0 h1 h2
    norm_num at h0 h1 h2
    funext i
    fin_cases i <;> dsimp [Phi] <;> omega
  · intro hx j hj
    rw [hx]
    interval_cases j <;> simp [Fin.sum_univ_five, Phi] <;> ring

private lemma box_iff (u v a b : ℤ) :
    (∀ i : Fin 5, min 0 (Phi u v i) ≤ Phi a b i ∧ Phi a b i ≤ max 0 (Phi u v i)) ↔
    (min 0 (-u - 3 * v) ≤ -a - 3 * b ∧ -a - 3 * b ≤ max 0 (-u - 3 * v)) ∧
    (min 0 (3 * u + 8 * v) ≤ 3 * a + 8 * b ∧ 3 * a + 8 * b ≤ max 0 (3 * u + 8 * v)) ∧
    (min 0 (-3 * u - 6 * v) ≤ -3 * a - 6 * b ∧ -3 * a - 6 * b ≤ max 0 (-3 * u - 6 * v)) ∧
    (min 0 u ≤ a ∧ a ≤ max 0 u) ∧
    (min 0 v ≤ b ∧ b ≤ max 0 v) := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

private lemma box_neg (x y : Fin 5 → ℤ) :
    (∀ i : Fin 5, min 0 ((-x) i) ≤ (-y) i ∧ (-y) i ≤ max 0 ((-x) i)) ↔
    (∀ i : Fin 5, min 0 (x i) ≤ y i ∧ y i ≤ max 0 (x i)) := by
  constructor <;> intro h i <;> have hi := h i <;> simp only [Pi.neg_apply] at hi ⊢ <;> omega

private lemma prim_of_pair (u v : ℤ)
    (h : ∀ a b : ℤ,
      (min 0 (-u - 3 * v) ≤ -a - 3 * b ∧ -a - 3 * b ≤ max 0 (-u - 3 * v)) →
      (min 0 (3 * u + 8 * v) ≤ 3 * a + 8 * b ∧ 3 * a + 8 * b ≤ max 0 (3 * u + 8 * v)) →
      (min 0 (-3 * u - 6 * v) ≤ -3 * a - 6 * b ∧ -3 * a - 6 * b ≤ max 0 (-3 * u - 6 * v)) →
      (min 0 u ≤ a ∧ a ≤ max 0 u) →
      (min 0 v ≤ b ∧ b ≤ max 0 v) →
      (a = 0 ∧ b = 0) ∨ (a = u ∧ b = v)) :
    ∀ y : Fin 5 → ℤ,
      (∀ j : ℕ, j ≤ 2 → ∑ i : Fin 5, (i.val : ℤ) ^ j * y i = 0) →
      (∀ i : Fin 5, min 0 (Phi u v i) ≤ y i ∧ y i ≤ max 0 (Phi u v i)) →
      y = 0 ∨ y = Phi u v := by
  intro y hyK hyB
  have hy_eq : y = Phi (y 3) (y 4) := (K_iff_eq_Phi y).mp hyK
  rw [hy_eq] at hyB ⊢
  rcases (box_iff u v (y 3) (y 4)).mp hyB with ⟨h0, h1, h2, h3, h4⟩
  rcases h (y 3) (y 4) h0 h1 h2 h3 h4 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left; rw [ha, hb]; exact Phi_zero
  · right; rw [ha, hb]

end Hpz80mAtomsAux

theorem Conjectures.Goldbach.Hpz80mAtoms : (by
  classical
  exact
    let K := fun x : Fin 5 → ℤ => ∀ j : ℕ, j ≤ 2 →
      ∑ i : Fin 5, (i.val : ℤ)^j * x i = 0
    let B := fun x y : Fin 5 → ℤ => ∀ i, min 0 (x i) ≤ y i ∧ y i ≤ max 0 (x i)
    let R : Finset (ℤ × ℤ) := {(1,0),(0,1),(-1,1),(-2,1),(-5,2),(-8,3),(-3,1)}
    ∀ x : Fin 5 → ℤ, K x → x ≠ 0 →
      ((∀ y, K y → B x y → y = 0 ∨ y = x) ↔
        (x 3,x 4) ∈ R ∨ (-x 3,-x 4) ∈ R)) := by
  classical
  intro K B R x hxK hx_ne
  have hprim_neg : ∀ z : Fin 5 → ℤ,
      (∀ y, K y → B (-z) y → y = 0 ∨ y = -z) ↔ (∀ y, K y → B z y → y = 0 ∨ y = z) := by
    intro z
    have hKneg : ∀ y : Fin 5 → ℤ, K y → K (-y) := by
      intro y hy j hj
      have := hy j hj
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      linarith
    constructor
    · intro h y hyK hyB
      have h1 := h (-y) (hKneg y hyK) ((Hpz80mAtomsAux.box_neg z y).mpr hyB)
      rcases h1 with h0 | heq
      · left; exact neg_eq_zero.mp h0
      · right; exact neg_inj.mp heq
    · intro h y hyK hyB
      have hyB' : B z (-y) := fun i => by
        have hi := hyB i
        simp only [Pi.neg_apply] at hi ⊢
        omega
      rcases h (-y) (hKneg y hyK) hyB' with h0 | heq
      · left; exact neg_eq_zero.mp h0
      · right; rw [← neg_neg y, heq]
  have hx_eq : x = Hpz80mAtomsAux.Phi (x 3) (x 4) := (Hpz80mAtomsAux.K_iff_eq_Phi x).mp hxK
  have hfwd_nonneg : ∀ u v : ℤ, 0 ≤ v → (u ≠ 0 ∨ v ≠ 0) →
      (∀ y, K y → B (Hpz80mAtomsAux.Phi u v) y → y = 0 ∨ y = Hpz80mAtomsAux.Phi u v) →
      (u, v) ∈ R ∨ (-u, -v) ∈ R := by
    intro u v hv hne hprim
    have htest : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → (a ≠ u ∨ b ≠ v) →
        B (Hpz80mAtomsAux.Phi u v) (Hpz80mAtomsAux.Phi a b) → False := by
      intro a b hab_ne hab_uv hbox
      have hK : K (Hpz80mAtomsAux.Phi a b) := (Hpz80mAtomsAux.K_iff_eq_Phi _).mpr rfl
      rcases hprim (Hpz80mAtomsAux.Phi a b) hK hbox with h0 | heq
      · rw [← Hpz80mAtomsAux.Phi_zero, Hpz80mAtomsAux.Phi_eq_iff] at h0
        omega
      · rw [Hpz80mAtomsAux.Phi_eq_iff] at heq
        omega
    by_cases h1 : 0 ≤ u
    · by_cases hu : u = 1 ∧ v = 0
      · left; rcases hu with ⟨rfl, rfl⟩; simp [R]
      · by_cases hv1 : u = 0 ∧ v = 1
        · left; rcases hv1 with ⟨rfl, rfl⟩; simp [R]
        · exfalso
          by_cases hu_pos : 1 ≤ u
          · exact htest 1 0 (by omega) (by omega) ((Hpz80mAtomsAux.box_iff u v 1 0).mpr (by omega))
          · exact htest 0 1 (by omega) (by omega) ((Hpz80mAtomsAux.box_iff u v 0 1).mpr (by omega))
    · by_cases h2 : 0 ≤ u + v
      · by_cases heq : u = -1 ∧ v = 1
        · left; rcases heq with ⟨rfl, rfl⟩; simp [R]
        · exact False.elim (htest (-1) 1 (by omega) (by omega)
            ((Hpz80mAtomsAux.box_iff u v (-1) 1).mpr (by omega)))
      · by_cases h3 : 0 ≤ u + 2 * v
        · by_cases heq : u = -2 ∧ v = 1
          · left; rcases heq with ⟨rfl, rfl⟩; simp [R]
          · exact False.elim (htest (-2) 1 (by omega) (by omega)
              ((Hpz80mAtomsAux.box_iff u v (-2) 1).mpr (by omega)))
        · by_cases h4 : 0 ≤ 2 * u + 5 * v
          · by_cases heq : u = -5 ∧ v = 2
            · left; rcases heq with ⟨rfl, rfl⟩; simp [R]
            · exact False.elim (htest (-5) 2 (by omega) (by omega)
                ((Hpz80mAtomsAux.box_iff u v (-5) 2).mpr (by omega)))
          · by_cases h5 : 0 ≤ 3 * u + 8 * v
            · by_cases heq : u = -8 ∧ v = 3
              · left; rcases heq with ⟨rfl, rfl⟩; simp [R]
              · exact False.elim (htest (-8) 3 (by omega) (by omega)
                  ((Hpz80mAtomsAux.box_iff u v (-8) 3).mpr (by omega)))
            · by_cases h6 : 0 ≤ u + 3 * v
              · by_cases heq : u = -3 ∧ v = 1
                · left; rcases heq with ⟨rfl, rfl⟩; simp [R]
                · exact False.elim (htest (-3) 1 (by omega) (by omega)
                    ((Hpz80mAtomsAux.box_iff u v (-3) 1).mpr (by omega)))
              · by_cases heq : u = -1 ∧ v = 0
                · right; rcases heq with ⟨rfl, rfl⟩; simp [R]
                · exact False.elim (htest (-1) 0 (by omega) (by omega)
                    ((Hpz80mAtomsAux.box_iff u v (-1) 0).mpr (by omega)))
  have hbwd_R : ∀ u v : ℤ, (u, v) ∈ R →
      ∀ y, K y → B (Hpz80mAtomsAux.Phi u v) y → y = 0 ∨ y = Hpz80mAtomsAux.Phi u v := by
    intro u v hR
    simp only [R, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hR
    rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Hpz80mAtomsAux.prim_of_pair 1 0 (fun a b _ _ _ _ _ => by omega)
    · exact Hpz80mAtomsAux.prim_of_pair 0 1 (fun a b _ _ _ _ _ => by omega)
    · exact Hpz80mAtomsAux.prim_of_pair (-1) 1 (fun a b _ _ _ _ _ => by omega)
    · exact Hpz80mAtomsAux.prim_of_pair (-2) 1 (fun a b _ _ _ _ _ => by omega)
    · exact Hpz80mAtomsAux.prim_of_pair (-5) 2 (fun a b _ _ _ _ h4 => by
        have hb1 : 0 ≤ b := by omega
        have hb2 : b ≤ 2 := by omega
        interval_cases b <;> omega)
    · exact Hpz80mAtomsAux.prim_of_pair (-8) 3 (fun a b _ _ _ _ h4 => by
        have hb1 : 0 ≤ b := by omega
        have hb2 : b ≤ 3 := by omega
        interval_cases b <;> omega)
    · exact Hpz80mAtomsAux.prim_of_pair (-3) 1 (fun a b _ _ _ _ h4 => by
        have hb1 : 0 ≤ b := by omega
        have hb2 : b ≤ 1 := by omega
        interval_cases b <;> omega)
  constructor
  · intro hprim
    have hne : x 3 ≠ 0 ∨ x 4 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hx_ne
      rw [hx_eq, h0.1, h0.2]
      exact Hpz80mAtomsAux.Phi_zero
    by_cases hv : 0 ≤ x 4
    · exact hfwd_nonneg (x 3) (x 4) hv hne (hx_eq ▸ hprim)
    · have hprim' : ∀ y, K y → B (Hpz80mAtomsAux.Phi (-x 3) (-x 4)) y →
          y = 0 ∨ y = Hpz80mAtomsAux.Phi (-x 3) (-x 4) := by
        rw [Hpz80mAtomsAux.Phi_neg, ← hx_eq]
        exact (hprim_neg x).mpr hprim
      have hres := hfwd_nonneg (-x 3) (-x 4) (by omega) (by omega) hprim'
      simpa only [neg_neg, or_comm] using hres
  · rintro (hmem | hmem)
    · rw [hx_eq]
      exact hbwd_R (x 3) (x 4) hmem
    · have h1 := hbwd_R (-x 3) (-x 4) hmem
      rw [Hpz80mAtomsAux.Phi_neg, ← hx_eq] at h1
      exact (hprim_neg x).mp h1
