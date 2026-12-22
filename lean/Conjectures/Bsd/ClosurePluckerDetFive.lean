import Mathlib

namespace ClosurePluckerDetFiveAux

open scoped Classical

private lemma six {A R : Type*} [CommRing R] {p : A → A → R}
    (hp : ∀ x y z w, p x y * p z w + p x z * p y w + p x w * p y z = 0)
    (a b c u v w : A) :
    (p a u * p b v * p c w + p a v * p b w * p c u + p a w * p b u * p c v) +
    (p a u * p b w * p c v + p a v * p b u * p c w + p a w * p b v * p c u) = 0 := by
  linear_combination
    p a u * hp b c v w + p a v * hp b c u w + p a w * hp b c u v - p b c * hp a u v w

private def sext {ι R : Type*} [AddCommGroup R] [DecidableEq ι] (i j k : ι)
    (f : Equiv.Perm ι → R) : R :=
  (f 1 + f (Equiv.swap i j * Equiv.swap j k) + f (Equiv.swap j k * Equiv.swap i j)) +
  (f (Equiv.swap i j) + f (Equiv.swap i k) + f (Equiv.swap j k))

private lemma sext_prod {A R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]
    {p : A → A → R} (hp : ∀ x y z w, p x y * p z w + p x z * p y w + p x w * p y z = 0)
    (x x' : ι → A) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    sext i j k (fun α => ∏ l : ι, p (x l) (x' (α l))) = 0 := by
  let S : Finset ι := {i, j, k}
  let rest : R := ∏ l ∈ Finset.univ \ S, p (x l) (x' l)
  have hsplit : ∀ α : Equiv.Perm ι, (∀ l, l ∉ S → α l = l) →
      (∏ l : ι, p (x l) (x' (α l))) =
        rest * (p (x i) (x' (α i)) * p (x j) (x' (α j)) * p (x k) (x' (α k))) := by
    intro α hα
    have hdisj : Disjoint (Finset.univ \ S) S := disjoint_sdiff_self_left
    have hunion : (Finset.univ \ S) ∪ S = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ S)
    rw [← hunion, Finset.prod_union hdisj]
    have hrest : (∏ l ∈ Finset.univ \ S, p (x l) (x' (α l))) = rest := by
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [hα l (Finset.mem_sdiff.mp hl).2]
    rw [hrest]
    congr 1
    have hS_prod : (∏ l ∈ S, p (x l) (x' (α l))) =
        p (x i) (x' (α i)) * p (x j) (x' (α j)) * p (x k) (x' (α k)) := by
      dsimp only [S]
      rw [Finset.prod_insert (by simp [hij, hik]), Finset.prod_insert (by simp [hjk]),
          Finset.prod_singleton, mul_assoc]
    exact hS_prod
  have hfix_swap : ∀ (a b : ι), a ∈ S → b ∈ S → ∀ l, l ∉ S → Equiv.swap a b l = l := by
    intro a b ha hb l hl
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hl (h ▸ ha)) (fun h => hl (h ▸ hb))
  have hiS : i ∈ S := by simp [S]
  have hjS : j ∈ S := by simp [S]
  have hkS : k ∈ S := by simp [S]
  dsimp only [sext]
  rw [hsplit 1 (fun _ _ => rfl),
      hsplit (Equiv.swap i j * Equiv.swap j k) (fun l hl => by
        simp [Equiv.Perm.mul_apply, hfix_swap j k hjS hkS l hl, hfix_swap i j hiS hjS l hl]),
      hsplit (Equiv.swap j k * Equiv.swap i j) (fun l hl => by
        simp [Equiv.Perm.mul_apply, hfix_swap i j hiS hjS l hl, hfix_swap j k hjS hkS l hl]),
      hsplit (Equiv.swap i j) (hfix_swap i j hiS hjS),
      hsplit (Equiv.swap i k) (hfix_swap i k hiS hkS),
      hsplit (Equiv.swap j k) (hfix_swap j k hjS hkS)]
  have h1 : (Equiv.swap i j * Equiv.swap j k) i = j := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hik]
  have h2 : (Equiv.swap i j * Equiv.swap j k) j = k := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  have h3 : (Equiv.swap i j * Equiv.swap j k) k = i := by
    simp [Equiv.Perm.mul_apply]
  have h4 : (Equiv.swap j k * Equiv.swap i j) i = k := by
    simp [Equiv.Perm.mul_apply]
  have h5 : (Equiv.swap j k * Equiv.swap i j) j = i := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hik]
  have h6 : (Equiv.swap j k * Equiv.swap i j) k = j := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  rw [h1, h2, h3, h4, h5, h6]
  simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    Equiv.swap_apply_of_ne_of_ne hij.symm hjk,
    Equiv.swap_apply_of_ne_of_ne hij hik]
  have hsix := six hp (x i) (x j) (x k) (x' i) (x' j) (x' k)
  linear_combination rest * hsix

private def Dmat {A B R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]
    (p : A → A → R) (q : B → B → R) (x x' : ι → A) (y y' : ι → B) (σ : Equiv.Perm ι) : R :=
  Matrix.det (Matrix.of (fun r c => p (x r) (x' (σ c)) * q (y r) (y' c)))

private lemma sext_Dmat {A B R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]
    {p : A → A → R} (hp : ∀ x y z w, p x y * p z w + p x z * p y w + p x w * p y z = 0)
    (q : B → B → R) (x x' : ι → A) (y y' : ι → B)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    sext i j k (Dmat p q x x' y y') = 0 := by
  have hdet : ∀ α : Equiv.Perm ι, Dmat p q x x' y y' α =
      ∑ τ : Equiv.Perm ι, (Equiv.Perm.sign τ : ℤ) •
        ((∏ r : ι, q (y (τ r)) (y' r)) * (∏ r : ι, p (x (τ r)) (x' (α r)))) := by
    intro α
    dsimp only [Dmat]
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.of_apply, Finset.prod_mul_distrib, Units.smul_def, zsmul_eq_mul]
    ring
  dsimp only [sext]
  simp_rw [hdet]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro τ _
  have hsix := sext_prod hp (fun l => x (τ l)) x' hij hik hjk
  dsimp only [sext] at hsix
  simp only [zsmul_eq_mul]
  linear_combination (Equiv.Perm.sign τ : R) * (∏ r : ι, q (y (τ r)) (y' r)) * hsix

private lemma Dmat_transfer {A B R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]
    (p : A → A → R) (q : B → B → R) (x x' : ι → A) (y y' : ι → B) (σ : Equiv.Perm ι) :
    Dmat q p y y' x x' σ⁻¹ = (Equiv.Perm.sign σ : ℤ) • Dmat p q x x' y y' σ := by
  dsimp only [Dmat]
  let M : Matrix ι ι R := Matrix.of (fun r c => p (x r) (x' (σ c)) * q (y r) (y' c))
  have hperm : Matrix.of (fun r c => q (y r) (y' (σ⁻¹ c)) * p (x r) (x' c)) =
      M.submatrix id (⇑σ⁻¹) := by
    ext r c
    simp [M, mul_comm]
  rw [hperm, Matrix.det_permute' σ⁻¹ M, Equiv.Perm.sign_inv, zsmul_eq_mul]

private lemma tri_Dmat {A B R ι : Type*} [CommRing R] [IsAddTorsionFree R]
    [DecidableEq ι] [Fintype ι]
    {p : A → A → R} {q : B → B → R}
    (hp : ∀ x y z w, p x y * p z w + p x z * p y w + p x w * p y z = 0)
    (hq : ∀ x y z w, q x y * q z w + q x z * q y w + q x w * q y z = 0)
    (x x' : ι → A) (y y' : ι → B)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Dmat p q x x' y y' (Equiv.swap i j) + Dmat p q x x' y y' (Equiv.swap i k) +
      Dmat p q x x' y y' (Equiv.swap j k) = 0 := by
  have h1 := sext_Dmat hp q x x' y y' hij hik hjk
  have h2 := sext_Dmat hq p y y' x x' hij hik hjk
  dsimp only [sext] at h1 h2
  have hs1 : Dmat q p y y' x x' 1 = Dmat p q x x' y y' 1 := by
    have := Dmat_transfer p q x x' y y' 1
    simpa using this
  have hinv1 : (Equiv.swap i j * Equiv.swap j k)⁻¹ = Equiv.swap j k * Equiv.swap i j := by
    rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
  have hinv2 : (Equiv.swap j k * Equiv.swap i j)⁻¹ = Equiv.swap i j * Equiv.swap j k := by
    rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
  have hs2 : Dmat q p y y' x x' (Equiv.swap i j * Equiv.swap j k) =
      Dmat p q x x' y y' (Equiv.swap j k * Equiv.swap i j) := by
    have := Dmat_transfer p q x x' y y' (Equiv.swap j k * Equiv.swap i j)
    rw [hinv2, map_mul, Equiv.Perm.sign_swap hjk, Equiv.Perm.sign_swap hij] at this
    simpa using this
  have hs3 : Dmat q p y y' x x' (Equiv.swap j k * Equiv.swap i j) =
      Dmat p q x x' y y' (Equiv.swap i j * Equiv.swap j k) := by
    have := Dmat_transfer p q x x' y y' (Equiv.swap i j * Equiv.swap j k)
    rw [hinv1, map_mul, Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hjk] at this
    simpa using this
  have hs4 : Dmat q p y y' x x' (Equiv.swap i j) = -Dmat p q x x' y y' (Equiv.swap i j) := by
    have := Dmat_transfer p q x x' y y' (Equiv.swap i j)
    rw [Equiv.swap_inv, Equiv.Perm.sign_swap hij] at this
    simpa using this
  have hs5 : Dmat q p y y' x x' (Equiv.swap i k) = -Dmat p q x x' y y' (Equiv.swap i k) := by
    have := Dmat_transfer p q x x' y y' (Equiv.swap i k)
    rw [Equiv.swap_inv, Equiv.Perm.sign_swap hik] at this
    simpa using this
  have hs6 : Dmat q p y y' x x' (Equiv.swap j k) = -Dmat p q x x' y y' (Equiv.swap j k) := by
    have := Dmat_transfer p q x x' y y' (Equiv.swap j k)
    rw [Equiv.swap_inv, Equiv.Perm.sign_swap hjk] at this
    simpa using this
  rw [hs1, hs2, hs3, hs4, hs5, hs6] at h2
  have htwo : (2 : ℕ) • (Dmat p q x x' y y' (Equiv.swap i j) + Dmat p q x x' y y' (Equiv.swap i k) +
      Dmat p q x x' y y' (Equiv.swap j k)) = 0 := by
    rw [two_smul]
    linear_combination h1 - h2
  exact (nsmul_eq_zero_iff_right (by norm_num : (2 : ℕ) ≠ 0)).mp htwo

private lemma edge_zero {A B R ι : Type*} [CommRing R] [IsAddTorsionFree R]
    [DecidableEq ι] [Fintype ι]
    {p : A → A → R} {q : B → B → R}
    (hp : ∀ x y z w, p x y * p z w + p x z * p y w + p x w * p y z = 0)
    (hq : ∀ x y z w, q x y * q z w + q x z * q y w + q x w * q y z = 0)
    (x x' : ι → A) (y y' : ι → B) (e : Fin 5 ↪ ι) :
    Dmat p q x x' y y' (Equiv.swap (e 0) (e 1)) = 0 := by
  let a := e 0; let b := e 1; let c := e 2; let d := e 3; let f := e 4
  have hab : a ≠ b := e.injective.ne (by decide)
  have hac : a ≠ c := e.injective.ne (by decide)
  have had : a ≠ d := e.injective.ne (by decide)
  have haf : a ≠ f := e.injective.ne (by decide)
  have hbc : b ≠ c := e.injective.ne (by decide)
  have hbd : b ≠ d := e.injective.ne (by decide)
  have hbf : b ≠ f := e.injective.ne (by decide)
  have hcd : c ≠ d := e.injective.ne (by decide)
  have hcf : c ≠ f := e.injective.ne (by decide)
  have hdf : d ≠ f := e.injective.ne (by decide)
  have t1 := tri_Dmat hp hq x x' y y' hab hac hbc
  have t2 := tri_Dmat hp hq x x' y y' hab had hbd
  have t3 := tri_Dmat hp hq x x' y y' hab haf hbf
  have t4 := tri_Dmat hp hq x x' y y' hcd hcf hdf
  have t5 := tri_Dmat hp hq x x' y y' hac had hcd
  have t6 := tri_Dmat hp hq x x' y y' hac haf hcf
  have t7 := tri_Dmat hp hq x x' y y' had haf hdf
  have t8 := tri_Dmat hp hq x x' y y' hbc hbd hcd
  have t9 := tri_Dmat hp hq x x' y y' hbc hbf hcf
  have t10 := tri_Dmat hp hq x x' y y' hbd hbf hdf
  have hsix : (6 : ℕ) • Dmat p q x x' y y' (Equiv.swap a b) = 0 := by
    rw [nsmul_eq_mul]
    linear_combination 2 * (t1 + t2 + t3 + t4) - (t5 + t6 + t7 + t8 + t9 + t10)
  exact (nsmul_eq_zero_iff_right (by norm_num : (6 : ℕ) ≠ 0)).mp hsix

end ClosurePluckerDetFiveAux

theorem Conjectures.Bsd.ClosurePluckerDetFive : (by classical exact ∀ {A B R : Type*} [CommRing R] [IsAddTorsionFree R] {p : A → A → R} {q : B → B → R}, (∀ x y z w, p x y * p z w + p x z * p y w + p x w * p y z = 0) → (∀ x y z w, q x y * q z w + q x z * q y w + q x w * q y z = 0) → ∀ {ι : Type*} [DecidableEq ι] [Fintype ι] (x x' : ι → A) (y y' : ι → B), 5 ≤ Fintype.card ι → Matrix.det (Matrix.of (fun i j => p (x i) (x' j) * q (y i) (y' j))) = 0) := by
  classical
  intro A B R _ _ p q hp hq ι _ _ x x' y y' hcard
  have h5 : Fintype.card (Fin 5) ≤ Fintype.card ι := by simpa using hcard
  rcases Function.Embedding.nonempty_of_card_le h5 with ⟨e⟩
  have h0 := ClosurePluckerDetFiveAux.edge_zero hp hq x (fun i => x' (Equiv.swap (e 0) (e 1) i)) y y' e
  simpa [ClosurePluckerDetFiveAux.Dmat] using h0
