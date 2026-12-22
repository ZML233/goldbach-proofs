import Mathlib

namespace Conjectures.Bsd.ClosureFermionPascalGramMinorAux

private lemma gram_eq_sum_choose {N i j : ℕ} (hi : i < N) :
    (((i + j).choose i : ℕ) : ℤ) =
      ∑ k : Fin N, ((i.choose k.val : ℕ) : ℤ) * ((j.choose k.val : ℕ) : ℤ) := by
  have hnat : (i + j).choose i = ∑ k : Fin N, i.choose k.val * j.choose k.val := by
    have h1 : (i + j).choose i = ∑ k ∈ Finset.range (i + 1), i.choose k * j.choose k := by
      rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => j.choose a * i.choose b) i]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.choose_symm hki, mul_comm]
    rw [h1, Fin.sum_univ_eq_sum_range (fun k => i.choose k * j.choose k) N]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hi)) ?_
    intro k _ hk
    have hik : i < k := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    simp [Nat.choose_eq_zero_of_lt hik]
  exact_mod_cast hnat

private lemma det_mul_transpose_eq_sum_powersetCard {m N : ℕ}
    (A B : Matrix (Fin m) (Fin N) ℤ) :
    (A * B.transpose).det =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
        (if hS : S.card = m then
          (Matrix.of fun i j : Fin m => A i (S.orderEmbOfFin hS j)).det *
          (Matrix.of fun i j : Fin m => B i (S.orderEmbOfFin hS j)).det
        else 0) := by
  classical
  have hexpand :
      (A * B.transpose).det =
        ∑ φ : Fin m → Fin N,
          (∏ i : Fin m, A i (φ i)) * (Matrix.of fun i j : Fin m => B i (φ j)).det := by
    rw [Matrix.det_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    have hprod : ∀ σ : Equiv.Perm (Fin m),
        (∏ i : Fin m, ∑ k : Fin N, A (σ i) k * B i k) =
          ∑ φ : Fin m → Fin N, ∏ i : Fin m, A (σ i) (φ i) * B i (φ i) := fun σ =>
      Fintype.prod_sum (fun i k => A (σ i) k * B i k)
    simp_rw [hprod, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hreidx :
        (∑ φ : Fin m → Fin N, ∑ σ : Equiv.Perm (Fin m),
          Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) (φ i) * B i (φ i)) =
        ∑ φ : Fin m → Fin N,
          (∏ i : Fin m, A i (φ i)) *
            ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, B (σ i) (φ i) := by
      rw [Finset.sum_comm]
      have hstep : ∀ σ : Equiv.Perm (Fin m),
          (∑ φ : Fin m → Fin N,
            Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) (φ i) * B i (φ i)) =
          ∑ ψ : Fin m → Fin N,
            Equiv.Perm.sign σ⁻¹ • ((∏ i : Fin m, A i (ψ i)) * ∏ i : Fin m, B (σ⁻¹ i) (ψ i)) := by
        intro σ
        refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin N))) _ _ ?_
        intro φ
        rw [Equiv.Perm.sign_inv]
        congr 1
        rw [Finset.prod_mul_distrib]
        have hA : (∏ i : Fin m, A (σ i) (φ i)) = ∏ i : Fin m, A i (φ (σ⁻¹ i)) := by
          refine Fintype.prod_equiv σ _ _ ?_
          intro i
          simp
        have hB : (∏ i : Fin m, B i (φ i)) = ∏ i : Fin m, B (σ⁻¹ i) (φ (σ⁻¹ i)) := by
          refine Fintype.prod_equiv σ _ _ ?_
          intro i
          simp
        rw [hA, hB]
        rfl
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro ψ _
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ ?_
      intro σ
      simp only [Equiv.inv_apply, Units.smul_def, zsmul_eq_mul]
      ring
    rw [hreidx]
    refine Finset.sum_congr rfl ?_
    intro φ _
    congr 1
    rw [Matrix.det_apply]
    rfl
  rw [hexpand]
  have hnoninj : ∀ φ : Fin m → Fin N, ¬ Function.Injective φ →
      (∏ i : Fin m, A i (φ i)) * (Matrix.of fun i j : Fin m => B i (φ j)).det = 0 := by
    intro φ hni
    have hex : ∃ i j : Fin m, i ≠ j ∧ φ i = φ j := by
      by_contra h
      push Not at h
      exact hni fun i j hij => by_contra fun hne => h i j hne hij
    rcases hex with ⟨i, j, hij, hφij⟩
    have hcol : (Matrix.of fun r c : Fin m => B r (φ c)).det = 0 := by
      refine Matrix.det_zero_of_column_eq hij ?_
      intro r
      simp [hφij]
    rw [hcol, mul_zero]
  have hinj_filter :
      (∑ φ : Fin m → Fin N,
        (∏ i : Fin m, A i (φ i)) * (Matrix.of fun i j : Fin m => B i (φ j)).det) =
      ∑ φ ∈ (Finset.univ : Finset (Fin m → Fin N)).filter Function.Injective,
        (∏ i : Fin m, A i (φ i)) * (Matrix.of fun i j : Fin m => B i (φ j)).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro φ _ hφ
    rw [Finset.mem_filter] at hφ
    exact hnoninj φ (fun hi => hφ ⟨Finset.mem_univ φ, hi⟩)
  rw [hinj_filter]
  have hfiber :
      (∑ φ ∈ (Finset.univ : Finset (Fin m → Fin N)).filter Function.Injective,
        (∏ i : Fin m, A i (φ i)) * (Matrix.of fun i j : Fin m => B i (φ j)).det) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
        ∑ φ ∈ ((Finset.univ : Finset (Fin m → Fin N)).filter Function.Injective).filter
          (fun φ => Finset.univ.image φ = S),
          (∏ i : Fin m, A i (φ i)) * (Matrix.of fun i j : Fin m => B i (φ j)).det := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro φ hφ
    have hi : Function.Injective φ := (Finset.mem_filter.mp hφ).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hi, Finset.card_fin]
  rw [hfiber]
  refine Finset.sum_congr rfl ?_
  intro S hSmem
  have hS : S.card = m := (Finset.mem_powersetCard.mp hSmem).2
  rw [dite_cond_eq_true (eq_true hS)]
  let eS : Fin m ↪o Fin N := S.orderEmbOfFin hS
  have hbij :
      (∑ φ ∈ ((Finset.univ : Finset (Fin m → Fin N)).filter Function.Injective).filter
        (fun φ => Finset.univ.image φ = S),
        (∏ i : Fin m, A i (φ i)) * (Matrix.of fun i j : Fin m => B i (φ j)).det) =
      ∑ τ : Equiv.Perm (Fin m),
        (∏ i : Fin m, A i (eS (τ i))) * (Matrix.of fun i j : Fin m => B i (eS (τ j))).det := by
    symm
    refine Finset.sum_nbij (fun τ : Equiv.Perm (Fin m) => fun i => eS (τ i)) ?_ ?_ ?_ ?_
    · intro τ _
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, eS.injective.comp τ.injective⟩, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S hS (τ i)
      · intro hx
        have hx' : x ∈ Set.range eS := by
          rw [Finset.range_orderEmbOfFin S hS]
          exact hx
        rcases hx' with ⟨k, rfl⟩
        exact ⟨τ⁻¹ k, by simp⟩
    · intro τ₁ _ τ₂ _ h12
      exact Equiv.ext fun i => eS.injective (congrFun h12 i)
    · intro φ hφ
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hφ
      rcases hφ with ⟨⟨_, hφinj⟩, hφimg⟩
      have hmem : ∀ i : Fin m, φ i ∈ Set.range eS := by
        intro i
        rw [Finset.range_orderEmbOfFin S hS, ← hφimg]
        exact Finset.mem_image_of_mem φ (Finset.mem_univ i)
      choose g hg using hmem
      have hginj : Function.Injective g := by
        intro i j hij
        apply hφinj
        rw [← hg i, ← hg j, hij]
      let τ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      refine ⟨τ, Finset.mem_coe.mpr (Finset.mem_univ τ), ?_⟩
      funext i
      exact hg i
    · intro τ _
      rfl
  rw [hbij]
  have hBdet : ∀ τ : Equiv.Perm (Fin m),
      (Matrix.of fun i j : Fin m => B i (eS (τ j))).det =
        Equiv.Perm.sign τ • (Matrix.of fun i j : Fin m => B i (eS j)).det := by
    intro τ
    rw [← Matrix.det_transpose (Matrix.of fun i j : Fin m => B i (eS (τ j))),
      ← Matrix.det_transpose (Matrix.of fun i j : Fin m => B i (eS j))]
    exact Matrix.det_permute τ (Matrix.of fun i j : Fin m => B i (eS j)).transpose
  have hfactor :
      (∑ τ : Equiv.Perm (Fin m),
        (∏ i : Fin m, A i (eS (τ i))) * (Matrix.of fun i j : Fin m => B i (eS (τ j))).det) =
      (∑ τ : Equiv.Perm (Fin m), Equiv.Perm.sign τ • ∏ i : Fin m, A i (eS (τ i))) *
        (Matrix.of fun i j : Fin m => B i (eS j)).det := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro τ _
    rw [hBdet τ]
    simp only [Units.smul_def, zsmul_eq_mul]
    ring
  rw [hfactor]
  congr 1
  rw [← Matrix.det_transpose (Matrix.of fun i j : Fin m => A i (eS j)), Matrix.det_apply]
  rfl

private lemma orderEmbOfFin_map_finVal {N m : ℕ} (S : Finset (Fin N)) (hS : S.card = m)
    (hT : (S.map Fin.valEmbedding).card = m) (r : Fin m) :
    (S.map Fin.valEmbedding).orderEmbOfFin hT r = (S.orderEmbOfFin hS r).val := by
  let finValOrd : Fin N ↪o ℕ := ⟨Fin.valEmbedding, Iff.rfl⟩
  let f : Fin m ↪o ℕ := (S.orderEmbOfFin hS).trans finValOrd
  have hrange : ∀ k : Fin m, f k ∈ S.map Fin.valEmbedding := by
    intro k
    exact Finset.mem_map.mpr ⟨S.orderEmbOfFin hS k, Finset.orderEmbOfFin_mem S hS k, rfl⟩
  have heq : f = (S.map Fin.valEmbedding).orderEmbOfFin hT :=
    Finset.orderEmbOfFin_unique' hT hrange
  exact congrArg (fun (e : Fin m ↪o ℕ) => e r) heq.symm

private lemma orderEmbOfFin_congr {S : Finset ℕ} {m n : ℕ} (hm : S.card = m) (hn : S.card = n)
    (h : m = n) (i : Fin n) :
    S.orderEmbOfFin hm (finCongr h.symm i) = S.orderEmbOfFin hn i := by
  subst h
  rfl

end Conjectures.Bsd.ClosureFermionPascalGramMinorAux

open Conjectures.Bsd.ClosureFermionPascalGramMinorAux in
theorem Conjectures.Bsd.ClosureFermionPascalGramMinor : (by classical exact ∀ {N : ℕ} {I J : Finset ℕ}, I ⊆ Finset.range N → let stateMinor : (ℕ → ℕ → ℤ) → Finset ℕ → Finset ℕ → ℤ := fun f I J => if h : J.card = I.card then (Matrix.of fun i j : Fin I.card => f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det else 0; let pascalMinor : Finset ℕ → Finset ℕ → ℤ := fun I J => stateMinor (fun i j => (i.choose j : ℤ)) I J; stateMinor (fun i j => ((i + j).choose i : ℤ)) I J = (Finset.range N).powerset.sum (fun S => pascalMinor I S * pascalMinor J S)) := by
  classical
  intro N I J hIN
  dsimp only
  by_cases hcard : J.card = I.card
  · rw [dite_cond_eq_true (eq_true hcard)]
    let m : ℕ := I.card
    let A : Matrix (Fin m) (Fin N) ℤ :=
      Matrix.of fun i k => ((I.orderEmbOfFin rfl i).choose k.val : ℤ)
    let B : Matrix (Fin m) (Fin N) ℤ :=
      Matrix.of fun j k => ((J.orderEmbOfFin hcard j).choose k.val : ℤ)
    have hAB : (Matrix.of fun i j : Fin m => (((I.orderEmbOfFin rfl i + J.orderEmbOfFin hcard j).choose
        (I.orderEmbOfFin rfl i) : ℕ) : ℤ)) = A * B.transpose := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, A, B]
      have hiN : I.orderEmbOfFin rfl i < N :=
        Finset.mem_range.mp (hIN (Finset.orderEmbOfFin_mem I rfl i))
      exact gram_eq_sum_choose hiN
    rw [hAB, det_mul_transpose_eq_sum_powersetCard A B]
    have hrhs_filter :
        ((Finset.range N).powerset.sum fun S =>
          (if h : S.card = I.card then
            (Matrix.of fun i j : Fin I.card => ((I.orderEmbOfFin rfl i).choose (S.orderEmbOfFin h j) : ℤ)).det
          else 0) *
          (if h : S.card = J.card then
            (Matrix.of fun i j : Fin J.card => ((J.orderEmbOfFin rfl i).choose (S.orderEmbOfFin h j) : ℤ)).det
          else 0)) =
        ((Finset.range N).powersetCard m).sum fun S =>
          (if h : S.card = I.card then
            (Matrix.of fun i j : Fin I.card => ((I.orderEmbOfFin rfl i).choose (S.orderEmbOfFin h j) : ℤ)).det
          else 0) *
          (if h : S.card = J.card then
            (Matrix.of fun i j : Fin J.card => ((J.orderEmbOfFin rfl i).choose (S.orderEmbOfFin h j) : ℤ)).det
          else 0) := by
      symm
      refine Finset.sum_subset (fun S hS => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1) ?_
      intro S hSpow hSnc
      have hne : S.card ≠ I.card := by
        intro heq
        exact hSnc (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hSpow, heq⟩)
      simp [hne]
    rw [hrhs_filter]
    refine Finset.sum_nbij (fun S : Finset (Fin N) => S.map Fin.valEmbedding) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard] at hS ⊢
      refine ⟨?_, by rw [Finset.card_map]; exact hS.2⟩
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩
      exact Finset.mem_range.mpr k.isLt
    · intro S₁ _ S₂ _ h12
      exact Finset.map_injective Fin.valEmbedding h12
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
      rcases hT with ⟨hTrange, hTcard⟩
      let S : Finset (Fin N) := Finset.univ.filter fun k : Fin N => k.val ∈ T
      have hSmap : S.map Fin.valEmbedding = T := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, S]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hx
          exact ⟨⟨x, Finset.mem_range.mp (hTrange hx)⟩, hx, rfl⟩
      have hScard : S.card = m := by
        rw [← Finset.card_map Fin.valEmbedding, hSmap]
        exact hTcard
      exact ⟨S, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩), hSmap⟩
    · intro S hS
      have hSm : S.card = m := (Finset.mem_powersetCard.mp hS).2
      have hTI : (S.map Fin.valEmbedding).card = I.card := by
        rw [Finset.card_map]; exact hSm
      have hTJ : (S.map Fin.valEmbedding).card = J.card := by
        rw [hTI, hcard]
      rw [dite_cond_eq_true (eq_true hSm), dite_cond_eq_true (eq_true hTI),
        dite_cond_eq_true (eq_true hTJ)]
      congr 1
      · congr 1
        ext i j
        simp only [Matrix.of_apply, A]
        rw [orderEmbOfFin_map_finVal S hSm hTI j]
      · have hJeq :
            (Matrix.of fun i j : Fin I.card => B i (S.orderEmbOfFin hSm j)).det =
            (Matrix.of fun i j : Fin J.card =>
              ((J.orderEmbOfFin rfl i).choose ((S.map Fin.valEmbedding).orderEmbOfFin hTJ j) : ℤ)).det := by
          let e : Fin I.card ≃ Fin J.card := finCongr hcard.symm
          rw [← Matrix.det_reindex_self e (Matrix.of fun i j : Fin I.card => B i (S.orderEmbOfFin hSm j))]
          congr 1
          ext i j
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, B, e]
          have h1 : J.orderEmbOfFin hcard ((finCongr hcard.symm).symm i) = J.orderEmbOfFin rfl i :=
            orderEmbOfFin_congr hcard rfl hcard.symm i
          have h2 : (S.orderEmbOfFin hSm ((finCongr hcard.symm).symm j)).val =
              (S.map Fin.valEmbedding).orderEmbOfFin hTJ j := by
            rw [← orderEmbOfFin_map_finVal S hSm hTI ((finCongr hcard.symm).symm j)]
            exact orderEmbOfFin_congr hTI hTJ hcard.symm j
          rw [h1, h2]
        exact hJeq
  · rw [dite_cond_eq_false (eq_false hcard)]
    symm
    refine Finset.sum_eq_zero ?_
    intro S _
    by_cases hSI : S.card = I.card
    · have hSJ : S.card ≠ J.card := by omega
      rw [dite_cond_eq_false (eq_false hSJ), mul_zero]
    · rw [dite_cond_eq_false (eq_false hSI), zero_mul]
