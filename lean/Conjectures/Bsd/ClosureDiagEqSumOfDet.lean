import Mathlib

theorem Conjectures.Bsd.ClosureDiagEqSumOfDet : (by classical exact ∀ {R S ι : Type*} [CommRing R] [AddCommGroup S] [DecidableEq ι] [Fintype ι] (m : Matrix (Option ι) (Option ι) R) (f : R →+ S), f m.det = 0 → (∀ (σ : Equiv.Perm (Option ι)) (i j : ι), i ≠ j → σ (some i) = some j → f (∏ k, m (σ k) k) = 0) → f (m none none * ∏ k : ι, m (some k) (some k)) = ∑ i : ι, f ((m (some i) none * m none (some i)) * ∏ k ∈ Finset.univ.erase i, m (some k) (some k))) := by
  intro R S ι _ _ _ _ m f hdet hbad
  let e := fun t : Option ι => Equiv.swap none t
  have he : Function.Injective e := by
    intro x y h
    simpa [e] using DFunLike.congr_fun h none
  let F (σ : Equiv.Perm (Option ι)) := f (Equiv.Perm.sign σ • ∏ k, m (σ k) k)
  have hz (σ : Equiv.Perm (Option ι)) (hs : σ ∉ Set.range e) : F σ = 0 := by
    by_cases H : ∃ i j, i ≠ j ∧ σ (some i) = some j
    · obtain ⟨i,j,hij,heq⟩ := H
      unfold F
      rw [Units.smul_def, map_zsmul, hbad σ i j hij heq, smul_zero]
    exfalso
    apply hs
    refine ⟨σ none, ?_⟩
    apply Equiv.ext
    intro t
    cases t with
    | none => exact Equiv.swap_apply_left none (σ none)
    | some i =>
      rw [show e (σ none) = Equiv.swap none (σ none) from rfl, Equiv.swap_apply_def, if_neg (by simp)]
      cases hi : σ (some i) with
      | some j =>
        have hij : i = j := Classical.byContradiction fun h => H ⟨i,j,h,hi⟩
        subst j
        rw [if_neg (fun h => (show some i ≠ none by simp) (σ.injective (hi.trans h)))]
      | none =>
        obtain ⟨t,ht⟩ := σ.surjective (some i)
        cases t with
        | none => rw [if_pos ht.symm]
        | some j =>
          have hji : j = i := Classical.byContradiction fun h => H ⟨j,i,h,ht⟩
          subst j
          simp [hi] at ht
  rw [Matrix.det_apply, map_sum] at hdet
  have h := (Fintype.sum_of_injective e he (fun t => F (e t)) F hz (fun _ => rfl)).trans hdet
  have h0 : F (e none) = f (m none none * ∏ i, m (some i) (some i)) := by
    simp [F, e, Fintype.prod_option]
  have h1 (i : ι) : F (e (some i)) =
      -f ((m (some i) none * m none (some i)) * ∏ j ∈ Finset.univ.erase i, m (some j) (some j)) := by
    unfold F e
    rw [Equiv.Perm.sign_swap (by simp), Fintype.prod_option, Equiv.swap_apply_left,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Equiv.swap_apply_right]
    simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, map_neg, ← mul_assoc]
    congr 3
    apply Finset.prod_congr rfl
    intro j hj
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using (Finset.mem_erase.mp hj).1)]
  rw [Fintype.sum_option, h0] at h
  simp only [h1, Finset.sum_neg_distrib, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h
