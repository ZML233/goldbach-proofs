import Conjectures.BenGreen.GowersFixed.Separate

-- SPDX-License-Identifier: Apache-2.0

/-!
Adapted from Conjectures.BenGreen.U4Rank. We use arbitrary finite index
types and record which subspaces and matrix corrections are available.
-/
noncomputable section
namespace BGFixed.Side
open scoped BigOperators Matrix

variable {K : Type} [Field K]

set_option maxHeartbeats 1100000 in
lemma odd_partBC_extract {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] {H : Type} [AddCommGroup H] [Fintype H]
    [Finite K] {ε : ℝ} {U' : Geometry K i ε} {V' : Geometry K j ε}
    (R : Rules U' V') (F : H → Matrix i j K) (hF : ∀ x, R.input (F x)) (hodd : ∀ x, F (-x) = -F x)
    (t : ℝ) (ht0 : 0 < t) (he : 0 ≤ ε) (he' : ε ≤ t^4/100)
    (ht1 : t ≤ 1) (A : H → Submodule K (Column i K))
    (B : H → Submodule K (Column j K))
    (hAk : ∀ g, U'.keep (A g)) (hBk : ∀ g, V'.keep (B g))
    (hAsym : ∀ g, A (-g) = A g) (hBsym : ∀ g, B (-g) = B g)
    (hAdim : (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank K (A g) : ℝ)) ≤
      (10 / t) * defectR F)
    (hBdim : (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank K (B g) : ℝ)) ≤
      (10 / t) * defectR F)
    (hAB2 : (∑ x : H, ∑ y : H, (spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) : ℝ)) ≤
      2 * t * defectR F)
    (hAB1_perm : (∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ)) ≤
      2 * t * defectR F) :
    ∃ (V₀ : Submodule K (Column i K))
      (W₀ : Submodule K (Column j K))
      (C : H → Matrix i j K),
      U'.keep V₀ ∧ V'.keep W₀ ∧
      (∃ C' : H → Matrix i j K, (∀ x, R.valid (C' x)) ∧ (∀ x, colSpace (C' x) ≤ A x) ∧
        ∀ x, C x = projMat V₀ * C' x * (projMat W₀)ᵀ) ∧
      (Fintype.card H : ℝ) ^ 2 * (Module.finrank K V₀ : ℝ) ≤ (10 / t ^ 3) * defectR F ∧
      (Fintype.card H : ℝ) ^ 2 * (Module.finrank K W₀ : ℝ) ≤ (10 / t ^ 3) * defectR F ∧
      (∀ S : Submodule K (Column i K), U'.keep S →
        ∑ a : H, (Module.finrank K
          (Submodule.map (projMat V₀).mulVecLin (A a) ⊓
           Submodule.map (projMat V₀).mulVecLin S :
            Submodule K (Column i K)) : ℝ) ≤
          t ^ 2 * (Fintype.card H : ℝ) * (Module.finrank K S : ℝ)) ∧
      (∀ S : Submodule K (Column j K), V'.keep S →
        ∑ a : H, (Module.finrank K
          (Submodule.map (projMat W₀).mulVecLin (B a) ⊓
           Submodule.map (projMat W₀).mulVecLin S :
            Submodule K (Column j K)) : ℝ) ≤
          t ^ 2 * (Fintype.card H : ℝ) * (Module.finrank K S : ℝ)) ∧
      (∀ a, colSpace (C a) ≤ Submodule.map (projMat V₀).mulVecLin (A a)) ∧
      (∀ a, rowSpace (C a) ≤ Submodule.map (projMat W₀).mulVecLin (B a)) ∧
      (∑ a : H, ∑ b : H,
        (spnDist (cob (fun x => projMat V₀ * F x * (projMat W₀)ᵀ - C x) a b)
          (Submodule.map (projMat V₀).mulVecLin (A b))
          (Submodule.map (projMat W₀).mulVecLin (B (a + b))) : ℝ)) ≤ 79 * t * defectR F := by
  have : Nonempty H := ⟨0⟩
  set N : ℝ := (Fintype.card H : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos

  have hJ_exists : ∀ x y : H, ∃ J : Matrix i j K, R.valid J ∧
      colSpace J ≤ A x ∧ rowSpace J ≤ B x ∧
      (spnDist (cob F x y - J) (A y) (B (x + y)) : ℝ) ≤
        spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) +
        spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) +
        2 * ε * (Rdim (A x) + Rdim (A y) + Rdim (B x) + Rdim (B (x+y))) :=
    fun x y => spn_extract R he (R.included (R.minus (R.plus (hF x) (hF y)) (hF (x+y))))
      (hAk x) (hAk y) (hBk x) (hBk (x+y))
  choose J hJvalid hJcol hJrow hJdist using hJ_exists
  have hJdist_sum : ∑ x : H, ∑ y : H, (spnDist (cob F x y - J x y) (A y) (B (x + y)) : ℝ) ≤
      5 * t * defectR F := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      Finset.sum_le_sum (s := Finset.univ) fun y _ => hJdist x y
    simp only [Finset.sum_add_distrib] at hs
    have hp := price_sum (fun g => Rdim (A g)) (fun g => Rdim (B g))
      ht0 ht1 he he' (defectR_nonneg F) hAdim hBdim
    refine le_trans hs (le_trans (add_le_add (add_le_add hAB2 hAB1_perm) hp) ?_)
    exact le_of_eq (by ring)
  obtain ⟨V₀, hV₀k, hV₀1, hV₀2⟩ := exists_min_subspace U' A (t ^ 2)
  obtain ⟨W₀, hW₀k, hW₀1, hW₀2⟩ := exists_min_subspace V' B (t ^ 2)
  have hV₀_dim : N ^ 2 * (Module.finrank K V₀ : ℝ) ≤ (10 / t ^ 3) * defectR F := by
    have hnn : 0 ≤ ∑ a : H, (Module.finrank K (Submodule.map V₀.mkQ (A a)) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : t ^ 2 * N * (Module.finrank K V₀ : ℝ) ≤
        ∑ a : H, (Module.finrank K (A a) : ℝ) := by linarith
    have h2 : t ^ 2 * (N ^ 2 * (Module.finrank K V₀ : ℝ)) ≤ (10 / t) * defectR F := by
      calc t ^ 2 * (N ^ 2 * (Module.finrank K V₀ : ℝ))
          = N * (t ^ 2 * N * (Module.finrank K V₀ : ℝ)) := by ring
        _ ≤ N * ∑ a : H, (Module.finrank K (A a) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hNpos)
        _ ≤ (10 / t) * defectR F := hAdim
    have h3 : N ^ 2 * (Module.finrank K V₀ : ℝ) ≤ ((10 / t) * defectR F) / t ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos ht0)).mpr (by linarith)
    calc N ^ 2 * (Module.finrank K V₀ : ℝ)
        ≤ ((10 / t) * defectR F) / t ^ 2 := h3
      _ = (10 / t ^ 3) * defectR F := by field_simp [ne_of_gt ht0]
  have hW₀_dim : N ^ 2 * (Module.finrank K W₀ : ℝ) ≤ (10 / t ^ 3) * defectR F := by
    have hnn : 0 ≤ ∑ a : H, (Module.finrank K (Submodule.map W₀.mkQ (B a)) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : t ^ 2 * N * (Module.finrank K W₀ : ℝ) ≤
        ∑ a : H, (Module.finrank K (B a) : ℝ) := by linarith
    have h2 : t ^ 2 * (N ^ 2 * (Module.finrank K W₀ : ℝ)) ≤ (10 / t) * defectR F := by
      calc t ^ 2 * (N ^ 2 * (Module.finrank K W₀ : ℝ))
          = N * (t ^ 2 * N * (Module.finrank K W₀ : ℝ)) := by ring
        _ ≤ N * ∑ a : H, (Module.finrank K (B a) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hNpos)
        _ ≤ (10 / t) * defectR F := hBdim
    have h3 : N ^ 2 * (Module.finrank K W₀ : ℝ) ≤ ((10 / t) * defectR F) / t ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos ht0)).mpr (by linarith)
    calc N ^ 2 * (Module.finrank K W₀ : ℝ)
        ≤ ((10 / t) * defectR F) / t ^ 2 := h3
      _ = (10 / t ^ 3) * defectR F := by field_simp [ne_of_gt ht0]
  let P₀ := projMat V₀
  let Q₀ := projMat W₀
  let Abar : H → Submodule K (Column i K) := fun g => Submodule.map P₀.mulVecLin (A g)
  let Bbar : H → Submodule K (Column j K) := fun g => Submodule.map Q₀.mulVecLin (B g)
  have hAbar_inter : ∀ S : Submodule K (Column i K), U'.keep S →
      ∑ a : H, (Module.finrank K
        (Abar a ⊓ Submodule.map P₀.mulVecLin S : Submodule K (Column i K)) : ℝ) ≤
        t ^ 2 * N * (Module.finrank K S : ℝ) := by
    intro S hs
    have h1 : ∀ a : H, Module.finrank K
        (Abar a ⊓ Submodule.map P₀.mulVecLin S : Submodule K (Column i K)) =
        Module.finrank K
          (Submodule.map V₀.mkQ (A a) ⊓ Submodule.map V₀.mkQ S :
            Submodule K ((Column i K) ⧸ V₀)) :=
      fun a => finrank_map_inf_eq_mkQ_of_ker P₀.mulVecLin V₀ (projMat_ker V₀) (A a) S
    have h2 : Module.finrank K (Submodule.map V₀.mkQ S) ≤ Module.finrank K S := by
      have := projDim_def_add_inf V₀ S; omega
    calc ∑ a : H, (Module.finrank K
            (Abar a ⊓ Submodule.map P₀.mulVecLin S : Submodule K (Column i K)) : ℝ)
        = ∑ a : H, (Module.finrank K
            (Submodule.map V₀.mkQ (A a) ⊓ Submodule.map V₀.mkQ S :
              Submodule K ((Column i K) ⧸ V₀)) : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_; exact_mod_cast h1 a
      _ ≤ t ^ 2 * N * (Module.finrank K (Submodule.map V₀.mkQ S) : ℝ) := hV₀2 S hs
      _ ≤ t ^ 2 * N * (Module.finrank K S : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
  have hBbar_inter : ∀ S : Submodule K (Column j K), V'.keep S →
      ∑ a : H, (Module.finrank K
        (Bbar a ⊓ Submodule.map Q₀.mulVecLin S : Submodule K (Column j K)) : ℝ) ≤
        t ^ 2 * N * (Module.finrank K S : ℝ) := by
    intro S hs
    have h1 : ∀ a : H, Module.finrank K
        (Bbar a ⊓ Submodule.map Q₀.mulVecLin S : Submodule K (Column j K)) =
        Module.finrank K
          (Submodule.map W₀.mkQ (B a) ⊓ Submodule.map W₀.mkQ S :
            Submodule K ((Column j K) ⧸ W₀)) :=
      fun a => finrank_map_inf_eq_mkQ_of_ker Q₀.mulVecLin W₀ (projMat_ker W₀) (B a) S
    have h2 : Module.finrank K (Submodule.map W₀.mkQ S) ≤ Module.finrank K S := by
      have := projDim_def_add_inf W₀ S; omega
    calc ∑ a : H, (Module.finrank K
            (Bbar a ⊓ Submodule.map Q₀.mulVecLin S : Submodule K (Column j K)) : ℝ)
        = ∑ a : H, (Module.finrank K
            (Submodule.map W₀.mkQ (B a) ⊓ Submodule.map W₀.mkQ S :
              Submodule K ((Column j K) ⧸ W₀)) : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_; exact_mod_cast h1 a
      _ ≤ t ^ 2 * N * (Module.finrank K (Submodule.map W₀.mkQ S) : ℝ) := hW₀2 S hs
      _ ≤ t ^ 2 * N * (Module.finrank K S : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
  let Jbar : H → H → Matrix i j K := fun a b => P₀ * J a b * Q₀ᵀ
  have hJbar_col : ∀ a b, colSpace (Jbar a b) ≤ Abar a := fun a b => by
    calc colSpace (P₀ * J a b * Q₀ᵀ)
        ≤ colSpace (P₀ * J a b) := colSpace_mul_le _ _
      _ = Submodule.map P₀.mulVecLin (colSpace (J a b)) := colSpace_mul_eq_map _ _
      _ ≤ Submodule.map P₀.mulVecLin (A a) := Submodule.map_mono (hJcol a b)
  have hJbar_row : ∀ a b, rowSpace (Jbar a b) ≤ Bbar a := fun a b => by
    have hr : rowSpace (P₀ * J a b * Q₀ᵀ) = colSpace (Q₀ * (J a b)ᵀ * P₀ᵀ) := by
      unfold rowSpace colSpace
      rw [show (P₀ * J a b * Q₀ᵀ)ᵀ = Q₀ * (J a b)ᵀ * P₀ᵀ by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]]
    rw [hr]
    calc colSpace (Q₀ * (J a b)ᵀ * P₀ᵀ)
        ≤ colSpace (Q₀ * (J a b)ᵀ) := colSpace_mul_le _ _
      _ = Submodule.map Q₀.mulVecLin (rowSpace (J a b)) := colSpace_mul_eq_map _ _
      _ ≤ Submodule.map Q₀.mulVecLin (B a) := Submodule.map_mono (hJrow a b)
  have hJbar_diff_pt : ∀ a b s : H,
      Matrix.rank (Jbar a b - Jbar a s) ≤
        Module.finrank K
          (Abar a ⊓ Submodule.map P₀.mulVecLin (A b ⊔ A s ⊔ A (s - b)) :
            Submodule K (Column i K)) +
        Module.finrank K
          (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B (a + b) ⊔ B (a + s) ⊔ B (s - b)) :
            Submodule K (Column j K)) +
        spnDist (cob F b (s - b)) (A b ⊔ A s) (B (s - b)) +
        spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) +
        spnDist (cob F a b - J a b) (A b) (B (a + b)) +
        spnDist (cob F a s - J a s) (A s) (B (a + s)) := by
    intro a b s
    set X := A b ⊔ A s ⊔ A (s - b)
    set Y := B (a + b) ⊔ B (a + s) ⊔ B (s - b)
    have hcol : colSpace (Jbar a b - Jbar a s) ≤ Abar a :=
      (colSpace_sub_le _ _).trans (sup_le (hJbar_col a b) (hJbar_col a s))
    have hrow : rowSpace (Jbar a b - Jbar a s) ≤ Bbar a :=
      (rowSpace_sub_le _ _).trans (sup_le (hJbar_row a b) (hJbar_row a s))
    have h1 := rank_le_of_colSpace_rowSpace_spnDist (Jbar a b - Jbar a s)
      (X := Submodule.map P₀.mulVecLin X) (Y := Submodule.map Q₀.mulVecLin Y) hcol hrow
    have hJdiff_mat : Jbar a b - Jbar a s = P₀ * (J a b - J a s) * Q₀ᵀ := by
      simp [Jbar, Matrix.mul_sub, Matrix.sub_mul]
    have h2 : spnDist (Jbar a b - Jbar a s) (Submodule.map P₀.mulVecLin X)
        (Submodule.map Q₀.mulVecLin Y) ≤ spnDist (J a b - J a s) X Y := by
      rw [hJdiff_mat]
      exact spnDist_proj_le (J a b - J a s) P₀ Q₀ X Y
    have hcocyc : J a b - J a s =
        (cob F b (s - b) - cob F (a + b) (s - b)) -
        ((cob F a b - J a b) - (cob F a s - J a s)) := by
      unfold cob
      have h1' : b + (s - b) = s := by abel
      have h2' : (a + b) + (s - b) = a + s := by abel
      rw [h1', h2']
      abel
    have h3 : spnDist (J a b - J a s) X Y ≤
        spnDist (cob F b (s - b)) (A b ⊔ A s) (B (s - b)) +
        spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) +
        spnDist (cob F a b - J a b) (A b) (B (a + b)) +
        spnDist (cob F a s - J a s) (A s) (B (a + s)) := by
      rw [hcocyc]
      have ha := spnDist_sub_le (cob F b (s - b) - cob F (a + b) (s - b))
        ((cob F a b - J a b) - (cob F a s - J a s)) X Y
      have hb := spnDist_sub_le (cob F b (s - b)) (cob F (a + b) (s - b)) X Y
      have hc := spnDist_sub_le (cob F a b - J a b) (cob F a s - J a s) X Y
      have hm1 : spnDist (cob F b (s - b)) X Y ≤
          spnDist (cob F b (s - b)) (A b ⊔ A s) (B (s - b)) :=
        spnDist_mono _ le_sup_left le_sup_right
      have hm2 : spnDist (cob F (a + b) (s - b)) X Y ≤
          spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) :=
        spnDist_mono _ le_sup_right le_sup_left
      have hm3 : spnDist (cob F a b - J a b) X Y ≤
          spnDist (cob F a b - J a b) (A b) (B (a + b)) :=
        spnDist_mono _ (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_left)
      have hm4 : spnDist (cob F a s - J a s) X Y ≤
          spnDist (cob F a s - J a s) (A s) (B (a + s)) :=
        spnDist_mono _ (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_left)
      omega
    omega
  have hsum_T1 : ∑ s : H, ∑ a : H, ∑ b : H,
      (Module.finrank K
        (Abar a ⊓ Submodule.map P₀.mulVecLin (A b ⊔ A s ⊔ A (s - b)) :
          Submodule K (Column i K)) : ℝ) ≤ 30 * t * N * defectR F := by
    have h1 : ∀ s b : H, ∑ a : H,
        (Module.finrank K
          (Abar a ⊓ Submodule.map P₀.mulVecLin (A b ⊔ A s ⊔ A (s - b)) :
            Submodule K (Column i K)) : ℝ) ≤
        t ^ 2 * N * ((Module.finrank K (A b) : ℝ) +
          (Module.finrank K (A s) : ℝ) + (Module.finrank K (A (s - b)) : ℝ)) := by
      intro s b
      refine (hAbar_inter (A b ⊔ A s ⊔ A (s - b))
        (U'.sup (U'.sup (hAk _) (hAk _)) (hAk _))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle : Module.finrank K (A b ⊔ A s ⊔ A (s - b) : Submodule K (Column i K)) ≤
          Module.finrank K (A b) + Module.finrank K (A s) +
          Module.finrank K (A (s - b)) := by
        have h1' := finrank_sup_le (A b ⊔ A s) (A (s - b))
        have h2' := finrank_sup_le (A b) (A s)
        omega
      exact_mod_cast hle
    have h2 : ∑ s : H, ∑ b : H, ((Module.finrank K (A b) : ℝ) +
        (Module.finrank K (A s) : ℝ) + (Module.finrank K (A (s - b)) : ℝ)) =
        3 * N * ∑ g : H, (Module.finrank K (A g) : ℝ) := by
      simp only [Finset.sum_add_distrib]
      have ha : ∑ _s : H, ∑ b : H, (Module.finrank K (A b) : ℝ) =
          N * ∑ g : H, (Module.finrank K (A g) : ℝ) := by simp [N]
      have hb : ∑ s : H, ∑ _b : H, (Module.finrank K (A s) : ℝ) =
          N * ∑ g : H, (Module.finrank K (A g) : ℝ) := by simp [N, Finset.mul_sum]
      have hc : ∑ s : H, ∑ b : H, (Module.finrank K (A (s - b)) : ℝ) =
          N * ∑ g : H, (Module.finrank K (A g) : ℝ) := by
        calc ∑ s : H, ∑ b : H, (Module.finrank K (A (s - b)) : ℝ)
            = ∑ _s : H, ∑ g : H, (Module.finrank K (A g) : ℝ) :=
              Finset.sum_congr rfl fun s _ => Fintype.sum_equiv (Equiv.subLeft s) _ _ fun _ => rfl
          _ = N * ∑ g : H, (Module.finrank K (A g) : ℝ) := by simp [N]
      rw [ha, hb, hc]; ring
    calc ∑ s : H, ∑ a : H, ∑ b : H, _
        = ∑ s : H, ∑ b : H, ∑ a : H, _ :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ ≤ ∑ s : H, ∑ b : H, t ^ 2 * N * ((Module.finrank K (A b) : ℝ) +
            (Module.finrank K (A s) : ℝ) + (Module.finrank K (A (s - b)) : ℝ)) :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => h1 s b
      _ = t ^ 2 * N * (3 * N * ∑ g : H, (Module.finrank K (A g) : ℝ)) := by
          simp only [← Finset.mul_sum, h2]
      _ = 3 * t ^ 2 * N * (N * ∑ g : H, (Module.finrank K (A g) : ℝ)) := by ring
      _ ≤ 3 * t ^ 2 * N * ((10 / t) * defectR F) :=
          mul_le_mul_of_nonneg_left hAdim (by positivity)
      _ = 30 * t * N * defectR F := by field_simp [ne_of_gt ht0]; ring
  have hsum_T2 : ∑ s : H, ∑ a : H, ∑ b : H,
      (Module.finrank K
        (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B (a + b) ⊔ B (a + s) ⊔ B (s - b)) :
          Submodule K (Column j K)) : ℝ) ≤ 30 * t * N * defectR F := by
    have hreidx : (∑ s : H, ∑ a : H, ∑ b : H,
        (Module.finrank K
          (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B (a + b) ⊔ B (a + s) ⊔ B (s - b)) :
            Submodule K (Column j K)) : ℝ)) =
        ∑ u : H, ∑ v : H, ∑ a : H,
          (Module.finrank K
            (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B u ⊔ B v ⊔ B (v - u)) :
              Submodule K (Column j K)) : ℝ) := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
        ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      let e : (H × H) × H ≃ (H × H) × H :=
        { toFun := fun p => ((p.1.2 + p.2, p.1.2 + p.1.1), p.1.2)
          invFun := fun q => ((q.1.2 - q.2, q.2), q.1.1 - q.2)
          left_inv := fun ⟨⟨s, a⟩, b⟩ => by ext <;> dsimp <;> abel
          right_inv := fun ⟨⟨u, v⟩, a⟩ => by ext <;> dsimp <;> abel }
      refine Fintype.sum_equiv e _ _ fun ⟨⟨s, a⟩, b⟩ => ?_
      change (Module.finrank K
          (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B (a + b) ⊔ B (a + s) ⊔ B (s - b)) :
            Submodule K (Column j K)) : ℝ) =
        (Module.finrank K
          (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B (a + b) ⊔ B (a + s) ⊔ B (a + s - (a + b))) :
            Submodule K (Column j K)) : ℝ)
      have hsub : a + s - (a + b) = s - b := by abel
      rw [hsub]
    rw [hreidx]
    have h1 : ∀ u v : H, ∑ a : H,
        (Module.finrank K
          (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B u ⊔ B v ⊔ B (v - u)) :
            Submodule K (Column j K)) : ℝ) ≤
        t ^ 2 * N * ((Module.finrank K (B u) : ℝ) +
          (Module.finrank K (B v) : ℝ) + (Module.finrank K (B (v - u)) : ℝ)) := by
      intro u v
      refine (hBbar_inter (B u ⊔ B v ⊔ B (v - u))
        (V'.sup (V'.sup (hBk _) (hBk _)) (hBk _))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle : Module.finrank K (B u ⊔ B v ⊔ B (v - u) : Submodule K (Column j K)) ≤
          Module.finrank K (B u) + Module.finrank K (B v) +
          Module.finrank K (B (v - u)) := by
        have h1' := finrank_sup_le (B u ⊔ B v) (B (v - u))
        have h2' := finrank_sup_le (B u) (B v)
        omega
      exact_mod_cast hle
    have h2 : ∑ u : H, ∑ v : H, ((Module.finrank K (B u) : ℝ) +
        (Module.finrank K (B v) : ℝ) + (Module.finrank K (B (v - u)) : ℝ)) =
        3 * N * ∑ g : H, (Module.finrank K (B g) : ℝ) := by
      simp only [Finset.sum_add_distrib]
      have ha : ∑ u : H, ∑ _v : H, (Module.finrank K (B u) : ℝ) =
          N * ∑ g : H, (Module.finrank K (B g) : ℝ) := by simp [N, Finset.mul_sum]
      have hb : ∑ _u : H, ∑ v : H, (Module.finrank K (B v) : ℝ) =
          N * ∑ g : H, (Module.finrank K (B g) : ℝ) := by simp [N]
      have hc : ∑ u : H, ∑ v : H, (Module.finrank K (B (v - u)) : ℝ) =
          N * ∑ g : H, (Module.finrank K (B g) : ℝ) := by
        calc ∑ u : H, ∑ v : H, (Module.finrank K (B (v - u)) : ℝ)
            = ∑ _u : H, ∑ g : H, (Module.finrank K (B g) : ℝ) :=
              Finset.sum_congr rfl fun u _ => Fintype.sum_equiv (Equiv.subRight u) _ _ fun _ => rfl
          _ = N * ∑ g : H, (Module.finrank K (B g) : ℝ) := by simp [N]
      rw [ha, hb, hc]; ring
    calc ∑ u : H, ∑ v : H, ∑ a : H, _
        ≤ ∑ u : H, ∑ v : H, t ^ 2 * N * ((Module.finrank K (B u) : ℝ) +
            (Module.finrank K (B v) : ℝ) + (Module.finrank K (B (v - u)) : ℝ)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h1 u v
      _ = t ^ 2 * N * (3 * N * ∑ g : H, (Module.finrank K (B g) : ℝ)) := by
          simp only [← Finset.mul_sum, h2]
      _ = 3 * t ^ 2 * N * (N * ∑ g : H, (Module.finrank K (B g) : ℝ)) := by ring
      _ ≤ 3 * t ^ 2 * N * ((10 / t) * defectR F) :=
          mul_le_mul_of_nonneg_left hBdim (by positivity)
      _ = 30 * t * N * defectR F := by field_simp [ne_of_gt ht0]; ring
  have hsum_T3 : ∑ s : H, ∑ a : H, ∑ b : H,
      (spnDist (cob F b (s - b)) (A b ⊔ A s) (B (s - b)) : ℝ) ≤ 2 * t * N * defectR F := by
    have hreidx : (∑ s : H, ∑ _a : H, ∑ b : H,
        (spnDist (cob F b (s - b)) (A b ⊔ A s) (B (s - b)) : ℝ)) =
        N * ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Fintype.sum_equiv (Equiv.neg H) _ _ fun s => ?_
      have h1 : b + (-s) = -(s - b) := by abel
      have h2 : cob F b (-s) = cob F b (s - b) := by
        have := cob_odd_symm_neg_sum hodd b (s - b)
        have h3 : -b - (s - b) = -s := by abel
        rw [h3] at this
        exact this
      simp only [Equiv.neg_apply]
      rw [h2, h1, hAsym s, hBsym (s - b)]
    rw [hreidx]
    calc N * ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) : ℝ)
        ≤ N * (2 * t * defectR F) := mul_le_mul_of_nonneg_left hAB2 (le_of_lt hNpos)
      _ = 2 * t * N * defectR F := by ring
  have hsum_T4 : ∑ s : H, ∑ a : H, ∑ b : H,
      (spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) : ℝ) ≤
      2 * t * N * defectR F := by
    have hreidx : (∑ s : H, ∑ a : H, ∑ b : H,
        (spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) : ℝ)) =
        N * ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ) := by
      calc (∑ s : H, ∑ a : H, ∑ b : H,
              (spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) : ℝ))
          = ∑ b : H, ∑ x : H, ∑ y : H,
              (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ) := by
            rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
              ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
            let e : (H × H) × H ≃ (H × H) × H :=
              { toFun := fun p => ((p.2, p.1.2 + p.2), p.1.1 - p.2)
                invFun := fun q => ((q.2 + q.1.1, q.1.2 - q.1.1), q.1.1)
                left_inv := fun ⟨⟨s, a⟩, b⟩ => by ext <;> dsimp <;> abel
                right_inv := fun ⟨⟨b, x⟩, y⟩ => by ext <;> dsimp <;> abel }
            refine Fintype.sum_equiv e _ _ fun ⟨⟨s, a⟩, b⟩ => ?_
            have h1 : (a + b) + (s - b) = a + s := by abel
            simp only [e, Equiv.coe_fn_mk, h1]
        _ = N * ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ) := by
            simp [N]
    rw [hreidx]
    calc N * ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ)
        ≤ N * (2 * t * defectR F) := mul_le_mul_of_nonneg_left hAB1_perm (le_of_lt hNpos)
      _ = 2 * t * N * defectR F := by ring
  have hsum_T5 : ∑ _s : H, ∑ a : H, ∑ b : H,
      (spnDist (cob F a b - J a b) (A b) (B (a + b)) : ℝ) ≤ 5 * t * N * defectR F := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc N * ∑ a : H, ∑ b : H, (spnDist (cob F a b - J a b) (A b) (B (a + b)) : ℝ)
        ≤ N * (5 * t * defectR F) := mul_le_mul_of_nonneg_left hJdist_sum (le_of_lt hNpos)
      _ = 5 * t * N * defectR F := by ring
  have hsum_T6 : ∑ s : H, ∑ a : H, ∑ _b : H,
      (spnDist (cob F a s - J a s) (A s) (B (a + s)) : ℝ) ≤ 5 * t * N * defectR F := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    calc N * ∑ a : H, ∑ s : H, (spnDist (cob F a s - J a s) (A s) (B (a + s)) : ℝ)
        ≤ N * (5 * t * defectR F) := mul_le_mul_of_nonneg_left hJdist_sum (le_of_lt hNpos)
      _ = 5 * t * N * defectR F := by ring
  have hJbar_tot : ∑ s : H, ∑ a : H, ∑ b : H, (Matrix.rank (Jbar a b - Jbar a s) : ℝ) ≤
      N * (74 * t * defectR F) := by
    have hsum_le : ∑ s : H, ∑ a : H, ∑ b : H, (Matrix.rank (Jbar a b - Jbar a s) : ℝ) ≤
        (∑ s : H, ∑ a : H, ∑ b : H,
          (Module.finrank K
            (Abar a ⊓ Submodule.map P₀.mulVecLin (A b ⊔ A s ⊔ A (s - b)) :
              Submodule K (Column i K)) : ℝ)) +
        (∑ s : H, ∑ a : H, ∑ b : H,
          (Module.finrank K
            (Bbar a ⊓ Submodule.map Q₀.mulVecLin (B (a + b) ⊔ B (a + s) ⊔ B (s - b)) :
              Submodule K (Column j K)) : ℝ)) +
        (∑ s : H, ∑ a : H, ∑ b : H,
          (spnDist (cob F b (s - b)) (A b ⊔ A s) (B (s - b)) : ℝ)) +
        (∑ s : H, ∑ a : H, ∑ b : H,
          (spnDist (cob F (a + b) (s - b)) (A (s - b)) (B (a + b) ⊔ B (a + s)) : ℝ)) +
        (∑ _s : H, ∑ a : H, ∑ b : H,
          (spnDist (cob F a b - J a b) (A b) (B (a + b)) : ℝ)) +
        (∑ s : H, ∑ a : H, ∑ _b : H,
          (spnDist (cob F a s - J a s) (A s) (B (a + s)) : ℝ)) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        by exact_mod_cast hJbar_diff_pt a b s
    linarith
  obtain ⟨s₀, hs₀⟩ := exists_le_of_sum_le
    (fun s => ∑ a : H, ∑ b : H, (Matrix.rank (Jbar a b - Jbar a s) : ℝ))
    (74 * t * defectR F) hJbar_tot
  let C : H → Matrix i j K := fun a => Jbar a s₀
  refine ⟨V₀, W₀, C, hV₀k, hW₀k, ⟨fun a => J a s₀, fun a => hJvalid a s₀, fun a => hJcol a s₀,
    fun _ => rfl⟩, hV₀_dim, hW₀_dim, hAbar_inter, hBbar_inter,
    fun a => hJbar_col a s₀, fun a => hJbar_row a s₀, ?_⟩
  have hFtilde_spn : ∀ a b : H,
      spnDist (cob (fun x => P₀ * F x * Q₀ᵀ - C x) a b) (Abar b) (Bbar (a + b)) ≤
        spnDist (cob F a b - J a b) (A b) (B (a + b)) + Matrix.rank (Jbar a b - Jbar a s₀) := by
    intro a b
    have hdecomp : cob (fun x => P₀ * F x * Q₀ᵀ - C x) a b =
        (P₀ * (cob F a b - J a b) * Q₀ᵀ + (Jbar a b - Jbar a s₀)) + (-C b + C (a + b)) := by
      simp only [cob, Jbar, C, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hdecomp]
    have h1 := spnDist_add_le (P₀ * (cob F a b - J a b) * Q₀ᵀ + (Jbar a b - Jbar a s₀))
      (-C b + C (a + b)) (Abar b) (Bbar (a + b))
    have h2 := spnDist_add_le (P₀ * (cob F a b - J a b) * Q₀ᵀ) (Jbar a b - Jbar a s₀)
      (Abar b) (Bbar (a + b))
    have h3 := spnDist_add_le (-C b) (C (a + b)) (Abar b) (Bbar (a + b))
    have hz1 : spnDist (-C b) (Abar b) (Bbar (a + b)) = 0 :=
      spnDist_eq_zero_of_colSpace_le _ (by rw [colSpace_neg_eq]; exact hJbar_col b s₀) _
    have hz2 : spnDist (C (a + b)) (Abar b) (Bbar (a + b)) = 0 :=
      spnDist_eq_zero_of_rowSpace_le _ _ (hJbar_row (a + b) s₀)
    have hp1 : spnDist (P₀ * (cob F a b - J a b) * Q₀ᵀ) (Abar b) (Bbar (a + b)) ≤
        spnDist (cob F a b - J a b) (A b) (B (a + b)) :=
      spnDist_proj_le _ P₀ Q₀ (A b) (B (a + b))
    have hp2 : spnDist (Jbar a b - Jbar a s₀) (Abar b) (Bbar (a + b)) ≤
        Matrix.rank (Jbar a b - Jbar a s₀) := spnDist_le_rank _ _ _
    omega
  calc ∑ a : H, ∑ b : H,
        (spnDist (cob (fun x => P₀ * F x * Q₀ᵀ - C x) a b) (Abar b) (Bbar (a + b)) : ℝ)
      ≤ ∑ a : H, ∑ b : H, ((spnDist (cob F a b - J a b) (A b) (B (a + b)) : ℝ) +
          (Matrix.rank (Jbar a b - Jbar a s₀) : ℝ)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          exact_mod_cast hFtilde_spn a b
    _ = (∑ a : H, ∑ b : H, (spnDist (cob F a b - J a b) (A b) (B (a + b)) : ℝ)) +
        (∑ a : H, ∑ b : H, (Matrix.rank (Jbar a b - Jbar a s₀) : ℝ)) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 5 * t * defectR F + 74 * t * defectR F := add_le_add hJdist_sum hs₀
    _ = 79 * t * defectR F := by ring

end BGFixed.Side

end

/-!
Adapted from Conjectures.BenGreen.U4Rank. We use arbitrary finite index
types and record which subspaces and matrix corrections are available.
-/
noncomputable section
namespace BGFixed.Side
open scoped BigOperators Matrix

variable {K : Type} [Field K]

set_option maxHeartbeats 950000 in
lemma odd_reduce (h2ne : (2 : K) ≠ 0) {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] {H : Type}
    [AddCommGroup H] [Fintype H]
    [Finite K] {ε : ℝ} {U' : Geometry K i ε} {V' : Geometry K j ε}
    (R : Rules U' V') (F : H → Matrix i j K) (hF : ∀ x, R.input (F x)) (hodd : ∀ x, F (-x) = -F x)
    (t : ℝ) (ht0 : 0 < t) (he : 0 ≤ ε) (he' : ε ≤ t^4/100) (ht1 : t ≤ 1) :

    ∃ (V₀ : SpaceOf K i) (W₀ : SpaceOf K j) (D : H → Matrix i j K),
      U'.keep V₀ ∧ V'.keep W₀ ∧ (∀ x, R.valid (D x)) ∧ (∀ x, D (-x) = -D x) ∧
      (Fintype.card H : ℝ) ^ 2 * (Rdim V₀ + Rdim W₀) ≤ 20 / t^3 * defectR F ∧
      (Fintype.card H : ℝ) * (∑ x : H, Rrank (F x - D x)) ≤ 10 / t * defectR F ∧
      defectR (fun x => projMat V₀ * D x * (projMat W₀)ᵀ) ≤ 662 * t * defectR F := by
  set N : ℝ := (Fintype.card H : ℝ)
  set half : K := (2 : K)⁻¹
  have hhalf_ne : half ≠ 0 := inv_ne_zero h2ne
  obtain ⟨A, B, hAk, hBk, hAsym, hBsym, hAdim, hBdim, hAB2, hAB1_perm⟩ :=
    odd_partA_merged R F hF hodd t ht0 ht1
  obtain ⟨V₀, W₀, C, hkV, hkW, ⟨C',hc',hcol',hc_eq⟩,
    hV₀_dim, hW₀_dim, hAbar_inter, hBbar_inter, _, _, hFtilde_sum⟩ :=
    odd_partBC_extract R F hF hodd t ht0 he he' ht1 A B hAk hBk hAsym hBsym hAdim hBdim hAB2 hAB1_perm
  let P₀ := projMat V₀
  let Q₀ := projMat W₀
  let Abar : H → Submodule K (Column i K) := fun g => Submodule.map P₀.mulVecLin (A g)
  let Bbar : H → Submodule K (Column j K) := fun g => Submodule.map Q₀.mulVecLin (B g)
  have hAbar_sym : ∀ g, Abar (-g) = Abar g := fun g => by simp [Abar, hAsym g]
  have hBbar_sym : ∀ g, Bbar (-g) = Bbar g := fun g => by simp [Bbar, hBsym g]
  let Ftilde : H → Matrix i j K := fun a => P₀ * F a * Q₀ᵀ - C a
  let F₁ : H → Matrix i j K := fun a => half • (Ftilde a - Ftilde (-a))
  have hF₁_odd : ∀ a, F₁ (-a) = -F₁ a := fun a => by
    simp only [F₁, neg_neg, ← smul_neg, neg_sub]
  have hC_odd_eq : ∀ a, F₁ a = P₀ * F a * Q₀ᵀ - half • (C a - C (-a)) := fun a => by
    have h2 : half + half = (1 : K) := by
      have : (2 : K) * half = 1 := mul_inv_cancel₀ h2ne
      rw [two_mul] at this
      exact this
    have hPF : P₀ * F (-a) * Q₀ᵀ = -(P₀ * F a * Q₀ᵀ) := by
      rw [hodd a, Matrix.mul_neg, Matrix.neg_mul]
    simp only [F₁, Ftilde, hPF]
    have hsplit : (P₀ * F a * Q₀ᵀ - C a) - (-(P₀ * F a * Q₀ᵀ) - C (-a)) =
        (P₀ * F a * Q₀ᵀ + P₀ * F a * Q₀ᵀ) - (C a - C (-a)) := by abel
    rw [hsplit, smul_sub, smul_add, ← add_smul, h2, one_smul]

  let D (x : H) := F x - half • (C' x - C' (-x))
  refine ⟨V₀,W₀,D,hkV,hkW,fun x =>
    R.sub (R.included (hF x)) (R.scale (R.sub (hc' x) (hc' (-x))) half),?_,?_,?_,?_⟩
  · intro x
    simp only [D,hodd x,neg_neg,← neg_sub (C' x),smul_neg]
    abel
  · rw [mul_add]
    exact (add_le_add hV₀_dim hW₀_dim).trans (le_of_eq (by ring))
  · refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_))
      (Nat.cast_nonneg _)) hAdim
    simp only [D, sub_sub_cancel]
    unfold Rrank
    apply Nat.cast_le.mpr
    apply Submodule.finrank_mono
    refine (colSpace_smul_le _ _).trans ((colSpace_sub_le _ _).trans ?_)
    exact sup_le (hcol' x) (by rw [← hAsym x]; exact hcol' (-x))
  · have hrepr : (fun x => projMat V₀ * D x * (projMat W₀)ᵀ) = F₁ := by
      funext x
      rw [hC_odd_eq x, hc_eq x, hc_eq (-x)]
      simp only [D,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,P₀,Q₀]
    rw [hrepr]
    have hF₁_spn_base : ∑ a : H, ∑ b : H,
        (spnDist (cob F₁ a b) (Abar b) (Bbar (a + b)) : ℝ) ≤ 158 * t * defectR F := by
      have hpt : ∀ a b : H, spnDist (cob F₁ a b) (Abar b) (Bbar (a + b)) ≤
          spnDist (cob Ftilde a b) (Abar b) (Bbar (a + b)) +
          spnDist (cob Ftilde (-a) (-b)) (Abar (-b)) (Bbar (-a + -b)) := by
        intro a b
        have hcob : cob F₁ a b = half • (cob Ftilde a b - cob Ftilde (-a) (-b)) := by
          simp only [cob, F₁, ← smul_add, ← smul_sub]
          congr 1
          have h1 : -(a + b) = -a + -b := by abel
          rw [h1]
          abel
        rw [hcob, spnDist_smul hhalf_ne]
        have hneg : -a + -b = -(a + b) := by abel
        rw [hneg, hAbar_sym b, hBbar_sym (a + b)]
        exact spnDist_sub_le _ _ _ _
      have hneg_sum : (∑ a : H, ∑ b : H,
          (spnDist (cob Ftilde (-a) (-b)) (Abar (-b)) (Bbar (-a + -b)) : ℝ)) =
          ∑ a : H, ∑ b : H, (spnDist (cob Ftilde a b) (Abar b) (Bbar (a + b)) : ℝ) := by
        refine Fintype.sum_equiv (Equiv.neg H) _ _ fun a => ?_
        exact Fintype.sum_equiv (Equiv.neg H) _ _ fun b => rfl
      calc ∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar b) (Bbar (a + b)) : ℝ)
          ≤ ∑ a : H, ∑ b : H, ((spnDist (cob Ftilde a b) (Abar b) (Bbar (a + b)) : ℝ) +
              (spnDist (cob Ftilde (-a) (-b)) (Abar (-b)) (Bbar (-a + -b)) : ℝ)) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by exact_mod_cast hpt a b
        _ = (∑ a : H, ∑ b : H, (spnDist (cob Ftilde a b) (Abar b) (Bbar (a + b)) : ℝ)) +
            (∑ a : H, ∑ b : H, (spnDist (cob Ftilde (-a) (-b)) (Abar (-b)) (Bbar (-a + -b)) : ℝ)) := by
            simp only [Finset.sum_add_distrib]
        _ = 2 * ∑ a : H, ∑ b : H, (spnDist (cob Ftilde a b) (Abar b) (Bbar (a + b)) : ℝ) := by
            rw [hneg_sum]; ring
        _ ≤ 2 * (79 * t * defectR F) := mul_le_mul_of_nonneg_left hFtilde_sum (by norm_num)
        _ = 158 * t * defectR F := by ring
    have hs_ab : ∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar a) (Bbar b) : ℝ) ≤
        158 * t * defectR F := by
      have heq : (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar a) (Bbar b) : ℝ)) =
          ∑ x : H, ∑ y : H, (spnDist (cob F₁ x y) (Abar y) (Bbar (x + y)) : ℝ) := by
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        let e : H × H ≃ H × H :=
          { toFun := fun p => (-p.1 - p.2, p.1)
            invFun := fun q => (q.2, -q.1 - q.2)
            left_inv := fun ⟨a, b⟩ => Prod.ext rfl (by dsimp only; abel)
            right_inv := fun ⟨x, y⟩ => Prod.ext (by dsimp only; abel) rfl }
        refine Fintype.sum_equiv e _ _ fun ⟨a, b⟩ => ?_
        have h1 : (-a - b) + a = -b := by abel
        have h2 : cob F₁ (-a - b) a = cob F₁ a b := by
          rw [cob_odd_comm, cob_odd_symm_neg_sum hF₁_odd]
        simp only [e, Equiv.coe_fn_mk]
        rw [h1, h2, hBbar_sym b]
      rw [heq]; exact hF₁_spn_base
    have hs_cb : ∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar (-a - b)) (Bbar b) : ℝ) ≤
        158 * t * defectR F := by
      have heq : (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar (-a - b)) (Bbar b) : ℝ)) =
          ∑ x : H, ∑ y : H, (spnDist (cob F₁ x y) (Abar y) (Bbar (x + y)) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        let e : H ≃ H :=
          { toFun := fun b => -a - b
            invFun := fun y => -a - y
            left_inv := fun b => by
              dsimp only
              rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, ← add_assoc,
                neg_add_cancel, zero_add]
            right_inv := fun y => by
              dsimp only
              rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, ← add_assoc,
                neg_add_cancel, zero_add] }
        refine Fintype.sum_equiv e _ _ fun b => ?_
        have h1 : a + (-a - b) = -b := by abel
        simp only [e, Equiv.coe_fn_mk]
        rw [cob_odd_symm_neg_sum hF₁_odd, h1, hBbar_sym b]
      rw [heq]; exact hF₁_spn_base
    have hs_ac : ∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar a) (Bbar (-a - b)) : ℝ) ≤
        158 * t * defectR F := by
      have heq : (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar a) (Bbar (-a - b)) : ℝ)) =
          ∑ x : H, ∑ y : H, (spnDist (cob F₁ x y) (Abar y) (Bbar (x + y)) : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        have h1 : -a - b = -(b + a) := by abel
        rw [cob_odd_comm F₁ b a, h1, hBbar_sym (b + a)]
      rw [heq]; exact hF₁_spn_base
    have hs_bc : ∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar b) (Bbar (-a - b)) : ℝ) ≤
        158 * t * defectR F := by
      have heq : (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar b) (Bbar (-a - b)) : ℝ)) =
          ∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar b) (Bbar (a + b)) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have h1 : -a - b = -(a + b) := by abel
        rw [h1, hBbar_sym (a + b)]
      rw [heq]; exact hF₁_spn_base
    have hi_A : ∑ a : H, ∑ b : H,
        (Module.finrank K (Abar a ⊓ Abar b : Submodule K (Column i K)) : ℝ) ≤
        10 * t * defectR F := by
      calc ∑ a : H, ∑ b : H,
            (Module.finrank K (Abar a ⊓ Abar b : Submodule K (Column i K)) : ℝ)
          = ∑ b : H, ∑ a : H,
            (Module.finrank K (Abar a ⊓ Abar b : Submodule K (Column i K)) : ℝ) :=
            Finset.sum_comm
        _ ≤ ∑ b : H, t ^ 2 * N * (Module.finrank K (A b) : ℝ) :=
            Finset.sum_le_sum fun b _ => hAbar_inter (A b) (hAk b)
        _ = t ^ 2 * (N * ∑ b : H, (Module.finrank K (A b) : ℝ)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ t ^ 2 * ((10 / t) * defectR F) := mul_le_mul_of_nonneg_left hAdim (by positivity)
        _ = 10 * t * defectR F := by field_simp [ne_of_gt ht0]
    have hi_Ac : ∑ a : H, ∑ b : H,
        (Module.finrank K
          (Abar a ⊓ Abar (-a - b) : Submodule K (Column i K)) : ℝ) ≤
        10 * t * defectR F := by
      have heq : (∑ a : H, ∑ b : H,
          (Module.finrank K
            (Abar a ⊓ Abar (-a - b) : Submodule K (Column i K)) : ℝ)) =
          ∑ a : H, ∑ c : H,
            (Module.finrank K (Abar a ⊓ Abar c : Submodule K (Column i K)) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Fintype.sum_equiv (Equiv.subLeft (-a)) _ _ fun _ => rfl
      rw [heq]; exact hi_A
    have hi_Bc : ∑ a : H, ∑ b : H,
        (Module.finrank K
          (Bbar b ⊓ Bbar (-a - b) : Submodule K (Column j K)) : ℝ) ≤
        10 * t * defectR F := by
      have heq : (∑ a : H, ∑ b : H,
          (Module.finrank K
            (Bbar b ⊓ Bbar (-a - b) : Submodule K (Column j K)) : ℝ)) =
          ∑ c : H, ∑ b : H,
            (Module.finrank K (Bbar b ⊓ Bbar c : Submodule K (Column j K)) : ℝ) := by
        rw [Finset.sum_comm]
        calc ∑ b : H, ∑ a : H,
              (Module.finrank K
                (Bbar b ⊓ Bbar (-a - b) : Submodule K (Column j K)) : ℝ)
            = ∑ b : H, ∑ c : H,
              (Module.finrank K
                (Bbar b ⊓ Bbar c : Submodule K (Column j K)) : ℝ) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              let e : H ≃ H :=
                { toFun := fun a => -a - b
                  invFun := fun c => -c - b
                  left_inv := fun a => by
                    dsimp only
                    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, add_assoc, add_neg_cancel, add_zero]
                  right_inv := fun c => by
                    dsimp only
                    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, add_assoc, add_neg_cancel, add_zero] }
              exact Fintype.sum_equiv e _ _ fun _ => rfl
          _ = ∑ c : H, ∑ b : H,
              (Module.finrank K
                (Bbar b ⊓ Bbar c : Submodule K (Column j K)) : ℝ) := Finset.sum_comm
      rw [heq]
      calc ∑ c : H, ∑ b : H,
            (Module.finrank K (Bbar b ⊓ Bbar c : Submodule K (Column j K)) : ℝ)
          ≤ ∑ c : H, t ^ 2 * N * (Module.finrank K (B c) : ℝ) :=
            Finset.sum_le_sum fun c _ => hBbar_inter (B c) (hBk c)
        _ = t ^ 2 * (N * ∑ c : H, (Module.finrank K (B c) : ℝ)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ t ^ 2 * ((10 / t) * defectR F) := mul_le_mul_of_nonneg_left hBdim (by positivity)
        _ = 10 * t * defectR F := by field_simp [ne_of_gt ht0]
    have hpt_all : ∀ a b : H, (Matrix.rank (cob F₁ a b) : ℝ) ≤
        (spnDist (cob F₁ a b) (Abar a) (Bbar b) : ℝ) +
        (spnDist (cob F₁ a b) (Abar (-a - b)) (Bbar b) : ℝ) +
        (spnDist (cob F₁ a b) (Abar a) (Bbar (-a - b)) : ℝ) +
        (spnDist (cob F₁ a b) (Abar b) (Bbar (-a - b)) : ℝ) +
        (Module.finrank K (Abar a ⊓ Abar (-a - b) : Submodule K (Column i K)) : ℝ) +
        (Module.finrank K (Abar a ⊓ Abar b : Submodule K (Column i K)) : ℝ) +
        (Module.finrank K (Bbar b ⊓ Bbar (-a - b) : Submodule K (Column j K)) : ℝ) :=
      fun a b => by
        exact_mod_cast rank_le_four_spnDist (cob F₁ a b) (Abar a) (Abar b) (Abar (-a - b))
          (Bbar b) (Bbar (-a - b))
    have hsum_all : defectR F₁ ≤
        (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar a) (Bbar b) : ℝ)) +
        (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar (-a - b)) (Bbar b) : ℝ)) +
        (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar a) (Bbar (-a - b)) : ℝ)) +
        (∑ a : H, ∑ b : H, (spnDist (cob F₁ a b) (Abar b) (Bbar (-a - b)) : ℝ)) +
        (∑ a : H, ∑ b : H, (Module.finrank K
          (Abar a ⊓ Abar (-a - b) : Submodule K (Column i K)) : ℝ)) +
        (∑ a : H, ∑ b : H, (Module.finrank K
          (Abar a ⊓ Abar b : Submodule K (Column i K)) : ℝ)) +
        (∑ a : H, ∑ b : H, (Module.finrank K
          (Bbar b ⊓ Bbar (-a - b) : Submodule K (Column j K)) : ℝ)) := by
      unfold defectR
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt_all a b
    linarith

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open scoped BigOperators Matrix
open Module

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

  {H : Type} [AddCommGroup H] [Fintype H] {ε : ℝ} {U : Geometry K I ε} {V : Geometry K J ε}

lemma odd_correct [Finite K] (h2 : (2:K) ≠ 0) (R : Rules U V) (F : H → Matrix I J K)
    (hF : ∀ x, R.input (F x)) (hodd : ∀ x, F (-x) = -F x)
    (t : ℝ) (ht0 : 0 < t) (he : 0 ≤ ε) (he' : ε ≤ t^4/100) (ht1 : t ≤ 1) :
    ∃ G : H → Matrix I J K, (∀ x, R.valid (G x)) ∧ (∀ x, G (-x) = -G x) ∧
      (Fintype.card H : ℝ) * (∑ x, Rrank (F x - G x)) ≤ 30 / t^3 * defectR F ∧
      defectR G ≤ 663 * t * defectR F := by
  obtain ⟨A,B,D,ha,hb,hd,ho,hdim,hdist,hdef⟩ := odd_reduce h2 R F hF hodd t ht0 he he' ht1
  obtain ⟨P,hp,ha',hp'⟩ := U.cut ha
  obtain ⟨Q,hq,hb',hq'⟩ := V.cut hb
  have hr := defectR_nonneg F
  refine ⟨fun x => P * D x * Qᵀ, fun x => R.apply (hd x) hp hq, ?_, ?_, ?_⟩
  · intro x
    simp only [ho,Matrix.mul_neg,Matrix.neg_mul]
  · have h : t^3 ≤ t := pow_le_of_le_one ht0.le ht1 (by decide)
    have h' := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (show (0:ℝ) ≤ 10 by norm_num) (pow_pos ht0 3) h) hr
    refine (cut_dist F D hp' hq').trans ((add_le_add hdim (hdist.trans h')).trans ?_)
    exact le_of_eq (by ring)
  · refine (cut_price D ha' hb').trans ((add_le_add hdef (mul_le_mul_of_nonneg_left hdim he)).trans ?_)
    have hl : ε * (20 / t^3 * defectR F) ≤ t * defectR F := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hr
      rw [← mul_div_assoc,div_le_iff₀ (pow_pos ht0 3)]
      linarith only [he',pow_nonneg ht0.le 4]
    linarith only [hl]

end BGFixed.Side

end
