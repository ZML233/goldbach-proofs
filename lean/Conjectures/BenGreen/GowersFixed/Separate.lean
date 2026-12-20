import Conjectures.BenGreen.GowersFixed.Subspaces

-- SPDX-License-Identifier: Apache-2.0

/-!
Adapted from Conjectures.BenGreen.U4Rank. We use arbitrary finite index
types and record which subspaces and matrix corrections are available.
-/
noncomputable section
namespace BGFixed.Side
open scoped BigOperators Matrix

variable {K : Type} [Field K]

lemma exists_min_subspace {ε : ℝ} {m : Type} [Fintype m] [DecidableEq m] {Ω : Type} [Fintype Ω] [Nonempty Ω] [Finite K]
    (G : Geometry K m ε) (Z : Ω → Submodule K (Column m K)) (t : ℝ) :
    ∃ D : Submodule K (Column m K), G.keep D ∧
      (∑ ω : Ω, (Module.finrank K (Submodule.map D.mkQ (Z ω)) : ℝ)) +
        t * (Fintype.card Ω : ℝ) * (Module.finrank K D : ℝ) ≤
        ∑ ω : Ω, (Module.finrank K (Z ω) : ℝ) ∧
      ∀ S : Submodule K (Column m K), G.keep S →
        (∑ ω : Ω, (Module.finrank K
          (Submodule.map D.mkQ (Z ω) ⊓ Submodule.map D.mkQ S :
            Submodule K ((Column m K) ⧸ D)) : ℝ)) ≤
          t * (Fintype.card Ω : ℝ) * (Module.finrank K (Submodule.map D.mkQ S) : ℝ) := by
  have : Finite (Submodule K (Column m K)) :=
    Finite.of_injective (fun U : Submodule K (Column m K) => (U : Set (Column m K)))
      SetLike.coe_injective
  let Φ : Submodule K (Column m K) → ℝ := fun D =>
    (∑ ω : Ω, (Module.finrank K (Submodule.map D.mkQ (Z ω)) : ℝ)) +
      t * (Fintype.card Ω : ℝ) * (Module.finrank K D : ℝ)
  let _ : Nonempty {D // G.keep D} := ⟨⟨⊥,G.bot⟩⟩
  obtain ⟨⟨D,hD⟩, hmin⟩ := Finite.exists_min (fun x : {D // G.keep D} => Φ x.val)
  have hDmin (S) (hs : G.keep S) : Φ D ≤ Φ S := hmin ⟨S,hs⟩
  refine ⟨D,hD, ?_, ?_⟩
  · have hbot := hDmin ⊥ G.bot
    have h0 : Φ ⊥ = ∑ ω : Ω, (Module.finrank K (Z ω) : ℝ) := by
      simp only [Φ, finrank_bot K (Column m K), Nat.cast_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have h := projDim_def_add_inf (⊥ : Submodule K (Column m K)) (Z ω)
      rw [inf_bot_eq, finrank_bot K (Column m K), add_zero] at h
      exact_mod_cast h
    linarith
  · intro S hs
    have hsup := hDmin (D ⊔ S) (G.sup hD hs)
    have hDdim : Module.finrank K (D ⊔ S : Submodule K (Column m K)) =
        Module.finrank K D + Module.finrank K (Submodule.map D.mkQ S) := by
      have h := projDim_def_add_inf D (D ⊔ S)
      have hmap : Submodule.map D.mkQ (D ⊔ S) = Submodule.map D.mkQ S := by
        rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
      have hinf : (D ⊔ S) ⊓ D = D := inf_eq_right.mpr (le_sup_left : D ≤ D ⊔ S)
      rw [hmap, hinf] at h
      omega
    have hZdim : ∀ ω : Ω,
        Module.finrank K (Submodule.map D.mkQ (Z ω)) =
          Module.finrank K (Submodule.map (D ⊔ S).mkQ (Z ω)) +
          Module.finrank K (Submodule.map D.mkQ (Z ω) ⊓ Submodule.map D.mkQ S :
            Submodule K ((Column m K) ⧸ D)) := by
      intro ω
      have h1 := projDim_def_add_inf D (Z ω)
      have h2 := projDim_def_add_inf (D ⊔ S) (Z ω)
      have h3 := projDim_def_add_inf D (Z ω ⊓ (D ⊔ S))
      have hinf3 : (Z ω ⊓ (D ⊔ S)) ⊓ D = Z ω ⊓ D := by
        rw [inf_assoc, inf_eq_right.mpr (le_sup_left : D ≤ D ⊔ S)]
      have hmap3 : Submodule.map D.mkQ (Z ω ⊓ (D ⊔ S)) =
          Submodule.map D.mkQ (Z ω) ⊓ Submodule.map D.mkQ S := by
        ext y
        simp only [Submodule.mem_map, Submodule.mem_inf]
        constructor
        · rintro ⟨x, ⟨hxZ, hxDS⟩, rfl⟩
          refine ⟨⟨x, hxZ, rfl⟩, ?_⟩
          rcases Submodule.mem_sup.mp hxDS with ⟨d, hd, s, hs, rfl⟩
          refine ⟨s, hs, ?_⟩
          have hd0 : D.mkQ d = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hd
          rw [map_add, hd0, zero_add]
        · rintro ⟨⟨z, hz, rfl⟩, ⟨s, hs, hzs⟩⟩
          have hsub : z - s ∈ D := by
            rw [← Submodule.Quotient.mk_eq_zero D]
            change D.mkQ (z - s) = 0
            rw [map_sub, hzs, sub_self]
          refine ⟨z, ⟨hz, ?_⟩, rfl⟩
          have : z = (z - s) + s := by abel
          rw [this]
          exact Submodule.add_mem_sup hsub hs
      rw [hinf3, hmap3] at h3
      omega
    have hsum : (∑ ω : Ω, (Module.finrank K (Submodule.map D.mkQ (Z ω)) : ℝ)) =
        (∑ ω : Ω, (Module.finrank K (Submodule.map (D ⊔ S).mkQ (Z ω)) : ℝ)) +
        (∑ ω : Ω, (Module.finrank K
          (Submodule.map D.mkQ (Z ω) ⊓ Submodule.map D.mkQ S :
            Submodule K ((Column m K) ⧸ D)) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      exact_mod_cast hZdim ω
    have hDdimR : (Module.finrank K (D ⊔ S : Submodule K (Column m K)) : ℝ) =
        (Module.finrank K D : ℝ) + (Module.finrank K (Submodule.map D.mkQ S) : ℝ) := by
      exact_mod_cast hDdim
    simp only [Φ] at hsup
    rw [hsum, hDdimR] at hsup
    linarith

lemma exists_le_of_sum_le {α : Type} [Fintype α] [Nonempty α]
    (f : α → ℝ) (B : ℝ) (hsum : ∑ a : α, f a ≤ (Fintype.card α : ℝ) * B) :
    ∃ a : α, f a ≤ B := by
  by_contra h
  push Not at h
  have hlt : (Fintype.card α : ℝ) * B < ∑ a : α, f a := by
    calc (Fintype.card α : ℝ) * B = ∑ _a : α, B := by simp
      _ < ∑ a : α, f a := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => h a)
  linarith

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

def cob {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] {H : Type} [AddCommGroup H]
    (F : H → Matrix i j K) (x y : H) : Matrix i j K :=
  F x + F y - F (x + y)

def defectNat {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] {H : Type} [AddCommGroup H] [Fintype H]
    (F : H → Matrix i j K) : ℕ :=
  ∑ x : H, ∑ y : H, Matrix.rank (cob F x y)

def defectR {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] {H : Type} [AddCommGroup H] [Fintype H]
    (F : H → Matrix i j K) : ℝ :=
  ∑ x : H, ∑ y : H, (Matrix.rank (cob F x y) : ℝ)

lemma defectNat_cast {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] {H : Type} [AddCommGroup H] [Fintype H]
    (F : H → Matrix i j K) :
    (defectNat F : ℝ) = defectR F := by
  simp [defectNat, defectR]

lemma defectR_nonneg {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] {H : Type} [AddCommGroup H] [Fintype H]
    (F : H → Matrix i j K) : 0 ≤ defectR F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma cob_odd_symm_neg_sum {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] {H : Type} [AddCommGroup H]
    {F : H → Matrix i j K} (hodd : ∀ x, F (-x) = -F x) (x y : H) :
    cob F x (-x - y) = cob F x y := by
  unfold cob
  have h1 : x + (-x - y) = -y := by abel
  have h2 : -x - y = -(x + y) := by abel
  rw [h1, h2, hodd, hodd]
  abel

lemma cob_odd_comm {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] {H : Type} [AddCommGroup H]
    (F : H → Matrix i j K) (x y : H) :
    cob F y x = cob F x y := by
  unfold cob
  rw [add_comm y x, add_comm (F y) (F x)]

lemma odd_partA_one_side {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] {H : Type} [AddCommGroup H] [Fintype H]
    [Finite K] {ε : ℝ} {U' : Geometry K i ε} {V' : Geometry K j ε}
    (R : Rules U' V') (F : H → Matrix i j K) (hF : ∀ x, R.input (F x)) (hodd : ∀ x, F (-x) = -F x)
    (t : ℝ) (ht : 0 < t) :
    ∃ (U : H → Submodule K (Column i K))
      (V : H → Submodule K (Column j K)),
      (∀ g, U'.keep (U g)) ∧ (∀ g, V'.keep (V g)) ∧
      (∀ g, U (-g) = U g) ∧ (∀ g, V (-g) = V g) ∧
      (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank K (U g) : ℝ)) ≤
        (2 / t) * defectR F ∧
      (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank K (V g) : ℝ)) ≤
        8 * defectR F ∧
      (∑ x : H, ∑ y : H, (spnDist (cob F x y) (U (x + y)) (V x ⊔ V y) : ℝ)) ≤
        2 * t * defectR F := by
  have : Nonempty H := ⟨0⟩
  set N : ℝ := (Fintype.card H : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hW_exists : ∀ z : H, ∃ D : Submodule K (Column i K), U'.keep D ∧
      (∑ x : H, (Module.finrank K (Submodule.map D.mkQ (colSpace (cob F x (z - x)))) : ℝ)) +
        t * N * (Module.finrank K D : ℝ) ≤
        ∑ x : H, (Module.finrank K (colSpace (cob F x (z - x))) : ℝ) ∧
      ∀ S : Submodule K (Column i K), U'.keep S →
        (∑ x : H, (Module.finrank K
          (Submodule.map D.mkQ (colSpace (cob F x (z - x))) ⊓ Submodule.map D.mkQ S :
            Submodule K ((Column i K) ⧸ D)) : ℝ)) ≤
          t * N * (Module.finrank K (Submodule.map D.mkQ S) : ℝ) := fun z =>
    exists_min_subspace U' (fun x => colSpace (cob F x (z - x))) t
  choose W hWk hW1 hW2 using hW_exists
  have hR_reidx : ∑ z : H, ∑ x : H, (Module.finrank K (colSpace (cob F x (z - x))) : ℝ) =
      defectR F := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
    simp [rank_eq_finrank_colSpace]
  have hW_dim : N * (∑ z : H, (Module.finrank K (W z) : ℝ)) ≤ (1 / t) * defectR F := by
    have hsum1 : (∑ z : H, ∑ x : H,
        (Module.finrank K (Submodule.map (W z).mkQ (colSpace (cob F x (z - x)))) : ℝ)) +
        t * N * (∑ z : H, (Module.finrank K (W z) : ℝ)) ≤ defectR F := by
      rw [← hR_reidx, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun z _ => hW1 z
    have hnn : 0 ≤ ∑ z : H, ∑ x : H,
        (Module.finrank K (Submodule.map (W z).mkQ (colSpace (cob F x (z - x)))) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have htN : t * (N * ∑ z : H, (Module.finrank K (W z) : ℝ)) ≤ defectR F := by linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ ht]
    linarith
  let interW : H → H → H → ℕ := fun x y k =>
    Module.finrank K
      (Submodule.map (W (x + y)).mkQ (colSpace (cob F x y)) ⊓
       Submodule.map (W (x + y)).mkQ (colSpace (cob F (x + k) (y - k))) :
        Submodule K ((Column i K) ⧸ W (x + y)))
  have hinterW_sum : ∑ k : H, ∑ x : H, ∑ y : H, (interW x y k : ℝ) ≤ t * N * defectR F := by
    have hstep1 : ∑ z : H, ∑ x' : H, ∑ x : H,
        (Module.finrank K
          (Submodule.map (W z).mkQ (colSpace (cob F x (z - x))) ⊓
           Submodule.map (W z).mkQ (colSpace (cob F x' (z - x'))) :
            Submodule K ((Column i K) ⧸ W z)) : ℝ) ≤ t * N * defectR F := by
      have h1 : ∀ z : H, ∑ x' : H, ∑ x : H,
          (Module.finrank K
            (Submodule.map (W z).mkQ (colSpace (cob F x (z - x))) ⊓
             Submodule.map (W z).mkQ (colSpace (cob F x' (z - x'))) :
              Submodule K ((Column i K) ⧸ W z)) : ℝ) ≤
          t * N * ∑ x' : H, (Module.finrank K
            (Submodule.map (W z).mkQ (colSpace (cob F x' (z - x')))) : ℝ) := fun z => by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x' _ => hW2 z (colSpace (cob F x' (z - x')))
          (R.cols (R.minus (R.plus (hF _) (hF _)) (hF _)))
      have h2 : ∑ z : H, ∑ x' : H,
          (Module.finrank K (Submodule.map (W z).mkQ (colSpace (cob F x' (z - x')))) : ℝ) ≤
          defectR F := by
        rw [← hR_reidx]
        refine Finset.sum_le_sum fun z _ => ?_
        have := hW1 z
        have hnn : 0 ≤ t * N * (Module.finrank K (W z) : ℝ) := by positivity
        linarith
      calc ∑ z : H, ∑ x' : H, ∑ x : H, _
          ≤ ∑ z : H, t * N * ∑ x' : H, (Module.finrank K
              (Submodule.map (W z).mkQ (colSpace (cob F x' (z - x')))) : ℝ) :=
            Finset.sum_le_sum fun z _ => h1 z
        _ = t * N * ∑ z : H, ∑ x' : H, (Module.finrank K
              (Submodule.map (W z).mkQ (colSpace (cob F x' (z - x')))) : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ t * N * defectR F := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hreidx : (∑ k : H, ∑ x : H, ∑ y : H, (interW x y k : ℝ)) =
        ∑ z : H, ∑ x' : H, ∑ x : H,
          (Module.finrank K
            (Submodule.map (W z).mkQ (colSpace (cob F x (z - x))) ⊓
             Submodule.map (W z).mkQ (colSpace (cob F x' (z - x'))) :
              Submodule K ((Column i K) ⧸ W z)) : ℝ) := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
        ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      let e : (H × H) × H ≃ (H × H) × H :=
        { toFun := fun p => ((p.1.2 + p.2, p.1.2 + p.1.1), p.1.2)
          invFun := fun q => ((q.1.2 - q.2, q.2), q.1.1 - q.2)
          left_inv := fun ⟨⟨k, x⟩, y⟩ => by ext <;> dsimp <;> abel
          right_inv := fun ⟨⟨z, x'⟩, x⟩ => by ext <;> dsimp <;> abel }
      refine Fintype.sum_equiv e _ _ fun ⟨⟨k, x⟩, y⟩ => ?_
      change (interW x y k : ℝ) =
        (Module.finrank K
          (Submodule.map (W (x + y)).mkQ (colSpace (cob F x (x + y - x))) ⊓
           Submodule.map (W (x + y)).mkQ (colSpace (cob F (x + k) (x + y - (x + k)))) :
            Submodule K ((Column i K) ⧸ W (x + y))) : ℝ)
      have h1 : x + y - x = y := by abel
      have h2 : x + y - (x + k) = y - k := by abel
      rw [h1, h2]
    rw [hreidx]
    exact hstep1
  let B : H → H → H → Matrix i j K := fun k x₀ g =>
    (F (g + k) - F g) - (F (x₀ + k) - F x₀)
  have hB_eq : ∀ k x₀ g, B k x₀ g = cob F x₀ k - cob F g k := fun k x₀ g => by
    simp only [B, cob]
    abel
  have hB_sum : ∑ k : H, ∑ x₀ : H, ∑ g : H, (Matrix.rank (B k x₀ g) : ℝ) ≤ 2 * N * defectR F := by
    have hpt : ∀ k x₀ g : H, (Matrix.rank (B k x₀ g) : ℝ) ≤
        (Matrix.rank (cob F x₀ k) : ℝ) + (Matrix.rank (cob F g k) : ℝ) := fun k x₀ g => by
      rw [hB_eq]
      exact_mod_cast rank_sub_le (cob F x₀ k) (cob F g k)
    calc ∑ k : H, ∑ x₀ : H, ∑ g : H, (Matrix.rank (B k x₀ g) : ℝ)
        ≤ ∑ k : H, ∑ x₀ : H, ∑ g : H,
            ((Matrix.rank (cob F x₀ k) : ℝ) + (Matrix.rank (cob F g k) : ℝ)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x₀ _ => Finset.sum_le_sum fun g _ =>
            hpt k x₀ g
      _ = (∑ k : H, ∑ x₀ : H, ∑ _g : H, (Matrix.rank (cob F x₀ k) : ℝ)) +
          (∑ k : H, ∑ _x₀ : H, ∑ g : H, (Matrix.rank (cob F g k) : ℝ)) := by
          simp only [Finset.sum_add_distrib]
      _ = N * defectR F + N * defectR F := by
          have h1 : (∑ k : H, ∑ x₀ : H, ∑ _g : H, (Matrix.rank (cob F x₀ k) : ℝ)) = N * defectR F := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            rw [Finset.sum_comm]
            rfl
          have h2 : (∑ k : H, ∑ _x₀ : H, ∑ g : H, (Matrix.rank (cob F g k) : ℝ)) = N * defectR F := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            rw [Finset.sum_comm]
            rfl
          rw [h1, h2]
      _ = 2 * N * defectR F := by ring
  let f₁ : H → ℝ := fun k => ∑ x : H, ∑ y : H, (interW x y k : ℝ)
  let f₂ : H → H → ℝ := fun k x₀ => ∑ g : H, (Matrix.rank (B k x₀ g) : ℝ)
  have hcomb_sum : ∑ p : H × H, ((1 / t) * f₁ p.1 + (N / 2) * f₂ p.1 p.2) ≤
      (Fintype.card (H × H) : ℝ) * (2 * defectR F) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib]
    have hs1 : ∑ k : H, ∑ _x₀ : H, (1 / t) * f₁ k ≤ N ^ 2 * defectR F := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      calc N * ((1 / t) * ∑ k : H, f₁ k)
          ≤ N * ((1 / t) * (t * N * defectR F)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinterW_sum (by positivity))
              (le_of_lt hNpos)
        _ = N ^ 2 * defectR F := by field_simp [ne_of_gt ht]
    have hs2 : ∑ k : H, ∑ x₀ : H, (N / 2) * f₂ k x₀ ≤ N ^ 2 * defectR F := by
      simp only [← Finset.mul_sum]
      calc (N / 2) * ∑ k : H, ∑ x₀ : H, f₂ k x₀
          ≤ (N / 2) * (2 * N * defectR F) :=
            mul_le_mul_of_nonneg_left hB_sum (by positivity)
        _ = N ^ 2 * defectR F := by ring
    have hcard : (Fintype.card (H × H) : ℝ) = N ^ 2 := by
      rw [Fintype.card_prod, Nat.cast_mul, sq]
    rw [hcard]
    linarith
  obtain ⟨⟨k, x₀⟩, hkx⟩ := exists_le_of_sum_le _ (2 * defectR F) hcomb_sum
  have hf₁_nn : 0 ≤ f₁ k := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hf₂_nn : 0 ≤ f₂ k x₀ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hf₁_le : f₁ k ≤ 2 * t * defectR F := by
    have h1 : (1 / t) * f₁ k ≤ 2 * defectR F := by
      have : 0 ≤ (N / 2) * f₂ k x₀ := by positivity
      linarith
    have h2 : f₁ k / t ≤ 2 * defectR F := by simpa [one_div, div_eq_inv_mul] using h1
    rwa [div_le_iff₀ ht, mul_right_comm] at h2
  have hf₂_le : N * f₂ k x₀ ≤ 4 * defectR F := by
    have h1 : (N / 2) * f₂ k x₀ ≤ 2 * defectR F := by
      have : 0 ≤ (1 / t) * f₁ k := by positivity
      linarith
    linarith
  let V₀ : H → Submodule K (Column j K) := fun g => rowSpace (B k x₀ g)
  let U : H → Submodule K (Column i K) := fun g => W g ⊔ W (-g)
  let V : H → Submodule K (Column j K) := fun g => V₀ g ⊔ V₀ (-g)
  have hV₀ (g : H) : V'.keep (V₀ g) :=
    R.rows (R.minus (R.minus (hF _) (hF _)) (R.minus (hF _) (hF _)))
  refine ⟨U, V, (fun g => U'.sup (hWk g) (hWk (-g))),
    (fun g => V'.sup (hV₀ g) (hV₀ (-g))), ?_, ?_, ?_, ?_, ?_⟩
  · intro g; simp only [U, neg_neg, sup_comm]
  · intro g; simp only [V, neg_neg, sup_comm]
  · have hU_le : ∑ g : H, (Module.finrank K (U g) : ℝ) ≤
        2 * ∑ g : H, (Module.finrank K (W g) : ℝ) := by
      have h1 : ∑ g : H, (Module.finrank K (U g) : ℝ) ≤
          ∑ g : H, ((Module.finrank K (W g) : ℝ) + (Module.finrank K (W (-g)) : ℝ)) :=
        Finset.sum_le_sum fun g _ => by exact_mod_cast finrank_sup_le (W g) (W (-g))
      rw [Finset.sum_add_distrib] at h1
      have hneg : ∑ g : H, (Module.finrank K (W (-g)) : ℝ) =
          ∑ g : H, (Module.finrank K (W g) : ℝ) :=
        Fintype.sum_equiv (Equiv.neg H) _ _ fun _ => rfl
      linarith
    calc N * ∑ g : H, (Module.finrank K (U g) : ℝ)
        ≤ N * (2 * ∑ g : H, (Module.finrank K (W g) : ℝ)) :=
          mul_le_mul_of_nonneg_left hU_le (le_of_lt hNpos)
      _ = 2 * (N * ∑ g : H, (Module.finrank K (W g) : ℝ)) := by ring
      _ ≤ 2 * ((1 / t) * defectR F) := mul_le_mul_of_nonneg_left hW_dim (by norm_num)
      _ = (2 / t) * defectR F := by ring
  · have hV_le : ∑ g : H, (Module.finrank K (V g) : ℝ) ≤ 2 * f₂ k x₀ := by
      have h1 : ∑ g : H, (Module.finrank K (V g) : ℝ) ≤
          ∑ g : H, ((Module.finrank K (V₀ g) : ℝ) + (Module.finrank K (V₀ (-g)) : ℝ)) :=
        Finset.sum_le_sum fun g _ => by exact_mod_cast finrank_sup_le (V₀ g) (V₀ (-g))
      rw [Finset.sum_add_distrib] at h1
      have hneg : ∑ g : H, (Module.finrank K (V₀ (-g)) : ℝ) =
          ∑ g : H, (Module.finrank K (V₀ g) : ℝ) :=
        Fintype.sum_equiv (Equiv.neg H) _ _ fun _ => rfl
      have hV0 : ∑ g : H, (Module.finrank K (V₀ g) : ℝ) = f₂ k x₀ := by
        refine Finset.sum_congr rfl fun g _ => ?_
        simp [V₀, rank_eq_finrank_rowSpace]
      linarith
    calc N * ∑ g : H, (Module.finrank K (V g) : ℝ)
        ≤ N * (2 * f₂ k x₀) := mul_le_mul_of_nonneg_left hV_le (le_of_lt hNpos)
      _ = 2 * (N * f₂ k x₀) := by ring
      _ ≤ 2 * (4 * defectR F) := mul_le_mul_of_nonneg_left hf₂_le (by norm_num)
      _ = 8 * defectR F := by ring
  · have hpt : ∀ x y : H, spnDist (cob F x y) (U (x + y)) (V x ⊔ V y) ≤ interW x y k := by
      intro x y
      have hmono : spnDist (cob F x y) (U (x + y)) (V x ⊔ V y) ≤
          spnDist (cob F x y) (W (x + y)) (V₀ x ⊔ V₀ (-y)) :=
        spnDist_mono _ le_sup_left (sup_le_sup le_sup_left le_sup_right)
      refine hmono.trans ?_
      unfold spnDist
      set P := projMat (W (x + y))
      set Q := projMat (V₀ x ⊔ V₀ (-y))
      have hshift : cob F (x + k) (y - k) - cob F x y = B k x₀ x - B k x₀ (-y) := by
        unfold cob B
        have h1 : (x + k) + (y - k) = x + y := by abel
        have h2 : -y + k = -(y - k) := by abel
        rw [h1, h2, hodd (y - k), hodd y]
        abel
      have hkill : ∀ g : H, V₀ g ≤ V₀ x ⊔ V₀ (-y) → B k x₀ g * Qᵀ = 0 := by
        intro g hg
        have hT : Q * (B k x₀ g)ᵀ = 0 := by
          apply mulVecLin_injective
          apply LinearMap.ext
          intro v
          rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_zero,
            LinearMap.zero_apply, ← LinearMap.mem_ker, projMat_ker]
          exact hg ⟨v, rfl⟩
        have := congrArg Matrix.transpose hT
        simpa [Matrix.transpose_mul] using this
      have heqQ : cob F (x + k) (y - k) * Qᵀ = cob F x y * Qᵀ := by
        have h0 : (cob F (x + k) (y - k) - cob F x y) * Qᵀ = 0 := by
          rw [hshift, Matrix.sub_mul, hkill x le_sup_left, hkill (-y) le_sup_right, sub_self]
        rw [Matrix.sub_mul, sub_eq_zero] at h0
        exact h0
      have hsub : colSpace (P * cob F x y * Qᵀ) ≤
          Submodule.map P.mulVecLin (colSpace (cob F x y)) ⊓
          Submodule.map P.mulVecLin (colSpace (cob F (x + k) (y - k))) := by
        refine le_inf ?_ ?_
        · rw [← colSpace_mul_eq_map]
          exact colSpace_mul_le (P * cob F x y) Qᵀ
        · rw [← colSpace_mul_eq_map, Matrix.mul_assoc, ← heqQ, ← Matrix.mul_assoc]
          exact colSpace_mul_le (P * cob F (x + k) (y - k)) Qᵀ
      calc Matrix.rank (P * cob F x y * Qᵀ)
          ≤ Module.finrank K
              (Submodule.map P.mulVecLin (colSpace (cob F x y)) ⊓
               Submodule.map P.mulVecLin (colSpace (cob F (x + k) (y - k))) :
                Submodule K (Column i K)) := Submodule.finrank_mono hsub
        _ = interW x y k :=
            finrank_map_inf_eq_mkQ_of_ker P.mulVecLin (W (x + y)) (projMat_ker (W (x + y))) _ _
    calc ∑ x : H, ∑ y : H, (spnDist (cob F x y) (U (x + y)) (V x ⊔ V y) : ℝ)
        ≤ ∑ x : H, ∑ y : H, (interW x y k : ℝ) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by exact_mod_cast hpt x y
      _ = f₁ k := rfl
      _ ≤ 2 * t * defectR F := hf₁_le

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

lemma odd_partA_merged {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] {H : Type} [AddCommGroup H] [Fintype H]
    [Finite K] {ε : ℝ} {U' : Geometry K i ε} {V' : Geometry K j ε}
    (R : Rules U' V') (F : H → Matrix i j K) (hF : ∀ x, R.input (F x)) (hodd : ∀ x, F (-x) = -F x)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ (A : H → Submodule K (Column i K))
      (B : H → Submodule K (Column j K)),
      (∀ g, U'.keep (A g)) ∧ (∀ g, V'.keep (B g)) ∧
      (∀ g, A (-g) = A g) ∧ (∀ g, B (-g) = B g) ∧
      (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank K (A g) : ℝ)) ≤
        (10 / t) * defectR F ∧
      (Fintype.card H : ℝ) * (∑ g : H, (Module.finrank K (B g) : ℝ)) ≤
        (10 / t) * defectR F ∧
      (∑ x : H, ∑ y : H, (spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) : ℝ)) ≤
        2 * t * defectR F ∧
      (∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ)) ≤
        2 * t * defectR F := by
  set N : ℝ := (Fintype.card H : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hRnn : 0 ≤ defectR F := defectR_nonneg F
  obtain ⟨U₁, V₁, hU₁k, hV₁k, hU₁sym, hV₁sym, hU₁dim, hV₁dim, hUV₁⟩ := odd_partA_one_side R F hF hodd t ht0
  let FT : H → Matrix j i K := fun x => (F x)ᵀ
  have hFTodd : ∀ x, FT (-x) = -FT x := fun x => by simp [FT, hodd x]
  have hFTcob : ∀ x y, cob FT x y = (cob F x y)ᵀ := fun x y => by
    simp [FT, cob, Matrix.transpose_add, Matrix.transpose_sub]
  have hFTdef : defectR FT = defectR F := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hFTcob, Matrix.rank_transpose]
  obtain ⟨W₂, U₂, hW₂k, hU₂k, hW₂sym, hU₂sym, hW₂dim, hU₂dim, hWU₂⟩ := odd_partA_one_side R.T FT hF hFTodd t ht0
  rw [hFTdef] at hW₂dim hU₂dim hWU₂
  let A : H → Submodule K (Column i K) := fun g => U₁ g ⊔ U₂ g
  let B : H → Submodule K (Column j K) := fun g => V₁ g ⊔ W₂ g
  have hAsym : ∀ g, A (-g) = A g := fun g => by simp [A, hU₁sym g, hU₂sym g]
  have hBsym : ∀ g, B (-g) = B g := fun g => by simp [B, hV₁sym g, hW₂sym g]
  have h8 : 8 * defectR F ≤ (8 / t) * defectR F := by
    have : 8 ≤ 8 / t := by rw [le_div_iff₀ ht0]; nlinarith
    exact mul_le_mul_of_nonneg_right this hRnn
  refine ⟨A, B, (fun g => U'.sup (hU₁k g) (hU₂k g)), (fun g => V'.sup (hV₁k g) (hW₂k g)),
    hAsym, hBsym, ?_, ?_, ?_, ?_⟩
  · have hsup : ∑ g : H, (Module.finrank K (A g) : ℝ) ≤
        (∑ g : H, (Module.finrank K (U₁ g) : ℝ)) +
        (∑ g : H, (Module.finrank K (U₂ g) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun g _ => by exact_mod_cast finrank_sup_le (U₁ g) (U₂ g)
    have hmul : N * ∑ g : H, (Module.finrank K (A g) : ℝ) ≤
        N * (∑ g : H, (Module.finrank K (U₁ g) : ℝ)) +
        N * (∑ g : H, (Module.finrank K (U₂ g) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsup (le_of_lt hNpos)
      linarith
    have hU₁dim' : N * ∑ g : H, (Module.finrank K (U₁ g) : ℝ) ≤ (2 / t) * defectR F := hU₁dim
    have hU₂dim' : N * ∑ g : H, (Module.finrank K (U₂ g) : ℝ) ≤ 8 * defectR F := hU₂dim
    have hadd : (2 / t) * defectR F + (8 / t) * defectR F = (10 / t) * defectR F := by ring
    linarith
  · have hsup : ∑ g : H, (Module.finrank K (B g) : ℝ) ≤
        (∑ g : H, (Module.finrank K (V₁ g) : ℝ)) +
        (∑ g : H, (Module.finrank K (W₂ g) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun g _ => by exact_mod_cast finrank_sup_le (V₁ g) (W₂ g)
    have hmul : N * ∑ g : H, (Module.finrank K (B g) : ℝ) ≤
        N * (∑ g : H, (Module.finrank K (V₁ g) : ℝ)) +
        N * (∑ g : H, (Module.finrank K (W₂ g) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsup (le_of_lt hNpos)
      linarith
    have hV₁dim' : N * ∑ g : H, (Module.finrank K (V₁ g) : ℝ) ≤ 8 * defectR F := hV₁dim
    have hW₂dim' : N * ∑ g : H, (Module.finrank K (W₂ g) : ℝ) ≤ (2 / t) * defectR F := hW₂dim
    have hadd : (2 / t) * defectR F + (8 / t) * defectR F = (10 / t) * defectR F := by ring
    linarith
  · calc ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A x ⊔ A y) (B (x + y)) : ℝ)
        ≤ ∑ x : H, ∑ y : H, (spnDist (cob F x y) (U₂ x ⊔ U₂ y) (W₂ (x + y)) : ℝ) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
            exact_mod_cast spnDist_mono (cob F x y) (sup_le_sup le_sup_right le_sup_right) le_sup_right
      _ = ∑ x : H, ∑ y : H, (spnDist (cob FT x y) (W₂ (x + y)) (U₂ x ⊔ U₂ y) : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hFTcob, spnDist_transpose]
      _ ≤ 2 * t * defectR F := hWU₂
  · have hAB1 : ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A (x + y)) (B x ⊔ B y) : ℝ) ≤
        2 * t * defectR F := by
      calc ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A (x + y)) (B x ⊔ B y) : ℝ)
          ≤ ∑ x : H, ∑ y : H, (spnDist (cob F x y) (U₁ (x + y)) (V₁ x ⊔ V₁ y) : ℝ) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
              exact_mod_cast spnDist_mono (cob F x y) le_sup_left (sup_le_sup le_sup_left le_sup_left)
        _ ≤ 2 * t * defectR F := hUV₁
    have heq : (∑ x : H, ∑ y : H, (spnDist (cob F x y) (A y) (B x ⊔ B (x + y)) : ℝ)) =
        ∑ x : H, ∑ y : H, (spnDist (cob F x y) (A (x + y)) (B x ⊔ B y) : ℝ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      let e : H ≃ H :=
        { toFun := fun y => -x - y
          invFun := fun y => -x - y
          left_inv := fun y => by
            dsimp only
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, ← add_assoc,
              neg_add_cancel, zero_add]
          right_inv := fun y => by
            dsimp only
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_neg, ← add_assoc,
              neg_add_cancel, zero_add] }
      refine Fintype.sum_equiv e _ _ fun y => ?_
      have h1 : x + (-x - y) = -y := by abel
      have h2 : -x - y = -(x + y) := by abel
      simp only [e, Equiv.coe_fn_mk]
      rw [cob_odd_symm_neg_sum hodd, h1, h2, hAsym y, hBsym (x + y)]
    rw [heq]
    exact hAB1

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

lemma spn_extract_with {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n K) (P₁ P₂ : Matrix m m K) (Q₁ Q₀ : Matrix n n K)
    (hP₁₂mul : (P₁+P₂)*P₁=P₁) (hQ₁₀mul : (Q₁+Q₀)*Q₁=Q₁) (hQ₁mul₁₀ : Q₁*(Q₁+Q₀)=Q₁) :
    spnDist (M - P₁*M*Q₁ᵀ) (nullSpace (P₁+P₂)) (nullSpace (Q₁+Q₀)) ≤
      spnDist M (nullSpace P₂) (nullSpace (Q₁+Q₀)) +
      spnDist M (nullSpace (P₁+P₂)) (nullSpace Q₀) := by
  have hP₁₂ker : LinearMap.ker (P₁ + P₂).mulVecLin = nullSpace (P₁+P₂) := rfl
  have hP₂ker : LinearMap.ker P₂.mulVecLin = nullSpace P₂ := rfl
  have hQ₁₀ker : LinearMap.ker (Q₁ + Q₀).mulVecLin = nullSpace (Q₁+Q₀) := rfl
  have hQ₀ker : LinearMap.ker Q₀.mulVecLin = nullSpace Q₀ := rfl
  let J : Matrix m n K := P₁ * M * Q₁ᵀ
  · rw [spnDist_eq_rank_of_ker (M - J) hP₁₂ker hQ₁₀ker]
    have hQJT : Q₁ᵀ * (Q₁ + Q₀)ᵀ = Q₁ᵀ := by
      rw [← Matrix.transpose_mul, hQ₁₀mul]
    have hQTJ : (Q₁ + Q₀)ᵀ * Q₁ᵀ = Q₁ᵀ := by
      rw [← Matrix.transpose_mul, hQ₁mul₁₀]
    have hJfix : (P₁ + P₂) * J * (Q₁ + Q₀)ᵀ = J := by
      calc (P₁ + P₂) * (P₁ * M * Q₁ᵀ) * (Q₁ + Q₀)ᵀ
          = ((P₁ + P₂) * P₁) * M * (Q₁ᵀ * (Q₁ + Q₀)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = P₁ * M * Q₁ᵀ := by rw [hP₁₂mul, hQJT]
    have hdecomp : (P₁ + P₂) * (M - J) * (Q₁ + Q₀)ᵀ =
        P₂ * M * Q₁ᵀ + (P₁ + P₂) * M * Q₀ᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hJfix, Matrix.transpose_add, Matrix.mul_add,
        Matrix.add_mul P₁ P₂ M, Matrix.add_mul (P₁ * M) (P₂ * M) Q₁ᵀ]
      simp only [J]
      abel
    rw [hdecomp]
    have hterm1 : Matrix.rank (P₂ * M * Q₁ᵀ) ≤ spnDist M (nullSpace P₂) (nullSpace (Q₁+Q₀)) := by
      rw [spnDist_eq_rank_of_ker M hP₂ker hQ₁₀ker]
      have : P₂ * M * Q₁ᵀ = (P₂ * M * (Q₁ + Q₀)ᵀ) * Q₁ᵀ := by
        rw [Matrix.mul_assoc (P₂ * M), hQTJ]
      rw [this]
      exact rank_mul_le_left _ _
    have hterm2 : Matrix.rank ((P₁ + P₂) * M * Q₀ᵀ) = spnDist M (nullSpace (P₁+P₂)) (nullSpace Q₀) :=
      (spnDist_eq_rank_of_ker M hP₁₂ker hQ₀ker).symm
    calc Matrix.rank (P₂ * M * Q₁ᵀ + (P₁ + P₂) * M * Q₀ᵀ)
        ≤ Matrix.rank (P₂ * M * Q₁ᵀ) + Matrix.rank ((P₁ + P₂) * M * Q₀ᵀ) := rank_add_le _ _
      _ ≤ spnDist M (nullSpace P₂) (nullSpace (Q₁+Q₀)) + spnDist M (nullSpace (P₁+P₂)) (nullSpace Q₀) := by rw [hterm2]; omega

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {ε : ℝ} {U : Geometry K m ε} {V : Geometry K n ε}

lemma spn_extract (R : Rules U V) (he : 0 ≤ ε) {M : Matrix m n K} (hm : R.valid M)
    {A₁ A₂ : SpaceOf K m} {B₁ B₂ : SpaceOf K n}
    (ha : U.keep A₁) (ha' : U.keep A₂) (hb : V.keep B₁) (hb' : V.keep B₂) :
    ∃ J : Matrix m n K, R.valid J ∧ colSpace J ≤ A₁ ∧ rowSpace J ≤ B₁ ∧
      (spnDist (M - J) A₂ B₂ : ℝ) ≤ spnDist M (A₁ ⊔ A₂) B₂ + spnDist M A₂ (B₁ ⊔ B₂) +
        2 * ε * (Rdim A₁ + Rdim A₂ + Rdim B₁ + Rdim B₂) := by
  obtain ⟨P₁,P₂,hP₁,_,hp⟩ := U.split ha ha'
  obtain ⟨Q₁,Q₀,hQ₁,_,hq⟩ := V.split hb hb'
  let J := P₁ * M * Q₁ᵀ
  refine ⟨J,R.apply hm hP₁ hQ₁,(colSpace_mul_le _ _).trans ((colSpace_mul_le _ _).trans hp.image),?_,?_⟩
  · change colSpace Jᵀ ≤ _
    rw [show Jᵀ = Q₁ * Mᵀ * P₁ᵀ by
      simp only [J,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]]
    exact (colSpace_mul_le _ _).trans ((colSpace_mul_le _ _).trans hq.image)
  · have h0 := (spnDist_mono (M-J) hp.small.le hq.small.le).trans
      (spn_extract_with M P₁ P₂ Q₁ Q₀ hp.proj hq.proj hq.proj')
    have h1 := spn_shrink M hp.large hq.small
    have h2 := spn_shrink M hp.small hq.large
    have h3 : Rdim (A₁ ⊔ A₂ : SpaceOf K m) ≤ Rdim A₁ + Rdim A₂ := by
      unfold Rdim
      exact_mod_cast finrank_sup_le A₁ A₂
    have h4 : Rdim (B₁ ⊔ B₂ : SpaceOf K n) ≤ Rdim B₁ + Rdim B₂ := by
      unfold Rdim
      exact_mod_cast finrank_sup_le B₁ B₂
    refine le_trans (Nat.cast_le (α := ℝ) |>.mpr h0) ?_
    rw [Nat.cast_add]
    have h5 : Rdim A₂ + Rdim B₂ ≤ Rdim A₁ + Rdim A₂ + Rdim B₁ + Rdim B₂ := by
      unfold Rdim
      linarith only [Nat.cast_nonneg (α := ℝ) (Module.finrank K A₁),
        Nat.cast_nonneg (α := ℝ) (Module.finrank K B₁)]
    linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 he,mul_le_mul_of_nonneg_left h4 he,
      mul_le_mul_of_nonneg_left h5 he]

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

lemma price_sum {H : Type} [AddCommGroup H] [Fintype H] (A B : H → ℝ)
    {t ε r : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ t^4 / 100)
    (hr : 0 ≤ r)
    (hA : (Fintype.card H : ℝ) * (∑ g : H, A g) ≤ (10 / t) * r)
    (hB : (Fintype.card H : ℝ) * (∑ g : H, B g) ≤ (10 / t) * r) :
    (∑ x : H, ∑ y : H, 2 * ε * (A x + A y + B x + B (x+y))) ≤ t * r := by
  have hz (x : H) : (∑ y : H, B (x+y)) = ∑ y : H, B y :=
    Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,hz,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  have h0 : 2 * ε * (10 / t * r + 10 / t * r + 10 / t * r + 10 / t * r) ≤ t * r := by
    rw [show 2 * ε * (10 / t * r + 10 / t * r + 10 / t * r + 10 / t * r) = (80 * ε / t)*r by ring]
    apply mul_le_mul_of_nonneg_right _ hr
    rw [div_le_iff₀ ht0]
    have h2 : t^4 ≤ t^2 := pow_le_pow_of_le_one ht0.le ht1 (by decide)
    linarith only [he',h2, sq_nonneg t]
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hA hA) hB) hB)
    (by positivity)) h0

end BGFixed.Side

end

noncomputable section
namespace BGFixed.Side
open scoped BigOperators Matrix
open Module

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

  {H : Type} [AddCommGroup H] [Fintype H] {ε : ℝ} {U : Geometry K I ε} {V : Geometry K J ε}

lemma cut_price (D : H → Matrix I J K) {P : Matrix I I K} {Q : Matrix J J K}
    {A : SpaceOf K I} {B : SpaceOf K J} (ha : Covers ε A (nullSpace P))
    (hb : Covers ε B (nullSpace Q)) :
    defectR (fun x => P * D x * Qᵀ) ≤
      defectR (fun x => projMat A * D x * (projMat B)ᵀ) +
      ε * ((Fintype.card H : ℝ)^2 * (Rdim A + Rdim B)) := by
  have hc (L : Matrix I I K) (M : Matrix J J K) (a b : H) :
      cob (fun x => L * D x * Mᵀ) a b = L * cob D a b * Mᵀ := by
    simp only [cob,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul]
  unfold defectR
  simp only [hc]
  have hp (a b : H) := spn_shrink (cob D a b) ha hb
  have heq (a b : H) :
      spnDist (cob D a b) (nullSpace P) (nullSpace Q) = Matrix.rank (P * cob D a b * Qᵀ) :=
    spnDist_eq_rank_of_ker _ (P := P) (Q := Q) rfl rfl
  simp only [heq] at hp
  simp only [spnDist] at hp
  have hs := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => hp a b
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  refine le_trans hs ?_
  exact le_of_eq (by ring)

omit [AddCommGroup H] in
lemma cut_dist (F D : H → Matrix I J K) {P : Matrix I I K} {Q : Matrix J J K}
    {A : SpaceOf K I} {B : SpaceOf K J} (hp : Rrank (1-P) ≤ Rdim A)
    (hq : Rrank (1-Q) ≤ Rdim B) :
    (Fintype.card H : ℝ) * (∑ x, Rrank (F x - P * D x * Qᵀ)) ≤
      (Fintype.card H : ℝ)^2 * (Rdim A + Rdim B) +
      (Fintype.card H : ℝ) * (∑ x, Rrank (F x - D x)) := by
  have h (x : H) :
      Rrank (F x - P * D x * Qᵀ) ≤ (Rdim A + Rdim B) + Rrank (F x - D x) := by
    rw [show F x - P * D x * Qᵀ = (1-P) * D x + P * D x * (1-Q)ᵀ + (F x - D x) by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.transpose_sub,Matrix.transpose_one,
        Matrix.mul_sub,Matrix.mul_one]
      abel]
    have hP : Matrix.rank ((1-P)* D x) ≤ finrank K A :=
      (rank_mul_le_left _ _).trans (Nat.cast_le (α := ℝ) |>.mp hp)
    have hQ : Matrix.rank (P * D x * (1-Q)ᵀ) ≤ finrank K B :=
      (rank_mul_le_right _ _).trans (by rw [Matrix.rank_transpose]; exact Nat.cast_le (α := ℝ) |>.mp hq)
    unfold Rrank Rdim
    exact_mod_cast (rank_add_le _ _).trans (Nat.add_le_add
      ((rank_add_le _ _).trans (Nat.add_le_add hP hQ)) le_rfl)
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)) ?_
  rw [Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

end BGFixed.Side

end
