import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarHelpers
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarCosets
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBFibre
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePolarMDS
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeResidue
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeThreshold

/- NearInner -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split the second sum into public lemmas and updated the dependencies,
resource limits and proof details for this project's compiler.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

/-- The cubic forbidden-value set `sum2Forb` at a pole `β ∈ roots(S_c)` for Sum 2:
every `β ∈ roots(S_c)` has `(sum2Forb ... β).card ≤ 3`, and if `a₁(β^2) ∉ sum2Forb ... β`,
the combined cluster residue at `β` is guaranteed non-zero! -/
noncomputable def sum2Forb {F L : Type*} [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    (d_c' : ℕ) (B a' h' r : F[X]) (β : L) : Finset L :=
  let ι : F →+* L := algebraMap F L
  let c₀ : L := (Polynomial.hasseDeriv 2 (fibreRep' d_c' B 0)).eval₂ ι (sqrtL β)
  let f3 : L := (Polynomial.hasseDeriv 3 (fibreRep' d_c' B 0)).eval₂ ι (sqrtL β)
  let γ_a_sq : L :=
    if a'.eval₂ ι (sqrtL β) = 0 then
      (r.eval₂ ι (sqrtL β) * h'.eval₂ ι (sqrtL β)) / (Polynomial.derivative a').eval₂ ι (sqrtL β)
    else 0
  let P : L[X] := (Polynomial.X + C c₀) ^ 3 - C (γ_a_sq * f3 ^ 2)
  P.roots.toFinset

set_option maxHeartbeats 4000000 in
lemma card_sum2Forb_le_three {F L : Type*} [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    (d_c' : ℕ) (B a' h' r : F[X]) (β : L) :
    (sum2Forb (L := L) d_c' B a' h' r β).card ≤ 3 := by
  unfold sum2Forb
  dsimp only
  set c₀ : L := (Polynomial.hasseDeriv 2 (fibreRep' d_c' B 0)).eval₂ (algebraMap F L) (sqrtL β)
  set f3 : L := (Polynomial.hasseDeriv 3 (fibreRep' d_c' B 0)).eval₂ (algebraMap F L) (sqrtL β)
  set γ_a_sq : L :=
    if a'.eval₂ (algebraMap F L) (sqrtL β) = 0 then
      (r.eval₂ (algebraMap F L) (sqrtL β) * h'.eval₂ (algebraMap F L) (sqrtL β)) /
        (Polynomial.derivative a').eval₂ (algebraMap F L) (sqrtL β)
    else 0
  set P : L[X] := (Polynomial.X + C c₀) ^ 3 - C (γ_a_sq * f3 ^ 2)
  have hP_deg : P.natDegree ≤ 3 := by
    have h1 : ((Polynomial.X + C c₀ : L[X]) ^ 3).natDegree ≤ 3 := by
      have hx : (Polynomial.X + C c₀ : L[X]).natDegree = 1 := Polynomial.natDegree_X_add_C c₀
      calc ((Polynomial.X + C c₀ : L[X]) ^ 3).natDegree
          ≤ 3 * (Polynomial.X + C c₀ : L[X]).natDegree := Polynomial.natDegree_pow_le
        _ = 3 := by rw [hx, mul_one]
    have h2 : (C (γ_a_sq * f3 ^ 2) : L[X]).natDegree ≤ 3 := by rw [Polynomial.natDegree_C]; omega
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
  exact ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)).trans hP_deg

set_option maxHeartbeats 4000000 in
lemma sum2Forb_poly_ne_zero {L : Type*} [Field L] (c₀ rhs : L) :
    ((Polynomial.X + C c₀ : L[X]) ^ 3 - C rhs) ≠ 0 := by
  have hmon : ((Polynomial.X + C c₀ : L[X]) ^ 3).Monic := (Polynomial.monic_X_add_C c₀).pow 3
  have hdeg3 : ((Polynomial.X + C c₀ : L[X]) ^ 3).degree = ((3 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, (Polynomial.monic_X_add_C c₀).natDegree_pow,
      Polynomial.natDegree_X_add_C, mul_one]
  have hlt : (C rhs : L[X]).degree < ((Polynomial.X + C c₀ : L[X]) ^ 3).degree := by
    rw [hdeg3]; exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (by decide : 0 < 3))
  exact (hmon.sub_of_left hlt).ne_zero

set_option maxHeartbeats 4000000 in
/-- **Single-coset Artin–Schreier cancellation bound for Sum 2** (untwisted `M = 1` on `c'`,
twisted by `ψ₂(resMod a' (r * h' * polyInvMod a' c'))` and coprimality with `a' * g`). -/
lemma sum2_single_coset_bound {a : ℕ} (ha : a ≠ 0)
    (hAS : VandermondeASBound a)
    {d_a' d_g d_c' : ℕ} (hd_a' : 1 ≤ d_a') (hd_c' : 4 ≤ d_c')
    {a' g h' r : (GaloisField 2 a)[X]}
    (ha' : a' ∈ monicOfDegree (GaloisField 2 a) d_a') (ha'_sqf : Squarefree a')
    (hg : g ∈ monicOfDegree (GaloisField 2 a) d_g) (hg_sqf : Squarefree g)
    (_hcop_ag : IsCoprime a' g)
    {B a₁ w0 : (GaloisField 2 a)[X]}
    (hB_mem : B ∈ Bset' (GaloisField 2 a) d_c') (ha₁_mem : a₁ ∈ A1set' (GaloisField 2 a) d_c')
    (hB_ne : B ≠ 0)
    {D' : ℕ}
    (hD'_pos : 1 ≤ D')
    (hsum_D :
      (powPart (C B.leadingCoeff⁻¹ * B)).natDegree +
        (if Even d_c' then d_c' / 2 - 1 - B.natDegree + 1 else 0) + D' = (d_c' + 3) / 4)
    (hw0 : w0.degree < (((d_c' + 3) / 4 : ℕ) : WithBot ℕ))
    (ha₁_good :
      let F := GaloisField 2 a
      let L := AlgebraicClosure F
      let ι : F →+* L := algebraMap F L
      let S_c := sqfPart (C B.leadingCoeff⁻¹ * B)
      let rootsS := (S_c.map ι).roots.toFinset
      D' - 1 ≤ (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β).card) :
    let F := GaloisField 2 a
    let R_c := powPart (C B.leadingCoeff⁻¹ * B)
    ∃ K : ℕ, K ≤ (d_c' - 1) / 2 + d_a' + d_g ∧
      |(∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          let c' := fibreRep' d_c' B a₁ + fourPowComp (w0 + R_c * v)
          if IsCoprime c' (a' * g) then
            (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
          else 0)| ≤
        (∑ j ∈ Finset.range (D' + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ)) *
          ((2 ^ a : ℕ) : ℝ) ^ (((D' : ℝ) + 1) / 2) := by
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha
  set r_c : F[X] := fibreRep' d_c' B a₁
  have hrc_mon : r_c ∈ monicOfDegree F d_c' := fibreRep'_mem_monicOfDegree (by omega) hB_mem ha₁_mem
  have hrc_odd : oddPart r_c = B := oddPart_fibreRep' d_c' B a₁
  set B_mon : F[X] := C B.leadingCoeff⁻¹ * B
  have hB_mon : B_mon.Monic := by
    rw [show B_mon = C B.leadingCoeff⁻¹ * B from rfl, mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hB_ne
  set S_c : F[X] := sqfPart B_mon
  set R_c : F[X] := powPart B_mon
  have hS_mon : S_c.Monic := sqfPart_monic B_mon
  have hR_mon : R_c.Monic := powPart_monic B_mon
  have hcop_SR : IsCoprime S_c R_c := isCoprime_sqfPart_powPart B_mon
  set D_c : ℕ := (d_c' + 3) / 4
  set e_inf : ℕ := if Even d_c' then d_c' / 2 - 1 - B.natDegree + 1 else 0
  have hB_deg_le : B.natDegree ≤ (d_c' - 1) / 2 := by
    by_cases he : Even d_c'
    · have hlt : B.degree < ((d_c' / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hB_mem
      rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hlt
      rcases he with ⟨m, hm⟩; omega
    · have hm : B ∈ monicOfDegree F ((d_c' - 1) / 2) := by simpa [Bset', he] using hB_mem
      have := hm.2; omega
  have hV_deg_bound : ∀ v : F[X], v.degree < (D' : ℕ) →
      (R_c * v).degree < (((D_c - e_inf : ℕ) : WithBot ℕ)) := fun v hv ↦
    lt_of_lt_of_le (degree_mul_lt_of_monic' hR_mon hv) (Nat.cast_le.mpr (by omega))
  -- Case 1: coprimality with `R_c(X^2)` fails at `w0` -> `moebius c' = 0` for all `v`!
  by_cases hcop0 : IsCoprime (r_c + fourPowComp w0) (R_c.comp (Polynomial.X ^ 2))
  swap
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hsum0 : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
        let c' := r_c + fourPowComp (w0 + R_c * v)
        if IsCoprime c' (a' * g) then
          (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      dsimp only
      split_ifs
      · have h0 : moebius (r_c + fourPowComp (w0 + R_c * v)) = 0 :=
          moebius_eq_zero_of_not_isCoprime_powPart' (Q_fr := R_c)
            (by rw [hrc_odd]; exact hB_ne) (by rw [hrc_odd]) (by rw [hrc_odd]; exact hcop0)
        simp [h0]
      · rfl
    rw [hsum0, abs_zero]; positivity
  -- Case 2: Apply equivariant untwisted freezing to `r_c`.
  have hfreeze := moebius_fourPower_subfibre_eq_psi2_equivariant' (L := L) (Q_fr := R_c)
    hcard hrc_mon.1 (by rw [hrc_odd]; exact hB_ne) (by rw [hrc_odd])
    (by rw [hrc_mon.2]; exact hw0) (by rw [hrc_odd]; exact hcop0)
  obtain ⟨ε_c, γ_c, u_c, hε_pm, hsplitS_card, hu_c, hf3_ne, hγ_c_sq, hu_c_frob, hγ_c_frob, hsub⟩ :=
    by simpa only [hrc_odd, hrc_mon.2, B_mon, S_c, D_c, e_inf, ι] using hfreeze
  set rootsS : Finset L := (S_c.map ι).roots.toFinset
  set rootsA : Finset L := (a'.map ι).roots.toFinset
  set rootsG : Finset L := (g.map ι).roots.toFinset
  have hsplitA_card := monic_squarefree_splits_finset (L := L) ha'.1 ha'_sqf
  have hsplitG_card := monic_squarefree_splits_finset (L := L) hg.1 hg_sqf
  have hsplitS : S_c.map ι = ∏ β ∈ rootsS, (Polynomial.X - C β) := hsplitS_card.1
  have hsplitA : a'.map ι = ∏ α ∈ rootsA, (Polynomial.X - C α) := hsplitA_card.1
  have hsplitG : g.map ι = ∏ η ∈ rootsG, (Polynomial.X - C η) := hsplitG_card.1
  have hScard : rootsS.card = S_c.natDegree := hsplitS_card.2
  have hAcard : rootsA.card = d_a' := by rw [hsplitA_card.2, ha'.2]
  have hGcard : rootsG.card = d_g := by rw [hsplitG_card.2, hg.2]
  have hR_ne_S : ∀ β ∈ rootsS, R_c.eval₂ ι β ≠ 0 := by
    intro β hβ hR0
    have hS0 : S_c.eval₂ ι β = 0 := by
      rw [← Polynomial.eval_map, hsplitS, Polynomial.eval_prod]; exact Finset.prod_eq_zero hβ (by simp)
    obtain ⟨x, y, hxy⟩ := hcop_SR
    have hev := congrArg (Polynomial.eval₂ ι β) hxy
    simp [hS0, hR0] at hev
  let u_a : L → L := fun α ↦ sqrtL (r_c.eval₂ ι α)
  let γ_a : L → L := fun α ↦
    sqrtL ((r.eval₂ ι α * h'.eval₂ ι α) / (Polynomial.derivative a').eval₂ ι α)
  have hu_a_sq : ∀ α, (u_a α) ^ 2 = r_c.eval₂ ι α := fun α ↦ sqrtL_sq _
  have hγ_a_sq : ∀ α, (γ_a α) ^ 2 =
      (r.eval₂ ι α * h'.eval₂ ι α) / (Polynomial.derivative a').eval₂ ι α := fun α ↦ sqrtL_sq _
  have hu_a_frob : ∀ α, (u_a α) ^ (2 ^ a) = u_a (α ^ (2 ^ a)) := fun α ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hu_a_sq, hu_a_sq, ← eval₂_pow_two_pow hcard]
  have hγ_a_frob : ∀ α, (γ_a α) ^ (2 ^ a) = γ_a (α ^ (2 ^ a)) := fun α ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hγ_a_sq, hγ_a_sq, div_pow, mul_pow,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard]
  set rootsA_fix := rootsA.filter (fun α ↦ R_c.eval₂ ι (α ^ 2) = 0)
  set rootsA_free := rootsA.filter (fun α ↦ R_c.eval₂ ι (α ^ 2) ≠ 0)
  set rootsG_fix := rootsG.filter (fun η ↦ R_c.eval₂ ι (η ^ 2) = 0)
  set rootsG_free := rootsG.filter (fun η ↦ R_c.eval₂ ι (η ^ 2) ≠ 0)
  have hcop_a'_iff : ∀ (v : F[X]),
      IsCoprime (r_c + fourPowComp (w0 + R_c * v)) a' ↔
        ∀ α ∈ rootsA, (w0 + R_c * v).eval₂ ι (α ^ 2) + u_a α ≠ 0 := fun v ↦ by
    rw [isCoprime_iff_map (L := L), hsplitA, IsCoprime.prod_right_iff]
    refine forall₂_congr fun α _ ↦ ?_
    rw [isCoprime_X_sub_C_iff_eval_ne_zero', Polynomial.eval_map, Polynomial.eval₂_add,
      eval₂_fourPowComp, ← hu_a_sq α, ← CharTwo.add_sq, add_comm, ne_eq, sq, mul_eq_zero, or_self]
  have hcop_g_iff : ∀ (v : F[X]),
      IsCoprime (r_c + fourPowComp (w0 + R_c * v)) g ↔
        ∀ η ∈ rootsG, (w0 + R_c * v).eval₂ ι (η ^ 2) + u_a η ≠ 0 := fun v ↦ by
    rw [isCoprime_iff_map (L := L), hsplitG, IsCoprime.prod_right_iff]
    refine forall₂_congr fun η _ ↦ ?_
    rw [isCoprime_X_sub_C_iff_eval_ne_zero', Polynomial.eval_map, Polynomial.eval₂_add,
      eval₂_fourPowComp, ← hu_a_sq η, ← CharTwo.add_sq, add_comm, ne_eq, sq, mul_eq_zero, or_self]
  -- Subcase 2a: some frozen root of `a'` or `g` vanishes at `w0` -> entire coset sum is 0!
  by_cases hfix_ne :
      (∀ α ∈ rootsA_fix, w0.eval₂ ι (α ^ 2) + u_a α ≠ 0) ∧
      (∀ η ∈ rootsG_fix, w0.eval₂ ι (η ^ 2) + u_a η ≠ 0)
  swap
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hsum0 : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
        let c' := r_c + fourPowComp (w0 + R_c * v)
        if IsCoprime c' (a' * g) then
          (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      dsimp only
      have hnotcop : ¬ IsCoprime (r_c + fourPowComp (w0 + R_c * v)) (a' * g) := by
        intro hcop_ag_v
        rw [IsCoprime.mul_right_iff] at hcop_ag_v
        apply hfix_ne; constructor
        · intro α hα
          obtain ⟨hαA, hR0⟩ := Finset.mem_filter.mp hα
          have hne := (hcop_a'_iff v).mp hcop_ag_v.1 α hαA
          rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hR0, zero_mul, add_zero] at hne
        · intro η hη
          obtain ⟨hηG, hR0⟩ := Finset.mem_filter.mp hη
          have hne := (hcop_g_iff v).mp hcop_ag_v.2 η hηG
          rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hR0, zero_mul, add_zero] at hne
      simp [hnotcop]
    rw [hsum0, abs_zero]; positivity
  -- Subcase 2b: frozen roots of `a'` and `g` do not vanish at `w0`.
  -- Extract Frobenius-fixed constant `c_fixed_A ∈ F` from `rootsA_fix`.
  set fixedSumA : L := ∑ α ∈ rootsA_fix, γ_a α / (w0.eval₂ ι (α ^ 2) + u_a α)
  have hrootsA_fix_frob : ∀ α ∈ rootsA_fix, α ^ (2 ^ a) ∈ rootsA_fix := fun α hα ↦ by
    obtain ⟨hαA, hR0⟩ := Finset.mem_filter.mp hα
    refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard ha'.1.ne_zero hαA, ?_⟩
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, eval₂_pow_two_pow hcard, hR0,
      zero_pow (pow_ne_zero a (by decide : 2 ≠ 0))]
  have hfixA_frob : fixedSumA ^ (2 ^ a) = fixedSumA := by
    refine sum_pow_two_pow_eq_self_of_equivariant a hrootsA_fix_frob _ fun α _ ↦ ?_
    rw [div_pow, add_pow_two_pow, hγ_a_frob α, hu_a_frob α, ← eval₂_pow_two_pow hcard,
      ← pow_mul, mul_comm 2 (2 ^ a), pow_mul]
  obtain ⟨c_fixA, hc_fixA⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hfixA_frob
  -- Package all free poles into `Fin K` via `Fin 3 × L`:
  -- tag 0: `β ∈ rootsS` (pole `β`), tag 1: `α ∈ rootsA_free` (pole `α^2`), tag 2: `η ∈ rootsG_free` (pole `η^2`, γ = 0).
  let IdxFin : Finset (Fin 3 × L) :=
    (rootsS.image fun β ↦ ((0 : Fin 3), β)) ∪
    ((rootsA_free.image fun α ↦ ((1 : Fin 3), α)) ∪
     (rootsG_free.image fun η ↦ ((2 : Fin 3), η)))
  let K : ℕ := IdxFin.card
  have hK_card : Fintype.card IdxFin = K := Fintype.card_coe IdxFin
  let eIdx : Fin K ≃ {p : Fin 3 × L // p ∈ IdxFin} :=
    (finCongr hK_card.symm).trans (Fintype.equivFin {p : Fin 3 × L // p ∈ IdxFin}).symm
  have hK_le : K ≤ (d_c' - 1) / 2 + d_a' + d_g := by
    have hS_le : S_c.natDegree ≤ (d_c' - 1) / 2 := by
      have h1 : S_c.natDegree ≤ B_mon.natDegree := by
        rw [← natDegree_sqfPart_add_powPart hB_mon]; exact Nat.le_add_right _ _
      have h2 : B_mon.natDegree = B.natDegree :=
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB_ne))
      omega
    calc K ≤ (rootsS.image fun β ↦ ((0 : Fin 3), β)).card +
            ((rootsA_free.image fun α ↦ ((1 : Fin 3), α)) ∪
             (rootsG_free.image fun η ↦ ((2 : Fin 3), η))).card := Finset.card_union_le _ _
      _ ≤ rootsS.card + ((rootsA_free.image fun α ↦ ((1 : Fin 3), α)).card +
            (rootsG_free.image fun η ↦ ((2 : Fin 3), η)).card) :=
          Nat.add_le_add Finset.card_image_le (Finset.card_union_le _ _)
      _ ≤ rootsS.card + (rootsA_free.card + rootsG_free.card) :=
          Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
      _ ≤ rootsS.card + (rootsA.card + rootsG.card) :=
          Nat.add_le_add_left (Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)) _
      _ = S_c.natDegree + (d_a' + d_g) := by rw [hScard, hAcard, hGcard]
      _ ≤ (d_c' - 1) / 2 + d_a' + d_g := by omega
  let β_fn : Fin K → L := fun j ↦
    if (eIdx j).1.1 = 0 then (eIdx j).1.2 else ((eIdx j).1.2) ^ 2
  let u_fn : Fin K → L := fun j ↦
    if (eIdx j).1.1 = 0 then (w0.eval₂ ι (eIdx j).1.2 + u_c (eIdx j).1.2) / R_c.eval₂ ι (eIdx j).1.2
    else (w0.eval₂ ι ((eIdx j).1.2 ^ 2) + u_a (eIdx j).1.2) / R_c.eval₂ ι ((eIdx j).1.2 ^ 2)
  let γ_fn : Fin K → L := fun j ↦
    if (eIdx j).1.1 = 0 then γ_c (eIdx j).1.2 / R_c.eval₂ ι (eIdx j).1.2
    else if (eIdx j).1.1 = 1 then γ_a (eIdx j).1.2 / R_c.eval₂ ι ((eIdx j).1.2 ^ 2)
    else 0
  have hmem_Idx : ∀ p : Fin 3 × L, p ∈ IdxFin ↔
      (p.1 = 0 ∧ p.2 ∈ rootsS) ∨ (p.1 = 1 ∧ p.2 ∈ rootsA_free) ∨ (p.1 = 2 ∧ p.2 ∈ rootsG_free) := by
    rintro ⟨tag, x⟩
    simp only [IdxFin, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2 ▸ hy⟩
      · exact Or.inr (Or.inl ⟨h1.symm, h2 ▸ hy⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2 ▸ hy⟩)
    · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)
      · exact Or.inl ⟨x, hx, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨x, hx, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, hx, rfl, rfl⟩)
  -- Hypothesis 1: Frobenius equivariance.
  have hFrob : ∃ σ : Equiv.Perm (Fin K), ∀ j : Fin K,
      β_fn (σ j) = (β_fn j) ^ (2 ^ a) ∧
      u_fn (σ j) = (u_fn j) ^ (2 ^ a) ∧
      γ_fn (σ j) = (γ_fn j) ^ (2 ^ a) := by
    have hAfree_frob : ∀ α ∈ rootsA_free, α ^ (2 ^ a) ∈ rootsA_free := fun α hα ↦ by
      obtain ⟨hαA, hRne⟩ := Finset.mem_filter.mp hα
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard ha'.1.ne_zero hαA, ?_⟩
      rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, eval₂_pow_two_pow hcard]
      exact pow_ne_zero _ hRne
    have hGfree_frob : ∀ η ∈ rootsG_free, η ^ (2 ^ a) ∈ rootsG_free := fun η hη ↦ by
      obtain ⟨hηG, hRne⟩ := Finset.mem_filter.mp hη
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hg.1.ne_zero hηG, ?_⟩
      rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, eval₂_pow_two_pow hcard]
      exact pow_ne_zero _ hRne
    let frobSub : {p : Fin 3 × L // p ∈ IdxFin} → {p : Fin 3 × L // p ∈ IdxFin} := fun x ↦
      ⟨(x.1.1, x.1.2 ^ (2 ^ a)), by
        rw [hmem_Idx]
        rcases (hmem_Idx x.1).mp x.2 with ⟨h0, hx⟩ | ⟨h1, hx⟩ | ⟨h2, hx⟩
        · exact Or.inl ⟨h0, frob_mem_roots_toFinset hcard hS_mon.ne_zero hx⟩
        · exact Or.inr (Or.inl ⟨h1, hAfree_frob _ hx⟩)
        · exact Or.inr (Or.inr ⟨h2, hGfree_frob _ hx⟩)⟩
    have hfrob_inj : Function.Injective frobSub := fun x y hxy ↦ Subtype.ext (Prod.ext
      (congrArg (fun z ↦ z.1.1) hxy)
      (pow_two_pow_injective_of_charTwo (F := F) (L := L) a (congrArg (fun z ↦ z.1.2) hxy)))
    let σ_sub : Equiv.Perm {p : Fin 3 × L // p ∈ IdxFin} :=
      Equiv.ofBijective frobSub (Finite.injective_iff_bijective.mp hfrob_inj)
    let σ : Equiv.Perm (Fin K) := (eIdx.trans σ_sub).trans eIdx.symm
    refine ⟨σ, fun j ↦ ?_⟩
    have hσ_app : eIdx (σ j) = frobSub (eIdx j) := by simp [σ, σ_sub]
    have hpow2 : ∀ z : L, (z ^ (2 ^ a)) ^ 2 = (z ^ 2) ^ (2 ^ a) := fun z ↦ by
      rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul]
    rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, ↓reduceIte]
      refine ⟨trivial, ?_, ?_⟩
      · rw [div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard,
          hu_c_frob _ hx]
      · rw [div_pow, ← eval₂_pow_two_pow hcard, hγ_c_frob _ hx]
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      refine ⟨hpow2 _, ?_, ?_⟩
      · rw [hpow2, div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard,
          ← eval₂_pow_two_pow hcard, hu_a_frob]
      · rw [hpow2, div_pow, ← eval₂_pow_two_pow hcard, hγ_a_frob]
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      refine ⟨hpow2 _, ?_, by simp⟩
      rw [hpow2, div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard,
        ← eval₂_pow_two_pow hcard, hu_a_frob]
  -- Hypothesis 2: Active clusters ≥ `D' - 1` (using `ha₁_good` and cubic `sum2Forb`!).
  have hAct : D' - 1 ≤ ((Finset.univ.image β_fn).filter (fun b ↦
      ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j ↦ β_fn j = b ∧ u_fn j = c), γ_fn j) ≠ 0)).card := by
    let goodS := rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β
    refine ha₁_good.trans (Finset.card_le_card ?_)
    intro β hβ
    obtain ⟨hβS, hβ_notforb⟩ := Finset.mem_filter.mp hβ
    have hRβ : R_c.eval₂ ι β ≠ 0 := hR_ne_S β hβS
    have hmem0 : ((0 : Fin 3), β) ∈ IdxFin := (hmem_Idx _).mpr (Or.inl ⟨rfl, hβS⟩)
    let j0 : Fin K := eIdx.symm ⟨((0 : Fin 3), β), hmem0⟩
    have hj0_eq : eIdx j0 = ⟨((0 : Fin 3), β), hmem0⟩ := eIdx.apply_symm_apply _
    have hj0_β : β_fn j0 = β := by simp [β_fn, hj0_eq]
    have hj0_u : u_fn j0 = (w0.eval₂ ι β + u_c β) / R_c.eval₂ ι β := by simp [u_fn, hj0_eq]
    have hj0_γ : γ_fn j0 = γ_c β / R_c.eval₂ ι β := by simp [γ_fn, hj0_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j0, Finset.mem_univ j0, hj0_β⟩, u_fn j0, ?_⟩
    set clus := Finset.univ.filter (fun j : Fin K ↦ β_fn j = β ∧ u_fn j = u_fn j0)
    -- Every `j ∈ clus` with `γ_fn j ≠ 0` is either `j0` or the unique tag-1 element `(1, sqrtL β)`!
    have huc_eq_ua : u_c β = u_a (sqrtL β) :=
      sq_injective_char2 ((hu_c β hβS).trans (hu_a_sq (sqrtL β)).symm)
    have hsum_val : ∑ j ∈ clus, γ_fn j =
        if hA : sqrtL β ∈ rootsA then
          (γ_c β + γ_a (sqrtL β)) / R_c.eval₂ ι β
        else
          γ_c β / R_c.eval₂ ι β := by
      by_cases hA : sqrtL β ∈ rootsA
      · simp only [hA, ↓reduceDIte]
        have hAfree : sqrtL β ∈ rootsA_free :=
          Finset.mem_filter.mpr ⟨hA, by rw [sqrtL_sq]; exact hRβ⟩
        have hmem1 : ((1 : Fin 3), sqrtL β) ∈ IdxFin := (hmem_Idx _).mpr (Or.inr (Or.inl ⟨rfl, hAfree⟩))
        let j1 : Fin K := eIdx.symm ⟨((1 : Fin 3), sqrtL β), hmem1⟩
        have hj1_eq : eIdx j1 = ⟨((1 : Fin 3), sqrtL β), hmem1⟩ := eIdx.apply_symm_apply _
        have hj1_ne : j0 ≠ j1 := by
          intro heq
          have h1 := congrArg (fun j ↦ (eIdx j).1.1) heq
          simp [hj0_eq, hj1_eq] at h1
        have hj1_mem : j1 ∈ clus := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [β_fn, hj1_eq, sqrtL_sq], by simp [u_fn, hj1_eq, hj0_u, sqrtL_sq, huc_eq_ua]⟩
        have hj0_mem : j0 ∈ clus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_β, rfl⟩
        have hsub : ({j0, j1} : Finset (Fin K)) ⊆ clus := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hj1_ne, hj0_γ, show γ_fn j1 = γ_a (sqrtL β) / R_c.eval₂ ι β by
            simp [γ_fn, hj1_eq, sqrtL_sq], add_div]
        · intro j hj_cl hj_not
          have hj_β : β_fn j = β := (Finset.mem_filter.mp hj_cl).2.1
          rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, _⟩ | ⟨htag, _⟩ | ⟨htag, _⟩
          · exfalso; apply hj_not
            have hval : (eIdx j).1.2 = β := by simpa [β_fn, htag] using hj_β
            have hj_eq : j = j0 := eIdx.injective (Subtype.ext (Prod.ext (by rw [htag, hj0_eq]) (by rw [hval, hj0_eq])))
            rw [hj_eq]; exact Finset.mem_insert_self _ _
          · exfalso; apply hj_not
            have hval : ((eIdx j).1.2) ^ 2 = β := by simpa [β_fn, htag] using hj_β
            have hval' : (eIdx j).1.2 = sqrtL β := sq_injective_char2 (hval.trans (sqrtL_sq β).symm)
            have hj_eq : j = j1 := eIdx.injective (Subtype.ext (Prod.ext (by rw [htag, hj1_eq]) (by rw [hval', hj1_eq])))
            rw [hj_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · simp [γ_fn, htag]
      · simp only [hA, ↓reduceDIte]
        have hj0_mem : j0 ∈ clus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_β, rfl⟩
        rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hj0_mem), Finset.sum_singleton, hj0_γ]
        intro j hj_cl hj_not
        have hj_β : β_fn j = β := (Finset.mem_filter.mp hj_cl).2.1
        rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, _⟩ | ⟨htag, hx⟩ | ⟨htag, _⟩
        · exfalso; apply hj_not; apply Finset.mem_singleton.mpr
          have hval : (eIdx j).1.2 = β := by simpa [β_fn, htag] using hj_β
          exact eIdx.injective (Subtype.ext (Prod.ext (by rw [htag, hj0_eq]) (by rw [hval, hj0_eq])))
        · exfalso
          have hval : ((eIdx j).1.2) ^ 2 = β := by simpa [β_fn, htag] using hj_β
          have hval' : (eIdx j).1.2 = sqrtL β := sq_injective_char2 (hval.trans (sqrtL_sq β).symm)
          exact hA (hval' ▸ (Finset.mem_filter.mp hx).1)
        · simp [γ_fn, htag]
    rw [hsum_val]
    have hnotroot : ((Polynomial.X + C ((Polynomial.hasseDeriv 2 (fibreRep' d_c' B 0)).eval₂ ι (sqrtL β))) ^ 3 -
        C ((if a'.eval₂ ι (sqrtL β) = 0 then
            (r.eval₂ ι (sqrtL β) * h'.eval₂ ι (sqrtL β)) / (Polynomial.derivative a').eval₂ ι (sqrtL β)
          else 0) * ((Polynomial.hasseDeriv 3 (fibreRep' d_c' B 0)).eval₂ ι (sqrtL β)) ^ 2)).eval
        (a₁.eval₂ ι (β ^ 2)) ≠ 0 := by
      intro h0
      apply hβ_notforb
      unfold sum2Forb; dsimp only
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (sum2Forb_poly_ne_zero _ _), Polynomial.IsRoot.def]
      exact h0
    have hf2_eq : (Polynomial.hasseDeriv 2 r_c).eval₂ ι (sqrtL β) =
        a₁.eval₂ ι (β ^ 2) + (Polynomial.hasseDeriv 2 (fibreRep' d_c' B 0)).eval₂ ι (sqrtL β) := by
      rw [show r_c = fibreRep' d_c' B a₁ from rfl, hasseDeriv_two_fibreRep', Polynomial.eval₂_add,
        Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        show (sqrtL β) ^ 4 = β ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sqrtL_sq], add_comm]
    have hf3_eq : (Polynomial.hasseDeriv 3 r_c).eval₂ ι (sqrtL β) =
        (Polynomial.hasseDeriv 3 (fibreRep' d_c' B 0)).eval₂ ι (sqrtL β) := by
      rw [show r_c = fibreRep' d_c' B a₁ from rfl, hasseDeriv_three_fibreRep', hasseDeriv_three_fibreRep']
    have hf3_ne' : (Polynomial.hasseDeriv 3 r_c).eval₂ ι (sqrtL β) ≠ 0 := hf3_ne β hβS
    have hA_iff : sqrtL β ∈ rootsA ↔ a'.eval₂ ι (sqrtL β) = 0 := by
      simp only [rootsA, Multiset.mem_toFinset, Polynomial.mem_roots (ha'.1.map ι).ne_zero,
        Polynomial.IsRoot.def, Polynomial.eval_map]
    split_ifs with hA
    · have ha'0 : a'.eval₂ ι (sqrtL β) = 0 := hA_iff.mp hA
      refine div_ne_zero (fun h0 ↦ hnotroot ?_) hRβ
      have hsq : (γ_c β) ^ 2 = (γ_a (sqrtL β)) ^ 2 := by
        have := CharTwo.add_eq_zero.mp h0; rw [this]
      rw [hγ_c_sq β hβS, hγ_a_sq (sqrtL β)] at hsq
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, ha'0, ↓reduceIte]
      rw [← hf2_eq, ← hf3_eq]
      have hmul := (div_eq_iff (pow_ne_zero 2 hf3_ne')).mp hsq
      exact sub_eq_zero.mpr hmul
    · have ha'ne : a'.eval₂ ι (sqrtL β) ≠ 0 := fun h0 ↦ hA (hA_iff.mpr h0)
      refine div_ne_zero (fun h0 ↦ hnotroot ?_) hRβ
      have hsq := hγ_c_sq β hβS
      rw [h0, zero_pow (by decide : 2 ≠ 0), eq_comm, div_eq_zero_iff] at hsq
      have hcube : ((Polynomial.hasseDeriv 2 r_c).eval₂ ι (sqrtL β)) ^ 3 = 0 :=
        hsq.resolve_right (pow_ne_zero 2 hf3_ne')
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, ha'ne, ↓reduceIte, zero_mul, sub_zero]
      rwa [← hf2_eq]
  -- Define `phaseF : (Fin D' → F) → F` and match the `v`-sum!
  let polyOf : (Fin D' → F) → F[X] := fun v ↦ ((Polynomial.degreeLTEquiv F D').symm v : F[X])
  have hpolyOf_deg : ∀ v : Fin D' → F, (polyOf v).degree < (D' : ℕ) := fun v ↦
    Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F D').symm v).2
  have hpolyOf_eval : ∀ (v : Fin D' → F) (b : L),
      (polyOf v).eval₂ ι b = ∑ i : Fin D', ι (v i) * b ^ (i : ℕ) := fun v b ↦
    eval₂_degreeLTEquiv_symm ι v b
  have hgood_iff : ∀ v : Fin D' → F,
      ((r_c + fourPowComp (w0 + R_c * polyOf v)).Separable ∧
        IsCoprime (r_c + fourPowComp (w0 + R_c * polyOf v)) (a' * g)) ↔
      (∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0) := fun v ↦ by
    have hsep_iff := (hsub (polyOf v) (hV_deg_bound (polyOf v) (hpolyOf_deg v))).2.1
    rw [hsep_iff, IsCoprime.mul_right_iff, hcop_a'_iff, hcop_g_iff]
    constructor
    · rintro ⟨hS, hA, hG⟩ j
      rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩
      · simp only [β_fn, u_fn, htag, ↓reduceIte]
        have hne := hS _ hx; have hRne := hR_ne_S _ hx
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * R_c.eval₂ ι (eIdx j).1.2) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hRne] at hmul; linear_combination hmul
      · simp only [β_fn, u_fn, htag, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        obtain ⟨hαA, hRne⟩ := Finset.mem_filter.mp hx
        have hne := hA _ hαA
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * R_c.eval₂ ι ((eIdx j).1.2 ^ 2)) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hRne] at hmul; linear_combination hmul
      · simp only [β_fn, u_fn, htag, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        obtain ⟨hηG, hRne⟩ := Finset.mem_filter.mp hx
        have hne := hG _ hηG
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * R_c.eval₂ ι ((eIdx j).1.2 ^ 2)) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hRne] at hmul; linear_combination hmul
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · intro β hβ
        have hmem : ((0 : Fin 3), β) ∈ IdxFin := (hmem_Idx _).mpr (Or.inl ⟨rfl, hβ⟩)
        let j : Fin K := eIdx.symm ⟨((0 : Fin 3), β), hmem⟩
        have hj_eq : eIdx j = ⟨((0 : Fin 3), β), hmem⟩ := eIdx.apply_symm_apply _
        have hne := hall j; simp only [β_fn, u_fn, hj_eq, ↓reduceIte] at hne
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
        intro h0; apply hne
        have hRne := hR_ne_S β hβ
        apply mul_right_cancel₀ hRne
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hRne]; linear_combination h0
      · intro α hα
        by_cases hR0 : R_c.eval₂ ι (α ^ 2) = 0
        · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hR0, zero_mul, add_zero]
          exact hfix_ne.1 α (Finset.mem_filter.mpr ⟨hα, hR0⟩)
        · have hmem : ((1 : Fin 3), α) ∈ IdxFin :=
            (hmem_Idx _).mpr (Or.inr (Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨hα, hR0⟩⟩))
          let j : Fin K := eIdx.symm ⟨((1 : Fin 3), α), hmem⟩
          have hj_eq : eIdx j = ⟨((1 : Fin 3), α), hmem⟩ := eIdx.apply_symm_apply _
          have hne := hall j; simp only [β_fn, u_fn, hj_eq, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hne
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
          intro h0; apply hne
          apply mul_right_cancel₀ hR0
          rw [zero_mul, add_mul, div_mul_cancel₀ _ hR0]; linear_combination h0
      · intro η hη
        by_cases hR0 : R_c.eval₂ ι (η ^ 2) = 0
        · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hR0, zero_mul, add_zero]
          exact hfix_ne.2 η (Finset.mem_filter.mpr ⟨hη, hR0⟩)
        · have hmem : ((2 : Fin 3), η) ∈ IdxFin :=
            (hmem_Idx _).mpr (Or.inr (Or.inr ⟨rfl, Finset.mem_filter.mpr ⟨hη, hR0⟩⟩))
          let j : Fin K := eIdx.symm ⟨((2 : Fin 3), η), hmem⟩
          have hj_eq : eIdx j = ⟨((2 : Fin 3), η), hmem⟩ := eIdx.apply_symm_apply _
          have hne := hall j; simp only [β_fn, u_fn, hj_eq, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hne
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
          intro h0; apply hne
          apply mul_right_cancel₀ hR0
          rw [zero_mul, add_mul, div_mul_cancel₀ _ hR0]; linear_combination h0
  -- Phase function `phaseF` on good `v`:
  have hphase_ex : ∀ v : Fin D' → F,
      ∃ ph : F, (∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0) →
        let c' := r_c + fourPowComp (w0 + R_c * polyOf v)
        ι ph = ∑ j : Fin K, γ_fn j / ((∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j) ∧
        (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ) =
          ((ε_c * psi2 a c_fixA : ℤ) : ℝ) * (psi2 a ph : ℝ) := by
    intro v
    by_cases hv : ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0
    · obtain ⟨hsep, hcop_ag_v⟩ := (hgood_iff v).mpr hv
      have hcop_a'_v : IsCoprime (r_c + fourPowComp (w0 + R_c * polyOf v)) a' :=
        (IsCoprime.mul_right_iff.mp hcop_ag_v).1
      obtain ⟨sum_c, hsum_c, hmoeb_c⟩ :=
        (hsub (polyOf v) (hV_deg_bound (polyOf v) (hpolyOf_deg v))).2.2 hsep
      set c' := r_c + fourPowComp (w0 + R_c * polyOf v)
      set res_F : F := (frobeniusEquiv F 2).symm (resMod a' (r * h' * polyInvMod a' c'))
      have hres_sq : res_F ^ 2 = resMod a' (r * h' * polyInvMod a' c') :=
        (frobeniusEquiv F 2).apply_symm_apply _
      have hres_L : ι res_F = ∑ α ∈ rootsA, γ_a α / ((w0 + R_c * polyOf v).eval₂ ι (α ^ 2) + u_a α) := by
        apply sq_injective_char2
        rw [← map_pow, hres_sq, algebraMap_resMod_eq_sum_roots ha' hd_a' hAcard hsplitA, CharTwo.sum_sq]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        have ha'_0 : a'.eval₂ ι α = 0 := by
          rw [← Polynomial.eval_map, hsplitA, Polynomial.eval_prod]; exact Finset.prod_eq_zero hα (by simp)
        have hc'_ev : c'.eval₂ ι α = ((w0 + R_c * polyOf v).eval₂ ι (α ^ 2) + u_a α) ^ 2 := by
          rw [show c' = r_c + fourPowComp (w0 + R_c * polyOf v) from rfl, Polynomial.eval₂_add,
            eval₂_fourPowComp, CharTwo.add_sq, hu_a_sq, add_comm]
        have hc'_ne : c'.eval₂ ι α ≠ 0 := by
          rw [hc'_ev]; exact pow_ne_zero 2 ((hcop_a'_iff (polyOf v)).mp hcop_a'_v α hα)
        have hinv_ev : (polyInvMod a' c').eval₂ ι α = (c'.eval₂ ι α)⁻¹ := by
          obtain ⟨q, hq⟩ := polyInvMod_spec hcop_a'_v.symm
          have hev := congrArg (Polynomial.eval₂ ι α) hq
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_one,
            Polynomial.eval₂_mul, ha'_0, zero_mul] at hev
          exact mul_left_cancel₀ hc'_ne ((sub_eq_zero.mp hev).trans (mul_inv_cancel₀ hc'_ne).symm)
        rw [div_pow, hγ_a_sq, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hinv_ev, hc'_ev]; ring
      -- Split `rootsA` into `rootsA_fix ∪ rootsA_free`!
      have hres_split : ι (res_F + c_fixA) =
          ∑ α ∈ rootsA_free, γ_a α / ((w0 + R_c * polyOf v).eval₂ ι (α ^ 2) + u_a α) := by
        have hdisj : Disjoint rootsA_fix rootsA_free := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hunion : rootsA = rootsA_fix ∪ rootsA_free := by
          ext α; simp only [rootsA_fix, rootsA_free, Finset.mem_union, Finset.mem_filter]
          by_cases h0 : R_c.eval₂ ι (α ^ 2) = 0
          · simp [h0]
          · simp [h0]
        have hfix_eq : ∑ α ∈ rootsA_fix, γ_a α / ((w0 + R_c * polyOf v).eval₂ ι (α ^ 2) + u_a α) =
            fixedSumA := Finset.sum_congr rfl fun α hα ↦ by
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, (Finset.mem_filter.mp hα).2, zero_mul, add_zero]
        rw [map_add, hres_L, hc_fixA, hunion, Finset.sum_union hdisj, hfix_eq]
        rw [add_comm fixedSumA, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      refine ⟨sum_c + (res_F + c_fixA), fun _ ↦ ⟨?_, ?_⟩⟩
      · -- Match `ι (sum_c + (res_F + c_fixA))` to `∑ j : Fin K, γ_fn j / (v(β_fn j) + u_fn j)`!
        rw [map_add, hsum_c, hres_split]
        have hsum_K : (∑ j : Fin K, γ_fn j / ((∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j)) =
            ∑ p ∈ IdxFin,
              if p.1 = 0 then γ_c p.2 / ((w0 + R_c * polyOf v).eval₂ ι p.2 + u_c p.2)
              else if p.1 = 1 then γ_a p.2 / ((w0 + R_c * polyOf v).eval₂ ι (p.2 ^ 2) + u_a p.2)
              else 0 := by
          rw [← Finset.sum_coe_sort IdxFin]
          refine Fintype.sum_equiv eIdx _ _ fun j ↦ ?_
          rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩
          · simp only [β_fn, u_fn, γ_fn, htag, ↓reduceIte]
            have hRne := hR_ne_S _ hx
            rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval, div_div]
            congr 1
            rw [mul_add, mul_div_cancel₀ _ hRne]; ring
          · simp only [β_fn, u_fn, γ_fn, htag, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
            have hRne := (Finset.mem_filter.mp hx).2
            rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval, div_div]
            congr 1
            rw [mul_add, mul_div_cancel₀ _ hRne]; ring
          · simp only [γ_fn, htag, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
              ↓reduceIte, zero_div]
        rw [hsum_K]
        have hd01 : Disjoint (rootsS.image fun β ↦ ((0 : Fin 3), β))
            ((rootsA_free.image fun α ↦ ((1 : Fin 3), α)) ∪ (rootsG_free.image fun η ↦ ((2 : Fin 3), η))) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          rcases Finset.mem_union.mp h2 with h2 | h2
          · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
            have hfst : (1 : Fin 3) = 0 := congrArg Prod.fst he
            exact (by decide : (1 : Fin 3) ≠ 0) hfst
          · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
            have hfst : (2 : Fin 3) = 0 := congrArg Prod.fst he
            exact (by decide : (2 : Fin 3) ≠ 0) hfst
        have hd12 : Disjoint (rootsA_free.image fun α ↦ ((1 : Fin 3), α))
            (rootsG_free.image fun η ↦ ((2 : Fin 3), η)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
          have hfst : (2 : Fin 3) = 1 := congrArg Prod.fst he
          exact (by decide : (2 : Fin 3) ≠ 1) hfst
        dsimp only [IdxFin]
        rw [Finset.sum_union hd01, Finset.sum_union hd12,
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
        simp [ι]
      · rw [hmoeb_c, ← hres_sq, psi2_sq a res_F (pow_two_pow_eq_self_of_card hcard _)]
        have hpsi_sum : psi2 a (sum_c + (res_F + c_fixA)) =
            psi2 a sum_c * psi2 a res_F * psi2 a c_fixA := by
          rw [psi2_add a sum_c _ (pow_two_pow_eq_self_of_card hcard _) (pow_two_pow_eq_self_of_card hcard _),
            psi2_add a res_F c_fixA (pow_two_pow_eq_self_of_card hcard _) (pow_two_pow_eq_self_of_card hcard _),
            mul_assoc]
        have hcf_sq : (psi2 a c_fixA : ℝ) * (psi2 a c_fixA : ℝ) = 1 := by
          rcases psi2_eq_one_or_neg_one a c_fixA with h | h <;> simp [h]
        push_cast [hpsi_sum]
        calc (ε_c : ℝ) * (psi2 a sum_c : ℝ) * (psi2 a res_F : ℝ)
            = (ε_c : ℝ) * (psi2 a sum_c : ℝ) * (psi2 a res_F : ℝ) * ((psi2 a c_fixA : ℝ) * (psi2 a c_fixA : ℝ)) := by
              rw [hcf_sq, mul_one]
          _ = (ε_c : ℝ) * (psi2 a c_fixA : ℝ) * ((psi2 a sum_c : ℝ) * (psi2 a res_F : ℝ) * (psi2 a c_fixA : ℝ)) := by
              ring
    · exact ⟨0, fun hv' ↦ absurd hv' hv⟩
  choose phaseF hphaseF using hphase_ex
  have hε_tot : |((ε_c * psi2 a c_fixA : ℤ) : ℝ)| = 1 := by
    push_cast; rw [abs_mul, abs_psi2_eq_one, mul_one]
    rcases hε_pm with h | h <;> simp [h]
  refine ⟨K, hK_le, ?_⟩
  have hsum_eq :
      (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          let c' := r_c + fourPowComp (w0 + R_c * v)
          if IsCoprime c' (a' * g) then
            (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
          else 0) =
      ((ε_c * psi2 a c_fixA : ℤ) : ℝ) *
        ∑ v ∈ Finset.univ.filter (fun v : Fin D' → F ↦
            ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0),
          (psi2 a (phaseF v) : ℝ) := by
    rw [Finset.mul_sum]
    have hbij : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          let c' := r_c + fourPowComp (w0 + R_c * v)
          if IsCoprime c' (a' * g) then
            (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
          else 0) =
        ∑ v : Fin D' → F,
          let c' := r_c + fourPowComp (w0 + R_c * polyOf v)
          if IsCoprime c' (a' * g) then
            (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
          else 0 := by
      symm
      refine Finset.sum_bij (fun v _ ↦ polyOf v)
        (fun v _ ↦ (finite_degree_lt (F := F) D').mem_toFinset.mpr (hpolyOf_deg v))
        (fun _ _ _ _ he ↦ (Polynomial.degreeLTEquiv F D').symm.injective (Subtype.ext he))
        (fun w hw ↦ ⟨Polynomial.degreeLTEquiv F D' ⟨w, Polynomial.mem_degreeLT.mpr
            ((finite_degree_lt (F := F) D').mem_toFinset.mp hw)⟩, Finset.mem_univ _,
          by change ((Polynomial.degreeLTEquiv F D').symm (Polynomial.degreeLTEquiv F D' _) : F[X]) = w
             rw [(Polynomial.degreeLTEquiv F D').symm_apply_apply]⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin D' → F ↦ ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0)]
    have hzero_bad : ∑ v ∈ Finset.univ.filter (fun v : Fin D' → F ↦
          ¬ ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0),
        (let c' := r_c + fourPowComp (w0 + R_c * polyOf v)
         if IsCoprime c' (a' * g) then
           (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
         else 0) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hnot := (Finset.mem_filter.mp hv).2
      dsimp only
      split_ifs with hcop_v
      · have hnotsep : ¬ (r_c + fourPowComp (w0 + R_c * polyOf v)).Separable := fun hsep ↦
          hnot ((hgood_iff v).mp ⟨hsep, hcop_v⟩)
        simp [moebius_eq_zero_of_not_separable hnotsep]
      · rfl
    rw [hzero_bad, add_zero]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hgood := (Finset.mem_filter.mp hv).2
    have hcop_v := ((hgood_iff v).mpr hgood).2
    dsimp only; simp only [hcop_v, ↓reduceIte]
    exact (hphaseF v hgood).2
  rw [hsum_eq, abs_mul, hε_tot, one_mul]
  exact hAS D' K hD'_pos β_fn u_fn γ_fn hFrob hAct phaseF (fun v hv ↦ (hphaseF v hv).1)

set_option maxHeartbeats 4000000 in
/-- **Inactive `a₁` MDS count bound for Sum 2**:
at most `2 * 12 ^ D_v` polynomials `a₁ ∈ A1set' F d_c'` fail the Sum 2 active-cluster condition. -/
lemma sum2_badA1_ncard_le {F : Type*} [Field F] [Finite F] [CharP F 2]
    {d_c' : ℕ} (hd_c' : 4 ≤ d_c') {a' h' r B : F[X]}
    (hB_mem : B ∈ Bset' F d_c') (hB_ne : B ≠ 0)
    {D' : ℕ}
    (hsum_D :
      (powPart (C B.leadingCoeff⁻¹ * B)).natDegree +
        (if Even d_c' then d_c' / 2 - 1 - B.natDegree + 1 else 0) + D' = (d_c' + 3) / 4) :
    let L := AlgebraicClosure F
    let ι : F →+* L := algebraMap F L
    let S_c := sqfPart (C B.leadingCoeff⁻¹ * B)
    let rootsS := (S_c.map ι).roots.toFinset
    Set.ncard {a₁ ∈ A1set' F d_c' |
      ¬ (D' - 1 ≤ (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β).card)} ≤
      2 * 12 ^ ((d_c' + 1) / 4) := by
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  set B_mon := C B.leadingCoeff⁻¹ * B
  have hB_mon : B_mon.Monic := by
    rw [show B_mon = C B.leadingCoeff⁻¹ * B from rfl, mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hB_ne
  set S_c := sqfPart B_mon
  set R_c := powPart B_mon
  set rootsS := (S_c.map ι).roots.toFinset
  set D_v := (d_c' + 1) / 4
  by_cases hD1 : D' ≤ 1
  · have hemp : {a₁ ∈ A1set' F d_c' |
        ¬ (D' - 1 ≤ (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β).card)} = ∅ := by
      ext a₁; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _; omega
    dsimp only; rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  have hScard : rootsS.card = S_c.natDegree := (monic_squarefree_splits_finset (L := L) (sqfPart_monic B_mon) (sqfPart_squarefree B_mon)).2
  have hSR_deg : S_c.natDegree + R_c.natDegree = B.natDegree := by
    rw [natDegree_sqfPart_add_powPart hB_mon, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB_ne))]
  have hS_ge_Dv : D_v + (D' - 1) ≤ S_c.natDegree + 1 := by
    by_cases he : Even d_c'
    · rcases he with ⟨m, hm⟩
      have hB_lt : B.degree < ((d_c' / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', show Even d_c' from ⟨m, hm⟩] using hB_mem
      rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hB_lt
      simp only [show Even d_c' from ⟨m, hm⟩, ↓reduceIte] at hsum_D
      omega
    · have hB_m : B ∈ monicOfDegree F ((d_c' - 1) / 2) := by simpa [Bset', he] using hB_mem
      have hB_deg := hB_m.2
      simp only [he, ↓reduceIte] at hsum_D
      have hodd := Nat.not_even_iff_odd.mp he
      rcases hodd with ⟨m, hm⟩
      omega
  have hS_le_2Dv : S_c.natDegree ≤ 2 * D_v + 1 := by
    by_cases he : Even d_c'
    · rcases he with ⟨m, hm⟩
      have hB_lt : B.degree < ((d_c' / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', show Even d_c' from ⟨m, hm⟩] using hB_mem
      rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hB_lt
      omega
    · have hB_m : B ∈ monicOfDegree F ((d_c' - 1) / 2) := by simpa [Bset', he] using hB_mem
      have hB_deg := hB_m.2
      omega
  set S_sq : Finset L := rootsS.image (fun β ↦ β ^ 2)
  have hsq_inj : Function.Injective (fun β : L ↦ β ^ 2) := fun _ _ h ↦ sq_injective_char2 h
  have hSsq_card : S_sq.card = S_c.natDegree := by rw [Finset.card_image_of_injective _ hsq_inj, hScard]
  let forb_sq : L → Finset L := fun z ↦ sum2Forb (L := L) d_c' B a' h' r (sqrtL z)
  have hsub : {a₁ ∈ A1set' F d_c' |
      ¬ (D' - 1 ≤ (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β).card)} ⊆
      {a₁ : F[X] | a₁.degree < (D_v : ℕ) ∧
        D_v ≤ (S_sq.filter fun z ↦ a₁.eval₂ ι z ∈ forb_sq z).card} := by
    intro a₁ ⟨ha₁_deg, ha₁_bad⟩
    refine ⟨ha₁_deg, ?_⟩
    have hcomp := Finset.card_filter_add_card_filter_not (s := rootsS)
      (fun β ↦ a₁.eval₂ ι (β ^ 2) ∈ sum2Forb (L := L) d_c' B a' h' r β)
    have hhits_eq : (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∈ sum2Forb (L := L) d_c' B a' h' r β).card =
        (S_sq.filter fun z ↦ a₁.eval₂ ι z ∈ forb_sq z).card := by
      refine Finset.card_bij (fun β _ ↦ β ^ 2) ?_ (fun _ _ _ _ h ↦ hsq_inj h) ?_
      · intro β hβ
        obtain ⟨hβS, hmem⟩ := Finset.mem_filter.mp hβ
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hβS, by simpa only [forb_sq, sqrtL_sq_cancel] using hmem⟩
      · intro z hz
        obtain ⟨hzS, hmem⟩ := Finset.mem_filter.mp hz
        obtain ⟨β, hβS, rfl⟩ := Finset.mem_image.mp hzS
        exact ⟨β, Finset.mem_filter.mpr ⟨hβS, by simpa only [forb_sq, sqrtL_sq_cancel] using hmem⟩, rfl⟩
    omega
  have hfin : ({a₁ : F[X] | a₁.degree < (D_v : ℕ) ∧
      D_v ≤ (S_sq.filter fun z ↦ a₁.eval₂ ι z ∈ forb_sq z).card}).Finite :=
    (finite_degree_lt D_v).subset fun _ h ↦ h.1
  have hmds := ncard_degreeLT_multi_hits_le (F := F) S_sq forb_sq 3 D_v D_v
    (fun z _ ↦ card_sum2Forb_le_three d_c' B a' h' r (sqrtL z))
  have hch_le : Nat.choose S_sq.card D_v ≤ 2 * 4 ^ D_v := by
    have h1 : Nat.choose S_sq.card D_v ≤ 2 ^ S_sq.card := by
      by_cases hle : D_v ≤ S_sq.card
      · calc Nat.choose S_sq.card D_v
            ≤ ∑ j ∈ Finset.range (S_sq.card + 1), Nat.choose S_sq.card j :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          _ = 2 ^ S_sq.card := Nat.sum_range_choose S_sq.card
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    calc Nat.choose S_sq.card D_v ≤ 2 ^ S_sq.card := h1
      _ ≤ 2 ^ (2 * D_v + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      _ = 2 * 4 ^ D_v := by rw [pow_succ, pow_mul]; norm_num; ring
  calc Set.ncard {a₁ ∈ A1set' F d_c' |
          ¬ (D' - 1 ≤ (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β).card)}
      ≤ Set.ncard {a₁ : F[X] | a₁.degree < (D_v : ℕ) ∧
          D_v ≤ (S_sq.filter fun z ↦ a₁.eval₂ ι z ∈ forb_sq z).card} := Set.ncard_le_ncard hsub hfin
    _ ≤ Nat.card F ^ (D_v - D_v) * 3 ^ D_v * Nat.choose S_sq.card D_v := hmds
    _ = 3 ^ D_v * Nat.choose S_sq.card D_v := by rw [Nat.sub_self, pow_zero, one_mul]
    _ ≤ 3 ^ D_v * (2 * 4 ^ D_v) := Nat.mul_le_mul_left _ hch_le
    _ = 2 * 12 ^ D_v := by rw [show (12 : ℕ) = 3 * 4 by decide, mul_pow]; ring

set_option maxHeartbeats 4000000 in
/-- **Full inner Sum 2 bound** (stratified by `t = deficitPow d_B B` with `α = 601 / 100`). -/
lemma sum2_inner_bound {a : ℕ} (ha : 19 ≤ a)
    (hAS : VandermondeASBound a)
    {d_a' d_g d_c' : ℕ} (hd_a' : 1 ≤ d_a') (hd_c' : 8 ≤ d_c')
    (hratio : (((d_c' - 1) / 2 + d_a' + d_g : ℕ) : ℝ) / (((d_c' + 3) / 4 : ℕ) : ℝ) ≤ 601 / 100)
    {a' g h' r : (GaloisField 2 a)[X]}
    (ha' : a' ∈ monicOfDegree (GaloisField 2 a) d_a') (ha'_sqf : Squarefree a')
    (hg : g ∈ monicOfDegree (GaloisField 2 a) d_g) (hg_sqf : Squarefree g)
    (hcop_ag : IsCoprime a' g) :
    let F := GaloisField 2 a
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    let D_c := (d_c' + 3) / 4
    let D_v := (d_c' + 1) / 4
    |(∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset,
        if IsCoprime c' (a' * g) then
          (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
        else 0)| ≤
      (10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
        q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) +
      2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) := by
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have ha0 : a ≠ 0 := by omega
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha0
  have hq4 : 4 ≤ Nat.card F := by rw [hcard]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hq_eq : (Nat.card F : ℝ) = q := by rw [hcard]
  have hqpos : (0 : ℝ) < q := by simp only [q]; positivity
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast (Nat.one_le_pow a 2 (by decide))
  set D_c : ℕ := (d_c' + 3) / 4
  set D_v : ℕ := (d_c' + 1) / 4
  set d_B : ℕ := (d_c' - 1) / 2
  set K_c : ℕ := if Even d_c' then d_c' / 2 else (d_c' - 1) / 2
  have hKc_sum : K_c + D_v + D_c = d_c' := by
    rcases Nat.even_or_odd' d_c' with ⟨m, rfl | rfl⟩
    · simp only [K_c, D_v, D_c, show Even (2 * m) from ⟨m, by omega⟩, ↓reduceIte]; omega
    · simp only [K_c, D_v, D_c, show ¬ Even (2 * m + 1) by rintro ⟨k, hk⟩; omega, ↓reduceIte]; omega
  have hDc_pos : 1 ≤ D_c := by omega
  let summand (c' : F[X]) : ℝ :=
    if IsCoprime c' (a' * g) then
      (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
    else 0
  have hsummand_le1 : ∀ c', |summand c'| ≤ 1 := fun c' ↦ by
    dsimp only [summand]; split_ifs
    · rw [abs_mul, abs_psi2_eq_one, mul_one]; exact abs_moebius_le_one c'
    · simp
  dsimp only
  rw [sum_monicOfDegree_eq_triple_sum' (by omega : 1 ≤ d_c') summand]
  set Bfin := (Bset'_finite (F := F) d_c').toFinset
  set Afin := (A1set'_finite (F := F) d_c').toFinset
  set Wfin := (Wset'_finite (F := F) d_c').toFinset
  have hAfin_card : (Afin.card : ℝ) = q ^ D_v := by
    rw [← hq_eq]; exact_mod_cast (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_A1set'])
  have hWfin_card : (Wfin.card : ℝ) = q ^ D_c := by
    rw [← hq_eq]; exact_mod_cast (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_Wset'])
  have hBfin_card : (Bfin.card : ℝ) = q ^ K_c := by
    rw [← hq_eq]; exact_mod_cast (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_Bset'])
  -- Measure bound for `B ∈ Bfin` with `t ≤ deficitPow d_B B`:
  have hB_meas : ∀ t : ℕ, ((Bfin.filter fun B ↦ t ≤ deficitPow d_B B).card : ℝ) ≤
      10 * q ^ ((K_c : ℝ) - (t : ℝ) / 2) := by
    intro t
    have hset : ((Bfin.filter fun B ↦ t ≤ deficitPow d_B B) : Set F[X]) =
        {B ∈ Bset' F d_c' | t ≤ deficitPow d_B B} := by
      ext B; simp [Bfin]
    rw [← Set.ncard_coe_finset, hset]
    by_cases he : Even d_c'
    · rcases he with ⟨m, hm⟩
      have hKc_eq : K_c = d_B + 1 := by simp only [K_c, show Even d_c' from ⟨m, hm⟩, ↓reduceIte, d_B]; omega
      have hBset_eq : {B ∈ Bset' F d_c' | t ≤ deficitPow d_B B} =
          {B : F[X] | B.degree < ((d_B + 1 : ℕ) : WithBot ℕ) ∧ t ≤ deficitPow d_B B} := by
        ext B; simp only [Bset', show Even d_c' from ⟨m, hm⟩, ↓reduceIte, Set.mem_ofPred_eq,
          show d_c' / 2 = d_B + 1 by omega]
      rw [hBset_eq, hKc_eq, ← hq_eq]
      simpa only [Nat.cast_add, Nat.cast_one] using ncard_degreeLT_deficitPow_ge_le hq4 d_B t
    · have hKc_eq : K_c = d_B := by simp only [K_c, he, ↓reduceIte, d_B]
      have hBset_eq : Bset' F d_c' = monicOfDegree F d_B := by simp only [Bset', he, ↓reduceIte, d_B]
      have hsub : {B ∈ Bset' F d_c' | t ≤ deficitPow d_B B} ⊆
          {B : F[X] | B ∈ monicOfDegree F d_B ∧ t ≤ (powPart B).natDegree} := by
        intro B ⟨hBm, hdt⟩
        rw [hBset_eq] at hBm
        refine ⟨hBm, ?_⟩
        simp only [deficitPow, hBm.1.ne_zero, ↓reduceIte, hBm.2, Nat.sub_self, zero_add,
          hBm.1.leadingCoeff, inv_one, map_one, one_mul] at hdt
        exact hdt
      have hfin : ({B : F[X] | B ∈ monicOfDegree F d_B ∧ t ≤ (powPart B).natDegree}).Finite :=
        (monicOfDegree_finite d_B).subset fun _ h ↦ h.1
      calc (Set.ncard {B ∈ Bset' F d_c' | t ≤ deficitPow d_B B} : ℝ)
          ≤ (Set.ncard {B : F[X] | B ∈ monicOfDegree F d_B ∧ t ≤ (powPart B).natDegree} : ℝ) := by
            exact_mod_cast Set.ncard_le_ncard hsub hfin
        _ ≤ 4 * (Nat.card F : ℝ) ^ ((d_B : ℝ) - (t : ℝ) / 2) := ncard_monic_powPart_ge_le hq4 d_B t
        _ ≤ 10 * q ^ ((K_c : ℝ) - (t : ℝ) / 2) := by
            rw [hKc_eq, hq_eq]; linarith [Real.rpow_nonneg hqpos.le ((d_B : ℝ) - (t : ℝ) / 2)]
  -- Split `Bfin` into `Btail` (`B = 0` or `e_inf + R_c.natDegree ≥ D_c`) and `Bmain` (`B ≠ 0` and `D' ≥ 1`).
  let e_inf_fn (B : F[X]) : ℕ := if Even d_c' then d_c' / 2 - 1 - B.natDegree + 1 else 0
  let R_c_fn (B : F[X]) : F[X] := powPart (C B.leadingCoeff⁻¹ * B)
  let isMain (B : F[X]) : Prop := B ≠ 0 ∧ (R_c_fn B).natDegree + e_inf_fn B < D_c
  set Bmain := Bfin.filter isMain
  set Btail := Bfin.filter (fun B ↦ ¬ isMain B)
  have hsplit_B :
      |∑ B ∈ Bfin, ∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| ≤
      (∑ B ∈ Btail, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|) +
      (∑ B ∈ Bmain, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|) := by
    rw [← Finset.sum_filter_add_sum_filter_not Bfin isMain, add_comm]
    exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
  -- 1. Bound `Btail` (every `B ∈ Btail` satisfies `D_c - 1 ≤ deficitPow d_B B`!).
  have hBtail_le :
      ∑ B ∈ Btail, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| ≤
        10 * q * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
    have hsub_tail : Btail ⊆ Bfin.filter (fun B ↦ D_c - 1 ≤ deficitPow d_B B) := by
      intro B hB
      obtain ⟨hBm, hnot⟩ := Finset.mem_filter.mp hB
      refine Finset.mem_filter.mpr ⟨hBm, ?_⟩
      by_cases hB0 : B = 0
      · rw [hB0, deficitPow_zero]; omega
      · have hge : D_c ≤ (R_c_fn B).natDegree + e_inf_fn B := by
          by_contra hlt; exact hnot ⟨hB0, Nat.lt_of_not_ge hlt⟩
        simp only [deficitPow, hB0, ↓reduceIte]
        dsimp only [R_c_fn] at hge
        by_cases he : Even d_c'
        · rcases he with ⟨m, hm⟩
          have h1 : e_inf_fn B = (d_B - B.natDegree) + 1 := by
            simp only [e_inf_fn, show Even d_c' from ⟨m, hm⟩, ↓reduceIte, d_B]; omega
          omega
        · have h1 : e_inf_fn B = 0 := by simp [e_inf_fn, he]
          omega
    have htriv_B : ∀ B, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| ≤
        q ^ D_v * q ^ D_c := fun B ↦ by
      calc |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|
          ≤ ∑ a₁ ∈ Afin, |∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a₁ ∈ Afin, q ^ D_c := Finset.sum_le_sum fun a₁ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ ↦ hsummand_le1 _).trans
              (by simp [hWfin_card]))
        _ = q ^ D_v * q ^ D_c := by simp [hAfin_card]
    have htail_card : (Btail.card : ℝ) ≤ 10 * q ^ ((K_c : ℝ) - ((D_c - 1 : ℕ) : ℝ) / 2) :=
      ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub_tail)).trans (hB_meas (D_c - 1))
    calc ∑ B ∈ Btail, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|
        ≤ ∑ _B ∈ Btail, q ^ D_v * q ^ D_c := Finset.sum_le_sum fun B _ ↦ htriv_B B
      _ = (Btail.card : ℝ) * (q ^ D_v * q ^ D_c) := by simp
      _ ≤ (10 * q ^ ((K_c : ℝ) - ((D_c - 1 : ℕ) : ℝ) / 2)) * (q ^ D_v * q ^ D_c) :=
          mul_le_mul_of_nonneg_right htail_card (by positivity)
      _ ≤ 10 * q * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
          have hLHS_r : (10 * q ^ ((K_c : ℝ) - ((D_c - 1 : ℕ) : ℝ) / 2)) * (q ^ D_v * q ^ D_c) =
              10 * (q ^ ((K_c : ℝ) - ((D_c - 1 : ℕ) : ℝ) / 2) * q ^ (D_v : ℝ) * q ^ (D_c : ℝ)) := by
            rw [Real.rpow_natCast, Real.rpow_natCast]; ring
          have hRHS_r : 10 * q * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) =
              10 * (q ^ (1 : ℝ) * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) := by
            rw [Real.rpow_one]; ring
          rw [hLHS_r, hRHS_r, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by norm_num)
          rw [Nat.cast_sub hDc_pos, Nat.cast_one]
          have hKcR : (K_c : ℝ) + (D_v : ℝ) + (D_c : ℝ) = (d_c' : ℝ) := by exact_mod_cast hKc_sum
          linarith
  -- 2. For each `B ∈ Bmain`, split `Afin` into `Agood B` and `Abad B`!
  let isGoodA1 (B a₁ : F[X]) : Prop :=
    let S_c := sqfPart (C B.leadingCoeff⁻¹ * B)
    let rootsS := (S_c.map ι).roots.toFinset
    let D' := D_c - e_inf_fn B - (R_c_fn B).natDegree
    D' - 1 ≤ (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β).card
  have hperB_split : ∀ B ∈ Bmain,
      |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| ≤
        2 * (12 : ℝ) ^ D_v * q ^ D_c +
        q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
          q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2) := by
    intro B hB
    obtain ⟨hBm, hBne, hltD⟩ := Finset.mem_filter.mp hB
    have hB_mem : B ∈ Bset' F d_c' := (Bset'_finite (F := F) d_c').mem_toFinset.mp hBm
    set D' := D_c - e_inf_fn B - (R_c_fn B).natDegree
    have hD'_pos : 1 ≤ D' := by omega
    have hsum_D : (R_c_fn B).natDegree + e_inf_fn B + D' = D_c := by omega
    rw [← Finset.sum_filter_add_sum_filter_not Afin (isGoodA1 B), add_comm]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · -- Bad `a₁` contribution:
      have hbad_card : ((Afin.filter fun a₁ ↦ ¬ isGoodA1 B a₁).card : ℝ) ≤ 2 * (12 : ℝ) ^ D_v := by
        have hset : ((Afin.filter fun a₁ ↦ ¬ isGoodA1 B a₁) : Set F[X]) =
            {a₁ ∈ A1set' F d_c' | ¬ isGoodA1 B a₁} := by ext a₁; simp [Afin]
        rw [← Set.ncard_coe_finset, hset]
        exact_mod_cast sum2_badA1_ncard_le (F := F) (by omega : 4 ≤ d_c') hB_mem hBne hsum_D
      calc |∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 B a₁), ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|
          ≤ ∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 B a₁), |∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 B a₁), q ^ D_c :=
            Finset.sum_le_sum fun a₁ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun w _ ↦ hsummand_le1 _).trans (by simp [hWfin_card]))
        _ = ((Afin.filter fun a₁ ↦ ¬ isGoodA1 B a₁).card : ℝ) * q ^ D_c := by simp
        _ ≤ (2 * (12 : ℝ) ^ D_v) * q ^ D_c := mul_le_mul_of_nonneg_right hbad_card (by positivity)
    · -- Good `a₁` contribution via `sum_degree_lt_eq_coset_sum'` + `sum2_single_coset_bound`!
      have hperA1 : ∀ a₁ ∈ Afin.filter (isGoodA1 B),
          |∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| ≤
            ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((D_c : ℝ) - (D' : ℝ) / 2 + 1 / 2) := by
        intro a₁ ha₁
        obtain ⟨ha₁m, ha₁g⟩ := Finset.mem_filter.mp ha₁
        have ha₁_mem : a₁ ∈ A1set' F d_c' := (A1set'_finite (F := F) d_c').mem_toFinset.mp ha₁m
        have hR_mon : (R_c_fn B).Monic := powPart_monic _
        have hW_eq : Wfin = (finite_degree_lt (F := F) D_c).toFinset := rfl
        rw [hW_eq, sum_degree_lt_eq_coset_sum' hR_mon hsum_D]
        set Cosets := (finite_degree_lt (F := F) (R_c_fn B).natDegree).toFinset ×ˢ
          (finite_degree_lt (F := F) (e_inf_fn B)).toFinset
        have hCos_card : (Cosets.card : ℝ) = q ^ ((R_c_fn B).natDegree + e_inf_fn B) := by
          rw [Finset.card_product, Nat.cast_mul, pow_add, ← hq_eq]
          have h1 : ((finite_degree_lt (F := F) (R_c_fn B).natDegree).toFinset.card : ℝ) =
              (Nat.card F : ℝ) ^ (R_c_fn B).natDegree := by
            exact_mod_cast (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt])
          have h2 : ((finite_degree_lt (F := F) (e_inf_fn B)).toFinset.card : ℝ) =
              (Nat.card F : ℝ) ^ (e_inf_fn B) := by
            exact_mod_cast (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt])
          rw [h1, h2]
        have hperCos : ∀ p ∈ Cosets,
            |∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
              summand (fibreRep' d_c' B a₁ + fourPowComp (cosetBase' (R_c_fn B) D' p + R_c_fn B * v))| ≤
            ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ (((D' : ℝ) + 1) / 2) := by
          intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          have hw0 : (cosetBase' (R_c_fn B) D' p).degree < (D_c : ℕ) :=
            degree_cosetBase'_lt hR_mon hsum_D
              ((finite_degree_lt (F := F) _).mem_toFinset.mp hp1)
              ((finite_degree_lt (F := F) _).mem_toFinset.mp hp2)
          obtain ⟨K, hK_le, hcos⟩ := sum2_single_coset_bound ha0 hAS hd_a' (by omega) ha' ha'_sqf hg hg_sqf
            hcop_ag hB_mem ha₁_mem hBne hD'_pos hsum_D hw0 ha₁g
          have hKD_le : (K : ℝ) / (D_c : ℝ) ≤ 601 / 100 :=
            (div_le_div_of_nonneg_right (by exact_mod_cast hK_le) (by positivity)).trans hratio
          have hbinom : ∑ j ∈ Finset.range (D' + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ) ≤
              ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c := by
            calc ∑ j ∈ Finset.range (D' + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ)
                ≤ ∑ j ∈ Finset.range (D_c + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ ↦ by positivity)
              _ ≤ ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c :=
                  sum_two_pow_mul_choose_le_betaTwo_of_le hDc_pos (by norm_num) hKD_le
          exact hcos.trans (mul_le_mul_of_nonneg_right hbinom (Real.rpow_nonneg hqpos.le _))
        calc |∑ p ∈ Cosets, ∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
              summand (fibreRep' d_c' B a₁ + fourPowComp (cosetBase' (R_c_fn B) D' p + R_c_fn B * v))|
            ≤ ∑ p ∈ Cosets, |∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
                summand (fibreRep' d_c' B a₁ + fourPowComp (cosetBase' (R_c_fn B) D' p + R_c_fn B * v))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ Cosets, ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ (((D' : ℝ) + 1) / 2) :=
              Finset.sum_le_sum hperCos
          _ = q ^ ((R_c_fn B).natDegree + e_inf_fn B) *
                (((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ (((D' : ℝ) + 1) / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hCos_card]
          _ = ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((D_c : ℝ) - (D' : ℝ) / 2 + 1 / 2) := by
              rw [← Real.rpow_natCast q ((R_c_fn B).natDegree + e_inf_fn B)]
              have hmul : q ^ (((R_c_fn B).natDegree + e_inf_fn B : ℕ) : ℝ) *
                  (((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ (((D' : ℝ) + 1) / 2)) =
                  ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                  (q ^ (((R_c_fn B).natDegree + e_inf_fn B : ℕ) : ℝ) * q ^ (((D' : ℝ) + 1) / 2)) := by ring
              rw [hmul, ← Real.rpow_add hqpos]
              congr 2
              have hsumR : (((R_c_fn B).natDegree + e_inf_fn B : ℕ) : ℝ) + (D' : ℝ) = (D_c : ℝ) := by
                exact_mod_cast hsum_D
              linarith
      have hgood_card : ((Afin.filter (isGoodA1 B)).card : ℝ) ≤ q ^ D_v := by
        rw [← hAfin_card]; exact_mod_cast Finset.card_filter_le _ _
      calc |∑ a₁ ∈ Afin.filter (isGoodA1 B), ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|
          ≤ ∑ a₁ ∈ Afin.filter (isGoodA1 B), |∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a₁ ∈ Afin.filter (isGoodA1 B),
              ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((D_c : ℝ) - (D' : ℝ) / 2 + 1 / 2) :=
            Finset.sum_le_sum hperA1
        _ = ((Afin.filter (isGoodA1 B)).card : ℝ) *
              (((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((D_c : ℝ) - (D' : ℝ) / 2 + 1 / 2)) := by simp
        _ ≤ q ^ D_v * (((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((D_c : ℝ) - (D' : ℝ) / 2 + 1 / 2)) :=
            mul_le_mul_of_nonneg_right hgood_card
              (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (betaTwo_pos (by norm_num)).le _))
                (Real.rpow_nonneg hqpos.le _))
        _ = q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((D_c : ℝ) - (D' : ℝ) / 2 + 1 / 2) := by
            ring
  -- 3. Sum `hperB_split` over `B ∈ Bmain`, stratifying the good term by `t = deficitPow d_B B < D_c`!
  have hBmain_le :
      ∑ B ∈ Bmain, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| ≤
        2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) +
        10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
    calc ∑ B ∈ Bmain, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|
        ≤ ∑ B ∈ Bmain, (2 * (12 : ℝ) ^ D_v * q ^ D_c +
            q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
              q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2)) :=
          Finset.sum_le_sum hperB_split
      _ = (∑ _B ∈ Bmain, 2 * (12 : ℝ) ^ D_v * q ^ D_c) +
          (∑ B ∈ Bmain, q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
            q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2)) :=
          Finset.sum_add_distrib
      _ ≤ 2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) +
          10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
        refine add_le_add ?_ ?_
        · -- Inactive term summed over `B ∈ Bmain` (`≤ q^{K_c}` choices):
          have hBm_card : (Bmain.card : ℝ) ≤ q ^ K_c := by
            rw [← hBfin_card]; exact_mod_cast Finset.card_filter_le _ _
          rw [Finset.sum_const, nsmul_eq_mul]
          calc (Bmain.card : ℝ) * (2 * (12 : ℝ) ^ D_v * q ^ D_c)
              ≤ q ^ K_c * (2 * (12 : ℝ) ^ D_v * q ^ D_c) := mul_le_mul_of_nonneg_right hBm_card (by positivity)
            _ = 2 * (12 : ℝ) ^ D_v * (q ^ K_c * q ^ D_c) := by ring
            _ = 2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) := by
                congr 1; rw [← Real.rpow_natCast q K_c, ← Real.rpow_natCast q D_c, ← Real.rpow_add hqpos]
                congr 1; have hKcR : (K_c : ℝ) + (D_v : ℝ) + (D_c : ℝ) = (d_c' : ℝ) := by exact_mod_cast hKc_sum
                linarith
        · -- Good term stratified by `t = deficitPow d_B B ∈ Finset.range D_c`!
          have hdef_lt : ∀ B ∈ Bmain, deficitPow d_B B < D_c := by
            intro B hB
            obtain ⟨hBm, hBne, hltD⟩ := Finset.mem_filter.mp hB
            have hB_mem : B ∈ Bset' F d_c' := (Bset'_finite (F := F) d_c').mem_toFinset.mp hBm
            simp only [deficitPow, hBne, ↓reduceIte]
            dsimp only [R_c_fn] at hltD
            by_cases he : Even d_c'
            · rcases he with ⟨m, hm⟩
              have h1 : e_inf_fn B = d_B - B.natDegree + 1 := by
                simp only [e_inf_fn, show Even d_c' from ⟨m, hm⟩, ↓reduceIte, d_B]; omega
              omega
            · have hB_m : B ∈ monicOfDegree F d_B := by simpa [Bset', he, d_B] using hB_mem
              have h1 : e_inf_fn B = 0 := by simp [e_inf_fn, he]
              rw [hB_m.2]; omega
          have hpart_t :
              (∑ B ∈ Bmain, q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2)) =
              ∑ t ∈ Finset.range D_c,
                ∑ B ∈ Bmain.filter (fun B ↦ deficitPow d_B B = t),
                  q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                    q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2) := by
            symm
            exact Finset.sum_fiberwise_of_maps_to (fun B hB ↦ Finset.mem_range.mpr (hdef_lt B hB)) _
          rw [hpart_t]
          have hper_t : ∀ t ∈ Finset.range D_c,
              (∑ B ∈ Bmain.filter (fun B ↦ deficitPow d_B B = t),
                q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                  q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2)) ≤
              10 * q * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
            intro t ht
            have ht_lt : t < D_c := Finset.mem_range.mp ht
            have hBt_card : ((Bmain.filter fun B ↦ deficitPow d_B B = t).card : ℝ) ≤
                10 * q ^ ((K_c : ℝ) - (t : ℝ) / 2) := by
              have hsub : Bmain.filter (fun B ↦ deficitPow d_B B = t) ⊆
                  Bfin.filter (fun B ↦ t ≤ deficitPow d_B B) := fun B hB ↦ by
                obtain ⟨hBm, hteq⟩ := Finset.mem_filter.mp hB
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hBm).1, le_of_eq hteq.symm⟩
              exact ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)).trans (hB_meas t)
            have hterm_t : ∀ B ∈ Bmain.filter (fun B ↦ deficitPow d_B B = t),
                q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                  q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2) ≤
                q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                  q ^ ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1) := by
              intro B hB
              obtain ⟨hBm_main, hteq⟩ := Finset.mem_filter.mp hB
              obtain ⟨hBm, hBne, hltD⟩ := Finset.mem_filter.mp hBm_main
              have hB_mem : B ∈ Bset' F d_c' := (Bset'_finite (F := F) d_c').mem_toFinset.mp hBm
              have hD'_ge : D_c - (t + 1) ≤ D_c - e_inf_fn B - (R_c_fn B).natDegree := by
                simp only [deficitPow, hBne, ↓reduceIte] at hteq
                dsimp only [R_c_fn] at hltD ⊢
                by_cases he : Even d_c'
                · rcases he with ⟨m, hm⟩
                  have h1 : e_inf_fn B = d_B - B.natDegree + 1 := by
                    simp only [e_inf_fn, show Even d_c' from ⟨m, hm⟩, ↓reduceIte, d_B]; omega
                  omega
                · have hB_m : B ∈ monicOfDegree F d_B := by simpa [Bset', he, d_B] using hB_mem
                  have h1 : e_inf_fn B = 0 := by simp [e_inf_fn, he]
                  rw [hB_m.2] at hteq; omega
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_)
                (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                  (pow_nonneg (betaTwo_pos (by norm_num)).le _))
              have h1R : ((D_c - (t + 1) : ℕ) : ℝ) ≤ ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) := by
                exact_mod_cast hD'_ge
              have h2R : (D_c : ℝ) - ((t : ℝ) + 1) ≤ ((D_c - (t + 1) : ℕ) : ℝ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
              linarith
            calc ∑ B ∈ Bmain.filter (fun B ↦ deficitPow d_B B = t), _
                ≤ ∑ _B ∈ Bmain.filter (fun B ↦ deficitPow d_B B = t),
                    q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                      q ^ ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1) := Finset.sum_le_sum hterm_t
              _ = ((Bmain.filter fun B ↦ deficitPow d_B B = t).card : ℝ) *
                    (q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                      q ^ ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1)) := by simp
              _ ≤ (10 * q ^ ((K_c : ℝ) - (t : ℝ) / 2)) *
                    (q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                      q ^ ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1)) :=
                  mul_le_mul_of_nonneg_right hBt_card
                    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                      (pow_nonneg (betaTwo_pos (by norm_num)).le _)) (Real.rpow_nonneg hqpos.le _))
              _ = 10 * q * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
                  have hrearr : (10 * q ^ ((K_c : ℝ) - (t : ℝ) / 2)) *
                        (q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                          q ^ ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1)) =
                      10 * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                        (q ^ ((K_c : ℝ) - (t : ℝ) / 2) * q ^ (D_v : ℝ) * q ^ ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1)) := by
                    rw [Real.rpow_natCast]; ring
                  rw [hrearr, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
                  have hexp : ((K_c : ℝ) - (t : ℝ) / 2) + (D_v : ℝ) + ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1) =
                      1 + ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
                    have hKcR : (K_c : ℝ) + (D_v : ℝ) + (D_c : ℝ) = (d_c' : ℝ) := by exact_mod_cast hKc_sum
                    linarith
                  rw [hexp, Real.rpow_add hqpos, Real.rpow_one]; ring
          calc ∑ t ∈ Finset.range D_c, _
              ≤ ∑ _t ∈ Finset.range D_c,
                  10 * q * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) :=
                Finset.sum_le_sum hper_t
            _ = (D_c : ℝ) * (10 * q * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                  q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) := by simp
            _ ≤ ((D_c : ℝ) + 1) * (10 * q * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                  q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right (by linarith)
                  (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                    (pow_nonneg (betaTwo_pos (by norm_num)).le _)) (Real.rpow_nonneg hqpos.le _))
            _ = 10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c *
                  q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by ring
  calc |∑ B ∈ Bfin, ∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|
      ≤ 10 * q * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) +
        (2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) +
         10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) :=
        hsplit_B.trans (add_le_add hBtail_le hBmain_le)
    _ = (10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
          q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) +
        2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) := by ring

end ChowlaAndTwinPrimeOverFqT
end
