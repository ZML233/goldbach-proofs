import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Group/Dickson.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

private theorem invProdLaw {G : Type*} [Group G] (x y : G) : (x * y)⁻¹ = y⁻¹ * x⁻¹ := mul_inv_rev _ _

open Matrix MulAction
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace Dickson

theorem exists_le_of_orbit_equation {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {m : ι → ℕ}
    (hn : 0 < n) (dvd : ∀ i, m i ∣ n) (congruent : ∑ i, m i ≡ 2 [MOD n])
    (total_ge : Fintype.card ι * n + 2 ≤ ∑ i, m i + 2 * n) : ∃ i, m i ≤ 12 := by

  classical
  obtain ⟨i, least⟩ := Finite.exists_min m
  refine ⟨i, not_lt.1 fun large => ?_⟩

  have total : ∑ j, (n - m j) + ∑ j, m j = Fintype.card ι * n := by
    simp [← Finset.sum_add_distrib, Nat.le_of_dvd hn (dvd _)]
  have total_le : ∑ j, (n - m j) + 2 ≤ 2 * n := by omega
  have lt (j) (hj : i ≠ j) : n < 4 * m j := not_le.1 fun le => by

    have least_le : m i ≤ m j := least j
    have free (k) (hk : k ∈ ({i, j}ᶜ : Finset ι)) : m k = n := by
      have three : n - m k + (n - m i + (n - m j)) ≤ ∑ l, (n - m l) := by
        simpa only [Finset.sum_insert (Finset.mem_compl.1 hk), Finset.sum_pair hj] using
          Finset.sum_le_sum_of_subset (f := (n - m ·)) (Finset.subset_univ (insert k {i, j}))
      exact (Nat.eq_of_dvd_of_lt_two_mul hn.ne' (dvd k) (by omega)).symm

    have pair : m i + m j ≡ 2 [MOD n] := by
      rwa [← Finset.sum_add_sum_compl {i, j}, Finset.sum_pair hj, Finset.sum_const_nat free,
        Nat.ModEq, Nat.add_mul_mod_self_right] at congruent
    have two : m i + m j = 2 := pair.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have dvd_size (j) : m i ∣ 6 * m j := by
    obtain rfl | hj := eq_or_ne i j
    · exact dvd_mul_left ..
    obtain ⟨e, he⟩ := dvd j
    have e_lt : e < 4 := by nlinarith [lt j hj]
    have e_dvd : e ∣ 6 := by interval_cases e <;> omega
    exact (dvd i).trans (by rw [he, mul_comm 6]; gcongr)

  have dvd_twelve : m i ∣ 6 * 2 := by
    rw [← (congruent.mul_left 6).dvd_iff (dvd i), Finset.mul_sum]
    exact Finset.dvd_sum fun j _ => dvd_size j
  exact large.not_ge (Nat.le_of_dvd (by norm_num) dvd_twelve)

theorem exists_ncard_orbit_le {Γ X : Type*} [Group Γ] [Finite Γ] [Finite X] [Nonempty X]
    [MulAction Γ X] (card_eq : Nat.card X ≡ 2 [MOD Nat.card Γ])
    (rigid : ∀ g : Γ, 2 < (fixedBy X g).ncard → g = 1) :
    ∃ x : X, (orbit Γ x).ncard ≤ 12 := by

  classical
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite X
  let Ω := orbitRel.Quotient Γ X
  let m (ω : Ω) := (orbit Γ ω.out).ncard
  have pos : 0 < Nat.card Γ := Nat.card_pos
  have orbits : ∑ ω, m ω = Nat.card X := by
    rw [Nat.card_congr (selfEquivSigmaOrbits Γ X), Nat.card_sigma]
    rfl
  let F := ∑ g ∈ {(1 : Γ)}ᶜ, (fixedBy X g).ncard
  have burnside : Fintype.card Ω * Nat.card Γ = Nat.card X + F := calc
    _ = ∑ g : Γ, (fixedBy X g).ncard := by
      simp [Ω, ← sum_card_fixedBy_eq_card_orbits_mul_card_group, ← Nat.card_coe_set_eq]
    _ = _ := by rw [Fintype.sum_eq_add_sum_compl 1, fixedBy_one_eq_univ, Set.ncard_univ]
  have F_le : F ≤ (Nat.card Γ - 1) * 2 := by
    simpa [Finset.card_compl] using
      Finset.sum_le_card_nsmul {1}ᶜ _ 2 fun g hg => not_lt.1 (mt (rigid g) (by simpa using hg))
  have : Nonempty Ω := (nonempty_quotient_iff _).2 ‹_›
  have dvd (ω) : m ω ∣ Nat.card Γ := by
    simpa only [index_stabilizer] using (stabilizer Γ ω.out).index_dvd_card
  obtain ⟨ω, hω⟩ := exists_le_of_orbit_equation pos dvd (by rwa [orbits]) (by omega)
  exact ⟨ω.out, hω⟩

end Dickson

section

open Projectivization

variable {Γ K V : Type*} [Group Γ] [Field K] [AddCommGroup V] [Module K V] [DistribMulAction Γ V]
  [SMulCommClass Γ K V] {g : Γ}

theorem Projectivization.smul_eq_iff_exists_smul_rep {x y : ℙ K V} :
    g • x = y ↔ ∃ t : K, t • y.rep = g • x.rep := by
  conv_lhs => rw [← x.mk_rep, ← y.mk_rep, smul_mk, mk_eq_mk_iff']

end

namespace Dickson

section

open Projectivization

variable {Γ K V : Type*} [Group Γ] [Field K] [AddCommGroup V] [Module K V] [DistribMulAction Γ V]
  [SMulCommClass Γ K V] {g : Γ}

theorem smul_eq_of_two_lt_ncard [Finite V] (plane : Module.finrank K V = 2)
    (three : 2 < (fixedBy (ℙ K V) g).ncard) (x : ℙ K V) : g • x = x := by

  choose t eigen using fun y : fixedBy (ℙ K V) g ↦ smul_eq_iff_exists_smul_rep.1 y.2

  let f : Module.End K V := DistribSMul.toLinearMap K V g
  obtain ⟨a, b, same, ne⟩ : ∃ a b, t a = t b ∧ a ≠ b := by
    refine Function.not_injective_iff.1 fun injective ↦ three.not_ge ?_
    have independent : LinearIndependent K fun y : fixedBy (ℙ K V) g ↦ y.1.rep :=
      f.eigenvectors_linearIndependent' t injective _
        fun y ↦ ⟨Module.End.mem_eigenspace_iff.2 (eigen y).symm, y.1.rep_ne_zero⟩
    have := Fintype.ofFinite (fixedBy (ℙ K V) g)
    simpa [plane] using independent.fintype_card_le_finrank

  have spans : Submodule.span K (Set.range ![a.1.rep, b.1.rep]) = ⊤ :=
    (linearIndependent_pair_iff_ne.2 (Subtype.val_injective.ne ne)).span_eq_top_of_card_eq_finrank
      plane.symm
  have scalar : t a • 1 = f :=
    LinearMap.ext_on_range spans (Fin.forall_fin_two.2 ⟨eigen a, same ▸ eigen b⟩)
  exact smul_eq_iff_exists_smul_rep.2 ⟨t a, congr($scalar x.rep)⟩

end

variable {p : ℕ} [Fact p.Prime]

section

open Projectivization
open scoped Matrix.Module

variable {k : Type*} [Field k] [Algebra (ZMod p) k]

instance : SMulCommClass (Matrix (Fin 2) (Fin 2) (ZMod p)) k (Fin 2 → k) where
  smul_comm A t v := by
    ext
    simp [mul_add]

variable (G : Subgroup (GL (Fin 2) (ZMod p)))

theorem exists_line_ncard_orbit_le [Finite k] (card_eq : Nat.card k ≡ 1 [MOD Nat.card G]) :
    ∃ x : ℙ k (Fin 2 → k), (orbit G x).ncard ≤ 12 := by

  let ρ := toPermHom G (ℙ k (Fin 2 → k))
  have lines : Nat.card (ℙ k (Fin 2 → k)) ≡ 2 [MOD Nat.card ρ.range] := by
    rw [card_of_finrank_two _ _ (by simp)]
    exact (card_eq.add_right 1).of_dvd (Subgroup.card_range_dvd ρ)
  obtain ⟨x, small⟩ := exists_ncard_orbit_le lines <| by
    rintro ⟨_, g, rfl⟩ three
    exact Subtype.ext (Equiv.ext (smul_eq_of_two_lt_ncard (by simp) three))
  have same : orbit G x = orbit ρ.range x := ρ.rangeRestrict_surjective.range_comp (· • x)
  exact ⟨x, by rwa [same]⟩

end

theorem transvection_pow {i j : Fin 2} (hij : i ≠ j) (a : ZMod p) (n : ℕ) :
    SpecialLinearGroup.transvection hij a ^ n = SpecialLinearGroup.transvection hij (n * a) := by
  induction n <;> simp [*, pow_succ, add_mul, SpecialLinearGroup.transvection_add]

theorem exists_eq_transvection {u : GL (Fin 2) (ZMod p)} (order : orderOf u = p) {i j : Fin 2}
    (hij : i ≠ j) (fixed : u • (Pi.single i 1 : Fin 2 → ZMod p) = Pi.single i 1) :
    ∃ a ≠ 0, u = (SpecialLinearGroup.transvection hij a).toGL := by

  obtain ⟨pow_eq, ne_one⟩ : u ^ p = 1 ∧ u ≠ 1 := orderOf_eq_prime_iff.1 order
  have det_eq : u.1.det = 1 := by simpa [ZMod.pow_card] using congr(($pow_eq).1.det)
  have hii : u i i = 1 := by simpa [Units.smul_def] using congrFun fixed i
  have hji : u j i = 0 := by simpa [Units.smul_def, hij.symm] using congrFun fixed j
  have indices : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  have hjj : u j j = 1 := by grind [det_fin_two]
  have eq : u = (SpecialLinearGroup.transvection hij (u i j)).toGL := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := indices <;>
      simp [Units.ext_iff, ← Matrix.ext_iff, SpecialLinearGroup.transvection_coe, hii, hji, hjj]
  exact ⟨u i j, fun zero => ne_one (by simpa [zero] using eq), eq⟩

theorem ker_le_of_transvection_mul_eq {G : Subgroup (GL (Fin 2) (ZMod p))}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hX : X ≠ 0) (transvection : ∀ i j (hij : i ≠ j), ∃ a ≠ 0,
      ∃ g ∈ G, (SpecialLinearGroup.transvection hij a : SL(2, ZMod p)) * X = X * g) :
    GeneralLinearGroup.det.ker ≤ G := by

  have intertwines : ∀ s : SL(2, ZMod p), ∃ g ∈ G, SemiconjBy X g.1 s.1 :=
    SL2.transvection_induction _
      (hmul := fun _ _ ⟨g, hg, eq⟩ ⟨g', hg', eq'⟩ => ⟨g * g', mul_mem hg hg', eq.mul_right eq'⟩)
      fun i j hij c => by
        obtain ⟨a, ha, g, hg, eq⟩ := transvection i j hij
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, n * a = c := ⟨(c / a).val, by simp [ha]⟩
        rw [← transvection_pow]
        exact ⟨g ^ n, pow_mem hg n, SemiconjBy.pow_right eq.symm n⟩

  have det_ne : X.det ≠ 0 := fun zero => hX <| ext_row fun i => by
    obtain ⟨v, ne, kills⟩ : ∃ v ≠ 0, v ᵥ* X = 0 := exists_vecMul_eq_zero_iff.2 zero
    have coprime : IsCoprime (v 0) (v 1) :=
      Semifield.isCoprime_iff.2 (Fin.exists_fin_two.1 (Function.ne_iff.1 ne))
    obtain ⟨s, row⟩ := coprime.exists_SL2_row i
    obtain rfl : s.1 i = v := funext (Fin.forall_fin_two.2 row)
    obtain ⟨g, -, eq⟩ : ∃ g ∈ G, X * g.1 = s * X := intertwines s
    exact eq_zero_of_vecMul_eq_zero g.det_ne_zero (congr($eq i).trans kills)

  obtain ⟨U, rfl⟩ : IsUnit X := (isUnit_iff_isUnit_det X).2 det_ne.isUnit
  intro s hs
  have det_conj : (U.1 * s.1 * U⁻¹.1).det = 1 := (det_units_conj ..).trans congr(($hs).1)
  obtain ⟨g, hg, eq⟩ : ∃ g ∈ G, U.1 * g = U.1 * s.1 * U⁻¹.1 * U := intertwines ⟨_, det_conj⟩
  obtain rfl : g = s := Units.ext (by simpa using eq)
  exact hg

theorem exists_invariant_line {G : Subgroup (GL (Fin 2) (ZMod p))}
    (misses : ¬GeneralLinearGroup.det.ker ≤ G) (hG : p ∣ Nat.card G) :
    ∃ y : ℙ (ZMod p) (Fin 2 → ZMod p), G ≤ stabilizer _ y := by

  obtain ⟨⟨u, hu⟩, order⟩ := exists_prime_orderOf_dvd_card' p hG
  rw [Subgroup.orderOf_mk] at order

  obtain ⟨w, fixed, w_ne⟩ : ∃ w : Fin 2 → ZMod p, u • w = w ∧ w ≠ 0 :=
    Equiv.Perm.exists_fixed_point_of_prime' (p := p) (n := 1) (σ := toPermHom _ _ u) (by simp)
      (by rw [← map_pow, pow_one, (orderOf_eq_prime_iff.1 order).1, map_one]) (smul_zero u)
  refine ⟨.mk _ w w_ne, fun g hg => by_contra fun moved => misses ?_⟩
  replace moved : ¬∃ t : ZMod p, t • w = g.1 *ᵥ w := mt (Projectivization.mk_eq_mk_iff' ..).2 moved

  obtain ⟨Q, columns⟩ : IsUnit (of ![w, g.1 *ᵥ w])ᵀ :=
    linearIndependent_col_iff_isUnit.1 ((LinearIndependent.pair_iff' w_ne).2 (not_exists.1 moved))
  refine ker_le_of_transvection_mul_eq Q⁻¹.ne_zero fun i j hij => ?_
  obtain ⟨h, hh, basis_eq⟩ : ∃ h ∈ G, Q • Pi.single i 1 = h • w := by

    simp only [Units.smul_def, columns, smul_eq_mulVec, mulVec_single_one]
    fin_cases i
    · exact ⟨1, G.one_mem, (one_mulVec w).symm⟩
    · exact ⟨g, hg, rfl⟩

  let u' := MulAut.conj (Q⁻¹ * h) u
  have conj_eq : u' * Q⁻¹ = Q⁻¹ * (h * u * h⁻¹) := by simp [u', mul_assoc]
  have fixes : u' • (Pi.single i 1 : Fin 2 → ZMod p) = Pi.single i 1 := by
    simp only [u', MulAut.conj_apply, mul_smul, invProdLaw, inv_inv, basis_eq,
      inv_smul_smul, fixed, inv_smul_eq_iff]
  obtain ⟨a, ha, eq⟩ := exists_eq_transvection (by rwa [MulEquiv.orderOf_eq]) hij fixes
  exact ⟨a, ha, _, mul_mem (mul_mem hh hu) (inv_mem hh), congrArg Units.val (eq ▸ conj_eq)⟩

open scoped Matrix.Module in

theorem exists_line_orbit_card_le {G : Subgroup (GL (Fin 2) (ZMod p))}
    (misses : ¬GeneralLinearGroup.det.ker ≤ G) :
    ∃ (k : Type) (_ : Field k) (_ : Algebra (ZMod p) k) (y : ℙ k (Fin 2 → k)),
      (orbit G y).ncard ≤ 12 := by
  by_cases order : p ∣ Nat.card G
  ·
    obtain ⟨y, stable⟩ := exists_invariant_line misses order
    have fixed (g : G) : g • y = y := stable g.2
    exact ⟨ZMod p, _, inferInstance, y, by simp [orbit, fixed]⟩
  ·
    let F := GaloisField p (Nat.card G).totient
    have card_eq : Nat.card F ≡ 1 [MOD Nat.card G] := by
      rw [GaloisField.card _ _ (Nat.totient_pos.2 Nat.card_pos).ne']
      exact .pow_totient ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 order)
    exact ⟨F, _, _, exists_line_ncard_orbit_le G card_eq⟩

theorem exists_normal {Γ : Type*} [Group Γ] (ρ : Γ →* GL (Fin 2) (ZMod p))
    (misses : ¬GeneralLinearGroup.det.ker ≤ ρ.range) :
    ∃ (y : ℙ (ZMod p) (Fin 2 → ZMod p)) (N : Subgroup Γ),
      N.Normal ∧ ¬p ∣ N.index ∧ N ≤ (stabilizer _ y).comap ρ := by
  by_cases order : p ∣ Nat.card ρ.range
  · obtain ⟨y, stable⟩ := exists_invariant_line misses order
    exact ⟨y, ⊤, inferInstance, by simp [(Fact.out : p.Prime).ne_one], fun x _ => stable ⟨x, rfl⟩⟩
  · exact ⟨Classical.arbitrary _, ρ.ker, inferInstance, by rwa [Subgroup.index_ker],
      Subgroup.ker_le_comap ..⟩

end Dickson
