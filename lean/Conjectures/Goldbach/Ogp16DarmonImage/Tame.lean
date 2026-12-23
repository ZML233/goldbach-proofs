import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Portions Copyright 2026 Anthropic, PBC
Adapted from Lib.Group.Dickson, lsernau/abc-lean at revision
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, based on the work of
Alpöge et al. with Claude, as simplified by Luke Sernau with Claude.
The orbit count is retained. Here the base can be any finite field, and
the extension-field stabilizer descends to a line or an abelian subgroup.
Reference: Dickson, Linear Groups, with an Exposition of the Galois Field
Theory, 1901, §260.
-/

noncomputable section
namespace Large
namespace Tame
open Matrix MulAction
open scoped MatrixGroups LinearAlgebra.Projectivization

/-! ### Groups whose elements have at most two fixed points -/

/-- Let `r > 0` numbers `mᵢ` divide `n > 0`, and let their sum be `2` modulo `n` and at least
`(r - 2) n + 2`. Then some `mᵢ` is at most `12`. For `n = mᵢ eᵢ` the hypotheses say that
`∑ (1 - 1 / eᵢ) = c - 2 / n` with an integer `c ≤ 2`. For `c = 2` this is the equation for the orbit
sizes `mᵢ` of a rotation group of order `n` on the sphere, and `12` is the number of vertices of the
icosahedron. -/
theorem exists_le_of_orbit_equation {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {m : ι → ℕ}
    (hn : 0 < n) (dvd : ∀ i, m i ∣ n) (congruent : ∑ i, m i ≡ 2 [MOD n])
    (total_ge : Fintype.card ι * n + 2 ≤ ∑ i, m i + 2 * n) : ∃ i, m i ≤ 12 := by
  -- Let `mᵢ` be the least size, and suppose that `mᵢ > 12`. Then all other `eⱼ` are at most `3`,
  -- and so `mᵢ` divides `12`.
  classical
  obtain ⟨i, least⟩ := Finite.exists_min m
  refine ⟨i, not_lt.1 fun large => ?_⟩
  -- The terms `n - mⱼ` add up to at most `2 n - 2`.
  have total : ∑ j, (n - m j) + ∑ j, m j = Fintype.card ι * n := by
    simp [← Finset.sum_add_distrib, Nat.le_of_dvd hn (dvd _)]
  have total_le : ∑ j, (n - m j) + 2 ≤ 2 * n := by omega
  have lt (j) (hj : i ≠ j) : n < 4 * m j := not_le.1 fun le => by
    -- Otherwise `12 < mᵢ ≤ mⱼ ≤ n / 4`. A third size `mₖ` then exceeds `n / 2`, so it is `n`.
    have least_le : m i ≤ m j := least j
    have free (k) (hk : k ∈ ({i, j}ᶜ : Finset ι)) : m k = n := by
      have three : n - m k + (n - m i + (n - m j)) ≤ ∑ l, (n - m l) := by
        simpa only [Finset.sum_insert (Finset.mem_compl.1 hk), Finset.sum_pair hj] using
          Finset.sum_le_sum_of_subset (f := (n - m ·)) (Finset.subset_univ (insert k {i, j}))
      exact (Nat.eq_of_dvd_of_lt_two_mul hn.ne' (dvd k) (by omega)).symm
    -- So `mᵢ + mⱼ` is `2` modulo `n`, but it lies strictly between `2` and `n`.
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
  -- So `mᵢ` divides six times the sum of the sizes, which is `6 * 2` modulo `n`.
  have dvd_twelve : m i ∣ 6 * 2 := by
    rw [← (congruent.mul_left 6).dvd_iff (dvd i), Finset.mul_sum]
    exact Finset.dvd_sum fun j _ => dvd_size j
  exact large.not_ge (Nat.le_of_dvd (by norm_num) dvd_twelve)

/-- Let a finite group of order `n` act on a finite nonempty set whose size is `2` modulo `n`. If
only the identity fixes three points, then some orbit has at most `12` points. -/
theorem exists_ncard_orbit_le {Γ X : Type*} [Group Γ] [Finite Γ] [Finite X] [Nonempty X]
    [MulAction Γ X] (card_eq : Nat.card X ≡ 2 [MOD Nat.card Γ])
    (rigid : ∀ g : Γ, 2 < (fixedBy X g).ncard → g = 1) :
    ∃ x : X, (orbit Γ x).ncard ≤ 12 := by
  -- The sizes `m ω` of the orbits add up to `|X|`. By Burnside's lemma, `n` times their number is
  -- `|X|` plus the number `F ≤ 2 (n - 1)` of fixed points of the elements `g ≠ 1`.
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

section

open Projectivization

variable {Γ K V : Type*} [Group Γ] [Field K] [AddCommGroup V] [Module K V] [DistribMulAction Γ V]
  [SMulCommClass Γ K V] {g : Γ}

/-- A linear action moves the line `x` to the line `y` if and only if it moves the vector that spans
`x` into `y`. -/
theorem smul_rep {x y : ℙ K V} :
    g • x = y ↔ ∃ t : K, t • y.rep = g • x.rep := by
  conv_lhs => rw [← x.mk_rep, ← y.mk_rep, smul_mk, mk_eq_mk_iff']

/-- Let a group act linearly on a plane over a finite field. An element that fixes three lines fixes
all lines. -/
theorem smul_eq_of_two_lt_ncard [Finite V] (plane : Module.finrank K V = 2)
    (three : 2 < (fixedBy (ℙ K V) g).ncard) (x : ℙ K V) : g • x = x := by
  -- The fixed lines are spanned by eigenvectors of `g`. Let `t` be their eigenvalues.
  choose t eigen using fun y : fixedBy (ℙ K V) g ↦ smul_rep.1 y.2
  -- Eigenvectors with different eigenvalues are independent, so two lines share an eigenvalue.
  let f : Module.End K V := DistribSMul.toLinearMap K V g
  obtain ⟨a, b, same, ne⟩ : ∃ a b, t a = t b ∧ a ≠ b := by
    refine Function.not_injective_iff.1 fun injective ↦ three.not_ge ?_
    have independent : LinearIndependent K fun y : fixedBy (ℙ K V) g ↦ y.1.rep :=
      f.eigenvectors_linearIndependent' t injective _
        fun y ↦ ⟨Module.End.mem_eigenspace_iff.2 (eigen y).symm, y.1.rep_ne_zero⟩
    have := Fintype.ofFinite (fixedBy (ℙ K V) g)
    simpa [plane] using independent.fintype_card_le_finrank
  -- These two lines span the plane, so `g` is a scalar.
  have spans : Submodule.span K (Set.range ![a.1.rep, b.1.rep]) = ⊤ :=
    (linearIndependent_pair_iff_ne.2 (Subtype.val_injective.ne ne)).span_eq_top_of_card_eq_finrank
      plane.symm
  have scalar : t a • 1 = f :=
    LinearMap.ext_on_range spans (Fin.forall_fin_two.2 ⟨eigen a, same ▸ eigen b⟩)
  exact smul_rep.2 ⟨t a, DFunLike.congr_fun scalar x.rep⟩

end


open Projectivization
open scoped Matrix.Module

variable {k F : Type} [Field k] [Field F] [Algebra k F]

-- The vector returned here has coordinates in F. The matrices still have entries in k.
theorem small_orbit [Finite k] [Finite F] (H : Subgroup (GL (Fin 2) k))
    (card_eq : Nat.card F ≡ 1 [MOD Nat.card H]) :
    ∃ J : Subgroup H, J.index ≤ 12 ∧ ∃ x : Fin 2 → F, x ≠ 0 ∧
      ∀ g : H, g ∈ J → ∃ t : F, t • x = g.val.val • x := by
  let _ : SMulCommClass (Matrix (Fin 2) (Fin 2) k) F (Fin 2 → F) :=
    ⟨fun A t v ↦ by
      ext i
      simp only [Matrix.Module.smul_apply, Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm ..⟩
  let ρ := toPermHom H (ℙ F (Fin 2 → F))
  have lines : Nat.card (ℙ F (Fin 2 → F)) ≡ 2 [MOD Nat.card ρ.range] := by
    rw [card_of_finrank_two _ _ (by simp)]
    exact (card_eq.add_right 1).of_dvd (Subgroup.card_range_dvd ρ)
  obtain ⟨x, small⟩ := exists_ncard_orbit_le lines <| by
    rintro ⟨_, g, rfl⟩ three
    exact Subtype.ext (Equiv.ext (smul_eq_of_two_lt_ncard (by simp) three))
  have same : orbit H x = orbit ρ.range x := ρ.rangeRestrict_surjective.range_comp (· • x)
  refine ⟨stabilizer H x, ?_, x.rep, x.rep_ne_zero, ?_⟩
  · rw [index_stabilizer]
    exact same.symm ▸ small
  · intro g hg
    exact smul_rep.mp (show g • x = x from hg)


-- Dependent coordinates have one common nonzero factor in the extension field.
theorem scale_form {x : Fin 2 → F} (hx : x ≠ 0) (h : ¬LinearIndependent k x) :
    ∃ (v : Fin 2 → k) (s : F) (i : Fin 2), s ≠ 0 ∧ v i = 1 ∧ ∀ j, v j • s = x j := by
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun he ↦ hx (funext (Fin.forall_fin_two.mpr ⟨he, h1⟩))
    exact ⟨![1, 0], x 0, 0, h0, rfl, Fin.forall_fin_two.mpr
      ⟨one_smul k _, (zero_smul k _).trans h1.symm⟩⟩
  · obtain ⟨u, hu⟩ : ∃ u : k, u • x 1 = x 0 := by
      by_contra! bad
      exact h (linearIndependent_fin2.mpr ⟨h1, bad⟩)
    exact ⟨![u, 1], x 1, 1, h1, rfl, Fin.forall_fin_two.mpr ⟨hu, one_smul k _⟩⟩

theorem descend {H : Subgroup (GL (Fin 2) k)} {J : Subgroup H}
    {x : Fin 2 → F} (hx : x ≠ 0)
    (h : ∀ g : H, g ∈ J → ∃ t : F, t • x = g.val.val • x) :
    (∃ v : Fin 2 → k, v ≠ 0 ∧ ∀ g : H, g ∈ J → ∃ a : k, g.val.val *ᵥ v = a • v) ∨
    (∀ g : H, g ∈ J → ∀ h : H, h ∈ J → Commute g h) := by
  by_cases li : LinearIndependent k x
  · right
    intro g hg u hu
    obtain ⟨a, ha⟩ := h g hg
    obtain ⟨b, hb⟩ := h u hu
    have comm (M : Matrix (Fin 2) (Fin 2) k) (t : F) : M • (t • x) = t • (M • x) := by
      ext i
      simp only [Matrix.Module.smul_apply, Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm ..
    have eq : (g.val.val * u.val.val) • x = (u.val.val * g.val.val) • x := by
      rw [mul_smul, mul_smul, ← hb, ← ha, comm, comm, ← ha, ← hb, smul_comm a b]
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact Fintype.linearIndependent_iffₛ.mp li ((g.val.val * u.val.val) i)
      ((u.val.val * g.val.val) i) (congrFun eq i) j
  · left
    obtain ⟨v, s, i, hs, hi, hv⟩ := scale_form hx li
    refine ⟨v, fun h0 ↦ one_ne_zero (hi.symm.trans (congrFun h0 i)), ?_⟩
    intro g hg
    obtain ⟨t, ht⟩ := h g hg
    have he (j : Fin 2) : (g.val.val *ᵥ v) j • s = v j • (t • s) := by
      calc
        _ = (g.val.val • x) j := by
          rw [mulVec, dotProduct, Finset.sum_smul, Matrix.Module.smul_apply]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_smul, hv]
        _ = _ := by rw [← ht, Pi.smul_apply, smul_comm (v j) t, hv]
    have hei := he i
    rw [hi, one_smul] at hei
    refine ⟨(g.val.val *ᵥ v) i, funext fun j ↦ ?_⟩
    apply smul_left_injective k hs
    change (g.val.val *ᵥ v) j • s = ((g.val.val *ᵥ v) i • v) j • s
    rw [he, ← hei, Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul]

end Tame

open Matrix
open scoped MatrixGroups

theorem tame {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (H : Subgroup (GL (Fin 2) k)) (order : ¬p ∣ Nat.card H) :
    ∃ J : Subgroup H, J.index ≤ 12 ∧
      ((∃ v : Fin 2 → k, v ≠ 0 ∧ ∀ g : H, g ∈ J → ∃ a : k, g.val.val *ᵥ v = a • v) ∨
      (∀ g : H, g ∈ J → ∀ h : H, h ∈ J → Commute g h)) := by
  let _ : NeZero (Nat.card H).totient := ⟨(Nat.totient_pos.2 Nat.card_pos).ne'⟩
  let F := FiniteField.Extension k p (Nat.card H).totient
  have card : Nat.card F ≡ 1 [MOD Nat.card H] := by
    rw [FiniteField.natCard_extension]
    let _ := ZMod.algebra k p
    apply Nat.ModEq.pow_totient
    rw [← FiniteField.pow_finrank_eq_natCard p k]
    exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 order).pow_left _
  obtain ⟨J, hj, x, hx, hs⟩ := Tame.small_orbit H card
  exact ⟨J, hj, Tame.descend hx hs⟩

end Large
end
