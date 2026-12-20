import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeBase
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBFibreCube
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePolarMDS

/- LargeResidue -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/LargePrimeMeasure.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split modules, updated for the pinned library, and adapted for nonzero shifts of varying degree.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial

/-! ### Bound VII (`boundVII_count_le_of_as_bound` and Artin–Schreier simple-pole bridge) -/

section BoundVII

variable {F : Type*} [Field F]

/-- Algebraic residue at infinity modulo a monic polynomial `d₀`: the `(deg d₀ - 1)`-th
coefficient of `A %ₘ d₀`. -/
noncomputable def resMod (d₀ A : F[X]) : F :=
  (A %ₘ d₀).coeff (d₀.natDegree - 1)

/-- Modular inverse of `u` modulo `d₀` (returns `0` if not coprime). -/
noncomputable def polyInvMod (d₀ u : F[X]) : F[X] :=
  if h : IsCoprime d₀ u then h.choose_spec.choose else 0

lemma polyInvMod_spec {d₀ u : F[X]} (h : IsCoprime d₀ u) :
    d₀ ∣ u * polyInvMod d₀ u - 1 := by
  simp only [polyInvMod, h, ↓reduceDIte]
  have hxy : h.choose * d₀ + h.choose_spec.choose * u = 1 := h.choose_spec.choose_spec
  refine ⟨-h.choose, ?_⟩
  linear_combination hxy

lemma resMod_zero (d₀ : F[X]) : resMod d₀ 0 = 0 := by
  simp [resMod]

lemma resMod_add (d₀ A B : F[X]) : resMod d₀ (A + B) = resMod d₀ A + resMod d₀ B := by
  simp [resMod, Polynomial.add_modByMonic]

lemma modByMonic_smul {d₀ : F[X]} (hd₀ : d₀.Monic) (c : F) (A : F[X]) :
    (c • A) %ₘ d₀ = c • (A %ₘ d₀) := by
  have h1 : c • (A %ₘ d₀) + d₀ * (c • (A /ₘ d₀)) = c • A := by
    rw [mul_smul_comm, ← smul_add, Polynomial.modByMonic_add_div A d₀]
  have h2 : (c • (A %ₘ d₀)).degree < d₀.degree :=
    lt_of_le_of_lt (Polynomial.degree_smul_le c _) (Polynomial.degree_modByMonic_lt A hd₀)
  have hq : (c • A) /ₘ d₀ = c • (A /ₘ d₀) := by
    by_contra hne
    have hsub : (c • A) /ₘ d₀ - c • (A /ₘ d₀) ≠ 0 := sub_ne_zero.mpr hne
    have hdiv := Polynomial.modByMonic_add_div (c • A) d₀
    have heq : d₀ * ((c • A) /ₘ d₀ - c • (A /ₘ d₀)) = c • (A %ₘ d₀) - (c • A) %ₘ d₀ := by
      linear_combination hdiv - h1
    have hlt : (d₀ * ((c • A) /ₘ d₀ - c • (A /ₘ d₀))).degree < d₀.degree := by
      rw [heq]
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt h2 (Polynomial.degree_modByMonic_lt (c • A) hd₀))
    have hge : d₀.degree ≤ (d₀ * ((c • A) /ₘ d₀ - c • (A /ₘ d₀))).degree := by
      rw [Polynomial.degree_eq_natDegree hd₀.ne_zero,
        Polynomial.degree_eq_natDegree (mul_ne_zero hd₀.ne_zero hsub),
        Polynomial.natDegree_mul hd₀.ne_zero hsub, Nat.cast_le]
      omega
    exact not_lt_of_ge hge hlt
  have hdiv := Polynomial.modByMonic_add_div (c • A) d₀
  rw [hq] at hdiv
  linear_combination hdiv - h1

lemma resMod_smul {d₀ : F[X]} (hd₀ : d₀.Monic) (c : F) (A : F[X]) :
    resMod d₀ (c • A) = c * resMod d₀ A := by
  simp [resMod, modByMonic_smul hd₀]

lemma resMod_congr {d₀ A B : F[X]} (hd₀ : d₀.Monic) (hdvd : d₀ ∣ A - B) :
    resMod d₀ A = resMod d₀ B := by
  unfold resMod
  have hsub : (A - B) %ₘ d₀ = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hd₀).mpr hdvd
  have h1 : A %ₘ d₀ - B %ₘ d₀ = 0 := by rwa [Polynomial.sub_modByMonic] at hsub
  rw [sub_eq_zero.mp h1]

section TraceOrthogonality

variable [Fintype F] [CharP F 2]

omit [CharP F 2] in
/-- On a finite field `F` of cardinality `2 ^ a` (`1 ≤ a`), `trace2 a` is not identically zero. -/
private lemma exists_trace2_ne_zero {a : ℕ} (hcard : Fintype.card F = 2 ^ a) :
    ∃ x₀ : F, trace2 a x₀ ≠ 0 := by
  have h1lt : 1 < 2 ^ a := by rw [← hcard]; exact Fintype.one_lt_card
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0; simp at h1lt
  let p : F[X] := ∑ r ∈ Finset.range a, Polynomial.X ^ (2 ^ r)
  have hp_eval : ∀ x : F, p.eval x = trace2 a x := fun x ↦ by
    simp [p, trace2, Polynomial.eval_finsetSum]
  have hp_deg : p.natDegree = 2 ^ (a - 1) := by
    have hsplit : Finset.range a = insert (a - 1) (Finset.range (a - 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert]; omega
    have hnot : a - 1 ∉ Finset.range (a - 1) := by simp
    have hlt_rest : (∑ r ∈ Finset.range (a - 1), (Polynomial.X : F[X]) ^ (2 ^ r)).degree <
        ((Polynomial.X : F[X]) ^ (2 ^ (a - 1))).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Polynomial.degree_X_pow, Nat.cast_lt]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) hr
    have hpeq : p = Polynomial.X ^ (2 ^ (a - 1)) +
        ∑ r ∈ Finset.range (a - 1), Polynomial.X ^ (2 ^ r) := by
      dsimp only [p]; rw [hsplit, Finset.sum_insert hnot]
    have hdeg_p : p.degree = ((2 ^ (a - 1) : ℕ) : WithBot ℕ) := by
      rw [hpeq, Polynomial.degree_add_eq_left_of_degree_lt hlt_rest, Polynomial.degree_X_pow]
    have hp_ne : p ≠ 0 := by
      intro h0; rw [h0, Polynomial.degree_zero] at hdeg_p; exact WithBot.bot_ne_coe hdeg_p
    rw [Polynomial.degree_eq_natDegree hp_ne] at hdeg_p
    exact WithBot.coe_injective hdeg_p
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hp_deg
    exact (Nat.pos_of_ne_zero (pow_ne_zero (a - 1) (by decide : 2 ≠ 0))).ne hp_deg
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset F) ⊆ p.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, hp_eval]
    exact hall x
  have h1 : Fintype.card F ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
  have h3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have h4 : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  omega

/-- Additive character orthogonality for any `F`-linear functional `L : V →ₗ[F] F`. -/
lemma sum_psi2_linear_eq {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] (L : V →ₗ[F] F) :
    ∑ v : V, psi2 a (L v) = if L = 0 then (Fintype.card V : ℤ) else 0 := by
  have hcard_nat : Nat.card F = 2 ^ a := by rwa [Nat.card_eq_fintype_card]
  split_ifs with hL0
  · subst hL0
    simp
  · have hex_v : ∃ v₀ : V, L v₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hL0 (LinearMap.ext hall)
    obtain ⟨v₀, hv₀⟩ := hex_v
    obtain ⟨x₀, hx₀⟩ := exists_trace2_ne_zero (F := F) hcard
    set w : V := (x₀ * (L v₀)⁻¹) • v₀
    have hLw : L w = x₀ := by
      dsimp only [w]
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
    have hpsi_w : psi2 a (L w) = -1 := by
      rw [hLw]; unfold psi2; simp [hx₀]
    set S : ℤ := ∑ v : V, psi2 a (L v)
    have hshift : S = -S := by
      calc S = ∑ v : V, psi2 a (L (v + w)) := by
            symm
            exact Fintype.sum_equiv (Equiv.addRight w) _ _ fun _ ↦ rfl
        _ = ∑ v : V, psi2 a (L v) * psi2 a (L w) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [map_add, psi2_add a (L v) (L w)
              (pow_two_pow_eq_self_of_card hcard_nat _)
              (pow_two_pow_eq_self_of_card hcard_nat _)]
        _ = ∑ v : V, -(psi2 a (L v)) := by
            refine Finset.sum_congr rfl fun v _ ↦ by rw [hpsi_w]; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    omega

/-- **Exact additive character indicator of `R.degree < d_b`** on `R` of degree `< d'` (`d_b < d'`):
`∑ r ∈ degreeLT F (d' - d_b), psi2 a (resMod d₀ (r * R))` equals `|F| ^ (d' - d_b)` if
`R.degree < d_b` and `0` otherwise. -/
theorem sum_psi2_resMod_degreeLT {a d' d_b : ℕ} (hcard : Fintype.card F = 2 ^ a)
    {d₀ R : F[X]} (hd₀ : d₀ ∈ monicOfDegree F d') (hdb : d_b < d')
    (hR : R.degree < (d' : WithBot ℕ)) :
    ∑ r ∈ (finite_degree_lt (F := F) (d' - d_b)).toFinset, psi2 a (resMod d₀ (r * R)) =
      if R.degree < (d_b : WithBot ℕ) then ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) else 0 := by
  let V := Polynomial.degreeLT F (d' - d_b)
  have : Fintype V := Fintype.ofEquiv _ (Polynomial.degreeLTEquiv F (d' - d_b)).symm.toEquiv
  let L : V →ₗ[F] F :=
    { toFun := fun r ↦ resMod d₀ ((r : F[X]) * R)
      map_add' := fun r₁ r₂ ↦ by
        change resMod d₀ (((r₁ : F[X]) + (r₂ : F[X])) * R) = _
        rw [add_mul, resMod_add]
      map_smul' := fun c r ↦ by
        change resMod d₀ ((c • (r : F[X])) * R) = c * _
        rw [smul_mul_assoc, resMod_smul hd₀.1] }
  have hsum_eq : ∑ r ∈ (finite_degree_lt (F := F) (d' - d_b)).toFinset,
      psi2 a (resMod d₀ (r * R)) = ∑ r : V, psi2 a (L r) := by
    symm
    refine Finset.sum_bij (fun r _ ↦ (r : F[X])) ?_ ?_ ?_ ?_
    · intro r _
      exact (finite_degree_lt (F := F) (d' - d_b)).mem_toFinset.mpr (Polynomial.mem_degreeLT.mp r.2)
    · intro r₁ _ r₂ _ h; exact Subtype.ext h
    · intro r hr
      exact ⟨⟨r, Polynomial.mem_degreeLT.mpr ((finite_degree_lt (F := F) _).mem_toFinset.mp hr)⟩,
        Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hcardV : Fintype.card V = Fintype.card F ^ (d' - d_b) := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv F (d' - d_b)).toEquiv,
      Fintype.card_fun, Fintype.card_fin]
  have hL_iff : L = 0 ↔ R.degree < (d_b : WithBot ℕ) := by
    constructor
    · intro hL0
      by_contra hnot
      have hR_ne : R ≠ 0 := by intro h0; apply hnot; rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      have hR_lt : R.natDegree < d' := by
        rwa [Polynomial.degree_eq_natDegree hR_ne, Nat.cast_lt] at hR
      have hR_ge : d_b ≤ R.natDegree := by
        rw [Polynomial.degree_eq_natDegree hR_ne, Nat.cast_lt] at hnot
        omega
      let k : ℕ := d' - 1 - R.natDegree
      have hr_mem : (Polynomial.X : F[X]) ^ k ∈ V := by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow, Nat.cast_lt]
        omega
      have h0 : resMod d₀ ((Polynomial.X : F[X]) ^ k * R) = 0 := by
        have := congrArg (fun f : V →ₗ[F] F ↦ f ⟨Polynomial.X ^ k, hr_mem⟩) hL0
        simpa [L] using this
      have hdeg_mul : ((Polynomial.X : F[X]) ^ k * R).degree < d₀.degree := by
        rw [Polynomial.degree_eq_natDegree hd₀.1.ne_zero, hd₀.2,
          Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) hR_ne),
          Polynomial.natDegree_mul (pow_ne_zero k Polynomial.X_ne_zero) hR_ne,
          Polynomial.natDegree_X_pow, Nat.cast_lt]
        omega
      have hmod : ((Polynomial.X : F[X]) ^ k * R) %ₘ d₀ = Polynomial.X ^ k * R :=
        Polynomial.modByMonic_eq_self_iff hd₀.1 |>.mpr hdeg_mul
      unfold resMod at h0
      rw [hmod, hd₀.2, Polynomial.coeff_X_pow_mul'] at h0
      have hle_k : k ≤ d' - 1 := by omega
      have hsub_eq : d' - 1 - k = R.natDegree := by omega
      simp only [hle_k, ↓reduceIte, hsub_eq, Polynomial.coeff_natDegree] at h0
      exact Polynomial.leadingCoeff_ne_zero.mpr hR_ne h0
    · intro hR_lt
      ext r
      change resMod d₀ ((r : F[X]) * R) = 0
      by_cases hR0 : R = 0
      · simp [hR0, resMod]
      · by_cases hr0 : (r : F[X]) = 0
        · simp [hr0, resMod]
        · have hR_nat : R.natDegree < d_b := by
            rwa [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt] at hR_lt
          have hr_nat : (r : F[X]).natDegree < d' - d_b := by
            have h := Polynomial.mem_degreeLT.mp r.2
            rwa [Polynomial.degree_eq_natDegree hr0, Nat.cast_lt] at h
          have hmul_ne : (r : F[X]) * R ≠ 0 := mul_ne_zero hr0 hR0
          have hmul_deg : ((r : F[X]) * R).natDegree < d' - 1 := by
            rw [Polynomial.natDegree_mul hr0 hR0]; omega
          have hlt_d₀ : ((r : F[X]) * R).degree < d₀.degree := by
            rw [Polynomial.degree_eq_natDegree hmul_ne, Polynomial.degree_eq_natDegree hd₀.1.ne_zero,
              hd₀.2, Nat.cast_lt]; omega
          unfold resMod
          rw [Polynomial.modByMonic_eq_self_iff hd₀.1 |>.mpr hlt_d₀, hd₀.2]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hmul_deg
  rw [hsum_eq, sum_psi2_linear_eq hcard L, hcardV]
  by_cases h : R.degree < (d_b : WithBot ℕ)
  · simp [h, hL_iff.mpr h]
  · simp [h, mt hL_iff.mp h]

end TraceOrthogonality

section SplittingFieldBridge

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
/-- **Lagrange interpolation formula for `resMod d₀ A`** in any splitting field `L / F`
where monic `d₀` splits into distinct linear factors `∏ β ∈ S, (X - C β)`. -/
lemma algebraMap_resMod_eq_sum_roots {L : Type*} [Field L] [Algebra F L]
    {d' : ℕ} {d₀ : F[X]} (hd₀ : d₀ ∈ monicOfDegree F d') (hd'_pos : 1 ≤ d')
    {S : Finset L} (hScard : S.card = d')
    (hsplit : d₀.map (algebraMap F L) = ∏ β ∈ S, (Polynomial.X - Polynomial.C β))
    (A : F[X]) :
    algebraMap F L (resMod d₀ A) =
      ∑ β ∈ S, A.eval₂ (algebraMap F L) β /
        (Polynomial.derivative d₀).eval₂ (algebraMap F L) β := by
  let ι := algebraMap F L
  -- First compute `d₀'(β) = ∏ γ ∈ S.erase β, (β - γ) ≠ 0` for every `β ∈ S`.
  have hderiv_eval : ∀ β ∈ S,
      (Polynomial.derivative d₀).eval₂ ι β = ∏ γ ∈ S.erase β, (β - γ) := by
    intro β hβ
    have h1 : (Polynomial.derivative d₀).map ι = Polynomial.derivative (d₀.map ι) :=
      (Polynomial.derivative_map d₀ ι).symm
    rw [← Polynomial.eval_map, h1, hsplit]
    have hprod_eq : ∏ γ ∈ S, (Polynomial.X - Polynomial.C γ) =
        (Polynomial.X - Polynomial.C β) * ∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ) :=
      (Finset.mul_prod_erase S _ hβ).symm
    rw [hprod_eq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
      Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun γ _ ↦ by simp
  have hderiv_ne : ∀ β ∈ S, (Polynomial.derivative d₀).eval₂ ι β ≠ 0 := by
    intro β hβ
    rw [hderiv_eval β hβ]
    refine Finset.prod_ne_zero_iff.mpr fun γ hγ ↦ ?_
    exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hγ).1)
  -- Let `rem = A %ₘ d₀` (`rem.degree < d'`).
  set rem : F[X] := A %ₘ d₀
  have hrem_eval : ∀ β ∈ S, rem.eval₂ ι β = A.eval₂ ι β := by
    intro β hβ
    have hdiv := Polynomial.modByMonic_add_div A d₀
    have hd₀_root : d₀.eval₂ ι β = 0 := by
      rw [← Polynomial.eval_map, hsplit, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hβ (by simp)
    have hev := congrArg (Polynomial.eval₂ ι β) hdiv
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hd₀_root, zero_mul, add_zero] at hev
    exact hev
  -- Construct the Lagrange interpolant `P_L ∈ L[X]` of degree `< d'` agreeing with `rem.map ι` on `S`.
  let P_L : L[X] := ∑ β ∈ S,
    Polynomial.C (rem.eval₂ ι β / (Polynomial.derivative d₀).eval₂ ι β) *
      ∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ)
  have hprod_mon : ∀ β ∈ S, (∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ)).Monic :=
    fun _ _ ↦ Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hprod_deg : ∀ β ∈ S, (∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ)).natDegree = d' - 1 := by
    intro β hβ
    have hcard_er : (S.erase β).card = d' - 1 := by rw [Finset.card_erase_of_mem hβ, hScard]
    have hdeg_gen : ∀ t : Finset L, (∏ γ ∈ t, (Polynomial.X - Polynomial.C γ)).natDegree = t.card := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat,
          Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero
            (Polynomial.monic_prod_of_monic t _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero,
          Polynomial.natDegree_X_sub_C, ih]
        omega
    rw [hdeg_gen, hcard_er]
  have hPL_eq : P_L = rem.map ι := by
    have hdeg_PL : P_L.degree < (d' : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro β hβ
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have h1 : (Polynomial.C (rem.eval₂ ι β / (Polynomial.derivative d₀).eval₂ ι β)).degree ≤
          ((0 : ℕ) : WithBot ℕ) := Polynomial.degree_C_le
      have h2 : (∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ)).degree =
          ((d' - 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (hprod_mon β hβ).ne_zero, hprod_deg β hβ]
      rw [h2]
      have h3 : (Polynomial.C (rem.eval₂ ι β / (Polynomial.derivative d₀).eval₂ ι β)).degree +
          ((d' - 1 : ℕ) : WithBot ℕ) ≤ ((0 : ℕ) : WithBot ℕ) + ((d' - 1 : ℕ) : WithBot ℕ) :=
        by exact add_le_add h1 le_rfl
      refine lt_of_le_of_lt h3 ?_
      rw [← Nat.cast_add, Nat.cast_lt]
      omega
    have hdeg_rem : (rem.map ι).degree < (d' : WithBot ℕ) := by
      refine lt_of_le_of_lt Polynomial.degree_map_le ?_
      have h1 := Polynomial.degree_modByMonic_lt A hd₀.1
      rwa [Polynomial.degree_eq_natDegree hd₀.1.ne_zero, hd₀.2] at h1
    have heval_eq : ∀ β ∈ S, P_L.eval β = (rem.map ι).eval β := by
      intro β hβ
      rw [Polynomial.eval_map]
      dsimp only [P_L]
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single β]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have hpr : ∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ).eval β =
            (Polynomial.derivative d₀).eval₂ ι β := by
          rw [hderiv_eval β hβ]
          refine Finset.prod_congr rfl fun γ _ ↦ by simp
        rw [hpr, div_mul_cancel₀ _ (hderiv_ne β hβ)]
      · intro γ hγ hγβ
        rw [Polynomial.eval_mul, Polynomial.eval_prod,
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hγβ, hβ⟩) (by simp), mul_zero]
      · intro hnot; exact False.elim (hnot hβ)
    by_contra hne
    have hsub_ne : P_L - rem.map ι ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (P_L - rem.map ι).natDegree < d' := by
      have h := lt_of_le_of_lt (Polynomial.degree_sub_le P_L (rem.map ι)) (max_lt hdeg_PL hdeg_rem)
      rwa [Polynomial.degree_eq_natDegree hsub_ne, Nat.cast_lt] at h
    have hsub_roots : S ⊆ (P_L - rem.map ι).roots.toFinset := by
      intro β hβ
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, heval_eq β hβ, sub_self]
    have h1 := Finset.card_le_card hsub_roots
    have h2 := Multiset.toFinset_card_le (P_L - rem.map ι).roots
    have h3 := Polynomial.card_roots' (P_L - rem.map ι)
    omega
  -- Extract coefficient `d' - 1` of both sides of `rem.map ι = P_L`.
  have hcoeff := congrArg (fun p : L[X] ↦ p.coeff (d' - 1)) hPL_eq.symm
  rw [Polynomial.coeff_map] at hcoeff
  change ι (resMod d₀ A) = _
  unfold resMod
  rw [hd₀.2, hcoeff]
  dsimp only [P_L]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [Polynomial.coeff_C_mul, ← hprod_deg β hβ, Polynomial.coeff_natDegree,
    (hprod_mon β hβ).leadingCoeff, mul_one, hrem_eval β hβ]

end SplittingFieldBridge

end BoundVII

end ChowlaAndTwinPrimeOverFqT
end

/- LargeBridge -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split modules, updated for the pinned library, and adapted for nonzero shifts of varying degree.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

/-- Max-2 variant of `ASVandermondeBound`, cleanly implied by `VandermondeASBound a` for ALL
`1 ≤ D < d'` (using `sum_two_pow_mul_choose_le_betaTwo_of_le` with `α = max 2 (d' / D)`). -/
def ASVandermondeBoundMax2 (F : Type*) [Field F] [Fintype F] [CharP F 2] (a : ℕ) : Prop :=
  ∀ (D d' : ℕ), 1 ≤ D → D < d' →
  ∀ (d₀ r num den₀ V_hi : F[X]),
    d₀ ∈ monicOfDegree F d' → Squarefree d₀ →
    IsCoprime d₀ num → IsCoprime d₀ den₀ →
    r ≠ 0 → (EuclideanDomain.gcd d₀ r).natDegree < d' - D →
    |((∑ V_lo ∈ (finite_degree_lt (F := F) D).toFinset.filter
          (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
        psi2 a (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)| ≤
      ((D : ℝ) + 1) * (betaTwo (max 2 ((d' : ℝ) / (D : ℝ)))) ^ D *
        (Fintype.card F : ℝ) ^ (((D : ℝ) + 1) / 2)

set_option maxHeartbeats 2000000 in
lemma asVandermondeBoundMax2_of_vandermondeASBound {a : ℕ} (ha : a ≠ 0)
    [instF : Fintype (GaloisField 2 a)]
    (hAS : VandermondeASBound a) :
    ASVandermondeBoundMax2 (GaloisField 2 a) a := by
  cases Subsingleton.elim instF (Fintype.ofFinite (GaloisField 2 a))
  let : Fintype (GaloisField 2 a) := Fintype.ofFinite (GaloisField 2 a)
  let F := GaloisField 2 a
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  have hcard_nat : Nat.card F = 2 ^ a := GaloisField.card 2 a ha
  have hcard : Fintype.card F = 2 ^ a := by rwa [← Nat.card_eq_fintype_card]
  intro D d' hD hDd' d₀ r num den₀ V_hi hd₀ hd₀_sqf hcop_num hcop_den hr_ne hgcd_lt
  set S : Finset L := (d₀.map ι).roots.toFinset
  have hsplit_card := monic_squarefree_splits_finset (L := L) hd₀.1 hd₀_sqf
  have hsplitS : d₀.map ι = ∏ β ∈ S, (Polynomial.X - C β) := hsplit_card.1
  have hScard : S.card = d' := by rw [hsplit_card.2, hd₀.2]
  have hScard_coe : Fintype.card {β : L // β ∈ S} = d' := by rw [Fintype.card_coe, hScard]
  let eS : Fin d' ≃ {β : L // β ∈ S} :=
    (finCongr hScard_coe.symm).trans (Fintype.equivFin {β : L // β ∈ S}).symm
  have hroot_d₀ : ∀ β ∈ S, d₀.eval₂ ι β = 0 := fun β hβ ↦ by
    rw [← Polynomial.eval_map, hsplitS, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hβ (by simp)
  have hcop_eval_ne : ∀ {p : F[X]}, IsCoprime d₀ p → ∀ β ∈ S, p.eval₂ ι β ≠ 0 := by
    intro p hcop β hβ h0
    obtain ⟨x, y, hxy⟩ := hcop
    have hev := congrArg (Polynomial.eval₂ ι β) hxy
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
      hroot_d₀ β hβ, h0, mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at hev
    exact zero_ne_one hev
  let β_fn : Fin d' → L := fun j ↦ (eS j).1
  let u_fn : Fin d' → L := fun j ↦ V_hi.eval₂ ι (β_fn j)
  let γ_fn : Fin d' → L := fun j ↦
    sqrtL ((r.eval₂ ι (β_fn j) * num.eval₂ ι (β_fn j)) /
      ((Polynomial.derivative d₀).eval₂ ι (β_fn j) * den₀.eval₂ ι (β_fn j)))
  have hβ_inj : Function.Injective β_fn := fun j₁ j₂ heq ↦
    eS.injective (Subtype.ext heq)
  -- Hypothesis 1: Frobenius equivariance.
  have hFrob : ∃ σ : Equiv.Perm (Fin d'), ∀ j : Fin d',
      β_fn (σ j) = (β_fn j) ^ (2 ^ a) ∧
      u_fn (σ j) = (u_fn j) ^ (2 ^ a) ∧
      γ_fn (σ j) = (γ_fn j) ^ (2 ^ a) := by
    let frobSub : {β : L // β ∈ S} → {β : L // β ∈ S} := fun x ↦
      ⟨x.1 ^ (2 ^ a), frob_mem_roots_toFinset hcard_nat hd₀.1.ne_zero x.2⟩
    have hfrob_inj : Function.Injective frobSub := fun x y hxy ↦
      Subtype.ext (pow_two_pow_injective_of_charTwo (F := F) (L := L) a (congrArg Subtype.val hxy))
    have hfrob_bij : Function.Bijective frobSub := Finite.injective_iff_bijective.mp hfrob_inj
    let σ_sub : Equiv.Perm {β : L // β ∈ S} := Equiv.ofBijective frobSub hfrob_bij
    let σ : Equiv.Perm (Fin d') := (eS.trans σ_sub).trans eS.symm
    refine ⟨σ, fun j ↦ ?_⟩
    have hσ_app : eS (σ j) = frobSub (eS j) := by simp [σ, σ_sub]
    refine ⟨?_, ?_, ?_⟩
    · simp only [β_fn, hσ_app, frobSub]
    · simp only [u_fn, β_fn, hσ_app, frobSub]
      exact eval₂_pow_two_pow hcard_nat V_hi (eS j).1
    · simp only [γ_fn, β_fn, hσ_app, frobSub]
      rw [sqrtL_pow_two_pow, div_pow, mul_pow, mul_pow,
        eval₂_pow_two_pow hcard_nat, eval₂_pow_two_pow hcard_nat,
        eval₂_pow_two_pow hcard_nat, eval₂_pow_two_pow hcard_nat]
  -- Hypothesis 2: Active clusters ≥ `D + 1 ≥ D - 1`.
  have hAct : D - 1 ≤ ((Finset.univ.image β_fn).filter (fun b ↦
      ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j ↦ β_fn j = b ∧ u_fn j = c), γ_fn j) ≠ 0)).card := by
    set T := S.filter (fun β ↦ r.eval₂ ι β = 0)
    have hT_le : T.card ≤ (EuclideanDomain.gcd d₀ r).natDegree := by
      set g_dr := EuclideanDomain.gcd d₀ r
      have hg_ne : g_dr ≠ 0 := fun h0 ↦ hr_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
      have hg_map_ne : g_dr.map ι ≠ 0 := fun h0 ↦
        hg_ne (Polynomial.map_injective ι ι.injective (by simpa using h0))
      have hsub : T ⊆ (g_dr.map ι).roots.toFinset := by
        intro β hβ
        obtain ⟨hβS, hβr⟩ := Finset.mem_filter.mp hβ
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_map_ne, Polynomial.IsRoot.def,
          Polynomial.eval_map]
        have hab := EuclideanDomain.gcd_eq_gcd_ab d₀ r
        have hev := congrArg (Polynomial.eval₂ ι β) hab
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
          hroot_d₀ β hβS, hβr, zero_mul, zero_mul, add_zero] at hev
        exact hev
      have h1 := Finset.card_le_card hsub
      have h2 := Multiset.toFinset_card_le (g_dr.map ι).roots
      have h3 := Polynomial.card_roots' (g_dr.map ι)
      rw [Polynomial.natDegree_map_eq_of_injective ι.injective] at h3
      exact (h1.trans h2).trans h3
    set S_act := S.filter (fun β ↦ r.eval₂ ι β ≠ 0)
    have hpart : T.card + S_act.card = S.card := by
      simpa only [T, S_act, ne_eq] using
        Finset.card_filter_add_card_filter_not (s := S) (fun β ↦ r.eval₂ ι β = 0)
    have hSact_ge : D - 1 ≤ S_act.card := by omega
    have hsub_act : S_act ⊆ (Finset.univ.image β_fn).filter (fun b ↦
        ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j ↦ β_fn j = b ∧ u_fn j = c), γ_fn j) ≠ 0) := by
      intro b hb
      obtain ⟨hbS, hbr⟩ := Finset.mem_filter.mp hb
      let j0 : Fin d' := eS.symm ⟨b, hbS⟩
      have hj0_eq : eS j0 = ⟨b, hbS⟩ := eS.apply_symm_apply _
      have hj0_β : β_fn j0 = b := by simp [β_fn, hj0_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j0, Finset.mem_univ j0, hj0_β⟩, u_fn j0, ?_⟩
      have hfilt : Finset.univ.filter (fun j : Fin d' ↦ β_fn j = b ∧ u_fn j = u_fn j0) = {j0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hβj, _⟩; exact hβ_inj (hβj.trans hj0_β.symm)
        · rintro rfl; exact ⟨hj0_β, rfl⟩
      rw [hfilt, Finset.sum_singleton]
      dsimp only [γ_fn]
      rw [hj0_β, ne_eq, sqrtL_eq_zero_iff]
      have hnum_ne := hcop_eval_ne hcop_num b hbS
      have hden_ne := hcop_eval_ne hcop_den b hbS
      have hder_ne := hcop_eval_ne (isCoprime_derivative_of_squarefree hd₀_sqf) b hbS
      exact div_ne_zero (mul_ne_zero hbr hnum_ne) (mul_ne_zero hder_ne hden_ne)
    exact hSact_ge.trans (Finset.card_le_card hsub_act)
  -- Phase function `phaseF : (Fin D → F) → F`.
  let polyOf : (Fin D → F) → F[X] := fun v ↦ ((Polynomial.degreeLTEquiv F D).symm v : F[X])
  have hpolyOf_deg : ∀ v : Fin D → F, (polyOf v).degree < (D : ℕ) := fun v ↦
    Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F D).symm v).2
  have hpolyOf_eval : ∀ (v : Fin D → F) (b : L),
      (polyOf v).eval₂ ι b = ∑ i : Fin D, ι (v i) * b ^ (i : ℕ) := fun v b ↦
    eval₂_degreeLTEquiv_symm ι v b
  let phaseF : (Fin D → F) → F := fun v ↦
    (frobeniusEquiv F 2).symm
      (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + polyOf v) ^ 2)))
  have hcop_iff : ∀ v : Fin D → F,
      IsCoprime (V_hi + polyOf v) d₀ ↔
        ∀ j : Fin d', (∑ i : Fin D, ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0 := fun v ↦ by
    rw [isCoprime_iff_map (L := L), hsplitS, IsCoprime.prod_right_iff]
    constructor
    · intro h j
      have hne := isCoprime_X_sub_C_iff_eval_ne_zero'.mp (h (β_fn j) (eS j).2)
      rw [Polynomial.eval_map, Polynomial.eval₂_add, hpolyOf_eval, add_comm] at hne
      exact hne
    · intro h β hβ
      let j : Fin d' := eS.symm ⟨β, hβ⟩
      have hjβ : β_fn j = β := by simp [β_fn, j]
      rw [isCoprime_X_sub_C_iff_eval_ne_zero', Polynomial.eval_map, Polynomial.eval₂_add,
        hpolyOf_eval, add_comm]
      simpa only [hjβ, u_fn] using h j
  have hphase_eq : ∀ v : Fin D → F,
      (∀ j : Fin d', (∑ i : Fin D, ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0) →
      ι (phaseF v) = ∑ j : Fin d', γ_fn j / ((∑ i : Fin D, ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j) := by
    intro v hv
    have hcopV : IsCoprime (V_hi + polyOf v) d₀ := (hcop_iff v).mpr hv
    have hcop_denV : IsCoprime d₀ (den₀ * (V_hi + polyOf v) ^ 2) :=
      hcop_den.mul_right hcopV.symm.pow_right
    have hinv_eval : ∀ β ∈ S,
        (polyInvMod d₀ (den₀ * (V_hi + polyOf v) ^ 2)).eval₂ ι β =
          (den₀.eval₂ ι β * ((V_hi + polyOf v).eval₂ ι β) ^ 2)⁻¹ := by
      intro β hβ
      obtain ⟨q, hq⟩ := polyInvMod_spec hcop_denV
      have hev := congrArg (Polynomial.eval₂ ι β) hq
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_one, Polynomial.eval₂_mul, hroot_d₀ β hβ, zero_mul] at hev
      have hmul1 : den₀.eval₂ ι β * (V_hi + polyOf v).eval₂ ι β ^ 2 *
          (polyInvMod d₀ (den₀ * (V_hi + polyOf v) ^ 2)).eval₂ ι β = 1 := sub_eq_zero.mp hev
      have hne : den₀.eval₂ ι β * (V_hi + polyOf v).eval₂ ι β ^ 2 ≠ 0 :=
        mul_ne_zero (hcop_eval_ne hcop_den β hβ) (pow_ne_zero 2 (hcop_eval_ne hcopV.symm β hβ))
      exact mul_left_cancel₀ hne (hmul1.trans (mul_inv_cancel₀ hne).symm)
    apply sq_injective_char2
    have h1 : (ι (phaseF v)) ^ 2 =
        ι (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + polyOf v) ^ 2))) := by
      rw [← map_pow]
      congr 1
      change (frobeniusEquiv F 2) ((frobeniusEquiv F 2).symm _) = _
      exact (frobeniusEquiv F 2).apply_symm_apply _
    rw [h1, algebraMap_resMod_eq_sum_roots hd₀ (by omega) hScard hsplitS, CharTwo.sum_sq]
    rw [← Finset.sum_coe_sort S]
    refine (Fintype.sum_equiv eS _ _ fun j ↦ ?_).symm
    have hβS : β_fn j ∈ S := (eS j).2
    rw [div_pow, sqrtL_sq, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hinv_eval (β_fn j) hβS]
    have hden_eq : (∑ i : Fin D, ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j =
        (V_hi + polyOf v).eval₂ ι (β_fn j) := by
      rw [Polynomial.eval₂_add, hpolyOf_eval, add_comm]
    rw [hden_eq]
    ring
  -- Match the `V_lo`-sum to the `Fin D → F` sum!
  have hsum_match :
      ((∑ V_lo ∈ (finite_degree_lt (F := F) D).toFinset.filter
          (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
        psi2 a (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin D → F ↦
          ∀ j : Fin d', (∑ i : Fin D, ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0),
        (psi2 a (phaseF v) : ℝ) := by
    rw [Int.cast_sum]
    symm
    refine Finset.sum_bij (fun v _ ↦ polyOf v) ?_ ?_ ?_ ?_
    · intro v hv
      have hgood := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr
        ⟨(finite_degree_lt (F := F) D).mem_toFinset.mpr (hpolyOf_deg v), (hcop_iff v).mpr hgood⟩
    · intro v₁ _ v₂ _ heq
      exact (Polynomial.degreeLTEquiv F D).symm.injective (Subtype.ext heq)
    · intro V_lo hV
      obtain ⟨hVdeg, hVcop⟩ := Finset.mem_filter.mp hV
      have hVmem : V_lo ∈ Polynomial.degreeLT F D :=
        Polynomial.mem_degreeLT.mpr ((finite_degree_lt (F := F) D).mem_toFinset.mp hVdeg)
      let v : Fin D → F := Polynomial.degreeLTEquiv F D ⟨V_lo, hVmem⟩
      have hpolyv : polyOf v = V_lo := by
        change ((Polynomial.degreeLTEquiv F D).symm (Polynomial.degreeLTEquiv F D ⟨V_lo, hVmem⟩) : F[X]) = V_lo
        rw [(Polynomial.degreeLTEquiv F D).symm_apply_apply]
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hcop_iff v).mp (by rwa [hpolyv])⟩, hpolyv⟩
    · intro v _
      have hsq : (phaseF v) ^ 2 =
          resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + polyOf v) ^ 2)) := by
        change (frobeniusEquiv F 2) ((frobeniusEquiv F 2).symm _) = _
        exact (frobeniusEquiv F 2).apply_symm_apply _
      rw [← hsq, psi2_sq a (phaseF v) (pow_two_pow_eq_self_of_card hcard_nat _)]
  rw [hsum_match]
  have hbound := hAS D d' hD β_fn u_fn γ_fn hFrob hAct phaseF hphase_eq
  have hbinom := sum_two_pow_mul_choose_le_betaTwo_of_le (D := D) (K := d')
    (α := max 2 ((d' : ℝ) / (D : ℝ))) hD (le_max_left _ _) (le_max_right _ _)
  have hcard_eq : ((2 ^ a : ℕ) : ℝ) = (Fintype.card F : ℝ) := by rw [hcard]
  rw [hcard_eq] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right hbinom (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end ChowlaAndTwinPrimeOverFqT
end
