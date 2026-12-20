import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerCert
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerIdeals
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerCompat
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerCompatP2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kummer Surface Heights and Mordell-Weil Descent for FCurve

This module proves:
1. The abstract Mordell-Weil finite-generation descent theorem (`mordell_weil_finite_gen`),
   finiteness wrapper (`addGroup_fg_of_height_descent`), and rank-at-most-1 corollaries
   (`rank_le_one_of_fg_and_two_quot`, `exists_nat_relation_of_rank_le_one`).
2. Projective naive height `projHeight`, `mumfordHeight`, and Northcott finiteness
   `finite_mumford_of_height_le` on `Mumford FCurve` (using `kummerCoords` and
   `KHom_kummerCoords` from `KummerIdeals`).
3. Projective height bounds `projHeight_M_T`, `projHeight_biquad_P2`, and `projHeight_double_ge`
   using the exact degree-8 Nullstellensatz certificates in `KummerCert`.
4. Full `IdealEquiv`-level height bounds `mumfordHeight_neg`, `mumfordHeight_double_ge`,
   `mumfordHeight_add_T_le`, `mumfordHeight_add_P2_le`, `mumfordHeight_add_P2_single_le`,
   `mumfordHeight_sub_P2_single_le`, `mumfordHeight_add_P2T_le`, and `mumfordHeight_sub_P2T_le`
   combining the projective height bounds with `KummerCompat` and `KummerCompatP2`.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial

/-! ## Section 1: Abstract Mordell-Weil Finite-Generation Descent and Rank Bound -/

/-- Abstract Mordell-Weil descent theorem: an abelian group with finite `G / 2G` and a
    quadratic-like height with Northcott finiteness is finitely generated. -/
theorem mordell_weil_finite_gen {G : Type*} [AddCommGroup G]
    (h : G → ℝ) (reps : Finset G)
    (hreps : ∀ x : G, ∃ q ∈ reps, ∃ y : G, x = q + 2 • y)
    (_h_nonneg : ∀ x : G, 0 ≤ h x)
    (h_fin : ∀ B : ℝ, Set.Finite {x : G | h x ≤ B})
    (h_double : ∃ C₂ : ℝ, ∀ x : G, 4 * h x - C₂ ≤ h (2 • x))
    (h_sub : ∀ q ∈ reps, ∃ Cq : ℝ, ∀ x : G, h (x - q) ≤ 2 * h x + Cq) :
    ∃ S : Finset G, ∀ x : G, x ∈ AddSubgroup.closure (S : Set G) := by
  classical
  obtain ⟨C₂, hC₂⟩ := h_double
  let CqFun : G → ℝ := fun q =>
    if hq : q ∈ reps then Classical.choose (h_sub q hq) else 0
  have hCqFun : ∀ q ∈ reps, ∀ x : G, h (x - q) ≤ 2 * h x + CqFun q := by
    intro q hq x
    simp only [CqFun, dite_eq_left hq]
    exact Classical.choose_spec (h_sub q hq) x
  let Csub : ℝ := reps.sum (fun q => max (CqFun q) 0)
  have hCq_le : ∀ q ∈ reps, CqFun q ≤ Csub := by
    intro q hq
    have h1 : CqFun q ≤ max (CqFun q) 0 := le_max_left _ _
    have h2 : max (CqFun q) 0 ≤ Csub :=
      Finset.single_le_sum (fun r _ => le_max_right (CqFun r) 0) hq
    exact h1.trans h2
  let B : ℝ := max 1 (|C₂| + Csub + 1)
  have hB_one : 1 ≤ B := le_max_left _ _
  have hB_ge : |C₂| + Csub + 1 ≤ B := le_max_right _ _
  let SB : Finset G := (h_fin B).toFinset
  refine ⟨SB ∪ reps, ?_⟩
  have h_ind : ∀ n : ℕ, ∀ x : G, ((h_fin (h x)).toFinset).card ≤ n →
      x ∈ AddSubgroup.closure ((SB ∪ reps : Finset G) : Set G) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exfalso
      have hmem : x ∈ (h_fin (h x)).toFinset := by
        simp [Set.Finite.mem_toFinset]
      have hpos : 0 < ((h_fin (h x)).toFinset).card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    | succ k ih =>
      intro x hx
      by_cases hle : h x ≤ B
      · apply AddSubgroup.subset_closure
        have hxSB : x ∈ SB := by
          simp [SB, Set.Finite.mem_toFinset, hle]
        exact Finset.mem_coe.mpr (Finset.mem_union_left reps hxSB)
      · push Not at hle
        obtain ⟨q, hq, y, hxy⟩ := hreps x
        have hy2 : 2 • y = x - q := by
          rw [hxy]
          abel
        have hstep1 : 4 * h y - C₂ ≤ h (x - q) := by
          rw [← hy2]
          exact hC₂ y
        have hstep2 : h (x - q) ≤ 2 * h x + CqFun q := hCqFun q hq x
        have hC₂_le : C₂ ≤ |C₂| := le_abs_self C₂
        have hCq_le' : CqFun q ≤ Csub := hCq_le q hq
        have hy_lt : h y < h x := by linarith
        have hsub_ssub : (h_fin (h y)).toFinset ⊂ (h_fin (h x)).toFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro z hz
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢
            exact hz.trans hy_lt.le
          · intro heq
            have hx_in : x ∈ (h_fin (h x)).toFinset := by
              simp [Set.Finite.mem_toFinset]
            rw [← heq] at hx_in
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx_in
            linarith
        have hcard_lt : ((h_fin (h y)).toFinset).card < ((h_fin (h x)).toFinset).card :=
          Finset.card_lt_card hsub_ssub
        have hy_mem : y ∈ AddSubgroup.closure ((SB ∪ reps : Finset G) : Set G) :=
          ih y (by omega)
        have hq_mem : q ∈ AddSubgroup.closure ((SB ∪ reps : Finset G) : Set G) :=
          AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right SB hq))
        rw [hxy, two_nsmul]
        exact AddSubgroup.add_mem _ hq_mem (AddSubgroup.add_mem _ hy_mem hy_mem)
  intro x
  exact h_ind ((h_fin (h x)).toFinset).card x le_rfl

/-- Wrapper producing `AddGroup.FG G` from the abstract Mordell-Weil descent hypotheses. -/
theorem addGroup_fg_of_height_descent {G : Type*} [AddCommGroup G]
    (h : G → ℝ) (reps : Finset G)
    (hreps : ∀ x : G, ∃ q ∈ reps, ∃ y : G, x = q + 2 • y)
    (h_nonneg : ∀ x : G, 0 ≤ h x)
    (h_fin : ∀ B : ℝ, Set.Finite {x : G | h x ≤ B})
    (h_double : ∃ C₂ : ℝ, ∀ x : G, 4 * h x - C₂ ≤ h (2 • x))
    (h_sub : ∀ q ∈ reps, ∃ Cq : ℝ, ∀ x : G, h (x - q) ≤ 2 * h x + Cq) :
    AddGroup.FG G := by
  obtain ⟨S, hS⟩ := mordell_weil_finite_gen h reps hreps h_nonneg h_fin h_double h_sub
  rw [AddGroup.fg_iff]
  refine ⟨(S : Set G), ?_, S.finite_toSet⟩
  ext x
  simp [hS x]

private lemma zmod_two_nsmul_zero (z : ZMod 2) : 2 • z = 0 := by
  fin_cases z <;> decide

private lemma prime_eq_two_of_two_nsmul_eq_zero {p e : ℕ} (hp : Nat.Prime p)
    {z : ZMod (p ^ e)} (hz : z ≠ 0) (hz2 : 2 • z = 0) :
    p = 2 ∧ 1 ≤ e := by
  have he : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    subst he0
    have : Subsingleton (ZMod (p ^ 0)) := by simpa using (inferInstance : Subsingleton (ZMod 1))
    exact hz (Subsingleton.elim z 0)
  refine ⟨?_, he⟩
  by_contra hp2
  have hcop_p : Nat.Coprime (p ^ e) 2 :=
    ((hp.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).pow_left e)
  have hpos : 0 < p ^ e := pow_pos hp.pos e
  have : NeZero (p ^ e) := ⟨Nat.ne_of_gt hpos⟩
  have hcast : ((2 * z.val : ℕ) : ZMod (p ^ e)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    simpa [two_nsmul, two_mul] using hz2
  have hdvd : p ^ e ∣ 2 * z.val := (ZMod.natCast_eq_zero_iff (2 * z.val) (p ^ e)).mp hcast
  have hdvd_z : p ^ e ∣ z.val := hcop_p.dvd_of_dvd_mul_left hdvd
  have hlt : z.val < p ^ e := z.val_lt
  have hzval0 : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_z hlt
  apply hz
  rw [← ZMod.natCast_zmod_val z, hzval0, Nat.cast_zero]

/-- Rank-at-most-1 corollary: if `G` is finitely generated, `G / 2G` is covered by at most `4`
    representatives, and `G` contains a nontrivial 2-torsion element, then any two elements
    of `G` are `ℤ`-linearly dependent. -/
theorem rank_le_one_of_fg_and_two_quot {G : Type*} [AddCommGroup G]
    (hfg : AddGroup.FG G)
    (reps : Finset G) (hcard : reps.card ≤ 4)
    (hreps : ∀ x : G, ∃ q ∈ reps, ∃ y : G, x = q + 2 • y)
    (htors : ∃ t : G, t ≠ 0 ∧ 2 • t = 0) :
    ∀ a b : G, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ m • a + n • b = 0 := by
  classical
  obtain ⟨r, ι, hfinι, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let _ : Fintype ι := hfinι
  obtain ⟨t, ht_ne, ht2⟩ := htors
  have hft_ne : f t ≠ 0 := fun h => ht_ne (f.injective (by simpa using h))
  have hft2 : 2 • f t = 0 := by rw [← map_nsmul, ht2, map_zero]
  have hft1 : (f t).1 = 0 := by
    ext k
    have hk : (2 • f t).1 k = 0 := by rw [hft2]; rfl
    change 2 • (f t).1 k = 0 at hk
    have hk' : 2 * (f t).1 k = 0 := by simpa [two_nsmul, two_mul] using hk
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  have hft2_ne : (f t).2 ≠ 0 := by
    intro h0
    apply hft_ne
    exact Prod.ext hft1 h0
  have hex_i0 : ∃ i0 : ι, (f t).2 i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hft2_ne
    ext i
    exact hall i
  obtain ⟨i0, hi0_ne⟩ := hex_i0
  have hi0_2 : 2 • ((f t).2 i0) = 0 := by
    have h := congrArg (fun x => x.2 i0) hft2
    rw [Prod.smul_snd, two_nsmul, DirectSum.add_apply] at h
    rw [two_nsmul]
    exact h
  obtain ⟨hp_i0, he_i0⟩ := prime_eq_two_of_two_nsmul_eq_zero (hp i0) hi0_ne hi0_2
  have h2dvd : 2 ∣ p i0 ^ e i0 := by
    rw [hp_i0]
    exact dvd_pow_self 2 (by omega)
  let cast2 : ZMod (p i0 ^ e i0) →+* ZMod 2 := ZMod.castHom h2dvd (ZMod 2)
  let φ : G →+ (Fin r → ZMod 2) × ZMod 2 :=
    { toFun := fun x => (fun k => ((f x).1 k : ZMod 2), cast2 ((f x).2 i0))
      map_zero' := by ext <;> simp
      map_add' := fun x y => by
        apply Prod.ext
        · ext k; simp
        · simp }
  have hφ_two : ∀ y : G, φ (2 • y) = 0 := by
    intro y
    rw [map_nsmul]
    apply Prod.ext
    · ext k
      exact zmod_two_nsmul_zero _
    · exact zmod_two_nsmul_zero _
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨u, b⟩
    let v1 : Fin r →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun k => ((u k).val : ℤ))
    let v2 : DirectSum ι (fun i => ZMod (p i ^ e i)) :=
      DirectSum.of (fun i => ZMod (p i ^ e i)) i0 (b.val : ZMod (p i0 ^ e i0))
    refine ⟨f.symm (v1, v2), ?_⟩
    apply Prod.ext
    · ext k
      simp [φ, v1]
    · simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply, v2,
        DirectSum.of_eq_same, map_natCast, ZMod.natCast_zmod_val]
  have hcard_le : Fintype.card ((Fin r → ZMod 2) × ZMod 2) ≤ 4 := by
    have hsub : (Finset.univ : Finset ((Fin r → ZMod 2) × ZMod 2)) ⊆ reps.image φ := by
      intro z _
      obtain ⟨x, hx⟩ := hφ_surj z
      obtain ⟨q, hq, y, hxy⟩ := hreps x
      refine Finset.mem_image.mpr ⟨q, hq, ?_⟩
      rw [← hx, hxy, map_add, hφ_two y, add_zero]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (f := φ) (s := reps)
    simpa only [Finset.card_univ] using h1.trans (h2.trans hcard)
  have hcard_eq : Fintype.card ((Fin r → ZMod 2) × ZMod 2) = 2 ^ r * 2 := by
    simp [Fintype.card_prod, ZMod.card]
  have hr_le : r ≤ 1 := by
    rw [hcard_eq] at hcard_le
    by_contra hgt
    have h2r : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- Torsion exponent `N = ∏ i, p i ^ e i > 0` kills the torsion summand.
  let N : ℕ := Finset.univ.prod (fun i : ι => p i ^ e i)
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => pow_pos (hp i).pos (e i)
  have hN_ne : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
  have hN_tor : ∀ w : DirectSum ι (fun i => ZMod (p i ^ e i)), (N : ℤ) • w = 0 := by
    intro w
    ext i
    have hdvd : p i ^ e i ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hzero : (N : ZMod (p i ^ e i)) = 0 := (ZMod.natCast_eq_zero_iff N (p i ^ e i)).mpr hdvd
    change ((N : ℤ) • w) i = 0
    rw [DFinsupp.smul_apply, zsmul_eq_mul, Int.cast_natCast, hzero, zero_mul]
  intro a b
  by_cases hr0 : r = 0
  · refine ⟨(N : ℤ), 0, Or.inl hN_ne, ?_⟩
    rw [zero_smul, add_zero]
    apply f.injective
    rw [map_zsmul, map_zero]
    apply Prod.ext
    · ext k
      exact Fin.elim0 (hr0 ▸ k)
    · simpa using hN_tor (f a).2
  · have hr1 : r = 1 := by omega
    let k0 : Fin r := ⟨0, by omega⟩
    let ua : ℤ := (f a).1 k0
    let ub : ℤ := (f b).1 k0
    by_cases hua : ua = 0
    · refine ⟨(N : ℤ), 0, Or.inl hN_ne, ?_⟩
      rw [zero_smul, add_zero]
      apply f.injective
      rw [map_zsmul, map_zero]
      apply Prod.ext
      · ext k
        have hk : k = k0 := Fin.ext (by omega)
        subst hk
        simp [ua] at hua
        simp [hua]
      · simpa using hN_tor (f a).2
    · refine ⟨(N : ℤ) * ub, -((N : ℤ) * ua), Or.inr (neg_ne_zero.mpr (mul_ne_zero hN_ne hua)), ?_⟩
      apply f.injective
      rw [map_add, map_zsmul, map_zsmul, map_zero]
      apply Prod.ext
      · ext k
        have hk : k = k0 := Fin.ext (by omega)
        subst hk
        change ((N : ℤ) * ub) * ua + (-((N : ℤ) * ua)) * ub = 0
        ring
      · change ((N : ℤ) * ub) • (f a).2 + (-((N : ℤ) * ua)) • (f b).2 = 0
        rw [mul_comm (N : ℤ) ub, mul_smul, hN_tor, smul_zero, zero_add]
        rw [neg_mul_eq_mul_neg, mul_comm (N : ℤ), mul_smul, hN_tor, smul_zero]

/-- Convert a rank-at-most-1 dependence relation with an infinite-order element `a` into a
    positive-exponent `ℕ` relation `m • x = k • a ∨ m • x + k • a = 0`. -/
theorem exists_nat_relation_of_rank_le_one {G : Type*} [AddCommGroup G]
    (hdep : ∀ a b : G, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ m • a + n • b = 0)
    (a : G) (ha : ∀ k : ℕ, 0 < k → k • a ≠ 0) :
    ∀ x : G, ∃ m k : ℕ, 0 < m ∧ (m • x = k • a ∨ m • x + k • a = 0) := by
  intro x
  obtain ⟨m, n, hmn, hrel⟩ := hdep x a
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, zero_smul, zero_add] at hrel
    have hn_ne : n ≠ 0 := hmn.resolve_left (not_not.mpr hm0)
    have hnat : n.natAbs • a = 0 := by
      rcases Int.natAbs_eq n with hpos | hneg
      · have : (n.natAbs : ℤ) • a = 0 := by rwa [← hpos]
        simpa using this
      · have : -(n.natAbs : ℤ) • a = 0 := by rwa [← hneg]
        have : (n.natAbs : ℤ) • a = 0 := by simpa using congrArg Neg.neg this
        simpa using this
    exact ha n.natAbs (Int.natAbs_pos.mpr hn_ne) hnat
  have hpos_m : ∃ m' : ℕ, ∃ n' : ℤ, 0 < m' ∧ (m' : ℤ) • x + n' • a = 0 := by
    by_cases hmpos : 0 < m
    · refine ⟨m.toNat, n, by omega, ?_⟩
      rwa [Int.toNat_of_nonneg (le_of_lt hmpos)]
    · refine ⟨(-m).toNat, -n, by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -m), neg_smul, neg_smul, ← neg_add, hrel, neg_zero]
  obtain ⟨m', n', hm'pos, hrel'⟩ := hpos_m
  by_cases hn' : 0 ≤ n'
  · refine ⟨m', n'.toNat, hm'pos, Or.inr ?_⟩
    have hn'eq : (n'.toNat : ℤ) = n' := Int.toNat_of_nonneg hn'
    rw [← natCast_zsmul, ← natCast_zsmul, hn'eq]
    exact hrel'
  · refine ⟨m', (-n').toNat, hm'pos, Or.inl ?_⟩
    have hn'eq : ((-n').toNat : ℤ) = -n' := Int.toNat_of_nonneg (by omega)
    have h1 : (m' : ℤ) • x = (-n') • a := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hrel'
    rw [← natCast_zsmul, ← natCast_zsmul, hn'eq]
    exact h1

/-! ## Section 2: Projective Naive Height and Northcott Finiteness on `Mumford FCurve` -/

/-- Product of the four rational denominators of `k : Fin 4 → ℚ`. -/
def denomProd (k : Fin 4 → ℚ) : ℕ :=
  (k 0).den * (k 1).den * (k 2).den * (k 3).den

lemma denomProd_pos (k : Fin 4 → ℚ) : 0 < denomProd k := by
  unfold denomProd
  exact mul_pos (mul_pos (mul_pos (k 0).pos (k 1).pos) (k 2).pos) (k 3).pos

/-- Integer vector obtained by multiplying `k` by `denomProd k`. -/
def rawIntVec (k : Fin 4 → ℚ) : Fin 4 → ℤ
  | 0 => (k 0).num * (k 1).den * (k 2).den * (k 3).den
  | 1 => (k 1).num * (k 0).den * (k 2).den * (k 3).den
  | 2 => (k 2).num * (k 0).den * (k 1).den * (k 3).den
  | 3 => (k 3).num * (k 0).den * (k 1).den * (k 2).den

lemma rawIntVec_cast (k : Fin 4 → ℚ) (i : Fin 4) :
    (rawIntVec k i : ℚ) = (denomProd k : ℚ) * k i := by
  have hmul : ∀ q : ℚ, (q.num : ℚ) = q * (q.den : ℚ) := by
    intro q
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    exact ((eq_div_iff hd).mp hq).symm
  match i with
  | 0 => simp only [rawIntVec, denomProd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hmul]; ring
  | 1 => simp only [rawIntVec, denomProd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hmul]; ring
  | 2 => simp only [rawIntVec, denomProd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hmul]; ring
  | 3 => simp only [rawIntVec, denomProd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hmul]; ring

/-- Greatest common divisor of the four entries of an integer vector. -/
def vecGcd (v : Fin 4 → ℤ) : ℕ :=
  Nat.gcd (Nat.gcd (v 0).natAbs (v 1).natAbs) (Nat.gcd (v 2).natAbs (v 3).natAbs)

/-- Maximum absolute value among the four entries of an integer vector. -/
def vecMax (v : Fin 4 → ℤ) : ℕ :=
  max (max (v 0).natAbs (v 1).natAbs) (max (v 2).natAbs (v 3).natAbs)

lemma vecGcd_dvd_natAbs (v : Fin 4 → ℤ) (i : Fin 4) : vecGcd v ∣ (v i).natAbs := by
  unfold vecGcd
  fin_cases i
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

lemma vecGcd_dvd (v : Fin 4 → ℤ) (i : Fin 4) : (vecGcd v : ℤ) ∣ v i :=
  Int.natCast_dvd.mpr (vecGcd_dvd_natAbs v i)

lemma dvd_vecGcd {v : Fin 4 → ℤ} {d : ℕ} (h : ∀ i : Fin 4, d ∣ (v i).natAbs) :
    d ∣ vecGcd v := by
  unfold vecGcd
  exact Nat.dvd_gcd (Nat.dvd_gcd (h 0) (h 1)) (Nat.dvd_gcd (h 2) (h 3))

lemma dvd_vecGcd_of_int {v : Fin 4 → ℤ} {d : ℤ} (h : ∀ i : Fin 4, d ∣ v i) :
    d.natAbs ∣ vecGcd v :=
  dvd_vecGcd fun i => Int.natAbs_dvd_natAbs.mpr (h i)

lemma vecGcd_eq_zero_iff (v : Fin 4 → ℤ) : vecGcd v = 0 ↔ ∀ i : Fin 4, v i = 0 := by
  constructor
  · intro h i
    have hd := vecGcd_dvd_natAbs v i
    rw [h, zero_dvd_iff] at hd
    exact Int.natAbs_eq_zero.mp hd
  · intro h
    simp [vecGcd, h]

lemma vecGcd_pos_of_ne_zero {v : Fin 4 → ℤ} (h : ∃ i : Fin 4, v i ≠ 0) : 0 < vecGcd v := by
  apply Nat.pos_of_ne_zero
  intro h0
  obtain ⟨i, hi⟩ := h
  exact hi ((vecGcd_eq_zero_iff v).mp h0 i)

lemma natAbs_le_vecMax (v : Fin 4 → ℤ) (i : Fin 4) : (v i).natAbs ≤ vecMax v := by
  unfold vecMax
  fin_cases i
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma abs_le_vecMax (v : Fin 4 → ℤ) (i : Fin 4) : |v i| ≤ (vecMax v : ℤ) := by
  have h := natAbs_le_vecMax v i
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr h

lemma exists_natAbs_eq_vecMax (v : Fin 4 → ℤ) : ∃ i : Fin 4, (v i).natAbs = vecMax v := by
  unfold vecMax
  rcases max_choice (max (v 0).natAbs (v 1).natAbs) (max (v 2).natAbs (v 3).natAbs) with h | h
  · rw [h]
    rcases max_choice (v 0).natAbs (v 1).natAbs with h0 | h1
    · exact ⟨0, h0.symm⟩
    · exact ⟨1, h1.symm⟩
  · rw [h]
    rcases max_choice (v 2).natAbs (v 3).natAbs with h2 | h3
    · exact ⟨2, h2.symm⟩
    · exact ⟨3, h3.symm⟩

lemma vecMax_pos_of_ne_zero {v : Fin 4 → ℤ} (h : ∃ i : Fin 4, v i ≠ 0) : 0 < vecMax v := by
  obtain ⟨i, hi⟩ := h
  exact lt_of_lt_of_le (Int.natAbs_pos.mpr hi) (natAbs_le_vecMax v i)

lemma vecMax_le_iff {v : Fin 4 → ℤ} {M : ℕ} :
    vecMax v ≤ M ↔ ∀ i : Fin 4, (v i).natAbs ≤ M := by
  constructor
  · intro h i; exact (natAbs_le_vecMax v i).trans h
  · intro h
    obtain ⟨i, hi⟩ := exists_natAbs_eq_vecMax v
    rw [← hi]
    exact h i

lemma vecGcd_div_eq_one {v : Fin 4 → ℤ} (h : ∃ i : Fin 4, v i ≠ 0) :
    vecGcd (fun i => v i / (vecGcd v : ℤ)) = 1 := by
  set g := vecGcd v
  have hg_pos : 0 < g := vecGcd_pos_of_ne_zero h
  have hmul : ∀ i : Fin 4, (v i / (g : ℤ)) * (g : ℤ) = v i :=
    fun i => Int.ediv_mul_cancel (vecGcd_dvd v i)
  set d := vecGcd (fun i => v i / (g : ℤ))
  have hd_dvd : ∀ i : Fin 4, (d * g : ℕ) ∣ (v i).natAbs := by
    intro i
    have h1 : d ∣ (v i / (g : ℤ)).natAbs := vecGcd_dvd_natAbs _ i
    have h2 : (v i / (g : ℤ)).natAbs * g = (v i).natAbs := by
      have := congrArg Int.natAbs (hmul i)
      simpa [Int.natAbs_mul] using this
    rw [← h2]
    exact Nat.mul_dvd_mul_right h1 g
  have hdg : d * g ∣ g := dvd_vecGcd hd_dvd
  have hdg_le : d * g ≤ g := Nat.le_of_dvd hg_pos hdg
  have hd_pos : 0 < d := by
    apply vecGcd_pos_of_ne_zero
    obtain ⟨i, hi⟩ := h
    refine ⟨i, ?_⟩
    intro h0
    apply hi
    have := hmul i
    rw [h0, zero_mul] at this
    exact this.symm
  have hd_le : d ≤ 1 := by nlinarith
  omega

/-- Canonical primitive integer representative of a rational 4-vector. -/
def primIntVec (k : Fin 4 → ℚ) : Fin 4 → ℤ :=
  let v := rawIntVec k
  let g := vecGcd v
  if g = 0 then fun _ => 0 else fun i => v i / (g : ℤ)

lemma primIntVec_gcd_eq_one {k : Fin 4 → ℚ} (hk : ∃ i : Fin 4, k i ≠ 0) :
    vecGcd (primIntVec k) = 1 := by
  have hv_ne : ∃ i : Fin 4, rawIntVec k i ≠ 0 := by
    obtain ⟨i, hi⟩ := hk
    refine ⟨i, ?_⟩
    intro h0
    have hc := rawIntVec_cast k i
    rw [h0, Int.cast_zero] at hc
    have hd : (denomProd k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (denomProd_pos k))
    exact hi ((mul_eq_zero.mp hc.symm).resolve_left hd)
  have hg_ne : vecGcd (rawIntVec k) ≠ 0 := Nat.ne_of_gt (vecGcd_pos_of_ne_zero hv_ne)
  simp only [primIntVec, ite_eq_right hg_ne]
  exact vecGcd_div_eq_one hv_ne

lemma primIntVec_prop {k : Fin 4 → ℚ} (hk : ∃ i : Fin 4, k i ≠ 0) :
    ∃ lam : ℚ, lam ≠ 0 ∧ ∀ i : Fin 4, (primIntVec k i : ℚ) = lam * k i := by
  have hv_ne : ∃ i : Fin 4, rawIntVec k i ≠ 0 := by
    obtain ⟨i, hi⟩ := hk
    refine ⟨i, ?_⟩
    intro h0
    have hc := rawIntVec_cast k i
    rw [h0, Int.cast_zero] at hc
    have hd : (denomProd k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (denomProd_pos k))
    exact hi ((mul_eq_zero.mp hc.symm).resolve_left hd)
  set g := vecGcd (rawIntVec k)
  have hg_pos : 0 < g := vecGcd_pos_of_ne_zero hv_ne
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg_pos
  have hg_q : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne
  have hd_q : (denomProd k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (denomProd_pos k))
  refine ⟨(denomProd k : ℚ) / (g : ℚ), div_ne_zero hd_q hg_q, ?_⟩
  intro i
  have hpi : primIntVec k i = rawIntVec k i / (g : ℤ) := by
    unfold primIntVec
    dsimp only [g] at hg_ne ⊢
    rw [ite_eq_right hg_ne]
  rw [hpi]
  have hmul : (rawIntVec k i / (g : ℤ)) * (g : ℤ) = rawIntVec k i :=
    Int.ediv_mul_cancel (vecGcd_dvd (rawIntVec k) i)
  have hcast : ((rawIntVec k i / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (denomProd k : ℚ) * k i := by
    rw [← rawIntVec_cast k i]
    exact_mod_cast hmul
  rw [div_mul_eq_mul_div, eq_div_iff hg_q]
  exact hcast

/-- Two primitive integer vectors proportional over `ℚ` agree up to sign `±1`. -/
lemma primitive_vec_eq_sign_of_prop {v w : Fin 4 → ℤ}
    (hv : vecGcd v = 1) (hw : vecGcd w = 1)
    {lam : ℚ} (hlam : lam ≠ 0) (hrel : ∀ i : Fin 4, (w i : ℚ) = lam * (v i : ℚ)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i : Fin 4, w i = s * v i := by
  have hden_ne : (lam.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr lam.den_nz
  have hnum_ne : lam.num ≠ 0 := Rat.num_ne_zero.mpr hlam
  have hint : ∀ i : Fin 4, (lam.den : ℤ) * w i = lam.num * v i := by
    intro i
    have h1 := hrel i
    rw [← Rat.num_div_den lam] at h1
    have h2 : (lam.den : ℚ) * (w i : ℚ) = (lam.num : ℚ) * (v i : ℚ) := by
      rw [h1]; field_simp
    exact_mod_cast h2
  have hcop : Nat.Coprime lam.num.natAbs lam.den := lam.reduced
  have hden_dvd_v : ∀ i : Fin 4, lam.den ∣ (v i).natAbs := by
    intro i
    have h1 : lam.den ∣ lam.num.natAbs * (v i).natAbs := by
      have h2 := congrArg Int.natAbs (hint i)
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h2
      exact ⟨(w i).natAbs, h2.symm⟩
    exact hcop.symm.dvd_of_dvd_mul_left h1
  have hnum_dvd_w : ∀ i : Fin 4, lam.num.natAbs ∣ (w i).natAbs := by
    intro i
    have h1 : lam.num.natAbs ∣ lam.den * (w i).natAbs := by
      have h2 := congrArg Int.natAbs (hint i)
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h2
      exact ⟨(v i).natAbs, h2⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hden_one : lam.den = 1 := Nat.dvd_one.mp (hv ▸ dvd_vecGcd hden_dvd_v)
  have hnum_one : lam.num.natAbs = 1 := Nat.dvd_one.mp (hw ▸ dvd_vecGcd hnum_dvd_w)
  refine ⟨lam.num, Int.natAbs_eq_iff.mp hnum_one, ?_⟩
  intro i
  have := hint i
  rw [hden_one, Nat.cast_one, one_mul] at this
  exact this

lemma vecMax_neg_scale {v : Fin 4 → ℤ} {s : ℤ} (hs : s = 1 ∨ s = -1) :
    vecMax (fun i => s * v i) = vecMax v := by
  have hna : ∀ i : Fin 4, (s * v i).natAbs = (v i).natAbs := by
    intro i
    rw [Int.natAbs_mul]
    rcases hs with rfl | rfl <;> simp
  simp only [vecMax, hna]

/-- Naive logarithmic projective height on `Fin 4 → ℚ`. -/
noncomputable def projHeight (k : Fin 4 → ℚ) : ℝ :=
  Real.log (max 1 (vecMax (primIntVec k)) : ℝ)

lemma projHeight_nonneg (k : Fin 4 → ℚ) : 0 ≤ projHeight k := by
  unfold projHeight
  exact Real.log_nonneg (le_max_left _ _)

lemma projHeight_eq_log_vecMax_of_ne_zero {k : Fin 4 → ℚ} (hk : ∃ i : Fin 4, k i ≠ 0) :
    projHeight k = Real.log (vecMax (primIntVec k) : ℝ) := by
  have hg := primIntVec_gcd_eq_one hk
  have hv_ne : ∃ i : Fin 4, primIntVec k i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := (vecGcd_eq_zero_iff (primIntVec k)).mpr hall
    omega
  have hpos : 1 ≤ vecMax (primIntVec k) := vecMax_pos_of_ne_zero hv_ne
  unfold projHeight
  rw [max_eq_right (by exact_mod_cast hpos)]

/-- Projective invariance of `projHeight` under nonzero rational scaling. -/
theorem projHeight_scale {k : Fin 4 → ℚ} {lam : ℚ} (hlam : lam ≠ 0) :
    projHeight (fun i => lam * k i) = projHeight k := by
  by_cases hk : ∃ i : Fin 4, k i ≠ 0
  · have hk' : ∃ i : Fin 4, lam * k i ≠ 0 := by
      obtain ⟨i, hi⟩ := hk
      exact ⟨i, mul_ne_zero hlam hi⟩
    obtain ⟨mu1, hmu1, h1⟩ := primIntVec_prop hk
    obtain ⟨mu2, hmu2, h2⟩ := primIntVec_prop hk'
    have hrel : ∀ i : Fin 4, (primIntVec (fun j => lam * k j) i : ℚ) =
        (mu2 * lam / mu1) * (primIntVec k i : ℚ) := by
      intro i
      rw [h2 i, h1 i]
      field_simp
    obtain ⟨s, hs, hsw⟩ := primitive_vec_eq_sign_of_prop
      (primIntVec_gcd_eq_one hk) (primIntVec_gcd_eq_one hk')
      (div_ne_zero (mul_ne_zero hmu2 hlam) hmu1) hrel
    rw [projHeight_eq_log_vecMax_of_ne_zero hk', projHeight_eq_log_vecMax_of_ne_zero hk]
    have hfun : primIntVec (fun j => lam * k j) = fun i => s * primIntVec k i := funext hsw
    rw [hfun, vecMax_neg_scale hs]
  · push Not at hk
    have hk' : (fun i => lam * k i) = k := by
      ext i; simp [hk i]
    rw [hk']

/-- Exact formula for `projHeight` on a nonzero integer vector: `log (vecMax w / vecGcd w)`. -/
theorem projHeight_of_intVec {w : Fin 4 → ℤ} (hw : ∃ i : Fin 4, w i ≠ 0) :
    projHeight (fun i => (w i : ℚ)) = Real.log ((vecMax w : ℝ) / (vecGcd w : ℝ)) := by
  have hkq : ∃ i : Fin 4, (w i : ℚ) ≠ 0 := by
    obtain ⟨i, hi⟩ := hw
    exact ⟨i, Int.cast_ne_zero.mpr hi⟩
  set g := vecGcd w
  have hg_pos : 0 < g := vecGcd_pos_of_ne_zero hw
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg_pos
  set u : Fin 4 → ℤ := fun i => w i / (g : ℤ)
  have hu_gcd : vecGcd u = 1 := vecGcd_div_eq_one hw
  have hu_mul : ∀ i : Fin 4, u i * (g : ℤ) = w i :=
    fun i => Int.ediv_mul_cancel (vecGcd_dvd w i)
  have hna_mul : ∀ i : Fin 4, (u i).natAbs * g = (w i).natAbs := by
    intro i
    have := congrArg Int.natAbs (hu_mul i)
    simpa [Int.natAbs_mul] using this
  have hmax_mul : vecMax u * g = vecMax w := by
    obtain ⟨i0, hi0⟩ := exists_natAbs_eq_vecMax w
    obtain ⟨i1, hi1⟩ := exists_natAbs_eq_vecMax u
    apply le_antisymm
    · rw [← hi1, hna_mul i1]
      exact natAbs_le_vecMax w i1
    · rw [← hi0, ← hna_mul i0]
      exact Nat.mul_le_mul_right g (natAbs_le_vecMax u i0)
  obtain ⟨lam, hlam, hprop⟩ := primIntVec_prop hkq
  have hrel : ∀ i : Fin 4, (primIntVec (fun j => (w j : ℚ)) i : ℚ) =
      (lam * (g : ℚ)) * (u i : ℚ) := by
    intro i
    rw [hprop i]
    have hc : (w i : ℚ) = (u i : ℚ) * (g : ℚ) := by exact_mod_cast (hu_mul i).symm
    rw [hc]; ring
  obtain ⟨s, hs, hsw⟩ := primitive_vec_eq_sign_of_prop
    hu_gcd (primIntVec_gcd_eq_one hkq)
    (mul_ne_zero hlam (Nat.cast_ne_zero.mpr hg_ne)) hrel
  rw [projHeight_eq_log_vecMax_of_ne_zero hkq]
  have hfun : primIntVec (fun j => (w j : ℚ)) = fun i => s * u i := funext hsw
  rw [hfun, vecMax_neg_scale hs]
  have hdiv : (vecMax u : ℝ) = (vecMax w : ℝ) / (g : ℝ) := by
    have hg_r : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne
    rw [eq_div_iff hg_r]
    exact_mod_cast hmax_mul
  rw [hdiv]

/-- Logarithmic Kummer height on reduced Mumford pairs `Mumford FCurve`. -/
noncomputable def mumfordHeight (m : Mumford FCurve) : ℝ :=
  projHeight (kummerCoords m)

lemma mumfordHeight_nonneg (m : Mumford FCurve) : 0 ≤ mumfordHeight m :=
  projHeight_nonneg _

private lemma finite_quad_roots (c : ℚ) : Set.Finite {x : ℚ | x ^ 2 = c} := by
  by_cases hex : ∃ r : ℚ, r ^ 2 = c
  · obtain ⟨r, hr⟩ := hex
    have hsub : {x : ℚ | x ^ 2 = c} ⊆ ({r, -r} : Set ℚ) := by
      intro x hx
      change x ^ 2 = c at hx
      have h0 : (x - r) * (x + r) = 0 := by nlinarith
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    exact (Set.toFinite ({r, -r} : Set ℚ)).subset hsub
  · push Not at hex
    have hempty : {x : ℚ | x ^ 2 = c} = ∅ := by
      ext x; simp [hex x]
    rw [hempty]
    exact Set.finite_empty

private lemma kummerCoords_eq_of_primIntVec_eq {m₁ m₂ : Mumford FCurve}
    (h : primIntVec (kummerCoords m₁) = primIntVec (kummerCoords m₂)) :
    kummerCoords m₁ = kummerCoords m₂ := by
  obtain ⟨lam1, hlam1, h1⟩ := primIntVec_prop (kummerCoords_ne_zero m₁)
  obtain ⟨lam2, hlam2, h2⟩ := primIntVec_prop (kummerCoords_ne_zero m₂)
  have hprop : ∀ i : Fin 4, kummerCoords m₁ i = (lam2 / lam1) * kummerCoords m₂ i := by
    intro i
    have hi := congrArg (fun f => (f i : ℚ)) h
    rw [h1 i, h2 i] at hi
    field_simp at hi ⊢
    linarith
  set mu := lam2 / lam1
  have hmu_ne : mu ≠ 0 := div_ne_zero hlam2 hlam1
  have hmu_eq_one : mu = 1 := by
    unfold kummerCoords at hprop
    split_ifs at hprop with h10 h20 h21 h11 h20' h21' h20'' h21''
    · have h3 := hprop 3; simp only [vec4_3, mul_one] at h3; exact h3.symm
    · have h1' := hprop 1; simp only [vec4_1, mul_one] at h1'; exact absurd h1'.symm hmu_ne
    · have h0' := hprop 0; simp only [vec4_0, mul_one] at h0'; exact absurd h0'.symm hmu_ne
    · have h1' := hprop 1; simp only [vec4_1, mul_zero] at h1'; norm_num at h1'
    · have h1' := hprop 1; simp only [vec4_1, mul_one] at h1'; exact h1'.symm
    · have h0' := hprop 0; simp only [vec4_0, mul_one] at h0'; exact absurd h0'.symm hmu_ne
    · have h0' := hprop 0; simp only [vec4_0, mul_zero] at h0'; norm_num at h0'
    · have h0' := hprop 0; simp only [vec4_0, mul_zero] at h0'; norm_num at h0'
    · have h0' := hprop 0; simp only [vec4_0, mul_one] at h0'; exact h0'.symm
  ext i
  rw [hprop i, hmu_eq_one, one_mul]

private lemma finite_mumford_of_kummerCoords_eq (k0 : Fin 4 → ℚ) :
    Set.Finite {m : Mumford FCurve | kummerCoords m = k0} := by
  by_cases h0 : k0 0 = 0
  · by_cases h1 : k0 1 = 0
    · -- Only degree 0 possible: `U = 1, V = 0`.
      have hsub : {m : Mumford FCurve | kummerCoords m = k0} ⊆
          {m : Mumford FCurve | m.U = 1 ∧ m.V = 0} := by
        intro m hm
        have hdeg0 : m.U.natDegree = 0 := by
          by_contra hne0
          have hk0 := congrFun hm 0
          have hk1 := congrFun hm 1
          unfold kummerCoords at hk0 hk1
          rw [ite_eq_right hne0] at hk0 hk1
          split_ifs at hk0 hk1
          · rw [vec4_1] at hk1; exact one_ne_zero (hk1.trans h1)
          · rw [vec4_0] at hk0; exact one_ne_zero (hk0.trans h0)
        refine ⟨eq_one_of_monic_deg_zero m.monic hdeg0, ?_⟩
        rcases m.degV with hv | hv
        · exact hv
        · omega
      refine Set.Finite.subset ?_ hsub
      by_cases hex : ∃ m : Mumford FCurve, m.U = 1 ∧ m.V = 0
      · obtain ⟨m0, hm0U, hm0V⟩ := hex
        refine (Set.finite_singleton m0).subset ?_
        intro m ⟨hU, hV⟩
        exact Set.mem_singleton_iff.mpr (mumford_ext (hU.trans hm0U.symm) (hV.trans hm0V.symm))
      · push Not at hex
        have hempty : {m : Mumford FCurve | m.U = 1 ∧ m.V = 0} = ∅ := by
          ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun ⟨hU, hV⟩ => hex m hU hV
        rw [hempty]; exact Set.finite_empty
    · -- Only degree 1 possible: `U = X - C (k0 2)`, `V = C y` with `y^2 = FEval (k0 2)`.
      let c := k0 2
      have hfin_y := finite_quad_roots (FEval c)
      let f : ℚ → Set (Mumford FCurve) := fun y =>
        {m : Mumford FCurve | m.U = Polynomial.X - Polynomial.C c ∧ m.V = Polynomial.C y}
      have hsub : {m : Mumford FCurve | kummerCoords m = k0} ⊆
          ⋃ y ∈ {y : ℚ | y ^ 2 = FEval c}, f y := by
        intro m hm
        have hdeg1 : m.U.natDegree = 1 := by
          have hk0 := congrFun hm 0
          have hk1 := congrFun hm 1
          unfold kummerCoords at hk0 hk1
          split_ifs at hk0 hk1 with hd0 hd1
          · rw [vec4_1] at hk1; exact absurd hk1.symm h1
          · exact hd1
          · rw [vec4_0] at hk0; exact absurd (hk0.trans h0) one_ne_zero
        have hc_eq : -m.U.coeff 0 = c := by
          have hk2 := congrFun hm 2
          unfold kummerCoords at hk2
          have hd0 : m.U.natDegree ≠ 0 := by omega
          rw [ite_eq_right hd0, ite_eq_left hdeg1, vec4_2] at hk2
          exact hk2
        have hU : m.U = Polynomial.X - Polynomial.C c := by
          rw [← hc_eq]
          exact eq_linear_of_monic_deg_one m.monic hdeg1
        have hV : m.V = Polynomial.C (m.V.coeff 0) :=
          eq_const_of_deg_lt_one (by rcases m.degV with hv | hv; exact Or.inl hv; exact Or.inr (by omega))
        have hy2 : (m.V.coeff 0) ^ 2 = FEval c := by
          obtain ⟨q, hq⟩ := m.dvd
          have hev := congrArg (Polynomial.eval c) hq
          rw [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, hV, Polynomial.eval_C,
            hU, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            sub_self, zero_mul] at hev
          linarith
        exact Set.mem_biUnion hy2 ⟨hU, hV⟩
      refine (hfin_y.biUnion fun y _ => ?_).subset hsub
      by_cases hex : ∃ m : Mumford FCurve, m.U = Polynomial.X - Polynomial.C c ∧ m.V = Polynomial.C y
      · obtain ⟨m0, hm0U, hm0V⟩ := hex
        refine (Set.finite_singleton m0).subset ?_
        intro m ⟨hU, hV⟩
        exact Set.mem_singleton_iff.mpr (mumford_ext (hU.trans hm0U.symm) (hV.trans hm0V.symm))
      · push Not at hex
        have hempty : f y = ∅ := by
          ext m; simp only [f, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun ⟨hU, hV⟩ => hex m hU hV
        rw [hempty]; exact Set.finite_empty
  · -- Only degree 2 possible: `s₁ = k0 1, s₂ = k0 2`, `v₁^2` and `v₀^2` uniquely determined!
    let s₁ := k0 1
    let s₂ := k0 2
    let v1sq := k0 3 + (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48)
    let v0sq := -s₁ ^ 3 * s₂ - 16 * s₁ ^ 2 * s₂ + 2 * s₁ * s₂ ^ 2 + 48 * s₁ * s₂
        + 16 * s₂ ^ 2 + s₂ * v1sq - 48 * s₂
    have hfin_pairs : Set.Finite ({v₁ : ℚ | v₁ ^ 2 = v1sq} ×ˢ {v₀ : ℚ | v₀ ^ 2 = v0sq}) :=
      (finite_quad_roots v1sq).prod (finite_quad_roots v0sq)
    let f : ℚ × ℚ → Set (Mumford FCurve) := fun p =>
      {m : Mumford FCurve |
        m.U = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ ∧
        m.V = Polynomial.C p.1 * Polynomial.X + Polynomial.C p.2}
    have hsub : {m : Mumford FCurve | kummerCoords m = k0} ⊆
        ⋃ p ∈ ({v₁ : ℚ | v₁ ^ 2 = v1sq} ×ˢ {v₀ : ℚ | v₀ ^ 2 = v0sq}), f p := by
      intro m hm
      have hdeg2 : m.U.natDegree = 2 := by
        have hk0 := congrFun hm 0
        unfold kummerCoords at hk0
        split_ifs at hk0 with hd0 hd1
        · rw [vec4_0] at hk0; exact absurd hk0.symm h0
        · rw [vec4_0] at hk0; exact absurd hk0.symm h0
        · have := m.degU; omega
      have hd0 : m.U.natDegree ≠ 0 := by omega
      have hd1 : m.U.natDegree ≠ 1 := by omega
      have hk1 : -m.U.coeff 1 = s₁ := by
        have h := congrFun hm 1; unfold kummerCoords at h; rw [ite_eq_right hd0, ite_eq_right hd1, vec4_1] at h; exact h
      have hk2 : m.U.coeff 0 = s₂ := by
        have h := congrFun hm 2; unfold kummerCoords at h; rw [ite_eq_right hd0, ite_eq_right hd1, vec4_2] at h; exact h
      have hk3 : m.V.coeff 1 ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48) = k0 3 := by
        have h := congrFun hm 3; unfold kummerCoords at h; rw [ite_eq_right hd0, ite_eq_right hd1, vec4_3, hk1, hk2] at h; exact h
      have hv1 : m.V.coeff 1 ^ 2 = v1sq := by dsimp only [v1sq]; linarith
      obtain ⟨_, hv0_eq⟩ := mumford_deg2_eqs m hdeg2
      have hv0 : m.V.coeff 0 ^ 2 = v0sq := by
        dsimp only [v0sq]
        rw [← hv1, ← hk1, ← hk2]
        exact hv0_eq
      have hU : m.U = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
        rw [← hk1, ← hk2]; exact eq_quadratic_of_monic_deg_two m.monic hdeg2
      have hV : m.V = Polynomial.C (m.V.coeff 1) * Polynomial.X + Polynomial.C (m.V.coeff 0) :=
        eq_linear_of_deg_lt_two (by rcases m.degV with hv | hv; exact Or.inl hv; exact Or.inr (by omega))
      exact Set.mem_biUnion (show (m.V.coeff 1, m.V.coeff 0) ∈ _ from ⟨hv1, hv0⟩) ⟨hU, hV⟩
    refine (hfin_pairs.biUnion fun p _ => ?_).subset hsub
    by_cases hex : ∃ m : Mumford FCurve,
        m.U = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ ∧
        m.V = Polynomial.C p.1 * Polynomial.X + Polynomial.C p.2
    · obtain ⟨m0, hm0U, hm0V⟩ := hex
      refine (Set.finite_singleton m0).subset ?_
      intro m ⟨hU, hV⟩
      exact Set.mem_singleton_iff.mpr (mumford_ext (hU.trans hm0U.symm) (hV.trans hm0V.symm))
    · push Not at hex
      have hempty : f p = ∅ := by
        ext m; simp only [f, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨hU, hV⟩ => hex m hU hV
      rw [hempty]; exact Set.finite_empty

/-- Northcott finiteness: there are only finitely many `Mumford FCurve` pairs of height `≤ B`. -/
theorem finite_mumford_of_height_le (B : ℝ) :
    Set.Finite {m : Mumford FCurve | mumfordHeight m ≤ B} := by
  let N : ℕ := Nat.ceil (Real.exp B)
  let box : Set (Fin 4 → ℤ) := {v : Fin 4 → ℤ | ∀ i : Fin 4, v i ∈ Set.Icc (-(N : ℤ)) (N : ℤ)}
  have hfin_box : Set.Finite box := by
    have hfin_pi : Set.Finite (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-(N : ℤ)) (N : ℤ)) :=
      Set.Finite.pi fun _ => Set.finite_Icc (-(N : ℤ)) (N : ℤ)
    simpa [box, Set.pi] using hfin_pi
  have hsub : {m : Mumford FCurve | mumfordHeight m ≤ B} ⊆
      ⋃ v ∈ box, {m : Mumford FCurve | primIntVec (kummerCoords m) = v} := by
    intro m hm
    refine Set.mem_biUnion ?_ rfl
    have hlog : Real.log (vecMax (primIntVec (kummerCoords m)) : ℝ) ≤ B := by
      change mumfordHeight m ≤ B at hm
      unfold mumfordHeight at hm
      rwa [projHeight_eq_log_vecMax_of_ne_zero (kummerCoords_ne_zero m)] at hm
    have hv_pos : 0 < (vecMax (primIntVec (kummerCoords m)) : ℝ) := by
      have hg := primIntVec_gcd_eq_one (kummerCoords_ne_zero m)
      have hv_ne : ∃ i : Fin 4, primIntVec (kummerCoords m) i ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 := (vecGcd_eq_zero_iff _).mpr hall
        omega
      exact_mod_cast vecMax_pos_of_ne_zero hv_ne
    have hle_exp : (vecMax (primIntVec (kummerCoords m)) : ℝ) ≤ Real.exp B := by
      rw [← Real.exp_log hv_pos]
      exact Real.exp_le_exp.mpr hlog
    have hle_N : vecMax (primIntVec (kummerCoords m)) ≤ N :=
      Nat.le_ceil _ |> fun h => by
        exact_mod_cast hle_exp.trans h
    intro i
    have hi : |primIntVec (kummerCoords m) i| ≤ (N : ℤ) :=
      (abs_le_vecMax _ i).trans (Int.ofNat_le.mpr hle_N)
    exact abs_le.mp hi
  refine (hfin_box.biUnion fun v _ => ?_).subset hsub
  by_cases hex : ∃ m0 : Mumford FCurve, primIntVec (kummerCoords m0) = v
  · obtain ⟨m0, hm0⟩ := hex
    refine (finite_mumford_of_kummerCoords_eq (kummerCoords m0)).subset ?_
    intro m hm
    exact kummerCoords_eq_of_primIntVec_eq (hm.trans hm0.symm)
  · push Not at hex
    have hempty : {m : Mumford FCurve | primIntVec (kummerCoords m) = v} = ∅ := by
      ext m; simp [hex m]
    rw [hempty]; exact Set.finite_empty

/-! ## Section 3: Kummer Duplication Quartics, Translation `M_T`, Biquadratic `B_P2`, and Height Bounds -/

/-- Projective height upper bound under translation `M_T`. -/
theorem projHeight_M_T :
    ∃ C_T : ℝ, ∀ k : Fin 4 → ℚ, (∃ i, k i ≠ 0) →
      (∃ j, M_T k j ≠ 0) ∧ projHeight (M_T k) ≤ projHeight k + C_T := by
  refine ⟨Real.log 16, ?_⟩
  intro k hk
  obtain ⟨lam, hlam, hprop⟩ := primIntVec_prop hk
  set v := primIntVec k
  have hv_gcd : vecGcd v = 1 := primIntVec_gcd_eq_one hk
  have hv_ne : ∃ i : Fin 4, v i ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 := (vecGcd_eq_zero_iff v).mpr hall
    omega
  have hMT_ne_Z : ∃ j : Fin 4, M_TZ v j ≠ 0 := by
    obtain ⟨i, hi⟩ := hv_ne
    match i with
    | 0 => exact ⟨2, mul_ne_zero (by norm_num) hi⟩
    | 1 => exact ⟨3, mul_ne_zero (by norm_num) hi⟩
    | 2 => exact ⟨0, neg_ne_zero.mpr hi⟩
    | 3 => exact ⟨1, neg_ne_zero.mpr hi⟩
  have hMT_scale : (fun j => (M_TZ v j : ℚ)) = fun j => lam * M_T k j := by
    ext j
    rw [← M_T_intCast v j, ← M_T_scale lam k j]
    congr 1; ext i; exact hprop i
  have hMT_ne : ∃ j : Fin 4, M_T k j ≠ 0 := by
    obtain ⟨j, hj⟩ := hMT_ne_Z
    refine ⟨j, ?_⟩
    intro h0
    have := congrFun hMT_scale j
    rw [h0, mul_zero] at this
    exact hj (Int.cast_eq_zero.mp this)
  refine ⟨hMT_ne, ?_⟩
  have hMT_eq : projHeight (M_T k) = projHeight (fun j => (M_TZ v j : ℚ)) := by
    rw [hMT_scale, projHeight_scale hlam]
  rw [hMT_eq, projHeight_of_intVec hMT_ne_Z, projHeight_eq_log_vecMax_of_ne_zero hk]
  have hmax_le : vecMax (M_TZ v) ≤ 16 * vecMax v := by
    rw [vecMax_le_iff]
    intro j
    have h16 : (16 : ℤ).natAbs = 16 := rfl
    fin_cases j
    · change (-v 2).natAbs ≤ 16 * vecMax v
      rw [Int.natAbs_neg]; linarith [natAbs_le_vecMax v 2]
    · change (-v 3).natAbs ≤ 16 * vecMax v
      rw [Int.natAbs_neg]; linarith [natAbs_le_vecMax v 3]
    · change (16 * v 0).natAbs ≤ 16 * vecMax v
      rw [Int.natAbs_mul, h16]; linarith [natAbs_le_vecMax v 0]
    · change (16 * v 1).natAbs ≤ 16 * vecMax v
      rw [Int.natAbs_mul, h16]; linarith [natAbs_le_vecMax v 1]
  have hg_ge : (1 : ℝ) ≤ (vecGcd (M_TZ v) : ℝ) := by
    exact_mod_cast vecGcd_pos_of_ne_zero hMT_ne_Z
  have hVm_pos : (0 : ℝ) < (vecMax v : ℝ) := by
    exact_mod_cast vecMax_pos_of_ne_zero hv_ne
  have hWm_pos : (0 : ℝ) < (vecMax (M_TZ v) : ℝ) := by
    exact_mod_cast vecMax_pos_of_ne_zero hMT_ne_Z
  have hdiv_le : (vecMax (M_TZ v) : ℝ) / (vecGcd (M_TZ v) : ℝ) ≤ 16 * (vecMax v : ℝ) := by
    have h1 : (vecMax (M_TZ v) : ℝ) / (vecGcd (M_TZ v) : ℝ) ≤ (vecMax (M_TZ v) : ℝ) :=
      div_le_self (le_of_lt hWm_pos) hg_ge
    have h2 : (vecMax (M_TZ v) : ℝ) ≤ 16 * (vecMax v : ℝ) := by exact_mod_cast hmax_le
    exact h1.trans h2
  have hlog_le := Real.log_le_log (div_pos hWm_pos (by linarith)) hdiv_le
  rw [Real.log_mul (by norm_num) (ne_of_gt hVm_pos)] at hlog_le
  linarith

private lemma abs_mul_le_sq {x y V : ℤ} (hx : |x| ≤ V) (hy : |y| ≤ V) :
    |x * y| ≤ V ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

private lemma abs_B_P2_Z_le (v : Fin 4 → ℤ) (i j : Fin 4) :
    |B_P2_Z i j v| ≤ 4368 * (vecMax v : ℤ) ^ 2 := by
  set V : ℤ := (vecMax v : ℤ)
  have h0 : |v 0| ≤ V := abs_le_vecMax v 0
  have h1 : |v 1| ≤ V := abs_le_vecMax v 1
  have h2 : |v 2| ≤ V := abs_le_vecMax v 2
  have h3 : |v 3| ≤ V := abs_le_vecMax v 3
  have hV : 0 ≤ V := Nat.cast_nonneg _
  have h00 : |v 0 ^ 2| ≤ V ^ 2 := by simpa [sq] using abs_mul_le_sq h0 h0
  have h01 : |v 0 * v 1| ≤ V ^ 2 := abs_mul_le_sq h0 h1
  have h02 : |v 0 * v 2| ≤ V ^ 2 := abs_mul_le_sq h0 h2
  have h03 : |v 0 * v 3| ≤ V ^ 2 := abs_mul_le_sq h0 h3
  have h11 : |v 1 ^ 2| ≤ V ^ 2 := by simpa [sq] using abs_mul_le_sq h1 h1
  have h12 : |v 1 * v 2| ≤ V ^ 2 := abs_mul_le_sq h1 h2
  have h13 : |v 1 * v 3| ≤ V ^ 2 := abs_mul_le_sq h1 h3
  have h22 : |v 2 ^ 2| ≤ V ^ 2 := by simpa [sq] using abs_mul_le_sq h2 h2
  have h23 : |v 2 * v 3| ≤ V ^ 2 := abs_mul_le_sq h2 h3
  have h33 : |v 3 ^ 2| ≤ V ^ 2 := by simpa [sq] using abs_mul_le_sq h3 h3
  have hV2 : 0 ≤ V ^ 2 := sq_nonneg V
  fin_cases i <;> fin_cases j <;>
    (unfold B_P2_Z; rw [abs_le]; constructor <;>
      linarith [abs_le.mp h00, abs_le.mp h01, abs_le.mp h02, abs_le.mp h03,
        abs_le.mp h11, abs_le.mp h12, abs_le.mp h13, abs_le.mp h22, abs_le.mp h23, abs_le.mp h33])

/-- Elementary divisor bound: for two primitive integer vectors `vp, vm`, any integer dividing
    every symmetric entry `vp i * vm j + vp j * vm i` must divide `2`. -/
private lemma dvd_two_of_dvd_sym_entries {vp vm : Fin 4 → ℤ}
    (hvp : vecGcd vp = 1) (hvm : vecGcd vm = 1) {d : ℕ}
    (hd : ∀ i j : Fin 4, (d : ℤ) ∣ vp i * vm j + vp j * vm i) :
    d ∣ 2 := by
  have hd_pos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hvp_ne : ∃ i, vp i ≠ 0 := by
      by_contra hall; push Not at hall; have := (vecGcd_eq_zero_iff vp).mpr hall; omega
    have hvm_ne : ∃ j, vm j ≠ 0 := by
      by_contra hall; push Not at hall; have := (vecGcd_eq_zero_iff vm).mpr hall; omega
    obtain ⟨i, hi⟩ := hvp_ne
    obtain ⟨j, hj⟩ := hvm_ne
    have hdiag_i := hd i i
    have hdiag_j := hd j j
    have hij := hd i j
    rw [h0, Nat.cast_zero, zero_dvd_iff] at hdiag_i hdiag_j hij
    have hvm_i : vm i = 0 := (mul_eq_zero.mp (by linarith : vp i * vm i = 0)).resolve_left hi
    have hvp_j : vp j = 0 := (mul_eq_zero.mp (by linarith : vp j * vm j = 0)).resolve_right hj
    rw [hvm_i, hvp_j, mul_zero, add_zero] at hij
    exact mul_ne_zero hi hj hij
  have hno_odd : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → ¬ (p ∣ d) := by
    intro p hp hp2 hpd
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hvp_ex : ∃ i : Fin 4, ¬ ((p : ℤ) ∣ vp i) := by
      by_contra hall; push Not at hall
      have h1 : p ∣ vecGcd vp := by simpa using dvd_vecGcd_of_int hall
      rw [hvp] at h1
      exact hp.not_dvd_one h1
    have hvm_ex : ∃ j : Fin 4, ¬ ((p : ℤ) ∣ vm j) := by
      by_contra hall; push Not at hall
      have h1 : p ∣ vecGcd vm := by simpa using dvd_vecGcd_of_int hall
      rw [hvm] at h1
      exact hp.not_dvd_one h1
    obtain ⟨i, hi⟩ := hvp_ex
    obtain ⟨j, hj⟩ := hvm_ex
    have hp_not_2 : ¬ ((p : ℤ) ∣ 2) := by
      intro h2
      have h2' : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2')
    have hdi : (p : ℤ) ∣ 2 * (vp i * vm i) := by
      have h := dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (hd i i)
      convert h using 1; ring
    have hvm_i : (p : ℤ) ∣ vm i := by
      rcases hp_int.dvd_or_dvd hdi with h2 | hm
      · exact absurd h2 hp_not_2
      · exact (hp_int.dvd_or_dvd hm).resolve_left hi
    have hdj : (p : ℤ) ∣ 2 * (vp j * vm j) := by
      have h := dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (hd j j)
      convert h using 1; ring
    have hvp_j : (p : ℤ) ∣ vp j := by
      rcases hp_int.dvd_or_dvd hdj with h2 | hm
      · exact absurd h2 hp_not_2
      · exact (hp_int.dvd_or_dvd hm).resolve_right hj
    have hij : (p : ℤ) ∣ vp i * vm j + vp j * vm i :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (hd i j)
    have hprod : (p : ℤ) ∣ vp i * vm j := by
      have h2 : (p : ℤ) ∣ vp j * vm i := dvd_mul_of_dvd_left hvp_j (vm i)
      have := dvd_sub hij h2
      simpa using this
    rcases hp_int.dvd_or_dvd hprod with h1 | h2
    · exact hi h1
    · exact hj h2
  have hno_four : ¬ (4 ∣ d) := by
    intro h4
    have h2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
    have hvp_ex : ∃ i : Fin 4, ¬ ((2 : ℤ) ∣ vp i) := by
      by_contra hall; push Not at hall
      have h1 : 2 ∣ vecGcd vp := by simpa using dvd_vecGcd_of_int hall
      rw [hvp] at h1
      exact Nat.prime_two.not_dvd_one h1
    have hvm_ex : ∃ j : Fin 4, ¬ ((2 : ℤ) ∣ vm j) := by
      by_contra hall; push Not at hall
      have h1 : 2 ∣ vecGcd vm := by simpa using dvd_vecGcd_of_int hall
      rw [hvm] at h1
      exact Nat.prime_two.not_dvd_one h1
    obtain ⟨i, hi⟩ := hvp_ex
    obtain ⟨j, hj⟩ := hvm_ex
    have hdi : (2 : ℤ) ∣ vp i * vm i := by
      have h := dvd_trans (Int.natCast_dvd_natCast.mpr h4) (hd i i)
      have h' : (2 : ℤ) * 2 ∣ (2 : ℤ) * (vp i * vm i) := by
        have h4eq : ((4 : ℕ) : ℤ) = 2 * 2 := by norm_num
        have hsum : vp i * vm i + vp i * vm i = 2 * (vp i * vm i) := by ring
        rwa [h4eq, hsum] at h
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h'
    have hvm_i : (2 : ℤ) ∣ vm i := (h2.dvd_or_dvd hdi).resolve_left hi
    have hdj : (2 : ℤ) ∣ vp j * vm j := by
      have h := dvd_trans (Int.natCast_dvd_natCast.mpr h4) (hd j j)
      have h' : (2 : ℤ) * 2 ∣ (2 : ℤ) * (vp j * vm j) := by
        have h4eq : ((4 : ℕ) : ℤ) = 2 * 2 := by norm_num
        have hsum : vp j * vm j + vp j * vm j = 2 * (vp j * vm j) := by ring
        rwa [h4eq, hsum] at h
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h'
    have hvp_j : (2 : ℤ) ∣ vp j := (h2.dvd_or_dvd hdj).resolve_right hj
    have hij : (2 : ℤ) ∣ vp i * vm j + vp j * vm i :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans (by decide : 2 ∣ 4) h4)) (hd i j)
    have hprod : (2 : ℤ) ∣ vp i * vm j := by
      have := dvd_sub hij (dvd_mul_of_dvd_left hvp_j (vm i))
      simpa using this
    rcases h2.dvd_or_dvd hprod with h1 | h2'
    · exact hi h1
    · exact hj h2'
  by_cases hd1 : d = 1
  · rw [hd1]; exact one_dvd 2
  · by_cases hd2 : d = 2
    · rw [hd2]
    · exfalso
      have hd_ge3 : 3 ≤ d := by omega
      by_cases h2d : 2 ∣ d
      · obtain ⟨q, hq⟩ := h2d
        have hq_ge2 : 2 ≤ q := by omega
        obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
        by_cases hp2 : p = 2
        · subst hp2
          apply hno_four
          obtain ⟨r, hr⟩ := hpq
          exact ⟨r, by omega⟩
        · exact hno_odd p hp hp2 (dvd_trans hpq ⟨2, by omega⟩)
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
        have hp2 : p ≠ 2 := fun h => h2d (h ▸ hpd)
        exact hno_odd p hp hp2 hpd

/-- Projective height parallelogram upper bound for translation by `P2 = [(2, 8) - ∞]`. -/
theorem projHeight_biquad_P2 :
    ∃ C_P2 : ℝ, ∀ k kp km : Fin 4 → ℚ,
      (∃ i, k i ≠ 0) → (∃ i, kp i ≠ 0) → (∃ i, km i ≠ 0) →
      (∃ lam : ℚ, lam ≠ 0 ∧ ∀ i j : Fin 4, kp i * km j + kp j * km i = lam * B_P2 i j k) →
      projHeight kp + projHeight km ≤ 2 * projHeight k + C_P2 := by
  refine ⟨Real.log 13104, ?_⟩
  intro k kp km hk hkp hkm ⟨lam, hlam, hbiq⟩
  obtain ⟨mk, hmk, hpk⟩ := primIntVec_prop hk
  obtain ⟨mp, hmp, hpp⟩ := primIntVec_prop hkp
  obtain ⟨mm, hmm, hpm⟩ := primIntVec_prop hkm
  set vk := primIntVec k
  set vp := primIntVec kp
  set vm := primIntVec km
  have hvk_gcd : vecGcd vk = 1 := primIntVec_gcd_eq_one hk
  have hvp_gcd : vecGcd vp = 1 := primIntVec_gcd_eq_one hkp
  have hvm_gcd : vecGcd vm = 1 := primIntVec_gcd_eq_one hkm
  let mu : ℚ := mp * mm * lam / (mk ^ 2)
  have hmu_ne : mu ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hmp hmm) hlam) (pow_ne_zero 2 hmk)
  have hrel_q : ∀ i j : Fin 4,
      ((vp i * vm j + vp j * vm i : ℤ) : ℚ) = mu * (B_P2_Z i j vk : ℚ) := by
    intro i j
    rw [← B_P2_intCast vk i j]
    have hBk : B_P2 i j (fun idx => (vk idx : ℚ)) = mk ^ 2 * B_P2 i j k := by
      have hf : (fun idx => (vk idx : ℚ)) = fun idx => mk * k idx := funext hpk
      rw [hf, B_P2_scale]
    rw [hBk]
    push_cast
    rw [hpp i, hpp j, hpm i, hpm j]
    have hbi := hbiq i j
    dsimp only [mu]
    have hmk2 : mk ^ 2 ≠ 0 := pow_ne_zero 2 hmk
    calc mp * kp i * (mm * km j) + mp * kp j * (mm * km i)
        = mp * mm * (kp i * km j + kp j * km i) := by ring
      _ = mp * mm * (lam * B_P2 i j k) := by rw [hbi]
      _ = mp * mm * lam / mk ^ 2 * (mk ^ 2 * B_P2 i j k) := by field_simp
  have hint : ∀ i j : Fin 4,
      (mu.den : ℤ) * (vp i * vm j + vp j * vm i) = mu.num * B_P2_Z i j vk := by
    intro i j
    have h1 := hrel_q i j
    rw [← Rat.num_div_den mu] at h1
    have hden_q : (mu.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr mu.den_nz
    have h2 : (mu.den : ℚ) * ((vp i * vm j + vp j * vm i : ℤ) : ℚ) =
        (mu.num : ℚ) * (B_P2_Z i j vk : ℚ) := by
      rw [h1]; field_simp
    exact_mod_cast h2
  have hnum_dvd : ∀ i j : Fin 4, (mu.num.natAbs : ℤ) ∣ vp i * vm j + vp j * vm i := by
    intro i j
    have h1 : mu.num.natAbs ∣ mu.den * (vp i * vm j + vp j * vm i).natAbs := by
      have h2 := congrArg Int.natAbs (hint i j)
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h2
      exact ⟨(B_P2_Z i j vk).natAbs, h2⟩
    exact Int.natCast_dvd.mpr (mu.reduced.dvd_of_dvd_mul_left h1)
  have hnum_dvd_2 : mu.num.natAbs ∣ 2 :=
    dvd_two_of_dvd_sym_entries hvp_gcd hvm_gcd hnum_dvd
  have hnum_le_2 : |mu.num| ≤ 2 := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (Nat.le_of_dvd (by norm_num) hnum_dvd_2)
  have hden_ge_1 : (1 : ℤ) ≤ (mu.den : ℤ) := Int.ofNat_le.mpr mu.pos
  set Vk : ℤ := (vecMax vk : ℤ)
  have hVk_nonneg : 0 ≤ Vk := Nat.cast_nonneg _
  set Smax : ℤ := 8736 * Vk ^ 2
  have hS_le : ∀ i j : Fin 4, |vp i * vm j + vp j * vm i| ≤ Smax := by
    intro i j
    have h1 : (mu.den : ℤ) * |vp i * vm j + vp j * vm i| = |mu.num| * |B_P2_Z i j vk| := by
      have h := congrArg abs (hint i j)
      simpa [abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ mu.den)] using h
    have hB : |B_P2_Z i j vk| ≤ 4368 * Vk ^ 2 := abs_B_P2_Z_le vk i j
    have hmul_le : |mu.num| * |B_P2_Z i j vk| ≤ 2 * (4368 * Vk ^ 2) :=
      mul_le_mul hnum_le_2 hB (abs_nonneg _) (by norm_num)
    have hden_mul : |vp i * vm j + vp j * vm i| ≤ (mu.den : ℤ) * |vp i * vm j + vp j * vm i| := by
      nlinarith [abs_nonneg (vp i * vm j + vp j * vm i)]
    dsimp only [Smax]
    linarith
  obtain ⟨i0, hi0⟩ := exists_natAbs_eq_vecMax vp
  obtain ⟨j0, hj0⟩ := exists_natAbs_eq_vecMax vm
  set X : ℤ := vp i0 * vm j0
  set Y : ℤ := vp j0 * vm i0
  have hX_abs : |X| = (vecMax vp : ℤ) * (vecMax vm : ℤ) := by
    dsimp only [X]
    rw [abs_mul, ← Int.natCast_natAbs, ← Int.natCast_natAbs, hi0, hj0]
  have hXY_sq : (X - Y) ^ 2 =
      (vp i0 * vm j0 + vp j0 * vm i0) ^ 2 -
      (vp i0 * vm i0 + vp i0 * vm i0) * (vp j0 * vm j0 + vp j0 * vm j0) := by
    dsimp only [X, Y]; ring
  have hS1 := hS_le i0 j0
  have hS2 := hS_le i0 i0
  have hS3 := hS_le j0 j0
  have hSmax_nonneg : 0 ≤ Smax := by dsimp only [Smax]; positivity
  have hsq_le : (X - Y) ^ 2 ≤ (2 * Smax) ^ 2 := by
    rw [hXY_sq]
    have ha : (vp i0 * vm j0 + vp j0 * vm i0) ^ 2 ≤ Smax ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hS1 2
    have hb : -(Smax ^ 2) ≤ (vp i0 * vm i0 + vp i0 * vm i0) * (vp j0 * vm j0 + vp j0 * vm j0) := by
      have hprod : |(vp i0 * vm i0 + vp i0 * vm i0) * (vp j0 * vm j0 + vp j0 * vm j0)| ≤ Smax ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hS2 hS3 (abs_nonneg _) hSmax_nonneg
      exact (abs_le.mp hprod).1
    nlinarith
  have hdiff_le : |X - Y| ≤ 2 * Smax := by
    have h := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg (by linarith : 0 ≤ 2 * Smax)] at h
  have h2X_le : 2 * |X| ≤ 3 * Smax := by
    have htri : |2 * X| = |(X + Y) + (X - Y)| := by congr 1; ring
    have hle : |2 * X| ≤ |X + Y| + |X - Y| := by rw [htri]; exact abs_add_le _ _
    have h2 : |2 * X| = 2 * |X| := by rw [abs_mul]; norm_num
    rw [h2] at hle
    have hsum : |X + Y| ≤ Smax := hS1
    linarith
  have hprod_le : (vecMax vp : ℝ) * (vecMax vm : ℝ) ≤ 13104 * (vecMax vk : ℝ) ^ 2 := by
    have hz : 2 * ((vecMax vp : ℤ) * (vecMax vm : ℤ)) ≤ 3 * (8736 * Vk ^ 2) := by
      rw [← hX_abs]; exact h2X_le
    have hz' : (vecMax vp : ℤ) * (vecMax vm : ℤ) ≤ 13104 * (vecMax vk : ℤ) ^ 2 := by
      dsimp only [Vk] at hz; omega
    exact_mod_cast hz'
  have hvp_pos : (0 : ℝ) < (vecMax vp : ℝ) := by
    have hne : ∃ i, vp i ≠ 0 := by
      by_contra hall; push Not at hall; have := (vecGcd_eq_zero_iff vp).mpr hall; omega
    exact_mod_cast vecMax_pos_of_ne_zero hne
  have hvm_pos : (0 : ℝ) < (vecMax vm : ℝ) := by
    have hne : ∃ i, vm i ≠ 0 := by
      by_contra hall; push Not at hall; have := (vecGcd_eq_zero_iff vm).mpr hall; omega
    exact_mod_cast vecMax_pos_of_ne_zero hne
  have hvk_pos : (0 : ℝ) < (vecMax vk : ℝ) := by
    have hne : ∃ i, vk i ≠ 0 := by
      by_contra hall; push Not at hall; have := (vecGcd_eq_zero_iff vk).mpr hall; omega
    exact_mod_cast vecMax_pos_of_ne_zero hne
  rw [projHeight_eq_log_vecMax_of_ne_zero hkp, projHeight_eq_log_vecMax_of_ne_zero hkm,
    projHeight_eq_log_vecMax_of_ne_zero hk]
  have hlog := Real.log_le_log (mul_pos hvp_pos hvm_pos) hprod_le
  rw [Real.log_mul (ne_of_gt hvp_pos) (ne_of_gt hvm_pos),
    Real.log_mul (by norm_num) (ne_of_gt (pow_pos hvk_pos 2)),
    Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma vecGcd_pow_eight_eq_one {v : Fin 4 → ℤ} (hv : vecGcd v = 1) :
    vecGcd (fun i => v i ^ 8) = 1 := by
  by_contra hne
  have hpos : 0 < vecGcd (fun i => v i ^ 8) := by
    apply vecGcd_pos_of_ne_zero
    have hv_ne : ∃ i, v i ≠ 0 := by
      by_contra hall; push Not at hall; have := (vecGcd_eq_zero_iff v).mpr hall; omega
    obtain ⟨i, hi⟩ := hv_ne
    exact ⟨i, pow_ne_zero 8 hi⟩
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hp_dvd : ∀ i : Fin 4, p ∣ (v i).natAbs := by
    intro i
    have h1 : p ∣ (v i ^ 8).natAbs := dvd_trans hpd (vecGcd_dvd_natAbs (fun j => v j ^ 8) i)
    rw [Int.natAbs_pow] at h1
    exact hp.dvd_of_dvd_pow h1
  have h1 : p ∣ vecGcd v := dvd_vecGcd hp_dvd
  rw [hv] at h1
  exact hp.not_dvd_one h1

/-- Degree-4 projective height lower bound under the Kummer duplication map delta. -/
theorem projHeight_double_ge :
    ∃ C₂ : ℝ, ∀ k : Fin 4 → ℚ, (∃ i, k i ≠ 0) → KHom k = 0 →
      (∃ j, delta j k ≠ 0) ∧ 4 * projHeight k - C₂ ≤ projHeight (fun j => delta j k) := by
  -- Constants: M0 = 46170898432 = lcm(M0, M1, M2, M3), M_min = 172, L1_max = 21503636620.
  -- C₂ = log (L1_max * M0 / M_min) = log (21503636620 * 46170898432 / 172).
  let C_num : ℝ := (21503636620 : ℝ) * (46170898432 : ℝ) / (172 : ℝ)
  refine ⟨Real.log C_num, ?_⟩
  intro k hk hK
  obtain ⟨lam, hlam, hprop⟩ := primIntVec_prop hk
  set v := primIntVec k
  have hv_gcd : vecGcd v = 1 := primIntVec_gcd_eq_one hk
  have hv_ne : ∃ i : Fin 4, v i ≠ 0 := by
    by_contra hall; push Not at hall
    have := (vecGcd_eq_zero_iff v).mpr hall; omega
  have hKv_q : KHom (fun i => (v i : ℚ)) = 0 := by
    have hf : (fun i => (v i : ℚ)) = fun i => lam * k i := funext hprop
    rw [hf, KHom_scale, hK, mul_zero]
  have hKv : KHomZ (v 0) (v 1) (v 2) (v 3) = 0 := by
    rw [KHom_intCast] at hKv_q
    exact Int.cast_eq_zero.mp hKv_q
  set w : Fin 4 → ℤ := fun j => deltaZ j v
  have hv_eq : v = vec4 (v 0) (v 1) (v 2) (v 3) := by
    ext j; fin_cases j <;> rfl
  have hce0 : (46170898432 : ℤ) * v 0 ^ 8 =
      certA_0_0 (v 0) (v 1) (v 2) (v 3) * w 0 + certA_0_1 (v 0) (v 1) (v 2) (v 3) * w 1 +
      certA_0_2 (v 0) (v 1) (v 2) (v 3) * w 2 + certA_0_3 (v 0) (v 1) (v 2) (v 3) * w 3 := by
    have h := cert_eq_0 (v 0) (v 1) (v 2) (v 3)
    rw [hKv, mul_zero, add_zero] at h
    simpa only [w, ← hv_eq] using h
  have hce1 : (11272192 : ℤ) * v 1 ^ 8 =
      certA_1_0 (v 0) (v 1) (v 2) (v 3) * w 0 + certA_1_1 (v 0) (v 1) (v 2) (v 3) * w 1 +
      certA_1_2 (v 0) (v 1) (v 2) (v 3) * w 2 + certA_1_3 (v 0) (v 1) (v 2) (v 3) * w 3 := by
    have h := cert_eq_1 (v 0) (v 1) (v 2) (v 3)
    rw [hKv, mul_zero, add_zero] at h
    simpa only [w, ← hv_eq] using h
  have hce2 : (704512 : ℤ) * v 2 ^ 8 =
      certA_2_0 (v 0) (v 1) (v 2) (v 3) * w 0 + certA_2_1 (v 0) (v 1) (v 2) (v 3) * w 1 +
      certA_2_2 (v 0) (v 1) (v 2) (v 3) * w 2 + certA_2_3 (v 0) (v 1) (v 2) (v 3) * w 3 := by
    have h := cert_eq_2 (v 0) (v 1) (v 2) (v 3)
    rw [hKv, mul_zero, add_zero] at h
    simpa only [w, ← hv_eq] using h
  have hce3 : (172 : ℤ) * v 3 ^ 8 =
      certA_3_0 (v 0) (v 1) (v 2) (v 3) * w 0 + certA_3_1 (v 0) (v 1) (v 2) (v 3) * w 1 +
      certA_3_2 (v 0) (v 1) (v 2) (v 3) * w 2 + certA_3_3 (v 0) (v 1) (v 2) (v 3) * w 3 := by
    have h := cert_eq_3 (v 0) (v 1) (v 2) (v 3)
    rw [hKv, mul_zero, add_zero] at h
    simpa only [w, ← hv_eq] using h
  -- Step 1: w is nonzero (hence delta k is nonzero).
  have hw_ne : ∃ j : Fin 4, w j ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨i, hi⟩ := hv_ne
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
    fin_cases i
    · rw [h0, h1, h2, h3] at hce0; simp only [mul_zero, add_zero] at hce0
      exact pow_ne_zero 8 hi ((mul_eq_zero.mp hce0).resolve_left (by norm_num))
    · rw [h0, h1, h2, h3] at hce1; simp only [mul_zero, add_zero] at hce1
      exact pow_ne_zero 8 hi ((mul_eq_zero.mp hce1).resolve_left (by norm_num))
    · rw [h0, h1, h2, h3] at hce2; simp only [mul_zero, add_zero] at hce2
      exact pow_ne_zero 8 hi ((mul_eq_zero.mp hce2).resolve_left (by norm_num))
    · rw [h0, h1, h2, h3] at hce3; simp only [mul_zero, add_zero] at hce3
      exact pow_ne_zero 8 hi ((mul_eq_zero.mp hce3).resolve_left (by norm_num))
  have hw_scale : (fun j => (w j : ℚ)) = fun j => lam ^ 4 * delta j k := by
    ext j
    dsimp only [w]
    rw [← delta_intCast v j, ← delta_scale lam k j]
    congr 1; ext i; exact hprop i
  have hdk_ne : ∃ j : Fin 4, delta j k ≠ 0 := by
    obtain ⟨j, hj⟩ := hw_ne
    refine ⟨j, ?_⟩
    intro h0
    have := congrFun hw_scale j
    rw [h0, mul_zero] at this
    exact hj (Int.cast_eq_zero.mp this)
  refine ⟨hdk_ne, ?_⟩
  -- Step 2: vecGcd w ∣ 46170898432, hence vecGcd w ≤ 46170898432.
  set g := vecGcd w
  have hg_dvd_i : ∀ i : Fin 4, (g : ℤ) ∣ (46170898432 : ℤ) * v i ^ 8 := by
    have hd0 : (g : ℤ) ∣ w 0 := vecGcd_dvd w 0
    have hd1 : (g : ℤ) ∣ w 1 := vecGcd_dvd w 1
    have hd2 : (g : ℤ) ∣ w 2 := vecGcd_dvd w 2
    have hd3 : (g : ℤ) ∣ w 3 := vecGcd_dvd w 3
    intro i
    match i with
    | 0 =>
      rw [hce0]
      exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd1 _))
        (dvd_mul_of_dvd_right hd2 _)) (dvd_mul_of_dvd_right hd3 _)
    | 1 =>
      have hmul : (46170898432 : ℤ) * v 1 ^ 8 = 4096 * ((11272192 : ℤ) * v 1 ^ 8) := by ring
      rw [hmul, hce1]
      exact dvd_mul_of_dvd_right
        (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd1 _))
          (dvd_mul_of_dvd_right hd2 _)) (dvd_mul_of_dvd_right hd3 _)) _
    | 2 =>
      have hmul : (46170898432 : ℤ) * v 2 ^ 8 = 65536 * ((704512 : ℤ) * v 2 ^ 8) := by ring
      rw [hmul, hce2]
      exact dvd_mul_of_dvd_right
        (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd1 _))
          (dvd_mul_of_dvd_right hd2 _)) (dvd_mul_of_dvd_right hd3 _)) _
    | 3 =>
      have hmul : (46170898432 : ℤ) * v 3 ^ 8 = 268435456 * ((172 : ℤ) * v 3 ^ 8) := by ring
      rw [hmul, hce3]
      exact dvd_mul_of_dvd_right
        (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd1 _))
          (dvd_mul_of_dvd_right hd2 _)) (dvd_mul_of_dvd_right hd3 _)) _
  have hg_dvd_M : g ∣ 46170898432 := by
    have hnat : ∀ i : Fin 4, g ∣ 46170898432 * (v i ^ 8).natAbs := by
      intro i
      have h1 := Int.natAbs_dvd_natAbs.mpr (hg_dvd_i i)
      simpa [Int.natAbs_mul] using h1
    have hgcd_mul : g ∣ Nat.gcd (Nat.gcd (46170898432 * (v 0 ^ 8).natAbs) (46170898432 * (v 1 ^ 8).natAbs))
        (Nat.gcd (46170898432 * (v 2 ^ 8).natAbs) (46170898432 * (v 3 ^ 8).natAbs)) :=
      Nat.dvd_gcd (Nat.dvd_gcd (hnat 0) (hnat 1)) (Nat.dvd_gcd (hnat 2) (hnat 3))
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left] at hgcd_mul
    change g ∣ 46170898432 * vecGcd (fun i => v i ^ 8) at hgcd_mul
    rwa [vecGcd_pow_eight_eq_one hv_gcd, mul_one] at hgcd_mul
  have hg_le : (g : ℝ) ≤ 46170898432 := by
    exact_mod_cast Nat.le_of_dvd (by norm_num) hg_dvd_M
  -- Step 3: 172 * V^4 ≤ 21503636620 * W where V = vecMax v, W = vecMax w.
  set V : ℤ := (vecMax v : ℤ)
  set W : ℤ := (vecMax w : ℤ)
  have hV_nonneg : 0 ≤ V := Nat.cast_nonneg _
  have hW_nonneg : 0 ≤ W := Nat.cast_nonneg _
  have hv0 : |v 0| ≤ V := abs_le_vecMax v 0
  have hv1 : |v 1| ≤ V := abs_le_vecMax v 1
  have hv2 : |v 2| ≤ V := abs_le_vecMax v 2
  have hv3 : |v 3| ≤ V := abs_le_vecMax v 3
  have hw0 : |w 0| ≤ W := abs_le_vecMax w 0
  have hw1 : |w 1| ≤ W := abs_le_vecMax w 1
  have hw2 : |w 2| ≤ W := abs_le_vecMax w 2
  have hw3 : |w 3| ≤ W := abs_le_vecMax w 3
  have hsum_bound : ∀ (A0 A1 A2 A3 c0 c1 c2 c3 : ℤ),
      |A0| ≤ c0 * V ^ 4 → |A1| ≤ c1 * V ^ 4 → |A2| ≤ c2 * V ^ 4 → |A3| ≤ c3 * V ^ 4 →
      |A0 * w 0 + A1 * w 1 + A2 * w 2 + A3 * w 3| ≤ (c0 + c1 + c2 + c3) * V ^ 4 * W := by
    intro A0 A1 A2 A3 c0 c1 c2 c3 h0 h1 h2 h3
    have hm0 : |A0 * w 0| ≤ c0 * V ^ 4 * W := by
      rw [abs_mul]; exact mul_le_mul h0 hw0 (abs_nonneg _) (le_trans (abs_nonneg _) h0)
    have hm1 : |A1 * w 1| ≤ c1 * V ^ 4 * W := by
      rw [abs_mul]; exact mul_le_mul h1 hw1 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
    have hm2 : |A2 * w 2| ≤ c2 * V ^ 4 * W := by
      rw [abs_mul]; exact mul_le_mul h2 hw2 (abs_nonneg _) (le_trans (abs_nonneg _) h2)
    have hm3 : |A3 * w 3| ≤ c3 * V ^ 4 * W := by
      rw [abs_mul]; exact mul_le_mul h3 hw3 (abs_nonneg _) (le_trans (abs_nonneg _) h3)
    have ht1 := (abs_add_le (A0 * w 0 + A1 * w 1 + A2 * w 2) (A3 * w 3))
    have ht2 := (abs_add_le (A0 * w 0 + A1 * w 1) (A2 * w 2))
    have ht3 := (abs_add_le (A0 * w 0) (A1 * w 1))
    linarith
  obtain ⟨i0, hi0⟩ := exists_natAbs_eq_vecMax v
  have hV_eq_abs : |v i0| = V := by
    dsimp only [V]; rw [← Int.natCast_natAbs, hi0]
  have hV8_le : 172 * V ^ 8 ≤ 21503636620 * V ^ 4 * W := by
    have hV8 : |v i0 ^ 8| = V ^ 8 := by rw [abs_pow, hV_eq_abs]
    have hV4W_nonneg : 0 ≤ V ^ 4 * W := mul_nonneg (pow_nonneg hV_nonneg 4) hW_nonneg
    have hV8_nonneg : 0 ≤ V ^ 8 := pow_nonneg hV_nonneg 8
    match i0 with
    | 0 =>
      have hbd := hsum_bound _ _ _ _ _ _ _ _
        (abs_certA_0_0_le hV_nonneg hv0 hv1 hv2 hv3)
        (abs_certA_0_1_le hV_nonneg hv0 hv1 hv2 hv3)
        (abs_certA_0_2_le hV_nonneg hv0 hv1 hv2 hv3)
        (abs_certA_0_3_le hV_nonneg hv0 hv1 hv2 hv3)
      rw [← hce0, abs_mul, hV8] at hbd
      have h46 : |(46170898432 : ℤ)| = 46170898432 := by norm_num
      rw [h46] at hbd
      linarith only [hbd, hV8_nonneg, hV4W_nonneg]
    | 1 =>
      have hbd := hsum_bound _ _ _ _ _ _ _ _
        (abs_certA_1_0_le hV_nonneg hv0 hv1 hv2 hv3)
        (abs_certA_1_1_le hV_nonneg hv0 hv1 hv2 hv3)
        (abs_certA_1_2_le hV_nonneg hv0 hv1 hv2 hv3)
        (abs_certA_1_3_le hV_nonneg hv0 hv1 hv2 hv3)
      rw [← hce1, abs_mul, hV8] at hbd
      have h11 : |(11272192 : ℤ)| = 11272192 := by norm_num
      rw [h11] at hbd
      linarith only [hbd, hV8_nonneg, hV4W_nonneg]
    | 2 =>
      have hbd := hsum_bound _ _ _ _ _ _ _ _
        (abs_certA_2_0_le hV_nonneg hv0 hv1 hv2 hv3)
        (abs_certA_2_1_le hV_nonneg hv0 hv1 hv2 hv3)
        (abs_certA_2_2_le hV_nonneg hv0 hv1 hv2 hv3)
        (abs_certA_2_3_le hV_nonneg hv0 hv1 hv2 hv3)
      rw [← hce2, abs_mul, hV8] at hbd
      have h70 : |(704512 : ℤ)| = 704512 := by norm_num
      rw [h70] at hbd
      linarith only [hbd, hV8_nonneg, hV4W_nonneg]
    | 3 =>
      have hbd := hsum_bound _ _ _ _ _ _ _ _
        (abs_certA_3_0_le hV_nonneg hv0 hv1 hv2 hv3)
        (abs_certA_3_1_le hV_nonneg hv0 hv1 hv2 hv3)
        (abs_certA_3_2_le hV_nonneg hv0 hv1 hv2 hv3)
        (abs_certA_3_3_le hV_nonneg hv0 hv1 hv2 hv3)
      rw [← hce3, abs_mul, hV8] at hbd
      have h172 : |(172 : ℤ)| = 172 := by norm_num
      rw [h172] at hbd
      linarith only [hbd, hV8_nonneg, hV4W_nonneg]
  have hV_pos : 0 < V := by dsimp only [V]; exact_mod_cast vecMax_pos_of_ne_zero hv_ne
  have hV4_pos : 0 < V ^ 4 := pow_pos hV_pos 4
  have hV4_le_W : 172 * V ^ 4 ≤ 21503636620 * W := by
    have hfac : V ^ 4 * (172 * V ^ 4) ≤ V ^ 4 * (21503636620 * W) := by
      calc V ^ 4 * (172 * V ^ 4) = 172 * V ^ 8 := by ring
        _ ≤ 21503636620 * V ^ 4 * W := hV8_le
        _ = V ^ 4 * (21503636620 * W) := by ring
    exact le_of_mul_le_mul_left hfac hV4_pos
  -- Step 4: Take Real.log!
  have hdelta_eq : projHeight (fun j => delta j k) = projHeight (fun j => (w j : ℚ)) := by
    rw [hw_scale, projHeight_scale (pow_ne_zero 4 hlam)]
  rw [hdelta_eq, projHeight_of_intVec hw_ne, projHeight_eq_log_vecMax_of_ne_zero hk]
  have hg_pos_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast vecGcd_pos_of_ne_zero hw_ne
  have hV_pos_r : (0 : ℝ) < (vecMax v : ℝ) := by exact_mod_cast vecMax_pos_of_ne_zero hv_ne
  have hW_pos_r : (0 : ℝ) < (vecMax w : ℝ) := by exact_mod_cast vecMax_pos_of_ne_zero hw_ne
  have hC_pos : 0 < C_num := by dsimp only [C_num]; positivity
  have hV4_le_r : (172 : ℝ) * (vecMax v : ℝ) ^ 4 ≤ (21503636620 : ℝ) * (vecMax w : ℝ) := by
    dsimp only [V, W] at hV4_le_W
    exact_mod_cast hV4_le_W
  have hratio : (vecMax v : ℝ) ^ 4 / C_num ≤ (vecMax w : ℝ) / (g : ℝ) := by
    rw [div_le_div_iff₀ hC_pos hg_pos_r]
    dsimp only [C_num]
    have h1 : (vecMax v : ℝ) ^ 4 * (g : ℝ) ≤ (vecMax v : ℝ) ^ 4 * 46170898432 :=
      mul_le_mul_of_nonneg_left hg_le (pow_nonneg (le_of_lt hV_pos_r) 4)
    have h2 : (vecMax v : ℝ) ^ 4 * 46170898432 ≤
        (vecMax w : ℝ) * (21503636620 * 46170898432 / 172) := by
      linarith only [hV4_le_r]
    exact h1.trans h2
  have hlog := Real.log_le_log (div_pos (pow_pos hV_pos_r 4) hC_pos) hratio
  rw [Real.log_div (ne_of_gt (pow_pos hV_pos_r 4)) (ne_of_gt hC_pos), Real.log_pow] at hlog
  push_cast at hlog
  linarith only [hlog]

/-! ## Section 4: `IdealEquiv`-Level Mumford Height Inequalities -/

/-- Negation invariance of `mumfordHeight`: opposite Mumford divisors have equal height. -/
theorem mumfordHeight_neg {m₁ m₂ : Mumford FCurve}
    (h : IdealEquiv (m₁.toIdeal * m₂.toIdeal) ⊤) :
    mumfordHeight m₁ = mumfordHeight m₂ := by
  unfold mumfordHeight
  rw [kummerCoords_neg h]

/-- Duplication height lower bound on `Mumford FCurve`:
    `∃ C₂, ∀ m₁ m₂, IdealEquiv (m₁.toIdeal ^ 2) m₂.toIdeal → 4 * mumfordHeight m₁ - C₂ ≤ mumfordHeight m₂`. -/
theorem mumfordHeight_double_ge :
    ∃ C₂ : ℝ, ∀ m₁ m₂ : Mumford FCurve,
      IdealEquiv (m₁.toIdeal ^ 2) m₂.toIdeal →
      4 * mumfordHeight m₁ - C₂ ≤ mumfordHeight m₂ := by
  obtain ⟨C₂, hC₂⟩ := projHeight_double_ge
  refine ⟨C₂, fun m₁ m₂ h => ?_⟩
  obtain ⟨lam, hlam, hdel⟩ := kummerCoords_double h
  have hfn : (fun j => delta j (kummerCoords m₁)) = fun j => lam * kummerCoords m₂ j := funext hdel
  have hbd := (hC₂ (kummerCoords m₁) (kummerCoords_ne_zero m₁) (KHom_kummerCoords m₁)).2
  rw [hfn, projHeight_scale hlam] at hbd
  exact hbd

/-- `T`-translation height upper bound on `Mumford FCurve`:
    `∃ C_T, ∀ m₁ m₂, IdealEquiv (m₁.toIdeal * T_ideal) m₂.toIdeal → mumfordHeight m₂ ≤ mumfordHeight m₁ + C_T`. -/
theorem mumfordHeight_add_T_le :
    ∃ C_T : ℝ, ∀ m₁ m₂ : Mumford FCurve,
      IdealEquiv (m₁.toIdeal * T_ideal) m₂.toIdeal →
      mumfordHeight m₂ ≤ mumfordHeight m₁ + C_T := by
  obtain ⟨C_T, hC_T⟩ := projHeight_M_T
  refine ⟨C_T, fun m₁ m₂ h => ?_⟩
  obtain ⟨lam, hlam, hMT⟩ := kummerCoords_add_T h
  have hfn : M_T (kummerCoords m₁) = fun j => lam * kummerCoords m₂ j := funext hMT
  have hbd := (hC_T (kummerCoords m₁) (kummerCoords_ne_zero m₁)).2
  rw [hfn, projHeight_scale hlam] at hbd
  exact hbd

/-- `P2`-translation parallelogram height upper bound on `Mumford FCurve`:
    `mumfordHeight mp + mumfordHeight mm ≤ 2 * mumfordHeight m₁ + C_P2`. -/
theorem mumfordHeight_add_P2_le :
    ∃ C_P2 : ℝ, ∀ m₁ mp mm : Mumford FCurve,
      IdealEquiv (m₁.toIdeal * P2_ideal) mp.toIdeal →
      IdealEquiv (m₁.toIdeal * negP2_ideal) mm.toIdeal →
      mumfordHeight mp + mumfordHeight mm ≤ 2 * mumfordHeight m₁ + C_P2 := by
  obtain ⟨C_P2, hC_P2⟩ := projHeight_biquad_P2
  refine ⟨C_P2, fun m₁ mp mm hp hm => ?_⟩
  exact hC_P2 (kummerCoords m₁) (kummerCoords mp) (kummerCoords mm)
    (kummerCoords_ne_zero m₁) (kummerCoords_ne_zero mp) (kummerCoords_ne_zero mm)
    (kummerCoords_add_P2 hp hm)

/-- Single-sided `+P2` translation height upper bound on `Mumford FCurve`. -/
theorem mumfordHeight_add_P2_single_le :
    ∃ C_P2 : ℝ, ∀ m₁ mp mm : Mumford FCurve,
      IdealEquiv (m₁.toIdeal * P2_ideal) mp.toIdeal →
      IdealEquiv (m₁.toIdeal * negP2_ideal) mm.toIdeal →
      mumfordHeight mp ≤ 2 * mumfordHeight m₁ + C_P2 := by
  obtain ⟨C_P2, hC_P2⟩ := mumfordHeight_add_P2_le
  refine ⟨C_P2, fun m₁ mp mm hp hm => ?_⟩
  have h1 := hC_P2 m₁ mp mm hp hm
  have h2 := mumfordHeight_nonneg mm
  linarith

/-- Single-sided `-P2` translation height upper bound on `Mumford FCurve`. -/
theorem mumfordHeight_sub_P2_single_le :
    ∃ C_P2 : ℝ, ∀ m₁ mp mm : Mumford FCurve,
      IdealEquiv (m₁.toIdeal * P2_ideal) mp.toIdeal →
      IdealEquiv (m₁.toIdeal * negP2_ideal) mm.toIdeal →
      mumfordHeight mm ≤ 2 * mumfordHeight m₁ + C_P2 := by
  obtain ⟨C_P2, hC_P2⟩ := mumfordHeight_add_P2_le
  refine ⟨C_P2, fun m₁ mp mm hp hm => ?_⟩
  have h1 := hC_P2 m₁ mp mm hp hm
  have h2 := mumfordHeight_nonneg mp
  linarith

/-- `+(P2 + T)` translation height upper bound on `Mumford FCurve`. -/
theorem mumfordHeight_add_P2T_le :
    ∃ C_P2T : ℝ, ∀ m₁ m_p2 m_m2 m_p2t : Mumford FCurve,
      IdealEquiv (m₁.toIdeal * P2_ideal) m_p2.toIdeal →
      IdealEquiv (m₁.toIdeal * negP2_ideal) m_m2.toIdeal →
      IdealEquiv (m₁.toIdeal * P2T_ideal) m_p2t.toIdeal →
      mumfordHeight m_p2t ≤ 2 * mumfordHeight m₁ + C_P2T := by
  obtain ⟨C_P2, hC_P2⟩ := mumfordHeight_add_P2_single_le
  obtain ⟨C_T, hC_T⟩ := mumfordHeight_add_T_le
  refine ⟨C_P2 + C_T, fun m₁ m_p2 m_m2 m_p2t hp hm hpt => ?_⟩
  have hstep : IdealEquiv (m_p2.toIdeal * T_ideal) m_p2t.toIdeal := by
    have h1 := idealEquiv_mul hp (idealEquiv_refl T_ideal)
    have hassoc : (m₁.toIdeal * P2_ideal) * T_ideal = m₁.toIdeal * P2T_ideal := by
      unfold P2T_ideal; ring
    rw [hassoc] at h1
    exact idealEquiv_trans (idealEquiv_symm h1) hpt
  have h1 := hC_T m_p2 m_p2t hstep
  have h2 := hC_P2 m₁ m_p2 m_m2 hp hm
  linarith

/-- `-(P2 + T)` translation height upper bound on `Mumford FCurve` (since `-T = T`). -/
theorem mumfordHeight_sub_P2T_le :
    ∃ C_P2T : ℝ, ∀ m₁ m_p2 m_m2 m_res : Mumford FCurve,
      IdealEquiv (m₁.toIdeal * P2_ideal) m_p2.toIdeal →
      IdealEquiv (m₁.toIdeal * negP2_ideal) m_m2.toIdeal →
      IdealEquiv (m₁.toIdeal * (negP2_ideal * T_ideal)) m_res.toIdeal →
      mumfordHeight m_res ≤ 2 * mumfordHeight m₁ + C_P2T := by
  obtain ⟨C_P2, hC_P2⟩ := mumfordHeight_sub_P2_single_le
  obtain ⟨C_T, hC_T⟩ := mumfordHeight_add_T_le
  refine ⟨C_P2 + C_T, fun m₁ m_p2 m_m2 m_res hp hm hres => ?_⟩
  have hstep : IdealEquiv (m_m2.toIdeal * T_ideal) m_res.toIdeal := by
    have h1 := idealEquiv_mul hm (idealEquiv_refl T_ideal)
    have hassoc : (m₁.toIdeal * negP2_ideal) * T_ideal = m₁.toIdeal * (negP2_ideal * T_ideal) := by ring
    rw [hassoc] at h1
    exact idealEquiv_trans (idealEquiv_symm h1) hres
  have h1 := hC_T m_m2 m_res hstep
  have h2 := hC_P2 m₁ m_p2 m_m2 hp hm
  linarith

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
