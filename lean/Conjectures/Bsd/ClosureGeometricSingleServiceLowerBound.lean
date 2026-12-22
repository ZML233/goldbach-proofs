import Mathlib

namespace Conjectures.Bsd.ClosureGeometricSingleServiceLowerBoundAux

private lemma hasSum_geom_zero {a : ℝ} (ha : 0 ≤ a) :
    let r : ℝ := a / (a + 1)
    HasSum (fun n : ℕ => (1 - r) * r ^ n) 1 := by
  intro r
  have ha1 : 0 < a + 1 := by linarith
  have hr0 : 0 ≤ r := div_nonneg ha ha1.le
  have hr1 : r < 1 := (div_lt_one ha1).mpr (by linarith)
  have h1r : 1 - r ≠ 0 := by linarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 - r)
  simpa [mul_inv_cancel₀ h1r] using h

private lemma hasSum_geom_one {a : ℝ} (ha : 0 ≤ a) :
    let r : ℝ := a / (a + 1)
    HasSum (fun n : ℕ => ((1 - r) * r ^ n) * (n : ℝ)) a := by
  intro r
  have ha1 : 0 < a + 1 := by linarith
  have hr0 : 0 ≤ r := div_nonneg ha ha1.le
  have hr1 : r < 1 := (div_lt_one ha1).mpr (by linarith)
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hs0 : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have heq : (∑' n : ℕ, (n : ℝ) * r ^ n) = r * (∑' n : ℕ, (n : ℝ) * r ^ n) + r * (1 - r)⁻¹ := by
    conv_lhs => rw [hs1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hterm : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) =
        fun n : ℕ => r * ((n : ℝ) * r ^ n) + r * r ^ n := by
      funext n
      push_cast
      rw [pow_succ]
      ring
    rw [hterm, Summable.tsum_add (hs1.mul_left r) (hs0.summable.mul_left r),
      tsum_mul_left, tsum_mul_left, hs0.tsum_eq]
  have hS1 : (1 - r) * (∑' n : ℕ, (n : ℝ) * r ^ n) = a := by
    have hmul : (1 - r) * (∑' n : ℕ, (n : ℝ) * r ^ n) = r * (1 - r)⁻¹ := by linarith
    rw [hmul]
    dsimp only [r]
    field_simp [ha1.ne']
    ring
  have h := (hs1.hasSum.mul_left (1 - r))
  rw [hS1] at h
  have hfun : (fun n : ℕ => (1 - r) * ((n : ℝ) * r ^ n)) =
      fun n : ℕ => ((1 - r) * r ^ n) * (n : ℝ) := by
    funext n
    ring
  rwa [hfun] at h

private lemma hasSum_geom_two {a : ℝ} (ha : 0 ≤ a) :
    let r : ℝ := a / (a + 1)
    HasSum (fun n : ℕ => ((1 - r) * r ^ n) * (n : ℝ) ^ 2) (2 * a ^ 2 + a) := by
  intro r
  have ha1 : 0 < a + 1 := by linarith
  have hr0 : 0 ≤ r := div_nonneg ha ha1.le
  have hr1 : r < 1 := (div_lt_one ha1).mpr (by linarith)
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hs0 : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have h1sum : (1 - r) * (∑' n : ℕ, (n : ℝ) * r ^ n) = a := by
    have h := (hasSum_geom_one ha).tsum_eq
    have hfun : (fun n : ℕ => ((1 - r) * r ^ n) * (n : ℝ)) =
        fun n : ℕ => (1 - r) * ((n : ℝ) * r ^ n) := by
      funext n
      ring
    rw [hfun, tsum_mul_left] at h
    exact h
  have heq : (∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n) =
      r * (∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n) + 2 * r * (∑' n : ℕ, (n : ℝ) * r ^ n) + r * (1 - r)⁻¹ := by
    conv_lhs => rw [hs2.tsum_eq_zero_add]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add]
    have hterm : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) =
        fun n : ℕ => (r * ((n : ℝ) ^ 2 * r ^ n) + (2 * r) * ((n : ℝ) * r ^ n)) + r * r ^ n := by
      funext n
      push_cast
      rw [pow_succ]
      ring
    rw [hterm, Summable.tsum_add ((hs2.mul_left r).add (hs1.mul_left (2 * r))) (hs0.summable.mul_left r),
      Summable.tsum_add (hs2.mul_left r) (hs1.mul_left (2 * r)),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, hs0.tsum_eq]
  have hS2 : (1 - r) * (∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n) = 2 * a ^ 2 + a := by
    have hmul : (1 - r) * (∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n) =
        2 * r * (∑' n : ℕ, (n : ℝ) * r ^ n) + r * (1 - r)⁻¹ := by linarith
    have h1r : 1 - r = 1 / (a + 1) := by dsimp only [r]; field_simp [ha1.ne']; ring
    have hr_div : r = a * (1 - r) := by rw [h1r]; dsimp only [r]; ring
    have hrinv : r * (1 - r)⁻¹ = a := by dsimp only [r]; field_simp [ha1.ne']; ring
    have hterm1 : 2 * r * (∑' n : ℕ, (n : ℝ) * r ^ n) =
        2 * a * ((1 - r) * (∑' n : ℕ, (n : ℝ) * r ^ n)) := by
      nth_rw 1 [hr_div]
      ring
    rw [hmul, hrinv, hterm1, h1sum]
    ring
  have h := (hs2.hasSum.mul_left (1 - r))
  rw [hS2] at h
  have hfun : (fun n : ℕ => (1 - r) * ((n : ℝ) ^ 2 * r ^ n)) =
      fun n : ℕ => ((1 - r) * r ^ n) * (n : ℝ) ^ 2 := by
    funext n
    ring
  rwa [hfun] at h

private lemma hasSum_fin_prod : ∀ {n : ℕ} (g : Fin n → ℕ → ℝ) (S : Fin n → ℝ),
    (∀ i k, 0 ≤ g i k) → (∀ i, HasSum (g i) (S i)) →
    HasSum (fun z : Fin n → ℕ => ∏ i : Fin n, g i (z i)) (∏ i : Fin n, S i) := by
  intro n
  induction n with
  | zero =>
    intro g S _ _
    have hfun : (fun z : Fin 0 → ℕ => ∏ i : Fin 0, g i (z i)) = fun _ => (1 : ℝ) := by
      funext _
      simp
    have hS : (∏ i : Fin 0, S i) = 1 := by simp
    rw [hfun, hS]
    exact hasSum_unique (f := fun _ : Fin 0 → ℕ => (1 : ℝ))
  | succ n ih =>
    intro g S hg_nn hg
    have h0 := hg 0
    have htail := ih (fun i : Fin n => g i.succ) (fun i : Fin n => S i.succ)
      (fun i k => hg_nn i.succ k) (fun i => hg i.succ)
    have htail_nn : 0 ≤ fun z : Fin n → ℕ => ∏ i : Fin n, g i.succ (z i) :=
      fun z => Finset.prod_nonneg fun i _ => hg_nn i.succ (z i)
    have hfin_le : ∀ s : Finset (ℕ × (Fin n → ℕ)),
        (∑ p ∈ s, g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i)) ≤ S 0 * ∏ i : Fin n, S i.succ := by
      intro s
      have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
      calc
        ∑ p ∈ s, g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i)
          ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
              mul_nonneg (hg_nn 0 p.1) (htail_nn p.2)
        _ = (∑ k ∈ s.image Prod.fst, g 0 k) * (∑ z ∈ s.image Prod.snd, ∏ i : Fin n, g i.succ (z i)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
        _ ≤ S 0 * ∏ i : Fin n, S i.succ := by
            have h1 := sum_le_hasSum (s.image Prod.fst) (fun k _ => hg_nn 0 k) h0
            have h2 := sum_le_hasSum (s.image Prod.snd) (fun z _ => htail_nn z) htail
            have h1_nn : 0 ≤ ∑ k ∈ s.image Prod.fst, g 0 k :=
              Finset.sum_nonneg fun k _ => hg_nn 0 k
            have h2_nn : 0 ≤ ∑ z ∈ s.image Prod.snd, ∏ i : Fin n, g i.succ (z i) :=
              Finset.sum_nonneg fun z _ => htail_nn z
            exact mul_le_mul h1 h2 h2_nn (le_trans h1_nn h1)
    have hmul_sum :
        Summable (fun p : ℕ × (Fin n → ℕ) => g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i)) :=
      summable_of_sum_le (fun p => mul_nonneg (hg_nn 0 p.1) (htail_nn p.2)) hfin_le
    have hhas : HasSum (fun p : ℕ × (Fin n → ℕ) => g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i))
        (∑' p : ℕ × (Fin n → ℕ), g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i)) := hmul_sum.hasSum
    have htsum_eq :
        (∑' p : ℕ × (Fin n → ℕ), g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i)) =
          S 0 * ∏ i : Fin n, S i.succ := by
      refine le_antisymm (le_of_tendsto hhas (Filter.Eventually.of_forall hfin_le)) ?_
      have h1 : ∀ s₁ : Finset ℕ,
          (∑ k ∈ s₁, g 0 k) * (∏ i : Fin n, S i.succ) ≤
            ∑' p : ℕ × (Fin n → ℕ), g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i) := by
        intro s₁
        refine le_of_tendsto (htail.const_mul (∑ k ∈ s₁, g 0 k)) (Filter.Eventually.of_forall fun s₂ => ?_)
        have heq : (∑ k ∈ s₁, g 0 k) * (∑ z ∈ s₂, ∏ i : Fin n, g i.succ (z i)) =
            ∑ p ∈ s₁ ×ˢ s₂, g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
        rw [heq]
        exact sum_le_hasSum (s₁ ×ˢ s₂) (fun p _ => mul_nonneg (hg_nn 0 p.1) (htail_nn p.2)) hhas
      exact le_of_tendsto (h0.mul_const (∏ i : Fin n, S i.succ)) (Filter.Eventually.of_forall h1)
    have hprod :
        HasSum (fun p : ℕ × (Fin n → ℕ) => g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i))
          (S 0 * ∏ i : Fin n, S i.succ) := by
      rwa [← htsum_eq]
    rw [Fin.prod_univ_succ]
    let eqv : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun z => (z 0, fun i => z i.succ)
        left_inv := fun p => Prod.ext (by simp) (funext fun i => by simp)
        right_inv := fun z => funext fun i => by
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp }
    have hfun_eq : (fun p : ℕ × (Fin n → ℕ) => ∏ i : Fin (n + 1), g i (eqv p i)) =
        fun p : ℕ × (Fin n → ℕ) => g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i) := by
      funext p
      rw [Fin.prod_univ_succ]
      simp [eqv]
    refine (eqv.hasSum_iff (f := fun z : Fin (n + 1) → ℕ => ∏ i : Fin (n + 1), g i (z i))).mp ?_
    change HasSum (fun p : ℕ × (Fin n → ℕ) => ∏ i : Fin (n + 1), g i (eqv p i)) _
    rwa [hfun_eq]

private lemma hasSum_pi_prod {I : Type} [Fintype I] (g : I → ℕ → ℝ) (S : I → ℝ)
    (hg_nn : ∀ i n, 0 ≤ g i n) (hg : ∀ i, HasSum (g i) (S i)) :
    HasSum (fun z : I → ℕ => ∏ i : I, g i (z i)) (∏ i : I, S i) := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hfin := hasSum_fin_prod (fun k => g (e.symm k)) (fun k => S (e.symm k))
    (fun k n => hg_nn (e.symm k) n) (fun k => hg (e.symm k))
  have hS : (∏ k : Fin (Fintype.card I), S (e.symm k)) = ∏ i : I, S i :=
    Fintype.prod_equiv e.symm (fun k => S (e.symm k)) S (fun _ => rfl)
  rw [hS] at hfin
  let eqv : (Fin (Fintype.card I) → ℕ) ≃ (I → ℕ) :=
    { toFun := fun z i => z (e i)
      invFun := fun z k => z (e.symm k)
      left_inv := fun z => by funext k; simp
      right_inv := fun z => by funext i; simp }
  have hfun_eq : (fun z : Fin (Fintype.card I) → ℕ => ∏ i : I, g i (eqv z i)) =
      fun z : Fin (Fintype.card I) → ℕ => ∏ k : Fin (Fintype.card I), g (e.symm k) (z k) := by
    funext z
    exact (Fintype.prod_equiv e.symm
      (fun k => g (e.symm k) (z k)) (fun i => g i (z (e i))) (fun k => by simp)).symm
  refine (eqv.hasSum_iff (f := fun z : I → ℕ => ∏ i : I, g i (z i))).mp ?_
  change HasSum (fun z : Fin (Fintype.card I) → ℕ => ∏ i : I, g i (eqv z i)) _
  rwa [hfun_eq]

end Conjectures.Bsd.ClosureGeometricSingleServiceLowerBoundAux

open Conjectures.Bsd.ClosureGeometricSingleServiceLowerBoundAux in
theorem Conjectures.Bsd.ClosureGeometricSingleServiceLowerBound : (by classical exact ∀ {I J : Type} [Fintype I] [Fintype J] {A : I → ℝ} {f : (I → ℕ) → ℝ} {x : J → I} {y : I}, (∀ i, 0 ≤ A i) → Function.Injective x → (∀ j, x j ≠ y) → (∀ z : I → ℕ, (∑ j, z (x j)) ≤ z y → (∑ j, (z (x j) : ℝ)) ≤ f z) → (∀ z, 0 ≤ f z) → ∀ {a : ℝ}, let ratio : ℝ → ℝ := fun a => max a 0 / (max a 0 + 1); HasSum (fun z : I → ℕ => (∏ i, ((1 - ratio (A i)) * ratio (A i) ^ z i)) * f z) a → let M := ∑ j, A (x j); M * (1 - (2 * M + 1) / (A y + 1)) ≤ a) := by
  classical
  intro I J _ _ A f x y hA hx_inj hxy hpay hf a
  dsimp only
  intro ha
  let r : I → ℝ := fun i => A i / (A i + 1)
  have hratio_eq : ∀ i : I, max (A i) 0 / (max (A i) 0 + 1) = r i := by
    intro i
    simp only [r, max_eq_left (hA i)]
  let w : (I → ℕ) → ℝ := fun z => ∏ i : I, (1 - r i) * r i ^ z i
  have ha' : HasSum (fun z : I → ℕ => w z * f z) a := by
    simpa only [w, hratio_eq] using ha
  have hp_nn : ∀ i : I, ∀ n : ℕ, 0 ≤ (1 - r i) * r i ^ n := by
    intro i n
    have ha1 : 0 < A i + 1 := by linarith [hA i]
    have hr0 : 0 ≤ r i := div_nonneg (hA i) ha1.le
    have hr1 : r i < 1 := (div_lt_one ha1).mpr (by linarith)
    exact mul_nonneg (by linarith) (pow_nonneg hr0 n)
  have hw_nn : ∀ z : I → ℕ, 0 ≤ w z := fun z => Finset.prod_nonneg fun i _ => hp_nn i (z i)
  let N : (I → ℕ) → ℕ := fun z => ∑ j : J, z (x j)
  let M : ℝ := ∑ j : J, A (x j)
  have hasSum_coord1 : ∀ i₀ : I, HasSum (fun z : I → ℕ => w z * (z i₀ : ℝ)) (A i₀) := by
    intro i₀
    let g : I → ℕ → ℝ := fun i n =>
      if i = i₀ then ((1 - r i) * r i ^ n) * (n : ℝ) else (1 - r i) * r i ^ n
    let S : I → ℝ := fun i => if i = i₀ then A i else 1
    have hprod := hasSum_pi_prod g S
      (fun i n => by dsimp only [g]; split_ifs <;> [exact mul_nonneg (hp_nn i n) (Nat.cast_nonneg n); exact hp_nn i n])
      (fun i => by dsimp only [g, S]; split_ifs <;> [exact hasSum_geom_one (hA i); exact hasSum_geom_zero (hA i)])
    have hS_eq : (∏ i : I, S i) = A i₀ := by
      simp [S]
    rw [hS_eq] at hprod
    refine HasSum.congr_fun hprod ?_
    intro z
    dsimp only [w]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (z i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => (1 - r i) * r i ^ z i) (Finset.mem_univ i₀)]
    have hrest : (∏ i ∈ Finset.univ.erase i₀, g i (z i)) =
        ∏ i ∈ Finset.univ.erase i₀, (1 - r i) * r i ^ z i := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      simp [g, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp only [g, ↓reduceIte]
    ring
  have hasSum_coord2 : ∀ i₀ : I, HasSum (fun z : I → ℕ => w z * (z i₀ : ℝ) ^ 2) (2 * A i₀ ^ 2 + A i₀) := by
    intro i₀
    let g : I → ℕ → ℝ := fun i n =>
      if i = i₀ then ((1 - r i) * r i ^ n) * (n : ℝ) ^ 2 else (1 - r i) * r i ^ n
    let S : I → ℝ := fun i => if i = i₀ then 2 * A i ^ 2 + A i else 1
    have hprod := hasSum_pi_prod g S
      (fun i n => by dsimp only [g]; split_ifs <;> [exact mul_nonneg (hp_nn i n) (sq_nonneg _); exact hp_nn i n])
      (fun i => by dsimp only [g, S]; split_ifs <;> [exact hasSum_geom_two (hA i); exact hasSum_geom_zero (hA i)])
    have hS_eq : (∏ i : I, S i) = 2 * A i₀ ^ 2 + A i₀ := by
      simp [S]
    rw [hS_eq] at hprod
    refine HasSum.congr_fun hprod ?_
    intro z
    dsimp only [w]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (z i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => (1 - r i) * r i ^ z i) (Finset.mem_univ i₀)]
    have hrest : (∏ i ∈ Finset.univ.erase i₀, g i (z i)) =
        ∏ i ∈ Finset.univ.erase i₀, (1 - r i) * r i ^ z i := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      simp [g, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp only [g, ↓reduceIte]
    ring
  have hasSum_coord12 : ∀ {i₁ i₂ : I}, i₁ ≠ i₂ →
      HasSum (fun z : I → ℕ => w z * ((z i₁ : ℝ) * (z i₂ : ℝ))) (A i₁ * A i₂) := by
    intro i₁ i₂ hne
    let g : I → ℕ → ℝ := fun i n =>
      if i = i₁ then ((1 - r i) * r i ^ n) * (n : ℝ)
      else if i = i₂ then ((1 - r i) * r i ^ n) * (n : ℝ)
      else (1 - r i) * r i ^ n
    let S : I → ℝ := fun i => if i = i₁ then A i else if i = i₂ then A i else 1
    have hprod := hasSum_pi_prod g S
      (fun i n => by
        dsimp only [g]
        split_ifs
        · exact mul_nonneg (hp_nn i n) (Nat.cast_nonneg n)
        · exact mul_nonneg (hp_nn i n) (Nat.cast_nonneg n)
        · exact hp_nn i n)
      (fun i => by
        dsimp only [g, S]
        split_ifs
        · exact hasSum_geom_one (hA i)
        · exact hasSum_geom_one (hA i)
        · exact hasSum_geom_zero (hA i))
    have hS_eq : (∏ i : I, S i) = A i₁ * A i₂ := by
      rw [← Finset.mul_prod_erase Finset.univ S (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) S (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
      have hrest : (∏ i ∈ (Finset.univ.erase i₁).erase i₂, S i) = 1 := by
        refine Finset.prod_eq_one ?_
        intro i hi
        have h2 := (Finset.mem_erase.mp hi).1
        have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [S, h1, h2]
      rw [hrest, mul_one]
      simp [S, hne.symm]
    rw [hS_eq] at hprod
    refine HasSum.congr_fun hprod ?_
    intro z
    dsimp only [w]
    have hmem2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (z i)) (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i => g i (z i)) hmem2,
      ← Finset.mul_prod_erase Finset.univ (fun i => (1 - r i) * r i ^ z i) (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i => (1 - r i) * r i ^ z i) hmem2]
    have hrest : (∏ i ∈ (Finset.univ.erase i₁).erase i₂, g i (z i)) =
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, (1 - r i) * r i ^ z i := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      have h2 := (Finset.mem_erase.mp hi).1
      have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [g, h1, h2]
    rw [hrest]
    simp only [g, ↓reduceIte, hne.symm]
    ring
  have hasSum_N : HasSum (fun z : I → ℕ => w z * (N z : ℝ)) M := by
    have h1 := hasSum_sum (s := (Finset.univ : Finset J))
      (f := fun j (z : I → ℕ) => w z * (z (x j) : ℝ)) (a := fun j => A (x j))
      (fun j _ => hasSum_coord1 (x j))
    refine HasSum.congr_fun h1 ?_
    intro z
    simp only [N, Nat.cast_sum, Finset.mul_sum]
  let S2 : ℝ := ∑ j : J, ∑ k : J, if j = k then 2 * A (x j) ^ 2 + A (x j) else A (x j) * A (x k)
  have hasSum_N2 : HasSum (fun z : I → ℕ => w z * (N z : ℝ) ^ 2) S2 := by
    have hinner : ∀ j : J,
        HasSum (fun z : I → ℕ => ∑ k : J, w z * ((z (x j) : ℝ) * (z (x k) : ℝ)))
          (∑ k : J, if j = k then 2 * A (x j) ^ 2 + A (x j) else A (x j) * A (x k)) := by
      intro j
      refine hasSum_sum fun k _ => ?_
      by_cases hjk : j = k
      · subst hjk
        simpa [sq] using hasSum_coord2 (x j)
      · rw [ite_eq_right_iff.mpr fun h => (hjk h).elim]
        exact hasSum_coord12 (fun h => hjk (hx_inj h))
    have h2 := hasSum_sum (s := (Finset.univ : Finset J)) (fun j _ => hinner j)
    refine HasSum.congr_fun h2 ?_
    intro z
    simp only [N, Nat.cast_sum, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  have hS2_le : S2 ≤ M * (2 * M + 1) := by
    have hS2_eq : S2 = M ^ 2 + (∑ j : J, A (x j) ^ 2) + M := by
      have hsplit : ∀ j : J,
          (∑ k : J, if j = k then 2 * A (x j) ^ 2 + A (x j) else A (x j) * A (x k)) =
          (∑ k : J, A (x j) * A (x k)) + (A (x j) ^ 2 + A (x j)) := by
        intro j
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ (fun k => A (x j) * A (x k)) (Finset.mem_univ j)]
        have hrest :
            (∑ k ∈ Finset.univ.erase j,
              if j = k then 2 * A (x j) ^ 2 + A (x j) else A (x j) * A (x k)) =
            ∑ k ∈ Finset.univ.erase j, A (x j) * A (x k) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          simp [(Finset.mem_erase.mp hk).1.symm]
        rw [hrest]
        simp only [↓reduceIte]
        ring
      simp only [S2, hsplit, Finset.sum_add_distrib]
      have hM2 : (∑ j : J, ∑ k : J, A (x j) * A (x k)) = M ^ 2 := by
        simp only [M, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hM2]
      ring
    have hsq_le : (∑ j : J, A (x j) ^ 2) ≤ M ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset J))
        (f := fun j => A (x j)) (fun j _ => hA (x j))
    rw [hS2_eq]
    linarith
  have hasSum_diff :
      HasSum (fun z : I → ℕ => w z * (N z : ℝ) - w z * (N z : ℝ) ^ 2 / (A y + 1))
        (M - S2 / (A y + 1)) := by
    simpa [div_eq_mul_inv] using hasSum_N.sub (hasSum_N2.mul_right (A y + 1)⁻¹)
  let ship : (I → ℕ) → (I → ℕ) := fun z => Function.update z y (z y + N z)
  have hship_inj : Function.Injective ship := by
    intro z₁ z₂ h12
    have hne : ∀ i : I, i ≠ y → z₁ i = z₂ i := by
      intro i hi
      have h := congrFun h12 i
      simpa [ship, hi] using h
    have hN : N z₁ = N z₂ := by
      refine Finset.sum_congr rfl ?_
      intro j _
      exact hne (x j) (hxy j)
    funext i
    by_cases hi : i = y
    · subst hi
      have h := congrFun h12 i
      simp only [ship, Function.update_self] at h
      omega
    · exact hne i hi
  have hterm_le : ∀ z : I → ℕ,
      w z * (N z : ℝ) - w z * (N z : ℝ) ^ 2 / (A y + 1) ≤ w (ship z) * f (ship z) := by
    intro z
    have hAy1 : 0 < A y + 1 := by linarith [hA y]
    have hpay_z : (N z : ℝ) ≤ f (ship z) := by
      have hcond : (∑ j : J, ship z (x j)) ≤ ship z y := by
        have h1 : (∑ j : J, ship z (x j)) = N z := by
          refine Finset.sum_congr rfl ?_
          intro j _
          simp [ship, hxy j]
        rw [h1]
        simp [ship]
      have hp := hpay (ship z) hcond
      have h2 : (∑ j : J, (ship z (x j) : ℝ)) = (N z : ℝ) := by
        simp only [N, Nat.cast_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        simp [ship, hxy j]
      rwa [h2] at hp
    have hw_ship : w (ship z) = w z * r y ^ N z := by
      dsimp only [w]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (1 - r i) * r i ^ ship z i) (Finset.mem_univ y),
        ← Finset.mul_prod_erase Finset.univ (fun i => (1 - r i) * r i ^ z i) (Finset.mem_univ y)]
      have hrest :
          (∏ i ∈ Finset.univ.erase y, (1 - r i) * r i ^ ship z i) =
          ∏ i ∈ Finset.univ.erase y, (1 - r i) * r i ^ z i := by
        refine Finset.prod_congr rfl ?_
        intro i hi
        simp [ship, (Finset.mem_erase.mp hi).1]
      rw [hrest]
      simp only [ship, Function.update_self, pow_add]
      ring
    have hbern : 1 - (N z : ℝ) / (A y + 1) ≤ r y ^ N z := by
      have ht : (-2 : ℝ) ≤ -(1 / (A y + 1)) := by
        have : 1 / (A y + 1) ≤ 1 := (div_le_one hAy1).mpr (by linarith [hA y])
        linarith
      have hb := one_add_mul_le_pow ht (N z)
      have hry : 1 + -(1 / (A y + 1)) = r y := by
        dsimp only [r]
        field_simp [hAy1.ne']
        ring
      rw [hry] at hb
      have hlhs : 1 + (N z : ℝ) * -(1 / (A y + 1)) = 1 - (N z : ℝ) / (A y + 1) := by ring
      rwa [hlhs] at hb
    have hwn_nn : 0 ≤ w z * (N z : ℝ) := mul_nonneg (hw_nn z) (Nat.cast_nonneg _)
    calc
      w z * (N z : ℝ) - w z * (N z : ℝ) ^ 2 / (A y + 1)
        = (w z * (N z : ℝ)) * (1 - (N z : ℝ) / (A y + 1)) := by ring
      _ ≤ (w z * (N z : ℝ)) * r y ^ N z := mul_le_mul_of_nonneg_left hbern hwn_nn
      _ = w (ship z) * (N z : ℝ) := by rw [hw_ship]; ring
      _ ≤ w (ship z) * f (ship z) := mul_le_mul_of_nonneg_left hpay_z (hw_nn (ship z))
  have hfin_le : ∀ s : Finset (I → ℕ),
      (∑ z ∈ s, (w z * (N z : ℝ) - w z * (N z : ℝ) ^ 2 / (A y + 1))) ≤ a := by
    intro s
    calc
      (∑ z ∈ s, (w z * (N z : ℝ) - w z * (N z : ℝ) ^ 2 / (A y + 1)))
        ≤ ∑ z ∈ s, w (ship z) * f (ship z) := Finset.sum_le_sum fun z _ => hterm_le z
      _ = ∑ u ∈ s.image ship, w u * f u :=
          (Finset.sum_image (f := fun u => w u * f u) (fun z₁ _ z₂ _ h => hship_inj h)).symm
      _ ≤ a := sum_le_hasSum (s.image ship) (fun u _ => mul_nonneg (hw_nn u) (hf u)) ha'
  have hbound : M - S2 / (A y + 1) ≤ a :=
    le_of_tendsto hasSum_diff (Filter.Eventually.of_forall hfin_le)
  have hAy1 : 0 < A y + 1 := by linarith [hA y]
  have hdiv : S2 / (A y + 1) ≤ M * (2 * M + 1) / (A y + 1) :=
    div_le_div_of_nonneg_right hS2_le hAy1.le
  change M * (1 - (2 * M + 1) / (A y + 1)) ≤ a
  have hfinal : M * (1 - (2 * M + 1) / (A y + 1)) = M - M * (2 * M + 1) / (A y + 1) := by ring
  linarith
