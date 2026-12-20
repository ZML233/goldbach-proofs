import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBFibreBase

/- SignBFibreCube -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/Algebra/FourPowerFibre.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
Also adapted from the same source, lean/New/TwinPrimes/Assembly.lean.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Reorganized for this project with explicit dependencies and resource limits,
and updated for the pinned compiler and library.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial


/-! ## §3. Exact Char-2 Lucas Pole-Order-1 Cube Law at Simple Roots of `B(u) = 0` -/

section LocalCubeLaw

set_option maxHeartbeats 4000000 in
/-- Any field extension `L / F` of a char-2 field `F` has `CharP L 2`. -/
lemma charP_two_of_algebra' (F : Type*) {L : Type*} [Field F] [CharP F 2]
    [Field L] [Algebra F L] : CharP L 2 :=
  ((algebraMap F L).charP_iff_charP 2).mp inferInstance

set_option maxHeartbeats 4000000 in
/-- Squaring is injective in characteristic 2. -/
lemma sq_injective_char2 {L : Type*} [Field L] [CharP L 2] {x y : L} (h : x ^ 2 = y ^ 2) :
    x = y := by
  have h0 : (x + y) ^ 2 = 0 := by
    rw [CharTwo.add_sq, h, CharTwo.add_self_eq_zero]
  have hxy : x + y = 0 := by
    rw [sq, mul_eq_zero, or_self] at h0
    exact h0
  exact CharTwo.add_eq_zero.mp hxy

set_option maxHeartbeats 4000000 in
/-- In any field extension `L / F` with `|F| = 2 ^ a`, elements of `L` fixed by `x ↦ x ^ (2 ^ a)`
lie in the image of `algebraMap F L`. -/
lemma exists_algebraMap_of_pow_two_pow_eq' {F L : Type*} [Field F] [Finite F]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L]
    {x : L} (hx : x ^ (2 ^ a) = x) :
    ∃ c : F, algebraMap F L c = x := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 2 ^ a := by rw [← Nat.card_eq_fintype_card, hcard]
  have h1lt : 1 < 2 ^ a := by rw [← hcardF]; exact Fintype.one_lt_card
  let p : L[X] := X ^ (2 ^ a) - X
  have hp_deg : p.natDegree = 2 ^ a := by
    have hlt : (X : L[X]).natDegree < (X ^ (2 ^ a) : L[X]).natDegree := by simp [h1lt]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hp_ne : p ≠ 0 := by
    intro h0
    have : p.natDegree = 0 := by simp [h0]
    omega
  let S : Finset L := Finset.univ.image (algebraMap F L)
  have hScard : S.card = 2 ^ a := by
    rw [Finset.card_image_of_injective _ (algebraMap F L).injective, Finset.card_univ, hcardF]
  by_contra hnot
  have hxnotS : x ∉ S := by
    intro hxS
    rw [Finset.mem_image] at hxS
    obtain ⟨c, _, hc⟩ := hxS
    exact hnot ⟨c, hc⟩
  have hsub : insert x S ⊆ p.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    simp only [Finset.mem_insert] at hy
    rcases hy with rfl | hyS
    · simp [p, hx]
    · rw [Finset.mem_image] at hyS
      obtain ⟨c, _, rfl⟩ := hyS
      simp [p, ← map_pow, pow_two_pow_eq_self_of_card hcard c]
  have hle1 : (insert x S).card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
  have hle3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  rw [Finset.card_insert_of_notMem hxnotS, hScard] at hle1
  rw [hp_deg] at hle3
  omega

set_option maxHeartbeats 4000000 in
/-- Over a finite field `F` with `|F| = 2 ^ a`, evaluating a polynomial `p ∈ F[X]` at `x ^ (2 ^ a)`
equals `(p.eval₂ ι x) ^ (2 ^ a)`. -/
lemma eval₂_pow_two_pow {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] (p : F[X]) (x : L) :
    p.eval₂ (algebraMap F L) (x ^ (2 ^ a)) = (p.eval₂ (algebraMap F L) x) ^ (2 ^ a) := by
  have : CharP L 2 := charP_two_of_algebra' F
  let φ : L →+* L :=
    { toFun := fun z ↦ z ^ (2 ^ a)
      map_one' := one_pow _
      map_mul' := fun y z ↦ mul_pow y z _
      map_zero' := zero_pow (pow_ne_zero a (by norm_num : (2 : ℕ) ≠ 0))
      map_add' := fun y z ↦ add_pow_two_pow a y z }
  have hcomp : φ.comp (algebraMap F L) = algebraMap F L := by
    ext c
    change (algebraMap F L c) ^ (2 ^ a) = algebraMap F L c
    rw [← map_pow, pow_two_pow_eq_self_of_card hcard c]
  have h := Polynomial.hom_eval₂ p (algebraMap F L) φ x
  rw [hcomp] at h
  exact h.symm

set_option maxHeartbeats 4000000 in
/-- Coprimality in `F[X]` is equivalent to coprimality after base-change to `L[X]`. -/
lemma isCoprime_iff_map {F L : Type*} [Field F] [Field L] [Algebra F L] (A B : F[X]) :
    IsCoprime A B ↔ IsCoprime (A.map (algebraMap F L)) (B.map (algebraMap F L)) := by
  constructor
  · intro h
    exact h.map (Polynomial.mapRingHom (algebraMap F L))
  · intro hmap
    classical
    by_contra hnot
    set g := EuclideanDomain.gcd A B
    have hg_not_unit : ¬ IsUnit g := by
      intro hu
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
      have hab := EuclideanDomain.gcd_eq_gcd_ab A B
      apply hnot
      refine ⟨EuclideanDomain.gcdA A B * u, EuclideanDomain.gcdB A B * u, ?_⟩
      linear_combination u * hab.symm + hu
    have hgm_dvd_A : g.map (algebraMap F L) ∣ A.map (algebraMap F L) :=
      Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_left A B)
    have hgm_dvd_B : g.map (algebraMap F L) ∣ B.map (algebraMap F L) :=
      Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_right A B)
    have hgm_unit : IsUnit (g.map (algebraMap F L)) := hmap.isUnit_of_dvd' hgm_dvd_A hgm_dvd_B
    by_cases hg0 : g = 0
    · rw [hg0, Polynomial.map_zero] at hgm_unit
      exact not_isUnit_zero hgm_unit
    · have hdeg0 : (g.map (algebraMap F L)).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hgm_unit
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective] at hdeg0
      have hgu : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg0, hdeg0]; rfl)
      exact hg_not_unit hgu

set_option maxHeartbeats 4000000 in
/-- Composition with `X ^ 2` preserves coprimality. -/
lemma isCoprime_comp_X_sq {F : Type*} [Field F] {A B : F[X]} (h : IsCoprime A B) :
    IsCoprime (A.comp (X ^ 2)) (B.comp (X ^ 2)) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a.comp (X ^ 2), b.comp (X ^ 2), ?_⟩
  rw [← Polynomial.mul_comp, ← Polynomial.mul_comp, ← Polynomial.add_comp, hab, Polynomial.one_comp]

set_option maxHeartbeats 4000000 in
/-- A polynomial `p ∈ L[X]` is coprime to `X - C a` iff `p.eval a ≠ 0`. -/
lemma isCoprime_X_sub_C_iff_eval_ne_zero {L : Type*} [Field L] (p : L[X]) (a : L) :
    IsCoprime p (X - C a) ↔ p.eval a ≠ 0 := by
  constructor
  · intro h hev
    have hdvd : X - C a ∣ p := Polynomial.dvd_iff_isRoot.mpr hev
    have hu : IsUnit (X - C a) := h.isUnit_of_dvd' hdvd dvd_rfl
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h1 := Polynomial.natDegree_X_sub_C a
    omega
  · intro hne
    have hroot : (p - C (p.eval a)).eval a = 0 := by simp
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨C (p.eval a)⁻¹, -(C (p.eval a)⁻¹ * q), ?_⟩
    have hmul : C (p.eval a)⁻¹ * C (p.eval a) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    linear_combination C (p.eval a)⁻¹ * hq + hmul

set_option maxHeartbeats 4000000 in
/-- Any polynomial is coprime to a nonzero constant `C c`. -/
lemma isCoprime_C_right {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (p : F[X]) :
    IsCoprime p (C c) :=
  ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hc, map_one]⟩

set_option maxHeartbeats 4000000 in
/-- If `IsCoprime A D` and `D ∣ B - A`, then `IsCoprime B D`. -/
lemma isCoprime_of_dvd_sub {R : Type*} [CommRing R] {A B D : R}
    (h : IsCoprime A D) (hdvd : D ∣ B - A) : IsCoprime B D := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨x, y - x * q, ?_⟩
  linear_combination hxy + x * hq

set_option maxHeartbeats 4000000 in
/-- `R(X^2)^2` divides `fourPowComp (w0 + Q_fr * v) - fourPowComp w0` whenever `R ∣ Q_fr`. -/
lemma comp_X_sq_sq_dvd_fourPowComp_sub {F : Type*} [Field F] [CharP F 2]
    {R Q_fr w0 v : F[X]} (hR : R ∣ Q_fr) :
    (R.comp (X ^ 2)) ^ 2 ∣ fourPowComp (w0 + Q_fr * v) - fourPowComp w0 := by
  obtain ⟨h, rfl⟩ := hR
  have hsub : fourPowComp (w0 + R * h * v) - fourPowComp w0 =
      fourPowComp R * fourPowComp (h * v) := by
    rw [fourPowComp_add, add_sub_cancel_left, mul_assoc, fourPowComp_mul]
  rw [hsub]
  exact dvd_mul_right ((R.comp (X ^ 2)) ^ 2) _

set_option maxHeartbeats 4000000 in
/-- **Sub-Fibre Freezing at `R(T^2)^2`**: if `R ∣ Q_fr`, then the `(C c * R(T^2))^2`
local residue is constant along the sub-fibre `w = w0 + Q_fr * v`. -/
theorem resInfty_R_const_on_subfibre {F : Type*} [Field F] [CharP F 2]
    {r S R Q_fr w0 v V_R V_R0 : F[X]} {c : F}
    (hc : c ≠ 0) (hcopSR : IsCoprime S R) (hR_dvd : R ∣ Q_fr)
    (hcop0 : IsCoprime (r + fourPowComp w0) (R.comp (X ^ 2)))
    (hVR0 : (C c * R.comp (X ^ 2)) ^ 2 ∣
      (r + fourPowComp w0) * (S.comp (X ^ 2)) ^ 2 * V_R0 -
        X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
          Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r))
    (hVR : (C c * R.comp (X ^ 2)) ^ 2 ∣
      (r + fourPowComp (w0 + Q_fr * v)) * (S.comp (X ^ 2)) ^ 2 * V_R -
        X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
          Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)) :
    resInfty V_R ((C c * R.comp (X ^ 2)) ^ 2) = resInfty V_R0 ((C c * R.comp (X ^ 2)) ^ 2) := by
  set D := (C c * R.comp (X ^ 2)) ^ 2
  set f0 := r + fourPowComp w0
  set f_w := r + fourPowComp (w0 + Q_fr * v)
  set N12 := X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
    Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)
  have hR2_dvd_diff : (R.comp (X ^ 2)) ^ 2 ∣ f_w - f0 := by
    have hdiff : f_w - f0 = fourPowComp (w0 + Q_fr * v) - fourPowComp w0 := by
      simp only [f_w, f0, add_sub_add_left_eq_sub]
    rw [hdiff]
    exact comp_X_sq_sq_dvd_fourPowComp_sub hR_dvd
  have hD_dvd_diff : D ∣ f_w - f0 := by
    have hD_eq : D = C (c ^ 2) * (R.comp (X ^ 2)) ^ 2 := by
      simp only [D, mul_pow, map_pow]
    rw [hD_eq]
    obtain ⟨q, hq⟩ := hR2_dvd_diff
    refine ⟨C ((c ^ 2)⁻¹) * q, ?_⟩
    rw [hq, mul_comm (C (c ^ 2)), mul_assoc, ← mul_assoc (C (c ^ 2)), ← map_mul,
      mul_inv_cancel₀ (pow_ne_zero 2 hc), map_one, one_mul]
  have hcop_fw_R : IsCoprime f_w (R.comp (X ^ 2)) := by
    have hR1 : R.comp (X ^ 2) ∣ f_w - f0 := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hR2_dvd_diff
    exact isCoprime_of_dvd_sub hcop0 hR1
  have hcop_fw_D : IsCoprime f_w D := by
    refine IsCoprime.pow_right ?_
    exact IsCoprime.mul_right (isCoprime_C_right hc f_w) hcop_fw_R
  have hcop_S2_D : IsCoprime ((S.comp (X ^ 2)) ^ 2) D := by
    refine IsCoprime.pow_left (IsCoprime.pow_right ?_)
    exact IsCoprime.mul_right (isCoprime_C_right hc _) (isCoprime_comp_X_sq hcopSR)
  have hcop_prod : IsCoprime D (f_w * (S.comp (X ^ 2)) ^ 2) :=
    (hcop_fw_D.mul_left hcop_S2_D).symm
  have hD_dvd_mul : D ∣ f_w * (S.comp (X ^ 2)) ^ 2 * (V_R - V_R0) := by
    have hident : f_w * (S.comp (X ^ 2)) ^ 2 * (V_R - V_R0) =
        (f_w * (S.comp (X ^ 2)) ^ 2 * V_R - N12) -
          (f0 * (S.comp (X ^ 2)) ^ 2 * V_R0 - N12) -
            (f_w - f0) * ((S.comp (X ^ 2)) ^ 2 * V_R0) := by ring
    rw [hident]
    exact dvd_sub (dvd_sub hVR hVR0) (dvd_mul_of_dvd_left hD_dvd_diff _)
  exact resInfty_mod_eq V_R V_R0 D (hcop_prod.dvd_of_dvd_mul_left hD_dvd_mul)

set_option maxHeartbeats 4000000 in
/-- `taylor t₀` commutes with `hasseDeriv k`. -/
lemma taylor_hasseDeriv {L : Type*} [Field L] (t₀ : L) (k : ℕ) (P : L[X]) :
    Polynomial.taylor t₀ (Polynomial.hasseDeriv k P) =
      Polynomial.hasseDeriv k (Polynomial.taylor t₀ P) := by
  ext m
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_coeff, Polynomial.taylor_coeff,
    hasseDeriv_comp_apply, Polynomial.eval_mul, Polynomial.eval_C, add_comm m k,
    Nat.choose_symm_add, add_comm k m]

set_option maxHeartbeats 4000000 in
/-- `taylor t₀` sends `X - C t₀` to `X`. -/
lemma taylor_X_sub_C {L : Type*} [Field L] (t₀ : L) :
    Polynomial.taylor t₀ (X - C t₀) = X := by
  rw [map_sub, Polynomial.taylor_X, Polynomial.taylor_C, add_sub_cancel_right]

set_option maxHeartbeats 4000000 in
/-- `taylor t₀` preserves powers. -/
lemma taylor_pow {L : Type*} [Field L] (t₀ : L) (P : L[X]) (m : ℕ) :
    Polynomial.taylor t₀ (P ^ m) = (Polynomial.taylor t₀ P) ^ m := by
  induction m with
  | zero => simp [Polynomial.taylor_apply]
  | succ m ih => rw [pow_succ, pow_succ, Polynomial.taylor_mul, ih]

set_option maxHeartbeats 4000000 in
/-- For any `U : L[X]`, `t₀ : L`, and `m ≥ 1`,
`resInfty U ((X - C t₀) ^ m) = (taylor t₀ U).coeff (m - 1)`. -/
lemma resInfty_X_sub_C_pow {L : Type*} [Field L] (U : L[X]) (t₀ : L) {m : ℕ} (hm : 1 ≤ m) :
    resInfty U ((X - C t₀) ^ m) = (Polynomial.taylor t₀ U).coeff (m - 1) := by
  set D : L[X] := (X - C t₀) ^ m
  have hD_mon : D.Monic := (Polynomial.monic_X_sub_C t₀).pow m
  have hD_deg : D.natDegree = m := by
    rw [show D = (X - C t₀) ^ m from rfl, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
      mul_one]
  set R : L[X] := U % D
  have hR_deg : R.degree < D.degree := Polynomial.degree_mod_lt U hD_mon.ne_zero
  have hD_dvd : D ∣ U - R := by
    refine ⟨U / D, ?_⟩
    have hdiv := EuclideanDomain.div_add_mod U D
    linear_combination -hdiv
  have hXm_dvd : X ^ m ∣ Polynomial.taylor t₀ U - Polynomial.taylor t₀ R := by
    obtain ⟨q, hq⟩ := hD_dvd
    refine ⟨Polynomial.taylor t₀ q, ?_⟩
    have ht := congrArg (Polynomial.taylor t₀) hq
    rw [map_sub, Polynomial.taylor_mul, show D = (X - C t₀) ^ m from rfl,
      taylor_pow, taylor_X_sub_C] at ht
    exact ht
  have hcoeff_eq : (Polynomial.taylor t₀ U).coeff (m - 1) = (Polynomial.taylor t₀ R).coeff (m - 1) := by
    obtain ⟨q, hq⟩ := hXm_dvd
    have h0 : (Polynomial.taylor t₀ U - Polynomial.taylor t₀ R).coeff (m - 1) = 0 := by
      rw [hq, Polynomial.coeff_X_pow_mul']
      simp [show ¬ m ≤ m - 1 by omega]
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    exact h0
  have hR_coeff0 : ∀ k, m ≤ k → R.coeff k = 0 := by
    intro k hk
    by_cases hR0 : R = 0
    · simp [hR0]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hD_mon.ne_zero,
        hD_deg] at hR_deg
      have hlt : R.natDegree < m := by exact_mod_cast hR_deg
      omega
  have hhasse_R : Polynomial.hasseDeriv (m - 1) R = C (R.coeff (m - 1)) := by
    ext n
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_C]
    rcases n with _ | n
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [hR_coeff0 (n + 1 + (m - 1)) (by omega), mul_zero]
  have hres : resInfty U D = R.coeff (m - 1) := by
    unfold resInfty
    have hm0 : m ≠ 0 := by omega
    rw [hD_deg, hD_mon.leadingCoeff, div_one, ite_eq_right (fun h ↦ absurd h hm0)]
  rw [hres, hcoeff_eq, Polynomial.taylor_coeff, hhasse_R, Polynomial.eval_C]

set_option maxHeartbeats 4000000 in
lemma coeff_mul_0 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [Polynomial.coeff_mul]

set_option maxHeartbeats 4000000 in
lemma coeff_mul_1 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]

set_option maxHeartbeats 4000000 in
lemma coeff_mul_2 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

set_option maxHeartbeats 4000000 in
lemma coeff_mul_3 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 3 =
      p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 + p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

set_option maxHeartbeats 4000000 in
/-- **Exact Local Pole-Order-4 Taylor Law in Char 2**:
For any `P, Q, U ∈ L[X]` over a char-2 field `L` and `t₀ ∈ L` with
`hasseDeriv 1 P = (X - C t₀)^2 * Q`, `P(t₀) ≠ 0`, `(hasseDeriv 3 P)(t₀) ≠ 0`, and
`(X - C t₀)^4 ∣ P * Q^2 * U - X^3 * (P₂^3 + P₁ P₂ P₃)`:
`resInfty U ((X - C t₀)^4) = f₂^3 / (f₃^2 f₀) + (t₀ f₂^2 / (f₃ f₀))^2 + t₀ f₂^2 / (f₃ f₀)`. -/
theorem resInfty_local_pole_order_4 {L : Type*} [Field L] [CharP L 2]
    {P Q U : L[X]} {t₀ : L}
    (hP1 : Polynomial.hasseDeriv 1 P = (X - C t₀) ^ 2 * Q)
    (hP0 : P.eval t₀ ≠ 0)
    (hP3 : (Polynomial.hasseDeriv 3 P).eval t₀ ≠ 0)
    (hU : (X - C t₀) ^ 4 ∣
      P * Q ^ 2 * U - X ^ 3 * (Polynomial.hasseDeriv 2 P ^ 3 +
        Polynomial.hasseDeriv 1 P * Polynomial.hasseDeriv 2 P * Polynomial.hasseDeriv 3 P)) :
    resInfty U ((X - C t₀) ^ 4) =
      ((Polynomial.hasseDeriv 2 P).eval t₀) ^ 3 /
        (((Polynomial.hasseDeriv 3 P).eval t₀) ^ 2 * P.eval t₀) +
        ((t₀ * ((Polynomial.hasseDeriv 2 P).eval t₀) ^ 2 /
          ((Polynomial.hasseDeriv 3 P).eval t₀ * P.eval t₀)) ^ 2 +
          t₀ * ((Polynomial.hasseDeriv 2 P).eval t₀) ^ 2 /
            ((Polynomial.hasseDeriv 3 P).eval t₀ * P.eval t₀)) := by
  have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
  let f0 : L := P.eval t₀
  let f2 : L := (Polynomial.hasseDeriv 2 P).eval t₀
  let f3 : L := (Polynomial.hasseDeriv 3 P).eval t₀
  let Pt : L[X] := Polynomial.taylor t₀ P
  let Qt : L[X] := Polynomial.taylor t₀ Q
  let Ut : L[X] := Polynomial.taylor t₀ U
  let P1t : L[X] := Polynomial.taylor t₀ (Polynomial.hasseDeriv 1 P)
  let P2t : L[X] := Polynomial.taylor t₀ (Polynomial.hasseDeriv 2 P)
  let P3t : L[X] := Polynomial.taylor t₀ (Polynomial.hasseDeriv 3 P)
  let M : L[X] := P2t ^ 3 + P1t * P2t * P3t
  let N12t : L[X] := (X + C t₀) ^ 3 * M
  have hP1t_eq : P1t = X ^ 2 * Qt := by
    have ht := congrArg (Polynomial.taylor t₀) hP1
    rw [Polynomial.taylor_mul, taylor_pow, taylor_X_sub_C] at ht
    exact ht
  have hP1t_c : ∀ m, P1t.coeff m = ((Nat.choose (m + 1) m : ℕ) : L) * (Polynomial.hasseDeriv (m + 1) P).eval t₀ := by
    intro m
    rw [show P1t = Polynomial.taylor t₀ (Polynomial.hasseDeriv 1 P) from rfl,
      Polynomial.taylor_coeff, hasseDeriv_comp_apply, Polynomial.eval_mul, Polynomial.eval_C]
  have hP1t0 : P1t.coeff 0 = 0 := by rw [hP1t_eq, Polynomial.coeff_X_pow_mul']; simp
  have hP1t1 : P1t.coeff 1 = 0 := by rw [hP1t_eq, Polynomial.coeff_X_pow_mul']; simp
  have hP1t2 : P1t.coeff 2 = f3 := by
    rw [hP1t_c 2, show Nat.choose 3 2 = 3 by decide]
    have h3 : ((3 : ℕ) : L) = 1 := by norm_num; linear_combination h2L
    rw [h3, one_mul]
  have hP1t3 : P1t.coeff 3 = 0 := by
    rw [hP1t_c 3, show Nat.choose 4 3 = 4 by decide]
    have h4 : ((4 : ℕ) : L) = 0 := by norm_num; linear_combination 2 * h2L
    rw [h4, zero_mul]
  have hQt0 : Qt.coeff 0 = f3 := by
    have h := congrArg (fun p : L[X] ↦ p.coeff 2) hP1t_eq
    rw [hP1t2, Polynomial.coeff_X_pow_mul Qt 2 0] at h
    exact h.symm
  have hQt1 : Qt.coeff 1 = 0 := by
    have h := congrArg (fun p : L[X] ↦ p.coeff 3) hP1t_eq
    rw [hP1t3, Polynomial.coeff_X_pow_mul Qt 2 1] at h
    exact h.symm
  have hQt2_0 : (Qt ^ 2).coeff 0 = f3 ^ 2 := by rw [coeff_sq_char2]; simp [hQt0]
  have hQt2_1 : (Qt ^ 2).coeff 1 = 0 := by
    rw [coeff_sq_char2]
    have h1 : ¬ Even 1 := by decide
    simp [h1]
  have hQt2_2 : (Qt ^ 2).coeff 2 = 0 := by
    rw [coeff_sq_char2]
    have h2 : Even 2 := by decide
    simp [h2, hQt1]
  have hQt2_3 : (Qt ^ 2).coeff 3 = 0 := by
    rw [coeff_sq_char2]
    have h3 : ¬ Even 3 := by decide
    simp [h3]
  have hPt0 : Pt.coeff 0 = f0 := by
    rw [show Pt = Polynomial.taylor t₀ P from rfl, Polynomial.taylor_coeff, Polynomial.hasseDeriv_zero]
    rfl
  have hPt1 : Pt.coeff 1 = 0 := by
    have h := hP1t0
    rw [hP1t_c 0, show Nat.choose 1 0 = 1 by decide, Nat.cast_one, one_mul] at h
    rw [show Pt = Polynomial.taylor t₀ P from rfl, Polynomial.taylor_coeff]
    exact h
  have hPt2 : Pt.coeff 2 = f2 := by
    rw [show Pt = Polynomial.taylor t₀ P from rfl, Polynomial.taylor_coeff]
  have hPt3 : Pt.coeff 3 = f3 := by
    rw [show Pt = Polynomial.taylor t₀ P from rfl, Polynomial.taylor_coeff]
  have hP2t_c : ∀ m, P2t.coeff m = ((Nat.choose (m + 2) m : ℕ) : L) * (Polynomial.hasseDeriv (m + 2) P).eval t₀ := by
    intro m
    rw [show P2t = Polynomial.taylor t₀ (Polynomial.hasseDeriv 2 P) from rfl,
      Polynomial.taylor_coeff, hasseDeriv_comp_apply, Polynomial.eval_mul, Polynomial.eval_C]
  have hP2t0 : P2t.coeff 0 = f2 := by rw [hP2t_c 0]; simp [f2]
  have hP2t1 : P2t.coeff 1 = f3 := by
    rw [hP2t_c 1, show Nat.choose 3 1 = 3 by decide]
    have h3 : ((3 : ℕ) : L) = 1 := by norm_num; linear_combination h2L
    rw [h3, one_mul]
  have hP2t2 : P2t.coeff 2 = 0 := by
    rw [hP2t_c 2, show Nat.choose 4 2 = 6 by decide]
    have h6 : ((6 : ℕ) : L) = 0 := by norm_num; linear_combination 3 * h2L
    rw [h6, zero_mul]
  have hP2t3 : P2t.coeff 3 = 0 := by
    rw [hP2t_c 3, show Nat.choose 5 3 = 10 by decide]
    have h10 : ((10 : ℕ) : L) = 0 := by norm_num; linear_combination 5 * h2L
    rw [h10, zero_mul]
  have hP3t_c : ∀ m, P3t.coeff m = ((Nat.choose (m + 3) m : ℕ) : L) * (Polynomial.hasseDeriv (m + 3) P).eval t₀ := by
    intro m
    rw [show P3t = Polynomial.taylor t₀ (Polynomial.hasseDeriv 3 P) from rfl,
      Polynomial.taylor_coeff, hasseDeriv_comp_apply, Polynomial.eval_mul, Polynomial.eval_C]
  have hP3t0 : P3t.coeff 0 = f3 := by rw [hP3t_c 0]; simp [f3]
  have hP3t1 : P3t.coeff 1 = 0 := by
    rw [hP3t_c 1, show Nat.choose 4 1 = 4 by decide]
    have h4 : ((4 : ℕ) : L) = 0 := by norm_num; linear_combination 2 * h2L
    rw [h4, zero_mul]
  have hP3t2 : P3t.coeff 2 = 0 := by
    rw [hP3t_c 2, show Nat.choose 5 2 = 10 by decide]
    have h10 : ((10 : ℕ) : L) = 0 := by norm_num; linear_combination 5 * h2L
    rw [h10, zero_mul]
  have hP3t3 : P3t.coeff 3 = 0 := by
    rw [hP3t_c 3, show Nat.choose 6 3 = 20 by decide]
    have h20 : ((20 : ℕ) : L) = 0 := by norm_num; linear_combination 10 * h2L
    rw [h20, zero_mul]
  -- Apply `taylor t₀` to `hU`.
  have hX4_dvd : X ^ 4 ∣ Pt * Qt ^ 2 * Ut - N12t := by
    obtain ⟨q, hq⟩ := hU
    refine ⟨Polynomial.taylor t₀ q, ?_⟩
    have ht := congrArg (Polynomial.taylor t₀) hq
    rw [map_sub, Polynomial.taylor_mul, Polynomial.taylor_mul, Polynomial.taylor_mul,
      Polynomial.taylor_mul, map_add, Polynomial.taylor_mul, Polynomial.taylor_mul,
      taylor_pow, taylor_pow, taylor_pow, taylor_pow, taylor_X_sub_C, Polynomial.taylor_X] at ht
    exact ht
  have hcoeff_eq : ∀ k < 4, (Pt * Qt ^ 2 * Ut).coeff k = N12t.coeff k := by
    intro k hk
    obtain ⟨q, hq⟩ := hX4_dvd
    have h0 : (Pt * Qt ^ 2 * Ut - N12t).coeff k = 0 := by
      rw [hq, Polynomial.coeff_X_pow_mul']
      simp [show ¬ 4 ≤ k by omega]
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    exact h0
  -- Coefficients `0, 1, 2, 3` of `P2t ^ 2`, `P2t ^ 3`, `P1t * P2t`, `P1t * P2t * P3t`, and `M`.
  have hP2sq0 : (P2t ^ 2).coeff 0 = f2 ^ 2 := by rw [coeff_sq_char2]; simp [hP2t0]
  have hP2sq1 : (P2t ^ 2).coeff 1 = 0 := by
    rw [coeff_sq_char2]
    have h1 : ¬ Even 1 := by decide
    simp [h1]
  have hP2sq2 : (P2t ^ 2).coeff 2 = f3 ^ 2 := by
    rw [coeff_sq_char2]
    have h2 : Even 2 := by decide
    simp [h2, hP2t1]
  have hP2sq3 : (P2t ^ 2).coeff 3 = 0 := by
    rw [coeff_sq_char2]
    have h3 : ¬ Even 3 := by decide
    simp [h3]
  have hP23_eq : P2t ^ 3 = P2t ^ 2 * P2t := by ring
  have hP23_0 : (P2t ^ 3).coeff 0 = f2 ^ 3 := by
    rw [hP23_eq, coeff_mul_0, hP2sq0, hP2t0]; ring
  have hP23_1 : (P2t ^ 3).coeff 1 = f2 ^ 2 * f3 := by
    rw [hP23_eq, coeff_mul_1, hP2sq0, hP2sq1, hP2t0, hP2t1]; ring
  have hP23_2 : (P2t ^ 3).coeff 2 = f2 * f3 ^ 2 := by
    rw [hP23_eq, coeff_mul_2, hP2sq0, hP2sq1, hP2sq2, hP2t0, hP2t1, hP2t2]; ring
  have hP23_3 : (P2t ^ 3).coeff 3 = f3 ^ 3 := by
    rw [hP23_eq, coeff_mul_3, hP2sq0, hP2sq1, hP2sq2, hP2sq3, hP2t0, hP2t1, hP2t2, hP2t3]; ring
  have h12_0 : (P1t * P2t).coeff 0 = 0 := by rw [coeff_mul_0, hP1t0]; ring
  have h12_1 : (P1t * P2t).coeff 1 = 0 := by rw [coeff_mul_1, hP1t0, hP1t1]; ring
  have h12_2 : (P1t * P2t).coeff 2 = f2 * f3 := by
    rw [coeff_mul_2, hP1t0, hP1t1, hP1t2, hP2t0]; ring
  have h12_3 : (P1t * P2t).coeff 3 = f3 ^ 2 := by
    rw [coeff_mul_3, hP1t0, hP1t1, hP1t2, hP1t3, hP2t0, hP2t1]; ring
  have h123_0 : (P1t * P2t * P3t).coeff 0 = 0 := by rw [coeff_mul_0, h12_0]; ring
  have h123_1 : (P1t * P2t * P3t).coeff 1 = 0 := by rw [coeff_mul_1, h12_0, h12_1]; ring
  have h123_2 : (P1t * P2t * P3t).coeff 2 = f2 * f3 ^ 2 := by
    rw [coeff_mul_2, h12_0, h12_1, h12_2, hP3t0]; ring
  have h123_3 : (P1t * P2t * P3t).coeff 3 = f3 ^ 3 := by
    rw [coeff_mul_3, h12_0, h12_1, h12_2, h12_3, hP3t0, hP3t1]; ring
  have hM0 : M.coeff 0 = f2 ^ 3 := by
    rw [show M = P2t ^ 3 + P1t * P2t * P3t from rfl, Polynomial.coeff_add, hP23_0, h123_0, add_zero]
  have hM1 : M.coeff 1 = f2 ^ 2 * f3 := by
    rw [show M = P2t ^ 3 + P1t * P2t * P3t from rfl, Polynomial.coeff_add, hP23_1, h123_1, add_zero]
  have hM2 : M.coeff 2 = 0 := by
    rw [show M = P2t ^ 3 + P1t * P2t * P3t from rfl, Polynomial.coeff_add, hP23_2, h123_2,
      CharTwo.add_self_eq_zero]
  have hM3 : M.coeff 3 = 0 := by
    rw [show M = P2t ^ 3 + P1t * P2t * P3t from rfl, Polynomial.coeff_add, hP23_3, h123_3,
      CharTwo.add_self_eq_zero]
  -- Coefficients `0, 1, 2, 3` of `(X + C t₀) ^ 3`.
  have hX3_eq : (X + C t₀ : L[X]) ^ 3 =
      C (t₀ ^ 3) + C (t₀ ^ 2) * X + C t₀ * X ^ 2 + X ^ 3 := by
    have h2P : (2 : L[X]) = 0 := CharTwo.two_eq_zero
    rw [map_pow, map_pow]
    linear_combination (X ^ 2 * C t₀ + X * C t₀ ^ 2) * h2P
  have hX3_0 : ((X + C t₀ : L[X]) ^ 3).coeff 0 = t₀ ^ 3 := by
    rw [hX3_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  have hX3_1 : ((X + C t₀ : L[X]) ^ 3).coeff 1 = t₀ ^ 2 := by
    rw [hX3_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  have hX3_2 : ((X + C t₀ : L[X]) ^ 3).coeff 2 = t₀ := by
    rw [hX3_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  have hX3_3 : ((X + C t₀ : L[X]) ^ 3).coeff 3 = 1 := by
    rw [hX3_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  -- Coefficients `0, 1, 3` of `N12t = (X + C t₀)^3 * M`.
  have hN0 : N12t.coeff 0 = t₀ ^ 3 * f2 ^ 3 := by
    rw [show N12t = (X + C t₀) ^ 3 * M from rfl, coeff_mul_0, hX3_0, hM0]
  have hN1 : N12t.coeff 1 = t₀ ^ 2 * f2 ^ 3 + t₀ ^ 3 * f2 ^ 2 * f3 := by
    rw [show N12t = (X + C t₀) ^ 3 * M from rfl, coeff_mul_1, hX3_0, hX3_1, hM0, hM1]; ring
  have hN3 : N12t.coeff 3 = f2 ^ 3 + t₀ * f2 ^ 2 * f3 := by
    rw [show N12t = (X + C t₀) ^ 3 * M from rfl, coeff_mul_3,
      hX3_0, hX3_1, hX3_2, hX3_3, hM0, hM1, hM2, hM3]; ring
  -- Coefficients `0, 1, 2, 3` of `A := Pt * Qt ^ 2`.
  let A : L[X] := Pt * Qt ^ 2
  have hA0 : A.coeff 0 = f0 * f3 ^ 2 := by rw [coeff_mul_0, hPt0, hQt2_0]
  have hA1 : A.coeff 1 = 0 := by rw [coeff_mul_1, hPt0, hPt1, hQt2_0, hQt2_1]; ring
  have hA2 : A.coeff 2 = f2 * f3 ^ 2 := by
    rw [coeff_mul_2, hPt0, hPt1, hPt2, hQt2_0, hQt2_1, hQt2_2]; ring
  have hA3 : A.coeff 3 = f3 ^ 3 := by
    rw [coeff_mul_3, hPt0, hPt1, hPt2, hPt3, hQt2_0, hQt2_1, hQt2_2, hQt2_3]; ring
  -- Extract linear system for `Ut.coeff 0, Ut.coeff 1, Ut.coeff 3`.
  have heq0 : f0 * f3 ^ 2 * Ut.coeff 0 = t₀ ^ 3 * f2 ^ 3 := by
    have h := hcoeff_eq 0 (by decide)
    change (A * Ut).coeff 0 = N12t.coeff 0 at h
    rw [coeff_mul_0, hA0, hN0] at h
    exact h
  have heq1 : f0 * f3 ^ 2 * Ut.coeff 1 = t₀ ^ 2 * f2 ^ 3 + t₀ ^ 3 * f2 ^ 2 * f3 := by
    have h := hcoeff_eq 1 (by decide)
    change (A * Ut).coeff 1 = N12t.coeff 1 at h
    rw [coeff_mul_1, hA0, hA1, hN1] at h
    linear_combination h
  have heq3 : f0 * f3 ^ 2 * Ut.coeff 3 + f2 * f3 ^ 2 * Ut.coeff 1 + f3 ^ 3 * Ut.coeff 0 =
      f2 ^ 3 + t₀ * f2 ^ 2 * f3 := by
    have h := hcoeff_eq 3 (by decide)
    change (A * Ut).coeff 3 = N12t.coeff 3 at h
    rw [coeff_mul_3, hA0, hA1, hA2, hA3, hN3] at h
    linear_combination h
  -- Solve for `Ut.coeff 3`.
  rw [resInfty_X_sub_C_pow U t₀ (by decide : 1 ≤ 4)]
  change Ut.coeff 3 = f2 ^ 3 / (f3 ^ 2 * f0) + ((t₀ * f2 ^ 2 / (f3 * f0)) ^ 2 + t₀ * f2 ^ 2 / (f3 * f0))
  have hf0 : f0 ≠ 0 := hP0
  have hf3 : f3 ≠ 0 := hP3
  field_simp [hf0, hf3]
  linear_combination f0 * heq3 - f2 * heq1 - f3 * heq0 -
    (f2 ^ 3 * f3 * t₀ ^ 3 + f2 ^ 4 * t₀ ^ 2) * h2L

set_option maxHeartbeats 4000000 in
/-- **Exact Local Residue Cube Law (`resInfty_S_eq_sum_simple_poles`)**:
At the simple roots `rootsS` of `S` (where `B = oddPart r = C c * S * R`, `IsCoprime S R`,
`c ≠ 0`), the local residue at `(S(X^2))^2` equals the square of the simple-pole sum
`∑ β ∈ rootsS, γ_β / (w(β) + u_β)` plus the explicit Artin–Schreier element `y^2 + y`. -/
theorem resInfty_S_eq_sum_simple_poles {F L : Type*} [Field F] [CharP F 2] [Field L] [Algebra F L]
    {r S R w V_S : F[X]} {c : F}
    (hc : c ≠ 0) (hB : oddPart r = C c * S * R) (hcopSR : IsCoprime S R)
    {rootsS : Finset L}
    (hsplitS : S.map (algebraMap F L) = ∏ β ∈ rootsS, (X - C β))
    {t₀ u_val γ_val : L → L}
    (ht₀ : ∀ β ∈ rootsS, (t₀ β) ^ 2 = β)
    (hu : ∀ β ∈ rootsS, (u_val β) ^ 2 = r.eval₂ (algebraMap F L) (t₀ β))
    (hγ : ∀ β ∈ rootsS, (γ_val β) ^ 2 =
      ((Polynomial.hasseDeriv 2 r).eval₂ (algebraMap F L) (t₀ β)) ^ 3 /
        ((Polynomial.hasseDeriv 3 r).eval₂ (algebraMap F L) (t₀ β)) ^ 2)
    (hw_ne : ∀ β ∈ rootsS, w.eval₂ (algebraMap F L) β + u_val β ≠ 0)
    (hVS : (S.comp (X ^ 2)) ^ 2 ∣
      (r + fourPowComp w) * (C c * R.comp (X ^ 2)) ^ 2 * V_S -
        X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
          Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)) :
    let y : L :=
      ∑ β ∈ rootsS,
        t₀ β * ((Polynomial.hasseDeriv 2 r).eval₂ (algebraMap F L) (t₀ β)) ^ 2 /
          ((Polynomial.hasseDeriv 3 r).eval₂ (algebraMap F L) (t₀ β) *
            (r + fourPowComp w).eval₂ (algebraMap F L) (t₀ β))
    algebraMap F L (resInfty V_S ((S.comp (X ^ 2)) ^ 2)) =
      (∑ β ∈ rootsS, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β)) ^ 2 + (y ^ 2 + y) := by
  classical
  have : CharP L 2 := charP_two_of_algebra' F
  let ι : F →+* L := algebraMap F L
  set f_w : F[X] := r + fourPowComp w
  set N12 : F[X] := X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
    Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)
  -- Express `((S.comp (X^2))^2).map ι` as `∏ β ∈ rootsS, (X - C (t₀ β)) ^ 4`.
  have hX2_factor : ∀ β ∈ rootsS, (X ^ 2 - C β : L[X]) = (X - C (t₀ β)) ^ 2 := by
    intro β hβ
    rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, CharTwo.add_sq, ← map_pow, ht₀ β hβ]
  have hS_comp_map : (S.comp (X ^ 2)).map ι = ∏ β ∈ rootsS, (X - C (t₀ β)) ^ 2 := by
    rw [Polynomial.map_comp, hsplitS, Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun β hβ ↦ ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, hX2_factor β hβ]
  have hS2_map : ((S.comp (X ^ 2)) ^ 2).map ι = ∏ β ∈ rootsS, (X - C (t₀ β)) ^ 4 := by
    rw [Polynomial.map_pow, hS_comp_map, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun β _ ↦ by ring
  -- Pairwise coprimality of `(X - C (t₀ β)) ^ 4`.
  have ht₀_inj : Set.InjOn t₀ rootsS := by
    intro β₁ hβ₁ β₂ hβ₂ heq
    calc β₁ = (t₀ β₁) ^ 2 := (ht₀ β₁ hβ₁).symm
      _ = (t₀ β₂) ^ 2 := by rw [heq]
      _ = β₂ := ht₀ β₂ hβ₂
  have hcop4 : (rootsS : Set L).Pairwise (fun β₁ β₂ ↦
      IsCoprime ((X - C (t₀ β₁)) ^ 4) ((X - C (t₀ β₂)) ^ 4)) := by
    intro β₁ hβ₁ β₂ hβ₂ hne
    have htne : t₀ β₁ ≠ t₀ β₂ := fun h ↦ hne (ht₀_inj hβ₁ hβ₂ h)
    refine IsCoprime.pow_left (IsCoprime.pow_right ?_)
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr htne))
  -- Build local Bézout lifts `U_β` for `V_S.map ι` at each `(X - C (t₀ β)) ^ 4`.
  have hU_exists : ∀ β ∈ rootsS, ∃ U : L[X],
      (X - C (t₀ β)) ^ 4 ∣ (∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4) * U - V_S.map ι := by
    intro β hβ
    have hcop_β : IsCoprime ((X - C (t₀ β)) ^ 4) (∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4) :=
      IsCoprime.prod_right fun γ hγ ↦
        hcop4 hβ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ).symm
    obtain ⟨a, b, hab⟩ := hcop_β
    refine ⟨b * V_S.map ι, -(a * V_S.map ι), ?_⟩
    have hmul := congrArg (· * V_S.map ι) hab
    linear_combination hmul
  let U : L → L[X] := fun β ↦ if hβ : β ∈ rootsS then (hU_exists β hβ).choose else 0
  have hU_spec : ∀ β ∈ rootsS,
      (X - C (t₀ β)) ^ 4 ∣ (∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4) * U β - V_S.map ι := by
    intro β hβ
    simpa only [U, hβ, ↓reduceDIte] using (hU_exists β hβ).choose_spec
  -- Apply `resInfty_partial_fraction_finset` in `L[X]`.
  have hpf : algebraMap F L (resInfty V_S ((S.comp (X ^ 2)) ^ 2)) =
      ∑ β ∈ rootsS, resInfty (U β) ((X - C (t₀ β)) ^ 4) := by
    rw [← resInfty_map ι, hS2_map]
    exact resInfty_partial_fraction_finset rootsS (fun β ↦ (X - C (t₀ β)) ^ 4) U (V_S.map ι)
      (fun β _ ↦ ((Polynomial.monic_X_sub_C (t₀ β)).pow 4).ne_zero) hcop4 hU_spec
  -- Compute each local term via `resInfty_local_pole_order_4`.
  have hterm : ∀ β ∈ rootsS,
      resInfty (U β) ((X - C (t₀ β)) ^ 4) =
        (γ_val β / (w.eval₂ ι β + u_val β)) ^ 2 +
          ((t₀ β * ((Polynomial.hasseDeriv 2 r).eval₂ ι (t₀ β)) ^ 2 /
            ((Polynomial.hasseDeriv 3 r).eval₂ ι (t₀ β) * f_w.eval₂ ι (t₀ β))) ^ 2 +
            t₀ β * ((Polynomial.hasseDeriv 2 r).eval₂ ι (t₀ β)) ^ 2 /
              ((Polynomial.hasseDeriv 3 r).eval₂ ι (t₀ β) * f_w.eval₂ ι (t₀ β))) := by
    intro β hβ
    set P : L[X] := f_w.map ι
    set S_er : L[X] := ∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 2
    set Q : L[X] := C (ι c) * S_er * (R.comp (X ^ 2)).map ι
    have hP1 : Polynomial.hasseDeriv 1 P = (X - C (t₀ β)) ^ 2 * Q := by
      have h1 : Polynomial.hasseDeriv 1 f_w = C c * S.comp (X ^ 2) * R.comp (X ^ 2) := by
        rw [hasseDeriv_one_add_fourPowComp, Polynomial.hasseDeriv_one,
          derivative_eq_oddPart_comp_sq, hB, Polynomial.mul_comp, Polynomial.mul_comp,
          Polynomial.C_comp]
      rw [show P = f_w.map ι from rfl, Polynomial.hasseDeriv_map, h1, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C, hS_comp_map,
        ← Finset.mul_prod_erase rootsS (fun γ ↦ (X - C (t₀ γ)) ^ 2) hβ]
      ring
    have hfw_eval : P.eval (t₀ β) = (w.eval₂ ι β + u_val β) ^ 2 := by
      rw [show P = f_w.map ι from rfl, Polynomial.eval_map, Polynomial.eval₂_add,
        eval₂_fourPowComp, ht₀ β hβ, ← hu β hβ, CharTwo.add_sq, add_comm]
    have hP0 : P.eval (t₀ β) ≠ 0 := by
      rw [hfw_eval]
      exact pow_ne_zero 2 (hw_ne β hβ)
    -- Show `(hasseDeriv 3 P).eval (t₀ β) ≠ 0`.
    have hS_deriv_ne : (Polynomial.derivative (S.map ι)).eval β ≠ 0 := by
      rw [hsplitS, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum,
        Finset.sum_eq_single β]
      · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
          sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [Finset.prod_ne_zero_iff]
        intro γ hγ
        exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ).symm
      · intro γ _ hγβ
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hβ_er : β ∈ rootsS.erase γ := Finset.mem_erase.mpr ⟨hγβ.symm, hβ⟩
        rw [Finset.prod_eq_zero hβ_er (by simp), zero_mul]
      · intro hnot; exact absurd hβ hnot
    have hR_eval_ne : R.eval₂ ι β ≠ 0 := by
      obtain ⟨a, b, hab⟩ := hcopSR
      have hev := congrArg (Polynomial.eval₂ ι β) hab
      have hS0 : S.eval₂ ι β = 0 := by
        rw [← Polynomial.eval_map, hsplitS, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hβ (by simp)
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hS0,
        mul_zero, zero_add] at hev
      intro hR0
      rw [hR0, mul_zero] at hev
      exact zero_ne_one hev
    have hP3_eq : (Polynomial.hasseDeriv 3 P).eval (t₀ β) =
        ι c * (Polynomial.derivative (S.map ι)).eval β * R.eval₂ ι β := by
      rw [show P = f_w.map ι from rfl, Polynomial.hasseDeriv_map,
        hasseDeriv_three_add_fourPowComp, hasseDeriv_three_eq_derivative_oddPart_comp_sq,
        Polynomial.eval_map, Polynomial.eval₂_comp]
      simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, ht₀ β hβ]
      rw [← Polynomial.eval_map, ← Polynomial.derivative_map, hB, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C]
      have hS0 : (S.map ι).eval β = 0 := by
        rw [hsplitS, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hβ (by simp)
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hS0, mul_zero, add_zero,
        Polynomial.eval_map]
    have hP3 : (Polynomial.hasseDeriv 3 P).eval (t₀ β) ≠ 0 := by
      rw [hP3_eq]
      exact mul_ne_zero (mul_ne_zero ((map_ne_zero ι).mpr hc) hS_deriv_ne) hR_eval_ne
    -- Show `(X - C (t₀ β)) ^ 4 ∣ P * Q ^ 2 * U β - N12(P)`.
    have hU_local : (X - C (t₀ β)) ^ 4 ∣
        P * Q ^ 2 * U β - X ^ 3 * (Polynomial.hasseDeriv 2 P ^ 3 +
          Polynomial.hasseDeriv 1 P * Polynomial.hasseDeriv 2 P * Polynomial.hasseDeriv 3 P) := by
      have hN12_eq : X ^ 3 * (Polynomial.hasseDeriv 2 P ^ 3 +
          Polynomial.hasseDeriv 1 P * Polynomial.hasseDeriv 2 P * Polynomial.hasseDeriv 3 P) =
          N12.map ι := by
        simp only [P, Polynomial.hasseDeriv_map]
        rw [show f_w = r + fourPowComp w from rfl, hasseDeriv_one_add_fourPowComp,
          hasseDeriv_two_add_fourPowComp, hasseDeriv_three_add_fourPowComp]
        simp only [N12, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
      rw [hN12_eq]
      have hVS_map : ((S.comp (X ^ 2)) ^ 2).map ι ∣
          P * ((C c * R.comp (X ^ 2)) ^ 2).map ι * V_S.map ι - N12.map ι := by
        have hm := Polynomial.map_dvd ι hVS
        simpa only [P, Polynomial.map_sub, Polynomial.map_mul] using hm
      have hX4_dvd_S2 : (X - C (t₀ β)) ^ 4 ∣ ((S.comp (X ^ 2)) ^ 2).map ι := by
        rw [hS2_map]
        exact Finset.dvd_prod_of_mem _ hβ
      have h1 : (X - C (t₀ β)) ^ 4 ∣
          P * ((C c * R.comp (X ^ 2)) ^ 2).map ι * V_S.map ι - N12.map ι :=
        hX4_dvd_S2.trans hVS_map
      have hQ2_eq : Q ^ 2 = ((C c * R.comp (X ^ 2)) ^ 2).map ι *
          ∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4 := by
        have hS_er2 : S_er ^ 2 = ∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4 := by
          rw [show S_er = ∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 2 from rfl, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun γ _ ↦ by ring
        simp only [Q, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C]
        rw [← hS_er2]
        ring
      have h2 : (X - C (t₀ β)) ^ 4 ∣
          P * ((C c * R.comp (X ^ 2)) ^ 2).map ι *
            ((∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4) * U β - V_S.map ι) :=
        dvd_mul_of_dvd_right (hU_spec β hβ) _
      have hident : P * Q ^ 2 * U β - N12.map ι =
          P * ((C c * R.comp (X ^ 2)) ^ 2).map ι *
            ((∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4) * U β - V_S.map ι) +
            (P * ((C c * R.comp (X ^ 2)) ^ 2).map ι * V_S.map ι - N12.map ι) := by
        rw [hQ2_eq]
        ring
      rw [hident]
      exact dvd_add h2 h1
    rw [resInfty_local_pole_order_4 hP1 hP0 hP3 hU_local]
    have hf2_eq : (Polynomial.hasseDeriv 2 P).eval (t₀ β) =
        (Polynomial.hasseDeriv 2 r).eval₂ ι (t₀ β) := by
      rw [show P = f_w.map ι from rfl, Polynomial.hasseDeriv_map,
        hasseDeriv_two_add_fourPowComp, Polynomial.eval_map]
    have hf3_eq : (Polynomial.hasseDeriv 3 P).eval (t₀ β) =
        (Polynomial.hasseDeriv 3 r).eval₂ ι (t₀ β) := by
      rw [show P = f_w.map ι from rfl, Polynomial.hasseDeriv_map,
        hasseDeriv_three_add_fourPowComp, Polynomial.eval_map]
    have hf0_eq : P.eval (t₀ β) = f_w.eval₂ ι (t₀ β) := by
      rw [show P = f_w.map ι from rfl, Polynomial.eval_map]
    rw [hf2_eq, hf3_eq, hf0_eq]
    congr 1
    rw [← hf0_eq, hfw_eval, div_pow, hγ β hβ, div_div]
  -- Sum all local terms in characteristic 2.
  rw [hpf, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← CharTwo.sum_sq, ← CharTwo.sum_sq]

open Classical in
set_option maxHeartbeats 4000000 in
/-- Splitting of a monic squarefree polynomial over a perfect field into distinct linear factors
over an algebraically closed extension. -/
lemma monic_squarefree_splits_finset {F L : Type*} [Field F] [PerfectField F]
    [Field L] [Algebra F L] [IsAlgClosed L] {S : F[X]} (hSm : S.Monic) (hSsq : Squarefree S) :
    S.map (algebraMap F L) = ∏ β ∈ (S.map (algebraMap F L)).roots.toFinset, (X - C β) ∧
      (S.map (algebraMap F L)).roots.toFinset.card = S.natDegree := by
  let ι : F →+* L := algebraMap F L
  have hsep : S.Separable := PerfectField.separable_iff_squarefree.mpr hSsq
  have hnd : (S.map ι).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hsplits : (S.map ι).Splits := IsAlgClosed.splits (S.map ι)
  have hcard : (S.map ι).roots.card = S.natDegree := by
    rw [← hSm.natDegree_map ι]
    exact (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm
  have hprod : S.map ι = ((S.map ι).roots.map (fun β ↦ X - C β)).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hSm.map ι)
      (by rw [hcard, hSm.natDegree_map])).symm
  constructor
  · rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
    exact hprod
  · rw [Multiset.toFinset_card_of_nodup hnd, hcard]

open Classical in
set_option maxHeartbeats 4000000 in
/-- Frobenius `x ↦ x ^ (2 ^ a)` maps the root set of any polynomial `S ∈ F[X]` (`|F| = 2 ^ a`)
bijectively onto itself. -/
lemma frob_mem_roots_toFinset {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L]
    {S : F[X]} (hS : S ≠ 0) {β : L} (hβ : β ∈ (S.map (algebraMap F L)).roots.toFinset) :
    β ^ (2 ^ a) ∈ (S.map (algebraMap F L)).roots.toFinset := by
  have hSm_ne : S.map (algebraMap F L) ≠ 0 := fun h0 ↦
    hS (Polynomial.map_injective _ (algebraMap F L).injective (by simpa using h0))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hSm_ne, Polynomial.IsRoot, Polynomial.eval_map] at hβ ⊢
  rw [eval₂_pow_two_pow hcard, hβ, zero_pow (pow_ne_zero a (by norm_num : (2 : ℕ) ≠ 0))]

set_option maxHeartbeats 4000000 in
/-- Any sum `∑ β ∈ s, g β` over a finite set `s ⊆ L` closed under `x ↦ x ^ (2 ^ a)` where `g` is
Frobenius-equivariant is fixed by `x ↦ x ^ (2 ^ a)`. -/
lemma sum_pow_two_pow_eq_self_of_equivariant {L : Type*} [Field L] [CharP L 2]
    (a : ℕ) {s : Finset L} (hs : ∀ β ∈ s, β ^ (2 ^ a) ∈ s)
    (g : L → L) (hg : ∀ β ∈ s, (g β) ^ (2 ^ a) = g (β ^ (2 ^ a))) :
    (∑ β ∈ s, g β) ^ (2 ^ a) = ∑ β ∈ s, g β := by
  classical
  have hfinj : Function.Injective (fun x : L ↦ x ^ (2 ^ a)) := by
    intro x y hxy
    dsimp only at hxy
    have h0 : (x + y) ^ (2 ^ a) = 0 := by
      rw [add_pow_two_pow, hxy, CharTwo.add_self_eq_zero]
    have hxy0 : x + y = 0 := by
      have : ∀ k (z : L), z ^ (2 ^ k) = 0 → z = 0 := by
        intro k
        induction k with
        | zero => intro z hz; simpa using hz
        | succ k ih =>
          intro z hz
          rw [pow_succ, pow_mul, sq, mul_eq_zero, or_self] at hz
          exact ih z hz
      exact this a (x + y) h0
    exact CharTwo.add_eq_zero.mp hxy0
  have himg : s.image (fun β ↦ β ^ (2 ^ a)) = s := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hx
      exact hs β hβ
    · rw [Finset.card_image_of_injective s hfinj]
  rw [sum_pow_two_pow]
  calc ∑ β ∈ s, (g β) ^ (2 ^ a)
      = ∑ β ∈ s, g (β ^ (2 ^ a)) := Finset.sum_congr rfl hg
    _ = ∑ x ∈ s.image (fun β ↦ β ^ (2 ^ a)), g x :=
        (Finset.sum_image (fun β₁ _ β₂ _ h ↦ hfinj h)).symm
    _ = ∑ x ∈ s, g x := by rw [himg]

end LocalCubeLaw

open scoped Classical

/-- Canonical square root in an algebraically closed field `L`. -/
noncomputable def sqrtL {L : Type*} [Field L] [IsAlgClosed L] (x : L) : L :=
  (IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)).choose

set_option maxHeartbeats 4000000 in
lemma sqrtL_sq {L : Type*} [Field L] [IsAlgClosed L] (x : L) : (sqrtL x) ^ 2 = x :=
  (IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)).choose_spec

set_option maxHeartbeats 4000000 in
lemma sqrtL_sq_cancel {L : Type*} [Field L] [CharP L 2] [IsAlgClosed L] (x : L) :
    sqrtL (x ^ 2) = x :=
  sq_injective_char2 (sqrtL_sq (x ^ 2))

set_option maxHeartbeats 4000000 in
lemma sqrtL_pow_two_pow {L : Type*} [Field L] [CharP L 2] [IsAlgClosed L]
    (a : ℕ) (x : L) : (sqrtL x) ^ (2 ^ a) = sqrtL (x ^ (2 ^ a)) := by
  apply sq_injective_char2
  rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, sqrtL_sq, sqrtL_sq]

set_option maxHeartbeats 4000000 in
lemma sqrtL_injective {L : Type*} [Field L] [IsAlgClosed L] :
    Function.Injective (sqrtL (L := L)) := fun x y hxy ↦ by
  calc x = (sqrtL x) ^ 2 := (sqrtL_sq x).symm
    _ = (sqrtL y) ^ 2 := by rw [hxy]
    _ = y := sqrtL_sq y

set_option maxHeartbeats 4000000 in
lemma sqrtL_eq_zero_iff {L : Type*} [Field L] [IsAlgClosed L] (x : L) :
    sqrtL x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← sqrtL_sq x, h, zero_pow (by decide : 2 ≠ 0)]
  · rintro rfl
    have h := sqrtL_sq (0 : L)
    exact eq_zero_of_pow_eq_zero h

set_option maxHeartbeats 4000000 in
lemma psi2_eq_one_or_neg_one {F : Type*} [Field F] (a : ℕ) (x : F) :
    psi2 a x = 1 ∨ psi2 a x = -1 := by
  unfold psi2
  split_ifs <;> simp

set_option maxHeartbeats 4000000 in
lemma abs_psi2_eq_one {F : Type*} [Field F] (a : ℕ) (x : F) :
    |(psi2 a x : ℝ)| = 1 := by
  rcases psi2_eq_one_or_neg_one a x with h | h <;> simp [h]

set_option maxHeartbeats 4000000 in
lemma abs_moebius_le_one {F : Type*} [Field F] (f : F[X]) :
    |(moebius f : ℝ)| ≤ 1 := by
  classical
  unfold UniqueFactorizationMonoid.moebius
  split_ifs
  · push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · simp

set_option maxHeartbeats 4000000 in
lemma moebius_eq_zero_of_not_separable {F : Type*} [Field F] [Finite F] {f : F[X]}
    (h : ¬ f.Separable) : moebius f = 0 := by
  have hnsq : ¬ Squarefree f := fun hsq ↦ h (PerfectField.separable_iff_squarefree.mpr hsq)
  exact moebius_of_not_squarefree hnsq

set_option maxHeartbeats 4000000 in
lemma isCoprime_of_dvd_right' {R : Type*} [CommSemiring R] {a b c : R}
    (h : IsCoprime a b) (hd : c ∣ b) : IsCoprime a c := by
  rcases hd with ⟨k, rfl⟩
  exact h.of_mul_right_left

section EquivariantUntwistedFreezing

set_option maxHeartbeats 4000000 in
lemma moebius_eq_zero_of_not_isCoprime_powPart' {F : Type*} [Field F] [Finite F] [CharP F 2]
    {r Q_fr w0 v : F[X]} (hB : oddPart r ≠ 0)
    (hR_dvd : powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r) ∣ Q_fr)
    (hnotcop : ¬ IsCoprime (r + fourPowComp w0)
      ((powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r)).comp (Polynomial.X ^ 2))) :
    moebius (r + fourPowComp (w0 + Q_fr * v)) = 0 := by
  set B := oddPart r
  set c : F := B.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB
  set B_mon := C c⁻¹ * B
  have hB_mon : B_mon.Monic := by
    rw [show B_mon = C c⁻¹ * B from rfl, mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hB
  set S := sqfPart B_mon
  set R := powPart B_mon
  set f0 := r + fourPowComp w0
  set f_w := r + fourPowComp (w0 + Q_fr * v)
  have hR_dvd_diff : R.comp (Polynomial.X ^ 2) ∣ f_w - f0 := by
    have hdiff : f_w - f0 = fourPowComp (w0 + Q_fr * v) - fourPowComp w0 := by
      simp only [f_w, f0, add_sub_add_left_eq_sub]
    rw [hdiff]
    exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (comp_X_sq_sq_dvd_fourPowComp_sub hR_dvd)
  have hnotcop_w : ¬ IsCoprime f_w (R.comp (Polynomial.X ^ 2)) := by
    intro hcop_w
    exact hnotcop (isCoprime_of_dvd_sub hcop_w (by
      obtain ⟨q, hq⟩ := hR_dvd_diff; exact ⟨-q, by linear_combination -hq⟩))
  apply moebius_eq_zero_of_not_separable
  intro hsep
  have hderiv : Polynomial.derivative f_w =
      C c * S.comp (Polynomial.X ^ 2) * R.comp (Polynomial.X ^ 2) := by
    have hB_eq : B = C c * S * R := by
      rw [mul_assoc, sqfPart_mul_powPart hB_mon, show B_mon = C c⁻¹ * B from rfl,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [← Polynomial.hasseDeriv_one, hasseDeriv_one_add_fourPowComp, Polynomial.hasseDeriv_one,
      derivative_eq_oddPart_comp_sq, show oddPart r = B from rfl, hB_eq,
      Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
  rw [Polynomial.Separable, hderiv, IsCoprime.mul_right_iff] at hsep
  exact hnotcop_w hsep.2

set_option maxHeartbeats 4000000 in
/-- Frobenius-equivariant untwisted four-power sub-fibre freezing exposing the exact formula
for `(γ_val β) ^ 2` and non-vanishing of `(hasseDeriv 3 r)(sqrtL β)` (needed for Sum 2's
cubic collision bound!). -/
theorem moebius_fourPower_subfibre_eq_psi2_equivariant'
    {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] [IsAlgClosed L]
    {r Q_fr w0 : F[X]} (hr : r.Monic) (hB : oddPart r ≠ 0)
    (hR_dvd : powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r) ∣ Q_fr)
    (hw0 : w0.degree < (((r.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hcop0 : IsCoprime (r + fourPowComp w0)
      ((powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r)).comp (Polynomial.X ^ 2))) :
    let B := oddPart r
    let B_mon := C B.leadingCoeff⁻¹ * B
    let S := sqfPart B_mon
    let D := (r.natDegree + 3) / 4
    let e_inf := if Even r.natDegree then r.natDegree / 2 - 1 - B.natDegree + 1 else 0
    let rootsS := (S.map (algebraMap F L)).roots.toFinset
    ∃ (ε : ℤ) (γ_val u_val : L → L),
      (ε = 1 ∨ ε = -1) ∧
      (S.map (algebraMap F L) = ∏ β ∈ rootsS, (Polynomial.X - C β) ∧ rootsS.card = S.natDegree) ∧
      (∀ β ∈ rootsS, (u_val β) ^ 2 = r.eval₂ (algebraMap F L) (sqrtL β)) ∧
      (∀ β ∈ rootsS, (Polynomial.hasseDeriv 3 r).eval₂ (algebraMap F L) (sqrtL β) ≠ 0) ∧
      (∀ β ∈ rootsS, (γ_val β) ^ 2 =
        ((Polynomial.hasseDeriv 2 r).eval₂ (algebraMap F L) (sqrtL β)) ^ 3 /
          ((Polynomial.hasseDeriv 3 r).eval₂ (algebraMap F L) (sqrtL β)) ^ 2) ∧
      (∀ β ∈ rootsS, (u_val β) ^ (2 ^ a) = u_val (β ^ (2 ^ a))) ∧
      (∀ β ∈ rootsS, (γ_val β) ^ (2 ^ a) = γ_val (β ^ (2 ^ a))) ∧
      ∀ v : F[X], (Q_fr * v).degree < (((D - e_inf : ℕ) : WithBot ℕ)) →
        let w := w0 + Q_fr * v
        let f_w := r + fourPowComp w
        (f_w.Monic ∧ f_w.natDegree = r.natDegree) ∧
        (f_w.Separable ↔ ∀ β ∈ rootsS, w.eval₂ (algebraMap F L) β + u_val β ≠ 0) ∧
        (f_w.Separable → ∃ sum_F : F,
          algebraMap F L sum_F = ∑ β ∈ rootsS, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β) ∧
          moebius f_w = ε * psi2 a sum_F) := by
  have : CharP L 2 := charP_two_of_algebra' F
  let ι : F →+* L := algebraMap F L
  set B := oddPart r
  set c : F := B.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB
  set B_mon := C c⁻¹ * B
  have hB_mon : B_mon.Monic := by
    rw [show B_mon = C c⁻¹ * B from rfl, mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hB
  set S := sqfPart B_mon
  set R := powPart B_mon
  have hS_mon : S.Monic := sqfPart_monic B_mon
  have hS_sqf : Squarefree S := sqfPart_squarefree B_mon
  have hcopSR : IsCoprime S R := isCoprime_sqfPart_powPart B_mon
  have hB_eq : B = C c * S * R := by
    rw [mul_assoc, sqfPart_mul_powPart hB_mon, show B_mon = C c⁻¹ * B from rfl,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  set D := (r.natDegree + 3) / 4
  set e_inf := if Even r.natDegree then r.natDegree / 2 - 1 - B.natDegree + 1 else 0
  set rootsS := (S.map ι).roots.toFinset
  have hsplit_card := monic_squarefree_splits_finset (L := L) hS_mon hS_sqf
  have hsplitS : S.map ι = ∏ β ∈ rootsS, (Polynomial.X - C β) := hsplit_card.1
  let u_val : L → L := fun β ↦ sqrtL (r.eval₂ ι (sqrtL β))
  have hu : ∀ β, (u_val β) ^ 2 = r.eval₂ ι (sqrtL β) := fun β ↦ sqrtL_sq (L := L) _
  let γ_val : L → L := fun β ↦
    sqrtL (((Polynomial.hasseDeriv 2 r).eval₂ ι (sqrtL β)) ^ 3 /
      ((Polynomial.hasseDeriv 3 r).eval₂ ι (sqrtL β)) ^ 2)
  have hγ : ∀ β, (γ_val β) ^ 2 =
      ((Polynomial.hasseDeriv 2 r).eval₂ ι (sqrtL β)) ^ 3 /
        ((Polynomial.hasseDeriv 3 r).eval₂ ι (sqrtL β)) ^ 2 := fun β ↦ sqrtL_sq (L := L) _
  have ht₀_frob : ∀ β : L, (sqrtL β) ^ (2 ^ a) = sqrtL (β ^ (2 ^ a)) := fun β ↦
    sqrtL_pow_two_pow a β
  have hu_frob : ∀ β, (u_val β) ^ (2 ^ a) = u_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hu β, hu (β ^ (2 ^ a)),
      ← eval₂_pow_two_pow hcard, ht₀_frob β]
  have hpow_comm : ∀ (x : L) (k : ℕ), (x ^ k) ^ (2 ^ a) = (x ^ (2 ^ a)) ^ k := fun x k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]
  have hγ_frob : ∀ β, (γ_val β) ^ (2 ^ a) = γ_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hγ β, hγ (β ^ (2 ^ a)),
      div_pow, hpow_comm _ 3, hpow_comm _ 2,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ht₀_frob β]
  have hf3_ne : ∀ β ∈ rootsS, (Polynomial.hasseDeriv 3 r).eval₂ ι (sqrtL β) ≠ 0 := by
    intro β hβ
    have hS_deriv_ne : (Polynomial.derivative (S.map ι)).eval β ≠ 0 := by
      rw [hsplitS, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum,
        Finset.sum_eq_single β]
      · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
          sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [Finset.prod_ne_zero_iff]
        intro γ hγm; exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hγm).symm
      · intro γ _ hγβ
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hγβ.symm, hβ⟩) (by simp), zero_mul]
      · intro hnot; exact absurd hβ hnot
    have hR_eval_ne : R.eval₂ ι β ≠ 0 := by
      obtain ⟨x, y, hxy⟩ := hcopSR
      have hev := congrArg (Polynomial.eval₂ ι β) hxy
      have hS0 : S.eval₂ ι β = 0 := by
        rw [← Polynomial.eval_map, hsplitS, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hβ (by simp)
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hS0,
        mul_zero, zero_add] at hev
      intro hR0; rw [hR0, mul_zero] at hev; exact zero_ne_one hev
    have hS0 : (S.map ι).eval β = 0 := by
      rw [hsplitS, Polynomial.eval_prod]; exact Finset.prod_eq_zero hβ (by simp)
    rw [hasseDeriv_three_eq_derivative_oddPart_comp_sq, Polynomial.eval₂_comp]
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, sqrtL_sq β]
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, show oddPart r = B from rfl,
      hB_eq, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hS0, mul_zero, add_zero,
      Polynomial.eval_map]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero ι).mpr hc) hS_deriv_ne) hR_eval_ne
  set f0 := r + fourPowComp w0
  set f1 := Polynomial.hasseDeriv 1 r
  set N12 := Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
    f1 * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)
  set A_S := (S.comp (Polynomial.X ^ 2)) ^ 2
  set A_R := (C c * R.comp (Polynomial.X ^ 2)) ^ 2
  have hcop_AS_AR : IsCoprime A_S A_R :=
    IsCoprime.pow_left (IsCoprime.pow_right
      (IsCoprime.mul_right (isCoprime_C_right hc _) (isCoprime_comp_X_sq hcopSR)))
  have hcop_f0_AR : IsCoprime f0 A_R :=
    IsCoprime.pow_right (IsCoprime.mul_right (isCoprime_C_right hc f0) hcop0)
  have hVR0_ex : ∃ V_R0 : F[X], A_R ∣ f0 * A_S * V_R0 - N12 := by
    obtain ⟨x, y, hxy⟩ := (hcop_f0_AR.mul_left hcop_AS_AR).symm
    refine ⟨y * N12, -(x * N12), ?_⟩
    have hmul := congrArg (· * N12) hxy; linear_combination hmul
  obtain ⟨V_R0, hVR0⟩ := hVR0_ex
  set const_F : F :=
    ((Nat.choose r.natDegree 2 + Nat.choose r.natDegree 4 : ℕ) : F) +
      resInfty N12 (f0 * f1 ^ 2) + resInfty V_R0 A_R
  let ε : ℤ := (-1 : ℤ) ^ r.natDegree * psi2 a const_F
  refine ⟨ε, γ_val, u_val, ?_, hsplit_card, fun β _ ↦ hu β, hf3_ne, fun β _ ↦ hγ β,
    fun β _ ↦ hu_frob β, fun β _ ↦ hγ_frob β, ?_⟩
  · have h1 : (-1 : ℤ) ^ r.natDegree = 1 ∨ (-1 : ℤ) ^ r.natDegree = -1 := neg_one_pow_eq_or ℤ _
    have h2 : psi2 a const_F = 1 ∨ psi2 a const_F = -1 := psi2_eq_one_or_neg_one a const_F
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [ε, h1, h2]
  · intro v hv
    set w := w0 + Q_fr * v
    set f_w := r + fourPowComp w
    have hw_deg : w.degree < (D : WithBot ℕ) := by
      have hle : ((D - e_inf : ℕ) : WithBot ℕ) ≤ (D : WithBot ℕ) := by exact_mod_cast Nat.sub_le D e_inf
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hw0 (hv.trans_le hle))
    have hfw_mon_deg : f_w.Monic ∧ f_w.natDegree = r.natDegree := monic_add_fourPowComp hr hw_deg
    have hf1_eq : f1 = C c * S.comp (Polynomial.X ^ 2) * R.comp (Polynomial.X ^ 2) := by
      rw [show f1 = Polynomial.hasseDeriv 1 r from rfl, Polynomial.hasseDeriv_one,
        derivative_eq_oddPart_comp_sq, show oddPart r = B from rfl, hB_eq,
        Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
    have hfw_deriv : Polynomial.derivative f_w = f1 := by
      rw [← Polynomial.hasseDeriv_one, hasseDeriv_one_add_fourPowComp]
    have hcop_fw_R : IsCoprime f_w (R.comp (Polynomial.X ^ 2)) := by
      have hR2 : (R.comp (Polynomial.X ^ 2)) ^ 2 ∣ f_w - f0 := by
        have hdiff : f_w - f0 = fourPowComp w - fourPowComp w0 := by
          simp only [f_w, f0, add_sub_add_left_eq_sub]
        rw [hdiff]; exact comp_X_sq_sq_dvd_fourPowComp_sub hR_dvd
      exact isCoprime_of_dvd_sub hcop0 ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hR2)
    have hsep_iff : f_w.Separable ↔ ∀ β ∈ rootsS, w.eval₂ ι β + u_val β ≠ 0 := by
      rw [Polynomial.Separable, hfw_deriv, hf1_eq]
      have h1 : IsCoprime f_w (C c * S.comp (Polynomial.X ^ 2) * R.comp (Polynomial.X ^ 2)) ↔
          IsCoprime f_w (S.comp (Polynomial.X ^ 2)) := by
        rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
        have hc_cop : IsCoprime f_w (C c) := isCoprime_C_right hc f_w
        simp [hc_cop, hcop_fw_R]
      rw [h1, isCoprime_iff_map (L := L)]
      have hS_comp_map : (S.comp (Polynomial.X ^ 2)).map ι =
          ∏ β ∈ rootsS, (Polynomial.X - C (sqrtL β)) ^ 2 := by
        rw [Polynomial.map_comp, hsplitS, Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
        refine Finset.prod_congr rfl fun β _ ↦ ?_
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, CharTwo.sub_eq_add,
          CharTwo.sub_eq_add, CharTwo.add_sq, ← map_pow, sqrtL_sq β]
      rw [hS_comp_map, IsCoprime.prod_right_iff]
      refine forall₂_congr fun β _ ↦ ?_
      rw [IsCoprime.pow_right_iff (by decide : 0 < 2), isCoprime_X_sub_C_iff_eval_ne_zero,
        Polynomial.eval_map, Polynomial.eval₂_add, eval₂_fourPowComp,
        sqrtL_sq β, ← hu β, ← CharTwo.add_sq, add_comm, ne_eq, sq, mul_eq_zero, or_self]
    refine ⟨hfw_mon_deg, hsep_iff, ?_⟩
    intro hsep
    have hw_ne : ∀ β ∈ rootsS, w.eval₂ ι β + u_val β ≠ 0 := hsep_iff.mp hsep
    have hcop_fw_AS : IsCoprime f_w A_S := by
      have hS_cop : IsCoprime f_w (S.comp (Polynomial.X ^ 2)) := by
        have h1 : IsCoprime f_w (C c * S.comp (Polynomial.X ^ 2) * R.comp (Polynomial.X ^ 2)) := by
          rw [← hf1_eq, ← hfw_deriv]; exact hsep
        rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h1; exact h1.1.2
      exact hS_cop.pow_right
    have hcop_fw_AR : IsCoprime f_w A_R :=
      IsCoprime.pow_right (IsCoprime.mul_right (isCoprime_C_right hc f_w) hcop_fw_R)
    have hf1sq_eq : f1 ^ 2 = A_S * A_R := by simp only [A_S, A_R, hf1_eq]; ring
    obtain ⟨V, hV⟩ := exists_hasse_bezout_lift hsep
    have hV' : f1 ^ 2 ∣ f_w * V - N12 := by
      simpa only [hasseDeriv_one_add_fourPowComp, hasseDeriv_two_add_fourPowComp,
        hasseDeriv_three_add_fourPowComp] using hV
    obtain ⟨V_S, hVS⟩ : ∃ V_S : F[X], A_S ∣ f_w * A_R * V_S - N12 := by
      obtain ⟨x, y, hxy⟩ := (hcop_fw_AS.mul_left hcop_AS_AR.symm).symm
      exact ⟨y * N12, -(x * N12), by have hmul := congrArg (· * N12) hxy; linear_combination hmul⟩
    obtain ⟨V_R, hVR⟩ : ∃ V_R : F[X], A_R ∣ f_w * A_S * V_R - N12 := by
      obtain ⟨x, y, hxy⟩ := (hcop_fw_AR.mul_left hcop_AS_AR).symm
      exact ⟨y * N12, -(x * N12), by have hmul := congrArg (· * N12) hxy; linear_combination hmul⟩
    have hpf_V : resInfty V (f1 ^ 2) = resInfty V_S A_S + resInfty V_R A_R := by
      rw [hf1sq_eq]
      have hAS_ne : A_S ≠ 0 := ((monic_comp_X_sq hS_mon).pow 2).ne_zero
      have hAR_ne : A_R ≠ 0 :=
        pow_ne_zero 2 (mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
          (monic_comp_X_sq (powPart_monic B_mon)).ne_zero)
      have hAS_V : A_S ∣ A_R * V_S - V := by
        have h1 : A_S ∣ f_w * V - N12 := (dvd_mul_right A_S A_R).trans (hf1sq_eq ▸ hV')
        have h2 : A_S ∣ f_w * (A_R * V_S - V) := by
          rw [show f_w * (A_R * V_S - V) = (f_w * A_R * V_S - N12) - (f_w * V - N12) by ring]
          exact dvd_sub hVS h1
        exact hcop_fw_AS.symm.dvd_of_dvd_mul_left h2
      have hAR_V : A_R ∣ A_S * V_R - V := by
        have h1 : A_R ∣ f_w * V - N12 := (dvd_mul_left A_R A_S).trans (hf1sq_eq ▸ hV')
        have h2 : A_R ∣ f_w * (A_S * V_R - V) := by
          rw [show f_w * (A_S * V_R - V) = (f_w * A_S * V_R - N12) - (f_w * V - N12) by ring]
          exact dvd_sub hVR h1
        exact hcop_fw_AR.symm.dvd_of_dvd_mul_left h2
      exact resInfty_partial_fraction hcop_AS_AR hAS_ne hAR_ne hAS_V hAR_V
    have hVR_const : resInfty V_R A_R = resInfty V_R0 A_R :=
      resInfty_R_const_on_subfibre hc hcopSR hR_dvd hcop0 hVR0 hVR
    have hN12_const : resInfty N12 (f_w * f1 ^ 2) = resInfty N12 (f0 * f1 ^ 2) := by
      by_cases heven : Even r.natDegree
      · rcases heven with ⟨d, hd⟩
        have hdeg2d : r.natDegree = 2 * d := by omega
        have hB_le : B.natDegree ≤ d - 1 := by
          have hd_pos : 1 ≤ d := by
            by_contra hd0
            have hr1 : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr (by omega)
            apply hB; ext j; simp [B, hr1, coeff_oddPart, Polynomial.coeff_one]
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj; rw [coeff_oddPart]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        set g := d - 1 - B.natDegree
        have hg : B.natDegree = d - 1 - g := by omega
        have he_inf_eq : e_inf = g + 1 := by
          have hdiv2 : r.natDegree / 2 = d := by omega
          simp [e_inf, show Even r.natDegree from ⟨d, hd⟩, hdiv2, g]
        have hdiff_deg : (w - w0).degree < (((D - (g + 1) : ℕ) : WithBot ℕ)) := by
          rw [show w - w0 = Q_fr * v by simp [w], ← he_inf_eq]; exact hv
        exact resInfty_N12_const_even hr hdeg2d hB hg hw_deg hw0 hdiff_deg
      · have hodd : Odd r.natDegree := Nat.not_even_iff_odd.mp heven
        have hD_odd : (r.natDegree - 1) / 4 + 1 = D := by rcases hodd with ⟨d, hd⟩; omega
        rw [resInfty_N12_const_odd hr hodd (hD_odd.symm ▸ hw_deg),
          resInfty_N12_const_odd hr hodd (hD_odd.symm ▸ hw0)]
    have hlocal := resInfty_S_eq_sum_simple_poles hc hB_eq hcopSR hsplitS
      (fun β _ ↦ sqrtL_sq β) (fun β _ ↦ hu β) (fun β _ ↦ hγ β) hw_ne hVS
    set sum_L : L := ∑ β ∈ rootsS, γ_val β / (w.eval₂ ι β + u_val β)
    set y_L : L := ∑ β ∈ rootsS,
      sqrtL β * ((Polynomial.hasseDeriv 2 r).eval₂ ι (sqrtL β)) ^ 2 /
        ((Polynomial.hasseDeriv 3 r).eval₂ ι (sqrtL β) * f_w.eval₂ ι (sqrtL β))
    have hroots_frob : ∀ β ∈ rootsS, β ^ (2 ^ a) ∈ rootsS := fun β hβ ↦
      frob_mem_roots_toFinset hcard hS_mon.ne_zero hβ
    have hsum_fixed : sum_L ^ (2 ^ a) = sum_L := by
      refine sum_pow_two_pow_eq_self_of_equivariant a hroots_frob _ fun β _ ↦ ?_
      rw [div_pow, add_pow_two_pow, hγ_frob β, ← eval₂_pow_two_pow hcard, hu_frob β]
    have hy_fixed : y_L ^ (2 ^ a) = y_L := by
      refine sum_pow_two_pow_eq_self_of_equivariant a hroots_frob _ fun β _ ↦ ?_
      rw [div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 (2 ^ a), pow_mul,
        ht₀_frob β, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard,
        ← eval₂_pow_two_pow hcard, ht₀_frob β]
    obtain ⟨sum_F, hsum_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hsum_fixed
    obtain ⟨y_F, hy_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hy_fixed
    have hVS_eq_F : resInfty V_S A_S = sum_F ^ 2 + (y_F ^ 2 + y_F) := by
      apply ι.injective; change ι (resInfty V_S A_S) = ι (sum_F ^ 2 + (y_F ^ 2 + y_F))
      rw [map_add, map_add, map_pow, map_pow, hsum_F, hy_F]; exact hlocal
    refine ⟨sum_F, hsum_F, ?_⟩
    have hmoeb := moebius_eq_resInfty_formula hcard hfw_mon_deg.1 hsep hV
    have hmoeb' : moebius f_w = (-1 : ℤ) ^ r.natDegree *
        psi2 a (((Nat.choose r.natDegree 2 + Nat.choose r.natDegree 4 : ℕ) : F) +
          resInfty N12 (f_w * f1 ^ 2) + resInfty V (f1 ^ 2)) := by
      simpa only [f_w, f1, N12, hfw_mon_deg.2, hasseDeriv_one_add_fourPowComp,
        hasseDeriv_two_add_fourPowComp, hasseDeriv_three_add_fourPowComp] using hmoeb
    rw [hmoeb', hN12_const, hpf_V, hVR_const, hVS_eq_F]
    have harg : ((Nat.choose r.natDegree 2 + Nat.choose r.natDegree 4 : ℕ) : F) +
        resInfty N12 (f0 * f1 ^ 2) + (sum_F ^ 2 + (y_F ^ 2 + y_F) + resInfty V_R0 A_R) =
        const_F + (sum_F ^ 2 + (y_F ^ 2 + y_F)) := by simp only [const_F]; ring
    rw [harg,
      psi2_add a const_F _ (pow_two_pow_eq_self_of_card hcard _) (pow_two_pow_eq_self_of_card hcard _),
      psi2_add a (sum_F ^ 2) _ (pow_two_pow_eq_self_of_card hcard _) (pow_two_pow_eq_self_of_card hcard _),
      psi2_sq a sum_F (pow_two_pow_eq_self_of_card hcard _),
      psi2_artin_schreier a y_F (pow_two_pow_eq_self_of_card hcard _), mul_one, ← mul_assoc]

end EquivariantUntwistedFreezing

open Classical in
set_option maxHeartbeats 4000000 in
/-- **Master Untwisted Sub-Fibre Freezing Theorem**:
For a finite field `F` of characteristic `2` with `|F| = 2 ^ a`, an algebraically closed extension
`L / F`, monic `r ∈ F[X]` with `B = oddPart r ≠ 0`, `S = sqfPart (monic B)`, `R = powPart (monic B)`,
any multiple `Q_fr` of `R`, and any base `w0` with `deg w0 < D := (deg r + 3) / 4` and
`IsCoprime (r + fourPowComp w0) (R(X^2))`:
on the sub-fibre `w = w0 + Q_fr * v` with `deg(Q_fr * v) < D - e_∞`
(`e_∞ = 0` for odd `deg r`, `e_∞ = (deg r / 2 - 1 - deg B) + 1` for even `deg r`),
`moebius (r + fourPowComp w)` reduces to `ε * psi2 a sum_F` where `sum_F` lifts to a simple-pole
sum over the roots of `S`, with `ε ∈ {±1}` and poles/residues independent of `v`. -/
theorem moebius_fourPower_subfibre_eq_psi2 {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] [IsAlgClosed L]
    {r Q_fr w0 : F[X]} (hr : r.Monic) (hB : oddPart r ≠ 0)
    (hR_dvd : powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r) ∣ Q_fr)
    (hw0 : w0.degree < (((r.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hcop0 : IsCoprime (r + fourPowComp w0)
      ((powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r)).comp (X ^ 2))) :
    let B := oddPart r
    let B_mon := C B.leadingCoeff⁻¹ * B
    let S := sqfPart B_mon
    let D := (r.natDegree + 3) / 4
    let e_inf := if Even r.natDegree then r.natDegree / 2 - 1 - B.natDegree + 1 else 0
    let rootsS := (S.map (algebraMap F L)).roots.toFinset
    ∃ (ε : ℤ) (t₀ γ_val u_val : L → L),
      (ε = 1 ∨ ε = -1) ∧
      (S.map (algebraMap F L) = ∏ β ∈ rootsS, (X - C β) ∧ rootsS.card = S.natDegree) ∧
      (∀ β ∈ rootsS, (t₀ β) ^ 2 = β) ∧
      (∀ β ∈ rootsS, (u_val β) ^ 2 = r.eval₂ (algebraMap F L) (t₀ β)) ∧
      (∀ β ∈ rootsS, (γ_val β = 0 ↔ (Polynomial.hasseDeriv 2 r).eval₂ (algebraMap F L) (t₀ β) = 0)) ∧
      ∀ v : F[X], (Q_fr * v).degree < (((D - e_inf : ℕ) : WithBot ℕ)) →
        let w := w0 + Q_fr * v
        let f_w := r + fourPowComp w
        (f_w.Monic ∧ f_w.natDegree = r.natDegree) ∧
        (f_w.Separable ↔ ∀ β ∈ rootsS, w.eval₂ (algebraMap F L) β + u_val β ≠ 0) ∧
        (f_w.Separable → ∃ sum_F : F,
          algebraMap F L sum_F = ∑ β ∈ rootsS, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β) ∧
          moebius f_w = ε * psi2 a sum_F) := by
  obtain ⟨ε,γ,u,hε,hS,hu,h3,hγ,_,_,hw⟩ :=
    moebius_fourPower_subfibre_eq_psi2_equivariant' (L:=L) hcard hr hB hR_dvd hw0 hcop0
  refine ⟨ε,sqrtL,γ,u,hε,hS,fun β _ => sqrtL_sq β,hu,?_,hw⟩
  intro β hβ
  rw [← pow_eq_zero_iff (n:=2) (by decide),hγ β hβ,div_eq_zero_iff,
    pow_eq_zero_iff (by decide : 3 ≠ 0),pow_eq_zero_iff (by decide : 2 ≠ 0),or_iff_left (h3 β hβ)]

end ChowlaAndTwinPrimeOverFqT
end
