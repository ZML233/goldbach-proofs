import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.QuarticFieldInvariants
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Quartic Number Field Unit Group Modulo Squares and Selmer Bound

Proves unitRank_K, torsion_eq_one_or_neg_one, unit_sq_span, selmer_S_span,
selmer_bound_four, and selmer_bound_four_alpha.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial NumberField

/-! ## Section 4: Unit Group Modulo Squares and `selmer_bound_four` -/

theorem unitRank_K : NumberField.Units.rank K = 2 := by
  rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    nrRealPlaces_K, nrComplexPlaces_K]

theorem torsion_eq_one_or_neg_one (x : NumberField.Units.torsion K) :
    (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 := by
  by_cases hc : 2 < orderOf (x : (𝓞 K)ˣ)
  · exfalso
    have horder_eq : orderOf ((x : (𝓞 K)ˣ) : K) = orderOf (x : (𝓞 K)ˣ) := by
      have h1 := orderOf_injective (algebraMap (𝓞 K) K).toMonoidHom
        NumberField.RingOfIntegers.coe_injective ((x : (𝓞 K)ˣ) : 𝓞 K)
      rw [← orderOf_units]
      exact h1
    have horder : 2 < orderOf ((x : (𝓞 K)ˣ) : K) := horder_eq ▸ hc
    have hprim : IsPrimitiveRoot ((x : (𝓞 K)ˣ) : K) (orderOf ((x : (𝓞 K)ˣ) : K)) :=
      IsPrimitiveRoot.orderOf _
    have h0 := NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt horder hprim
    rw [nrRealPlaces_K] at h0
    omega
  · push Not at hc
    interval_cases hi : orderOf (x : (𝓞 K)ˣ)
    · exfalso
      have hpos := orderOf_pos_iff.mpr ((CommGroup.mem_torsion x.1).mp x.2)
      omega
    · exact Or.inl (orderOf_eq_one_iff.mp hi)
    · right
      have h2 : orderOf ((x : (𝓞 K)ˣ) : 𝓞 K) = 2 := by rwa [orderOf_units]
      have hneg := (CharP.orderOf_eq_two_iff 0 (by decide)).mp h2
      apply Units.ext
      exact hneg

private noncomputable def unitSig (u : (𝓞 K)ˣ) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (sgnR1 (u : K), sgnR2 (u : K), chi1 (u : K))

private lemma unitSig_mul (u v : (𝓞 K)ˣ) :
    unitSig (u * v) = unitSig u + unitSig v := by
  have hu : (u : K) ≠ 0 := NumberField.Units.coe_ne_zero u
  have hv : (v : K) ≠ 0 := NumberField.Units.coe_ne_zero v
  simp only [unitSig, NumberField.Units.coe_mul, sgnR1_mul hu hv, sgnR2_mul hu hv, chi1_mul hu hv]
  rfl

private lemma unitSig_sq (u : (𝓞 K)ˣ) : unitSig (u ^ 2) = 0 := by
  have hu : (u : K) ≠ 0 := NumberField.Units.coe_ne_zero u
  simp only [unitSig, NumberField.Units.coe_pow, sgnR1_sq hu, sgnR2_sq hu, chi1_sq hu]
  rfl

private lemma unitSig_one : unitSig 1 = 0 := by
  have h := unitSig_sq (1 : (𝓞 K)ˣ)
  simpa using h

private lemma zmod2_add_eq_zero_iff : ∀ x y : ZMod 2, x + y = 0 → y = x := by
  decide

private lemma unitSig_inv (u : (𝓞 K)ˣ) : unitSig u⁻¹ = unitSig u := by
  have h := unitSig_mul u u⁻¹
  rw [mul_inv_cancel, unitSig_one] at h
  rcases h1 : unitSig u with ⟨a, b, c⟩
  rcases h2 : unitSig u⁻¹ with ⟨a', b', c'⟩
  rw [h1, h2] at h
  have h' : (a + a', b + b', c + c') = (0, 0, 0) := h.symm
  rcases Prod.ext_iff.mp h' with ⟨ha, hbc⟩
  rcases Prod.ext_iff.mp hbc with ⟨hb, hc⟩
  rw [zmod2_add_eq_zero_iff a a' ha, zmod2_add_eq_zero_iff b b' hb, zmod2_add_eq_zero_iff c c' hc]

private lemma unitSig_u0 : unitSig u0 = (1, 1, 0) := by
  change (sgnR1 ((u0 : 𝓞 K) : K), sgnR2 ((u0 : 𝓞 K) : K), chi1 ((u0 : 𝓞 K) : K)) = (1, 1, 0)
  rw [coe_u0, sgnR1, sgnR2, ite_eq_left embR1_b0_neg, ite_eq_left embR2_b0_neg, b0, chi1_neg_one]

private lemma unitSig_u1 : unitSig u1 = (1, 0, 1) := by
  have hnot2 : ¬ embR2 b1 < 0 := not_lt.mpr embR2_b1_pos.le
  change (sgnR1 ((u1 : 𝓞 K) : K), sgnR2 ((u1 : 𝓞 K) : K), chi1 ((u1 : 𝓞 K) : K)) = (1, 0, 1)
  rw [coe_u1, sgnR1, sgnR2, ite_eq_left embR1_b1_neg, ite_eq_right hnot2, b1, chi1_theta]

private lemma unitSig_u2 : unitSig u2 = (0, 1, 0) := by
  have hnot1 : ¬ embR1 b2 < 0 := not_lt.mpr embR1_b2_pos.le
  change (sgnR1 ((u2 : 𝓞 K) : K), sgnR2 ((u2 : 𝓞 K) : K), chi1 ((u2 : 𝓞 K) : K)) = (0, 1, 0)
  rw [coe_u2, sgnR1, sgnR2, ite_eq_right hnot1, ite_eq_left embR2_b2_neg, chi1_b2]

private noncomputable def basisUnitProd (e : Bool × Bool × Bool) : (𝓞 K)ˣ :=
  u0 ^ e.1.toNat * u1 ^ e.2.1.toNat * u2 ^ e.2.2.toNat

private lemma unitSig_basisUnitProd (e : Bool × Bool × Bool) :
    unitSig (basisUnitProd e) =
      ((if e.1 then 1 else 0) + (if e.2.1 then 1 else 0),
       (if e.1 then 1 else 0) + (if e.2.2 then 1 else 0),
       if e.2.1 then 1 else 0) := by
  rcases e with ⟨e0, e1, e2⟩
  simp only [basisUnitProd, unitSig_mul]
  cases e0 <;> cases e1 <;> cases e2 <;>
    simp [unitSig_one, unitSig_u0, unitSig_u1, unitSig_u2, zmod2_add_self]
  rfl

private lemma surjective_unitSig_basisUnitProd :
    Function.Surjective (fun e => unitSig (basisUnitProd e)) := by
  intro ⟨x, y, z⟩
  have h : ∃ e : Bool × Bool × Bool,
      ((if e.1 then (1 : ZMod 2) else 0) + (if e.2.1 then 1 else 0),
       (if e.1 then (1 : ZMod 2) else 0) + (if e.2.2 then 1 else 0),
       if e.2.1 then (1 : ZMod 2) else 0) = (x, y, z) := by
    revert x y z
    decide
  obtain ⟨e, he⟩ := h
  refine ⟨e, ?_⟩
  dsimp only
  rw [unitSig_basisUnitProd, he]

private lemma exists_fundProd_mul_sq (u : (𝓞 K)ˣ) :
    let g0 := NumberField.Units.fundSystem K ⟨0, by rw [unitRank_K]; decide⟩
    let g1 := NumberField.Units.fundSystem K ⟨1, by rw [unitRank_K]; decide⟩
    ∃ (a : Bool × Bool × Bool) (w : (𝓞 K)ˣ),
      u = u0 ^ a.1.toNat * g0 ^ a.2.1.toNat * g1 ^ a.2.2.toNat * w ^ 2 := by
  intro g0 g1
  obtain ⟨⟨ζ, f⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  dsimp only at hu
  have hprod : (∏ i : Fin (NumberField.Units.rank K), NumberField.Units.fundSystem K i ^ f i) =
      g0 ^ f ⟨0, by rw [unitRank_K]; decide⟩ * g1 ^ f ⟨1, by rw [unitRank_K]; decide⟩ := by
    have heq : (Finset.univ : Finset (Fin (NumberField.Units.rank K))) =
        {⟨0, by rw [unitRank_K]; decide⟩, ⟨1, by rw [unitRank_K]; decide⟩} := by
      ext ⟨i, hi⟩
      rw [unitRank_K] at hi
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]
      omega
    rw [heq, Finset.prod_pair]
    intro h
    have h01 := congrArg Fin.val h
    simp at h01
  rw [hprod] at hu
  set n0 := f ⟨0, by rw [unitRank_K]; decide⟩
  set n1 := f ⟨1, by rw [unitRank_K]; decide⟩
  have hn0 : n0 = (if Even n0 then 0 else 1) + (n0 / 2) * 2 := by
    split_ifs with h
    · obtain ⟨k, hk⟩ := h; omega
    · rw [Int.not_even_iff_odd] at h; obtain ⟨k, hk⟩ := h; omega
  have hn1 : n1 = (if Even n1 then 0 else 1) + (n1 / 2) * 2 := by
    split_ifs with h
    · obtain ⟨k, hk⟩ := h; omega
    · rw [Int.not_even_iff_odd] at h; obtain ⟨k, hk⟩ := h; omega
  have hζ : ∃ a0 : Bool, (ζ : (𝓞 K)ˣ) = u0 ^ a0.toNat := by
    rcases torsion_eq_one_or_neg_one ζ with h1 | hneg
    · exact ⟨false, by simpa using h1⟩
    · exact ⟨true, by simpa [u0] using hneg⟩
  obtain ⟨a0, ha0⟩ := hζ
  let a1 : Bool := decide (¬ Even n0)
  let a2 : Bool := decide (¬ Even n1)
  refine ⟨(a0, a1, a2), g0 ^ (n0 / 2) * g1 ^ (n1 / 2), ?_⟩
  have hg0 : g0 ^ n0 = g0 ^ a1.toNat * (g0 ^ (n0 / 2)) ^ 2 := by
    conv_lhs => rw [hn0]
    rw [zpow_add, zpow_mul]
    congr 1
    by_cases h : Even n0
    · simp [a1, h]
    · simp [a1, h]
  have hg1 : g1 ^ n1 = g1 ^ a2.toNat * (g1 ^ (n1 / 2)) ^ 2 := by
    conv_lhs => rw [hn1]
    rw [zpow_add, zpow_mul]
    congr 1
    by_cases h : Even n1
    · simp [a2, h]
    · simp [a2, h]
  rw [hu, ha0, hg0, hg1, mul_pow]
  dsimp only
  calc
    u0 ^ a0.toNat * (g0 ^ a1.toNat * (g0 ^ (n0 / 2)) ^ 2 * (g1 ^ a2.toNat * (g1 ^ (n1 / 2)) ^ 2))
        = u0 ^ a0.toNat * (g0 ^ a1.toNat * (g1 ^ a2.toNat * ((g0 ^ (n0 / 2)) ^ 2 * (g1 ^ (n1 / 2)) ^ 2))) := by
          congr 1
          simp only [mul_assoc]
          congr 1
          exact mul_left_comm _ _ _
    _ = u0 ^ a0.toNat * g0 ^ a1.toNat * g1 ^ a2.toNat *
            ((g0 ^ (n0 / 2)) ^ 2 * (g1 ^ (n1 / 2)) ^ 2) := by
          simp only [mul_assoc]

/-- Every unit of `𝓞 K` is a square times a subset product of `{-1, θ, -θ^3 + 3 θ - 3}`. -/
theorem unit_sq_span (u : (𝓞 K)ˣ) :
    ∃ (e0 e1 e2 : Bool) (v : (𝓞 K)ˣ),
      u = u0 ^ e0.toNat * u1 ^ e1.toNat * u2 ^ e2.toNat * v ^ 2 := by
  let g0 := NumberField.Units.fundSystem K ⟨0, by rw [unitRank_K]; decide⟩
  let g1 := NumberField.Units.fundSystem K ⟨1, by rw [unitRank_K]; decide⟩
  let fundProd : Bool × Bool × Bool → (𝓞 K)ˣ :=
    fun a => u0 ^ a.1.toNat * g0 ^ a.2.1.toNat * g1 ^ a.2.2.toNat
  have hfund_surj : Function.Surjective (fun a => unitSig (fundProd a)) := by
    intro s
    obtain ⟨e, he⟩ := surjective_unitSig_basisUnitProd s
    obtain ⟨a, w, haw⟩ := exists_fundProd_mul_sq (basisUnitProd e)
    refine ⟨a, ?_⟩
    have hsig := congrArg unitSig haw
    rw [unitSig_mul, unitSig_sq, add_zero] at hsig
    change unitSig (u0 ^ a.1.toNat * g0 ^ a.2.1.toNat * g1 ^ a.2.2.toNat) = s
    rw [← hsig]
    exact he
  have hcard : Fintype.card (Bool × Bool × Bool) = Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) := by
    decide
  have hfund_inj : Function.Injective (fun a => unitSig (fundProd a)) :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hfund_surj, hcard⟩).1
  obtain ⟨e, he⟩ := surjective_unitSig_basisUnitProd (unitSig u)
  dsimp only at he
  obtain ⟨a, w, haw⟩ := exists_fundProd_mul_sq (u * (basisUnitProd e)⁻¹)
  have ha_sig : unitSig (fundProd a) = unitSig (fundProd (false, false, false)) := by
    have h1 := congrArg unitSig haw
    rw [unitSig_mul, unitSig_mul, unitSig_sq, add_zero, unitSig_inv, he] at h1
    have hzero : unitSig u + unitSig u = 0 := by
      rcases unitSig u with ⟨x, y, z⟩
      exact Prod.ext (zmod2_add_self x) (Prod.ext (zmod2_add_self y) (zmod2_add_self z))
    rw [hzero] at h1
    have hfff : fundProd (false, false, false) = 1 := by simp [fundProd]
    rw [hfff, unitSig_one]
    exact h1.symm
  have ha_eq : a = (false, false, false) := hfund_inj ha_sig
  rw [ha_eq] at haw
  have hfff : fundProd (false, false, false) = 1 := by simp [fundProd]
  change u * (basisUnitProd e)⁻¹ = fundProd (false, false, false) * w ^ 2 at haw
  rw [hfff, one_mul] at haw
  refine ⟨e.1, e.2.1, e.2.2, w, ?_⟩
  calc
    u = (u * (basisUnitProd e)⁻¹) * basisUnitProd e := by group
    _ = w ^ 2 * basisUnitProd e := by rw [haw]
    _ = basisUnitProd e * w ^ 2 := mul_comm _ _

private lemma vPiO_associated {p q a : 𝓞 K} (hp : Prime p) (ha : a ≠ 0) (hass : Associated p q) :
    vPiO q a = vPiO p a := by
  have hq : Prime q := hass.prime hp
  obtain ⟨u, rfl⟩ := hass
  have hdvd_iff : ∀ k : ℕ, (p * (u : 𝓞 K)) ^ k ∣ a ↔ p ^ k ∣ a := by
    intro k
    rw [mul_pow]
    exact Units.mul_right_dvd (u := u ^ k)
  have hle1 : vPiO (p * (u : 𝓞 K)) a ≤ vPiO p a := by
    have h1 := (hdvd_iff (vPiO (p * (u : 𝓞 K)) a)).mp (pow_multiplicity_dvd _ a)
    exact (finiteMultiplicity_of_prime hp ha).le_multiplicity_of_pow_dvd h1
  have hle2 : vPiO p a ≤ vPiO (p * (u : 𝓞 K)) a := by
    have h1 := (hdvd_iff (vPiO p a)).mpr (pow_multiplicity_dvd p a)
    exact (finiteMultiplicity_of_prime hq ha).le_multiplicity_of_pow_dvd h1
  omega

private lemma factor_even_primes_OK (n : 𝓞 K) (hn : n ≠ 0)
    (heven : ∀ p : 𝓞 K, Prime p → ¬ Associated p pi2O → ¬ Associated p pi43O → Even (vPiO p n)) :
    ∃ (u : (𝓞 K)ˣ) (e3 e4 : Bool) (t : 𝓞 K), t ≠ 0 ∧
      n = (u : 𝓞 K) * pi2O ^ e3.toNat * pi43O ^ e4.toNat * t ^ 2 := by
  obtain ⟨m1, hm1_ne, hm1_ndvd2, hn_eq1⟩ := exists_eq_pow_mul_not_dvd prime_pi2O hn
  obtain ⟨m, hm_ne, hm_ndvd43, hm1_eq⟩ := exists_eq_pow_mul_not_dvd prime_pi43O hm1_ne
  have hm_ndvd2 : ¬ pi2O ∣ m := fun hd => hm1_ndvd2 (hm1_eq ▸ dvd_mul_of_dvd_right hd _)
  have hmeven : ∀ p : 𝓞 K, Prime p → Even (vPiO p m) := by
    intro p hp
    by_cases h2 : Associated p pi2O
    · rw [vPiO_associated prime_pi2O hm_ne h2.symm, (vPiO_eq_zero_iff prime_pi2O hm_ne).mpr hm_ndvd2]
      exact ⟨0, rfl⟩
    · by_cases h43 : Associated p pi43O
      · rw [vPiO_associated prime_pi43O hm_ne h43.symm,
          (vPiO_eq_zero_iff prime_pi43O hm_ne).mpr hm_ndvd43]
        exact ⟨0, rfl⟩
      · have hv_n := heven p hp h2 h43
        have hn_m : n = pi2O ^ vPiO pi2O n * (pi43O ^ vPiO pi43O m1 * m) := by
          calc
            n = pi2O ^ vPiO pi2O n * m1 := hn_eq1
            _ = pi2O ^ vPiO pi2O n * (pi43O ^ vPiO pi43O m1 * m) := by rw [← hm1_eq]
        have hndvd_p2 : ¬ p ∣ pi2O := by
          rintro ⟨c, hc⟩
          rcases prime_pi2O.irreducible.isUnit_or_isUnit hc with hu | hu
          · exact hp.not_isUnit hu
          · exact h2 ⟨hu.unit, hc.symm⟩
        have hndvd_p43 : ¬ p ∣ pi43O := by
          rintro ⟨c, hc⟩
          rcases prime_pi43O.irreducible.isUnit_or_isUnit hc with hu | hu
          · exact hp.not_isUnit hu
          · exact h43 ⟨hu.unit, hc.symm⟩
        have hv1 : vPiO p (pi2O ^ vPiO pi2O n) = 0 := by
          rw [vPiO_pow hp prime_pi2O.ne_zero, (vPiO_eq_zero_iff hp prime_pi2O.ne_zero).mpr hndvd_p2,
            mul_zero]
        have hv2 : vPiO p (pi43O ^ vPiO pi43O m1) = 0 := by
          rw [vPiO_pow hp prime_pi43O.ne_zero, (vPiO_eq_zero_iff hp prime_pi43O.ne_zero).mpr hndvd_p43,
            mul_zero]
        have hvn_eq : vPiO p n = vPiO p m := by
          rw [hn_m, vPiO_mul hp (pow_ne_zero _ prime_pi2O.ne_zero)
              (mul_ne_zero (pow_ne_zero _ prime_pi43O.ne_zero) hm_ne),
            vPiO_mul hp (pow_ne_zero _ prime_pi43O.ne_zero) hm_ne, hv1, hv2, zero_add, zero_add]
        rwa [← hvn_eq]
  have hsquare : ∀ (N : ℕ) (x : 𝓞 K), x ≠ 0 →
      Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K))) ≤ N →
      (∀ p : 𝓞 K, Prime p → Even (vPiO p x)) →
      ∃ (u : (𝓞 K)ˣ) (t : 𝓞 K), t ≠ 0 ∧ x = (u : 𝓞 K) * t ^ 2 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro x hx hN hxeven
      by_cases hu : IsUnit x
      · exact ⟨hu.unit, 1, one_ne_zero, by simp⟩
      · obtain ⟨p, hpirr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hx
        have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
        have hpos : 1 ≤ vPiO p x :=
          multiplicity_pos_of_dvd hpdvd (finiteMultiplicity_of_prime hp hx)
        have hpeven := hxeven p hp
        have hge2 : 2 ≤ vPiO p x := by
          obtain ⟨k, hk⟩ := hpeven
          omega
        have hp2dvd : p ^ 2 ∣ x := (pow_dvd_pow p hge2).trans (pow_multiplicity_dvd p x)
        obtain ⟨x', hx'⟩ := hp2dvd
        have hx'0 : x' ≠ 0 := by rintro rfl; simp at hx'; exact hx hx'
        have hnorm_p : 2 ≤ Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) := by
          have hne0 : Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) ≠ 0 := by
            intro h0
            exact hp.ne_zero (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h0))
          have hne1 : Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) ≠ 1 := by
            intro h1
            exact hp.not_isUnit (Ideal.span_singleton_eq_top.mp (Ideal.absNorm_eq_one_iff.mp h1))
          omega
        have hnorm_x' : Ideal.absNorm (Ideal.span ({x'} : Set (𝓞 K))) <
            Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K))) := by
          have hmul : Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K))) =
              Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) ^ 2 *
                Ideal.absNorm (Ideal.span ({x'} : Set (𝓞 K))) := by
            rw [hx', ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
              map_mul, map_pow]
          have hpos' : 0 < Ideal.absNorm (Ideal.span ({x'} : Set (𝓞 K))) := by
            rw [Nat.pos_iff_ne_zero]
            intro h0
            exact hx'0 (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h0))
          have hsq4 : 4 ≤ Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) ^ 2 := by nlinarith
          nlinarith
        have hx'even : ∀ q : 𝓞 K, Prime q → Even (vPiO q x') := by
          intro q hq
          have hvx := hxeven q hq
          rw [hx', vPiO_mul hq (pow_ne_zero 2 hp.ne_zero) hx'0,
            vPiO_pow hq hp.ne_zero] at hvx
          obtain ⟨k, hk⟩ := hvx
          exact ⟨k - vPiO q p, by omega⟩
        obtain ⟨u, t', ht'0, hux'⟩ := ih _ (lt_of_lt_of_le hnorm_x' hN) x' hx'0 le_rfl hx'even
        refine ⟨u, p * t', mul_ne_zero hp.ne_zero ht'0, ?_⟩
        rw [hx', hux']
        ring
  obtain ⟨u, t0, ht0, hm_eq⟩ := hsquare _ m hm_ne le_rfl hmeven
  set k2 := vPiO pi2O n
  set k43 := vPiO pi43O m1
  let e3 : Bool := decide (¬ Even k2)
  let e4 : Bool := decide (¬ Even k43)
  have hk2 : k2 = e3.toNat + 2 * (k2 / 2) := by
    by_cases h : Even k2
    · have he3 : e3 = false := by simp [e3, h]
      obtain ⟨j, hj⟩ := h
      rw [he3]
      simp only [Bool.toNat_false]
      omega
    · have he3 : e3 = true := by simp [e3, h]
      rw [Nat.not_even_iff_odd] at h
      obtain ⟨j, hj⟩ := h
      rw [he3]
      simp only [Bool.toNat_true]
      omega
  have hk43 : k43 = e4.toNat + 2 * (k43 / 2) := by
    by_cases h : Even k43
    · have he4 : e4 = false := by simp [e4, h]
      obtain ⟨j, hj⟩ := h
      rw [he4]
      simp only [Bool.toNat_false]
      omega
    · have he4 : e4 = true := by simp [e4, h]
      rw [Nat.not_even_iff_odd] at h
      obtain ⟨j, hj⟩ := h
      rw [he4]
      simp only [Bool.toNat_true]
      omega
  refine ⟨u, e3, e4, pi2O ^ (k2 / 2) * pi43O ^ (k43 / 2) * t0,
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ prime_pi2O.ne_zero) (pow_ne_zero _ prime_pi43O.ne_zero)) ht0, ?_⟩
  rw [hn_eq1, hm1_eq, hm_eq]
  conv_lhs => rw [hk2, hk43]
  simp only [pow_add, pow_mul]
  ring

/-- Every nonzero `x : K` with even valuation outside `{π₂, π₄₃}` is a square times a subset
    product of `{b0, b1, b2, b3, b4}`. -/
theorem selmer_S_span {x : K} (hx : x ≠ 0)
    (heven : ∀ p : 𝓞 K, Prime p → ¬ Associated p pi2O → ¬ Associated p pi43O → Even (vPi p x)) :
    ∃ (e0 e1 e2 e3 e4 : Bool) (y : K), y ≠ 0 ∧
      x = b0 ^ e0.toNat * b1 ^ e1.toNat * b2 ^ e2.toNat * b3 ^ e3.toNat * b4 ^ e4.toNat * y ^ 2 := by
  obtain ⟨a, c, hc, hx_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx_eq; exact hx hx_eq.symm
  set n : 𝓞 K := a * c
  have hn0 : n ≠ 0 := mul_ne_zero ha0 hc0
  have hneven : ∀ p : 𝓞 K, Prime p → ¬ Associated p pi2O → ¬ Associated p pi43O → Even (vPiO p n) := by
    intro p hp h2 h43
    have hpx := heven p hp h2 h43
    rw [← hx_eq, vPi_div hp ha0 hc0] at hpx
    have hvn : (vPiO p n : ℤ) = ((vPiO p a : ℤ) - (vPiO p c : ℤ)) + 2 * (vPiO p c : ℤ) := by
      simp only [n, vPiO_mul hp ha0 hc0]; push_cast; ring
    obtain ⟨k, hk⟩ := hpx
    have hevZ : Even (vPiO p n : ℤ) := ⟨k + (vPiO p c : ℤ), by linarith⟩
    obtain ⟨j, hj⟩ := hevZ
    exact ⟨j.toNat, by omega⟩
  obtain ⟨u, e3, e4, t, ht0, hn_eq⟩ := factor_even_primes_OK n hn0 hneven
  obtain ⟨e0, e1, e2, v, hu_eq⟩ := unit_sq_span u
  have hcK : (c : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hc0
  have htK : (t : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ht0
  have hvK : ((v : 𝓞 K) : K) ≠ 0 := NumberField.Units.coe_ne_zero v
  refine ⟨e0, e1, e2, e3, e4, ((v : 𝓞 K) : K) * (t : K) / (c : K),
    div_ne_zero (mul_ne_zero hvK htK) hcK, ?_⟩
  have hnK := congrArg (algebraMap (𝓞 K) K) hn_eq
  rw [hu_eq] at hnK
  simp only [n, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    coe_u0, coe_u1, coe_u2, coe_pi2O, coe_pi43O] at hnK
  rw [← hx_eq]
  change (a : K) / (c : K) = _
  rw [b3_eq_pi2, b4_eq_pi43]
  field_simp [hcK]
  have hnK' : (a : K) * (c : K) =
      b0 ^ e0.toNat * b1 ^ e1.toNat * b2 ^ e2.toNat * ((v : 𝓞 K) : K) ^ 2 *
        pi2 ^ e3.toNat * pi43 ^ e4.toNat * (t : K) ^ 2 := by
    simpa only [NumberField.RingOfIntegers.coe_eq_algebraMap, mul_assoc] using hnK
  linear_combination hnK'

/-- **Main Selmer Bound Theorem**: Every nonzero `x : K` unramified-even outside `{π₂, π₄₃}`
    satisfying `0 < embR1 x`, `v_pi43_even x`, and `chi1 x = 0` lies in the 4-element subgroup
    generated by `b2 = -θ^3 + 3 θ - 3` and `-b3 = 1 - θ` modulo squares. -/
theorem selmer_bound_four {x : K} (hx : x ≠ 0)
    (heven : ∀ p : 𝓞 K, Prime p → ¬ Associated p pi2O → ¬ Associated p pi43O → Even (vPi p x))
    (hpos : 0 < embR1 x) (h43 : v_pi43_even x) (hchi : chi1 x = 0) :
    ∃ y : K, y ≠ 0 ∧
      (x = y ^ 2 ∨ x = b2 * y ^ 2 ∨ x = (-b3) * y ^ 2 ∨ x = (-b2 * b3) * y ^ 2) := by
  obtain ⟨e0, e1, e2, e3, e4, y, hy0, hxeq⟩ := selmer_S_span hx heven
  have hb0_ne : b0 ≠ 0 := by simp [b0]
  have hb1_ne : b1 ≠ 0 := NumberField.Units.coe_ne_zero u1
  have hb2_ne : b2 ≠ 0 := NumberField.Units.coe_ne_zero u2
  have hb3_ne : b3 ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr prime_pi2O.ne_zero
  have hb4_ne : b4 ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr prime_pi43O.ne_zero
  have he4 : e4 = false := by
    have hv := congrArg vPi43 hxeq
    simp only [vPi43] at hv
    rw [vPi_mul prime_pi43O (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (pow_ne_zero _ hb0_ne) (pow_ne_zero _ hb1_ne)) (pow_ne_zero _ hb2_ne))
          (pow_ne_zero _ hb3_ne)) (pow_ne_zero _ hb4_ne)) (pow_ne_zero 2 hy0),
      vPi_mul prime_pi43O (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (pow_ne_zero _ hb0_ne) (pow_ne_zero _ hb1_ne)) (pow_ne_zero _ hb2_ne))
          (pow_ne_zero _ hb3_ne)) (pow_ne_zero _ hb4_ne),
      vPi_mul prime_pi43O (mul_ne_zero (mul_ne_zero
          (pow_ne_zero _ hb0_ne) (pow_ne_zero _ hb1_ne)) (pow_ne_zero _ hb2_ne)) (pow_ne_zero _ hb3_ne),
      vPi_mul prime_pi43O (mul_ne_zero (pow_ne_zero _ hb0_ne) (pow_ne_zero _ hb1_ne)) (pow_ne_zero _ hb2_ne),
      vPi_mul prime_pi43O (pow_ne_zero _ hb0_ne) (pow_ne_zero _ hb1_ne),
      vPi_pow prime_pi43O hb0_ne, vPi_pow prime_pi43O hb1_ne, vPi_pow prime_pi43O hb2_ne,
      vPi_pow prime_pi43O hb3_ne, vPi_pow prime_pi43O hb4_ne, vPi_pow prime_pi43O hy0] at hv
    change vPi43 x = _ at hv
    rw [show vPi pi43O b0 = 0 from vPi43_b0, show vPi pi43O b1 = 0 from vPi43_b1,
      show vPi pi43O b2 = 0 from vPi43_b2, show vPi pi43O b3 = 0 from vPi43_b3,
      show vPi pi43O b4 = 1 from vPi43_b4] at hv
    cases e4
    · rfl
    · exfalso
      obtain ⟨k, hk⟩ := h43
      simp at hv
      omega
  subst he4
  have hxeq1 : x = b0 ^ e0.toNat * b1 ^ e1.toNat * b2 ^ e2.toNat * b3 ^ e3.toNat * y ^ 2 := by
    simpa using hxeq
  have he1 : e1 = false := by
    have hc := congrArg chi1 hxeq1
    rw [hchi,
      chi1_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (pow_ne_zero _ hb0_ne) (pow_ne_zero _ hb1_ne)) (pow_ne_zero _ hb2_ne))
          (pow_ne_zero _ hb3_ne)) (pow_ne_zero 2 hy0),
      chi1_mul (mul_ne_zero (mul_ne_zero
          (pow_ne_zero _ hb0_ne) (pow_ne_zero _ hb1_ne)) (pow_ne_zero _ hb2_ne)) (pow_ne_zero _ hb3_ne),
      chi1_mul (mul_ne_zero (pow_ne_zero _ hb0_ne) (pow_ne_zero _ hb1_ne)) (pow_ne_zero _ hb2_ne),
      chi1_mul (pow_ne_zero _ hb0_ne) (pow_ne_zero _ hb1_ne),
      chi1_pow hb0_ne, chi1_pow hb1_ne, chi1_pow hb2_ne, chi1_pow hb3_ne, chi1_sq hy0,
      b0, chi1_neg_one, b1, chi1_theta, chi1_b2, b3_eq_pi2, chi1_pi2] at hc
    cases e1
    · rfl
    · simp at hc
  subst he1
  have hxeq2 : x = b0 ^ e0.toNat * b2 ^ e2.toNat * b3 ^ e3.toNat * y ^ 2 := by
    simpa using hxeq1
  have he03 : e0 = e3 := by
    have hs := congrArg sgnR1 hxeq2
    rw [(sgnR1_eq_zero_iff hx).mpr hpos,
      sgnR1_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hb0_ne) (pow_ne_zero _ hb2_ne))
        (pow_ne_zero _ hb3_ne)) (pow_ne_zero 2 hy0),
      sgnR1_mul (mul_ne_zero (pow_ne_zero _ hb0_ne) (pow_ne_zero _ hb2_ne)) (pow_ne_zero _ hb3_ne),
      sgnR1_mul (pow_ne_zero _ hb0_ne) (pow_ne_zero _ hb2_ne),
      sgnR1_sq hy0] at hs
    have hsb0 : sgnR1 b0 = 1 := by simp [sgnR1, embR1_b0_neg]
    have hsb2 : sgnR1 b2 = 0 := by
      have hnot : ¬ embR1 b2 < 0 := not_lt.mpr embR1_b2_pos.le
      simp [sgnR1, hnot]
    have hsb3 : sgnR1 b3 = 1 := by simp [sgnR1, embR1_b3_neg]
    have hs1 : sgnR1 1 = 0 := by simp [sgnR1]
    cases e0 <;> cases e2 <;> cases e3 <;>
      simp [hsb0, hsb2, hsb3, hs1] at hs ⊢
  subst he03
  refine ⟨y, hy0, ?_⟩
  cases e0 <;> cases e2
  · left; simpa using hxeq2
  · right; left; simpa using hxeq2
  · right; right; left
    simpa [b0] using hxeq2
  · right; right; right
    have h1 : b0 * b2 * b3 = -b2 * b3 := by simp [b0]
    simpa [h1] using hxeq2

/-- Equivalent form of `selmer_bound_four` in terms of `-α` and `2 - α`. -/
theorem selmer_bound_four_alpha {x : K} (hx : x ≠ 0)
    (heven : ∀ p : 𝓞 K, Prime p → ¬ Associated p pi2O → ¬ Associated p pi43O → Even (vPi p x))
    (hpos : 0 < embR1 x) (h43 : v_pi43_even x) (hchi : chi1 x = 0) :
    ∃ y : K, y ≠ 0 ∧
      (x = y ^ 2 ∨ x = (-alpha) * y ^ 2 ∨ x = (2 - alpha) * y ^ 2 ∨
        x = (-alpha) * (2 - alpha) * y ^ 2) := by
  obtain ⟨y, hy0, h4⟩ := selmer_bound_four hx heven hpos h43 hchi
  set t1 : K := 2 * theta ^ 3 - theta ^ 2 - 1
  set t2 : K := theta ^ 3 + 2 * theta ^ 2 + theta
  have ht1 : t1 ≠ 0 := by
    intro h0
    have h := neg_alpha_eq_b2_mul_sq
    rw [show (2 * theta ^ 3 - theta ^ 2 - 1 : K) = t1 from rfl, h0, zero_pow (by decide),
      mul_zero, neg_eq_zero] at h
    have ha0 : alpha ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 (NumberField.Units.coe_ne_zero u1))
    exact ha0 h
  have ht2 : t2 ≠ 0 := by
    intro h0
    have h := two_sub_alpha_eq_neg_b3_mul_sq
    rw [show (theta ^ 3 + 2 * theta ^ 2 + theta : K) = t2 from rfl, h0, zero_pow (by decide),
      mul_zero] at h
    have hne : (2 : K) - alpha ≠ 0 := by
      intro h2a
      have h2eq : alpha = 2 := by linear_combination -h2a
      have hq := qU_eval_alpha
      rw [h2eq] at hq
      simp only [qU, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast,
        Rat.cast_neg, Rat.cast_ofNat] at hq
      norm_num at hq
    exact hne h
  rcases h4 with rfl | rfl | rfl | rfl
  · exact ⟨y, hy0, Or.inl rfl⟩
  · refine ⟨y / t1, div_ne_zero hy0 ht1, Or.inr (Or.inl ?_)⟩
    rw [neg_alpha_eq_b2_mul_sq]
    change b2 * y ^ 2 = b2 * t1 ^ 2 * (y / t1) ^ 2
    field_simp [ht1]
  · refine ⟨y / t2, div_ne_zero hy0 ht2, Or.inr (Or.inr (Or.inl ?_))⟩
    rw [two_sub_alpha_eq_neg_b3_mul_sq]
    change -b3 * y ^ 2 = -b3 * t2 ^ 2 * (y / t2) ^ 2
    field_simp [ht2]
  · refine ⟨y / (t1 * t2), div_ne_zero hy0 (mul_ne_zero ht1 ht2), Or.inr (Or.inr (Or.inr ?_))⟩
    rw [neg_alpha_eq_b2_mul_sq, two_sub_alpha_eq_neg_b3_mul_sq]
    change -b2 * b3 * y ^ 2 = b2 * t1 ^ 2 * (-b3 * t2 ^ 2) * (y / (t1 * t2)) ^ 2
    field_simp [ht1, ht2]

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
