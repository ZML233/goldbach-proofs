import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SunTwentyFourG3

open Finset

section FiniteField

variable {p : ℕ} [Fact p.Prime]

private lemma zmod_ne_zero_of_lt {n : ℕ} (hn0 : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
  have hle : p ≤ n := Nat.le_of_dvd hn0 hd
  omega

private lemma prime_577 : Nat.Prime 577 := by norm_num

private lemma zmod_577_ne_zero (hp577 : p ≠ 577) : (577 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 577 := (ZMod.natCast_eq_zero_iff 577 p).mp h
  rcases prime_577.eq_one_or_self_of_dvd p hd with h1 | h2
  · exact (Fact.out : p.Prime).ne_one h1
  · exact hp577 h2

private lemma two_ne_zero_of_ge5 (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 :=
  zmod_ne_zero_of_lt (n := 2) (by omega) (by omega)

private lemma three_ne_zero_of_ge5 (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 :=
  zmod_ne_zero_of_lt (n := 3) (by omega) (by omega)

private lemma four_ne_zero_of_ge5 (hp5 : 5 ≤ p) : (4 : ZMod p) ≠ 0 :=
  zmod_ne_zero_of_lt (n := 4) (by omega) (by omega)

private def sqCount (a : ZMod p) : ℕ :=
  (Finset.univ.filter (fun x : ZMod p => x ^ 2 = a)).card

private lemma sqCount_eq_one_add_chi (hp5 : 5 ≤ p) (a : ZMod p) :
    (sqCount a : ℤ) = 1 + quadraticChar (ZMod p) a := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ge5 hp5
  by_cases ha : a = 0
  · subst ha
    have hset : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0)) = {0} := by
      ext x
      simp
    rw [sqCount, hset, Finset.card_singleton, quadraticChar_zero]
    norm_num
  · by_cases hs : IsSquare a
    · rcases hs with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        intro h0
        apply ha
        simp [hr, h0]
      have hne : r ≠ -r := by
        intro heq
        have h2r : (2 : ZMod p) * r = 0 := by
          calc
            (2 : ZMod p) * r = r + r := by ring
            _ = r + (-r) := by nth_rw 2 [heq]
            _ = 0 := by ring
        rcases mul_eq_zero.mp h2r with h20 | hr0'
        · exact h2 h20
        · exact hr0 hr0'
      have hset : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = a)) = {r, -r} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have hmul : (x - r) * (x + r) = 0 := by
            calc
              (x - r) * (x + r) = x ^ 2 - r * r := by ring
              _ = a - a := by rw [hx, ← hr]
              _ = 0 := sub_self a
          rcases mul_eq_zero.mp hmul with h1 | h2'
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h2'
        · rintro (rfl | rfl)
          · rw [hr, sq]
          · rw [hr]; ring
      rw [sqCount, hset, Finset.card_pair hne]
      have hchi : quadraticChar (ZMod p) a = 1 :=
        (quadraticChar_one_iff_isSquare ha).mpr ⟨r, hr⟩
      rw [hchi]
      norm_num
    · have hset : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = a)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hx
        exact hs ⟨x, by rw [← sq, hx]⟩
      rw [sqCount, hset, Finset.card_empty]
      have hchi : quadraticChar (ZMod p) a = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hs
      rw [hchi]
      norm_num

private lemma sum_chi_eq_zero (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 := by
  have h2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  exact quadraticChar_sum_zero h2

private lemma sum_chi_mul_eq_zero (hp5 : 5 ≤ p) (c : ZMod p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (c * x) = 0 := by
  calc
    ∑ x : ZMod p, quadraticChar (ZMod p) (c * x)
        = ∑ x : ZMod p, quadraticChar (ZMod p) c * quadraticChar (ZMod p) x := by
            refine Finset.sum_congr rfl fun x _ => map_mul _ _ _
    _ = quadraticChar (ZMod p) c * ∑ x : ZMod p, quadraticChar (ZMod p) x := by
            rw [← Finset.mul_sum]
    _ = 0 := by rw [sum_chi_eq_zero hp5, mul_zero]

private lemma chi_sq_mul {u a : ZMod p} (hu : u ≠ 0) :
    quadraticChar (ZMod p) (u ^ 2 * a) = quadraticChar (ZMod p) a := by
  rw [map_mul, quadraticChar_sq_one' hu, one_mul]

private lemma sum_sqCount_fiber {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ZMod p) :
    (Finset.univ.filter (fun z : α × ZMod p => z.2 ^ 2 = f z.1)).card =
      ∑ x : α, sqCount (f x) := by
  classical
  have h1 :
      (Finset.univ.filter (fun z : α × ZMod p => z.2 ^ 2 = f z.1)).card =
        ∑ x : α, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = f x)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun z _ => ⟨z.1, z.2⟩) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [hz]
    · intro z1 _ z2 _ h
      cases z1; cases z2
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · intro b hb
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hb
      exact ⟨(b.1, b.2), by simp [hb], rfl⟩
  simpa [sqCount] using h1

private lemma sum_chi_sq_sub (hp5 : 5 ≤ p) {c : ZMod p} (hc : c ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 2 - c) = -1 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ge5 hp5
  have hcard :
      (Finset.univ.filter (fun z : ZMod p × ZMod p => z.2 ^ 2 = z.1 ^ 2 - c)).card =
        (Finset.univ.filter (fun u : ZMod p => u ≠ 0)).card := by
    refine Finset.card_bij (fun z _ => z.1 - z.2) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro h0
      have hxy : z.1 = z.2 := sub_eq_zero.mp h0
      rw [hxy] at hz
      have : c = 0 := by linear_combination hz
      exact hc this
    · intro z1 hz1 z2 hz2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
      have hu0 : z1.1 - z1.2 ≠ 0 := by
        intro h0
        have hxy : z1.1 = z1.2 := sub_eq_zero.mp h0
        rw [hxy] at hz1
        exact hc (by linear_combination hz1)
      have hprod1 : (z1.1 - z1.2) * (z1.1 + z1.2) = c := by linear_combination -hz1
      have hprod2 : (z2.1 - z2.2) * (z2.1 + z2.2) = c := by linear_combination -hz2
      have hsum : z1.1 + z1.2 = z2.1 + z2.2 := by
        apply mul_left_cancel₀ hu0
        rw [hprod1, heq, hprod2]
      have h1 : z1.1 = z2.1 := by
        apply mul_left_cancel₀ h2
        linear_combination heq + hsum
      have h2' : z1.2 = z2.2 := by
        apply mul_left_cancel₀ h2
        linear_combination hsum - heq
      exact Prod.ext h1 h2'
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨((u + c * u⁻¹) / 2, (c * u⁻¹ - u) / 2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        field_simp [h2, hu]
        ring
      · field_simp [h2]
        ring
  have hnz : (Finset.univ.filter (fun u : ZMod p => u ≠ 0)).card = p - 1 := by
    have hsub :
        Finset.univ.filter (fun u : ZMod p => u ≠ 0) = Finset.univ.erase (0 : ZMod p) := by
      ext u
      simp
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have htot :
      ∑ x : ZMod p, (sqCount (x ^ 2 - c) : ℤ) = (p : ℤ) - 1 := by
    rw [← Nat.cast_sum, ← sum_sqCount_fiber (fun x : ZMod p => x ^ 2 - c), hcard, hnz]
    have hp1 : 1 ≤ p := by omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hsum :
      ∑ x : ZMod p, (sqCount (x ^ 2 - c) : ℤ) =
        (p : ℤ) + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 2 - c) := by
    calc
      ∑ x : ZMod p, (sqCount (x ^ 2 - c) : ℤ)
          = ∑ x : ZMod p, (1 + quadraticChar (ZMod p) (x ^ 2 - c)) := by
              refine Finset.sum_congr rfl fun x _ => sqCount_eq_one_add_chi hp5 _
      _ = (∑ _x : ZMod p, (1 : ℤ)) + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 2 - c) := by
              rw [Finset.sum_add_distrib]
      _ = (p : ℤ) + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 2 - c) := by
              simp [ZMod.card]
  linarith

private lemma sum_chi_shift_sq_sub (hp5 : 5 ≤ p) (a : ZMod p) {c : ZMod p} (hc : c ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) ((x - a) ^ 2 - c) = -1 := by
  have heq :
      ∑ x : ZMod p, quadraticChar (ZMod p) ((x - a) ^ 2 - c) =
        ∑ y : ZMod p, quadraticChar (ZMod p) (y ^ 2 - c) := by
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
  rw [heq, sum_chi_sq_sub hp5 hc]

private lemma sum_chi_sub_sq (hp5 : 5 ≤ p) {D : ZMod p} (hD : D ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (D - x ^ 2) = -quadraticChar (ZMod p) (-1) := by
  have hrew :
      ∀ x : ZMod p,
        quadraticChar (ZMod p) (D - x ^ 2) =
          quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (x ^ 2 - D) := by
    intro x
    rw [← map_mul]
    congr 1
    ring
  simp_rw [hrew, ← Finset.mul_sum, sum_chi_sq_sub hp5 hD]
  ring

private lemma quartic_to_elliptic (hp5 : 5 ≤ p) {D : ZMod p} (hD : D ≠ 0) :
    1 + ∑ X : ZMod p, (sqCount (X ^ 3 + 4 * D * X) : ℤ) =
      (∑ x : ZMod p, (sqCount (D - x ^ 4) : ℤ)) + (1 + quadraticChar (ZMod p) (-1)) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ge5 hp5
  have hL :
      1 + ∑ X : ZMod p, (sqCount (X ^ 3 + 4 * D * X) : ℤ) =
        1 + (p : ℤ) + ∑ X : ZMod p, quadraticChar (ZMod p) (X ^ 3 + 4 * D * X) := by
    simp_rw [sqCount_eq_one_add_chi hp5, Finset.sum_add_distrib]
    simp [ZMod.card]
    ring
  have hgroup :
      ∑ x : ZMod p, (sqCount (D - x ^ 4) : ℤ) =
        ∑ u : ZMod p, (sqCount u : ℤ) * (sqCount (D - u ^ 2) : ℤ) := by
    have hnat :
        ∑ x : ZMod p, sqCount (D - x ^ 4) =
          ∑ u : ZMod p, sqCount u * sqCount (D - u ^ 2) := by
      have hfib :
          ∑ x : ZMod p, sqCount (D - x ^ 4) =
            ∑ u : ZMod p, ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = u),
              sqCount (D - x ^ 4) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (ZMod p)))
          (t := (Finset.univ : Finset (ZMod p)))
          (g := fun x : ZMod p => x ^ 2)
          (fun _ _ => Finset.mem_univ _) _
      rw [hfib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hconst :
          ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = u), sqCount (D - x ^ 4) =
            ∑ _x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = u), sqCount (D - u ^ 2) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxu : x ^ 2 = u := (Finset.mem_filter.mp hx).2
        congr 2
        calc
          x ^ 4 = (x ^ 2) ^ 2 := by ring
          _ = u ^ 2 := by rw [hxu]
      rw [hconst, Finset.sum_const, smul_eq_mul]
      rfl
    exact_mod_cast hnat
  have hR :
      (∑ x : ZMod p, (sqCount (D - x ^ 4) : ℤ)) + (1 + quadraticChar (ZMod p) (-1)) =
        1 + (p : ℤ) + ∑ u : ZMod p, quadraticChar (ZMod p) (u * (D - u ^ 2)) := by
    rw [hgroup]
    have hexp :
        ∀ u : ZMod p,
          (sqCount u : ℤ) * (sqCount (D - u ^ 2) : ℤ) =
            1 + quadraticChar (ZMod p) u + quadraticChar (ZMod p) (D - u ^ 2) +
              quadraticChar (ZMod p) (u * (D - u ^ 2)) := by
      intro u
      rw [sqCount_eq_one_add_chi hp5, sqCount_eq_one_add_chi hp5, map_mul]
      ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [sum_chi_eq_zero hp5, sum_chi_sub_sq hp5 hD]
    simp [ZMod.card]
    ring
  rw [hL, hR]
  congr 1
  by_cases hm1 : IsSquare (-1 : ZMod p)
  · rcases hm1 with ⟨i, hi⟩
    have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
    have hi0 : i ≠ 0 := by
      intro h0
      rw [h0] at hi2
      have : (1 : ZMod p) = 0 := by linear_combination hi2
      exact one_ne_zero this
    have h1i : (1 : ZMod p) + i ≠ 0 := by
      intro h0
      have hi1 : i = -1 := eq_neg_of_add_eq_zero_right h0
      have h20 : (2 : ZMod p) = 0 := by
        calc
          (2 : ZMod p) = 1 - (-1) := by ring
          _ = (-1) ^ 2 - i ^ 2 := by rw [hi2]; ring
          _ = (-1) ^ 2 - (-1) ^ 2 := by rw [hi1]
          _ = 0 := by ring
      exact h2 h20
    have h2i : (2 : ZMod p) * i ≠ 0 := mul_ne_zero h2 hi0
    have h21i : (2 : ZMod p) * (1 + i) ≠ 0 := mul_ne_zero h2 h1i
    have hrew :
        ∑ X : ZMod p, quadraticChar (ZMod p) (X ^ 3 + 4 * D * X) =
          ∑ u : ZMod p, quadraticChar (ZMod p) ((2 * i * u) ^ 3 + 4 * D * (2 * i * u)) := by
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (2 * i) h2i) _ _ (fun _ => rfl)
    rw [hrew]
    refine Finset.sum_congr rfl fun u _ => ?_
    have halg :
        (2 * i * u) ^ 3 + 4 * D * (2 * i * u) =
          (2 * (1 + i)) ^ 2 * (u * (D - u ^ 2)) := by
      linear_combination (8 * i * u ^ 3 - 4 * u * D + 4 * u ^ 3) * hi2
    rw [halg, chi_sq_mul h21i]
  · have hchim1 : quadraticChar (ZMod p) (-1) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hm1
    have hodd1 :
        ∑ X : ZMod p, quadraticChar (ZMod p) (X ^ 3 + 4 * D * X) = 0 := by
      have hneg :
          ∑ X : ZMod p, quadraticChar (ZMod p) ((-X) ^ 3 + 4 * D * (-X)) =
            ∑ X : ZMod p, quadraticChar (ZMod p) (X ^ 3 + 4 * D * X) :=
        Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ => rfl)
      have hneg2 :
          ∑ X : ZMod p, quadraticChar (ZMod p) ((-X) ^ 3 + 4 * D * (-X)) =
            -(∑ X : ZMod p, quadraticChar (ZMod p) (X ^ 3 + 4 * D * X)) := by
        have hpt :
            ∀ X : ZMod p,
              quadraticChar (ZMod p) ((-X) ^ 3 + 4 * D * (-X)) =
                -quadraticChar (ZMod p) (X ^ 3 + 4 * D * X) := by
          intro X
          have : (-X) ^ 3 + 4 * D * (-X) = (-1) * (X ^ 3 + 4 * D * X) := by ring
          rw [this, map_mul, hchim1]
          ring
        simp_rw [hpt, Finset.sum_neg_distrib]
      linarith
    have hodd2 :
        ∑ u : ZMod p, quadraticChar (ZMod p) (u * (D - u ^ 2)) = 0 := by
      have hneg :
          ∑ u : ZMod p, quadraticChar (ZMod p) ((-u) * (D - (-u) ^ 2)) =
            ∑ u : ZMod p, quadraticChar (ZMod p) (u * (D - u ^ 2)) :=
        Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ => rfl)
      have hneg2 :
          ∑ u : ZMod p, quadraticChar (ZMod p) ((-u) * (D - (-u) ^ 2)) =
            -(∑ u : ZMod p, quadraticChar (ZMod p) (u * (D - u ^ 2))) := by
        have hpt :
            ∀ u : ZMod p,
              quadraticChar (ZMod p) ((-u) * (D - (-u) ^ 2)) =
                -quadraticChar (ZMod p) (u * (D - u ^ 2)) := by
          intro u
          have : (-u) * (D - (-u) ^ 2) = (-1) * (u * (D - u ^ 2)) := by ring
          rw [this, map_mul, hchim1]
          ring
        simp_rw [hpt, Finset.sum_neg_distrib]
      linarith
    rw [hodd1, hodd2]

private lemma two_isogeny (hp5 : 5 ≤ p) (D a b : ZMod p) (hb : b ≠ 0) :
    ∑ t : ZMod p, (sqCount (D * t * (t ^ 2 + a * t + b)) : ℤ) =
      ∑ x : ZMod p, (sqCount (D * x * (x ^ 2 - 2 * a * x + (a ^ 2 - 4 * b))) : ℤ) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ge5 hp5
  have h4b : (4 : ZMod p) * b ≠ 0 := mul_ne_zero (four_ne_zero_of_ge5 hp5) hb
  have hsplit :
      ∑ t : ZMod p, (sqCount (D * t * (t ^ 2 + a * t + b)) : ℤ) =
        (sqCount (0 : ZMod p) : ℤ) +
          ∑ t ∈ Finset.univ.erase (0 : ZMod p), (sqCount (D * t * (t ^ 2 + a * t + b)) : ℤ) := by
    have h0 := Finset.add_sum_erase Finset.univ
      (fun t : ZMod p => (sqCount (D * t * (t ^ 2 + a * t + b)) : ℤ)) (Finset.mem_univ (0 : ZMod p))
    rw [← h0]
    simp
  have hsq0 : (sqCount (0 : ZMod p) : ℤ) = 1 := by
    rw [sqCount_eq_one_add_chi hp5, quadraticChar_zero]; ring
  have hnz :
      ∑ t ∈ Finset.univ.erase (0 : ZMod p), (sqCount (D * t * (t ^ 2 + a * t + b)) : ℤ) =
        ∑ t ∈ Finset.univ.erase (0 : ZMod p), (sqCount (D * (t + a + b * t⁻¹)) : ℤ) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    rw [sqCount_eq_one_add_chi hp5, sqCount_eq_one_add_chi hp5]
    congr 1
    have halg : D * t * (t ^ 2 + a * t + b) = t ^ 2 * (D * (t + a + b * t⁻¹)) := by
      field_simp [ht0]
    rw [halg, chi_sq_mul ht0]
  have hfib_card :
      ∀ x : ZMod p,
        ((Finset.univ.erase (0 : ZMod p)).filter (fun t : ZMod p => t + a + b * t⁻¹ = x)).card =
          sqCount ((x - a) ^ 2 - 4 * b) := by
    intro x
    unfold sqCount
    refine Finset.card_bij (fun t _ => 2 * t - (x - a)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ht0 : t ≠ 0 := ht.1
      have hteq : t ^ 2 - (x - a) * t + b = 0 := by
        have h1 : t * (t + a + b * t⁻¹) = t * x := congrArg (t * ·) ht.2
        have h2' : t * (t + a + b * t⁻¹) = t ^ 2 + a * t + b := by
          field_simp [ht0]
        linear_combination h1 - h2'
      linear_combination 4 * hteq
    · intro t1 _ t2 _ heq
      apply mul_left_cancel₀ h2
      linear_combination heq
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      let t : ZMod p := (s + (x - a)) / 2
      have ht0 : t ≠ 0 := by
        intro h0
        have hs' : s = -(x - a) := by
          have : s + (x - a) = 0 := by
            have := congrArg (2 * ·) h0
            dsimp only [t] at this
            field_simp [h2] at this
            simpa using this
          linear_combination this
        rw [hs'] at hs
        have : 4 * b = 0 := by linear_combination hs
        exact h4b this
      refine ⟨t, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨ht0, ?_⟩
        have hq : t ^ 2 - (x - a) * t + b = 0 := by
          dsimp only [t]
          field_simp [h2]
          linear_combination hs
        field_simp [ht0]
        linear_combination hq
      · dsimp only [t]
        field_simp [h2]
        ring
  have hgroup :
      ∑ t ∈ Finset.univ.erase (0 : ZMod p), (sqCount (D * (t + a + b * t⁻¹)) : ℤ) =
        ∑ x : ZMod p, (sqCount ((x - a) ^ 2 - 4 * b) : ℤ) * (sqCount (D * x) : ℤ) := by
    have hnat :
        ∑ t ∈ Finset.univ.erase (0 : ZMod p), sqCount (D * (t + a + b * t⁻¹)) =
          ∑ x : ZMod p, sqCount ((x - a) ^ 2 - 4 * b) * sqCount (D * x) := by
      have hf :=
        (Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.erase (0 : ZMod p))
          (t := (Finset.univ : Finset (ZMod p)))
          (g := fun t : ZMod p => t + a + b * t⁻¹)
          (fun _ _ => Finset.mem_univ _)
          (fun t => sqCount (D * (t + a + b * t⁻¹)))).symm
      rw [hf]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hc :
          ∑ t ∈ (Finset.univ.erase (0 : ZMod p)).filter (fun t => t + a + b * t⁻¹ = x),
              sqCount (D * (t + a + b * t⁻¹)) =
            ∑ _t ∈ (Finset.univ.erase (0 : ZMod p)).filter (fun t => t + a + b * t⁻¹ = x),
              sqCount (D * x) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [(Finset.mem_filter.mp ht).2]
      rw [hc, Finset.sum_const, smul_eq_mul, hfib_card x]
    exact_mod_cast hnat
  have hexp :
      ∑ x : ZMod p, (sqCount ((x - a) ^ 2 - 4 * b) : ℤ) * (sqCount (D * x) : ℤ) =
        (p : ℤ) - 1 +
          ∑ x : ZMod p, quadraticChar (ZMod p) (D * x * (x ^ 2 - 2 * a * x + (a ^ 2 - 4 * b))) := by
    have hpt :
        ∀ x : ZMod p,
          (sqCount ((x - a) ^ 2 - 4 * b) : ℤ) * (sqCount (D * x) : ℤ) =
            1 + quadraticChar (ZMod p) (D * x) +
              quadraticChar (ZMod p) ((x - a) ^ 2 - 4 * b) +
              quadraticChar (ZMod p) (D * x * (x ^ 2 - 2 * a * x + (a ^ 2 - 4 * b))) := by
      intro x
      rw [sqCount_eq_one_add_chi hp5, sqCount_eq_one_add_chi hp5]
      have hmul :
          quadraticChar (ZMod p) ((x - a) ^ 2 - 4 * b) * quadraticChar (ZMod p) (D * x) =
            quadraticChar (ZMod p) (D * x * (x ^ 2 - 2 * a * x + (a ^ 2 - 4 * b))) := by
        rw [← map_mul]
        congr 1
        ring
      linear_combination hmul
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [sum_chi_mul_eq_zero hp5, sum_chi_shift_sq_sub hp5 a h4b]
    simp [ZMod.card]
    ring
  have hRHS :
      ∑ x : ZMod p, (sqCount (D * x * (x ^ 2 - 2 * a * x + (a ^ 2 - 4 * b))) : ℤ) =
        (p : ℤ) +
          ∑ x : ZMod p, quadraticChar (ZMod p) (D * x * (x ^ 2 - 2 * a * x + (a ^ 2 - 4 * b))) := by
    simp_rw [sqCount_eq_one_add_chi hp5, Finset.sum_add_distrib]
    simp [ZMod.card]
  rw [hsplit, hsq0, hnz, hgroup, hexp, hRHS]
  ring

private lemma part1 (p N : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hp577 : p ≠ 577)
    (hN : (N : ZMod p) ≠ 0) :
    have : Fact p.Prime := ⟨hp⟩
    let C_aff : ℕ :=
      (Finset.univ.filter (fun z : ZMod p × ZMod p =>
        577 * z.1 ^ 4 - 2 * z.1 ^ 2 * z.2 ^ 2 + z.2 ^ 4 = 576 * (N : ZMod p))).card
    let C_inf : ℕ :=
      (Finset.univ.filter (fun a : ZMod p =>
        577 * a ^ 4 - 2 * a ^ 2 + 1 = 0)).card
    let E1 : ℕ := 1 +
      (Finset.univ.filter (fun z : ZMod p × ZMod p =>
        z.2 ^ 2 = z.1 ^ 3 + 4 * (N : ZMod p) * z.1)).card
    let E2 : ℕ := 1 +
      (Finset.univ.filter (fun z : ZMod p × ZMod p =>
        z.2 ^ 2 = z.1 ^ 3 + 2308 * (N : ZMod p) * z.1)).card
    let E3 : ℕ := 1 +
      (Finset.univ.filter (fun z : ZMod p × ZMod p =>
        z.2 ^ 2 = z.1 ^ 3 - 11691 * (N : ZMod p) ^ 2 * z.1 + 35046 * (N : ZMod p) ^ 3)).card
    C_aff + C_inf + 2 * (p + 1) = E1 + E2 + E3 := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ge5 hp5
  have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero_of_ge5 hp5
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_of_ge5 hp5
  have h24 : (24 : ZMod p) ≠ 0 := by
    have : (24 : ZMod p) = 2 * 2 * 2 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h3
  have h576 : (576 : ZMod p) ≠ 0 := by
    have : (576 : ZMod p) = 24 * 24 := by norm_num
    rw [this]
    exact mul_ne_zero h24 h24
  have h577 : (577 : ZMod p) ≠ 0 := zmod_577_ne_zero hp577
  have h576N : (576 : ZMod p) * (N : ZMod p) ≠ 0 := mul_ne_zero h576 hN
  have h577N : (577 : ZMod p) * (N : ZMod p) ≠ 0 := mul_ne_zero h577 hN
  let C0 : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun w : ZMod p × ZMod p =>
      577 * w.1 ^ 2 - 2 * w.1 * w.2 + w.2 ^ 2 = 576 * (N : ZMod p))
  -- 1. |C0| + (1 + chi(-1)) = p + 1
  have hC0_card : (C0.card : ℤ) + (1 + quadraticChar (ZMod p) (-1)) = (p : ℤ) + 1 := by
    have hbij :
        C0.card = (Finset.univ.filter (fun z : ZMod p × ZMod p => z.2 ^ 2 = (N : ZMod p) - z.1 ^ 2)).card := by
      refine Finset.card_bij (fun w _ => (w.1, (w.2 - w.1) / 24)) ?_ ?_ ?_
      · intro w hw
        simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        field_simp [h24]
        linear_combination hw
      · intro w1 _ w2 _ heq
        simp only [Prod.mk.injEq] at heq
        have h1 : w1.1 = w2.1 := heq.1
        have h2' : w1.2 = w2.2 := by
          have := congrArg (24 * ·) heq.2
          field_simp [h24] at this
          linear_combination this + h1
        exact Prod.ext h1 h2'
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨(z.1, z.1 + 24 * z.2), ?_, ?_⟩
        · simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and]
          linear_combination 576 * hz
        · ext
          · rfl
          · field_simp [h24]; ring
    rw [hbij, sum_sqCount_fiber (fun u : ZMod p => (N : ZMod p) - u ^ 2), Nat.cast_sum]
    simp_rw [sqCount_eq_one_add_chi hp5, Finset.sum_add_distrib]
    rw [sum_chi_sub_sq hp5 hN]
    simp [ZMod.card]
    ring
  -- 2. C_aff = sum_{(u,v) in C0} sqCount u * sqCount v
  have hCaff :
      (Finset.univ.filter (fun z : ZMod p × ZMod p =>
        577 * z.1 ^ 4 - 2 * z.1 ^ 2 * z.2 ^ 2 + z.2 ^ 4 = 576 * (N : ZMod p))).card =
        ∑ w ∈ C0, sqCount w.1 * sqCount w.2 := by
    have hfib :=
      (Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun z : ZMod p × ZMod p =>
          577 * z.1 ^ 4 - 2 * z.1 ^ 2 * z.2 ^ 2 + z.2 ^ 4 = 576 * (N : ZMod p)))
        (t := C0)
        (g := fun z : ZMod p × ZMod p => (z.1 ^ 2, z.2 ^ 2))
        (fun z hz => by
          simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          linear_combination hz)
        (fun _ => (1 : ℕ))).symm
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun w hw => ?_
    unfold sqCount
    rw [← Finset.card_product]
    refine Finset.card_bij (fun z _ => z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hz
      simp [hz.2.1, hz.2.2]
    · intro _ _ _ _ h; exact h
    · intro z hz
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨z, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
      refine ⟨?_, hz.1, hz.2⟩
      calc
        577 * z.1 ^ 4 - 2 * z.1 ^ 2 * z.2 ^ 2 + z.2 ^ 4
            = 577 * (z.1 ^ 2) ^ 2 - 2 * (z.1 ^ 2) * (z.2 ^ 2) + (z.2 ^ 2) ^ 2 := by ring
        _ = 577 * w.1 ^ 2 - 2 * w.1 * w.2 + w.2 ^ 2 := by rw [hz.1, hz.2]
        _ = 576 * (N : ZMod p) := hw
  -- 3. Klein 4-group pointwise identity summed over C0
  have hklein :
      ((∑ w ∈ C0, sqCount w.1 * sqCount w.2 : ℕ) : ℤ) + 2 * (C0.card : ℤ) =
        ((∑ w ∈ C0, sqCount w.1 : ℕ) : ℤ) +
        ((∑ w ∈ C0, sqCount w.2 : ℕ) : ℤ) +
        ((∑ w ∈ C0, sqCount (w.1 * w.2) : ℕ) : ℤ) := by
    push_cast
    have h2c : 2 * (C0.card : ℤ) = ∑ _w ∈ C0, (2 : ℤ) := by simp [mul_comm]
    rw [h2c, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [sqCount_eq_one_add_chi hp5, sqCount_eq_one_add_chi hp5, sqCount_eq_one_add_chi hp5, map_mul]
    ring
  -- 4. Q1 = sum_{w in C0} sqCount w.1 = sum_x sqCount (N - x^4)
  have hQ1 :
      ∑ w ∈ C0, sqCount w.1 = ∑ x : ZMod p, sqCount ((N : ZMod p) - x ^ 4) := by
    rw [← sum_sqCount_fiber (fun x : ZMod p => (N : ZMod p) - x ^ 4)]
    have h1 :
        ∑ w ∈ C0, sqCount w.1 =
          (Finset.univ.filter (fun z : ZMod p × ZMod p =>
            577 * z.1 ^ 4 - 2 * z.1 ^ 2 * z.2 + z.2 ^ 2 = 576 * (N : ZMod p))).card := by
      have hf :=
        (Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun z : ZMod p × ZMod p =>
            577 * z.1 ^ 4 - 2 * z.1 ^ 2 * z.2 + z.2 ^ 2 = 576 * (N : ZMod p)))
          (t := C0)
          (g := fun z : ZMod p × ZMod p => (z.1 ^ 2, z.2))
          (fun z hz => by
            simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            linear_combination hz)
          (fun _ => (1 : ℕ))).symm
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hf
      rw [hf]
      refine Finset.sum_congr rfl fun w hw => ?_
      symm
      unfold sqCount
      refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hz.2.1
      · intro z1 hz1 z2 hz2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hz1 hz2
        exact Prod.ext heq (hz1.2.2.trans hz2.2.2.symm)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨(x, w.2), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
        refine ⟨?_, hx, trivial⟩
        calc
          577 * x ^ 4 - 2 * x ^ 2 * w.2 + w.2 ^ 2
              = 577 * (x ^ 2) ^ 2 - 2 * (x ^ 2) * w.2 + w.2 ^ 2 := by ring
          _ = 577 * w.1 ^ 2 - 2 * w.1 * w.2 + w.2 ^ 2 := by rw [hx]
          _ = 576 * (N : ZMod p) := hw
    rw [h1]
    refine Finset.card_bij (fun z _ => (z.1, (z.2 - z.1 ^ 2) / 24)) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      field_simp [h24]
      linear_combination hz
    · intro z1 _ z2 _ heq
      simp only [Prod.mk.injEq] at heq
      have h1' : z1.1 = z2.1 := heq.1
      have h2' : z1.2 = z2.2 := by
        have := congrArg (24 * ·) heq.2
        field_simp [h24] at this
        rw [h1'] at this
        linear_combination this
      exact Prod.ext h1' h2'
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨(z.1, z.1 ^ 2 + 24 * z.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        linear_combination 576 * hz
      · ext
        · rfl
        · field_simp [h24]; ring
  -- 5. Q2 = sum_{w in C0} sqCount w.2 = sum_y sqCount (577 * N - y^4)
  have hQ2 :
      ∑ w ∈ C0, sqCount w.2 = ∑ y : ZMod p, sqCount (577 * (N : ZMod p) - y ^ 4) := by
    rw [← sum_sqCount_fiber (fun y : ZMod p => 577 * (N : ZMod p) - y ^ 4)]
    have h1 :
        ∑ w ∈ C0, sqCount w.2 =
          (Finset.univ.filter (fun z : ZMod p × ZMod p =>
            577 * z.2 ^ 2 - 2 * z.2 * z.1 ^ 2 + z.1 ^ 4 = 576 * (N : ZMod p))).card := by
      have hf :=
        (Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun z : ZMod p × ZMod p =>
            577 * z.2 ^ 2 - 2 * z.2 * z.1 ^ 2 + z.1 ^ 4 = 576 * (N : ZMod p)))
          (t := C0)
          (g := fun z : ZMod p × ZMod p => (z.2, z.1 ^ 2))
          (fun z hz => by
            simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            linear_combination hz)
          (fun _ => (1 : ℕ))).symm
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hf
      rw [hf]
      refine Finset.sum_congr rfl fun w hw => ?_
      symm
      unfold sqCount
      refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hz.2.2
      · intro z1 hz1 z2 hz2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hz1 hz2
        exact Prod.ext heq (hz1.2.1.trans hz2.2.1.symm)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨(y, w.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
        refine ⟨?_, hy⟩
        calc
          577 * w.1 ^ 2 - 2 * w.1 * y ^ 2 + y ^ 4
              = 577 * w.1 ^ 2 - 2 * w.1 * (y ^ 2) + (y ^ 2) ^ 2 := by ring
          _ = 577 * w.1 ^ 2 - 2 * w.1 * w.2 + w.2 ^ 2 := by rw [hy]
          _ = 576 * (N : ZMod p) := hw
    rw [h1]
    refine Finset.card_bij (fun z _ => (z.1, (577 * z.2 - z.1 ^ 2) / 24)) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      field_simp [h24]
      linear_combination 577 * hz
    · intro z1 _ z2 _ heq
      simp only [Prod.mk.injEq] at heq
      have h1' : z1.1 = z2.1 := heq.1
      have h2' : z1.2 = z2.2 := by
        have := congrArg (24 * ·) heq.2
        field_simp [h24] at this
        rw [h1'] at this
        apply mul_left_cancel₀ h577
        linear_combination this
      exact Prod.ext h1' h2'
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨(z.1, (z.1 ^ 2 + 24 * z.2) / 577), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        field_simp [h577]
        linear_combination 576 * hz
      · ext
        · rfl
        · field_simp [h24, h577]; ring
  -- 6. E1 and E2 from quartic_to_elliptic
  have hE1 :
      (1 + ((Finset.univ.filter (fun z : ZMod p × ZMod p =>
          z.2 ^ 2 = z.1 ^ 3 + 4 * (N : ZMod p) * z.1)).card : ℤ)) =
        ((∑ w ∈ C0, sqCount w.1 : ℕ) : ℤ) + (1 + quadraticChar (ZMod p) (-1)) := by
    rw [sum_sqCount_fiber (fun X : ZMod p => X ^ 3 + 4 * (N : ZMod p) * X), hQ1]
    push_cast
    exact quartic_to_elliptic hp5 hN
  have hE2 :
      (1 + ((Finset.univ.filter (fun z : ZMod p × ZMod p =>
          z.2 ^ 2 = z.1 ^ 3 + 2308 * (N : ZMod p) * z.1)).card : ℤ)) =
        ((∑ w ∈ C0, sqCount w.2 : ℕ) : ℤ) + (1 + quadraticChar (ZMod p) (-1)) := by
    have h2308 : (2308 : ZMod p) * (N : ZMod p) = 4 * (577 * (N : ZMod p)) := by ring
    simp_rw [h2308]
    rw [sum_sqCount_fiber (fun X : ZMod p => X ^ 3 + 4 * (577 * (N : ZMod p)) * X), hQ2]
    push_cast
    exact quartic_to_elliptic hp5 h577N
  -- 7. Q3 + C_inf = E3
  have hE3 :
      ((∑ w ∈ C0, sqCount (w.1 * w.2) : ℕ) : ℤ) +
        ((Finset.univ.filter (fun a : ZMod p => 577 * a ^ 4 - 2 * a ^ 2 + 1 = 0)).card : ℤ) =
        1 + ((Finset.univ.filter (fun z : ZMod p × ZMod p =>
          z.2 ^ 2 = z.1 ^ 3 - 11691 * (N : ZMod p) ^ 2 * z.1 + 35046 * (N : ZMod p) ^ 3)).card : ℤ) := by
    -- Split C0 into w.1 = 0 and w.1 != 0
    let C0z := C0.filter (fun w : ZMod p × ZMod p => w.1 = 0)
    let C0nz := C0.filter (fun w : ZMod p × ZMod p => w.1 ≠ 0)
    have hC0split :
        ∑ w ∈ C0, sqCount (w.1 * w.2) =
          (∑ w ∈ C0z, sqCount (w.1 * w.2)) + ∑ w ∈ C0nz, sqCount (w.1 * w.2) := by
      have := (Finset.sum_filter_add_sum_filter_not C0 (fun w : ZMod p × ZMod p => w.1 = 0)
        (fun w => sqCount (w.1 * w.2))).symm
      simpa [C0z, C0nz] using this
    have hC0z : ((∑ w ∈ C0z, sqCount (w.1 * w.2) : ℕ) : ℤ) = 1 + quadraticChar (ZMod p) (N : ZMod p) := by
      have hconst : ∑ w ∈ C0z, sqCount (w.1 * w.2) = C0z.card := by
        have : ∀ w ∈ C0z, sqCount (w.1 * w.2) = 1 := by
          intro w hw
          have hw0 : w.1 = 0 := (Finset.mem_filter.mp hw).2
          rw [hw0, zero_mul]
          have h1 : (sqCount (0 : ZMod p) : ℤ) = 1 := by
            rw [sqCount_eq_one_add_chi hp5, quadraticChar_zero]; ring
          exact_mod_cast h1
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
      have hcardz : C0z.card = sqCount (576 * (N : ZMod p)) := by
        unfold sqCount
        refine Finset.card_bij (fun w _ => w.2) ?_ ?_ ?_
        · intro w hw
          simp only [C0z, C0, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          rw [hw.2] at hw
          simpa using hw.1
        · intro w1 hw1 w2 hw2 heq
          have h1' : w1.1 = 0 := (Finset.mem_filter.mp hw1).2
          have h2' : w2.1 = 0 := (Finset.mem_filter.mp hw2).2
          exact Prod.ext (h1'.trans h2'.symm) heq
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨(0, v), ?_, rfl⟩
          simp [C0z, C0, hv]
      rw [hconst, hcardz, sqCount_eq_one_add_chi hp5]
      congr 1
      have : (576 : ZMod p) * (N : ZMod p) = (24 : ZMod p) ^ 2 * (N : ZMod p) := by ring
      rw [this, chi_sq_mul h24]
    -- Rewrite C_inf as sum_{t : f(t) = 0} sqCount t
    let f : ZMod p → ZMod p := fun t => t ^ 2 - 2 * t + 577
    have hCinf :
        (Finset.univ.filter (fun a : ZMod p => 577 * a ^ 4 - 2 * a ^ 2 + 1 = 0)).card =
          ∑ t ∈ Finset.univ.filter (fun t : ZMod p => f t = 0), sqCount t := by
      have hinv :
          (Finset.univ.filter (fun a : ZMod p => 577 * a ^ 4 - 2 * a ^ 2 + 1 = 0)).card =
            (Finset.univ.filter (fun b : ZMod p => b ^ 4 - 2 * b ^ 2 + 577 = 0)).card := by
        refine Finset.card_bij (fun a _ => a⁻¹) ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          have ha0 : a ≠ 0 := by
            intro h0; rw [h0] at ha; norm_num at ha
          field_simp [ha0]
          linear_combination ha
        · intro a1 _ a2 _ heq
          exact inv_injective heq
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hb0 : b ≠ 0 := by
            intro h0; rw [h0] at hb
            have : (577 : ZMod p) = 0 := by simpa using hb
            exact h577 this
          refine ⟨b⁻¹, ?_, inv_inv b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          field_simp [hb0]
          linear_combination hb
      rw [hinv]
      have hf :=
        (Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun b : ZMod p => b ^ 4 - 2 * b ^ 2 + 577 = 0))
          (t := Finset.univ.filter (fun t : ZMod p => f t = 0))
          (g := fun b : ZMod p => b ^ 2)
          (fun b hb => by
            simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            linear_combination hb)
          (fun _ => (1 : ℕ))).symm
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hf
      rw [hf]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hft : t ^ 2 - 2 * t + 577 = 0 := (Finset.mem_filter.mp ht).2
      unfold sqCount
      refine Finset.card_bij (fun b _ => b) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb.2
      · intro _ _ _ _ h; exact h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨b, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hb⟩
        calc
          b ^ 4 - 2 * b ^ 2 + 577 = (b ^ 2) ^ 2 - 2 * (b ^ 2) + 577 := by ring
          _ = t ^ 2 - 2 * t + 577 := by rw [hb]
          _ = 0 := hft
    -- Group C0nz by t = w.2 * w.1⁻¹
    have hC0nz :
        ∑ w ∈ C0nz, sqCount (w.1 * w.2) =
          ∑ t ∈ Finset.univ.filter (fun t : ZMod p => f t ≠ 0),
            sqCount ((N : ZMod p) * f t) * sqCount t := by
      have hf :=
        (Finset.sum_fiberwise_of_maps_to
          (s := C0nz)
          (t := Finset.univ.filter (fun t : ZMod p => f t ≠ 0))
          (g := fun w : ZMod p × ZMod p => w.2 * w.1⁻¹)
          (fun w hw => by
            simp only [C0nz, C0, f, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            intro hft
            have hmul : w.1 ^ 2 * ((w.2 * w.1⁻¹) ^ 2 - 2 * (w.2 * w.1⁻¹) + 577) =
                577 * w.1 ^ 2 - 2 * w.1 * w.2 + w.2 ^ 2 := by
              field_simp [hw.2]; ring
            rw [hft, mul_zero] at hmul
            exact h576N (hmul.trans hw.1).symm)
          (fun w => sqCount (w.1 * w.2))).symm
      rw [hf]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hft : f t ≠ 0 := (Finset.mem_filter.mp ht).2
      have hconst :
          ∀ w ∈ C0nz.filter (fun w => w.2 * w.1⁻¹ = t), sqCount (w.1 * w.2) = sqCount t := by
        intro w hw
        simp only [C0nz, Finset.mem_filter] at hw
        have hw1 : w.1 ≠ 0 := hw.1.2
        have hw2 : w.2 = t * w.1 := by
          have := congrArg (· * w.1) hw.2
          field_simp [hw1] at this
          simpa [mul_comm] using this
        have h1 : (sqCount (w.1 * w.2) : ℤ) = (sqCount t : ℤ) := by
          rw [sqCount_eq_one_add_chi hp5, sqCount_eq_one_add_chi hp5]
          congr 1
          have : w.1 * w.2 = w.1 ^ 2 * t := by rw [hw2]; ring
          rw [this, chi_sq_mul hw1]
        exact_mod_cast h1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      congr 1
      -- Fiber size = sqCount (576 * N / f t) = sqCount (N * f t)
      have hfibcard :
          (C0nz.filter (fun w => w.2 * w.1⁻¹ = t)).card =
            sqCount ((576 * (N : ZMod p)) * (f t)⁻¹) := by
        unfold sqCount
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw
          simp only [C0nz, C0, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have hw1 : w.1 ≠ 0 := hw.1.2
          have hw2 : w.2 = t * w.1 := by
            have := congrArg (· * w.1) hw.2
            field_simp [hw1] at this
            simpa [mul_comm] using this
          have hmul : w.1 ^ 2 * f t = 576 * (N : ZMod p) := by
            dsimp only [f]; rw [hw2] at hw; linear_combination hw.1.1
          field_simp [hft]
          exact hmul
        · intro w1 hw1 w2 hw2 heq
          simp only [C0nz, Finset.mem_filter] at hw1 hw2
          have h1' : w1.2 = t * w1.1 := by
            have := congrArg (· * w1.1) hw1.2
            field_simp [hw1.1.2] at this
            simpa [mul_comm] using this
          have h2' : w2.2 = t * w2.1 := by
            have := congrArg (· * w2.1) hw2.2
            field_simp [hw2.1.2] at this
            simpa [mul_comm] using this
          exact Prod.ext heq (by rw [h1', h2', heq])
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hu0 : u ≠ 0 := by
            intro h0
            rw [h0, zero_pow (by norm_num)] at hu
            exact mul_ne_zero h576N (inv_ne_zero hft) hu.symm
          refine ⟨(u, t * u), ?_, rfl⟩
          simp only [C0nz, C0, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, hu0⟩, ?_⟩
          · have hmul : u ^ 2 * f t = 576 * (N : ZMod p) := by
              have := congrArg (· * f t) hu
              field_simp [hft] at this
              exact this
            dsimp only [f] at hmul
            linear_combination hmul
          · field_simp [hu0]
      rw [hfibcard]
      have hchi_eq : (sqCount ((576 * (N : ZMod p)) * (f t)⁻¹) : ℤ) = (sqCount ((N : ZMod p) * f t) : ℤ) := by
        rw [sqCount_eq_one_add_chi hp5, sqCount_eq_one_add_chi hp5]
        congr 1
        have halg : (576 * (N : ZMod p)) * (f t)⁻¹ = (24 * (f t)⁻¹) ^ 2 * ((N : ZMod p) * f t) := by
          field_simp [hft]; ring
        rw [halg, chi_sq_mul (mul_ne_zero h24 (inv_ne_zero hft))]
      exact_mod_cast hchi_eq
    -- Combine C0nz + C_inf = sum_{all t} sqCount (N * f t) * sqCount t
    have hsum_all_t :
        ((∑ w ∈ C0nz, sqCount (w.1 * w.2) : ℕ) : ℤ) +
          ((Finset.univ.filter (fun a : ZMod p => 577 * a ^ 4 - 2 * a ^ 2 + 1 = 0)).card : ℤ) =
          ∑ t : ZMod p, (sqCount ((N : ZMod p) * f t) : ℤ) * (sqCount t : ℤ) := by
      rw [hC0nz, hCinf]
      have hzero_term :
          ∑ t ∈ Finset.univ.filter (fun t : ZMod p => f t = 0), sqCount t =
            ∑ t ∈ Finset.univ.filter (fun t : ZMod p => f t = 0),
              sqCount ((N : ZMod p) * f t) * sqCount t := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hft : f t = 0 := (Finset.mem_filter.mp ht).2
        rw [hft, mul_zero]
        have hsq0 : sqCount (0 : ZMod p) = 1 := by
          have : (sqCount (0 : ZMod p) : ℤ) = 1 := by
            rw [sqCount_eq_one_add_chi hp5, quadraticChar_zero]; ring
          exact_mod_cast this
        rw [hsq0, one_mul]
      rw [hzero_term]
      have hnat :
          (∑ t ∈ Finset.univ.filter (fun t : ZMod p => f t ≠ 0),
              sqCount ((N : ZMod p) * f t) * sqCount t) +
            (∑ t ∈ Finset.univ.filter (fun t : ZMod p => f t = 0),
              sqCount ((N : ZMod p) * f t) * sqCount t) =
            ∑ t : ZMod p, sqCount ((N : ZMod p) * f t) * sqCount t := by
        rw [add_comm]
        exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : ZMod p => f t = 0) _
      exact_mod_cast hnat
    -- Expand sum_{all t}
    have hexp_t :
        ∑ t : ZMod p, (sqCount ((N : ZMod p) * f t) : ℤ) * (sqCount t : ℤ) =
          (p : ℤ) - quadraticChar (ZMod p) (N : ZMod p) +
            ∑ t : ZMod p, quadraticChar (ZMod p) ((N : ZMod p) * t * f t) := by
      have hpt :
          ∀ t : ZMod p,
            (sqCount ((N : ZMod p) * f t) : ℤ) * (sqCount t : ℤ) =
              1 + quadraticChar (ZMod p) t +
                quadraticChar (ZMod p) (N : ZMod p) * quadraticChar (ZMod p) (f t) +
                quadraticChar (ZMod p) ((N : ZMod p) * t * f t) := by
        intro t
        rw [sqCount_eq_one_add_chi hp5, sqCount_eq_one_add_chi hp5, map_mul, map_mul, map_mul]
        ring
      simp_rw [hpt, Finset.sum_add_distrib]
      rw [sum_chi_eq_zero hp5, ← Finset.mul_sum]
      have hsf : ∑ t : ZMod p, quadraticChar (ZMod p) (f t) = -1 := by
        have hrew : ∀ t : ZMod p, f t = (t - 1) ^ 2 - (-576) := by
          intro t; dsimp only [f]; ring
        simp_rw [hrew]
        exact sum_chi_shift_sq_sub hp5 1 (neg_ne_zero.mpr h576)
      rw [hsf]
      simp [ZMod.card]
      ring
    -- Relate sum_t sqCount (N * t * f t) to E3 via two_isogeny + linear scaling
    have hE3_iso :
        ∑ t : ZMod p, (sqCount ((N : ZMod p) * t * f t) : ℤ) =
          (Finset.univ.filter (fun z : ZMod p × ZMod p =>
            z.2 ^ 2 = z.1 ^ 3 - 11691 * (N : ZMod p) ^ 2 * z.1 + 35046 * (N : ZMod p) ^ 3)).card := by
      rw [sum_sqCount_fiber (fun x : ZMod p =>
        x ^ 3 - 11691 * (N : ZMod p) ^ 2 * x + 35046 * (N : ZMod p) ^ 3), Nat.cast_sum]
      have h1 :
          ∑ t : ZMod p, (sqCount ((N : ZMod p) * t * f t) : ℤ) =
            ∑ x : ZMod p, (sqCount ((N : ZMod p) * x * (x ^ 2 + 4 * x - 2304)) : ℤ) := by
        have h := two_isogeny hp5 (N : ZMod p) (-2) 577 h577
        have hl : ∀ t : ZMod p, f t = t ^ 2 + (-2) * t + 577 := by intro t; dsimp only [f]; ring
        have hr : ∀ x : ZMod p, x ^ 2 - 2 * (-2) * x + ((-2) ^ 2 - 4 * 577) = x ^ 2 + 4 * x - 2304 := by
          intro x; ring
        calc
          ∑ t : ZMod p, (sqCount ((N : ZMod p) * t * f t) : ℤ)
              = ∑ t : ZMod p, (sqCount ((N : ZMod p) * t * (t ^ 2 + (-2) * t + 577)) : ℤ) := by
                  refine Finset.sum_congr rfl fun t _ => by rw [hl t]
          _ = ∑ x : ZMod p, (sqCount ((N : ZMod p) * x * (x ^ 2 - 2 * (-2) * x + ((-2) ^ 2 - 4 * 577))) : ℤ) := h
          _ = ∑ x : ZMod p, (sqCount ((N : ZMod p) * x * (x ^ 2 + 4 * x - 2304)) : ℤ) := by
                  refine Finset.sum_congr rfl fun x _ => by rw [hr x]
      rw [h1]
      have h9N : (9 : ZMod p) * (N : ZMod p) ≠ 0 := mul_ne_zero (by
        have : (9 : ZMod p) = 3 * 3 := by norm_num
        rw [this]; exact mul_ne_zero h3 h3) hN
      have h27N : (27 : ZMod p) * (N : ZMod p) ≠ 0 := by
        have : (27 : ZMod p) * (N : ZMod p) = 3 * (9 * (N : ZMod p)) := by ring
        rw [this]; exact mul_ne_zero h3 h9N
      have h8 : (8 : ZMod p) ≠ 0 := by
        have : (8 : ZMod p) = 2 * 4 := by norm_num
        rw [this]; exact mul_ne_zero h2 h4
      have hstep1 :
          ∑ x : ZMod p, (sqCount ((N : ZMod p) * x * (x ^ 2 + 4 * x - 2304)) : ℤ) =
            ∑ s : ZMod p, (sqCount ((N : ZMod p) * s * (s ^ 2 + s - 144)) : ℤ) := by
        have heq :
            ∑ x : ZMod p, (sqCount ((N : ZMod p) * x * (x ^ 2 + 4 * x - 2304)) : ℤ) =
              ∑ s : ZMod p, (sqCount ((N : ZMod p) * (4 * s) * ((4 * s) ^ 2 + 4 * (4 * s) - 2304)) : ℤ) := by
          symm
          exact Fintype.sum_equiv (Equiv.mulLeft₀ 4 h4) _ _ (fun _ => rfl)
        rw [heq]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [sqCount_eq_one_add_chi hp5, sqCount_eq_one_add_chi hp5]
        congr 1
        have halg :
            (N : ZMod p) * (4 * s) * ((4 * s) ^ 2 + 4 * (4 * s) - 2304) =
              (8 : ZMod p) ^ 2 * ((N : ZMod p) * s * (s ^ 2 + s - 144)) := by ring
        rw [halg, chi_sq_mul h8]
      have hstep2 :
          ∑ s : ZMod p, (sqCount ((N : ZMod p) * s * (s ^ 2 + s - 144)) : ℤ) =
            ∑ X : ZMod p, (sqCount (X ^ 3 - 11691 * (N : ZMod p) ^ 2 * X + 35046 * (N : ZMod p) ^ 3) : ℤ) := by
        have heq :
            ∑ X : ZMod p, (sqCount (X ^ 3 - 11691 * (N : ZMod p) ^ 2 * X + 35046 * (N : ZMod p) ^ 3) : ℤ) =
              ∑ s : ZMod p, (sqCount ((9 * (N : ZMod p) * s + 3 * (N : ZMod p)) ^ 3 -
                11691 * (N : ZMod p) ^ 2 * (9 * (N : ZMod p) * s + 3 * (N : ZMod p)) +
                35046 * (N : ZMod p) ^ 3) : ℤ) := by
          symm
          exact Fintype.sum_equiv
            ((Equiv.mulLeft₀ (9 * (N : ZMod p)) h9N).trans (Equiv.addRight (3 * (N : ZMod p))))
            _ _ (fun _ => rfl)
        rw [heq]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [sqCount_eq_one_add_chi hp5, sqCount_eq_one_add_chi hp5]
        congr 1
        have halg :
            (9 * (N : ZMod p) * s + 3 * (N : ZMod p)) ^ 3 -
              11691 * (N : ZMod p) ^ 2 * (9 * (N : ZMod p) * s + 3 * (N : ZMod p)) +
              35046 * (N : ZMod p) ^ 3 =
            (27 * (N : ZMod p)) ^ 2 * ((N : ZMod p) * s * (s ^ 2 + s - 144)) := by ring
        rw [halg, chi_sq_mul h27N]
      rw [hstep1, hstep2]
    have hE3_expand :
        ∑ t : ZMod p, (sqCount ((N : ZMod p) * t * f t) : ℤ) =
          (p : ℤ) + ∑ t : ZMod p, quadraticChar (ZMod p) ((N : ZMod p) * t * f t) := by
      simp_rw [sqCount_eq_one_add_chi hp5, Finset.sum_add_distrib]
      simp [ZMod.card]
    rw [hC0split, Nat.cast_add, add_assoc, hsum_all_t, hC0z, hexp_t, ← hE3_iso, hE3_expand]
    ring
  -- Final assembly in ℤ and cast back to ℕ
  have hZ :
      ((Finset.univ.filter (fun z : ZMod p × ZMod p =>
          577 * z.1 ^ 4 - 2 * z.1 ^ 2 * z.2 ^ 2 + z.2 ^ 4 = 576 * (N : ZMod p))).card : ℤ) +
        ((Finset.univ.filter (fun a : ZMod p => 577 * a ^ 4 - 2 * a ^ 2 + 1 = 0)).card : ℤ) +
        2 * ((p : ℤ) + 1) =
        (1 + ((Finset.univ.filter (fun z : ZMod p × ZMod p =>
          z.2 ^ 2 = z.1 ^ 3 + 4 * (N : ZMod p) * z.1)).card : ℤ)) +
        (1 + ((Finset.univ.filter (fun z : ZMod p × ZMod p =>
          z.2 ^ 2 = z.1 ^ 3 + 2308 * (N : ZMod p) * z.1)).card : ℤ)) +
        (1 + ((Finset.univ.filter (fun z : ZMod p × ZMod p =>
          z.2 ^ 2 = z.1 ^ 3 - 11691 * (N : ZMod p) ^ 2 * z.1 + 35046 * (N : ZMod p) ^ 3)).card : ℤ)) := by
    rw [hCaff]
    linarith [hC0_card, hklein, hE1, hE2, hE3]
  exact_mod_cast hZ

end FiniteField

section RationalObstruction

private lemma mod4_sq_sum_zero (a b : ZMod 4) (h : a ^ 2 + b ^ 2 = 0) :
    (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) := by
  revert a b h
  decide

private lemma mod4_sq_sum_ne_three (a b : ZMod 4) : a ^ 2 + b ^ 2 ≠ 3 := by
  revert a b
  decide

private lemma int_even_of_zmod4 {x : ℤ} (h : (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2) :
    (2 : ℤ) ∣ x := by
  rcases h with h0 | h2
  · have h4 : (4 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 4).mp h0
    exact dvd_trans (by norm_num : (2 : ℤ) ∣ 4) h4
  · have h4 : ((4 : ℕ) : ℤ) ∣ x - 2 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 2) 4).mp (by push_cast; simp [h2])
    rcases h4 with ⟨k, hk⟩
    exact ⟨2 * k + 1, by push_cast at hk; linarith⟩

private lemma no_int_sq_add_sq_mul (N : ℕ) (hN : N % 4 = 3) :
    ∀ d : ℕ, 0 < d → ∀ X Y : ℤ, X ^ 2 + Y ^ 2 ≠ (N : ℤ) * (d : ℤ) ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd X Y heq
    have hz4 : ((X : ZMod 4) ^ 2 + (Y : ZMod 4) ^ 2) = (N : ZMod 4) * (d : ZMod 4) ^ 2 := by
      have := congrArg (Int.cast : ℤ → ZMod 4) heq
      push_cast at this
      exact this
    have hN4 : (N : ZMod 4) = 3 := by
      have : (N : ZMod 4) = ((N % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod N 4).symm
      rw [this, hN]
      rfl
    by_cases heven : d % 2 = 0
    · have hd4 : (d : ZMod 4) ^ 2 = 0 := by
        have hdm : (d : ZMod 4) = ((d % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod d 4).symm
        rw [hdm]
        have hcases : d % 4 = 0 ∨ d % 4 = 2 := by omega
        rcases hcases with h0 | h2
        · simp [h0]
        · rw [h2]; decide
      rw [hd4, mul_zero] at hz4
      obtain ⟨hX4, hY4⟩ := mod4_sq_sum_zero (X : ZMod 4) (Y : ZMod 4) hz4
      obtain ⟨x', hx'⟩ := int_even_of_zmod4 hX4
      obtain ⟨y', hy'⟩ := int_even_of_zmod4 hY4
      have hlt : d / 2 < d := Nat.div_lt_self hd (by omega)
      have hpos : 0 < d / 2 := by omega
      apply ih (d / 2) hlt hpos x' y'
      have hd2 : (d : ℤ) = 2 * ((d / 2 : ℕ) : ℤ) := by omega
      rw [hd2, hx', hy'] at heq
      linarith
    · have hd4 : (d : ZMod 4) ^ 2 = 1 := by
        have hdm : (d : ZMod 4) = ((d % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod d 4).symm
        rw [hdm]
        have hcases : d % 4 = 1 ∨ d % 4 = 3 := by omega
        rcases hcases with h1 | h3
        · simp [h1]
        · rw [h3]; decide
      rw [hN4, hd4, mul_one] at hz4
      exact mod4_sq_sum_ne_three (X : ZMod 4) (Y : ZMod 4) hz4

private lemma part2 (N : ℕ) (hN : N % 4 = 3) :
    ¬ ∃ a b : ℚ, 577 * a ^ 4 - 2 * a ^ 2 * b ^ 2 + b ^ 4 = 576 * (N : ℚ) := by
  rintro ⟨a, b, hab⟩
  let r : ℚ := a ^ 2
  let s : ℚ := (b ^ 2 - a ^ 2) / 24
  have hrs : r ^ 2 + s ^ 2 = (N : ℚ) := by
    dsimp only [r, s]
    linear_combination hab / 576
  let d : ℕ := r.den * s.den
  have hd_pos : 0 < d := Nat.mul_pos r.den_pos s.den_pos
  let X : ℤ := r.num * (s.den : ℤ)
  let Y : ℤ := s.num * (r.den : ℤ)
  have hQ : (X : ℚ) ^ 2 + (Y : ℚ) ^ 2 = (N : ℚ) * (d : ℚ) ^ 2 := by
    have hr : (X : ℚ) = r * (d : ℚ) := by
      dsimp only [X, d]
      push_cast
      rw [← Rat.mul_den_eq_num r]
      ring
    have hs : (Y : ℚ) = s * (d : ℚ) := by
      dsimp only [Y, d]
      push_cast
      rw [← Rat.mul_den_eq_num s]
      ring
    rw [hr, hs]
    linear_combination (d : ℚ) ^ 2 * hrs
  have hZ : X ^ 2 + Y ^ 2 = (N : ℤ) * (d : ℤ) ^ 2 := by exact_mod_cast hQ
  exact no_int_sq_add_sq_mul N hN d hd_pos X Y hZ

end RationalObstruction

section SplitWitness

private lemma part3 (q : ℕ) (hq : q = 3 ∨ (q.Prime ∧ q % 4 = 1)) :
    ∃ a b y z w : ℚ,
      0 < a ∧ 0 < b ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 2 ∧
      b ^ 2 = a ^ 2 + 24 * y ∧
      a.den = q := by
  rcases hq with rfl | ⟨hp, hmod⟩
  · refine ⟨1 / 3, 5 / 3, 1 / 9, 4 / 9, 4 / 3, ?_⟩
    norm_num
  · have : Fact q.Prime := ⟨hp⟩
    have h4 : q % 4 ≠ 3 := by omega
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq h4
    have hu0 : 0 < u := by
      by_contra h
      have hu : u = 0 := by omega
      rw [hu] at huv
      have hsq : v ^ 2 = q := by simpa [sq] using huv
      have hd : v ∣ q := ⟨v, by rw [← hsq, sq]⟩
      rcases hp.eq_one_or_self_of_dvd v hd with hv1 | hvq
      · rw [hv1] at hsq; have := hp.two_le; omega
      · rw [hvq] at hsq; have := hp.two_le; nlinarith
    have hv0 : 0 < v := by
      by_contra h
      have hv : v = 0 := by omega
      rw [hv] at huv
      have hsq : u ^ 2 = q := by simpa [sq] using huv
      have hd : u ∣ q := ⟨u, by rw [← hsq, sq]⟩
      rcases hp.eq_one_or_self_of_dvd u hd with hu1 | huq
      · rw [hu1] at hsq; have := hp.two_le; omega
      · rw [huq] at hsq; have := hp.two_le; nlinarith
    have hne : u ≠ v := by
      intro heq
      rw [heq] at huv
      omega
    obtain ⟨U, V, hVpos, hVU, hUV⟩ : ∃ U V : ℕ, 0 < V ∧ V < U ∧ U ^ 2 + V ^ 2 = q := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨v, u, hu0, hlt, by linarith⟩
      · exact ⟨u, v, hv0, hgt, by linarith⟩
    have hUpos : 0 < U := lt_trans hVpos hVU
    let m : ℕ := U ^ 2 - V ^ 2
    have hm_pos : 0 < m := by
      dsimp only [m]
      have : V ^ 2 < U ^ 2 := by nlinarith
      omega
    have hm_lt : m < q := by
      dsimp only [m]
      have : 0 < V ^ 2 := by nlinarith
      omega
    have hcop : Nat.Coprime m q := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd hm_pos hd
        omega
    let a : ℚ := Rat.mk' (m : ℤ) q (ne_of_gt hp.pos) (by
      simpa [Int.natAbs_natCast] using hcop)
    have ha_div : a = (m : ℚ) / (q : ℚ) := by
      have hnd := Rat.num_div_den a
      have hnum : a.num = (m : ℤ) := rfl
      have hden : a.den = q := rfl
      rw [hnum, hden] at hnd
      simpa using hnd.symm
    let b : ℚ := 5 * a
    let y : ℚ := a ^ 2
    let z : ℚ := (4 * (U : ℚ) ^ 3 * (V : ℚ)) / (q : ℚ) ^ 2
    let w : ℚ := (4 * (U : ℚ) * (V : ℚ) ^ 3) / (q : ℚ) ^ 2
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hp.pos
    have hq_ne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos
    have hU_pos : (0 : ℚ) < (U : ℚ) := by exact_mod_cast hUpos
    have hV_pos : (0 : ℚ) < (V : ℚ) := by exact_mod_cast hVpos
    have hm_q : (m : ℚ) = (U : ℚ) ^ 2 - (V : ℚ) ^ 2 := by
      have hle : V ^ 2 ≤ U ^ 2 := by nlinarith
      dsimp only [m]
      rw [Nat.cast_sub hle]
      push_cast
      rfl
    have hq_q : (q : ℚ) = (U : ℚ) ^ 2 + (V : ℚ) ^ 2 := by exact_mod_cast hUV.symm
    have ha_pos : 0 < a := by rw [ha_div]; exact div_pos (by exact_mod_cast hm_pos) hq_pos
    have hb_pos : 0 < b := by dsimp only [b]; linarith
    have hy_pos : 0 < y := by dsimp only [y]; positivity
    have hz_pos : 0 < z := by dsimp only [z]; positivity
    have hw_pos : 0 < w := by dsimp only [w]; positivity
    have hsum2 : a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 2 := by
      dsimp only [y, z, w]
      rw [ha_div, hm_q]
      field_simp [hq_ne]
      rw [hq_q]
      ring
    have hb_eq : b ^ 2 = a ^ 2 + 24 * y := by
      dsimp only [b, y]; ring
    have haden : a.den = q := rfl
    exact ⟨a, b, y, z, w, ha_pos, hb_pos, hy_pos, hz_pos, hw_pos, hsum2, hb_eq, haden⟩

end SplitWitness

end SunTwentyFourG3

theorem Conjectures.SunTwentyFour.GenusThreeJacobianAndRationalObstructions : (by
  classical
  exact
    (∀ (p N : ℕ) (hp : p.Prime), 5 ≤ p → p ≠ 577 → (N : ZMod p) ≠ 0 →
      letI : Fact p.Prime := ⟨hp⟩
      let C_aff : ℕ :=
        (Finset.univ.filter (fun z : ZMod p × ZMod p =>
          577 * z.1 ^ 4 - 2 * z.1 ^ 2 * z.2 ^ 2 + z.2 ^ 4 = 576 * (N : ZMod p))).card
      let C_inf : ℕ :=
        (Finset.univ.filter (fun a : ZMod p =>
          577 * a ^ 4 - 2 * a ^ 2 + 1 = 0)).card
      let E1 : ℕ := 1 +
        (Finset.univ.filter (fun z : ZMod p × ZMod p =>
          z.2 ^ 2 = z.1 ^ 3 + 4 * (N : ZMod p) * z.1)).card
      let E2 : ℕ := 1 +
        (Finset.univ.filter (fun z : ZMod p × ZMod p =>
          z.2 ^ 2 = z.1 ^ 3 + 2308 * (N : ZMod p) * z.1)).card
      let E3 : ℕ := 1 +
        (Finset.univ.filter (fun z : ZMod p × ZMod p =>
          z.2 ^ 2 = z.1 ^ 3 - 11691 * (N : ZMod p) ^ 2 * z.1 + 35046 * (N : ZMod p) ^ 3)).card
      C_aff + C_inf + 2 * (p + 1) = E1 + E2 + E3) ∧
    (∀ N : ℕ, N % 4 = 3 →
      ¬ ∃ a b : ℚ, 577 * a ^ 4 - 2 * a ^ 2 * b ^ 2 + b ^ 4 = 576 * (N : ℚ)) ∧
    (∀ q : ℕ, (q = 3 ∨ (q.Prime ∧ q % 4 = 1)) →
      ∃ a b y z w : ℚ,
        0 < a ∧ 0 < b ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
        a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 2 ∧
        b ^ 2 = a ^ 2 + 24 * y ∧
        a.den = q)) := by
  exact ⟨SunTwentyFourG3.part1, SunTwentyFourG3.part2, SunTwentyFourG3.part3⟩
