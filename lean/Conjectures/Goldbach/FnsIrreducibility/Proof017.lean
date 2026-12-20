import Conjectures.Goldbach.FnsIrreducibility.Proof008
import Conjectures.Goldbach.FnsIrreducibility.Proof011
import Conjectures.Goldbach.FnsIrreducibility.Proof016

/- FreyCriterion -/
section
namespace Mazur8
open FNS29 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {p : ℕ} {a b c : ℤ}

theorem frey_global_square (hp : p.Prime) (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p)
    (hu : PowerAbove 2 p (frey a b)) {P : GeometricPoint (frey a b)}
    (hn : P ≠ 0) (ht : p • P = 0)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P) :
    ∃ (ζ : (AlgebraicClosure ℚ)) (_ : IsPrimitiveRoot ζ p) (k : ℕ), (k = 0 ∨ k = 2) ∧
      ∀ (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (m : ℤ), Point.map (W' := (frey a b).toAffine) g.toAlgHom P = m • P →
        ∀ n : ℕ, n < p → g ζ = ζ^n → (m:ZMod p)^2 = (n:ZMod p)^k :=
  power_global 2 hp (frey_power_away hp hp11 ha hc cop he) hu hn ht hs

end Mazur8
end

/- OddAll -/
section
namespace Mazur9
open FNS29 Mazur8 WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

def SquareLine (p : ℕ) (E : WeierstrassCurve ℚ) : Prop :=
  ∃ (ζ : (AlgebraicClosure ℚ)) (_ : IsPrimitiveRoot ζ p) (P : GeometricPoint E), P ≠ 0 ∧ p • P = 0 ∧
    ∀ g : (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ), ∃ m : ℤ, Point.map (W' := E.toAffine) g.toAlgHom P = m • P ∧
      (g ζ = ζ ^ 2 → (m : ZMod p) ^ 2 = 1 ∨ (m : ZMod p) ^ 2 = 2 ^ 2)

theorem fourth_impossible {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (t : ZMod p) (hfour : t^4 = 4 ∨ t^4 = -4) (hs : t^2 = 1 ∨ t^2 = 2^2) :
    False := by
  let : Fact p.Prime := ⟨hp⟩
  have small (n : ℕ) (h : 0 < n) (hl : n < 11) : (n : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt h (hl.trans_le hp11))
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using small 2 (by decide) (by decide)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using small 3 (by decide) (by decide)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using small 5 (by decide) (by decide)
  simp only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul t] at hfour
  rcases hs with e|e <;> rw [e] at hfour <;> rcases hfour with h|h
  · apply h3
    linear_combination -h
  · apply h5
    linear_combination h
  · apply mul_ne_zero (pow_ne_zero 2 h2) h3
    linear_combination h
  · apply mul_ne_zero (pow_ne_zero 2 h2) h5
    linear_combination h

theorem no_square_good {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {A B : ℤ} : ¬ SquareLine p (goodCurve A B) := by
  rintro ⟨ζ,hζ,P,hn,ht,hs⟩
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨R,h2⟩ := exists_place_at_two
  let v := R.valuation
  rcases P with _ | ⟨x,y,hxy⟩
  · exact hn rfl
  let P : GeometricPoint (goodCurve A B) := .some x y hxy
  have hord : addOrderOf P = p := addOrderOf_eq_prime ht hn
  obtain ⟨hx,hy⟩ := good_coords_integral v h2 ho hxy ht
  obtain ⟨g,hg⟩ := exists_frobenius_powers_on_finset_at_two v h2 {x,y,ζ}
  have hgζ : g ζ = ζ^2 := by
    apply frobenius_unity_at_two v h2 hp ho g hζ
    have hunit : v ζ = 1 := (pow_eq_one_iff_of_nonneg zero_le hp.ne_zero).mp
      (by rw [← map_pow,hζ.pow_eq_one,map_one])
    simpa using hg ζ (by simp) hunit.le 1
  obtain ⟨m,hm,hsig⟩ := hs g
  let G := Point.map (W' := (goodCurve A B).toAffine) g.toAlgHom
  have hpow (n : ℕ) :
      Point.map (W' := (goodCurve A B).toAffine) (g ^ n).toAlgHom P = m ^ n • P := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero,one_smul]
      rfl
    | succ n ih =>
      rw [pow_succ' g,pow_succ m]
      change G (Point.map (W' := (goodCurve A B).toAffine) (g ^ n).toAlgHom P) = _
      change G P = m • P at hm
      rw [ih,map_zsmul,hm,mul_smul]
  have hF := good_frobenius_fourth_eq v h2 ho g hxy ht (hg x (by simp) hx 4)
    (hg y (by simp) hy 4)
  have hscalar (b : ℤ) (he : m ^ 4 • P = b • P) : (m : ZMod p) ^ 4 = (b : ZMod p) := by
    rw [← Int.cast_pow,ZMod.intCast_eq_intCast_iff_dvd_sub,← hord,
      addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,he]
  apply fourth_impossible hp hp11 m _ (hsig hgζ)
  split at hF
  · left
    have he : m ^ 4 • P = (4 : ℕ) • P := (hpow 4).symm.trans hF
    simpa using hscalar (↑(4 : ℕ)) (by rw [natCast_zsmul,he])
  · right
    have he : m ^ 4 • P = -((4 : ℕ) • P) := (hpow 4).symm.trans hF
    simpa using hscalar (-(↑(4 : ℕ))) (by rw [neg_smul,natCast_zsmul,he])

theorem SquareLine.of_congruent {p : ℕ} {E F : WeierstrassCurve ℚ} (h : SquareLine p E)
    (hc : TorsionCongruent p E F) : SquareLine p F := by
  obtain ⟨ζ,hζ,P,hn,hp,hs⟩ := h
  obtain ⟨u, hu, he⟩ := hc
  let Q : torsion p E := ⟨P, by
    change (p : ℤ) • P = 0
    rwa [natCast_zsmul]⟩
  refine ⟨ζ,hζ,(u Q).val, ?_, ?_, ?_⟩
  · intro hz
    have hz' : u Q = u 0 := by rw [map_zero]; exact Subtype.ext hz
    exact hn (congrArg Subtype.val (hu.injective hz'))
  · rw [← natCast_zsmul]
    exact (u Q).property
  · intro g
    obtain ⟨m,hm,hpow⟩ := hs g
    have hQ : torsionAction p E g Q = m • Q := Subtype.ext hm
    have huQ := he g Q
    rw [hQ, map_zsmul] at huQ
    exact ⟨m, congrArg Subtype.val huQ.symm,hpow⟩

theorem SquareLine.frey_twist {p : ℕ} {a b : ℤ} (hs : SquareLine p (frey a b))
    {d : ℤ} (hd : d ≠ 0) : SquareLine p (freyCurve a b d) := by
  rw [show frey a b = freyCurve a b 1 by ext <;> simp [frey, freyCurve]] at hs
  obtain ⟨ζ,hζ,P,hn,hp,hP⟩ := hs
  have hd' : (d : (AlgebraicClosure ℚ)) ≠ 0 := by exact_mod_cast hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((d : (AlgebraicClosure ℚ))⁻¹) (n := 2) (by decide)
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hz
    exact inv_ne_zero hd' hz.symm
  let u := Units.mk0 z hz₀
  have hu : (u : (AlgebraicClosure ℚ)) ^ 2 * (d : (AlgebraicClosure ℚ)) = ((1 : ℤ) : (AlgebraicClosure ℚ)) := by
    rw [Int.cast_one, show (u : (AlgebraicClosure ℚ)) ^ 2 = _ from hz, inv_mul_cancel₀ hd']
  let e := freyTwistPointEquiv a b u hu
  refine ⟨ζ,hζ,e P, fun h => hn (e.injective (h.trans e.map_zero.symm)), ?_, ?_⟩
  · rw [← map_nsmul, hp, map_zero]
  · intro g
    obtain ⟨m,hm,hpow⟩ := hP g
    have hsq : g (u : (AlgebraicClosure ℚ)) ^ 2 = (u : (AlgebraicClosure ℚ)) ^ 2 := by
      change g z ^ 2 = z ^ 2
      rw [← map_pow, hz, map_inv₀, map_intCast]
    have heq := (congrArg e hm).trans (map_zsmul e m P)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨m,(freyTwistPointEquiv_intertwines_fixed a b u hu g h P).symm.trans heq,hpow⟩
    · have he := (freyTwistPointEquiv_intertwines_neg a b u hu g h P).symm.trans heq
      refine ⟨-m,(neg_eq_iff_eq_neg.mp he).trans (neg_smul m (e P)).symm,?_⟩
      simpa only [Int.cast_neg,(by decide : Even 2).neg_pow] using hpow

theorem square_good_twist {p : ℕ} {a b : ℤ} (ha : a % 2 = 1) (hb : (4 : ℤ) ∣ b)
    (hs : SquareLine p (frey a b)) :
    ∃ A B : ℤ, (2 ∣ A ↔ (8 : ℤ) ∣ b) ∧ SquareLine p (goodCurve A B) := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨δ, hδ, hm⟩ : ∃ δ : ℤ, δ ^ 2 = 1 ∧ (4 : ℤ) ∣ δ ^ 3 * a + 1 := by
    rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with h | h
    · exact ⟨-1, by decide, by norm_num; omega⟩
    · exact ⟨1, by decide, by norm_num; omega⟩
  obtain ⟨m,hm⟩ := hm
  have hd : 2 * δ ≠ 0 :=
    mul_ne_zero (by decide) (fun h => by rw [h] at hδ; norm_num at hδ)
  have hc : scaleTwo 0 0 4 • freyCurve a b (2 * δ) = goodCurve (3 * k) (-m) := by
    rw [good_model_change a b δ k m (by rw [hδ, one_mul, hk]) hm]
    ext <;> simp [goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  refine ⟨3 * k, -m, by omega, ?_⟩
  rw [← hc]
  exact (hs.frey_twist hd).of_congruent (rational_change_torsion_congruent _ _ _)

theorem odd_no_line {p : ℕ} {a b c : ℤ} (hp : p.Prime) (hp11 : 11 ≤ p) (ha : a ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p) (ho : c % 2 = 1) :
    ¬ FNS29.Stable p (FNS29.frey a b) := by
  intro h
  have hb := four_dvd_of_odd_base hp (by omega) ha he ho h
  have ha' : a % 2 = 1 := by
    have := parity_of_odd_sum (odd_sum_of_odd_c he ho)
    omega
  obtain ⟨P,hn,ht,hs⟩ := h
  obtain ⟨ζ,hζ,k,hk,hg⟩ := frey_global_square hp hp11 ha (by omega) cop he
    (power_above_two hp hp11 cop) hn ht hs
  have hline : SquareLine p (frey a b) := by
    refine ⟨ζ,hζ,P,hn,ht,fun g => ?_⟩
    obtain ⟨m,hm⟩ := hs g
    refine ⟨m,hm,fun heq => ?_⟩
    have hm' := hg g m hm 2 (by omega) heq
    rcases hk with rfl|rfl
    · exact Or.inl (by simpa only [pow_zero] using hm')
    · exact Or.inr (by simpa using hm')
  obtain ⟨_,_,_,hgood⟩ := square_good_twist ha' hb hline
  exact no_square_good hp hp11 hgood

end Mazur9
end

/- TraceSieve -/
section
namespace Mazur9
open FNS29 Mazur8
open scoped Classical
variable {p q : ℕ} {a b c : ℤ}

theorem six_dvd (hp : p.Prime) (hp11 : 11 ≤ p) (ha : a ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p)
    (hs : Stable p (frey a b)) : 6 ∣ c := by
  have h := remaining_of_stable hp (by omega) ha cop he hs
  have ho := fun hodd => odd_no_line hp hp11 ha cop he hodd hs
  rcases h.2 with ⟨h6,_⟩|⟨h9,_⟩
  · exact h6
  exact (ho (by omega)).elim

theorem primorial_dvd (hp : p.Prime) (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p)
    (hs : Stable p (frey a b)) (hq : q.Prime) (hl : 2*q+1 < p) : (q : ℤ) ∣ c := by
  have h6 := six_dvd hp hp11 ha cop he hs
  by_cases h : 3 < q
  · exact small_dvd hp hp11 ha hc cop he h6 hs hq h hl
  have := hq.two_le
  rcases (by omega : q = 2 ∨ q = 3) with rfl|rfl <;> norm_num <;> omega

theorem initial_primes (hp : p.Prime) (hp29 : 29 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p)
    (hs : Stable p (frey a b)) : (30030 : ℤ) ∣ c := by
  have h6 := six_dvd hp (by omega) ha cop he hs
  have h5 := primorial_dvd hp (by omega) ha hc cop he hs (by decide : Nat.Prime 5) (by omega)
  have h7 := primorial_dvd hp (by omega) ha hc cop he hs (by decide : Nat.Prime 7) (by omega)
  have h11 := primorial_dvd hp (by omega) ha hc cop he hs (by decide : Nat.Prime 11) (by omega)
  have h13 := primorial_dvd hp (by omega) ha hc cop he hs (by decide : Nat.Prime 13) (by omega)
  norm_num at h5 h7 h11 h13
  change (6*5*7*11*13 : ℤ) ∣ c
  apply IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) _ h13
  apply IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) _ h11
  apply IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) _ h7
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_nat_coprime.mpr (by decide)) h6 h5

variable [hp' : Fact p.Prime]

theorem trace_at_p (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p)
    (hs : Stable p (frey a b)) (hd : ¬ (p:ℤ) ∣ c) : (residueTrace p a b)^2 = 1 := by
  have h6 := six_dvd hp'.out hp11 ha cop he hs
  obtain ⟨P,hn,ht,hf⟩ := frey_fixed hp11 ha hc cop he h6 hd hs
  exact trace_sq_of_frob_sq (by omega : 3 < p)
    (residue_elliptic (by omega) he hd) hn ht hf

theorem good_trace (hp11 : 11 ≤ p) (ha : a ≠ 0) (hc : c ≠ 0)
    (cop : Nat.Coprime a.natAbs b.natAbs) (he : a^2+b^3=c^p)
    (hs : Stable p (frey a b)) [Fact q.Prime] (h3 : 3 < q) (hd : ¬ (q : ℤ) ∣ c) :
    (intTrace q a b : ZMod p)^2 = ((q:ZMod p)+1)^2 := by
  by_cases h : q = p
  · subst q
    have ht := trace_at_p hp11 ha hc cop he hs hd
    have heq := congrArg (Int.castRingHom (ZMod p)) (count_eq h3 (good_at_q h3 he hd))
    simp only [map_add,map_natCast,map_one,Int.coe_castRingHom,ZMod.natCast_self,zero_add,
      residue_count_trace h3 he hd] at heq
    have htr : (intTrace p a b : ZMod p) = residueTrace p a b := by linear_combination -heq
    rw [htr,ht,ZMod.natCast_self,zero_add,one_pow]
  exact away_trace hp'.out hp11 ha hc cop he (six_dvd hp'.out hp11 ha cop he hs) hs h3 h hd

end Mazur9
end
