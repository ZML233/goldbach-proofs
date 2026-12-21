import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.Contract
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchMoment

/- Adapted for prime-power fields from PrimeGap186Kloosterman2Correlation
   (BirchMoment, BirchDefs, BirchZeta), based on gfhdhytghd's
   FriedlanderIwaniec1985Tau3Ap58over115 at f4c721348ad9eaa771f94ca31ca511989fca50c4.
   The underlying Dwork theory is from yanshaokai's verified Kl3 formalization
   at 63445203fd0c05cb0e0198d20674c852ec5d0b94. Portions derive from
   Google DeepMind formal-papers, Apache-2.0.
   https://github.com/google-deepmind/formal-papers/tree/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/
open Dwork Dwork.Birch
noncomputable section
namespace Kl3Mill.Moments

/-- Total additive phase on the 2k atoms above one point of the curve. -/
def phaseQ {K : Type*} [Field K] {k : ℕ} (r s : ℕ) (a b : Kˣ) (x : Pt K k) : K :=
  ∑ i, phase (a * x.1 ^ r) (b * x.1 ^ s) (x.2 i)

def momentQ (p d r s : ℕ) [Fact p.Prime] (a b : (FqSubfield p d 1)ˣ) (k m : ℕ) : ℤ :=
  if m = 0 then 0 else
    ∑ x : Pt (FqSubfield p d m) k,
      traceValue (fqTrace p d m (phaseQ r s (extendU p d m a) (extendU p d m b) x))

def twist {p d : ℕ} [Fact p.Prime] (c : (ZMod p)ˣ) (a : (FqSubfield p d 1)ˣ) :=
  zmodUnitInFq p d 1 c ^ 2 * a

lemma twist_one {p d : ℕ} [Fact p.Prime] (a : (FqSubfield p d 1)ˣ) :
    twist 1 a = a := by
  have h : zmodUnitInFq p d 1 1 = 1 := by
    apply Units.ext
    apply Subtype.ext
    simp only [zmodUnitInFq_coe, Units.val_one, map_one, Subfield.coe_one]
  rw [twist, h, one_pow, one_mul]

lemma extend_twist (p d m : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) (a : (FqSubfield p d 1)ˣ) :
    extendU p d m (twist c a) = zmodUnitInFq p d m c ^ 2 * extendU p d m a := by
  have h : extendU p d m (zmodUnitInFq p d 1 c) = zmodUnitInFq p d m c := by
    apply Units.ext
    rfl
  unfold extendU at *
  rw [twist, map_mul, map_pow, h]

variable {p d r s k m : ℕ} [Fact p.Prime] {a b : (FqSubfield p d 1)ˣ}

private theorem sum_curve_pow {K F : Type*} [Field K] [Fintype K] [Fintype Kˣ] [Field F]
    (r s : ℕ) (ψ : AddChar K F) (a b : Kˣ) :
    (∑ z : Kˣ, C ψ (a * z ^ r) (b * z ^ s) ^ (2 * k)) =
      ∑ x : Pt K k, ψ (phaseQ r s a b x) := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hpow (x : F) : x ^ (2 * k) = ∏ _i : Fin (2 * k), x := by simp
  rw [hpow, C_eq_sum, Finset.prod_univ_sum]
  have hψ (t : Finset (Fin (2 * k))) (g : Fin (2 * k) → K) :
      ψ (∑ i ∈ t, g i) = ∏ i ∈ t, ψ (g i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i u hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ψ.map_add_eq_mul, ih]
  simp only [Fintype.piFinset_univ, phaseQ, hψ]

theorem sum_centerAt_pow {F : Type*} [Field F] {ω : F}
    (hω : ω ^ p = 1) (hω1 : ω ≠ 1) (hm : 1 ≤ m) :
    (∑ c : (ZMod p)ˣ, ∑ z : (FqSubfield p d m)ˣ,
      centerAt p d r s m (twist c a) (twist c b) z ω hω ^ (2 * k)) =
      (momentQ p d r s a b k m : F) := by
  classical
  let ψ := canonicalAddChar p d m ω hω
  let α := extendU p d m a
  let β := extendU p d m b
  have hterm (c : (ZMod p)ˣ) (z : (FqSubfield p d m)ˣ) :
      centerAt p d r s m (twist c a) (twist c b) z ω hω =
        C (ψ.mulShift (zmodUnitInFq p d m c : FqSubfield p d m)) (α * z ^ r) (β * z ^ s) := by
    rw [C_mulShift, centerAt, extend_twist, extend_twist, mul_assoc, mul_assoc]
  simp_rw [hterm, sum_curve_pow]
  rw [Finset.sum_comm, momentQ, ite_eq_right (by omega : m ≠ 0), Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ c : (ZMod p)ˣ, ω ^ (fqTrace p d m (zmodInFq p d m (c : ZMod p) *
    phaseQ r s α β x)).val) = _
  simp_rw [fqTrace_mul_zmod]
  exact sum_zmod_units_trace hω hω1 _

theorem moment_real {ω : ℂ} (hω : ω ^ p = 1) (hω1 : ω ≠ 1)
    (hm : 1 ≤ m) :
    (momentQ p d r s a b k m : ℝ) =
      ∑ c : (ZMod p)ˣ, ∑ z : (FqSubfield p d m)ˣ,
        ‖centerAt p d r s m (twist c a) (twist c b) z ω hω‖ ^ (2 * k) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast, ← sum_centerAt_pow hω hω1 hm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  let x := centerAt p d r s m (twist c a) (twist c b) z ω hω
  have hs : star x = x := star_C _ _ _
  have he : x ^ 2 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [sq x, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [← RCLike.star_def, hs]
  rw [pow_mul, pow_mul, Complex.ofReal_pow, he]

theorem moment_nonneg (p d r s : ℕ) [Fact p.Prime] (a b : (FqSubfield p d 1)ˣ) (k m : ℕ) :
    0 ≤ momentQ p d r s a b k m := by
  by_cases hm : 1 ≤ m
  · have hp : p.Prime := Fact.out
    suffices (0 : ℝ) ≤ (momentQ p d r s a b k m : ℝ) by exact_mod_cast this
    rw [moment_real (expTwoPiI_pow hp.ne_zero) (expTwoPiI_ne_one hp.one_lt) hm]
    positivity
  simp [momentQ, show m = 0 by omega]

theorem norm_centerAt_pow {ω : ℂ} (hω : ω ^ p = 1) (hω1 : ω ≠ 1)
    (hm : 1 ≤ m) (z : (FqSubfield p d m)ˣ) :
    ‖centerAt p d r s m a b z ω hω‖ ^ (2 * k) ≤ (momentQ p d r s a b k m : ℝ) := by
  rw [moment_real hω hω1 hm]
  refine le_trans ?_ (Finset.single_le_sum (f := fun c : (ZMod p)ˣ =>
      ∑ t : (FqSubfield p d m)ˣ, ‖centerAt p d r s m (twist c a) (twist c b) t ω hω‖ ^ (2 * k))
      (fun _ _ => by positivity) (Finset.mem_univ 1))
  simp only [twist_one]
  exact Finset.single_le_sum (f := fun t => ‖centerAt p d r s m a b t ω hω‖ ^ (2 * k))
    (fun _ _ => by positivity) (Finset.mem_univ z)

private theorem card_atom (K : Type*) [Field K] [Fintype K] [Fintype Kˣ] :
    Fintype.card (Atom K) ≤ Fintype.card K ^ 7 := by
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hraw : Fintype.card (Raw K) ≤ q ^ 5 := by
    have h : Fintype.card Kˣ ≤ q := Fintype.card_le_of_injective Units.val Units.val_injective
    rw [show Fintype.card (Raw K) = Fintype.card Kˣ ^ 5 by
      simp only [Raw, Fintype.card_prod]; ring]
    exact Nat.pow_le_pow_left h _
  have h1 : 1 ≤ q ^ 5 := one_le_pow₀ (by omega)
  have h2 : q ≤ q ^ 5 := Nat.le_self_pow (by decide) _
  have h3 : q * q ≤ q ^ 5 := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : 4 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  calc
    Fintype.card (Atom K) = Fintype.card (Raw K) + (1 + (q + q * q)) := by
      simp only [Atom, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, q]
    _ ≤ 4 * q ^ 5 := by omega
    _ ≤ q ^ 2 * q ^ 5 := Nat.mul_le_mul_right _ h4
    _ = Fintype.card K ^ 7 := (pow_add q 2 5).symm


theorem moment_le (p d r s : ℕ) [Fact p.Prime] (hd : 1 ≤ d)
    (a b : (FqSubfield p d 1)ˣ) (k m : ℕ) :
    momentQ p d r s a b k m ≤ (((p^d : ℕ) : ℤ) ^ (2 + 14 * k)) ^ m := by
  by_cases hm : m = 0
  · simp [momentQ, hm]
  let K := FqSubfield p d m
  have hq : Fintype.card K = (p^d)^m := by
    rw [card_fqSubfield p d m hd (by omega), pow_mul]
  have hp : p ≤ Fintype.card K := by
    rw [hq]
    exact (Nat.le_self_pow (by omega : d ≠ 0) p).trans (Nat.le_self_pow hm _)
  have hpt : Fintype.card (Pt K k) * p ≤ ((p^d) ^ (2 + 14 * k)) ^ m := by
    have hu : Fintype.card Kˣ ≤ Fintype.card K :=
      Fintype.card_le_of_injective Units.val Units.val_injective
    simp only [Pt, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine (Nat.mul_le_mul (Nat.mul_le_mul hu
      (Nat.pow_le_pow_left (card_atom K) _)) hp).trans ?_
    generalize h : Fintype.card K = n
    rw [← pow_mul, ← pow_succ', ← pow_succ]
    rw [← h, hq, ← pow_mul (p^d), ← pow_mul (p^d)]
    exact le_of_eq (congr_arg ((p^d) ^ ·) (by ring))
  unfold momentQ
  rw [ite_eq_right hm]
  calc
    _ ≤ ∑ _x : Pt K k, (p : ℤ) := Finset.sum_le_sum fun x _ => by
      unfold traceValue
      split <;> omega
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact_mod_cast hpt

end Kl3Mill.Moments
end
