import Conjectures.TwinPrimes.OddtwinSignedSieveProducts.LeftGram
import Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Triple

/- SPDX-License-Identifier: Apache-2.0
   Complementary divisor estimates for the left Gram form. -/

-- LGGram
section
/-! Retaining the signed real part of the entire nondiagonal term.
The equivalence-relation decomposition is adapted from CGU.psd_cs in
OddtwinCuspGeometricUnfolding.lean. The norm comparison follows
LeftGram.gram_err in OddtwinSignedSieveProducts/LeftGram.lean. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
variable {P R : M F z} {D : M F r} {ψ : AddChar F ℂ}

omit [Fintype F] in
set_option maxHeartbeats 1600000 in
lemma gram_norm_real {J : Type} [Fintype J] (Q : F[X])
    (C : J → Matrix (Fin 2) (Fin 2) (RatFunc F))
    (hC : ∀ x, IsUnit (C x).det) (a : J → ℂ) :
    let g := ∑ x, ∑ y, (Nat.card (Sg Q (C x) (C y)) : ℂ) * conj (a x) * a y
    ‖g‖ = g.re := by
  let R : J → J → Prop := fun x y => Nonempty (Sg Q (C x) (C y))
  have Rrefl : ∀ x, R x x := fun x => ⟨qone Q (C x) (hC x)⟩
  have Rsymm : ∀ x y, R x y → R y x := fun x y h => h.elim fun g => ⟨qadj Q (hC x) (hC y) g⟩
  have Rtrans : ∀ x y z, R x y → R y z → R x z := fun x y z h h' =>
    h.elim fun g => h'.elim fun g' => ⟨qmul Q (hC y) g g'⟩
  let N : J → J → ℕ := fun x y => Nat.card (Sg Q (C x) (C y))
  have Nrel : ∀ x y, R x y → N x y = N x x := fun x y h =>
    h.elim fun g => qcard_eq1 Q (hC x) (hC y) g
  have Nnot : ∀ x y, ¬ R x y → N x y = 0 := fun x y h => by
    simp only [N]
    rw [Nat.card_eq_zero]
    left
    exact not_nonempty_iff.mp h
  have Ndiag : ∀ x y, R x y → N y y = N x x := fun x y h => by
    rw [← Nrel y x (Rsymm x y h)]
    simp only [N]
    rw [← qcard_symm Q (hC x) (hC y)]
    exact Nrel x y h
  let cls : J → Finset (J) := fun x => Finset.univ.filter (fun l => R x l)
  let w : J → ℝ := fun l => (N l l : ℝ) / (cls l).card
  let e : J → J → ℝ := fun l x => if R l x then 1 else 0
  have hw : ∀ l, 0 ≤ w l := fun l => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have key : ∀ x y, (N x y : ℝ) = ∑ l, w l * e l x * e l y := by
    intro x y
    by_cases hxy : R x y
    · have hterm : ∀ l, w l * e l x * e l y =
          if R x l then (N x x : ℝ) / (cls x).card else 0 := by
        intro l
        by_cases hl : R x l
        · have hlx : R l x := Rsymm x l hl
          have hly : R l y := Rtrans l x y hlx hxy
          have hcls : cls l = cls x := by
            ext m
            simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => Rtrans x l m hl h, fun h => Rtrans l x m hlx h⟩
          simp only [e, w, ite_eq_left hlx, ite_eq_left hly, ite_eq_left hl, mul_one, hcls, Ndiag x l hl]
        · have hn : ¬ R l x := fun h => hl (Rsymm l x h)
          simp only [e, ite_eq_right hn, ite_eq_right hl, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl (fun l _ => hterm l), ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, Nrel x y hxy]
      have hmem : x ∈ cls x := by simp [cls, Rrefl x]
      have hpos : ((cls x).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨x, hmem⟩).ne'
      change (N x x : ℝ) = ((cls x).card : ℝ) * ((N x x : ℝ) / (cls x).card)
      field_simp
    · rw [Nnot x y hxy]
      push_cast
      symm
      apply Finset.sum_eq_zero
      intro l _
      by_cases h1 : R l x
      · by_cases h2 : R l y
        · exact absurd (Rtrans x l y (Rsymm l x h1) h2) hxy
        · simp [e, h2]
      · simp [e, h1]
  have hN (x y : J) : (Nat.card (Sg Q (C x) (C y)) : ℂ) =
      ((∑ l, w l * e l x * e l y : ℝ) : ℂ) := by
    rw [← key x y]
    push_cast
    rfl
  dsimp only
  simp_rw [hN]
  rw [qexpand w e e a a]
  let W (l : J) := ∑ x, (e l x : ℂ) * a x
  have he : (∑ l, (w l : ℂ) * (conj (W l) * W l)) = ((∑ l, w l * ‖W l‖^2 : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun l _ => ?_
    rw [Complex.conj_mul']
  change ‖∑ l, (w l : ℂ) * (conj (W l) * W l)‖ =
    (∑ l, (w l : ℂ) * (conj (W l) * W l)).re
  rw [he, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg]
  exact sum_nonneg fun l _ => mul_nonneg (hw l) (sq_nonneg _)

set_option maxHeartbeats 1600000 in
lemma leftGram_norm_real (L : F[X]) (w : (Fin f → F) → ℂ) :
    ‖leftGram L w‖ = (leftGram L w).re := by
  apply gram_norm_real
  intro x
  rw [isUnit_iff_ne_zero, ef_det_test]
  exact pow_ne_zero _ ef_tt_ne

set_option maxHeartbeats 1600000 in
def covariance (L Q : F[X]) (w : (Fin f → F) → ℂ) : ℝ :=
  ∑ S ∈ frequencies F (f - Q.natDegree), ∑ y, ∑ y',
    if L ∣ Q * S.val ∧ Rel (Q * S.val) y y'
      then (conj (w y') * w y).re else 0

set_option maxHeartbeats 1600000 in
lemma exact_covariance (L Q : F[X]) (hQ : Q ≠ 0) (hl : Q ∣ L)
    (w : (Fin f → F) → ℂ) :
    ‖leftGram L w‖ = (∑ y, ‖w y‖^2) + covariance L Q w := by
  rw [leftGram_norm_real, leftGram_eq L Q hQ hl, Complex.add_re]
  simp only [covariance, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, apply_ite
    Complex.re, Complex.zero_re]

set_option maxHeartbeats 1600000 in
lemma gram_err_signed (L Q : F[X]) (hQ : Q ≠ 0) (hd : Q.natDegree = 2*z) (hl : Q ∣ L)
    (w v : (Fin f → F) → ℂ) :
    ‖leftGram L w‖ ≤
    4 * (∑ y, ‖w y‖^2) +
      6 * ((Fintype.card F:ℝ)^(f-2*z) * ∑ y, ‖w y - v y‖^2) +
      2 * covariance L Q v := by

  have h := gram_add L v (w-v)
  rw [show v+(w-v) = w by abel] at h
  have he := leftGram_le L Q hQ hl (w-v)
  have hu := exact_covariance L Q hQ hl v
  rw [hd] at he
  simp only [Pi.sub_apply] at he
  have hdv : (∑ y, ‖v y‖^2) ≤ 2*(∑ y, ‖w y‖^2) + 2*(∑ y, ‖w y-v y‖^2) := by
    rw [mul_sum,mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have hy := norm_sub_le (w y) (w y - v y)
    rw [sub_sub_cancel] at hy
    have hs := pow_le_pow_left₀ (norm_nonneg _) hy 2
    nlinarith [sq_nonneg (‖w y‖ - ‖w y-v y‖)]
  have hq : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have hb := le_mul_of_one_le_left (show 0 ≤ ∑ y, ‖w y-v y‖^2 from
    sum_nonneg fun _ _ => sq_nonneg _) (one_le_pow₀ hq (n := f-2*z))
  linarith

end FruitG1.LeftGain
end
end

-- LGZero
section
/-! Removing the exact zero frequency before the Gram inequality.
The estimate for the border follows the orthogonal packet argument of
xiao-qiu-qiu in OddtwinSignedSieveProducts/SharpWeight.lean (Apache 2.0). -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
variable {P R : M F z} {D : M F r} {ψ : AddChar F ℂ}

set_option maxHeartbeats 1600000 in
def zeroMode (F : Type) [Field F] [Fintype F] (m : ℕ) : ℂ :=
  (frequencies F m).card

set_option maxHeartbeats 1600000 in
def centered (ψ : AddChar F ℂ) (P R D : F[X]) (H b f : ℕ) (y : Fin f → F) : ℂ :=
  weightPlus ψ P R D H b f y - zeroMode F (b - D.natDegree)

set_option maxHeartbeats 1600000 in
lemma centered_eq (ψ : AddChar F ℂ) (P R D : F[X]) (H b : ℕ) (y : Fin f → F) :
    centered ψ P R D H b f y - weight ψ P R D H b f y =
      band ψ P R D (b-D.natDegree) (border F H) y := by
  unfold centered zeroMode
  rw [sub_right_comm, diff_eq, add_sub_cancel_right]

set_option maxHeartbeats 1600000 in
lemma band_zero (hψ : ψ ≠ 1) (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    (hf : f+r+1 = z+H+m) (D : M F r) {T : Finset (Marks F H)}
    (ht : ∀ t ∈ T, t ≠ 0) :
    ∑ y : Fin f → F, band ψ P.val R.val D.val m T y = 0 := by
  unfold band
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  obtain ⟨hn,hm⟩ := signal_mem hc hz hf ht hx
  rw [← mul_sum, sum_head hψ hm, ite_eq_right hn, mul_zero]

set_option maxHeartbeats 1600000 in
theorem weight_zero (hψ : ψ ≠ 1) (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (D : M F r) :
    ∑ y, weight ψ P.val R.val D.val H b f y = 0 := by
  simp_rw [weight_eq, D.property.2]
  exact band_zero hψ hc hz (by omega) D fun _ hx => core_ne hx

set_option maxHeartbeats 1600000 in
theorem centered_zero (hψ : ψ ≠ 1) (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (D : M F r) :
    ∑ y, centered ψ P.val R.val D.val H b f y = 0 := by
  have he := band_zero (m:=b-r) (f:=f) hψ hc hz (by omega) D (T:=border F H)
    (fun _ hx => (mem_erase.mp hx).1)
  have hw := weight_zero hψ hc hz hr hf D
  simp_rw [fun y : Fin f → F => sub_eq_iff_eq_add.mp (centered_eq ψ P.val R.val D.val H b y)]
  rw [sum_add_distrib, D.property.2, he, hw, add_zero]

set_option maxHeartbeats 1600000 in
theorem plus_total (hψ : ψ ≠ 1) (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (D : M F r) :
    ∑ y, weightPlus ψ P.val R.val D.val H b f y =
      (Fintype.card F : ℂ)^f * zeroMode F (b-r) := by
  have he := centered_zero hψ hc hz hr hf D
  simp only [centered,D.property.2,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at he
  exact sub_eq_zero.mp he

set_option maxHeartbeats 1600000 in
theorem centered_cost (budget : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ z)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) :
    (∑ D : M F r, (Fintype.card F : ℝ)^(f-2*z) *
      ∑ y, ‖weight ψ P.val R.val D.val H b f y -
             centered ψ P.val R.val D.val H b f y‖ ^ 2) ≤
      2*(B:ℝ)^2 * (Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  let q := (Fintype.card F : ℝ)
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  let J := f+2*H+b-r+1
  let w := fun (D : M F r) (y : Fin f → F) =>
    band ψ P.val R.val D.val (b-r) (border F H) y
  have hborder : ((border F H).card:ℝ) ≤ 2*q^H := by
    unfold q
    exact_mod_cast border_card F H
  have hm : q^(f-2*z)*(∑ D, ∑ y, ‖w D y‖^2) ≤ 2*(B:ℝ)^2*q^J := by
    have h := band_mass (r := r) (m := b-r) (f := f) budget hψ hc hz hn
      (by omega) (by omega) (T := border F H) (fun _ hx => (mem_erase.mp hx).1)
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg hq₀ _)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hborder (by positivity)) (by positivity))
      (pow_nonneg hq₀ _)).trans
    calc
      _ = 2*(B:ℝ)^2*q^((f-2*z)+H+(f+(b-r)+1)) := by
        change q^(f-2*z)*(2*q^H*(B:ℝ)^2*q^(f+(b-r)+1)) = _
        rw [pow_add q (f-2*z+H),pow_add q (f-2*z)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq
        (by unfold J; omega)) (by positivity)
  rw [← mul_sum]
  refine le_trans (le_of_eq ?_) hm
  congr 1
  refine sum_congr rfl fun D _ => sum_congr rfl fun y _ => ?_
  rw [norm_sub_rev, centered_eq, D.property.2]

end FruitG1.LeftGain
end
end

-- LGPair
section
/-! One-sided averaged covariance suffices for the left Gram bound.
There is no condition relating 2b to z+H. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
variable {P R : M F z} {D : M F r} {ψ : AddChar F ℂ}

set_option maxHeartbeats 1600000 in
lemma pair_bound_signed
    (budget : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ z)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b)
    (L : M F r → F[X]) (hL : ∀ D, P.val*R.val ∣ L D) :
    (∑ D : M F r, ‖leftGram (L D) (weight ψ P.val R.val D.val H b f)‖) ≤
      16 * (B:ℝ)^2 * (Fintype.card F:ℝ)^(f+2*H+b-r+1) +
      2 * ∑ D : M F r, covariance (L D) (P.val*R.val)
        (centered ψ P.val R.val D.val H b f) := by
  have hq := mul_ne_zero P.property.1.ne_zero R.property.1.ne_zero
  have hdeg : (P.val*R.val).natDegree = 2*z := by
    rw [P.property.1.natDegree_mul R.property.1,P.property.2,R.property.2,two_mul]
  apply (sum_le_sum (s := (univ : Finset (M F r))) fun D _ =>
    gram_err_signed (L D) _ hq hdeg (hL D)
      (weight ψ P.val R.val D.val H b f) (centered ψ P.val R.val D.val H b f)).trans
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum _ _ (4:ℝ),
    ← mul_sum _ _ (6:ℝ), ← mul_sum _ _ (2:ℝ)]
  linarith only [one_weight budget hψ hc hz hn hb hr hf,
    centered_cost budget hψ hc hz hn hb hr hf]

set_option maxHeartbeats 1600000 in
theorem enlarge_pairs
    (budget : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ z)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b)
    (L : M F z × M F z → M F r → F[X])
    (hL : ∀ p D, p.1.val*p.2.val ∣ L p D)
    {U T : Finset (M F z × M F z)} (hUT : U ⊆ T)
    (hc : ∀ p ∈ T, IsCoprime p.1.val p.2.val) :
    (∑ p ∈ U, ∑ D : M F r, ‖leftGram (L p D) (weight ψ p.1.val p.2.val D.val H b f)‖) ≤
      T.card * (16 * (B:ℝ)^2 * (Fintype.card F:ℝ)^(f+2*H+b-r+1)) +
      2 * ∑ p ∈ T, ∑ D : M F r, covariance (L p D) (p.1.val*p.2.val)
        (centered ψ p.1.val p.2.val D.val H b f) := by
  refine (sum_le_sum_of_subset_of_nonneg hUT (fun p _ _ =>
    sum_nonneg fun D _ => norm_nonneg _)).trans ?_
  refine le_trans (sum_le_sum fun p hp =>
    pair_bound_signed budget hψ (hc p hp) hz hn hb hr hf (L p) (hL p)) ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]

end FruitG1.LeftGain
end
end

-- LGDefs
section
/-! Common arithmetic definitions for the widened window.
Here d=z-H, m=b-r and S need not be monic. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
variable {P R : M F z} {D : M F r} {ψ : AddChar F ℂ}

set_option maxHeartbeats 1600000 in
def LeftBound (ψ : AddChar F ℂ) (n : ℕ) (e : ℝ) : Prop :=
  ∀ {z H b f r : ℕ}, z ≤ n → 0 < H → H < z → b < z → r < b →
    f+2*r+1 = z+H+b → (2*b ≤ z+H ∨ (3*b ≤ 2*z+H ∧ b ≤ 2*(z-H))) →
    ∀ (h : F[X]) (J : M F r → F[X]),
    (∑ p ∈ modPairs z h, ∑ D : M F r, ‖leftGram (p.1.val*p.2.val*J D)
      (weight ψ p.1.val p.2.val D.val H b f)‖) ≤
      (Fintype.card F:ℝ)^(((2*z+f+2*H+b-r+(b-2*(z-H)):ℕ):ℝ)+100*e)

set_option maxHeartbeats 1600000 in
def unitsAt (S : F[X]) : Finset (V F S.natDegree × V F S.natDegree) :=
  univ.filter fun p => S ∣ p.1.val * p.2.val - 1

set_option maxHeartbeats 1600000 in
def lifts (S E A P : F[X]) : Finset (V F P.natDegree × V F P.natDegree) :=
  univ.filter fun p => P*S ∣ (E+S*p.1.val)*(A+S*p.2.val)-1

set_option maxHeartbeats 1600000 in
def nu (S E A a a' P u v : F[X]) : ℕ :=
  ((lifts S E A P).filter fun p => P ∣ a*p.1.val-u ∧ P ∣ a'*p.2.val-v).card

set_option maxHeartbeats 1600000 in
def detQ (S E A a a' u v : F[X]) : F[X] :=
  ((a*E+S*u)*(a'*A+S*v)-a*a')/S

set_option maxHeartbeats 1600000 in
def guardNu (S E A a a' D G P u v : F[X]) : ℝ :=
  if G ∣ P ∧ IsCoprime P D then (nu S E A a a' P u v : ℝ) else 0

set_option maxHeartbeats 1600000 in
def phi (P : F[X]) : ℕ :=
  ((univ : Finset (V F P.natDegree)).filter fun p => IsCoprime p.val P).card

set_option maxHeartbeats 1600000 in
def bad (K : F[X]) (N : ℕ) : Finset F[X] :=
  (monicDivisors (K^N)).filter fun P => P.natDegree ≤ N

set_option maxHeartbeats 1600000 in
def goodAvg (K : F[X]) (d : ℕ) : ℝ :=
  (∑ P : M F d, if IsCoprime P.val K then (phi P.val : ℝ) else 0) /
    (Fintype.card F:ℝ)^(2*d)

set_option maxHeartbeats 1600000 in
def baseL (S E a b₁ : F[X]) (d r : ℕ) (t : F[X]) : F[X] :=
  (b₁-a*E-C S.leadingCoeff * X^(d+r+S.natDegree))/S + t

set_option maxHeartbeats 1600000 in
def baseR (S A a' b₂ : F[X]) (d r : ℕ) (t' : F[X]) : F[X] :=
  (b₂-a'*A+C S.leadingCoeff * X^(d+r+S.natDegree))/S + t'

set_option maxHeartbeats 1600000 in
def boxNu (S E A a a' D P β γ : F[X]) (i j : ℕ) : ℝ :=
  (∑ x : V F i, ∑ y : V F j,
    (nu S E A a a' P (β+D*x.val) (γ+D*y.val) : ℝ)) / (Fintype.card F:ℝ)^(i+j)

set_option maxHeartbeats 1600000 in
def regular (S E A a a' D P β γ : F[X]) (d : ℕ) : ℝ :=
  (∑ x : V F d, ∑ y : V F d,
    if detQ S E A a a' (β+D*x.val) (γ+D*y.val) ≠ 0 then
      (nu S E A a a' P (β+D*x.val) (γ+D*y.val) : ℝ) else 0) / (Fintype.card F:ℝ)^(2*d)

set_option maxHeartbeats 1600000 in
def singular (S E A a a' D P β γ : F[X]) (d : ℕ) : ℝ :=
  boxNu S E A a a' D P β γ d d - regular S E A a a' D P β γ d

set_option maxHeartbeats 1600000 in
def allPairs (z : ℕ) (D : F[X]) : Finset (M F z × M F z) :=
  univ.filter fun p => IsCoprime p.1.val D ∧ IsCoprime p.2.val D ∧ IsCoprime p.1.val p.2.val

set_option maxHeartbeats 1600000 in
def localCorr (S E A a a' D P R β γ : F[X]) (z d : ℕ) : ℝ :=
  let k := fun i j => boxNu S E A a a' D P β γ i j * boxNu S E A a a' D R β γ i j
  k d d - k d z - k z d + k z z

end FruitG1.LeftGain
end
end

-- LGLocalDet
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

open FruitG1.Selberg

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma detQ_mul (hS : S ≠ 0) (he : S ∣ E*A-1) (a a' u v : F[X]) :
    S * detQ S E A a a' u v = (a*E+S*u)*(a'*A+S*v)-a*a' := by
  apply EuclideanDomain.mul_div_cancel' hS
  obtain ⟨k,hk⟩ := he
  exact ⟨a*a'*k + a*E*v + a'*A*u + S*u*v,by linear_combination a*a'*hk⟩

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma detQ_expand (hS : S ≠ 0) (he : S ∣ E*A-1) (a a' u v : F[X]) :
    detQ S E A a a' u v =
      (a*E+S*u)*v + a'*A*u + a*a'*((E*A-1)/S) := by
  apply mul_left_cancel₀ hS
  rw [detQ_mul hS he]
  linear_combination -a*a'*EuclideanDomain.mul_div_cancel' hS he

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma lift_dvd_det {x y : F[X]} (hS : S ≠ 0)
    (hl : P*S ∣ (E+S*x)*(A+S*y)-1)
    (hx : P ∣ a*x-u) (hy : P ∣ a'*y-v) :
    P ∣ detQ S E A a a' u v := by
  have hn : P*S ∣ (a*E+S*u)*(a'*A+S*v)-a*a' := by
    obtain ⟨l,hl⟩ := hl
    obtain ⟨r,hr⟩ := hx
    obtain ⟨w,hw⟩ := hy
    refine ⟨a*a'*l-r*(a'*A+S*v)-a*(E+S*x)*w,?_⟩
    linear_combination a*a'*hl - S*(a'*A+S*v)*hr - S*a*(E+S*x)*hw
  apply (mul_dvd_mul_iff_right hS).mp
  rw [mul_comm (detQ _ _ _ _ _ _ _),detQ, EuclideanDomain.mul_div_cancel' hS
    ((dvd_mul_left S P).trans hn)]
  exact hn

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma nu_dvd (hS : S ≠ 0) (hn : nu S E A a a' P u v ≠ 0) :
    P ∣ detQ S E A a a' u v := by
  obtain ⟨p,hp⟩ := card_ne_zero.mp hn
  obtain ⟨hl,hx,hy⟩ := mem_filter.mp hp
  exact lift_dvd_det hS (mem_filter.mp hl).2 hx hy


end FruitG1.LeftGain
end
end

-- LGTail
section
/-! Counting a determinant congruence on square boxes, including moduli of
arbitrary degree. Grouping the first coordinate by its content also handles
repeated primes in S and in D. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
open FruitG1.Selberg
variable {d k s i j : ℕ}
variable {S E A a a' D G J P R u v β γ : F[X]}


omit [Fintype F] in
set_option maxHeartbeats 1600000 in
lemma detQ_diff (hS : S ≠ 0) (he : S ∣ E*A-1) (a a' u v u' v' : F[X]) :
    detQ S E A a a' u v - detQ S E A a a' u' v' =
      (a*E+S*u)*(v-v') + (a'*A+S*v')*(u-u') := by
  apply mul_left_cancel₀ hS
  rw [mul_sub, detQ_mul hS he, detQ_mul hS he]
  ring

set_option maxHeartbeats 1600000 in
lemma linear_box_card (hP : P.Monic) (a : F[X]) (I : Finset (V F d))
    (ht : ∀ x ∈ I, ∀ y ∈ I, P ∣ a*(x.val-y.val)) :
    I.card ≤ Fintype.card F ^ (d-(P.natDegree-(content P a).natDegree)) := by
  rcases I.eq_empty_or_nonempty with h | ⟨y,hy⟩
  · rw [h,card_empty]
    exact Nat.zero_le _
  obtain ⟨hJ,_,w,v,hw⟩ := content_spec hP a
  have hj := ((mem_monicDivisors_iff hP.ne_zero).mp hJ).1
  obtain ⟨hR,he,_⟩ := div_monic_of_mem_monicDivisors hP hJ
  have hd := congrArg natDegree he
  rw [hj.natDegree_mul hR] at hd
  refine le_trans ?_ ((card_V_dvd_sub_le hR.ne_zero y.val d).trans
    (Nat.pow_le_pow_right Fintype.card_pos (by omega)))
  refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,?_⟩
  apply (mul_dvd_mul_iff_left hj.ne_zero).mp
  rw [he,hw,add_mul,mul_assoc,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right (ht x hx y hy) w)
    (dvd_mul_of_dvd_right (dvd_mul_right P _) v)

omit [Fintype F] in
set_option maxHeartbeats 1600000 in
lemma lower_content (hS : S ≠ 0) (he : S ∣ E*A-1) (hD : D ≠ 0)
    (hj : J.Monic) (hu : J ∣ D*(a*E+S*u)) :
    (content J (S*D^2)).natDegree ≤ 2*D.natDegree + (content S a).natDegree := by
  obtain ⟨hI,hi,_⟩ := content_spec hj (S*D^2)
  have hij := ((mem_monicDivisors_iff hj.ne_zero).mp hI).2
  have h₁ : content J (S*D^2) ∣ D^2*(a*E) := by
    convert dvd_sub (dvd_mul_of_dvd_right (hij.trans hu) D) (dvd_mul_of_dvd_left hi u) using 1
    ring
  obtain ⟨l,hl⟩ := he
  have h₂ : content J (S*D^2) ∣ D^2*a := by
    convert dvd_sub (dvd_mul_of_dvd_left h₁ A) (dvd_mul_of_dvd_left hi (a*l)) using 1
    linear_combination -(D^2*a) * hl
  have h₃ : content J (S*D^2) ∣ D^2*content S a := by
    rw [FruitG1.Selberg.content]
    refine dvd_trans ?_ (mul_dvd_mul_left (D^2) (normalize_associated _).symm.dvd)
    rw [EuclideanDomain.gcd_eq_gcd_ab a S, mul_add]
    exact dvd_add (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left h₂ _)
      (by rw [← mul_assoc, mul_comm _ S]; exact dvd_mul_of_dvd_left hi _)
  have hsn : content S a ≠ 0 := by
    have hd : content S a ∣ S := (normalize_associated _).dvd_iff_dvd_left.mpr
      (EuclideanDomain.gcd_dvd_right a S)
    exact ne_zero_of_dvd_ne_zero hS hd
  have ht := natDegree_le_of_dvd h₃ (mul_ne_zero (pow_ne_zero 2 hD) hsn)
  rwa [natDegree_mul (pow_ne_zero 2 hD) hsn,natDegree_pow] at ht

set_option maxHeartbeats 1600000 in
theorem det_box_card (hS : S ≠ 0) (he : S ∣ E*A-1) (hD : D ≠ 0) (hP : P.Monic)
    (a a' β γ : F[X]) (d : ℕ) :
    (∑ x : V F d, ((univ : Finset (V F d)).filter fun y =>
      P ∣ detQ S E A a a' (β+D*x.val) (γ+D*y.val)).card) ≤
      (monicDivisors P).card * Fintype.card F ^
       (2*d - min d P.natDegree + 2*D.natDegree + (content S a).natDegree) := by
  let U := fun x : V F d => a*E+S*(β+D*x.val)
  let g := fun x => content P (D*U x)
  let T := fun x : V F d => (univ : Finset (V F d)).filter fun y =>
    P ∣ detQ S E A a a' (β+D*x.val) (γ+D*y.val)
  have hm : ∀ x ∈ (univ : Finset (V F d)), g x ∈ monicDivisors P :=
    fun x _ => (content_spec hP _).1
  rw [← sum_fiberwise_of_maps_to hm]
  conv_rhs => rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun J hJ => ?_
  obtain ⟨hj,_⟩ := (mem_monicDivisors_iff hP.ne_zero).mp hJ
  let I := (univ : Finset (V F d)).filter fun x => g x = J
  change (∑ x ∈ I, (T x).card) ≤ _
  have hv (x : V F d) (hx : x ∈ I) : J ∣ D*U x := by
    rw [← (mem_filter.mp hx).2]
    exact (content_spec hP _).2.1
  rcases I.eq_empty_or_nonempty with hi|⟨w,hw⟩
  · simp [hi]
  have hlow := lower_content hS he hD hj (u:=β+D*w.val) (a:=a) (hv w hw)
  have hI := linear_box_card hj (S*D^2) I (by
    intro x hx y hy
    convert dvd_sub (hv x hx) (hv y hy) using 1
    unfold U
    ring)
  have hT (x : V F d) (hx : x ∈ I) :
      (T x).card ≤ Fintype.card F ^ (d-(P.natDegree-J.natDegree)) := by
    have hx' : content P (D*U x) = J := (mem_filter.mp hx).2
    rw [← hx']
    apply linear_box_card hP
    intro y hy y' hy'
    have h := dvd_sub (mem_filter.mp hy).2 (mem_filter.mp hy').2
    rw [detQ_diff hS he] at h
    convert h using 1
    unfold U
    ring
  refine (sum_le_sum hT).trans ?_
  rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ hI).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

end FruitG1.LeftGain
end
end

-- LGScale
section
/-! Auxiliary subexponential budget and local data for the wider interval. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
open FruitG1.Selberg
variable {d k s i j : ℕ}
variable {S E A a a' D G J P R u v β γ : F[X]}


set_option maxHeartbeats 1600000 in
structure Scale (F : Type) [Field F] [Fintype F] (n B : ℕ) : Prop where
  len : 20*(n+1) ≤ B
  card : Fintype.card F ≤ B
  loss : lossAt F (20*n) B
  smooth : ∀ K : F[X], K ≠ 0 → K.natDegree ≤ 20*n → (bad K (20*n)).card ≤ B
  good : ∀ K : F[X], K ≠ 0 → K.natDegree ≤ 20*n →
    ∀ i j : ℕ, i ≤ 20*n → j ≤ 20*n →
    |goodAvg K i - goodAvg K j| ≤ (B:ℝ) / (Fintype.card F:ℝ)^(min i j)

set_option maxHeartbeats 1600000 in
lemma Scale.large (h : Scale F n B) : (20:ℝ) ≤ B :=
  Nat.ofNat_le_cast.mpr (by have := h.len; omega)

set_option maxHeartbeats 1600000 in
lemma Scale.one (h : Scale F n B) : (1:ℝ) ≤ B := by linarith [h.large]

set_option maxHeartbeats 1600000 in
lemma Scale.qle (h : Scale F n B) : (Fintype.card F:ℝ) ≤ B := Nat.cast_le.mpr h.card

set_option maxHeartbeats 1600000 in
lemma Scale.nle (h : Scale F n B) : (n:ℝ)+1 ≤ B := by
  exact_mod_cast (show n+1 ≤ B by have := h.len; omega)

/- Here m=b-r, d=z-H and h=z-b. -/
set_option maxHeartbeats 1600000 in
structure Cut (n z d m h s r : ℕ) : Prop where
  zn : z ≤ n
  hz : d < z
  pos : 0 < h
  width : 2*h < d
  room : d+r+s+1 < m
  short : m ≤ 2*d
  align : m+r+h = z

set_option maxHeartbeats 1600000 in
structure Box (F : Type) [Field F] where
  S : F[X]
  E : F[X]
  A : F[X]
  a : F[X]
  a' : F[X]
  D : F[X]
  β : F[X]
  γ : F[X]

namespace Box
variable (W : Box F) {h : ℕ}

set_option maxHeartbeats 1600000 in
def lx (x : F[X]) := W.β + W.D*x
set_option maxHeartbeats 1600000 in
def ry (y : F[X]) := W.γ + W.D*y
set_option maxHeartbeats 1600000 in
def U (x : F[X]) := W.a*W.E + W.S*W.lx x
set_option maxHeartbeats 1600000 in
def Vv (y : F[X]) := W.a'*W.A + W.S*W.ry y
set_option maxHeartbeats 1600000 in
def Y (x y : F[X]) := detQ W.S W.E W.A W.a W.a' (W.lx x) (W.ry y)
set_option maxHeartbeats 1600000 in
def common := (content W.a W.a').natDegree
set_option maxHeartbeats 1600000 in
def overlap := (content W.S W.a).natDegree
set_option maxHeartbeats 1600000 in
def penalty (r : ℕ) := W.common + W.overlap + 2*r
set_option maxHeartbeats 1600000 in
def deltaDeg (m : ℕ) := m-1-W.a.natDegree
set_option maxHeartbeats 1600000 in
def rad (G : F[X]) := W.a*W.a'*W.S*W.D*G

set_option maxHeartbeats 1600000 in
def weight (G P x y : F[X]) : ℝ :=
  guardNu W.S W.E W.A W.a W.a' W.D G P (W.lx x) (W.ry y)

set_option maxHeartbeats 1600000 in
def coeff (P : F[X]) (i j : ℕ) : ℝ :=
  boxNu W.S W.E W.A W.a W.a' W.D P W.β W.γ i j

set_option maxHeartbeats 1600000 in
def small (P : F[X]) (d : ℕ) : ℝ :=
  regular W.S W.E W.A W.a W.a' W.D P W.β W.γ d

set_option maxHeartbeats 1600000 in
def disc (z d : ℕ) (G : F[X]) : ℝ :=
  ∑ P : M F z, if G ∣ P.val ∧ IsCoprime P.val W.D then
    W.small P.val d - W.coeff P.val z z else 0

set_option maxHeartbeats 1600000 in
structure Ready (n z d m h s r : ℕ) : Prop where
  cut : Cut n z d m h s r
  hs : W.S ≠ 0
  hsd : W.S.natDegree = s
  he : W.S ∣ W.E * W.A - 1
  ha : W.a ≠ 0
  hb : W.a' ≠ 0
  hma : W.a.natDegree < m
  hmb : W.a'.natDegree < m
  hd : W.D.Monic
  hdr : W.D.natDegree = r
  left : ∀ x ∈ V F d, W.U x ∈ V F m
  right : ∀ y ∈ V F d, W.Vv y ∈ V F m
  top : d+r+s < W.a.natDegree → ∀ x ∈ V F d, (W.U x).natDegree = W.a.natDegree
  high : ∀ x ∈ V F d, ∀ y ∈ V F d, W.Y x y ∈ V F (z+(d-h))

set_option maxHeartbeats 1600000 in
def Discrepancy (F : Type) [Field F] [Fintype F] (n B : ℕ) : Prop :=
  ∀ {z d m h s r : ℕ} {W : Box F}, W.Ready n z d m h s r →
    ∀ (G : F[X]), G.Monic → G.natDegree ≤ z →
    |W.disc z d G| ≤ (B:ℝ)^40 * (Fintype.card F:ℝ)^(W.penalty r + W.deltaDeg m) /
        (Fintype.card F:ℝ)^h

end Box
end FruitG1.LeftGain
end
end

-- LGSwapConv
section
/-! Inversion on the monic divisors supported at the marked primes.
The cutoff is on total degree and retains all powers of a bad prime. -/
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddTwin.AsymmetricRough

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {N : ℕ} {K A B Y : F[X]}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8800 in
def swapCoeff (W : F[X] → ℝ) (A : F[X]) :=
  ∑ T ∈ monicDivisors A,(OddTwin.moebius F (A/T):ℝ) * W T

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8800 in
theorem swap_conv (W : F[X] → ℝ) (hA : A.Monic) :
    swapCoeff W A=dirConv W moebiusM A := by
  rw [dirConv,ite_eq_left hA,swapCoeff]
  refine sum_congr rfl fun T ht => ?_
  rw [moebiusM,ite_eq_left (div_monic_of_mem_monicDivisors hA ht).1,mul_comm]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8800 in
theorem swap_inv (W : F[X] → ℝ) (hY : Y.Monic) :
    (∑ A ∈ monicDivisors Y,swapCoeff W A)=W Y := by
  calc
    _ = dirConv (dirConv W moebiusM) monicInd Y := by
      rw [dirConv,ite_eq_left hY]
      refine sum_congr rfl fun A ha => ?_
      rw [swap_conv W ((mem_monicDivisors_iff hY.ne_zero).mp ha).1,monicInd,
        ite_eq_left (div_monic_of_mem_monicDivisors hY ha).1,mul_one]
    _ = _ := by
      rw [dirConv_assoc,dirConv_moebiusM_monicInd,dirConv_comm,dirConv_dirDelta_left,ite_eq_left hY]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8800 in
theorem swap_bad (hK : K≠0) :
    A∈bad K N ↔ A.Monic ∧ A∣K^N ∧ A.natDegree≤N := by
  rw [bad,mem_filter,mem_monicDivisors_iff (pow_ne_zero _ hK),and_assoc]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8800 in
theorem swap_bad_of_pow (hK : K≠0) (hA : A.Monic) {j : ℕ} (hd : A∣K^j)
    (hn : A.natDegree≤N) : A∈bad K N := by
  have hs : isSmooth K A := by
    refine ⟨hA,fun p hp => ?_⟩
    obtain ⟨hi,_,h⟩ := (mem_factorSet hA.ne_zero).mp hp
    exact hi.prime.dvd_of_dvd_pow (h.trans hd)
  exact (swap_bad hK).mpr ⟨hA,(Triple.smooth_dvd_pow hs).trans (pow_dvd_pow K hn),hn⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8800 in
theorem swap_bad_mul (hK : K≠0) (ha : A∈bad K N) (hb : B∈bad K N)
    (hn : (A*B).natDegree ≤ N) : A*B∈bad K N := by
  obtain ⟨hA,hA',_⟩ := (swap_bad hK).mp ha
  obtain ⟨hB,hB',_⟩ := (swap_bad hK).mp hb
  exact swap_bad_of_pow hK (hA.mul hB) (j:=N+N) (by rw [pow_add];exact mul_dvd_mul hA' hB') hn

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8800 in
theorem swap_bad_divisor (hK : K≠0) (hY : Y∈bad K N) (hA : A∈monicDivisors Y) :
    A∈bad K N := by
  obtain ⟨hm,hd,hn⟩ := (swap_bad hK).mp hY
  obtain ⟨ham,had⟩ := (mem_monicDivisors_iff hm.ne_zero).mp hA
  exact (swap_bad hK).mpr ⟨ham,had.trans hd,(natDegree_le_of_dvd had hm.ne_zero).trans hn⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8800 in
theorem swap_regroup (K : F[X]) (N : ℕ) (hK : K≠0) (w : F[X] → F[X] → ℝ) :
    (∑ A∈bad K N,∑ B∈bad K N,if (A*B).natDegree≤N then w A B else 0) =
      ∑ C∈bad K N,∑ A∈monicDivisors C,w A (C/A) := by
  rw [←sum_product',←sum_filter,sum_sigma']
  symm
  refine sum_nbij' (fun x : Σ _C : F[X],F[X] => (x.2,x.1/x.2))
    (fun p : F[X] × F[X] => ⟨p.1*p.2,p.1⟩)
    (fun x hx => ?_) (fun p hp => ?_) (fun x hx => ?_) (fun p hp => ?_) (fun x hx => ?_)
  · obtain ⟨hc,ha⟩ := mem_sigma.mp hx
    obtain ⟨hm,_,hn⟩ := (swap_bad hK).mp hc
    obtain ⟨_,he,hb⟩ := div_monic_of_mem_monicDivisors hm ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨swap_bad_divisor hK hc ha,
      swap_bad_divisor hK hc hb⟩,by rw [he];exact hn⟩
  · obtain ⟨hab,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have hm := ((swap_bad hK).mp ha).1
    have hm' := ((swap_bad hK).mp hb).1
    exact mem_sigma.mpr ⟨swap_bad_mul hK ha hb hn,
      (mem_monicDivisors_iff (hm.mul hm').ne_zero).mpr ⟨hm,dvd_mul_right _ _⟩⟩
  · obtain ⟨hc,ha⟩ := mem_sigma.mp hx
    exact Sigma.ext (div_monic_of_mem_monicDivisors ((swap_bad hK).mp hc).1 ha).2.1
      (heq_of_eq rfl)
  · have ha := ((swap_bad hK).mp (mem_product.mp (mem_filter.mp hp).1).1).1
    exact Prod.ext rfl (by
      apply mul_left_cancel₀ ha.ne_zero
      exact EuclideanDomain.mul_div_cancel' ha.ne_zero (dvd_mul_right p.1 p.2))
  · rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8800 in
theorem swap_collapse (W : F[X] → ℝ) (K : F[X]) (N : ℕ) (hK : K≠0) (h : F[X] → ℝ) :
    (∑ A∈bad K N,∑ B∈bad K N,if (A*B).natDegree≤N then swapCoeff W A * h (A*B) else 0) =
      ∑ C∈bad K N,W C*h C := by
  rw [swap_regroup K N hK (fun A B => swapCoeff W A*h (A*B))]
  refine sum_congr rfl fun C hc => ?_
  have hm := ((swap_bad hK).mp hc).1
  rw [←swap_inv W hm,sum_mul]
  exact sum_congr rfl fun A ha => by rw [(div_monic_of_mem_monicDivisors hm ha).2.1]

end FruitG1.LeftGain
end
end

-- LGDensity
section
/-! The finite densities for the complement of a monic divisor. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
open FruitG1.Selberg
variable {d k s i j : ℕ}
variable {S E A a a' D G J P R u v β γ : F[X]}


set_option maxHeartbeats 1600000 in
def mean2 (i : ℕ) (f : F[X] → F[X] → ℝ) : ℝ :=
  (∑ x : V F i, ∑ y : V F i, f x.val y.val) / (Fintype.card F : ℝ)^(2*i)

namespace Box
variable (W : Box F) {h : ℕ}

set_option maxHeartbeats 1600000 in
def adj (G A x y : F[X]) : ℝ :=
  swapCoeff (fun P => W.weight G P x y) A

set_option maxHeartbeats 1600000 in
def term (G A C x y : F[X]) : ℝ :=
  if C ∣ W.Y x y then W.adj G A x y else 0

set_option maxHeartbeats 1600000 in
def Hpair (G A B : F[X]) : ℝ :=
  mean2 (A*B).natDegree (W.term G A (A*B))

set_option maxHeartbeats 1600000 in
def mainDensity (G : F[X]) (z n : ℕ) : ℝ :=
  (∑ A ∈ bad (W.rad G) (20*n), ∑ C ∈ bad (W.rad G) (20*n),
    if (A*C).natDegree ≤ 20*n then W.Hpair G A C else 0) * goodAvg (W.rad G) z

set_option maxHeartbeats 1600000 in
def shortDensity (G : F[X]) (h j n : ℕ) : ℝ :=
  ∑ A ∈ bad (W.rad G) (20*n), ∑ C ∈ bad (W.rad G) (20*n),
    if A.natDegree < h ∧ C.natDegree ≤ j then
      W.Hpair G A C * goodAvg (W.rad G) (j-C.natDegree) else 0

set_option maxHeartbeats 1600000 in
def stratum (z j : ℕ) (x y : F[X]) : Prop :=
  W.Y x y ≠ 0 ∧ (W.Y x y).natDegree = z+j

set_option maxHeartbeats 1600000 in
def prob (z d j : ℕ) : ℝ :=
  mean2 (F:=F) d fun x y => if W.stratum z j x y then 1 else 0

set_option maxHeartbeats 1600000 in
def total (G : F[X]) (z : ℕ) (x y : F[X]) : ℝ :=
  if W.Y x y ≠ 0 then ∑ P : M F z, W.weight G P.val x y else 0

set_option maxHeartbeats 1600000 in
def splitTerm (G A C : F[X]) (j : ℕ) (x y : F[X]) : ℝ :=
  ∑ T : M F (j-C.natDegree),
    if IsCoprime T.val (W.rad G) then W.term G A (A*C*T.val) x y else 0

set_option maxHeartbeats 1600000 in
def shortTotal (G : F[X]) (h j n : ℕ) (x y : F[X]) : ℝ :=
  ∑ A ∈ bad (W.rad G) (20*n), ∑ C ∈ bad (W.rad G) (20*n),
    if A.natDegree < h ∧ C.natDegree ≤ j then W.splitTerm G A C j x y else 0

end Box
end FruitG1.LeftGain
end
end
