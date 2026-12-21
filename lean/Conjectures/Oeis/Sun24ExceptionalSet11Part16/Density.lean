import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Setup
import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Cone

/-!
# Main term for every admissible residue

The local density at a prime follows from a separated quartic by working
in the ratio chart. At powers of primes, the primitive lifts and the
singular dilations give a convergent tail. The global comparison uses
finite products and a bounded alternating sum.

Proof by allezgavin with Codex (GPT-6.3-Astra).
-/

section MTModPart

noncomputable section
namespace S24.MT

open Finset
open scoped Classical

def form {R : Type*} [CommRing R] (a t : R) := a^4 + (t*(a+6*t))^2

def quad {R : Type*} [CommRing R] (a b : R) := 577*a^4 - 2*a^2*b^2 + b^4

lemma chart {R : Type*} [CommRing R] (a t : R) : quad a (a+12*t) = 576 * form a t := by
  unfold quad form
  ring

lemma form_map {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (a t : R) :
    g (form a t) = form (g a) (g t) := by
  unfold form
  rw [map_add, map_pow, map_pow, map_mul, map_add, map_mul, map_ofNat]

lemma form_cast {R : Type*} [CommRing R] (a t : ℕ) :
    (F0 a t : R) = form (a:R) t := by
  unfold F0 form
  push_cast
  rfl

def sol (d n : ℕ) : Finset (ℕ × ℕ) :=
  (range d ×ˢ range d).filter fun v => F0 v.1 v.2 % d = n % d

def residues (d n : ℕ) [NeZero d] : Finset (ZMod d × ZMod d) :=
  univ.filter fun v => form v.1 v.2 = (n : ZMod d)

lemma mem_res {d n : ℕ} [NeZero d] {v : ZMod d × ZMod d} :
    v ∈ residues d n ↔ form v.1 v.2 = (n : ZMod d) := by simp [residues]

lemma sol_mod {d n : ℕ} {v : ℕ × ℕ} :
    v ∈ sol d n ↔ v.1 < d ∧ v.2 < d ∧ form (v.1 : ZMod d) v.2 = n := by
  rw [sol, mem_filter, mem_product, mem_range, mem_range, ← form_cast,
    ZMod.natCast_eq_natCast_iff, Nat.ModEq, and_assoc]

lemma rho_mod (d n : ℕ) [NeZero d] : rho d n = (residues d n).card := by
  change (sol d n).card = _
  refine card_bij' (fun v _ => ((v.1:ZMod d), (v.2:ZMod d)))
    (fun v _ => (v.1.val, v.2.val)) ?_ ?_ ?_ ?_
  · exact fun _ h => mem_res.mpr (sol_mod.mp h).2.2
  · intro v hv
    apply sol_mod.mpr
    refine ⟨v.1.val_lt,v.2.val_lt,?_⟩
    simpa using mem_res.mp hv
  · intro v hv
    exact Prod.ext (ZMod.val_natCast_of_lt (sol_mod.mp hv).1)
      (ZMod.val_natCast_of_lt (sol_mod.mp hv).2.1)
  · intro v _
    simp

lemma rho_one (n : ℕ) : rho 1 n = 1 := by
  simp [rho,Nat.mod_one]

lemma rho_mul {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (h : d.Coprime e) (n : ℕ) :
    rho (d*e) n = rho d n * rho e n := by
  have : NeZero d := ⟨hd⟩
  have : NeZero e := ⟨he⟩
  rw [rho_mod, rho_mod, rho_mod, ← card_product]
  let g := ZMod.chineseRemainder h
  let L := (RingHom.fst _ _).comp g.toRingHom
  let R := (RingHom.snd _ _).comp g.toRingHom
  let pair (v : ZMod (d*e) × ZMod (d*e)) := ((L v.1,L v.2),(R v.1,R v.2))
  have ok (v) : pair v ∈ residues d n ×ˢ residues e n ↔ v ∈ residues (d*e) n := by
    rw [mem_product, mem_res, mem_res, mem_res, ← g.injective.eq_iff, Prod.ext_iff]
    change form (L v.1) (L v.2) = _ ∧ form (R v.1) (R v.2) = _ ↔
      L (form v.1 v.2) = L n ∧ R (form v.1 v.2) = R n
    rw [form_map, form_map, map_natCast, map_natCast]
  refine card_bij (fun v _ => pair v) (fun v hv => (ok v).mpr hv) ?_ ?_
  · intro u _ v _ huv
    apply Prod.ext
    · exact g.injective (Prod.ext (congrArg (fun z => z.1.1) huv) (congrArg (fun z => z.2.1) huv))
    · exact g.injective (Prod.ext (congrArg (fun z => z.1.2) huv) (congrArg (fun z => z.2.2) huv))
  · intro w hw
    let v := (g.symm (w.1.1,w.2.1), g.symm (w.1.2,w.2.2))
    have hv : pair v = w := by
      change (((g v.1).1,(g v.2).1),((g v.1).2,(g v.2).2)) = w
      simp [v]
    exact ⟨v,(ok v).mp (hv.symm ▸ hw),hv⟩

end S24.MT
end

end MTModPart

section MTArithPart

noncomputable section
namespace S24.MT
open Finset ArithmeticFunction
open scoped Classical

lemma chi_mul (a b : ℕ) : chi (a*b) = chi a * chi b := by
  unfold chi
  rw [Nat.mul_mod]
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have hb := Nat.mod_lt b (by decide : 0 < 4)
  interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num

lemma abs_chi (d : ℕ) : |chi d| ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

def A (L n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d.Coprime L then (rho d n : ℝ) / d else 0, by simp⟩

def B (L n : ℕ) : ArithmeticFunction ℝ := moebius * A L n

def J (L n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => chi d * B L n d / d, by simp⟩

def M (L n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => |J L n d| * (d:ℝ)^(1/16:ℝ), by simp⟩

variable (L n : ℕ)

lemma A_apply (d : ℕ) : A L n d = if d.Coprime L then (rho d n : ℝ) / d else 0 := rfl
lemma J_apply (d : ℕ) : J L n d = chi d * B L n d / d := rfl
lemma M_apply (d : ℕ) : M L n d = |J L n d| * (d:ℝ)^(1/16:ℝ) := rfl

lemma M_nn (d : ℕ) : 0 ≤ M L n d := by rw [M_apply]; positivity

lemma J_le_M {d : ℕ} (hd : 0 < d) : |J L n d| ≤ M L n d := by
  rw [M_apply]
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hd) (by norm_num))

lemma A_mult : IsMultiplicative (A L n) := by
  refine ⟨by simp [A_apply,rho_one],?_⟩
  intro a b hab
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [A_apply, A_apply, A_apply, rho_mul ha hb hab, Nat.cast_mul, Nat.cast_mul]
  split_ifs <;> simp only [mul_zero,zero_mul,div_mul_div_comm]
  all_goals simp only [Nat.coprime_mul_iff_left] at *
  all_goals tauto

lemma B_mult : IsMultiplicative (B L n) := isMultiplicative_moebius.intCast.mul (A_mult L n)

lemma J_mult : IsMultiplicative (J L n) := by
  refine ⟨by simp [J_apply, (B_mult L n).map_one, chi],?_⟩
  intro a b hab
  rw [J_apply,J_apply,J_apply,chi_mul,(B_mult L n).map_mul_of_coprime hab,Nat.cast_mul,
    div_mul_div_comm, mul_mul_mul_comm (chi a) (chi b)]

lemma M_mult : IsMultiplicative (M L n) := by
  refine ⟨by simp [M_apply, (J_mult L n).map_one],?_⟩
  intro a b hab
  rw [M_apply,M_apply,M_apply,(J_mult L n).map_mul_of_coprime hab,Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity), abs_mul, mul_mul_mul_comm]

lemma A_divsum (d : ℕ) : A L n d = ∑ i ∈ d.divisors, B L n i := by
  rw [← coe_zeta_mul_apply, B, ← mul_assoc, coe_zeta_mul_coe_moebius,one_mul]

lemma B_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    B L n (p^(k+1)) = A L n (p^(k+1)) - A L n (p^k) := by
  rw [A_divsum,A_divsum,Nat.sum_divisors_prime_pow hp,Nat.sum_divisors_prime_pow hp,
      sum_range_succ,add_sub_cancel_left]

lemma B_prime {p : ℕ} (hp : p.Prime) : B L n p = A L n p - 1 := by
  simpa only [zero_add,pow_one,pow_zero,(A_mult L n).map_one] using B_power L n hp 0

lemma euler {f : ArithmeticFunction ℝ} (hf : IsMultiplicative f) {u : ℕ} (hu : u ≠ 0) :
    (∑ d ∈ u.divisors, f d) = ∏ p ∈ u.primeFactors, ∑ k ∈ range (u.factorization p+1), f (p^k) := by
  rw [← coe_zeta_mul_apply, (isMultiplicative_zeta.natCast.mul hf).multiplicative_factorization _ hu]
  exact prod_congr u.support_factorization fun p hp => by
    dsimp only
    rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]

end S24.MT
end

end MTArithPart

section MTChiPart

noncomputable section
namespace S24.MT
open Finset

def H (D : ℕ) : ℝ := ∑ t ∈ Icc 1 D, chi t / (t:ℝ)

lemma H_step (k : ℕ) :
    H (k+1) = H k + chi (k+1) / ((k:ℝ)+1) := by
  unfold H
  rw [sum_Icc_succ_top (by omega), Nat.cast_add,Nat.cast_one]

lemma H_one : H 1 = 1 := by norm_num [H,chi]

lemma H_tail {D k : ℕ} (h : k ≤ D) :
    if k % 4 = 0 ∨ k % 4 = 3 then
      0 ≤ H D - H k ∧ H D - H k ≤ 1 / ((k:ℝ)+1)
    else 0 ≤ H k - H D ∧ H k - H D ≤ 1 / ((k:ℝ)+1) := by
  induction h using Nat.decreasingInduction with
  | self =>
    simp only [sub_self, le_refl, true_and, ite_self]
    positivity
  | of_succ k _ ih =>
    have hle : 1 / ((k:ℝ)+1+1) ≤ 1 / ((k:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hmod : (k+1) % 4 = (k % 4 + 1) % 4 := by omega
    rw [H_step] at ih
    simp only [chi,hmod,Nat.cast_add,Nat.cast_one] at ih
    have hm := Nat.mod_lt k (by decide : 0 < 4)
    interval_cases e : k % 4 <;> norm_num [e,div_eq_mul_inv] at ih hle ⊢ <;> constructor <;> linarith

lemma H_bounds {D : ℕ} (hD : 1 ≤ D) : 1/2 ≤ H D ∧ H D ≤ 1 := by
  have h := H_tail hD
  norm_num [H_one] at h
  constructor <;> linarith

lemma H_diff (D i : ℕ) :
    |H (D/i) - H D| ≤ 1 / (((D/i:ℕ):ℝ)+1) := by
  have h := H_tail (Nat.div_le_self D i)
  have hpos : (0:ℝ) < 1 / (((D/i:ℕ):ℝ)+1) := by positivity
  split at h <;> rw [abs_le] <;> constructor <;> linarith

lemma H_scaled {D i : ℕ} (hD : 0 < D) (hi : 0 < i) :
    |H (D/i) - H D| ≤ (i:ℝ)^(1/16:ℝ) / (D:ℝ)^(1/16:ℝ) := by
  let x := (((D/i:ℕ):ℝ)+1)
  have hx : 1 ≤ x := by unfold x; simp
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlt : (D:ℝ) ≤ (i:ℝ) * x := by
    have h : D < (D/i+1)*i := (Nat.div_lt_iff_lt_mul hi).mp (Nat.lt_succ_self _)
    rw [mul_comm] at h
    unfold x
    exact_mod_cast h.le
  refine (H_diff D i).trans ?_
  calc
    _ ≤ 1 / x^(1/16:ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le hx (show (1/16:ℝ) ≤ 1 by norm_num)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
          ← Real.mul_rpow (by positivity) hx0.le]
      exact Real.rpow_le_rpow (by positivity) hlt (by norm_num)

end S24.MT
end

end MTChiPart

section MTEisPart

/- Absolute irreducibility for the affine slope chart, by Eisenstein at
   any of the four simple geometric zeros of its right-hand side. -/
noncomputable section
namespace S24.MT
open Polynomial

variable {K : Type*} [Field K]

def curvePoly (c : K) : K[X] := C c * (X^4 - C 2 * X^2 + C 577)

lemma curve_deg {c : K} (hc : c ≠ 0) : (curvePoly c).natDegree = 4 := by
  rw [curvePoly, natDegree_C_mul hc, natDegree_add_eq_left_of_natDegree_lt,
    natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  · exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X_pow, natDegree_X_pow]; decide)
  · rw [natDegree_C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    · decide
    · exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X_pow, natDegree_X_pow]; decide)

lemma curve_eval (c t : K) :
    (curvePoly c).eval t = c * (t^4 - 2*t^2 + 577) := by
  simp [curvePoly]

lemma curve_map {L : Type*} [Field L] (c : K) (g : K →+* L) :
    (curvePoly c).map g = curvePoly (g c) := by
  norm_num [curvePoly]
  left; rw [map_ofNat g, map_ofNat g]

lemma curve_simple {c t : K} (hc : c ≠ 0)
    (h4 : (4:K) ≠ 0) (h576 : (576:K) ≠ 0) (h577 : (577:K) ≠ 0)
    (ht : (curvePoly c).IsRoot t) : ¬(derivative (curvePoly c)).IsRoot t := by
  have h : t^4 - 2*t^2 + 577 = 0 := by
    rw [IsRoot, curve_eval] at ht
    exact (mul_eq_zero.mp ht).resolve_left hc
  have ht0 : t ≠ 0 := by
    intro he
    subst t
    simp at h
    exact h577 h
  have ht1 : t^2 - 1 ≠ 0 := by
    intro he
    apply h576
    linear_combination h - (t^2-1)*he
  have hd : (derivative (curvePoly c)).eval t = c * (4*t*(t^2-1)) := by
    simp [curvePoly, derivative_mul, derivative_pow, hc]
    ring
  rw [IsRoot, hd]
  exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero h4 ht0) ht1)

lemma eis_quartic {Q : K[X]} {t : K} (ht : Q.IsRoot t) (hs : ¬(derivative Q).IsRoot t) :
    Irreducible (X^4 - C Q) := by
  have hq : Q ≠ 0 := by rintro rfl; simp [IsRoot] at hs
  have hp := prime_X_sub_C t
  have hmon : (X^4 - C Q).Monic := monic_X_pow_sub_C _ (by decide)
  have hd : (X^4 - C Q).degree = ↑(4:ℕ) := degree_X_pow_sub_C (by decide) _
  have hdiv : X - C t ∣ Q := dvd_iff_isRoot.mpr ht
  refine irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    ?_ ?_ ?_ ?_ hmon.isPrimitive
  · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => hp.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    have hn : n < 4 := by rw [hd] at hn; exact_mod_cast hn
    rw [Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C]
    by_cases h : n = 0
    · simpa [h] using hdiv
    · simp [h, ne_of_lt hn]
  · rw [hd]
    exact_mod_cast (by decide : (0:ℕ) < 4)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub]
    norm_num [coeff_X_pow]
    intro h
    apply hs
    exact ((one_lt_rootMultiplicity_iff_isRoot hq).mp
      ((le_rootMultiplicity_iff hq).mpr h)).2

lemma curve_irred [IsAlgClosed K] {c : K} (hc : c ≠ 0)
    (h4 : (4:K) ≠ 0) (h576 : (576:K) ≠ 0) (h577 : (577:K) ≠ 0) :
    Irreducible (X^4 - C (curvePoly c)) := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root (curvePoly c)
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [curve_deg hc]; decide)))
  exact eis_quartic ht (curve_simple hc h4 h576 h577 ht)

end S24.MT
end

end MTEisPart

section MTChartPart

noncomputable section
namespace S24.MT
open Finset Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

lemma zmod_nonzero {m : ℕ} (hm : 0 < m) (h : m < p) : (m : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff m p).mp (Nat.not_dvd_of_pos_of_lt hm h)

def affine (p : ℕ) [Fact p.Prime] (c : ZMod p) : Finset (ZMod p × ZMod p) :=
  univ.filter fun u => (X^4 : (ZMod p)[X]).eval u.2 = (curvePoly c).eval u.1

def coeffN (n : ℕ) : ZMod p := (576 * (n : ZMod p))⁻¹

def forward (a t : ZMod p) := ((a+12*t)/a, a⁻¹)

def back (x y : ZMod p) := (y⁻¹, (x-1)/(12*y))

lemma back_fwd (h12 : (12:ZMod p) ≠ 0) {a : ZMod p} (ha : a ≠ 0) (t : ZMod p) :
    back (forward a t).1 (forward a t).2 = (a,t) := by
  simp only [back, forward, inv_inv, Prod.mk.injEq, true_and]
  field_simp
  ring

lemma fwd_back (h12 : (12:ZMod p) ≠ 0) {y : ZMod p} (hy : y ≠ 0) (x : ZMod p) :
    forward (back x y).1 (back x y).2 = (x,y) := by
  simp only [back, forward, inv_inv, Prod.mk.injEq, and_true]
  field_simp
  ring

lemma fwd_mem (h576 : (576:ZMod p) ≠ 0) {n : ℕ} (hn : (n:ZMod p) ≠ 0)
    {a : ZMod p} (ha : a ≠ 0) (t : ZMod p) :
    forward a t ∈ affine p (coeffN n) ↔ form a t = (n:ZMod p) := by
  simp only [affine, mem_filter, mem_univ, true_and, forward, eval_pow, eval_X,
    curve_eval, coeffN]
  have hx : ((a+12*t)/a)^4 - 2*((a+12*t)/a)^2 + 577 =
      (576 * form a t) / a^4 := by
    rw [← chart]
    unfold quad
    field_simp
    ring
  rw [hx]
  field_simp
  exact eq_comm

lemma affine_count (hp : 577 < p) {n : ℕ} (hn : (n:ZMod p) ≠ 0) :
    ((residues p n).filter (fun v => v.1 ≠ 0)).card =
      ((affine p (coeffN n)).filter (fun v => v.2 ≠ 0)).card := by
  have h12 : (12:ZMod p) ≠ 0 := by exact_mod_cast zmod_nonzero (m := 12) (by decide) (by omega : 12 < p)
  have h576 : (576:ZMod p) ≠ 0 := by exact_mod_cast zmod_nonzero (m := 576) (by decide) (by omega : 576 < p)
  refine card_bij' (fun u _ => forward u.1 u.2) (fun v _ => back v.1 v.2) ?_ ?_ ?_ ?_
  · rintro ⟨a,t⟩ hu
    obtain ⟨hu,ha⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(fwd_mem h576 hn ha t).mpr (mem_res.mp hu),inv_ne_zero ha⟩
  · rintro ⟨x,y⟩ hv
    obtain ⟨hv,hy⟩ := mem_filter.mp hv
    have ha : (back x y).1 ≠ 0 := inv_ne_zero hy
    refine mem_filter.mpr ⟨mem_res.mpr ((fwd_mem h576 hn ha _).mp ?_),ha⟩
    rw [fwd_back h12 hy]
    exact hv
  · exact fun u hu => back_fwd h12 (mem_filter.mp hu).2 u.2
  · exact fun v hv => fwd_back h12 (mem_filter.mp hv).2 v.1

lemma root_card {K : Type*} [Field K] {f : K[X]} (hf : f.natDegree = 4)
    {ι : Type*} (s : Finset ι) (g : ι → K)
    (hg : Set.InjOn g ↑s) (he : ∀ i ∈ s, f.eval (g i) = 0) : s.card ≤ 4 := by
  have h0 : f ≠ 0 := ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)
  refine (card_le_card_of_injOn (t := f.roots.toFinset) g ?_ hg).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' f).trans hf.le))
  exact fun i hi => Multiset.mem_toFinset.mpr ((mem_roots h0).mpr (he i hi))

lemma axis_res (hp : 577 < p) (n : ℕ) :
    ((residues p n).filter (fun v => v.1 = 0)).card ≤ 4 := by
  have h36 : (36 : ZMod p) ≠ 0 := by exact_mod_cast zmod_nonzero (m := 36) (by decide) (by omega : 36 < p)
  refine root_card (natDegree_X_pow_sub_C (n := 4) ((n:ZMod p)/36)) _ Prod.snd ?_ ?_
  · intro u hu v hv h
    exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) h
  · intro u hu
    obtain ⟨h,he⟩ := mem_filter.mp hu
    have h' := mem_res.mp h
    rw [he] at h'
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, eq_div_iff h36, ← h']
    unfold form
    ring

lemma axis_aff {c : ZMod p} (hc : c ≠ 0) :
    ((affine p c).filter (fun v => v.2 = 0)).card ≤ 4 := by
  refine root_card (curve_deg hc) _ Prod.fst ?_ ?_
  · intro u hu v hv h
    exact Prod.ext h ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  · intro u hu
    obtain ⟨h,he⟩ := mem_filter.mp hu
    rw [← (mem_filter.mp h).2, he, eval_pow, eval_X, zero_pow (by decide : (4:ℕ) ≠ 0)]

end S24.MT
end

end MTChartPart

section MTLiftPart

/- A simple zero in either coordinate has at most one lift with the other
   coordinate fixed. The proof factors a difference of even quartics. -/
noncomputable section
namespace S24.MT
open Finset Polynomial
open scoped Classical

variable {p k : ℕ} [Fact p.Prime]

def red (p k : ℕ) (hk : 0 < k) : ZMod (p^k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self _ hk.ne') _

lemma unit_red (hk : 0 < k) {x : ZMod (p^k)} (hx : red p k hk x ≠ 0) : IsUnit x := by
  have hp : p.Prime := Fact.out
  obtain ⟨m,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk]
  rwa [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at hx

def smooth {R : Type*} [CommRing R] (A x y : R) : Prop := x*(A*x^2-y^2) ≠ 0

lemma one_lift (hp : 577 < p) (hk : 0 < k) {A x u y : ZMod (p^k)}
    (h : A*x^4-2*x^2*y^2 = A*u^4-2*u^2*y^2)
    (he : red p k hk x = red p k hk u)
    (hs : smooth (red p k hk A) (red p k hk x) (red p k hk y)) :
    x = u := by
  let r := red p k hk
  have h4 : (4:ZMod p) ≠ 0 := by
    exact_mod_cast zmod_nonzero (m := 4) (by decide) (by omega : 4 < p)
  have hunit : IsUnit ((x+u)*(A*(x^2+u^2)-2*y^2)) := by
    apply unit_red hk
    have hr : r ((x+u)*(A*(x^2+u^2)-2*y^2)) = 4*(r x*(r A*r x^2-r y^2)) := by
      change r x = r u at he
      simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, ← he]
      ring
    rw [hr]
    exact mul_ne_zero h4 hs
  apply sub_eq_zero.mp
  apply hunit.mul_left_cancel
  linear_combination h

lemma slice_count {ι : Type*} (hp : 577 < p) (hk : 0 < k)
    (S : Finset ι) (x y : ι → ZMod (p^k)) (A B d : ZMod (p^k))
    (hA : red p k hk A ≠ 0)
    (hinj : Set.InjOn (fun i => (x i,y i)) S)
    (he : ∀ i ∈ S, A*x i^4 - 2*x i^2*y i^2 + B*y i^4 = d)
    (hs : ∀ i ∈ S, smooth (red p k hk A) (red p k hk (x i)) (red p k hk (y i))) :
    S.card ≤ p^k * 4 := by
  let r := red p k hk
  rw [card_eq_sum_card_fiberwise (f := y) (t := univ) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _b : ZMod (p^k), 4 := by
      apply sum_le_sum
      intro b _
      let g := C (r A) * X^4 - C (2 * r b^2) * X^2 + C (r B*r b^4-r d)
      have hg : g.natDegree = 4 := by
        have hd : (C (r A) * X^4).natDegree = 4 := by rw [natDegree_C_mul hA, natDegree_X_pow]
        have hq : (C (r A) * X^4 - C (2*r b^2) * X^2).natDegree = 4 := by
          rw [natDegree_sub_eq_left_of_natDegree_lt,hd]
          exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X_pow,hd]; decide)
        rw [show g = _ from rfl, natDegree_add_eq_left_of_natDegree_lt,hq]
        rw [natDegree_C,hq]
        decide
      refine root_card hg _ (fun i => r (x i)) ?_ ?_
      · intro i hi j hj hij
        obtain ⟨hi,hi'⟩ := mem_filter.mp hi
        obtain ⟨hj,hj'⟩ := mem_filter.mp hj
        have hy := hi'.trans hj'.symm
        apply hinj hi hj
        refine Prod.ext (one_lift hp hk ?_ hij (hs i hi)) hy
        have he' := he j hj
        rw [← hy] at he'
        exact add_right_cancel ((he i hi).trans he'.symm)
      · intro i hi
        obtain ⟨hi,hi'⟩ := mem_filter.mp hi
        have he' := he i hi
        rw [hi'] at he'
        have hh := congrArg r he'
        simp only [map_add, map_mul, map_sub, map_pow, map_ofNat] at hh
        simp only [g, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
        linear_combination hh
    _ = _ := by simp [ZMod.card]

end S24.MT
end

end MTLiftPart

section MTPrimPart

noncomputable section
namespace S24.MT
open Finset
open scoped Classical

variable {p k n : ℕ} [Fact p.Prime]

lemma both_bad (hp : 577 < p) {a t : ZMod p}
    (ha : ¬smooth 577 a (a+12*t))
    (ht : ¬smooth 1 (a+12*t) a) : a = 0 ∧ t = 0 := by
  have h12 : (12:ZMod p) ≠ 0 := by exact_mod_cast zmod_nonzero (m := 12) (by decide) (by omega : 12 < p)
  have h576 : (576:ZMod p) ≠ 0 := by exact_mod_cast zmod_nonzero (m := 576) (by decide) (by omega : 576 < p)
  have h577 : (577:ZMod p) ≠ 0 := by exact_mod_cast zmod_nonzero (by decide) hp
  simp only [smooth, ne_eq, not_not, mul_eq_zero, one_mul] at ha ht
  have hz : a = 0 := by
    rcases ha with ha | ha
    · exact ha
    rcases ht with ht | ht
    · rw [ht, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at ha
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ha).resolve_left h577)
    have h : 576*a^2 = 0 := by linear_combination ha + ht
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left h576)
  subst a
  simp [h12] at ht
  exact ⟨rfl,ht⟩

def sing (p k n : ℕ) : Finset (ℕ × ℕ) :=
  (sol (p^k) n).filter fun v => p ∣ v.1 ∧ p ∣ v.2

lemma primitive_part (hp : 577 < p) (hk : 0 < k) (n : ℕ) :
    rho (p^k) n ≤ 8*p^k + (sing p k n).card := by
  let S := sol (p^k) n
  let x (v : ℕ × ℕ) := (v.1 : ZMod (p^k))
  let y (v : ℕ × ℕ) := x v + 12*(v.2 : ZMod (p^k))
  let r := red p k hk
  have h577 : (577:ZMod p) ≠ 0 := by exact_mod_cast zmod_nonzero (by decide) hp
  have h12 : IsUnit (12:ZMod (p^k)) := by
    apply unit_red hk
    rw [map_ofNat]
    exact_mod_cast zmod_nonzero (m := 12) (by decide) (by omega : 12 < p)
  have hinj : Set.InjOn (fun i => (x i, y i)) S := by
    intro u hu v hv h
    have h1 : x u = x v := congrArg Prod.fst h
    have h2 : y u = y v := congrArg Prod.snd h
    unfold y at h2
    rw [h1] at h2
    have h3 := h12.mul_left_cancel (add_left_cancel h2)
    obtain ⟨hu1,hu2,_⟩ := sol_mod.mp hu
    obtain ⟨hv1,hv2,_⟩ := sol_mod.mp hv
    apply Prod.ext
    · rw [← ZMod.val_natCast_of_lt hu1, ← ZMod.val_natCast_of_lt hv1]
      exact congrArg ZMod.val h1
    · rw [← ZMod.val_natCast_of_lt hu2, ← ZMod.val_natCast_of_lt hv2]
      exact congrArg ZMod.val h3
  have he (v) (hv : v ∈ S) : quad (x v) (y v) = 576*n := by
    unfold y x
    rw [chart, (sol_mod.mp hv).2.2]
  let U := S.filter fun v => smooth (r 577) (r (x v)) (r (y v))
  let V := S.filter fun v => smooth (r 1) (r (y v)) (r (x v))
  have hu : U.card ≤ p^k * 4 := by
    refine slice_count hp hk U x y 577 1 (576*n) (by rwa [map_ofNat])
      (hinj.mono (filter_subset _ _)) ?_ (fun _ h => (mem_filter.mp h).2)
    intro i hi
    rw [one_mul]
    exact he i (mem_filter.mp hi).1
  have hv : V.card ≤ p^k * 4 := by
    refine slice_count hp hk V y x 1 577 (576*n) (by simp) ?_ ?_ (fun _ h => (mem_filter.mp h).2)
    · intro i hi j hj hij
      exact hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1
        (Prod.ext (congrArg Prod.snd hij) (congrArg Prod.fst hij))
    · intro i hi
      rw [← he i (mem_filter.mp hi).1]
      unfold quad
      ring
  have sub : S ⊆ U ∪ V ∪ sing p k n := by
    intro v h
    rw [mem_union, mem_union, or_iff_not_imp_left]
    intro hno
    have ha : ¬smooth (r 577) (r (x v)) (r (y v)) :=
      fun hz => hno (Or.inl (mem_filter.mpr ⟨h,hz⟩))
    have hb : ¬smooth (r 1) (r (y v)) (r (x v)) :=
      fun hz => hno (Or.inr (mem_filter.mpr ⟨h,hz⟩))
    simp only [y, x, map_add, map_mul, map_natCast, map_ofNat, map_one] at ha hb
    have hz := both_bad hp ha hb
    rw [ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff] at hz
    exact mem_filter.mpr ⟨h,hz⟩
  change S.card ≤ _
  have hw := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le U V
  omega

end S24.MT
end

end MTPrimPart

section MTSingPart

noncomputable section
namespace S24.MT

open Finset
open scoped Classical

variable {p k n : ℕ}

lemma sing_small (hp : 0 < p) (k n : ℕ) :
    (sing p (k+1) n).card ≤ p^(2*k) := by
  let g (u : ℕ × ℕ) := (u.1 / p,u.2 / p)
  have sub : Set.MapsTo g (sing p (k+1) n) (↑(range (p^k) ×ˢ range (p^k) : Finset (ℕ × ℕ))) := by
    intro u hu
    obtain ⟨h1,h2,_⟩ := sol_mod.mp (mem_filter.mp hu).1
    rw [pow_succ] at h1 h2
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr h1),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr h2)⟩
  have inj : Set.InjOn g (sing p (k+1) n) := by
    intro u hu v hv h
    obtain ⟨hu1,hu2⟩ := (mem_filter.mp hu).2
    obtain ⟨hv1,hv2⟩ := (mem_filter.mp hv).2
    apply Prod.ext
    · rw [← Nat.div_mul_cancel hu1, ← Nat.div_mul_cancel hv1]
      exact congrArg (· * p) (congrArg Prod.fst h)
    · rw [← Nat.div_mul_cancel hu2, ← Nat.div_mul_cancel hv2]
      exact congrArg (· * p) (congrArg Prod.snd h)
  simpa only [card_product,card_range,two_mul,pow_add] using card_le_card_of_injOn g sub inj

private lemma sing_reduce (hp : 0 < p) {a t : ℕ} (h : (a,t) ∈ sing p (k+4) n) :
    (a / p % p^k,t / p % p^k) ∈ sol (p^k) (n/p^4) := by
  obtain ⟨h,ha,ht⟩ := mem_filter.mp h
  have hq : F0 a t ≡ n [MOD p^(k+4)] := (mem_filter.mp h).2
  have hf : F0 a t = p^4 * F0 (a/p) (t/p) := by
    calc
      _ = F0 (p*(a/p)) (p*(t/p)) := by rw [Nat.mul_div_cancel' ha,Nat.mul_div_cancel' ht]
      _ = _ := by unfold F0; ring
  rw [hf, add_comm k, pow_add] at hq
  have hn : p^4 ∣ n := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (hq.symm.of_dvd (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  have hr : F0 (a/p) (t/p) ≡ n/p^4 [MOD p^k] := by
    apply Nat.ModEq.mul_left_cancel' (show p^4 ≠ 0 by positivity)
    rwa [Nat.mul_div_cancel' hn]
  apply sol_mod.mpr
  refine ⟨Nat.mod_lt _ (by positivity),Nat.mod_lt _ (by positivity),?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,form_cast] at hr
  simpa using hr

private lemma quotient_inj (p q : ℕ) {a b : ℕ} (ha : p ∣ a) (hb : p ∣ b)
    (h1 : a / p % q = b / p % q) (h2 : a / p / q = b / p / q) : a = b := by
  have h : a / p = b / p := by
    simpa only [Nat.mod_add_div] using
      congrArg₂ (· + ·) h1 (congrArg (q * ·) h2)
  rw [← Nat.div_mul_cancel ha, ← Nat.div_mul_cancel hb, h]

lemma sing_rec (hp : 0 < p) (k n : ℕ) :
    (sing p (k+4) n).card ≤ rho (p^k) (n/p^4) * p^6 := by
  let g (u : ℕ × ℕ) := ((u.1/p % p^k,u.2/p % p^k),(u.1/p/p^k,u.2/p/p^k))
  let T := sol (p^k) (n/p^4) ×ˢ (range (p^3) ×ˢ range (p^3))
  have lt {a : ℕ} (h : a < p^(k+4)) : a/p/p^k < p^3 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.div_lt_iff_lt_mul hp]
    convert h using 1
    ring
  have sub : Set.MapsTo g (sing p (k+4) n) T := by
    rintro ⟨a,t⟩ hu
    obtain ⟨h1,h2,_⟩ := sol_mod.mp (mem_filter.mp hu).1
    exact mem_product.mpr ⟨sing_reduce hp hu,mem_product.mpr
      ⟨mem_range.mpr (lt h1),mem_range.mpr (lt h2)⟩⟩
  have inj : Set.InjOn g (sing p (k+4) n) := by
    intro u hu v hv h
    obtain ⟨hu1,hu2⟩ := (mem_filter.mp hu).2
    obtain ⟨hv1,hv2⟩ := (mem_filter.mp hv).2
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext (quotient_inj p (p^k) hu1 hv1 h.1.1 h.2.1)
      (quotient_inj p (p^k) hu2 hv2 h.1.2 h.2.2)
  refine (card_le_card_of_injOn g sub inj).trans ?_
  unfold T
  rw [card_product, card_product, card_range, ← pow_add]
  exact le_rfl

end S24.MT
end

end MTSingPart

section MTPowersPart

namespace S24.MT

variable {p : ℕ} [Fact p.Prime]

lemma rho_first (hp : 577 < p) (n : ℕ) : rho p n ≤ 9*p := by
  have h := primitive_part (k := 1) hp (by decide) n
  have ht := sing_small (p := p) (by omega) 0 n
  norm_num at h ht
  omega

lemma rho_two (hp : 577 < p) (n : ℕ) : rho (p^2) n ≤ 9*p^2 := by
  have h := primitive_part (k := 2) hp (by decide) n
  have ht := sing_small (p := p) (by omega) 1 n
  norm_num at h ht
  omega

lemma rho_power (hp : 577 < p) (n k : ℕ) :
    rho (p^k) n ≤ 10 * 2^k * p^(k+k/2) := by
  have hp1 : 1 ≤ p := by omega
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases h : k < 4
    · interval_cases k
      · simp [rho_one]
      · have := rho_first hp n
        norm_num
        omega
      · have := rho_two hp n
        have h23 := Nat.pow_le_pow_right hp1 (by decide : 2 ≤ 3)
        norm_num
        omega
      · have h3 := primitive_part (k := 3) hp (by decide) n
        have ht := sing_small (p := p) (by omega) 2 n
        have h34 := Nat.pow_le_pow_right hp1 (by decide : 3 ≤ 4)
        norm_num at h3 ht ⊢
        omega
    obtain ⟨l,rfl⟩ : ∃ l, k = l+4 := ⟨k-4, by omega⟩
    refine (primitive_part hp (by omega : 0 < l+4) n).trans ?_
    have hsing := (sing_rec (p := p) (by omega) l n).trans
      (Nat.mul_le_mul_right _ (ih l (by omega) (n/p^4)))
    let e := l+4+(l+4)/2
    have hsing' : (sing p (l+4) n).card ≤ 10*2^l*p^e := by
      refine hsing.trans ?_
      rw [mul_assoc _ (p^(l+l/2)), ← pow_add, show l+l/2+6 = e by unfold e; omega]
    have he : p^(l+4) ≤ p^e := Nat.pow_le_pow_right hp1 (by unfold e; omega)
    have hpow : 0 < 2^l := by positivity
    have hmul := Nat.mul_le_mul_right (p^e) (show 8 ≤ 10*2^l by omega)
    rw [pow_add (2:ℕ) l 4]
    change _ ≤ 10 * (2^l*2^4) * p^e
    nlinarith only [he, hmul, hsing', Nat.zero_le (2^l*p^e)]

end S24.MT

end MTPowersPart

section MTPrimePart

noncomputable section
namespace S24.MT

open Finset Polynomial
open scoped Classical

lemma prime_estimate : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (p n : ℕ), p.Prime → 577 < p → ¬p ∣ n →
    |(rho p n : ℝ) - p| ≤ C₁ * Real.sqrt p := by
  obtain ⟨C₁,hC,hSJ⟩ := S24Cone.SJ.estimate
  refine ⟨C₁+4,by linarith,?_⟩
  intro p n hp hlarge hn
  have : Fact p.Prime := ⟨hp⟩
  have h4 : (4:ZMod p) ≠ 0 := by exact_mod_cast zmod_nonzero (m := 4) (by decide) (by omega : 4 < p)
  have h576 : (576:ZMod p) ≠ 0 := by exact_mod_cast zmod_nonzero (m := 576) (by decide) (by omega : 576 < p)
  have h577 : (577:ZMod p) ≠ 0 := by exact_mod_cast zmod_nonzero (by decide) hlarge
  have hn' : (n:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hn
  let c : ZMod p := coeffN n
  have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero h576 hn')
  let g := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have gne {z : ZMod p} (hz : z ≠ 0) : g z ≠ 0 :=
    fun he => hz (g.injective (he.trans (map_zero g).symm))
  have g4 : (4:AlgebraicClosure (ZMod p)) ≠ 0 := by
    simpa only [map_ofNat] using (gne h4)
  have g576 : (576:AlgebraicClosure (ZMod p)) ≠ 0 := by
    simpa only [map_ofNat] using (gne h576)
  have g577 : (577:AlgebraicClosure (ZMod p)) ≠ 0 := by
    simpa only [map_ofNat] using (gne h577)
  have hi : Irreducible (((X^4 : (ZMod p)[X]).map g).map C - C ((curvePoly c).map g)) := by
    rw [Polynomial.map_pow, map_X, Polynomial.map_pow, map_X, curve_map]
    exact curve_irred (gne hc)
      g4 g576 g577
  have h : |((affine p c).card : ℝ) - p| ≤ C₁ * Real.sqrt p :=
    hSJ p (X^4) (curvePoly c) (monic_X_pow _) (natDegree_X_pow 4)
      (by rw [curve_deg hc]; decide) (curve_deg hc).le hi
  have h1 := card_filter_add_card_filter_not (s := residues p n) (fun u => u.1 = 0)
  have h2 := card_filter_add_card_filter_not (s := affine p c) (fun u => u.2 = 0)
  have ha := axis_res hlarge n
  have hb := axis_aff hc
  have he := affine_count hlarge hn'
  change _ = ((affine p c).filter (fun v => v.2 ≠ 0)).card at he
  simp only [ne_eq] at he
  have hu : ((residues p n).card : ℝ) ≤ (affine p c).card + (4:ℝ) := by
    exact_mod_cast (show (residues p n).card ≤ (affine p c).card + 4 by omega)
  have hl : ((affine p c).card : ℝ) ≤ (residues p n).card + (4:ℝ) := by
    exact_mod_cast (show (affine p c).card ≤ (residues p n).card + 4 by omega)
  have hs : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
  rw [rho_mod]
  rw [abs_le] at h ⊢
  constructor <;> linarith

end S24.MT
end

end MTPrimePart

section MTLocalPart

noncomputable section
namespace S24.MT
open Finset

variable (L n : ℕ) {p : ℕ}

lemma M_bound {d : ℕ} (hd : 0 < d) :
    M L n d ≤ |B L n d| * (d:ℝ)^(-15/16:ℝ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [M_apply,J_apply,abs_div,abs_mul,abs_of_pos hd']
  calc
    _ ≤ |B L n d| / d * (d:ℝ)^(1/16:ℝ) := by
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_chi _)
    _ = _ := by
      rw [show (-15/16:ℝ) = 1/16-1 by norm_num, Real.rpow_sub hd', Real.rpow_one]
      ring

lemma A_bound {d : ℕ} {X : ℝ} (hd : 0 < d) (hx : (rho d n:ℝ) ≤ X * d) :
    |A L n d| ≤ X := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h := (div_le_iff₀ hd').mpr hx
  rw [A_apply]
  split
  · rw [abs_of_nonneg (by positivity)]
    exact h
  · rw [abs_zero]
    exact le_trans (by positivity) h

variable [Fact p.Prime]

lemma B_crude (hp : 577 < p) : |B L n p| ≤ 10 := by
  have h := A_bound L n (d := p) (X := 9) (by omega) (by exact_mod_cast rho_first hp n)
  rw [B_prime L n (Fact.out : p.Prime)]
  exact (abs_sub _ _).trans (by rw [abs_one]; linarith)

lemma M_square (hp : 577 < p) :
    M L n (p^2) ≤ 18 * (p:ℝ)^(-5/4:ℝ) := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp0
  have ha := A_bound L n (d := p) (X := 9) hp0 (by exact_mod_cast rho_first hp n)
  have hb := A_bound L n (d := p^2) (X := 9) (by positivity) (by exact_mod_cast rho_two hp n)
  have hc : |B L n (p^2)| ≤ 18 := by
    rw [B_power L n (Fact.out : p.Prime) 1, pow_one]
    exact (abs_sub _ _).trans (by linarith)
  refine (M_bound L n (d := p^2) (by positivity)).trans ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
  exact mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
    (by positivity) (by norm_num)

lemma A_power (hp : 577 < p) (k : ℕ) :
    |A L n (p^k)| ≤ 10 * (2*(p:ℝ)^(1/2:ℝ))^k := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp0
  refine A_bound L n (by positivity) ?_
  calc
    _ ≤ 10*2^k*(p:ℝ)^(k+k/2) := by exact_mod_cast rho_power hp n k
    _ ≤ _ := by
      have h : (p:ℝ)^(k/2) ≤ ((p:ℝ)^(1/2:ℝ))^k := by
        rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hp1
        have ht : 2*((k/2:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.mul_div_le k 2
        linarith
      rw [Nat.cast_pow, pow_add, mul_pow]
      calc
        _ ≤ 10 * 2^k * ((p:ℝ)^k * ((p:ℝ)^(1/2:ℝ))^k) := by gcongr
        _ = _ := by ring

lemma M_power (hp : 577 < p) (k : ℕ) :
    M L n (p^(k+1)) ≤ 20 * (2*(p:ℝ)^(-7/16:ℝ))^(k+1) := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp0
  have h1 : 1 ≤ 2 * (p:ℝ)^(1/2:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow hp1 (by norm_num))
  have hc : |B L n (p^(k+1))| ≤ 20 * (2*(p:ℝ)^(1/2:ℝ))^(k+1) := by
    rw [B_power L n (Fact.out : p.Prime)]
    have ht := A_power L n hp (k+1)
    have hs := (A_power L n hp k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_succ k)) (by norm_num))
    rw [Nat.succ_eq_add_one] at hs
    exact (abs_sub _ _).trans (by linarith)
  refine (M_bound L n (d := p^(k+1)) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm (↑(k+1:ℕ) : ℝ),
    Real.rpow_mul_natCast (by positivity), mul_assoc, ← mul_pow, mul_assoc,
    ← Real.rpow_add (by positivity), show (1/2 + -15/16:ℝ) = -7/16 by norm_num]

def PrimeControl (C : ℝ) : Prop := 1 ≤ C ∧ ∀ (p n : ℕ), p.Prime → 577 < p → ¬p ∣ n →
    |(rho p n : ℝ) - p| ≤ C * Real.sqrt p

lemma M_first {C : ℝ} (hc : PrimeControl C) (hp : 577 < p)
    (hL : p.Coprime L) (hn : ¬p ∣ n) :
    M L n p ≤ C * (p:ℝ)^(-5/4:ℝ) := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp0
  have hp' : (0:ℝ) < p := by exact_mod_cast hp0
  have hb : |B L n p| ≤ C * (p:ℝ)^(-1/2:ℝ) := by
    rw [B_prime L n (Fact.out : p.Prime), A_apply, ite_eq_left hL,
      div_sub_one hp'.ne', abs_div, abs_of_pos hp']
    refine (div_le_div_of_nonneg_right (hc.2 p n Fact.out hp hn) hp'.le).trans ?_
    rw [Real.sqrt_eq_rpow, show (-1/2:ℝ) = 1/2-1 by norm_num, Real.rpow_sub hp', Real.rpow_one,
      mul_div_assoc]
  refine (M_bound L n hp0).trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_)
  rw [mul_assoc, ← Real.rpow_add hp']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
    (zero_le_one.trans hc.1)

end S24.MT
end

end MTLocalPart

section MTTailPart

noncomputable section
namespace S24.MT
open Finset Filter
open scoped Topology

lemma geom_half {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1/2) (k : ℕ) :
    (∑ i ∈ range k, x^i) ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ']
    simp only [pow_succ', ← mul_sum, pow_zero]
    nlinarith

variable (L n : ℕ) {p : ℕ} [Fact p.Prime]

def mtail (L n p k : ℕ) : ℝ := ∑ i ∈ range k, M L n (p^(i+1))

lemma tail_three (hp : 577 < p) (hg : 2 * (p:ℝ)^(-7/16:ℝ) ≤ 1/2) (k : ℕ) :
    (∑ i ∈ range k, M L n (p^((2+i)+1))) ≤ 320 * (p:ℝ)^(-5/4:ℝ) := by
  let x := 2 * (p:ℝ)^(-7/16:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  calc
    _ ≤ ∑ i ∈ range k, (20*x^3)*x^i := by
      refine sum_le_sum fun i _ => (M_power L n hp (2+i)).trans ?_
      rw [mul_assoc, ← pow_add, show 2+i+1 = 3+i by omega]
    _ ≤ 20*x^3*2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_half hx hg k) (by positivity)
    _ = 320 * (p:ℝ)^((-7/16:ℝ)*↑(3:ℕ)) := by
      rw [Real.rpow_mul_natCast (by positivity)]
      unfold x
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)) (by norm_num)

lemma tail_rest (hp : 577 < p) (hg : 2 * (p:ℝ)^(-7/16:ℝ) ≤ 1/2) (k : ℕ) :
    mtail L n p k ≤ M L n p + 338 * (p:ℝ)^(-5/4:ℝ) := by
  unfold mtail
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (show k ≤ 2+k by omega)) (fun i _ _ => M_nn L n _)) ?_
  rw [sum_range_add, sum_range_succ, sum_range_succ, sum_range_zero, zero_add, pow_one]
  linarith only [tail_three L n hp hg k, M_square L n hp]

lemma tail_good {C : ℝ} (hc : PrimeControl C) (hp : 577 < p)
    (hg : 2 * (p:ℝ)^(-7/16:ℝ) ≤ 1/2) (hl : p.Coprime L) (hn : ¬ p ∣ n) (k : ℕ) :
    mtail L n p k ≤ (C+338) * (p:ℝ)^(-5/4:ℝ) := by
  refine (tail_rest L n hp hg k).trans ?_
  rw [add_mul]
  exact add_le_add_left (M_first L n hc hp hl hn) _

lemma tail_all (hp : 577 < p) (hg : 2 * (p:ℝ)^(-7/16:ℝ) ≤ 1/2) (k : ℕ) :
    mtail L n p k ≤ 348 * (p:ℝ)^(-15/16:ℝ) := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp0
  have h := (M_bound L n hp0).trans
    (mul_le_mul_of_nonneg_right (B_crude L n hp) (by positivity))
  have h' : (p:ℝ)^(-5/4:ℝ) ≤ (p:ℝ)^(-15/16:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  linarith only [tail_rest L n hp hg k,h,h']

def Cut (η : ℝ) (T : ℕ) : Prop := 577 ≤ T ∧ ∀ p : ℕ, T < p →
  2 * (p:ℝ)^(-7/16:ℝ) ≤ 1/2 ∧ 348 * (p:ℝ)^(-15/16:ℝ) ≤ 1/2 ∧ 2 ≤ (p:ℝ)^η

lemma cut_exists {η : ℝ} (hη : 0 < η) : ∃ T, Cut η T := by
  have ht : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h7 : Tendsto (fun p : ℕ => 2 * (p:ℝ)^(-7/16:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7/16)).comp ht).const_mul 2
  have h15 : Tendsto (fun p : ℕ => 348 * (p:ℝ)^(-15/16:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 15/16)).comp ht).const_mul 348
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((h7.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
    ((h15.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
      (((tendsto_rpow_atTop hη).comp ht).eventually (eventually_ge_atTop 2))))
  exact ⟨max 577 T, le_max_left _ _, fun p hp => hT p ((le_max_right _ _).trans hp.le)⟩

end S24.MT
end

end MTTailPart

section MTFactorPart

noncomputable section
namespace S24.MT
open Finset ArithmeticFunction

def factor (f : ArithmeticFunction ℝ) (p k : ℕ) := ∑ i ∈ range (k+1), f (p^i)

structure Covers (m j u : ℝ) : Prop where
  mass : m ≤ u
  nn : 0 ≤ j
  lower : 1 ≤ u*j

lemma Covers.enlarge {m j u v : ℝ} (h : Covers m j u) (hu : u ≤ v) :
    Covers m j v :=
  ⟨h.mass.trans hu, h.nn, h.lower.trans (mul_le_mul_of_nonneg_right hu h.nn)⟩

variable (L n : ℕ) {p k : ℕ}

lemma factor_loose {m j : ℝ} (hm : m ≤ 2) (hj : 1/2 ≤ j) :
    Covers m j 2 := ⟨hm,by linarith,by linarith⟩

lemma factor_excluded (hp : p.Prime) (hl : ¬p.Coprime L) (k : ℕ) :
    Covers (factor (M L n) p k) (factor (J L n) p k) 2 := by
  cases k with
  | zero =>
    apply factor_loose <;> norm_num [factor,(J_mult L n).map_one,(M_mult L n).map_one]
  | succ k =>
    have hA (i : ℕ) : A L n (p^(i+1)) = 0 := by
      rw [A_apply, ite_eq_right]
      exact fun h => hl ((Nat.coprime_pow_left_iff (Nat.succ_pos i) p L).mp h)
    have hB : B L n p = -1 := by
      have := B_power L n hp 0
      rw [hA,pow_zero,(A_mult L n).map_one] at this
      simpa using this
    have hz (i : ℕ) : J L n (p^(i+1+1)) = 0 := by
      rw [J_apply,B_power L n hp,hA,hA,sub_self,mul_zero,zero_div]
    have hm (i : ℕ) : M L n (p^(i+1+1)) = 0 := by
      rw [M_apply,hz,abs_zero,zero_mul]
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0:ℝ) < p := by linarith
    have hj1 : |J L n p| ≤ 1/2 := by
      rw [J_apply,hB,abs_div,abs_mul,abs_neg,abs_one,mul_one,abs_of_pos hp0]
      exact (div_le_iff₀ hp0).mpr (by linarith [abs_chi p])
    have hm1 : M L n p ≤ 1 := by
      refine (M_bound L n hp.pos).trans ?_
      rw [hB, abs_neg, abs_one, one_mul]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hJ : factor (J L n) p (k+1) = J L n p + 1 := by
      rw [factor,sum_range_succ',sum_range_succ']
      simp only [hz,sum_const_zero,pow_zero,pow_one,(J_mult L n).map_one,zero_add]
    have hM : factor (M L n) p (k+1) = M L n p + 1 := by
      rw [factor,sum_range_succ',sum_range_succ']
      simp only [hm,sum_const_zero,pow_zero,pow_one,(M_mult L n).map_one,zero_add]
    rw [hJ,hM]
    exact factor_loose (by linarith) (by linarith [(abs_le.mp hj1).1])

lemma factor_large (hp : p.Prime) (ht : mtail L n p k ≤ 1/2) :
    Covers (factor (M L n) p k) (factor (J L n) p k) (1+2*mtail L n p k) := by
  have hn : 0 ≤ mtail L n p k := sum_nonneg (fun _ _ => M_nn L n _)
  have hm : factor (M L n) p k = mtail L n p k + 1 := by
    rw [factor, sum_range_succ', pow_zero, (M_mult L n).map_one]
    rfl
  have hj : 1 - mtail L n p k ≤ factor (J L n) p k := by
    have h : |∑ i ∈ range k, J L n (p^(i+1))| ≤ mtail L n p k :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => J_le_M L n (pow_pos hp.pos _))
    rw [factor, sum_range_succ', pow_zero, (J_mult L n).map_one]
    linarith only [(abs_le.mp h).1]
  refine ⟨by linarith,by linarith,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 1+2*mtail L n p k))
  nlinarith

end S24.MT
end

end MTFactorPart

section MTWeightPart

noncomputable section
namespace S24.MT
open Finset Real

def primesTo (T : ℕ) : Finset ℕ := (range (T+1)).filter fun p => p.Prime ∧ p ≠ 2

def level (T : ℕ) : ℕ := 16 * ∏ p ∈ primesTo T, p

lemma level_spec {T p : ℕ} (ht : 577 ≤ T) (hp : p.Prime) :
    p.Coprime (level T) ↔ T < p := by
  rw [level,Nat.coprime_mul_iff_right,Nat.coprime_prod_right_iff]
  constructor
  · intro h
    by_contra! hle
    by_cases he : p = 2
    · subst p
      exact (by decide : ¬Nat.Coprime 2 16) h.1
    have hm : p ∈ primesTo T := mem_filter.mpr ⟨mem_range.mpr (by omega),hp,he⟩
    exact hp.coprime_iff_not_dvd.mp (h.2 p hm) (dvd_refl _)
  · intro h
    constructor
    · exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    · intro q hq
      obtain ⟨hr,hq,_⟩ := mem_filter.mp hq
      have hle := mem_range.mp hr
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos (by omega))

def bump (C : ℝ) (p : ℕ) := 2*(C+338)*(p:ℝ)^(-5/4:ℝ)

def weight (T n : ℕ) (C η : ℝ) (p : ℕ) : ℝ :=
  (if p ≤ T then 2 else 1) * exp (bump C p) * (if p ∈ n.primeFactors then (p:ℝ)^η else 1)

variable {C η : ℝ} {T n p : ℕ}

lemma bump_nn (hc : PrimeControl C) (p : ℕ) : 0 ≤ bump C p := by
  have hc0 : 0 < C := zero_lt_one.trans_le hc.1
  unfold bump
  positivity

lemma covers_weight (hc : PrimeControl C) (hη : 0 < η) (ht : Cut η T) (hn : 0 < n)
    (hp : p.Prime) (k : ℕ) :
    Covers (factor (M (level T) n) p k) (factor (J (level T) n) p k) (weight T n C η p) := by
  have he := Real.add_one_le_exp (bump C p)
  have he1 : 1 ≤ exp (bump C p) := by linarith [bump_nn hc p]
  have hprime : p ∈ n.primeFactors ↔ p ∣ n := by
    simp [Nat.mem_primeFactors,hp,hn.ne']
  have hr : 1 ≤ (if p ∈ n.primeFactors then (p:ℝ)^η else 1) := by
    split
    · exact Real.one_le_rpow (by exact_mod_cast hp.one_le) hη.le
    · exact le_rfl
  unfold weight
  by_cases hpt : p ≤ T
  · have hl : ¬ p.Coprime (level T) := mt (level_spec ht.1 hp).mp (not_lt.mpr hpt)
    refine (factor_excluded (level T) n hp hl k).enlarge ?_
    rw [ite_eq_left hpt]
    exact le_trans (le_mul_of_one_le_right (by norm_num) he1)
      (le_mul_of_one_le_right (by positivity) hr)
  have : Fact p.Prime := ⟨hp⟩
  have hpt' := lt_of_not_ge hpt
  obtain ⟨hg,hu,hpow⟩ := ht.2 p hpt'
  have h577 := lt_of_le_of_lt ht.1 hpt'
  have hm := (tail_all (level T) n h577 hg k).trans hu
  refine (factor_large (level T) n hp hm).enlarge ?_
  rw [ite_eq_right hpt,one_mul]
  by_cases hpn : p ∣ n
  · rw [ite_eq_left (hprime.mpr hpn)]
    exact le_trans (by linarith only [hm,hpow] : 1+2*mtail (level T) n p k ≤ (p:ℝ)^η)
      (le_mul_of_one_le_left (by positivity) he1)
  · have h := tail_good (level T) n hc h577 hg ((level_spec ht.1 hp).mpr hpt') hpn k
    refine le_trans ?_ (le_mul_of_one_le_right (exp_pos _).le hr)
    unfold bump at he ⊢
    linarith

end S24.MT
end

end MTWeightPart

section MTGlobalPart

noncomputable section
namespace S24.MT
open Finset Real

variable {C η : ℝ} {T n : ℕ}

def expense (T : ℕ) (C : ℝ) : ℝ := 2^(T+1) * exp (∑' p : ℕ, bump C p)

lemma expense_pos (T : ℕ) (C : ℝ) : 0 < expense T C := by unfold expense; positivity

private lemma cast_prod_pow (s : Finset ℕ) (η : ℝ) :
    (∏ p ∈ s, (p:ℝ)^η) = ((∏ p ∈ s, p : ℕ):ℝ)^η := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, Nat.cast_mul, Real.mul_rpow (by positivity)
      (by positivity), ih]

lemma prod_weight (hc : PrimeControl C) (hη : 0 < η) (hn : 0 < n) (T : ℕ) (s : Finset ℕ) :
    (∏ p ∈ s, weight T n C η p) ≤ expense T C * (n:ℝ)^η := by
  have hsmall : (∏ p ∈ s, if p ≤ T then (2:ℝ) else 1) ≤ 2^(T+1) := by
    rw [← prod_filter, prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    have h : s.filter (fun p => p ≤ T) ⊆ range (T+1) :=
      fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    simpa using card_le_card h
  have hsum : Summable (bump C) := by
    exact (Real.summable_nat_rpow.mpr (show (-5/4:ℝ) < -1 by norm_num)).mul_left _
  have hexp := Real.exp_le_exp.mpr (hsum.sum_le_tsum s fun p _ => bump_nn hc p)
  have hbad : (∏ p ∈ s, if p ∈ n.primeFactors then (p:ℝ)^η else 1) ≤ (n:ℝ)^η := by
    rw [← prod_filter, cast_prod_pow]
    apply Real.rpow_le_rpow (by positivity) _ hη.le
    exact_mod_cast Nat.le_of_dvd hn
      (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => i)
        (show s.filter (fun p => p ∈ n.primeFactors) ⊆ n.primeFactors from
          fun _ h => (mem_filter.mp h).2)) (Nat.prod_primeFactors_dvd n))
  simp only [weight, prod_mul_distrib, ← Real.exp_sum, expense]
  refine mul_le_mul (mul_le_mul hsmall hexp (exp_pos _).le (by positivity)) hbad ?_ (by positivity)
  apply prod_nonneg
  intro i _
  split <;> positivity

theorem global_control (hc : PrimeControl C) (hη : 0 < η) (ht : Cut η T)
    (hn : 0 < n) {u : ℕ} (hu : u ≠ 0) :
    Covers (∑ d ∈ u.divisors, M (level T) n d) (∑ d ∈ u.divisors, J (level T) n d)
      (expense T C * (n:ℝ)^η) := by
  have h (p : ℕ) (hp : p ∈ u.primeFactors) :=
    covers_weight hc hη ht hn (Nat.prime_of_mem_primeFactors hp) (u.factorization p)
  rw [euler (M_mult _ _) hu, euler (J_mult _ _) hu]
  refine Covers.enlarge ?_ (prod_weight hc hη hn T u.primeFactors)
  constructor
  · exact prod_le_prod₀ (fun p _ => sum_nonneg fun _ _ => M_nn _ _ _) (fun p hp => (h p hp).mass)
  · exact prod_nonneg fun p hp => (h p hp).nn
  · rw [← prod_mul_distrib]
    exact one_le_prod₀ (fun p hp => (h p hp).lower)

end S24.MT
end

end MTGlobalPart

section MTConvPart

noncomputable section
namespace S24.MT
open Finset

def mainSum (L n D : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, if d.Coprime L then chi d * (rho d n:ℝ) / (d:ℝ)^2 else 0

variable (L n : ℕ)

lemma inner_sum {D d : ℕ} (hd : d ∈ Icc 1 D) :
    (if d.Coprime L then chi d * (rho d n:ℝ) / (d:ℝ)^2 else 0) =
      ∑ i ∈ D.factorial.divisors, if i ∣ d then chi d * B L n i / d else 0 := by
  obtain ⟨hd1,hdD⟩ := mem_Icc.mp hd
  have hid : D.factorial.divisors.filter (fun i => i ∣ d) = d.divisors := by
    ext i
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,by omega⟩, fun h =>
      ⟨⟨dvd_trans h.1 (Nat.dvd_factorial hd1 hdD), Nat.factorial_ne_zero _⟩, h.1⟩⟩
  rw [← sum_filter, hid, ← Finset.sum_div, ← mul_sum, ← A_divsum, A_apply]
  split <;> ring

lemma multiples_sum {D i : ℕ} (hi : 0 < i) :
    (∑ d ∈ Icc 1 D, if i ∣ d then chi d * B L n i / d else 0) = J L n i * H (D/i) := by
  rw [← sum_filter,H,mul_sum]
  symm
  refine sum_bij (fun t _ => t*i) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ht1 hi,(Nat.le_div_iff_mul_le hi).mp ht2⟩,
      dvd_mul_left i t⟩
  · intro t _ v _ h
    exact Nat.eq_of_mul_eq_mul_right hi h
  · intro d hd
    obtain ⟨hdi,hid⟩ := mem_filter.mp hd
    obtain ⟨hd1,hdD⟩ := mem_Icc.mp hdi
    exact ⟨d/i,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 hid) hi,
      Nat.div_le_div_right hdD⟩,Nat.div_mul_cancel hid⟩
  · intro t _
    rw [J_apply,chi_mul,Nat.cast_mul]
    ring

lemma convolution (D : ℕ) :
    mainSum L n D = ∑ i ∈ D.factorial.divisors, J L n i * H (D/i) := by
  unfold mainSum
  rw [sum_congr rfl (fun d hd => inner_sum L n (D := D) (d := d) hd), sum_comm]
  exact sum_congr rfl fun i hi => multiples_sum L n (Nat.pos_of_mem_divisors hi)

lemma truncation {D : ℕ} (hD : 0 < D) :
    |mainSum L n D - (∑ i ∈ D.factorial.divisors, J L n i) * H D| ≤
      (∑ i ∈ D.factorial.divisors, M L n i) / (D:ℝ)^(1/16:ℝ) := by
  rw [convolution, sum_mul, ← sum_sub_distrib, Finset.sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul, M_apply, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (H_scaled hD (Nat.pos_of_mem_divisors hi)) (abs_nonneg _)

end S24.MT
end

end MTConvPart

section MTAbsorbPart

noncomputable section
namespace S24.MT
open Finset Filter

lemma absorb {L n D : ℕ} (hD : 0 < D) {U : ℝ} (hu : 0 < U)
    (hc : Covers (∑ i ∈ D.factorial.divisors, M L n i) (∑ i ∈ D.factorial.divisors, J L n i) U)
    (hbig : 4*U^2 ≤ (D:ℝ)^(1/16:ℝ)) : 1 / (4*U) ≤ mainSum L n D := by
  have herr := (truncation L n hD).trans
    (div_le_div_of_nonneg_right hc.mass (by positivity))
  have hsmall : U / (D:ℝ)^(1/16:ℝ) ≤ 1 / (4*U) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hbig]
  have hlow : 1 / (4*U) + 1 / (4*U) ≤ (∑ i ∈ D.factorial.divisors, J L n i) * H D := by
    calc
      _ = 1 / U * (1/2) := by ring
      _ ≤ _ := mul_le_mul ((div_le_iff₀ hu).mpr (by rw [mul_comm]; exact hc.lower))
        (H_bounds hD).1 (by norm_num) hc.nn
  linarith only [hlow, (abs_le.mp (herr.trans hsmall)).1]

lemma big_enough {X η : ℝ} (hη : η ≤ 1/128) :
    ∃ P₀ : ℕ, ∀ P D : ℕ, P₀ ≤ P → 1 ≤ P → P^2 ≤ D →
      4 * (X * (P:ℝ)^(4*η))^2 ≤ (D:ℝ)^(1/16:ℝ) := by
  have h := (tendsto_rpow_atTop (show 0 < 1/8-8*η by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.mp (h.eventually (eventually_ge_atTop (4*X^2)))
  refine ⟨P₀, ?_⟩
  intro P D hP hpos hD
  have h0 : 0 < (P:ℝ) := by exact_mod_cast hpos
  have hX : 4*X^2 ≤ (P:ℝ)^(1/8-8*η) := hP₀ P hP
  calc
    _ = (4*X^2)*(P:ℝ)^(8*η) := by
      rw [mul_pow, ← Real.rpow_mul_natCast h0.le, show 4*η*(↑(2:ℕ):ℝ) = 8*η by push_cast; ring]
      ring
    _ ≤ (P:ℝ)^(1/8-8*η) * (P:ℝ)^(8*η) := mul_le_mul_of_nonneg_right hX (by positivity)
    _ = ((P:ℝ)^2)^(1/16:ℝ) := by
      rw [← Real.rpow_add h0, sub_add_cancel, ← Real.rpow_natCast_mul h0.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hD) (by norm_num)

lemma expense_le {n P T : ℕ} {C η : ℝ} (hη : 0 < η) (hn : n ≤ 1024*P^4) :
    expense T C * (n:ℝ)^η ≤ (expense T C * (1024:ℝ)^η) * (P:ℝ)^(4*η) := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (expense_pos T C).le
  calc
    _ ≤ (1024*(P:ℝ)^4)^η := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) hη.le
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
      norm_num

end S24.MT
end

end MTAbsorbPart

section MTPart

/- Main term from the separated quartic estimate of S24Cone.SJ.
   Finite Euler products are taken over the divisors of D factorial, so
   comparison uses a finite alternating sum throughout. -/
namespace S24
open Finset MT

theorem main_term : MainTerm := by
  intro ε hε
  let η : ℝ := min (ε/4) (1/128)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : 4*η ≤ ε := by linarith only [show η ≤ ε/4 from min_le_left _ _]
  obtain ⟨T,hT⟩ := cut_exists hη
  obtain ⟨C,hC⟩ : ∃ C, PrimeControl C := prime_estimate
  let X := expense T C * (1024:ℝ)^η
  have hX : 0 < X := mul_pos (expense_pos T C) (by positivity)
  obtain ⟨P₀,hP₀⟩ := big_enough (X := X) (show η ≤ 1/128 from min_le_right _ _)
  refine ⟨primesTo T, 1/(4*X), P₀, fun _ h => (mem_filter.mp h).2, ?_, ?_, by positivity, ?_⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (by have := hT.1; omega), by decide⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hT.1), by norm_num⟩
  intro P n D hp₀ hp hn hn' hd
  have hpos : 0 < P := hp
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hd0 : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hc := (global_control hC hη hT hn0 (Nat.factorial_ne_zero D)).enlarge
    (expense_le hη hn')
  have hlarge := hP₀ P D hp₀ hp hd
  have hU : 0 < X * (P:ℝ)^(4*η) := by positivity
  refine le_trans ?_ (absorb hd0 hU hc hlarge)
  rw [← div_mul_eq_div_div, ← mul_assoc (4:ℝ) X ((P:ℝ)^(4*η))]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hp : (1:ℝ) ≤ P) hηε) (show 0 ≤ 4*X by positivity))

end S24

end MTPart
