import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Normalize

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

/-!
The residual point on the generic fibre. Formal series keep track of contact
with a section even when the remaining point has the same first coordinate.
-/
namespace ResidueAux
open Polynomial

variable {k : Type} [Field k]

section Taylor
variable [CharZero k] (D : Derivation ℚ k k)

/-- The formal flow of a derivation in characteristic zero. -/
def flow (z : k) : PowerSeries k :=
  PowerSeries.mk fun j => (D^[j]) z / (j.factorial : k)

lemma flow_coeff (z : k) (j : ℕ) :
    PowerSeries.coeff j (flow D z) = (D^[j]) z / (j.factorial : k) :=
  PowerSeries.coeff_mk _ _

lemma flow_at_zero (z : k) : PowerSeries.constantCoeff (flow D z) = z := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, flow_coeff]
  simp

lemma flow_add (z w : k) : flow D (z + w) = flow D z + flow D w := by
  apply PowerSeries.ext
  intro j
  rw [map_add, flow_coeff, flow_coeff, flow_coeff]
  have h : (D^[j]) (z + w) = (D^[j]) z + (D^[j]) w := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply', ih, map_add]
  rw [h, add_div]

lemma flow_derivative (z : k) : PowerSeries.derivative (flow D z) = flow D (D z) := by
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_derivative, flow_coeff, flow_coeff, Function.iterate_succ_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hj : (j : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hfac : (j.factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp

lemma flow_horizontal (z : k) (hz : D z = 0) : flow D z = PowerSeries.C z := by
  apply PowerSeries.ext
  rintro (_|j)
  · simp [flow_at_zero]
  · have h : (D^[j]) 0 = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [flow_coeff, Function.iterate_succ_apply, hz, h, zero_div, PowerSeries.coeff_succ_C]

lemma flow_linear (z : k) (hz : D z = 1) :
    flow D z = PowerSeries.X + PowerSeries.C z := by
  apply PowerSeries.derivative.ext
  · rw [flow_derivative, hz, flow_horizontal D 1 (by simp)]
    simp
  · simp [flow_at_zero]

lemma flow_mul (z w : k) : flow D (z * w) = flow D z * flow D w := by
  apply PowerSeries.ext
  intro j
  induction j generalizing z w with
  | zero => simp [flow_at_zero]
  | succ j ih =>
    apply mul_right_cancel₀ (show (j : k) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero j)
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, flow_derivative,
      D.leibniz, smul_eq_mul, smul_eq_mul, flow_add, map_add, ih, ih,
      PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul, flow_derivative,
      flow_derivative, map_add]

def flowHom : k →+* PowerSeries k where
  toFun := flow D
  map_add' := flow_add D
  map_mul' := flow_mul D
  map_zero' := by rw [flow_horizontal D 0 (by simp), map_zero]
  map_one' := by rw [flow_horizontal D 1 (by simp), map_one]

end Taylor

def expandAt (a : k) : k[X] →+* PowerSeries k :=
  coeToPowerSeries.ringHom.comp (taylorAlgHom a).toRingHom

lemma expandAt_apply (a : k) (f : k[X]) :
    expandAt a f = ↑(taylor a f) := rfl

lemma expandAt_eval (a : k) :
    expandAt a = eval₂RingHom PowerSeries.C (PowerSeries.X + PowerSeries.C a) := by
  apply Polynomial.ringHom_ext
  · intro b
    simp [expandAt_apply]
  · simp [expandAt_apply]

lemma expandAt_const (a : k) :
    PowerSeries.constantCoeff.comp (expandAt a) = evalRingHom a := by
  apply DFunLike.ext
  intro p
  simp [expandAt_apply, taylor_coeff_zero]

lemma expandAt_zero (a : k) (f : k[X]) :
    PowerSeries.constantCoeff (expandAt a f) = f.eval a :=
  DFunLike.congr_fun (expandAt_const a) f

lemma expandAt_one (a : k) (f : k[X]) :
    PowerSeries.coeff 1 (expandAt a f) = f.derivative.eval a := by
  simp only [expandAt_apply, coeff_coe, taylor_coeff_one]

/-- The first order part is the sum of the two separate variations. -/
structure LinearPart (a b c : PowerSeries k) : Prop where
  left : PowerSeries.constantCoeff a = PowerSeries.constantCoeff b
  right : PowerSeries.constantCoeff a = PowerSeries.constantCoeff c
  first : PowerSeries.coeff 1 a = PowerSeries.coeff 1 b + PowerSeries.coeff 1 c

namespace LinearPart
variable {a b c p q r : PowerSeries k}

lemma const (x : k) :
    LinearPart (PowerSeries.C x) (PowerSeries.C x) (PowerSeries.C x) := by
  exact ⟨rfl, rfl, by simp⟩

lemma negaxis (x : PowerSeries k) :
    LinearPart x (PowerSeries.C (PowerSeries.constantCoeff x)) x := by
  exact ⟨by simp, rfl, by simp⟩

lemma posaxis (x : PowerSeries k) :
    LinearPart x x (PowerSeries.C (PowerSeries.constantCoeff x)) := by
  exact ⟨rfl, by simp, by simp⟩

lemma add (u : LinearPart a b c) (v : LinearPart p q r) :
    LinearPart (a+p) (b+q) (c+r) := by
  refine ⟨by rw [map_add, map_add, u.left, v.left],
    by rw [map_add, map_add, u.right, v.right], ?_⟩
  rw [map_add, map_add, map_add, u.first, v.first]
  ring

lemma mul (u : LinearPart a b c) (v : LinearPart p q r) :
    LinearPart (a*p) (b*q) (c*r) := by
  refine ⟨by rw [map_mul, map_mul, u.left, v.left],
    by rw [map_mul, map_mul, u.right, v.right], ?_⟩
  simp only [PowerSeries.coeff_one_mul, u.first, v.first,
    ← u.left, ← u.right, ← v.left, ← v.right]
  ring

lemma sum {ι : Type} (s : Finset ι) (f g h : ι → PowerSeries k)
    (H : ∀ i, LinearPart (f i) (g i) (h i)) :
    LinearPart (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : k)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (H a).add ih

lemma prod {ι : Type} (s : Finset ι) (f g h : ι → PowerSeries k)
    (H : ∀ i, LinearPart (f i) (g i) (h i)) :
    LinearPart (∏ i ∈ s, f i) (∏ i ∈ s, g i) (∏ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (1 : k)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (H a).mul ih

lemma det {ι : Type} [Fintype ι] [DecidableEq ι] (A B D : Matrix ι ι (PowerSeries k))
    (h : ∀ i j, LinearPart (A i j) (B i j) (D i j)) :
    LinearPart A.det B.det D.det := by
  rw [Matrix.det_apply', Matrix.det_apply', Matrix.det_apply']
  apply sum
  intro σ
  apply mul
  · simpa using const (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : k)
  · apply prod
    intro i
    exact h _ _

end LinearPart

def frozen (f : Polynomial (PowerSeries k)) : Polynomial (PowerSeries k) :=
  (f.map PowerSeries.constantCoeff).map PowerSeries.C

lemma first_res (f g : Polynomial (PowerSeries k)) (m n : ℕ) :
    PowerSeries.coeff 1 (f.resultant g m n) =
      PowerSeries.coeff 1 (f.resultant (frozen g) m n) +
      PowerSeries.coeff 1 ((frozen f).resultant g m n) := by
  apply LinearPart.first
  unfold Polynomial.resultant
  apply LinearPart.det
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, frozen, coeff_map]
    split
    · exact LinearPart.negaxis _
    · simpa using LinearPart.const (0 : k)
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right, frozen, coeff_map]
    split
    · exact LinearPart.posaxis _
    · simpa using LinearPart.const (0 : k)

lemma parameter_dvd (f : Polynomial (PowerSeries k)) :
    Polynomial.C PowerSeries.X ∣ f - frozen f := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  rw [PowerSeries.X_dvd_iff]
  simp [frozen]

lemma frozen_degree (f : Polynomial (PowerSeries k)) : (frozen f).natDegree ≤ f.natDegree :=
  natDegree_map_le.trans natDegree_map_le

/-- A common factor of the specialized polynomials forces a high order zero
    in a resultant in which just one input is allowed to vary. -/
lemma rigid_factor (f h : Polynomial (PowerSeries k)) (m : ℕ)
    (hm : f.natDegree ≤ m) (hd : 2 ≤ h.natDegree) (hdiv : h ∣ frozen f) :
    (PowerSeries.X : PowerSeries k)^2 ∣ f.resultant h m h.natDegree := by
  have hs : f.resultant h m h.natDegree =
      (f - frozen f).resultant h m h.natDegree := by
    by_cases hz : frozen f = 0
    · rw [hz, sub_zero]
    obtain ⟨a, ha⟩ := hdiv
    have hne : h * a ≠ 0 := ha ▸ hz
    have hdeg : a.natDegree + h.natDegree ≤ m := by
      rw [add_comm, ← natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), ← ha]
      exact (frozen_degree f).trans hm
    have hres := resultant_add_mul_left (f - frozen f) h a m h.natDegree hdeg le_rfl
    rwa [← ha, sub_add_cancel] at hres
  obtain ⟨a, ha⟩ := parameter_dvd f
  rw [hs, ha, resultant_C_mul_left]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hd) _

lemma rigid_res (f g h : Polynomial (PowerSeries k)) (m n : ℕ) (hmp : 0 < m)
    (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n) (hd : 2 ≤ h.natDegree)
    (hf : h ∣ frozen f) (hg : h ∣ g) :
    (PowerSeries.X : PowerSeries k)^2 ∣ f.resultant g m n := by
  by_cases hz : g = 0
  · rw [hz, resultant_zero_right, zero_pow hmp.ne', zero_mul]
    exact dvd_zero _
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hn
  rw [hl, resultant_add_right_deg _ _ _ _ _ le_rfl]
  apply dvd_mul_of_dvd_right
  obtain ⟨a, ha⟩ := hg
  have hne : h * a ≠ 0 := ha ▸ hz
  rw [ha, natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), resultant_mul_right _ _ _ _ hm]
  exact dvd_mul_of_dvd_left (rigid_factor f h m hm hd hf) _

lemma padded_res {R : Type} [CommRing R] {f g : R[X]} (hf : f.Monic)
    {m n : ℕ} (hm : f.natDegree = m) (hn : g.natDegree ≤ n) :
    f.resultant g m n = f.resultant g := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hn
  rw [ha, ← hm, resultant_add_right_deg _ _ _ _ _ le_rfl, hf.coeff_natDegree,
    one_pow, one_mul]

lemma first_zero {φ : PowerSeries k} (h : (PowerSeries.X : PowerSeries k)^2 ∣ φ) :
    PowerSeries.coeff 1 φ = 0 :=
  PowerSeries.X_pow_dvd_iff.mp h 1 (by decide)

/-- A simple zero of the resultant gives a common linear factor over the
    residue field. This also allows a degree drop in the second input. -/
lemma simple_root {f g : Polynomial (PowerSeries k)} {m n : ℕ}
    (hf : f.Monic) (hm : f.natDegree = m) (hn : g.natDegree ≤ n)
    (hmp : 0 < m) (hnp : 0 < n)
    (hzero : PowerSeries.constantCoeff (f.resultant g m n) = 0)
    (hone : PowerSeries.coeff 1 (f.resultant g m n) ≠ 0) :
    ∃ t : k, (f.map PowerSeries.constantCoeff).eval t = 0 ∧
      (g.map PowerSeries.constantCoeff).eval t = 0 := by
  classical
  let a := f.map PowerSeries.constantCoeff
  let b := g.map PowerSeries.constantCoeff
  have hma : a.Monic := hf.map _
  have ha : a.natDegree = m := (hf.natDegree_map _).trans hm
  have hb : b.natDegree ≤ n := natDegree_map_le.trans hn
  have hr : a.resultant b = 0 := by
    rw [← padded_res hma ha hb]
    exact (resultant_map_map _ _ _ _ _).trans hzero
  let d := gcd a b
  have hda : d ∣ a := gcd_dvd_left a b
  have hdb : d ∣ b := gcd_dvd_right a b
  have hd : 0 < d.natDegree :=
    natDegree_pos_of_not_isUnit_of_dvd_monic hma
      (mt (gcd_isUnit_iff a b).mp (resultant_eq_zero_iff.mp hr).2) hda
  have he : d.natDegree = 1 := by
    by_contra h
    let p := d.map (PowerSeries.C (R := k))
    have hpa : p ∣ frozen f := Polynomial.map_dvd _ hda
    have hpb : p ∣ frozen g := Polynomial.map_dvd _ hdb
    have hp : 2 ≤ p.natDegree := by
      rw [show p.natDegree = d.natDegree from natDegree_map_eq_of_injective
        PowerSeries.C_injective _]
      omega
    have hx := rigid_res f (frozen g) p m n hmp hm.le ((frozen_degree g).trans hn) hp hpa hpb
    have hy := rigid_res g (frozen f) p n m hnp hn ((frozen_degree f).trans hm.le) hp hpb hpa
    have hz : (PowerSeries.X : PowerSeries k)^2 ∣ (frozen f).resultant g m n := by
      rw [resultant_comm]
      exact dvd_mul_of_dvd_right hy _
    apply hone
    rw [first_res, first_zero hx, first_zero hz, add_zero]
  obtain ⟨t, ht⟩ := exists_root_of_natDegree_eq_one he
  refine ⟨t, ?_, ?_⟩
  · exact zero_dvd_iff.mp ((show d.eval t = 0 from ht) ▸ (eval_dvd (x := t) hda))
  · exact zero_dvd_iff.mp ((show d.eval t = 0 from ht) ▸ (eval_dvd (x := t) hdb))

lemma linear_coeff_ne {q : k[X]} (hq : q.natDegree = 1) : q.coeff 1 ≠ 0 := by
  rw [← hq]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))

lemma deriv_linear_ne {q : k[X]} (hq : q.natDegree = 1) (r : k) :
    q.derivative.eval r ≠ 0 := by
  have hne := linear_coeff_ne hq
  rw [eq_X_add_C_of_natDegree_le_one hq.le]
  simpa using hne

lemma simple_at_zero {q : k[X]} (hq : q.natDegree = 1) (hz : q.eval 0 = 0)
    {u z : PowerSeries k} (he : (q : PowerSeries k) = u * z)
    (hu : PowerSeries.constantCoeff u ≠ 0) :
    PowerSeries.constantCoeff z = 0 ∧ PowerSeries.coeff 1 z ≠ 0 := by
  have ha : PowerSeries.constantCoeff (u * z) = 0 := by
    rw [← he, constantCoeff_coe, coeff_zero_eq_eval_zero, hz]
  rw [map_mul] at ha
  have hb := (mul_eq_zero.mp ha).resolve_left hu
  refine ⟨hb, ?_⟩
  have hc : PowerSeries.coeff 1 (u * z) ≠ 0 := by
    rw [← he, coeff_coe]
    exact linear_coeff_ne hq
  intro he'
  apply hc
  rw [PowerSeries.coeff_one_mul, hb, he', mul_zero, zero_mul, add_zero]

/-- Once contact of order d-1 is removed, the remaining linear factor
    supplies a simple projected root, or a simple zero on the other branch. -/
lemma residual_linear {d : ℕ} (hd : 1 ≤ d) {T : k[X]} (ht : T.natDegree = d)
    {u z : PowerSeries k} (hu : PowerSeries.constantCoeff u ≠ 0)
    (h : (T : PowerSeries k) = PowerSeries.X ^ (d-1) * u * z) :
    (∃ r : k, r ≠ 0 ∧ T.eval r = 0 ∧ T.derivative.eval r ≠ 0) ∨
    (PowerSeries.constantCoeff z = 0 ∧ PowerSeries.coeff 1 z ≠ 0) := by
  have hdiv : (PowerSeries.X : PowerSeries k) ^ (d-1) ∣ (T : PowerSeries k) :=
    ⟨u*z, by rw [h, mul_assoc]⟩
  have htdiv : (X : k[X]) ^ (d-1) ∣ T := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [← coeff_coe]
    exact PowerSeries.X_pow_dvd_iff.mp hdiv i hi
  obtain ⟨q, hq⟩ := htdiv
  have hqn : q ≠ 0 := by
    intro hz
    rw [hq, hz, mul_zero, natDegree_zero] at ht
    omega
  have hqd : q.natDegree = 1 := by
    rw [hq, natDegree_mul (pow_ne_zero _ X_ne_zero) hqn, natDegree_X_pow] at ht
    omega
  have he : (q : PowerSeries k) = u * z := by
    apply mul_left_cancel₀ (pow_ne_zero (d-1) (PowerSeries.X_ne_zero (R := k)))
    rw [← mul_assoc, ← h, hq, coe_mul, coe_pow, coe_X]
  obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one hqd
  change q.eval r = 0 at hr
  by_cases h0 : r = 0
  · subst r
    exact Or.inr (simple_at_zero hqd hr he hu)
  left
  refine ⟨r, h0, ?_, ?_⟩
  · rw [hq, eval_mul, hr, mul_zero]
  · rw [hq, derivative_mul, eval_add, eval_mul, eval_mul, hr, mul_zero, zero_add,
      eval_pow, eval_X]
    exact mul_ne_zero (pow_ne_zero _ h0) (deriv_linear_ne hqd r)

lemma simple_at {f g : Polynomial (Polynomial k)} {d n : ℕ}
    (hf : f.Monic) (hm : f.natDegree = d) (hn : g.natDegree ≤ n)
    (hd : 0 < d) (hnp : 0 < n) {a : k}
    (hz : (f.resultant g d n).eval a = 0)
    (ho : (f.resultant g d n).derivative.eval a ≠ 0) :
    ∃ b : k, (f.map (evalRingHom a)).eval b = 0 ∧
      (g.map (evalRingHom a)).eval b = 0 := by
  have ht : (f.map (expandAt a)).natDegree = d := (hf.natDegree_map _).trans hm
  have hb : (g.map (expandAt a)).natDegree ≤ n := natDegree_map_le.trans hn
  have hr := resultant_map_map f g d n (expandAt a)
  have hu := simple_root (hf.map _) ht hb hd hnp
    (by rw [hr, expandAt_zero, hz]) (by rw [hr, expandAt_one]; exact ho)
  simpa only [Polynomial.map_map, expandAt_const] using hu

lemma factor_at {f : Polynomial (Polynomial k)} {d : ℕ}
    (hf : f.Monic) (hd : f.natDegree = d)
    (a b : k) (H : PowerSeries k) (hb : PowerSeries.constantCoeff H = b)
    (hroot : (f.map (expandAt a)).eval H = 0)
    (hder : (f.map (evalRingHom a)).derivative.eval b ≠ 0) :
    ∃ B : Polynomial (PowerSeries k),
      (f.map (expandAt a)) = (X - Polynomial.C H) * B ∧ B.Monic ∧
      B.natDegree = d - 1 ∧
      (f.map (evalRingHom a)) = (X - Polynomial.C b) * (B.map PowerSeries.constantCoeff) ∧
      (B.map PowerSeries.constantCoeff).eval b ≠ 0 := by
  obtain ⟨B, hB⟩ := (dvd_iff_isRoot.mpr
    (show (f.map (expandAt a)).IsRoot H from hroot))
  have hm : B.Monic :=
    (monic_X_sub_C H).of_mul_monic_left (hB ▸ hf.map _)
  have hdeg : (f.map (expandAt a)).natDegree = d := (hf.natDegree_map _).trans hd
  rw [hB, natDegree_mul (monic_X_sub_C _).ne_zero hm.ne_zero,
    natDegree_X_sub_C] at hdeg
  have hspec : (f.map (evalRingHom a)) =
      (X - Polynomial.C b) * (B.map PowerSeries.constantCoeff) := by
    rw [← expandAt_const a, ← Polynomial.map_map, hB, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hb]
  refine ⟨B, hB, hm, by omega, hspec, ?_⟩
  rw [hspec, derivative_mul] at hder
  simpa using hder

lemma projected_res {f g : Polynomial (Polynomial k)} {a : k}
    {H : PowerSeries k} {B : Polynomial (PowerSeries k)} {d n : ℕ}
    (hd : 2 ≤ d) (hn : g.natDegree ≤ n) (hb : B.natDegree = d - 1)
    (hB : f.map (expandAt a) = (X - Polynomial.C H) * B) :
    expandAt a (f.resultant g d n) =
    (g.map (expandAt a)).eval H * (B.resultant (g.map (expandAt a)) (d-1) n) := by
  have hg : (g.map (expandAt a)).natDegree ≤ n := natDegree_map_le.trans hn
  have he := resultant_mul_left (X - Polynomial.C H) B (g.map (expandAt a)) n hg
  rw [natDegree_X_sub_C, hb, show 1 + (d-1) = d by omega,
    resultant_X_sub_C_left _ _ _ hg] at he
  rw [← resultant_map_map, hB, he]

lemma shifted_simple {f g : Polynomial (Polynomial k)} {d n : ℕ}
    (hf : f.Monic) (hm : f.natDegree = d) (hn : g.natDegree ≤ n)
    (hd : 0 < d) (hnp : 0 < n) {a r : k}
    (hz : (taylor a (f.resultant g d n)).eval r = 0)
    (ho : (taylor a (f.resultant g d n)).derivative.eval r ≠ 0) :
    ∃ y : k, (f.map (evalRingHom (r+a))).eval y = 0 := by
  rw [taylor_eval] at hz
  rw [← taylor_derivative, taylor_eval] at ho
  obtain ⟨y, hy, _⟩ := simple_at hf hm hn hd hnp hz ho
  exact ⟨y, hy⟩

lemma other_branch {f g : Polynomial (Polynomial k)} {a b : k}
    {B : Polynomial (PowerSeries k)} {d n : ℕ}
    (hd : 2 ≤ d) (hn : g.natDegree ≤ n) (hnp : 0 < n)
    (hm : B.Monic) (hb : B.natDegree = d-1)
    (he : f.map (evalRingHom a) = (X - Polynomial.C b) * B.map PowerSeries.constantCoeff)
    (hB : (B.map PowerSeries.constantCoeff).eval b ≠ 0)
    (hz : PowerSeries.constantCoeff (B.resultant (g.map (expandAt a)) (d-1) n) = 0)
    (ho : PowerSeries.coeff 1 (B.resultant (g.map (expandAt a)) (d-1) n) ≠ 0) :
    ∃ y : k, y ≠ b ∧ (f.map (evalRingHom a)).eval y = 0 := by
  have hdeg : (g.map (expandAt a)).natDegree ≤ n := natDegree_map_le.trans hn
  obtain ⟨y, hy, _⟩ := simple_root hm hb hdeg (by omega) hnp hz ho
  refine ⟨y, ?_, ?_⟩
  · exact fun h => hB (h ▸ hy)
  · rw [he, eval_mul, hy, mul_zero]

theorem mate_at {f g : Polynomial (Polynomial k)} {d n : ℕ}
    (hf : f.Monic) (hm : f.natDegree = d) (hn : g.natDegree ≤ n)
    (hd : 2 ≤ d) (hnp : 0 < n) (hr : (f.resultant g d n).natDegree = d)
    (a b : k) (H : PowerSeries k) (hb : PowerSeries.constantCoeff H = b)
    (hroot : (f.map (expandAt a)).eval H = 0)
    (hder : (f.map (evalRingHom a)).derivative.eval b ≠ 0)
    (hord : ∃ J : PowerSeries k, PowerSeries.constantCoeff J ≠ 0 ∧
      (g.map (expandAt a)).eval H = PowerSeries.X^(d-1) * J) :
    ∃ x y : k, (x ≠ a ∨ y ≠ b) ∧ (f.map (evalRingHom x)).eval y = 0 := by
  obtain ⟨B, hB, hmon, hdeg, hspec, hne⟩ := factor_at hf hm a b H hb hroot hder
  obtain ⟨J, hj, hgj⟩ := hord
  have hres := projected_res hd hn hdeg hB
  rw [expandAt_apply, hgj] at hres
  have ht := (natDegree_taylor (f.resultant g d n) a).trans hr
  rcases residual_linear (by omega) ht hj hres with ⟨r, hne0, hz, ho⟩ | ⟨hz, ho⟩
  · obtain ⟨y, hy⟩ := shifted_simple hf hm hn (by omega) hnp hz ho
    exact ⟨r+a, y, Or.inl (by simpa using hne0), hy⟩
  · obtain ⟨y, hy, hy0⟩ := other_branch hd hn hnp hmon hdeg hspec hne hz ho
    exact ⟨a, y, Or.inr hy, hy0⟩

lemma embed_eval {M : Type} [CommRing M] [Algebra ℚ M] (φ : K →+* M) (f : B ℚ) :
    MvPolynomial.aeval ![φ XX,φ YY] f = φ (emb f) := by
  have h : MvPolynomial.aeval ![φ XX,φ YY] = (φ.comp emb).toRatAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    fin_cases i <;> rfl
  exact DFunLike.congr_fun h f

lemma specialize_y (a : K) (f : B K) :
    (planePoly f).map (evalRingHom a) = MvPolynomial.aeval ![Polynomial.C a, X] f := by
  have he : (aeval a : K[X] →ₐ[K] K).toRingHom = evalRingHom a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  have h : (Polynomial.mapAlgHom (aeval a : K[X] →ₐ[K] K)).comp planePoly =
      MvPolynomial.aeval ![Polynomial.C a, X] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [planePoly]
  rw [← he]
  exact DFunLike.congr_fun h f

lemma specialize_eval (a b : K) (f : B K) :
    ((planePoly f).map (evalRingHom a)).eval b = MvPolynomial.aeval ![a,b] f := by
  have he : (eval₂RingHom (algebraMap K K) a) = evalRingHom a := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp
  rw [eval_map, ← he]
  exact plane_eval a b f

lemma pf_specialize (a b : K) (f : B ℚ) :
    ((pf f).map (evalRingHom a)).eval b =
      MvPolynomial.aeval ![a,b] f - emb f := by
  rw [pf, specialize_eval, map_sub, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_C]
  rfl

lemma deriv_section (a : K) (p : B K) :
    (MvPolynomial.aeval ![Polynomial.C a, X] p).derivative =
      MvPolynomial.aeval ![Polynomial.C a, X] (MvPolynomial.pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_eq]
  | add p q ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | mul_X p i ih =>
    rw [map_mul, derivative_mul, ih, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    fin_cases i <;> simp [MvPolynomial.pderiv_X]

lemma pf_vertical {f : B ℚ} {d : ℕ} (hf : Normal f d) :
    ((pf f).map (evalRingHom XX)).derivative.eval YY ≠ 0 := by
  rw [pf, specialize_y, deriv_section, ← specialize_y, specialize_eval,
    map_sub, MvPolynomial.pderiv_C, sub_zero, MvPolynomial.pderiv_map,
    MvPolynomial.aeval_map_algebraMap]
  have he := embed_eval (RingHom.id K) (MvPolynomial.pderiv 1 f)
  exact he.symm ▸ fy_nonzero hf

section JetData
variable {f : B ℚ} {d : ℕ} {W : Submodule ℚ (B ℚ)} (s : SectionData f d W)

lemma expand_plane (p : B K) :
    ((planePoly p).map (expandAt XX)).eval (flow s.D YY) =
      MvPolynomial.aeval ![flowHom s.D XX, flowHom s.D YY] p := by
  have he : flowHom s.D XX = PowerSeries.X + PowerSeries.C XX := flow_linear s.D XX s.DX
  rw [expandAt_eval, eval_map, ← he, ← PowerSeries.algebraMap_eq]
  exact plane_eval _ _ _

lemma jet_root :
    ((pf f).map (expandAt XX)).eval (flow s.D YY) = 0 := by
  rw [pf, expand_plane, map_sub, MvPolynomial.aeval_map_algebraMap, embed_eval,
    MvPolynomial.aeval_C, PowerSeries.algebraMap_eq]
  exact sub_eq_zero.mpr (flow_horizontal s.D _ s.DF)

lemma jet_series :
    ((ps s).map (expandAt XX)).eval (flow s.D YY) =
      ∑ i, PowerSeries.C (s.c i) * flow s.D (emb (s.S i)) := by
  rw [ps, expand_plane, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.aeval_C, PowerSeries.algebraMap_eq,
    MvPolynomial.aeval_map_algebraMap, embed_eval]
  rfl

lemma jet_coeff {j : ℕ} (hj : j < d) :
    PowerSeries.coeff j (((ps s).map (expandAt XX)).eval (flow s.D YY)) =
      (if j + 1 = d then 1 else 0) / (j.factorial : K) := by
  rw [jet_series, map_sum, ← s.jet j hj, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_C_mul, flow_coeff, mul_div_assoc]

lemma jet_order (hd : 2 ≤ d) :
    ∃ J : PowerSeries K, PowerSeries.constantCoeff J ≠ 0 ∧
      ((ps s).map (expandAt XX)).eval (flow s.D YY) = PowerSeries.X^(d-1) * J := by
  have hv : (PowerSeries.X : PowerSeries K) ^ (d-1) ∣
      ((ps s).map (expandAt XX)).eval (flow s.D YY) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [jet_coeff s (by omega), ite_eq_right (by omega), zero_div]
  obtain ⟨J, hJ⟩ := hv
  refine ⟨J, ?_, hJ⟩
  have he := jet_coeff s (j := d-1) (by omega)
  have hz := PowerSeries.coeff_X_pow_mul J (d-1) 0
  rw [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hz
  rw [ite_eq_left (show d-1+1=d by omega), hJ, hz] at he
  rw [he]
  exact div_ne_zero one_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (d-1))

end JetData

end ResidueAux

open ResidueAux in
theorem residual {f : B ℚ} {d : ℕ} (hf : Normal f d) (W : Low f d)
    (s : SectionData f d W.W)
    (hr : (Polynomial.resultant (pf f) (ps s) d (d + 1)).natDegree = d) :
    ∃ p : Fin 2 → K, p ≠ ![XX,YY] ∧ MvPolynomial.aeval p f = emb f := by
  have hd : 2 ≤ d := le_trans (by decide : 2 ≤ 3) hf.1
  obtain ⟨hfm,hfd⟩ := pf_monic hf
  obtain ⟨x,y,hxy,hroot⟩ := mate_at hfm hfd (ps_bound W s) hd (Nat.succ_pos d) hr
    XX YY (flow s.D YY) (flow_at_zero _ _) (jet_root s) (pf_vertical hf) (jet_order s hd)
  refine ⟨![x,y], ?_, ?_⟩
  · intro he
    rcases hxy with hx|hy
    · exact hx (congrFun he 0)
    · exact hy (congrFun he 1)
  · rwa [pf_specialize, sub_eq_zero] at hroot

end Paired
