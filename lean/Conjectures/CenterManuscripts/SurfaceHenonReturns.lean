import Mathlib

import Conjectures.CenterManuscripts.FiniteFibreEnumeration

/-
For the polynomial automorphism in the problem we use two finite tests.
A repeat gives a period. Otherwise a first exit from a finite box gives
a growing coordinate at the ordinary or a p-adic absolute value.

To produce the escape test, write successive second coordinates as w i.
After shifting a polynomial far enough forward, replace each block of
d copies of w i by the recurrence, decreasing the number of factors.
The remaining products have different degrees by uniqueness of base d
digits. Their largest term controls the value after escape.

The algorithm only searches for finite certificates. It checks the
identities by sparse polynomial arithmetic and returns progressions
from one preperiod and one period of the resulting membership sequence.
The rational and polynomial codecs use FiniteFibreEnumeration and its
verified dependencies.
-/

namespace Henon
noncomputable section

abbrev V := AbsoluteValue ℚ ℚ
def ht (q : ℚ) := q.num.natAbs + q.den
def bounded (B : ℕ) (q : ℚ) := q.num.natAbs ≤ B*q.den ∧ q.den ∣ B.factorial
def tame (v : V) := ∀ q, v q ≤ (ht q : ℚ)

lemma abs_num (q : ℚ) : |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
  calc
    |q| = |(q.num : ℚ) / (q.den : ℚ)| := by rw [Rat.num_div_den]
    _ = _ := by rw [abs_div, abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℚ) ≤ q.den), ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

lemma abs_le (B : ℕ) (q : ℚ) : |q| ≤ (B:ℚ) ↔ q.num.natAbs ≤ B*q.den := by
  rw [abs_num, div_le_iff₀ (by exact_mod_cast q.den_pos : (0:ℚ) < q.den)]
  exact_mod_cast Iff.rfl

lemma tame_abs : tame AbsoluteValue.abs := by
  intro q
  change |q| ≤ _
  exact (abs_le _ q).mpr ((Nat.le_add_right _ _).trans
    (Nat.le_mul_of_pos_right (ht q) q.den_pos))

variable {p : ℕ} [hp : Fact p.Prime]
def pn (p : ℕ) [Fact p.Prime] : V := IsAbsoluteValue.toAbsoluteValue (padicNorm p)

lemma pn_formula (q : ℚ) :
    pn p q = padicNorm p q.num * ((p ^ multiplicity p q.den : ℕ) : ℚ) := by
  have h : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  conv => lhs; rw [← Rat.num_div_den q]
  rw [map_div₀]
  change padicNorm p q.num / padicNorm p q.den = _
  rw [padicNorm.eq_zpow_of_ne_zero h, padicValRat.of_nat, zpow_neg, zpow_natCast, div_inv_eq_mul,
    Nat.cast_pow]

lemma pn_le (p : ℕ) [Fact p.Prime] (q : ℚ) :
    pn p q ≤ ((p ^ multiplicity p q.den : ℕ) : ℚ) := by
  rw [pn_formula]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (padicNorm.of_int _)

lemma tame_pn (p : ℕ) [Fact p.Prime] : tame (pn p) := by
  intro q
  refine (pn_le p q).trans ?_
  exact_mod_cast (Nat.le_of_dvd q.den_pos (pow_multiplicity_dvd p q.den)).trans
    (Nat.le_add_left q.den q.num.natAbs)

lemma rises {B : ℕ} {x y : ℚ} (hx : bounded B x) (hy : ¬ bounded B y) :
    ∃ v : V, tame v ∧ v x ≤ v y ∧ (B:ℚ) < v y := by
  by_cases h : y.num.natAbs ≤ B * y.den
  · have hd : ¬ y.den ∣ B.factorial := fun hw => hy ⟨h,hw⟩
    rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hd
    push Not at hd
    obtain ⟨p,k,hp,hy',hb⟩ := hd
    have : Fact p.Prime := ⟨hp⟩
    have hk : k ≠ 0 := by rintro rfl; simp at hb
    have hd' : p ∣ y.den := (dvd_pow_self p hk).trans hy'
    have hn : ¬ (p:ℤ) ∣ y.num := by
      rw [Int.natCast_dvd]
      intro hm
      exact hp.ne_one (Nat.eq_one_of_dvd_one (y.reduced.gcd_eq_one ▸ Nat.dvd_gcd hm hd'))
    have he : pn p y = ((p ^ multiplicity p y.den : ℕ) : ℚ) := by
      rw [pn_formula, (padicNorm.int_eq_one_iff _).mpr hn, one_mul]
    have h1 : k ≤ multiplicity p y.den := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one y.den_ne_zero).mp hy'
    have h2 : multiplicity p x.den < k := by
      by_contra! hh
      exact hb (((Nat.pow_dvd_iff_le_multiplicity hp.ne_one x.den_ne_zero).mpr hh).trans hx.2)
    have hB : B < p^k := lt_of_not_ge fun h' => hb (Nat.dvd_factorial (pow_pos hp.pos k) h')
    refine ⟨pn p,tame_pn _,(pn_le p x).trans ?_,?_⟩
    · rw [he]
      exact_mod_cast Nat.pow_le_pow_right hp.pos (h2.le.trans h1)
    · rw [he]
      exact_mod_cast hB.trans_le (Nat.pow_le_pow_right hp.pos h1)
  · have h' := lt_of_not_ge (mt (abs_le B y).mp h)
    exact ⟨AbsoluteValue.abs,tame_abs,((abs_le B x).mpr hx.1).trans h'.le,h'⟩

lemma finite_box (B : ℕ) : {q : ℚ | bounded B q}.Finite := by
  let K := B * B.factorial
  apply Set.Finite.subset (((Set.finite_Icc (-(K:ℤ)) (K:ℤ)).prod
    (Set.finite_Iic B.factorial)).image (fun t : ℤ × ℕ => (t.1 : ℚ) / (t.2:ℚ)))
  intro q hq
  change bounded B q at hq
  have hd := Nat.le_of_dvd (Nat.factorial_pos B) hq.2
  have hu : q.num.natAbs ≤ K := hq.1.trans (Nat.mul_le_mul_left _ hd)
  exact ⟨(q.num,q.den),⟨Set.mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,hd⟩,Rat.num_div_den q⟩

end
end Henon


namespace Henon
noncomputable section
abbrev Pt := ℚ × ℚ
abbrev R := Pt → ℚ
abbrev Uni := List (ℚ × ℕ)
abbrev Bi := List (ℚ × ℕ × ℕ)
def poly (p : Uni) := (p.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum
def step (p : Uni) (c : ℚ) (x : Pt) := (x.2,(poly p).eval x.2 - c*x.1)
def ev (q : Bi) (x : Pt) := (q.map (fun t => t.1*x.1^t.2.1*x.2^t.2.2)).sum

def X0 : R := Prod.fst
def Y : R := Prod.snd
def K (a : ℚ) : R := fun _ => a

inductive Low (n : ℕ) : R → Prop
  | zero : Low n 0
  | term (a : ℚ) (i j : ℕ) (h : i+j < n) : Low n (K a * X0^i * Y^j)
  | add {f g : R} : Low n f → Low n g → Low n (f + g)

variable {d e n m : ℕ} {f g : R}
lemma Low.repr (h : Low n f) : ∃ q : Bi, (∀ t ∈ q, t.2.1 + t.2.2 < n) ∧ f = ev q := by
  induction h with
  | zero => exact ⟨[],by simp,by ext x; simp [ev]⟩
  | term a i j h =>
    exact ⟨[(a,i,j)],by simpa using h,by ext x; simp [ev,K,X0,Y]⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨l,hl,rfl⟩ := h₁
    obtain ⟨r,hr,rfl⟩ := h₂
    exact ⟨l ++ r, List.forall_mem_append.mpr ⟨hl,hr⟩,by ext x; simp [ev]⟩

lemma Low.mono (h : Low n f) (h' : n ≤ m) : Low m f := by
  induction h with
  | zero => exact .zero
  | term a i j h => exact .term _ _ _ (h.trans_le h')
  | add _ _ h₁ h₂ => exact .add h₁ h₂

lemma Low.mul (h : Low n f) (k : Low m g) (b : n+m ≤ d+1) : Low d (f*g) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ h₁ h₂ => rw [add_mul]; exact .add h₁ h₂
  | term a i j hi =>
    induction k with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ h₁ h₂ => rw [mul_add]; exact .add h₁ h₂
    | term c x y hx =>
      have eq : K (a*c) * X0^(i+x) * Y^(j+y) =
          K a * X0^i * Y^j * (K c * X0^x * Y^y) := by
        ext z
        simp only [K,Pi.mul_apply,Pi.pow_apply,pow_add]
        ring
      rw [← eq]
      exact .term _ _ _ (by omega)

lemma Low.y (a : ℚ) (d : ℕ) : Low (d+1) (K a * Y^d) := by
  simpa using Low.term (n := d+1) a 0 d (by omega)

lemma Low.const (a : ℚ) : Low 1 (K a) := by simpa using Low.y a 0

lemma Low.scale (a : ℚ) (h : Low n f) : Low n (K a * f) :=
  (Low.const a).mul h (by omega)

def Peak (n : ℕ) (f : R) := ∃ a : ℚ, a ≠ 0 ∧ Low n (f - K a * Y^n)

lemma Peak.low (h : Peak n f) : Low (n+1) f := by
  obtain ⟨a,_,ha⟩ := h
  simpa using (ha.mono (Nat.le_succ _)).add (Low.y a n)

lemma Peak.plus (h : Peak n f) (k : Low n g) : Peak n (f+g) := by
  obtain ⟨a,ha,l⟩ := h
  refine ⟨a,ha,?_⟩
  rw [add_sub_right_comm]
  exact l.add k

lemma Peak.times (h : Peak n f) (k : Peak m g) : Peak (n+m) (f*g) := by
  have kg := k.low
  obtain ⟨a,ha,l⟩ := h
  obtain ⟨b,hb,r⟩ := k
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  have eq : K (a*b) = K a * K b := rfl
  rw [eq,pow_add,show f*g - K a * K b * (Y^n * Y^m) =
    (f-K a * Y^n)*g + (K a * Y^n)*(g-K b * Y^m) by ring]
  exact (l.mul kg (by omega)).add ((Low.y _ _).mul r (by omega))

lemma Peak.const {a : ℚ} (ha : a ≠ 0) : Peak 0 (K a) :=
  ⟨a,ha,by simpa using (Low.zero (n := 0))⟩

lemma Peak.pow (h : Peak n f) (k : ℕ) : Peak (n*k) (f^k) := by
  induction k with
  | zero => rw [pow_zero,mul_zero]; exact Peak.const one_ne_zero
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.times h

lemma Peak.y : Peak 1 Y := by
  exact ⟨1,one_ne_zero,by rw [show K 1 = 1 from rfl,one_mul,pow_one,sub_self]; exact .zero⟩

lemma Peak.cert (h : Peak d f) :
    ∃ (b : ℚ) (q : Bi), (∀ t ∈ q, t.2.1 + t.2.2 < d) ∧
      ∀ z, b * f z = z.2^d + ev q z := by
  obtain ⟨a,ha,l⟩ := h
  obtain ⟨q,hq,e⟩ := (l.scale a⁻¹).repr
  refine ⟨a⁻¹,q,hq,fun z => ?_⟩
  rw [← e]
  change a⁻¹ * f z = z.2^d + a⁻¹*(f z - a*z.2^d)
  field_simp
  ring

end
end Henon


namespace Henon
noncomputable section

def mass (q : Bi) := (q.map (fun t => ht t.1)).sum
def limit (b : ℚ) (q : Bi) := 1 + ht b + mass q
def small (d : ℕ) (q : Bi) := ∀ t ∈ q, t.2.1 + t.2.2 < d

variable {v : V} {z : Pt}

lemma estimate (hv : tame v) (hx : v z.1 ≤ v z.2) (hy : 1 ≤ v z.2)
    {n : ℕ} {q : Bi} (hq : small (n+1) q) :
    v (ev q z) ≤ (mass q : ℚ) * v z.2 ^ n := by
  induction q with
  | nil => simp [ev,mass]
  | cons t l ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp hq
    have hh : v (t.1*z.1^t.2.1*z.2^t.2.2) ≤ (ht t.1 : ℚ) * v z.2^n := by
      rw [map_mul,map_mul,map_pow,map_pow,mul_assoc]
      refine mul_le_mul (hv _) ?_ (mul_nonneg (pow_nonneg (v.nonneg _) _) (pow_nonneg (v.nonneg _) _))
        (Nat.cast_nonneg _)
      calc
        _ ≤ v z.2 ^ t.2.1 * v z.2 ^ t.2.2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (v.nonneg _) hx _) (pow_nonneg (v.nonneg _) _)
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hy (Nat.le_of_lt_succ h₁)
    have ee : ev (t::l) z = t.1*z.1^t.2.1*z.2^t.2.2 + ev l z := rfl
    have mm : mass (t::l) = ht t.1 + mass l := rfl
    rw [ee,mm,Nat.cast_add,add_mul]
    exact (v.add_le _ _).trans (add_le_add hh (ih h₂))

lemma dominates (hv : tame v) (hx : v z.1 ≤ v z.2)
    {n : ℕ} {b f : ℚ} {q : Bi} (hq : small (n+1) q)
    (hy : (limit b q : ℚ) < v z.2) (he : b*f = z.2^(n+1) + ev q z) :
    v z.2^n < v f := by
  have hs : (ht b : ℚ) + mass q < v z.2 := lt_of_le_of_lt
    (by exact_mod_cast (show ht b + mass q ≤ limit b q by unfold limit; omega)) hy
  have hy' : 1 ≤ v z.2 := le_trans
    (by exact_mod_cast (show 1 ≤ limit b q by unfold limit; omega)) hy.le
  have hq' := estimate hv hx hy' hq
  have he' : z.2^(n+1) = b*f + -(ev q z) := by rw [he,add_neg_cancel_right]
  by_contra! hh
  have ht' := v.add_le (b*f) (-(ev q z))
  rw [← he',map_pow,map_mul,v.map_neg] at ht'
  have lh := ht'.trans (add_le_add (mul_le_mul (hv _) hh (v.nonneg _) (Nat.cast_nonneg _)) hq')
  rw [pow_succ',← add_mul] at lh
  exact (not_lt_of_ge lh) (mul_lt_mul_of_pos_right hs (pow_pos (by linarith only [hy']) _))

lemma excludes (hv : tame v) (hx : v z.1 ≤ v z.2)
    {n : ℕ} {b f : ℚ} {q : Bi} (hq : small n q)
    (hy : (limit b q : ℚ) < v z.2) (he : b*f = z.2^n + ev q z) : f ≠ 0 := by
  intro h
  subst f
  cases n with
  | zero =>
    cases q with
    | nil => simp [ev] at he
    | cons t l => exact Nat.not_lt_zero _ (hq t (by simp))
  | succ n =>
    have u := dominates hv hx hq hy he
    rw [map_zero] at u
    exact not_lt_of_ge (pow_nonneg (v.nonneg _) _) u

lemma increases (hv : tame v) (hx : v z.1 ≤ v z.2)
    {n : ℕ} {b f : ℚ} {q : Bi} (hn : 2 ≤ n) (hq : small n q)
    (hy : (limit b q : ℚ) < v z.2) (he : b*f = z.2^n + ev q z) : v z.2 < v f := by
  cases n with
  | zero => omega
  | succ n =>
    have hy' : 1 ≤ v z.2 := le_trans
      (by exact_mod_cast (show 1 ≤ limit b q by unfold limit; omega)) hy.le
    exact (le_self_pow₀ hy' (by omega : n ≠ 0)).trans_lt (dominates hv hx hq hy he)

end
end Henon


namespace Henon
noncomputable section

abbrev Word := Multiset ℕ
def place (d i : ℕ) (s : Word) := (s.map (fun j => if i ≤ j then d^(j-i) else 0)).sum
def word (w : ℕ → R) (s : Word) := (s.map w).prod
abbrev Red (d : ℕ) := {s : Word // ∀ i, s.count i < d}

lemma digit (d i : ℕ) (s : Word) : place d i s = s.count i + d * place d (i+1) s := by
  induction s using Multiset.induction_on with
  | empty => simp [place]
  | cons j s ih =>
    have e : (if i ≤ j then d^(j-i) else 0) =
        (if j = i then 1 else 0) + d*(if i+1 ≤ j then d^(j-(i+1)) else 0) := by
      rcases lt_trichotomy j i with h|h|h
      · simp [h.ne,show ¬i ≤ j by omega,show ¬i+1 ≤ j by omega]
      · subst j; simp
      · simp only [ite_eq_left h.le,ite_eq_right h.ne',ite_eq_left (show i+1 ≤ j by omega),zero_add]
        rw [show j-i = j-(i+1)+1 by omega,pow_succ']
    simp only [place,Multiset.map_cons,Multiset.sum_cons,Multiset.count_cons] at ih ⊢
    rw [e,ih]
    simp only [show j = i ↔ i = j from eq_comm]
    ring

lemma place_inj {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (fun s : Red d => place d 0 s.val) := by
  intro u v h
  have he (i : ℕ) (e : place d i u.val = place d i v.val) :
      u.val.count i = v.val.count i ∧ place d (i+1) u.val = place d (i+1) v.val := by
    rw [digit,digit d i v.val] at e
    have k := congrArg (fun n => n % d) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (u.property i),
      Nat.mod_eq_of_lt (v.property i)] at k
    rw [k] at e
    exact ⟨k,Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (Nat.add_left_cancel e)⟩
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro i
  apply (he i ?_).1
  induction i with
  | zero => exact h
  | succ i ih => exact (he i ih).2

def space (d : ℕ) (w : ℕ → R) :=
  Submodule.span ℚ (Set.range fun s : Red d => word w s.val)

variable {w : ℕ → R} {d : ℕ}

lemma peak_word (hw : ∀ i, Peak (d^i) (w i)) (s : Word) :
    Peak (place d 0 s) (word w s) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [place,word,Multiset.map_zero,Multiset.sum_zero,Multiset.prod_zero]
    exact Peak.const one_ne_zero
  | cons j s ih =>
    simpa [place,word] using (hw j).times ih

lemma Low.sum {ι : Type} {f : ι → R} {s : Finset ι} {n : ℕ}
    (h : ∀ i ∈ s, Low n (f i)) : Low n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma scaled (a : ℚ) (f : R) : a • f = K a * f := rfl

lemma space_peak (hd : 2 ≤ d) (hw : ∀ i, Peak (d^i) (w i))
    {f : R} (hf : f ∈ space d w) : f = 0 ∨ ∃ n, Peak n f := by
  classical
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  unfold Finsupp.sum
  rcases c.support.eq_empty_or_nonempty with h|h
  · left; rw [h,Finset.sum_empty]
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image c.support (fun s : Red d => place d 0 s.val) h
  right
  refine ⟨place d 0 a.val,?_⟩
  rw [← Finset.add_sum_erase _ _ ha]
  apply Peak.plus
  · change Peak _ (K (c a) * word w a.val)
    simpa only [zero_add] using (Peak.const (Finsupp.mem_support_iff.mp ha)).times (peak_word hw a.val)
  · apply Low.sum
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    have lt : place d 0 i.val < place d 0 a.val := lt_of_le_of_ne (hm i mem)
      (fun e => ne (place_inj hd e))
    exact ((peak_word hw i.val).low.mono lt).scale (c i)

end
end Henon


namespace Henon
noncomputable section
open Polynomial
variable (p : Uni) (c : ℚ)

def w (i : ℕ) (z : Pt) := ((step p c)^[i] z).2
def u (i : ℕ) (z : Pt) := ((step p c)^[i] z).1
lemma u_succ (i : ℕ) : u p c (i+1) = w p c i := by
  ext z
  simp [w,u,Function.iterate_succ_apply',step]

lemma rec_w (i : ℕ) : w p c (i+1) =
    K (poly p).leadingCoeff * w p c i ^ (poly p).natDegree +
    ((∑ k ∈ Finset.range (poly p).natDegree, K ((poly p).coeff k) * w p c i ^ k)
      + K (-c) * u p c i) := by
  ext z
  change ((step p c)^[i+1] z).2 = _
  rw [Function.iterate_succ_apply']
  change (poly p).eval (w p c i z) - c * u p c i z = _
  rw [eval_eq_sum_range,Finset.sum_range_succ,coeff_natDegree]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,K]
  ring

lemma peak_all (hd : 2 ≤ (poly p).natDegree) (i : ℕ) :
    Peak ((poly p).natDegree^i) (w p c i) ∧ Low ((poly p).natDegree^i+1) (u p c i) := by
  induction i with
  | zero =>
    rw [pow_zero]
    refine ⟨Peak.y,?_⟩
    change Low (1+1) X0
    simpa only [show K 1 = 1 from rfl,pow_one,pow_zero,mul_one,one_mul] using
      (Low.term (n := 1+1) 1 1 0 (by omega))
  | succ i ih =>
    let d := (poly p).natDegree
    have dp : 0 < d := by unfold d; omega
    have hi : 0 < d^i := pow_pos dp _
    have lt := (show d^i < d^i*d from by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < d from hd) hi)
    have hp : (poly p).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt dp)
    rw [pow_succ,u_succ]
    refine ⟨?_,ih.1.low.mono (Nat.succ_le_succ lt.le)⟩
    rw [rec_w]
    apply Peak.plus
    · simpa only [zero_add] using (Peak.const hp).times (ih.1.pow d)
    · apply Low.add
      · apply Low.sum
        intro j hj
        exact (((ih.1.pow j).low).mono (Nat.mul_lt_mul_of_pos_left
          (Finset.mem_range.mp hj) hi)).scale _
      · exact (ih.2.mono lt).scale _

lemma coord_peak (hd : 2 ≤ (poly p).natDegree) :
    Peak (poly p).natDegree (fun z => (step p c z).2) := by
  have h := (peak_all p c hd 1).1
  unfold w at h
  simpa only [pow_one,Function.iterate_one] using h

end
end Henon


namespace Henon
noncomputable section

lemma rep_word (a : ℕ → R) (s : Word) (k i : ℕ) :
    word a (Multiset.replicate k i + s) = a i ^ k * word a s := by
  simp [word]

variable (p : Uni) (c : ℚ)

lemma replace_block (hd : 2 ≤ (poly p).natDegree) (i : ℕ) (s : Word)
    (hi : 1 ≤ i)
    (hp : w p c (i+1) * word (w p c) s ∈ space (poly p).natDegree (w p c))
    (hm : w p c (i-1) * word (w p c) s ∈ space (poly p).natDegree (w p c))
    (hk : ∀ k < (poly p).natDegree, w p c i ^ k * word (w p c) s ∈ space (poly p).natDegree (w p c)) :
    w p c i ^ (poly p).natDegree * word (w p c) s ∈ space (poly p).natDegree (w p c) := by
  let U := space (poly p).natDegree (w p c)
  have hprev : u p c i = w p c (i-1) := by
    simpa [Nat.sub_add_cancel hi] using u_succ p c (i-1)
  have hn : (poly p).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < (poly p).natDegree))
  apply (U.smul_mem_iff hn).mp
  rw [scaled,← mul_assoc,show K (poly p).leadingCoeff * w p c i ^ (poly p).natDegree =
    w p c (i+1) - ((∑ k ∈ Finset.range (poly p).natDegree, K ((poly p).coeff k) * w p c i ^ k)
      + K (-c) * u p c i) by rw [rec_w p c i,add_sub_cancel_right]]
  rw [sub_mul,add_mul,Finset.sum_mul,hprev]
  refine U.sub_mem hp (U.add_mem (U.sum_mem ?_) ?_)
  · intro k h
    rw [mul_assoc]
    exact U.smul_mem _ (hk k (Finset.mem_range.mp h))
  · rw [mul_assoc]
    exact U.smul_mem (-c) hm

lemma reduce_all (hd : 2 ≤ (poly p).natDegree) (n : ℕ) (t : Word)
    (hcard : t.card = n) (ht : ∀ i ∈ t, n ≤ i) :
    word (w p c) t ∈ space (poly p).natDegree (w p c) := by
  let d := (poly p).natDegree
  change 2 ≤ d at hd
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    by_cases h : ∀ i, t.count i < d
    · exact Submodule.subset_span ⟨⟨t,h⟩,rfl⟩
    push Not at h
    obtain ⟨i,h⟩ := h
    have hmem : i ∈ t := Multiset.count_pos.mp (by omega)
    have hi := ht i hmem
    obtain ⟨s,hs⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp h)
    subst t
    rw [Multiset.card_add,Multiset.card_replicate] at hcard
    have reduceShorter (k j : ℕ) (hk : k < d) (hj : n ≤ j+1) :
        w p c j ^ k * word (w p c) s ∈ space d (w p c) := by
      rw [← rep_word]
      refine ih (k+s.card) (by omega) _ (by simp) ?_
      intro a ha
      rcases Multiset.mem_add.mp ha with h|h
      · have : a = j := Multiset.mem_singleton.mp (Multiset.replicate_subset_singleton _ _ h)
        omega
      · have := ht a (Multiset.mem_add.mpr (Or.inr h))
        omega
    rw [rep_word]
    apply replace_block p c hd i s (by omega)
    · simpa using reduceShorter 1 (i+1) (by omega) (by omega)
    · simpa using reduceShorter 1 (i-1) (by omega) (by omega)
    · exact fun k hk => reduceShorter k i hk (by omega)

lemma iter_mem (hd : 2 ≤ (poly p).natDegree) (q : Bi) (n : ℕ)
    (h : ∀ t ∈ q, t.2.1 + t.2.2 ≤ n) :
    (fun z => ev q ((step p c)^[n+1] z)) ∈ space (poly p).natDegree (w p c) := by
  induction q with
  | nil =>
    have e : (fun z => ev [] ((step p c)^[n+1] z)) = (0 : R) := by ext z; simp [ev]
    rw [e]; exact Submodule.zero_mem _
  | cons t l ih =>
    obtain ⟨ht,hl⟩ := List.forall_mem_cons.mp h
    have eq : (fun z => ev (t::l) ((step p c)^[n+1] z)) =
        t.1 • (u p c (n+1)^t.2.1 * w p c (n+1)^t.2.2) +
        (fun z => ev l ((step p c)^[n+1] z)) := by
      ext z; simp [ev,u,w,mul_assoc]
    rw [eq,u_succ]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (ih hl)
    let a := Multiset.replicate t.2.1 n + Multiset.replicate t.2.2 (n+1)
    have hh : ∀ i ∈ a, t.2.1 + t.2.2 ≤ i := by
      intro i hi
      rcases Multiset.mem_add.mp hi with e|e
      · exact (Multiset.mem_singleton.mp (Multiset.replicate_subset_singleton _ _ e)) ▸ ht
      · have : i = n+1 := Multiset.mem_singleton.mp (Multiset.replicate_subset_singleton _ _ e)
        omega
    simpa [a,word] using reduce_all p c hd _ a (by simp [a]) hh

end
end Henon


namespace Henon
noncomputable section

abbrev Input := Uni × ℚ × Pt × List Bi
abbrev Shape := ℕ × ℚ × Bi
abbrev Gate := (ℕ × ℕ × ℕ) × Pt × Bi × Shape × Shape
abbrev Cert := (ℕ × ℕ) × Gate
def orb (t : Input) (n : ℕ) := (step t.1 t.2.1)^[n] t.2.2.1
def hit (t : Input) (n : ℕ) := ∀ q ∈ t.2.2.2, ev q (orb t n) = 0
def body (t : Input) (k : ℕ) (q : Bi) (z : Pt) := ev q ((step t.1 t.2.1)^[k] z)
def ident (f : R) (a : Shape) (B : ℕ) :=
    limit a.2.1 a.2.2 ≤ B ∧ small a.1 a.2.2 ∧
      ∀ z : Pt, a.2.1 * f z = z.2^a.1 + ev a.2.2 z
def clears (t : Input) (r : ℕ) (g : Gate) :=
    let n := g.1.1
    let k := g.1.2.1
    let B := g.1.2.2
    let z := g.2.1
    let q := g.2.2.1
    let a := g.2.2.2.1
    let b := g.2.2.2.2
    r = n + k ∧ orb t n = z ∧ bounded B z.1 ∧ ¬ bounded B z.2 ∧ q ∈ t.2.2.2 ∧
      2 ≤ a.1 ∧ ident (fun u => (step t.1 t.2.1 u).2) a B ∧ ident (body t k q) b B
def ok (t : Input) (w : Cert) :=
    let r := w.1.1
    let m := w.1.2
    0 < m ∧ (orb t r = orb t (r+m) ∨ (∀ q ∈ t.2.2.2, ∀ z, body t r q z = 0) ∨ clears t r w.2)

lemma orb_add (t : Input) (k n : ℕ) :
    orb t (n+k) = (step t.1 t.2.1)^[k] (orb t n) := by
  rw [orb,add_comm,Function.iterate_add_apply]; rfl

lemma lasting (t : Input) (a : Shape) (B : ℕ)
    (ha : 2 ≤ a.1) (ea : ident (fun u => (step t.1 t.2.1 u).2) a B)
    (n : ℕ) (v : V) (hv : tame v) (hx : v (orb t n).1 ≤ v (orb t n).2)
    (hy : (B:ℚ) < v (orb t n).2) (j : ℕ) :
    v (orb t (n+j)).1 ≤ v (orb t (n+j)).2 ∧ (B:ℚ) < v (orb t (n+j)).2 := by
  induction j with
  | zero => exact ⟨hx,hy⟩
  | succ j ih =>
    have h := increases hv ih.1 ha ea.2.1
      ((Nat.cast_le.mpr ea.1).trans_lt ih.2) (ea.2.2 (orb t (n+j)))
    rw [← Nat.add_assoc,orb_add t 1,Function.iterate_one]
    exact ⟨h.le,ih.2.trans h⟩

lemma clears_ok {t : Input} {r : ℕ} {g : Gate} (h : clears t r g)
    (i : ℕ) (hi : r ≤ i) : ¬ hit t i := by
  rcases g with ⟨⟨n,k,B⟩,z,q,a,b⟩
  change r = n + k ∧ orb t n = z ∧ bounded B z.1 ∧ ¬ bounded B z.2 ∧ q ∈ t.2.2.2 ∧
    2 ≤ a.1 ∧ ident (fun u => (step t.1 t.2.1 u).2) a B ∧ ident (body t k q) b B at h
  obtain ⟨rfl,rfl,hx,hy,hq,ha,ea,eb⟩ := h
  obtain ⟨v,hv,h₁,h₂⟩ := rises hx hy
  let j := i - (n+k)
  obtain ⟨h₃,h₄⟩ := lasting t a B ha ea n v hv h₁ h₂ j
  have hne := excludes hv h₃ eb.2.1 ((Nat.cast_le.mpr eb.1).trans_lt h₄)
    (eb.2.2 (orb t (n+j)))
  intro bad
  have u := bad q hq
  rw [show i = n+j+k by dsimp [j]; omega,orb_add t k] at u
  exact hne u

lemma ok_period {t : Input} {w : Cert} (h : ok t w) (i : ℕ) (hi : w.1.1 ≤ i) :
    hit t i ↔ hit t (i + w.1.2) := by
  obtain ⟨_,hh|hh|hh⟩ := h
  · have eq : orb t i = orb t (i+w.1.2) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [add_right_comm,orb_add t j,orb_add t j (w.1.1+w.1.2),hh]
    rw [hit,hit,eq]
  · have each (m : ℕ) (hm : w.1.1 ≤ m) : hit t m := by
      intro q hq
      rw [show m = m - w.1.1 + w.1.1 by omega,orb_add t w.1.1]
      exact hh q hq _
    exact iff_of_true (each i hi) (each _ (by omega))
  · exact iff_of_false (clears_ok hh i hi) (clears_ok hh _ (by omega))

end
end Henon


namespace Henon
noncomputable section

lemma must_leave {t : Input} (hi : Function.Injective (orb t)) (B : ℕ)
    (hx : ht t.2.2.1.1 ≤ B) : ∃ n, bounded B (orb t n).1 ∧ ¬ bounded B (orb t n).2 := by
  by_contra! hh
  have all (n : ℕ) : bounded B (orb t n).1 ∧ bounded B (orb t n).2 := by
    suffices h : bounded B (orb t n).1 from ⟨h,hh n h⟩
    induction n with
    | zero =>
      let x := t.2.2.1.1
      change bounded B x
      change x.num.natAbs + x.den ≤ B at hx
      exact ⟨(show x.num.natAbs ≤ B by omega).trans (Nat.le_mul_of_pos_right _ x.den_pos),
        Nat.dvd_factorial x.den_pos (by omega)⟩
    | succ n ih =>
      rw [orb_add t 1,Function.iterate_one]
      exact hh n ih
  let S := {x : ℚ | bounded B x} ×ˢ {x : ℚ | bounded B x}
  have hS : S.Finite := (finite_box B).prod (finite_box B)
  let : Finite S := hS.to_subtype
  exact not_injective_infinite_finite (fun n : ℕ => (⟨orb t n,all n⟩ : S))
    (fun _ _ eq => hi (congrArg Subtype.val eq))

lemma degree_cap (s : List Bi) :
    ∃ n : ℕ, ∀ q ∈ s, ∀ a ∈ q, a.2.1 + a.2.2 ≤ n := by
  obtain ⟨n,hn⟩ := ((List.finite_toSet s.flatten).image (fun a => a.2.1 + a.2.2)).bddAbove
  exact ⟨n,fun q hq a ha => hn ⟨a,List.mem_flatten.mpr ⟨q,hq,ha⟩,rfl⟩⟩

lemma has_cert (t : Input) (hd : 2 ≤ (poly t.1).natDegree) : ∃ w, ok t w := by
  classical
  by_cases hii : Function.Injective (orb t)
  · obtain ⟨n,hn⟩ := degree_cap t.2.2.2
    by_cases hz : ∀ q ∈ t.2.2.2, ∀ z, body t (n+1) q z = 0
    · exact ⟨((n+1,1),default),Nat.zero_lt_one,Or.inr (Or.inl hz)⟩
    push Not at hz
    obtain ⟨q,hq,z,hz⟩ := hz
    have hw := space_peak hd (fun i => (peak_all t.1 t.2.1 hd i).1)
      (iter_mem t.1 t.2.1 hd q n (hn q hq))
    obtain ⟨j,hj⟩ := hw.resolve_left (fun e => hz (congrFun e z))
    obtain ⟨a,l,hl,ea⟩ := (coord_peak t.1 t.2.1 hd).cert
    obtain ⟨b,m,hm,eb⟩ := hj.cert
    let B := limit a l + limit b m + ht t.2.2.1.1
    obtain ⟨i,hx,hy⟩ := must_leave hii B (by unfold B; omega)
    let g : Gate := ((i,n+1,B),orb t i,q,((poly t.1).natDegree,a,l),(j,b,m))
    refine ⟨((i+(n+1),1),g),Nat.zero_lt_one, Or.inr (Or.inr ?_)⟩
    exact ⟨rfl,rfl,hx,hy,hq,hd,⟨show limit a l ≤ B by unfold B; omega,hl,ea⟩,
      show limit b m ≤ B by unfold B; omega,hm,eb⟩
  · unfold Function.Injective at hii
    push Not at hii
    obtain ⟨i,j,hij,hne⟩ := hii
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨((i,j-i),default),Nat.sub_pos_of_lt h,Or.inl (by change orb t i = orb t (i+(j-i)); rwa [Nat.add_sub_of_le h.le])⟩
    · exact ⟨((j,i-j),default),Nat.sub_pos_of_lt h,Or.inl (by change orb t j = orb t (j+(i-j)); rw [Nat.add_sub_of_le h.le,hij])⟩

end
end Henon


namespace Henon
noncomputable section
open Classical
def entry (r m i : ℕ) := (i,if i < r then 0 else m)
def answer (t : Input) (w : Cert) : List (ℕ × ℕ) :=
  (((List.range (w.1.1+w.1.2)).filter (fun i => decide (hit t i))).map (entry w.1.1 w.1.2))

lemma answer_ok (t : Input) (w : Cert) (h : ok t w) (n : ℕ) :
    hit t n ↔ ∃ a ∈ answer t w, ∃ j : ℕ, n = a.1 + a.2 * j := by
  let m := w.1.2
  let r := w.1.1
  have hm : 0 < m := h.1
  have hper : ∀ i ≥ r, hit t i ↔ hit t (i+m) := ok_period h
  constructor
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases e : n < r + m
      · refine ⟨entry r m n, List.mem_map.mpr ⟨n,List.mem_filter.mpr
          ⟨List.mem_range.mpr e,decide_eq_true hn⟩,rfl⟩,0,by simp [entry]⟩
      obtain ⟨a,ha,j,hj⟩ := ih (n-m) (by omega)
        ((hper (n-m) (by omega)).mpr (by rwa [Nat.sub_add_cancel (by omega)]))
      refine ⟨a,ha,j+1,?_⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      change n-m = i + (if i < r then 0 else m) * j at hj
      change n = i + (if i < r then 0 else m) * (j+1)
      by_cases hi : i < r <;> simp only [hi,ite_true,ite_false] at hj ⊢
      · simp only [zero_mul] at hj; omega
      · rw [Nat.mul_succ]; omega
  · rintro ⟨a,ha,j,rfl⟩
    obtain ⟨i,hmem,rfl⟩ := List.mem_map.mp ha
    have hi := of_decide_eq_true (List.mem_filter.mp hmem).2
    change hit t (i + (if i < r then 0 else m)*j)
    split
    · simpa using hi
    · induction j with
      | zero => simpa using hi
      | succ j ih =>
        rw [Nat.mul_succ,← Nat.add_assoc]
        exact (hper _ (by omega)).mp ih

end
end Henon


namespace Henon
noncomputable section
open Primrec HilbertRationalCodec
open FiniteFibres (rat ratP rat_raw)

abbrev PU := List (ℕ × ℕ)
abbrev QB := List (ℕ × ℕ × ℕ)
abbrev Pair := ℕ × ℕ
abbrev Sh := ℕ × ℕ × QB
abbrev Raw := PU × ℕ × Pair × List QB
abbrev RG := (ℕ × ℕ × ℕ) × Pair × QB × Sh × Sh
abbrev RC := (ℕ × ℕ) × RG

def readP (p : PU) : Uni := p.map fun t => (rat t.1,t.2)
def readQ (q : QB) : Bi := q.map fun t => (rat t.1,t.2)
def readZ (z : Pair) : Pt := (rat z.1,rat z.2)
def readS (a : Sh) : Shape := (a.1,rat a.2.1,readQ a.2.2)
def readT (x : Raw) : Input := (readP x.1,rat x.2.1,readZ x.2.2.1,x.2.2.2.map readQ)
def readG (g : RG) : Gate :=
  (g.1,readZ g.2.1,readQ g.2.2.1,readS g.2.2.2.1,readS g.2.2.2.2)
def readW (a : RC) : Cert := (a.1,readG a.2)

def codeP (p : Uni) : PU := p.map fun t => (rawCode t.1,t.2)
def codeQ (q : Bi) : QB := q.map fun t => (rawCode t.1,t.2)
def codeZ (z : Pt) : Pair := (rawCode z.1,rawCode z.2)
def codeS (a : Shape) : Sh := (a.1,rawCode a.2.1,codeQ a.2.2)
def codeT (x : Input) : Raw := (codeP x.1,rawCode x.2.1,codeZ x.2.2.1,x.2.2.2.map codeQ)
def codeG (g : Gate) : RG :=
  (g.1,codeZ g.2.1,codeQ g.2.2.1,codeS g.2.2.2.1,codeS g.2.2.2.2)
def codeW (a : Cert) : RC := (a.1,codeG a.2)

lemma decodeQ (q : Bi) : readQ (codeQ q) = q := by
  simp [readQ,codeQ,List.map_map,Function.comp_def,rat_raw]
lemma decodeT (x : Input) : readT (codeT x) = x := by
  have e : readQ ∘ codeQ = id := funext decodeQ
  simp [readT,codeT,readP,codeP,readZ,codeZ,List.map_map,e,Function.comp_def,rat_raw]
lemma decodeW (a : Cert) : readW (codeW a) = a := by
  simp [readW,codeW,readG,codeG,readZ,codeZ,readS,codeS,decodeQ,rat_raw]

lemma rpP : Primrec readP := list_map Primrec.id
  ((ratP.comp (fst.comp snd)).pair (snd.comp snd)).to₂
lemma rqP : Primrec readQ := list_map Primrec.id
  ((ratP.comp (fst.comp snd)).pair (snd.comp snd)).to₂
lemma rzP : Primrec readZ := (ratP.comp fst).pair (ratP.comp snd)
lemma rtP : Primrec readT :=
  (rpP.comp fst).pair ((ratP.comp (fst.comp snd)).pair
    ((rzP.comp (fst.comp (snd.comp snd))).pair (list_map (snd.comp (snd.comp snd)) (rqP.comp snd).to₂)))

def num (n : ℕ) := if valid n then unsigned n.unpair.1 else 0
def den (n : ℕ) := if valid n then n.unpair.2 else 1
lemma numP : Primrec num := Primrec.ite valid_computable
  (prim_unsigned.comp (fst.comp Primrec.unpair)) (const 0)
lemma denP : Primrec den := Primrec.ite valid_computable (snd.comp Primrec.unpair) (const 1)
lemma sizes (k : ℕ) : num k = (rat k).num.natAbs ∧ den k = (rat k).den := by
  by_cases h : valid k
  · obtain ⟨q,rfl⟩ := (valid_range k).mp h
    rw [num,den,rat_raw,ite_eq_left h,ite_eq_left h]
    simp [rawCode,unsigned_int]
  · simp [num,den,h,rat]
lemma htP : Primrec (fun k => ht (rat k)) :=
  (nat_add.comp numP denP).of_eq fun k => by rw [(sizes k).1,(sizes k).2]; rfl
lemma factP : Primrec Nat.factorial := by
  have h : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1
      (fun i r => (i+1)*r) n) :=
    (nat_rec (const 1) (nat_mul.comp (succ.comp (fst.comp snd)) (snd.comp snd)).to₂).comp
      Primrec.id Primrec.id
  refine h.of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ i ih => exact congrArg (fun r => (i+1)*r) ih

lemma boundedP : PrimrecRel (fun B k => bounded B (rat k)) := by
  have h : PrimrecRel (fun B k => num k ≤ B * den k ∧ B.factorial % den k = 0) :=
    ((nat_le.comp (numP.comp snd) (nat_mul.comp fst (denP.comp snd))).and
    (Primrec.eq.comp (nat_mod.comp (factP.comp fst) (denP.comp snd)) (const 0)))
  apply h.of_eq
  intro B k
  rw [(sizes k).1,(sizes k).2,bounded,Nat.dvd_iff_mod_eq_zero]

lemma massP : Primrec (fun q => mass (readQ q)) := by
  refine (list_foldr (Primrec.id (α := QB)) (const 0)
    (nat_add.comp (htP.comp (fst.comp (fst.comp snd))) (snd.comp snd)).to₂).of_eq ?_
  intro q
  induction q with
  | nil => rfl
  | cons t l ih => exact congrArg (fun n => ht (rat t.1) + n) ih

lemma limP : Primrec (fun a : Sh => limit (readS a).2.1 (readS a).2.2) :=
  nat_add.comp (nat_add.comp (const 1) (htP.comp (fst.comp snd))) (massP.comp (snd.comp snd))

lemma smallP : PrimrecRel (fun n q => small n (readQ q)) := by
  have h : PrimrecRel (fun t : ℕ × ℕ × ℕ => fun d => t.2.1 + t.2.2 < d) :=
    (nat_lt.comp (nat_add.comp (fst.comp (snd.comp fst)) (snd.comp (snd.comp fst))) snd)
  apply (h.forall_mem_list.comp₂ .right .left).of_eq
  intro n q
  simp only [small,readQ,List.forall_mem_map]

end
end Henon


namespace Henon
noncomputable section
open Primrec SystemOps
open FiniteFibres (rat frac frac_eq fracP)

abbrev Form := L × L
abbrev Env := ℕ → ℚ
def E (x : Env) (l : L) := MvPolynomial.eval x (P l)
def EP (x : Env) (f : Form) : Pt := (E x f.1,E x f.2)
def lit (k : ℕ) : L := [(frac k,[])]
def point (z : Pair) := (lit z.1,lit z.2)
def vars : Form := (FiniteFibres.clipVar 0,FiniteFibres.clipVar 1)
def power (l : L) (n : ℕ) := (mul l)^[n] one
def applyP (p : PU) (y : L) : L :=
  p.foldr (fun t s => mul (lit t.1) (power y t.2) ++ s) []
def applyQ (q : QB) (z : Form) : L :=
  q.foldr (fun t s => mul (mul (lit t.1) (power z.1 t.2.1)) (power z.2 t.2.2) ++ s) []
def advance (t : Raw) (z : Form) : Form :=
  (z.2,applyP t.1 z.2 ++ mul [((-1,0),[])] (mul (lit t.2.1) z.1))
def run (t : Raw) (n : ℕ) (z : Form) := (advance t)^[n] z
def here (t : Raw) (n : ℕ) := run t n (point t.2.2.1)

lemma litP : Primrec lit := list_cons.comp (fracP.pair (const [])) (const [])
lemma pointP : Primrec point := (litP.comp fst).pair (litP.comp snd)
lemma powerP : Primrec₂ power := (nat_iterate snd (const one)
    (mulP.comp (fst.comp fst) snd).to₂).to₂
lemma apP : Primrec₂ applyP := by
  refine (list_foldr (h := fun p : PU × L => fun r : (ℕ × ℕ) × L =>
    mul (lit r.1.1) (power p.2 r.1.2) ++ r.2) fst (const []) ?_).to₂
  exact (list_append.comp (mulP.comp (litP.comp (fst.comp (fst.comp snd)))
    (powerP.comp (snd.comp fst) (snd.comp (fst.comp snd)))) (snd.comp snd)).to₂
lemma aqP : Primrec₂ applyQ := by
  refine (list_foldr (h := fun p : QB × Form => fun r : (ℕ × ℕ × ℕ) × L =>
    mul (mul (lit r.1.1) (power p.2.1 r.1.2.1)) (power p.2.2 r.1.2.2) ++ r.2) fst (const []) ?_).to₂
  exact (list_append.comp (mulP.comp (mulP.comp (litP.comp (fst.comp (fst.comp snd)))
    (powerP.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp (fst.comp snd)))))
    (powerP.comp (snd.comp (snd.comp fst)) (snd.comp (snd.comp (fst.comp snd))))) (snd.comp snd)).to₂
lemma advanceP : Primrec₂ advance := by
  exact ((snd.comp snd).pair (list_append.comp
    (apP.comp (fst.comp fst) (snd.comp snd))
    (mulP.comp (const [((-1,0),[])]) (mulP.comp (litP.comp (fst.comp (snd.comp fst))) (fst.comp snd))))).to₂
lemma runP {U : Type} [Primcodable U] {t : U → Raw} {n : U → ℕ} {z : U → Form}
    (ht : Primrec t) (hn : Primrec n) (hz : Primrec z) :
    Primrec (fun x => run (t x) (n x) (z x)) :=
  nat_iterate hn hz (advanceP.comp (ht.comp fst) snd).to₂
lemma hereP : Primrec₂ here :=
  (runP fst snd (pointP.comp (fst.comp (snd.comp (snd.comp fst))))).to₂

variable (x : Env)
lemma elit (k : ℕ) : E x (lit k) = rat k := by rw [E,lit,constP,MvPolynomial.eval_C,frac_eq]
lemma enil : E x [] = 0 := by rw [E,SystemOps.nil,map_zero]
lemma eadd (a b : L) : E x (a ++ b) = E x a + E x b := by simp [E,app]
lemma emul (a b : L) : E x (mul a b) = E x a * E x b := by simp [E,valmul]
lemma epow (a : L) (n : ℕ) : E x (power a n) = E x a ^ n := by
  induction n with
  | zero => rw [pow_zero]; change E x one = 1; rw [E,oneP,map_one]
  | succ n ih =>
    rw [power,Function.iterate_succ_apply',emul,pow_succ',← ih]; rfl

lemma evars : EP x vars = (x 0,x 1) := by
  have h (n : ℕ) : E x (FiniteFibres.clipVar n) = x n := by
    rw [E,FiniteFibres.clipVar,SystemOps.split,constP]
    simp [val]
  exact Prod.ext (h 0) (h 1)
lemma epoint (z : Pair) : EP x (point z) = readZ z :=
  Prod.ext (elit x _) (elit x _)
lemma eP (p : PU) (y : L) : E x (applyP p y) = (poly (readP p)).eval (E x y) := by
  induction p with
  | nil => simp [applyP,enil,poly,readP]
  | cons t p ih =>
    change E x (mul (lit t.1) (power y t.2) ++ applyP p y) = _
    rw [eadd,emul,elit,epow,ih]
    simp [readP,poly]
lemma eQ (q : QB) (z : Form) : E x (applyQ q z) = ev (readQ q) (EP x z) := by
  induction q with
  | nil => exact enil _
  | cons t q ih =>
    change E x (mul (mul (lit t.1) (power z.1 t.2.1)) (power z.2 t.2.2) ++ applyQ q z) = _
    rw [eadd,emul,emul,elit,epow,epow,ih]
    rfl

lemma eAdvance (t : Raw) (z : Form) : EP x (advance t z) =
    step (readT t).1 (readT t).2.1 (EP x z) := by
  have e : E x [((-1,0),[])] = -1 := by rw [E,constP,MvPolynomial.eval_C]; norm_num [val]
  rw [EP,advance]
  simp only [eadd,eP,emul,e,elit,neg_one_mul,step,readT,EP,sub_eq_add_neg]
lemma eRun (t : Raw) (n : ℕ) (z : Form) : EP x (run t n z) =
    (step (readT t).1 (readT t).2.1)^[n] (EP x z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,Function.iterate_succ_apply',eAdvance,Function.iterate_succ_apply',← ih]; rfl
lemma eHere (t : Raw) (n : ℕ) : EP x (here t n) = orb (readT t) n := by
  rw [here,eRun,epoint]; rfl

end
end Henon


namespace Henon
noncomputable section
open Primrec SystemOps

lemma all_pairs (p : Pt → Prop) : (∀ x : Env, p (x 0,x 1)) ↔ ∀ z, p z :=
  ⟨fun h z => by simpa using h (fun i => if i = 0 then z.1 else z.2),fun h x => h _⟩

lemma equal_iff (l r : L) : P l = P r ↔ ∀ x, E x l = E x r :=
  MvPolynomial.funext_iff

variable {U : Type} [Primcodable U]
lemma pt_eq {g h : U → Form} {f k : U → Pt} (hg : Primrec g) (hh : Primrec h)
    (eg : ∀ u x, EP x (g u) = f u) (eh : ∀ u x, EP x (h u) = k u) :
    PrimrecPred (fun u => f u = k u) := by
  apply ((sameP.comp (fst.comp hg) (fst.comp hh)).and
    (sameP.comp (snd.comp hg) (snd.comp hh))).of_eq
  intro u
  have e : (∀ x, EP x (g u) = EP x (h u)) ↔ f u = k u := by simp only [eg,eh,forall_const]
  rw [← e,equal_iff,equal_iff,← forall_and]
  exact forall_congr' fun x => ⟨fun a => Prod.ext a.1 a.2,fun a =>
    ⟨congrArg Prod.fst a,congrArg Prod.snd a⟩⟩

lemma zeroP {t : U → Raw} {n : U → ℕ} {q : U → QB}
    (ht : Primrec t) (hn : Primrec n) (hq : Primrec q) :
    PrimrecPred (fun u => ev (readQ (q u)) (orb (readT (t u)) (n u)) = 0) := by
  apply (sameP.comp (aqP.comp hq (hereP.comp ht hn)) (const [])).of_eq
  intro u
  rw [equal_iff]
  simp only [eQ,eHere,enil,forall_const]

lemma zeroBodyP {t : U → Raw} {n : U → ℕ} {q : U → QB}
    (ht : Primrec t) (hn : Primrec n) (hq : Primrec q) :
    PrimrecPred (fun u => ∀ z, body (readT (t u)) (n u) (readQ (q u)) z = 0) := by
  apply (sameP.comp (aqP.comp hq (runP ht hn (const vars))) (const [])).of_eq
  intro u
  rw [equal_iff,← all_pairs (fun z => body (readT (t u)) (n u) (readQ (q u)) z = 0)]
  simp only [eQ,eRun,evars,enil,body]

lemma hitP : PrimrecRel (fun n t => hit (readT t) n) := by
  have h : PrimrecRel (fun q : QB => fun a : ℕ × Raw =>
      ev (readQ q) (orb (readT a.2) a.1) = 0) :=
    zeroP (snd.comp snd) (fst.comp snd) fst
  have l : Primrec (fun a : ℕ × Raw => a.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  apply (h.forall_mem_list.comp l Primrec.id).of_eq
  intro a
  simp only [hit,readT,List.forall_mem_map,id_eq]

lemma allZeroP {t : U → Raw} {n : U → ℕ} (ht : Primrec t) (hn : Primrec n) :
    PrimrecPred (fun u => ∀ q ∈ (readT (t u)).2.2.2, ∀ z, body (readT (t u)) (n u) q z = 0) := by
  have h : PrimrecRel (fun q : QB => fun a : U =>
      ∀ z, body (readT (t a)) (n a) (readQ q) z = 0) :=
    zeroBodyP (ht.comp snd) (hn.comp snd) fst
  apply (h.forall_mem_list.comp (snd.comp (snd.comp (snd.comp ht))) Primrec.id).of_eq
  intro a
  simp only [readT,List.forall_mem_map,id_eq]

lemma identP {f : U → R} {l : U → L} {a : U → Sh} {b : U → ℕ}
    (hl : Primrec l) (ha : Primrec a) (hb : Primrec b)
    (e : ∀ u x, E x (l u) = f u (x 0,x 1)) :
    PrimrecPred (fun u => ident (f u) (readS (a u)) (b u)) := by
  have lhsP := mulP.comp (litP.comp (fst.comp (snd.comp ha))) hl
  have rhsP := list_append.comp (powerP.comp (const vars.2) (fst.comp ha))
    (aqP.comp (snd.comp (snd.comp ha)) (const vars))
  refine (nat_le.comp (limP.comp ha) hb).and ((smallP.comp
    (fst.comp ha) (snd.comp (snd.comp ha))).and ?_)
  apply (sameP.comp lhsP rhsP).of_eq
  intro u
  rw [equal_iff]
  have ey (x : Env) : E x vars.2 = x 1 := congrArg Prod.snd (evars x)
  simp only [eadd,emul,elit,epow,eQ,evars,ey,e,readS]
  exact all_pairs (fun z => FiniteFibres.rat (a u).2.1 * f u z =
    z.2^(a u).1 + ev (readQ (a u).2.2) z)

end
end Henon


namespace Henon
noncomputable section
open Primrec SystemOps

lemma hasQ : PrimrecRel (fun a : QB => fun t : Raw => readQ a ∈ (readT t).2.2.2) := by
  have h : PrimrecRel (fun l : List Bi => fun b : Bi => b ∈ l) := by
    apply (Primrec.eq (α := Bi)).exists_mem_list.of_eq
    intro l b
    simp
  exact h.comp (snd.comp (snd.comp (snd.comp (rtP.comp snd)))) (rqP.comp fst)

lemma clearP : PrimrecRel (fun t w => clears (readT t) (readW w).1.1 (readW w).2) := by
  have ht : Primrec (fun x : Raw × RC => x.1) := fst
  have r : Primrec (fun x : Raw × RC => x.2.1.1) := fst.comp (fst.comp snd)
  have gg : Primrec (fun x : Raw × RC => x.2.2) := snd.comp snd
  have n := fst.comp (fst.comp gg)
  have k := fst.comp (snd.comp (fst.comp gg))
  have B := snd.comp (snd.comp (fst.comp gg))
  have z := fst.comp (snd.comp gg)
  have q := fst.comp (snd.comp (snd.comp gg))
  have a := fst.comp (snd.comp (snd.comp (snd.comp gg)))
  have b := snd.comp (snd.comp (snd.comp (snd.comp gg)))
  have he : PrimrecPred (fun x : Raw × RC =>
      orb (readT x.1) x.2.2.1.1 = readZ x.2.2.2.1) :=
    pt_eq (hereP.comp ht n) (pointP.comp z) (fun _ _ => eHere _ _ _) (fun _ _ => epoint _ _)
  have ha : PrimrecPred (fun x : Raw × RC =>
      ident (fun v => (step (readT x.1).1 (readT x.1).2.1 v).2)
        (readS x.2.2.2.2.2.1) x.2.2.1.2.2) := by
    apply identP (snd.comp (advanceP.comp ht (const vars))) a B
    intro u y
    have h := eAdvance y u.1 vars
    rw [evars] at h
    exact congrArg Prod.snd h
  have hb : PrimrecPred (fun x : Raw × RC =>
      ident (body (readT x.1) x.2.2.1.2.1 (readQ x.2.2.2.2.1))
        (readS x.2.2.2.2.2.2) x.2.2.1.2.2) := by
    apply identP (aqP.comp q (runP ht k (const vars))) b B
    intro u y
    rw [eQ,eRun,evars]; rfl
  exact (Primrec.eq.comp r (nat_add.comp n k)).and (he.and
    ((boundedP.comp B (fst.comp z)).and ((boundedP.comp B (snd.comp z)).not.and
      ((hasQ.comp q ht).and ((nat_le.comp (const 2) (fst.comp a)).and (ha.and hb))))))

lemma okP : PrimrecRel (fun t w => ok (readT t) (readW w)) := by
  have ht : Primrec (fun x : Raw × RC => x.1) := fst
  have r : Primrec (fun x : Raw × RC => x.2.1.1) := fst.comp (fst.comp snd)
  have m : Primrec (fun x : Raw × RC => x.2.1.2) := snd.comp (fst.comp snd)
  have cyc : PrimrecPred (fun x : Raw × RC => orb (readT x.1) x.2.1.1 =
      orb (readT x.1) (x.2.1.1+x.2.1.2)) :=
    pt_eq (hereP.comp ht r) (hereP.comp ht (nat_add.comp r m))
      (fun _ _ => eHere _ _ _) (fun _ _ => eHere _ _ _)
  exact (nat_lt.comp (const 0) m).and (cyc.or ((allZeroP ht r).or clearP))

lemma answerP : Primrec₂ (fun t w => answer (readT t) (readW w)) := by
  classical
  have r : Primrec (fun x : Raw × RC => x.2.1.1) := fst.comp (fst.comp snd)
  have m : Primrec (fun x : Raw × RC => x.2.1.2) := snd.comp (fst.comp snd)
  have l := hitP.listFilter.comp (list_range.comp (nat_add.comp r m)) fst
  have h : Primrec₂ (fun x : Raw × RC => entry x.2.1.1 x.2.1.2) :=
    (snd.pair (Primrec.ite (nat_lt.comp snd (r.comp fst)) (const 0) (m.comp fst))).to₂
  apply (list_map l h).to₂.of_eq
  intro t a
  unfold answer
  congr 1

end
end Henon


namespace Henon
noncomputable section
open Primrec

abbrev Witness := Raw × RC
def validCert (t : Input) (a : Witness) := readT a.1 = t ∧ ok (readT a.1) (readW a.2)
def emit (a : Witness) := answer (readT a.1) (readW a.2)

lemma validP : PrimrecRel validCert :=
  (Primrec.eq.comp (rtP.comp (fst.comp snd)) fst).and (okP.comp (fst.comp snd) (snd.comp snd))
lemma emitP : Primrec emit := answerP.comp fst snd

lemma finalResult :
    ∃ f : Input →. List (ℕ × ℕ), Partrec f ∧
      ∀ t : Input, 2 ≤ (poly t.1).natDegree → ∃ l ∈ f t,
      ∀ n, hit t n ↔ ∃ a ∈ l, ∃ j : ℕ, n = a.1 + a.2 * j := by
  classical
  let get := fun n => (Encodable.decode (α := Witness) n).getD default
  have cp : Primrec get := option_getD_default.comp Primrec.decode
  let test := fun t n => decide (validCert t (get n))
  have ct : Primrec₂ test := (validP.comp₂ .left (cp.comp₂ .right)).decide
  let out := fun n => emit (get n)
  have co : Primrec out := emitP.comp cp
  let f := fun t => (Nat.rfind (test t)).map out
  have cf : Partrec f := (Partrec.rfind ct.to_comp.partrec₂).map (co.comp₂ .right).to_comp
  refine ⟨f,cf,fun t hd => ?_⟩
  obtain ⟨a,ha⟩ := has_cert t hd
  let cert := (codeT t,codeW a)
  have h : test t (Encodable.encode cert) = true := by
    apply decide_eq_true
    unfold get
    rw [Encodable.encodek]
    change validCert t cert
    exact ⟨decodeT t,by change ok (readT (codeT t)) (readW (codeW a)); rwa [decodeT,decodeW]⟩
  obtain ⟨n,hn,_⟩ := Nat.rfind_min' h
  have hv : validCert t (get n) :=
    of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm
  refine ⟨_,Part.mem_map out hn,?_⟩
  rw [← hv.1]
  exact answer_ok _ _ hv.2

end
end Henon


theorem Conjectures.CenterManuscripts.SurfaceHenonReturns : (by
  classical
  exact let P := List (ℚ × ℕ); let Q := List (ℚ × ℕ × ℕ); let T := P × ℚ × (ℚ × ℚ) × List Q; let poly := fun p : P => (p.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let step := fun (p : P) (c : ℚ) (x : ℚ × ℚ) => (x.2, (poly p).eval x.2 - c*x.1); let ev := fun (q : Q) (x : ℚ × ℚ) => (q.map (fun t => t.1*x.1^t.2.1*x.2^t.2.2)).sum; ∃ F : T →. List (ℕ × ℕ), Partrec F ∧ ∀ p c x S, c ≠ 0 → 2 ≤ (poly p).natDegree → ∃ l ∈ F (p,c,x,S), ∀ n : ℕ, ((∀ q ∈ S, ev q ((step p c)^[n] x) = 0) ↔ ∃ w ∈ l, ∃ t : ℕ, n = w.1+w.2*t)) := by
  obtain ⟨f,hf,h⟩ := Henon.finalResult
  exact ⟨f,hf,fun p c x S _ hd => h (p,c,x,S) hd⟩
