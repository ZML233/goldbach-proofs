import Conjectures.Erdos.Oai14OrderTriple.Archimedean
import Conjectures.Erdos.Oai14OrderTriple.SmallPrimes
import Conjectures.Erdos.Oai14OrderTriple.Window

/-
SPDX-License-Identifier: Apache-2.0
A quadratic subfield detected by a rational expression in a marked direction.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
def code (t : K) : K :=
  let f := -1-2*t
  let z := t^2+t+1
  f*(f^2-z)*(f^2-3*z)/z^3

def value (c : Option ℚ) (t : K) : K :=
  match c with
  | none => code t
  | some p => p*(-3*code t^2-4)/code t

lemma value_map (c : Option ℚ) (σ : K →+* L) (t : K) : σ (value c t) = value c (σ t) := by
  cases c <;> norm_num [value,code,map_ofNat]

def Found (t : K) : Prop :=
  ∃ (c : Option ℚ) (d : ℚ), ¬ IsSquare d ∧ value c t ^ 2 = d

lemma Found.map (σ : K →+* L) (h : Found t) : Found (σ t) := by
  obtain ⟨c,d,hd,he⟩ := h
  exact ⟨c,d,hd,by rw [← value_map,← map_pow,he,map_ratCast]⟩

lemma Found.of_map (σ : K →+* L) (h : Found (σ t)) : Found t := by
  obtain ⟨c,d,hd,he⟩ := h
  exact ⟨c,d,hd,σ.injective (by rw [map_pow,value_map,map_ratCast,he])⟩

lemma found {d : ℚ} (h : code t ^ 2 = d) (hn : ∀ r : ℚ, code t ≠ r) : Found t := by
  refine ⟨none,d,?_,h⟩
  rintro ⟨q,hq⟩
  rw [hq,Rat.cast_mul,← sq] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact hn q e
  exact hn (-q) (by rw [Rat.cast_neg,e])

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
Recover an even function of the cubic branch from its projective mark.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
omit [CharZero K] in
private lemma factor (a b : K) :
    a^6-b^6 = (a-b)*(a+b)*((a+b)^2-a*b)*((a+b)^2-3*(a*b)) := by ring

lemma identify (hw : Shape.hex.Root w) (hu : u ≠ 0)
    (ht : w-w^2*u=t*(1-u)) :
    (w-w^2)^2 = -3 ∧ (u^3)^2-1 = (w-w^2)*code t*u^3 := by
  change w^2+((1:ℕ):K)*w+1=0 at hw
  rw [Nat.cast_one,one_mul] at hw
  have hr : (w-w^2)^2 = -3 := by linear_combination (w^2-3*w+3)*hw
  refine ⟨hr,?_⟩
  let a := w-t
  let b := w^2-t
  have ha : a = u*b := by unfold a b; linear_combination ht
  have hb : b ≠ 0 := by
    intro e
    have h : a = 0 := by rw [ha,e,mul_zero]
    have he : w-w^2 = 0 := by rw [show w-w^2=a-b by unfold a b; ring,h,e,sub_zero]
    rw [he] at hr
    norm_num at hr
  have hz : t^2+t+1 = a*b := by unfold a b; linear_combination (1-w+t)*hw
  have hf : -1-2*t = a+b := by unfold a b; linear_combination -hw
  dsimp only [code]
  rw [hz,hf,show w-w^2=a-b by unfold a b; ring]
  rw [← mul_div_assoc,← mul_assoc,← mul_assoc,← factor]
  rw [ha]
  field_simp

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
The D cover forces a negative rational square class.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
lemma d_signal (hXY : 0 < X*Y) (hne : X ≠ Y) (hx : x^2 = X) (hy : y^2 = Y)
    (hv : v*(x-y)=x+y) (hρ : ρ^2 = -3) (he : v^2-1=ρ*code t*v) :
    Found t := by
  have ht : 4*x*y = ρ*code t*((X:K)-Y) := by
    have h : (v^2-1)*(x-y)^2 = 4*x*y := by
      rw [sub_mul,← mul_pow,hv]; ring
    rw [← h,he,← hx,← hy,sq_sub_sq,show (x-y)^2=(x-y)*(x-y) by ring]
    linear_combination ρ*code t*(x-y)*hv
  have hh := congrArg (fun z : K => z^2) ht
  simp only [mul_pow,hx,hy,hρ] at hh
  refine found (d:=4^2*(X:ℚ)*Y/(-3*((X:ℚ)-Y)^2)) ?_
    (fun q h => avoid_D hXY hx hy hv _ hρ q (h ▸ he))
  have hd : (X:K)-Y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  push_cast
  rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hd))]
  linear_combination -hh

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
The fourth-root cover detects either sqrt 3 or a root of a negative rational.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
omit [CharZero K] in
private lemma fourth (hi : i^2 = -1) (v : K) :
    (v-i)^4 = (v^2-1)^2-4*v^2-4*i*v*(v^2-1) := by
  linear_combination (i^2-4*i*v+6*v^2-1)*hi

lemma x_signal (hXY : X ≠ Y) (hx : x^4 = X) (hy : y^4 = Y)
    (hi : i^2 = -1) (hv : v*(x-y) = i*(x+y))
    (hv0 : v ≠ 0) (hρ : ρ^2 = -3) (he : v^2-1=ρ*code t*v) : Found t := by
  have ht : (v-i)*x = (v+i)*y := by linear_combination hv
  have h := congrArg (fun z : K => z^4) ht
  have hp := fourth (show (-i)^2 = -1 by rw [neg_sq,hi]) v
  rw [sub_neg_eq_add] at hp
  simp only [mul_pow,hx,hy] at h
  rw [fourth hi v,hp,he,mul_pow,mul_pow,hρ] at h
  have hu : ((X:K)-Y)*(-3*code t^2-4) = i*ρ*(4*code t*((X:K)+Y)) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hv0)
    linear_combination h
  have hn (q : ℚ) : code t ≠ q := fun e =>
    avoid_X hXY hx hy hi hv hv0 _ hρ q (e ▸ he)
  have hz : code t ≠ 0 := by simpa using hn 0
  by_cases hm : (X:K)+Y = 0
  · rw [hm,mul_zero,mul_zero] at hu
    have hn' : (X:K)-Y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hXY)
    have hh := (mul_eq_zero.mp hu).resolve_left hn'
    apply found (d:=-4/3) _ hn
    push_cast
    linear_combination -hh / 3
  refine ⟨some (((X:ℚ)-Y)/(4*((X:ℚ)+Y))),3,?_,?_⟩
  · exact fun hs => (irrational_sqrt_natCast_iff.mp Nat.prime_three.irrational_sqrt)
      (Rat.isSquare_natCast_iff.mp (by simpa using hs))
  have hh : value (some (((X:ℚ)-Y)/(4*((X:ℚ)+Y)))) t = i*ρ := by
    rw [value]; push_cast
    field_simp
    linear_combination hu
  rw [hh,mul_pow,hi,hρ]
  norm_num

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
Detecting the quadratic quotient from either cover after the cubic substitution.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
def slope (w u : K) := (w-w^2*u)/(1-u)

lemma key (hw : Shape.hex.Root w) (hu : u^3 ≠ 0) (h : Avoid (u^3)) :
    (w-w^2)^2 = -3 ∧ (u^3)^2-1=(w-w^2)*code (slope w u)*u^3 :=
  identify hw (by rintro rfl; simp at hu)
    (by rw [slope,div_mul_cancel₀ _ (avoid_mark hw h).1])

lemma d (hw : Shape.hex.Root w) (hXY : 0 < X*Y) (hne : X ≠ Y)
    (hx : x^2 = X) (hy : y^2 = Y) (hv : u^3*(x-y)=x+y) :
    Nonrational w u ∧ Found (slope w u) := by
  have ha := avoid_D hXY hx hy hv
  have hu : u^3 ≠ 0 := by
    intro he
    rw [he,zero_mul] at hv
    have e : x = -y := eq_neg_of_add_eq_zero_left hv.symm
    apply hne
    apply Int.cast_injective (α:=K)
    rw [← hx,← hy,e,neg_sq]
  obtain ⟨h₁,h₂⟩ := key hw hu ha
  exact ⟨avoid_mark hw ha,d_signal hXY hne hx hy hv h₁ h₂⟩

lemma fourth_mark (hw : Shape.hex.Root w) (hXY : X ≠ Y)
    (hx : x^4 = X) (hy : y^4 = Y) (hi : i^2 = -1)
    (hv : u^3*(x-y)=i*(x+y)) (hu : u^3 ≠ 0) :
    Nonrational w u ∧ Found (slope w u) := by
  have ha := avoid_X hXY hx hy hi hv hu
  obtain ⟨h₁,h₂⟩ := key hw hu ha
  exact ⟨avoid_mark hw ha,x_signal hXY hx hy hi hv hu h₁ h₂⟩

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
Data retained in the realization field of a marked row.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
structure Witness (y : Fin 2 → K) : Prop where
  cube : ∃ w : K, Shape.hex.Root w
  two : ∃ a : K, a^2 = 2
  sign : Found (y 1 / y 0)

omit [CharZero K] in
open Shape in
lemma witness (hw : Shape.hex.Root w) (ht : ∃ a : K, a^2 = 2)
    (hh : Found (slope w u)) : Witness (Shape.hex.row w u) := by
    have he : -w - hex.e = w^2 := by
      rw [Root] at hw
      simp [e] at *
      linear_combination -hw
    refine ⟨⟨w,hw⟩,ht,?_⟩
    change Found ((w-(-w-Shape.hex.e)*u)/(1-u))
    rw [he]
    exact hh

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
Summing the local targets and obtaining the two arithmetic estimates.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

def dTerm (j : Bool) (n : ℕ) (p : Nat.Primes) :=
  rateD j*n.factorization p.val - lossD j*cost n p

def dEven (a b : ℕ) : ℝ :=
  if 2 ∣ a then 4/13 else if 2 ∣ b then twoSave true else twoSave false

def dTarget (a b c : ℕ) (p : Nat.Primes) : ℝ :=
  dTerm true b p + dTerm false c p +
  (if p.val = 2 then dEven a b else 0) - (if p.val = 3 then 7/78 else 0)

def xEven (t : ℕ) : ℝ := if 2 ∣ t then 3*0.10729-1/6 else 7/24

def xTarget (t u v : ℕ) (p : Nat.Primes) :=
  0.10729*t.factorization p.val - 0.00720*cost t p - (cost u p + cost v p)/24 -
  (if p.val = 2 then xEven t else 0) - (if p.val = 3 then 5/36 else 0)

theorem sum_dTerm (j : Bool) (n : ℕ) :
    HasPrimeSum (dTerm j n) (rateD j*log n - lossD j*mass n) :=
  ((HasPrimeSum.factorization n).const_mul _).sub ((prime_mass n).const_mul _)

theorem sum_d (a b c : ℕ) : HasPrimeSum (dTarget a b c)
    (rateD true*log b - lossD true*mass b + (rateD false*log c - lossD false*mass c)
      + dEven a b * log 2 - 7/78*log 3) := by
  refine ((((sum_dTerm true b).add (sum_dTerm false c)).add
    (HasPrimeSum.two.const_mul _)).sub (HasPrimeSum.three.const_mul _)).congr ?_
  intro p
  simp [dTarget,mul_ite]

theorem sum_x (t u v : ℕ) : HasPrimeSum (xTarget t u v)
    (0.10729*log t - 0.00720*mass t - (mass u + mass v)/24 -
      xEven t*log 2 - 5/36*log 3) := by
  have h := ((HasPrimeSum.factorization t).const_mul 0.10729).sub ((prime_mass t).const_mul 0.00720)
  refine (((h.sub (((prime_mass u).add (prime_mass v)).div_const 24)).sub
    (HasPrimeSum.two.const_mul _)).sub (HasPrimeSum.three.const_mul _)).congr ?_
  intro p
  simp [xTarget,mul_ite]

def dMaster (a b c : ℕ) : Prop :=
  primeSum (dTarget a b c) ≤ logHt a b c / 6 + 0.277 + log 3 / 4 + phiD

def xMaster (t u v : ℕ) : Prop :=
  primeSum (xTarget t u v) ≤ logHt t u v / 12 +
    (if u+v=t then 0.368 else 0.3652) + log 3 / 4 + phiX

theorem xBound_of_master {t u v : ℕ} (h : xMaster t u v) : xBound t u v := by
  unfold xMaster at h
  rw [(sum_x t u v).eq] at h
  unfold xBound
  unfold xEven at h
  unfold saving
  split_ifs at * <;> linarith only [h,phiX_lt,log_two_lt_d9,log_three_lt_d9]

theorem dBound_of_master {a b c : ℕ} (e : a+b=c)
    (h : dMaster a b c) (h' : dMaster a c b) : dBound a b c := by
  unfold dMaster logHt at h h'
  rw [(sum_d a b c).eq, show max a (max b c) = c by omega] at h
  rw [(sum_d a c b).eq, show max a (max c b) = c by omega] at h'
  simp only [rateD,lossD,dEven,twoSave,Bool.false_eq_true,↓reduceIte] at h h'
  unfold dBound
  by_cases ha : 2 ∣ a
  · simp only [ha,↓reduceIte] at h h' ⊢
    linarith only [h,h',phiD_lt,log_two_gt_d9,log_three_lt_d9]
  have hb : (2 ∣ b) ↔ ¬2 ∣ c := by omega
  simp only [hb,ha,↓reduceIte] at h h' ⊢
  split_ifs at * <;> linarith only [h,h',phiD_lt,log_two_gt_d9,log_three_lt_d9]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Definitions for the height comparison and its two applications.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic

def Cover.fee : Cover → ℝ
  | .D => phiD
  | .X => phiX

def termInfinity (a b : ℂ) := log (‖a‖^(2/3:ℝ)+‖b‖^(2/3:ℝ))/2

variable {p : ℕ} [Fact p.Prime]

def Net (k : Cover) (w u : PadicAlgCl p) (g : ℝ) : Prop :=
  ∃ (F : Spectral.Flag) (c d r : ℝ),
    0 ≤ c ∧ d ≤ c ∧ F.pivot (Shape.hex.row w u) ≠ 0 ∧
    JBound (F.slope (Shape.hex.row w u)) c d ∧
    Offer (Shape.hex.penalty F) c d k p r ∧
    g ≤ r + Shape.hex.corr w u / log p

lemma Net.mono {k : Cover} {w u : PadicAlgCl p} {g g' : ℝ}
    (h : Net k w u g) (hle : g' ≤ g) : Net k w u g' := by
  obtain ⟨F,c,d,r,hc,hd,hp,hj,ho,hr⟩ := h
  exact ⟨F,c,d,r,hc,hd,hp,hj,ho,hle.trans hr⟩

def Local (k : Cover) (w a b : PadicAlgCl p) (g : ℝ) : Prop :=
  ∀ u : PadicAlgCl p, u^3 = a/b →
    Net k w u (g - min (padVal a) (padVal b) / 3)

lemma Local.mono {k : Cover} {w a b : PadicAlgCl p} {g g' : ℝ}
    (h : Local k w a b g) (hle : g' ≤ g) : Local k w a b g' :=
  fun u hu => (h u hu).mono (sub_le_sub hle le_rfl)

/-- The specialization of the spectral height inequality to the six flags,
summed over a finite collection of marks. -/
def Comparison (k : Cover) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (w : Qbar) (a b : ι → Qbar) (H : ℝ) (g : Nat.Primes → ℝ),
    Shape.hex.Root w →
    (∀ j, a j ≠ 0 ∧ b j ≠ 0) →
    (∀ j u, u^3 = a j/b j → Nonrational w u ∧ Quadratic.Found (Quadratic.slope w u)) →
    g.HasFiniteSupport →
    (∀ σ : Qbar →+* ℂ, ∑ j, termInfinity (σ (a j)) (σ (b j)) ≤ Fintype.card ι * H) →
    (∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ, (∀ j, Local k (σ w) (σ (a j)) (σ (b j)) (d j)) ∧
        Fintype.card ι * g p ≤ ∑ j, d j) →
    primeSum g ≤ H + log 3/4 + k.fee

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Homogeneous fibres of the two covers over the rational primitive sum.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

variable {t u v : ℕ} {X Y : ℤ}

/-- X and Y are signed lifts of the unmeasured terms in the X cover.
The ratio of their roots is taken in the direction y/x. -/
structure Signed (t u v : ℕ) (X Y : ℤ) : Prop where
  sum : PrimitiveSum t u v
  left : X.natAbs = v
  right : Y.natAbs = u
  diff : X-Y = t

theorem signed (h : PrimitiveSum t u v) : ∃ X Y : ℤ, Signed t u v X Y := by
  rcases h.eqn with e|e|e
  · exact ⟨v,-(u:ℤ),h,by omega,by omega,by omega⟩
  · exact ⟨-(v:ℤ),-(u:ℤ),h,by omega,by omega,by omega⟩
  · exact ⟨v,u,h,by omega,by omega,by omega⟩

namespace Signed

variable (h : Signed t u v X Y)
include h

lemma ne : X ≠ Y := by have := h.diff; have := h.sum.a_pos; omega
lemma left_ne : X ≠ 0 := by have := h.left; have := h.sum.c_pos; omega
lemma right_ne : Y ≠ 0 := by have := h.right; have := h.sum.b_pos; omega

lemma same_sign (ht : 6*t ≤ max u v) : 0 < X*Y := by
  have h₁ := h.left
  have h₂ := h.right
  have h₃ := h.diff
  have h₄ := h.sum.b_pos
  have h₅ := h.sum.c_pos
  rcases lt_or_gt_of_ne h.left_ne with hx|hx
  · exact mul_pos_of_neg_of_neg hx (by omega)
  · exact mul_pos hx (by omega)

lemma norm_left {x : ℂ} {n : ℕ} (hx : x^n = X) : ‖x‖^n = v := by
  rw [← norm_pow,hx,Complex.norm_intCast,← h.left]
  rw [← Int.cast_abs,← Int.natCast_natAbs, Int.cast_natCast]

lemma norm_right {y : ℂ} {n : ℕ} (hy : y^n = Y) : ‖y‖^n = u := by
  rw [← norm_pow,hy,Complex.norm_intCast,← h.right]
  rw [← Int.cast_abs,← Int.natCast_natAbs, Int.cast_natCast]

lemma norm_diff {x y : ℂ} {n : ℕ} (hx : x^n = X) (hy : y^n = Y) :
    ‖x^n-y^n‖ = t := by
  rw [hx,hy,← Int.cast_sub,h.diff,Complex.norm_intCast]
  simp

lemma branch_ne {K : Type*} [Field K] [CharZero K] {x y : K} {n : ℕ} (hn : Even n)
    (hx : x^n = X) (hy : y^n = Y) : x+y ≠ 0 ∧ x-y ≠ 0 := by
  have hc : (X:K) ≠ Y := Int.cast_injective.ne h.ne
  constructor
  · intro he
    rw [eq_neg_of_add_eq_zero_left he,hn.neg_pow,hy] at hx
    exact hc hx.symm
  · intro he
    rw [sub_eq_zero.mp he,hy] at hx
    exact hc hx.symm

lemma archD {x y : ℂ} (ht : 6*t ≤ max u v) (hx : x^2 = X) (hy : y^2 = Y) :
    termInfinity (x+y) (x-y) ≤ logHt t u v / 6 + 0.277 := by
  have hpos := h.sum.a_pos
  have hm : 0 < (max t (max u v) : ℕ) := by omega
  have hs := h.sum.eqn
  have he : v+u+t = 2*max t (max u v) := by omega
  have he' : (v:ℝ)+u+t = 2*(max t (max u v) : ℕ) := by exact_mod_cast he
  refine (arch_D (by exact_mod_cast hm) (h.norm_diff hx hy) ?_ ?_).le
  · rw [h.norm_left hx,h.norm_right hy]
    linarith only [he']
  exact_mod_cast (show 6*t ≤ max t (max u v) by omega)

lemma archX {x y i : ℂ} (huv : u ≤ v) (hi : i^2 = -1) (hx : x^4 = X) (hy : y^4 = Y) :
    (branch x y + branch x (i*y))/2 ≤ logHt t u v / 12 +
      (if u+v=t then 0.368 else 0.3652) := by
  have h₁ := h.norm_left hx
  have h₂ := h.norm_right hy
  have h₃ := h.norm_diff hx hy
  have hpos := h.sum.a_pos
  have hv := h.sum.c_pos
  have hs := h.sum.eqn
  unfold logHt
  split
  next he =>
    rw [show max t (max u v) = t by omega]
    exact (arch_X_largest hi (by positivity) h₃ (by rw [h₁,h₂,← Nat.cast_add,add_comm,he])).le
  next he =>
    rw [show max t (max u v) = v by omega]
    exact (arch_X_other hi (by positivity)
      (by rw [h₃,h₂,← Nat.cast_add,show t+u=v by omega]) h₁).le

end Signed

lemma square_root {K : Type*} [Field K] {i : K} (hi : Shape.square.Root i) : i^2 = -1 := by
  simp [Shape.Root,Shape.e] at hi
  exact eq_neg_of_add_eq_zero_left hi

lemma rot_map {K : Type*} [Field K] (σ : Qbar →+* K) (i y : Qbar) (j : Fin 4) :
    σ (rot i y j) = rot (σ i) (σ y) j := by
  fin_cases j <;> simp [rot]

lemma term_I (x y : ℂ) {i : ℂ} (hi : i^2 = -1) :
    termInfinity (i*(x+y)) (x-y) = branch x y := by
  have hnorm : ‖i‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [← norm_pow, hi, norm_neg, norm_one,one_pow])
  rw [termInfinity,norm_mul,hnorm,one_mul]
  rfl

lemma branch_sum (x y : ℂ) {i : ℂ} (hi : i^2 = -1) :
    (∑ j, termInfinity (i*(x+rot i y j)) (x-rot i y j)) =
      4*((branch x y + branch x (i*y))/2) := by
  simp_rw [term_I _ _ hi]
  simp [Fin.sum_univ_four,rot,branch,Y_neg]
  ring

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Application of the two height comparisons to the homogeneous fibres.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

def DLocal : Prop :=
  ∀ {t u v : ℕ} {X Y : ℤ}, Signed t u v X Y →
    Full 3 t → Full 3 u → Full 3 v →
    ∀ (p : Nat.Primes) {w x y : PadicAlgCl p.val},
      Shape.hex.Root w → x^2 = X → y^2 = Y →
      Local .D w (x+y) (x-y) (dTarget t u v p)

def XLocal : Prop :=
  ∀ {t u v : ℕ} {X Y : ℤ}, Signed t u v X Y →
    Full 3 t → Full 3 u → Full 3 v →
    ∀ (p : Nat.Primes) {w i x y : PadicAlgCl p.val},
      Shape.hex.Root w → i^2 = -1 → x^4 = X → y^4 = Y →
      ∃ d : Fin 4 → ℝ, (∀ j, Local .X w (i*(x+rot i y j)) (x-rot i y j) (d j)) ∧
        4 * xTarget t u v p ≤ ∑ j, d j

variable {t u v : ℕ}

theorem d_master (hg : Comparison .D) (hl : DLocal) (h : PrimitiveSum t u v)
    (ft : Full 3 t) (fu : Full 3 u) (fv : Full 3 v) (ht : 6*t ≤ max u v) :
    dMaster t u v := by
  obtain ⟨X,Y,hs⟩ := signed h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  have hn := hs.branch_ne (by decide) hx hy
  refine hg w (fun _ : Unit => x+y) (fun _ => x-y) _ _ hw (fun _ => hn) ?_
    (sum_d t u v).fin ?_ ?_
  · intro _ z hz
    exact Quadratic.d hw (hs.same_sign ht) hs.ne hx hy ((eq_div_iff hn.2).mp hz)
  · intro σ
    simp only [map_add,map_sub,Fintype.sum_unique,Fintype.card_unit,Nat.cast_one,one_mul]
    exact hs.archD ht (x := σ x) (y := σ y)
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
  · intro p σ
    refine ⟨fun _ => dTarget t u v p,fun _ => ?_,by simp⟩
    rw [map_add,map_sub]
    exact hl hs ft fu fv p (hw.map σ)
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])

theorem d_estimate (hg : Comparison .D) (hl : DLocal) : DEstimate := by
  intro a b c h fa fb fc e ha
  exact dBound_of_master e (d_master hg hl h fa fb fc (by omega))
    (d_master hg hl h.acb fa fc fb (by omega))

theorem x_master (hg : Comparison .X) (hl : XLocal) (h : PrimitiveSum t u v)
    (ft : Full 3 t) (fu : Full 3 u) (fv : Full 3 v) (huv : u ≤ v) :
    xMaster t u v := by
  obtain ⟨X,Y,hs⟩ := signed h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 4 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 4 by decide)
  obtain ⟨i,hi⟩ := Shape.square.exists_root Qbar
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  have hy' (j) : rot i y j ^ 4 = Y := (rot_pow i y hi j).trans hy
  have hn (j) := hs.branch_ne (by decide) hx (hy' j)
  have ha (j) : i*(x+rot i y j) ≠ 0 := mul_ne_zero hi.ne_zero (hn j).1
  refine hg w (fun j => i*(x+rot i y j)) (fun j => x-rot i y j) _ _ hw
    (fun j => ⟨ha j,(hn j).2⟩) ?_ (sum_x t u v).fin ?_ ?_
  · intro j z hz
    have hnz : z^3 ≠ 0 := hz.symm ▸ div_ne_zero (ha j) (hn j).2
    exact Quadratic.fourth_mark hw hs.ne hx (hy' j) (square_root hi)
      ((eq_div_iff (hn j).2).mp hz) hnz
  · intro σ
    simp only [map_mul,map_add,map_sub,rot_map,Fintype.card_fin,Nat.cast_ofNat]
    rw [branch_sum _ _ (square_root (hi.map σ))]
    exact mul_le_mul_of_nonneg_left (hs.archX huv (square_root (hi.map σ))
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])) (by norm_num)
  · intro p σ
    simp only [map_mul,map_add,map_sub,rot_map,Fintype.card_fin,Nat.cast_ofNat]
    exact hl hs ft fu fv p (hw.map σ) (square_root (hi.map σ))
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])

theorem x_estimate (hg : Comparison .X) (hl : XLocal) : XEstimate := by
  intro t u v h ft fu fv
  rcases le_total u v with huv | hvu
  · exact xBound_of_master (x_master hg hl h ft fu fv huv)
  · have he := xBound_of_master (x_master hg hl h.acb ft fv fu hvu)
    rw [xBound,logHt,max_comm v u,add_comm v u,add_comm (mass v)] at he
    exact he

theorem of_comparisons (hgD : Comparison .D) (hgX : Comparison .X)
    (hd : DLocal) (hx : XLocal) {a b c : ℕ} (h : PrimitiveSum a b c)
    (e : a+b=c) (fa : Full 3 a) (fb : Full 3 b) (fc : Full 3 c) :
    c^4362877 < (2^42 : ℕ)^4362877 * (base (a*b*c))^17550000 :=
  of_estimates (x_estimate hgX hx) (d_estimate hgD hd) h e fa fb fc

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (Cyclic/Inactive), licensed under Apache-2.0.
Zero-weight charts for the paired tests.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {s : Shape} {w z : PadicAlgCl p} {t D g : ℝ}

private theorem wronskian (hw : s.Root w)
    (hz : JExact z t (t - D))
    (hg : g ≤ -s.vd p) (hg' : g ≤ s.vd p - D + |t|)
    (j : Jet p) :
    VBound p (s.row w z 0 * j.D (s.row w z 1) -
      s.row w z 1 * j.D (s.row w z 0)) (2 * min 0 t + g) := by
  rw [row_zero, row_one]
  have hn := s.vd_nonneg p
  have hmin := min_le_left 0 t
  have hmin' := min_le_right 0 t
  have hwlock : j.Proxy w 0 (-s.vd p) :=
    ⟨hw.jet.bound.der_val, by rw [sub_zero]; exact hw.jet.der j⟩
  have hvlock : j.Proxy (s.vel w) 0 (-s.vd p) :=
    ⟨hw.jet_vel.der_val, by rw [sub_zero]; exact hw.jet_vel.der j⟩
  have hz' := j.proxy hz.val.bound
  have hx := (Jet.Proxy.one.mono hmin).sub (hz'.mono hmin')
  have hy := (hwlock.mono (show -s.vd p + min 0 t ≤ _ by linarith)).add
    (hvlock.mul (hz'.mono hmin'))
  have herr := (hx.val.coe.mul hy.err).sub_min (hy.val.coe.mul hx.err)
  have hmain := hw.val_det.coe.bound.mul (hz.der j)
  apply ((herr.mono (show 2 * min 0 t + g ≤ _ from le_min (by linarith) (by linarith))).add
    (hmain.mono ?_)).congr
  · simp only [det, PadicComplex.coe_eq, map_sub, map_add, map_mul, map_one]
    ring
  · rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hg'
      linarith
    · rw [abs_of_nonpos h] at hg'
      linarith

private theorem row_depth (hw : s.Root w) (hz : VExact p z t) :
    ∃ b : ℝ, min 0 t ≤ b ∧ b - min 0 t ≤ s.vd p ∧
      VBound p (s.row w z 0) b ∧ VBound p (s.row w z 1) b ∧
      (VExact p (s.row w z 0) b ∨ VExact p (s.row w z 1) b) := by
  rw [row_zero, row_one]
  have hw' := hw.jet.val.bound
  have hv := hw.jet_vel.val
  have h₀ := VExact.one.bound.sub_min hz.bound
  have h₁ := hw'.add_min (hv.mul hz.bound)
  rw [zero_add] at h₁
  have hn : w + s.vel w * z ≠ 0 ∨ 1-z ≠ 0 := by
    by_contra! h
    have he := hw.val_det.ne
    apply he
    unfold det
    linear_combination h.1 + s.vel w*h.2
  obtain ⟨b, hb, hb₀, hb₁, he⟩ : ∃ b, min 0 t ≤ b ∧
      VBound p (1-z) b ∧ VBound p (w + s.vel w * z) b ∧
      (VExact p (1-z) b ∨ VExact p (w + s.vel w * z) b) := by
    rcases le_total ‖w + s.vel w * z‖ ‖1-z‖ with h | h
    · have hx : 1-z ≠ 0 := hn.elim
        (fun e => norm_pos_iff.mp ((norm_pos_iff.mpr e).trans_le h)) id
      obtain ⟨b, hb⟩ := VExact.exists (p:=p) hx
      exact ⟨b, hb.bound_iff.mp h₀, hb.bound, hb.bound.of_norm_le h, Or.inl hb⟩
    · have hy : w + s.vel w * z ≠ 0 := hn.elim id
        (fun e => norm_pos_iff.mp ((norm_pos_iff.mpr e).trans_le h))
      obtain ⟨b, hb⟩ := VExact.exists (p:=p) hy
      exact ⟨b, hb.bound_iff.mp h₁, hb.bound.of_norm_le h, hb.bound, Or.inr hb⟩
  refine ⟨b, hb, ?_, hb₀, hb₁, he⟩
  rw [sub_le_iff_le_add, add_min, add_zero, le_min_iff]
  constructor
  · rw [← hw.val_det.bound_iff]
    have h := hv.mul hb₀
    rw [zero_add] at h
    exact (hb₁.add h).congr (by unfold det; ring)
  · rw [← (hw.val_det.mul hz).bound_iff]
    have h := hw'.mul hb₀
    rw [zero_add] at h
    exact (hb₁.sub h).congr (by unfold det; ring)

lemma val_ne_one {t : ℝ} (h : VExact p z t) (ht : t ≠ 0) :
    VExact p (1-z) (min 0 t) :=
  VExact.one.sub_of_ne h ht.symm

lemma val_cube_unit (h : VExact p z 0) (hn : VExact p (z^3-1) 0) :
    VExact p (1-z) 0 := by
  have h₁ := VExact.one.bound.sub h.bound
  have hc := (((h.bound.mul h.bound).mono (by norm_num : (0:ℝ) ≤ 0+0)).add h.bound).add
    VExact.one.bound
  have ht := hn.neg
  rw [show -(z^3-1) = (1-z)*(z*z+z+1) by ring] at ht
  obtain ⟨a,ha⟩ := VExact.exists (p:=p) (left_ne_zero_of_mul ht.ne)
  have hb := ha.bound_iff.mp h₁
  have hd := ht.bound_iff.mp (ha.bound.mul hc)
  rwa [show a = 0 by linarith] at ha

theorem net_off {m d r : ℝ} {k : Cover} (hw : hex.Root w)
    (hz : JExact (z^3) m (m-D))
    (hok : p = 3 → m = 0 → VExact p (z^3-1) 0)
    (hd : d ≤ -hex.vd p) (hd' : d ≤ hex.vd p - hex.wild p - D + |m|/3)
    (hr : ∀ s, Offer s 0 d k p r) :
    Net k w z r := by
  have h₁ := hz.of_pow (hex.val_n p)
  rw [sub_sub] at h₁
  have h₂ : d ≤ hex.vd p - (D + hex.wild p) + |m/3| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [hd']
  change JExact z (m/3) (m/3 - (D+hex.wild p)) at h₁
  obtain ⟨b,blo,bhi,hx,hy,he⟩ := row_depth hw h₁.val
  have hb : b = min 0 (m/3) := by
    by_cases hp : p = 3
    · have hval : VExact p (1-z) (min 0 (m/3)) := by
        by_cases hm : m = 0
        · specialize hok hp hm
          rw [hm,zero_div] at h₁ ⊢
          rw [min_self]
          exact val_cube_unit h₁.val hok
        · exact val_ne_one h₁.val (by positivity)
      exact le_antisymm (hval.bound_iff.mp hx) blo
    · have hv : hex.vd p = 0 := by simp [vd,wild,n,hp]
      linarith
  subst b
  have hd₀ := hd.trans (neg_nonpos.mpr (hex.vd_nonneg p))
  have hi := wronskian hw h₁ hd h₂
  rcases he with he|he
  · let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (hex.row w z) = hex.row w z 0 := by simp [F,bare,Flag.pivot,Flag.β]
    have hc : F.cross (hex.row w z) = hex.row w z 1 := by simp [F,bare,Flag.cross,Flag.α]
    have hv : VExact p (F.pivot (hex.row w z)) (min 0 (m/3)) := by rwa [hp]
    refine ⟨F,0,d,r,le_rfl,hd₀,hv.ne,?_,hr _,?_⟩
    · rw [Flag.slope,hc,hp]
      exact JBound.of_wronskian he hy hd₀ hi
    · simp [corr_eq h₁.val hv (by rwa [hc])]
  · let F := bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (hex.row w z) = hex.row w z 1 := by simp [F,bare,Flag.pivot,Flag.β]
    have hc : F.cross (hex.row w z) = -(hex.row w z 0) := by simp [F,bare,Flag.cross,Flag.α]
    have hv : VExact p (F.pivot (hex.row w z)) (min 0 (m/3)) := by rwa [hp]
    refine ⟨F,0,d,r,le_rfl,hd₀,hv.ne,?_,hr _,?_⟩
    · rw [Flag.slope,hc,hp,neg_div]
      exact (JBound.of_wronskian he hx hd₀ (fun j => by simpa using (hi j).neg)).neg
    · simp [corr_eq h₁.val hv (by rw [hc]; exact hx.neg)]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Flag charts near a cube root of a sign. Adapted from the Cyclic/TargetRow
and Cyclic/Active arguments in OpenAI/math, licensed under Apache-2.0.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {w z x M : PadicAlgCl p} {b : Bool}
variable {s : Shape} {F : Flag} {t a d D g : ℝ} {k : Cover}

private lemma denom {r δ : ℝ} {P : PadicAlgCl p}
    (h : Content M r δ) (he : JBound (P-M) t (t-1))
    (ht : r < t) (ht' : δ ≤ t) :
    JExact (M*P) (2*r) (2*r-1) := by
  rw [show M*P = M^2 + M*(P-M) by ring]
  exact (h.sq.add_of_lt (h.jet.bound.mul he) (by linarith)).mono
    (le_min le_rfl (le_min (by linarith) (by linarith)))

lemma net_target (hw : hex.Root w) (h : hex.TargetRow w x b F M)
    (hz : JBound (z-x) t (t-1)) (ht : hex.vf p b < t) (ht' : hex.vd p ≤ t)
    (hval : JBound (z-x) a (a-D)) (hD : 1 ≤ D)
    {c : ℝ} (hc : c = a+hex.vd p - 2*hex.vf p b) (hc' : 0 ≤ c)
    (ho : Offer (fee b) c (c-D) k p g) :
    Net k w z (g + hex.vf p b) := by
  have he := h.pivot_err hw hz
  have hd := denom h.content he ht ht'
  have hp := h.content.jet.val.add_of_lt he.val ht
  have hu := (exact_target h.pow).val.add_of_lt hz.val ((hex.vf_nonneg p b).trans_lt ht)
  rw [add_sub_cancel] at hp hu
  have hs : JBound (F.slope (hex.row w z)) c (c-D) := by
    rw [Flag.slope,← mul_div_mul_left _ _ h.content.jet.val.ne,h.cross_eq,mul_comm (hex.det w),hc]
    have h₁ : JBound (hex.det w) (hex.vd p) (hex.vd p-D) :=
      hw.jet_det.bound.mono le_rfl (by linarith)
    exact (hval.mul_loss h₁).div_loss (hd.mono (by linarith))
  have hcross := (hs.val.mono hc').mul hp.bound
  rw [Flag.slope,div_mul_cancel₀ _ hp.ne,zero_add] at hcross
  refine ⟨F,c,c-D,g,hc',by linarith,hp.ne,hs,?_,?_⟩
  · rw [h.penalty]
    exact ho
  rw [corr_eq hu hp hcross,mul_div_cancel_right₀ _ (log_prime_pos p).ne']
  simp

theorem net_active {m c : ℝ} (hw : hex.Root w)
    (hz : JBound (z^3 - ε b) m (m-1)) (ht : hex.vf p b < m - hex.wild p)
    (ht' : hex.vd p ≤ m - hex.wild p)
    (hc : c = hex.depth p b m)
    (ho : Offer (fee b) c (c-1) k p g) :
    Net k w z (g + hex.vf p b) := by
  obtain ⟨x,F,M,h,hx⟩ := exists_near_target hw (b := b) hz
    (sub_pos.mp ((hex.vf_nonneg p b).trans_lt ht))
  refine net_target hw h hx ht ht' hx le_rfl hc ?_ ho
  unfold depth at hc
  linarith only [hc,hex.vf_le p b,ht]

lemma refine_cube (hp : p ≠ 3) {m : ℝ} (hx : VExact p x 0)
    (h : VBound p (z-x) t) (ht : 0 < t) (hv : VBound p (z^3-x^3) m) :
    VBound p (z-x) m := by
  have h₃ : VExact p (3 : PadicAlgCl p) 0 := by
    simpa [hp] using (VExact.prime (p := p) Nat.prime_three)
  have hu : VExact p z 0 := by simpa using hx.add_of_lt h ht
  have hq : VExact p (z^2+z*x+x^2) 0 := by
    have h₁ := h₃.mul (hx.pow 2)
    rw [mul_zero,add_zero] at h₁
    have h₂ := h.mul ((hu.bound.add hx.bound).add hx.bound)
    rw [add_zero] at h₂
    exact (show 3*x^2+(z-x)*(z+x+x) = z^2+z*x+x^2 by ring) ▸ h₁.add_of_lt h₂ ht
  apply hq.cancel_left
  rw [zero_add,show (z^2+z*x+x^2)*(z-x)=z^3-x^3 by ring]
  exact hv

theorem net_active_two {m : ℝ} (hp : p ≠ 3) (hw : hex.Root w)
    (hz : JBound (z^3 - ε b) m (m-2)) (hm : 1 < m)
    (ho : Offer (fee b) m (m-2) k p g) : Net k w z g := by
  have hwild : hex.wild p = 0 := by simp [wild,n,hp]
  have hv : hex.vd p = 0 := by simp [vd,hwild]
  have hf : hex.vf p b = 0 := by simp [vf,hv]
  have hz' : JBound (z^3 - ε b) (m-1) (m-1-1) := hz.mono (by linarith) (by linarith)
  obtain ⟨x,F,M,h,hx⟩ := exists_near_target hw (b := b) hz' (by linarith)
  have hv' : VBound p (z-x) m := by
    apply refine_cube hp (exact_target h.pow).val hx.val (by linarith)
    rw [show x^3 = ε b from h.pow]
    exact hz.val
  have hx' : JBound (z-x) m (m-2) := (hx.tighten hv').mono le_rfl (by linarith)
  have h₀ := net_target hw h hx (by linarith) (by linarith) hx' (by norm_num)
    (c := m) (by linarith) (by linarith) ho
  simpa only [hf,add_zero] using h₀

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Valuation lemmas for the signed lifts and their homogeneous coordinates.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [hp : Fact p.Prime] {x y w : PadicAlgCl p} {a b r s : ℝ}

lemma local_given {k : Cover} {g : ℝ} (hx : VExact p x a) (hy : VExact p y b)
    (h : ∀ u : PadicAlgCl p, u^3 = x/y → Net k w u r)
    (hg : g ≤ r + min a b / 3) :
    Local k w x y g := by
  intro u hu
  refine (h u hu).mono ?_
  rw [hx.padVal,hy.padVal]
  linarith

lemma local_zeros {k : Cover} {g : ℝ} (hx : VExact p x 0) (hy : VExact p y 0)
    (h : ∀ u : PadicAlgCl p, u^3 = x/y → Net k w u g) :
    Local k w x y g :=
  local_given hx hy h (by simp)

lemma local_swap {k : Cover} {g : ℝ} (h : Local k w (-x) (-y) g) :
    Local k w x y g := by
  simpa [Local,padVal] using h

omit hp in
lemma vanishes {n : ℕ} (h : ¬p ∣ n) : n.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h

lemma cop_not {u v : ℕ} (h : u.Coprime v) (hd : p ∣ u) : ¬p ∣ v :=
  fun e => hp.out.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd e)

lemma prime_cases (p : ℕ) [Fact p.Prime] : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h : p.Prime := Fact.out
  have h₂ := h.two_le
  have h₄ : p ≠ 4 := by rintro rfl; revert h; decide
  omega

lemma int_jet {X : ℤ} {m : ℕ} (h : X.natAbs = m) (hm : 0 < m) :
    JExact (X : PadicAlgCl p) (m.factorization p) ((m.factorization p:ℝ)-1) := by
  rw [Nat.factorization_def _ hp.out,← h]
  exact JExact.intCast (by omega)

lemma int_unit {X : ℤ} {m : ℕ} (h : X.natAbs = m) (hm : 0 < m) (hp' : ¬p ∣ m) :
    JExact (X : PadicAlgCl p) 0 0 := by
  have hv := (int_jet (p := p) h hm).val
  rw [vanishes hp',Nat.cast_zero] at hv
  exact (JBound.intCast _).exact hv

lemma rational_unit {q : ℚ} (h : VExact p (q : PadicAlgCl p) 0) : JExact (q : PadicAlgCl p) 0 0 := by
  have hq : q ≠ 0 := by rintro rfl; simpa using h.ne
  have hn : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hu : ¬ p ∣ q.den := by
    intro hdiv
    have hnd : ¬p ∣ q.num.natAbs := cop_not q.reduced.symm hdiv
    have hnum := int_unit (p:=p) (X:=q.num) rfl (Int.natAbs_pos.mpr hn) hnd
    have hden := int_jet (p:=p) (X:=(q.den:ℤ)) (Int.natAbs_natCast _) (Nat.pos_of_ne_zero q.den_ne_zero)
    rw [Int.cast_natCast] at hden
    rw [Rat.cast_def] at h
    have hh := (hnum.val.div hden.val).unique h
    have hd : (0:ℝ) < q.den.factorization p := by
      exact_mod_cast hp.out.factorization_pos_of_dvd q.den_ne_zero hdiv
    linarith
  have hden : JExact (q.den : PadicAlgCl p) 0 0 := by
    simpa using int_unit (p := p) (X := q.den) (Int.natAbs_natCast _) (Nat.pos_of_ne_zero q.den_ne_zero) hu
  rw [Rat.cast_def] at h ⊢
  exact ((JBound.intCast q.num).div hden).exact h |>.mono (by norm_num)

lemma square_unit {x : PadicAlgCl p} (h : JExact (x^2) 0 0) (hp2 : p ≠ 2) :
    JExact x 0 0 := by
  have he : VExact p ((2:ℕ):PadicAlgCl p) 0 := by
    simpa [hp2] using (VExact.two (p := p))
  have hh := (show JExact (x^2) 0 (0-0) by simpa using h).of_pow he
  simpa using hh

lemma root_square {x : PadicAlgCl p} (h : JExact (x^2) 0 0) :
    JExact x 0 (0-1) := by
  have he : VExact p ((2:ℕ):PadicAlgCl p) (if p = 2 then 1 else 0) := by
    simpa using (VExact.two (p := p))
  have hh := (show JExact (x^2) 0 (0-0) by simpa using h).of_pow he
  rw [zero_div] at hh
  exact hh.mono (by split <;> norm_num)

lemma i_val (hi : x^2 = -1) : VExact p x 0 :=
  (root_square (by rw [hi]; exact JExact.one.neg) (x := x)).val

lemma i_jet (hi : x^2 = -1) (hp2 : p ≠ 2) : JExact x 0 0 :=
  square_unit (by rw [hi]; exact JExact.one.neg) hp2

lemma two_unit (hp2 : p ≠ 2) : VExact p (2 : PadicAlgCl p) 0 := by
  simpa [hp2] using (VExact.two (p := p))

lemma four_val : VExact p ((4:ℕ):PadicAlgCl p) (2*(if p = 2 then 1 else 0 : ℝ)) := by
  rw [Nat.cast_ofNat,show (4:PadicAlgCl p) = 2*2 by norm_num,two_mul (if p = 2 then 1 else 0 : ℝ)]
  exact VExact.two.mul VExact.two

lemma fourth_unit (h : JExact (x^4) 0 0) (hp2 : p ≠ 2) : JExact x 0 0 := by
  have hh := (show JExact (x^4) 0 (0-0) by simpa using h).of_pow four_val
  simpa [hp2] using hh

lemma unit_add_sub (hx : JExact x 0 0) (hy : JExact y 0 0)
    (h : VExact p (x^2-y^2) 0) :
    JExact (x+y) 0 0 ∧ JExact (x-y) 0 0 := by
  have ha := hx.bound.add hy.bound
  have hb := hx.bound.sub hy.bound
  rw [sq_sub_sq] at h
  have he (f g : PadicAlgCl p) (hv : VExact p (f*g) 0)
      (hf : VBound p f 0) (hg : VBound p g 0) : VExact p f 0 := by
    obtain ⟨d,hd⟩ := VExact.exists (p:=p) (left_ne_zero_of_mul hv.ne)
    have h₀ := hd.bound_iff.mp hf
    have h₁ := hv.bound_iff.mp (hd.bound.mul hg)
    rwa [show d=0 by linarith] at hd
  exact ⟨ha.exact (he _ _ h ha.val hb.val), hb.exact (he _ _ (mul_comm (x+y) (x-y) ▸ h) hb.val ha.val)⟩

namespace Signed

variable {t u v : ℕ} {X Y : ℤ} (h : Signed t u v X Y)
include h

lemma at_left (hv : ¬p ∣ v) : JExact (X : PadicAlgCl p) 0 0 := int_unit h.left h.sum.c_pos hv

lemma at_right (hu : ¬p ∣ u) : JExact (Y : PadicAlgCl p) 0 0 := int_unit h.right h.sum.b_pos hu

lemma jet_left : JExact (X : PadicAlgCl p) (v.factorization p) ((v.factorization p:ℝ)-1) :=
  int_jet h.left h.sum.c_pos

lemma jet_right : JExact (Y : PadicAlgCl p) (u.factorization p) ((u.factorization p:ℝ)-1) :=
  int_jet h.right h.sum.b_pos

lemma jet_diff : JExact ((X:PadicAlgCl p)-(Y:PadicAlgCl p)) (t.factorization p) ((t.factorization p:ℝ)-1) := by
  rw [← Int.cast_sub,h.diff]
  exact int_jet (Int.natAbs_natCast t) h.sum.a_pos

lemma at_diff (ht : ¬p ∣ t) : JExact ((X:PadicAlgCl p)-(Y:PadicAlgCl p)) 0 0 := by
  rw [← Int.cast_sub,h.diff]
  exact int_unit (Int.natAbs_natCast t) h.sum.a_pos ht

lemma even (ht : ¬2 ∣ t) (hu : ¬2 ∣ u) : 2 ∣ v := by
  have := h.sum.eqn
  omega

end Signed
end OrderTriple
end
