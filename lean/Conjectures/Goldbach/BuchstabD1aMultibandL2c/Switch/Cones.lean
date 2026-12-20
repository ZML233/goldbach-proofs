import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Packed
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Volume

section
/- SPDX-License-Identifier: Apache-2.0
Cover a bounded polyhedron by successively taking cones over opposite
faces. This argument does not require the faces to be in general position.
An extra cone over a face of lower dimension has determinant zero.
-/
open Finset
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Cones

variable {n k : ℕ} {ι : Type*}

def blend (c x : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => (1-t)*c i + t*x i

def LinearRows (f : ι → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ r c x t, f r (blend c x t) = (1-t)*f r c + t*f r x

def Surround (R : Finset ι) (f : ι → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ c x, x ≠ c → ∃ r ∈ R, f r x < f r c

def Face (R A : Finset ι) (f : ι → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ r ∈ R, 0 ≤ f r x) ∧ ∀ r ∈ A, f r x = 0

def Hull (v : Fin k → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ w : Fin k → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ j, x j = ∑ i, w i * v i j

variable {R A : Finset ι} {f : ι → (Fin n → ℝ) → ℝ} {x c : Fin n → ℝ}

theorem exit_face (hf : LinearRows f) (hr : Surround R f) (hx : Face R A f x)
    (hc : ∀ r ∈ A, f r c = 0) (hne : x ≠ c) :
    ∃ r ∈ R, 0 < f r c ∧ ∃ z, Face R (insert r A) f z ∧
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = blend c z s := by
  let S := R.filter (fun r => f r x < f r c)
  let τ := fun r => f r c / (f r c - f r x)
  have hs : S.Nonempty := by
    obtain ⟨r,h,h'⟩ := hr c x hne
    exact ⟨r,mem_filter.mpr ⟨h,h'⟩⟩
  obtain ⟨r,hr',hmin⟩ := exists_min_image S τ hs
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hr'
  have hp := sub_pos.mpr h₂
  have hc' := (hx.1 _ h₁).trans_lt h₂
  let t := τ r
  have ht : 1 ≤ t := (le_div_iff₀ hp).mpr (by linarith only [hx.1 r h₁])
  have ht' : 0 < t := zero_lt_one.trans_le ht
  let z := blend c x t
  have hz (j : ι) : f j z = f j c - t * (f j c - f j x) := by
    rw [show z = blend c x t from rfl,hf]
    ring
  refine ⟨r,h₁,hc',z,⟨?_,?_⟩,1/t,(one_div_pos.mpr ht').le,one_div_le_one_div_of_le
    zero_lt_one ht |>.trans_eq (one_div_one),?_⟩
  · intro j hj
    rw [hz]
    by_cases h : f j x < f j c
    · have h' := (le_div_iff₀ (sub_pos.mpr h)).mp (hmin j (mem_filter.mpr ⟨hj,h⟩))
      exact sub_nonneg.mpr h'
    have h' : (t-1)*(f j c-f j x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (sub_nonpos.mpr (le_of_not_gt h))
    linarith only [h',hx.1 j hj]
  · intro j hj
    rw [hz]
    rcases mem_insert.mp hj with h|h
    · rw [h,show t = τ r from rfl]
      unfold τ
      rw [div_mul_cancel₀ _ hp.ne',sub_self]
    rw [hc _ h,hx.2 _ h,sub_self,mul_zero,sub_self]
  funext i
  unfold z blend
  field_simp
  ring

theorem Hull.cone {z : Fin n → ℝ} {t : ℝ} {v : Fin k → Fin n → ℝ}
    (hz : Hull v z) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Hull (Fin.cons c v) (blend c z t) := by
  obtain ⟨w,hw,hs,he⟩ := hz
  refine ⟨Fin.cons (1-t) (fun i => t*w i),?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact sub_nonneg.mpr ht'
    | succ i =>
      rw [Fin.cons_succ]
      exact mul_nonneg ht (hw i)
  · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← mul_sum,hs,mul_one,
      sub_add_cancel]
  intro j
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,blend,he,mul_assoc,← mul_sum]

theorem head_mem (v : Fin k → Fin n → ℝ) : Hull (Fin.cons c v) c := by
  refine ⟨Fin.cons 1 (fun _ => 0),?_,?_,?_⟩
  · intro i
    cases i using Fin.cases <;> simp
  · simp [Fin.sum_univ_succ]
  intro j
  simp [Fin.sum_univ_succ]

theorem unique_face (hf : LinearRows f) (hr : Surround R f) (hx : Face R A f x)
    (hc : ∀ r ∈ A, f r c = 0)
    (he : ∀ r ∈ R, 0 < f r c → ∀ z, ¬ Face R (insert r A) f z) :
    x = c := by
  by_contra h
  obtain ⟨r,hr,hc,z,hz,_⟩ := exit_face hf hr hx hc h
  exact he r hr hc z hz

end EXBrick.SW613.Cones
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Integer half-spaces. The constant term occupies the least significant
digit. A nonnegative combination is checked by one packed equality.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones
open EXBrick.SW613.Packed

def B : ℕ := 2^72

structure Row where
  pos : ℕ
  neg : ℕ

def Row.flip (r : Row) : Row := ⟨r.neg,r.pos⟩

def unitRow : Row := ⟨1,0⟩

def Row.coeff (r : Row) (j : ℕ) : ℝ :=
  (d B r.pos j:ℝ) - (d B r.neg j:ℝ)

def Row.eval {n : ℕ} (r : Row) (x : Fin n → ℝ) : ℝ :=
  r.coeff 0 + ∑ i, r.coeff (i.val+1) * x i

variable {n : ℕ}

theorem linear_eval : LinearRows (n:=n) Row.eval := by
  intro r c x t
  unfold Row.eval blend
  rw [mul_add,mul_add,add_add_add_comm,← add_mul,sub_add_cancel,one_mul,mul_sum,mul_sum,
    ← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)

theorem flip_eval (r : Row) (x : Fin n → ℝ) : r.flip.eval x = -r.eval x := by
  have h (j : ℕ) : r.flip.coeff j = -r.coeff j := by
    rw [Row.coeff,Row.coeff,neg_sub]
    rfl
  simp only [Row.eval,h,neg_mul,sum_neg_distrib,neg_add]

theorem unit_eval (x : Fin n → ℝ) : unitRow.eval x = 1 := by
  have h (j : ℕ) : unitRow.coeff (j+1) = 0 := by
    rw [Row.coeff,d_succ,d_succ]
    have h₀ : unitRow.pos / B = 0 := by decide
    have h₁ : unitRow.neg / B = 0 := by decide
    rw [h₀,h₁,sub_self]
  simp only [Row.eval,h,zero_mul,sum_const_zero,add_zero]
  norm_num [unitRow,Row.coeff,d,B]

abbrev Weighted := List (Row × ℕ)
def takePos (w : Weighted) := w.map (fun p => (p.1.pos,p.2))
def takeNeg (w : Weighted) := w.map (fun p => (p.1.neg,p.2))

def cash (w : Weighted) (x : Fin n → ℝ) :=
  (w.map (fun p => (p.2:ℝ) * p.1.eval x)).sum

def col (w : Weighted) (j : ℕ) : ℝ :=
  (lin B (takePos w) j:ℝ) - (lin B (takeNeg w) j:ℝ)

theorem col_cons (r : Row) (a : ℕ) (w : Weighted) (j : ℕ) :
    col ((r,a)::w) j = (a:ℝ)*r.coeff j + col w j := by
  simp only [Row.coeff,col,takePos,takeNeg,lin,List.map_cons,List.sum_cons,
    Nat.cast_add,Nat.cast_mul]
  ring

theorem cash_cols (w : Weighted) (x : Fin n → ℝ) :
    cash w x = col w 0 + ∑ i : Fin n, col w (i.val+1)*x i := by
  induction w with
  | nil => simp [cash,col,takePos,takeNeg,lin]
  | cons p w ih =>
    obtain ⟨r,a⟩ := p
    have he : cash ((r,a)::w) x = (a:ℝ)*r.eval x + cash w x := by
      rw [cash,List.map_cons,List.sum_cons]
      rfl
    simp only [he,ih,col_cons,Row.eval,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    ring

def zeroCheck (n : ℕ) (w : Weighted) : Bool :=
  checkLin 72 24 (n+1) (takePos w) (takeNeg w)

theorem zero_sound {w : Weighted} (h : zeroCheck n w = true) (x : Fin n → ℝ) :
    cash w x = 0 := by
  have he (j : ℕ) (hj : j < n+1) : col w j = 0 := by
    unfold col B
    rw [checkLin_sound h hj,sub_self]
  rw [cash_cols,he 0 (Nat.succ_pos _),zero_add]
  exact sum_eq_zero fun i _ => by rw [he _ (Nat.succ_lt_succ i.isLt),zero_mul]

theorem cash_nonnegative {w : Weighted} {x : Fin n → ℝ}
    (h : ∀ p ∈ w, 0 ≤ p.1.eval x) : 0 ≤ cash w x := by
  induction w with
  | nil => simp [cash]
  | cons p w ih =>
    rw [cash,List.map_cons,List.sum_cons]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h p (by simp)))
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

def lowerCheck (n : ℕ) (r : Row) (a b : ℕ) (w : Weighted) : Bool :=
  decide (0 < a) && zeroCheck n ((r.flip,a)::(unitRow,b)::w)

theorem lower_sound {w : Weighted} {x : Fin n → ℝ} {a b : ℕ} {r : Row}
    (h : lowerCheck n r a b w = true)
    (hs : ∀ p ∈ w, 0 ≤ p.1.eval x) : 0 ≤ r.eval x := by
  obtain ⟨hp,hz⟩ := Bool.and_eq_true_iff.mp h
  have h₀ : (0:ℝ) < a := by exact_mod_cast of_decide_eq_true hp
  have he := zero_sound hz x
  simp only [cash,List.map_cons,List.sum_cons,flip_eval,unit_eval,mul_one] at he
  have hw := cash_nonnegative hs
  unfold cash at hw
  exact nonneg_of_mul_nonneg_right (by linarith only [he,hw,Nat.cast_nonneg (α:=ℝ) b]) h₀

def impossibleCheck (n b : ℕ) (w : Weighted) : Bool :=
  decide (0 < b) && zeroCheck n ((unitRow,b)::w)

theorem impossible_sound {w : Weighted} {x : Fin n → ℝ} {b : ℕ}
    (h : impossibleCheck n b w = true)
    (hs : ∀ p ∈ w, 0 ≤ p.1.eval x) : False := by
  obtain ⟨hp,hz⟩ := Bool.and_eq_true_iff.mp h
  have h₀ : (0:ℝ) < b := by exact_mod_cast of_decide_eq_true hp
  have he := zero_sound hz x
  simp only [cash,List.map_cons,List.sum_cons,unit_eval,mul_one] at he
  have hw := cash_nonnegative hs
  unfold cash at hw
  linarith only [he,hw,h₀]

end EXBrick.SW613.Cones
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Projective vertices use the opposite digit order. The middle digit of a
product reads the numerator of an affine evaluation at such a vertex.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones
open EXBrick.SW613.Packed

def denom (n p : ℕ) := d B p n
def numer (n p i : ℕ) := d B p (n-(i+1))

def point (n p : ℕ) (i : Fin n) : ℝ := (numer n p i.val:ℝ) / denom n p

def rowOK (n : ℕ) (r : Row) :=
  maskOK 72 24 (n+1) r.pos && maskOK 72 24 (n+1) r.neg

def pointOK (n p : ℕ) :=
  maskOK 72 40 (n+1) p && decide (0 < denom n p) &&
    decide ((n+1)*(2^24-1)*(2^40-1) < B)

def signPos (n p : ℕ) (r : Row) := d B (r.pos*p) n
def signNeg (n p : ℕ) (r : Row) := d B (r.neg*p) n
def atZero (n p : ℕ) (r : Row) := decide (signPos n p r = signNeg n p r)
def above (n p : ℕ) (r : Row) := decide (signNeg n p r < signPos n p r)

variable {n p x : ℕ} {r : Row}

theorem denom_pos (hp : pointOK n p = true) : 0 < (denom n p:ℝ) := by
  simp only [pointOK,Bool.and_eq_true,decide_eq_true_eq] at hp
  exact_mod_cast hp.1.2

private theorem dot_read (hp : pointOK n p = true) (hx : maskOK 72 24 (n+1) x = true) :
    (d B (x*p) n : ℝ) = (d B x 0:ℝ) * denom n p +
      ∑ i : Fin n, (d B x (i.val+1):ℝ) * numer n p i.val := by
  simp only [pointOK,Bool.and_eq_true,decide_eq_true_eq] at hp
  have h := dot_eq (mask_lt (by decide : 24 ≤ 72) hx)
    (mask_lt (by decide : 40 ≤ 72) hp.1.1)
    (fun _ hj => mask_le (by decide) hx hj)
    (fun _ hj => mask_le (by decide) hp.1.1 hj) hp.2 (Nat.succ_pos _)
  change d B (x*p) n = _ at h
  rw [h,dot,← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  simp only [Nat.succ_sub_one,Fin.val_zero,Nat.sub_zero,Fin.val_succ,denom,numer,Nat.cast_add,
    Nat.cast_mul,Nat.cast_sum]
  rfl

theorem eval_scaled (hr : rowOK n r = true) (hp : pointOK n p = true) :
    r.eval (point n p) * denom n p = (signPos n p r:ℝ) - (signNeg n p r:ℝ) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hr
  rw [signPos,signNeg,dot_read hp h₁,dot_read hp h₂,Row.eval,add_mul,sum_mul]
  rw [add_sub_add_comm,← sum_sub_distrib]
  congr 1
  · rw [Row.coeff,sub_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,point,div_mul_cancel₀ _ (denom_pos hp).ne',Row.coeff,sub_mul]

theorem above_iff (hr : rowOK n r = true) (hp : pointOK n p = true) :
    above n p r = true ↔ 0 < r.eval (point n p) := by
  rw [above,decide_eq_true_eq,← mul_pos_iff_of_pos_right (denom_pos hp),
    eval_scaled hr hp,sub_pos,Nat.cast_lt]

theorem atZero_iff (hr : rowOK n r = true) (hp : pointOK n p = true) :
    atZero n p r = true ↔ r.eval (point n p) = 0 := by
  rw [atZero,decide_eq_true_eq,← mul_eq_zero_iff_right (denom_pos hp).ne',
    eval_scaled hr hp,sub_eq_zero,Nat.cast_inj]

end EXBrick.SW613.Cones
end
end

section
/- SPDX-License-Identifier: Apache-2.0
To verify that the chosen facets bound all directions, it is enough to
express the n coordinate lower bounds and an upper bound on their sum
as nonnegative combinations of these facets, up to additive constants.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones
open EXBrick.SW613.Packed

variable {n : ℕ}

def extra (w : Weighted) := tot (takeNeg w) - tot (takePos w)

def verifyLower (n : ℕ) (r : Row) (a : ℕ) (w : Weighted) :=
  lowerCheck n r a (extra ((r.flip,a)::w)) w

def verifyEmpty (n : ℕ) (w : Weighted) :=
  impossibleCheck n (extra w) w

theorem cash_mono {w : Weighted} {x c : Fin n → ℝ}
    (h : ∀ p ∈ w, p.1.eval c ≤ p.1.eval x) : cash w c ≤ cash w x := by
  induction w with
  | nil => simp [cash]
  | cons p w ih =>
    rw [cash,List.map_cons,List.sum_cons,cash,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h p (by simp)) (Nat.cast_nonneg _))
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem lower_mono {w : Weighted} {x c : Fin n → ℝ} {a : ℕ} {r : Row}
    (h : verifyLower n r a w = true)
    (hs : ∀ p ∈ w, p.1.eval c ≤ p.1.eval x) : r.eval c ≤ r.eval x := by
  obtain ⟨hp,hz⟩ := Bool.and_eq_true_iff.mp h
  have h₀ : (0:ℝ) < a := by exact_mod_cast of_decide_eq_true hp
  have he := zero_sound hz x
  have he' := zero_sound hz c
  have hw := cash_mono hs
  simp only [cash,List.map_cons,List.sum_cons,flip_eval,unit_eval,mul_one] at he he' hw
  exact le_of_mul_le_mul_left (by linarith only [he,he',hw]) h₀

def axis (i : ℕ) : Row := ⟨B^(i+1),0⟩

def roof (n : ℕ) : Row := ⟨1000001,mask 72 1 (n+1)⟩

theorem digit_pow (i j : ℕ) : d B (B^i) j = if j = i then 1 else 0 := by
  have hb : 1 < B := by decide
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp [d,Nat.mod_eq_of_lt hb]
    | succ i =>
      rw [d,pow_zero,Nat.div_one,pow_succ,Nat.mul_mod_left]
      simp
  | succ j ih =>
    rw [d_succ]
    cases i with
    | zero =>
      rw [pow_zero,Nat.div_eq_of_lt hb]
      simp [d]
    | succ i =>
      rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0 < B),ih]
      simp

theorem axis_eval (x : Fin n → ℝ) (i : Fin n) : (axis i.val).eval x = x i := by
  have h (j : Fin n) : (axis i.val).coeff (j.val+1) = if j = i then 1 else 0 := by
    rw [Row.coeff,axis,digit_pow]
    simp [Fin.ext_iff,d]
  have h₀ : (axis i.val).coeff 0 = 0 := by
    rw [Row.coeff,axis,digit_pow]
    simp [d]
  simp only [Row.eval,h₀,h,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,zero_add]

theorem roof_eval (x : Fin n → ℝ) : (roof n).eval x = 1000000 - ∑ i, x i := by
  have h (j : Fin n) : (roof n).coeff (j.val+1) = -1 := by
    rw [Row.coeff,roof,d_succ]
    have ha : 1000001 / B = 0 := by decide
    rw [ha]
    change (d B 0 j:ℝ) - (d (2^72) (mask 72 1 (n+1)) (j.val+1):ℝ) = -1
    rw [d_mask (by decide : 1 ≤ 72) (Nat.succ_lt_succ j.isLt)]
    norm_num [d]
  have h₀ : (roof n).coeff 0 = 1000000 := by
    change (d B 1000001 0:ℝ) - (d (2^72) (mask 72 1 (n+1)) 0:ℝ) = 1000000
    rw [d_mask (by decide : 1 ≤ 72) (Nat.succ_pos n)]
    norm_num [d,B]
  simp only [Row.eval,h₀,h,neg_one_mul,sum_neg_distrib,sub_eq_add_neg]

theorem surround_of_mixes {R : Finset Row} (a : Fin n → ℕ) (u : Fin n → Weighted)
    (b : ℕ) (v : Weighted)
    (hu : ∀ i, verifyLower n (axis i.val) (a i) (u i) = true)
    (hv : verifyLower n (roof n) b v = true)
    (h₁ : ∀ i, ∀ p ∈ u i, p.1 ∈ R) (h₂ : ∀ p ∈ v, p.1 ∈ R) :
    Surround R (n:=n) Row.eval := by
  intro c x hne
  by_contra! h
  have hle (i : Fin n) : c i ≤ x i := by
    have hh := lower_mono (hu i) (fun p hp => h _ (h₁ i p hp))
    rwa [axis_eval,axis_eval] at hh
  have hh := lower_mono hv (fun p hp => h _ (h₂ p hp))
  rw [roof_eval,roof_eval] at hh
  apply hne
  funext i
  by_contra h'
  have hlt : ∑ j, c j < ∑ j, x j := sum_lt_sum (fun j _ => hle j)
    ⟨i,mem_univ _,(hle i).lt_of_ne (Ne.symm h')⟩
  linarith only [hh,hlt]

end EXBrick.SW613.Cones
end
end
