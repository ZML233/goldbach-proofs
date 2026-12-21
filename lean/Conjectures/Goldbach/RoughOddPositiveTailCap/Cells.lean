import Conjectures.Goldbach.RoughOddPositiveTailCap.Definitions

/-! # Interpolation and integrated majorants on one cell -/

section OFPrimPart

/- Single-cell quadrature for the two positive-coordinate kernels in OCBase.
   The reflected sine cell is returned to positive coordinates before integration. -/
noncomputable section
namespace OTail.OC.OF
open MeasureTheory Real Set

def base (q : Bool) (x : ℝ) : ℝ := if q then 4 * sin x ^ 2 else exp (-x)

lemma base_cont (q : Bool) : Continuous (base q) := by
  unfold base
  cases q <;> simp <;> fun_prop

lemma base_nn (q : Bool) (x : ℝ) : 0 ≤ base q x := by
  unfold base
  split <;> positivity

lemma prim_d (q : Bool) (x : ℝ) : HasDerivAt (prim q) (base q x) x := by
  have h := hasDerivAt_id' x
  cases q
  · convert (h.neg.exp.const_sub 1) using 1
    · rfl
    simp [base]
  · have hd := ((h.const_mul 2).add_const 2).sub (h.const_mul 2).sin
    convert hd using 1
    · rfl
    simp only [base,ite_true,cos_two_mul,sin_sq]
    ring

lemma moment_d (q : Bool) (x : ℝ) : HasDerivAt (moment q) (x * base q x) x := by
  have h := hasDerivAt_id' x
  cases q
  · have hd := (((h.const_add 1).mul h.neg.exp).const_sub 2)
    convert hd using 1
    · rfl
    simp only [base,Bool.false_eq_true,ite_false,Pi.neg_apply]
    ring
  · have hd := (((h.pow 2).add_const 2).sub (h.mul (h.const_mul 2).sin)).add (h.sin.pow 2)
    convert hd using 1
    · rfl
    simp only [base,ite_true,sin_two_mul,cos_two_mul,Nat.cast_ofNat]
    rw [sin_sq]; ring

lemma base_int (q : Bool) (l h : ℝ) :
    (∫ x in l..h, base q x) = prim q h - prim q l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => prim_d q x)
    ((base_cont q).intervalIntegrable _ _)

lemma base_moment (q : Bool) (l h : ℝ) :
    (∫ x in l..h, x * base q x) = moment q h - moment q l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => moment_d q x)
    ((continuous_id.mul (base_cont q)).intervalIntegrable _ _)

lemma left_int (q : Bool) (l h : ℝ) :
    (∫ x in l..h, (h-x) * base q x) =
      h * (prim q h - prim q l) - (moment q h - moment q l) := by
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (f:=fun x => h * base q x) (g:=fun x => x*base q x) (((base_cont q).const_mul _).intervalIntegrable _ _)
    ((continuous_id.mul (base_cont q)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,base_int,base_moment]

lemma right_int (q : Bool) (l h : ℝ) :
    (∫ x in l..h, (x-l) * base q x) =
      (moment q h - moment q l) - l * (prim q h - prim q l) := by
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (f:=fun x => x*base q x) (g:=fun x => l * base q x) ((continuous_id.mul (base_cont q)).intervalIntegrable _ _)
    (((base_cont q).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,base_int,base_moment]

end OTail.OC.OF
end

end OFPrimPart

section OFGridPart

noncomputable section
namespace OTail.OC.OF
open Real

lemma Tpos : (0:ℝ) < T := by unfold T; positivity
lemma Dpos : (0:ℝ) < D := by have := Tpos; rw [D,Nat.cast_pow]; positivity
lemma Upos : (0:ℝ) < U := by unfold U; positivity
lemma scalePos : (0:ℝ) < scale := by unfold scale; positivity

lemma floor_le (n d : ℕ) (hd : 0 < (d:ℝ)) :
    (n:ℝ)/d ≤ num (1 + n * scale / d) := by
  have hd' : 0 < d := by exact_mod_cast hd
  have h := Nat.lt_mul_div_succ (n*scale) hd'
  rw [num,div_le_div_iff₀ hd scalePos]
  rw [Nat.add_comm 1,mul_comm (_ : ℝ) (d:ℝ)]
  exact_mod_cast h.le

variable {a b : Node}

lemma x_lt (ho : a.t < b.t) : a.x < b.x :=
  Nat.pow_lt_pow_left ho (by decide)

lemma val_lt (ho : a.t < b.t) : a.val < b.val := by
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (x_lt ho)) Dpos

lemma val_pos (ha : 0 < a.t) : 0 < a.val :=
  div_pos (Nat.cast_pos.mpr (pow_pos ha 16)) Dpos

lemma val_D (a : Node) : a.val * D = a.x := div_mul_cancel₀ _ Dpos.ne'

lemma val_pow (a : Node) (s : ℕ) :
    a.val ^ ((s:ℝ)/16) = (a.t:ℝ)^s / (T:ℝ)^s := by
  have h : a.val = ((a.t:ℝ)/T)^16 := by
    rw [Node.val,Node.x,D,Nat.cast_pow,Nat.cast_pow,div_pow]
  rw [h,← Real.rpow_natCast_mul (div_nonneg (Nat.cast_nonneg _) Tpos.le),
    show ((16:ℕ):ℝ)*((s:ℝ)/16) = s by push_cast; ring,Real.rpow_natCast,div_pow]

lemma val_neg (a : Node) (s : ℕ) :
    a.val ^ (-((s:ℝ)/16)) = (T:ℝ)^s / (a.t:ℝ)^s := by
  have h : 0 ≤ a.val := div_nonneg (Nat.cast_nonneg _) Dpos.le
  rw [rpow_neg h,val_pow,inv_div]

lemma negMax_le (ha : 0 < a.t) (b : Node) (s : ℕ) :
    a.val ^ (-((s:ℝ)/16)) * ((m0 a b:ℝ)/U) ≤ num (negMax a b s) := by
  have hU := Upos
  have ht : 0 < (a.t:ℝ) := Nat.cast_pos.mpr ha
  rw [negMax,val_neg]
  refine le_trans ?_ (floor_le _ _ (by push_cast; positivity))
  push_cast
  exact le_of_eq (by ring)

lemma posMax_le (a b : Node) (s : ℕ) :
    b.val ^ ((s:ℝ)/16) * ((m0 a b:ℝ)/U) ≤ num (posMax a b s) := by
  have hU := Upos
  have ht := Tpos
  rw [posMax,val_pow]
  refine le_trans ?_ (floor_le _ _ (by push_cast; positivity))
  push_cast
  exact le_of_eq (by ring)

lemma negMass_le (ha : 0 < a.t) (ho : a.t < b.t) (s : ℕ) :
    (a.val ^ (-((s:ℝ)/16)) * ((leftW a b:ℝ)/(D* (U:ℝ))) +
      b.val ^ (-((s:ℝ)/16)) * ((rightW a b:ℝ)/(D* (U:ℝ)))) /
        (b.val-a.val) ≤ num (negMass a b s) := by
  have hU := Upos
  have hD := Dpos
  have h₁ : 0 < (a.t:ℝ) := Nat.cast_pos.mpr ha
  have h₂ : 0 < (b.t:ℝ) := Nat.cast_pos.mpr (ha.trans ho)
  have h₃ : 0 < ((b.x-a.x:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (x_lt ho))
  have hdiff : b.val-a.val = ((b.x-a.x:ℕ):ℝ) / D := by
    rw [Nat.cast_sub (x_lt ho).le,Node.val,Node.val,sub_div]
  rw [negMass,val_neg,val_neg,hdiff]
  refine le_trans ?_ (floor_le _ _ (by simp only [Nat.cast_mul,Nat.cast_pow]; positivity))
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  apply le_of_eq
  field_simp

end OTail.OC.OF
end

end OFGridPart

section OFWeightsPart

noncomputable section
namespace OTail.OC.OF
open MeasureTheory Real Set

lemma cast_trunc (m n : ℕ) : (m:ℝ) - n ≤ ((m-n:ℕ):ℝ) := by
  rcases le_total n m with h|h
  · rw [Nat.cast_sub h]
  · exact (sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)

lemma diff_bounds {i j : ℕ} {x y : ℝ}
    (ha : |(i:ℝ) - U*x| ≤ tol) (hb : |(j:ℝ) - U*y| ≤ tol) :
    (j:ℝ) - (i + 2*(tol:ℝ)) ≤ U*(y-x) ∧ U*(y-x) ≤ (j:ℝ)+2*tol-i := by
  rw [abs_le] at ha hb
  constructor <;> linarith only [ha,hb]

variable {q : Bool} {a b : Node}

lemma mass_raw (ha : Accurate q a) (hb : Accurate q b) :
    U * (prim q b.val - prim q a.val) ≤ (m0 a b : ℝ) := by
  refine le_trans (diff_bounds ha.2.1 hb.2.1).2 ?_
  unfold m0
  refine le_trans ?_ (cast_trunc _ _)
  push_cast
  exact le_rfl

lemma mass_bound (ha : Accurate q a) (hb : Accurate q b) :
    (∫ x in a.val..b.val, base q x) ≤ (m0 a b:ℝ)/U := by
  rw [base_int,le_div_iff₀ Upos,mul_comm]
  exact mass_raw ha hb

lemma left_bound (ha : Accurate q a) (hb : Accurate q b) :
    (∫ x in a.val..b.val, (b.val-x)*base q x) ≤ (leftW a b:ℝ)/(D*(U:ℝ)) := by
  rw [left_int,le_div_iff₀ (mul_pos Dpos Upos),leftW]
  refine le_trans ?_ (cast_trunc _ _)
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (mass_raw ha hb) (Nat.cast_nonneg (α:=ℝ) b.x)
  have h₂ := mul_le_mul_of_nonneg_left (diff_bounds ha.2.2 hb.2.2).1 Dpos.le
  rw [← val_D b] at h₁ ⊢
  linarith only [h₁,h₂]

lemma right_bound (ha : Accurate q a) (hb : Accurate q b) :
    (∫ x in a.val..b.val, (x-a.val)*base q x) ≤ (rightW a b:ℝ)/(D*(U:ℝ)) := by
  rw [right_int,le_div_iff₀ (mul_pos Dpos Upos),rightW]
  refine le_trans ?_ (cast_trunc _ _)
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (diff_bounds ha.2.1 hb.2.1).1 (Nat.cast_nonneg (α:=ℝ) a.x)
  have h₂ := mul_le_mul_of_nonneg_left (diff_bounds ha.2.2 hb.2.2).2 Dpos.le
  rw [← val_D a] at h₁ ⊢
  linarith only [h₁,h₂]

end OTail.OC.OF
end

end OFWeightsPart

section OFChordPart

noncomputable section
namespace OTail.OC.OF
open MeasureTheory Real Set

/- Log concavity followed by the convexity of exp gives the secant
   majorant of a nonpositive real power on a positive interval. -/
lemma chord {l h p x : ℝ} (hl : 0 < l) (ho : l < h) (hp : p ≤ 0) (hx : x ∈ Icc l h) :
    x^p ≤ (l^p * (h-x) + h^p * (x-l))/(h-l) := by
  let u := (h-x)/(h-l)
  let v := (x-l)/(h-l)
  have hd := sub_pos.mpr ho
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) hd.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have huv : u+v = 1 := by unfold u v; field_simp; ring
  have he : u*l+v*h = x := by unfold u v; field_simp; ring
  have hh := hl.trans ho
  have hx' := hl.trans_le hx.1
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show l ∈ Ioi (0:ℝ) from hl) (show h ∈ Ioi (0:ℝ) from hh) hu hv huv
  simp only [smul_eq_mul,he] at hlog
  have hexp := convexOn_exp.2 (mem_univ (log l*p)) (mem_univ (log h*p)) hu hv huv
  simp only [smul_eq_mul] at hexp
  rw [Real.rpow_def_of_pos hx',Real.rpow_def_of_pos hl,Real.rpow_def_of_pos hh]
  refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hlog hp)) ?_
  rw [add_mul,mul_assoc u,mul_assoc v]
  refine hexp.trans_eq ?_
  unfold u v
  ring

def power (q : Bool) (p x : ℝ) := base q x * x^p

lemma power_cont {l h : ℝ} (hl : 0 < l) (q : Bool) (p : ℝ) :
    ContinuousOn (power q p) (Icc l h) :=
  (base_cont q).continuousOn.mul (continuousOn_id.rpow_const
    fun _ hx => Or.inl (hl.trans_le hx.1).ne')

lemma chord_int {l h p : ℝ} (hl : 0 < l) (ho : l < h) (hp : p ≤ 0) (q : Bool) :
    (∫ x in l..h, power q p x) ≤
      (l^p * (∫ x in l..h, (h-x)*base q x) + h^p * (∫ x in l..h, (x-l)*base q x))/(h-l) := by
  let f (x : ℝ) := l^p * ((h-x)*base q x)
  let g (x : ℝ) := h^p * ((x-l)*base q x)
  have hf : Continuous f := continuous_const.mul ((continuous_const.sub continuous_id).mul (base_cont q))
  have hg : Continuous g := continuous_const.mul ((continuous_id.sub continuous_const).mul (base_cont q))
  calc
    _ ≤ ∫ x in l..h, (f x+g x)/(h-l) := by
      refine intervalIntegral.integral_mono_on ho.le
        ((power_cont hl q p).intervalIntegrable_of_Icc ho.le)
        (((hf.add hg).div_const _).intervalIntegrable _ _) ?_
      intro x hx
      refine (mul_le_mul_of_nonneg_left (chord hl ho hp hx) (base_nn q x)).trans_eq ?_
      unfold f g
      ring
    _ = _ := by
      rw [intervalIntegral.integral_div,intervalIntegral.integral_add
        (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
      unfold f g
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

variable {q : Bool} {a b : Node}

lemma neg_integral (ha : Accurate q a) (hb : Accurate q b) (ho : a.t < b.t) (s : ℕ) :
    (∫ x in a.val..b.val, power q (-((s:ℝ)/16)) x) ≤ num (negMass a b s) := by
  have hl := val_pos ha.1
  have hh := val_pos hb.1
  have hab := val_lt ho
  refine (chord_int hl hab (neg_nonpos.mpr (by positivity)) q).trans
    (le_trans ?_ (negMass_le ha.1 ho s))
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
  exact add_le_add (mul_le_mul_of_nonneg_left (left_bound ha hb) (by positivity))
    (mul_le_mul_of_nonneg_left (right_bound ha hb) (by positivity))

end OTail.OC.OF
end

end OFChordPart

section OFEstimatePart

noncomputable section
namespace OTail.OC.OF
open MeasureTheory Real Set

def denom (a b : Node) := (m0 a b:ℝ) / U

def normalized (q : Bool) (a b : Node) (x : ℝ) := base q x / denom a b

def Estimate (l h : ℝ) (d f : ℝ → ℝ) (w : ℕ × ℕ) : Prop :=
  ContinuousOn f (Icc l h) ∧ (∫ x in l..h, f x) ≤ num w.1 ∧
    ∀ x ∈ Icc l h, f x ≤ num w.2 * d x

variable {q : Bool} {a b : Node}

lemma denom_pos (hm : 0 < m0 a b) : 0 < denom a b :=
  div_pos (Nat.cast_pos.mpr hm) Upos

lemma normalized_int (ha : Accurate q a) (hb : Accurate q b) (hm : 0 < m0 a b) :
    (∫ x in a.val..b.val, normalized q a b x) ≤ 1 := by
  unfold normalized
  rw [intervalIntegral.integral_div,div_le_iff₀ (denom_pos hm),one_mul]
  exact mass_bound ha hb

lemma normalized_nn (q : Bool) (a b : Node) (x : ℝ) : 0 ≤ normalized q a b x :=
  div_nonneg (base_nn ..) (div_nonneg (Nat.cast_nonneg _) Upos.le)

lemma normalized_cont (q : Bool) (a b : Node) : Continuous (normalized q a b) :=
  (base_cont q).div_const _

lemma normalized_le (hm : 0 < m0 a b) {x p : ℝ} {w : ℕ}
    (h : x^p * denom a b ≤ num w) :
    power q p x ≤ num w * normalized q a b x := by
  rw [power,mul_comm,normalized,← mul_div_assoc,le_div_iff₀ (denom_pos hm),mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (base_nn ..)

lemma estimate_neg (ha : Accurate q a) (hb : Accurate q b) (ho : a.t < b.t)
    (hm : 0 < m0 a b) (s : ℕ) :
    Estimate a.val b.val (normalized q a b) (power q (-((s:ℝ)/16)))
      (negMass a b s, negMax a b s) := by
  refine ⟨power_cont (val_pos ha.1) q _,neg_integral ha hb ho s,?_⟩
  intro x hx
  apply normalized_le hm
  have h := Real.rpow_le_rpow_of_nonpos (val_pos ha.1) hx.1
    (show -((s:ℝ)/16) ≤ 0 by exact neg_nonpos.mpr (by positivity))
  exact (mul_le_mul_of_nonneg_right h (denom_pos hm).le).trans (negMax_le ha.1 b s)

lemma estimate_pos (ha : Accurate q a) (hb : Accurate q b) (ho : a.t < b.t)
    (hm : 0 < m0 a b) (s : ℕ) :
    Estimate a.val b.val (normalized q a b) (power q ((s:ℝ)/16))
      (posMax a b s, posMax a b s) := by
  have hl := val_pos ha.1
  have hh := val_pos hb.1
  have hab := val_lt ho
  have hc := power_cont (h:=b.val) hl q ((s:ℝ)/16)
  have hw (x : ℝ) (hx : x ∈ Icc a.val b.val) :
      x ^ ((s:ℝ)/16) ≤ b.val ^ ((s:ℝ)/16) :=
    Real.rpow_le_rpow (hl.le.trans hx.1) hx.2 (by positivity)
  refine ⟨hc,?_,?_⟩
  · calc
      _ ≤ ∫ x in a.val..b.val, base q x * b.val ^ ((s:ℝ)/16) := by
        refine intervalIntegral.integral_mono_on hab.le (hc.intervalIntegrable_of_Icc hab.le)
          (((base_cont q).mul_const _).intervalIntegrable _ _) ?_
        exact fun x hx => mul_le_mul_of_nonneg_left (hw x hx) (base_nn ..)
      _ ≤ _ := by
        rw [intervalIntegral.integral_mul_const,mul_comm]
        exact (mul_le_mul_of_nonneg_left (mass_bound ha hb) (by positivity)).trans (posMax_le a b s)
  · intro x hx
    exact normalized_le hm ((mul_le_mul_of_nonneg_right (hw x hx) (denom_pos hm).le).trans
      (posMax_le a b s))

end OTail.OC.OF
end

end OFEstimatePart

section OFPart

noncomputable section
namespace OTail.OC
open MeasureTheory Real Set

namespace OF

variable {l h : ℝ} {d f g : ℝ → ℝ} {w : ℕ × ℕ}

lemma Estimate.replace (he : Estimate l h d f w) (ho : l ≤ h)
    (heq : EqOn g f (Icc l h)) : Estimate l h d g w := by
  refine ⟨he.1.congr heq,?_,?_⟩
  · rw [intervalIntegral.integral_congr (show EqOn g f (uIcc l h) by
      rw [uIcc_of_le ho]; exact heq)]
    exact he.2.1
  · intro x hx
    rw [heq hx]
    exact he.2.2 x hx

lemma Estimate.reflect (he : Estimate l h d f w) :
    Estimate (-h) (-l) (fun t => d (-t)) (fun t => f (-t)) w := by
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-h) (-l)) (Icc l h) := by
    intro x hx
    exact ⟨le_neg.mpr hx.2,neg_le.mpr hx.1⟩
  refine ⟨he.1.comp continuous_neg.continuousOn hm,?_,fun x hx => he.2.2 _ (hm hx)⟩
  rw [intervalIntegral.integral_comp_neg,neg_neg,neg_neg]
  exact he.2.1

lemma branch {α : Type} (P : α → Prop) {p : Prop} [Decidable p] (v w : α)
    (h : p → P v) (h' : ¬p → P w) : P (if p then v else w) := by
  split
  · exact h ‹_›
  · exact h' ‹_›

lemma valid_of {a b : Node} {q : Bool}
    (d : ℝ → ℝ) (hd : normF q a b = d)
    (ho : a.cut q < b.cut q)
    (hn : ∀ t, 0 ≤ d t)
    (hc : Continuous d)
    (hi : (∫ t in a.cut q..b.cut q, d t) ≤ 1)
    (he : ∀ c, Estimate (a.cut q) (b.cut q) d (F q c) (cell q a b c)) :
    Valid q a b := by
  subst d
  exact ⟨ho,hn,hc,hi,he⟩

lemma norm_mass (q : Bool) (a b l h : Node) (g : ℝ → ℝ)
    (e : (if q then m0 b a else m0 a b) = m0 l h)
    (ef : ∀ t, density q t = base q (g t)) :
    normF q a b = fun t => normalized q l h (g t) := by
  funext t
  simp only [normF,normalized,denom,e,ef]

lemma sine_branch (a b : Node) (c : ℕ) (P : ℕ × ℕ → Prop)
    (h : P (negMass b a (16+c),negMax b a (16+c))) :
    P (cell true a b c) :=
  Eq.mpr (congrArg P (cell.eq_def true a b c))
    (branch P (p:=true = true) _ _ (fun _ => h) (fun he => False.elim (he rfl)))

lemma exp_branch (a b : Node) (c : ℕ) (P : ℕ × ℕ → Prop)
    (h : c ≤ 16 → P (negMass a b (16-c),negMax a b (16-c)))
    (h' : ¬c ≤ 16 → P (posMax a b (c-16),posMax a b (c-16))) :
    P (cell false a b c) :=
  Eq.mpr (congrArg P (cell.eq_def false a b c))
    (branch P (p:=false = true) _ _ (fun he => False.elim (Bool.false_ne_true he))
      (fun _ => branch P (p:=c ≤ 16) _ _ h h'))

lemma exp_est {a b : Node} (ha : Accurate false a) (hb : Accurate false b)
    (ho : a.t < b.t) (hm : 0 < m0 a b) (c : ℕ) :
    Estimate a.val b.val (normalized false a b) (F false c) (cell false a b c) := by
  have hab := val_lt ho
  refine exp_branch a b c (Estimate a.val b.val (normalized false a b) (F false c)) ?_ ?_
  · intro hc
    apply (estimate_neg ha hb ho hm (16-c)).replace hab.le
    intro x hx
    have hx' := (val_pos ha.1).trans_le hx.1
    have he : -(((16-c:ℕ):ℝ)/16) = (c:ℝ)/16 - 1 := by
      rw [Nat.cast_sub hc]; push_cast; ring
    simp only [F,Bool.false_eq_true,ite_false,ite_eq_left hx',power,base,he]
  · intro hc
    apply (estimate_pos ha hb ho hm (c-16)).replace hab.le
    intro x hx
    have hx' := (val_pos ha.1).trans_le hx.1
    have he : ((c-16:ℕ):ℝ)/16 = (c:ℝ)/16 - 1 := by
      rw [Nat.cast_sub (Nat.le_of_not_ge hc)]; push_cast; ring
    simp only [F,Bool.false_eq_true,ite_false,ite_eq_left hx',power,base,he]

lemma pick_exp (u v : ℕ) : (if false = true then u else v) = v :=
  ite_eq_right Bool.false_ne_true

lemma pick_sine (u v : ℕ) : (if true = true then u else v) = u :=
  ite_eq_left rfl

lemma exp_base (t : ℝ) : density false t = base false t := by
  simp only [density,base,Bool.false_eq_true,ite_false]

lemma sine_base (t : ℝ) : density true t = base true (-t) := by
  simp only [density,base,ite_true]

lemma exp_norm (a b : Node) : normF false a b = normalized false a b :=
  norm_mass false a b a b (fun t => t) (pick_exp (m0 b a) (m0 a b)) exp_base

lemma sine_norm (a b : Node) : normF true a b = fun t => normalized true b a (-t) :=
  norm_mass true a b b a (fun t => -t) (pick_sine (m0 b a) (m0 a b)) sine_base

lemma exp_cell {a b : Node} (ha : Accurate false a) (hb : Accurate false b)
    (ho : a.t < b.t) (hm : 0 < m0 a b) : Valid false a b := by
  exact valid_of (q:=false) (a:=a) (b:=b) (normalized false a b)
    (exp_norm a b)
    (val_lt ho) (normalized_nn false a b) (normalized_cont false a b)
    (normalized_int ha hb hm) (exp_est ha hb ho hm)

lemma sine_cell {a b : Node} (ha : Accurate true a) (hb : Accurate true b)
    (ho : b.t < a.t) (hm : 0 < m0 b a) : Valid true a b := by
  have hab := neg_lt_neg (val_lt ho)
  refine valid_of (q:=true) (a:=a) (b:=b) (fun t => normalized true b a (-t))
    (sine_norm a b)
    hab (fun t => normalized_nn true b a (-t))
    ((normalized_cont true b a).comp continuous_neg) ?_ ?_
  · change (∫ t in (-a.val)..(-b.val), normalized true b a (-t)) ≤ 1
    rw [intervalIntegral.integral_comp_neg,neg_neg,neg_neg]
    exact normalized_int hb ha hm
  · intro c
    refine sine_branch a b c (Estimate (-a.val) (-b.val) (fun t => normalized true b a (-t))
      (F true c)) ?_
    apply (estimate_neg hb ha ho hm (16+c)).reflect.replace hab.le
    intro x hx
    have hx' := lt_of_le_of_lt hx.2 (neg_lt_zero.mpr (val_pos hb.1))
    have he : -(((16+c:ℕ):ℝ)/16) = -((c:ℝ)/16)-1 := by push_cast; ring
    simp only [F,ite_true,ite_eq_left hx',power,base,he]

end OF

theorem cell_valid (q : Bool) (a b : Node) (ha : Accurate q a) (hb : Accurate q b)
    (ho : if q then b.t < a.t else a.t < b.t)
    (hm : 0 < (if q then m0 b a else m0 a b)) : Valid q a b := by
  cases q
  · rw [ite_eq_right Bool.false_ne_true] at hm
    exact OF.exp_cell ha hb ho hm
  · rw [ite_eq_left rfl] at hm
    exact OF.sine_cell ha hb ho hm

end OTail.OC
end

end OFPart
