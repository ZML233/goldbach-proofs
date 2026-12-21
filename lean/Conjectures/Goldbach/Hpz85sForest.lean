import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Our earlier proof of L-goldbach-hpz85s-arcs -/
open MeasureTheory Finset
noncomputable section
namespace Arc85
def D (b x : ℝ) := Int.fract (x-b)-Int.fract x
def I (b x : ℝ) := b + D b x
lemma trans (b x : ℝ) (z : ℤ) : D b (x+z) = D b x := by
  unfold D
  rw [add_sub_right_comm,Int.fract_add_intCast,Int.fract_add_intCast]
lemma reduce (b x : ℝ) : D (Int.fract b) x = D b x := by
  unfold D
  rw [show x-Int.fract b = x-b+↑⌊b⌋ by rw [Int.fract];ring,Int.fract_add_intCast]
lemma ind {b : ℝ} (lb : 0 ≤ b) (ub : b ≤ 1) (x : ℝ) :
    I b x = if Int.fract x < b then 1 else 0 := by
  have h := Int.fract_nonneg x
  have h' := Int.fract_lt_one x
  unfold I D
  split
  · have e : Int.fract (x-b) = Int.fract x-b+1 := by
      rw [← Int.fract_eq_self.mpr (show 0 ≤ Int.fract x-b+1 ∧ Int.fract x-b+1 < 1 by constructor <;> linarith)]
      exact Int.fract_eq_fract.mpr ⟨⌊x⌋-1,by push_cast;rw [Int.fract];ring⟩
    linarith
  · have e : Int.fract (x-b) = Int.fract x-b := by
      rw [← Int.fract_eq_self.mpr (show 0 ≤ Int.fract x-b ∧ Int.fract x-b < 1 by constructor <;> linarith)]
      exact Int.fract_eq_fract.mpr ⟨⌊x⌋,by rw [Int.fract];ring⟩
    linarith
lemma avg (b x : ℝ) (d : ℕ) :
    ∑ i ∈ range d, D b (x+i/(d:ℝ)) = D (d*b) (d*x) := by
  have e (i : ℕ) : D b (x+i/(d:ℝ)) =
      (⌊x+i/(d:ℝ)⌋ : ℝ) - ↑⌊x-b+i/(d:ℝ)⌋ - b := by
    unfold D Int.fract
    rw [add_sub_right_comm x]
    ring
  simp_rw [e]
  rw [sum_sub_distrib,sum_sub_distrib,← Int.cast_sum,← Int.cast_sum,Int.sum_floor_add_div,
    Int.sum_floor_add_div,sum_const,card_range,nsmul_eq_mul]
  unfold D Int.fract
  rw [mul_sub]
  ring
lemma bd (b x : ℝ) : |D b x| ≤ 1 := by
  unfold D
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg x,Int.fract_lt_one x,
    Int.fract_nonneg (x-b),Int.fract_lt_one (x-b)]
lemma bounded {f : ℝ → ℝ} (h : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_const (c := (1:ℝ))).mono_fun h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using hb x)
lemma intF (n : ℕ) (t : ℝ) :
    IntervalIntegrable (fun x : ℝ => Int.fract (n*x+t)) volume 0 1 := by
  apply bounded
  · fun_prop
  intro x
  rw [abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le
lemma intD (n : ℕ) (b t : ℝ) :
    IntervalIntegrable (fun x : ℝ => D b (n*x+t)) volume 0 1 := by
  apply bounded _ (fun _ => bd _ _)
  unfold D
  fun_prop
lemma intK (n : ℕ) (b t : ℝ) (m : ℕ) (c s : ℝ) :
    IntervalIntegrable (fun x : ℝ => D b (n*x+t)*D c (m*x+s)) volume 0 1 := by
  apply bounded
  · unfold D;fun_prop
  intro x
  rw [abs_mul]
  exact mul_le_one₀ (bd _ _) (abs_nonneg _) (bd _ _)
lemma shift {f : ℝ → ℝ} (hf : Function.Periodic f 1) (w : ℝ) :
    (∫ x in (0:ℝ)..1, f (x+w)) = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ)]
  simpa using hf.intervalIntegral_add_eq w 0
lemma zero {n : ℕ} (hn : 0 < n) (b t : ℝ) :
    (∫ x in (0:ℝ)..1, D b (n*x+t)) = 0 := by
  have h : Function.Periodic (fun x : ℝ => Int.fract (n*x+t)) 1 := by
    intro x
    dsimp
    rw [show (n:ℝ)*(x+1)+t = n*x+t+n by ring,Int.fract_add_natCast]
  have e := shift h (-b/n)
  have g (x : ℝ) : n*(x+ -b/n)+t = n*x+t-b := by
    have : (n:ℝ) ≠ 0 := by positivity
    field_simp;ring
  simp only [g] at e
  unfold D
  have i := intF n (t-b)
  simp only [← add_sub_assoc] at i
  rw [intervalIntegral.integral_sub i (intF n t),e,sub_self]
def K (n : ℕ) (b t : ℝ) (m : ℕ) (c s : ℝ) :=
  ∫ x in (0:ℝ)..1, D b (n*x+t)*D c (m*x+s)
lemma symmetry (n : ℕ) (b t : ℝ) (m : ℕ) (c s : ℝ) :
    K n b t m c s = K m c s n b t := by
  unfold K; simp_rw [mul_comm (D b _)]
lemma scale (n m d : ℕ) (b t c s w : ℝ) (u v : ℤ)
    (h : n*w = 1/(d:ℝ)+u) (g : m*w = (v:ℝ)) :
    d * K n b t m c s = K (d*n) (Int.fract (d*b)) (d*t) m c s := by
  let f := fun x : ℝ => D b (n*x+t)*D c (m*x+s)
  have per : Function.Periodic f 1 := by
    intro x
    dsimp [f]
    rw [show n*(x+1)+t = n*x+t+↑(n:ℤ) by push_cast;ring,
        show m*(x+1)+s = m*x+s+↑(m:ℤ) by push_cast;ring,trans,trans]
  let q := fun (i : ℕ) (x : ℝ) => D b (n*x+(t+i/(d:ℝ)))*D c (m*x+s)
  have e (i : ℕ) : (∫ x in (0:ℝ)..1, q i x) = K n b t m c s := by
    have a (x : ℝ) : q i x = f (x+i*w) := by
      dsimp [q,f]
      rw [show n*(x+i*w)+t = n*x+(t+i/(d:ℝ))+↑((i:ℤ)*u) by
            push_cast;rw [mul_add,mul_left_comm (n:ℝ) (i:ℝ),h];ring,
          show m*(x+i*w)+s = m*x+s+↑((i:ℤ)*v) by
            push_cast;rw [mul_add,mul_left_comm (m:ℝ) (i:ℝ),g];ring,trans,trans]
    simp_rw [a]
    exact shift per _
  have total (x : ℝ) : ∑ i ∈ range d, q i x =
      D (Int.fract (d*b)) ((↑(d*n : ℕ):ℝ)*x+d*t)*D c (m*x+s) := by
    dsimp [q]
    rw [← sum_mul,reduce,Nat.cast_mul,mul_assoc (d:ℝ),← mul_add,← avg]
    simp_rw [add_assoc ((n:ℝ)*x) t]
  calc
    _ = ∑ i ∈ range d, K n b t m c s := by simp
    _ = ∑ i ∈ range d, ∫ x in (0:ℝ)..1, q i x := by simp_rw [e]
    _ = ∫ x in (0:ℝ)..1, ∑ i ∈ range d, q i x :=
      (intervalIntegral.integral_finsetSum (f := q) (fun i _ => intK _ _ _ _ _ _)).symm
    _ = _ := by simp_rw [total];rfl
def J (n : ℕ) (b t : ℝ) (m : ℕ) (c s : ℝ) :=
  ∫ x in (0:ℝ)..1, I b (n*x+t)*I c (m*x+s)
lemma mass {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (b t c s : ℝ) :
    J n b t m c s = b*c + K n b t m c s := by
  have e (x y : ℝ) : I b x * I c y = b*c + b*D c y + D b x*c + D b x*D c y := by
    unfold I;ring
  have a := (intD m c s).const_mul b
  have z := (intD n b t).mul_const c
  unfold J K
  simp_rw [e]
  rw [intervalIntegral.integral_add ((intervalIntegrable_const.add a).add z) (intK _ _ _ _ _ _),
    intervalIntegral.integral_add (intervalIntegrable_const.add a) z,
    intervalIntegral.integral_add intervalIntegrable_const a,intervalIntegral.integral_const_mul b (fun x : ℝ => D c (m*x+s)),
    intervalIntegral.integral_mul_const c (fun x : ℝ => D b (n*x+t)),zero hm,zero hn,intervalIntegral.integral_const]
  simp
lemma intJ (n m : ℕ) {b c : ℝ} (h : 0 ≤ b) (h' : b ≤ 1) (k : 0 ≤ c) (k' : c ≤ 1) (t s : ℝ) :
    IntervalIntegrable (fun x : ℝ => I b (n*x+t)*I c (m*x+s)) volume 0 1 := by
  apply bounded
  · unfold I D;fun_prop
  intro x
  rw [ind h h',ind k k']
  split_ifs <;> norm_num
def E (n : ℕ) (b t c s x : ℝ) := I b (n*x+t)+I c (n*x+s)-1
lemma intE (n : ℕ) (b t c s : ℝ) : IntervalIntegrable (E n b t c s) volume 0 1 :=
  ((intervalIntegrable_const.add (intD n b t)).add
    (intervalIntegrable_const.add (intD n c s))).sub intervalIntegrable_const
lemma massE {n : ℕ} (hn : 0 < n) (b t c s : ℝ) :
    (∫ x in (0:ℝ)..1, E n b t c s x) = b+c-1 := by
  unfold E I
  rw [intervalIntegral.integral_sub ((intervalIntegrable_const.add (intD n b t)).add
    (intervalIntegrable_const.add (intD n c s))) intervalIntegrable_const,
    intervalIntegral.integral_add (intervalIntegrable_const.add (intD n b t))
      (intervalIntegrable_const.add (intD n c s)),
    intervalIntegral.integral_add intervalIntegrable_const (intD n b t),
    intervalIntegral.integral_add intervalIntegrable_const (intD n c s)]
  simp [zero hn,intervalIntegral.integral_const]
lemma low {n : ℕ} (hn : 0 < n) {b c : ℝ} (h : 0 ≤ b) (h' : b ≤ 1)
    (k : 0 ≤ c) (k' : c ≤ 1) (t s : ℝ) : max 0 (b+c-1) ≤ J n b t n c s := by
  unfold J
  apply max_le
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro x _
    rw [ind h h',ind k k']
    split_ifs <;> norm_num
  rw [← massE hn b t c s]
  apply intervalIntegral.integral_mono_on zero_le_one (intE _ _ _ _ _) (intJ _ _ h h' k k' _ _)
  intro x _
  unfold E
  rw [ind h h',ind k k']
  split_ifs <;> norm_num
lemma attain {n : ℕ} (hn : 0 < n) {b c : ℝ} (h : 0 ≤ b) (h' : b ≤ 1)
    (k : 0 ≤ c) (k' : c ≤ 1) (t : ℝ) : J n b t n c (t-b) = max 0 (b+c-1) := by
  have a (x : ℝ) (hx : Int.fract x < b) : Int.fract (x-b) = Int.fract x-b+1 := by
    have e := ind h h' x
    unfold I D at e
    rw [ite_eq_left hx] at e
    linarith
  have z (x : ℝ) (hx : ¬ Int.fract x < b) : Int.fract (x-b) = Int.fract x-b := by
    have e := ind h h' x
    unfold I D at e
    rw [ite_eq_right hx] at e
    linarith
  unfold J
  rcases le_total (b+c-1) 0 with e|e
  · rw [max_eq_left e]
    have y (x : ℝ) : I b x * I c (x-b) = 0 := by
      rw [ind h h',ind k k']
      split_ifs with hx hy <;> try norm_num
      linarith [a x hx,Int.fract_nonneg x]
    simp_rw [← add_sub_assoc,y]
    simp
  rw [max_eq_right e,← massE hn b t c (t-b)]
  have y (x : ℝ) : I b x * I c (x-b) = I b x + I c (x-b)-1 := by
    rw [ind h h',ind k k']
    split_ifs with hx hy <;> try norm_num
    linarith [z x hx,Int.fract_lt_one x]
  unfold E
  simp_rw [← add_sub_assoc,y]
lemma bridge {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {b c : ℝ}
    (h : 0 ≤ b) (h' : b ≤ 1) (k : 0 ≤ c) (k' : c ≤ 1) (t s : ℝ) :
    (volume ({x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧ Int.fract (n*x+t) < b} ∩
      {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧ Int.fract (m*x+s) < c})).toReal =
    b*c + K n b t m c s := by
  let A := {x : ℝ | Int.fract (n*x+t) < b ∧ Int.fract (m*x+s) < c}
  have ma : MeasurableSet A :=
    (measurableSet_lt (show Measurable (fun x : ℝ => Int.fract (n*x+t)) by fun_prop) measurable_const).inter (measurableSet_lt (show Measurable (fun x : ℝ => Int.fract (m*x+s)) by fun_prop) measurable_const)
  have e (x : ℝ) : I b (n*x+t)*I c (m*x+s) = A.indicator (1 : ℝ → ℝ) x := by
    rw [ind h h',ind k k']
    simp only [Set.indicator,A,Set.mem_setOf_eq,Pi.one_apply]
    split_ifs <;> simp_all
  rw [← mass hn hm]
  unfold J
  simp_rw [e]
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,
    integral_indicator_one ma,Measure.real,Measure.restrict_apply ma]
  congr 2
  ext x
  simp only [Set.mem_inter_iff,Set.mem_setOf_eq,A];tauto
lemma pair {n m a d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ha : a*Nat.gcd n m = n) (hd : d*Nat.gcd n m = m) (b t c s : ℝ) :
    K n b t m c s =
    K (d*n) (Int.fract (d*b)) (d*t) (d*n) (Int.fract (a*c)) (a*s) / (a*d : ℝ) := by
  have han : 0 < a := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at ha;omega)
  have hdn : 0 < d := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at hd;omega)
  have align : a*m=d*n := by
    calc
      a*m = a*(d*Nat.gcd n m) := congrArg (a*·) hd.symm
      _ = d*n := by rw [mul_left_comm,ha]
  let u := Nat.gcdA n m
  let v := Nat.gcdB n m
  have bz : (Nat.gcd n m : ℝ) = (n:ℝ)*u+(m:ℝ)*v := by
    exact_mod_cast Nat.gcd_eq_gcd_ab n m
  have ar : (a:ℝ)*(Nat.gcd n m : ℝ) = n := by exact_mod_cast ha
  have dr : (d:ℝ)*(Nat.gcd n m : ℝ) = m := by exact_mod_cast hd
  rw [bz] at ar dr
  have hu : (n:ℝ)*((u:ℝ)/m) = 1/(d:ℝ)+↑(-v) := by
    push_cast;field_simp;linarith
  have hv : (m:ℝ)*((v:ℝ)/n) = 1/(a:ℝ)+↑(-u) := by
    push_cast;field_simp;linarith
  have H := scale n m d b t c s ((u:ℝ)/m) (-v) u hu (by field_simp)
  have G := scale m (d*n) a c s (Int.fract (d*b)) (d*t) ((v:ℝ)/n) (-u) (d*v)
    hv (by push_cast;field_simp)
  rw [align,symmetry (d*n) (Int.fract (a*c)),← symmetry (d*n) (Int.fract (d*b)) (d*t) m c s,← H] at G
  rw [← G]
  field_simp
end Arc85
open Arc85

private theorem localHpz85sArcs : (by
  classical
  exact
    let mu := fun S : Set ℝ => (MeasureTheory.volume S).toReal
    let bad := fun (n : ℕ) (b t : ℝ) => {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧ Int.fract ((n:ℝ)*x+t) < b}
    let F := fun (n m : ℕ) (b c : ℝ) =>
      let a : ℝ := ↑(n / Nat.gcd n m)
      let d : ℝ := ↑(m / Nat.gcd n m)
      let u := Int.fract (d*b)
      let v := Int.fract (a*c)
      b*c + (max 0 (u+v-1) - u*v)/(a*d)
    ∀ (n m : ℕ) (b c t : ℝ), 0 < n → 0 < m → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      IsLeast {z : ℝ | ∃ s : ℝ, z = mu (bad n b t ∩ bad m c s)} (F n m b c)) := by
  classical
  intro mu bad F n m b c t hn hm h h' k k'
  let a := n / Nat.gcd n m
  let d := m / Nat.gcd n m
  have ha : a * Nat.gcd n m = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
  have hd : d * Nat.gcd n m = m := Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
  have han : 0 < a := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at ha;omega)
  have hdn : 0 < d := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at hd;omega)
  have hn' : 0 < d*n := Nat.mul_pos hdn hn
  let u := Int.fract (d*b)
  let v := Int.fract (a*c)
  have hu : 0 ≤ u := Int.fract_nonneg _
  have hu' : u ≤ 1 := (Int.fract_lt_one _).le
  have hv : 0 ≤ v := Int.fract_nonneg _
  have hv' : v ≤ 1 := (Int.fract_lt_one _).le
  have e (s : ℝ) : mu (bad n b t ∩ bad m c s) =
      b*c + (J (d*n) u (d*t) (d*n) v (a*s) - u*v) / (a*d : ℝ) := by
    rw [mass hn' hn',add_sub_cancel_left]
    exact (bridge hn hm h h' k k' t s).trans (congrArg (fun x => b*c+x) (pair hn hm ha hd b t c s))
  change IsLeast _ (b*c + (max 0 (u+v-1)-u*v)/(a*d : ℝ))
  constructor
  · refine ⟨(d*t-u)/a,?_⟩
    rw [e,mul_div_cancel₀ _ (show (a:ℝ) ≠ 0 by positivity),attain hn' hu hu' hv hv']
  rintro z ⟨s,rfl⟩
  rw [e]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (sub_le_sub_right (low hn' hu hu' hv hv' (d*t) (a*s)) _) (by positivity)) _

open Finset
namespace Phase85
lemma family {k : ℕ} (p : Fin k → Fin k)
    (r : Fin k → ℝ) (R : Fin k → ℝ → ℝ → Prop) (h : ∀ i x, ∃ y, R i y x) :
    ∃ t : Fin k → ℝ, (∀ i, p i = i → t i = r i) ∧ ∀ i, p i < i → R i (t i) (t (p i)) := by
  classical
  choose f hf using h
  let F := fun (i : Fin k) (g : ∀ j : Fin k, j < i → ℝ) =>
    if e : p i < i then f i (g (p i) e) else r i
  let w : WellFounded ((· < ·) : Fin k → Fin k → Prop) := wellFounded_lt
  let t : Fin k → ℝ := w.fix F
  have eq (i : Fin k) : t i = if p i < i then f i (t (p i)) else r i := by
    unfold t
    rw [WellFounded.fix_eq]
    dsimp [F]
  refine ⟨t,fun i hi => ?_,fun i hi => ?_⟩
  · rw [eq i,ite_eq_right (not_lt.mpr hi.ge)]
  · rw [eq i,ite_eq_left hi]
    exact hf _ _
end Phase85

theorem Conjectures.Goldbach.Hpz85sForest : (by
  classical
  exact
    let mu := fun S : Set ℝ => (MeasureTheory.volume S).toReal
    let bad := fun (n : ℕ) (b t : ℝ) => {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧ Int.fract ((n:ℝ)*x+t) < b}
    let F := fun (n m : ℕ) (b c : ℝ) =>
      let a : ℝ := ↑(n / Nat.gcd n m)
      let d : ℝ := ↑(m / Nat.gcd n m)
      let u := Int.fract (d*b)
      let v := Int.fract (a*c)
      b*c + (max 0 (u+v-1) - u*v)/(a*d)
    ∀ (k : ℕ) (n : Fin k → ℕ) (b : Fin k → ℝ) (p : Fin k → Fin k),
      (∀ i, 0 < n i ∧ 0 ≤ b i ∧ b i ≤ 1) → (∀ i, p i ≤ i) →
      let E := Finset.univ.filter fun i => p i < i
      let L := ∑ i ∈ E, F (n i) (n (p i)) (b i) (b (p i))
      ∀ r : Fin k → ℝ,
        IsLeast {z : ℝ | ∃ t : Fin k → ℝ, (∀ i, p i = i → t i = r i) ∧
          z = ∑ i ∈ E, mu (bad (n i) (b i) (t i) ∩ bad (n (p i)) (b (p i)) (t (p i)))} L) := by
  classical
  intro mu bad F k n b p hn hp E L r
  have pair (i j : Fin k) (t : ℝ) :
      IsLeast {z : ℝ | ∃ s : ℝ, z = mu (bad (n i) (b i) t ∩ bad (n j) (b j) s)}
        (F (n i) (n j) (b i) (b j)) :=
    localHpz85sArcs _ _ _ _ t (hn i).1 (hn j).1 (hn i).2.1
      (hn i).2.2 (hn j).2.1 (hn j).2.2
  have sym (i j : Fin k) : F (n j) (n i) (b j) (b i) = F (n i) (n j) (b i) (b j) := by
    dsimp [F]
    rw [Nat.gcd_comm (n j) (n i)]
    congr 1
    · exact mul_comm _ _
    congr 1
    · rw [add_comm (Int.fract _) (Int.fract _),mul_comm (Int.fract _) (Int.fract _)]
    · exact mul_comm _ _
  constructor
  · obtain ⟨t,root,edge⟩ := Phase85.family p r (fun i y x =>
        F (n i) (n (p i)) (b i) (b (p i)) =
          mu (bad (n i) (b i) y ∩ bad (n (p i)) (b (p i)) x)) (by
        intro i x
        obtain ⟨y,e⟩ := (pair (p i) i x).1
        exact ⟨y,by rw [Set.inter_comm,← e,sym (p i) i]⟩)
    exact ⟨t,root,sum_congr rfl fun i hi => edge i (mem_filter.mp hi).2⟩
  rintro z ⟨t,_,rfl⟩
  apply sum_le_sum
  intro i hi
  exact (pair i (p i) (t i)).2 ⟨t (p i),rfl⟩
