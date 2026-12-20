import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Rates

/- Evaluation of polynomial tests and their integral contributions. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Guide

def payoff (d : Guide) (g : Mark) (m : ℕ) (L : List ℕ) (b : Bool) : ℕ → ℝ
  | 0 => d.basePay g m L
  | r+1 => d.portionPay g m L b r

def openTo (d : Guide) (b : Bool) (r : ℕ) :=
  decide (d ≠ .thin ∨ b = true ∧ 0 < r)

def possible (d : Guide) (L : List ℕ) : Bool :=
  match d with
  | .single i | .linked i => decide (i ∈ L)
  | _ => true

def accepted (d : Guide) (g : Mark) (L : List ℕ) (b : Bool) (r : ℕ) :=
  d.possible L && d.openTo b r && d.admits g L r

variable {d : Guide} {L : List ℕ} {m r i : ℕ} {b : Bool} {g : Mark}

lemma uses_of_possible (h : d.possible L) : d.uses L := by
  cases d <;> simp_all only [possible,uses,decide_eq_true_eq]

lemma suitable_zero (h : d.openTo b 0) : d.Suitable 0 (.clear 0) (.clear 0) := by
  have hn := of_decide_eq_true h
  exact ⟨by decide,fun he => False.elim (by simp [he] at hn),fun _ => rfl⟩

lemma suitable_carry (hi : i ≤ r) (h : d.openTo b (r+1)) (hd : d.carrying) :
    d.Suitable (r+1) (.mark b (r-i) 0) (.clear i) := by
  refine ⟨by simp only [Tint.limit];omega,?_,?_⟩
  · intro he
    have hb := ((of_decide_eq_true h).resolve_left (not_not.mpr he)).1
    subst b
    exact ⟨⟨_,rfl⟩,by simp [Tint.limit,hi]⟩
  intro he
  simp [he,carrying] at hd

lemma suitable_behind (hi : i ≤ r) (hd : ¬d.carrying = true) :
    d.Suitable (r+1) (.clear 0) (.mark b (r-i) i) := by
  refine ⟨by simp [Tint.limit,hi],?_,fun _ => rfl⟩
  intro he
  simp [he,carrying] at hd

lemma post (a : Rates) (hs : sorted L) (hh : ∀ i ∈ L, 3 ≤ i)
    (hm : Even m) (hl : L.length+r ≤ 10) (hc : reduction 3 m L.length ≤ 1/2)
    (hp : d.accepted (a.mark L b r) L b r) :
    Credit (a.row L b r) (d.payoff (a.mark L b r) m L b r) := by
  simp only [accepted,Bool.and_eq_true] at hp
  have hd := uses_of_possible hp.1.1
  cases r with
  | zero =>
    exact base_credit hd hs (valid hd hs hh hm hl hc (suitable_zero hp.1.2) hp.2)
  | succ r =>
    apply portion_credit hd hs
    intro i hi
    rw [chip]
    split
    next h => exact valid hd hs hh hm hl hc (suitable_carry hi hp.1.2 h) hp.2
    next h => exact valid hd hs hh hm hl hc (suitable_behind hi h) hp.2
end Guide
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
def grid : ℕ := 1200000
def unit : ℝ := cell.val / grid
lemma scale_pos : 0 < unit := by norm_num [unit,cell,grid]
lemma cell_unit : cell.val = unit*grid := by norm_num [unit,grid]
lemma grain_unit : h = unit*(3*grid) := by norm_num [h,grain,unit,grid]; ring
lemma fine_unit : fine = unit*1739820 := by norm_num [fine,unit,grid]; ring

lemma scale_cut (x y : ℝ) (n : ℕ) :
    cap (unit*x) n (unit*y) = unit^n * cap x n y := by
  simp only [cap,mul_le_mul_iff_right₀ scale_pos]
  split
  · rw [← mul_sub,mul_pow,mul_div_assoc]
  rw [mul_zero]

lemma scale_upper (s : ℝ) (m : ℕ) (t : ℝ) (n : ℕ) (a b q : ℝ) :
    upperPrimitive (unit*s) m (unit*t) n (unit*a) b (unit*q) =
      unit^(m+n)*upperPrimitive s m t n a b q := by
  simp only [upperPrimitive,show unit*a-b*(unit*q)=unit*(a-b*q) by ring,
    mul_le_mul_iff_right₀ scale_pos]
  split
  · rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hi := mem_range.mp hj
    rw [scale_cut,scale_cut,show m+n=(n-j)+(m+j) by omega,pow_add]
    ring
  split
  · rw [←mul_sub,mul_div_assoc,scale_cut]
    ring
  rw [mul_zero]

def full (r : Role) (s : ℝ) (m : ℕ) (t : ℝ) (n : ℕ) :=
  let F := upperPrimitive s m t n
  match r with
  | .basic => F 34800000 1 34800000
  | .thin => F 34800000 0 1739820
  | .block => F 27839760 0 8699970
  | .wide =>
      F 34800000 1 6960240 + (F 27839760 0 8699970 - F 27839760 0 6960240) +
      (F 62639640 4 9279880 - F 62639640 4 8699970) +
      (F 34800000 1 34800000 - F 34800000 1 9279880)

lemma origin_zero {s q : ℝ} (hs : 0 ≤ s) (hq : q < 0) (m : ℕ) (t : ℝ) (n : ℕ) (a b : ℝ) :
    upperPrimitive s m t n a b q = 0 := by
  have hn : ¬s ≤ q := not_le.mpr (hq.trans_le hs)
  rw [upperPrimitive]
  split
  · simp [cap,hn]
  next h =>
    split
    next hb =>
      have hz : ¬s ≤ (a-t)/b := by
        rw [le_div_iff₀ hb]
        have hu := mul_lt_mul_of_pos_right (hq.trans_le hs) hb
        linarith
      simp [cap,hz]
    rfl

def charge (r : Role) (L R : Shape) :=
  let F := bridgeValue L R
  match r with
  | .basic => F (face-1) face face 1
  | .thin => F (face-1) fine face 0
  | .block => F (face-1) pivot edge 0
  | .wide => F (face-1) floorR face 1 + F floorR pivot edge 0 +
    F pivot rim line 4 + F rim face face 1

lemma cut_nn (L : Shape) : 0 ≤ Columns.cut L := by
  induction L with
  | nil => exact le_rfl
  | cons k L ih => exact add_nonneg k.pos ih

lemma charge_eq (r : Role) (L R : Shape) :
    charge r L R = unit^(degree L+degree R) *
      full r (Columns.cut L / unit) (degree L) (Columns.cut R / unit) (degree R) := by
  have hx : face-1 < 0 := by norm_num [face,cell]
  have ha : face = unit*34800000 := by norm_num [unit,grid,face]; ring
  have hb : edge = unit*27839760 := by norm_num [unit,grid,edge]; ring
  have hc : line = unit*62639640 := by norm_num [unit,grid,line]; ring
  have hd : floorR = unit*6960240 := by rw [floorR,ha,hb]; ring
  have he : pivot = unit*8699970 := by rw [pivot,hc,hb]; ring
  have hf : rim = unit*9279880 := by rw [rim,hc,ha]; ring
  have hh (a b q : ℝ) :
      upperPrimitive (Columns.cut L) (degree L) (Columns.cut R) (degree R) (unit*a) b (unit*q) =
      unit^(degree L+degree R) *
        upperPrimitive (Columns.cut L/unit) (degree L) (Columns.cut R/unit) (degree R) a b q := by
    rw [←scale_upper,mul_div_cancel₀ _ scale_pos.ne',mul_div_cancel₀ _ scale_pos.ne']
  cases r <;> simp only [charge,bridgeValue,origin_zero (cut_nn L) hx,full] <;>
    simp only [hd,he,hf,fine_unit,ha,hb,hc,hh] <;> ring
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
def sample (R : Program) (F : Volume) (s : ℝ) (m : ℕ) :=
  traceFn (fun x i => unit^i * F (s+x/unit) (m+i)) R

lemma sample_add (R S : Program) (F : Volume) (s : ℝ) (m : ℕ) :
    sample (R++S) F s m = sample R F s m + sample S F s m := trace_append ..

lemma sample_mult (R : Program) (F : Volume) (s c : ℝ) (m : ℕ) :
    sample (mult c R) F s m = c*sample R F s m := trace_mult ..

lemma sample_front (R : Program) (k : Knot) (F : Volume) (s c : ℝ) (m : ℕ) :
    sample (front c k R) F s m =
      c * unit^(k.n+1) * sample R F (s+k.t/unit) (m+(k.n+1)) := by
  induction R with
  | nil => simp [sample,front,traceFn]
  | cons p R ih =>
    rcases p with ⟨v,L⟩
    change sample ((c*v,k::L)::front c k R) F s m = _
    unfold sample at ih ⊢
    rw [traceFn,traceFn,ih,Columns.cut,degree]
    simp only [add_div,add_assoc,add_comm (degree L) (k.n+1),pow_add]
    ring

lemma sample_nil (R : Program) (F : Volume) :
    sample R F 0 0 = traceFn (fun s n => unit^n * F (s/unit) n) R := by
  simp only [sample,zero_add]

lemma sample_cons (v : ℝ) (L : Shape) (R : Program) (F : Volume) :
    sample ((v,L)::R) F 0 0 =
      v * (unit^(degree L)*F (Columns.cut L/unit) (degree L)) + sample R F 0 0 := by
  rw [sample_nil,sample_nil,traceFn]

lemma sample_shape (r : Role) (L : Shape) (S : Program) :
    unit^(degree L) * sample S (full r (Columns.cut L/unit) (degree L)) 0 0 =
      match r with
      | .basic => basisGain (face-1) face face 1 L S
      | .thin => basisGain (face-1) fine face 0 L S
      | .block => basisGain (face-1) pivot edge 0 L S
      | .wide => basisGain (face-1) floorR face 1 L S + basisGain floorR pivot edge 0 L S +
          basisGain pivot rim line 4 L S + basisGain rim face face 1 L S := by
  induction S with
  | nil => cases r <;> simp [basisGain,sample,traceFn]
  | cons p S ih =>
    obtain ⟨v,R⟩ := p
    have hh := charge_eq r L R
    rw [pow_add] at hh
    rw [sample_cons]
    cases r <;> simp only [basisGain,charge] at * <;> linarith only [ih,congrArg (v * ·) hh]

lemma sample_pair (r : Role) (P Q : Program) :
    sample P (fun s m => sample Q (full r s m) 0 0) 0 0 = costed r P Q := by
  induction P with
  | nil => cases r <;> simp [costed,dualGain,sample,traceFn]
  | cons p P ih =>
    obtain ⟨v,L⟩ := p
    rw [sample_cons,sample_shape,ih]
    cases r <;> simp only [costed,dualGain]
    ring

abbrev Loader := IVolume → IVolume
def Codes (f : IVolume) (F : Volume) (n : ℕ) (D : ℝ) :=
  ∀ s i, i ≤ n → (f s i:ℝ) = D * F s i

def Records (op : Loader) (R : Program) (k : ℕ) (W : ℝ) :=
  ∀ {f F n D}, Codes f F (n+k) D → Codes (op f) (sample R F) n (D*W)

variable {f : IVolume} {F : Volume} {n u v : ℕ} {D : ℝ}

lemma Codes.limit (h : Codes f F n D) (hn : u ≤ n) : Codes f F u D :=
  fun s i hi => h s i (hi.trans hn)

lemma Records.limit {op : Loader} {R : Program} (h : Records op R u D) (hn : u ≤ v) :
    Records op R v D := fun hf => h (Codes.limit hf (Nat.add_le_add_left hn _))
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
structure Word where
  lit : ℤ
  size : ℤ


def Word.const (a : ℤ) : Word := ⟨a, |a|⟩
def Word.add (x y : Word) : Word := ⟨x.lit+y.lit,x.size+y.size⟩
def Word.sub (x y : Word) : Word := ⟨x.lit-y.lit,x.size+y.size⟩
def Word.mul (x y : Word) : Word := ⟨x.lit*y.lit,x.size*y.size⟩
def Word.times (a : ℤ) (x : Word) : Word := ⟨a*x.lit,|a| *x.size⟩
def Word.spot (B : ℤ) (i : ℕ) : Word := ⟨B^i,1⟩
def Word.tally (f : ℕ → Word) : ℕ → Word
  | 0 => ⟨0,0⟩
  | n+1 => (tally f n).add (f n)

def Lock (B : ℤ) (d : ℕ) (p z c : ℤ) :=
  ∃ l h : ℤ, p = l + z * B^d + h * B^(d+1) ∧
    |l| * B ≤ c * B^d ∧ |z| ≤ c

variable {B p q z w c e : ℤ} {d : ℕ}

lemma Lock.zero (B : ℤ) (d : ℕ) : Lock B d 0 0 0 :=
  ⟨0,0,by simp,by simp,by simp⟩

lemma Lock.scale (hz : Lock B d p z c) (a : ℤ) : Lock B d (a*p) (a*z) (|a| *c) := by
  obtain ⟨l,h,hp,hl,hz⟩ := hz
  refine ⟨a*l,a*h,by rw [hp];ring,?_,?_⟩
  · rw [abs_mul,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

lemma Lock.add (hb : 0 ≤ B) (hz : Lock B d p z c) (hw : Lock B d q w e) :
    Lock B d (p+q) (z+w) (c+e) := by
  obtain ⟨l,h,hp,hl,hz⟩ := hz
  obtain ⟨r,k,hq,hr,hw⟩ := hw
  refine ⟨l+r,h+k,by rw [hp,hq];ring,?_,(abs_add_le ..).trans (add_le_add hz hw)⟩
  refine (mul_le_mul_of_nonneg_right (abs_add_le ..) hb).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add hl hr

lemma Lock.sub (hb : 0 ≤ B) (hz : Lock B d p z c) (hw : Lock B d q w e) :
    Lock B d (p-q) (z-w) (c+e) := by
  simpa only [neg_one_mul,abs_neg,abs_one,one_mul,sub_eq_add_neg] using
    hz.add hb (hw.scale (-1))

lemma Lock.spot (hb : 1 ≤ B) (d i : ℕ) :
    Lock B d (B^i) (if i=d then 1 else 0) 1 := by
  rcases lt_trichotomy i d with h|h|h
  · rw [ite_eq_right h.ne]
    refine ⟨B^i,0,by ring,?_,by decide⟩
    rw [abs_of_nonneg (pow_nonneg (by omega : 0 ≤ B) _),←pow_succ,one_mul]
    exact pow_le_pow_right₀ hb h
  · subst i
    rw [ite_eq_left rfl]
    exact ⟨0,0,by ring,by simp [show 0 ≤ B^d by positivity],by simp⟩
  rw [ite_eq_right h.ne']
  refine ⟨0,B^(i-(d+1)),?_,by simp [show 0 ≤ B^d by positivity],by decide⟩
  rw [←pow_add,Nat.sub_add_cancel h]
  ring

def read (B : ℤ) (d : ℕ) (p : ℤ) := ((p + B^d * (B/2)) / B^d + 0) % B - B/2

lemma Lock.read_eq (hb : 1 ≤ B) (hz : Lock B d p z c) (ht : 2*c < B) :
    read B d (p + B^d/2) = z := by
  obtain ⟨l,h,hp,hl,hz⟩ := hz
  have hb' : 0 < B := by omega
  have hp' : 0 < B^d := pow_pos hb' _
  have hl' : 2*|l| < B^d := by
    apply lt_of_mul_lt_mul_right _ hb'.le
    linarith only [hl,mul_lt_mul_of_pos_right ht hp']
  have h₁ := le_abs_self l
  have h₂ := neg_le_abs l
  have h₃ := abs_le.mp hz
  have hq : (l+B^d/2) / B^d = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hw : (z+B/2) % B = z+B/2 := Int.emod_eq_of_lt (by omega) (by omega)
  have hv : p + B^d/2 + B^d*(B/2) = (l+B^d/2) + (z+B/2 + h*B)* B^d := by
    rw [hp,pow_succ]
    ring
  rw [read,hv,Int.add_mul_ediv_right _ _ hp'.ne',hq,zero_add,add_zero,Int.add_mul_emod_self_right,hw]
  ring
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
def Links (B : ℤ) (d : ℕ) (X Y : Word) (z : ℤ) :=
  Lock B d (X.lit*Y.lit) z (X.size*Y.size)

variable {B p q z w : ℤ} {d : ℕ} {X Y Z : Word}
lemma Links.symm (h : Links B d X Y z) : Links B d Y X z := by
  unfold Links
  rw [mul_comm Y.lit,mul_comm Y.size]
  exact h

lemma Links.add (hb : 0 ≤ B) (h : Links B d X Y z) (h' : Links B d X Z w) :
    Links B d X (Y.add Z) (z+w) := by
  simp only [Links,Word.add,mul_add]
  exact Lock.add hb h h'

lemma Links.sub (hb : 0 ≤ B) (h : Links B d X Y z) (h' : Links B d X Z w) :
    Links B d X (Y.sub Z) (z-w) := by
  simp only [Links,Word.sub,mul_add,mul_sub]
  exact Lock.sub hb h h'

lemma Links.scale (h : Links B d X Y z) (a : ℤ) :
    Links B d X (Word.times a Y) (a*z) := by
  simp only [Links,Word.times,mul_left_comm X.lit a,mul_left_comm X.size |a|]
  exact Lock.scale h a

lemma Links.move (h : Links B d (X.mul Y) Z z) : Links B d X (Y.mul Z) z := by
  simp only [Links,Word.mul,mul_assoc] at h ⊢
  exact h

lemma Links.tally (hb : 0 ≤ B) (f : ℕ → Word) (v : ℕ → ℤ) (n : ℕ)
    (h : ∀ i < n, Links B d X (f i) (v i)) :
    Links B d X (Word.tally f n) (∑ i ∈ range n, v i) := by
  induction n with
  | zero =>
    simp only [Word.tally,Links,mul_zero,range_zero,sum_empty]
    exact Lock.zero _ _
  | succ n ih =>
    rw [Word.tally,sum_range_succ]
    exact Links.add hb (ih (fun i hi => h i (by omega))) (h n (by omega))

lemma Links.pair (hb : 1 ≤ B) (d i j : ℕ) :
    Links B d (Word.spot B i) (Word.spot B j) (if i+j=d then 1 else 0) := by
  simp only [Links,Word.spot,one_mul,←pow_add]
  exact Lock.spot hb d _

def location (n a i : ℕ) := a*(n+1)+i

def chart (B : ℤ) (l n : ℕ) (f : ℕ → ℕ → ℤ) :=
  Word.tally (fun a => Word.tally
    (fun i => Word.times (f a i) (Word.spot B (location n l n - location n a i))) (n+1))
    (l+1)

lemma locate {n l a i u j : ℕ} (hu : u ≤ l) (hi : i ≤ n) (hj : j ≤ n) :
    location n a i + (location n l n - location n u j) = location n l n ↔ a = u ∧ i = j := by
  have hb : location n u j ≤ location n l n := Nat.add_le_add (Nat.mul_le_mul_right _ hu) hj
  have hc : location n a i = location n u j ↔ a = u ∧ i = j := by
    unfold location
    constructor
    · intro he
      rcases lt_trichotomy a u with h|h|h
      · have hx := Nat.mul_le_mul_right (n+1) (show a+1 ≤ u from h)
        rw [Nat.add_mul,one_mul] at hx
        omega
      · subst a; omega
      · have hx := Nat.mul_le_mul_right (n+1) (show u+1 ≤ a from h)
        rw [Nat.add_mul,one_mul] at hx
        omega
    rintro ⟨rfl,rfl⟩
    rfl
  omega

lemma chart_ok (hb : 1 ≤ B) (f : ℕ → ℕ → ℤ) {l n a i : ℕ} (ha : a ≤ l) (hi : i ≤ n) :
    Links B (location n l n) (chart B l n f) (Word.spot B (location n a i)) (f a i) := by
  apply Links.symm
  let G (u j : ℕ) := if a=u ∧ i=j then f u j else 0
  have he : f a i = ∑ u ∈ range (l+1), ∑ j ∈ range (n+1), G u j := by
    rw [sum_eq_single a]
    · rw [sum_eq_single i]
      · simp [G]
      · intro j _ hn
        simp [G,Ne.symm hn]
      simp [hi]
    · intro u _ hn
      simp [G,Ne.symm hn]
    simp [ha]
  rw [he]
  refine Links.tally (by omega) _ _ _ fun u hu => Links.tally (by omega) _ _ _ fun j hj => ?_
  have h := (Links.pair hb (location n l n) (location n a i) (location n l n - location n u j)).scale (f u j)
  simpa only [G, locate (Nat.le_of_lt_succ hu) hi (Nat.le_of_lt_succ hj),mul_ite,
    mul_one,mul_zero] using h

def result (B : ℤ) (d : ℕ) (X Y : Word) : ℤ :=
  read B d (X.lit*Y.lit + B^d/2)

lemma Links.result_eq (hb : 1 ≤ B) (h : Links B d X Y z) (hh : 2*(X.size*Y.size) < B) :
    result B d X Y = z := Lock.read_eq hb h hh
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
variable {m n H : ℕ}

def basisDen (H : ℕ) := H.factorial * 4^H

lemma basisDen_pos (H : ℕ) : 0 < basisDen H := by unfold basisDen; positivity

def ratio (H m n : ℕ) := H.factorial / (m.factorial*n.factorial)
lemma ratio_cast (hh : m+n ≤ H) :
    (ratio H m n:ℝ) = (H.factorial:ℝ) / ((m.factorial:ℝ) * n.factorial) := by
  have he := Nat.choose_mul_factorial_mul_factorial (show m ≤ m+n from by omega)
  rw [Nat.add_sub_cancel_left,mul_assoc] at he
  have hd : m.factorial*n.factorial ∣ (m+n).factorial := by
    exact ⟨_,(mul_comm _ _).trans he |>.symm⟩
  rw [ratio,Nat.cast_div (hd.trans (Nat.factorial_dvd_factorial hh)) (by positivity),
    Nat.cast_mul]

def sliceTerm (H : ℕ) (s : ℤ) (m : ℕ) (t : ℤ) (n : ℕ) (a b q : ℤ) :=
  if s ≤ q then
    (4:ℤ)^H * ((List.range (n+1)).map fun j =>
      ((b^j * (a-b*q-t)^(n-j) * (q-s)^(m+j)) * (ratio H (n-j) (m+j) : ℤ))).sum
  else 0

lemma sliceTerm_cast (hh : m+n ≤ H) (s t a b q : ℤ) (ht : t ≤ a-b*q) :
    (sliceTerm H s m t n a b q:ℝ) =
      basisDen H * ∑ j ∈ range (n+1),
        (b:ℝ)^j * cap t (n-j) ((a:ℝ)-b*q) * cap s (m+j) q := by
  have ht' : (t:ℝ) ≤ (a:ℝ)-b*q := by exact_mod_cast ht
  by_cases hx : s ≤ q
  · rw [sliceTerm,ite_eq_left hx,map_sum_eq,Int.cast_mul,Int.cast_pow,Int.cast_sum,
      mul_sum,mul_sum]
    apply sum_congr rfl
    intro j hj
    have hn : n-j+(m+j) ≤ H := by have hz := mem_range.mp hj; omega
    simp only [basisDen,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_mul,Int.cast_pow,
      Int.cast_sub,Int.cast_natCast,ratio_cast hn,cap,ht',ite_true,ite_eq_left
        (by exact_mod_cast hx : (s:ℝ) ≤ q)]
    ring
  simp [sliceTerm,cap,hx,show ¬(s:ℝ) ≤ q from by exact_mod_cast hx]

end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
variable {H m n : ℕ} {b : ℤ}

def tailTerm (H : ℕ) (s : ℤ) (m : ℕ) (t : ℤ) (n : ℕ) (a b : ℤ) :=
  if 0 < b ∧ b*s ≤ a-t then
    (4:ℤ)^(if b = 4 then H-m else H) * (a-t-b*s)^(m+n) *
      (H.factorial/(m+n).factorial : ℕ)
  else 0

lemma tailTerm_cast (hh : m+n ≤ H) (s t a : ℤ) (hb : b=0 ∨ b=1 ∨ b=4) :
    (tailTerm H s m t n a b:ℝ) = basisDen H *
      (if 0 < (b:ℝ) then (b:ℝ)^n * cap s (m+n) (((a:ℝ)-t)/b) else 0) := by
  by_cases h : 0 < b
  · have h' : 0 < (b:ℝ) := by exact_mod_cast h
    rw [ite_eq_left h',cap,tailTerm]
    have he : (s:ℝ) ≤ ((a:ℝ)-t)/b ↔ b*s ≤ a-t := by rw [le_div_iff₀ h',mul_comm]; norm_cast
    simp only [he,h,true_and]
    split
    · have hf : ((m+n).factorial:ℝ) ≠ 0 := by positivity
      rw [Int.cast_mul,Int.cast_natCast,Nat.cast_div (Nat.factorial_dvd_factorial hh) hf,
        Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_ofNat,Int.cast_sub,Int.cast_sub,Int.cast_mul,
        basisDen,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [show ((a:ℝ)-t)/b-s = ((a:ℝ)-t-b*s)/b by field_simp,div_pow]
      rcases hb with hb|hb|hb
      · omega
      · subst b
        simp only [Int.cast_one,one_pow,div_one,show ¬(1:ℤ) = 4 by decide,ite_false]
        ring
      subst b
      have hp : (4:ℝ)^H = 4^(H-m) * 4^m := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
      simp only [Int.cast_ofNat,ite_true,hp,pow_add]
      field_simp
    simp
  have hf : ¬0 < (b:ℝ) := by exact_mod_cast h
  simp [tailTerm,h,hf]

def iUpper (H : ℕ) (s : ℤ) (m : ℕ) (t : ℤ) (n : ℕ) (a b q : ℤ) :=
  if t ≤ a-b*q then sliceTerm H s m t n a b q else tailTerm H s m t n a b

lemma iUpper_cast (hh : m+n ≤ H) (s t a q : ℤ) (hb : b=0 ∨ b=1 ∨ b=4) :
    (iUpper H s m t n a b q:ℝ) =
      basisDen H * upperPrimitive s m t n a b q := by
  have he : (t:ℝ) ≤ (a:ℝ)-b*q ↔ t ≤ a-b*q := by norm_cast
  simp only [iUpper,upperPrimitive,he]
  split
  next h => exact sliceTerm_cast hh _ _ _ _ _ h
  exact tailTerm_cast hh _ _ _ hb
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
def iFull (H : ℕ) (r : Role) (s : ℤ) (m : ℕ) (t : ℤ) (n : ℕ) :=
  let F := iUpper H s m t n
  match r with
  | .basic => F 34800000 1 34800000
  | .thin => F 34800000 0 1739820
  | .block => F 27839760 0 8699970
  | .wide =>
      F 34800000 1 6960240 + (F 27839760 0 8699970 - F 27839760 0 6960240) +
      (F 62639640 4 9279880 - F 62639640 4 8699970) +
      (F 34800000 1 34800000 - F 34800000 1 9279880)

lemma iFull_cast {H m n : ℕ} (h : m+n ≤ H) (r : Role) (s t : ℤ) :
    (iFull H r s m t n:ℝ) = basisDen H * full r s m t n := by
  have a (x q : ℤ) := iUpper_cast h s t x q (b := 1) (by decide)
  have b (x q : ℤ) := iUpper_cast h s t x q (b := 0) (by decide)
  have c (x q : ℤ) := iUpper_cast h s t x q (b := 4) (by decide)
  cases r <;> simp only [iFull,full,Int.cast_sub,Int.cast_add,a,b,c,Int.cast_zero,
    Int.cast_one,Int.cast_ofNat]
  ring

def iCost (H : ℕ) (r : Role) (L R : Loader) :=
  L (fun s m => R (iFull H r s m) 0 0) 0 0

lemma iCost_cast {H m n : ℕ} (h : m+n ≤ H) (r : Role) {L R : Loader}
    {P Q : Program} {C D : ℝ} (hl : Records L P m C) (hr : Records R Q n D) :
    (iCost H r L R:ℝ) = basisDen H * D * C * costed r P Q := by
  have he : Codes (fun s i => R (iFull H r s i) 0 0)
      (fun s i => sample Q (full r s i) 0 0) (0+m) (basisDen H * D) := by
    intro s i hi
    have hc : Codes (iFull H r s i) (full r s i) (0+n) (basisDen H) :=
      fun t j hj => iFull_cast (by omega) r s t
    simpa only [Int.cast_zero] using hr hc 0 0 le_rfl
  simpa only [Int.cast_zero,iCost,sample_pair] using hl he 0 0 le_rfl
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
def next (F : Volume) (s : ℝ) (m : ℕ) : Volume := fun t n =>
  (t-s)*F t n + ((n:ℝ)-m+1)*F t (n+1) - F (t+3*grid) (n+1)

lemma trace_times (R : Program) (F : Volume) :
    traceFn F (timesSize R) =
      traceFn (fun x i => x*F x i + i * F x (i+1)) R := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    rcases p with ⟨v,L⟩
    rw [timesSize,traceFn,trace_append,ih,trace_mult,rise_trace,traceFn]
    ring

lemma trace_combine (R : Program) (F G K : Volume) :
    traceFn F R + traceFn G R + traceFn K R =
      traceFn (fun x i => F x i + G x i + K x i) R := by
  induction R with
  | nil => simp [traceFn]
  | cons p R ih =>
    rcases p with ⟨v,L⟩
    rw [traceFn,traceFn,traceFn,traceFn,←ih]
    ring

lemma trace_weight (R : Program) (F : Volume) (b : ℝ) :
    b * traceFn F R = traceFn (fun x i => b * F x i) R := by
  induction R with
  | nil => simp [traceFn]
  | cons p R ih =>
    rcases p with ⟨v,L⟩
    rw [traceFn,traceFn,mul_add,ih]
    ring

lemma sample_powder_step (r : ℕ) (F : Volume) (s : ℝ) (m : ℕ) :
    sample (powder cell 3 (r+1)) F s m =
      1/(3*grid:ℝ) * sample (powder cell 3 r) (next F s m) s m := by
  rw [powder,sample_mult,sample_add,sample_add,sample_front,sample_front]
  have ht : grain cell 3 = unit*(3*grid) := grain_unit
  have hs : cell.val * 3 / unit = 3*grid := by
    rw [cell_unit]
    have hu := scale_pos
    field_simp
  simp only [boundary,Nat.cast_zero,Nat.cast_ofNat,mul_zero,zero_div,add_zero,zero_add,
    pow_one,hs,ht,sample,trace_times]
  rw [trace_weight _ _ (1*unit),trace_weight _ _ (-1*unit),trace_combine,trace_weight,trace_weight]
  congr 1
  funext x i
  have hu := scale_pos
  simp only [next,add_assoc,add_comm (3*(grid:ℝ)) (x / unit),pow_succ,Nat.cast_add]
  field_simp
  ring

def iNext (f : IVolume) (s : ℤ) (m : ℕ) : IVolume := fun t n =>
  (t-s)*f t n + ((n:ℤ)-m+1)*f t (n+1) - f (t+3*grid) (n+1)

def iPowder : ℕ → Loader
  | 0 => fun f => f
  | r+1 => fun f s m => iPowder r (iNext f s m) s m

def dustDen (r : ℕ) := (3*grid)^r

lemma iNext_code {f : IVolume} {F : Volume} {D : ℝ} {n : ℕ}
    (hc : Codes f F (n+1) D) (s : ℤ) (m : ℕ) :
    Codes (iNext f s m) (next F s m) n D := by
  intro t j hj
  simp only [iNext,next,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one]
  rw [hc _ _ (by omega),hc _ _ (by omega),hc _ _ (by omega)]
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat]
  ring

lemma iPowder_records (r : ℕ) :
    Records (iPowder r) (powder cell 3 r) r (dustDen r) := by
  induction r with
  | zero =>
    intro f F n D hc s m hm
    simp only [iPowder,hc _ _ hm,sample,powder,traceFn,Columns.cut,degree,zero_div, add_zero,pow_zero,one_mul,mul_one,dustDen,Nat.cast_one]
  | succ r ih =>
    intro f F n D hc s m hm
    rw [iPowder,ih (iNext_code hc s m) s m hm,sample_powder_step]
    simp only [dustDen,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    have hg : (0:ℝ) < grid := by norm_num [grid]
    field_simp
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
lemma sample_seq (n : ℕ) (g : ℕ → Program) (F : Volume) (s : ℝ) (m : ℕ) :
    sample (seq n g) F s m = ∑ i ∈ range n, sample (g i) F s m := by
  induction n with
  | zero => simp [sample,seq,traceFn]
  | succ n ih =>
    rw [seq,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      sample_add,sum_range_succ]
    rw [seq] at ih
    rw [ih]

def iShine (x : ℤ) (l : ℕ) (R : Loader) : Loader := fun f s m =>
  ((List.range (l+1)).map fun i =>
    ((l.factorial / (l-i).factorial:ℕ) : ℤ) * x^(l-i) * R f (s+x) (m+(i+1))).sum

lemma dustDen_cast (l : ℕ) : (dustDen l : ℝ) = (3*grid:ℝ)^l := by
  simp only [dustDen,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]

lemma shine_factor (l i : ℕ) (hi : i ≤ l) (x : ℤ) :
    ((l.factorial / (l-i).factorial:ℕ):ℝ) * (x:ℝ)^(l-i) =
      (dustDen (l+1):ℝ) * ((l.factorial:ℝ) / h^(l+1) *
        ((unit*x)^(l-i) / ((l-i).factorial:ℝ)) * unit^(i+1)) := by
  have hd : (l-i).factorial ∣ l.factorial := Nat.factorial_dvd_factorial (Nat.sub_le ..)
  have ht := scale_pos
  have hg : (0:ℝ) < grid := by norm_num [grid]
  rw [Nat.cast_div hd (by positivity),dustDen_cast,grain_unit,mul_pow,mul_pow]
  field_simp
  ring_nf
  rw [mul_assoc _ (unit^(l-i)) (unit^i),← pow_add,Nat.sub_add_cancel hi]

lemma iShine_records {k : ℕ} {R : Loader} {P : Program} {W : ℝ}
    (hR : Records R P k W) (x : ℤ) (hx : 0 ≤ unit*x) (l : ℕ) :
    Records (iShine x l R) (shine (unit*x) hx l P) (k+(l+1)) (W*dustDen (l+1)) := by
  intro f F n D hc s m hm
  rw [iShine,map_sum_eq,Int.cast_sum,shine,sample_seq,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h₁ : i ≤ l := Nat.le_of_lt_succ (mem_range.mp hi)
  have h₂ := hR (hc.limit (show n+(l+1)+k ≤ n+(k+(l+1)) by omega))
    (s+x) (m+(i+1)) (by omega)
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_pow,h₂,
    shine_factor l i h₁,Int.cast_add,sample_front]
  simp only [mul_div_cancel_left₀ _ scale_pos.ne']
  ring

def iTint : Tint → Loader
  | .clear r => iPowder r
  | .mark b l r => fun f s m =>
    if b then iShine 0 l (iPowder r) f s m - iShine 1739820 l (iPowder r) f s m
    else iShine 1739820 l (iPowder r) f s m - iShine (3*grid) l (iPowder r) f s m

def depth : Tint → ℕ
  | .clear r => r
  | .mark _ l r => r+(l+1)

lemma shine_records {k : ℕ} {R : Loader} {P : Program} {W y : ℝ}
    (hR : Records R P k W) (x : ℤ) (hy : 0 ≤ y) (he : y = unit*x) (l : ℕ) :
    Records (iShine x l R) (shine y hy l P) (k+(l+1)) (W*dustDen (l+1)) := by
  subst y
  exact iShine_records hR _ _ _

lemma iTint_records (d : Tint) :
    Records (iTint d) d.program (depth d) (dustDen (depth d)) := by
  cases d with
  | clear r => exact iPowder_records r
  | mark b l r =>
    intro f F n D hc s m hm
    rw [depth] at hc
    have hC := shine_records (iPowder_records r) 1739820
      (show 0 ≤ fine from by norm_num [fine,cell]) (by rw [fine_unit,Int.cast_ofNat]) l hc s m hm
    have hH := shine_records (iPowder_records r) (3*grid)
      (show 0 ≤ h from hpos.le) (by simp only [grain_unit,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]) l hc s m hm
    have hZ := shine_records (iPowder_records r) 0 (show (0:ℝ) ≤ 0 from le_rfl) (by simp) l hc s m hm
    have he : (dustDen (r+(l+1)):ℝ) = dustDen r * (dustDen (l+1):ℝ) := by
      simp only [dustDen_cast,pow_add]
    cases b <;> simp only [iTint,Tint.program,spot,Bool.false_eq_true,ite_false,ite_true,
      sample_add,sample_mult,depth,he,Int.cast_sub,hC,hH,hZ] <;> ring
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
variable {n k m : ℕ} {R : Loader} {P : Program} {W D : ℝ} {f : IVolume} {F : Volume}

def tick (P : Program) (F : Volume) (s : ℝ) (n k i : ℕ) :=
  sample P F (s+grid*k) (n+(i+1)) / (grid:ℝ)^(i+1)

lemma tick_eq (P : Program) (F : Volume) (s : ℝ) (n : ℕ) (L : Path) :
    sample (transform cell P L) F s n = evalPath (tick P F s n) L := by
  induction L with
  | nil => simp [transform,evalPath,sample,traceFn]
  | cons x L ih =>
    rcases x with ⟨k,i,w⟩
    rw [transform,sample_add,sample_front,ih,evalPath,tick]
    congr 1
    have hu := scale_pos
    have hv : (0:ℝ) < grid := by norm_num [grid]
    simp only [boundary,cell_unit,mul_assoc,mul_div_cancel_left₀ _ hu.ne',mul_pow]
    field_simp

def axisDen (k m : ℕ) := (den k)^m * grid^(m+1)

def foot (k l m : ℕ) (b c : ℤ) (f : IVolume) (s : ℤ) (n : ℕ) :=
  ((List.range m).map fun i =>
    wRec k l m i * ((b+c*((l:ℤ)-k))*(grid:ℤ)^(m-i)*f (s+grid*l) (n+(i+1)) +
      c*(i+1)*(grid:ℤ)^(m-(i+1))*f (s+grid*l) (n+(i+1+1)))).sum

def axis (k m : ℕ) (b c : ℤ) (R : Loader) : Loader := fun f s n =>
  foot k k m b c (R f) s n - foot k (k+1) m b c (R f) s n

lemma grid_sub {i : ℕ} (h : i ≤ m+1) {x : ℝ} :
    (grid:ℝ)^(m+1-i)*x = (grid:ℝ)^(m+1)*(x/(grid:ℝ)^i) := by
  have hg : (0:ℝ) < grid := by norm_num [grid]
  rw [←mul_div_assoc,eq_div_iff (by positivity),mul_right_comm,←pow_add,Nat.sub_add_cancel h]

set_option maxHeartbeats 800000 in
lemma foot_cast (k l m : ℕ) (b c : ℤ) (s : ℤ) (n : ℕ)
    (hc : Codes f (sample P F) (n+(m+1)) D) :
    (foot k l m b c f s n:ℝ) =
      D*(grid:ℝ)^(m+1) *
        endpoint (twist (tick P F s n) (b-c*(k:ℝ)) c) k l m := by
  rw [foot,map_sum_eq,Int.cast_sum,endpoint,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_pow,Int.cast_sub,Int.cast_one,
    twist,tick,hc _ (n+(i+1)) (by omega),hc _ (n+(i+1+1)) (by omega)]
  rw [show m-i=m+1-(i+1) by omega,show m-(i+1)=m+1-(i+1+1) by omega]
  have he (j : ℕ) (hj : j ≤ m+1) (x : ℝ) :
      (grid:ℝ)^(m+1-j) * (D*x) = D*((grid:ℝ)^(m+1)*(x/(grid:ℝ)^j)) := by
    rw [mul_left_comm,grid_sub hj]
  rw [mul_assoc _ _ (D*_ ),he (i+1) (by omega),mul_assoc _ _ (D*_ ),he (i+1+1) (by omega)]
  ring

lemma axis_records (hR : Records R P k W) (j m : ℕ) (b c : ℤ) :
    Records (axis j m b c R) (transform cell P (tiltInverse j m b c))
      (k+(m+1)) (W*axisDen j m) := by
  intro f F n D hc s i hi
  have ha : Codes (R f) (sample P F) (i+(m+1)) (D*W) :=
    hR (hc.limit (by omega))
  rw [axis,Int.cast_sub,foot_cast _ _ _ _ _ _ _ ha,foot_cast _ _ _ _ _ _ _ ha,←mul_sub,
    ← eval_inverse,tick_eq,tiltInverse,eval_twist,axisDen,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  ring
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
def plain (d : Tint) (m : ℕ) : List ℕ → Loader
  | [] => iTint d
  | i::L => axis i m 1 0 (plain d m L)

def plank (d : Tint) (m : ℕ) : List ℕ → ℤ → (ℕ → ℤ) → Loader
  | [],a,_ => fun f s n => a*iTint d f s n
  | i::L,a,b => fun f s n =>
    axis i m 1 0 (plank d m L a b) f s n +
    axis i m 0 (b i) (plain d m L) f s n

def trim (d : Tint) (m : ℕ) : List ℕ → Loader
  | [] => iTint d
  | i::L => axis i m 0 1 (trim d m L)

def plankDen (d : Tint) (m : ℕ) : List ℕ → ℕ
  | [] => dustDen (depth d)
  | i::L => plankDen d m L * axisDen i m

def rank (d : Tint) (m : ℕ) (L : List ℕ) := depth d + L.length*(m+1)

lemma rank_cons (d : Tint) (i m : ℕ) (L : List ℕ) :
    rank d m (i::L) = rank d m L + (m+1) := by
  simp only [rank,List.length_cons,Nat.add_mul,one_mul,add_assoc]

lemma trim_records (d : Tint) (m : ℕ) (L : List ℕ) :
    Records (trim d m L) (cone d m L) (rank d m L) (plankDen d m L) := by
  induction L with
  | nil =>
    rw [trim,cone,plankDen,rank,List.length_nil,zero_mul,add_zero]
    exact iTint_records d
  | cons i L ih =>
    rw [trim,cone,rank_cons,plankDen,Nat.cast_mul]
    intro f F n D hc
    simpa only [Int.cast_zero,Int.cast_one] using axis_records ih i m 0 1 hc

lemma plain_records (d : Tint) (m : ℕ) (L : List ℕ) :
    Records (plain d m L) (cloth d m L 1 (fun _ => 0)) (rank d m L) (plankDen d m L) := by
  induction L with
  | nil =>
    intro f F n D hc s i hi
    simp only [rank,List.length_nil,zero_mul,add_zero] at hc
    rw [plain,cloth,sample_mult,one_mul,plankDen,iTint_records _ hc s i hi]
  | cons i L ih =>
    intro f F n D hc s j hj
    rw [rank_cons] at hc
    have hz : axis i m 0 0 (plain d m L) f s j = 0 := by
      simp [axis,foot]
    rw [plain,cloth,sample_add,plankDen,Nat.cast_mul]
    have h1 := axis_records ih i m 1 0 hc s j hj
    have h2 := axis_records ih i m 0 0 hc s j hj
    rw [hz,Int.cast_zero] at h2
    simp only [Int.cast_zero,Int.cast_one] at h1 h2
    rw [mul_add,← h2,add_zero,h1]

lemma plank_records (d : Tint) (m : ℕ) (L : List ℕ) (a : ℤ) (b : ℕ → ℤ) :
    Records (plank d m L a b) (cloth d m L a (fun k => b k))
      (rank d m L) (plankDen d m L) := by
  induction L with
  | nil =>
    intro f F n D hc s i hi
    simp only [rank,List.length_nil,zero_mul,add_zero] at hc
    rw [plank,Int.cast_mul,iTint_records _ hc s i hi,cloth,sample_mult,plankDen]
    ring
  | cons i L ih =>
    intro f F n D hc s j hj
    rw [rank_cons] at hc
    rw [plank,Int.cast_add,axis_records ih i m 1 0 hc s j hj,
      axis_records (plain_records d m L) i m 0 (b i) hc s j hj,cloth,sample_add,
      Int.cast_zero,Int.cast_one,plankDen,Nat.cast_mul,mul_add]

lemma plankDen_pos (d : Tint) (m : ℕ) (L : List ℕ) : 0 < plankDen d m L := by
  induction L with
  | nil => simp [plankDen,dustDen,grid]
  | cons i L ih =>
    rw [plankDen,axisDen]
    have hi := den_pos i
    have hg : 0 < grid := by decide
    positivity
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
def poet (B : ℤ) (M : ℕ) (L : List ℕ) (f op : IVolume) (m : ℕ) (v : Word) :=
  ∀ X d s n, (∀ a ≤ L.length, ∀ i ≤ L.length*(m+1),
    Links B d X (Word.spot B (location M a i))
      (f (s+grid*((L.sum+a:ℕ):ℤ)) (n+i))) → Links B d X v (op s n)

variable {B z p : ℤ} {M m d k j u : ℕ} {L : List ℕ}
variable {v v' X : Word} {f g g' : IVolume}

lemma poet.nil (B : ℤ) (M m : ℕ) (f : IVolume) :
    poet B M [] f f m (Word.const 1) := by
  intro X d s n h
  simpa only [List.sum_nil,Nat.cast_zero,zero_add,mul_zero,add_zero,location,
    Word.spot,Word.const,pow_zero,zero_mul,abs_one] using h 0 (by simp) 0 (by simp)

lemma poet.add (hb : 0 ≤ B) (hg : poet B M L f g m v) (hg' : poet B M L f g' m v') :
    poet B M L f (fun s n => g s n + g' s n) m (v.add v') :=
  fun X d s n h => Links.add hb (hg X d s n h) (hg' X d s n h)

lemma poet.scale (hg : poet B M L f g m v) (z : ℤ) :
    poet B M L f (fun s n => z*g s n) m (Word.times z v) :=
  fun X d s n h => (hg X d s n h).scale z

lemma Links.left {Y : Word} (h : Links B d X (Y.mul v) z) : Links B d (X.mul Y) v z := by
  simp only [Links,Word.mul,mul_assoc] at h ⊢
  exact h

lemma poet.step (hg : poet B M L f g m v) (hu : u ≤ 1) (hj : j ≤ m+1)
    {s : ℤ} {n : ℕ}
    (ha : ∀ a ≤ (k::L).length, ∀ i ≤ (k::L).length*(m+1),
      Links B d X (Word.spot B (location M a i))
        (f (s+grid*(((k::L).sum+a:ℕ):ℤ)) (n+i))) :
    Links B d X ((Word.spot B (location M u j)).mul v)
      (g (s+grid*((k+u:ℕ):ℤ)) (n+j)) := by
  apply Links.move
  apply hg
  intro a h₁ i h₂
  apply Links.left
  have hl : a+u ≤ (k::L).length := by simp;omega
  have hr : i+j ≤ (k::L).length*(m+1) := by rw [List.length_cons,Nat.add_mul,one_mul];omega
  have he := ha (a+u) hl (i+j) hr
  rw [show (k::L).sum+(a+u)=(k+u)+(L.sum+a) by rw [List.sum_cons];omega,
    Nat.cast_add,mul_add,←add_assoc,show n+(i+j)=n+j+i by omega] at he
  have hw : (Word.spot B (location M u j)).mul (Word.spot B (location M a i)) =
      Word.spot B (location M (a+u) (i+j)) := by
    simp only [Word.spot,Word.mul,one_mul,←pow_add,location,Nat.add_mul]
    congr 2
    omega
  rw [hw]
  exact he

def toe (B : ℤ) (M k u m : ℕ) (a b : ℤ) (v : Word) :=
  Word.tally (fun i =>
    Word.times (wRec k (k+u) m i)
      ((Word.times ((a+b*(((k+u:ℕ):ℤ)-k))*(grid:ℤ)^(m-i))
        ((Word.spot B (location M u (i+1))).mul v)).add
       (Word.times (b*(i+1)*(grid:ℤ)^(m-(i+1)))
        ((Word.spot B (location M u (i+1+1))).mul v)))) m

lemma poet.foot (hb : 0 ≤ B) (hg : poet B M L f g m v) (hu : u ≤ 1)
    {s : ℤ} {n : ℕ} (a b : ℤ)
    (ha : ∀ c ≤ (k::L).length, ∀ i ≤ (k::L).length*(m+1),
      Links B d X (Word.spot B (location M c i))
        (f (s+grid*(((k::L).sum+c:ℕ):ℤ)) (n+i))) :
    Links B d X (toe B M k u m a b v) (Engine.foot k (k+u) m a b g s n) := by
  rw [Engine.foot,map_sum_eq]
  unfold toe
  refine Links.tally hb _ _ _ fun i hi => ?_
  apply Links.scale
  apply Links.add hb
  · exact (hg.step hu (show i+1 ≤ m+1 by omega) ha).scale _
  exact (hg.step hu (show i+1+1 ≤ m+1 by omega) ha).scale _

def rail (B : ℤ) (M k m : ℕ) (a b : ℤ) (v : Word) :=
  (toe B M k 0 m a b v).sub (toe B M k 1 m a b v)

lemma poet.axis (hb : 0 ≤ B) (hg : poet B M L f g m v) (k : ℕ) (a b : ℤ) :
    poet B M (k::L) f
      (fun s n => Engine.foot k k m a b g s n - Engine.foot k (k+1) m a b g s n)
      m (rail B M k m a b v) :=
  fun _ _ _ _ h => Links.sub hb (hg.foot hb (u := 0) (by decide) a b h)
    (hg.foot hb (u := 1) le_rfl a b h)
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
variable {b q s : ℝ} {a t : ℝ}

lemma outside_upper (hq : q < s) (_hb : 0 ≤ b) (m n : ℕ) (a t : ℝ) :
    upperPrimitive s m t n a b q = 0 := by
  unfold upperPrimitive
  split
  · simp [cap,not_le.mpr hq]
  next ht =>
    split
    next hp =>
      have hh : ¬s ≤ (a-t)/b := by
        rw [le_div_iff₀ hp]
        linarith only [ht,mul_lt_mul_of_pos_right hq hp]
      simp [cap,hh]
    rfl

lemma entry_upper (hq : s ≤ q) (hb : 0 ≤ b) (n : ℕ) (a t : ℝ) :
    upperPrimitive s 0 t n a b q = cap t n (a-b*s) := by
  simp only [upperPrimitive,zero_add]
  split
  next ht => simpa only [ite_eq_left hq] using (cap_inside hb ht s n).symm
  next ht =>
    split
    next hp => simpa only [ite_eq_left hq] using (cap_cross hp (lt_of_not_ge ht) s n).symm
    next hn =>
      have he : b=0 := le_antisymm (not_lt.mp hn) hb
      subst b
      simp [cap] at ht ⊢
      intro hh
      exact False.elim ((not_le.mpr ht) hh)

lemma step_upper (_hq : s ≤ q) (_hb : 0 ≤ b) (m n : ℕ) (a t : ℝ) :
    upperPrimitive s m t (n+1) a b q =
      cap t (n+1) (a-b*q) * cap s m q + b*upperPrimitive s (m+1) t n a b q := by
  simp only [upperPrimitive]
  split
  · rw [sum_range_succ',pow_zero,one_mul,Nat.sub_zero,Nat.add_zero,mul_sum,add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.add_sub_add_right,show m+(i+1)=m+1+i by omega,pow_succ]
    ring
  next ht =>
    rw [show cap t (n+1) (a-b*q)=0 by rw [cap,ite_eq_right ht],zero_mul,zero_add]
    split
    · rw [show m+(n+1)=m+1+n by omega,pow_succ];ring
    rw [mul_zero]

lemma short_upper (hq : s ≤ q) (hb : 0 ≤ b) (m n : ℕ) (a t : ℝ) :
    b^m*upperPrimitive s m t n a b q +
      (∑ j ∈ range m, b^j * cap t (m+n-j) (a-b*q) * cap s j q) =
      cap t (m+n) (a-b*s) := by
  induction m generalizing n with
  | zero => simp [entry_upper hq hb]
  | succ m ih =>
    rw [sum_range_succ,Nat.add_right_comm m 1 n,add_assoc m n 1,
      Nat.add_sub_cancel_left,pow_succ]
    have he := ih (n+1)
    rw [step_upper hq hb] at he
    linarith only [he]

lemma flat_upper (_hq : s ≤ q) (m n : ℕ) (a t : ℝ) :
    upperPrimitive s m t n a 0 q = cap t n a * cap s m q := by
  rw [upperPrimitive]
  simp only [zero_mul,sub_zero,lt_self_iff_false,ite_false]
  split
  next ht =>
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [zero_pow hj,zero_mul,zero_mul]
    · simp
  next ht => simp [cap,ht]
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
variable {H m n : ℕ} {b : ℤ}

def wick (H : ℕ) (a : ℤ) (i : ℕ) : ℤ :=
  if 0 ≤ a then a^i * (H.factorial/i.factorial : ℕ) else 0

lemma wick_cast (hi : n ≤ H) (x y : ℤ) :
    (wick H (y-x) n : ℝ) = H.factorial * cap x n y := by
  have hd := Nat.factorial_dvd_factorial hi
  have he : 0 ≤ y-x ↔ (x:ℝ) ≤ y := by rw [sub_nonneg];norm_cast
  simp only [wick,he,cap]
  split
  · rw [Int.cast_mul,Int.cast_natCast,Nat.cast_div hd (by positivity),
      Int.cast_pow,Int.cast_sub]
    ring
  simp

def baseScale (H : ℕ) := H.factorial^2 * 4^H

def stripCost (H : ℕ) (s : ℤ) (m : ℕ) (t : ℤ) (n : ℕ) (a q : ℤ) :=
  (4:ℤ)^H * wick H (a-t) n * wick H (q-s) m

lemma stripCost_cast (hh : m+n ≤ H) (s t a q : ℤ) :
    (stripCost H s m t n a q:ℝ) = baseScale H * upperPrimitive s m t n a 0 q := by
  by_cases hx : (s:ℝ) ≤ q
  · rw [stripCost,Int.cast_mul,Int.cast_mul,wick_cast (by omega),wick_cast (by omega),
      flat_upper hx,baseScale,Int.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_ofNat,Int.cast_ofNat]
    ring
  rw [outside_upper (lt_of_not_ge hx) le_rfl]
  have hs : ¬0 ≤ q-s := by rw [sub_nonneg];exact_mod_cast hx
  simp only [stripCost,wick,ite_eq_right hs,mul_zero,Int.cast_zero]

def offsetSum (H : ℕ) (m n : ℕ) (u v b : ℤ) :=
  if u ≤ 0 then 0 else
    ((List.range m).map fun j => b^j * wick H u (m+n-j) * wick H v j).sum

lemma offsetSum_cast (hh : m+n ≤ H) (s t a b q : ℤ) :
    (offsetSum H m n (a-b*q-t) (q-s) b:ℝ) =
      (H.factorial:ℝ)^2 * ∑ j ∈ range m,
        (b:ℝ)^j * cap t (m+n-j) ((a:ℝ)-b*q) * cap s j q := by
  have he (j : ℕ) (hj : j ∈ range m) : (wick H (a-b*q-t) (m+n-j):ℝ) =
      H.factorial * cap t (m+n-j) ((a:ℝ)-b*q) := by
    rw [wick_cast (by omega),Int.cast_sub,Int.cast_mul]
  rw [offsetSum]
  split
  next h =>
    rw [sum_eq_zero,mul_zero,Int.cast_zero]
    intro j hj
    have hz := mem_range.mp hj
    have h₁ : (a:ℝ)-b*q ≤ t := by exact_mod_cast sub_nonpos.mp h
    rw [cap]
    split
    next h₂ =>
      rw [sub_eq_zero.mpr (le_antisymm h₁ h₂),zero_pow (by omega : m+n-j ≠ 0)]
      ring
    ring
  rw [map_sum_eq,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hi := mem_range.mp hj
  rw [Int.cast_mul,Int.cast_mul,Int.cast_pow,he j hj,wick_cast (by omega)]
  ring

def quickUpper (H : ℕ) (s : ℤ) (m : ℕ) (t : ℤ) (n : ℕ) (a b q : ℤ) : ℤ :=
  if b = 0 then stripCost H s m t n a q else
  if s ≤ q then
    4^(if b=4 then H-m else H) *
      (H.factorial * wick H (a-b*s-t) (m+n) - offsetSum H m n (a-b*q-t) (q-s) b)
  else 0

lemma quickUpper_cast (hh : m+n ≤ H) (s t a q : ℤ) (hb : b=0 ∨ b=1 ∨ b=4) :
    (quickUpper H s m t n a b q:ℝ) =
      baseScale H * upperPrimitive s m t n a b q := by
  by_cases hb' : b = 0
  · subst b
    simp only [quickUpper,ite_true,stripCost_cast hh,Int.cast_zero]
  have hp : 0 ≤ (b:ℝ) := by rcases hb with rfl|rfl|rfl <;> norm_num
  by_cases h : s ≤ q
  · have hq : (s:ℝ) ≤ q := by exact_mod_cast h
    rw [quickUpper,ite_eq_right hb',ite_eq_left h,Int.cast_mul,Int.cast_pow,Int.cast_sub,
      Int.cast_ofNat,Int.cast_mul,Int.cast_natCast,wick_cast hh,Int.cast_sub,Int.cast_mul,
      offsetSum_cast hh,← short_upper hq hp m n a t]
    have hn : (4:ℝ)^(if b=4 then H-m else H) * b^m = 4^H := by
      rcases hb with h|h|h
      · contradiction
      · simp [h]
      rw [h,ite_eq_left rfl,Int.cast_ofNat,←pow_add,Nat.sub_add_cancel (by omega)]
    rw [baseScale,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← hn]
    ring
  have hc : (q:ℝ) < s := by exact_mod_cast lt_of_not_ge h
  rw [quickUpper,ite_eq_right hb',ite_eq_right h,outside_upper hc hp,Int.cast_zero,mul_zero]
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
def quickFull (H : ℕ) (r : Role) (s : ℤ) (m : ℕ) (t : ℤ) (n : ℕ) :=
  let F := quickUpper H s m t n
  match r with
  | .basic => F 34800000 1 34800000
  | .thin => F 34800000 0 1739820
  | .block => F 27839760 0 8699970
  | .wide =>
      F 34800000 1 6960240 + (F 27839760 0 8699970 - F 27839760 0 6960240) +
      (F 62639640 4 9279880 - F 62639640 4 8699970) +
      (F 34800000 1 34800000 - F 34800000 1 9279880)

lemma quickFull_cast {H m n : ℕ} (h : m+n ≤ H) (r : Role) (s t : ℤ) :
    (quickFull H r s m t n:ℝ) = baseScale H * full r s m t n := by
  have a (x q : ℤ) := quickUpper_cast h s t x q (b := 1) (by decide)
  have b (x q : ℤ) := quickUpper_cast h s t x q (b := 0) (by decide)
  have c (x q : ℤ) := quickUpper_cast h s t x q (b := 4) (by decide)
  cases r <;> simp only [quickFull,full,Int.cast_sub,Int.cast_add,a,b,c,Int.cast_zero,
    Int.cast_one,Int.cast_ofNat]
  ring

lemma sample_shift (P : Program) (F G : Volume) (c : ℝ) :
    sample P (fun s n => c * F s n + G s n) 0 0 =
      c*sample P F 0 0 + sample P G 0 0 := by
  induction P with
  | nil => simp [sample,traceFn]
  | cons p P ih =>
    obtain ⟨v,L⟩ := p
    rw [sample_cons,sample_cons,sample_cons,ih]
    ring

lemma sample_flip (P Q : Program) (F : ℝ → ℕ → Volume) :
    sample Q (fun t n => sample P (fun s m => F s m t n) 0 0) 0 0 =
      sample P (fun s m => sample Q (F s m) 0 0) 0 0 := by
  induction P with
  | nil =>
    simp only [sample,traceFn,mul_zero]
    induction Q with
    | nil => rfl
    | cons p Q ih =>
      obtain ⟨v,L⟩ := p
      rw [traceFn,ih,mul_zero,zero_add]
  | cons p P ih =>
    obtain ⟨v,L⟩ := p
    simp only [sample_cons,← mul_assoc]
    rw [sample_shift,ih]

def reverseCost (H : ℕ) (r : Role) (L R : Loader) :=
  R (fun t n => L (fun s m => quickFull H r s m t n) 0 0) 0 0

lemma reverseCost_cast {H m n : ℕ} (h : m+n ≤ H) (r : Role) {L R : Loader}
    {P Q : Program} {C D : ℝ} (hl : Records L P m C) (hr : Records R Q n D) :
    (reverseCost H r L R:ℝ) = baseScale H * C * D * costed r P Q := by
  have he : Codes (fun t j => L (fun s i => quickFull H r s i t j) 0 0)
      (fun t j => sample P (fun s i => full r s i t j) 0 0) (0+n) (baseScale H * C) := by
    intro t j hj
    have hc : Codes (fun s i => quickFull H r s i t j) (fun s i => full r s i t j) (0+m)
        (baseScale H) := fun s i hi => quickFull_cast (by omega) r s t
    simpa only [Int.cast_zero] using hl hc 0 0 le_rfl
  have hx := hr he 0 0 le_rfl
  rw [Int.cast_zero,sample_flip,sample_pair] at hx
  exact hx
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
variable {B : ℤ} {M k m u : ℕ} {L : List ℕ} {v X : Word} {f g : IVolume}

lemma Word.plus_times (x y z : Word) :
    (x.add y).mul z = (x.mul z).add (y.mul z) := by
  simp only [add,mul,add_mul]

lemma Word.minus_times (x y z : Word) :
    (x.sub y).mul z = (x.mul z).sub (y.mul z) := by
  simp only [sub,mul,sub_mul,add_mul]

lemma Word.mul_times (x y : Word) (a : ℤ) :
    (Word.times a x).mul y = Word.times a (x.mul y) := by
  simp only [times,mul,mul_assoc]

lemma Word.tally_mul (f : ℕ → Word) (n : ℕ) (v : Word) :
    (Word.tally f n).mul v = Word.tally (fun i => (f i).mul v) n := by
  induction n with
  | zero => simp [tally,mul]
  | succ n ih => rw [tally,Word.plus_times,ih,tally]

lemma Word.one_mul (x : Word) : (Word.const 1).mul x = x := by
  simp [const,mul]

lemma Word.mul_one (x : Word) : x.mul (Word.const 1) = x := by
  simp [const,mul]

def tube (B : ℤ) (M k m : ℕ) (a b : ℤ) := rail B M k m a b (Word.const 1)

lemma tube_mul (B : ℤ) (M k m : ℕ) (a b : ℤ) (v : Word) :
    (tube B M k m a b).mul v = rail B M k m a b v := by
  simp only [tube,rail,toe,Word.minus_times,Word.tally_mul,Word.mul_times,Word.plus_times,Word.mul_one]

def unitRail (B : ℤ) (M m : ℕ) (a b : ℤ) : List ℕ → Word
  | [] => Word.const 1
  | k::L => (tube B M k m a b).mul (unitRail B M m a b L)

def board (B : ℤ) (M m : ℕ) (a : ℤ) (b : ℕ → ℤ) : List ℕ → Word
  | [] => Word.const a
  | k::L => ((tube B M k m 1 0).mul (board B M m a b L)).add
      ((tube B M k m 0 (b k)).mul (unitRail B M m 1 0 L))

lemma unitRail_plain (hb : 0 ≤ B) (d : Tint) (M m : ℕ) (L : List ℕ) (f : IVolume) :
    poet B M L (iTint d f) (plain d m L f) m (unitRail B M m 1 0 L) := by
  induction L with
  | nil => exact poet.nil B M m (iTint d f)
  | cons k L ih =>
    rw [unitRail,tube_mul]
    exact ih.axis hb k 1 0

lemma unitRail_trim (hb : 0 ≤ B) (d : Tint) (M m : ℕ) (L : List ℕ) (f : IVolume) :
    poet B M L (iTint d f) (trim d m L f) m (unitRail B M m 0 1 L) := by
  induction L with
  | nil => exact poet.nil B M m (iTint d f)
  | cons k L ih =>
    rw [unitRail,tube_mul]
    exact ih.axis hb k 0 1

lemma board_ok (hb : 0 ≤ B) (d : Tint) (M m : ℕ) (L : List ℕ) (a : ℤ) (b : ℕ → ℤ)
    (f : IVolume) :
    poet B M L (iTint d f) (plank d m L a b f) m (board B M m a b L) := by
  induction L with
  | nil =>
    rw [board,show Word.const a = Word.times a (Word.const 1) by simp [Word.const,Word.times]]
    exact (poet.nil B M m (iTint d f)).scale a
  | cons k L ih =>
    rw [board,tube_mul,tube_mul]
    exact poet.add hb (ih.axis hb k 1 0) ((unitRail_plain hb d M m L f).axis hb k 0 (b k))
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
def reduced (x : ℕ) (f : ℕ → ℤ) : ℤ :=
  match (x + 1) / 1 with
  | 0 => 0
  | y+1 => f y

def press (f : IVolume) : IVolume := fun s m =>
  match s with
  | .ofNat a => reduced a fun x => reduced m fun i => (f (Int.ofNat x) i) + 0
  | .negSucc a => reduced a fun x => reduced m fun i => (f (Int.negSucc x) i) + 0

lemma press_eq (f : IVolume) : press f = f := by
  funext s m
  cases s <;> simp [press,reduced]

def clean (b : ℤ) (x : ℤ) := if b = 0 then 0 else b*x
lemma clean_eq (b x : ℤ) : clean b x = b*x := by unfold clean; split <;> simp_all

def meter (k l m : ℕ) (b c : ℤ) (f : IVolume) (s : ℤ) (n : ℕ) :=
  ((List.range m).map fun i =>
    wRec k l m i * (clean (b+c*((l:ℤ)-k)) ((grid:ℤ)^(m-i)*press f (s+grid*l) (n+(i+1))) +
      clean c ((i+1)*(grid:ℤ)^(m-(i+1))*press f (s+grid*l) (n+(i+1+1))))).sum

def roll (k m : ℕ) (b c : ℤ) (R : Loader) : Loader := fun f s n =>
  meter k k m b c (R f) s n - meter k (k+1) m b c (R f) s n

def raw (d : Tint) (m : ℕ) : List ℕ → Loader
  | [] => iTint d
  | k::L => roll k m 1 0 (raw d m L)

def rate (d : Tint) (m : ℕ) : List ℕ → ℤ → (ℕ → ℤ) → Loader
  | [],a,_ => fun f s n => a * iTint d f s n
  | i::L,a,b => fun f s n =>
    roll i m 1 0 (rate d m L a b) f s n +
    roll i m 0 (b i) (raw d m L) f s n
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed

def base : ℤ := ((2^3072 : ℕ):ℤ)
lemma base_le : 1 ≤ base := by
  have hp (n : ℕ) : (1:ℤ) ≤ ((2^n:ℕ):ℤ) :=
    Int.ofNat_le.mpr (Nat.one_le_pow n 2 (by decide))
  exact hp 3072

def sites (m l : ℕ) := l*(m+1)
def last (m l : ℕ) := location (sites m l) l (sites m l)

def mapOf (m l s : ℕ) (f : IVolume) :=
  chart base l (sites m l) (fun a i => press f (grid*((s+a:ℕ):ℤ)) i)

def get (m l : ℕ) (X Y : Word) := result base (last m l) X Y
def legal (X Y : Word) := decide (2*(X.size*Y.size) < base)

variable {m : ℕ} {L : List ℕ} {v : Word} {f g : IVolume}

lemma mapOf_ok (hg : poet base (sites m L.length) L f g m v) :
    Links base (last m L.length) (mapOf m L.length L.sum f) v (g 0 0) := by
  apply hg
  intro a ha i hi
  rw [mapOf,press_eq,zero_add,zero_add]
  exact chart_ok base_le (fun a i => f (grid*((L.sum+a:ℕ):ℤ)) i) ha hi

lemma get_eq (hg : poet base (sites m L.length) L f g m v)
    (hk : legal (mapOf m L.length L.sum f) v) :
    get m L.length (mapOf m L.length L.sum f) v = g 0 0 :=
  Links.result_eq base_le (mapOf_ok hg) (of_decide_eq_true hk)

def chartOf (H : ℕ) (r : Role) (d : Tint) (m l s : ℕ) (X : Loader) :=
  mapOf m l s (iTint d (fun t n => X (fun x j => quickFull H r x j t n) 0 0))

def related (op : Loader) (d : Tint) (m : ℕ) (L : List ℕ) (v : Word) :=
  ∀ f, poet base (sites m L.length) L (iTint d f) (op f) m v

lemma new_eval {H : ℕ} {r : Role} {d : Tint} {X Y : Loader}
    (hv : related Y d m L v) (hk : legal (chartOf H r d m L.length L.sum X) v) :
    get m L.length (chartOf H r d m L.length L.sum X) v = reverseCost H r X Y :=
  get_eq (hv _) hk
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
def times (c : ℤ) (f : IVolume) : IVolume := fun s m => c * f s m
def Linear (R : Loader) := ∀ x f, R (times x f) = times x (R f)

variable {X Y : Loader} {m : ℕ}

lemma Linear.powder (r : ℕ) : Linear (iPowder r) := by
  induction r with
  | zero => intro x f; rfl
  | succ r ih =>
    intro x f
    funext s m
    have he : iNext (times x f) s m = times x (iNext f s m) := by
      funext a n
      simp only [iNext,times]
      ring
    simp only [iPowder,he,ih x (iNext f s m)]
    rfl

lemma Linear.shine (hx : Linear X) (a : ℤ) (l : ℕ) : Linear (iShine a l X) := by
  intro x f
  funext s n
  rw [iShine,hx,times,iShine,map_sum_eq,map_sum_eq,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma Linear.tint (d : Tint) : Linear (iTint d) := by
  cases d with
  | clear r => exact powder r
  | mark b l r =>
    intro x f
    funext s n
    cases b <;> simp only [iTint, Bool.false_eq_true,ite_false,ite_true,
      (powder r).shine _ _ x f,times,mul_sub]

lemma times_foot (k l m : ℕ) (a b x : ℤ) (f : IVolume) (s : ℤ) (n : ℕ) :
    foot k l m a b (times x f) s n = x * foot k l m a b f s n := by
  rw [foot,foot,map_sum_eq,map_sum_eq,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [times]
  ring

lemma Linear.axis (hx : Linear X) (k m : ℕ) (a b : ℤ) : Linear (Engine.axis k m a b X) := by
  intro x f
  funext s n
  rw [Engine.axis,hx,times_foot,times_foot,←mul_sub]
  rfl

lemma Linear.plain (d : Tint) (m : ℕ) (L : List ℕ) : Linear (Engine.plain d m L) := by
  induction L with
  | nil => exact tint d
  | cons i L ih => exact ih.axis i m 1 0

lemma Linear.trim (d : Tint) (m : ℕ) (L : List ℕ) : Linear (Engine.trim d m L) := by
  induction L with
  | nil => exact tint d
  | cons i L ih => exact ih.axis i m 0 1

lemma Linear.plank (d : Tint) (m : ℕ) (L : List ℕ) (a : ℤ) (b : ℕ → ℤ) :
    Linear (Engine.plank d m L a b) := by
  induction L with
  | nil =>
    intro x f
    funext s n
    simp only [Engine.plank,tint d x f]
    exact mul_left_comm _ _ _
  | cons i L ih =>
    intro x f
    funext s n
    simp only [Engine.plank,ih.axis i m 1 0 x f,(plain d m L).axis i m 0 (b i) x f]
    simp only [times,mul_add]

def col (H : ℕ) (a : ℤ) : IVolume := fun s m => wick H (a-s) m

def stripLoad (H : ℕ) (a b : ℤ) (X : Loader) : IVolume :=
  times ((4:ℤ)^H * X (col H a) 0 0) (col H b)

lemma stripLoad_eq (hx : Linear X) (H : ℕ) (a b : ℤ) :
    stripLoad H a b X = fun s m => X (fun t n => stripCost H t n s m b a) 0 0 := by
  funext s m
  have he : (fun t n => stripCost H t n s m b a) =
      times (4^H * wick H (b-s) m) (col H a) := rfl
  rw [he,hx]
  simp only [stripLoad,times,col]
  ring
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
variable {H m l s : ℕ} {L : List ℕ} {X Y : Loader} {r : Role} {v : Word} {d : Tint}

def stripChart (H : ℕ) (a b : ℤ) (d : Tint) (m l s : ℕ) (X : Loader) :=
  let c := (4:ℤ)^H * X (col H a) 0 0
  mapOf m l s (times c (iTint d (col H b)))

def swift (H : ℕ) (r : Role) (d : Tint) (m l s : ℕ) (X : Loader) :=
  match r with
  | .thin => stripChart H 1739820 34800000 d m l s X
  | .block => stripChart H 8699970 27839760 d m l s X
  | _ => chartOf H r d m l s X

lemma stripChart_eq (hx : Linear X) (H : ℕ) (a b : ℤ) (d : Tint) (m l s : ℕ) :
    stripChart H a b d m l s X =
      mapOf m l s (iTint d (fun t n => X (fun u i => stripCost H u i t n b a) 0 0)) := by
  rw [← stripLoad_eq hx,stripLoad,Linear.tint]
  rfl

lemma swift_eq (hx : Linear X) (H : ℕ) (r : Role) (d : Tint) (m l s : ℕ) :
    swift H r d m l s X = chartOf H r d m l s X := by
  cases r with
  | basic | wide => rfl
  | thin | block => rw [swift,stripChart_eq hx]; rfl

lemma swift_hit (hx : Linear X) (hy : related Y d m L v)
    (hk : legal (swift H r d m L.length L.sum X) v) :
    get m L.length (swift H r d m L.length L.sum X) v = reverseCost H r X Y := by
  rw [swift_eq hx] at hk ⊢
  exact new_eval hy hk

lemma plain_related (d : Tint) (m : ℕ) (L : List ℕ) :
    related (plain d m L) d m L (unitRail base (sites m L.length) m 1 0 L) :=
  unitRail_plain (zero_le_one.trans base_le) d _ m L

lemma trim_related (d : Tint) (m : ℕ) (L : List ℕ) :
    related (trim d m L) d m L (unitRail base (sites m L.length) m 0 1 L) :=
  unitRail_trim (zero_le_one.trans base_le) d _ m L

lemma plank_related (d : Tint) (m : ℕ) (L : List ℕ) (a : ℤ) (b : ℕ → ℤ) :
    related (plank d m L a b) d m L (board base (sites m L.length) m a b L) :=
  board_ok (zero_le_one.trans base_le) d _ m L a b
end Packed

lemma meter_eq (k l m : ℕ) (b c : ℤ) (f : IVolume) (s : ℤ) (n : ℕ) :
    meter k l m b c f s n = foot k l m b c f s n := by
  simp only [meter,foot,clean_eq,press_eq,mul_assoc]

lemma roll_eq (k m : ℕ) (b c : ℤ) (R : Loader) : roll k m b c R = axis k m b c R := by
  funext f s n
  rw [roll,axis,meter_eq,meter_eq]

lemma raw_eq (d : Tint) (m : ℕ) (L : List ℕ) : raw d m L = plain d m L := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [raw,plain,ih,roll_eq]

def rimOp (d : Tint) (m : ℕ) : List ℕ → Loader
  | [] => iTint d
  | k::L => roll k m 0 1 (rimOp d m L)

lemma rim_eq (d : Tint) (m : ℕ) (L : List ℕ) : rimOp d m L = trim d m L := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [rimOp,trim,ih,roll_eq]
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
lemma sample_scaled (P Q : Program) (F : Volume) (c : ℝ)
    (hp : ∀ s n, sample P F s n = c * sample Q F s n) (L : Path) (s : ℝ) (m : ℕ) :
    sample (transform cell P L) F s m = c * sample (transform cell Q L) F s m := by
  rw [tick_eq,tick_eq,←eval_scale]
  congr 1
  funext k i
  rw [tick,tick,hp,mul_div_assoc]

lemma sample_tilt (P : Program) (F : Volume) (k m : ℕ) (t u s : ℝ) (n : ℕ) :
    sample (transform cell P (tiltInverse k m 0 (t*u))) F s n =
      t * sample (transform cell P (tiltInverse k m 0 u)) F s n := by
  rw [tick_eq,tick_eq,tiltInverse,tiltInverse,eval_twist,eval_twist,← eval_scale]
  congr 1
  funext h i
  simp only [twist]
  ring

lemma cloth_scaled (d : Tint) (F : Volume) (m : ℕ) (L : List ℕ) (a : ℝ) (b : ℕ → ℝ)
    (c s : ℝ) (n : ℕ) :
    sample (cloth d m L (c*a) (fun i => c*b i)) F s n =
      c * sample (cloth d m L a b) F s n := by
  induction L generalizing s n with
  | nil => rw [cloth,cloth,sample_mult,sample_mult,mul_assoc]
  | cons k L ih =>
    rw [cloth,cloth,sample_add,sample_add,sample_scaled _ _ _ _ ih,sample_tilt,mul_add]

def bias (m : ℕ) := (7:ℤ)^m
def reducedBase (g : Mark) (m : ℕ) (L : List ℕ) : ℤ :=
  bias m * g.price.base - 2*L.length*(intDebt g.price L + max 0 g.angle)
def reducedSlope (g : Mark) (m : ℕ) (k : ℕ) := bias m * g.price.slope k

lemma reducedBase_cast (g : Mark) (m : ℕ) (L : List ℕ) :
    (reducedBase g m L:ℝ) = (bias m:ℝ)*((g.price.base:ℝ)-g.shrink m L) := by
  have hd : (intDebt g.price L:ℝ)=debt g.price L := by
    simp only [intDebt,debt,Int.cast_add,Int.cast_max,Int.cast_zero,Int.cast_neg,int_map]
  simp only [reducedBase,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,
    hd,Mark.shrink,reduction,Int.cast_max,Int.cast_zero,bias,Int.cast_pow,Nat.cast_ofNat]
  rw [show (2*3+1:ℝ)=7 by norm_num,div_pow,one_pow]
  field_simp

lemma adjusted (d : Tint) (m : ℕ) (Y L : List ℕ) (g : Mark) :
    Records (plank d m Y (reducedBase g m L) (reducedSlope g m))
      (cloth d m Y (g.price.base - g.shrink m L) g.slope)
      (rank d m Y) ((plankDen d m Y:ℝ) * bias m) := by
  intro f F n D h s j hj
  rw [plank_records _ _ _ _ _ h _ _ hj,reducedBase_cast]
  have he : (fun k => (reducedSlope g m k:ℝ)) = fun k => (bias m:ℝ)*g.slope k := by
    funext k
    simp only [reducedSlope,Mark.slope,Int.cast_mul]
  rw [he,cloth_scaled]
  ring

def firstRate (g : Mark) : List ℕ → ℤ
  | [] => 0
  | k::_ => g.price.slope k

lemma side_sample (d : Tint) (m : ℕ) (X : List ℕ) (g : Mark) (F : Volume)
    (s : ℝ) (n : ℕ) (hx : X.length ≤ 1) :
    sample (cloth d m X 0 g.slope) F s n = firstRate g X * sample (cone d m X) F s n := by
  cases X with
  | nil => simp only [cloth,sample_mult,firstRate,Int.cast_zero,zero_mul]
  | cons k X =>
    have hn : X = [] := by simp at hx; exact hx
    subst X
    rw [cloth,sample_add,sample_scaled (Q := d.program) (c := 0)
      (hp := fun s n => by rw [cloth,sample_mult]),zero_mul,zero_add,firstRate,
      show g.slope k = (g.price.slope k:ℝ) * 1 by rw [mul_one];rfl,sample_tilt]
    rw [cone,cone,sample_scaled (Q := d.program) (c := 1)
      (hp := fun s n => by rw [cloth,sample_mult]),one_mul]
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed

def western (H m : ℕ) (e : Patch) :=
  swift H e.rate e.east.dust m e.east.tags.length e.east.tags.sum
    (raw e.west.dust m e.west.tags)

def eastern (H m : ℕ) (e : Patch) :=
  swift H e.rate e.east.dust m e.east.tags.length e.east.tags.sum
    (rimOp e.west.dust m e.west.tags)

def signboard (m : ℕ) (e : Patch) (g : Mark) (L : List ℕ) :=
  board base (sites m e.east.tags.length) m (reducedBase g m L) (reducedSlope g m) e.east.tags

def rims (m : ℕ) (e : Patch) (g : Mark) :=
  let A := unitRail base (sites m e.east.tags.length) m 1 0 e.east.tags
  let B := unitRail base (sites m e.east.tags.length) m 0 1 e.east.tags
  Word.times (bias m)
    ((Word.times (firstRate g e.west.tags) A).sub (Word.times g.angle B))

def mute (e : Patch) (g : Mark) := decide (firstRate g e.west.tags = 0 ∧ g.angle = 0)

def highest (m : ℕ) (e : Patch) :=
  rank e.west.dust m e.west.tags + rank e.east.dust m e.east.tags

def certified (H m : ℕ) (e : Patch) (g : Mark) (L : List ℕ) : Bool :=
  decide (highest m e ≤ H ∧ e.west.tags.length ≤ 1) &&
  legal (western H m e) (signboard m e g L) &&
    (mute e g || legal (eastern H m e) (rims m e g))

def subtotal (H m : ℕ) (e : Patch) (g : Mark) (L : List ℕ) :=
  get m e.east.tags.length (western H m e) (signboard m e g L) +
    if mute e g then 0 else get m e.east.tags.length (eastern H m e) (rims m e g)

def entryDen (H m : ℕ) (e : Patch) : ℤ :=
  (baseScale H:ℤ) * plankDen e.west.dust m e.west.tags *
    plankDen e.east.dust m e.east.tags * bias m

variable {H m : ℕ} {e : Patch} {g : Mark} {L : List ℕ}

lemma entryDen_pos (H m : ℕ) (e : Patch) : 0 < entryDen H m e := by
  have hx := plankDen_pos e.west.dust m e.west.tags
  have hy := plankDen_pos e.east.dust m e.east.tags
  unfold entryDen baseScale bias
  positivity

lemma principal (hh : highest m e ≤ H)
    (hc : legal (western H m e) (signboard m e g L)) :
    (get m e.east.tags.length (western H m e) (signboard m e g L) : ℝ) =
    (entryDen H m e:ℝ) * costed e.rate (e.west.one m)
      (e.east.flat m (g.price.base - g.shrink m L) g.slope) := by
  simp only [western,raw_eq,signboard] at hc ⊢
  rw [swift_hit (Linear.plain _ _ _) (plank_related _ _ _ _ _) hc,
    reverseCost_cast hh _ (plain_records _ _ _) (adjusted _ _ _ _ _)]
  simp only [entryDen,Int.cast_mul,Int.cast_natCast,Panel.one,Panel.flat]
  ring

def secondary (H m : ℕ) (e : Patch) (g : Mark) :=
  let X := trim e.west.dust m e.west.tags
  let A := plain e.east.dust m e.east.tags
  let B := trim e.east.dust m e.east.tags
  bias m * (firstRate g e.west.tags * reverseCost H e.rate X A -
    g.angle * reverseCost H e.rate X B)

lemma secondary_ok (H m : ℕ) (e : Patch) (g : Mark) :
    Links base (last m e.east.tags.length) (eastern H m e)
      (rims m e g) (secondary H m e g) := by
  unfold eastern
  rw [rim_eq,swift_eq (Linear.trim _ _ _)]
  unfold chartOf rims secondary
  apply Links.scale
  apply Links.sub (zero_le_one.trans base_le)
  · apply Links.scale
    exact mapOf_ok (plain_related _ _ _ _)
  apply Links.scale
  exact mapOf_ok (trim_related _ _ _ _)

lemma secondary_eq (hc : (mute e g || legal (eastern H m e) (rims m e g))) :
    (if mute e g then 0 else get m e.east.tags.length (eastern H m e) (rims m e g)) =
      secondary H m e g := by
  split
  next h =>
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
    simp only [secondary,h₁,h₂,zero_mul,sub_self,mul_zero]
  next h =>
    exact Links.result_eq base_le (secondary_ok H m e g)
      (of_decide_eq_true ((Bool.or_eq_true ..).mp hc |>.resolve_left h))

end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
variable {H m : ℕ} {e : Patch} {g : Mark} {L : List ℕ}

lemma cost_flat (e : Patch) (m : ℕ) (g : Mark) (hx : e.west.tags.length ≤ 1) :
    costed e.rate (e.west.flat m 0 g.slope) (e.east.one m) =
      firstRate g e.west.tags * costed e.rate (e.west.bevel m) (e.east.one m) := by
  rw [←sample_pair,←sample_pair]
  exact side_sample _ _ _ _ _ _ _ hx

lemma secondary_cast (hh : highest m e ≤ H) (hx : e.west.tags.length ≤ 1) (g : Mark) :
    (secondary H m e g:ℝ) = entryDen H m e *
      (costed e.rate (e.west.flat m 0 g.slope) (e.east.one m) -
       g.angle * costed e.rate (e.west.bevel m) (e.east.bevel m)) := by
  simp only [secondary,Int.cast_mul,Int.cast_sub]
  rw [reverseCost_cast hh _ (trim_records _ _ _) (plain_records _ _ _),
    reverseCost_cast hh _ (trim_records _ _ _) (trim_records _ _ _),cost_flat _ _ _ hx]
  simp only [entryDen,Int.cast_mul,Int.cast_natCast,Panel.one,Panel.flat,Panel.bevel]
  ring

lemma subtotal_cast (hc : certified H m e g L) :
    (subtotal H m e g L:ℝ) = entryDen H m e * e.value m g (g.shrink m L) := by
  rw [certified,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  rw [subtotal,Int.cast_add,secondary_eq hc.2,secondary_cast hc.1.1.1 hc.1.1.2,
    principal hc.1.1.1 hc.1.2,Patch.value]
  ring

def units (H m : ℕ) (e : Patch) : ℤ :=
  entryDen H m e * Grid.multiplicity e.west.tags * Grid.multiplicity e.east.tags

lemma units_pos (H m : ℕ) (e : Patch) : 0 < units H m e := by
  have ha := entryDen_pos H m e
  have hw := multiplicity_pos e.west.tags
  have he := multiplicity_pos e.east.tags
  unfold units
  positivity

lemma worth_eq (hc : certified H m e g L) :
    (subtotal H m e g L:ℝ) = (units H m e:ℝ) * e.worth g m L := by
  have hx := e.positive
  rw [subtotal_cast hc,Patch.worth,
    show (units H m e:ℝ) = entryDen H m e * e.multiple by
      simp only [units,Patch.multiple,Panel.multiple,Int.cast_mul,Int.cast_natCast,mul_assoc]]
  field_simp

def coin (H m : ℕ) (e : Patch) (g : Mark) (L : List ℕ) (v : ℕ) : ℤ :=
  (100000 * subtotal H m e g L) / (units H m e * v)

lemma coin_safe {v : ℕ} (hc : certified H m e g L) (hv : 0 < (v:ℝ)) :
    (coin H m e g L v:ℝ) / 100000 ≤ e.worth g m L / v := by
  have hv' : 0 < (v:ℤ) := by exact_mod_cast hv
  have hn := units_pos H m e
  have ht := Int.ediv_mul_le (100000 * subtotal H m e g L) (mul_pos hn hv').ne'
  change coin H m e g L v * (units H m e * v) ≤ 100000 * subtotal H m e g L at ht
  have hh : (coin H m e g L v:ℝ) * ((units H m e:ℝ) * v) ≤
      100000 * (subtotal H m e g L:ℝ) := by exact_mod_cast ht
  have hu : (0:ℝ) < units H m e := by exact_mod_cast hn
  rw [worth_eq hc] at hh
  rw [div_le_div_iff₀ (by norm_num) hv]
  apply le_of_mul_le_mul_left _ hu
  linarith only [hh]
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
variable {m : ℕ} {g : Mark} {d : Guide} {L : List ℕ} {b : Bool} {r : ℕ}

def readyPay (m : ℕ) (g : Mark) (d : Guide) (L : List ℕ) (b : Bool) : ℕ → Bool
  | 0 => certified 50 m (d.base L) g L
  | r+1 => (List.range (r+1)).all fun i => certified 50 m (d.chip L b r i) g L

def reward (m : ℕ) (g : Mark) (d : Guide) (L : List ℕ) (b : Bool) : ℕ → ℤ
  | 0 => coin 50 m (d.base L) g L (d.divisor L)
  | r+1 => ((List.range (r+1)).map fun i =>
      (r.choose i:ℤ) * coin 50 m (d.chip L b r i) g L (d.divisor L)).sum

lemma reward_le (hu : d.uses L) (hh : readyPay m g d L b r) :
    (reward m g d L b r:ℝ) / 100000 ≤ d.payoff g m L b r := by
  have hp := Guide.divisor_pos hu
  cases r with
  | zero => exact coin_safe hh hp
  | succ r =>
    rw [reward,map_sum_eq,Int.cast_sum,sum_div,Guide.payoff,Guide.portionPay]
    apply sum_le_sum
    intro i hi
    have hc : certified 50 m (d.chip L b r i) g L :=
      List.all_eq_true.mp hh i (List.mem_range.mpr (mem_range.mp hi))
    rw [Int.cast_mul,Int.cast_natCast,mul_div_assoc,Guide.chipPay]
    exact mul_le_mul_of_nonneg_left (coin_safe hc hp) (Nat.cast_nonneg _)

def silent (g : Mark) (L : List ℕ) :=
  decide (g.price.base = 0 ∧ g.angle = 0) && L.all fun i => decide (g.price.slope i = 0)

lemma silent_off (hs : silent g L) (X : ℕ) (T : Parts) : posted L g X T = 0 := by
  rw [silent,Bool.and_eq_true,decide_eq_true_eq] at hs
  rw [posted]
  split
  next he =>
    simp only [Mark.amount,Plane.atParts,affine,hs.1.1,hs.1.2,Int.cast_zero,zero_add,zero_mul,sub_zero]
    refine sum_eq_zero fun p hp => ?_
    have ht : label cell (score X p) ∈ L := by
      rw [← he]
      exact (key_mem _ _ _).mpr ⟨p,hp,rfl⟩
    simp only [delta,of_decide_eq_true (List.all_eq_true.mp hs.2 _ ht),Int.cast_zero,zero_mul]
  rfl

lemma silent_row (a : Rates) (hs : silent (a.mark L b r) L) (X : ℕ) (T : Parts) :
    a.row L b r X T = 0 := by
  cases r with
  | zero => rw [Rates.row,price,silent_off hs,zero_mul]
  | succ r => rw [Rates.row,portionPrice,silent_off hs,zero_mul]

def granted (m : ℕ) (g : Mark) (d : Guide) (L : List ℕ) (b : Bool) (r : ℕ) :=
  silent g L || (d.accepted g L b r && readyPay m g d L b r)

def wages (m : ℕ) (g : Mark) (d : Guide) (L : List ℕ) (b : Bool) (r : ℕ) :=
  if silent g L then (0:ℤ) else reward m g d L b r

lemma wages_gain (a : Rates) (hs : sorted L) (hh : ∀ i ∈ L, 3 ≤ i)
    (hm : Even m) (hl : L.length+r ≤ 10) (hc : reduction 3 m L.length ≤ 1/2)
    (hp : granted m (a.mark L b r) d L b r) :
    Gain (a.row L b r) ((wages m (a.mark L b r) d L b r:ℝ)/100000) := by
  unfold wages
  split
  next he =>
    exact Gain.zero.equal (fun X T => (silent_row a he X T).symm) (by norm_num)
  next he =>
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true ..).mp ((Bool.or_eq_true ..).mp hp |>.resolve_left he)
    have hu := Guide.uses_of_possible ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ha).1).1
    exact ⟨_,reward_le hu hb,Guide.post a hs hh hm hl hc ha⟩
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
def tier (L : List ℕ) := if L.length ≤ 2 then 8 else 6

abbrev Plan := List ℕ → ℕ → Guide

def pathAt (p : Plan) (L : List ℕ) (b : Bool) (r : ℕ) :=
  if b then Guide.thin else p L r

def permits (a : Rates) (p : Plan) (L : List ℕ) (b : Bool) (r : ℕ) :=
  granted (tier L) (a.mark L b r) (pathAt p L b r) L b r

def profit (a : Rates) (p : Plan) (L : List ℕ) (b : Bool) (r : ℕ) :=
  wages (tier L) (a.mark L b r) (pathAt p L b r) L b r

def honest (a : Rates) (p : Plan) (L : List ℕ) :=
  permits a p L false 0 && (List.range 5).all fun i =>
    permits a p L false (i+1) && permits a p L true (i+1)

def revenue (a : Rates) (p : Plan) (L : List ℕ) :=
  profit a p L false 0 + ((List.range 5).map fun i =>
    profit a p L false (i+1) + profit a p L true (i+1)).sum

def tested (a : Rates) (p : Plan) (D : Support) :=
  D.all (honest a p)

def yieldOf (a : Rates) (p : Plan) (D : Support) :=
  (D.map (revenue a p)).sum

def Passed (a : Rates) (p : Plan) (D : Support) (v : ℤ) :=
  tested a p D = true ∧ yieldOf a p D = v

instance (a : Rates) (p : Plan) (D : Support) (v : ℤ) : Decidable (Passed a p D v) :=
  inferInstanceAs (Decidable (tested a p D = true ∧ yieldOf a p D = v))

variable {a : Rates} {p : Plan} {L : List ℕ} {D F : Support} {v w : ℤ}

lemma Passed.add (hd : Passed a p D v) (he : Passed a p F w) :
    Passed a p (D++F) (v+w) := by
  obtain ⟨h₁,h₂⟩ := hd
  obtain ⟨h₃,h₄⟩ := he
  unfold tested at h₁ h₃
  unfold yieldOf at h₂ h₄
  simp only [Passed,tested,List.all_append,h₁,h₃,Bool.and_self,yieldOf,List.map_append,
    List.sum_append,h₂,h₄,and_self]

lemma honest_ok (h : honest a p L) {b : Bool} {r : ℕ} (hr : r ≤ 5)
    (hb : r = 0 → b = false) : permits a p L b r := by
  rw [honest,Bool.and_eq_true] at h
  cases r with
  | zero => rw [hb rfl]; exact h.1
  | succ i =>
    have h₁ := (Bool.and_eq_true ..).mp
      (List.all_eq_true.mp h.2 i (List.mem_range.mpr (by omega)))
    cases b
    · exact h₁.1
    exact h₁.2

def off (a : Rates) (p : Plan) (L : List ℕ) (b : Bool) (r : ℕ) := (profit a p L b r:ℝ)/100000

lemma revenue_cast (a : Rates) (p : Plan) (L : List ℕ) :
    (revenue a p L:ℝ)/100000 = combinedBid (off a p) L := by
  simp only [revenue,combinedBid,off,map_sum_eq,Int.cast_add,Int.cast_sum,add_div,sum_div]

lemma yield_cast (a : Rates) (p : Plan) (hd : D.Nodup) :
    (yieldOf a p D:ℝ)/100000 = ∑ L ∈ D.toFinset, combinedBid (off a p) L := by
  induction D with
  | nil => simp [yieldOf]
  | cons L D ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hd
    have ht : L ∉ D.toFinset := by simpa
    rw [List.toFinset_cons,sum_insert ht,←revenue_cast,←ih h₂]
    simp only [yieldOf,List.map_cons,List.sum_cons,Int.cast_add,add_div]

def allKeys : Support := support 30 3 5
lemma final_income (hd : Passed a p allKeys v) :
    Earns 10 slack qcap (a.listed allKeys) ((v:ℝ)/100000) := by
  have hr : Regular 3 6 allKeys := support_regular (by norm_num [reduction])
  have hg : Gain (a.listed allKeys) (∑ L ∈ allKeys.toFinset, combinedBid (off a p) L) := by
    apply Rates.gain
    intro L hL b r hr' hb
    have hm : Even (tier L) := by unfold tier; split <;> decide
    have hl : L.length ≤ 5 := (mem_cells.mp hL).2.1
    have hc : reduction 3 (tier L) L.length ≤ 1/2 := by
      have h₁ : (L.length:ℝ) ≤ 5 := by exact_mod_cast hl
      unfold reduction tier
      split <;> norm_num <;> linarith
    exact wages_gain a (hr.ordered _ hL) (hr.high _ hL) hm (by omega) hc
      (honest_ok (List.all_eq_true.mp hd.1 L hL) hr' hb)
  exact hg.earns (by rw [←hd.2,yield_cast a p hr.distinct])
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Packed
variable {X : ℕ} {A T : Parts}

lemma rates_sep (a : Rates) (D : Support) (m : ℕ) :
    separated m (a.listed D) :=
  separated.together cell 3 fine 5 (a.menu D false) (a.menu D true)
    (separated.figure m cell D (a.sheets false) a.angle)
    (separated.figure m cell D (a.sheets true) a.angle)

def maxAt (a : Rates) (L : List ℕ) (r : ℕ) :=
  (amplitude (a.sheets false r L) L + amplitude (a.sheets true r L) L +
    |(a.angle L:ℝ)|) / h^L.length

lemma maxAt_nn (a : Rates) (L : List ℕ) (r : ℕ) : 0 ≤ maxAt a L r :=
  div_nonneg (add_nonneg (add_nonneg (amplitude_nn ..) (amplitude_nn ..)) (abs_nonneg _))
    (pow_nonneg hpos.le _)

def modulus (a : Rates) (D : Support) := 1 + ∑ L ∈ D.toFinset, ∑ r ∈ range 6, maxAt a L r

lemma modulus_pos (a : Rates) (D : Support) : 0 < modulus a D := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => sum_nonneg fun _ _ => maxAt_nn ..)

lemma maxAt_le (a : Rates) {D : Support} {L : List ℕ} (hl : L ∈ D) {r : ℕ} (hr : r ≤ 5) :
    maxAt a L r ≤ modulus a D := by
  have hh := single_le_sum (f := fun j => maxAt a L j) (fun _ _ => maxAt_nn ..)
    (show r ∈ range 6 from mem_range.mpr (by omega))
  have hy := single_le_sum (f := fun K => ∑ j ∈ range 6, maxAt a K j)
    (fun _ _ => sum_nonneg fun _ _ => maxAt_nn ..) (List.mem_toFinset.mpr hl)
  exact (hh.trans hy).trans (le_add_of_nonneg_left zero_le_one)

lemma menu_bound (a : Rates) (D : Support) (b : Bool) (X : ℕ) (A : Parts)
    (ha : ∀ p ∈ A, h ≤ score X p) :
    normalized X 5 (modulus a D) (a.menu D b X) A := by
  intro r hr
  simp only [Rates.menu,figure]
  let L := profileKey cell X A
  have hn := mon_nn (score_nn X) A
  split
  next hl =>
    have hm : h^L.length ≤ mon (score X) A := by
      have he : L.length = A.card := key_length ..
      rw [he,← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => hpos.le) ha
    have hv := mon_bound (e := 1) zero_le_one le_rfl A
      (v := fraction cell X) fun p _ => by simpa only [sub_self] using fraction_range cell X p
    have hq : |(if r=0 then -(a.angle L:ℝ)*mon (fraction cell X) A else 0)| ≤ |(a.angle L:ℝ)| := by
      split
      · rw [abs_mul,abs_neg,abs_of_nonneg hv.2.2]
        exact mul_le_of_le_one_right (abs_nonneg _) hv.2.1
      rw [abs_zero]
      exact abs_nonneg _
    have h₁ := (abs_add_le _ _).trans (add_le_add (amplitude_bound (a.sheets b r L) cell X A) hq)
    apply h₁.trans
    apply LE.le.trans _ (mul_le_mul (maxAt_le a hl hr) hm (pow_nonneg hpos.le _) (modulus_pos a D).le)
    have ht : h^L.length ≠ 0 := (pow_pos hpos _).ne'
    change _ ≤ maxAt a L r * h^L.length
    rw [maxAt,div_mul_cancel₀ _ ht]
    apply add_le_add_left
    cases b
    · exact le_add_of_nonneg_right (amplitude_nn ..)
    exact le_add_of_nonneg_left (amplitude_nn ..)
  rw [abs_zero]
  exact mul_nonneg (modulus_pos ..).le hn

lemma pair_pos (y : ℝ) (hy : 0 < y) (u : UnitLen) (j n : ℕ) : 0 < y * tariff u j n :=
  mul_pos hy (tariff_pos u j n)

set_option maxRecDepth 6000 in
lemma rates_bound_aux (a : Rates) (D : Support) (n : ℕ) (hn : n ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ X T,
      |together cell 3 X fine n (a.menu D false X) (a.menu D true X) T| ≤ C * mon (score X) T := by
  have hc := pair_pos (modulus a D) (modulus_pos a D) cell 3 n
  apply Exists.intro (modulus a D * tariff cell 3 n)
  apply And.intro hc
  intro X T
  have he : fine ≤ grain cell 3 := by norm_num [fine,grain,cell]
  have hh : grain cell 3 ≤ 2 := by norm_num [grain,cell]
  exact together_bounded (T := T) (n := n) (C := modulus a D) (a := a.menu D false X) (b := a.menu D true X) (by decide : 0 < 3) he hh
    (fun r hr => menu_bound a D false X _ (fun _ h => (tall_iff.mp h).2) r (hr.trans hn))
    (fun r hr => menu_bound a D true X _ (fun _ h => (tall_iff.mp h).2) r (hr.trans hn))

lemma rates_bound (a : Rates) (D : Support) :
    ∃ C : ℝ, 0 < C ∧ ∀ X T, |a.listed D X T| ≤ C * mon (score X) T :=
  rates_bound_aux a D 5 le_rfl
end Packed
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
