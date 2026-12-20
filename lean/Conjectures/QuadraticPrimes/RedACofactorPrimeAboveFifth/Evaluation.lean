import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.LargeFactor

/- Exact integer upper bounds for the residual sum. Each step records its rounding direction. -/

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
namespace Engine
namespace Breeze
namespace Bolt

structure Spike where
  shift : ℕ
  rank : ℕ
  coeff : ℤ
  deriving DecidableEq

abbrev ShapeC := List Spike

def wave (t : ℝ) (n : ℕ) (s : Spike) :=
  (s.coeff:ℝ) * cap 0 (n+s.rank) (t-s.shift)

def response (P : ShapeC) : Curve := fun t n => walk P (wave t n)

def move (a k : ℕ) (b : ℤ) (s : Spike) : Spike :=
  ⟨a+s.shift,k+s.rank,b*s.coeff⟩

lemma move_eq (a k : ℕ) (b : ℤ) (P : ShapeC) (t : ℝ) (n : ℕ) :
    response (P.map (move a k b)) t n = b * response P (t-a) (n+k) := by
  rw [response,walk_map,response,←mul_walk]
  refine walk_congr _ fun s _ => ?_
  simp only [wave,move,Nat.cast_add,Int.cast_mul,add_assoc,sub_sub,mul_assoc]

def place (s : Spike) : ShapeC → ShapeC
  | [] => [s]
  | u::S =>
    if s.shift = u.shift ∧ s.rank = u.rank then ⟨u.shift,u.rank,s.coeff+u.coeff⟩ :: S
    else u :: place s S

lemma place_eq (s : Spike) (P : ShapeC) (t : ℝ) (n : ℕ) :
    response (place s P) t n = wave t n s + response P t n := by
  unfold response
  induction P with
  | nil => rw [place,walk_cons]
  | cons u S ih =>
    rw [place,walk_cons]
    split
    next h =>
      rw [walk_cons,←add_assoc]
      simp [wave,h.1,h.2,add_mul]
    rw [walk_cons,ih,add_left_comm]

def merge : ShapeC → ShapeC → ShapeC
  | [], P => P
  | s::S, P => place s (merge S P)

lemma merge_eq (P Q : ShapeC) (t : ℝ) (n : ℕ) :
    response (merge P Q) t n = response P t n + response Q t n := by
  induction P with
  | nil => simp [merge,response,walk_nil]
  | cons p P ih =>
    rw [merge,place_eq,ih,←add_assoc]
    rfl

def upLeft (P : ShapeC) : ShapeC :=
  merge (P.map (move 0 1 1)) (merge (P.map (move 0 2 (-1))) (P.map (move 1 2 1)))

def upRight (P : ShapeC) : ShapeC :=
  merge (P.map (move 0 2 1)) (merge (P.map (move 1 2 (-1))) (P.map (move 1 1 (-1))))

lemma left_eq (P : ShapeC) : response (upLeft P) = delta0 (response P) := by
  funext t n
  simp only [upLeft,merge_eq,move_eq,delta0]
  push_cast
  rw [sub_zero]
  ring

lemma right_eq (P : ShapeC) : response (upRight P) = delta1 (response P) := by
  funext t n
  simp only [upRight,merge_eq,move_eq,delta1]
  push_cast
  rw [sub_zero]
  ring

def growing : ℕ → ShapeC
  | 0 => [⟨0,0,1⟩]
  | m+1 => upRight (growing m)

def design : ℕ → ℕ → ShapeC
  | 0, m => growing m
  | l+1, m => upLeft (design l m)

theorem design_eq (l m : ℕ) : response (design l m) = curve l m := by
  induction l with
  | zero =>
    rw [curve,design]
    induction m with
    | zero =>
      funext t n
      simp [growing,rise,response,walk_cons,walk_nil,wave]
    | succ m ih => rw [growing,rise,right_eq,ih]
  | succ l ih => rw [design,curve,left_eq,ih]

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def waveUnit : ℕ := 30000

def waveDen : ℕ := waveUnit^16 * Nat.factorial 16

def multiplier (j : ℕ) := waveDen / (waveUnit^j * Nat.factorial j)

lemma waveDen_pos : (0:ℝ) < waveDen := by
  have h : 0 < waveDen := by decide +kernel
  exact_mod_cast h

lemma unit_pos : (0:ℝ) < waveUnit := by norm_num [waveUnit]

lemma multiplier_eq {j : ℕ} (hj : j ≤ 16) :
    (multiplier j:ℝ) * ((waveUnit:ℝ)^j * j.factorial) = waveDen := by
  have hd : waveUnit^j * j.factorial ∣ waveDen :=
    Nat.mul_dvd_mul (pow_dvd_pow _ hj) (Nat.factorial_dvd_factorial hj)
  exact_mod_cast Nat.div_mul_cancel hd

def convertSpike (s : Spike) : Spike :=
  ⟨waveUnit*s.shift,s.rank,s.coeff * multiplier s.rank⟩

def pulse (x : ℤ) (s : Spike) :=
  if (s.shift:ℤ) ≤ x then s.coeff * (x-s.shift)^s.rank else 0

lemma pulse_eq (x : ℤ) (s : Spike) (hr : s.rank ≤ 16) :
    (pulse x (convertSpike s):ℝ) = waveDen * wave (x / waveUnit) 0 s := by
  have hc : 0 ≤ (x:ℝ) / waveUnit - s.shift ↔ ((waveUnit*s.shift:ℕ):ℤ) ≤ x := by
    rw [sub_nonneg,le_div_iff₀ unit_pos,mul_comm]
    norm_cast
  simp only [pulse,convertSpike,wave,zero_add,cap,sub_zero,←hc]
  split
  · have hp := unit_pos
    have h₁ : (0:ℝ) < s.rank.factorial := by exact_mod_cast s.rank.factorial_pos
    push_cast
    rw [←multiplier_eq hr,div_sub' hp.ne',div_pow]
    field_simp
  simp

def validShape (P : ShapeC) := P.all fun s => decide (s.rank ≤ 16)

def evaluateC : ShapeC → ℤ → ℤ
  | [], _ => 0
  | p::P, x => pulse x p + evaluateC P x

lemma evaluateC_eq (P : ShapeC) (h : validShape P) (x : ℤ) :
    (evaluateC (P.map convertSpike) x:ℝ) = waveDen * response P (x / waveUnit) 0 := by
  simp only [validShape,List.all_eq_true,decide_eq_true_eq] at h
  unfold response
  induction P with
  | nil => simp [evaluateC,walk_nil]
  | cons p P ih =>
    rw [List.map_cons,evaluateC,Int.cast_add,pulse_eq x p (h p List.mem_cons_self),
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs)),walk_cons,mul_add]

def shapeTest (l m : ℕ) (P : ShapeC) :=
  validShape (design l m) && decide ((design l m).map convertSpike = P)

def realizes (P : ShapeC) (l m : ℕ) :=
  ∀ x : ℤ, (evaluateC P x:ℝ) = waveDen * curve l m (x / waveUnit) 0

lemma shapeTest_ok {P : ShapeC} {l m : ℕ} (h : shapeTest l m P) : realizes P l m := by
  rw [shapeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  intro x
  rw [←h.2,evaluateC_eq _ h.1,design_eq]

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def pile (q n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, (2^q)^i * f i

def lands (q n : ℕ) (f : ℕ → ℕ) := ∀ i < n, f i < 2^q

variable {q n i j k : ℕ} {f g : ℕ → ℕ}

lemma pile_congr (h : ∀ i < n, f i = g i) : pile q n f = pile q n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

lemma pile_zero (q : ℕ) (f : ℕ → ℕ) : pile q 0 f = 0 := by simp [pile]

lemma pile_cons (q n : ℕ) (f : ℕ → ℕ) :
    pile q (n+1) f = f 0 + 2^q * pile q n (fun i => f (i+1)) := by
  rw [pile,sum_range_succ',pile,mul_sum,add_comm,pow_zero,one_mul]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ']; ring

lemma pile_split (q m n : ℕ) (f : ℕ → ℕ) :
    pile q (m+n) f = pile q m f + 2^(q*m) * pile q n (fun i => f (m+i)) := by
  simp only [pile,sum_range_add,Nat.pow_mul,mul_sum,pow_add,mul_assoc]

lemma pile_lt (h : lands q n f) : pile q n f < 2^(q*n) := by
  induction n with
  | zero => simp [pile]
  | succ n ih =>
    rw [pile,sum_range_succ,←pile,Nat.mul_succ,pow_add,←Nat.pow_mul]
    have ha := ih fun i hi => h i (by omega)
    have h' := Nat.mul_le_mul_left (2^(q*n)) (h n (Nat.lt_succ_self _))
    rw [Nat.mul_succ] at h'
    omega

lemma lands.sub (h : lands q n f) (hi : i + j ≤ n) : lands q j (fun k => f (i+k)) :=
  fun k hk => h _ (by omega)

lemma lands.left (h : lands q n f) (hi : i ≤ n) : lands q i f :=
  fun k hk => h k (hk.trans_le hi)

lemma lands.tail (h : lands q (n+1) f) : lands q n (fun i => f (i+1)) :=
  fun _ hk => h _ (Nat.succ_lt_succ hk)

def select (q i n p : ℕ) := (p >>> (q*i)) % (2^(q*n))

lemma select_eq (h : lands q n f) (hi : i + j ≤ n) :
    select q i j (pile q n f) = pile q j (fun u => f (i+u)) := by
  let k := n-(i+j)
  have hn : n = i+(j+k) := by unfold k; omega
  have hp := pile_lt (h.left (show i ≤ n by omega))
  have hr := pile_lt (h.sub hi)
  rw [select,Nat.shiftRight_eq_div_pow,hn,pile_split,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hp,zero_add,pile_split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

lemma pile_div (h : lands q (n+1) f) :
    pile q (n+1) f / 2^q = pile q n (fun i => f (i+1)) := by
  rw [pile_cons,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (h 0 (by omega)),zero_add]

lemma pile_mod (h : lands q (n+1) f) : pile q (n+1) f % 2^q = f 0 := by
  rw [pile_cons,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 (by omega))]

lemma pile_and (hf : lands q n f) (hg : lands q n g) :
    (pile q n f &&& pile q n g) = pile q n (fun j => f j &&& g j) := by
  induction n generalizing f g with
  | zero => simp [pile]
  | succ n ih =>
    rw [←Nat.mod_add_div (pile q (n+1) f &&& pile q (n+1) g) (2^q),Nat.and_mod_two_pow,
      Nat.and_div_two_pow,pile_mod hf,pile_mod hg,pile_div hf,pile_div hg,ih hf.tail hg.tail,pile_cons]

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def stack (q n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range n, ((2:ℤ)^q)^i * f i

variable {q n k : ℕ} {f g : ℕ → ℤ}

lemma stack_congr (h : ∀ i < n, f i = g i) : stack q n f = stack q n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

lemma stack_pile (q n : ℕ) (f : ℕ → ℕ) :
    stack q n (fun i => (f i:ℤ)) = pile q n f := by
  simp [stack,pile]

lemma stack_nn (q : ℕ) (h : ∀ i < n, 0 ≤ f i) : 0 ≤ stack q n f :=
  sum_nonneg fun i hi => mul_nonneg (by positivity) (h i (mem_range.mp hi))

lemma stack_toNat (q : ℕ) (h : ∀ i < n, 0 ≤ f i) :
    (stack q n f).toNat = pile q n (fun i => (f i).toNat) := by
  have ht := stack_congr (q := q) (f := fun i => ((f i).toNat:ℤ))
    (g := f) (n := n) fun i hi => Int.toNat_of_nonneg (h i hi)
  rw [stack_pile] at ht
  exact congrArg Int.toNat ht.symm |>.trans (Int.toNat_natCast _)

lemma stack_add (q n : ℕ) (f g : ℕ → ℤ) :
    stack q n f + stack q n g = stack q n (fun i => f i + g i) := by
  simp [stack,mul_add,sum_add_distrib]

lemma stack_sub (q n : ℕ) (f g : ℕ → ℤ) :
    stack q n f - stack q n g = stack q n (fun i => f i - g i) := by
  simp [stack,mul_sub,sum_sub_distrib]

lemma stack_mul (q n : ℕ) (a : ℤ) (f : ℕ → ℤ) :
    a * stack q n f = stack q n (fun i => a * f i) := by
  simp only [stack,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma pile_mul (q n a : ℕ) (f : ℕ → ℕ) :
    a * pile q n f = pile q n (fun i => a * f i) := by
  simp only [pile,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma pile_flat (q n : ℕ) : (2^q-1) * pile q n (fun _ => 1) = 2^(q*n) - 1 := by
  induction n with
  | zero => simp [pile]
  | succ n ih =>
    have h' : 0 < (2:ℕ)^q := by positivity
    have hh : 0 < (2:ℕ)^(q*n) := by positivity
    rw [pile,sum_range_succ,←pile,mul_add,ih,mul_one,←Nat.pow_mul,Nat.sub_mul,one_mul,
      Nat.mul_succ,pow_add,mul_comm (2^q) (2^(q*n))]
    have hv : 2^(q*n) ≤ (2:ℕ)^(q*n) * 2^q := Nat.le_mul_of_pos_right _ h'
    omega

def ones (q n : ℕ) := (2^(q*n)-1) / (2^q-1)

lemma ones_eq (hq : 0 < q) (n : ℕ) : ones q n = pile q n (fun _ => 1) := by
  have ht : 0 < (2:ℕ)^q - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hq.ne')
  rw [ones,←pile_flat,Nat.mul_div_cancel_left _ ht]

lemma and_bit (x k : ℕ) : (x &&& 2^k) = 2^k * ((x / 2^k) % 2) := by
  rw [←Nat.mod_add_div (x &&& 2^k) (2^k),Nat.and_mod_two_pow,Nat.and_div_two_pow,
    Nat.mod_self,Nat.div_self (by positivity),Nat.and_one_is_mod]
  simp

def lights (x : ℕ) (k : ℕ) : ℕ := (x / 2^k) % 2

lemma lights_le (x k : ℕ) : lights x k ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem mask_at (k : ℕ) (x : ℤ) (hl : -((2:ℤ)^k) ≤ x) (hh : x < (2:ℤ)^k) :
    let u := (x+2^k).toNat
    (u &&& ((2^k-1) * lights u k)) = (clipped x).toNat := by
  dsimp only
  have h₁ : 0 < (2:ℕ)^k := by positivity
  have h₂ : ((2:ℕ)^k:ℤ) = 2^k := by push_cast; rfl
  by_cases hx : 0 ≤ x
  · have hu : (x+2^k).toNat = x.toNat + 2^k := by omega
    have hv : x.toNat < 2^k := by omega
    have he : lights (x.toNat+2^k) k = 1 := by
      rw [lights,Nat.add_div_right _ h₁,Nat.div_eq_of_lt hv]
    rw [hu,he,mul_one,Nat.and_two_pow_sub_one_eq_mod,Nat.add_mod_right,
      Nat.mod_eq_of_lt hv,clipped,max_eq_left hx]
  have hv : (x+2^k).toNat < 2^k := by omega
  rw [lights,Nat.div_eq_of_lt hv,clipped,max_eq_right (le_of_not_ge hx)]
  simp

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def high (k n : ℕ) := 2^k * ones (k+1) n

def mask (k n : ℕ) (p : ℕ) : ℕ :=
  let h := p &&& high k n
  h - (h >>> k)

def rectify (k n : ℕ) (z : ℤ) : ℤ :=
  let p := (z + high k n).toNat
  (p &&& mask k n p : ℕ)

lemma high_eq (k n : ℕ) : high k n = pile (k+1) n (fun _ => 2^k) := by
  rw [high,ones_eq (Nat.succ_pos _),pile_mul]
  exact pile_congr fun _ _ => mul_one _

lemma high_lt (k : ℕ) : (2:ℕ)^k < 2^(k+1) := pow_lt_pow_right₀ (by decide) (by omega)

lemma mask_eq {k n : ℕ} {f : ℕ → ℕ} (h : lands (k+1) n f) :
    mask k n (pile (k+1) n f) = pile (k+1) n (fun i => (2^k-1) * lights (f i) k) := by
  have hg : lands (k+1) n (fun _ => 2^k) := fun _ _ => high_lt k
  let v := pile (k+1) n (fun i => lights (f i) k)
  have he : (pile (k+1) n f &&& high k n) = 2^k * v := by
    rw [high_eq,pile_and h hg]
    unfold v
    rw [pile_mul]
    exact pile_congr fun i _ => and_bit _ _
  simp only [mask,he,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (by positivity : 0 < (2:ℕ)^k)]
  rw [show (2:ℕ)^k*v-v=(2^k-1)*v by rw [Nat.sub_mul,one_mul]]
  exact pile_mul ..

theorem rectify_eq {k n : ℕ} {f : ℕ → ℤ} (h : ∀ i < n, |f i| < 2^k) :
    rectify k n (stack (k+1) n f) = stack (k+1) n (fun i => clipped (f i)) := by
  let y := fun i => (f i + 2^k).toNat
  let w := fun i => (2^k - 1) * lights (y i) k
  have hy : lands (k+1) n y := by
    intro i hi
    have h₁ := (abs_lt.mp (h i hi)).2
    have h₂ : ((2:ℕ)^k:ℤ) = 2^k := by norm_cast
    have hp : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ]
    unfold y
    omega
  have hw : lands (k+1) n w := by
    intro i hi
    exact (mul_le_of_le_one_right (Nat.zero_le _) (lights_le (y i) k)).trans_lt
      ((Nat.sub_le ..).trans_lt (high_lt k))
  have he : (stack (k+1) n f + high k n).toNat = pile (k+1) n y := by
    rw [high_eq,←stack_pile,stack_add,stack_toNat]
    · apply pile_congr
      intro i _
      unfold y
      push_cast
      rfl
    intro i hi
    have h₁ := (abs_lt.mp (h i hi)).1
    push_cast
    omega
  simp only [rectify,he,mask_eq hy]
  change ((pile (k+1) n y &&& pile (k+1) n w : ℕ):ℤ) = _
  rw [pile_and hy hw,←stack_pile]
  refine stack_congr fun i hi => ?_
  obtain ⟨hl,hh⟩ := abs_lt.mp (h i hi)
  have hz : (y i &&& w i) = (clipped (f i)).toNat := mask_at k (f i) hl.le hh
  rw [hz,Int.toNat_of_nonneg (show 0 ≤ clipped (f i) from le_max_right ..)]

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

open Packed

variable {B p v a c : ℤ} {n q k : ℕ} {f g : ℕ → ℤ}

lemma weaken (h : Lock B k p v a) (hb : 0 ≤ B) (ha : a ≤ c) : Lock B k p v c := by
  obtain ⟨u,w,he,hl,hv⟩ := h
  exact ⟨u,w,he,hl.trans (mul_le_mul_of_nonneg_right ha (pow_nonneg hb _)),hv.trans ha⟩

lemma lock_sum (hb : 0 ≤ B) (n : ℕ) (P V : ℕ → ℤ)
    (h : ∀ i < n, Lock B k (P i) (V i) c) :
    Lock B k (∑ i ∈ range n, P i) (∑ i ∈ range n, V i) (n*c) := by
  induction n with
  | zero => simpa using Lock.zero B k
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact Lock.add hb (ih fun i hi => h i (by omega)) (h n (by omega))

lemma lock_cell {u v : ℤ} (hb : 1 ≤ B) {i j n : ℕ} (_hj : j < n)
    (hu : |u| ≤ a) (hv : |v| ≤ c) :
    Lock B (n-1) ((B^i*u) * (B^j*v)) (if j = n-1-i then u*v else 0) (a*c) ∨ n ≤ i := by
  by_cases hi : i < n
  · left
    have hh := (Lock.spot hb (n-1) (i+j)).scale (u*v)
    simp only [show i+j = n-1 ↔ j = n-1-i by omega] at hh
    rw [pow_add,mul_ite,mul_one,mul_zero,mul_one] at hh
    have he := weaken hh (show 0 ≤ B by omega)
      ((abs_mul u v).le.trans (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)))
    convert he using 1
    ring
  exact .inr (by omega)

lemma lock_prod (hf : ∀ i < n, |f i| ≤ a) (hg : ∀ i < n, |g i| ≤ c) :
    Lock ((2:ℤ)^q) (n-1) (stack q n f * stack q n g)
      (∑ i ∈ range n, f i * g (n-1-i)) ((n:ℤ) * (n * (a*c))) := by
  have hb : 1 ≤ (2:ℤ)^q := one_le_pow₀ (by decide)
  have hb' : 0 ≤ (2:ℤ)^q := by omega
  rw [stack,sum_mul]
  refine lock_sum hb' _ _ _ fun i hi => ?_
  rw [stack,mul_sum]
  have h : (∑ j ∈ range n, if j=n-1-i then f i * g j else 0) = f i * g (n-1-i) := by
    rw [sum_ite_eq' _ (n-1-i),ite_eq_left (mem_range.mpr (by omega))]
  rw [←h]
  refine lock_sum hb' _ _ _ fun j hj => ?_
  exact (lock_cell (i:=i) hb hj (hf i hi) (hg j hj)).resolve_right (not_le.mpr hi)

def splice (n : ℕ) (x y : ℤ) :=
  let B := (2:ℤ)^256
  Packed.read B (n-1) (x*y + B^(n-1)/2)

theorem splice_eq (hn : n ≤ lengthD)
    (hf : ∀ i < n, |f i| ≤ (2:ℤ)^192) (hg : ∀ i < n, |g i| ≤ (2:ℤ)^32) :
    splice n (stack 256 n f) (stack 256 n g) = ∑ i ∈ range n, f i * g (n-1-i) := by
  apply Lock.read_eq (by decide) (lock_prod hf hg)
  have hh : (n:ℤ) ≤ 3240 := by exact_mod_cast (show n ≤ 3240 from hn)
  calc
    _ ≤ 2 * (3240 * (3240 * ((2:ℤ)^192*2^32))) := by gcongr
    _ < (2:ℤ)^256 := by decide +kernel

end Bolt
end Breeze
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
namespace Breeze

def upperD : ℕ → Bool
  | 0 => true
  | n + 1 => decide (stepD flowD n ≤ scaleD + 1) && upperD n

set_option maxHeartbeats 5000000 in
theorem flowD_le : upperD lengthD = true := by decide +kernel

lemma upperD_step {i n : ℕ} (hn : upperD n) (hi : i < n) :
    stepD flowD i ≤ scaleD + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upperD,Bool.and_eq_true,decide_eq_true_eq] at hn
    obtain rfl|hi := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)
    · exact hn.1
    exact ih hn.2 hi

theorem columnD_checked (d : Bool) {i : ℕ} (hi : i < lengthD) :
    columnD d i ≤ scaleD+1 := by
  have h := upperD_step flowD_le hi
  unfold columnD omegaD
  split
  · split <;> omega
  exact le_trans (min_le_left ..) h

end Breeze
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
namespace Breeze
namespace Bolt

def form (d : Bool) (j i : ℕ) : ℕ := columnD d i * i^j

def encode (q : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => encode q f n + (f n <<< (q*n))

lemma encode_eq (q : ℕ) (f : ℕ → ℕ) (n : ℕ) : encode q f n = pile q n f := by
  induction n with
  | zero => simp [encode,pile]
  | succ n ih =>
    rw [encode,ih,pile,pile,sum_range_succ,Nat.shiftLeft_eq,Nat.pow_mul,mul_comm (f n)]

abbrev halfD : ℕ := 1620

def momentPage (d : Bool) (j s : ℕ) :=
  encode 256 (fun i => form d j (s+i)) halfD

def twoPages (x y : ℕ) := x + (y <<< (256*halfD))

lemma page_join_aux (m : ℕ) (f : ℕ → ℕ) :
    encode 256 (fun i => f (0+i)) m + (encode 256 (fun i => f (m+i)) m <<< (256*m))
      = pile 256 (m+m) f := by
  rw [encode_eq,encode_eq,Nat.shiftLeft_eq,pile_split 256 m m,mul_comm _ (2^(256*m))]
  simp only [zero_add]

lemma page_join (d : Bool) (j : ℕ) (x y : ℕ)
    (hx : momentPage d j 0 = x) (hy : momentPage d j halfD = y) :
    twoPages x y = pile 256 lengthD (form d j) := by
  subst x y
  exact page_join_aux halfD (form d j)

def moment (d : Bool) (j : ℕ) := pile 256 lengthD (form d j)

theorem form_lands (d : Bool) {j : ℕ} (hj : j ≤ 5) : lands 256 lengthD (form d j) := by
  intro i hi
  have hs : i ≤ 3240 := Nat.le_of_lt hi
  have hu : i^j ≤ (3240:ℕ)^5 :=
    (Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right (by decide) hj)
  exact lt_of_le_of_lt (Nat.mul_le_mul (columnD_checked d hi) hu) (by decide +kernel)

def Tables := Bool → ℕ → ℕ

def tables_ok (t : Tables) := ∀ d j, j ≤ 5 → t d j = moment d j

def sectionAt (t : Tables) (d : Bool) (s n j : ℕ) : ℤ := select 256 s n (t d j)

lemma sectionAt_eq {t : Tables} (ht : tables_ok t) (d : Bool) {s n j : ℕ} (hs : s+n ≤ lengthD)
    (hj : j ≤ 5) :
    sectionAt t d s n j =
      stack 256 n (fun i => (columnD d (s+i):ℤ) * ((↑(s+i):ℤ)^j)) := by
  rw [sectionAt,ht d j hj,moment,select_eq (form_lands d hj) hs,←stack_pile]
  simp [form]

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

variable {q n m k : ℕ} {f g : ℕ → ℕ}

lemma pile_add (q n : ℕ) (f g : ℕ → ℕ) :
    pile q n (fun i => f i + g i) = pile q n f + pile q n g := by
  simp [pile,mul_add,sum_add_distrib]

lemma pile_double (q n : ℕ) (f : ℕ → ℕ) :
    pile q (2*n) f = pile (2*q) n (fun i => f (2*i) + 2^q * f (2*i+1)) := by
  induction n with
  | zero => simp [pile]
  | succ n ih =>
    have h : 2*(n+1) = 2*n+1+1 := by omega
    have h' : ((2:ℕ)^q)^(2*n) = (2^(2*q))^n := by
      rw [←pow_mul,←pow_mul];congr 1;ring
    rw [h,pile,sum_range_succ,sum_range_succ,←pile,ih,pile,pile,sum_range_succ,
      pow_succ (2^q) (2*n),h']
    ring

def stage (t m x : ℕ) :=
  let y := x &&& ((2^t-1) * ones (16*t) m)
  y + ((x-y) <<< (7*t))

lemma stage_eq {t : ℕ} (ht : 0 < t) (hf : lands t n f) (hg : lands t n g) :
    stage t n (pile (16*t) n (fun i => f i + 2^t*g i)) =
      pile (16*t) n (fun i => f i + 2^(8*t)*g i) := by
  have h₁ : lands (16*t) n (fun i => f i + 2^t*g i) := by
    intro i hi
    have hh := mul_le_mul_of_nonneg_left (hg i hi : g i + 1 ≤ 2^t) (Nat.zero_le (2^t))
    rw [Nat.mul_succ,←pow_add] at hh
    have h := pow_le_pow_right₀ (show (1:ℕ) ≤ 2 by decide) (show t+t ≤ 16*t by omega)
    have h' := hf i hi
    change f i + 2^t*g i < 2^(16*t)
    omega
  have h₂ : lands (16*t) n (fun _ => 2^t-1) := fun _ _ =>
    lt_of_le_of_lt (Nat.sub_le ..) (pow_lt_pow_right₀ (by decide) (by omega))
  have he : (pile (16*t) n (fun i => f i + 2^t*g i) &&& ((2^t-1)*ones (16*t) n)) =
      pile (16*t) n f := by
    rw [ones_eq (by omega),pile_mul]
    simp only [mul_one]
    rw [pile_and h₁ h₂]
    refine pile_congr fun i hi => ?_
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf _ hi)]
  unfold stage
  simp only [he]
  simp only [Nat.shiftLeft_eq,pile_add,←pile_mul,Nat.add_sub_cancel_left]
  rw [mul_comm _ (2^(7*t)),←mul_assoc,←pow_add,show 7*t+t=8*t by omega]

def groupAt (q k : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  pile q k (fun j => f (i*k + j))

def strided (q k m : ℕ) (f : ℕ → ℕ) :=
  pile (8*(q*k)) m (groupAt q k f)

lemma step_strided (hq : 0 < q) (hk : 0 < k) (hf : lands q ((k+k)*m) f) :
    stage (q*k) m (strided q (k+k) m f) = strided q k (2*m) f := by
  let a := fun i => groupAt q k f (2*i)
  let b := fun i => groupAt q k f (2*i+1)
  have ha (i : ℕ) (hi : i < 2*m) : groupAt q k f i < 2^(q*k) := by
    apply pile_lt
    apply hf.sub
    have hh := Nat.mul_le_mul_right k hi
    rw [Nat.succ_mul] at hh
    linarith only [hh]
  have h₁ : lands (q*k) m a := fun i hi => ha _ (by omega)
  have h₂ : lands (q*k) m b := fun i hi => ha _ (by omega)
  have he : groupAt q (k+k) f = fun i => a i + 2^(q*k) * b i := by
    funext i
    unfold a b groupAt
    rw [pile_split q k k]
    rw [show i*(k+k)=2*i*k by ring]
    congr 2
    exact pile_congr fun j _ => by rw [show 2*i*k+(k+j) = (2*i+1)*k+j by ring]
  rw [strided,strided,he,show 8*(q*(k+k))=16*(q*k) by ring,
    stage_eq (Nat.mul_pos hq hk) h₁ h₂,pile_double,show 2*(8*(q*k))=16*(q*k) by ring]

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def repeatStage (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,x => x
  | k+1,m,x => repeatStage q k (2*m) (stage (q*2^k) m x)

lemma repeatStage_eq {q m k : ℕ} (hq : 0 < q) {f : ℕ → ℕ} (hf : lands q (2^k*m) f) :
    repeatStage q k m (strided q (2^k) m f) = pile (8*q) (2^k*m) f := by
  induction k generalizing m with
  | zero => simp [repeatStage,strided,groupAt,pile]
  | succ k ih =>
    rw [pow_succ',two_mul] at hf
    rw [repeatStage,pow_succ',two_mul (2^k),step_strided hq (by positivity) hf,
      show (2^k+2^k)*m=2^k*(2*m) by ring]
    exact ih (by rw [show 2^k*(2*m)=(2^k+2^k)*m by ring];exact hf)

def extendTo (f : ℕ → ℕ) (n i : ℕ) := if i < n then f i else 0

lemma pile_extend (q : ℕ) {n m : ℕ} (hn : n ≤ m) (f : ℕ → ℕ) :
    pile q m (extendTo f n) = pile q n f := by
  unfold pile
  symm
  apply sum_subset_zero_on_sdiff (range_mono hn)
  · intro i hi
    have hh := mt mem_range.mpr (mem_sdiff.mp hi).2
    simp [extendTo,hh]
  intro i hi
  simp [extendTo,mem_range.mp hi]

def stretch (k x : ℕ) := repeatStage 32 k 1 x

lemma stretch_eq {k n : ℕ} (hn : n ≤ 2^k) {f : ℕ → ℕ} (h : lands 32 n f) :
    stretch k (pile 32 n f) = pile 256 n f := by
  have hv : lands 32 (2^k*1) (extendTo f n) := by
    intro i _
    unfold extendTo
    split
    next hi => exact h i hi
    exact by decide
  have he := repeatStage_eq (by decide : 0 < 32) hv
  have hu (q m : ℕ) (g : ℕ → ℕ) : strided q m 1 g = pile q m g := by
    rw [strided,pile,sum_range_one,pow_zero,one_mul,groupAt]
    simp only [zero_mul,zero_add]
  rw [hu,mul_one,show (8:ℕ)*32 = 256 from rfl,pile_extend _ hn,pile_extend _ hn] at he
  exact he

def depthW (n : ℕ) :=
  if n ≤ 128 then 7 else if n ≤ 256 then 8 else if n ≤ 512 then 9
  else if n ≤ 1024 then 10 else if n ≤ 2048 then 11 else 12

lemma depthW_ok {n : ℕ} (hn : n ≤ lengthD) : n ≤ 2^(depthW n) := by
  unfold depthW
  have h : n ≤ 3240 := hn
  split_ifs <;> norm_num <;> omega

def inflate (n x : ℕ) := stretch (depthW n) x

theorem inflate_eq {n : ℕ} (hn : n ≤ lengthD) {f : ℕ → ℕ} (h : lands 32 n f) :
    inflate n (pile 32 n f) = pile 256 n f := stretch_eq (depthW_ok hn) h

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

structure Gauge where
  b : ℕ
  r : ℕ
  l : ℕ
  m : ℕ
  deriving DecidableEq

def Gauge.beta (g : Gauge) := grid / g.r
def Gauge.span (g : Gauge) := (g.l + g.m) * g.beta
def Gauge.high (g : Gauge) := 24*(261-5*g.b)
def Gauge.low (g : Gauge) := bottomN g.b * 3 / 250 - g.span
def Gauge.len (g : Gauge) := g.high + 1 - g.low

def Gauge.first (g : Gauge) (J : ℕ) : ℤ :=
  250 * ((g.high:ℤ)-J) * g.r

def Gauge.last (g : Gauge) (J : ℕ) : ℤ :=
  (3*(bottomN g.b:ℤ) - 250*((J:ℤ)+1))*g.r

def Gauge.den (g : Gauge) (J : ℕ) : ℕ :=
  913410 - 250 * min g.high (J+1+g.span)

def gscale : ℕ := 2^32

def Gauge.mass (g : Gauge) (J : ℕ) :=
  60000 * (curve g.l g.m (g.first J / waveUnit) 0 -
    curve g.l g.m (g.last J / waveUnit) 0) / (g.den J:ℝ)

def Gauge.fee (g : Gauge) (P : ShapeC) (J : ℕ) :=
  let y := ((evaluateC P (g.first J) - evaluateC P (g.last J)) * (60000:ℤ) * gscale).toNat
  let d := waveDen * g.den J
  (y + d - 1)/d

lemma Gauge.high_eq {g : Gauge} (hb : Breeze.zone g.b) :
    (g.high:ℝ) = top g.b * grid := by
  rw [Gauge.high,top_eq hb,Nat.cast_mul,Nat.cast_sub
    (show 5*g.b ≤ 261 by have := hb.2;omega),Nat.cast_mul]
  norm_num [grid]
  ring

lemma Gauge.high_le {g : Gauge} (hb : Breeze.zone g.b) : g.high ≤ 3144 := by
  have h := hb.1
  unfold Gauge.high
  omega

lemma Gauge.low_le {g : Gauge} (hb : Breeze.zone g.b) : g.low ≤ g.high := by
  rw [Gauge.low]
  apply (Nat.sub_le ..).trans
  rw [Gauge.high]
  obtain ⟨h₁,h₂⟩ := hb
  generalize g.b = b at *
  interval_cases b <;> norm_num [bottomN]

lemma Gauge.len_le {g : Gauge} (hb : Breeze.zone g.b) : g.len ≤ lengthD := by
  have h := high_le hb
  unfold Gauge.len
  exact (Nat.sub_le ..).trans (Nat.succ_le_succ h |>.trans (show 3145 ≤ lengthD by decide))

lemma Gauge.den_pos {g : Gauge} (hb : Breeze.zone g.b) (J : ℕ) : 0 < g.den J := by
  have h := high_le hb
  unfold Gauge.den
  omega

lemma Gauge.fee_le {g : Gauge} (hb : Breeze.zone g.b) {P : ShapeC}
    (hp : realizes P g.l g.m) (J : ℕ) :
    g.mass J ≤ (g.fee P J:ℝ) / gscale := by
  let y := (evaluateC P (g.first J) - evaluateC P (g.last J)) * (60000:ℤ) * gscale
  let d := waveDen * g.den J
  have hd : 0 < d := Nat.mul_pos (by decide +kernel) (den_pos hb J)
  have hr : (y:ℝ) ≤ (d:ℝ) * (g.fee P J:ℝ) := by
    have he : y ≤ ((y.toNat:ℕ):ℤ) := Int.self_le_toNat _
    have h' : y ≤ ((d * g.fee P J:ℕ):ℤ) := he.trans (by exact_mod_cast round_up y.toNat d hd)
    exact_mod_cast h'
  unfold y d at hr
  push_cast at hr
  rw [hp,hp] at hr
  have h₁ : (0:ℝ) < g.den J := by exact_mod_cast den_pos hb J
  have h₂ : (0:ℝ) < gscale := by exact_mod_cast (show 0 < gscale by decide)
  rw [Gauge.mass,div_le_div_iff₀ h₁ h₂]
  apply le_of_mul_le_mul_left _ waveDen_pos
  linarith only [hr]

def fill (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => let w := f n
           if w < gscale then fill f n + (w <<< (32*n)) else 2^(32*lengthD)

theorem fill_eq {f : ℕ → ℕ} {n : ℕ} (h : fill f n < 2^(32*lengthD)) :
    lands 32 n f ∧ fill f n = pile 32 n f := by
  induction n with
  | zero => exact ⟨fun _ hh => by omega,by simp [fill,pile]⟩
  | succ n ih =>
    rw [fill] at h ⊢
    by_cases hg : f n < gscale
    · simp only [ite_eq_left hg] at h ⊢
      obtain ⟨hs,he⟩ := ih (lt_of_le_of_lt (Nat.le_add_right _ _) h)
      constructor
      · intro i hi
        obtain rfl|hi := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)
        · exact hg
        exact hs _ hi
      rw [he,pile,pile,sum_range_succ,Nat.shiftLeft_eq,Nat.pow_mul,mul_comm (f n)]
    simp [hg] at h

def packed (g : Gauge) (P : ShapeC) :=
  fill (fun i => g.fee P (g.high-i)) g.len

def agrees (g : Gauge) (x : ℕ) :=
  ∃ P : ShapeC, realizes P g.l g.m ∧ packed g P = x ∧ x < 2^(32*lengthD)

lemma agree {g : Gauge} {P : ShapeC} {x : ℕ}
    (hp : realizes P g.l g.m) (he : packed g P = x ∧ x < 2^(32*lengthD)) : agrees g x :=
  ⟨P,hp,he⟩

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def address (g : Gauge) := ((g.b*13+g.r)*9+g.l)*9+g.m

inductive Rack where
  | empty
  | node (g : Gauge) (x : ℕ) (left right : Rack)

def Rack.look : Rack → Gauge → Option ℕ
  | .empty,_ => none
  | .node g x a b, t =>
    if address t < address g then a.look t
    else if address g < address t then b.look t
    else if g = t then some x else none

def Rack.bin (p : Rack) (g : Gauge) := (p.look g).getD 0

def Rack.ok (p : Rack) :=
  ∀ g : Gauge, ∀ x : ℕ, p.look g = some x → agrees g x

theorem Rack.empty_ok : Rack.empty.ok := by
  intro g x h
  simp [Rack.look] at h

theorem Rack.node_ok {g : Gauge} {x : ℕ} {a b : Rack}
    (h : agrees g x) (ha : a.ok) (hb : b.ok) : (Rack.node g x a b).ok := by
  intro t y ht
  rw [Rack.look] at ht
  split at ht
  · exact ha t y ht
  split at ht
  · exact hb t y ht
  split at ht
  next h' =>
    subst t
    cases ht
    exact h
  contradiction

lemma Rack.ok.find {p : Rack} (h : p.ok) {g : Gauge} (hg : (p.look g).isSome) :
    agrees g (p.bin g) := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
  simp only [bin,hx,Option.getD_some]
  exact h g x hx

def dims (e : Order) (K : Corner) : Gauge := ⟨e.b,e.r,leftK K,rightK K⟩

def stocked (p : Rack) (e : Order) :=
  (List.range (e.L.length+1)).all fun j =>
    (p.look ⟨e.b,e.r,e.L.length-j,j⟩).isSome

lemma stocked_find {p : Rack} (h : p.ok) {e : Order} (hv : stocked p e)
    {K : Corner} (hk : K ∈ corners e.r e.L) : agrees (dims e K) (p.bin (dims e K)) := by
  have hn : e.L.length = leftK K + rightK K := by
    rw [countK,← (corners_key hk).1,List.length_map]
  have hr := List.all_eq_true.mp hv (rightK K) (List.mem_range.mpr (by omega))
  rw [show e.L.length - rightK K = leftK K by omega] at hr
  exact h.find hr

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def validG (g : Gauge) := Breeze.zone g.b ∧ 0 < g.r ∧ g.r ∣ grid

def origin (r : ℕ) (K : Corner) := baseK r K * (grid/r)
def position (r : ℕ) (K : Corner) (i : ℕ) := origin r K + i

variable {g : Gauge} {e : Order} {K : Corner}

lemma valid_gauge (he : valid e) (K : Corner) : validG (dims e K) :=
  ⟨he.2.2.1,he.1,he.2.1⟩

lemma beta_mul {r : ℕ} (hr : r ∣ grid) :
    ((grid/r:ℕ):ℝ) * r = grid := by exact_mod_cast Nat.div_mul_cancel hr

lemma origin_eq {r : ℕ} (hr : r ∣ grid) (K : Corner) :
    (origin r K:ℝ) * r = baseK r K * (grid:ℝ) := by
  rw [origin,Nat.cast_mul,mul_assoc,beta_mul hr]

lemma upper_eq (he : valid e) (K : Corner) (i : ℕ) :
    (((dims e K).first (position e.r K i):ℝ) / waveUnit) =
      larger e.b i * e.r - baseK e.r K := by
  have h := Gauge.high_eq (g := dims e K) he.2.2.1
  rw [Gauge.first,larger,position]
  push_cast
  rw [h,show (dims e K).b = e.b from rfl,show (dims e K).r = e.r from rfl]
  have hh := origin_eq he.2.1 K
  norm_num [waveUnit,grid] at hh ⊢
  linarith only [hh]

lemma lower_eq (he : valid e) (K : Corner) (i : ℕ) :
    (((dims e K).last (position e.r K i):ℝ) / waveUnit) =
      smaller e.b i * e.r - baseK e.r K := by
  rw [Gauge.last,smaller,bottom,position]
  push_cast
  rw [show (dims e K).b = e.b from rfl,show (dims e K).r = e.r from rfl]
  have hh := origin_eq he.2.1 K
  norm_num [waveUnit,grid] at hh ⊢
  linarith only [hh]

lemma span_eq (he : valid e) (K : Corner) :
    ((dims e K).span:ℝ) * e.r = (K.length:ℝ)*grid := by
  simp only [Gauge.span,Gauge.beta,dims,countK,Nat.cast_mul,mul_assoc,beta_mul he.2.1]

lemma cap_eq (he : valid e) (K : Corner) (i : ℕ) :
    (min (dims e K).high (position e.r K i+1+(dims e K).span):ℝ) =
      unitCap e.b e.r K i * grid := by
  have hr : (0:ℝ) < e.r := by exact_mod_cast he.1
  rw [unitCap,min_mul_of_nonneg _ _ grid_pos.le]
  have hu : ((dims e K).high:ℝ) = top e.b * grid :=
    Gauge.high_eq (g := dims e K) he.2.2.1
  simp only [position,Nat.cast_add,hu]
  congr 1
  have h₁ := origin_eq he.2.1 K
  have h₂ := span_eq he K
  norm_num [grid] at h₁ h₂ ⊢
  field_simp
  linarith only [h₁,h₂]

lemma den_eq (he : valid e) (K : Corner) (i : ℕ) :
    ((dims e K).den (position e.r K i):ℝ) =
      waveUnit * (roof - unitCap e.b e.r K i) := by
  have ht := Gauge.high_le (g := dims e K) he.2.2.1
  have hd : 250 * min (dims e K).high (position e.r K i + 1 + (dims e K).span) ≤ 913410 := by
    omega
  rw [Gauge.den,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_min,Nat.cast_add,Nat.cast_add,Nat.cast_one,cap_eq he]
  norm_num [waveUnit,grid,roof]
  ring

def share (e : Order) (K : Corner) (i : ℕ) :=
  cell.val * invAsk e.b e.r K i * (cum e.r K (larger e.b i) - cum e.r K (smaller e.b i))

theorem share_eq (he : valid e) (K : Corner) (i : ℕ) :
    share e K i = (dims e K).mass (position e.r K i) := by
  rw [share,Gauge.mass,upper_eq he,lower_eq he,den_eq he,invAsk,cum,cum]
  have hc := cell.pos
  have hh := unitCap_gap he.2.2.1 e.r K i
  simp only [dims,waveUnit]
  field_simp
  ring

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

variable {e : Order} {K : Corner} {i : ℕ}

lemma share_exists (he : valid e) (hv : share e K i ≠ 0) :
    ∃ X A, activity X e.r K A ≠ 0 ∧ inBand (smaller e.b i) (larger e.b i) (Breeze.mass X A) := by
  by_contra! h
  have h₁ (X : ℕ) : panel 0 X e.r K (smaller e.b i) (larger e.b i) = 0 := by
    refine sum_eq_zero fun A _ => ?_
    split
    next ha =>
      have hz : activity X e.r K A = 0 := by_contra fun hn => h X A hn ha
      rw [show mon (wt X) A = mon (score X) A * mon dens A by simp [mon,wt,prod_mul_distrib],
        mul_right_comm,←activity,hz,zero_mul]
    rfl
  have ht := panel_limit 0 he.1 K (band_le he.2.2.1 i) (band_cell he.2.2.1 i)
  simp only [h₁] at ht
  have hh := tendsto_nhds_unique ht (tendsto_const_nhds (x := (0:ℝ)))
  exact hv (by rw [share,hh,mul_zero])

lemma share_high (he : valid e) (hv : share e K i ≠ 0) :
    position e.r K i ≤ (dims e K).high := by
  obtain ⟨X,A,hp,ht⟩ := share_exists he hv
  have hr : (0:ℝ) < e.r := by exact_mod_cast he.1
  have h := (div_le_iff₀ hr).mp ((activity_span he.1 K A hp).1.trans ht.2)
  have hw : 0 ≤ ((dims e K).first (position e.r K i):ℝ)/waveUnit := by
    rw [upper_eq he]
    exact sub_nonneg.mpr h
  have ha := (le_div_iff₀ unit_pos).mp hw
  rw [zero_mul,Gauge.first] at ha
  push_cast at ha
  rw [show (dims e K).r = e.r from rfl,mul_nonneg_iff_of_pos_right hr,
    mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 250),sub_nonneg] at ha
  exact_mod_cast ha

lemma share_low (he : valid e) (hv : share e K i ≠ 0) :
    (dims e K).low ≤ position e.r K i := by
  obtain ⟨X,A,hp,ht⟩ := share_exists he hv
  have hr : (0:ℝ) < e.r := by exact_mod_cast he.1
  have h := (lt_div_iff₀ hr).mp (ht.1.trans_le (activity_span he.1 K A hp).2)
  have hw : ((dims e K).last (position e.r K i):ℝ)/waveUnit < K.length := by
    rw [lower_eq he]
    linarith only [h]
  have hs := span_eq he K
  rw [div_lt_iff₀ unit_pos,Gauge.last] at hw
  push_cast at hw
  rw [show (dims e K).r = e.r from rfl] at hw
  rw [Gauge.low,Nat.sub_le_iff_le_add]
  by_contra! hh
  have ht' : (position e.r K i + (dims e K).span + 1)*250 ≤ bottomN (dims e K).b * 3 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 250)).mp hh
  have hu : ((position e.r K i:ℝ)+(dims e K).span+1)*250 ≤ (bottomN (dims e K).b:ℝ)*3 := by
    exact_mod_cast ht'
  norm_num [grid,waveUnit] at hs hw
  linarith only [hw,hs,mul_le_mul_of_nonneg_right hu hr.le]

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def pFloor (Y W : Coeffs) :=
  Y 0 * W 0 + Y 1 * W 1 + Y 2 * W 2 + Y 3 * W 3 + Y 4 * W 4 + Y 5 * W 5 +
  clipped (Y 2) * W 0 +
  clipped (Y 3) * (W 0 + 3 * W 1) +
  clipped (Y 4) * (W 0 + 4 * W 1 + 6 * W 2) +
  clipped (Y 5) * (W 0 + 5 * W 1 + 10 * W 2 + 10 * W 3)

def pTilt (Y W : Coeffs) :=
  Y 1 * W 0 + (2*Y 2) * W 1 + (3*Y 3) * W 2 + (4*Y 4) * W 3 + (5*Y 5) * W 4

set_option maxHeartbeats 700000 in
lemma pFloor_eq (Y : Coeffs) (i : ℕ) (w : ℤ) :
    pFloor Y (fun j => w * (i:ℤ)^j) = w * term0 Y i := by
  unfold term0 pFloor
  norm_num [sum_range_succ,initial,bend,velocity]
  ring

lemma pTilt_eq (Y : Coeffs) (i : ℕ) (w : ℤ) :
    pTilt Y (fun j => w * (i:ℤ)^j) = w * term1 Y i := by
  unfold term1 pTilt
  norm_num [sum_range_succ,velocity]
  ring

lemma pFloor_stack {q n : ℕ} (Y : Coeffs) (f : ℕ → Coeffs) :
    pFloor Y (fun j => stack q n (fun i => f i j)) =
    stack q n (fun i => pFloor Y (f i)) := by
  simp only [pFloor,stack_add,stack_mul]

lemma pTilt_stack {q n : ℕ} (Y : Coeffs) (f : ℕ → Coeffs) :
    pTilt Y (fun j => stack q n (fun i => f i j)) =
    stack q n (fun i => pTilt Y (f i)) := by
  simp only [pTilt,stack_add,stack_mul]

def layer (d : Bool) (s i j : ℕ) := (columnD d (s+i):ℤ) * (↑(s+i):ℤ)^j

lemma pFloor_section {t : Tables} (ht : tables_ok t) (Y : Coeffs) (d : Bool)
    {s n : ℕ} (hs : s+n ≤ lengthD) :
    pFloor Y (sectionAt t d s n) =
    stack 256 n (fun i => (columnD d (s+i):ℤ)*term0 Y (s+i)) := by
  have he : pFloor Y (sectionAt t d s n) =
      pFloor Y (fun j => stack 256 n (fun i => layer d s i j)) := by
    unfold pFloor
    simp only [sectionAt_eq ht d hs (by decide : 0 ≤ 5),
      sectionAt_eq ht d hs (by decide : 1 ≤ 5),sectionAt_eq ht d hs (by decide : 2 ≤ 5),
      sectionAt_eq ht d hs (by decide : 3 ≤ 5),sectionAt_eq ht d hs (by decide : 4 ≤ 5),
      sectionAt_eq ht d hs (by decide : 5 ≤ 5),layer]
  rw [he,pFloor_stack]
  exact stack_congr fun i _ => pFloor_eq Y _ _

lemma pTilt_section {t : Tables} (ht : tables_ok t) (Y : Coeffs) (d : Bool)
    {s n : ℕ} (hs : s+n ≤ lengthD) :
    pTilt Y (sectionAt t d s n) =
    stack 256 n (fun i => (columnD d (s+i):ℤ)*term1 Y (s+i)) := by
  have he : pTilt Y (sectionAt t d s n) =
      pTilt Y (fun j => stack 256 n (fun i => layer d s i j)) := by
    unfold pTilt
    simp only [sectionAt_eq ht d hs (by decide : 0 ≤ 5),
      sectionAt_eq ht d hs (by decide : 1 ≤ 5),sectionAt_eq ht d hs (by decide : 2 ≤ 5),
      sectionAt_eq ht d hs (by decide : 3 ≤ 5),sectionAt_eq ht d hs (by decide : 4 ≤ 5),layer]
  rw [he,pTilt_stack]
  exact stack_congr fun i _ => pTilt_eq Y _ _

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def suitable (Y : Coeffs) :=
  (List.range 6).all fun j => decide (|Y j| * (4096:ℤ)^j ≤ 2^128)

lemma clipped_le (x : ℤ) : |clipped x| ≤ |x| := by
  rw [clipped,abs_of_nonneg (le_max_right ..)]
  exact max_le (le_abs_self _) (abs_nonneg _)

variable {Y : Coeffs} {i j : ℕ}
lemma suitable_le (h : suitable Y) (hj : j < 6) :
    |Y j| * (4096:ℤ)^j ≤ 2^128 :=
  of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

lemma power_le (hi : i < lengthD) (j : ℕ) : (i:ℤ)^j ≤ 4096^j :=
  pow_le_pow_left₀ (by positivity) (by exact_mod_cast
    (hi.le.trans (show lengthD ≤ 4096 by decide))) _

lemma velocity_le (hi : i < lengthD) (hj : j < 6) :
    |velocity j i| ≤ 5*(4096:ℤ)^j := by
  have hv : (j:ℤ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hj
  rw [velocity,abs_of_nonneg (by positivity)]
  exact mul_le_mul hv ((power_le hi (j-1)).trans
    (pow_le_pow_right₀ (by decide) (Nat.sub_le ..))) (by positivity) (by decide)

lemma bend_le (hi : i < lengthD) (hj : j < 6) :
    |bend j i| ≤ 7*(4096:ℤ)^j := by
  have h' : (i:ℤ)+1 ≤ 4096 := by exact_mod_cast
    ((show i+1 ≤ lengthD from hi).trans (show lengthD ≤ 4096 by decide))
  have h₁ : |((i:ℤ)+1)^j| ≤ 4096^j := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) h' _
  have h₂ : |(i:ℤ)^j| ≤ 4096^j := by
    rw [abs_of_nonneg (by positivity)]
    exact power_le hi _
  apply le_trans (abs_sub ..)
  have h := add_le_add ((abs_sub ..).trans (add_le_add h₁ h₂)) (velocity_le hi hj)
  exact h.trans (le_of_eq (by ring))

lemma term1_le (h : suitable Y) (hi : i < lengthD) : |term1 Y i| ≤ (2:ℤ)^133 := by
  apply le_trans (abs_sum_le_sum_abs ..)
  have hv (j : ℕ) (hj : j ∈ range 6) : |Y j * velocity j i| ≤ 5*(2:ℤ)^128 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (velocity_le hi (mem_range.mp hj)) (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (suitable_le h (mem_range.mp hj)) (by decide)
  apply (sum_le_sum hv).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  decide +kernel

lemma term0_le (h : suitable Y) (hi : i < lengthD) : |term0 Y i| ≤ (2:ℤ)^134 := by
  apply le_trans (abs_sum_le_sum_abs ..)
  have hv (j : ℕ) (hj : j ∈ range 6) : |initial (Y j) j i| ≤ 8*(2:ℤ)^128 := by
    rw [initial]
    apply le_trans (abs_add_le ..)
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (i:ℤ)^j by positivity)]
    have h₁ := suitable_le h (mem_range.mp hj)
    have h₂ := mul_le_mul (clipped_le (Y j)) (bend_le hi (mem_range.mp hj))
      (abs_nonneg _) (abs_nonneg _)
    rw [mul_left_comm |Y j|] at h₂
    exact (add_le_add ((mul_le_mul_of_nonneg_left (power_le hi j) (abs_nonneg _)).trans h₁)
      (h₂.trans (mul_le_mul_of_nonneg_left h₁ (by decide)))).trans (by decide +kernel)
  apply (sum_le_sum hv).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  decide +kernel

lemma penalty_bound (h : suitable Y) (hi : i < lengthD) :
    |term0 Y i + clipped (term1 Y i)| ≤ (2:ℤ)^135 :=
  (abs_add_le ..).trans ((add_le_add (term0_le h hi)
    ((clipped_le _).trans (term1_le h hi))).trans (by decide +kernel))

lemma weighted_bound (d : Bool) (hi : i < lengthD) {x : ℤ} (hx : |x| ≤ 2^135) :
    |(columnD d i:ℤ)*x| ≤ 2^191 := by
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (columnD d i:ℤ) from Int.natCast_nonneg _)]
  have hh : (columnD d i:ℤ) ≤ 100000000000001 := by
    exact_mod_cast (show columnD d i ≤ 100000000000001 from columnD_checked d hi)
  exact (mul_le_mul hh hx (abs_nonneg _) (by decide)).trans (by decide +kernel)

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def vector (t : Tables) (Y : Coeffs) (d : Bool) (s n : ℕ) : ℤ :=
  let W := sectionAt t d s n
  rectify 255 n (pFloor Y W + rectify 255 n (pTilt Y W))

def cash (Y : Coeffs) (d : Bool) (i : ℕ) := (columnD d i:ℤ) * penalty Y i

lemma times_clipped (a : ℕ) (x : ℤ) : clipped (a*x) = a * clipped x := by
  rw [clipped,clipped,mul_max_of_nonneg _ _ (Int.natCast_nonneg _),mul_zero]

variable {t : Tables} {Y Y' : Coeffs} {s n : ℕ}

lemma vector_eq (ht : tables_ok t) (h : suitable Y) (d : Bool) (hs : s+n ≤ lengthD) :
    vector t Y d s n = stack 256 n (fun i => cash Y d (s+i)) := by
  have hi (i : ℕ) (hh : i < n) : s+i < lengthD := by omega
  have h₁ (i : ℕ) (hh : i < n) : |(columnD d (s+i):ℤ) * term1 Y (s+i)| < 2^255 :=
    lt_of_le_of_lt (weighted_bound d (hi i hh) ((term1_le h (hi i hh)).trans (by decide +kernel)))
      (by decide +kernel)
  have h₂ (i : ℕ) (hh : i < n) :
      |(columnD d (s+i):ℤ)*term0 Y (s+i) + clipped (columnD d (s+i)*term1 Y (s+i))| < 2^255 := by
    rw [times_clipped,←mul_add]
    exact lt_of_le_of_lt (weighted_bound d (hi i hh) (penalty_bound h (hi i hh))) (by decide +kernel)
  simp only [vector,pFloor_section ht Y d hs,pTilt_section ht Y d hs]
  rw [rectify_eq (k := 255) (f := fun i => (columnD d (s+i):ℤ)*term1 Y (s+i)) h₁,
    stack_add,rectify_eq (k := 255) (f := fun i =>
      (columnD d (s+i):ℤ)*term0 Y (s+i) + clipped (columnD d (s+i)*term1 Y (s+i))) h₂]
  apply stack_congr
  intro i _
  rw [times_clipped,←mul_add,times_clipped]
  rfl

lemma cash_le (h : suitable Y) (d : Bool) {i : ℕ} (hi : i < lengthD) :
    |cash Y d i| ≤ 2^191 :=
  weighted_bound d hi ((clipped_le _).trans (penalty_bound h hi))

def combinedCash (Y Y' : Coeffs) (i : ℕ) := cash Y false i + cash Y' true i

def combine (t : Tables) (Y Y' : Coeffs) (s n : ℕ) (p : ℕ) :=
  splice n (vector t Y false s n + vector t Y' true s n) p

theorem combine_eq (ht : tables_ok t) (h : suitable Y) (h' : suitable Y')
    (hs : s+n ≤ lengthD) {g : ℕ → ℕ} (hg : lands 32 n g) :
    combine t Y Y' s n (pile 256 n g) =
      ∑ i ∈ range n, combinedCash Y Y' (s+i) * (g (n-1-i):ℤ) := by
  rw [combine,vector_eq ht h false hs,vector_eq ht h' true hs,stack_add,←stack_pile]
  refine splice_eq (by omega) ?_ ?_
  · intro i hi
    have hu : s+i < lengthD := by omega
    exact (abs_add_le ..).trans ((add_le_add (cash_le h false hu)
      (cash_le h' true hu)).trans (by decide +kernel))
  intro i hi
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast (hg i hi).le

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def startAt (e : Order) (K : Corner) := (dims e K).low - origin e.r K
def countAt (e : Order) (K : Corner) :=
  (dims e K).high + 1 - (origin e.r K + startAt e K)

variable {e : Order} {K : Corner} {s n : ℕ} {g : Gauge}

lemma start_count (he : valid e) (K : Corner) :
    startAt e K + countAt e K ≤ lengthD := by
  have ht := Gauge.high_le (g := dims e K) he.2.2.1
  have hl := Gauge.low_le (g := dims e K) he.2.2.1
  have hn : lengthD = 3240 := rfl
  unfold countAt startAt
  omega

lemma count_len (e : Order) (K : Corner) : countAt e K ≤ (dims e K).len := by
  unfold countAt startAt Gauge.len
  omega

lemma pos_reverse {i : ℕ} (hi : i < countAt e K) :
    (dims e K).high - (countAt e K - 1 - i) = position e.r K (startAt e K+i) := by
  unfold position
  unfold countAt at *
  omega

lemma reduce_sum (he : valid e) (K : Corner) (f : ℕ → ℝ) :
    (∑ i ∈ range lengthD, f i * share e K i) =
      ∑ i ∈ range (countAt e K), f (startAt e K+i) * share e K (startAt e K+i) := by
  have hs := start_count he K
  have hr : (∑ j ∈ Ico (startAt e K) (startAt e K + countAt e K), f j * share e K j) =
      ∑ i ∈ range (countAt e K), f (startAt e K+i) * share e K (startAt e K+i) := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  rw [←hr]
  symm
  apply sum_subset
  · intro j hj
    exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le hs)
  intro i _ h
  rw [mem_Ico] at h
  by_cases hv : share e K i = 0
  · rw [hv,mul_zero]
  have hh := share_high he hv
  have hl := share_low he hv
  unfold position at hh hl
  unfold countAt startAt at h
  omega

def stick (p : Rack) (e : Order) (K : Corner) :=
  let g := dims e K
  select 256 0 (countAt e K) (inflate g.len (p.bin g))

lemma pill {f : ℕ → ℕ} (h : lands 32 n f) : lands 256 n f :=
  fun i hi => (h i hi).trans (by decide +kernel)

lemma stick_eq {p : Rack} (he : valid e) (K : Corner)
    {P : ShapeC} (hx : packed (dims e K) P = p.bin (dims e K))
    (hu : p.bin (dims e K) < 2^(32*lengthD)) :
    let g := dims e K
    let h := fun j => g.fee P (g.high-j)
    lands 32 (countAt e K) h ∧ stick p e K = pile 256 (countAt e K) h := by
  have hv := hx.trans_lt hu
  unfold packed at hv
  obtain ⟨h,h'⟩ := fill_eq hv
  refine ⟨h.left (count_len ..),?_⟩
  simp only [stick,←hx,packed,h',inflate_eq (Gauge.len_le (g := dims e K) he.2.2.1) h]
  rw [select_eq (pill h) (show 0+countAt e K ≤ _ by rw [zero_add];exact count_len _ _)]
  simp only [zero_add]

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def gross (t : Tables) (p : Rack) (e : Order) (K : Corner) (Y Y' : Coeffs) :=
  combine t Y Y' (startAt e K) (countAt e K) (stick p e K)

def payD (e : Order) (K : Corner) :=
  commonScale e.r * divisor e.r e.L K * grid * scaleD

def net (t : Tables) (p : Rack) (e : Order) (K : Corner) (Y Y' : Coeffs) : ℕ :=
  let d := payD e K * gscale
  ((gross t p e K Y Y').toNat + d - 1)/d

def estimate (e : Order) (K : Corner) (Y Y' : Coeffs) :=
  ∑ i ∈ range lengthD, (combinedCash Y Y' i:ℝ) * share e K i

variable {t : Tables} {p : Rack} {e : Order} {K : Corner} {Y Y' : Coeffs}

lemma cash_nn (Y : Coeffs) (d : Bool) (i : ℕ) : 0 ≤ cash Y d i :=
  mul_nonneg (Int.natCast_nonneg _) (penalty_nn ..)

lemma gscale_pos : (0:ℝ) < gscale := by exact_mod_cast (show 0 < gscale by decide)

theorem gross_upper (ht : tables_ok t) (he : valid e) (hp : agrees (dims e K) (p.bin (dims e K)))
    (h : suitable Y) (h' : suitable Y') :
    estimate e K Y Y' ≤ (gross t p e K Y Y':ℝ) / gscale := by
  obtain ⟨P,hP,hx,hu⟩ := hp
  obtain ⟨hg,hv⟩ := stick_eq he K hx hu
  rw [gross,hv,combine_eq ht h h' (start_count he _) hg,estimate,reduce_sum he,
    Int.cast_sum,sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [Int.cast_mul,Int.cast_natCast,mul_div_assoc,share_eq he,pos_reverse (mem_range.mp hi)]
  have hn : (0:ℝ) ≤ (combinedCash Y Y' (startAt e K+i):ℝ) := by
    have hs := add_nonneg (cash_nn Y false (startAt e K+i)) (cash_nn Y' true (startAt e K+i))
    exact_mod_cast (show 0 ≤ combinedCash Y Y' (startAt e K+i) from hs)
  exact mul_le_mul_of_nonneg_left (Gauge.fee_le (g := dims e K) he.2.2.1 hP _) hn

lemma payD_pos (he : valid e) (hk : K ∈ corners e.r e.L) : 0 < payD e K := by
  have hh := divisor_pos he.1 (fun i hi =>
    (show 0 < 3 by decide).trans_le (he.2.2.2.2.2.2 i hi).1) hk
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (scale_pos he.1) hh) (by decide)) (by decide)

lemma net_upper (ht : tables_ok t) (he : valid e) (hk : K ∈ corners e.r e.L)
    (hp : agrees (dims e K) (p.bin (dims e K))) (h : suitable Y) (h' : suitable Y') :
    estimate e K Y Y' / payD e K ≤ (net t p e K Y Y':ℝ) := by
  have hd := payD_pos he hk
  let w := gross t p e K Y Y'
  let d := payD e K * gscale
  have hd' : 0 < d := Nat.mul_pos hd (by decide)
  have h₁ : w ≤ ((d * net t p e K Y Y':ℕ):ℤ) :=
    (Int.self_le_toNat w).trans (by exact_mod_cast round_up w.toNat d hd')
  have h₂ : (w:ℝ) ≤ (d:ℝ) * (net t p e K Y Y':ℝ) := by exact_mod_cast h₁
  unfold d at h₂
  rw [Nat.cast_mul] at h₂
  rw [div_le_iff₀ (show (0:ℝ)<payD e K by exact_mod_cast hd)]
  refine (gross_upper ht he hp h h').trans ?_
  rw [div_le_iff₀ gscale_pos]
  exact h₂.trans (le_of_eq (by ring))

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

open Aero Screen Packed

lemma represents {L : List ℕ} (hs : sorted L) :
    ∃ f : ℕ → ℕ, ∃ A : Parts, key f A = L := by
  induction L with
  | nil => exact ⟨id,∅,by simp [key]⟩
  | cons k L ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hs
    obtain ⟨f,A,ha⟩ := ih h₂
    obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset A
    let g := fun q => if q=p then k else f q
    have he : g p = k := ite_eq_left rfl
    have hu (q : ℕ) (hq : q ∈ A) : g q = f q :=
      ite_eq_right (fun hh : q = p => hp (hh ▸ hq))
    have ht : key g A = key f A := by
      apply key_unique (key_sorted ..)
      intro j
      rw [key_count]
      exact congrArg card (filter_congr fun q hq => by rw [hu q hq])
    refine ⟨g,insert p A,?_⟩
    rw [key_min g hp,he,ht,ha]
    intro q hq
    rw [he,hu q hq]
    exact h₁ _ (by rw [←ha];exact (key_mem ..).mpr ⟨q,hq,rfl⟩)

def usePlane (t : Atlas) (e : Order) (d : Bool) := Screen.unpack 5 30 limb (t d) e.L

lemma usePlane_eq {a : Rates} {t : Atlas} (h : Layout a t) {e : Order} (he : valid e) (d : Bool) :
    Within 5 e.L (usePlane t e d) (plates a d e.L) := by
  obtain ⟨_,hs,hl,_,hd⟩ := he.2.2
  obtain ⟨f,A,ha⟩ := represents hs
  have hv : ∀ i ∈ e.L, 0 < i ∧ i ≤ 30 := fun i hi => by have := hd i hi;omega
  exact (h.matching (by omega) hv ha d).1

def fast (a : Rates) (t : Atlas) (e : Order) (K : Corner) (d : Bool) : Coeffs :=
  fun j => if j ≤ 5 then
    scaled (entry (compact a.angle) (usePlane t e d) (singleR a d e.b) e.b e.L.sum e.r K) j
    else keySeries a e.b e.r e.L K d j

theorem fast_eq {a : Rates} {t : Atlas} (h : Layout a t) {e : Order} (he : valid e) {K : Corner}
    (hk : K ∈ corners e.r e.L) (d : Bool) :
    fast a t e K d = keySeries a e.b e.r e.L K d := by
  funext j
  rw [fast]
  split
  next hj =>
    have hm := usePlane_eq h he d
    have hx : tallyK (bigSlope (usePlane t e d) (singleR a d e.b) e.b j) K =
        tallyK (bigSlope (plates a d e.L) (singleR a d e.b) e.b j) K := by
      unfold tallyK bigSlope
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      rw [hm.slope _ (show p.k ∈ e.L by rw [←(corners_key hk).1];exact List.mem_map_of_mem hp) j hj]
    rw [scaled,entry,compact_eq,hx,bigBase,hm.base j hj]
    rfl
  rfl

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

def itemK (a : Rates) (e : Order) (K : Corner) :=
  let f := fees a e.b e.r e.L
  (bundle e.b e.r e.L f false K).price + (bundle e.b e.r e.L f true K).price

def billK (a : Rates) (e : Order) (K : Corner) := keySeries a e.b e.r e.L K

lemma stamp_eq (a : Rates) (e : Order) (K : Corner) (i : ℕ) (d : Bool) :
    (stamp e.b e.r e.L (fees a e.b e.r e.L) d K i).price =
      ((cash (billK a e K d) d i:ℝ) * share e K i) / payD e K := by
  simp only [stamp,cost,perUnit,fees,cash,share,billK,payD,densityD,realD,
    unitD,tick,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma itemK_eq (a : Rates) (e : Order) (K : Corner) :
    itemK a e K =
      estimate e K (billK a e K false) (billK a e K true) / payD e K := by
  simp only [itemK,bundle,collect,walk_range,stamp_eq,estimate,combinedCash,
    Int.cast_add,add_mul,sum_add_distrib,add_div,sum_div]

lemma item_eq (a : Rates) (e : Order) :
    (Order.item a e).price = walk (corners e.r e.L) (itemK a e) := by
  simp only [Order.item,pair,invoice,collect,walk_cons,walk_nil,add_zero]
  unfold itemK
  rw [walk_add]

lemma itemK_zero (a : Rates) {e : Order} (h : valid e)
    {K : Corner} (hi : (dims e K).high < origin e.r K) : itemK a e K = 0 := by
  have hv (i : ℕ) : share e K i = 0 := by
    by_contra he
    have ht := share_high h he
    unfold position at ht
    omega
  simp only [itemK_eq,estimate,hv,mul_zero,sum_const_zero,zero_div]

open Aero

structure Method where
  a : Rates
  library : Atlas
  powder : Tables
  book : Rack

structure Method.safe (m : Method) : Prop where
  weights : Layout m.a m.library
  moments : tables_ok m.powder
  curves : m.book.ok

def computeK (m : Method) (e : Order) (K : Corner) : Option ℕ :=
  if (dims e K).high < origin e.r K then some 0 else
    let y := fast m.a m.library e K false
    let z := fast m.a m.library e K true
    if suitable y && suitable z then some (net m.powder m.book e K y z) else none

lemma computeK_le {m : Method} (hm : m.safe) {e : Order} (he : valid e) (hs : stocked m.book e)
    {K : Corner} (hk : K ∈ corners e.r e.L)
    {v : ℕ} (hv : computeK m e K = some v) : itemK m.a e K ≤ v := by
  rw [computeK] at hv
  split at hv
  next hi => rw [itemK_zero _ he hi]; exact Nat.cast_nonneg _
  simp only [fast_eq hm.weights he hk] at hv
  split at hv
  next h =>
    rw [Bool.and_eq_true] at h
    cases hv
    rw [itemK_eq]
    exact net_upper hm.moments he hk (stocked_find hm.curves hs hk) h.1 h.2
  contradiction

end Bolt
end Breeze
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
namespace Breeze
namespace Bolt

variable {α : Type}

def addOption : Option ℕ → Option ℕ → Option ℕ
  | some x, some y => some (x+y)
  | _, _ => none

def report (f : α → Option ℕ) : List α → Option ℕ
  | [] => some 0
  | a::K => addOption (f a) (report f K)

lemma report_append (f : α → Option ℕ) (S T : List α) :
    report f (S++T) = addOption (report f S) (report f T) := by
  induction S with
  | nil =>
    rw [List.nil_append,report]
    cases report f T <;> simp [addOption]
  | cons s S ih =>
    rw [List.cons_append,report,ih,report]
    cases f s <;> cases report f S <;> cases report f T <;> simp [addOption,add_assoc]

lemma report_le {f : α → Option ℕ} {g : α → ℝ} {S : List α} {v : ℕ}
    (h : report f S = some v)
    (hp : ∀ k ∈ S, ∀ n, f k = some n → g k ≤ n) : walk S g ≤ v := by
  induction S generalizing v with
  | nil =>
    rw [report] at h
    cases h
    simp [walk_nil]
  | cons s S ih =>
    rw [report] at h
    cases hx : f s with
    | none => simp [addOption,hx] at h
    | some x =>
      cases hy : report f S with
      | none => simp [addOption,hx,hy] at h
      | some y =>
        rw [hx,hy,addOption] at h
        cases h
        rw [walk_cons,Nat.cast_add]
        exact add_le_add (hp s List.mem_cons_self x hx)
          (ih hy fun a ha => hp a (List.mem_cons_of_mem _ ha))

def compute (m : Method) (e : Order) := report (computeK m e) (corners e.r e.L)
def cert (m : Method) (s : List Order) (v : ℕ) := report (compute m) s = some v

lemma cert_join {m : Method} {S T : List Order} {x y : ℕ} (hx : cert m S x) (hy : cert m T y) :
    cert m (S++T) (x+y) := by
  unfold cert at *
  rw [report_append,hx,hy,addOption]

theorem portfolio_le {m : Method} (hm : m.safe) {s : List Order} (hs : complete s)
    (hp : s.all (stocked m.book)) {v : ℕ} (hv : cert m s v) :
    (portfolio m.a s).price ≤ (v:ℝ) := by
  change walk s (fun e => (Order.item m.a e).price) ≤ _
  refine report_le hv (fun e he n hn => ?_)
  rw [item_eq]
  exact report_le hn (fun K hk _ hK =>
    computeK_le hm (hs.valid he) (List.all_eq_true.mp hp e he) hk hK)

end Bolt
end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
