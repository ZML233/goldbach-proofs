import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.SmallFactorDensity
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Tests

/- Multilinear interpolation on refined boxes and upper bounds on the corresponding integrals. -/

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

def columnD (d : Bool) (i : ℕ) := omegaD flowD d i
def densityD (d : Bool) (i : ℕ) := realD (columnD d i)

lemma densityD_nn (d : Bool) (i : ℕ) : 0 ≤ densityD d i := realD_nn _

lemma tick_mul : (radiusD:ℝ)*tick = cut := by norm_num [radiusD,tick,cut,grid,cell]

lemma tick_max : (lengthD:ℝ)*tick ≤ 1 := by norm_num [lengthD,tick,grid,cell]

theorem dust_price {X i : ℕ} {P : Parts} (ha : adequate X P margin) (hn : Narrow X P margin)
    (hi : i < lengthD) (d : Bool) :
    weightedLine X d (low X cut P) (i*tick) ((i+1)*tick) ≤ densityD d i * Z X P 1 := by
  apply slice_bound ha hn margin_pos (filter_subset _ _) tick_pos _
    (show (nearD:ℝ)*tick ≤ fine by norm_num [tick,grid,nearD,fine,cell])
    (show fine ≤ ((nearD:ℝ)+1)*tick by norm_num [tick,grid,nearD,fine,cell])
    (by decide) tick_max (realD_bound flowD flowD_ok) (omegaD_bound flowD flowD_ok) hi d
  rw [tick_mul]
  exact fun p hp => (low_iff.mp hp).2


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

variable {α β : Type}

def walk (K : List α) (g : α → ℝ) : ℝ := (K.map g).sum

lemma walk_nil (g : α → ℝ) : walk [] g = 0 := rfl

lemma walk_cons (k : α) (K : List α) (g : α → ℝ) :
    walk (k::K) g = g k + walk K g := by simp [walk]

lemma walk_append (K L : List α) (g : α → ℝ) :
    walk (K ++ L) g = walk K g + walk L g := by simp [walk]

lemma walk_map (K : List α) (f : α → β) (g : β → ℝ) :
    walk (K.map f) g = walk K (fun k => g (f k)) := by simp [walk,Function.comp_def]

lemma walk_flat (K : List α) (f : α → List β) (g : β → ℝ) :
    walk (K.flatMap f) g = walk K (fun k => walk (f k) g) := by
  induction K with
  | nil => rfl
  | cons k K ih => rw [List.flatMap_cons,walk_append,ih,walk_cons]

lemma walk_range (n : ℕ) (g : ℕ → ℝ) : walk (List.range n) g = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [List.range_succ,walk_append,ih,sum_range_succ]; simp [walk]

lemma walk_mono (K : List α) {g g' : α → ℝ} (h : ∀ k ∈ K, g k ≤ g' k) :
    walk K g ≤ walk K g' := by
  induction K with
  | nil => exact le_rfl
  | cons k K ih =>
    rw [walk_cons,walk_cons]
    exact add_le_add (h k List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

lemma walk_congr (K : List α) {g g' : α → ℝ} (h : ∀ k ∈ K, g k = g' k) :
    walk K g = walk K g' :=
  le_antisymm (walk_mono K fun k hk => (h k hk).le) (walk_mono K fun k hk => (h k hk).ge)

lemma walk_nn (K : List α) {g : α → ℝ} (h : ∀ k ∈ K, 0 ≤ g k) : 0 ≤ walk K g := by
  induction K with
  | nil => exact le_rfl
  | cons k K ih =>
    rw [walk_cons]
    exact add_nonneg (h k List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

lemma walk_zero (K : List α) : walk K (fun _ => 0) = 0 := by
  induction K with
  | nil => rfl
  | cons k K ih => rw [walk_cons,ih,add_zero]

lemma walk_add (K : List α) (f g : α → ℝ) :
    walk K (fun k => f k + g k) = walk K f + walk K g := by
  induction K with
  | nil => simp [walk]
  | cons k K ih => rw [walk_cons,ih,walk_cons,walk_cons]; ring

lemma walk_mul (K : List α) (f : α → ℝ) (c : ℝ) :
    walk K (fun k => f k * c) = walk K f * c := by
  induction K with
  | nil => simp [walk]
  | cons k K ih => rw [walk_cons,ih,walk_cons,add_mul]

lemma mul_walk (K : List α) (f : α → ℝ) (c : ℝ) :
    walk K (fun k => c * f k) = c * walk K f := by
  induction K with
  | nil => simp [walk]
  | cons k K ih => rw [walk_cons,ih,walk_cons,mul_add]

lemma walk_sum (K : List α) (S : Finset β) (g : α → β → ℝ) :
    walk K (fun k => ∑ p ∈ S, g k p) = ∑ p ∈ S, walk K (fun k => g k p) := by
  induction K with
  | nil => simp [walk]
  | cons k K ih => simp only [walk_cons,ih,sum_add_distrib]

lemma walk_comm (K : List α) (J : List β) (g : α → β → ℝ) :
    walk K (fun k => walk J (g k)) = walk J (fun j => walk K (fun k => g k j)) := by
  induction K with
  | nil => simp only [walk_nil,walk_zero]
  | cons k K ih => simp only [walk_cons,ih,walk_add]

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

structure Mark where
  k : ℕ
  a : ℕ
  tip : Bool
  deriving DecidableEq

abbrev Corner := List Mark

def segment (r : ℕ) (p : Mark) := p.k*r + p.a
def coord (p : Mark) := p.a + (if p.tip then 1 else 0 : ℕ)
def point (r : ℕ) (p : Mark) : ℝ := (coord p:ℝ)/r

def subcell (r : ℕ) : UnitLen :=
  ⟨cell.val / (max r 1 : ℕ), div_pos cell.pos (by positivity)⟩

lemma subcell_val {r : ℕ} (hr : 0 < r) : (subcell r).val = cell.val/r := by
  dsimp only [subcell]
  rw [max_eq_left (show 1 ≤ r from hr)]

def options (r k : ℕ) : List Mark :=
  (List.range r).flatMap fun a => [⟨k,a,false⟩,⟨k,a,true⟩]

def corners (r : ℕ) : List ℕ → List Corner
  | [] => [[]]
  | k::L => (options r k).flatMap fun p => (corners r L).map (p :: ·)

lemma corners_walk (r k : ℕ) (L : List ℕ) (g : Corner → ℝ) :
    walk (corners r (k::L)) g =
      walk (options r k) (fun p => walk (corners r L) (fun K => g (p::K))) := by
  simp only [corners,walk_flat,walk_map]

lemma options_walk (r k : ℕ) (g : Mark → ℝ) :
    walk (options r k) g =
    ∑ a ∈ range r, (g ⟨k,a,false⟩ + g ⟨k,a,true⟩) := by
  simp only [options,walk_flat,walk_cons,walk_nil,add_zero,walk_range]

lemma mem_options {r k : ℕ} {p : Mark} (hp : p ∈ options r k) :
    p.k = k ∧ p.a < r := by
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> exact ⟨rfl,List.mem_range.mp ha⟩

lemma corners_key {r : ℕ} {L : List ℕ} {K : Corner} (hc : K ∈ corners r L) :
    K.map Mark.k = L ∧ ∀ p ∈ K, p.a < r := by
  induction L generalizing K with
  | nil =>
    simp only [corners,List.mem_singleton] at hc
    subst K
    simp
  | cons k L ih =>
    rw [corners] at hc
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨S,hs,rfl⟩ := List.mem_map.mp h
    obtain ⟨h₁,h₂⟩ := ih hs
    simp only [List.map_cons,(mem_options hp).1,h₁,true_and]
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact (mem_options hp).2
    exact h₂ _ hq

def window (x : ℝ) (r : ℕ) (m : Mark) : ℝ :=
  let u := subcell r
  let j := segment r m
  let t := x/u.val-j
  if active u j x then (if m.tip then t else 1-t) else 0

lemma window_nn (x : ℝ) (r : ℕ) (p : Mark) : 0 ≤ window x r p := by
  unfold window
  dsimp only
  split
  next ha =>
    have hu := (subcell r).pos
    have hl := (le_div_iff₀ hu).mpr ((mul_comm _ _).le.trans ha.1)
    have hh := (div_lt_iff₀ hu).mpr (ha.2.trans_eq (mul_comm _ _))
    split <;> linarith only [hl,hh]
  exact le_rfl

lemma active_fine {x : ℝ} {r k a : ℕ} (hr : 0 < r) :
    active (subcell r) (k*r+a) x ↔
    (a:ℝ) ≤ (x/cell.val - k)*r ∧ (x/cell.val-k)*r < a+1 := by
  have h := cell.pos
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  unfold active
  rw [subcell_val hr]
  push_cast
  constructor
  · intro ⟨h₁,h₂⟩
    field_simp at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂]
  · intro ⟨h₁,h₂⟩
    field_simp at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂]

lemma active_parent {x : ℝ} {r k a : ℕ} (hr : 0 < r) (ha : a < r)
    (h : active (subcell r) (k*r+a) x) : active cell k x := by
  obtain ⟨hl,hh⟩ := (active_fine hr).mp h
  have hc := cell.pos
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have ha' : (a:ℝ)+1 ≤ r := by exact_mod_cast ha
  have h₁ : 0 ≤ x/cell.val-k := nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hl) hr'
  have h₂ : x/cell.val-k < 1 := (mul_lt_mul_iff_left₀ hr').mp (by linarith only [ha',hh])
  unfold active
  field_simp at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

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

def tent (r : ℕ) : Corner → Program
  | [] => [(1,[])]
  | p::K =>
    let R := tent r K
    let u := subcell r
    let j := segment r p
    if p.tip then tilt u j 1 R else Columns.Grid.axis u j R ++ tilt u j (-1) R

def height (X r : ℕ) : Corner → Parts → ℝ
  | [], A => if A = ∅ then 1 else 0
  | p::K, A => ∑ q ∈ A, window (score X q) r p * height X r K (A.erase q)

def scaleK (r : ℕ) (K : Corner) := (K.map (segment r)).prod

lemma height_nn (X r : ℕ) (K : Corner) (A : Parts) : 0 ≤ height X r K A := by
  induction K generalizing A with
  | nil => rw [height]; split <;> simp
  | cons p K ih =>
    rw [height]
    exact sum_nonneg fun q _ => mul_nonneg (window_nn _ _ _) (ih _)

lemma tent_cons (X r : ℕ) (p : Mark) (K : Corner) (A : Parts) :
    eval (score X) (tent r (p::K)) A =
      ∑ q ∈ A, window (score X q) r p *
        eval (score X) (tent r K) (A.erase q) / (subcell r).val := by
  rw [tent]
  split
  next h =>
    rw [tilt_eval]
    refine sum_congr rfl fun q _ => ?_
    unfold window
    dsimp only
    rw [ite_eq_left h,one_mul]
    split <;> simp
  next h =>
    rw [Boxes.eval_join,axis_eval,tilt_eval,←sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold window
    dsimp only
    rw [ite_eq_right h]
    split <;> ring

lemma tent_nn (X r : ℕ) (K : Corner) (A : Parts) :
    0 ≤ eval (score X) (tent r K) A := by
  induction K generalizing A with
  | nil => simp only [tent,eval,basis,one_mul,add_zero]; split <;> simp
  | cons p K ih =>
    rw [tent_cons]
    exact sum_nonneg fun q _ => div_nonneg (mul_nonneg (window_nn _ _ _) (ih _))
      (subcell r).pos.le

lemma window_scale (x : ℝ) (r : ℕ) (p : Mark) :
    (segment r p : ℝ)*window x r p ≤ x*window x r p / (subcell r).val := by
  rw [le_div_iff₀ (subcell r).pos,mul_right_comm]
  by_cases h : active (subcell r) (segment r p) x
  · exact mul_le_mul_of_nonneg_right ((mul_comm ..).le.trans h.1) (window_nn x r p)
  simp [window,h]

lemma tent_lower (X r : ℕ) (K : Corner) (A : Parts) :
    scaleK r K * height X r K A ≤ mon (score X) A * eval (score X) (tent r K) A := by
  induction K generalizing A with
  | nil =>
    simp only [height,scaleK,List.map_nil,List.prod_nil,tent,eval,basis,Nat.cast_one,
      one_mul,add_zero]
    split
    next h => simp [h,mon]
    · simp
  | cons p K ih =>
    rw [height,tent_cons,mul_sum,mul_sum]
    have hs : scaleK r (p::K) = segment r p * scaleK r K := by simp [scaleK]
    rw [hs,Nat.cast_mul]
    refine sum_le_sum fun q hq => ?_
    have h₁ := mul_le_mul (window_scale (score X q) r p) (ih (A.erase q))
      (mul_nonneg (Nat.cast_nonneg _) (height_nn ..))
      (div_nonneg (mul_nonneg (score_nn X q) (window_nn ..)) (subcell r).pos.le)
    rw [show mon (score X) A = score X q * mon (score X) (A.erase q) from
      (mul_prod_erase A (score X) hq).symm]
    convert h₁ using 1 <;> ring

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

lemma corner_line {x : ℝ} {r k a : ℕ} (hr : 0 < r)
    (h : active (subcell r) (k*r+a) x) (c b : ℝ) :
    window x r ⟨k,a,false⟩ * (c + b * point r ⟨k,a,false⟩) +
      window x r ⟨k,a,true⟩ * (c + b * point r ⟨k,a,true⟩) =
    c + b * (x / cell.val - k) := by
  have hx := cell.pos
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  simp only [window,segment,ite_eq_left h,point,coord,Bool.false_eq_true,↓reduceIte,
    Nat.add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_one,subcell_val hr]
  field_simp
  ring

lemma interpolate {r : ℕ} (hr : 0 < r) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (c b : ℝ) :
    walk (options r k) (fun p => window x r p * (c + b * point r p)) =
    if label cell x = k then c + b * (x/cell.val - k) else 0 := by
  rw [options_walk]
  by_cases hk : label cell x = k
  · rw [ite_eq_left hk]
    let y := (x/cell.val - k)*r
    have hc := cell.pos
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have ht := (is_active cell hx k).mpr hk
    have h₁ : 0 ≤ y := mul_nonneg
      (sub_nonneg.mpr ((le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans ht.1))) hr'.le
    have h₂ : y < r := by
      have hv := (div_lt_iff₀ hc).mpr (ht.2.trans_eq (mul_comm _ _))
      exact mul_lt_of_lt_one_left hr' (by linarith only [hv])
    have hf := (Nat.floor_lt h₁).mpr h₂
    rw [sum_eq_single_of_mem ⌊y⌋₊ (mem_range.mpr hf)]
    · exact corner_line hr ((active_fine hr).mpr ((Nat.floor_eq_iff h₁).mp rfl)) c b
    intro a _ hne
    have hn : ¬active (subcell r) (k*r+a) x := fun h =>
      hne ((Nat.floor_eq_iff h₁).mpr ((active_fine hr).mp h)).symm
    simp [window,segment,hn]
  rw [ite_eq_right hk]
  apply sum_eq_zero
  intro a ha
  have hn : ¬active (subcell r) (k*r+a) x :=
    fun h => hk ((is_active cell hx k).mp (active_parent hr (mem_range.mp ha) h))
  simp [window,segment,hn]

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

open Aero

abbrev Table := ℕ → ℕ → ℤ

def indexP (X p : ℕ) := label cell (score X p)

def pay (X : ℕ) (M : Table) (A : Parts) (c : ℝ) (f : ℕ → ℝ) :=
  c + dot A (fun p => f (indexP X p)) (fraction cell X) -
    Aero.fee A (stripe (indexP X) M) (fraction cell X)

def rowSlope (X : ℕ) (M : Table) (A : Parts) (f : ℕ → ℝ) (k : ℕ) :=
  f k - dot A (fun q => (M k (indexP X q):ℝ)) (fraction cell X)

def diminish (M : Table) (f : ℕ → ℝ) (k : ℕ) (t : ℝ) :=
  fun j => f j - (M k j:ℝ)*t

def atCorner (r : ℕ) (M : Table) : Corner → ℝ → (ℕ → ℝ) → ℝ
  | [], c, _ => c
  | p::K, c, f => atCorner r M K (c + f p.k * point r p) (diminish M f p.k (point r p))

lemma pay_step (X : ℕ) (M : Table) (A : Parts) (c : ℝ) (f : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    pay X M A (c + f k * t) (diminish M f k t) =
    pay X M A c f + rowSlope X M A f k * t := by
  have h : dot A (fun q => diminish M f k t (indexP X q)) (fraction cell X) =
      dot A (fun q => f (indexP X q)) (fraction cell X) -
      dot A (fun q => (M k (indexP X q):ℝ)) (fraction cell X)*t := by
    rw [dot,dot,dot,sum_mul,←sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold diminish
    ring
  unfold pay rowSlope
  rw [h]
  ring

lemma pay_insert (X : ℕ) {M : Table} (hm : blade (stripe (indexP X) M))
    (A : Parts) {p k : ℕ} (hp : p ∈ A) (hk : indexP X p = k) (c : ℝ) (f : ℕ → ℝ) :
    pay X M A c f = pay X M (A.erase p) c f +
      rowSlope X M (A.erase p) f k * (score X p / cell.val - k) := by
  subst k
  have h₁ := fee_insert hm (notMem_erase p A) (fraction cell X)
  rw [insert_erase hp] at h₁
  have h₂ : dot (A.erase p) (stripe (indexP X) M p) (fraction cell X) =
      dot (A.erase p) (fun q => (M (indexP X p) (indexP X q):ℝ)) (fraction cell X) := by
    refine sum_congr rfl fun q hq => ?_
    rw [stripe,ite_eq_right (Ne.symm (mem_erase.mp hq).1)]
  rw [h₂] at h₁
  have h₃ : fraction cell X p = score X p / cell.val - indexP X p := rfl
  rw [pay,pay,h₁,dot,←sum_erase_add A _ hp,h₃,rowSlope]
  unfold dot
  ring

lemma pay_interp {X r k p : ℕ} (hr : 0 < r) {M : Table} (hm : blade (stripe (indexP X) M))
    {A : Parts} (hp : p ∈ A) (c : ℝ) (f : ℕ → ℝ) :
    walk (options r k) (fun m => window (score X p) r m *
      pay X M (A.erase p) (c + f m.k * point r m) (diminish M f m.k (point r m))) =
    if indexP X p = k then pay X M A c f else 0 := by
  have he := interpolate hr k (score_nn X p) (pay X M (A.erase p) c f)
    (rowSlope X M (A.erase p) f k)
  rw [←show indexP X p = label cell (score X p) from rfl] at he
  refine (walk_congr (options r k) (g' := fun m => window (score X p) r m *
    (pay X M (A.erase p) c f + rowSlope X M (A.erase p) f k * point r m)) (fun m h => ?_)).trans ?_
  · rw [pay_step,(mem_options h).1]
  rw [he]
  split
  next hk => exact (pay_insert X hm A hp hk c f).symm
  rfl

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

open Aero

def award (X r : ℕ) (M : Table) (A : Parts) (c : ℝ) (f : ℕ → ℝ) (K : Corner) :=
  height X r K A * atCorner r M K c f

lemma award_cons (X r : ℕ) (M : Table) (A : Parts) (c : ℝ) (f : ℕ → ℝ) (p : Mark) (K : Corner) :
    award X r M A c f (p::K) = ∑ q ∈ A, window (score X q) r p *
      award X r M (A.erase q) (c + f p.k * point r p) (diminish M f p.k (point r p)) K := by
  simp only [award,height,atCorner,sum_mul,mul_assoc]

lemma award_split (X r k : ℕ) (L : List ℕ) (M : Table) (A : Parts) (c : ℝ) (f : ℕ → ℝ) :
    walk (corners r (k::L)) (award X r M A c f) =
      ∑ q ∈ A, walk (options r k) (fun p => window (score X q) r p *
        walk (corners r L) (award X r M (A.erase q) (c + f p.k * point r p)
          (diminish M f p.k (point r p)))) := by
  rw [corners_walk]
  simp only [award_cons,walk_sum,mul_walk]

lemma window_off {X r q k : ℕ} (hr : 0 < r) (h : indexP X q ≠ k)
    (p : Mark) (hp : p ∈ options r k) : window (score X q) r p = 0 := by
  have hn : ¬active (subcell r) (segment r p) (score X q) := by
    intro ha
    apply h
    exact ((is_active cell (score_nn X q) _).mp (active_parent hr (mem_options hp).2 ha)).trans
      (mem_options hp).1
  simp [window,hn]

set_option maxHeartbeats 500000 in
theorem award_exact {X r : ℕ} (hr : 0 < r) (M : Table) (hm : blade (stripe (indexP X) M))
    {L : List ℕ} {A : Parts} (hf : Grid.Fits cell (score X) L A)
    (c : ℝ) (f : ℕ → ℝ) :
    walk (corners r L) (award X r M A c f) = Grid.multiplicity L * pay X M A c f := by
  induction L generalizing A c f with
  | nil =>
    obtain rfl := fits_nil.mp hf
    simp [corners,walk,award,height,atCorner,Grid.multiplicity,pay,dot,Aero.fee]
  | cons k L ih =>
    rw [award_split]
    have h₁ : (∑ q ∈ slot cell (score X) k A, (Grid.multiplicity L:ℝ) * pay X M A c f) =
        (Grid.multiplicity (k::L):ℝ) * pay X M A c f := by
      rw [sum_const,nsmul_eq_mul,hf k,List.count_cons_self,Grid.multiplicity,Nat.cast_mul,mul_assoc]
    rw [← h₁,slot,sum_filter]
    refine sum_congr rfl fun q hq => ?_
    change _ = if indexP X q = k then _ else _
    by_cases hk : indexP X q = k
    · have he : Grid.Fits cell (score X) L (A.erase q) :=
        (fits_erase hq (show label cell (score X q) = k from hk)).mpr hf
      have ho := pay_interp (k := k) hr hm hq c f
      rw [ite_eq_left hk] at ho ⊢
      rw [←ho,←mul_walk]
      refine walk_congr _ fun p _ => ?_
      rw [ih he]
      ring
    rw [ite_eq_right hk,←walk_zero (options r k)]
    refine walk_congr _ fun p hp => ?_
    rw [window_off hr hk p hp,zero_mul]

def divisor (r : ℕ) (L : List ℕ) (K : Corner) := scaleK r K * Grid.multiplicity L

lemma divisor_pos {r : ℕ} (hr : 0 < r) {L : List ℕ} (hl : ∀ k ∈ L, 0 < k)
    {K : Corner} (hK : K ∈ corners r L) : 0 < divisor r L K := by
  apply Nat.mul_pos _ (Grid.multiplicity_pos _)
  apply List.prod_pos
  intro j hj
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
  have hk := hl p.k ((corners_key hK).1 ▸ (List.mem_map_of_mem hp : p.k ∈ K.map Mark.k))
  unfold segment
  positivity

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

open Aero

def activity (X r : ℕ) (K : Corner) (A : Parts) :=
  mon (score X) A * eval (score X) (tent r K) A

lemma activity_nn (X r : ℕ) (K : Corner) (A : Parts) : 0 ≤ activity X r K A :=
  mul_nonneg (mon_nn (score_nn X) _) (tent_nn ..)

theorem pay_le {X r : ℕ} (hr : 0 < r) (M : Table) (hm : blade (stripe (indexP X) M))
    {L : List ℕ} (hl : ∀ k ∈ L, 0 < k) {A : Parts} (hf : Grid.Fits cell (score X) L A)
    (c : ℝ) (f : ℕ → ℝ) {g : Corner → ℝ}
    (hg : ∀ K ∈ corners r L, 0 ≤ g K ∧ atCorner r M K c f ≤ g K) :
    pay X M A c f ≤ walk (corners r L) (fun K => g K / divisor r L K * activity X r K A) := by
  have ht : (0:ℝ) < Grid.multiplicity L := by exact_mod_cast Grid.multiplicity_pos L
  apply le_of_mul_le_mul_left _ ht
  rw [← award_exact hr M hm hf c f,←mul_walk]
  refine walk_mono _ fun K hK => ?_
  obtain ⟨h₁,h₂⟩ := hg K hK
  have hd : (0:ℝ) < scaleK r K := by
    have hs : 0 < scaleK r K := Nat.pos_of_mul_pos_right (divisor_pos hr hl hK)
    exact_mod_cast hs
  rw [award,divisor,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left h₂ (height_nn ..)).trans ?_
  have hp : (scaleK r K:ℝ) * height X r K A ≤ activity X r K A := tent_lower ..
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hp h₁]

def baseK (r : ℕ) (K : Corner) := (K.map (segment r)).sum

def mass (X : ℕ) (A : Parts) := size X A / cell.val

lemma mass_nn (X : ℕ) (A : Parts) : 0 ≤ mass X A :=
  div_nonneg (size_nn X A) cell.pos.le

lemma span_active (X r : ℕ) (K : Corner) (A : Parts)
    (h : eval (score X) (tent r K) A ≠ 0) :
    (subcell r).val * baseK r K ≤ size X A ∧
      size X A ≤ (subcell r).val * ((baseK r K:ℝ) + K.length) := by
  induction K generalizing A with
  | nil =>
    have he : A = ∅ := by
      by_contra hn
      simp [tent,eval,basis,hn] at h
    simp [he,baseK,size]
  | cons p K ih =>
    rw [tent_cons] at h
    obtain ⟨q,hq,hv⟩ := exists_ne_zero_of_sum_ne_zero h
    have hh : active (subcell r) (segment r p) (score X q) := by
      by_contra hn
      simp [window,hn] at hv
    have hs : eval (score X) (tent r K) (A.erase q) ≠ 0 := by
      intro he
      simp [he] at hv
    have he : size X A = score X q + size X (A.erase q) := (add_sum_erase A _ hq).symm
    rw [he,show baseK r (p::K) = segment r p + baseK r K by simp [baseK],
      Nat.cast_add,List.length_cons,Nat.cast_add,Nat.cast_one]
    obtain ⟨hl,hu⟩ := ih _ hs
    constructor <;> linarith only [hl,hu,hh.1,hh.2]

lemma activity_span {X r : ℕ} (hr : 0 < r) (K : Corner) (A : Parts)
    (h : activity X r K A ≠ 0) :
    (baseK r K:ℝ)/r ≤ mass X A ∧ mass X A ≤ ((baseK r K:ℝ) + K.length) / r := by
  have hv : eval (score X) (tent r K) A ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨hl,hu⟩ := span_active X r K A hv
  rw [subcell_val hr] at hl hu
  have h₁ := cell.pos
  have h₂ : (0:ℝ) < r := by exact_mod_cast hr
  unfold mass
  field_simp at hl hu ⊢
  constructor <;> linarith only [hl,hu]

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

abbrev Curve := ℝ → ℕ → ℝ

def delta0 (F : Curve) : Curve := fun t n =>
  F t (n+1) - F t (n+2) + F (t-1) (n+2)

def delta1 (F : Curve) : Curve := fun t n =>
  F t (n+2) - F (t-1) (n+2) - F (t-1) (n+1)

lemma deltas_comm (F : Curve) : delta0 (delta1 F) = delta1 (delta0 F) := by
  funext t n
  unfold delta0 delta1
  ring

def rise : ℕ → Curve
  | 0 => fun t n => cap 0 n t
  | m + 1 => delta1 (rise m)

def curve : ℕ → ℕ → Curve
  | 0, m => rise m
  | l + 1, m => delta0 (curve l m)

lemma curve_step (l m : ℕ) : curve l (m+1) = delta1 (curve l m) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [curve,ih,deltas_comm,curve]

def leftK : Corner → ℕ
  | [] => 0
  | p::K => if p.tip then leftK K else leftK K + 1

def rightK : Corner → ℕ
  | [] => 0
  | p::K => if p.tip then rightK K + 1 else rightK K

lemma countK (K : Corner) : leftK K + rightK K = K.length := by
  induction K with
  | nil => rfl
  | cons p K ih => rw [leftK,rightK,List.length_cons]; split <;> omega

theorem volume_tent (r : ℕ) (K : Corner) (a : ℝ) (n : ℕ) :
    volume (subcell r).val a n (tent r K) =
      curve (leftK K) (rightK K) (a - baseK r K) n := by
  induction K generalizing a n with
  | nil =>
    rw [tent,volume_single,one_mul]
    simp only [baseK,List.map_nil,List.sum_nil,Nat.cast_zero,sub_zero]
    rfl
  | cons p K ih =>
    have h : baseK r (p::K) = segment r p + baseK r K := by simp [baseK]
    rw [tent,h,leftK,rightK,Nat.cast_add,←sub_sub]
    split
    · simp only [tilt_vol,one_mul,ih,curve_step,delta1]
      rw [sub_right_comm (a - segment r p) 1 (baseK r K)]
    simp only [volume_join,axis_vol,tilt_vol,ih,curve,delta0]
    rw [sub_right_comm (a - segment r p) 1 (baseK r K)]
    ring

lemma curve_negative {t : ℝ} (ht : t < 0) (l m n : ℕ) : curve l m t n = 0 := by
  induction l generalizing t n with
  | zero =>
    rw [curve]
    induction m generalizing t n with
    | zero => simp [rise,cap,ht.not_ge]
    | succ m ih => simp only [rise,delta1,ih ht,ih (show t-1 < 0 by linarith),sub_zero]
  | succ l ih =>
    simp only [curve,delta0,ih ht,ih (show t-1 < 0 by linarith),sub_zero,add_zero]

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

lemma basis_limit (z : ℕ) (L : Shape) {r : ℝ} (hr : r ≤ 1) :
    Tendsto (fun X => sums z X (basis (score X) L) r) atTop
      (nhds (cap (Columns.cut L) (degree L) r)) := by
  by_cases h : 0 ≤ r
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [basis_asymptotic z L _ (half_pos he)] with X hX
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hX r h hr) (half_lt_self he)
  have hz : ∀ X : ℕ, short X r (pool z X) = ∅ :=
    fun X => eq_empty_of_forall_notMem fun T ht => h ((size_nn X T).trans (mem_filter.mp ht).2)
  rw [cap,ite_eq_right (fun hh => h ((cut_nn L).trans hh))]
  simpa only [sums,hz,sum_empty] using
    (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))

lemma program_limit (z : ℕ) (R : Program) {u a : ℝ} (hr : u*a ≤ 1) :
    Tendsto (fun X => sums z X (eval (score X) R) (u*a)) atTop
      (nhds (volume u a 0 R)) := by
  induction R with
  | nil =>
    simpa only [sums,eval,volume,mul_zero,sum_const_zero] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  | cons h R ih =>
    obtain ⟨c,L⟩ := h
    have he (X : ℕ) : sums z X (eval (score X) ((c,L)::R)) (u*a) =
        c * sums z X (basis (score X) L) (u*a) + sums z X (eval (score X) R) (u*a) := by
      simp only [sums,eval,mul_add,sum_add_distrib,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    simp only [he,volume,pow_zero,div_one,add_zero]
    exact ((basis_limit z L hr).const_mul c).add ih

def cum (r : ℕ) (K : Corner) (t : ℝ) :=
  curve (leftK K) (rightK K) (t*r-baseK r K) 0

lemma cum_limit (z : ℕ) {r : ℕ} (hr : 0 < r) (K : Corner) {t : ℝ} (ht : cell.val*t ≤ 1) :
    Tendsto (fun X => sums z X (eval (score X) (tent r K)) (cell.val*t)) atTop
      (nhds (cum r K t)) := by
  have he : (subcell r).val*(t*r) = cell.val*t := by
    rw [subcell_val hr]
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    field_simp
  have hv := program_limit z (tent r K) (he.le.trans ht)
  rw [volume_tent] at hv
  simp only [he] at hv
  exact hv

def inBand (l h t : ℝ) := l < t ∧ t ≤ h

def panel (z X r : ℕ) (K : Corner) (l h : ℝ) :=
  ∑ A ∈ (pool z X).powerset,
    if inBand l h (mass X A) then mon (wt X) A * eval (score X) (tent r K) A else 0

lemma panel_eq (z X r : ℕ) (K : Corner) {l h : ℝ} (hl : l ≤ h) :
    panel z X r K l h = sums z X (eval (score X) (tent r K)) (cell.val*h) -
      sums z X (eval (score X) (tent r K)) (cell.val*l) := by
  simp only [panel,sums,short,sum_filter,←sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  have ha (t : ℝ) : mass X A ≤ t ↔ size X A ≤ cell.val*t := by
    rw [mass,div_le_iff₀ cell.pos,mul_comm t]
  simp only [←ha,inBand]
  split_ifs <;> grind

lemma panel_limit (z : ℕ) {r : ℕ} (hr : 0 < r) (K : Corner) {l h : ℝ}
    (hl : l ≤ h) (hh : cell.val*h ≤ 1) :
    Tendsto (fun X => panel z X r K l h) atTop (nhds (cum r K h - cum r K l)) := by
  simp only [panel_eq z _ r K hl]
  exact (cum_limit z hr K hh).sub
    (cum_limit z hr K ((mul_le_mul_of_nonneg_left hl cell.pos.le).trans hh))

lemma panel_nn (z X r : ℕ) (K : Corner) (l h : ℝ) : 0 ≤ panel z X r K l h := by
  refine sum_nonneg fun A _ => ?_
  split
  · exact mul_nonneg (mon_nn (wt_nn X) _) (tent_nn ..)
  exact le_rfl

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

abbrev Plan := ℕ → Parts → ℝ

structure Priced (f : Plan) (v : ℝ) : Prop where
  nn : ∀ X T, 0 ≤ f X T
  cap : ∃ C : ℝ, ∀ X T, size X T ≤ level → f X T ≤ C
  estimate : ∀ z : ℕ, ∃ b : ℕ → ℝ, Tendsto b atTop (nhds v) ∧
    ∀ X : ℕ, ∀ P ⊆ pool z X, adequate X P margin → Narrow X P margin →
      expense X P (f X) ≤ b X * Z X P 1

variable {f g : Plan} {v w : ℝ}

lemma Priced.zero : Priced (fun _ _ => 0) 0 where
  nn := fun _ _ => le_rfl
  cap := ⟨0,fun _ _ _ => le_rfl⟩
  estimate := by
    intro z
    refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
    intro X P _ _ _
    simp [expense]

lemma Priced.add (hf : Priced f v) (hg : Priced g w) :
    Priced (fun X T => f X T + g X T) (v+w) where
  nn := fun X T => add_nonneg (hf.nn X T) (hg.nn X T)
  cap := by
    obtain ⟨C,hC⟩ := hf.cap
    obtain ⟨D,hD⟩ := hg.cap
    exact ⟨C+D,fun X T h => add_le_add (hC X T h) (hD X T h)⟩
  estimate := by
    intro z
    obtain ⟨b,hb,h⟩ := hf.estimate z
    obtain ⟨d,hd,h'⟩ := hg.estimate z
    refine ⟨fun X => b X + d X,hb.add hd,?_⟩
    intro X P hp ha hn
    simp only [expense,add_mul,sum_add_distrib]
    exact add_le_add (h X P hp ha hn) (h' X P hp ha hn)

lemma Priced.walk {α : Type} (L : List α) {h : α → Plan} {p : α → ℝ}
    (hh : ∀ k ∈ L, Priced (h k) (p k)) :
    Priced (fun X T => Breeze.walk L (fun k => h k X T)) (Breeze.walk L p) := by
  induction L with
  | nil => exact Priced.zero
  | cons k L ih =>
    simp only [walk_cons]
    exact (hh k List.mem_cons_self).add (ih fun j hj => hh j (List.mem_cons_of_mem _ hj))

def wrap (f : Plan) (X : ℕ) (T : Parts) := if size X T ≤ level then f X T else 0

lemma margin_le : margin ≤ 1 := by norm_num [margin,scaleD,tick,grid,cell]

theorem Priced.majorant (hf : Priced f v) (hv : v < w) :
    ∃ C : ℝ, Majorant margin C w (wrap f) := by
  obtain ⟨C,hC⟩ := hf.cap
  refine ⟨max C 0,margin_pos,margin_le,?_,?_,?_⟩
  · intro X T
    rw [wrap]; split
    · exact hf.nn X T
    exact le_rfl
  · intro X T
    rw [wrap]; split
    next h => exact (hC X T h).trans (le_max_left _ _)
    exact le_max_right _ _
  intro z τ ht ht' hs
  obtain ⟨b,hb,h⟩ := hf.estimate z
  filter_upwards [adequate_stock z ht (ht'.trans margin_le) margin_pos margin_le hs,
    narrow_stock z τ margin_pos,hb.eventually (gt_mem_nhds hv)] with X ha hn hx
  have he : expense X (stock z X τ) (wrap f X) = expense X (stock z X τ) (f X) :=
    sum_congr rfl fun T hT => by rw [wrap,ite_eq_left (short_mem.mp hT).2]
  rw [he]
  exact (h X _ stock_sub ha hn).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hx) (Z_nn ..))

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

def inside (i : ℕ) (t : ℝ) := (i:ℝ)*tick ≤ t ∧ t < ((i:ℝ)+1)*tick

def largePart (r : ℕ) (K : Corner) (l h : ℝ) (X : ℕ) (A : Parts) :=
  if inBand l h (mass X A) then activity X r K A else 0

def smallPart (i : ℕ) (d : Bool) (X : ℕ) (B : Parts) :=
  if inside i (size X B) then mix X d B else 0

def parcel (r : ℕ) (K : Corner) (l h : ℝ) (i : ℕ) (d : Bool) (a : ℝ) : Plan :=
  fun X T => a * largePart r K l h X (tall X cut T) * smallPart i d X (low X cut T)

variable {z X r i : ℕ} {K : Corner} {l h a : ℝ} {d : Bool} {P : Parts}

lemma large_nn (r : ℕ) (K : Corner) (l h : ℝ) (X : ℕ) (A : Parts) :
    0 ≤ largePart r K l h X A := by
  rw [largePart]
  split
  · exact activity_nn ..
  exact le_rfl

lemma small_bounds (i : ℕ) (d : Bool) (X : ℕ) (B : Parts) :
    0 ≤ smallPart i d X B ∧ smallPart i d X B ≤ 1 := by
  rw [smallPart]
  split
  · exact mix_bounds ..
  exact ⟨le_rfl,zero_le_one⟩

lemma large_le (r : ℕ) (K : Corner) (l h : ℝ) (X : ℕ) (A : Parts) (hs : size X A ≤ level) :
    largePart r K l h X A ≤ Columns.weight (tent r K) := by
  have hm (p : ℕ) (hp : p ∈ A) : score X p ≤ 1 :=
    (single_le_sum (f := score X) (fun q _ => score_nn X q) hp).trans
      (hs.trans (by norm_num [level]))
  have h₁ := eval_bound (score X) (tent r K) A (fun p hp => (hm p hp).trans (by norm_num))
  have h₂ : mon (score X) A ≤ 1 := prod_le_one₀ (fun p _ => score_nn X p) hm
  rw [largePart]
  split
  · exact (mul_le_of_le_one_left (tent_nn ..) h₂).trans ((le_abs_self _).trans h₁)
  exact (abs_nonneg _).trans h₁

lemma parcel_nn (ha : 0 ≤ a) (T : Parts) : 0 ≤ parcel r K l h i d a X T :=
  mul_nonneg (mul_nonneg ha (large_nn ..)) (small_bounds ..).1

lemma parcel_le (ha : 0 ≤ a) (T : Parts) (ht : size X T ≤ level) :
    parcel r K l h i d a X T ≤ a * Columns.weight (tent r K) := by
  have hs := (Profile.size_le (X := X) (show tall X cut T ⊆ T from filter_subset _ _)).trans ht
  exact (mul_le_of_le_one_right (mul_nonneg ha (large_nn ..)) (small_bounds ..).2).trans
    (mul_le_mul_of_nonneg_left (large_le r K l h X _ hs) ha)

lemma small_sum (X i : ℕ) (d : Bool) (Q : Parts) :
    (∑ B ∈ Q.powerset, smallPart i d X B * mon dens B) =
      weightedLine X d Q (i*tick) ((i+1)*tick) := by
  rw [weightedLine,Sift.line,sum_filter]
  refine sum_congr rfl fun B _ => ?_
  unfold smallPart inside
  split_ifs <;> simp_all

lemma large_sum (r : ℕ) (K : Corner) (l h : ℝ) (hp : P ⊆ pool z X) :
    (∑ A ∈ P.powerset, largePart r K l h X A * mon dens A) ≤ panel z X r K l h := by
  refine (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hp)
    (fun A _ _ => mul_nonneg (large_nn ..) (mon_nn dens_nn A))).trans ?_
  apply le_of_eq
  refine sum_congr rfl fun A _ => ?_
  rw [largePart,activity,show mon (wt X) A = mon (score X) A * mon dens A by
    simp [mon,wt,prod_mul_distrib]]
  split <;> ring

lemma parcel_split (r : ℕ) (K : Corner) (l h : ℝ) (i : ℕ) (d : Bool) (ha' : 0 ≤ a)
    (X : ℕ) (P : Parts) :
    expense X P (parcel r K l h i d a X) ≤
      a * (∑ A ∈ (tall X cut P).powerset, largePart r K l h X A * mon dens A) *
        weightedLine X d (low X cut P) (i*tick) ((i+1)*tick) := by
  let f := fun A B => a * (largePart r K l h X A * mon dens A) * (smallPart i d X B * mon dens B)
  calc
    _ ≤ ∑ T ∈ P.powerset, parcel r K l h i d a X T * mon dens T :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun T _ _ =>
        mul_nonneg (parcel_nn ha' _) (mon_nn dens_nn _))
    _ = ∑ T ∈ P.powerset, f (tall X cut T) (low X cut T) := by
      refine sum_congr rfl fun T _ => ?_
      rw [parcel,←split_mon X cut T dens]
      unfold f
      ring
    _ = _ := by
      rw [split_sum,←small_sum,mul_sum _ _ (a:=a),sum_mul]
      refine sum_congr rfl fun A _ => ?_
      rw [mul_sum]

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

def cost (r : ℕ) (K : Corner) (l h : ℝ) (i : ℕ) (d : Bool) (a : ℝ) :=
  a * (cum r K h - cum r K l) * densityD d i

theorem parcel_priced {r i : ℕ} (hr : 0 < r) (K : Corner)
    {l h : ℝ} (hl : l ≤ h) (hh : cell.val*h ≤ 1)
    (hi : i < lengthD) (d : Bool) {a : ℝ} (ha : 0 ≤ a) :
    Priced (parcel r K l h i d a) (cost r K l h i d a) where
  nn := fun _ T => parcel_nn ha T
  cap := ⟨a * Columns.weight (tent r K),fun _ T ht => parcel_le ha T ht⟩
  estimate := by
    intro z
    refine ⟨fun X => a * panel z X r K l h * densityD d i,
      ((panel_limit z hr K hl hh).const_mul a).mul_const _,?_⟩
    intro X P hp had hn
    refine (parcel_split r K l h i d ha X P).trans ?_
    rw [mul_assoc (a * panel ..)]
    have hw : 0 ≤ weightedLine X d (low X cut P) (i*tick) ((i+1)*tick) :=
      sum_nonneg fun B _ => mul_nonneg (mix_bounds X d B).1 (mon_nn dens_nn B)
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (large_sum r K l h ((filter_subset _ P).trans hp)) ha)
      (dust_price had hn hi d) hw (mul_nonneg ha (panel_nn ..))

structure Item where
  use : Plan
  price : ℝ

def Item.ok (e : Item) := Priced e.use e.price

def collect {α : Type} (K : List α) (v : α → Item) : Item :=
  ⟨fun X T => walk K (fun k => (v k).use X T),walk K (fun k => (v k).price)⟩

theorem collect_ok {α : Type} (K : List α) {v : α → Item} (hv : ∀ k ∈ K, (v k).ok) :
    (collect K v).ok := Priced.walk K (h := fun k => (v k).use) hv

lemma walk_at {α : Type} {K : List α} {g : α → ℝ} (hg : ∀ k ∈ K, 0 ≤ g k)
    {k : α} (hk : k ∈ K) : g k ≤ walk K g := by
  induction K with
  | nil => simp at hk
  | cons p K ih =>
    rw [walk_cons]
    have hp := hg p List.mem_cons_self
    have hs (k : α) (h : k ∈ K) := hg k (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp hk with rfl|h
    · exact le_add_of_nonneg_right (walk_nn K hs)
    exact le_add_of_nonneg_of_le hp (ih hs h)

lemma collect_at {α : Type} {K : List α} {v : α → Item} (hv : ∀ k ∈ K, (v k).ok)
    {k : α} (hk : k ∈ K) (X : ℕ) (T : Parts) :
    (v k).use X T ≤ (collect K v).use X T :=
  walk_at (g := fun j => (v j).use X T) (fun j hj => (hv j hj).nn X T) hk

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

def zone (b : ℕ) := 26 ≤ b ∧ b ≤ 29
def bottomN (b : ℕ) := if b=29 then 138328 else 511999-b*10000
def topN (b : ℕ) := 522000-b*10000
def bottom (b : ℕ) := (bottomN b:ℝ)/10000
def top (b : ℕ) := (topN b:ℝ)/10000
def roof : ℝ := 30447/1000
def smaller (b i : ℕ) := bottom b - ((i:ℝ)+1)/grid
def larger (b i : ℕ) := top b - (i:ℝ)/grid
def unitCap (b r : ℕ) (K : Corner) (i : ℕ) :=
  min (top b) (((baseK r K:ℝ)+K.length)/r + ((i:ℝ)+1)/grid)

lemma grid_pos : (0:ℝ) < grid := by norm_num [grid]

lemma roof_le : cell.val * roof ≤ ceiling := by norm_num [cell,roof,ceiling]

lemma zone_bounds {b : ℕ} (hb : zone b) : bottom b ≤ top b ∧ top b ≤ 131/5 := by
  obtain ⟨hl,hh⟩ := hb
  interval_cases b <;> norm_num [bottom,top,bottomN,topN]

lemma top_eq {b : ℕ} (hb : zone b) : top b = 261/5 - b := by
  obtain ⟨hl,hh⟩ := hb
  interval_cases b <;> norm_num [top,topN]

lemma bottom_eq {b : ℕ} (hb : zone b) (h : b ≠ 29) : bottom b = 511999/10000 - b := by
  obtain ⟨hl,hh⟩ := hb
  interval_cases b <;> norm_num [bottom,bottomN] at *

lemma band_le {b : ℕ} (hb : zone b) (i : ℕ) : smaller b i ≤ larger b i := by
  exact sub_le_sub (zone_bounds hb).1
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) grid_pos.le)

lemma band_cell {b : ℕ} (hb : zone b) (i : ℕ) : cell.val * larger b i ≤ 1 := by
  have he : larger b i ≤ 131/5 := (sub_le_self (top b)
    (div_nonneg (Nat.cast_nonneg i) grid_pos.le)).trans (zone_bounds hb).2
  exact (mul_le_mul_of_nonneg_left he cell.pos.le).trans (by norm_num [cell])

lemma unitCap_gap {b : ℕ} (hb : zone b) (r : ℕ) (K : Corner) (i : ℕ) :
    0 < roof - unitCap b r K i := by
  apply sub_pos.mpr
  exact (min_le_left _ _).trans_lt ((zone_bounds hb).2.trans_lt (by norm_num [roof]))

lemma mass_split (X : ℕ) (T : Parts) :
    mass X (tall X cut T) + mass X (low X cut T) = mass X T := by
  rw [mass,mass,mass,←add_div,split_size]

lemma inside_mass {X i : ℕ} {B : Parts} (hi : inside i (size X B)) :
    (i:ℝ)/grid ≤ mass X B ∧ mass X B < ((i:ℝ)+1)/grid := by
  obtain ⟨ha,hb⟩ := hi
  rw [mass,le_div_iff₀ cell.pos,div_lt_iff₀ cell.pos]
  unfold tick at ha hb
  constructor
  · convert ha using 1; ring
  · convert hb using 1; ring

lemma band_mass {X b i : ℕ} {T : Parts} (ht : inBand (bottom b) (top b) (mass X T))
    (hi : inside i (size X (low X cut T))) :
    inBand (smaller b i) (larger b i) (mass X (tall X cut T)) := by
  obtain ⟨ha,hb⟩ := inside_mass hi
  unfold inBand smaller larger
  constructor <;> linarith only [ht.1,ht.2,ha,hb,mass_split X T]

lemma inside_exists {X b : ℕ} (hb : zone b) {T : Parts}
    (ht : inBand (bottom b) (top b) (mass X T)) :
    ∃ i < lengthD, inside i (size X (low X cut T)) := by
  let t := size X (low X cut T)
  have h : t ≤ size X T := Profile.size_le (filter_subset _ _)
  have hs : t < lengthD * tick := by
    have hu := (div_le_iff₀ cell.pos).mp (ht.2.trans (zone_bounds hb).2)
    exact (h.trans hu).trans_lt (by norm_num [cell,lengthD,tick,grid])
  have hn : 0 ≤ t/tick := div_nonneg (size_nn ..) tick_pos.le
  exact ⟨⌊t/tick⌋₊,(Nat.floor_lt hn).mpr ((div_lt_iff₀ tick_pos).mpr hs),
    (le_div_iff₀ tick_pos).mp (Nat.floor_le hn),
    (div_lt_iff₀ tick_pos).mp (Nat.lt_floor_add_one _)⟩

def invAsk (b r : ℕ) (K : Corner) (i : ℕ) := 2 / (cell.val * (roof - unitCap b r K i))

lemma invAsk_pos {b : ℕ} (hb : zone b) (r : ℕ) (K : Corner) (i : ℕ) :
    0 < invAsk b r K i := div_pos (by norm_num) (mul_pos cell.pos (unitCap_gap hb r K i))

lemma invAsk_lower {b X r i : ℕ} {K : Corner} (hb : zone b) (hr : 0 < r) {T : Parts}
    (ht : inBand (bottom b) (top b) (mass X T))
    (hi : inside i (size X (low X cut T)))
    (hk : activity X r K (tall X cut T) ≠ 0) :
    1 ≤ ask (size X T) * invAsk b r K i := by
  have h₁ := (activity_span hr K _ hk).2
  have h₂ := (inside_mass hi).2
  have hu : mass X T ≤ unitCap b r K i := le_min ht.2
    (by linarith only [h₁,h₂,mass_split X T])
  have hu' := (div_le_iff₀ cell.pos).mp hu
  rw [invAsk,←mul_div_assoc,le_div_iff₀ (mul_pos cell.pos (unitCap_gap hb r K i)),ask]
  linarith only [roof_le,hu']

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

abbrev Penalty := Bool → Corner → ℕ → ℝ

def perUnit (b r : ℕ) (L : List ℕ) (K : Corner) (i : ℕ) (g : ℝ) :=
  g / divisor r L K * invAsk b r K i

def stamp (b r : ℕ) (L : List ℕ) (g : Penalty) (d : Bool) (K : Corner) (i : ℕ) : Item :=
  let a := perUnit b r L K i (g d K i)
  ⟨parcel r K (smaller b i) (larger b i) i d a,cost r K (smaller b i) (larger b i) i d a⟩

def bundle (b r : ℕ) (L : List ℕ) (g : Penalty) (d : Bool) (K : Corner) :=
  collect (List.range lengthD) (stamp b r L g d K)

def invoice (b r : ℕ) (L : List ℕ) (g : Penalty) (d : Bool) :=
  collect (corners r L) (bundle b r L g d)

def pair (b r : ℕ) (L : List ℕ) (g : Penalty) :=
  collect [false,true] (invoice b r L g)

variable {b r i X : ℕ} {d : Bool} {L : List ℕ} {K : Corner} {g : Penalty} {T : Parts}

def Legal (r : ℕ) (L : List ℕ) (g : Penalty) :=
  ∀ d K, K ∈ corners r L → ∀ i < lengthD, 0 ≤ g d K i

lemma stamp_ok (hb : zone b) (hr : 0 < r) (d : Bool)
    (hi : i < lengthD) (hg : 0 ≤ g d K i) : (stamp b r L g d K i).ok := by
  exact parcel_priced hr K (band_le hb i) (band_cell hb i) hi d
    (mul_nonneg (div_nonneg hg (Nat.cast_nonneg _)) (invAsk_pos hb r K i).le)

lemma bundle_ok (hb : zone b) (hr : 0 < r) (hg : Legal r L g)
    (d : Bool) (hk : K ∈ corners r L) : (bundle b r L g d K).ok :=
  collect_ok _ fun i hi => stamp_ok hb hr d (List.mem_range.mp hi)
    (hg d K hk i (List.mem_range.mp hi))

lemma invoice_ok (hb : zone b) (hr : 0 < r) (hg : Legal r L g) (d : Bool) :
    (invoice b r L g d).ok :=
  collect_ok _ fun _ hk => bundle_ok hb hr hg d hk

lemma pair_ok (hb : zone b) (hr : 0 < r) (hg : Legal r L g) : (pair b r L g).ok :=
  collect_ok _ fun d _ => invoice_ok hb hr hg d

lemma invoice_stamp (hb : zone b) (hr : 0 < r) (hg : Legal r L g)
    (d : Bool) (hi : i < lengthD) (X : ℕ) (T : Parts) :
    walk (corners r L) (fun K => (stamp b r L g d K i).use X T) ≤
      (invoice b r L g d).use X T := by
  refine walk_mono _ fun K hk => ?_
  exact collect_at (v := stamp b r L g d K)
    (fun j hj => stamp_ok hb hr d (List.mem_range.mp hj) (hg d K hk j (List.mem_range.mp hj)))
    (List.mem_range.mpr hi) X T

set_option maxHeartbeats 400000 in
lemma stamp_lower (hb : zone b) (hr : 0 < r)
    (ht : inBand (bottom b) (top b) (mass X T)) (hi : inside i (size X (low X cut T)))
    (hg : 0 ≤ g d K i) :
    mix X d (low X cut T) * (g d K i / divisor r L K * activity X r K (tall X cut T)) ≤
      ask (size X T) * (stamp b r L g d K i).use X T := by
  simp only [stamp,perUnit,parcel,largePart,smallPart,ite_eq_left hi,
    ite_eq_left (band_mass ht hi)]
  by_cases hk : activity X r K (tall X cut T) = 0
  · simp [hk]
  have hm := mul_le_mul_of_nonneg_right (invAsk_lower hb hr ht hi hk)
    (mul_nonneg (mix_bounds X d (low X cut T)).1
      (mul_nonneg (div_nonneg hg (Nat.cast_nonneg (divisor r L K)))
        (activity_nn X r K (tall X cut T))))
  rw [one_mul] at hm
  exact hm.trans (le_of_eq (by ring))

open Aero

theorem invoice_lower (hb : zone b) (hr : 0 < r) (hl : ∀ k ∈ L, 0 < k)
    (ht : inBand (bottom b) (top b) (mass X T)) (hs : size X T ≤ level)
    (hi : i < lengthD) (hi' : inside i (size X (low X cut T))) (hg : Legal r L g)
    (hf : Grid.Fits cell (score X) L (tall X cut T)) (M : Table) (hm : blade (stripe (indexP X) M))
    (c : ℝ) (f : ℕ → ℝ) (ha : ∀ K ∈ corners r L, atCorner r M K c f ≤ g d K i) :
    mix X d (low X cut T) * pay X M (tall X cut T) c f ≤
      ask (size X T) * (invoice b r L g d).use X T := by
  refine (mul_le_mul_of_nonneg_left
    (pay_le (g := fun K => g d K i) hr M hm hl hf c f fun K hk =>
      ⟨hg d K hk i hi,ha K hk⟩) (mix_bounds ..).1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (invoice_stamp hb hr hg d hi X T) (ask_nn hs))
  rw [←mul_walk,←mul_walk]
  exact walk_mono _ fun K hk => stamp_lower hb hr ht hi' (hg d K hk i hi)

end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
