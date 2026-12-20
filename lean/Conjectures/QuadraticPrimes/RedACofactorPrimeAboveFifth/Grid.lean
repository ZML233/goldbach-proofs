import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Sieve

/- Polynomial tests on ordered boxes of prime sizes. -/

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

namespace Columns

open MeasureTheory

namespace Grid

/-- Integral of a program with another n undifferentiated axes. -/
def volume (u a : ℝ) (n : ℕ) : Program → ℝ
  | [] => 0
  | (v,L) :: R => v * (cap (cut L) (degree L+n) (u*a) / u^n) + volume u a n R

lemma volume_gain (R : Program) {u a : ℝ} (ha : u*a = level) :
    volume u a 0 R = gain R := by
  induction R with
  | nil => rfl
  | cons i R ih =>
    obtain ⟨v,L⟩ := i
    simp only [volume, gain, ha, pow_zero, div_one, add_zero, ih]

lemma volume_join (R S : Program) (u a : ℝ) (n : ℕ) :
    volume u a n (R ++ S) = volume u a n R + volume u a n S := by
  induction R with
  | nil => simp [volume]
  | cons i R ih =>
    obtain ⟨v,L⟩ := i
    simp only [List.cons_append,volume,ih,add_assoc]

def front (w : ℝ) (k : Knot) (R : Program) : Program :=
  R.map fun (v,L) => (w*v,k :: L)

lemma front_eval (x : ℕ → ℝ) (w : ℝ) (k : Knot) (R : Program) (T : Parts) :
    eval x (front w k R) T =
      ∑ p ∈ T, w * eval x R (T.erase p) * cap k.t k.n (x p) := by
  induction R with
  | nil => simp [front,eval]
  | cons i R ih =>
    obtain ⟨v,L⟩ := i
    change eval x ((w*v,k :: L)::front w k R) T = _
    simp only [eval,ih,basis,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring

structure UnitLen where
  val : ℝ
  pos : 0 < val

def boundary (u : UnitLen) (j l : ℕ) : Knot :=
  ⟨u.val*j,l,mul_nonneg u.pos.le (by positivity)⟩

lemma cap_step (u : UnitLen) (j : ℕ) (t a : ℝ) (n : ℕ) :
    cap (u.val*j + t) n (u.val*a) = cap t n (u.val*(a-j)) := by
  have he : u.val*j + t ≤ u.val*a ↔ t ≤ u.val*(a-j) := by
    rw [mul_sub]; constructor <;> intro h <;> linarith only [h]
  simp only [cap, he, show u.val*a-(u.val*j+t) = u.val*(a-j)-t by ring]

lemma front_volume (u : UnitLen) (j l : ℕ) (R : Program) (a : ℝ) (n : ℕ) (w : ℝ) :
    volume u.val a n (front (w/u.val^(l+1)) (boundary u j l) R) =
      w * volume u.val (a-j) (n+(l+1)) R := by
  induction R with
  | nil => simp [front,volume]
  | cons i R ih =>
    obtain ⟨v,L⟩ := i
    change volume _ _ _ ((w/u.val^(l+1)*v,boundary u j l :: L) ::
      front (w/u.val^(l+1)) (boundary u j l) R) = _
    rw [volume,volume,ih,mul_add]
    congr 1
    simp only [cut,degree,boundary,cap_step]
    rw [show degree L + (l+1) + n = degree L+(n+(l+1)) by omega, pow_add u.val n]
    have h := u.pos
    field_simp

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def axis (u : UnitLen) (j : ℕ) (R : Program) : Program :=
  front (1/u.val^(0+1)) (boundary u j 0) R ++
  front ((-1)/u.val^(0+1)) (boundary u (j+1) 0) R

def tilt (u : UnitLen) (j : ℕ) (v : ℝ) (R : Program) : Program :=
  front (v/u.val^(1+1)) (boundary u j 1) R ++
  front ((-v)/u.val^(1+1)) (boundary u (j+1) 1) R ++
  front ((-v)/u.val^(0+1)) (boundary u (j+1) 0) R

def active (u : UnitLen) (j : ℕ) (x : ℝ) : Prop :=
  u.val*j ≤ x ∧ x < u.val*(j+1)

lemma axis_point (u : UnitLen) (j : ℕ) (x w : ℝ) :
    1/u.val^(0+1)*w*cap (boundary u j 0).t 0 x +
    (-1)/u.val^(0+1)*w*cap (boundary u (j+1) 0).t 0 x =
    if active u j x then w/u.val else 0 := by
  have h := u.pos
  have hj : u.val*j < u.val*(j+1) := by linarith only [h]
  by_cases hv : active u j x
  · rw [ite_eq_left hv]
    simp only [boundary,Nat.cast_add,Nat.cast_one,cap,pow_zero,Nat.factorial_zero,div_one,
      ite_eq_left hv.1,ite_eq_right (not_le.mpr hv.2)]
    ring
  rw [ite_eq_right hv]
  unfold active at hv
  simp only [boundary,Nat.cast_add,Nat.cast_one,cap,pow_zero,Nat.factorial_zero,div_one]
  split_ifs <;> first | (exfalso; grind) | ring

lemma tilt_point (u : UnitLen) (j : ℕ) (x v w : ℝ) :
    v/u.val^(1+1)*w*cap (boundary u j 1).t 1 x +
    (-v)/u.val^(1+1)*w*cap (boundary u (j+1) 1).t 1 x +
    (-v)/u.val^(0+1)*w*cap (boundary u (j+1) 0).t 0 x =
    if active u j x then v * (x/u.val-j) * w/u.val else 0 := by
  have h := u.pos
  have hj : u.val*j < u.val*(j+1) := by linarith only [h]
  by_cases hv : active u j x
  · rw [ite_eq_left hv]
    simp only [boundary,Nat.cast_add,Nat.cast_one,cap,pow_zero,pow_one,Nat.factorial_zero,
      Nat.factorial_one,div_one,ite_eq_left hv.1,ite_eq_right (not_le.mpr hv.2)]
    field_simp
    ring
  rw [ite_eq_right hv]
  unfold active at hv
  simp only [boundary,Nat.cast_add,Nat.cast_one,cap,pow_zero,pow_one,Nat.factorial_zero,
    Nat.factorial_one,div_one]
  split_ifs <;> first | (exfalso; grind) | (field_simp; ring)

lemma axis_eval (u : UnitLen) (j : ℕ) (R : Program) (T : Parts) (x : ℕ → ℝ) :
    eval x (axis u j R) T =
      ∑ p ∈ T, if active u j (x p) then eval x R (T.erase p) / u.val else 0 := by
  simp only [axis,Boxes.eval_join,front_eval,boundary,← sum_add_distrib]
  exact sum_congr rfl fun p _ => axis_point u j _ _

lemma tilt_eval (u : UnitLen) (j : ℕ) (v : ℝ) (R : Program) (T : Parts) (x : ℕ → ℝ) :
    eval x (tilt u j v R) T =
      ∑ p ∈ T, if active u j (x p) then
        v * (x p/u.val-j) * eval x R (T.erase p) / u.val else 0 := by
  simp only [tilt,Boxes.eval_join,front_eval,boundary,← sum_add_distrib]
  exact sum_congr rfl fun p _ => tilt_point u j _ _ _

lemma axis_vol (u : UnitLen) (j : ℕ) (R : Program) (a : ℝ) (n : ℕ) :
    volume u.val a n (axis u j R) =
      volume u.val (a-j) (n+1) R - volume u.val (a-j-1) (n+1) R := by
  rw [axis,volume_join,front_volume,front_volume,Nat.cast_add,Nat.cast_one,← sub_sub,
    one_mul,neg_one_mul,← sub_eq_add_neg]

lemma tilt_vol (u : UnitLen) (j : ℕ) (v : ℝ) (R : Program) (a : ℝ) (n : ℕ) :
    volume u.val a n (tilt u j v R) = v * (volume u.val (a-j) (n+2) R -
      volume u.val (a-j-1) (n+2) R - volume u.val (a-j-1) (n+1) R) := by
  rw [tilt,volume_join,volume_join,front_volume,front_volume,front_volume,Nat.cast_add,
    Nat.cast_one,← sub_sub]
  ring

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def tile (u : UnitLen) (c : ℝ) (b : ℕ → ℝ) : List ℕ → Program
  | [] => [(c,[])]
  | j :: L => axis u j (tile u c b L) ++ tilt u j (b j) (tile u 1 (fun _ => 0) L)

def piece : ℕ → ℕ → ℝ → ℝ
  | 0, n, a => cap 0 n a
  | r+1, n, a => piece r (n+1) a - piece r (n+1) (a-1)

def linearPiece (r n : ℕ) (a : ℝ) :=
  piece r (n+1) a - piece (r-1) (n+1) (a-1)

lemma linearStep {r : ℕ} (hr : 0 < r) (n : ℕ) (a : ℝ) :
    linearPiece (r+1) n a = linearPiece r (n+1) a - linearPiece r (n+1) (a-1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [linearPiece, Nat.succ_sub_one]
  simp only [piece]
  ring

lemma volume_single (u : UnitLen) (a c : ℝ) (n : ℕ) :
    volume u.val a n [(c,[])] = c * cap 0 n a := by
  have hu := u.pos
  simp only [volume,cut,degree,zero_add,add_zero,cap,sub_zero]
  simp only [mul_nonneg_iff_of_pos_left hu]
  split
  · rw [mul_pow]; field_simp
  simp

def offset (L : List ℕ) (a : ℝ) := a - (L.sum:ℝ)

lemma offset_cons (j : ℕ) (L : List ℕ) (a : ℝ) :
    offset (j :: L) a = offset L (a-j) := by
  simp only [offset,List.sum_cons,Nat.cast_add,sub_sub]

lemma tile_integral (u : UnitLen) (L : List ℕ) (c : ℝ) (b : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    volume u.val a n (tile u c b L) =
      c * piece L.length n (offset L a) +
      (L.map b).sum * linearPiece L.length n (offset L a) := by
  induction L generalizing c b a n with
  | nil => simp [tile,volume_single,offset,piece]
  | cons j L ih =>
    simp only [tile,volume_join,axis_vol,tilt_vol,ih,List.map_cons,
      List.sum_cons,List.length_cons,offset_cons]
    have hz : (L.map (fun _ => (0:ℝ))).sum = 0 := by
      exact List.sum_eq_zero fun _ h => (List.mem_map.mp h).elim fun _ v => v.2.symm
    have h1 : offset L (a-j-1) = offset L (a-j)-1 := by unfold offset; ring
    rw [hz, h1, piece]
    have he : linearPiece (L.length+1) n (offset L (a-j)) =
        piece L.length (n+2) (offset L (a-j)) -
        piece L.length (n+2) (offset L (a-j)-1) -
        piece L.length (n+1) (offset L (a-j)-1) := by
      rw [linearPiece,piece,Nat.add_sub_cancel]
    by_cases hl : L.length = 0
    · have hb : (L.map b).sum = 0 := by rw [List.length_eq_zero_iff.mp hl]; rfl
      rw [he,hb]
      ring
    have hw := linearStep (Nat.pos_of_ne_zero hl) n (offset L (a-j))
    rw [he] at hw
    rw [he]
    linear_combination - (L.map b).sum * hw

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def label (u : UnitLen) (a : ℝ) := ⌊a/u.val⌋₊

def slot (u : UnitLen) (x : ℕ → ℝ) (j : ℕ) (T : Parts) :=
  T.filter fun p => label u (x p) = j

def Fits (u : UnitLen) (x : ℕ → ℝ) (L : List ℕ) (T : Parts) : Prop :=
  ∀ j : ℕ, (slot u x j T).card = L.count j

def multiplicity : List ℕ → ℕ
  | [] => 1
  | j :: L => (L.count j + 1) * multiplicity L

lemma multiplicity_pos (L : List ℕ) : 0 < multiplicity L := by
  induction L with
  | nil => exact Nat.one_pos
  | cons j L ih => rw [multiplicity]; positivity

def delta (u : UnitLen) (b : ℕ → ℝ) (a : ℝ) :=
  b (label u a) * (a / u.val - label u a)

lemma is_active (u : UnitLen) {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    active u j a ↔ label u a = j := by
  have hu := u.pos
  rw [active,label,Nat.floor_eq_iff (div_nonneg ha hu.le),le_div_iff₀ hu,div_lt_iff₀ hu,
    mul_comm u.val,mul_comm u.val]

lemma fits_nil {u : UnitLen} {x : ℕ → ℝ} {T : Parts} : Fits u x [] T ↔ T = ∅ := by
  constructor
  · intro h
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    have ht : p ∈ slot u x (label u (x p)) T := mem_filter.mpr ⟨hp,rfl⟩
    have he : (slot u x (label u (x p)) T).card = 0 := (h _).trans (by simp)
    exact (card_pos.mpr ⟨p,ht⟩).ne' he
  rintro rfl j
  simp [slot]

lemma fits_erase {u : UnitLen} {x : ℕ → ℝ} {T : Parts} {p j : ℕ} {L : List ℕ}
    (hp : p ∈ T) (hj : label u (x p) = j) :
    Fits u x L (T.erase p) ↔ Fits u x (j::L) T := by
  subst j
  apply forall_congr'
  intro i
  by_cases hi : label u (x p) = i
  · subst i
    have hm : p ∈ slot u x (label u (x p)) T := mem_filter.mpr ⟨hp,rfl⟩
    have hstep := card_erase_add_one hm
    simp only [slot,filter_erase] at hstep ⊢
    simp only [List.count_cons_self]
    omega
  have hm : p ∉ slot u x i T := fun h => hi (mem_filter.mp h).2
  have hstep := erase_eq_of_notMem hm
  simp only [slot,filter_erase] at hstep ⊢
  rw [hstep,List.count_cons_of_ne hi]

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def affine (u : UnitLen) (x : ℕ → ℝ) (c : ℝ) (b : ℕ → ℝ) (T : Parts) :=
  c + ∑ p ∈ T, delta u b (x p)

lemma affine_one (u : UnitLen) (x : ℕ → ℝ) (T : Parts) :
    affine u x 1 (fun _ => 0) T = 1 := by
  simp [affine,delta]

lemma affine_step {u : UnitLen} {x : ℕ → ℝ} {p j : ℕ} {T : Parts}
    (hp : p ∈ T) (hj : label u (x p) = j) (c : ℝ) (b : ℕ → ℝ) :
    affine u x c b (T.erase p) + b j * (x p / u.val - j) = affine u x c b T := by
  rw [affine,affine,← sum_erase_add T _ hp]
  simp only [delta,hj,add_assoc]

theorem tile_eval (u : UnitLen) (x : ℕ → ℝ) (L : List ℕ) (T : Parts)
    (hx : ∀ p ∈ T, 0 ≤ x p) (c : ℝ) (b : ℕ → ℝ) :
    eval x (tile u c b L) T = if Fits u x L T then
      multiplicity L * affine u x c b T / u.val^L.length else 0 := by
  induction L generalizing c b T with
  | nil =>
    simp only [tile,eval,basis,fits_nil,multiplicity,List.length_nil,pow_zero,div_one,
      Nat.cast_one,one_mul,add_zero]
    split <;> simp_all only [mul_zero,mul_one,affine,sum_empty,add_zero]
  | cons j L ih =>
    rw [tile,Boxes.eval_join,axis_eval,tilt_eval,← sum_add_distrib]
    have he : (∑ p ∈ T, ((if active u j (x p) then
        eval x (tile u c b L) (T.erase p)/u.val else 0) +
        if active u j (x p) then b j * (x p/u.val-j) *
          eval x (tile u 1 (fun _ => 0) L) (T.erase p)/u.val else 0)) =
        ∑ p ∈ slot u x j T, (if Fits u x (j::L) T then
          multiplicity L * affine u x c b T / u.val^(L.length+1) else 0) := by
      rw [slot,sum_filter]
      refine sum_congr rfl fun p hp => ?_
      have ht := is_active u (hx p hp) j
      by_cases hj : label u (x p) = j
      · have hx' : ∀ i ∈ T.erase p, 0 ≤ x i := fun i hi => hx i (mem_erase.mp hi).2
        rw [ite_eq_left (ht.mpr hj),ite_eq_left (ht.mpr hj),ite_eq_left hj,ih _ hx',ih _ hx',
          affine_one,← affine_step hp hj c b]
        simp only [fits_erase hp hj]
        split <;> ring
      rw [ite_eq_right (mt ht.mp hj),ite_eq_right (mt ht.mp hj),ite_eq_right hj,add_zero]
    rw [he,sum_const,nsmul_eq_mul,List.length_cons,multiplicity]
    split
    · rename_i hf
      rw [hf j,List.count_cons_self,Nat.cast_mul]
      ring
    exact mul_zero _

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def sorted (L : List ℕ) := L.Pairwise (· ≤ ·)

def key (f : ℕ → ℕ) (T : Parts) := (T.val.map f).sort (· ≤ ·)

lemma key_length (f : ℕ → ℕ) (T : Parts) : (key f T).length = T.card := by
  simp [key]

lemma key_sorted (f : ℕ → ℕ) (T : Parts) : sorted (key f T) :=
  Multiset.pairwise_sort _ _

lemma key_mem (f : ℕ → ℕ) (T : Parts) (i : ℕ) :
    i ∈ key f T ↔ ∃ p ∈ T, f p = i := by
  rw [key,Multiset.mem_sort,Multiset.mem_map]
  rfl

lemma key_map {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ) (T : Parts) (g : ℕ → M) :
    ((key f T).map g).sum = ∑ p ∈ T, g (f p) := by
  have hv : (↑(key f T) : Multiset ℕ) = T.val.map f := Multiset.sort_eq _ _
  change _ = (T.val.map (fun p => g (f p))).sum
  rw [← Function.comp_def, ← Multiset.map_map, ← hv]
  simp

lemma key_count (f : ℕ → ℕ) (T : Parts) (i : ℕ) :
    (key f T).count i = (T.filter fun p => f p = i).card := by
  rw [← Multiset.coe_count,key,Multiset.sort_eq,Multiset.count_map,card_def,filter_val]
  simp only [eq_comm]

lemma key_unique {f : ℕ → ℕ} {T : Parts} {L : List ℕ}
    (hs : sorted L) (h : ∀ i : ℕ, (T.filter fun p => f p = i).card = L.count i) :
    key f T = L := by
  have he := List.perm_iff_count.mpr fun i => (key_count f T i).trans (h i)
  exact he.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (key_sorted f T) hs

lemma key_erase (f : ℕ → ℕ) {T : Parts} {p : ℕ} (hp : p ∈ T) :
    key f (T.erase p) = (key f T).erase (f p) := by
  refine key_unique ((key_sorted f T).sublist List.erase_sublist) ?_
  intro i
  rw [filter_erase, List.count_erase]
  by_cases h : f p = i
  · subst i
    rw [card_erase_of_mem (show p ∈ T.filter fun q => f q = f p from mem_filter.mpr ⟨hp,rfl⟩),key_count]
    simp
  rw [erase_eq_of_notMem (show p ∉ T.filter fun q => f q = i from fun hh => h (mem_filter.mp hh).2),
    key_count]
  simp [h]

lemma fits_iff_key (u : UnitLen) (x : ℕ → ℝ) {L : List ℕ} (T : Parts)
    (hs : sorted L) : Fits u x L T ↔ key (fun p => label u (x p)) T = L := by
  refine ⟨fun h => key_unique hs h,?_⟩
  rintro rfl i
  exact (key_count _ T i).symm

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

structure Plane where
  base : ℤ
  slope : ℕ → ℤ

abbrev Bank := List ℕ → Plane

def unitAt (d : ℕ) (hd : 0 < d) : UnitLen :=
  ⟨level/d,by unfold level; positivity⟩

def normalizer (d : ℕ) (L : List ℕ) : ℝ :=
  (d:ℝ)^L.length * multiplicity L

def block (d : ℕ) (hd : 0 < d) (P : Bank) (L : List ℕ) : Program :=
  let f := P L
  tile (unitAt d hd) ((f.base:ℝ)/normalizer d L) (fun j => (f.slope j:ℝ)/normalizer d L) L

def Plane.atParts (f : Plane) (u : UnitLen) (x : ℕ → ℝ) (T : Parts) : ℝ :=
  affine u x f.base (fun j => (f.slope j:ℝ)) T

def bankValue (u : UnitLen) (P : Bank) (x : ℕ → ℝ) (T : Parts) : ℝ :=
  let f := P (key (fun p => label u (x p)) T)
  f.atParts u x T / level^T.card

lemma scale_affine (u : UnitLen) (x : ℕ → ℝ) (c : ℝ) (b : ℕ → ℝ) (T : Parts) (z : ℝ) :
    affine u x (c/z) (fun j => b j/z) T = affine u x c b T / z := by
  simp only [affine,delta,add_div,sum_div,div_mul_eq_mul_div]

lemma block_eval (d : ℕ) (hd : 0 < d) (P : Bank) (x : ℕ → ℝ) {L : List ℕ}
    (hL : sorted L) (T : Parts) (hx : ∀ p ∈ T, 0 ≤ x p) :
    eval x (block d hd P L) T =
      if key (fun p => label (unitAt d hd) (x p)) T = L then
        bankValue (unitAt d hd) P x T else 0 := by
  simp only [block,tile_eval _ _ _ _ hx,fits_iff_key _ _ _ hL]
  split
  · rename_i he
    have hl := key_length (fun p => label (unitAt d hd) (x p)) T
    rw [he] at hl
    simp only [bankValue,he,Plane.atParts]
    rw [scale_affine _ _ _ (fun j => ((P L).slope j:ℝ))]
    have hh := multiplicity_pos L
    have hpos : 0 < level := by norm_num [level]
    rw [normalizer,hl,show (unitAt d hd).val = level / d by rfl,div_pow]
    field_simp
  rfl

def formula (d : ℕ) (hd : 0 < d) (P : Bank) (Ls : List (List ℕ)) :=
  Ls.flatMap (block d hd P)

lemma formula_eval (d : ℕ) (hd : 0 < d) (P : Bank) (x : ℕ → ℝ) (T : Parts)
    (hx : ∀ p ∈ T, 0 ≤ x p) (Ls : List (List ℕ)) (hs : ∀ L ∈ Ls, sorted L)
    (hu : Ls.Nodup) :
    eval x (formula d hd P Ls) T =
      if key (fun p => label (unitAt d hd) (x p)) T ∈ Ls then
        bankValue (unitAt d hd) P x T else 0 := by
  induction Ls with
  | nil => simp [formula,eval]
  | cons L Ls ih =>
    obtain ⟨hL,hLs⟩ := List.forall_mem_cons.mp hs
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hu
    change eval x (block d hd P L ++ formula d hd P Ls) T = _
    rw [Boxes.eval_join,block_eval d hd P x hL T hx,ih hLs hnd]
    split_ifs <;> simp_all

lemma block_gain (d : ℕ) (hd : 0 < d) (P : Bank) (L : List ℕ) :
    gain (block d hd P L) =
    ((P L).base * piece L.length 0 (offset L d) +
     ((L.map (P L).slope).sum:ℝ) * linearPiece L.length 0 (offset L d)) / normalizer d L := by
  have hs : (unitAt d hd).val * (d : ℝ) = level :=
    div_mul_cancel₀ _ (by positivity)
  have hsum (A : List ℕ) :
      (A.map fun j => ((P L).slope j:ℝ)/normalizer d L).sum =
        ((A.map (P L).slope).sum:ℝ)/normalizer d L := by
    induction A with
    | nil => simp
    | cons j A ih => simp only [List.map_cons,List.sum_cons,ih,Int.cast_add,add_div]
  simp only [← volume_gain _ hs,block,tile_integral,hsum,add_div,div_mul_eq_mul_div]

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def ipiece : ℕ → ℕ → ℤ → ℤ
  | 0, n, a => if 0 ≤ a then a^n else 0
  | r+1, n, a => ipiece r (n+1) a - ipiece r (n+1) (a-1)

lemma piece_eq (r n : ℕ) (a : ℤ) :
    piece r n a = (ipiece r n a : ℝ) / ((r+n).factorial : ℝ) := by
  induction r generalizing n a with
  | zero =>
    rw [piece,ipiece,cap]
    by_cases ha : 0 ≤ a
    · rw [ite_eq_left ha,ite_eq_left (by exact_mod_cast ha)]
      simp
    rw [ite_eq_right ha,ite_eq_right (by exact_mod_cast ha)]
    simp
  | succ r ih =>
    have h : (a:ℝ)-1 = (↑(a-1:ℤ) : ℝ) := by push_cast; rfl
    rw [piece,ipiece,h,ih,ih,Int.cast_sub,sub_div,show r+1+n=r+(n+1) by omega]

def lint (r : ℕ) (a : ℤ) :=
  ipiece r 1 a - (r+1:ℤ)*ipiece (r-1) 1 (a-1)

lemma lin_eq {r : ℕ} (hr : 0 < r) (a : ℤ) :
    linearPiece r 0 a = (lint r a:ℝ) / ((r+1).factorial:ℝ) := by
  have h : (a:ℝ)-1 = (↑(a-1:ℤ) : ℝ) := by push_cast; rfl
  rw [linearPiece,h,piece_eq,piece_eq,lint,show r-1+(0+1)=r by omega,
    Nat.factorial_succ r]
  push_cast
  field_simp

def numerator (d : ℕ) (P : Bank) (L : List ℕ) : ℤ :=
  let r := L.length
  let a := (d:ℤ) - L.sum
  (P L).base * (r+1:ℤ) * ipiece r 0 a + (L.map (P L).slope).sum * lint r a

def denom (d : ℕ) (L : List ℕ) :=
  d^L.length * multiplicity L * (L.length+1).factorial

lemma denom_pos {d : ℕ} (hd : 0 < d) (L : List ℕ) : 0 < denom d L := by
  have h := multiplicity_pos L
  unfold denom
  positivity

lemma gain_eq (d : ℕ) (hd : 0 < d) (P : Bank) (L : List ℕ) :
    gain (block d hd P L) = (numerator d P L:ℝ) / (denom d L:ℝ) := by
  have ha : offset L d = (↑((d:ℤ)-L.sum) : ℝ) := by simp only [offset,Int.cast_sub,Int.cast_natCast]
  have h := multiplicity_pos L
  rw [block_gain,ha,piece_eq,denom,numerator,normalizer]
  by_cases hr : 0 < L.length
  · rw [lin_eq hr,Nat.factorial_succ L.length]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,Int.cast_one]
    field_simp
    ring_nf
  have he : L = [] := List.length_eq_zero_iff.mp (by omega)
  subst L
  simp [multiplicity]

def credit (d : ℕ) (P : Bank) (L : List ℕ) : ℤ :=
  numerator d P L / (denom d L:ℤ)

theorem credit_le (d : ℕ) (hd : 0 < d) (P : Bank) (L : List ℕ) :
    (credit d P L:ℝ) ≤ gain (block d hd P L) := by
  rw [credit,gain_eq,le_div_iff₀ (by exact_mod_cast denom_pos hd L : (0:ℝ) < denom d L)]
  exact_mod_cast (Int.ediv_mul_le (numerator d P L)
    (show (denom d L:ℤ) ≠ 0 by exact_mod_cast (denom_pos hd L).ne'))

lemma gain_add (R S : Program) : gain (R ++ S) = gain R + gain S := by
  induction R with
  | nil => simp [gain]
  | cons i R ih => rcases i with ⟨c,L⟩; simp only [List.cons_append,gain,ih,add_assoc]

theorem paid {d : ℕ} (hd : 0 < d) (P : Bank) (Ls : List (List ℕ)) :
    ((Ls.map (credit d P)).sum:ℝ) ≤ gain (formula d hd P Ls) := by
  induction Ls with
  | nil => simp [formula,gain]
  | cons L Ls ih =>
    simp only [formula,List.flatMap_cons,gain_add,List.map_cons,List.sum_cons,Int.cast_add]
    exact add_le_add (credit_le d hd P L) ih

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def cells (k : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | m+1, h, a =>
    [] :: (List.range' a (min k (h+1) - a)).flatMap
      (fun j => (cells k m (h-j) j).map (List.cons j))

lemma cells_nodup (k m h a : ℕ) : (cells k m h a).Nodup := by
  induction m generalizing h a with
  | zero => simp [cells]
  | succ m ih =>
    rw [cells,List.nodup_cons,List.nodup_flatMap]
    refine ⟨by simp,fun j _ => (ih _ j).map List.cons_injective,?_⟩
    apply List.Nodup.pairwise_of_forall_ne (List.nodup_range' 1)
    intro i _ j _ hij L hi hj
    obtain ⟨A,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨B,_,he⟩ := List.mem_map.mp hj
    exact hij (List.cons.inj he).1.symm

lemma mem_cells {L : List ℕ} {k m h a : ℕ} :
    L ∈ cells k m h a ↔
      sorted L ∧ L.length ≤ m ∧ L.sum ≤ h ∧ ∀ j ∈ L, a ≤ j ∧ j < k := by
  induction m generalizing L h a with
  | zero => cases L <;> simp [cells,sorted]
  | succ m ih =>
    cases L with
    | nil => simp [cells,sorted]
    | cons i L =>
      have h0 : i::L ∈ cells k (m+1) h a ↔ a ≤ i ∧ i < k ∧ i ≤ h ∧ L ∈ cells k m (h-i) i := by
        rw [cells,List.mem_cons,List.mem_flatMap]
        constructor
        · rintro (he|⟨j,hj,hl⟩)
          · contradiction
          obtain ⟨A,hA,he⟩ := List.mem_map.mp hl
          obtain ⟨rfl,rfl⟩ := List.cons.inj he
          obtain ⟨t,ht,rfl⟩ := List.mem_range'.mp hj
          exact ⟨by omega,by omega,by omega,hA⟩
        rintro ⟨ha,hk,hi,hL⟩
        refine Or.inr ⟨i,List.mem_range'.mpr ⟨i-a,by omega,by omega⟩,?_⟩
        exact List.mem_map.mpr ⟨L,hL,rfl⟩
      rw [h0,ih,sorted,sorted,List.pairwise_cons,List.length_cons,List.sum_cons,
        List.forall_mem_cons]
      constructor
      · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
        exact ⟨⟨fun j hj => (h7 j hj).1,h4⟩,by omega,by omega,⟨h1,h2⟩,
          fun j hj => ⟨h1.trans (h7 j hj).1,(h7 j hj).2⟩⟩
      rintro ⟨⟨h1,h2⟩,h3,h4,⟨h5,h6⟩,h7⟩
      exact ⟨h5,h6,by omega,h2,by omega,by omega,
        fun j hj => ⟨h1 j hj,(h7 j hj).2⟩⟩

lemma in_cells {L : List ℕ} {k m h : ℕ}
    (hs : sorted L) (hm : L.length ≤ m) (hh : L.sum ≤ h) (hk : ∀ i ∈ L, i < k) :
    L ∈ cells k m h 0 :=
  mem_cells.mpr ⟨hs,hm,hh,fun i hi => ⟨Nat.zero_le _,hk i hi⟩⟩

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

lemma in_label (u : UnitLen) {a : ℝ} (ha : 0 ≤ a) : active u (label u a) a :=
  (is_active u ha _).mpr rfl

lemma floor_sum (u : UnitLen) {x : ℕ → ℝ} {T : Parts} (hx : ∀ p ∈ T, 0 ≤ x p) :
    u.val * ((key (fun p => label u (x p)) T).sum:ℝ) ≤ ∑ p ∈ T, x p := by
  have hm := key_map (fun p => label u (x p)) T id
  simp only [List.map_id,id] at hm
  rw [hm,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun p hp => (in_label u (hx p hp)).1

lemma key_short (d : ℕ) (hd : 0 < d) {x : ℕ → ℝ} {T : Parts} (hx : ∀ p ∈ T, 0 ≤ x p)
    (ht : ∑ p ∈ T, x p ≤ level) :
    (key (fun p => label (unitAt d hd) (x p)) T).sum ≤ d := by
  let u := unitAt d hd
  have h : level = u.val*d := (div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)).symm
  have hf := (floor_sum u hx).trans (ht.trans h.le)
  have := (mul_le_mul_iff_right₀ u.pos).mp hf
  exact_mod_cast this

def root (d m : ℕ) (hd : 0 < d) (P : Bank) :=
  formula d hd P (cells (d+1) m d 0)

def reward (d m : ℕ) (P : Bank) : ℤ := ((cells (d+1) m d 0).map (credit d P)).sum

lemma root_gain (d m : ℕ) (hd : 0 < d) (P : Bank) (hp : 0 < reward d m P) :
    0 < gain (root d m hd P) :=
  lt_of_lt_of_le (by exact_mod_cast hp : (0:ℝ) < reward d m P) (paid hd P _)

lemma root_eval (d m : ℕ) (hd : 0 < d) (P : Bank) {x : ℕ → ℝ} {T : Parts}
    (hx : ∀ p ∈ T, 0 ≤ x p) (ht : ∑ p ∈ T, x p ≤ level) :
    eval x (root d m hd P) T =
       if T.card ≤ m then bankValue (unitAt d hd) P x T else 0 := by
  let f := fun p => label (unitAt d hd) (x p)
  rw [root,formula_eval d hd P x T hx _ (fun L hL => (mem_cells.mp hL).1) (cells_nodup ..)]
  have hv : key f T ∈ cells (d+1) m d 0 ↔ T.card ≤ m := by
    refine ⟨fun h => (key_length f T).symm.le.trans (mem_cells.mp h).2.1,?_⟩
    intro hm
    have hs := key_short d hd hx ht
    refine in_cells (key_sorted f T) ((key_length f T).le.trans hm) hs ?_
    intro i hi
    exact Nat.lt_succ_of_le ((List.single_le_sum (fun j _ => Nat.zero_le j) i hi).trans hs)
  simp only [show (fun p => label (unitAt d hd) (x p)) = f by rfl, hv]

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

inductive Table where
  | node (digit : ℕ) (children : List Table)

def nodeDigit (t : Table) : ℕ :=
  match t with
  | .node d _ => d

def children (t : Table) : List Table :=
  match t with
  | .node _ cs => cs

def lookup : List ℕ → ℕ → Table → ℕ
  | [], _, t => nodeDigit t
  | j :: L, i, t =>
    match (children t)[j-i]? with
    | none => 0
    | some r => lookup L j r

def radix : ℕ := 1000000000
def readPlane (w : ℕ) (L : List ℕ) (outer : Bool) : Plane :=
  let r := L.length
  let z := w / radix^(r+1)
  let v := if outer && 0 < z then z else w
  let f := (↑(2^r * r.factorial : ℕ) : ℤ)
  let a := fun i : ℕ => f * ((↑(Nat.mod (v / radix^i) radix) : ℤ) - 500000000)
  ⟨a 0,fun j => a (L.idxOf j + 1)⟩

def readTable (t : Table) (outer : Bool) : Bank :=
  fun L => readPlane (lookup L 0 t) L outer

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

/-- Endpoint values of a linear function on one segment. -/
structure Edge where
  lo : ℤ
  hi : ℤ

def Edge.val (e : Edge) (t : ℝ) : ℝ := (1-t)*e.lo + t*e.hi

def Edge.diff (e f : Edge) : Edge := ⟨e.lo-f.lo,e.hi-f.hi⟩

lemma Edge.diff_val (e f : Edge) (t : ℝ) :
    (e.diff f).val t = e.val t - f.val t := by
  simp only [Edge.diff,Edge.val,Int.cast_sub]
  ring

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

def Quad.val (q : Quad) (t : ℝ) :=
  (1-t)^2*q.a + t^2*q.b + t*(1-t)*q.c

def Quad.join (q r : Quad) : Quad := ⟨q.a+r.a,q.b+r.b,q.c+r.c⟩

def Quad.lower (q r : Quad) : Quad := ⟨min q.a r.a,min q.b r.b,min q.c r.c⟩

def Quad.zero : Quad := ⟨0,0,0⟩

def Quad.pass (q : Quad) : Bool := 0 ≤ q.a && 0 ≤ q.b && 0 ≤ q.c

def Edge.times (e f : Edge) : Quad :=
  ⟨e.lo*f.lo,e.hi*f.hi,e.lo*f.hi+e.hi*f.lo⟩

lemma Quad.join_val (q r : Quad) (t : ℝ) :
    (q.join r).val t = q.val t + r.val t := by
  simp only [Quad.join,Quad.val,Int.cast_add]
  ring

lemma Edge.times_val (e f : Edge) (t : ℝ) :
    (e.times f).val t = e.val t * f.val t := by
  simp only [Edge.times,Quad.val,Edge.val,Int.cast_add,Int.cast_mul]
  ring

lemma Quad.mono {q r : Quad} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : q.a ≤ r.a) (hb : q.b ≤ r.b) (hc : q.c ≤ r.c) :
    q.val t ≤ r.val t := by
  have h : 0 ≤ 1-t := sub_nonneg.mpr ht'
  unfold val
  gcongr

lemma Quad.nonnegative {q : Quad} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : q.pass = true) : 0 ≤ q.val t := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at hp
  have he : zero.val t = 0 := by simp [zero,val]
  rw [← he]
  exact mono ht ht' hp.1.1 hp.1.2 hp.2

def protect (e l u : Edge) : Quad :=
  (e.times l).lower (e.times u)

lemma protect_le (e l u : Edge) {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : l.val t ≤ x) (hu : x ≤ u.val t) : (protect e l u).val t ≤ e.val t * x := by
  rcases le_total 0 (e.val t) with h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl h)
    rw [← Edge.times_val]
    exact Quad.mono ht ht' (min_le_left ..) (min_le_left ..) (min_le_left ..)
  refine le_trans ?_ (mul_le_mul_of_nonpos_left hu h)
  rw [← Edge.times_val]
  exact Quad.mono ht ht' (min_le_right ..) (min_le_right ..) (min_le_right ..)

def accumulate (f : ℕ → Quad) : List ℕ → Quad
  | [] => Quad.zero
  | a::L => (f a).join (accumulate f L)

lemma accum_val (f : ℕ → Quad) (L : List ℕ) (t : ℝ) :
    (accumulate f L).val t = (L.map fun i => (f i).val t).sum := by
  induction L with
  | nil => simp [accumulate,Quad.val,Quad.zero]
  | cons i L ih => simp only [accumulate,Quad.join_val,ih,List.map_cons,List.sum_cons]

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

/-- Linear functions before restricting the sum parameter to a shorter interval. -/
structure Term where
  c : ℤ
  d : ℤ

def Term.val (f : Term) (x : ℝ) := (f.c:ℝ)+f.d*x

def Term.atEdge (f : Term) (a b : ℤ) : Edge :=
  ⟨f.c*b+f.d*a,f.c*b+f.d*(a+1)⟩

lemma Term.at_val (f : Term) {a b : ℤ} {s t : ℝ} (hst : b*s = a+t) :
    (f.atEdge a b).val t = b * f.val s := by
  simp only [Term.atEdge, Edge.val, Term.val, Int.cast_add, Int.cast_mul, Int.cast_one]
  linear_combination -(f.d:ℝ) * hst

structure Constraint where
  const : Term
  weight : ℕ → Term
  lhs : ℕ → Term
  rhs : ℕ → Term
  units : ℤ

def Constraint.holds (F : Constraint) (s : ℝ) (T : Parts) (f : ℕ → ℕ) (x : ℕ → ℝ) : Prop :=
  0 ≤ F.const.val s + ∑ p ∈ T, (F.weight (f p)).val s * x p

def Constraint.allowed (F : Constraint) (s : ℝ) (T : Parts) (f : ℕ → ℕ) (x : ℕ → ℝ) : Prop :=
  (∑ p ∈ T, x p) = F.units + s ∧
    ∀ p ∈ T, (F.lhs (f p)).val s ≤ x p ∧ x p ≤ (F.rhs (f p)).val s

def Constraint.lift (F : Constraint) (a b : ℤ) (e : Edge) (i : ℕ) : Quad :=
  protect (((F.weight i).atEdge a b).diff e)
    ((F.lhs i).atEdge a b) ((F.rhs i).atEdge a b)

def Constraint.check (F : Constraint) (L : List ℕ) (a b : ℤ) (e : Edge) : Bool :=
  let c := (F.const.atEdge a b).times ⟨b,b⟩
  let d := e.times (Term.atEdge ⟨F.units,1⟩ a b)
  ((c.join d).join (accumulate (F.lift a b e) L)).pass

lemma Constraint.variable_bound {F : Constraint} {s t : ℝ} {T : Parts} {f : ℕ → ℕ} {x : ℕ → ℝ}
    {a b : ℤ} (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1) (hst : b*s = a+t)
    (hx : F.allowed s T f x) (e : Edge) :
    (accumulate (F.lift a b e) (key f T)).val t ≤
      (b:ℝ)^2 * (∑ p ∈ T, (F.weight (f p)).val s * x p) -
        e.val t * b * ((F.units:ℝ)+s) := by
  rw [accum_val,key_map,← hx.1,mul_sum,mul_sum,← sum_sub_distrib]
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  refine sum_le_sum fun p hp => ?_
  have hl := mul_le_mul_of_nonneg_left (hx.2 p hp).1 hb'.le
  have hu := mul_le_mul_of_nonneg_left (hx.2 p hp).2 hb'.le
  rw [← Term.at_val _ hst] at hl hu
  exact (protect_le _ _ _ ht ht' hl hu).trans (by
    rw [Edge.diff_val,Term.at_val _ hst]
    exact le_of_eq (by ring))

lemma Constraint.of_check {F : Constraint} {s t : ℝ} {T : Parts} {f : ℕ → ℕ} {x : ℕ → ℝ}
    {a b : ℤ} {e : Edge} (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1) (hst : b*s = a+t)
    (hx : F.allowed s T f x) (hp : F.check (key f T) a b e = true) : F.holds s T f x := by
  have h := Quad.nonnegative ht ht' hp
  rw [Quad.join_val,Quad.join_val,Edge.times_val,Edge.times_val,Term.at_val _ hst,
    Term.at_val _ hst] at h
  have hv : (⟨b,b⟩:Edge).val t = b := by unfold Edge.val; ring
  simp only [hv,Term.val,Int.cast_one,one_mul] at h
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  refine nonneg_of_mul_nonneg_right ?_ (sq_pos_of_pos hb')
  have hz := variable_bound hb ht ht' hst hx e
  rw [Term.val]
  linarith only [h,hz]

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

inductive Advice where
  | pair (v : ℕ)
  | cut (l r : Advice)

def Constraint.pick (F : Constraint) (L : List ℕ) (a b : ℤ) (i : ℕ) : ℤ :=
  let term := fun z => ((F.weight z).atEdge a b).lo
  if i < 7 then term (L[i]?.getD 0)
  else if i = 7 then 0 else
    let M := |(F.const.atEdge a b).lo| + (L.map (fun z => |term z|)).sum + 1
    if i = 8 then M else -M

def Constraint.certify (F : Constraint) (L : List ℕ) : Advice → ℤ → ℤ → Bool
  | .pair v, a, b =>
      F.check L a b ⟨F.pick L a b (Nat.mod v 10), F.pick L (a+1) b (v/10)⟩
  | .cut v w, a, b =>
      F.certify L v (2*a) (2*b) && F.certify L w (2*a+1) (2*b)

theorem Constraint.of_advice {F : Constraint} {T : Parts} {f : ℕ → ℕ} {x : ℕ → ℝ} {s : ℝ}
    (hx : F.allowed s T f x) {a b : ℤ} (hb : 0 < b)
    (hl : (a:ℝ) ≤ b*s) (hr : (b:ℝ)*s ≤ a+1)
    (w : Advice) (hw : F.certify (key f T) w a b = true) : F.holds s T f x := by
  induction w generalizing a b with
  | pair v =>
    rw [certify] at hw
    exact of_check hb (sub_nonneg.mpr hl) (show (b:ℝ)*s-a ≤ 1 by linarith only [hr])
      (by ring) hx hw
  | cut v w hv hw' =>
    rw [certify,Bool.and_eq_true] at hw
    rcases le_total (2*(b:ℝ)*s) (2*a+1:ℝ) with h|h
    · apply hv (show 0 < 2*b by omega) _ _ hw.1 <;> push_cast <;> linarith only [h,hl]
    apply hw' (show 0 < 2*b by omega) _ _ hw.2 <;> push_cast <;> linarith only [h,hr]

theorem Constraint.sound {F : Constraint} {T : Parts} {f : ℕ → ℕ} {x : ℕ → ℝ} {s : ℝ}
    (hx : F.allowed s T f x) (hs : 0 ≤ s) (hu : s ≤ 1)
    {w : Advice} (hw : F.certify (key f T) w 0 1 = true) : F.holds s T f x :=
  of_advice hx (by decide : (0:ℤ) < 1) (by simpa using hs) (by simpa using hu) w hw

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def index (z : ℕ) := z/2
def outerBit (z : ℕ) : Bool := HMod.hMod z 2 == 0
def tag (i : ℕ) (b : Bool) := if b then 2*i else 2*i+1

lemma index_tag (i : ℕ) (b : Bool) : index (tag i b) = i := by
  cases b <;> simp [index,tag]
  omega

lemma outerBit_tag (i : ℕ) (b : Bool) : outerBit (tag i b) = b := by
  cases b <;> simp [outerBit,tag]

lemma retag (z : ℕ) : tag (index z) (outerBit z) = z := by
  simp only [index,tag,outerBit,beq_iff_eq]
  split <;> omega

lemma key_tags {T : Parts} {f g : ℕ → ℕ} (hf : ∀ p ∈ T, index (g p) = f p) :
    (key g T).map index = key f T := by
  have hs : sorted ((key g T).map index) := by
    rw [sorted,List.pairwise_map]
    exact (key_sorted g T).imp (fun h => Nat.div_le_div_right h)
  refine (key_unique hs ?_).symm
  intro i
  have he : (↑((key g T).map index) : Multiset ℕ) = T.val.map f := by
    rw [← Multiset.map_coe, key, Multiset.sort_eq, Multiset.map_map]
    exact Multiset.map_congr rfl hf
  rw [← Multiset.coe_count,he,Multiset.count_map,card_def,filter_val]
  simp only [eq_comm]

def tagged (h d : ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | i :: L =>
    let S := tagged h d L
    if d+i < h then S.map (List.cons (tag i true))
    else if h < d+i then S.map (List.cons (tag i false))
    else S.map (List.cons (tag i true)) ++ S.map (List.cons (tag i false))

def Legal (h d z : ℕ) : Prop :=
  (d+index z < h → outerBit z = true) ∧ (h < d+index z → outerBit z = false)

lemma mem_tagged (h d : ℕ) (L : List ℕ) (hs : ∀ z ∈ L, Legal h d z) :
    L ∈ tagged h d (L.map index) := by
  induction L with
  | nil => simp [tagged]
  | cons z L ih =>
    obtain ⟨ha,hL⟩ := List.forall_mem_cons.mp hs
    have hm : z::L ∈ (tagged h d (L.map index)).map (List.cons (tag (index z) (outerBit z))) :=
      List.mem_map.mpr ⟨L,ih hL,by rw [retag]⟩
    rw [List.map_cons,tagged]
    split
    · rename_i hh
      rw [ha.1 hh] at hm
      exact hm
    split
    · rename_i hh
      rw [ha.2 hh] at hm
      exact hm
    rw [List.mem_append]
    cases he : outerBit z with
    | true => left; rwa [he] at hm
    | false => right; rwa [he] at hm

def leftEnd (h d i : ℕ) : Term :=
  if d+index i = h ∧ outerBit i = false then ⟨0,1⟩ else ⟨0,0⟩

def rightEnd (h d i : ℕ) : Term :=
  if d+index i = h ∧ outerBit i = true then ⟨0,1⟩ else ⟨1,0⟩

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

structure GridTemplate where
  n : ℕ
  d : ℕ
  k : ℕ
  m : ℕ
  data : Bool → Bank
  rad : ℕ
  extra : ℕ

def GridTemplate.get (C : GridTemplate) (outer : Bool) (L : List ℕ) :=
  if L.length ≤ C.m then C.data outer L else (⟨0,fun _ => 0⟩ : Plane)

def GridTemplate.rem (C : GridTemplate) (L : List ℕ) (z : ℕ) :=
  C.get (outerBit z) (L.erase (index z))

def GridTemplate.dist (C : GridTemplate) (L : List ℕ) : ℕ :=
  if C.k-1 ∈ L then C.extra else 1

def GridTemplate.t1 (C : GridTemplate) (h shift : ℕ) (A B : ℤ) : Term :=
  ⟨(((C.n:ℤ)-h)*C.rad-shift)*A-C.rad*C.d*B,-(C.rad:ℤ)*A⟩

def GridTemplate.mkTest (C : GridTemplate) (L Z : List ℕ) (h shift : ℕ) : Constraint :=
  let P := C.get true L
  let F := C.rem L
  let base := C.t1 h shift P.base (Z.map (fun z => (F z).base)).sum
  let w := fun z => C.t1 h shift (P.slope (index z))
    ((Z.map (fun i => (F i).slope (index z))).sum - (F z).slope (index z))
  ⟨base,w,leftEnd h C.d,rightEnd h C.d,(h:ℤ)-L.sum⟩

def Plane.apply (P : Plane) (T : Parts) (y : ℕ → ℕ) (x : ℕ → ℝ) :=
  (P.base:ℝ) + ∑ p ∈ T, (P.slope (y p):ℝ) * x p

def innerSum (P : ℕ → Plane) (T : Parts) (y : ℕ → ℕ) (x : ℕ → ℝ) :=
  ∑ p ∈ T, (P p).apply (T.erase p) y x

lemma inner_eq (P : ℕ → Plane) (T : Parts) (y : ℕ → ℕ) (x : ℕ → ℝ) :
    innerSum P T y x = (∑ p ∈ T, ((P p).base:ℝ)) +
      ∑ i ∈ T, ((∑ p ∈ T, ((P p).slope (y i):ℝ))- (P i).slope (y i)) * x i := by
  simp only [innerSum,Plane.apply,sum_add_distrib]
  congr 1
  have he : ∀ p ∈ T, (∑ i ∈ T.erase p, ((P p).slope (y i):ℝ) * x i) =
      (∑ i ∈ T, ((P p).slope (y i):ℝ)*x i) - ((P p).slope (y p):ℝ)*x p := by
    intro p hp
    rw [eq_sub_iff_add_eq]
    exact sum_erase_add _ _ hp
  rw [sum_congr rfl he,sum_sub_distrib,sum_comm]
  simp only [sub_mul,sum_sub_distrib,sum_mul]

lemma GridTemplate.t1_val (C : GridTemplate) (s : ℝ) (h shift : ℕ) (A B : ℤ) :
    (C.t1 h shift A B).val s =
      ((C.rad:ℝ)*(C.n-h-s)-shift)*A-C.rad*C.d*B := by
  simp only [Term.val,t1,Int.cast_sub,Int.cast_mul,Int.cast_neg, Int.cast_natCast]
  ring

def GridTemplate.condition (C : GridTemplate) (L : List ℕ) (T : Parts)
    (f : ℕ → ℕ) (x : ℕ → ℝ) (v : ℝ) :=
  0 ≤ v * (C.get true L).apply T (fun p => index (f p)) x -
    C.d * innerSum (fun p => C.rem L (f p)) T (fun p => index (f p)) x

lemma GridTemplate.of_holds {C : GridTemplate} {L : List ℕ} {T : Parts} {f : ℕ → ℕ} {x : ℕ → ℝ}
    {s : ℝ} {h shift : ℕ} (hr : 0 < C.rad)
    (ha : (C.mkTest L (key f T) h shift).holds s T f x) :
    C.condition L T f x (C.n-h-s-(shift:ℝ)/C.rad) := by
  have hb : 0 < (C.rad:ℝ) := by exact_mod_cast hr
  simp only [Constraint.holds,mkTest,t1_val,key_map,Int.cast_sub,Int.cast_sum] at ha
  unfold condition
  rw [inner_eq,Plane.apply]
  refine nonneg_of_mul_nonneg_right ?_ hb
  refine ha.trans_eq ?_
  have sum_affine (a b : ℝ) (u v : ℕ → ℝ) :
      (∑ p ∈ T, (a*u p-b*v p)*x p) =
        a*(∑ p ∈ T, u p*x p) - b*(∑ p ∈ T, v p*x p) := by
    simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  rw [sum_affine]
  field_simp
  ring

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def every (k : ℕ) : ℕ → ℕ → ℕ → (List ℕ → Bool) → Bool
  | 0, _, _, f => f []
  | m+1, h, a, f => f [] && (List.range' a (min k (h+1)-a)).all (fun j =>
      every k m (h-j) j (fun L => f (j::L)))

lemma every_sound {k m h a : ℕ} {f : List ℕ → Bool}
    (he : every k m h a f = true) {L : List ℕ} (hl : L ∈ cells k m h a) : f L = true := by
  induction m generalizing h a f L with
  | zero =>
    simp only [cells,List.mem_singleton] at hl
    rwa [hl]
  | succ m ih =>
    rw [every,Bool.and_eq_true,List.all_eq_true] at he
    rw [cells,List.mem_cons,List.mem_flatMap] at hl
    rcases hl with rfl | ⟨j,hj,hL⟩
    · exact he.1
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hL
    exact ih (he.2 j hj) hB

abbrev Guide := List ℕ → List ℕ → ℕ → Bool → Advice

def GridTemplate.inspectZ (C : GridTemplate) (W : Guide) (L : List ℕ) (h : ℕ) (Z : List ℕ) : Bool :=
  if Z.Pairwise (· ≤ ·) then
    (C.mkTest L Z h 0).certify Z (W L Z h false) 0 1 &&
    (C.mkTest L Z h (C.dist L)).certify Z (W L Z h true) 0 1
  else true

def GridTemplate.inspect (C : GridTemplate) (W : Guide) (L : List ℕ) : Bool :=
  let a := max C.d L.sum
  let b := min C.n (L.sum+L.length)
  (List.range' a (b-a)).all fun h => (tagged h C.d L).all (C.inspectZ W L h)

def GridTemplate.accept (C : GridTemplate) (W : Guide) : Bool :=
  every C.k (C.m+1) (C.n-1) 0 (C.inspect W)

lemma GridTemplate.of_accept {C : GridTemplate} {W : Guide} (hwa : C.accept W = true)
    {L : List ℕ} {h : ℕ} {s : ℝ} {T : Parts} {f : ℕ → ℕ} {x : ℕ → ℝ}
    (hr : 0 < C.rad)
    (hc : L ∈ cells C.k (C.m+1) (C.n-1) 0)
    (hd : C.d ≤ h) (hl : L.sum ≤ h) (hn : h < C.n) (hu : h < L.sum+L.length)
    (hk : (key f T).map index = L) (hz : ∀ p ∈ T, Legal h C.d (f p))
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : (∑ p ∈ T, x p) = (h:ℝ)-L.sum+s)
    (hb : ∀ p ∈ T, (leftEnd h C.d (f p)).val s ≤ x p ∧ x p ≤ (rightEnd h C.d (f p)).val s)
    {v : ℝ} (hv : C.n-h-s-(C.dist L:ℝ)/C.rad ≤ v) (hv' : v ≤ C.n-h-s) :
    C.condition L T f x v := by
  have ha := every_sound hwa hc
  simp only [inspect,List.all_eq_true] at ha
  have hm : h ∈ List.range' (max C.d L.sum) (min C.n (L.sum+L.length) - max C.d L.sum) :=
    List.mem_range'.mpr ⟨h-max C.d L.sum,by omega,by omega⟩
  have ht : key f T ∈ tagged h C.d L := by
    rw [← hk]
    refine mem_tagged _ _ _ fun z hZ => ?_
    obtain ⟨p,hp,rfl⟩ := (key_mem f T z).mp hZ
    exact hz p hp
  specialize ha h hm _ ht
  rw [inspectZ,ite_eq_left (show (key f T).Pairwise (· ≤ ·) from key_sorted f T), Bool.and_eq_true] at ha
  have hallow (i : ℕ) : (C.mkTest L (key f T) h i).allowed s T f x := by
    exact ⟨by simpa only [mkTest,Int.cast_sub,Int.cast_natCast] using hx, hb⟩
  have h1 := GridTemplate.of_holds hr (Constraint.sound (hallow 0) hs hs' ha.1)
  have h2 := GridTemplate.of_holds hr (Constraint.sound (hallow (C.dist L)) hs hs' ha.2)
  simp only [Nat.cast_zero,zero_div,sub_zero] at h1
  unfold condition at h1 h2 ⊢
  rcases le_total 0 ((C.get true L).apply T (fun p => index (f p)) x) with hp|hp
  · exact h2.trans (sub_le_sub (mul_le_mul_of_nonneg_right hv hp) le_rfl)
  exact h1.trans (sub_le_sub (mul_le_mul_of_nonpos_right hv' hp) le_rfl)

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def bin (k : ℕ) (x : ℝ) := min (k-1) ⌊x⌋₊

def edge (k : ℕ) (x : ℝ) := min (k:ℝ) x

def residue (k : ℕ) (x : ℝ) := edge k x - bin k x

lemma bin_lt {k : ℕ} (hk : 0 < k) (x : ℝ) : bin k x < k :=
  lt_of_le_of_lt (min_le_left ..) (by omega)

lemma bin_of_lt {k : ℕ} {x : ℝ} (h0 : 0 ≤ x) (hx : x < k) : bin k x = ⌊x⌋₊ := by
  have hb : ⌊x⌋₊ < k := (Nat.floor_lt h0).mpr hx
  exact min_eq_right (by omega)

lemma bin_of_ge {k : ℕ} {x : ℝ} (hx : k ≤ x) : bin k x = k-1 :=
  min_eq_left ((Nat.sub_le _ _).trans (Nat.le_floor hx))

lemma residue_bounds {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ residue k x ∧ residue k x ≤ 1 := by
  unfold residue edge
  rcases lt_or_ge x (k:ℝ) with h|h
  · rw [min_eq_right h.le, bin_of_lt hx h]
    exact ⟨sub_nonneg.mpr (Nat.floor_le hx), by linarith only [Nat.lt_floor_add_one x]⟩
  rw [min_eq_left h, bin_of_ge h, Nat.cast_sub hk,Nat.cast_one]
  constructor <;> linarith

def clipped (k : ℕ) (z : ℕ → ℝ) (T : Parts) := ∑ p ∈ T, edge k (z p)

def loc (k : ℕ) (z : ℕ → ℝ) := fun p => bin k (z p)
def rel (k : ℕ) (z : ℕ → ℝ) := fun p => residue k (z p)

lemma key_sum (f : ℕ → ℕ) (T : Parts) : (key f T).sum = ∑ p ∈ T, f p := by
  simpa only [List.map_id,id] using key_map f T id

lemma residues_sum (k : ℕ) (z : ℕ → ℝ) (T : Parts) :
    (∑ p ∈ T, rel k z p) = clipped k z T - (key (loc k z) T).sum := by
  simp only [key_sum,rel,loc,residue,clipped,sum_sub_distrib,Nat.cast_sum]

lemma clipped_bounds {k : ℕ} (hk : 0 < k) {z : ℕ → ℝ} {T : Parts} (hz : ∀ p ∈ T, 0 ≤ z p) :
    ((key (loc k z) T).sum:ℝ) ≤ clipped k z T ∧
    clipped k z T ≤ ((key (loc k z) T).sum:ℝ) + T.card := by
  have h1 : 0 ≤ ∑ p ∈ T, rel k z p :=
    sum_nonneg fun p hp => (residue_bounds hk (hz p hp)).1
  have h2 : ∑ p ∈ T, rel k z p ≤ ∑ _ ∈ T, (1:ℝ) :=
    sum_le_sum fun p hp => (residue_bounds hk (hz p hp)).2
  simp only [residues_sum,sum_const,nsmul_eq_mul,mul_one] at h1 h2
  constructor <;> linarith only [h1,h2]

lemma clipped_le (k : ℕ) (z : ℕ → ℝ) (T : Parts) :
    clipped k z T ≤ ∑ p ∈ T, z p := sum_le_sum fun _ _ => min_le_right ..

lemma clipped_over {d k : ℕ} (hd : d < k) {z : ℕ → ℝ} {T : Parts} (hz : ∀ p ∈ T, 0 ≤ z p) :
    (d:ℝ) < clipped k z T ↔ (d:ℝ) < ∑ p ∈ T, z p := by
  refine ⟨fun h => h.trans_le (clipped_le ..), ?_⟩
  intro h
  by_cases hb : ∀ p ∈ T, z p ≤ (k:ℝ)
  · rwa [clipped,sum_congr rfl (show ∀ p ∈ T, edge k (z p) = z p from
      fun p hp => min_eq_right (hb p hp))]
  push Not at hb
  obtain ⟨p,hp,hp'⟩ := hb
  have h1 := single_le_sum (f := fun i => edge k (z i))
    (fun i hi => le_min (by positivity) (hz i hi)) hp
  rw [edge,min_eq_left hp'.le] at h1
  exact (show (d:ℝ) < k by exact_mod_cast hd).trans_le h1

lemma clipped_loss {k n : ℕ} {z : ℕ → ℝ} {T : Parts}
    (hz : ∀ p ∈ T, 0 ≤ z p) (ht : ∑ p ∈ T, z p < n) (hn : n ≤ 2*k)
    {v : ℝ} (hv : 0 ≤ v) (hu : ∀ p ∈ T, z p ≤ (k:ℝ) + v) :
    (∑ p ∈ T, z p) ≤ clipped k z T +
      (if k-1 ∈ key (loc k z) T then v else 0) := by
  by_cases hb : ∀ p ∈ T, z p ≤ (k:ℝ)
  · have he : clipped k z T = ∑ p ∈ T, z p :=
      sum_congr rfl fun p hp => min_eq_right (hb p hp)
    rw [he]; split <;> linarith only [hv]
  push Not at hb
  obtain ⟨p,hp,hp'⟩ := hb
  have hm : k-1 ∈ key (loc k z) T := (key_mem ..).mpr ⟨p,hp,bin_of_ge hp'.le⟩
  have hnk : (n:ℝ) ≤ 2*k := by exact_mod_cast hn
  have ha : (∑ i ∈ T.erase p, z i) ≤ k := by linarith only [sum_erase_add _ z hp,hp',ht,hnk]
  have he : (∑ i ∈ T.erase p, edge k (z i)) = ∑ i ∈ T.erase p, z i := by
    exact sum_congr rfl fun i hi => min_eq_right ((single_le_sum
      (fun j hj => hz j (mem_of_mem_erase hj)) hi).trans ha)
  rw [ite_eq_left hm,clipped,← sum_erase_add _ z hp,
    ← sum_erase_add _ (fun i => edge k (z i)) hp, he, edge,min_eq_left hp'.le]
  linarith only [hu p hp]

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

lemma sector {a b d n : ℕ} {c : ℝ} (hab : a < b)
    (ha : (a:ℝ) ≤ c) (hb : c ≤ (b:ℝ)) (hd : (d:ℝ) < c) (hn : c < (n:ℝ)) :
    ∃ (h : ℕ) (s : ℝ), d ≤ h ∧ a ≤ h ∧ h < n ∧ h < b ∧ 0 ≤ s ∧ s ≤ 1 ∧
      c = h + s ∧ (s = 0 → c = (a:ℝ)) := by
  rcases ha.eq_or_lt with he|hl
  · subst c
    exact ⟨a,0,(show d < a by exact_mod_cast hd).le,le_rfl,by exact_mod_cast hn,
      hab,le_rfl,zero_le_one,(add_zero _).symm,fun _ => rfl⟩
  have hc : 0 ≤ c := le_trans (by positivity) ha
  have hc' := Nat.le_ceil c
  have hg : d < ⌈c⌉₊ := by exact_mod_cast hd.trans_le hc'
  have hi : a < ⌈c⌉₊ := by exact_mod_cast hl.trans_le hc'
  have hj : ⌈c⌉₊ ≤ n := Nat.ceil_le.mpr hn.le
  have hk : ⌈c⌉₊ ≤ b := Nat.ceil_le.mpr hb
  have hr : (↑(⌈c⌉₊-1):ℝ) < c := by
    rw [Nat.cast_sub (by omega : 1 ≤ ⌈c⌉₊),Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hc]
  have hr' : c ≤ (↑(⌈c⌉₊-1):ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ⌈c⌉₊),Nat.cast_one]
    linarith only [hc']
  exact ⟨⌈c⌉₊-1,c-↑(⌈c⌉₊-1),by omega,by omega,by omega,by omega,
    (sub_pos.mpr hr).le,by linarith only [hr'],by ring,
    fun h => ((sub_pos.mpr hr).ne' h).elim⟩

lemma edge_slice {s y : ℝ} {h i d : ℕ} (hy : 0 ≤ y) (hu : y ≤ 1) (he : s = 0 → y = 0)
    (hs : 0 ≤ s) (ht : s ≤ 1) {b : Bool}
    (hb : b = true ↔ (d:ℝ) + i + y < h + s) :
    Legal h d (tag i b) ∧ (leftEnd h d (tag i b)).val s ≤ y ∧ y ≤ (rightEnd h d (tag i b)).val s := by
  have ha : (d+i < h → b = true) ∧ (h < d+i → b = false) := by
    constructor
    · intro hi
      have hh : (d:ℝ)+i+1 ≤ h := by exact_mod_cast hi
      apply hb.mpr
      rcases hs.eq_or_lt with hz|hz
      · linarith only [hz,he hz.symm,hh]
      linarith only [hz,hh,hu]
    intro hi
    have hh : (h:ℝ)+1 ≤ d+i := by exact_mod_cast hi
    exact Bool.eq_false_iff.mpr fun h1 => by linarith only [hb.mp h1,hh,hy,ht]
  simp only [Legal,index_tag,outerBit_tag,leftEnd,rightEnd]
  refine ⟨ha,?_,?_⟩
  · split
    · rename_i hi
      have h1 : (d:ℝ)+i = h := by exact_mod_cast hi.1
      have h2 := not_lt.mp (mt hb.mpr (by simp [hi.2]))
      simp only [Term.val,Int.cast_zero,Int.cast_one,one_mul,zero_add]
      linarith only [h1,h2]
    simpa [Term.val] using hy
  split
  · rename_i hi
    have h1 : (d:ℝ)+i = h := by exact_mod_cast hi.1
    simp only [Term.val,Int.cast_zero,Int.cast_one,one_mul,zero_add]
    linarith only [h1,hb.mp hi.2]
  simpa [Term.val] using hu

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def side (d : ℕ) (z : ℕ → ℝ) (T : Parts) : Bool := decide ((d:ℝ) < ∑ p ∈ T, z p)
def code (d k : ℕ) (z : ℕ → ℝ) (T : Parts) (p : ℕ) := tag (loc k z p) (side d z (T.erase p))

lemma code_index (d k : ℕ) (z : ℕ → ℝ) (T : Parts) :
    (fun p => index (code d k z T p)) = loc k z := funext fun _ => index_tag ..

lemma code_valid {d k : ℕ} (hd : d < k) {z : ℕ → ℝ} {T : Parts} (hz : ∀ p ∈ T, 0 ≤ z p)
    {h : ℕ} {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (hc : clipped k z T = (h:ℝ)+s)
    (he : s = 0 → clipped k z T = ((key (loc k z) T).sum:ℝ)) {p : ℕ} (hp : p ∈ T) :
    Legal h d (code d k z T p) ∧
    (leftEnd h d (code d k z T p)).val s ≤ rel k z p ∧
    rel k z p ≤ (rightEnd h d (code d k z T p)).val s := by
  have hk := Nat.zero_lt_of_lt hd
  obtain ⟨hy,hu⟩ := residue_bounds hk (hz p hp)
  have h1 (h0 : s = 0) : rel k z p = 0 := by
    have hh : rel k z p ≤ ∑ i ∈ T, rel k z i :=
      single_le_sum (fun i hi => (residue_bounds hk (hz i hi)).1) hp
    rw [residues_sum, he h0, sub_self] at hh
    exact hh.antisymm hy
  apply edge_slice hy hu h1 hs ht
  have hs' : clipped k z (T.erase p) + edge k (z p) = clipped k z T :=
    sum_erase_add _ _ hp
  rw [side,decide_eq_true_eq,← clipped_over hd (fun i hi => hz i (mem_of_mem_erase hi))]
  unfold loc residue
  constructor <;> intro hv <;> linarith only [hv,hc,hs']

def GridTemplate.paint (C : GridTemplate) (z : ℕ → ℝ) (T : Parts) :=
  (C.get (side C.d z T) (key (loc C.k z) T)).apply T (loc C.k z) (rel C.k z)

lemma GridTemplate.paint_over (C : GridTemplate) {z : ℕ → ℝ} {T : Parts}
    (hd : (C.d:ℝ) < ∑ p ∈ T, z p) :
    C.paint z T = (C.get true (key (loc C.k z) T)).apply T (loc C.k z) (rel C.k z) := by
  simp only [paint,side,decide_eq_true hd]

lemma GridTemplate.paint_erase (C : GridTemplate) {z : ℕ → ℝ} {T : Parts} {p : ℕ} (hp : p ∈ T) :
    C.paint z (T.erase p) =
      (C.rem (key (loc C.k z) T) (code C.d C.k z T p)).apply (T.erase p) (loc C.k z) (rel C.k z) := by
  rw [paint,key_erase _ hp]
  simp only [rem,code,index_tag,outerBit_tag]

lemma GridTemplate.paint_zero (C : GridTemplate) {z : ℕ → ℝ} {T : Parts} (h : C.m < T.card) : C.paint z T = 0 := by
  simp [paint,get,key_length,h.not_ge,Plane.apply]

lemma GridTemplate.paint_condition {C : GridTemplate} {z : ℕ → ℝ} {T : Parts}
    (hd : (C.d:ℝ) < ∑ p ∈ T, z p) {v : ℝ}
    (hc : C.condition (key (loc C.k z) T) T (code C.d C.k z T) (rel C.k z) v) :
    0 ≤ v * C.paint z T - C.d * ∑ p ∈ T, C.paint z (T.erase p) := by
  rw [paint_over C hd, sum_congr rfl (fun p hp => C.paint_erase hp)]
  rwa [condition, code_index, innerSum] at hc

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

structure GridTemplate.FitsGrid (C : GridTemplate) : Prop where
  unit : 0 < C.d
  beyond : C.d < C.k
  limit : C.n ≤ 2*C.k
  pos : 0 < C.rad
  more : 1 ≤ C.extra

def GridTemplate.tail (C : GridTemplate) := ((C.extra:ℝ)-1)/C.rad

lemma GridTemplate.paid_over {C : GridTemplate} {W : Guide} (hc : C.FitsGrid) (hw : C.accept W = true)
    {z : ℕ → ℝ} {T : Parts} (hz : ∀ p ∈ T, 0 ≤ z p)
    (hk : ∀ p ∈ T, z p ≤ C.k + C.tail)
    (hd : (C.d:ℝ) < ∑ p ∈ T, z p) (hn : ∑ p ∈ T, z p < (C.n:ℝ))
    {M : ℝ} (hl : (C.n:ℝ)-1/C.rad ≤ M) (hu : M ≤ C.n) :
    0 ≤ (M-∑ p ∈ T, z p) * C.paint z T - C.d * ∑ p ∈ T, C.paint z (T.erase p) := by
  by_cases hm : T.card ≤ C.m+1
  case neg =>
    have he : ∀ p ∈ T, C.paint z (T.erase p) = 0 :=
      fun p hp => C.paint_zero (by rw [card_erase_of_mem hp]; omega)
    rw [C.paint_zero (by omega : C.m < T.card),sum_congr rfl he]
    simp
  let L := key (loc C.k z) T
  have hc' := (clipped_over hc.beyond hz).mpr hd
  have hn' := (clipped_le C.k z T).trans_lt hn
  have hk' : 0 < C.k := hc.unit.trans hc.beyond
  obtain ⟨ha,hb⟩ := clipped_bounds hk' hz
  have hcard : L.length = T.card := key_length ..
  have hpos : 0 < L.length := by
    by_contra! hf
    have ht : T = ∅ := card_eq_zero.mp (by omega)
    simp [ht,clipped] at hc'
    exact (Nat.cast_nonneg C.d).not_gt hc'
  have hb' : clipped C.k z T ≤ (↑(L.sum + L.length) : ℝ) := by
    rw [Nat.cast_add,hcard]; exact hb
  obtain ⟨h,s,hd',ha',hn'',hb'',hs,ht,he,he'⟩ :=
    sector (Nat.lt_add_of_pos_right hpos) ha hb' hc' hn'
  have hL : L ∈ cells C.k (C.m+1) (C.n-1) 0 := by
    change L.sum ≤ h at ha'
    refine in_cells (key_sorted ..) (by omega) (by omega) ?_
    intro i hi
    obtain ⟨p,_,rfl⟩ := (key_mem ..).mp hi
    exact bin_lt hk' _
  have hh (p : ℕ) (hp : p ∈ T) := code_valid hc.beyond hz hs ht he he' hp
  apply GridTemplate.paint_condition hd
  apply GridTemplate.of_accept hw hc.pos hL hd' ha' hn'' hb''
    (key_tags (fun _ _ => index_tag ..)) (fun p hp => (hh p hp).1) hs ht _
    (fun p hp => (hh p hp).2)
  · have htail : 0 ≤ C.tail :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hc.more)) (by positivity)
    have heq : ((C.dist L:ℝ)/C.rad) =
        1/(C.rad:ℝ) + (if C.k-1 ∈ L then C.tail else 0) := by
      unfold dist tail
      split <;> push_cast <;> ring
    have hloss := clipped_loss hz hn hc.limit htail hk
    rw [heq]
    unfold L
    linarith only [hloss,hl,he]
  · linarith only [clipped_le C.k z T, hu, he]
  rw [residues_sum,he]
  ring

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def normalized (u : UnitLen) (x : ℕ → ℝ) := fun p => x p / u.val

def GridTemplate.quoteAt (C : GridTemplate) (u : UnitLen) : Price :=
  fun x T => C.paint (normalized u x) T / level^T.card

lemma unit_mul (d : ℕ) (hd : 0 < d) : (unitAt d hd).val*d = level :=
  div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)

lemma normalized_sum (u : UnitLen) (x : ℕ → ℝ) (T : Parts) :
    ∑ p ∈ T, normalized u x p = (∑ p ∈ T, x p)/u.val :=
  (sum_div ..).symm

lemma GridTemplate.quote_short {C : GridTemplate} (hc : C.FitsGrid)
    (x : ℕ → ℝ) (T : Parts) (hx : ∀ p ∈ T, 0 ≤ x p) (hs : ∑ p ∈ T, x p ≤ level) :
    C.quoteAt (unitAt C.d hc.unit) x T =
      eval x (root C.d C.m hc.unit (C.data false)) T := by
  let u := unitAt C.d hc.unit
  let z := normalized u x
  rw [root_eval _ _ _ _ hx hs]
  change C.paint z T / level^T.card = _
  split
  case isFalse hm => rw [C.paint_zero (lt_of_not_ge hm), zero_div]
  rename_i hm
  have ht : ∑ i ∈ T, z i ≤ (C.d:ℝ) := by
    rw [normalized_sum,div_le_iff₀ u.pos,mul_comm,unit_mul]
    exact hs
  have hz (p : ℕ) (hp : p ∈ T) : 0 ≤ z p := div_nonneg (hx p hp) u.pos.le
  have hk (p : ℕ) (hp : p ∈ T) : z p < (C.k:ℝ) :=
    ((single_le_sum hz hp).trans ht).trans_lt (by exact_mod_cast hc.beyond)
  have hi (p : ℕ) (hp : p ∈ T) : loc C.k z p = label u (x p) :=
    bin_of_lt (hz p hp) (hk p hp)
  have he : key (loc C.k z) T = key (fun p => label u (x p)) T := by
    unfold key
    rw [Multiset.map_congr (f := loc C.k z) (g := fun p => label u (x p)) (rfl : T.val = T.val) hi]
  rw [paint,get,side,decide_eq_false ht.not_gt,key_length,ite_eq_left hm,he]
  simp only [Plane.apply, bankValue, Plane.atParts, affine, delta]
  congr 2
  exact sum_congr rfl fun p hp => by
    rw [rel,residue,edge,min_eq_right (hk p hp).le,hi p hp,bin_of_lt (hz p hp) (hk p hp)]
    rfl

lemma GridTemplate.quote_balance (C : GridTemplate) (u : UnitLen) (hu : u.val*C.d = level)
    (x : ℕ → ℝ) (T : Parts) (M : ℝ) :
    balance x M (C.quoteAt u) T = u.val/level^T.card *
      ((M/u.val-∑ p ∈ T, normalized u x p)* C.paint (normalized u x) T -
        C.d * ∑ p ∈ T, C.paint (normalized u x) (T.erase p)) := by
  have hl : 0 < level := by unfold level; norm_num
  have hv := u.pos
  have he (p : ℕ) (hp : p ∈ T) : C.quoteAt u x (T.erase p) =
      u.val/level^T.card * C.d * C.paint (normalized u x) (T.erase p) := by
    have hf := card_erase_add_one hp
    rw [quoteAt,← hf,pow_succ]
    field_simp
    rw [mul_assoc,hu]
  rw [balance,sum_congr rfl he,← mul_sum,quoteAt, normalized_sum]
  field_simp

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

lemma GridTemplate.result {C : GridTemplate} {W : Guide} (hc : C.FitsGrid)
    (hp : 0 < reward C.d C.m (C.data false)) (hw : C.accept W = true)
    {N K ε : ℝ} (hN : 7/4 < N) (hN' : N < 9/5) (he : 0 < ε)
    (hl : (unitAt C.d hc.unit).val * ((C.n:ℝ)-1/C.rad) ≤ N-ε)
    (hu : N < (unitAt C.d hc.unit).val * C.n)
    (hk : K ≤ (unitAt C.d hc.unit).val * (C.k+C.tail)) :
    Extension N K ε (root C.d C.m hc.unit (C.data false))
      (C.quoteAt (unitAt C.d hc.unit)) := by
  refine ⟨hN,hN',he,root_gain _ _ _ _ hp, C.quote_short hc, ?_⟩
  intro x T hx hs ht
  let u := unitAt C.d hc.unit
  have hz (p : ℕ) (h : p ∈ T) : 0 ≤ normalized u x p := div_nonneg (hx p h).1 u.pos.le
  have hu' (p : ℕ) (h : p ∈ T) : normalized u x p ≤ C.k+C.tail := by
    rw [normalized,div_le_iff₀ u.pos,mul_comm]
    exact (hx p h).2.trans hk
  have hh : (C.d:ℝ) < ∑ i ∈ T, normalized u x i := by
    rw [normalized_sum,lt_div_iff₀ u.pos,mul_comm,unit_mul]
    exact hs
  have hn : ∑ i ∈ T, normalized u x i < (C.n:ℝ) := by
    rw [normalized_sum,div_lt_iff₀ u.pos,mul_comm]
    exact ht.trans_lt hu
  have good (M : ℝ) (h : N-ε ≤ M) (h' : M ≤ N) : 0 ≤ balance x M (C.quoteAt u) T := by
    have ha : (C.n:ℝ)-1/C.rad ≤ M/u.val := by
      rw [le_div_iff₀ u.pos,mul_comm]
      exact hl.trans h
    have hb : M/u.val ≤ (C.n:ℝ) := by
      rw [div_le_iff₀ u.pos,mul_comm]
      exact h'.trans hu.le
    rw [C.quote_balance u (unit_mul ..)]
    exact mul_nonneg (div_nonneg u.pos.le (pow_nonneg (by unfold level; norm_num) _))
      (GridTemplate.paid_over hc hw hz hu' hh hn ha hb)
  exact ⟨good _ (sub_le_self _ he.le) le_rfl,good _ le_rfl (sub_le_self _ he.le)⟩

theorem GridTemplate.record {C : GridTemplate} {W : Guide} (hc : C.FitsGrid)
    (hp : 0 < reward C.d C.m (C.data false)) (hw : C.accept W = true)
    {N K ε : ℝ} (hN : 7/4 < N) (hN' : N < 9/5) (he : 0 < ε)
    (hl : (level / C.d) * ((C.n:ℝ)-1/C.rad) ≤ N-ε)
    (hu : N < (level / C.d) * C.n)
    (hk : K ≤ (level / C.d) * (C.k+C.tail))
    {a b : ℕ} (h1 : 1 < K) (hb : 0 < b) (hab : (a:ℝ)/b < K) : Shared.Common a b :=
  (C.result hc hp hw hN hN' he hl hu hk).common h1 hb hab

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

lemma clipped_exact {k : ℕ} {z : ℕ → ℝ} {T : Parts} (h : ∀ p ∈ T, z p ≤ k) :
    clipped k z T = ∑ p ∈ T, z p :=
  sum_congr rfl fun p hp => min_eq_right (h p hp)

lemma code_closed {d k : ℕ} (hk : 0 < k) {z : ℕ → ℝ} {T : Parts} (hz : ∀ p ∈ T, 0 ≤ z p)
    (ha : ∀ p ∈ T, z p ≤ k) {h : ℕ} {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (hc : clipped k z T = (h:ℝ)+s)
    (he : s = 0 → clipped k z T = ((key (loc k z) T).sum:ℝ)) {p : ℕ} (hp : p ∈ T) :
    Legal h d (code d k z T p) ∧
    (leftEnd h d (code d k z T p)).val s ≤ rel k z p ∧
    rel k z p ≤ (rightEnd h d (code d k z T p)).val s := by
  obtain ⟨hy,hu⟩ := residue_bounds hk (hz p hp)
  have h1 (h0 : s = 0) : rel k z p = 0 := by
    have hh : rel k z p ≤ ∑ i ∈ T, rel k z i :=
      single_le_sum (fun i hi => (residue_bounds hk (hz i hi)).1) hp
    rw [residues_sum, he h0, sub_self] at hh
    exact hh.antisymm hy
  apply edge_slice hy hu h1 hs ht
  have hs' : clipped k z (T.erase p) + edge k (z p) = clipped k z T :=
    sum_erase_add _ _ hp
  rw [clipped_exact (k := k) (fun i hi => ha i (mem_of_mem_erase hi))] at hs'
  rw [side,decide_eq_true_eq]
  unfold loc residue
  constructor <;> intro hv <;> linarith only [hv,hc,hs']

structure GridTemplate.Closed (C : GridTemplate) : Prop where
  unit : 0 < C.d
  stop : C.d = C.k
  limit : C.n ≤ 2*C.k
  pos : 0 < C.rad
  more : C.extra = 1

lemma GridTemplate.paid_closed {C : GridTemplate} {W : Guide} (hc : C.Closed) (hw : C.accept W = true)
    {z : ℕ → ℝ} {T : Parts} (hz : ∀ p ∈ T, 0 ≤ z p)
    (hk : ∀ p ∈ T, z p ≤ C.k)
    (hd : (C.d:ℝ) < ∑ p ∈ T, z p) (hn : ∑ p ∈ T, z p < (C.n:ℝ))
    {M : ℝ} (hl : (C.n:ℝ)-1/C.rad ≤ M) (hu : M ≤ C.n) :
    0 ≤ (M-∑ p ∈ T, z p) * C.paint z T - C.d * ∑ p ∈ T, C.paint z (T.erase p) := by
  by_cases hm : T.card ≤ C.m+1
  case neg =>
    have he : ∀ p ∈ T, C.paint z (T.erase p) = 0 :=
      fun p hp => C.paint_zero (by rw [card_erase_of_mem hp]; omega)
    rw [C.paint_zero (by omega : C.m < T.card),sum_congr rfl he]
    simp
  let L := key (loc C.k z) T
  have hc' := hd
  rw [← clipped_exact hk] at hc'
  have hn' := (clipped_le C.k z T).trans_lt hn
  have hk' : 0 < C.k := hc.stop ▸ hc.unit
  obtain ⟨ha,hb⟩ := clipped_bounds hk' hz
  have hcard : L.length = T.card := key_length ..
  have hpos : 0 < L.length := by
    by_contra! hf
    have ht : T = ∅ := card_eq_zero.mp (by omega)
    simp [ht,clipped] at hc'
    exact (Nat.cast_nonneg C.d).not_gt hc'
  have hb' : clipped C.k z T ≤ (↑(L.sum + L.length) : ℝ) := by
    rw [Nat.cast_add,hcard]; exact hb
  obtain ⟨h,s,hd',ha',hn'',hb'',hs,ht,he,he'⟩ :=
    sector (Nat.lt_add_of_pos_right hpos) ha hb' hc' hn'
  have hL : L ∈ cells C.k (C.m+1) (C.n-1) 0 := by
    change L.sum ≤ h at ha'
    refine in_cells (key_sorted ..) (by omega) (by omega) ?_
    intro i hi
    obtain ⟨p,_,rfl⟩ := (key_mem ..).mp hi
    exact bin_lt hk' _
  have hh (p : ℕ) (hp : p ∈ T) := code_closed (d := C.d) hk' hz hk hs ht he he' hp
  apply GridTemplate.paint_condition hd
  apply GridTemplate.of_accept hw hc.pos hL hd' ha' hn'' hb''
    (key_tags (fun _ _ => index_tag ..)) (fun p hp => (hh p hp).1) hs ht _
    (fun p hp => (hh p hp).2)
  · have htail : 0 ≤ C.tail :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hc.more.ge)) (by positivity)
    have heq : ((C.dist L:ℝ)/C.rad) =
        1/(C.rad:ℝ) + (if C.k-1 ∈ L then C.tail else 0) := by
      unfold dist tail
      split <;> push_cast <;> ring
    have hloss := clipped_exact hk
    have ht0 : C.tail = 0 := by simp [tail,hc.more]
    rw [heq]
    unfold L
    rw [ht0];simp only [ite_self,add_zero]
    linarith only [hloss,hl,he]
  · linarith only [clipped_le C.k z T, hu, he]
  rw [residues_sum,he]
  ring

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

lemma key_mono {a : ℕ → ℕ} (ha : Monotone a) (f : ℕ → ℕ) (T : Parts) :
    key (fun p => a (f p)) T = (key f T).map a := by
  have hp : (key (fun p => a (f p)) T).Perm ((key f T).map a) := by
    apply Multiset.coe_eq_coe.mp
    rw [key,Multiset.sort_eq,← Multiset.map_coe,key,Multiset.sort_eq,Multiset.map_map]; rfl
  apply hp.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (key_sorted ..)
  exact List.pairwise_map.mpr ((key_sorted f T).imp (fun h => ha h))

def clamp (k : ℕ) (P : Bank) (L : List ℕ) : Plane :=
  let c := min (k-1)
  let F := P (L.map c)
  let b := fun j => F.slope (c j)
  ⟨F.base + (L.map (fun j => b j * ((j:ℤ)-c j))).sum, b⟩

lemma clamp_value (u : UnitLen) (P : Bank) (k : ℕ) (x : ℕ → ℝ) (T : Parts)
    (hk : ∀ p ∈ T, normalized u x p ≤ k) :
    (P (key (loc k (normalized u x)) T)).apply T (loc k (normalized u x))
      (rel k (normalized u x)) / level^T.card = bankValue u (clamp k P) x T := by
  let c := min (k-1)
  let f := fun p => label u (x p)
  let L := key f T
  let F := P (L.map c)
  let b := fun j => F.slope (c j)
  change (P (key (fun p => c (f p)) T)).apply T (fun p => c (f p))
    (rel k (normalized u x)) / level^T.card = _
  rw [key_mono (a := c) (fun _ _ h => min_le_min le_rfl h)]
  apply congrArg (· / level^T.card)
  change (F.base:ℝ) + ∑ p ∈ T, (b (f p):ℝ) * rel k (normalized u x) p =
    ((F.base + (L.map (fun j => b j * ((j:ℤ)-c j))).sum : ℤ) : ℝ) +
      ∑ p ∈ T, (b (f p):ℝ) * (x p/u.val - f p)
  rw [Int.cast_add,key_map f T,Int.cast_sum,add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [rel,residue,edge,min_eq_right (hk p hp)]
  change (b (f p):ℝ) * (x p/u.val - c (f p)) =
    ((b (f p) * ((f p:ℤ)-c (f p)):ℤ):ℝ) + _
  push_cast; ring

lemma GridTemplate.quote_closed {C : GridTemplate} (hc : C.Closed)
    (x : ℕ → ℝ) (T : Parts) (hx : ∀ p ∈ T, 0 ≤ x p) (hs : ∑ p ∈ T, x p ≤ level) :
    C.quoteAt (unitAt C.d hc.unit) x T =
      eval x (root C.d C.m hc.unit (clamp C.k (C.data false))) T := by
  let u := unitAt C.d hc.unit
  let z := normalized u x
  rw [root_eval _ _ _ _ hx hs]
  change C.paint z T / level^T.card = _
  split
  case isFalse hm => rw [C.paint_zero (lt_of_not_ge hm), zero_div]
  rename_i hm
  have ht : ∑ i ∈ T, z i ≤ (C.d:ℝ) := by
    rw [normalized_sum,div_le_iff₀ u.pos,mul_comm,unit_mul]
    exact hs
  have hz (p : ℕ) (hp : p ∈ T) : 0 ≤ z p := div_nonneg (hx p hp) u.pos.le
  have hk (p : ℕ) (hp : p ∈ T) : z p ≤ (C.k:ℝ) :=
    ((single_le_sum hz hp).trans ht).trans (by exact_mod_cast hc.stop.le)
  rw [paint,get,side,decide_eq_false ht.not_gt,key_length,ite_eq_left hm]
  exact clamp_value _ _ _ _ _ hk

end Grid

end Columns

end Profile

namespace Profile

namespace Columns

open MeasureTheory

namespace Grid

def tally (k : ℕ) : ℕ → ℕ → ℕ → (List ℕ → ℤ) → ℤ
  | 0, _, _, f => f []
  | m+1, h, a, f => f [] + ((List.range' a (min k (h+1)-a)).map fun j =>
      tally k m (h-j) j (fun L => f (j::L))).sum

lemma tally_eq (k m h a : ℕ) (f : List ℕ → ℤ) :
    ((cells k m h a).map f).sum = tally k m h a f := by
  induction m generalizing h a f with
  | zero => simp [cells,tally]
  | succ m ih =>
    rw [cells,tally,List.map_cons,List.sum_cons]
    congr 1
    generalize List.range' a (min k (h+1)-a) = B
    induction B with
    | nil => simp
    | cons j B hb =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,hb,List.map_cons,
        List.sum_cons,List.map_map,Function.comp_def,ih]

theorem reward_tally (d m : ℕ) (P : Bank) :
    reward d m P = tally (d+1) m d 0 (credit d P) :=
  tally_eq ..

end Grid

end Columns

end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
