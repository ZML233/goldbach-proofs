import Conjectures.Oeis.A160324Goal1.Directions

-- SPDX-License-Identifier: Apache-2.0

section
/-! Form squares of digits with constant rows or constant columns. -/

namespace Polygonal456.Digits
open Finset

def strided (s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => strided s f k + (f k <<< (48*(s*k)))

def along (m : ℕ) (f : ℕ → ℕ) :=
  strided m f m * strided 1 (fun _ => 1) m

def across (m : ℕ) (f : ℕ → ℕ) :=
  strided m (fun _ => 1) m * strided 1 f m

lemma strided_eq (n s : ℕ) (f : ℕ → ℕ) :
    strided s f n = ∑ i ∈ range n, f i * base^(s*i) := by
  induction n with
  | zero => simp [strided]
  | succ n ih => rw [strided,ih,sum_range_succ,Nat.shiftLeft_eq,pow_mul];rfl

lemma strided_one (n : ℕ) (f : ℕ → ℕ) : strided 1 f n = pack n f := by
  simp only [strided_eq,one_mul,pack]

lemma double_pack {m : ℕ} (hm : 0 < m) (f g : ℕ → ℕ) (n : ℕ) :
    strided m f n * strided 1 g m = pack (m*n) (fun i => f (i/m)*g (i % m)) := by
  rw [strided_eq,strided_one]
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [sum_range_succ,add_mul,ih,Nat.mul_succ]
    unfold pack
    rw [sum_range_add]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    dsimp only
    rw [Nat.mul_add_div hm,Nat.div_eq_of_lt hi',Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hi',pow_add]
    ring

lemma along_eq {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ) :
    along m f = pack (m*m) (fun i => f (i/m)) := by simp only [along,double_pack hm,mul_one]

lemma across_eq {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ) :
    across m f = pack (m*m) (fun i => f (i % m)) := by simp only [across,double_pack hm,one_mul]

end Polygonal456.Digits
end

section
/-! Classify the squared lengths in a packed array simultaneously.
Each successive threshold updates precisely those entries at or above it. -/

namespace Polygonal456.Sky
open Digits Finset

def radial (m z u : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0*u
  | k+1 =>
    let a := permit (z+half*u-line m (k+1)*u) u
    radial m z u f k + f (k+1)*a - f k*a

def bins := 396

variable {m n k : ℕ} {a : ℕ → ℕ}

lemma bin_max (h : n ≤ 1764*m^2) : bin m n ≤ bins := by
  apply Nat.le_of_lt_succ
  rw [bin,Nat.div_lt_iff_lt_mul (by unfold spacing;omega)]
  unfold bins baseLen spacing
  omega

lemma line_iff (m j n : ℕ) (h : baseLen m ≤ n) :
    line m j ≤ n ↔ j ≤ bin m n := by
  unfold bin line
  rw [Nat.le_div_iff_mul_le (by unfold spacing;omega)]
  omega

lemma lit_eq (hm : m*m ≤ 50000) (hk : k ≤ bins)
    (ha : ∀ i, i < n → baseLen m ≤ a i ∧ a i ≤ 1764*m^2) :
    permit (pack n a + half*unit n - line m k*unit n) (unit n) =
      flag n (fun i => k ≤ bin m (a i)) := by
  have h : line m k ≤ 100000000 := by
    rw [line]
    have hl := Nat.mul_le_mul_right (spacing m) hk
    rw [← sq] at hm
    unfold bins baseLen spacing at *
    omega
  unfold unit
  simp only [mul_pack,pack_add,mul_one]
  apply separated
  intro i hi
  have hj := ha _ hi
  rw [← line_iff m k (a i) hj.1]
  rw [← sq] at hm
  unfold half base
  omega

lemma radial_eq_aux (hm : m*m ≤ 50000) (hk : k ≤ bins) (f : ℕ → ℕ)
    (ha : ∀ i, i < n → baseLen m ≤ a i ∧ a i ≤ 1764*m^2) :
    radial m (pack n a) (unit n) f k = pack n (fun i => f (min k (bin m (a i)))) := by
  induction k with
  | zero => simp only [radial,unit,mul_pack,mul_one,Nat.zero_min]
  | succ k ih =>
    rw [radial,lit_eq hm hk ha,ih (by omega)]
    simp only [flag,mul_pack,pack_add,mul_ite,mul_one,mul_zero]
    rw [pack_sub]
    · apply pack_congr
      intro i _
      split
      · rename_i h
        rw [min_eq_left h,min_eq_left (by omega : k ≤ bin m (a i)),Nat.add_sub_cancel_left]
      · rename_i h
        rw [min_eq_right (by omega : bin m (a i) ≤ k+1),
          min_eq_right (by omega : bin m (a i) ≤ k),add_zero,Nat.sub_zero]
    · intro i _
      split
      · rw [min_eq_left (by omega : k ≤ bin m (a i))]
        exact Nat.le_add_right _ _
      · omega

lemma radial_eq (hm : m*m ≤ 50000) (f : ℕ → ℕ)
    (ha : ∀ i, i < n → baseLen m ≤ a i ∧ a i ≤ 1764*m^2) :
    radial m (pack n a) (unit n) f bins = pack n (fun i => f (bin m (a i))) := by
  rw [radial_eq_aux hm le_rfl f ha]
  exact pack_congr fun i hi => congrArg f (min_eq_right (bin_max (ha i hi).2))

end Polygonal456.Sky
end

section
/-! The arrays of centers and squared distances on one face. -/

namespace Polygonal456.Sky
open Digits Finset

def loc (m : ℕ) (b : Bool) (i : ℕ) := if b then m-1-i else i
def tileAt (m : ℕ) (f : Face) (b : Bool) (k : ℕ) : Tile :=
  ⟨f,loc m b (k/m),loc m b (k % m)⟩

def onesGrid (m : ℕ) := along m (fun _ => 1)

def spreadGrid (m : ℕ) (a c : ℕ → ℕ) := along m a + across m c

def lengths (m : ℕ) (f : Face) (b : Bool) (v : ℕ) :=
  let z (i) := (2*loc m b i+v)^2
  let t (x y w : ℕ) := spreadGrid m (fun i => x*(2*m)^2+y*z i) (fun j => w*z j)
  match f with
  | .X => t 144 147 150
  | .B => t 147 150 144
  | .Y => t 150 144 147

def grids (m : ℕ) (f : Face) (x b : Bool) (u v w : ℕ) : Code :=
  let X (i : ℕ) := enc (sg x (12*i))
  let B (i : ℕ) := enc (sg b (7*i))
  let Y (i : ℕ) := enc (sg false (5*i))
  let z (i) := 2*loc m b i+1
  let k (g : ℕ → ℕ) := g (2*m)*onesGrid m
  let r (g : ℕ → ℕ) := along m (fun i => g (z i))
  let s (g : ℕ → ℕ) := across m (fun i => g (z i))
  match f with
  | .X => ⟨k X,r B,s Y,u,v,w⟩
  | .B => ⟨s X,k B,r Y,u,v,w⟩
  | .Y => ⟨r X,s B,k Y,u,v,w⟩

variable {m i j : ℕ}

lemma loc_lt (b : Bool) (hi : i < m) : loc m b i < m := by unfold loc;split <;> omega

lemma reverse_loc (hi : i < m*m) : m*m-1-i = m*(m-1-i/m)+(m-1-i % m) := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left ((Nat.zero_le i).trans_lt hi)
  have h₁ : i/m < m := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm])
  have h₂ := Nat.mod_lt i hm
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one]
  have h := Nat.mod_add_div i m
  have h₃ : m*(i/m+1) ≤ m*m := Nat.mul_le_mul_left m h₁
  rw [Nat.mul_add,Nat.mul_one] at h₃
  omega

lemma tileAt_normal (m i : ℕ) (f : Face) : tileAt m f false i = board m f i := rfl

lemma tileAt_reverse (f : Face) (hi : i < m*m) : tileAt m f true i = board m f (m*m-1-i) := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left ((Nat.zero_le i).trans_lt hi)
  have h₁ : m-1-i % m < m := by omega
  rw [reverse_loc hi,board,Nat.mul_add_div hm,Nat.div_eq_of_lt h₁,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt h₁]
  rfl

lemma tileAt_lt (f : Face) (b : Bool) (hi : i < m*m) :
    (tileAt m f b i).i < m ∧ (tileAt m f b i).j < m := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left ((Nat.zero_le i).trans_lt hi)
  exact ⟨loc_lt b ((Nat.div_lt_iff_lt_mul hm).mpr hi),loc_lt b (Nat.mod_lt i hm)⟩

lemma ones_eq (hm : 0 < m) : onesGrid m = unit (m*m) := along_eq hm _

lemma lengths_eq (hm : 0 < m) (f : Face) (b : Bool) (v : ℕ) :
    lengths m f b v = pack (m*m) (fun i =>
      f.sqLen (2*m) (2*(tileAt m f b i).i+v) (2*(tileAt m f b i).j+v)) := by
  cases f <;> simp only [lengths,spreadGrid,along_eq hm,across_eq hm,pack_add,tileAt,Face.sqLen]

lemma grids_eq (hm : 0 < m) (f : Face) (x b : Bool) (u v w : ℕ) :
    grids m f x b u v w =
    ⟨pack (m*m) (fun i => enc ((tileAt m f b i).q m (x,b,false)).x),
     pack (m*m) (fun i => enc ((tileAt m f b i).q m (x,b,false)).b),
     pack (m*m) (fun i => enc ((tileAt m f b i).q m (x,b,false)).y),u,v,w⟩ := by
  cases f <;> simp only [grids,along_eq hm,across_eq hm,ones_eq hm,unit,mul_pack,mul_one,
    tileAt,Tile.q,Face.atGrid,tint]

end Polygonal456.Sky
end

section
/-! Generate a whole square of centers and its reflection without
enumerating every tile of the grid. -/

namespace Polygonal456.Sky
open Digits Finset

def ready (m r : ℕ) :=
  decide (0 < m ∧ m*m ≤ 50000) &&
    (List.range (bins+1)).all (fun j => decide (radiusRow m r j ≤ 10000 ∧ weightRow m j ≤ 1100))

def plot (m r : ℕ) (f : Face) (x b : Bool) :=
  let u := onesGrid m
  let z := lengths m f b 2
  let g := radial m z u (radiusRow m r) bins
  let h := radial m z u (fun j => slack (radiusRow m r j)) bins
  let w := if b then u else radial m (lengths m f b 0) u (weightRow m) bins
  grids m f x b h (2*g) w

def rays (m r : ℕ) (f : Face) (x b : Bool) :=
  if b then lower (m*m) m r (board m f) x else upper m r (board m f) x

variable {m r i : ℕ} {f : Face} {x b : Bool}

lemma ready_size (h : ready m r = true) : 0 < m ∧ m*m ≤ 50000 := by
  rw [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

lemma mesh_bounds (b : Bool) (hi : i < m*m) {v : ℕ} (hv : v ≤ 2) :
    let t := tileAt m f b i
    let z := f.sqLen (2*m) (2*t.i+v) (2*t.j+v)
    baseLen m ≤ z ∧ z ≤ 1764*m^2 := by
  have h := tileAt_lt f b hi
  exact ⟨f.lower_len ..,f.upper_len m (by omega) (by omega)⟩

lemma ready_ok (h : ready m r = true) (f : Face) (i : ℕ) (hi : i < m*m) :
    (board m f i).OK m r := by
  have ht := (ready_size h).2
  simp only [ready,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have hz (j : ℕ) (hj : j ≤ bins) : radiusRow m r j ≤ 10000 ∧ weightRow m j ≤ 1100 :=
    h.2 j (Nat.lt_succ_of_le hj)
  rw [← sq] at ht
  refine ⟨(mesh_bounds (f:=f) false hi (v:=1) (by decide)).2.trans (by omega),
    (hz _ (bin_max (mesh_bounds (f:=f) false hi (v:=2) le_rfl).2)).1,?_⟩
  exact (hz _ (bin_max (by simpa only [add_zero,tileAt_normal,Tile.low,board] using
    (mesh_bounds (f:=f) false hi (v:=0) (by decide)).2))).2

lemma plot_eq (h : ready m r = true) (f : Face) (x b : Bool) :
    plot m r f x b = start (m*m) (rays m r f x b) := by
  obtain ⟨hm,hs⟩ := ready_size h
  have hz (v : ℕ) (hv : v ≤ 2) (g : ℕ → ℕ) :
      radial m (lengths m f b v) (onesGrid m) g bins =
      pack (m*m) (fun i =>
        g (bin m (f.sqLen (2*m) (2*(tileAt m f b i).i+v) (2*(tileAt m f b i).j+v)))) := by
    rw [ones_eq hm,lengths_eq hm]
    exact radial_eq hs g (fun _ hi => mesh_bounds (f:=f) b hi hv)
  simp only [plot,hz 0 (by decide),hz 2 le_rfl]
  simp only [ones_eq hm,grids_eq hm,mul_pack,start,load_eq,
    Code.mk.injEq]
  cases b
  · simp only [rays,upper,Tile.ray,tileAt_normal,Tile.wt,Tile.pad,Tile.low,Tile.high,add_zero,
      board,Bool.false_eq_true,ite_false,true_and]
  · simp only [rays,lower,Tile.ray,Tile.pad,Tile.high,board,ite_true,unit]
    refine ⟨?_,?_,?_,?_,?_,trivial⟩
    all_goals apply pack_congr;intro i hi
    all_goals rw [tileAt_reverse f hi];rfl

end Polygonal456.Sky
end

section
/-! Angular data for the mean and the extension bound. -/

namespace Polygonal456.Sky
open Digits Finset

def scan (m r h : ℕ) (f : Face) (x b : Bool) :=
  tally (onesGrid m) (plot m r f x b) h

def faceValue (m r i j : ℕ) (f : Face) (x : Bool) :=
  totalDot (m*m) (scan m r j f x false) (scan m r i f x true) +
  totalDot (m*m) (scan m r i f x false) (scan m r j f x true)

def ceilingTest (m r h M : ℕ) (f : Face) (x b : Bool) :=
  let v := scan m r h f x b
  let c (a : ℕ) := below (onesGrid m) a (M*(plot m r f x b).w)
  c v.a && c v.c && c v.b && c v.d

def wideTest (m r h M : ℕ) (f : Face) (x : Bool) :=
  ceilingTest m r h M f x false && ceilingTest m r h M f x true

variable {m r i j h M D : ℕ} {f : Face} {x : Bool}

lemma ones_load (hm : 0 < m) : onesGrid m = load (m*m) (fun _ => 1) := by
  rw [ones_eq hm,load_eq,unit]

lemma fast_record (ho : ready m r = true) (hi : i ≤ 7) (hj : j ≤ 7)
    (ht : faceValue m r i j f x = D) : recorded m r i j f x D := by
  have he : faceValue m r i j f x = area (m*m) m r i j (board m f) x := by
    simp only [faceValue,scan,plot_eq ho,ones_load (ready_size ho).1]
    rfl
  rw [he] at ht
  exact (area_eq (ready_ok ho f) (ready_size ho).2 hi hj x).symm.le.trans ht.le

lemma fast_ceiling (ho : ready m r = true) (hi : h ≤ 7) (hj : M ≤ 1100)
    (ht : wideTest m r h M f x = true) : checkedMax m r h M f x := by
  have he : wideTest m r h M f x = uniformTest (m*m) m r h M (board m f) x := by
    simp only [wideTest,ceilingTest,scan,plot_eq ho,ones_load (ready_size ho).1]
    rfl
  rw [he] at ht
  exact fun _ h' => uniform_ok (ready_ok ho f) (ready_size ho).2 hi hj ht h'

end Polygonal456.Sky
end

section
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from Ranbaixin, Square divisors and nonnegative square–pentagonal–hexagonal
-- representations, https://github.com/Ranbaixin/a160324-square-divisors
-- Revision 844d0c67589e03e1e88839d57ec3409f386eb1bb.
-- Changes for this proof include the port to version 4.36, consolidation of modules,
-- use of the community three-square theorem and the count supplied by Reduction.


namespace SquareTransfer

def fan5_0 : (List ℕ × List ℕ × List ℕ × List ℕ) :=
  ⟨[1128403878,1188373818,1188432338,1245326898,1252413138,1263042438,1744789936,2250729698,1900599458,2095295476,2250695050,2250817456],
    [1128403878,1170189850,1170921350,1245326898,1251657698,1252413138,1263042438,2041797616,1187905460,1188373818,1815037936,1829210418],
    [1081545250,1106389696,1187904250,1187905460,2250774850,1244467636,1128403878,1187757840,1188432338,1245326898,1262199218,2094877856,1744108976],
    [1128403878,1187905460,1188373818,1245326898,1251657698,1252413138,1263042438,2041797616,1829210418,2095295476,2250817456,1829776888,2094877856]⟩

def fan5_1 : List ℕ :=
  [613853058,1900006278,1188431524,1188520096]

def fan5_2 : ((List ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)) :=
  ⟨⟨[1082026948,2031583108,1170804486,1188520096],
    [1107145136,1127661738,2250713642,1188520096,1829063046],
    [1107145136,1188520096,1829776998,1977954918,1829063046],
    [1107145136,1188520096,1815612496,1977954918,1829063046]⟩,
    ⟨[543631698,1127661738,1107145136,1188431524,1188520096],
    [543631698,1127661738,1107145136,1188520096,1829063046],
    [543631698,1127661738,1107145136,1187406544],
    [543631698,1127661738,1107145136,1188431524,1188520096]⟩,
    ⟨[543631698,1127661738,1187406544,1188372916],
    [543631698,1127661738,1187406544,1188372916],
    [543631698,1127661738,1187406544,1188372916],
    [543631698,1127661738,1187406544,1188372916]⟩,
    ⟨[543631698,1127661738,1107145136,1187406544],
    [543631698,1127661738,1107145136,1188431524,1188520096],
    [543631698,1127661738,1107145136,1188520096,1829063046],
    [543631698,1127661738,1107145136,1188431524,1188520096]⟩⟩

set_option maxRecDepth 6000 in
lemma tested5 :
  ((divide (partialTest 5 1 false)) fan5_0 (ray (1,0,0)) (ray (1,1,0)) (ray (0,0,1)) &&
    (partialTest 5 1 true) fan5_1 (ray (10,0,7)) (ray (5,5,7)) (ray (0,0,1)) &&
    (divide (divide (partialTest 5 1 true))) fan5_2 (ray (5,0,0)) (ray (5,5,8)) (ray (0,0,5))) = true := by decide +kernel

lemma region5_0 : covers 5 1 1 false (1,0,0) (1,1,0) (0,0,1) := by
  intro v hv hn
  exact (divide_sound (part_sound hv hn)) _ _ _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tested5).1).1

lemma region5_1 : covers 5 0 1 true (10,0,7) (5,5,7) (0,0,1) := by
  intro v hv hn
  exact (part_sound hv hn) _ _ _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tested5).1).2

lemma region5_2 : covers 5 2 1 true (5,0,0) (5,5,8) (0,0,5) := by
  intro v hv hn
  exact (divide_sound (divide_sound (part_sound hv hn))) _ _ _ _ (Bool.and_eq_true_iff.mp tested5).2


def fan11_0 : (List ℕ × List ℕ × List ℕ × List ℕ) :=
  ⟨[765775220670,902275525536,938100210432,1340141694832,1347556260510,1375966379728,1027483474586,1076335585542,1079000085544,1362341433054,1365006030376,1400827771100],
    [373757717210,452234183980,461104585950,1365006023258,1395108010986,1401425194694,773749960840,898951020022,899018735978,902207809580,902275525536,1597717713448],
    [189871494942,216543136422,765752363128,1078919068408,1470106516326,373754773038,411375157148,438893557472,438895844680,455443720552,1378537558832,1401425188456,1429253648192],
    [765775220670,902275525536,938100210432,1347556260510,1027483474586,1362341433054,1400827771100,1429253654430,902207809580,1076335585542,1079015852680,1088788362460]⟩

def fan11_1 : List ℕ :=
  [203515712560,1027483465168,425279900570,1079015846022]

def fan11_2 : List ℕ :=
  [425279900570,724898385056,1625544810426,1088766974632,1611333659272]

set_option maxRecDepth 6000 in
lemma tested11 :
  ((divide (partialTest 11 2 false)) fan11_0 (ray (1,0,0)) (ray (1,1,0)) (ray (0,0,1)) &&
    (partialTest 11 2 true) fan11_1 (ray (10,0,7)) (ray (5,5,7)) (ray (0,0,1)) &&
    (partialTest 11 2 true) fan11_2 (ray (5,0,0)) (ray (5,5,8)) (ray (0,0,5))) = true := by decide +kernel

lemma region11_0 : covers 11 1 2 false (1,0,0) (1,1,0) (0,0,1) := by
  intro v hv hn
  exact (divide_sound (part_sound hv hn)) _ _ _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tested11).1).1

lemma region11_1 : covers 11 0 2 true (10,0,7) (5,5,7) (0,0,1) := by
  intro v hv hn
  exact (part_sound hv hn) _ _ _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tested11).1).2

lemma region11_2 : covers 11 0 2 true (5,0,0) (5,5,8) (0,0,5) := by
  intro v hv hn
  exact (part_sound hv hn) _ _ _ _ (Bool.and_eq_true_iff.mp tested11).2


end SquareTransfer
end

section
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from Ranbaixin, Square divisors and nonnegative square–pentagonal–hexagonal
-- representations, https://github.com/Ranbaixin/a160324-square-divisors
-- Revision 844d0c67589e03e1e88839d57ec3409f386eb1bb.
-- Changes for this proof include the port to version 4.36, consolidation of modules,
-- use of the community three-square theorem and the count supplied by Reduction.


namespace SquareTransfer

/- A table of signed permutations for the quaternion closest to
the scalar axis. Each entry is checked against all seed residues. -/

abbrev SeedRow := ℤ × ℤ × ℤ × ℤ × ℤ
def seedRows : List SeedRow := [
   (1,6,1,3,2),
   (1,6,7,3,2),
   (7,0,1,3,2),
   (7,0,7,3,2),
   (5,2,1,1,2),
   (5,2,1,7,2),
   (5,2,7,1,2),
   (5,2,7,7,2),
   (11,4,1,1,2),
   (11,4,1,7,2),
   (11,4,7,1,2),
   (11,4,7,7,2)]

def reorder (b c e : ℤ) (i : ℕ) : Vec :=
  if i = 0 then (b,c,e) else if i = 1 then (b,e,c) else
  if i = 2 then (c,b,e) else if i = 3 then (c,e,b) else
  if i = 4 then (e,b,c) else (e,c,b)
def sg (x : ℕ) : ℤ := if x % 2 = 0 then 1 else -1

def spinRows (d a b c e : ℤ) : Mat :=
  ((d-c^2-e^2,b*c-a*e,b*e+a*c),
   (b*c+a*e,d-b^2-e^2,c*e-a*b),
   (b*e-a*c,c*e+a*b,d-b^2-c^2))

def motion (q : SeedRow) (l : ℕ) :=
  let p := reorder q.2.2.1 q.2.2.2.1 q.2.2.2.2 (l/8)
  spinRows q.1 q.2.1 (sg (l/4)*p.1) (sg (l/2)*p.2.1) (sg l*p.2.2)

def prescribed (q : SeedRow) (v : Vec) :=
  let b := q.2.2.1
  let c := q.2.2.2.1
  let e := q.2.2.2.2
  ∃ p ∈ [(b,c,e),(b,e,c),(c,b,e),(c,e,b),(e,b,c),(e,c,b)],
    ∃ i ∈ [1,-1], ∃ j ∈ [1,-1], ∃ k ∈ [1,-1],
      let w := mulV (spinRows q.1 q.2.1 (i*p.1) (j*p.2.1) (k*p.2.2)) v
      (w.1+w.2.2) % 3 = 2 ∧ (w.1-w.2.1-w.2.2) % 3 = 0 ∧
        (w.1+2*w.2.1-w.2.2) % 4 = 1

def facesOf (q : SeedRow) (m : Mat) (l : List ℕ) :=
  gather (fun i => hits (comp (motion q i) m)) l

lemma prescribed_of {q : SeedRow} {m : Mat} {l : List ℕ} {v : Vec}
    (h : (facesOf q m l).testBit (pos v) = true) : prescribed q (mulV m v) := by
  obtain ⟨i,_,hi⟩ := (gather_bit _ _ _).mp h
  have hp := (pass_image ..).mp (hits_bit _ _ hi)
  rw [comp_mul] at hp
  have hs (x : ℕ) : sg x ∈ [1,-1] := by unfold sg; split <;> simp
  refine ⟨reorder q.2.2.1 q.2.2.2.1 q.2.2.2.2 (i/8),?_,_,hs (i/4),_,hs (i/2),_,hs i,hp⟩
  unfold reorder
  split_ifs <;> simp

def m0 : Mat := ((1,0,0),(0,1,0),(0,0,1))
def m1 : Mat := ((0,1,0),(1,0,0),(0,0,1))
def m2 : Mat := ((1,0,0),(0,0,1),(0,1,0))
def m3 : Mat := ((1,0,0),(0,1,0),(0,0,-1))
def m4 : Mat := ((1,0,0),(0,0,1),(0,-1,0))
abbrev Plan := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
def tryRow (q : SeedRow) (w : Plan) :=
  full (facesOf q m0 w.1 ||| (facesOf q m1 w.2.1 &&&
    (facesOf q m2 w.2.2.1 ||| facesOf q m3 w.2.2.2.1 ||| facesOf q m4 w.2.2.2.2)))
def plans : List Plan := [
   ([0,1,8,9,17,10,11,25,26,40,2,32,42,34],[8,10,40,26,9,25,42],[],[],[0,26,1,8]),
   ([0,1,8,9,17,10,11,25,26,40,2,32,42,34],[9,11,42,25,8,26,40],[],[],[2,25,3,9]),
   ([0,1,8,9,17,10,11,25,26,40,2,32,42,34],[9,11,42,25,8,26,40],[],[],[2,25,3,9]),
   ([0,1,8,9,17,10,11,25,26,40,2,32,42,34],[8,10,40,26,9,25,42],[],[],[0,26,1,8]),
   ([0,2,3,4,8,9,10,11,12,13,32,33,6,34,35,36],[9,12,11,33,4,2,3],[2,3,4],[7],[11]),
   ([0,2,3,4,8,9,10,11,12,13,32,33,6,34,35,36],[32,35,8,10,2,3,4,34],[8,10,13],[0],[0]),
   ([0,2,3,4,8,9,10,11,12,13,32,33,6,34,35,36],[32,35,8,10,2,3,4,34],[8,10,13],[0],[0]),
   ([0,2,3,4,8,9,10,11,12,13,32,33,6,34,35,36],[9,12,11,33,4,2,3],[2,3,4],[7],[11]),
   ([0,1,2,6,8,9,11,12,13,15,32,36,3,33,34,38],[32,36,13,15,2,3,4,33],[8,13,15],[6],[6]),
   ([0,1,2,6,8,9,11,12,13,15,32,36,3,33,34,38],[9,11,12,38,3,0,2],[2,3,4],[0],[12]),
   ([0,1,2,6,8,9,11,12,13,15,32,36,3,33,34,38],[9,11,12,38,3,0,2],[2,3,4],[0],[12]),
   ([0,1,2,6,8,9,11,12,13,15,32,36,3,33,34,38],[32,36,13,15,2,3,4,33],[8,13,15],[6],[6])]

def allRows : List SeedRow → List Plan → Bool
  | [],_ => true
  | _::_,[] => false
  | q::r,w::l => tryRow q w && allRows r l

set_option maxRecDepth 8192 in
theorem tested_rows : allRows seedRows plans = true := by decide +kernel

lemma row_present {q : SeedRow} {r : List SeedRow} {l : List Plan}
    (h : allRows r l = true) (hq : q ∈ r) : ∃ w, tryRow q w = true := by
  induction r generalizing l with
  | nil => simp at hq
  | cons p r ih =>
    cases l with
    | nil => simp [allRows] at h
    | cons w l =>
      rw [allRows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl|h'
      · exact ⟨w,h.1⟩
      exact ih h.2 h'

theorem residue_test {q : SeedRow} (hq : q ∈ seedRows) (s t u : ℤ)
    (hn : (s^2+t^2+u^2) % 12 = 2) :
    prescribed q (s,t,u) ∨ (prescribed q (t,s,u) ∧
      (prescribed q (s,u,t) ∨ prescribed q (s,t,-u) ∨ prescribed q (s,u,-t))) := by
  obtain ⟨w,hw⟩ := row_present tested_rows hq
  have ht := full_bit _ (s,t,u) (by simpa only [norm3,dot,sq] using hn) hw
  simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at ht
  rcases ht with h|⟨h,(ha|hb)|hc⟩
  · left
    simpa only [m0,mulV,dot,one_mul,zero_mul,add_zero,zero_add] using prescribed_of h
  all_goals
    right
    constructor
    · simpa only [m1,mulV,dot,one_mul,zero_mul,add_zero,zero_add] using prescribed_of h
  · left
    simpa only [m2,mulV,dot,one_mul,zero_mul,add_zero,zero_add] using prescribed_of ha
  · right;left
    simpa only [m3,mulV,dot,one_mul,zero_mul,add_zero,zero_add,neg_one_mul] using prescribed_of hb
  · right;right
    simpa only [m4,mulV,dot,one_mul,zero_mul,add_zero,zero_add,neg_one_mul] using prescribed_of hc

end SquareTransfer
end

section
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from Ranbaixin, Square divisors and nonnegative square–pentagonal–hexagonal
-- representations, https://github.com/Ranbaixin/a160324-square-divisors
-- Revision 844d0c67589e03e1e88839d57ec3409f386eb1bb.
-- Changes for this proof include the port to version 4.36, consolidation of modules,
-- use of the community three-square theorem and the count supplied by Reduction.

namespace SquareDivisorCount

theorem of_quadrant {n : ℕ} {x y z : ℤ}
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hf : 24 * x ^ 2 + (6 * y - 1) ^ 2 + 3 * (4 * z - 1) ^ 2 = 24 * (n : ℤ) + 4) :
    0 < Polygonal456.count n := by
  apply Polygonal456.counted
  refine ⟨x.natAbs,y.toNat,z.toNat,(Polygonal456.completed ..).mpr ?_⟩
  rw [Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz, Int.natAbs_sq]
  linarith only [hf]

end SquareDivisorCount

-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.

-- Uniform large multipliers from the Left to Solve H2 proof, credited to @Ranbaixin.
namespace SquareTransfer

/- ## A signed seed for every smaller argument -/
namespace Seed

theorem three_squares_two_mod_four (k : ℕ) (hk : k % 4 = 2) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k := by
  apply (Conjectures.Goldbach.Lagrange1770FourSquaresAndLegendreThreeSquares.2 k).mpr
  rintro ⟨e,m,he⟩
  cases e with
  | zero => simp only [pow_zero,one_mul] at he; omega
  | succ e => rw [pow_succ',mul_assoc] at he; omega

end Seed

open SquareDivisorCount (of_quadrant)

/- ## The scalar and its three-square remainder -/

/-- The four residue pairs of d and a used below only require a constant-size
interval immediately below the square root of 2d. -/
theorem scalar_residue (d : ℕ) (hd : d^2 % 6 = 1) :
    ∃ k : ℕ, k < 12 ∧ ∀ a r : ℕ, a % 12 = k → a^2+r = 2*d →
      r % 8 = 6 ∧
      ((d % 12 = 1 ∧ a % 12 = 6 ∧ r % 3 = 2) ∨ (d % 12 = 7 ∧ a % 12 = 0 ∧ r % 3 = 2) ∨
       (d % 12 = 5 ∧ a % 12 = 2 ∧ r % 3 = 0) ∨ (d % 12 = 11 ∧ a % 12 = 4 ∧ r % 3 = 0)) := by
  have hh : d % 12 = 1 ∨ d % 12 = 7 ∨ d % 12 = 5 ∨ d % 12 = 11 := by
    have h0 : ∀ i : Fin 12, i.val^2 % 6 = 1 → i.val = 1 ∨ i.val = 7 ∨ i.val = 5 ∨ i.val = 11 :=
      by decide +kernel
    exact h0 ⟨d % 12,by omega⟩ (by
      change (d % 12)^2 % 6 = 1
      rw [Nat.pow_mod, Nat.mod_mod_of_dvd d (by decide : 6 ∣ 12), ← Nat.pow_mod]
      exact hd)
  have hs (a : ℕ) : a^2 % 24 = (a % 12)^2 % 24 := by
    have f : ∀ i : Fin 24, i.val^2 % 24 = (i.val % 12)^2 % 24 := by decide +kernel
    rw [Nat.pow_mod, f ⟨a % 24,by omega⟩, Nat.mod_mod_of_dvd a (by decide : 12 ∣ 24)]
  rcases hh with h|h|h|h
  · exact ⟨6,by decide,fun a r ha he => by have f := hs a; rw [ha] at f; omega⟩
  · exact ⟨0,by decide,fun a r ha he => by have f := hs a; rw [ha] at f; omega⟩
  · exact ⟨2,by decide,fun a r ha he => by have f := hs a; rw [ha] at f; omega⟩
  · exact ⟨4,by decide,fun a r ha he => by have f := hs a; rw [ha] at f; omega⟩

/-- Uniform existence of a suitable scalar, including the explicit threshold. -/
theorem choose_scalar (d : ℕ) (hd : d^2 % 6 = 1) (hbig : 1843200 ≤ d) :
    ∃ a r : ℕ, a^2+r = 2*d ∧ 40*r < d ∧ r % 8 = 6 ∧
      ((d % 12 = 1 ∧ a % 12 = 6 ∧ r % 3 = 2) ∨ (d % 12 = 7 ∧ a % 12 = 0 ∧ r % 3 = 2) ∨
       (d % 12 = 5 ∧ a % 12 = 2 ∧ r % 3 = 0) ∨ (d % 12 = 11 ∧ a % 12 = 4 ∧ r % 3 = 0)) := by
  obtain ⟨k,hk,hres⟩ := scalar_residue d hd
  let s := (2*d).sqrt
  have hs : 1920 ≤ s := Nat.le_sqrt'.mpr (by omega)
  let a := s - (s+12-k) % 12
  have ha : a ≤ s ∧ s ≤ a+11 ∧ a % 12 = k := by
    dsimp only [a]
    omega
  have hlow : s^2 + 121 ≤ a^2+22*s := by
    have hh := (sq_le_sq₀ (show (0:ℤ) ≤ s-11 by omega)
      (show (0:ℤ) ≤ a by omega)).mpr (show (s:ℤ)-11 ≤ a by omega)
    exact_mod_cast (show (s:ℤ)^2 + 121 ≤ (a:ℤ)^2+22*s by nlinarith only [hh])
  have hsq : s^2 ≤ 2*d := Nat.sqrt_le' _
  have hhi : 2*d < (s+1)^2 := Nat.lt_succ_sqrt' _
  have he : a^2 + (2*d-a^2) = 2*d := Nat.add_sub_of_le ((Nat.pow_le_pow_left ha.1 2).trans hsq)
  exact ⟨a, 2*d-a^2, he, by
    nlinarith only [hlow,hhi,he,hsq,Nat.mul_le_mul_right s hs], hres _ _ ha.2.2 he⟩

/-- Remove the common power of 3 without changing u² + 2v² or either parity. -/
theorem primitive_pair (u v : ℤ) (hv : v % 2 = 1) :
    ∃ i j : ℤ, i^2+2*j^2 = u^2+2*v^2 ∧ i % 2 = u % 2 ∧ j % 2 = 1 ∧
      (i % 3 ≠ 0 ∨ j % 3 ≠ 0) := by
  by_cases h : u % 3 = 0 ∧ v % 3 = 0
  · obtain ⟨i,j,he,hi,hj,hij⟩ := primitive_pair (u/3) (v/3) (by omega)
    have h9 : 9*(i^2+2*j^2) = u^2+2*v^2 :=
      by nlinarith only [he, congrArg (fun x : ℤ => x^2) (show 3*(u/3) = u by omega),
        congrArg (fun x : ℤ => x^2) (show 3*(v/3) = v by omega)]
    exact if hh : (2*i-j) % 3 ≠ 0 then
      ⟨i+4*j, 2*i-j, by linarith only [h9], by omega, by omega, Or.inr hh⟩
    else
      ⟨i-4*j, 2*i+j, by linarith only [h9], by omega, by omega, by omega⟩
  · exact ⟨u,v,rfl,rfl,hv,by omega⟩
termination_by v.natAbs
decreasing_by omega

theorem square_three (x : ℤ) : x^2 % 3 = if x % 3 = 0 then 0 else 1 := by
  have hsmall : ∀ a : Fin 3, (a.val : ℤ)^2 % 3 = if a.val = 0 then 0 else 1 := by decide
  exact ((Int.mod_modEq x 3).pow 2).eq.symm.trans (by
    simpa [Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (3:ℤ) ≠ 0)),
      show (x % 3).toNat = 0 ↔ x % 3 = 0 by omega] using hsmall ⟨(x % 3).toNat, by omega⟩)

/-- In a triple of norm 6 mod 8 and 0 or 2 mod 3, the even entry
can be made prime to 3. The second component of the binary norm is odd. -/
theorem fix_even (b c e : ℤ) (hb : b % 2 = 1) (hc : c % 2 = 1) (he : e % 4 = 2)
    (hm : (b^2+c^2+e^2) % 3 ≠ 1) :
    ∃ B C E : ℤ, B^2+C^2+E^2 = b^2+c^2+e^2 ∧
      B % 2 = 1 ∧ C % 2 = 1 ∧ E % 4 = 2 ∧ E % 3 ≠ 0 := by
  by_cases h : e % 3 = 0
  · obtain ⟨w,hw,hw2,hw3⟩ : ∃ w : ℤ, w % 2 = 1 ∧ w^2 = c^2 ∧ (b-w) % 3 = 0 := by
      have hb2 := square_three b
      have hc2 := square_three c
      have he2 := square_three e
      have hi : b % 3 = 0 ↔ c % 3 = 0 := by omega
      exact if hh : (b-c) % 3 = 0 then ⟨c,hc,rfl,hh⟩ else
        ⟨-c,by omega,neg_sq c,by
          rw [Int.sub_emod] at hh
          rw [sub_neg_eq_add, Int.add_emod]
          have hb3 : 0 ≤ b % 3 ∧ b % 3 < 3 := by omega
          have hc3 : 0 ≤ c % 3 ∧ c % 3 < 3 := by omega
          generalize b % 3 = B, c % 3 = C at hb3 hc3 hi hh ⊢
          obtain ⟨hB,HB⟩ := hb3
          obtain ⟨hC,HC⟩ := hc3
          interval_cases B <;> interval_cases C <;> first | decide | exact absurd (by decide) hh | exact absurd hi (by decide)⟩
    obtain ⟨i,j,hij,hi,hj,hprim⟩ := primitive_pair ((b-w)/2) (e/2) (by omega)
    have hj3 : j % 3 ≠ 0 := by
      have h1 := square_three i
      have h2 := square_three j
      have h3 := square_three ((b-w)/2)
      have h4 := square_three (e/2)
      omega
    exact ⟨(b+w)/2+i, (b+w)/2-i, 2*j, by
      nlinarith only [hij,hw2,
        congrArg (fun x : ℤ => x^2) (show 2*((b+w)/2) = b+w by omega),
        congrArg (fun x : ℤ => x^2) (show 2*((b-w)/2) = b-w by omega),
        congrArg (fun x : ℤ => x^2) (show 2*(e/2) = e by omega)], by omega, by omega, by omega, by omega⟩
  · exact ⟨b,c,e,rfl,hb,hc,he,h⟩

/-- The two odd entries of a sum of three squares congruent to 6 mod 8
each contribute 1. The last entry contributes 4. -/
theorem square_eight (x : ℤ) :
    (x % 2 = 1 ∧ x^2 % 8 = 1) ∨ (x % 4 = 2 ∧ x^2 % 8 = 4) ∨ (x % 4 = 0 ∧ x^2 % 8 = 0) := by
  have h : ∀ a : Fin 8,
      (a.val % 2 = 1 ∧ a.val^2 % 8 = 1) ∨ (a.val % 4 = 2 ∧ a.val^2 % 8 = 4) ∨
        (a.val % 4 = 0 ∧ a.val^2 % 8 = 0) := by decide +kernel
  have he : (((x % 8).toNat^2 : ℕ) : ℤ) % 8 = x^2 % 8 := by
    simpa [Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0))] using
      ((Int.mod_modEq x 8).pow 2).eq
  have h0 := h ⟨(x % 8).toNat,by omega⟩
  dsimp only at h0
  omega

theorem order_squares (x y z : ℤ) (h : (x^2+y^2+z^2) % 8 = 6) :
    ∃ b c e : ℤ, b^2+c^2+e^2 = x^2+y^2+z^2 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ e % 4 = 2 := by
  have hx := square_eight x
  have hy := square_eight y
  have hz := square_eight z
  exact if he : x % 4 = 2 then ⟨y,z,x,by ring,by omega,by omega,he⟩
    else if he' : y % 4 = 2 then ⟨x,z,y,by ring,by omega,by omega,he'⟩
    else ⟨x,y,z,rfl,by omega,by omega,by omega⟩

theorem normalize_norm (x y z : ℤ) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hz : z % 4 = 2) (hz3 : z % 3 ≠ 0) (hr : (x^2+y^2+z^2) % 3 ≠ 1) :
    ∃ b c e : ℤ, b^2+c^2+e^2 = x^2+y^2+z^2 ∧ b % 6 = 1 ∧ e % 12 = 2 ∧
      (((x^2+y^2+z^2) % 3 = 0 ∧ c % 6 = 1) ∨ ((x^2+y^2+z^2) % 3 = 2 ∧ c % 12 = 3)) := by
  have odd_sign (w : ℤ) (hw : w % 2 = 1) :
      ∃ W : ℤ, W^2 = w^2 ∧ (W % 6 = 1 ∨ W % 12 = 3) :=
    if h : w % 6 = 1 ∨ w % 12 = 3 then ⟨w,rfl,h⟩ else ⟨-w,neg_sq w,by omega⟩
  obtain ⟨e,he,he2⟩ : ∃ e : ℤ, e % 12 = 2 ∧ e^2 = z^2 :=
    if h : z % 12 = 2 then ⟨z,h,rfl⟩ else
      ⟨-z,by
        have h0 : z % 12 = 2 ∨ z % 12 = 6 ∨ z % 12 = 10 := by omega
        rcases h0 with H|H|H <;> omega,neg_sq z⟩
  obtain ⟨X,hX,hXr⟩ := odd_sign x hx
  obtain ⟨Y,hY,hYr⟩ := odd_sign y hy
  have h3X := square_three X
  have h3Y := square_three Y
  have h3Z := square_three z
  exact if h1 : X % 6 = 1 then
    ⟨X,Y,e,by omega,h1,he,by omega⟩
  else ⟨Y,X,e,by omega,by omega,he,by omega⟩

theorem in_table (d a r b c e : ℤ) (hb : b % 6 = 1) (he : e % 12 = 2)
    (hc : (r % 3 = 0 ∧ c % 6 = 1) ∨ (r % 3 = 2 ∧ c % 12 = 3))
    (hd : (d % 12 = 1 ∧ a % 12 = 6 ∧ r % 3 = 2) ∨ (d % 12 = 7 ∧ a % 12 = 0 ∧ r % 3 = 2) ∨
       (d % 12 = 5 ∧ a % 12 = 2 ∧ r % 3 = 0) ∨ (d % 12 = 11 ∧ a % 12 = 4 ∧ r % 3 = 0)) :
    (d % 12,a % 12,b % 12,c % 12,e % 12) ∈
      [(1,6,1,3,2),(1,6,7,3,2),(7,0,1,3,2),(7,0,7,3,2),
      (5,2,1,1,2),(5,2,1,7,2),(5,2,7,1,2),(5,2,7,7,2),
      (11,4,1,1,2),(11,4,1,7,2),(11,4,7,1,2),(11,4,7,7,2)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, he, and_true]
  have h1 : b % 12 = 1 ∨ b % 12 = 7 := by omega
  have h2 : c % 12 = 1 ∨ c % 12 = 7 ∨ c % 12 = 3 := by omega
  rcases hd with h|h|h|h <;> norm_num [h.1,h.2.1] <;> omega

/- ## A reusable distance bound and the two linear inequalities -/

theorem rotation_norm (a b c e d x y z : ℤ)
    (hd : a^2 + b^2 + c^2 + e^2 = 2*d) :
    let A := (d-c^2-e^2)*x + (b*c-a*e)*y + (b*e+a*c)*z
    let B := (b*c+a*e)*x + (d-b^2-e^2)*y + (c*e-a*b)*z
    let C := (b*e-a*c)*x + (c*e+a*b)*y + (d-b^2-c^2)*z
    A^2 + B^2 + C^2 = d^2 * (x^2 + y^2 + z^2) := by
  linear_combination ((b^2+c^2+e^2)*(x^2+y^2+z^2) - (b*x+c*y+e*z)^2) * hd

theorem rotation_distance (a b c e d x y z : ℤ)
    (hd : a^2 + b^2 + c^2 + e^2 = 2*d) :
    let A := (d-c^2-e^2)*x + (b*c-a*e)*y + (b*e+a*c)*z
    let B := (b*c+a*e)*x + (d-b^2-e^2)*y + (c*e-a*b)*z
    let C := (b*e-a*c)*x + (c*e+a*b)*y + (d-b^2-c^2)*z
    (A-d*x)^2 + (B-d*y)^2 + (C-d*z)^2 =
      2*d*((b^2+c^2+e^2)*(x^2+y^2+z^2) - (b*x+c*y+e*z)^2) := by
  linear_combination ((b^2+c^2+e^2)*(x^2+y^2+z^2) - (b*x+c*y+e*z)^2) * hd

/-- A strict margin for a linear inequality transfers across a near-dilation. -/
theorem line_margin (d r N L T i j k U V W : ℤ)
    (hd : 0 < d) (hL : 0 < L)
    (hmargin : 2*r*(i^2+j^2+k^2)*N < d*L^2)
    (herr : U^2+V^2+W^2 ≤ 2*d*r*N) (hT : T - d*L = i*U + j*V + k*W) :
    0 < T := by
  have hc : (T - d*L)^2 ≤ (i^2+j^2+k^2)*(U^2+V^2+W^2) := by
    nlinarith only [congrArg (fun t : ℤ => t^2) hT,
      sq_nonneg (i*V-j*U), sq_nonneg (i*W-k*U), sq_nonneg (j*W-k*V)]
  have he : (T-d*L)^2 < (d*L)^2 := by
    nlinarith only [hc, mul_le_mul_of_nonneg_left herr (show 0 ≤ i^2+j^2+k^2 by positivity),
      mul_lt_mul_of_pos_left hmargin hd]
  nlinarith only [he, mul_pos hd hL]

/-- The same integer rotation works simultaneously for all linear forms
whose positive value dominates the displacement bound. -/
theorem rotation_transfer (d a b c e x y z : ℤ)
    (hd : 0 < d) (hq : a^2 + b^2 + c^2 + e^2 = 2*d) :
    let A := (d-c^2-e^2)*x + (b*c-a*e)*y + (b*e+a*c)*z
    let B := (b*c+a*e)*x + (d-b^2-e^2)*y + (c*e-a*b)*z
    let C := (b*e-a*c)*x + (c*e+a*b)*y + (d-b^2-c^2)*z
    A^2+B^2+C^2 = d^2*(x^2+y^2+z^2) ∧
      ∀ i j k : ℤ, 0 < i*x+j*y+k*z →
        2*(b^2+c^2+e^2)*(i^2+j^2+k^2)*(x^2+y^2+z^2) < d*(i*x+j*y+k*z)^2 →
        0 < i*A+j*B+k*C := by
  intro A B C
  have herr : (A-d*x)^2+(B-d*y)^2+(C-d*z)^2 ≤ 2*d*(b^2+c^2+e^2)*(x^2+y^2+z^2) :=
    (rotation_distance a b c e d x y z hq).trans_le (by
      nlinarith only [mul_nonneg hd.le (sq_nonneg (b*x+c*y+e*z))])
  exact ⟨rotation_norm a b c e d x y z hq, fun i j k hL hmargin =>
    line_margin d _ _ _ _ i j k _ _ _ hd hL hmargin herr (by ring)⟩

/-- Two prescribed half-spaces for the cubic lattice of A160324. -/
theorem rotate_in_cone (d a b c e x y z : ℤ)
    (hd : 0 < d) (hq : a^2 + b^2 + c^2 + e^2 = 2*d)
    (hr : 40*(b^2+c^2+e^2) < d)
    (hY : 0 < x+z) (hV : 0 < x+2*y-z)
    (hy : x^2+y^2+z^2 ≤ 10*(x+z)^2)
    (hv : 3*(x^2+y^2+z^2) ≤ 10*(x+2*y-z)^2) :
    let A := (d-c^2-e^2)*x + (b*c-a*e)*y + (b*e+a*c)*z
    let B := (b*c+a*e)*x + (d-b^2-e^2)*y + (c*e-a*b)*z
    let C := (b*e-a*c)*x + (c*e+a*b)*y + (d-b^2-c^2)*z
    0 < A+C ∧ 0 < A+2*B-C ∧ A^2+B^2+C^2 = d^2*(x^2+y^2+z^2) := by
  intro A B C
  have base := rotation_transfer d a b c e x y z hd hq
  have H := base.2
  have hr0 : 0 ≤ b^2+c^2+e^2 := by positivity
  have hy' := H 1 0 1 (by simpa using hY) (by
    nlinarith only [mul_le_mul_of_nonneg_left hy hr0, mul_lt_mul_of_pos_right hr (sq_pos_of_pos hY)])
  have hv' := H 1 2 (-1) (by linarith only [hV]) (by
    nlinarith only [mul_le_mul_of_nonneg_left hv hr0, mul_lt_mul_of_pos_right hr (sq_pos_of_pos hV)])
  exact ⟨by simpa only [one_mul, zero_mul, add_zero] using hy',
    by simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using hv', base.1⟩

/-- Choose an order and signs with uniform distance from both walls. -/
theorem choose_in_cone (P : ℤ → ℤ → ℤ → Prop) (s t u : ℤ)
    (hs : 0 < s) (hst : t ≤ s) (htu : u ≤ t) (hu : 0 ≤ u)
    (h : P s t u ∨ (P t s u ∧ (P s u t ∨ P s t (-u) ∨ P s u (-t)))) :
    ∃ x y z : ℤ, P x y z ∧ x^2+y^2+z^2 = s^2+t^2+u^2 ∧
      0 < x+z ∧ 0 < x+2*y-z ∧ x^2+y^2+z^2 ≤ 10*(x+z)^2 ∧
      3*(x^2+y^2+z^2) ≤ 10*(x+2*y-z)^2 := by
  have hn : s^2+t^2+u^2 ≤ 3*s^2 := by
    nlinarith [sq_le_sq₀ (hu.trans htu) hs.le |>.mpr hst, sq_le_sq₀ hu hs.le |>.mpr (htu.trans hst)]
  have large : 3*(t+u) ≥ s → s^2+t^2+u^2 ≤ 10*(t+u)^2 :=
    fun hh => by nlinarith only [mul_nonneg (hu.trans htu) hu,
      (sq_le_sq₀ hs.le (hs.le.trans hh)).mpr hh]
  have small : 3*(t+u) ≤ s → ∀ w : ℤ, 2*s ≤ 3*w →
      3*(s^2+t^2+u^2) ≤ 10*w^2 :=
    fun h1 w h2 => by nlinarith only [mul_nonneg (hu.trans htu) hu, sq_nonneg s,
      (sq_le_sq₀ (show 0 ≤ 3*(t+u) by omega) hs.le).mpr h1,
      (sq_le_sq₀ (show 0 ≤ 2*s by omega) (show 0 ≤ 3*w by omega)).mpr h2]
  have fit : ∀ w : ℤ, s ≤ w → 3*(s^2+t^2+u^2) ≤ 10*w^2 :=
    fun w hw => by nlinarith only [hn, sq_nonneg s, (sq_le_sq₀ hs.le (hs.le.trans hw)).mpr hw]
  exact h.elim
    (fun hp => ⟨s,t,u,hp,rfl,by omega,by omega,
      by nlinarith only [fit (s+u) (by omega), sq_nonneg (s+u)], fit _ (by omega)⟩)
    (fun h' => if ht : 3*(t+u) ≥ s then
      ⟨t,s,u,h'.1,by ring,by omega,by omega,by linarith only [large ht],
        by linarith only [fit (t+2*s-u) (by omega)]⟩
    else
      let ok := small (by omega)
      h'.2.elim
        (fun hp => ⟨s,u,t,hp,by ring,by omega,by omega,
          by nlinarith only [ok (s+t) (by omega), sq_nonneg (s+t)],
          by linarith only [ok (s+2*u-t) (by omega)]⟩)
        (fun h'' => h''.elim
          (fun hp => ⟨s,t,-u,hp,by ring,by omega,by omega,
            by nlinarith only [ok (s-u) (by omega), sq_nonneg (s-u)],
            by linarith only [ok (s+2*t+u) (by omega)]⟩)
          (fun hp => ⟨s,u,-t,hp,by ring,by omega,by omega,
            by nlinarith only [ok (s-t) (by omega), sq_nonneg (s-t)],
            by linarith only [ok (s+2*u+t) (by omega)]⟩)))

/- ## The full modular calculation and its lift -/


lemma even_recover (d r A B C : ℤ) (hn : r % 12 = 2) (he : A^2+B^2+C^2=d^2*r)
    (h : (A+C) % 3=2 ∧ (A-B-C) % 3=0 ∧ (A+2*B-C) % 4=1) :
    (A+C) % 6=5 ∧ (A-B-C) % 6=0 ∧ (A+2*B-C) % 12=9 := by
  have par (x : ℤ) : x^2 % 2 = x % 2 := by
    rw [sq,Int.mul_emod]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h|h <;> rw [h] <;> decide
  have ha := par A
  have hb := par B
  have hc := par C
  have h₀ : (A^2+B^2+C^2) % 2=0 := by
    rw [he,Int.mul_emod,show r % 2=0 by omega,mul_zero]
    decide
  omega

/-- The sign and permutation search may be run on any representatives modulo 12. -/
theorem lift_signs (d a b c e x y z X Y Z : ℤ)
    (hx : X ≡ x [ZMOD 12]) (hy : Y ≡ y [ZMOD 12]) (hz : Z ≡ z [ZMOD 12]) :
    let valid := fun (D S X' Y' Z' B C E : ℤ) =>
      let U := (D-C^2-E^2)*X' + (B*C-S*E)*Y' + (B*E+S*C)*Z'
      let V := (B*C+S*E)*X' + (D-B^2-E^2)*Y' + (C*E-S*B)*Z'
      let W := (B*E-S*C)*X' + (C*E+S*B)*Y' + (D-B^2-C^2)*Z'
      (U+W) % 3 = 2 ∧ (U-V-W) % 3 = 0 ∧ (U+2*V-W) % 4 = 1
    (∃ p ∈ [(b % 12,c % 12,e % 12),(b % 12,e % 12,c % 12),(c % 12,b % 12,e % 12),
        (c % 12,e % 12,b % 12),(e % 12,b % 12,c % 12),(e % 12,c % 12,b % 12)],
      ∃ i ∈ [1,-1], ∃ j ∈ [1,-1], ∃ k ∈ [1,-1],
        valid (d % 12) (a % 12) X Y Z (i*p.1) (j*p.2.1) (k*p.2.2)) →
    ∃ B C E : ℤ, B^2+C^2+E^2 = b^2+c^2+e^2 ∧ valid d a x y z B C E := by
  rintro valid ⟨p,hp,i,hi,j,hj,k,hk,h⟩
  obtain ⟨⟨u,v,w⟩, hmem, heq⟩ := List.mem_map.mp
    (show p ∈ [(b,c,e),(b,e,c),(c,b,e),(c,e,b),(e,b,c),(e,c,b)].map
      (fun q => (q.1 % 12,q.2.1 % 12,q.2.2 % 12)) from hp)
  have hnorm : (i*u)^2+(j*v)^2+(k*w)^2 = b^2+c^2+e^2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem hi hj hk
    simp only [mul_pow, show i^2 = 1 by rcases hi with rfl | rfl <;> norm_num,
      show j^2 = 1 by rcases hj with rfl | rfl <;> norm_num,
      show k^2 = 1 by rcases hk with rfl | rfl <;> norm_num, one_mul]
    rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 <;> simp only [h0.1,h0.2.1,h0.2.2] <;> ring
  have pass (U V W U' V' W' : ℤ)
      (hu : U ≡ U' [ZMOD 12]) (hv : V ≡ V' [ZMOD 12]) (hw : W ≡ W' [ZMOD 12])
      (h0 : (U+W) % 3 = 2 ∧ (U-V-W) % 3 = 0 ∧ (U+2*V-W) % 4 = 1) :
      (U'+W') % 3 = 2 ∧ (U'-V'-W') % 3 = 0 ∧ (U'+2*V'-W') % 4 = 1 :=
    ⟨((hu.add hw).of_dvd (by decide : (3:ℤ) ∣ 12)).eq.symm.trans h0.1,
      (((hu.sub hv).sub hw).of_dvd (by decide : (3:ℤ) ∣ 12)).eq.symm.trans h0.2.1,
      (((hu.add (hv.mul_left 2)).sub hw).of_dvd (by decide : (4:ℤ) ∣ 12)).eq.symm.trans h0.2.2⟩
  subst p
  refine ⟨i*u,j*v,k*w,hnorm,pass _ _ _ _ _ _ ?_ ?_ ?_ h⟩ <;>
    gcongr <;> exact Int.mod_modEq _ _

/-- Quaternion criterion. The inequalities only involve its squared lengths. -/
theorem cubic_multiplier (d a b c e s t u : ℤ)
    (hd : 0 < d) (hnorm : a^2+b^2+c^2+e^2 = 2*d)
    (hr : 40*(b^2+c^2+e^2) < d)
    (hq : (d % 12,a % 12,b % 12,c % 12,e % 12) ∈
      [(1,6,1,3,2),(1,6,7,3,2),(7,0,1,3,2),(7,0,7,3,2),
      (5,2,1,1,2),(5,2,1,7,2),(5,2,7,1,2),(5,2,7,7,2),
      (11,4,1,1,2),(11,4,1,7,2),(11,4,7,1,2),(11,4,7,7,2)])
    (hs : 0 < s) (hst : t ≤ s) (htu : u ≤ t) (hu : 0 ≤ u)
    (hn : (s^2+t^2+u^2) % 12 = 2) :
    ∃ A B C : ℤ, A^2+B^2+C^2 = d^2*(s^2+t^2+u^2) ∧
      0 < A+C ∧ 0 < A+2*B-C ∧ (A+C) % 6 = 5 ∧ (A-B-C) % 6 = 0 ∧
        (A+2*B-C) % 12 = 9 := by
  have h0 := residue_test hq s t u hn
  have hm (x : ℤ) : x ≡ x [ZMOD 12] := Int.ModEq.refl _
  obtain ⟨x,y,z,⟨i,j,k,hijk,htest⟩,heq,hY,hV,hy,hv⟩ :=
    choose_in_cone (fun x y z => ∃ i j k : ℤ,
      i^2+j^2+k^2 = b^2+c^2+e^2 ∧
      let A := (d-j^2-k^2)*x + (i*j-a*k)*y + (i*k+a*j)*z
      let B := (i*j+a*k)*x + (d-i^2-k^2)*y + (j*k-a*i)*z
      let C := (i*k-a*j)*x + (j*k+a*i)*y + (d-i^2-j^2)*z
      (A+C) % 3 = 2 ∧ (A-B-C) % 3 = 0 ∧ (A+2*B-C) % 4 = 1)
      s t u hs hst htu hu (h0.imp
        (lift_signs d a b c e _ _ _ _ _ _ (hm s) (hm t) (hm u))
        (And.imp (lift_signs d a b c e _ _ _ _ _ _ (hm t) (hm s) (hm u))
          (Or.imp (lift_signs d a b c e _ _ _ _ _ _ (hm s) (hm u) (hm t))
            (Or.imp (lift_signs d a b c e _ _ _ _ _ _ (hm s) (hm t) (hm u).neg)
              (lift_signs d a b c e _ _ _ _ _ _ (hm s) (hm u) (hm t).neg)))))
  have hout := rotate_in_cone d a i j k x y z hd (by linarith only [hijk,hnorm])
    (by linarith only [hijk,hr]) hY hV hy hv
  have he := hout.2.2.trans (congrArg (fun N => d^2*N) heq)
  exact ⟨_, _, _, he, hout.1, hout.2.1, even_recover _ _ _ _ _ hn he htest⟩

/- ## The uniform theorem and the two remaining hypotheses -/

/-- For a given remainder, put its three-square representation in the required classes. -/
theorem quaternion_entries (d a r : ℕ) (hr8 : r % 8 = 6)
    (hd : (d % 12 = 1 ∧ a % 12 = 6 ∧ r % 3 = 2) ∨ (d % 12 = 7 ∧ a % 12 = 0 ∧ r % 3 = 2) ∨
       (d % 12 = 5 ∧ a % 12 = 2 ∧ r % 3 = 0) ∨ (d % 12 = 11 ∧ a % 12 = 4 ∧ r % 3 = 0)) :
    ∃ b c e : ℤ, b^2+c^2+e^2 = r ∧
    ((d:ℤ) % 12,(a:ℤ) % 12,b % 12,c % 12,e % 12) ∈
      [(1,6,1,3,2),(1,6,7,3,2),(7,0,1,3,2),(7,0,7,3,2),
      (5,2,1,1,2),(5,2,1,7,2),(5,2,7,1,2),(5,2,7,7,2),
      (11,4,1,1,2),(11,4,1,7,2),(11,4,7,1,2),(11,4,7,7,2)] := by
  obtain ⟨x,y,z,h⟩ := Seed.three_squares_two_mod_four r (by omega)
  have he : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 = r := by exact_mod_cast h
  obtain ⟨i,j,k,he',hi,hj,hk⟩ := order_squares x y z (by omega)
  obtain ⟨u,v,w,huv,hu,hv,hw,hw3⟩ := fix_even i j k hi hj hk (by omega)
  obtain ⟨b,c,e,hq,hb,he0,hc⟩ := normalize_norm u v w hu hv hw hw3 (by omega)
  exact ⟨b,c,e,by omega,in_table d a r b c e hb he0 (by omega) (by exact_mod_cast hd)⟩

theorem seed_ordered (m : ℕ) (hm : m % 6 = 1) :
    ∃ s t u : ℤ, 0 < s ∧ t ≤ s ∧ u ≤ t ∧ 0 ≤ u ∧ s^2+t^2+u^2 = 2*(m:ℤ) := by
  obtain ⟨x,y,z,h⟩ := Seed.three_squares_two_mod_four (2*m) (by omega)
  have hp : 0 < x ∨ 0 < y ∨ 0 < z := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0.1, Nat.eq_zero_of_le_zero h0.2.1,
      Nat.eq_zero_of_le_zero h0.2.2] at h
    omega
  have hh : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 = 2*(m:ℤ) := by exact_mod_cast h
  exact if h1 : y ≤ x ∧ z ≤ x then
      if h2 : z ≤ y then ⟨x,y,z,by omega,by omega,by omega,by omega,hh⟩
      else ⟨x,z,y,by omega,by omega,by omega,by omega,by linarith only [hh]⟩
    else if h2 : z ≤ y then
      if h3 : z ≤ x then ⟨y,x,z,by omega,by omega,by omega,by omega,by linarith only [hh]⟩
      else ⟨y,z,x,by omega,by omega,by omega,by omega,by linarith only [hh]⟩
    else if h3 : y ≤ x then ⟨z,x,y,by omega,by omega,by omega,by omega,by linarith only [hh]⟩
    else ⟨z,y,x,by omega,by omega,by omega,by omega,by linarith only [hh]⟩

theorem from_cubic (n : ℕ) (A B C : ℤ) (hn : A^2+B^2+C^2 = 12*(n:ℤ)+2)
    (hy : 0 < A+C) (hz : 0 < A+2*B-C)
    (h1 : (A+C) % 6 = 5) (h2 : (A-B-C) % 6 = 0) (h3 : (A+2*B-C) % 12 = 9) :
    0 < Polygonal456.count n := by
  let x := (A-B-C)/6
  let y := (A+C+1)/6
  let z := (A+2*B-C+3)/12
  apply of_quadrant (x:=x) (y:=y) (z:=z) (by omega) (by omega)
  linarith only [hn, congrArg (fun t : ℤ => t^2) (show 6*x = A-B-C by omega),
    congrArg (fun t : ℤ => t^2) (show 6*y-1 = A+C by omega),
    congrArg (fun t : ℤ => t^2) (show 3*(4*z-1) = A+2*B-C by omega)]

theorem square_quotient (d n : ℕ) (h : d^2 ∣ 6*n+1) :
    ∃ m : ℕ, d^2 % 6 = 1 ∧ m % 6 = 1 ∧ 6*n+1 = d^2*m := by
  obtain ⟨m,hm⟩ := h
  have test : ∀ i j : Fin 6, (i.val^2 % 6*(j.val % 6)) % 6 = 1 →
      i.val^2 % 6 = 1 ∧ j.val = 1 := by decide +kernel
  have hr : (d^2*m) % 6 = 1 := by omega
  rw [Nat.mul_mod, Nat.pow_mod] at hr
  have h0 := test ⟨d % 6,by omega⟩ ⟨m % 6,by omega⟩ (by simpa only [Nat.mod_mod] using hr)
  exact ⟨m, (Nat.pow_mod d 2 6).trans h0.1, h0.2, hm⟩

/-- A sufficient test for every multiplier, including those below the uniform bound. -/
theorem multiplier_test (d a r n : ℕ) (he : a^2+r = 2*d)
    (hr : 40*r < d) (hr8 : r % 8 = 6)
    (hd : (d % 12 = 1 ∧ a % 12 = 6 ∧ r % 3 = 2) ∨ (d % 12 = 7 ∧ a % 12 = 0 ∧ r % 3 = 2) ∨
       (d % 12 = 5 ∧ a % 12 = 2 ∧ r % 3 = 0) ∨ (d % 12 = 11 ∧ a % 12 = 4 ∧ r % 3 = 0))
    (h : d^2 ∣ 6*n+1) : 0 < Polygonal456.count n := by
  obtain ⟨m,_,hm,hdiv⟩ := square_quotient d n h
  obtain ⟨s,t,u,hs,hst,htu,hu,hn⟩ := seed_ordered m hm
  obtain ⟨b,c,e,hq,hclass⟩ := quaternion_entries d a r hr8 hd
  have ha : (a:ℤ)^2+r = 2*(d:ℤ) := by exact_mod_cast he
  obtain ⟨A,B,C,hrot,hy,hz,h1,h2,h3⟩ :=
    cubic_multiplier d a b c e s t u (by omega) (by linarith only [hq,ha])
      (by omega) hclass hs hst htu hu (by omega)
  have hh : 6*(n:ℤ)+1 = (d:ℤ)^2*m := by exact_mod_cast hdiv
  exact from_cubic n A B C (by linear_combination hrot + (d:ℤ)^2 * hn - 2 * hh) hy hz h1 h2 h3

/-- All sufficiently large square multipliers work. No restriction on the quotient. -/
theorem large_multiplier (d n : ℕ) (hbig : 1843200 ≤ d) (h : d^2 ∣ 6*n+1) :
    0 < Polygonal456.count n := by
  obtain ⟨_,hd,_,_⟩ := square_quotient d n h
  obtain ⟨a,r,he,hr,h8,hres⟩ := choose_scalar d hd hbig
  exact multiplier_test d a r n he hr h8 hres h

end SquareTransfer
end

section
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from Ranbaixin, Square divisors and nonnegative square–pentagonal–hexagonal
-- representations, https://github.com/Ranbaixin/a160324-square-divisors
-- Revision 844d0c67589e03e1e88839d57ec3409f386eb1bb.
-- Changes for this proof include the port to version 4.36, consolidation of modules,
-- use of the community three-square theorem and the count supplied by Reduction.

namespace SquareTransfer

open SquareDivisorCount (of_quadrant)
/- ## Replacing the representation while holding p + q fixed -/

/-- A nonzero binary norm has a representation primitive at three.
There is no odd-coordinate hypothesis here. -/
theorem primitive_binary (u v : ℤ) (hpos : 0 < u^2+2*v^2) :
    ∃ i j : ℤ, i^2+2*j^2 = u^2+2*v^2 ∧ i % 2 = u % 2 ∧
      (i % 3 ≠ 0 ∨ j % 3 ≠ 0) := by
  by_cases h : u % 3 = 0 ∧ v % 3 = 0
  · have h9 : 9*((u/3)^2+2*(v/3)^2) = u^2+2*v^2 := by
      nlinarith only [congrArg (fun x : ℤ => x^2) (show 3*(u/3) = u by omega),
        congrArg (fun x : ℤ => x^2) (show 3*(v/3) = v by omega)]
    obtain ⟨i,j,he,hi,hij⟩ := primitive_binary (u/3) (v/3) (by omega)
    exact if hh : (2*i-j) % 3 ≠ 0 then
      ⟨i+4*j, 2*i-j, by linarith only [he,h9], by omega, Or.inr hh⟩
    else
      ⟨i-4*j, 2*i+j, by linarith only [he,h9], by omega, by omega⟩
  · exact ⟨u,v,rfl,rfl,by omega⟩
termination_by (u^2+2*v^2).toNat
decreasing_by omega

/-- Two rational linear cuts imply the curved inequality needed after descent. -/
theorem narrow_bound (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h1 : 10*r ≤ 7*(p+q)) (h2 : 5*r ≤ 8*q) : r^2 ≤ 2*p*q := by
  by_cases h : 7*p ≤ 9*q
  · have h3 : (7*(p-q))^2 ≤ (2*q)^2 :=
      (sq_le_sq₀ (by omega) (by omega)).mpr (by omega)
    have h4 : (10*r)^2 ≤ (7*(p+q))^2 := (sq_le_sq₀ (by omega) (by omega)).mpr h1
    nlinarith only [h3,h4,mul_nonneg hq (sub_nonneg.mpr hp)]
  · have h3 : (5*r)^2 ≤ (8*q)^2 := (sq_le_sq₀ (by omega) (by omega)).mpr h2
    nlinarith only [h3,mul_nonneg hq (show 0 ≤ 7*p-9*q by omega),sq_nonneg q]

private theorem arrange (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (x^2+y^2+z^2) % 12 = 2) :
    ∃ p q r : ℤ, q ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ p % 3 ≠ 0 ∧ q % 3 ≠ 0 ∧ r % 3 = 0 ∧
      p^2+q^2+r^2 = x^2+y^2+z^2 ∧
      ∀ P : ℤ → Prop, P p → P q → P r → P x ∧ P y ∧ P z := by
  have h3 : (x^2+y^2+z^2) % 3 = 2 := by omega
  have hset : (x % 3 ≠ 0 ∧ y % 3 ≠ 0 ∧ z % 3 = 0) ∨
      (x % 3 ≠ 0 ∧ z % 3 ≠ 0 ∧ y % 3 = 0) ∨ (y % 3 ≠ 0 ∧ z % 3 ≠ 0 ∧ x % 3 = 0) := by
    have ex := square_three x
    have ey := square_three y
    have ez := square_three z
    split_ifs at ex ey ez <;> omega
  rcases hset with a|a|a
  · exact if hxy : y ≤ x then ⟨x,y,z,hxy,hy,hz,a.1,a.2.1,a.2.2,rfl,fun _ a b c => ⟨a,b,c⟩⟩
    else ⟨y,x,z,by omega,hx,hz,a.2.1,a.1,a.2.2,by ring,fun _ a b c => ⟨b,a,c⟩⟩
  · exact if hxz : z ≤ x then ⟨x,z,y,hxz,hz,hy,a.1,a.2.1,a.2.2,by ring,fun _ a b c => ⟨a,c,b⟩⟩
    else ⟨z,x,y,by omega,hx,hy,a.2.1,a.1,a.2.2,by ring,fun _ a b c => ⟨b,c,a⟩⟩
  · exact if hyz : z ≤ y then ⟨y,z,x,hyz,hz,hx,a.1,a.2.1,a.2.2,by ring,fun _ a b c => ⟨c,a,b⟩⟩
    else ⟨z,y,x,by omega,hy,hx,a.2.1,a.1,a.2.2,by ring,fun _ a b c => ⟨c,b,a⟩⟩

/-- If every missed point has the same two nonzero residues and satisfies
the two cuts, then a miss forces a diagonal representation. -/
theorem change_seed (d e : ℤ)
    (cover : ∀ p q r : ℤ, q ≤ p → 0 ≤ q → 0 ≤ r → (p^2+q^2+r^2) % 12 = 2 →
      p % 3 ≠ 0 → q % 3 ≠ 0 → r % 3 = 0 → (∃ A B C : ℤ, A^2+B^2+C^2 = d^2*(p^2+q^2+r^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
        (A+C) % 6 = 5 ∧ (A-B-C) % 6 = 0 ∧ (A+2*B-C) % 12 = 9) ∨ (p % 3 = e ∧ q % 3 = e ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q))
    (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : (x^2+y^2+z^2) % 12 = 2) (hmiss : ¬(∃ A B C : ℤ, A^2+B^2+C^2 = d^2*(x^2+y^2+z^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
        (A+C) % 6 = 5 ∧ (A-B-C) % 6 = 0 ∧ (A+2*B-C) % 12 = 9)) :
    ∃ k : ℤ, 0 ≤ k ∧ x^2+y^2+z^2 = 2*k^2 ∧ (z = 0 ∨ z = k) := by
  let Allowed (e t : ℤ) : Prop := t % 3 = 0 ∨ t % 3 = e
  let N := x^2+y^2+z^2
  have restrict (p q r : ℤ) (hp : q ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
      (hp3 : p % 3 ≠ 0) (hq3 : q % 3 ≠ 0) (hr3 : r % 3 = 0) (hn : p^2+q^2+r^2 = N) :
      (p % 3 = e ∧ q % 3 = e ∧ 10*r ≤ 7*(p+q) ∧ 5*r ≤ 8*q) :=
    (cover p q r hp hq hr (by rw [hn]; exact h) hp3 hq3 hr3).resolve_left (by rw [hn]; exact hmiss)
  have allPts (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hn : a^2+b^2+c^2 = N) : Allowed e a ∧ Allowed e b ∧ Allowed e c := by
    obtain ⟨p,q,r,hp,hq,hr,hp3,hq3,hr3,hv,ht⟩ := arrange a b c ha hb hc (by rw [hn]; exact h)
    obtain ⟨h1,h2,_,_⟩ := restrict p q r hp hq hr hp3 hq3 hr3 (hv.trans hn)
    exact ht (Allowed e) (Or.inr h1) (Or.inr h2) (Or.inl hr3)
  obtain ⟨p,q,r,hp,hq,hr,hp3,hq3,hr3,hn,hperm⟩ := arrange x y z hx hy hz h
  obtain ⟨hp',hq',h1,h2⟩ := restrict p q r hp hq hr hp3 hq3 hr3 hn
  have hb := narrow_bound p q r hp hq hr h1 h2
  by_cases hzero : p = q ∧ r = 0
  · exact ⟨p,by omega,by rw [← hn,hzero.1,hzero.2]; ring,
      (hperm (fun v => v = 0 ∨ v = p) (Or.inr rfl) (Or.inr hzero.1.symm) (Or.inl hzero.2)).2.2⟩
  have hpos : 0 < (p-q)^2+2*r^2 := by
    rcases not_and_or.mp hzero with hne|hne
    · nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),sq_nonneg r]
    · nlinarith only [sq_nonneg (p-q),sq_pos_of_ne_zero hne]
  obtain ⟨i,j,hi,hpar,hprim⟩ := primitive_binary (p-q) r hpos
  have hi3 : i % 3 ≠ 0 := by
    have hx3 := square_three (p-q)
    have hr' := square_three r
    have hj3 := square_three j
    have hi' := square_three i
    split_ifs at hx3 hr' hj3 hi' <;> omega
  have hsize : |i| ≤ p+q := by
    apply (sq_le_sq₀ (abs_nonneg _) (by omega : 0 ≤ p+q)).mp
    rw [sq_abs]
    nlinarith only [hi,hb,sq_nonneg j]
  rw [abs_le] at hsize
  let a := (p+q+i)/2
  let b := (p+q-i)/2
  have ha : 2*a = p+q+i := by unfold a; omega
  have hbb : 2*b = p+q-i := by unfold b; omega
  have ha2 : (2*a)^2 = (p+q+i)^2 := congrArg (·^2) ha
  have hb2 : (2*b)^2 = (p+q-i)^2 := congrArg (·^2) hbb
  have hnew : a^2+b^2+|j|^2 = N := by
    rw [sq_abs]
    change _ = x^2+y^2+z^2
    linarith only [ha2,hb2,hi,hn]
  obtain ⟨hA,hB,_⟩ := allPts a b |j| (by omega) (by omega) (abs_nonneg _) hnew
  unfold Allowed at hA hB
  omega
/- ## An off-diagonal representation of twice any admissible nontrivial square -/

/-- A half-turn about (x,y,z) applied to (1,1,0), scaled by p.
The third component is positive and is not divisible by p. -/
theorem prime_off_axis (p : ℕ) (hp : p.Prime) (hl : 5 ≤ p) :
    ∃ X Y Z : ℤ, 0 ≤ X ∧ 0 ≤ Y ∧ 0 < Z ∧ Z ≠ p ∧
      X^2+Y^2+Z^2 = 2*(p:ℤ)^2 := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨a,b,c,h⟩ := Seed.three_squares_two_mod_four (2*p) (by omega)
  have ns (w : ℕ) : w^2 ≠ 2*p := by
    intro hf
    have hd := hp.dvd_of_dvd_pow (show p ∣ w^2 from hf.symm ▸ dvd_mul_left p 2)
    have hw := Nat.le_of_dvd (by by_contra! h0; simp [show w = 0 by omega] at hf; omega : 0 < w) hd
    nlinarith
  obtain ⟨x,y,z,hs,hz,ht⟩ : ∃ x y z : ℕ, 0 < x+y ∧ 0 < z ∧ x^2+y^2+z^2 = 2*p := by
    by_cases hc : c = 0
    · subst c
      simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero] at h
      have ha : 0 < a := by
        by_contra! ha
        exact ns b (by simpa [show a = 0 by omega] using h)
      have hb : 0 < b := by
        by_contra! hb
        exact ns a (by simpa [show b = 0 by omega] using h)
      exact ⟨a,0,b,by omega,hb,by simpa using h⟩
    · exact ⟨a,b,c,by
        by_contra! hab
        exact ns c (by simpa [show a = 0 by omega,show b = 0 by omega] using h),by omega,h⟩
  have hz' : z < p := by nlinarith
  have hs' : x+y < p := by
    have hh : (x+y)^2 ≤ 4*p := by nlinarith [sq_nonneg ((x:ℤ)-y)]
    nlinarith
  have hne : z*(x+y) ≠ p := by
    intro he
    rcases hp.dvd_mul.mp (dvd_of_eq he.symm) with hd|hd
    · exact (not_le.mpr hz') (Nat.le_of_dvd hz hd)
    · exact (not_le.mpr hs') (Nat.le_of_dvd hs hd)
  have hn : (x:ℤ)^2+y^2+z^2 = 2*(p:ℤ) := by exact_mod_cast ht
  refine ⟨|(x:ℤ)*(x+y)-p|, |(y:ℤ)*(x+y)-p|, (z:ℤ)*(x+y),
    abs_nonneg _, abs_nonneg _, by exact_mod_cast Nat.mul_pos hz hs, by exact_mod_cast hne, ?_⟩
  simp only [sq_abs]
  linear_combination ((x:ℤ)+y)^2 * hn

/-- The off-axis property survives rescaling by every positive integer. -/
theorem square_off_axis (k : ℕ) (hk : 1 < k) (h6 : k^2 % 6 = 1) :
    ∃ X Y Z : ℤ, 0 ≤ X ∧ 0 ≤ Y ∧ 0 < Z ∧ Z ≠ k ∧
      X^2+Y^2+Z^2 = 2*(k:ℤ)^2 := by
  obtain ⟨p,hp,j,hj⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hl : 5 ≤ p := by
    have lo := hp.two_le
    by_contra! h0
    rw [hj, mul_pow] at h6
    have hh : p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases hh with rfl|rfl|rfl <;> norm_num at h6 <;> omega
  obtain ⟨X,Y,Z,hX,hY,hZ,hn,he⟩ := prime_off_axis p hp hl
  have hj0 : (0:ℤ) < j := by
    by_contra! h0
    simp [show j = 0 by omega] at hj
    omega
  have hcast : (k:ℤ) = p*(j:ℤ) := by exact_mod_cast hj
  refine ⟨X*j,Y*j,Z*j, by positivity, by positivity, by positivity, ?_, ?_⟩
  · rw [hcast]
    exact fun h => hn (mul_right_cancel₀ hj0.ne' h)
  · rw [hcast]
    linear_combination (j:ℤ)^2 * he

/-- The two exceptions to the angular test work for EVERY quotient. -/
theorem special_multiplier (d n : ℕ) (hd : d = 5 ∨ d = 11) (h : d^2 ∣ 6*n+1) :
    0 < Polygonal456.count n := by
  obtain ⟨m,_,hm,he⟩ := square_quotient d n h
  by_cases hunit : m = 1
  · subst m
    rcases hd with rfl|rfl
    · have hn : n = 4 := by norm_num at he; omega
      subst n
      exact of_quadrant (x:=2) (y:=0) (z:=0) (by decide) (by decide) (by norm_num)
    · have hn : n = 20 := by norm_num at he; omega
      subst n
      exact of_quadrant (x:=2) (y:=1) (z:=3) (by decide) (by decide) (by norm_num)
  by_cases hit : (∃ A B C : ℤ, A^2+B^2+C^2 = (d:ℤ)^2*(2*m) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
        (A+C) % 6 = 5 ∧ (A-B-C) % 6 = 0 ∧ (A+2*B-C) % 12 = 9)
  · obtain ⟨A,B,C,hN,h1,h2,h3,h4,h5⟩ := hit
    have hh : 6*(n:ℤ)+1 = (d:ℤ)^2*m := by exact_mod_cast he
    exact from_cubic n A B C (by linear_combination hN - 2 * hh) h1 h2 h3 h4 h5
  have diagonal (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
      (hv : x^2+y^2+z^2 = 2*m) : ∃ k : ℤ, 0 ≤ k ∧ (m:ℤ) = k^2 ∧ (z = 0 ∨ z = k) := by
    have hh : ¬ (∃ A B C : ℤ, A^2+B^2+C^2 = (d:ℤ)^2*(x^2+y^2+z^2) ∧ 0 < A+C ∧ 0 < A+2*B-C ∧
        (A+C) % 6 = 5 ∧ (A-B-C) % 6 = 0 ∧ (A+2*B-C) % 12 = 9) := by rwa [hv]
    have hall : ∃ k : ℤ, 0 ≤ k ∧ x^2+y^2+z^2 = 2*k^2 ∧ (z = 0 ∨ z = k) := by
      rcases hd with rfl|rfl
      · exact change_seed 5 1 (smallRegions region5_0 region5_1 region5_2) x y z hx hy hz (by omega) hh
      · exact change_seed 11 2 (smallRegions region11_0 region11_1 region11_2) x y z hx hy hz (by omega) hh
    obtain ⟨k,hk,heq,hz'⟩ := hall
    exact ⟨k,hk,by omega,hz'⟩
  obtain ⟨s,t,u,hs,hst,htu,hu,hn⟩ := seed_ordered m hm
  obtain ⟨k,hk,hk2,_⟩ := diagonal s t u hs.le (by omega) hu hn
  have hkn : (k.toNat:ℤ) = k := by omega
  have hkm : m = k.toNat^2 := by exact_mod_cast (hk2.trans (congrArg (·^2) hkn.symm))
  have hlow : 1 < k.toNat := by
    by_contra! hh
    interval_cases k.toNat <;> simp_all
  obtain ⟨X,Y,Z,hX,hY,hZ,hnZ,hv⟩ := square_off_axis k.toNat hlow (hkm ▸ hm)
  rw [hkn] at hnZ hv
  obtain ⟨l,hl,hl2,hZ'⟩ := diagonal X Y Z hX hY hZ.le (by rw [hv,hk2])
  have hlk := (sq_eq_sq₀ hl hk).mp (hl2.symm.trans hk2)
  omega


end SquareTransfer
end

section
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from Ranbaixin, Square divisors and nonnegative square–pentagonal–hexagonal
-- representations, https://github.com/Ranbaixin/a160324-square-divisors
-- Revision 844d0c67589e03e1e88839d57ec3409f386eb1bb.
-- Changes for this proof include the port to version 4.36, consolidation of modules,
-- use of the community three-square theorem and the count supplied by Reduction.

/- Passage from the integer certificate to the exact counting function. -/

namespace SquareTransfer

theorem from_image (n : ℕ) (m : Mat) (v : Vec)
    (hn : norm3 (mulV m v) = 12*(n:ℤ)+2) (hp : passes m v)
    (hw : ∀ i, 0 ≤ dot (wall m i) v) : 0 < Polygonal456.count n := by
  rw [pass_image] at hp
  have hL := hw false
  have hV := hw true
  rw [dot_wall] at hL hV
  generalize mulV m v = y at hn hp hL hV
  obtain ⟨A,B,C⟩ := y
  simp only [qw, Bool.false_eq_true, ↓reduceIte, norm3, dot] at hL hV hn
  dsimp only at hp
  have par (x : ℤ) : (x*x) % 2 = x % 2 := by
    rw [Int.mul_emod]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h|h <;> rw [h] <;> decide
  have p := par A
  have q := par B
  have r := par C
  exact from_cubic n A B C (by simpa only [sq] using hn) (by omega) (by omega)
    (by omega) (by omega) (by omega)

theorem of_transfer (d n : ℕ) (ht : Transfer d) (h : d^2 ∣ 6*n+1) :
    0 < Polygonal456.count n := by
  obtain ⟨m,_,hm,he⟩ := square_quotient d n h
  obtain ⟨s,t,u,_,hst,htu,hu,hn⟩ := seed_ordered m hm
  have hv : norm3 (s,t,u) = 2*(m:ℤ) := by simpa only [norm3, dot, sq] using hn
  obtain ⟨M,hM,hp,hw⟩ := ht s t u hst htu hu (by omega)
  have hh : 6*(n:ℤ)+1 = (d:ℤ)^2*m := by exact_mod_cast he
  apply from_image n M (s,t,u) _ hp hw
  rw [hM, hv]
  linear_combination -2 * hh

/-- A squared prime factor works for every cofactor. -/
theorem all_multipliers (d n : ℕ) (hp : d.Prime) (h : d^2 ∣ 6*n+1) :
    0 < Polygonal456.count n := by
  have hd := hp.one_lt
  by_cases hbig : 1843200 ≤ d
  · exact large_multiplier d n hbig h
  by_cases hx : d = 5 ∨ d = 11
  · exact special_multiplier d n hx h
  obtain ⟨_,h6,_,_⟩ := square_quotient d n h
  exact of_transfer d n (bounded_transfer d hp (by omega) h6 (by omega) (by omega) (by omega)) h

theorem nonsquarefree (n : ℕ) (hs : ¬ Squarefree (6*n+1)) : 0 < Polygonal456.count n := by
  obtain ⟨d,m,he,hm⟩ := exists_sq_mul_squarefree (6*n+1)
  have hd : 1 < d := by
    by_contra! bad
    interval_cases d
    · simp at he
    · simp at he
      exact hs (he ▸ hm)
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd.ne'
  exact all_multipliers p n hp (dvd_trans (pow_dvd_pow_of_dvd hpd 2) ⟨m,he.symm⟩)

theorem counterexample_squarefree (n : ℕ) (h : Polygonal456.count n = 0) : Squarefree (6*n+1) := by
  by_contra hs
  exact (ne_of_gt (nonsquarefree n hs)) h

end SquareTransfer
end

section
namespace Polygonal456.PlaneTest.Packet
open Wire

def list157 : List Packet := [
  ⟨⟨⟨157,0,28,0x9a5622025b019b545755e49c59565926d8d9de592617823caa2799b591101219c9c5b585ae49d56595626d6ca0a9b2618e134682799c667f48149d70646765e49a66696926d6c9f69b261722cc982799d698e249300846b686ae49b69666626d8da2259261881c4562799812726073816c101311e4980d0d1226d8622c8c285750f8a1255990d3c030e1c2a0f0c0ee49912120d26d861d48c2858b3085f255900973735358120b080ab19506717b1a1789d0591d78f170bf1fb92716e07825b63737072b1947b09062017e9c065177810b0a11fb9106144a904593040705b197097b711a16c9e8711d7950e0ad1fb937b517718428c797a78b196710609201729c87d1778b080831fb94838f6a889517818280b1920a860520172a387d177753807d1fb96864f6533626a848785b19305830a2017ea40651777f3505f1fb950a8f7a040823080b09b1908305861a16ca18711d76b320531fb97058a1c343b20070406b191860a831a178a30591d771290411fb88883f808f237b8a898be48881731f29d80200801c56b200bf1c58a7330261d094e717270e4891f88811dd9b1fc621f5933388f255898115301f7a39838082e48a881f731dd711ccb61f57b218472558b1f8f8e4694431d1e1ce48b7381881dd7423868285870b06b1c58c3a123554267e383b39e48c7a878f1dd741c86828579350951c58e878d1a8a3e24858684e48d8f3a7a1dd9b204621f56d0c8712558d7a518f097766787b79e48e3a8f871dd71234b61f5851e8b92558f8f24038a5f4f8d8e8ce48f877a3a29d80200801c595200411c5738a6a5d2c692f888b89e4816f92745dd652049e1f5930c88f2557192606c910381909391b183748a6f60181a409b17781350a11fb726f0c2a4c340a6d6e6c1b828a749263167615a8a468bd168567c7074337e2a9a317675774e80926f8a6018e637ae9b6866d2b0dbc7b93784e3a1711919290b1868d6277a018da38831778b380831fb79621f286029546063611b8577938da31945d94ea4681e7ea367c7a8d98053386998f8c8ee4879377629dd8f1cc4a1f585218b92557877855780745a7576744e84628d93a01976239c9b69074a92dbc7470125a8c3d0f7271734e7c323d7820171dc9519b68652eb0dbc763d8912208b3c3f3c3e4e7d7870321a180dcd6398688516aae4c753248294d60513033314e7e70783d1a171dd9819868e4ce98e4c777847556c12277a797b4e7f3d327020168ddd639b6904b692dbc83940889418f34969597b1715d897c6018d9c883177750807d1fb818952681d388d8b888ae4737c945d5dd8f2344a1f57b1e847255825d4d825f0e195f5c5e4e72947c89631946274ea467e5825ce7c807c4c8d8665427e7d7f1b70895d94601975dd9c9b66fcb66d5bc7c808b8a255a898281831b74222d8420168e23639b66ff4a6d5bc7e2d451947526f2f2c2e1b758480221a180e336398677eea5564c7d2252634f435e2023211b7680842d1a171e278198671f326764c7f842341594b808685871b772d228020171e37519b679ed24f5bc878e3224644f008c8f8de47a96537f9dd651fc9e1f56d338712558553563e2d021c5152504e797f8e96a31675eba8a46746ea7ae7c86965f02484e30949795b17b8e7f53a01819c09b1777f0b05f1fb847f9a54529b627d7e7c1b7853968ea018e5c9ae9b679d2e4f5bc538597718d76498784864e62134754a3198e1557a46745167ae7c51476a72660414454644e461548513a6d7ea2e5f1a18c29c4a1b952139a771227181112101b638554479b986e37b1a1689dfac15d450549a507b993a565557b1604713859b9741ce5024386254b61a7572e6f7986392e2c2f2d1b659a4e5057174dfb879b693d6ab564c554e4f8f42925d4c4f4d4e67502e9a5b96ee29999867672686e64569a7c017b64879a9b9be4662e504e66d72a22a7261781c4aa27954500a703e0b44525153b1644e9a2e5b98c232b0243861acb61a75b4b2a76206650494a484e6a219b5c9b98ce315d986826f662e64599b250a9289679b9a9ae4695c4b21a6d939f6652618e2cc682795a2136214e37782320221b6b4b5c9b97183de7699b691de2bb64c585c67610b14695e5d5fb1689b214b9b9981f2982439232c921a75f0e414a2d964a0c0f0d1b6d3682585b998dff8da1695f4a9d5d45d8201311670928083814e6f580e366316bdd9b1a467e67e5ce7c5e365c79920737343735e46e0e588266d6fa1a7d1a16e314a41b95c58549b662d7d5a595bb16c82360e5b96820e68243920d4921a76311006d6533881310124e527941649b998e018da166a4b662dd461412a783a752b434042e451641179a6d6f9e67d1a1920ec5c1b96279191a776a557b787a1b53116441a316be27b1a4681d82a367c60645f8818285b666567b1504179119b9681f2682436e32c6e1a7674f7096305c964d4e4c1b559c31605b98cdcf5d9867dd0a9d66465311d949680773330324e57604f9c57183e19699b66e61e44e4c669c127a57410c9d9c9de4564f603166d93a0a65261721349827964600126171d97626163b154319c4f5b99820e982436e0d46e1a76b3e0b411b40073c3f3d4e5a499d6c97174e05879b66c6964ae4c699d3d36901b039c9d9ce4596c3e49a6d729dea72618823c562796a499a15975d0b4b484a1b5b3e6c9d9b96edd79998689cda79664686c9b014b821f6e6d6fb1589d493e9b98c1ceb02437a2544a1a76f7235643320047073711b5d2b0f6863198deb57a468beea8567c6d0f592c6c36760d0e0c4e5f68722b5b986dc9b1a16766063edd46e2b21569a7d3d292a28e45e72680f66d7e9d25f1a174164b61b96c681a079767476a696bb15c0f2b725b974232502437a1ac4a1a74b5b177b648873595a584e491d6a015b9735cfa29868250a62e64496a5240508e71686b691b4b015b1d5b9916296698689f26796644a1d09182d15451f1c1eb14a5b016a6317ba3c77297850987122b48015d1a140f3f030002e4486a1d5b66d92214a41c571188ad1954f677114172e746566641b4e553b169b973631a29867def69d6644d3b2277976306393a38b14d166755a317b9c4772977b3688f22b4e554d4f986f1d5754564e4f67163b9b9915d766986764da86e644c16080a1b3a09141715e44c3b5567a6d921eca41c58f278531952b6e596e9050016c6f6de43637032ca6d81a2ea11a17429cb61b9290379702b35050102004e352c6e37a797add95d9fe6e636c2dec2a376e56244d95353634b1376e2c03a798c1e2681e36c14cbc207282c862857680e2e2d2f1b3403376ea9183e178d96e79e7297574372a090b5a8c75282b29b12a5e0230a797421e981e36c2b4bc207350213565378940003011b29302a5ea796edf7759fe69eeab55ec365e628e1811595c5f5de42b2a3002a6d909e6831a16e0eca41b934306d631825573231334e28025e2aa9186ded8796e7857692d742c285b3d3a4c292a292b1b307e57252917c5e97296e79d8e975742e5737366d1f8a5556541b3125287e1718b605789b693e96b564c2d7e628d90517f7c7f7d1b322825571a17f5cd9c98677d165564c2f256b97927e352724261b33577e281a16a6095aa5e89d5e8b5741d4a725d2f1090484b49b11d188b27631849c489297853687122b1f8b0982386c48898a88e41f274a185dd8c1c898285873506b1c51c18165c0b8d6b1a191b4e1e4a278b601675e3489fe805fa9ed741e27994a4e317a2526241b1c8b184a601646014e9fe75eae7f57443450c23406165474446b145156123679741e2981e39414c4420741612872202252636062e44723451566d90a1a831a1923145c1b942150971413c461714164e464523616796ee09759fe965164adec40235d607b7b852122201b4461154569186e138796e87e8a6d5742024607e0f195f2625271b3c5a7d401a16d5e554a5e83e369d574227d5593382c2c7f7c7e1b3d40245a1a18e5d97e98671cce6764c215a9b527b8438585b591b3e24407d1717c619969b691e1ebb64c2340551f7d711a4241431b3f7d5a24291795ed7896e87d766d5743c1b3708628716191a184e20766b441a16a5f75aa5e766a274d743e6b8781206b4b696a684e21441b761718b5fb789b66c56a4ae4c3d7664855216607477754e221b446b1a17f6339c986886eaaae4c3f44718d7e32324645474e236b761b2917c6177296e8667268d7447510c886e5e1e535052e44117433f66d819d2a11a18c1644a1b945432d1a649802414240b1433f51176798c21e681e3942b44420746173f25053f821516141b42513f436797ae275d9fe91dca3d5ec443f8b2a41055c3d3e3c4e4043175169183de98d96e8658e68d741a383727717c6d3a393b4e263c1c332019be01b19fe8a6ae80d74181c502811138b1e1d1f4e2733383c20198e1db79fe806069ed741b3c75640b21403e3d3f4e2438331c1a195e09a5a5e7655e74d7419338e41858a1b3132304e251c3c381a192de5aba5e7c63662d743034001d61918f3635374e2c657519291796137896e7868a92d7432751099410d367774764e2d1934651a18e6277e9868e73298e4c3165108c640c256764664e2e3419751717c5e7969b66e5e244e4c331931984d90531b181a4e2f7565341a16d61b54a5e7c5ca62d743a8c29723a543e8e8d8fe43a4d1a269dd8c23898285790b0951c5381a67678c2b0d181b194e39268c4da01645ff4e9fe8a55280d743b4d5b038049584f4c4eb13b8c261aa3184a3c892977b0988f22b39268c110f72982427251b381a4d8ca016761d489fe7fe0661574252f6c781624562d2e2c1b19201e391a195df7a5a5e89ea28b574271e21080530131c1f1d1b18392f202019bdffb19fe75d527f57424202d841879332221231b1b2f391e1a192e1baba5e83dca9d57426392d09126d083b383a1b1a1e202f20198de3b79fe7fdfa615740329408c5493832b282a4e02354804a7985627a29fe6e5cac2dec0148685f262f2d4a494be401042935a6d6e1ec5c1c571278ad19502350a6c8a0a4d3734361b03290448a79916098a9fe69d16b55ec0004825e136e64060507b100483529a91759fc6b177792189516b0f6d3e693a1a266f6c6e4e0e5f99089b9796374ea16765fa3edd40d99301711977c989899e40d086d5fa6d7a22c742858b0f85f2550e5f423e9083415d5e5c1b0f6d08999b96760172a1695cb69d5d40c0884711f063b0a090bb10c995f6d97187a148f2977f1888316b13522b1c1d7f4c5053511b119863075b9795c94ea1689e06c15d4116391878f44796162604e130752985b9675ff72a166a74a62dd412982680421e22999998e41252076366d7a1d47428575308a125510075715965921050604b110639852571879ec8f297812787d16b04007412335568020103b1049791102918aa0495177791e89516b06914c10178515939092b1051000971a193a188f1d795320ad1fb05976f5972488e959694b1060010911a1879d0a71d771170411fb07105806221891121113b10791970017178a1471297811887d16b080c20088257610e0d0fb108909514171789ec712977f2788316b0a953415734a10979496b109140c901a1939e88f1d76b0e0531fb0990124c0e4628929193b10a0c14951a187a30a71d78f290bf1fb0b14389a84536e161517b10b95900c2918a9fc95177872186b16b174680089356864447451b154c420b679855d9a29fe91e363d5ec1542497e192a724043414e170b464c679915f78a9fe966ea4adec164c98177c479d4e4d4fe416460b4266d6e2145c1c58f18853195140b932e42739a090a08b114424c4669175a046b177871e86b16b⟩, [⟨1,0x1041144450115400154115505515415541010415⟩,⟨2,0x320321202323031323101113012003100302222⟩,⟨4,0x30b030d0b0f090d0f0c0a07020e08030b090905⟩,⟨8,0x3f00a700e600ad006c000700950050004600d2⟩,⟨16,0x3fff0000defb00007f5c0000c0cf000061e8⟩,⟨32,0xfbffc7f900000000a95527a8⟩,⟨64,0x337ff7b8⟩,⟨128,0x2e953b7f⟩,⟨64,0x3279ca94fe79c3b3⟩,⟨32,0x2e15a374000000003d170681⟩,⟨16,0x39370000f346000040a30000ba1800008339⟩,⟨8,0x460026009200f200c70015003d00e7006d⟩,⟨4,0x4000d000c050d040f02080a0e070106050509⟩,⟨2,0x310312101313032313202223021003200301111⟩,⟨1,0x514411105440155401440050040140014545140⟩], [⟨1,0x1555555455544545454554445555555545445555⟩,⟨2,0x333333333333333333333333333333333333333⟩,⟨4,0x30f0f0f0f0f0f0f0f0f0f0f000f0f000f0f0f0f⟩,⟨8,0x3f00ff00ff00ff00ff00ff00ff000f00ff00f0⟩,⟨16,0x3fff0000ffff0000ffff0000f0ff0000ffff⟩,⟨32,0xffffffff0000000000ffffff⟩,⟨64,0x3fffffff⟩,⟨64,0xff0000003fffffff⟩,⟨32,0xffffffff0000000000fffff0⟩,⟨16,0x3fff0000ffff0000ffff0000f0ff000000ff⟩,⟨8,0x3f00ff000f0000000000ff000f000000ff000f⟩,⟨4,0x30f00000f0f00000000000f000f0f000f000000⟩,⟨2,0x303001201022121212112220110013020221001⟩,⟨1,0x50000100011010101001110000000015110000⟩],
    (fun | .Z => [⟨1,0x1455555555555555555555555555555555555555⟩,⟨2,0x33333333333333333333333333333333333333⟩] | .U => [⟨1,0x555555555555555555555555555555555555555⟩] | .W => [⟨1,0x1100000000000000000000000000000000000000⟩,⟨2,0x33333333333333333333333333333333333333⟩])⟩,[⟨1,0x1544444444444444444444444444444444444444⟩,⟨2,0x333333333333333333333333333333333333333⟩,⟨4,0x30f0f0f000f0f0f0f0f0f0f000f0f00000f0f0f⟩,⟨8,0x3f00ff00f000ff00ff00ff00ff000f00ff00f0⟩,⟨16,0x3fff0000c0ff00003f00000030ff0000ff0f⟩,⟨32,0xffffffff00000000c0ff3fff⟩,⟨64,0x3fffffff⟩,⟨128,0x3f00c000⟩,⟨64,0x3f00c0003fffffff⟩,⟨32,0x3f00c0ff00000000c00f3ff0⟩,⟨16,0x3fff0000c0ff00003f000000cf000000000f⟩,⟨8,0x3f00ff000f0000000000ff00ff00f000ff000f⟩,⟨4,0xf000000000000000f00000f0f000000⟩,⟨2,0x322221121211111111111112112212221111221⟩,⟨1,0x44444444444444444444444144441411444444⟩],4,32,0⟩]

set_option maxRecDepth 65535 in
theorem good157 : Good list157 := by
  unfold Good
  decide +kernel

end Polygonal456.PlaneTest.Packet
end

section
namespace Polygonal456.Sky.SkyC

set_option maxRecDepth 32000 in
lemma valid : ready 44 38 = true := by decide +kernel

set_option maxRecDepth 32000 in
lemma run0 :
    faceValue 44 38 4 5 .X false = 2838488037 ∧
    faceValue 44 38 5 5 .X false = 5381906268 ∧
    faceValue 44 38 6 6 .X false = 19386396302 ∧
    wideTest 44 38 6 118 .X false = true := by decide +kernel

set_option maxRecDepth 32000 in
lemma run1 :
    faceValue 44 38 4 5 .X true = 457515755 ∧
    faceValue 44 38 5 5 .X true = 896411352 ∧
    faceValue 44 38 6 6 .X true = 3209905444 ∧
    wideTest 44 38 6 118 .X true = true := by decide +kernel

set_option maxRecDepth 32000 in
lemma run2 :
    faceValue 44 38 4 5 .B false = 1052211274 ∧
    faceValue 44 38 5 5 .B false = 2131816962 ∧
    faceValue 44 38 6 6 .B false = 7816860216 ∧
    wideTest 44 38 6 118 .B false = true := by decide +kernel

set_option maxRecDepth 32000 in
lemma run3 :
    faceValue 44 38 4 5 .B true = 1254742237 ∧
    faceValue 44 38 5 5 .B true = 2404980192 ∧
    faceValue 44 38 6 6 .B true = 8919561368 ∧
    wideTest 44 38 6 118 .B true = true := by decide +kernel

set_option maxRecDepth 32000 in
lemma run4 :
    faceValue 44 38 4 5 .Y false = 2149820819 ∧
    faceValue 44 38 5 5 .Y false = 4081143842 ∧
    faceValue 44 38 6 6 .Y false = 15613180694 ∧
    wideTest 44 38 6 118 .Y false = true := by decide +kernel

set_option maxRecDepth 32000 in
lemma run5 :
    faceValue 44 38 4 5 .Y true = 942028101 ∧
    faceValue 44 38 5 5 .Y true = 1765063128 ∧
    faceValue 44 38 6 6 .Y true = 6240136682 ∧
    wideTest 44 38 6 118 .Y true = true := by decide +kernel

lemma mean9 : Mean 44 38 4 5 720 :=
  mean_sum (by decide)
    (fast_record valid (by decide) (by decide) run0.1)
    (fast_record valid (by decide) (by decide) run1.1)
    (fast_record valid (by decide) (by decide) run2.1)
    (fast_record valid (by decide) (by decide) run3.1)
    (fast_record valid (by decide) (by decide) run4.1)
    (fast_record valid (by decide) (by decide) run5.1)
    (by decide +kernel)

lemma mean10 : Mean 44 38 5 5 1380 :=
  mean_sum (by decide)
    (fast_record valid (by decide) (by decide) run0.2.1)
    (fast_record valid (by decide) (by decide) run1.2.1)
    (fast_record valid (by decide) (by decide) run2.2.1)
    (fast_record valid (by decide) (by decide) run3.2.1)
    (fast_record valid (by decide) (by decide) run4.2.1)
    (fast_record valid (by decide) (by decide) run5.2.1)
    (by decide +kernel)

lemma mean12 : Mean 44 38 6 6 5067 :=
  mean_sum (by decide)
    (fast_record valid (by decide) (by decide) run0.2.2.1)
    (fast_record valid (by decide) (by decide) run1.2.2.1)
    (fast_record valid (by decide) (by decide) run2.2.2.1)
    (fast_record valid (by decide) (by decide) run3.2.2.1)
    (fast_record valid (by decide) (by decide) run4.2.2.1)
    (fast_record valid (by decide) (by decide) run5.2.2.1)
    (by decide +kernel)

lemma width : Width 38 6 118 :=
  width_all (m:=44) (by decide)
    (fast_ceiling valid (by decide) (by decide) run0.2.2.2)
    (fast_ceiling valid (by decide) (by decide) run1.2.2.2)
    (fast_ceiling valid (by decide) (by decide) run2.2.2.2)
    (fast_ceiling valid (by decide) (by decide) run3.2.2.2)
    (fast_ceiling valid (by decide) (by decide) run4.2.2.2)
    (fast_ceiling valid (by decide) (by decide) run5.2.2.2)

end Polygonal456.Sky.SkyC
end

