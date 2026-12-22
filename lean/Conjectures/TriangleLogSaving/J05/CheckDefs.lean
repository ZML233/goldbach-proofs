import Conjectures.TriangleLogSaving.J05.Packing
import Conjectures.TriangleLogSaving.J05.Scan

namespace JFive
open Finset

structure Item where
  id : ℕ
  both : Bool

def plain (i : ℕ) : Item := ⟨i,false⟩
def realItem (i : ℕ) (b : Bool) : Item := ⟨kind i,b⟩
def Item.v (x : Item) := if x.both then base x.id + base (par x.id) else base x.id
def Item.w (x : Item) := if x.both then (1:ℤ) else topMark x.id
def Item.top (x : Item) := x.both || decide (x.id < 179)
def Item.tower (x : Item) := decide (895 ≤ x.id)
def Item.firstLayer (x : Item) := decide (895 ≤ x.id ∧ x.id < 900)
def Item.lastLayer (x : Item) := decide (910 ≤ x.id)
def Item.initial (x : Item) := decide (179 ≤ x.id ∧ x.id < 895)

structure Three where
  x : Item
  y : Item
  z : Item

def Three.top (a : Three) := a.x.top || a.y.top || a.z.top
def Three.moves (a : Three) := a.x.tower || a.y.tower || a.z.tower
def Three.fixed (a : Three) := a.x.initial || a.y.initial || a.z.initial
def Three.lastLayer (a : Three) := a.x.lastLayer || a.y.lastLayer || a.z.lastLayer
def Three.speed (a : Three) (x : Item) : ℤ :=
  if a.lastLayer && x.firstLayer then 16 * scale x.id else scale x.id
def Three.atV (a : Three) (i : Item) (k : ℤ) : V :=
  i.v + (k * a.speed i) • direction

def Three.normal (a : Three) (k : ℤ) :=
  perpendicular (a.atV a.x k) (a.atV a.y k) (a.atV a.z k)

def Three.flat (a : Three) (k : ℤ) : Form := ⟨a.normal k,0⟩
def Three.der (a : Three) (k : ℤ) (w : V) : Form :=
  let shifted := fun x : Item => a.atV x k + x.w • w
  let r := a.normal k
  ⟨perpendicular (shifted a.x) (shifted a.y) (shifted a.z) - r, dot r w⟩

def buddy (i : ℕ) :=
  if i=716 then 910 else if i=681 then 911 else if i=812 then 912 else
  if i=782 then 913 else if i=769 then 914 else
  if i=910 then 716 else if i=911 then 681 else if i=912 then 812 else
  if i=913 then 782 else if i=914 then 769 else i

def slots (i : ℕ) : ℕ :=
  if i < 895 then 2^(68*i) else
    (((2:ℕ)^(1360*9)-1)/(2^1360-1)) <<< (68*i)
def Item.ignore (x : Item) :=
  if x.both then slots (par x.id) ||| (if x.tower then 0 else slots x.id)
  else slots x.id ||| slots (buddy x.id)
def Three.ignore (a : Three) := a.x.ignore ||| a.y.ignore ||| a.z.ignore

def guardF (f : Form) (take skip : ℕ) : Bool :=
  ((spread 5 (inspectF f) ||| skip) &&& take) == take

def line (f : Form) : ℤ := dot f.lin direction

def Three.test (a : Three) : Bool :=
  let skip := a.ignore
  let wide := if a.top then marks 1075 else marks 179
  let normal := if a.top then marks 915 else marks 179
  let top0 := a.der 0 direction
  let slope0 := a.der 0 drift
  let topCert := guardF top0 normal skip && guardF slope0 wide skip &&
    (if a.top then decide (line slope0 ≠ 0) else decide (line (a.flat 0) ≠ 0))
  let movCert := if a.moves then
    (a.fixed || guardF (subF (a.der 1 drift) slope0) normal skip) &&
      check 8 (fun i => guardF (a.der ((16:ℤ)^i) drift) normal skip)
    else true
  let flatCert := if a.top then true else
    let take := marks 1075 ^^^ marks 179
    guardF (a.flat 0) take skip &&
      (if a.moves then check 8 (fun i => guardF (a.flat ((16:ℤ)^i)) take skip) else true)
  topCert && movCert && flatCert

def chooseMode (i : ℕ) (f : Item → Bool) : Bool :=
  f (plain i) && (decide (i < 179) || f ⟨i,true⟩)

def testTriple (i j k : ℕ) : Bool :=
  chooseMode i fun x => chooseMode j fun y => chooseMode k fun z =>
    Three.test ⟨x,y,z⟩

def checkAt (i : ℕ) : Bool :=
  scan 915 (edges i) fun j =>
    decide (j ≤ i) || scan 915 (edges i &&& edges j) fun k =>
      decide (k ≤ j) || testTriple i j k

end JFive
