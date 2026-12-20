import Conjectures.Erdos.P114.M0891
import Conjectures.Erdos.P114.M0116
namespace EHP.Certificates.QuinticHalf
open QuinticPaired (Band bandUnits quarter)
structure Box where
  yl : ℕ
  yu : ℕ
  sl : ℕ
  su : ℕ
  kl : ℕ
  ku : ℕ
  deriving Inhabited
def root : Box := ⟨0,32,0,32,0,32⟩
def grid (i : ℕ) : ℤ := 2048*(i:ℤ)-32768
def coordSpan (l u : ℕ) : IntSpan := ⟨grid l,grid u⟩
def arcSpan (l u : ℕ) : IntSpan :=
  ⟨max 0 (quarter (4*l)-2), min 65536 (quarter (4*u)+2)⟩
def poly (y x s k r : IntSpan) : HeightSextic :=
  let S : ℤ := 65536
  let j := (y.mul k).sub (x.mul s)
  let j₂ := j.square
  let A := 27*S^3*(r.mul y).square.lo + 4*(y.mul (j.mul j₂)).lo
  let B := 54*S^4*((r.mul y).mul s).lo
  let C := 27*S^5*s.square.lo-36*S^3*j₂.hi
  let D := 108*S^5*(r.mul x).lo
  let E := 108*S^6*k.lo
  ⟨A*512^6,B*512^5,C*512^4,D*512^3,E*512^2,-108*S^7⟩
def bandCheck (p : HeightSextic) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws => decide (prev ≤ w.lo ∧ w.lo < w.hi) && p.positive w && bandCheck p w.hi ws
structure Witness where
  firstPos : List Band
  firstNeg : List Band
  secondPos : List Band
  secondNeg : List Band
def Witness.units (v : Witness) : ℕ :=
  (bandUnits v.firstPos + bandUnits v.firstNeg) + (bandUnits v.secondPos + bandUnits v.secondNeg)
def leafCheck (i quota : ℕ) (b : Box) (v : Witness) : Bool :=
  let r := QuinticQuarter.cell i
  let y := arcSpan b.yl b.yu
  let x := arcSpan (64-b.yu) (64-b.yl)
  let s := coordSpan b.sl b.su
  let k := coordSpan b.kl b.ku
  decide (b.yl ≤ b.yu ∧ b.yu ≤ 32 ∧ quota ≤ v.units) &&
    bandCheck (poly y x s k r) 0 v.firstPos &&
    bandCheck (poly y x s k r.neg) 0 v.firstNeg &&
    bandCheck (poly x y s k.neg r) 0 v.secondPos &&
    bandCheck (poly x y s k.neg r.neg) 0 v.secondNeg
inductive Tree where
  | leaf (v : Witness)
  | angle (cut : ℕ) (left right : Tree)
  | realPart (cut : ℕ) (left right : Tree)
  | imagPart (cut : ℕ) (left right : Tree)
def Tree.check (i quota : ℕ) (b : Box) : Tree → Bool
  | .leaf v => leafCheck i quota b v
  | .angle m p q => p.check i quota {b with yu:=m} && q.check i quota {b with yl:=m}
  | .realPart m p q => p.check i quota {b with ku:=m} && q.check i quota {b with kl:=m}
  | .imagPart m p q => p.check i quota {b with su:=m} && q.check i quota {b with sl:=m}
def Covered (i quota : ℕ) (b : Box) : Prop := ∃ tree : Tree, tree.check i quota b = true
end EHP.Certificates.QuinticHalf
