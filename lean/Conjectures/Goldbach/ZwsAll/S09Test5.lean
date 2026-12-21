import Conjectures.Goldbach.ZwsAll.Batch44

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- Chen.Intervals.S09.S09Test5 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
namespace Part5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
structure LaneCheckpoint (u d : Nat) : Prop where
  tr : True

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def LaneCheckpoint.out {u d : Nat} (_ : LaneCheckpoint u d) : Pair := ⟨u,d⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def z := s09Group 5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p := job z false
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p0 := p.x
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp0 : p.Point 0 p0 := p.start (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p72 : Pair := by
  have h : LaneCheckpoint (p.run 0 p0 72).u (p.run 0 p0 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp72 : p.Point 72 p72 :=
  hp0.next 72 (y:=p72) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p144 : Pair := by
  have h : LaneCheckpoint (p.run 72 p72 72).u (p.run 72 p72 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp144 : p.Point 144 p144 :=
  hp72.next 72 (y:=p144) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p216 : Pair := by
  have h : LaneCheckpoint (p.run 144 p144 72).u (p.run 144 p144 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp216 : p.Point 216 p216 :=
  hp144.next 72 (y:=p216) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p288 : Pair := by
  have h : LaneCheckpoint (p.run 216 p216 72).u (p.run 216 p216 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp288 : p.Point 288 p288 :=
  hp216.next 72 (y:=p288) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p360 : Pair := by
  have h : LaneCheckpoint (p.run 288 p288 72).u (p.run 288 p288 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp360 : p.Point 360 p360 :=
  hp288.next 72 (y:=p360) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p432 : Pair := by
  have h : LaneCheckpoint (p.run 360 p360 72).u (p.run 360 p360 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp432 : p.Point 432 p432 :=
  hp360.next 72 (y:=p432) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p484 : Pair := by
  have h : LaneCheckpoint (p.run 432 p432 52).u (p.run 432 p432 52).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp484 : p.Point 484 p484 :=
  hp432.next 52 (y:=p484) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q := job z true
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q0 := q.x
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq0 : q.Point 0 q0 := q.start (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q72 : Pair := by
  have h : LaneCheckpoint (q.run 0 q0 72).u (q.run 0 q0 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq72 : q.Point 72 q72 :=
  hq0.next 72 (y:=q72) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q144 : Pair := by
  have h : LaneCheckpoint (q.run 72 q72 72).u (q.run 72 q72 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq144 : q.Point 144 q144 :=
  hq72.next 72 (y:=q144) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q216 : Pair := by
  have h : LaneCheckpoint (q.run 144 q144 72).u (q.run 144 q144 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq216 : q.Point 216 q216 :=
  hq144.next 72 (y:=q216) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q288 : Pair := by
  have h : LaneCheckpoint (q.run 216 q216 72).u (q.run 216 q216 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq288 : q.Point 288 q288 :=
  hq216.next 72 (y:=q288) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q360 : Pair := by
  have h : LaneCheckpoint (q.run 288 q288 72).u (q.run 288 q288 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq360 : q.Point 360 q360 :=
  hq288.next 72 (y:=q360) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q432 : Pair := by
  have h : LaneCheckpoint (q.run 360 q360 72).u (q.run 360 q360 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq432 : q.Point 432 q432 :=
  hq360.next 72 (y:=q432) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q504 : Pair := by
  have h : LaneCheckpoint (q.run 432 q432 72).u (q.run 432 q432 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq504 : q.Point 504 q504 :=
  hq432.next 72 (y:=q504) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q576 : Pair := by
  have h : LaneCheckpoint (q.run 504 q504 72).u (q.run 504 q504 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq576 : q.Point 576 q576 :=
  hq504.next 72 (y:=q576) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q648 : Pair := by
  have h : LaneCheckpoint (q.run 576 q576 72).u (q.run 576 q576 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq648 : q.Point 648 q648 :=
  hq576.next 72 (y:=q648) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q720 : Pair := by
  have h : LaneCheckpoint (q.run 648 q648 72).u (q.run 648 q648 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq720 : q.Point 720 q720 :=
  hq648.next 72 (y:=q720) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q792 : Pair := by
  have h : LaneCheckpoint (q.run 720 q720 72).u (q.run 720 q720 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq792 : q.Point 792 q792 :=
  hq720.next 72 (y:=q792) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q864 : Pair := by
  have h : LaneCheckpoint (q.run 792 q792 72).u (q.run 792 q792 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq864 : q.Point 864 q864 :=
  hq792.next 72 (y:=q864) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q936 : Pair := by
  have h : LaneCheckpoint (q.run 864 q864 72).u (q.run 864 q864 72).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq936 : q.Point 936 q936 :=
  hq864.next 72 (y:=q936) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q988 : Pair := by
  have h : LaneCheckpoint (q.run 936 q936 52).u (q.run 936 q936 52).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq988 : q.Point 988 q988 :=
  hq936.next 52 (y:=q988) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b0 : Part z 29184 30464 := restarted hp216 hq576 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b1 : Part z 30464 32000 := restarted hp288 hq576 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b2 : Part z 32000 33280 := restarted hp288 hq648 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b3 : Part z 33280 34240 := restarted hp288 hq648 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b4 : Part z 34240 35200 := restarted hp288 hq720 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b5 : Part z 35200 36800 := restarted hp288 hq720 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b6 : Part z 36800 38720 := restarted hp360 hq792 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b7 : Part z 38720 40960 := restarted hp360 hq792 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b8 : Part z 40960 42880 := restarted hp360 hq864 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b9 : Part z 42880 44800 := restarted hp432 hq936 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem checked : verify z = true :=
  (((b0.join b1).join (b2.join (b3.join b4))).join ((b5.join b6).join (b7.join (b8.join b9)))).whole hp484 hq988 (by decide)
end Part5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem cert5 : Verify 5 = true := Part5.checked

end SignedReflection.Reciprocal.S09
end
end
