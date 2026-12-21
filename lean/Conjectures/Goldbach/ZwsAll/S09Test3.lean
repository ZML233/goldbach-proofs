import Conjectures.Goldbach.ZwsAll.Batch44

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- Chen.Intervals.S09.S09Test3 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
namespace Part3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
structure LaneCheckpoint (u d : Nat) : Prop where
  tr : True

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def LaneCheckpoint.out {u d : Nat} (_ : LaneCheckpoint u d) : Pair := ⟨u,d⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def z := s09Group 3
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
def p80 : Pair := by
  have h : LaneCheckpoint (p.run 0 p0 80).u (p.run 0 p0 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp80 : p.Point 80 p80 :=
  hp0.next 80 (y:=p80) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p160 : Pair := by
  have h : LaneCheckpoint (p.run 80 p80 80).u (p.run 80 p80 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp160 : p.Point 160 p160 :=
  hp80.next 80 (y:=p160) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p240 : Pair := by
  have h : LaneCheckpoint (p.run 160 p160 80).u (p.run 160 p160 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp240 : p.Point 240 p240 :=
  hp160.next 80 (y:=p240) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p320 : Pair := by
  have h : LaneCheckpoint (p.run 240 p240 80).u (p.run 240 p240 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp320 : p.Point 320 p320 :=
  hp240.next 80 (y:=p320) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p359 : Pair := by
  have h : LaneCheckpoint (p.run 320 p320 39).u (p.run 320 p320 39).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp359 : p.Point 359 p359 :=
  hp320.next 39 (y:=p359) (by decide +kernel)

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
def q80 : Pair := by
  have h : LaneCheckpoint (q.run 0 q0 80).u (q.run 0 q0 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq80 : q.Point 80 q80 :=
  hq0.next 80 (y:=q80) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q160 : Pair := by
  have h : LaneCheckpoint (q.run 80 q80 80).u (q.run 80 q80 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq160 : q.Point 160 q160 :=
  hq80.next 80 (y:=q160) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q240 : Pair := by
  have h : LaneCheckpoint (q.run 160 q160 80).u (q.run 160 q160 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq240 : q.Point 240 q240 :=
  hq160.next 80 (y:=q240) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q320 : Pair := by
  have h : LaneCheckpoint (q.run 240 q240 80).u (q.run 240 q240 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq320 : q.Point 320 q320 :=
  hq240.next 80 (y:=q320) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q400 : Pair := by
  have h : LaneCheckpoint (q.run 320 q320 80).u (q.run 320 q320 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq400 : q.Point 400 q400 :=
  hq320.next 80 (y:=q400) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q480 : Pair := by
  have h : LaneCheckpoint (q.run 400 q400 80).u (q.run 400 q400 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq480 : q.Point 480 q480 :=
  hq400.next 80 (y:=q480) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q560 : Pair := by
  have h : LaneCheckpoint (q.run 480 q480 80).u (q.run 480 q480 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq560 : q.Point 560 q560 :=
  hq480.next 80 (y:=q560) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q640 : Pair := by
  have h : LaneCheckpoint (q.run 560 q560 80).u (q.run 560 q560 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq640 : q.Point 640 q640 :=
  hq560.next 80 (y:=q640) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q720 : Pair := by
  have h : LaneCheckpoint (q.run 640 q640 80).u (q.run 640 q640 80).d := ⟨True.intro⟩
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
  hq640.next 80 (y:=q720) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q800 : Pair := by
  have h : LaneCheckpoint (q.run 720 q720 80).u (q.run 720 q720 80).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq800 : q.Point 800 q800 :=
  hq720.next 80 (y:=q800) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q819 : Pair := by
  have h : LaneCheckpoint (q.run 800 q800 19).u (q.run 800 q800 19).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq819 : q.Point 819 q819 :=
  hq800.next 19 (y:=q819) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b0 : Part z 16896 17136 := restarted hp240 hq640 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b1 : Part z 17136 17392 := restarted hp240 hq640 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b2 : Part z 17392 17648 := restarted hp240 hq640 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b3 : Part z 17648 17904 := restarted hp240 hq640 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b4 : Part z 17904 18368 := restarted hp240 hq640 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b5 : Part z 18368 18624 := restarted hp240 hq640 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b6 : Part z 18624 18880 := restarted hp240 hq720 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b7 : Part z 18880 19456 := restarted hp240 hq720 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b8 : Part z 19456 19968 := restarted hp240 hq720 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b9 : Part z 19968 20480 := restarted hp320 hq720 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem checked : verify z = true :=
  (((b0.join b1).join (b2.join (b3.join b4))).join ((b5.join b6).join (b7.join (b8.join b9)))).whole hp359 hq819 (by decide)
end Part3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem cert3 : Verify 3 = true := Part3.checked

end SignedReflection.Reciprocal.S09
end
end
