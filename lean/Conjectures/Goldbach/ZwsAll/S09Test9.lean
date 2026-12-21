import Conjectures.Goldbach.ZwsAll.Batch44

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- Chen.Intervals.S09.S09Test9 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
namespace Part9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
structure LaneCheckpoint (u d : Nat) : Prop where
  tr : True

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def LaneCheckpoint.out {u d : Nat} (_ : LaneCheckpoint u d) : Pair := ⟨u,d⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def z := s09Group 9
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
def p40 : Pair := by
  have h : LaneCheckpoint (p.run 0 p0 40).u (p.run 0 p0 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp40 : p.Point 40 p40 :=
  hp0.next 40 (y:=p40) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p80 : Pair := by
  have h : LaneCheckpoint (p.run 40 p40 40).u (p.run 40 p40 40).d := ⟨True.intro⟩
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
  hp40.next 40 (y:=p80) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p120 : Pair := by
  have h : LaneCheckpoint (p.run 80 p80 40).u (p.run 80 p80 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp120 : p.Point 120 p120 :=
  hp80.next 40 (y:=p120) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p160 : Pair := by
  have h : LaneCheckpoint (p.run 120 p120 40).u (p.run 120 p120 40).d := ⟨True.intro⟩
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
  hp120.next 40 (y:=p160) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p200 : Pair := by
  have h : LaneCheckpoint (p.run 160 p160 40).u (p.run 160 p160 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp200 : p.Point 200 p200 :=
  hp160.next 40 (y:=p200) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p240 : Pair := by
  have h : LaneCheckpoint (p.run 200 p200 40).u (p.run 200 p200 40).d := ⟨True.intro⟩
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
  hp200.next 40 (y:=p240) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p280 : Pair := by
  have h : LaneCheckpoint (p.run 240 p240 40).u (p.run 240 p240 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp280 : p.Point 280 p280 :=
  hp240.next 40 (y:=p280) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p320 : Pair := by
  have h : LaneCheckpoint (p.run 280 p280 40).u (p.run 280 p280 40).d := ⟨True.intro⟩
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
  hp280.next 40 (y:=p320) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p360 : Pair := by
  have h : LaneCheckpoint (p.run 320 p320 40).u (p.run 320 p320 40).d := ⟨True.intro⟩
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
  hp320.next 40 (y:=p360) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p400 : Pair := by
  have h : LaneCheckpoint (p.run 360 p360 40).u (p.run 360 p360 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp400 : p.Point 400 p400 :=
  hp360.next 40 (y:=p400) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p440 : Pair := by
  have h : LaneCheckpoint (p.run 400 p400 40).u (p.run 400 p400 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp440 : p.Point 440 p440 :=
  hp400.next 40 (y:=p440) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p480 : Pair := by
  have h : LaneCheckpoint (p.run 440 p440 40).u (p.run 440 p440 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp480 : p.Point 480 p480 :=
  hp440.next 40 (y:=p480) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p520 : Pair := by
  have h : LaneCheckpoint (p.run 480 p480 40).u (p.run 480 p480 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp520 : p.Point 520 p520 :=
  hp480.next 40 (y:=p520) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p560 : Pair := by
  have h : LaneCheckpoint (p.run 520 p520 40).u (p.run 520 p520 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp560 : p.Point 560 p560 :=
  hp520.next 40 (y:=p560) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p600 : Pair := by
  have h : LaneCheckpoint (p.run 560 p560 40).u (p.run 560 p560 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp600 : p.Point 600 p600 :=
  hp560.next 40 (y:=p600) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p640 : Pair := by
  have h : LaneCheckpoint (p.run 600 p600 40).u (p.run 600 p600 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp640 : p.Point 640 p640 :=
  hp600.next 40 (y:=p640) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p680 : Pair := by
  have h : LaneCheckpoint (p.run 640 p640 40).u (p.run 640 p640 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp680 : p.Point 680 p680 :=
  hp640.next 40 (y:=p680) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p720 : Pair := by
  have h : LaneCheckpoint (p.run 680 p680 40).u (p.run 680 p680 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp720 : p.Point 720 p720 :=
  hp680.next 40 (y:=p720) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p760 : Pair := by
  have h : LaneCheckpoint (p.run 720 p720 40).u (p.run 720 p720 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp760 : p.Point 760 p760 :=
  hp720.next 40 (y:=p760) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p800 : Pair := by
  have h : LaneCheckpoint (p.run 760 p760 40).u (p.run 760 p760 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp800 : p.Point 800 p800 :=
  hp760.next 40 (y:=p800) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p840 : Pair := by
  have h : LaneCheckpoint (p.run 800 p800 40).u (p.run 800 p800 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp840 : p.Point 840 p840 :=
  hp800.next 40 (y:=p840) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p880 : Pair := by
  have h : LaneCheckpoint (p.run 840 p840 40).u (p.run 840 p840 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp880 : p.Point 880 p880 :=
  hp840.next 40 (y:=p880) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p911 : Pair := by
  have h : LaneCheckpoint (p.run 880 p880 31).u (p.run 880 p880 31).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp911 : p.Point 911 p911 :=
  hp880.next 31 (y:=p911) (by decide +kernel)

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
def q40 : Pair := by
  have h : LaneCheckpoint (q.run 0 q0 40).u (q.run 0 q0 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq40 : q.Point 40 q40 :=
  hq0.next 40 (y:=q40) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q80 : Pair := by
  have h : LaneCheckpoint (q.run 40 q40 40).u (q.run 40 q40 40).d := ⟨True.intro⟩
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
  hq40.next 40 (y:=q80) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q120 : Pair := by
  have h : LaneCheckpoint (q.run 80 q80 40).u (q.run 80 q80 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq120 : q.Point 120 q120 :=
  hq80.next 40 (y:=q120) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q160 : Pair := by
  have h : LaneCheckpoint (q.run 120 q120 40).u (q.run 120 q120 40).d := ⟨True.intro⟩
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
  hq120.next 40 (y:=q160) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q200 : Pair := by
  have h : LaneCheckpoint (q.run 160 q160 40).u (q.run 160 q160 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq200 : q.Point 200 q200 :=
  hq160.next 40 (y:=q200) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q240 : Pair := by
  have h : LaneCheckpoint (q.run 200 q200 40).u (q.run 200 q200 40).d := ⟨True.intro⟩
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
  hq200.next 40 (y:=q240) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q280 : Pair := by
  have h : LaneCheckpoint (q.run 240 q240 40).u (q.run 240 q240 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq280 : q.Point 280 q280 :=
  hq240.next 40 (y:=q280) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q320 : Pair := by
  have h : LaneCheckpoint (q.run 280 q280 40).u (q.run 280 q280 40).d := ⟨True.intro⟩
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
  hq280.next 40 (y:=q320) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q360 : Pair := by
  have h : LaneCheckpoint (q.run 320 q320 40).u (q.run 320 q320 40).d := ⟨True.intro⟩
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
  hq320.next 40 (y:=q360) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q400 : Pair := by
  have h : LaneCheckpoint (q.run 360 q360 40).u (q.run 360 q360 40).d := ⟨True.intro⟩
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
  hq360.next 40 (y:=q400) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q440 : Pair := by
  have h : LaneCheckpoint (q.run 400 q400 40).u (q.run 400 q400 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq440 : q.Point 440 q440 :=
  hq400.next 40 (y:=q440) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q480 : Pair := by
  have h : LaneCheckpoint (q.run 440 q440 40).u (q.run 440 q440 40).d := ⟨True.intro⟩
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
  hq440.next 40 (y:=q480) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q520 : Pair := by
  have h : LaneCheckpoint (q.run 480 q480 40).u (q.run 480 q480 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq520 : q.Point 520 q520 :=
  hq480.next 40 (y:=q520) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q560 : Pair := by
  have h : LaneCheckpoint (q.run 520 q520 40).u (q.run 520 q520 40).d := ⟨True.intro⟩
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
  hq520.next 40 (y:=q560) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q600 : Pair := by
  have h : LaneCheckpoint (q.run 560 q560 40).u (q.run 560 q560 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq600 : q.Point 600 q600 :=
  hq560.next 40 (y:=q600) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q640 : Pair := by
  have h : LaneCheckpoint (q.run 600 q600 40).u (q.run 600 q600 40).d := ⟨True.intro⟩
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
  hq600.next 40 (y:=q640) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q680 : Pair := by
  have h : LaneCheckpoint (q.run 640 q640 40).u (q.run 640 q640 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq680 : q.Point 680 q680 :=
  hq640.next 40 (y:=q680) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q720 : Pair := by
  have h : LaneCheckpoint (q.run 680 q680 40).u (q.run 680 q680 40).d := ⟨True.intro⟩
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
  hq680.next 40 (y:=q720) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q760 : Pair := by
  have h : LaneCheckpoint (q.run 720 q720 40).u (q.run 720 q720 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq760 : q.Point 760 q760 :=
  hq720.next 40 (y:=q760) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q800 : Pair := by
  have h : LaneCheckpoint (q.run 760 q760 40).u (q.run 760 q760 40).d := ⟨True.intro⟩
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
  hq760.next 40 (y:=q800) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q840 : Pair := by
  have h : LaneCheckpoint (q.run 800 q800 40).u (q.run 800 q800 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq840 : q.Point 840 q840 :=
  hq800.next 40 (y:=q840) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q880 : Pair := by
  have h : LaneCheckpoint (q.run 840 q840 40).u (q.run 840 q840 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq880 : q.Point 880 q880 :=
  hq840.next 40 (y:=q880) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q920 : Pair := by
  have h : LaneCheckpoint (q.run 880 q880 40).u (q.run 880 q880 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq920 : q.Point 920 q920 :=
  hq880.next 40 (y:=q920) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q960 : Pair := by
  have h : LaneCheckpoint (q.run 920 q920 40).u (q.run 920 q920 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq960 : q.Point 960 q960 :=
  hq920.next 40 (y:=q960) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1000 : Pair := by
  have h : LaneCheckpoint (q.run 960 q960 40).u (q.run 960 q960 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1000 : q.Point 1000 q1000 :=
  hq960.next 40 (y:=q1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1040 : Pair := by
  have h : LaneCheckpoint (q.run 1000 q1000 40).u (q.run 1000 q1000 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1040 : q.Point 1040 q1040 :=
  hq1000.next 40 (y:=q1040) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1080 : Pair := by
  have h : LaneCheckpoint (q.run 1040 q1040 40).u (q.run 1040 q1040 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1080 : q.Point 1080 q1080 :=
  hq1040.next 40 (y:=q1080) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1120 : Pair := by
  have h : LaneCheckpoint (q.run 1080 q1080 40).u (q.run 1080 q1080 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1120 : q.Point 1120 q1120 :=
  hq1080.next 40 (y:=q1120) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1160 : Pair := by
  have h : LaneCheckpoint (q.run 1120 q1120 40).u (q.run 1120 q1120 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1160 : q.Point 1160 q1160 :=
  hq1120.next 40 (y:=q1160) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1200 : Pair := by
  have h : LaneCheckpoint (q.run 1160 q1160 40).u (q.run 1160 q1160 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1200 : q.Point 1200 q1200 :=
  hq1160.next 40 (y:=q1200) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1240 : Pair := by
  have h : LaneCheckpoint (q.run 1200 q1200 40).u (q.run 1200 q1200 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1240 : q.Point 1240 q1240 :=
  hq1200.next 40 (y:=q1240) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1280 : Pair := by
  have h : LaneCheckpoint (q.run 1240 q1240 40).u (q.run 1240 q1240 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1280 : q.Point 1280 q1280 :=
  hq1240.next 40 (y:=q1280) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1320 : Pair := by
  have h : LaneCheckpoint (q.run 1280 q1280 40).u (q.run 1280 q1280 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1320 : q.Point 1320 q1320 :=
  hq1280.next 40 (y:=q1320) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1360 : Pair := by
  have h : LaneCheckpoint (q.run 1320 q1320 40).u (q.run 1320 q1320 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1360 : q.Point 1360 q1360 :=
  hq1320.next 40 (y:=q1360) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1400 : Pair := by
  have h : LaneCheckpoint (q.run 1360 q1360 40).u (q.run 1360 q1360 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1400 : q.Point 1400 q1400 :=
  hq1360.next 40 (y:=q1400) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1440 : Pair := by
  have h : LaneCheckpoint (q.run 1400 q1400 40).u (q.run 1400 q1400 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1440 : q.Point 1440 q1440 :=
  hq1400.next 40 (y:=q1440) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1480 : Pair := by
  have h : LaneCheckpoint (q.run 1440 q1440 40).u (q.run 1440 q1440 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1480 : q.Point 1480 q1480 :=
  hq1440.next 40 (y:=q1480) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1520 : Pair := by
  have h : LaneCheckpoint (q.run 1480 q1480 40).u (q.run 1480 q1480 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1520 : q.Point 1520 q1520 :=
  hq1480.next 40 (y:=q1520) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1560 : Pair := by
  have h : LaneCheckpoint (q.run 1520 q1520 40).u (q.run 1520 q1520 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1560 : q.Point 1560 q1560 :=
  hq1520.next 40 (y:=q1560) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1600 : Pair := by
  have h : LaneCheckpoint (q.run 1560 q1560 40).u (q.run 1560 q1560 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1600 : q.Point 1600 q1600 :=
  hq1560.next 40 (y:=q1600) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1640 : Pair := by
  have h : LaneCheckpoint (q.run 1600 q1600 40).u (q.run 1600 q1600 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1640 : q.Point 1640 q1640 :=
  hq1600.next 40 (y:=q1640) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1680 : Pair := by
  have h : LaneCheckpoint (q.run 1640 q1640 40).u (q.run 1640 q1640 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1680 : q.Point 1680 q1680 :=
  hq1640.next 40 (y:=q1680) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1720 : Pair := by
  have h : LaneCheckpoint (q.run 1680 q1680 40).u (q.run 1680 q1680 40).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1720 : q.Point 1720 q1720 :=
  hq1680.next 40 (y:=q1720) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1739 : Pair := by
  have h : LaneCheckpoint (q.run 1720 q1720 19).u (q.run 1720 q1720 19).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1739 : q.Point 1739 q1739 :=
  hq1720.next 19 (y:=q1739) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b0 : Part z 204800 208640 := restarted hp280 hq560 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b1 : Part z 208640 214400 := restarted hp280 hq600 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b2 : Part z 214400 218240 := restarted hp280 hq600 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b3 : Part z 218240 220160 := restarted hp280 hq600 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b4 : Part z 220160 224000 := restarted hp280 hq640 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b5 : Part z 224000 233600 := restarted hp320 hq640 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b6 : Part z 233600 240640 := restarted hp320 hq680 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b7 : Part z 240640 245120 := restarted hp320 hq680 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b8 : Part z 245120 249600 := restarted hp320 hq680 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b9 : Part z 249600 254080 := restarted hp360 hq720 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b10 : Part z 254080 263040 := restarted hp360 hq720 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b11 : Part z 263040 276480 := restarted hp360 hq760 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b12 : Part z 276480 285440 := restarted hp400 hq800 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b13 : Part z 285440 289920 := restarted hp400 hq800 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b14 : Part z 289920 298880 := restarted hp400 hq840 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b15 : Part z 298880 303360 := restarted hp400 hq840 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b16 : Part z 303360 307840 := restarted hp440 hq880 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b17 : Part z 307840 321280 := restarted hp440 hq880 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b18 : Part z 321280 325760 := restarted hp440 hq920 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b19 : Part z 325760 330240 := restarted hp440 hq920 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b20 : Part z 330240 334720 := restarted hp480 hq960 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b21 : Part z 334720 348160 := restarted hp480 hq960 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b22 : Part z 348160 357120 := restarted hp480 hq1000 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b23 : Part z 357120 370560 := restarted hp520 hq1040 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b24 : Part z 370560 379520 := restarted hp520 hq1080 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b25 : Part z 379520 384000 := restarted hp520 hq1080 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b26 : Part z 384000 394240 := restarted hp560 hq1120 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b27 : Part z 394240 404480 := restarted hp560 hq1160 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b28 : Part z 404480 409600 := restarted hp560 hq1160 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b29 : Part z 409600 419840 := restarted hp600 hq1200 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b30 : Part z 419840 424960 := restarted hp600 hq1200 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b31 : Part z 424960 435200 := restarted hp600 hq1240 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b32 : Part z 435200 450560 := restarted hp640 hq1280 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b33 : Part z 450560 460800 := restarted hp640 hq1320 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b34 : Part z 460800 467200 := restarted hp640 hq1320 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b35 : Part z 467200 480000 := restarted hp680 hq1360 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b36 : Part z 480000 486400 := restarted hp680 hq1400 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b37 : Part z 486400 492800 := restarted hp680 hq1400 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b38 : Part z 492800 499200 := restarted hp720 hq1440 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b39 : Part z 499200 505600 := restarted hp720 hq1440 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b40 : Part z 505600 518400 := restarted hp720 hq1480 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b41 : Part z 518400 531200 := restarted hp760 hq1520 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b42 : Part z 531200 537600 := restarted hp760 hq1560 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b43 : Part z 537600 544000 := restarted hp760 hq1560 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b44 : Part z 544000 550400 := restarted hp800 hq1600 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b45 : Part z 550400 556800 := restarted hp800 hq1600 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b46 : Part z 556800 569600 := restarted hp800 hq1640 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b47 : Part z 569600 588800 := restarted hp840 hq1680 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem checked : verify z = true :=
  (((((b0.join (b1.join b2)).join (b3.join (b4.join b5))).join ((b6.join (b7.join b8)).join (b9.join (b10.join b11)))).join (((b12.join (b13.join b14)).join (b15.join (b16.join b17))).join ((b18.join (b19.join b20)).join (b21.join (b22.join b23))))).join ((((b24.join (b25.join b26)).join (b27.join (b28.join b29))).join ((b30.join (b31.join b32)).join (b33.join (b34.join b35)))).join (((b36.join (b37.join b38)).join (b39.join (b40.join b41))).join ((b42.join (b43.join b44)).join (b45.join (b46.join b47)))))).whole hp911 hq1739 (by decide)
end Part9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem cert9 : Verify 9 = true := Part9.checked

end SignedReflection.Reciprocal.S09
end
end
