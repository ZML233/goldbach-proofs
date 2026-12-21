import Conjectures.Goldbach.ZwsAll.Batch44

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- Chen.Intervals.S09.S09Test8 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
namespace Part8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
structure LaneCheckpoint (u d : Nat) : Prop where
  tr : True

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def LaneCheckpoint.out {u d : Nat} (_ : LaneCheckpoint u d) : Pair := ⟨u,d⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def z := s09Group 8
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
def p56 : Pair := by
  have h : LaneCheckpoint (p.run 0 p0 56).u (p.run 0 p0 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp56 : p.Point 56 p56 :=
  hp0.next 56 (y:=p56) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p112 : Pair := by
  have h : LaneCheckpoint (p.run 56 p56 56).u (p.run 56 p56 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp112 : p.Point 112 p112 :=
  hp56.next 56 (y:=p112) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p168 : Pair := by
  have h : LaneCheckpoint (p.run 112 p112 56).u (p.run 112 p112 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp168 : p.Point 168 p168 :=
  hp112.next 56 (y:=p168) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p224 : Pair := by
  have h : LaneCheckpoint (p.run 168 p168 56).u (p.run 168 p168 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp224 : p.Point 224 p224 :=
  hp168.next 56 (y:=p224) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p280 : Pair := by
  have h : LaneCheckpoint (p.run 224 p224 56).u (p.run 224 p224 56).d := ⟨True.intro⟩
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
  hp224.next 56 (y:=p280) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p336 : Pair := by
  have h : LaneCheckpoint (p.run 280 p280 56).u (p.run 280 p280 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp336 : p.Point 336 p336 :=
  hp280.next 56 (y:=p336) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p392 : Pair := by
  have h : LaneCheckpoint (p.run 336 p336 56).u (p.run 336 p336 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp392 : p.Point 392 p392 :=
  hp336.next 56 (y:=p392) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p448 : Pair := by
  have h : LaneCheckpoint (p.run 392 p392 56).u (p.run 392 p392 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp448 : p.Point 448 p448 :=
  hp392.next 56 (y:=p448) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p504 : Pair := by
  have h : LaneCheckpoint (p.run 448 p448 56).u (p.run 448 p448 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp504 : p.Point 504 p504 :=
  hp448.next 56 (y:=p504) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p560 : Pair := by
  have h : LaneCheckpoint (p.run 504 p504 56).u (p.run 504 p504 56).d := ⟨True.intro⟩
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
  hp504.next 56 (y:=p560) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p616 : Pair := by
  have h : LaneCheckpoint (p.run 560 p560 56).u (p.run 560 p560 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp616 : p.Point 616 p616 :=
  hp560.next 56 (y:=p616) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def p621 : Pair := by
  have h : LaneCheckpoint (p.run 616 p616 5).u (p.run 616 p616 5).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hp621 : p.Point 621 p621 :=
  hp616.next 5 (y:=p621) (by decide +kernel)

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
def q56 : Pair := by
  have h : LaneCheckpoint (q.run 0 q0 56).u (q.run 0 q0 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq56 : q.Point 56 q56 :=
  hq0.next 56 (y:=q56) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q112 : Pair := by
  have h : LaneCheckpoint (q.run 56 q56 56).u (q.run 56 q56 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq112 : q.Point 112 q112 :=
  hq56.next 56 (y:=q112) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q168 : Pair := by
  have h : LaneCheckpoint (q.run 112 q112 56).u (q.run 112 q112 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq168 : q.Point 168 q168 :=
  hq112.next 56 (y:=q168) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q224 : Pair := by
  have h : LaneCheckpoint (q.run 168 q168 56).u (q.run 168 q168 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq224 : q.Point 224 q224 :=
  hq168.next 56 (y:=q224) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q280 : Pair := by
  have h : LaneCheckpoint (q.run 224 q224 56).u (q.run 224 q224 56).d := ⟨True.intro⟩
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
  hq224.next 56 (y:=q280) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q336 : Pair := by
  have h : LaneCheckpoint (q.run 280 q280 56).u (q.run 280 q280 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq336 : q.Point 336 q336 :=
  hq280.next 56 (y:=q336) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q392 : Pair := by
  have h : LaneCheckpoint (q.run 336 q336 56).u (q.run 336 q336 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq392 : q.Point 392 q392 :=
  hq336.next 56 (y:=q392) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q448 : Pair := by
  have h : LaneCheckpoint (q.run 392 q392 56).u (q.run 392 q392 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq448 : q.Point 448 q448 :=
  hq392.next 56 (y:=q448) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q504 : Pair := by
  have h : LaneCheckpoint (q.run 448 q448 56).u (q.run 448 q448 56).d := ⟨True.intro⟩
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
  hq448.next 56 (y:=q504) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q560 : Pair := by
  have h : LaneCheckpoint (q.run 504 q504 56).u (q.run 504 q504 56).d := ⟨True.intro⟩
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
  hq504.next 56 (y:=q560) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q616 : Pair := by
  have h : LaneCheckpoint (q.run 560 q560 56).u (q.run 560 q560 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq616 : q.Point 616 q616 :=
  hq560.next 56 (y:=q616) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q672 : Pair := by
  have h : LaneCheckpoint (q.run 616 q616 56).u (q.run 616 q616 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq672 : q.Point 672 q672 :=
  hq616.next 56 (y:=q672) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q728 : Pair := by
  have h : LaneCheckpoint (q.run 672 q672 56).u (q.run 672 q672 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq728 : q.Point 728 q728 :=
  hq672.next 56 (y:=q728) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q784 : Pair := by
  have h : LaneCheckpoint (q.run 728 q728 56).u (q.run 728 q728 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq784 : q.Point 784 q784 :=
  hq728.next 56 (y:=q784) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q840 : Pair := by
  have h : LaneCheckpoint (q.run 784 q784 56).u (q.run 784 q784 56).d := ⟨True.intro⟩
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
  hq784.next 56 (y:=q840) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q896 : Pair := by
  have h : LaneCheckpoint (q.run 840 q840 56).u (q.run 840 q840 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq896 : q.Point 896 q896 :=
  hq840.next 56 (y:=q896) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q952 : Pair := by
  have h : LaneCheckpoint (q.run 896 q896 56).u (q.run 896 q896 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq952 : q.Point 952 q952 :=
  hq896.next 56 (y:=q952) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1008 : Pair := by
  have h : LaneCheckpoint (q.run 952 q952 56).u (q.run 952 q952 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1008 : q.Point 1008 q1008 :=
  hq952.next 56 (y:=q1008) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1064 : Pair := by
  have h : LaneCheckpoint (q.run 1008 q1008 56).u (q.run 1008 q1008 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1064 : q.Point 1064 q1064 :=
  hq1008.next 56 (y:=q1064) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1120 : Pair := by
  have h : LaneCheckpoint (q.run 1064 q1064 56).u (q.run 1064 q1064 56).d := ⟨True.intro⟩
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
  hq1064.next 56 (y:=q1120) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1176 : Pair := by
  have h : LaneCheckpoint (q.run 1120 q1120 56).u (q.run 1120 q1120 56).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1176 : q.Point 1176 q1176 :=
  hq1120.next 56 (y:=q1176) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
def q1197 : Pair := by
  have h : LaneCheckpoint (q.run 1176 q1176 21).u (q.run 1176 q1176 21).d := ⟨True.intro⟩
  conv at h =>
    arg 1
    whnf
  conv at h =>
    arg 2
    whnf
  exact LaneCheckpoint.out h
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem hq1197 : q.Point 1197 q1197 :=
  hq1176.next 21 (y:=q1197) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b0 : Part z 115200 117760 := restarted hp280 hq616 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b1 : Part z 117760 120320 := restarted hp280 hq672 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b2 : Part z 120320 128000 := restarted hp336 hq672 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b3 : Part z 128000 133120 := restarted hp336 hq728 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b4 : Part z 133120 135680 := restarted hp336 hq728 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b5 : Part z 135680 140800 := restarted hp336 hq784 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b6 : Part z 140800 145920 := restarted hp392 hq784 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b7 : Part z 145920 153600 := restarted hp392 hq840 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b8 : Part z 153600 156160 := restarted hp392 hq840 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b9 : Part z 156160 158720 := restarted hp448 hq896 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b10 : Part z 158720 166400 := restarted hp448 hq896 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b11 : Part z 166400 171520 := restarted hp448 hq952 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b12 : Part z 171520 174080 := restarted hp448 hq952 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b13 : Part z 174080 179200 := restarted hp448 hq1008 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b14 : Part z 179200 184320 := restarted hp504 hq1008 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b15 : Part z 184320 192000 := restarted hp504 hq1064 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b16 : Part z 192000 197120 := restarted hp504 hq1120 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem b17 : Part z 197120 204800 := restarted hp560 hq1120 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem checked : verify z = true :=
  ((((b0.join b1).join (b2.join b3)).join ((b4.join b5).join (b6.join (b7.join b8)))).join (((b9.join b10).join (b11.join b12)).join ((b13.join b14).join (b15.join (b16.join b17))))).whole hp621 hq1197 (by decide)
end Part8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem cert8 : Verify 8 = true := Part8.checked

end SignedReflection.Reciprocal.S09
end
end
