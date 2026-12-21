import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Foundation

section

namespace HamDecomp.Strip

theorem prog4010 : Fixed 4 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨3,0,9,8⟩,⟨0,9,6,10⟩,⟨4,6,0,2⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l5
  cases w
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g1
    have g3 : y2 3 = X 0 := (h2.vert 3 rfl).trans g1
    have g4 : y1 0 = X 0 := (h1.exit 0 rfl).trans g2
    have g5 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h2.pin 3 rfl).symm.trans g3
    have g7 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g4
    have g8 : y1 3 = X 0 := (h1.exit 3 rfl).trans g5
    have g9 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g7
    have g10 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g8
    have g11 : y2 1 = X 0 := (h2.enter 1 rfl).trans g9
    have g12 : y0 3 = X 0 := (h0.exit 3 rfl).trans g10
    have g13 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g11
    have g14 : X 1 = X 0 := (h2.pin 1 rfl).symm.trans g11
    have g15 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g12
    have g16 : y3 1 = X 0 := (h3.enter 1 rfl).trans g13
    have g17 : y4 3 = X 0 := (h4.exit 3 rfl).trans g15
    have g18 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g16
    have g19 : l4 3 = X 0 := (h4.enter 3 rfl).symm.trans g17
    have g20 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g18
    have g21 : y3 3 = X 0 := (h3.exit 3 rfl).trans g19
    have g22 : y2 2 = X 0 := (h2.exit 2 rfl).trans g20
    have g23 : y3 0 = X 0 := (h3.vert 3 rfl).symm.trans g21
    have g24 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g22
    have g25 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g22
    have g26 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g23
    have g27 : y1 2 = X 0 := (h1.exit 2 rfl).trans g24
    have g28 : y4 0 = X 0 := (h4.enter 0 rfl).trans g26
    have g29 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g27
    have g30 : l0 0 = X 0 := (h4.exit 0 rfl).symm.trans g28
    have g31 : y0 2 = X 0 := (h0.exit 2 rfl).trans g29
    have g32 : y0 0 = X 0 := (h0.enter 0 rfl).trans g30
    have g33 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g31
    have g34 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g32
    have g35 : y4 2 = X 0 := (h4.exit 2 rfl).trans g33
    have g36 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g34
    have g37 : y4 1 = X 0 := (h4.vert 1 rfl).trans g35
    exact (e0.mpr ⟨all4 X y0 g32 g34 g31 g12,(e1.mpr ⟨all4 X y1 g4 g7 g27 g8,(e2.mpr ⟨all4 X y2 g1 g11 g22 g3,(e3.mpr ⟨all4 X y3 g23 g16 g18 g21,(e4.mpr ⟨all4 X y4 g28 g37 g35 g17,hp⟩)⟩)⟩)⟩)⟩)
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g3 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g1
    have g4 : y4 3 = X 0 := (h4.vert 3 rfl).trans g2
    have g5 : y3 0 = X 0 := (h3.enter 0 rfl).trans g3
    have g6 : X 3 = X 0 := (h4.pin 3 rfl).symm.trans g4
    have g7 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g5
    have g8 : y2 3 = X 0 := (h2.pin 3 rfl).trans g6
    have g9 : l4 1 = X 0 := (h3.exit 1 rfl).symm.trans g7
    have g10 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g8
    have g11 : y4 1 = X 0 := (h4.enter 1 rfl).trans g9
    have g12 : y3 3 = X 0 := (h3.enter 3 rfl).trans g10
    have g13 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g11
    have g14 : y3 2 = X 0 := (h3.vert 2 rfl).trans g12
    have g15 : y0 1 = X 0 := (h0.pin 1 rfl).trans g13
    have g16 : y2 1 = X 0 := (h2.pin 1 rfl).trans g13
    have g17 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g14
    have g18 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g15
    have g19 : y4 2 = X 0 := (h4.enter 2 rfl).trans g17
    have g20 : y1 1 = X 0 := (h1.enter 1 rfl).trans g18
    have g21 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g19
    have g22 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g20
    have g23 : y0 2 = X 0 := (h0.pin 2 rfl).trans g21
    have g24 : y2 2 = X 0 := (h2.pin 2 rfl).trans g21
    have g25 : y1 3 = X 0 := (h1.vert 2 rfl).symm.trans g22
    have g26 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g23
    have g27 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g25
    have g28 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g26
    have g29 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g27
    exact (e0.mpr ⟨all4 X y0 g28 g15 g23 g26,(e1.mpr ⟨all4 X y1 g27 g20 g22 g25,(e2.mpr ⟨all4 X y2 g1 g16 g24 g8,(e3.mpr ⟨all4 X y3 g5 g7 g14 g12,(e4.mpr ⟨all4 X y4 g2 g11 g19 g4,hp⟩)⟩)⟩)⟩)⟩)

theorem prog4011 : Fixed 4 [⟨1,1,14,5⟩,⟨2,14,1,5⟩,⟨3,1,8,8⟩,⟨0,8,1,8⟩,⟨4,1,14,10⟩,⟨0,14,1,10⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l6
  cases w
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g1
    have g3 : y2 3 = X 0 := (h2.vert 3 rfl).trans g1
    have g4 : y3 0 = X 0 := (h3.enter 0 rfl).trans g2
    have g5 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h2.pin 3 rfl).symm.trans g3
    have g7 : y3 3 = X 0 := (h3.vert 3 rfl).trans g4
    have g8 : y1 3 = X 0 := (h1.exit 3 rfl).trans g5
    have g9 : l4 3 = X 0 := (h3.exit 3 rfl).symm.trans g7
    have g10 : y1 2 = X 0 := (h1.vert 2 rfl).trans g8
    have g11 : y4 3 = X 0 := (h4.enter 3 rfl).trans g9
    have g12 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g10
    have g13 : y4 0 = X 0 := (h4.vert 3 rfl).symm.trans g11
    have g14 : y2 2 = X 0 := (h2.enter 2 rfl).trans g12
    have g15 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g13
    have g16 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g14
    have g17 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g14
    have g18 : y5 0 = X 0 := (h5.enter 0 rfl).trans g15
    have g19 : y3 2 = X 0 := (h3.enter 2 rfl).trans g16
    have g20 : y5 3 = X 0 := (h5.vert 3 rfl).trans g18
    have g21 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g19
    have g22 : l0 3 = X 0 := (h5.exit 3 rfl).symm.trans g20
    have g23 : y4 2 = X 0 := (h4.enter 2 rfl).trans g21
    have g24 : y0 3 = X 0 := (h0.enter 3 rfl).trans g22
    have g25 : y4 1 = X 0 := (h4.vert 1 rfl).trans g23
    have g26 : y0 2 = X 0 := (h0.vert 2 rfl).trans g24
    have g27 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g25
    have g28 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g26
    have g29 : y3 1 = X 0 := (h3.exit 1 rfl).trans g27
    have g30 : y5 2 = X 0 := (h5.exit 2 rfl).trans g28
    have g31 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g29
    have g32 : y5 1 = X 0 := (h5.vert 1 rfl).trans g30
    have g33 : y2 1 = X 0 := (h2.exit 1 rfl).trans g31
    have g34 : l0 1 = X 0 := (h5.exit 1 rfl).symm.trans g32
    have g35 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g33
    have g36 : X 1 = X 0 := (h2.pin 1 rfl).symm.trans g33
    have g37 : y0 1 = X 0 := (h0.enter 1 rfl).trans g34
    have g38 : y1 1 = X 0 := (h1.exit 1 rfl).trans g35
    have g39 : y0 0 = X 0 := (h0.vert 0 rfl).trans g37
    have g40 : y1 0 = X 0 := (h1.vert 0 rfl).trans g38
    have g41 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g39
    exact (e0.mpr ⟨all4 X y0 g39 g37 g26 g24,(e1.mpr ⟨all4 X y1 g40 g38 g10 g8,(e2.mpr ⟨all4 X y2 g1 g33 g14 g3,(e3.mpr ⟨all4 X y3 g4 g29 g19 g7,(e4.mpr ⟨all4 X y4 g13 g25 g23 g11,(e5.mpr ⟨all4 X y5 g18 g32 g30 g20,hp⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g3 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g1
    have g4 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g2
    have g5 : y1 0 = X 0 := (h1.exit 0 rfl).trans g3
    have g6 : y3 0 = X 0 := (h3.exit 0 rfl).trans g4
    have g7 : y1 3 = X 0 := (h1.vert 3 rfl).trans g5
    have g8 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g6
    have g9 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g7
    have g10 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g8
    have g11 : y0 3 = X 0 := (h0.exit 3 rfl).trans g9
    have g12 : y3 3 = X 0 := (h3.vert 2 rfl).symm.trans g10
    have g13 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g11
    have g14 : l3 3 = X 0 := (h3.enter 3 rfl).symm.trans g12
    have g15 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g13
    have g16 : y2 3 = X 0 := (h2.exit 3 rfl).trans g14
    have g17 : y5 0 = X 0 := (h5.exit 0 rfl).trans g15
    have g18 : X 3 = X 0 := (h2.pin 3 rfl).symm.trans g16
    have g19 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g17
    have g20 : y4 3 = X 0 := (h4.pin 3 rfl).trans g18
    have g21 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g19
    have g22 : l5 3 = X 0 := (h4.exit 3 rfl).symm.trans g20
    have g23 : y4 1 = X 0 := (h4.exit 1 rfl).trans g21
    have g24 : y5 3 = X 0 := (h5.enter 3 rfl).trans g22
    have g25 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g23
    have g26 : y5 2 = X 0 := (h5.vert 2 rfl).trans g24
    have g27 : y0 1 = X 0 := (h0.pin 1 rfl).trans g25
    have g28 : y2 1 = X 0 := (h2.pin 1 rfl).trans g25
    have g29 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g26
    have g30 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g27
    have g31 : y4 2 = X 0 := (h4.exit 2 rfl).trans g29
    have g32 : y1 1 = X 0 := (h1.enter 1 rfl).trans g30
    have g33 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g31
    have g34 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g32
    have g35 : y0 2 = X 0 := (h0.pin 2 rfl).trans g33
    have g36 : y2 2 = X 0 := (h2.pin 2 rfl).trans g33
    have g37 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g34
    exact (e0.mpr ⟨all4 X y0 g13 g27 g35 g11,(e1.mpr ⟨all4 X y1 g5 g32 g34 g7,(e2.mpr ⟨all4 X y2 g1 g28 g36 g16,(e3.mpr ⟨all4 X y3 g6 g8 g10 g12,(e4.mpr ⟨all4 X y4 g2 g23 g31 g20,(e5.mpr ⟨all4 X y5 g17 g19 g26 g24,hp⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4012 : Fixed 4 [⟨1,9,3,9⟩,⟨2,3,0,1⟩,⟨3,0,0,0⟩,⟨0,0,6,2⟩,⟨4,6,9,10⟩,⟨0,9,12,12⟩,⟨0,12,9,12⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l7
  cases w
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g1
    have g3 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g1
    have g4 : y1 0 = X 0 := (h1.exit 0 rfl).trans g2
    have g5 : y3 0 = X 0 := (h3.enter 0 rfl).trans g3
    have g6 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g4
    have g7 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g5
    have g8 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g6
    have g9 : y4 0 = X 0 := (h4.enter 0 rfl).trans g7
    have g10 : y2 1 = X 0 := (h2.enter 1 rfl).trans g8
    have g11 : y4 3 = X 0 := (h4.vert 3 rfl).trans g9
    have g12 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g10
    have g13 : X 1 = X 0 := (h2.pin 1 rfl).symm.trans g10
    have g14 : l4 3 = X 0 := (h4.enter 3 rfl).symm.trans g11
    have g15 : y3 1 = X 0 := (h3.enter 1 rfl).trans g12
    have g16 : y3 3 = X 0 := (h3.exit 3 rfl).trans g14
    have g17 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g15
    have g18 : l3 3 = X 0 := (h3.enter 3 rfl).symm.trans g16
    have g19 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g17
    have g20 : y2 3 = X 0 := (h2.exit 3 rfl).trans g18
    have g21 : y2 2 = X 0 := (h2.exit 2 rfl).trans g19
    have g22 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g20
    have g23 : X 3 = X 0 := (h2.pin 3 rfl).symm.trans g20
    have g24 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g21
    have g25 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g21
    have g26 : y1 3 = X 0 := (h1.exit 3 rfl).trans g22
    have g27 : y1 2 = X 0 := (h1.exit 2 rfl).trans g24
    have g28 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g26
    have g29 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g27
    have g30 : y0 3 = X 0 := (h0.exit 3 rfl).trans g28
    have g31 : y0 2 = X 0 := (h0.exit 2 rfl).trans g29
    have g32 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g30
    have g33 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g31
    have g34 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g32
    have g35 : y6 2 = X 0 := (h6.exit 2 rfl).trans g33
    have g36 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g34
    have g37 : y6 3 = X 0 := (h6.vert 2 rfl).symm.trans g35
    have g38 : y6 1 = X 0 := (h6.exit 1 rfl).trans g36
    have g39 : y6 0 = X 0 := (h6.vert 3 rfl).symm.trans g37
    have g40 : l6 1 = X 0 := (h6.enter 1 rfl).symm.trans g38
    have g41 : l6 0 = X 0 := (h6.enter 0 rfl).symm.trans g39
    have g42 : y5 1 = X 0 := (h5.exit 1 rfl).trans g40
    have g43 : y5 0 = X 0 := (h5.exit 0 rfl).trans g41
    have g44 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g42
    have g45 : y5 3 = X 0 := (h5.vert 3 rfl).trans g43
    have g46 : y4 1 = X 0 := (h4.exit 1 rfl).trans g44
    have g47 : y5 2 = X 0 := (h5.vert 2 rfl).trans g45
    have g48 : y4 2 = X 0 := (h4.vert 1 rfl).symm.trans g46
    have g49 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g47
    exact (e0.mpr ⟨all4 X y0 g32 g34 g31 g30,(e1.mpr ⟨all4 X y1 g4 g6 g27 g26,(e2.mpr ⟨all4 X y2 g1 g10 g21 g20,(e3.mpr ⟨all4 X y3 g5 g15 g17 g16,(e4.mpr ⟨all4 X y4 g9 g46 g48 g11,(e5.mpr ⟨all4 X y5 g43 g42 g47 g45,(e6.mpr ⟨all4 X y6 g39 g38 g35 g37,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g3 : y2 3 = X 0 := (h2.vert 3 rfl).trans g1
    have g4 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g2
    have g5 : X 3 = X 0 := (h2.pin 3 rfl).symm.trans g3
    have g6 : y5 0 = X 0 := (h5.enter 0 rfl).trans g4
    have g7 : y4 3 = X 0 := (h4.pin 3 rfl).trans g5
    have g8 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g6
    have g9 : l5 3 = X 0 := (h4.exit 3 rfl).symm.trans g7
    have g10 : y5 2 = X 0 := (h5.vert 1 rfl).symm.trans g8
    have g11 : y5 3 = X 0 := (h5.enter 3 rfl).trans g9
    have g12 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g10
    have g13 : l6 3 = X 0 := (h5.exit 3 rfl).symm.trans g11
    have g14 : y6 2 = X 0 := (h6.enter 2 rfl).trans g12
    have g15 : y6 3 = X 0 := (h6.enter 3 rfl).trans g13
    have g16 : y6 1 = X 0 := (h6.vert 1 rfl).trans g14
    have g17 : l0 3 = X 0 := (h6.exit 3 rfl).symm.trans g15
    have g18 : y6 0 = X 0 := (h6.vert 0 rfl).trans g16
    have g19 : y0 3 = X 0 := (h0.enter 3 rfl).trans g17
    have g20 : l0 0 = X 0 := (h6.exit 0 rfl).symm.trans g18
    have g21 : y0 2 = X 0 := (h0.vert 2 rfl).trans g19
    have g22 : y0 0 = X 0 := (h0.enter 0 rfl).trans g20
    have g23 : X 2 = X 0 := (h0.pin 2 rfl).symm.trans g21
    have g24 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g22
    have g25 : y2 2 = X 0 := (h2.pin 2 rfl).trans g23
    have g26 : y4 2 = X 0 := (h4.pin 2 rfl).trans g23
    have g27 : y1 0 = X 0 := (h1.enter 0 rfl).trans g24
    have g28 : l4 2 = X 0 := (h4.enter 2 rfl).symm.trans g26
    have g29 : y1 3 = X 0 := (h1.vert 3 rfl).trans g27
    have g30 : y3 2 = X 0 := (h3.exit 2 rfl).trans g28
    have g31 : y1 2 = X 0 := (h1.vert 2 rfl).trans g29
    have g32 : y3 3 = X 0 := (h3.vert 2 rfl).symm.trans g30
    have g33 : y1 1 = X 0 := (h1.vert 1 rfl).trans g31
    have g34 : y3 0 = X 0 := (h3.vert 3 rfl).symm.trans g32
    have g35 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g33
    have g36 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g34
    have g37 : y0 1 = X 0 := (h0.exit 1 rfl).trans g35
    have g38 : l4 1 = X 0 := (h3.exit 1 rfl).symm.trans g36
    have g39 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g37
    have g40 : y4 1 = X 0 := (h4.enter 1 rfl).trans g38
    have g41 : y2 1 = X 0 := (h2.pin 1 rfl).trans g39
    exact (e0.mpr ⟨all4 X y0 g22 g37 g21 g19,(e1.mpr ⟨all4 X y1 g27 g33 g31 g29,(e2.mpr ⟨all4 X y2 g1 g41 g25 g3,(e3.mpr ⟨all4 X y3 g34 g36 g30 g32,(e4.mpr ⟨all4 X y4 g2 g40 g26 g7,(e5.mpr ⟨all4 X y5 g6 g8 g10 g11,(e6.mpr ⟨all4 X y6 g18 g16 g14 g15,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4020 : Fixed 4 [⟨1,0,3,1⟩,⟨2,3,9,9⟩,⟨3,9,0,8⟩,⟨0,0,12,4⟩,⟨0,12,15,14⟩,⟨4,15,0,10⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l6
  cases w
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g1
    have g3 : y2 3 = X 0 := (h2.vert 3 rfl).trans g1
    have g4 : y3 0 = X 0 := (h3.enter 0 rfl).trans g2
    have g5 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h2.pin 3 rfl).symm.trans g3
    have g7 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g4
    have g8 : y3 3 = X 0 := (h3.enter 3 rfl).trans g5
    have g9 : y4 0 = X 0 := (h4.enter 0 rfl).trans g7
    have g10 : y3 2 = X 0 := (h3.vert 2 rfl).trans g8
    have g11 : y4 3 = X 0 := (h4.vert 3 rfl).trans g9
    have g12 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g10
    have g13 : y4 2 = X 0 := (h4.vert 2 rfl).trans g11
    have g14 : y2 2 = X 0 := (h2.exit 2 rfl).trans g12
    have g15 : y4 1 = X 0 := (h4.vert 1 rfl).trans g13
    have g16 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g14
    have g17 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g14
    have g18 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g15
    have g19 : y1 2 = X 0 := (h1.exit 2 rfl).trans g16
    have g20 : y3 1 = X 0 := (h3.exit 1 rfl).trans g18
    have g21 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g19
    have g22 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g20
    have g23 : y0 2 = X 0 := (h0.exit 2 rfl).trans g21
    have g24 : y2 1 = X 0 := (h2.exit 1 rfl).trans g22
    have g25 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g23
    have g26 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g24
    have g27 : X 1 = X 0 := (h2.pin 1 rfl).symm.trans g24
    have g28 : y5 2 = X 0 := (h5.exit 2 rfl).trans g25
    have g29 : y1 1 = X 0 := (h1.exit 1 rfl).trans g26
    have g30 : y5 1 = X 0 := (h5.vert 1 rfl).trans g28
    have g31 : y1 0 = X 0 := (h1.vert 0 rfl).trans g29
    have g32 : l0 1 = X 0 := (h5.exit 1 rfl).symm.trans g30
    have g33 : y1 3 = X 0 := (h1.vert 3 rfl).trans g31
    have g34 : y0 1 = X 0 := (h0.enter 1 rfl).trans g32
    have g35 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g33
    have g36 : y0 0 = X 0 := (h0.vert 0 rfl).trans g34
    have g37 : y0 3 = X 0 := (h0.exit 3 rfl).trans g35
    have g38 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g36
    have g39 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g37
    have g40 : y5 0 = X 0 := (h5.exit 0 rfl).trans g38
    have g41 : y5 3 = X 0 := (h5.exit 3 rfl).trans g39
    exact (e0.mpr ⟨all4 X y0 g36 g34 g23 g37,(e1.mpr ⟨all4 X y1 g31 g29 g19 g33,(e2.mpr ⟨all4 X y2 g1 g24 g14 g3,(e3.mpr ⟨all4 X y3 g4 g20 g10 g8,(e4.mpr ⟨all4 X y4 g9 g15 g13 g11,(e5.mpr ⟨all4 X y5 g40 g30 g28 g41,hp⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : y5 0 = X 0 := (h5.pin 0 rfl)
    have g3 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g1
    have g4 : l5 0 = X 0 := (h5.enter 0 rfl).symm.trans g2
    have g5 : y1 0 = X 0 := (h1.exit 0 rfl).trans g3
    have g6 : y4 0 = X 0 := (h4.exit 0 rfl).trans g4
    have g7 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g5
    have g8 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g6
    have g9 : y0 0 = X 0 := (h0.exit 0 rfl).trans g7
    have g10 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g8
    have g11 : y0 3 = X 0 := (h0.vert 3 rfl).trans g9
    have g12 : y5 1 = X 0 := (h5.enter 1 rfl).trans g10
    have g13 : y0 2 = X 0 := (h0.vert 2 rfl).trans g11
    have g14 : X 1 = X 0 := (h5.pin 1 rfl).symm.trans g12
    have g15 : X 2 = X 0 := (h0.pin 2 rfl).symm.trans g13
    have g16 : y0 1 = X 0 := (h0.pin 1 rfl).trans g14
    have g17 : y2 1 = X 0 := (h2.pin 1 rfl).trans g14
    have g18 : y2 2 = X 0 := (h2.pin 2 rfl).trans g15
    have g19 : y5 2 = X 0 := (h5.pin 2 rfl).trans g15
    have g20 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g16
    have g21 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g19
    have g22 : y1 1 = X 0 := (h1.enter 1 rfl).trans g20
    have g23 : y4 2 = X 0 := (h4.exit 2 rfl).trans g21
    have g24 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g22
    have g25 : l4 2 = X 0 := (h4.enter 2 rfl).symm.trans g23
    have g26 : y1 3 = X 0 := (h1.vert 2 rfl).symm.trans g24
    have g27 : y3 2 = X 0 := (h3.exit 2 rfl).trans g25
    have g28 : l2 3 = X 0 := (h1.exit 3 rfl).symm.trans g26
    have g29 : y3 1 = X 0 := (h3.vert 1 rfl).trans g27
    have g30 : y2 3 = X 0 := (h2.enter 3 rfl).trans g28
    have g31 : y3 0 = X 0 := (h3.vert 0 rfl).trans g29
    have g32 : X 3 = X 0 := (h2.pin 3 rfl).symm.trans g30
    have g33 : y3 3 = X 0 := (h3.vert 3 rfl).trans g31
    have g34 : y5 3 = X 0 := (h5.pin 3 rfl).trans g32
    have g35 : l4 3 = X 0 := (h3.exit 3 rfl).symm.trans g33
    have g36 : l5 3 = X 0 := (h5.enter 3 rfl).symm.trans g34
    have g37 : y4 3 = X 0 := (h4.enter 3 rfl).trans g35
    exact (e0.mpr ⟨all4 X y0 g9 g16 g13 g11,(e1.mpr ⟨all4 X y1 g5 g22 g24 g26,(e2.mpr ⟨all4 X y2 g1 g17 g18 g30,(e3.mpr ⟨all4 X y3 g31 g29 g27 g33,(e4.mpr ⟨all4 X y4 g6 g8 g23 g37,(e5.mpr ⟨all4 X y5 g2 g12 g19 g34,hp⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4021 : Fixed 4 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨3,0,9,8⟩,⟨0,9,12,12⟩,⟨0,12,6,6⟩,⟨4,6,9,10⟩,⟨0,9,0,8⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l7
  cases w
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g1
    have g3 : y2 3 = X 0 := (h2.vert 3 rfl).trans g1
    have g4 : y1 0 = X 0 := (h1.exit 0 rfl).trans g2
    have g5 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h2.pin 3 rfl).symm.trans g3
    have g7 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g4
    have g8 : y1 3 = X 0 := (h1.exit 3 rfl).trans g5
    have g9 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g7
    have g10 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g8
    have g11 : y2 1 = X 0 := (h2.enter 1 rfl).trans g9
    have g12 : y0 3 = X 0 := (h0.exit 3 rfl).trans g10
    have g13 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g11
    have g14 : X 1 = X 0 := (h2.pin 1 rfl).symm.trans g11
    have g15 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g12
    have g16 : y3 1 = X 0 := (h3.enter 1 rfl).trans g13
    have g17 : y6 3 = X 0 := (h6.exit 3 rfl).trans g15
    have g18 : l4 1 = X 0 := (h3.exit 1 rfl).symm.trans g16
    have g19 : y6 0 = X 0 := (h6.vert 3 rfl).symm.trans g17
    have g20 : y4 1 = X 0 := (h4.enter 1 rfl).trans g18
    have g21 : l0 0 = X 0 := (h6.exit 0 rfl).symm.trans g19
    have g22 : y4 2 = X 0 := (h4.vert 1 rfl).symm.trans g20
    have g23 : y0 0 = X 0 := (h0.enter 0 rfl).trans g21
    have g24 : y4 3 = X 0 := (h4.vert 2 rfl).symm.trans g22
    have g25 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g23
    have g26 : l5 3 = X 0 := (h4.exit 3 rfl).symm.trans g24
    have g27 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g25
    have g28 : y5 3 = X 0 := (h5.enter 3 rfl).trans g26
    have g29 : y6 1 = X 0 := (h6.exit 1 rfl).trans g27
    have g30 : y5 0 = X 0 := (h5.vert 3 rfl).symm.trans g28
    have g31 : l6 1 = X 0 := (h6.enter 1 rfl).symm.trans g29
    have g32 : l5 0 = X 0 := (h5.enter 0 rfl).symm.trans g30
    have g33 : y5 1 = X 0 := (h5.exit 1 rfl).trans g31
    have g34 : y4 0 = X 0 := (h4.exit 0 rfl).trans g32
    have g35 : y5 2 = X 0 := (h5.vert 1 rfl).symm.trans g33
    have g36 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g34
    have g37 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g35
    have g38 : y3 0 = X 0 := (h3.exit 0 rfl).trans g36
    have g39 : y6 2 = X 0 := (h6.enter 2 rfl).trans g37
    have g40 : y3 3 = X 0 := (h3.vert 3 rfl).trans g38
    have g41 : l0 2 = X 0 := (h6.exit 2 rfl).symm.trans g39
    have g42 : y3 2 = X 0 := (h3.vert 2 rfl).trans g40
    have g43 : y0 2 = X 0 := (h0.enter 2 rfl).trans g41
    have g44 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g42
    have g45 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g43
    have g46 : y2 2 = X 0 := (h2.exit 2 rfl).trans g44
    have g47 : y1 2 = X 0 := (h1.enter 2 rfl).trans g45
    have g48 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g46
    have g49 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g46
    exact (e0.mpr ⟨all4 X y0 g23 g25 g43 g12,(e1.mpr ⟨all4 X y1 g4 g7 g47 g8,(e2.mpr ⟨all4 X y2 g1 g11 g46 g3,(e3.mpr ⟨all4 X y3 g38 g16 g42 g40,(e4.mpr ⟨all4 X y4 g34 g20 g22 g24,(e5.mpr ⟨all4 X y5 g30 g33 g35 g28,(e6.mpr ⟨all4 X y6 g19 g29 g39 g17,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : y5 0 = X 0 := (h5.pin 0 rfl)
    have g3 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g2
    have g5 : y3 0 = X 0 := (h3.enter 0 rfl).trans g3
    have g6 : y6 0 = X 0 := (h6.enter 0 rfl).trans g4
    have g7 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g5
    have g8 : y6 1 = X 0 := (h6.vert 0 rfl).symm.trans g6
    have g9 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g7
    have g10 : y6 2 = X 0 := (h6.vert 1 rfl).symm.trans g8
    have g11 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g9
    have g12 : y6 3 = X 0 := (h6.vert 2 rfl).symm.trans g10
    have g13 : y4 2 = X 0 := (h4.enter 2 rfl).trans g11
    have g14 : l6 3 = X 0 := (h6.enter 3 rfl).symm.trans g12
    have g15 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g13
    have g16 : y5 3 = X 0 := (h5.exit 3 rfl).trans g14
    have g17 : y5 2 = X 0 := (h5.enter 2 rfl).trans g15
    have g18 : X 3 = X 0 := (h5.pin 3 rfl).symm.trans g16
    have g19 : X 2 = X 0 := (h5.pin 2 rfl).symm.trans g17
    have g20 : y2 3 = X 0 := (h2.pin 3 rfl).trans g18
    have g21 : y0 2 = X 0 := (h0.pin 2 rfl).trans g19
    have g22 : y2 2 = X 0 := (h2.pin 2 rfl).trans g19
    have g23 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g20
    have g24 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g21
    have g25 : y3 3 = X 0 := (h3.enter 3 rfl).trans g23
    have g26 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g24
    have g27 : l4 3 = X 0 := (h3.exit 3 rfl).symm.trans g25
    have g28 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g26
    have g29 : y4 3 = X 0 := (h4.enter 3 rfl).trans g27
    have g30 : y1 0 = X 0 := (h1.enter 0 rfl).trans g28
    have g31 : y4 0 = X 0 := (h4.vert 3 rfl).symm.trans g29
    have g32 : y1 3 = X 0 := (h1.vert 3 rfl).trans g30
    have g33 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g31
    have g34 : y1 2 = X 0 := (h1.vert 2 rfl).trans g32
    have g35 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g33
    have g36 : y1 1 = X 0 := (h1.vert 1 rfl).trans g34
    have g37 : y5 1 = X 0 := (h5.enter 1 rfl).trans g35
    have g38 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g36
    have g39 : X 1 = X 0 := (h5.pin 1 rfl).symm.trans g37
    have g40 : y0 1 = X 0 := (h0.exit 1 rfl).trans g38
    have g41 : y2 1 = X 0 := (h2.pin 1 rfl).trans g39
    exact (e0.mpr ⟨all4 X y0 g26 g40 g21 g24,(e1.mpr ⟨all4 X y1 g30 g36 g34 g32,(e2.mpr ⟨all4 X y2 g1 g41 g22 g20,(e3.mpr ⟨all4 X y3 g5 g7 g9 g25,(e4.mpr ⟨all4 X y4 g31 g33 g13 g29,(e5.mpr ⟨all4 X y5 g2 g37 g17 g16,(e6.mpr ⟨all4 X y6 g6 g8 g10 g12,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4022 : Fixed 4 [⟨1,1,2,1⟩,⟨2,2,1,1⟩,⟨3,1,8,8⟩,⟨0,8,4,4⟩,⟨0,4,2,2⟩,⟨4,2,13,10⟩,⟨0,13,14,14⟩,⟨0,14,1,10⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨y7,l8,p8,h7,g,e7⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l8
  cases w
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g1
    have g3 : y2 3 = X 0 := (h2.vert 3 rfl).trans g1
    have g4 : y3 0 = X 0 := (h3.enter 0 rfl).trans g2
    have g5 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h2.pin 3 rfl).symm.trans g3
    have g7 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g4
    have g8 : y1 3 = X 0 := (h1.exit 3 rfl).trans g5
    have g9 : y4 0 = X 0 := (h4.enter 0 rfl).trans g7
    have g10 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g8
    have g11 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g9
    have g12 : y0 3 = X 0 := (h0.exit 3 rfl).trans g10
    have g13 : y5 0 = X 0 := (h5.enter 0 rfl).trans g11
    have g14 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g12
    have g15 : y5 3 = X 0 := (h5.vert 3 rfl).trans g13
    have g16 : y7 3 = X 0 := (h7.exit 3 rfl).trans g14
    have g17 : l5 3 = X 0 := (h5.enter 3 rfl).symm.trans g15
    have g18 : y7 0 = X 0 := (h7.vert 3 rfl).symm.trans g16
    have g19 : y4 3 = X 0 := (h4.exit 3 rfl).trans g17
    have g20 : l7 0 = X 0 := (h7.enter 0 rfl).symm.trans g18
    have g21 : l4 3 = X 0 := (h4.enter 3 rfl).symm.trans g19
    have g22 : y6 0 = X 0 := (h6.exit 0 rfl).trans g20
    have g23 : y3 3 = X 0 := (h3.exit 3 rfl).trans g21
    have g24 : y6 3 = X 0 := (h6.vert 3 rfl).trans g22
    have g25 : y3 2 = X 0 := (h3.vert 2 rfl).trans g23
    have g26 : y6 2 = X 0 := (h6.vert 2 rfl).trans g24
    have g27 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g25
    have g28 : y6 1 = X 0 := (h6.vert 1 rfl).trans g26
    have g29 : y2 2 = X 0 := (h2.exit 2 rfl).trans g27
    have g30 : l6 1 = X 0 := (h6.enter 1 rfl).symm.trans g28
    have g31 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g29
    have g32 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g29
    have g33 : y5 1 = X 0 := (h5.exit 1 rfl).trans g30
    have g34 : y1 2 = X 0 := (h1.exit 2 rfl).trans g31
    have g35 : y5 2 = X 0 := (h5.vert 1 rfl).symm.trans g33
    have g36 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g34
    have g37 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g35
    have g38 : y0 2 = X 0 := (h0.exit 2 rfl).trans g36
    have g39 : y4 2 = X 0 := (h4.exit 2 rfl).trans g37
    have g40 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g38
    have g41 : y4 1 = X 0 := (h4.vert 1 rfl).trans g39
    have g42 : y7 2 = X 0 := (h7.exit 2 rfl).trans g40
    have g43 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g41
    have g44 : y7 1 = X 0 := (h7.vert 1 rfl).trans g42
    have g45 : y3 1 = X 0 := (h3.exit 1 rfl).trans g43
    have g46 : l0 1 = X 0 := (h7.exit 1 rfl).symm.trans g44
    have g47 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g45
    have g48 : y0 1 = X 0 := (h0.enter 1 rfl).trans g46
    have g49 : y2 1 = X 0 := (h2.exit 1 rfl).trans g47
    have g50 : y0 0 = X 0 := (h0.vert 0 rfl).trans g48
    have g51 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g49
    have g52 : X 1 = X 0 := (h2.pin 1 rfl).symm.trans g49
    have g53 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g50
    have g54 : y1 1 = X 0 := (h1.exit 1 rfl).trans g51
    have g55 : y1 0 = X 0 := (h1.enter 0 rfl).trans g53
    exact (e0.mpr ⟨all4 X y0 g50 g48 g38 g12,(e1.mpr ⟨all4 X y1 g55 g54 g34 g8,(e2.mpr ⟨all4 X y2 g1 g49 g29 g3,(e3.mpr ⟨all4 X y3 g4 g45 g25 g23,(e4.mpr ⟨all4 X y4 g9 g41 g39 g19,(e5.mpr ⟨all4 X y5 g13 g33 g35 g15,(e6.mpr ⟨all4 X y6 g22 g28 g26 g24,(e7.mpr ⟨all4 X y7 g18 g44 g42 g16,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : y5 0 = X 0 := (h5.pin 0 rfl)
    have g3 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g2
    have g5 : y1 0 = X 0 := (h1.exit 0 rfl).trans g3
    have g6 : y6 0 = X 0 := (h6.enter 0 rfl).trans g4
    have g7 : y1 3 = X 0 := (h1.vert 3 rfl).trans g5
    have g8 : y6 1 = X 0 := (h6.vert 0 rfl).symm.trans g6
    have g9 : y1 2 = X 0 := (h1.vert 2 rfl).trans g7
    have g10 : l7 1 = X 0 := (h6.exit 1 rfl).symm.trans g8
    have g11 : y1 1 = X 0 := (h1.vert 1 rfl).trans g9
    have g12 : y7 1 = X 0 := (h7.enter 1 rfl).trans g10
    have g13 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g11
    have g14 : y7 0 = X 0 := (h7.vert 0 rfl).trans g12
    have g15 : y0 1 = X 0 := (h0.exit 1 rfl).trans g13
    have g16 : l0 0 = X 0 := (h7.exit 0 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g15
    have g18 : y0 0 = X 0 := (h0.enter 0 rfl).trans g16
    have g19 : y2 1 = X 0 := (h2.pin 1 rfl).trans g17
    have g20 : y5 1 = X 0 := (h5.pin 1 rfl).trans g17
    have g21 : y0 3 = X 0 := (h0.vert 3 rfl).trans g18
    have g22 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g20
    have g23 : y0 2 = X 0 := (h0.vert 2 rfl).trans g21
    have g24 : y4 1 = X 0 := (h4.exit 1 rfl).trans g22
    have g25 : X 2 = X 0 := (h0.pin 2 rfl).symm.trans g23
    have g26 : y4 0 = X 0 := (h4.vert 0 rfl).trans g24
    have g27 : y2 2 = X 0 := (h2.pin 2 rfl).trans g25
    have g28 : y5 2 = X 0 := (h5.pin 2 rfl).trans g25
    have g29 : y4 3 = X 0 := (h4.vert 3 rfl).trans g26
    have g30 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g28
    have g31 : y4 2 = X 0 := (h4.vert 2 rfl).trans g29
    have g32 : y6 2 = X 0 := (h6.enter 2 rfl).trans g30
    have g33 : l4 2 = X 0 := (h4.enter 2 rfl).symm.trans g31
    have g34 : l7 2 = X 0 := (h6.exit 2 rfl).symm.trans g32
    have g35 : y3 2 = X 0 := (h3.exit 2 rfl).trans g33
    have g36 : y7 2 = X 0 := (h7.enter 2 rfl).trans g34
    have g37 : y3 1 = X 0 := (h3.vert 1 rfl).trans g35
    have g38 : y7 3 = X 0 := (h7.vert 2 rfl).symm.trans g36
    have g39 : y3 0 = X 0 := (h3.vert 0 rfl).trans g37
    have g40 : l7 3 = X 0 := (h7.enter 3 rfl).symm.trans g38
    have g41 : y3 3 = X 0 := (h3.vert 3 rfl).trans g39
    have g42 : y6 3 = X 0 := (h6.exit 3 rfl).trans g40
    have g43 : l3 3 = X 0 := (h3.enter 3 rfl).symm.trans g41
    have g44 : l6 3 = X 0 := (h6.enter 3 rfl).symm.trans g42
    have g45 : y2 3 = X 0 := (h2.exit 3 rfl).trans g43
    have g46 : y5 3 = X 0 := (h5.exit 3 rfl).trans g44
    have g47 : X 3 = X 0 := (h2.pin 3 rfl).symm.trans g45
    exact (e0.mpr ⟨all4 X y0 g18 g15 g23 g21,(e1.mpr ⟨all4 X y1 g5 g11 g9 g7,(e2.mpr ⟨all4 X y2 g1 g19 g27 g45,(e3.mpr ⟨all4 X y3 g39 g37 g35 g41,(e4.mpr ⟨all4 X y4 g26 g24 g31 g29,(e5.mpr ⟨all4 X y5 g2 g20 g28 g46,(e6.mpr ⟨all4 X y6 g6 g8 g32 g42,(e7.mpr ⟨all4 X y7 g14 g12 g36 g38,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4110 : Fixed 4 [⟨1,1,2,1⟩,⟨2,2,13,5⟩,⟨0,13,8,12⟩,⟨3,8,1,8⟩,⟨0,1,14,10⟩,⟨4,14,1,10⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l6
  cases w
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g1
    have g3 : y3 3 = X 0 := (h3.vert 3 rfl).trans g1
    have g4 : y2 0 = X 0 := (h2.exit 0 rfl).trans g2
    have g5 : l4 3 = X 0 := (h3.exit 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h3.pin 3 rfl).symm.trans g3
    have g7 : y2 3 = X 0 := (h2.vert 3 rfl).trans g4
    have g8 : y4 3 = X 0 := (h4.enter 3 rfl).trans g5
    have g9 : y2 2 = X 0 := (h2.vert 2 rfl).trans g7
    have g10 : y4 0 = X 0 := (h4.vert 3 rfl).symm.trans g8
    have g11 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g9
    have g12 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g10
    have g13 : y3 2 = X 0 := (h3.enter 2 rfl).trans g11
    have g14 : y5 0 = X 0 := (h5.enter 0 rfl).trans g12
    have g15 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g13
    have g16 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g13
    have g17 : y5 3 = X 0 := (h5.vert 3 rfl).trans g14
    have g18 : y4 2 = X 0 := (h4.enter 2 rfl).trans g15
    have g19 : l0 3 = X 0 := (h5.exit 3 rfl).symm.trans g17
    have g20 : y4 1 = X 0 := (h4.vert 1 rfl).trans g18
    have g21 : y0 3 = X 0 := (h0.enter 3 rfl).trans g19
    have g22 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g20
    have g23 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g21
    have g24 : y3 1 = X 0 := (h3.exit 1 rfl).trans g22
    have g25 : y1 3 = X 0 := (h1.enter 3 rfl).trans g23
    have g26 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g24
    have g27 : X 1 = X 0 := (h3.pin 1 rfl).symm.trans g24
    have g28 : y1 2 = X 0 := (h1.vert 2 rfl).trans g25
    have g29 : y2 1 = X 0 := (h2.exit 1 rfl).trans g26
    have g30 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g28
    have g31 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g29
    have g32 : y0 2 = X 0 := (h0.exit 2 rfl).trans g30
    have g33 : y1 1 = X 0 := (h1.exit 1 rfl).trans g31
    have g34 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g32
    have g35 : y1 0 = X 0 := (h1.vert 0 rfl).trans g33
    have g36 : y5 2 = X 0 := (h5.exit 2 rfl).trans g34
    have g37 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g35
    have g38 : y5 1 = X 0 := (h5.vert 1 rfl).trans g36
    have g39 : y0 0 = X 0 := (h0.exit 0 rfl).trans g37
    have g40 : l0 1 = X 0 := (h5.exit 1 rfl).symm.trans g38
    have g41 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g39
    exact (e0.mpr ⟨all4 X y0 g39 g41 g32 g21,(e1.mpr ⟨all4 X y1 g35 g33 g28 g25,(e2.mpr ⟨all4 X y2 g4 g29 g9 g7,(e3.mpr ⟨all4 X y3 g1 g24 g13 g3,(e4.mpr ⟨all4 X y4 g10 g20 g18 g8,(e5.mpr ⟨all4 X y5 g14 g38 g36 g17,hp⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : y5 0 = X 0 := (h5.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g1
    have g4 : l0 0 = X 0 := (h5.exit 0 rfl).symm.trans g2
    have g5 : y4 0 = X 0 := (h4.enter 0 rfl).trans g3
    have g6 : y0 0 = X 0 := (h0.enter 0 rfl).trans g4
    have g7 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g5
    have g8 : y0 3 = X 0 := (h0.vert 3 rfl).trans g6
    have g9 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g7
    have g10 : y0 2 = X 0 := (h0.vert 2 rfl).trans g8
    have g11 : y5 1 = X 0 := (h5.enter 1 rfl).trans g9
    have g12 : X 2 = X 0 := (h0.pin 2 rfl).symm.trans g10
    have g13 : X 1 = X 0 := (h5.pin 1 rfl).symm.trans g11
    have g14 : y3 2 = X 0 := (h3.pin 2 rfl).trans g12
    have g15 : y5 2 = X 0 := (h5.pin 2 rfl).trans g12
    have g16 : y0 1 = X 0 := (h0.pin 1 rfl).trans g13
    have g17 : y3 1 = X 0 := (h3.pin 1 rfl).trans g13
    have g18 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g15
    have g19 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g16
    have g20 : y4 2 = X 0 := (h4.exit 2 rfl).trans g18
    have g21 : y1 1 = X 0 := (h1.enter 1 rfl).trans g19
    have g22 : y4 3 = X 0 := (h4.vert 2 rfl).symm.trans g20
    have g23 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g21
    have g24 : l5 3 = X 0 := (h4.exit 3 rfl).symm.trans g22
    have g25 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g23
    have g26 : y5 3 = X 0 := (h5.enter 3 rfl).trans g24
    have g27 : y2 2 = X 0 := (h2.enter 2 rfl).trans g25
    have g28 : X 3 = X 0 := (h5.pin 3 rfl).symm.trans g26
    have g29 : y2 1 = X 0 := (h2.vert 1 rfl).trans g27
    have g30 : y3 3 = X 0 := (h3.pin 3 rfl).trans g28
    have g31 : y2 0 = X 0 := (h2.vert 0 rfl).trans g29
    have g32 : l3 3 = X 0 := (h3.enter 3 rfl).symm.trans g30
    have g33 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g31
    have g34 : y2 3 = X 0 := (h2.exit 3 rfl).trans g32
    have g35 : y1 0 = X 0 := (h1.exit 0 rfl).trans g33
    have g36 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g34
    have g37 : y1 3 = X 0 := (h1.vert 3 rfl).trans g35
    exact (e0.mpr ⟨all4 X y0 g6 g16 g10 g8,(e1.mpr ⟨all4 X y1 g35 g21 g23 g37,(e2.mpr ⟨all4 X y2 g31 g29 g27 g34,(e3.mpr ⟨all4 X y3 g1 g17 g14 g30,(e4.mpr ⟨all4 X y4 g5 g7 g20 g22,(e5.mpr ⟨all4 X y5 g2 g11 g15 g26,hp⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4111 : Fixed 4 [⟨1,12,3,5⟩,⟨2,3,0,1⟩,⟨0,0,9,8⟩,⟨3,9,0,8⟩,⟨0,0,12,4⟩,⟨4,12,3,10⟩,⟨0,3,12,10⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l7
  cases w
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g1
    have g3 : y3 3 = X 0 := (h3.vert 3 rfl).trans g1
    have g4 : y4 0 = X 0 := (h4.enter 0 rfl).trans g2
    have g5 : l4 3 = X 0 := (h3.exit 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h3.pin 3 rfl).symm.trans g3
    have g7 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g4
    have g8 : y4 3 = X 0 := (h4.enter 3 rfl).trans g5
    have g9 : y5 0 = X 0 := (h5.enter 0 rfl).trans g7
    have g10 : y4 2 = X 0 := (h4.vert 2 rfl).trans g8
    have g11 : y5 3 = X 0 := (h5.vert 3 rfl).trans g9
    have g12 : l4 2 = X 0 := (h4.enter 2 rfl).symm.trans g10
    have g13 : l6 3 = X 0 := (h5.exit 3 rfl).symm.trans g11
    have g14 : y3 2 = X 0 := (h3.exit 2 rfl).trans g12
    have g15 : y6 3 = X 0 := (h6.enter 3 rfl).trans g13
    have g16 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g14
    have g17 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g14
    have g18 : y6 0 = X 0 := (h6.vert 3 rfl).symm.trans g15
    have g19 : y2 2 = X 0 := (h2.exit 2 rfl).trans g16
    have g20 : l0 0 = X 0 := (h6.exit 0 rfl).symm.trans g18
    have g21 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g19
    have g22 : y0 0 = X 0 := (h0.enter 0 rfl).trans g20
    have g23 : y1 2 = X 0 := (h1.exit 2 rfl).trans g21
    have g24 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g22
    have g25 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g23
    have g26 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g24
    have g27 : y0 2 = X 0 := (h0.exit 2 rfl).trans g25
    have g28 : y6 1 = X 0 := (h6.exit 1 rfl).trans g26
    have g29 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g27
    have g30 : y6 2 = X 0 := (h6.vert 1 rfl).symm.trans g28
    have g31 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g29
    have g32 : l6 2 = X 0 := (h6.enter 2 rfl).symm.trans g30
    have g33 : y1 3 = X 0 := (h1.enter 3 rfl).trans g31
    have g34 : y5 2 = X 0 := (h5.exit 2 rfl).trans g32
    have g35 : l2 3 = X 0 := (h1.exit 3 rfl).symm.trans g33
    have g36 : y5 1 = X 0 := (h5.vert 1 rfl).trans g34
    have g37 : y2 3 = X 0 := (h2.enter 3 rfl).trans g35
    have g38 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g36
    have g39 : y2 0 = X 0 := (h2.vert 3 rfl).symm.trans g37
    have g40 : y4 1 = X 0 := (h4.exit 1 rfl).trans g38
    have g41 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g39
    have g42 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g40
    have g43 : y1 0 = X 0 := (h1.exit 0 rfl).trans g41
    have g44 : y3 1 = X 0 := (h3.exit 1 rfl).trans g42
    have g45 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g43
    have g46 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g44
    have g47 : X 1 = X 0 := (h3.pin 1 rfl).symm.trans g44
    have g48 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g45
    have g49 : y2 1 = X 0 := (h2.exit 1 rfl).trans g46
    exact (e0.mpr ⟨all4 X y0 g22 g24 g27 g29,(e1.mpr ⟨all4 X y1 g43 g45 g23 g33,(e2.mpr ⟨all4 X y2 g39 g49 g19 g37,(e3.mpr ⟨all4 X y3 g1 g44 g14 g3,(e4.mpr ⟨all4 X y4 g4 g40 g10 g8,(e5.mpr ⟨all4 X y5 g9 g36 g34 g11,(e6.mpr ⟨all4 X y6 g18 g28 g30 g15,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : y5 0 = X 0 := (h5.pin 0 rfl)
    have g3 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g2
    have g5 : y2 0 = X 0 := (h2.exit 0 rfl).trans g3
    have g6 : y6 0 = X 0 := (h6.enter 0 rfl).trans g4
    have g7 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g5
    have g8 : y6 1 = X 0 := (h6.vert 0 rfl).symm.trans g6
    have g9 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g7
    have g10 : l6 1 = X 0 := (h6.enter 1 rfl).symm.trans g8
    have g11 : y2 3 = X 0 := (h2.vert 2 rfl).symm.trans g9
    have g12 : y5 1 = X 0 := (h5.exit 1 rfl).trans g10
    have g13 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g11
    have g14 : X 1 = X 0 := (h5.pin 1 rfl).symm.trans g12
    have g15 : y3 3 = X 0 := (h3.enter 3 rfl).trans g13
    have g16 : y0 1 = X 0 := (h0.pin 1 rfl).trans g14
    have g17 : y3 1 = X 0 := (h3.pin 1 rfl).trans g14
    have g18 : X 3 = X 0 := (h3.pin 3 rfl).symm.trans g15
    have g19 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g16
    have g20 : y5 3 = X 0 := (h5.pin 3 rfl).trans g18
    have g21 : y1 1 = X 0 := (h1.enter 1 rfl).trans g19
    have g22 : l5 3 = X 0 := (h5.enter 3 rfl).symm.trans g20
    have g23 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g21
    have g24 : y4 3 = X 0 := (h4.exit 3 rfl).trans g22
    have g25 : y1 3 = X 0 := (h1.vert 2 rfl).symm.trans g23
    have g26 : y4 0 = X 0 := (h4.vert 3 rfl).symm.trans g24
    have g27 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g25
    have g28 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g26
    have g29 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g27
    have g30 : y4 2 = X 0 := (h4.vert 1 rfl).symm.trans g28
    have g31 : y0 0 = X 0 := (h0.exit 0 rfl).trans g29
    have g32 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g30
    have g33 : y0 3 = X 0 := (h0.vert 3 rfl).trans g31
    have g34 : y5 2 = X 0 := (h5.enter 2 rfl).trans g32
    have g35 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g33
    have g36 : X 2 = X 0 := (h5.pin 2 rfl).symm.trans g34
    have g37 : y6 3 = X 0 := (h6.exit 3 rfl).trans g35
    have g38 : y0 2 = X 0 := (h0.pin 2 rfl).trans g36
    have g39 : y3 2 = X 0 := (h3.pin 2 rfl).trans g36
    have g40 : y6 2 = X 0 := (h6.vert 2 rfl).trans g37
    have g41 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g38
    exact (e0.mpr ⟨all4 X y0 g31 g16 g38 g33,(e1.mpr ⟨all4 X y1 g27 g21 g23 g25,(e2.mpr ⟨all4 X y2 g5 g7 g9 g11,(e3.mpr ⟨all4 X y3 g1 g17 g39 g15,(e4.mpr ⟨all4 X y4 g26 g28 g30 g24,(e5.mpr ⟨all4 X y5 g2 g12 g34 g20,(e6.mpr ⟨all4 X y6 g6 g8 g40 g37,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4112 : Fixed 4 [⟨1,1,2,1⟩,⟨2,2,13,5⟩,⟨0,13,8,12⟩,⟨3,8,1,8⟩,⟨0,1,14,10⟩,⟨4,14,1,10⟩,⟨0,1,8,8⟩,⟨0,8,1,8⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨y7,l8,p8,h7,g,e7⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l8
  cases w
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g1
    have g3 : y3 3 = X 0 := (h3.vert 3 rfl).trans g1
    have g4 : y2 0 = X 0 := (h2.exit 0 rfl).trans g2
    have g5 : l4 3 = X 0 := (h3.exit 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h3.pin 3 rfl).symm.trans g3
    have g7 : y2 3 = X 0 := (h2.vert 3 rfl).trans g4
    have g8 : y4 3 = X 0 := (h4.enter 3 rfl).trans g5
    have g9 : y2 2 = X 0 := (h2.vert 2 rfl).trans g7
    have g10 : y4 0 = X 0 := (h4.vert 3 rfl).symm.trans g8
    have g11 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g9
    have g12 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g10
    have g13 : y3 2 = X 0 := (h3.enter 2 rfl).trans g11
    have g14 : y5 0 = X 0 := (h5.enter 0 rfl).trans g12
    have g15 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g13
    have g16 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g13
    have g17 : y5 3 = X 0 := (h5.vert 3 rfl).trans g14
    have g18 : y4 2 = X 0 := (h4.enter 2 rfl).trans g15
    have g19 : l6 3 = X 0 := (h5.exit 3 rfl).symm.trans g17
    have g20 : y4 1 = X 0 := (h4.vert 1 rfl).trans g18
    have g21 : y6 3 = X 0 := (h6.enter 3 rfl).trans g19
    have g22 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g20
    have g23 : y6 0 = X 0 := (h6.vert 3 rfl).symm.trans g21
    have g24 : y3 1 = X 0 := (h3.exit 1 rfl).trans g22
    have g25 : l7 0 = X 0 := (h6.exit 0 rfl).symm.trans g23
    have g26 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g24
    have g27 : X 1 = X 0 := (h3.pin 1 rfl).symm.trans g24
    have g28 : y7 0 = X 0 := (h7.enter 0 rfl).trans g25
    have g29 : y2 1 = X 0 := (h2.exit 1 rfl).trans g26
    have g30 : y7 3 = X 0 := (h7.vert 3 rfl).trans g28
    have g31 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g29
    have g32 : l0 3 = X 0 := (h7.exit 3 rfl).symm.trans g30
    have g33 : y1 1 = X 0 := (h1.exit 1 rfl).trans g31
    have g34 : y0 3 = X 0 := (h0.enter 3 rfl).trans g32
    have g35 : y1 0 = X 0 := (h1.vert 0 rfl).trans g33
    have g36 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g34
    have g37 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g35
    have g38 : y1 3 = X 0 := (h1.enter 3 rfl).trans g36
    have g39 : y0 0 = X 0 := (h0.exit 0 rfl).trans g37
    have g40 : y1 2 = X 0 := (h1.vert 2 rfl).trans g38
    have g41 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g39
    have g42 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g40
    have g43 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g41
    have g44 : y0 2 = X 0 := (h0.exit 2 rfl).trans g42
    have g45 : y7 1 = X 0 := (h7.exit 1 rfl).trans g43
    have g46 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g44
    have g47 : l7 1 = X 0 := (h7.enter 1 rfl).symm.trans g45
    have g48 : y7 2 = X 0 := (h7.exit 2 rfl).trans g46
    have g49 : y6 1 = X 0 := (h6.exit 1 rfl).trans g47
    have g50 : l7 2 = X 0 := (h7.enter 2 rfl).symm.trans g48
    have g51 : l6 1 = X 0 := (h6.enter 1 rfl).symm.trans g49
    have g52 : y6 2 = X 0 := (h6.exit 2 rfl).trans g50
    have g53 : y5 1 = X 0 := (h5.exit 1 rfl).trans g51
    have g54 : l6 2 = X 0 := (h6.enter 2 rfl).symm.trans g52
    have g55 : y5 2 = X 0 := (h5.vert 1 rfl).symm.trans g53
    exact (e0.mpr ⟨all4 X y0 g39 g41 g44 g34,(e1.mpr ⟨all4 X y1 g35 g33 g40 g38,(e2.mpr ⟨all4 X y2 g4 g29 g9 g7,(e3.mpr ⟨all4 X y3 g1 g24 g13 g3,(e4.mpr ⟨all4 X y4 g10 g20 g18 g8,(e5.mpr ⟨all4 X y5 g14 g53 g55 g17,(e6.mpr ⟨all4 X y6 g23 g49 g52 g21,(e7.mpr ⟨all4 X y7 g28 g45 g48 g30,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : y5 0 = X 0 := (h5.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g2
    have g5 : y4 0 = X 0 := (h4.enter 0 rfl).trans g3
    have g6 : y6 0 = X 0 := (h6.enter 0 rfl).trans g4
    have g7 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g5
    have g8 : y6 1 = X 0 := (h6.vert 0 rfl).symm.trans g6
    have g9 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g7
    have g10 : y6 2 = X 0 := (h6.vert 1 rfl).symm.trans g8
    have g11 : y5 1 = X 0 := (h5.enter 1 rfl).trans g9
    have g12 : y6 3 = X 0 := (h6.vert 2 rfl).symm.trans g10
    have g13 : X 1 = X 0 := (h5.pin 1 rfl).symm.trans g11
    have g14 : l7 3 = X 0 := (h6.exit 3 rfl).symm.trans g12
    have g15 : y0 1 = X 0 := (h0.pin 1 rfl).trans g13
    have g16 : y3 1 = X 0 := (h3.pin 1 rfl).trans g13
    have g17 : y7 3 = X 0 := (h7.enter 3 rfl).trans g14
    have g18 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g15
    have g19 : y7 2 = X 0 := (h7.vert 2 rfl).trans g17
    have g20 : y1 1 = X 0 := (h1.enter 1 rfl).trans g18
    have g21 : y7 1 = X 0 := (h7.vert 1 rfl).trans g19
    have g22 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g20
    have g23 : y7 0 = X 0 := (h7.vert 0 rfl).trans g21
    have g24 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g22
    have g25 : l0 0 = X 0 := (h7.exit 0 rfl).symm.trans g23
    have g26 : y2 2 = X 0 := (h2.enter 2 rfl).trans g24
    have g27 : y0 0 = X 0 := (h0.enter 0 rfl).trans g25
    have g28 : y2 1 = X 0 := (h2.vert 1 rfl).trans g26
    have g29 : y0 3 = X 0 := (h0.vert 3 rfl).trans g27
    have g30 : y2 0 = X 0 := (h2.vert 0 rfl).trans g28
    have g31 : y0 2 = X 0 := (h0.vert 2 rfl).trans g29
    have g32 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g30
    have g33 : X 2 = X 0 := (h0.pin 2 rfl).symm.trans g31
    have g34 : y1 0 = X 0 := (h1.exit 0 rfl).trans g32
    have g35 : y3 2 = X 0 := (h3.pin 2 rfl).trans g33
    have g36 : y5 2 = X 0 := (h5.pin 2 rfl).trans g33
    have g37 : y1 3 = X 0 := (h1.vert 3 rfl).trans g34
    have g38 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g36
    have g39 : l2 3 = X 0 := (h1.exit 3 rfl).symm.trans g37
    have g40 : y4 2 = X 0 := (h4.exit 2 rfl).trans g38
    have g41 : y2 3 = X 0 := (h2.enter 3 rfl).trans g39
    have g42 : y4 3 = X 0 := (h4.vert 2 rfl).symm.trans g40
    have g43 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g41
    have g44 : l5 3 = X 0 := (h4.exit 3 rfl).symm.trans g42
    have g45 : y3 3 = X 0 := (h3.enter 3 rfl).trans g43
    have g46 : y5 3 = X 0 := (h5.enter 3 rfl).trans g44
    have g47 : X 3 = X 0 := (h3.pin 3 rfl).symm.trans g45
    exact (e0.mpr ⟨all4 X y0 g27 g15 g31 g29,(e1.mpr ⟨all4 X y1 g34 g20 g22 g37,(e2.mpr ⟨all4 X y2 g30 g28 g26 g41,(e3.mpr ⟨all4 X y3 g1 g16 g35 g45,(e4.mpr ⟨all4 X y4 g5 g7 g40 g42,(e5.mpr ⟨all4 X y5 g2 g11 g36 g46,(e6.mpr ⟨all4 X y6 g6 g8 g10 g12,(e7.mpr ⟨all4 X y7 g23 g21 g19 g17,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4120 : Fixed 4 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,9,8⟩,⟨3,9,0,8⟩,⟨0,0,12,4⟩,⟨0,12,15,14⟩,⟨4,15,0,10⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l7
  cases w
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g1
    have g3 : y3 3 = X 0 := (h3.vert 3 rfl).trans g1
    have g4 : y4 0 = X 0 := (h4.enter 0 rfl).trans g2
    have g5 : l4 3 = X 0 := (h3.exit 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h3.pin 3 rfl).symm.trans g3
    have g7 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g4
    have g8 : y4 3 = X 0 := (h4.enter 3 rfl).trans g5
    have g9 : y5 0 = X 0 := (h5.enter 0 rfl).trans g7
    have g10 : y4 2 = X 0 := (h4.vert 2 rfl).trans g8
    have g11 : y5 3 = X 0 := (h5.vert 3 rfl).trans g9
    have g12 : l4 2 = X 0 := (h4.enter 2 rfl).symm.trans g10
    have g13 : y5 2 = X 0 := (h5.vert 2 rfl).trans g11
    have g14 : y3 2 = X 0 := (h3.exit 2 rfl).trans g12
    have g15 : y5 1 = X 0 := (h5.vert 1 rfl).trans g13
    have g16 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g14
    have g17 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g14
    have g18 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g15
    have g19 : y2 2 = X 0 := (h2.exit 2 rfl).trans g16
    have g20 : y4 1 = X 0 := (h4.exit 1 rfl).trans g18
    have g21 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g19
    have g22 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g20
    have g23 : y1 2 = X 0 := (h1.exit 2 rfl).trans g21
    have g24 : y3 1 = X 0 := (h3.exit 1 rfl).trans g22
    have g25 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g23
    have g26 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g24
    have g27 : X 1 = X 0 := (h3.pin 1 rfl).symm.trans g24
    have g28 : y0 2 = X 0 := (h0.exit 2 rfl).trans g25
    have g29 : y2 1 = X 0 := (h2.exit 1 rfl).trans g26
    have g30 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g28
    have g31 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g29
    have g32 : y6 2 = X 0 := (h6.exit 2 rfl).trans g30
    have g33 : y1 1 = X 0 := (h1.exit 1 rfl).trans g31
    have g34 : y6 1 = X 0 := (h6.vert 1 rfl).trans g32
    have g35 : y1 0 = X 0 := (h1.vert 0 rfl).trans g33
    have g36 : l0 1 = X 0 := (h6.exit 1 rfl).symm.trans g34
    have g37 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g35
    have g38 : y0 1 = X 0 := (h0.enter 1 rfl).trans g36
    have g39 : y2 0 = X 0 := (h2.enter 0 rfl).trans g37
    have g40 : y0 0 = X 0 := (h0.vert 0 rfl).trans g38
    have g41 : y2 3 = X 0 := (h2.vert 3 rfl).trans g39
    have g42 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g40
    have g43 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g41
    have g44 : y6 0 = X 0 := (h6.exit 0 rfl).trans g42
    have g45 : y1 3 = X 0 := (h1.exit 3 rfl).trans g43
    have g46 : y6 3 = X 0 := (h6.vert 3 rfl).trans g44
    have g47 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g45
    have g48 : l0 3 = X 0 := (h6.exit 3 rfl).symm.trans g46
    have g49 : y0 3 = X 0 := (h0.exit 3 rfl).trans g47
    exact (e0.mpr ⟨all4 X y0 g40 g38 g28 g49,(e1.mpr ⟨all4 X y1 g35 g33 g23 g45,(e2.mpr ⟨all4 X y2 g39 g29 g19 g41,(e3.mpr ⟨all4 X y3 g1 g24 g14 g3,(e4.mpr ⟨all4 X y4 g4 g20 g10 g8,(e5.mpr ⟨all4 X y5 g9 g15 g13 g11,(e6.mpr ⟨all4 X y6 g44 g34 g32 g46,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : y6 0 = X 0 := (h6.pin 0 rfl)
    have g3 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h6.enter 0 rfl).symm.trans g2
    have g5 : y2 0 = X 0 := (h2.exit 0 rfl).trans g3
    have g6 : y5 0 = X 0 := (h5.exit 0 rfl).trans g4
    have g7 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g5
    have g8 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g6
    have g9 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g7
    have g10 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g8
    have g11 : y2 3 = X 0 := (h2.vert 2 rfl).symm.trans g9
    have g12 : y6 1 = X 0 := (h6.enter 1 rfl).trans g10
    have g13 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g11
    have g14 : X 1 = X 0 := (h6.pin 1 rfl).symm.trans g12
    have g15 : y3 3 = X 0 := (h3.enter 3 rfl).trans g13
    have g16 : y0 1 = X 0 := (h0.pin 1 rfl).trans g14
    have g17 : y3 1 = X 0 := (h3.pin 1 rfl).trans g14
    have g18 : X 3 = X 0 := (h3.pin 3 rfl).symm.trans g15
    have g19 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g16
    have g20 : y6 3 = X 0 := (h6.pin 3 rfl).trans g18
    have g21 : y1 1 = X 0 := (h1.enter 1 rfl).trans g19
    have g22 : l6 3 = X 0 := (h6.enter 3 rfl).symm.trans g20
    have g23 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g21
    have g24 : y5 3 = X 0 := (h5.exit 3 rfl).trans g22
    have g25 : y1 3 = X 0 := (h1.vert 2 rfl).symm.trans g23
    have g26 : l5 3 = X 0 := (h5.enter 3 rfl).symm.trans g24
    have g27 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g25
    have g28 : y4 3 = X 0 := (h4.exit 3 rfl).trans g26
    have g29 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g27
    have g30 : y4 0 = X 0 := (h4.vert 3 rfl).symm.trans g28
    have g31 : y0 0 = X 0 := (h0.exit 0 rfl).trans g29
    have g32 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g30
    have g33 : y0 3 = X 0 := (h0.vert 3 rfl).trans g31
    have g34 : y4 2 = X 0 := (h4.vert 1 rfl).symm.trans g32
    have g35 : y0 2 = X 0 := (h0.vert 2 rfl).trans g33
    have g36 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g34
    have g37 : X 2 = X 0 := (h0.pin 2 rfl).symm.trans g35
    have g38 : y5 2 = X 0 := (h5.enter 2 rfl).trans g36
    have g39 : y3 2 = X 0 := (h3.pin 2 rfl).trans g37
    have g40 : y6 2 = X 0 := (h6.pin 2 rfl).trans g37
    have g41 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g38
    exact (e0.mpr ⟨all4 X y0 g31 g16 g35 g33,(e1.mpr ⟨all4 X y1 g27 g21 g23 g25,(e2.mpr ⟨all4 X y2 g5 g7 g9 g11,(e3.mpr ⟨all4 X y3 g1 g17 g39 g15,(e4.mpr ⟨all4 X y4 g30 g32 g34 g28,(e5.mpr ⟨all4 X y5 g6 g8 g38 g24,(e6.mpr ⟨all4 X y6 g2 g12 g40 g20,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4121 : Fixed 4 [⟨1,1,2,1⟩,⟨2,2,13,5⟩,⟨0,13,8,12⟩,⟨3,8,1,8⟩,⟨0,1,8,8⟩,⟨0,8,7,10⟩,⟨4,7,8,10⟩,⟨0,8,1,8⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨y7,l8,p8,h7,g,e7⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l8
  cases w
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g1
    have g3 : y3 3 = X 0 := (h3.vert 3 rfl).trans g1
    have g4 : y2 0 = X 0 := (h2.exit 0 rfl).trans g2
    have g5 : l4 3 = X 0 := (h3.exit 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h3.pin 3 rfl).symm.trans g3
    have g7 : y2 3 = X 0 := (h2.vert 3 rfl).trans g4
    have g8 : y4 3 = X 0 := (h4.enter 3 rfl).trans g5
    have g9 : y2 2 = X 0 := (h2.vert 2 rfl).trans g7
    have g10 : y4 0 = X 0 := (h4.vert 3 rfl).symm.trans g8
    have g11 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g9
    have g12 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g10
    have g13 : y3 2 = X 0 := (h3.enter 2 rfl).trans g11
    have g14 : y5 0 = X 0 := (h5.enter 0 rfl).trans g12
    have g15 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g13
    have g16 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g13
    have g17 : y5 3 = X 0 := (h5.vert 3 rfl).trans g14
    have g18 : y4 2 = X 0 := (h4.enter 2 rfl).trans g15
    have g19 : l6 3 = X 0 := (h5.exit 3 rfl).symm.trans g17
    have g20 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g18
    have g21 : y6 3 = X 0 := (h6.enter 3 rfl).trans g19
    have g22 : y5 2 = X 0 := (h5.enter 2 rfl).trans g20
    have g23 : y6 0 = X 0 := (h6.vert 3 rfl).symm.trans g21
    have g24 : y5 1 = X 0 := (h5.vert 1 rfl).trans g22
    have g25 : l7 0 = X 0 := (h6.exit 0 rfl).symm.trans g23
    have g26 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g24
    have g27 : y7 0 = X 0 := (h7.enter 0 rfl).trans g25
    have g28 : y4 1 = X 0 := (h4.exit 1 rfl).trans g26
    have g29 : y7 3 = X 0 := (h7.vert 3 rfl).trans g27
    have g30 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g28
    have g31 : l0 3 = X 0 := (h7.exit 3 rfl).symm.trans g29
    have g32 : y3 1 = X 0 := (h3.exit 1 rfl).trans g30
    have g33 : y0 3 = X 0 := (h0.enter 3 rfl).trans g31
    have g34 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g32
    have g35 : X 1 = X 0 := (h3.pin 1 rfl).symm.trans g32
    have g36 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g33
    have g37 : y2 1 = X 0 := (h2.exit 1 rfl).trans g34
    have g38 : y1 3 = X 0 := (h1.enter 3 rfl).trans g36
    have g39 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g37
    have g40 : y1 2 = X 0 := (h1.vert 2 rfl).trans g38
    have g41 : y1 1 = X 0 := (h1.exit 1 rfl).trans g39
    have g42 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g40
    have g43 : y1 0 = X 0 := (h1.vert 0 rfl).trans g41
    have g44 : y0 2 = X 0 := (h0.exit 2 rfl).trans g42
    have g45 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g43
    have g46 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g44
    have g47 : y0 0 = X 0 := (h0.exit 0 rfl).trans g45
    have g48 : y7 2 = X 0 := (h7.exit 2 rfl).trans g46
    have g49 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g47
    have g50 : l7 2 = X 0 := (h7.enter 2 rfl).symm.trans g48
    have g51 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g49
    have g52 : y6 2 = X 0 := (h6.exit 2 rfl).trans g50
    have g53 : y7 1 = X 0 := (h7.exit 1 rfl).trans g51
    have g54 : y6 1 = X 0 := (h6.vert 1 rfl).trans g52
    have g55 : l7 1 = X 0 := (h7.enter 1 rfl).symm.trans g53
    exact (e0.mpr ⟨all4 X y0 g47 g49 g44 g33,(e1.mpr ⟨all4 X y1 g43 g41 g40 g38,(e2.mpr ⟨all4 X y2 g4 g37 g9 g7,(e3.mpr ⟨all4 X y3 g1 g32 g13 g3,(e4.mpr ⟨all4 X y4 g10 g28 g18 g8,(e5.mpr ⟨all4 X y5 g14 g24 g22 g17,(e6.mpr ⟨all4 X y6 g23 g54 g52 g21,(e7.mpr ⟨all4 X y7 g27 g53 g48 g29,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : y6 0 = X 0 := (h6.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h6.enter 0 rfl).symm.trans g2
    have g5 : y4 0 = X 0 := (h4.enter 0 rfl).trans g3
    have g6 : y5 0 = X 0 := (h5.exit 0 rfl).trans g4
    have g7 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g5
    have g8 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g6
    have g9 : y4 2 = X 0 := (h4.vert 1 rfl).symm.trans g7
    have g10 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g8
    have g11 : y4 3 = X 0 := (h4.vert 2 rfl).symm.trans g9
    have g12 : y6 1 = X 0 := (h6.enter 1 rfl).trans g10
    have g13 : l5 3 = X 0 := (h4.exit 3 rfl).symm.trans g11
    have g14 : X 1 = X 0 := (h6.pin 1 rfl).symm.trans g12
    have g15 : y5 3 = X 0 := (h5.enter 3 rfl).trans g13
    have g16 : y0 1 = X 0 := (h0.pin 1 rfl).trans g14
    have g17 : y3 1 = X 0 := (h3.pin 1 rfl).trans g14
    have g18 : y5 2 = X 0 := (h5.vert 2 rfl).trans g15
    have g19 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g16
    have g20 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g18
    have g21 : y1 1 = X 0 := (h1.enter 1 rfl).trans g19
    have g22 : y6 2 = X 0 := (h6.enter 2 rfl).trans g20
    have g23 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g21
    have g24 : X 2 = X 0 := (h6.pin 2 rfl).symm.trans g22
    have g25 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g23
    have g26 : y0 2 = X 0 := (h0.pin 2 rfl).trans g24
    have g27 : y3 2 = X 0 := (h3.pin 2 rfl).trans g24
    have g28 : y2 2 = X 0 := (h2.enter 2 rfl).trans g25
    have g29 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g26
    have g30 : y2 1 = X 0 := (h2.vert 1 rfl).trans g28
    have g31 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g29
    have g32 : y2 0 = X 0 := (h2.vert 0 rfl).trans g30
    have g33 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g31
    have g34 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g32
    have g35 : y7 0 = X 0 := (h7.exit 0 rfl).trans g33
    have g36 : y1 0 = X 0 := (h1.exit 0 rfl).trans g34
    have g37 : y7 1 = X 0 := (h7.vert 0 rfl).symm.trans g35
    have g38 : y1 3 = X 0 := (h1.vert 3 rfl).trans g36
    have g39 : y7 2 = X 0 := (h7.vert 1 rfl).symm.trans g37
    have g40 : l2 3 = X 0 := (h1.exit 3 rfl).symm.trans g38
    have g41 : y7 3 = X 0 := (h7.vert 2 rfl).symm.trans g39
    have g42 : y2 3 = X 0 := (h2.enter 3 rfl).trans g40
    have g43 : l7 3 = X 0 := (h7.enter 3 rfl).symm.trans g41
    have g44 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g42
    have g45 : y6 3 = X 0 := (h6.exit 3 rfl).trans g43
    have g46 : y3 3 = X 0 := (h3.enter 3 rfl).trans g44
    have g47 : X 3 = X 0 := (h6.pin 3 rfl).symm.trans g45
    exact (e0.mpr ⟨all4 X y0 g31 g16 g26 g29,(e1.mpr ⟨all4 X y1 g36 g21 g23 g38,(e2.mpr ⟨all4 X y2 g32 g30 g28 g42,(e3.mpr ⟨all4 X y3 g1 g17 g27 g46,(e4.mpr ⟨all4 X y4 g5 g7 g9 g11,(e5.mpr ⟨all4 X y5 g6 g8 g18 g15,(e6.mpr ⟨all4 X y6 g2 g12 g22 g45,(e7.mpr ⟨all4 X y7 g35 g37 g39 g41,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4122 : Fixed 4 [⟨1,0,3,1⟩,⟨2,3,6,3⟩,⟨0,6,0,2⟩,⟨3,0,9,8⟩,⟨0,9,12,12⟩,⟨0,12,3,10⟩,⟨4,3,12,10⟩,⟨0,12,6,6⟩,⟨0,6,0,2⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨y7,l8,p8,h7,g,e7⟩ := succRun g
  obtain ⟨y8,l9,p9,h8,g,e8⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l9
  cases w
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g1
    have g3 : y3 3 = X 0 := (h3.vert 3 rfl).trans g1
    have g4 : y2 0 = X 0 := (h2.exit 0 rfl).trans g2
    have g5 : l3 3 = X 0 := (h3.enter 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h3.pin 3 rfl).symm.trans g3
    have g7 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g4
    have g8 : y2 3 = X 0 := (h2.exit 3 rfl).trans g5
    have g9 : y1 0 = X 0 := (h1.exit 0 rfl).trans g7
    have g10 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g8
    have g11 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g9
    have g12 : y1 3 = X 0 := (h1.exit 3 rfl).trans g10
    have g13 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g11
    have g14 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g12
    have g15 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g13
    have g16 : y0 3 = X 0 := (h0.exit 3 rfl).trans g14
    have g17 : y0 2 = X 0 := (h0.exit 2 rfl).trans g15
    have g18 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g16
    have g19 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g17
    have g20 : y8 3 = X 0 := (h8.exit 3 rfl).trans g18
    have g21 : y8 2 = X 0 := (h8.exit 2 rfl).trans g19
    have g22 : l8 3 = X 0 := (h8.enter 3 rfl).symm.trans g20
    have g23 : y8 1 = X 0 := (h8.vert 1 rfl).trans g21
    have g24 : y7 3 = X 0 := (h7.exit 3 rfl).trans g22
    have g25 : l0 1 = X 0 := (h8.exit 1 rfl).symm.trans g23
    have g26 : y7 2 = X 0 := (h7.vert 2 rfl).trans g24
    have g27 : y0 1 = X 0 := (h0.enter 1 rfl).trans g25
    have g28 : y7 1 = X 0 := (h7.vert 1 rfl).trans g26
    have g29 : y0 0 = X 0 := (h0.vert 0 rfl).trans g27
    have g30 : l7 1 = X 0 := (h7.enter 1 rfl).symm.trans g28
    have g31 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g29
    have g32 : y6 1 = X 0 := (h6.exit 1 rfl).trans g30
    have g33 : y8 0 = X 0 := (h8.exit 0 rfl).trans g31
    have g34 : y6 2 = X 0 := (h6.vert 1 rfl).symm.trans g32
    have g35 : l8 0 = X 0 := (h8.enter 0 rfl).symm.trans g33
    have g36 : l6 2 = X 0 := (h6.enter 2 rfl).symm.trans g34
    have g37 : y7 0 = X 0 := (h7.exit 0 rfl).trans g35
    have g38 : y5 2 = X 0 := (h5.exit 2 rfl).trans g36
    have g39 : l7 0 = X 0 := (h7.enter 0 rfl).symm.trans g37
    have g40 : y5 1 = X 0 := (h5.vert 1 rfl).trans g38
    have g41 : y6 0 = X 0 := (h6.exit 0 rfl).trans g39
    have g42 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g40
    have g43 : y6 3 = X 0 := (h6.vert 3 rfl).trans g41
    have g44 : y4 1 = X 0 := (h4.exit 1 rfl).trans g42
    have g45 : l6 3 = X 0 := (h6.enter 3 rfl).symm.trans g43
    have g46 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g44
    have g47 : y5 3 = X 0 := (h5.exit 3 rfl).trans g45
    have g48 : y3 1 = X 0 := (h3.exit 1 rfl).trans g46
    have g49 : y5 0 = X 0 := (h5.vert 3 rfl).symm.trans g47
    have g50 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g48
    have g51 : X 1 = X 0 := (h3.pin 1 rfl).symm.trans g48
    have g52 : l5 0 = X 0 := (h5.enter 0 rfl).symm.trans g49
    have g53 : y2 1 = X 0 := (h2.exit 1 rfl).trans g50
    have g54 : y4 0 = X 0 := (h4.exit 0 rfl).trans g52
    have g55 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g53
    have g56 : y4 3 = X 0 := (h4.vert 3 rfl).trans g54
    have g57 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g55
    have g58 : y4 2 = X 0 := (h4.vert 2 rfl).trans g56
    have g59 : y3 2 = X 0 := (h3.enter 2 rfl).trans g57
    have g60 : l4 2 = X 0 := (h4.enter 2 rfl).symm.trans g58
    have g61 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g59
    exact (e0.mpr ⟨all4 X y0 g29 g27 g17 g16,(e1.mpr ⟨all4 X y1 g9 g11 g13 g12,(e2.mpr ⟨all4 X y2 g4 g53 g55 g8,(e3.mpr ⟨all4 X y3 g1 g48 g59 g3,(e4.mpr ⟨all4 X y4 g54 g44 g58 g56,(e5.mpr ⟨all4 X y5 g49 g40 g38 g47,(e6.mpr ⟨all4 X y6 g41 g32 g34 g43,(e7.mpr ⟨all4 X y7 g37 g28 g26 g24,(e8.mpr ⟨all4 X y8 g33 g23 g21 g20,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : y6 0 = X 0 := (h6.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h6.enter 0 rfl).symm.trans g2
    have g5 : y4 0 = X 0 := (h4.enter 0 rfl).trans g3
    have g6 : y5 0 = X 0 := (h5.exit 0 rfl).trans g4
    have g7 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g5
    have g8 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g6
    have g9 : y4 2 = X 0 := (h4.vert 1 rfl).symm.trans g7
    have g10 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g8
    have g11 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g9
    have g12 : y6 1 = X 0 := (h6.enter 1 rfl).trans g10
    have g13 : y5 2 = X 0 := (h5.enter 2 rfl).trans g11
    have g14 : X 1 = X 0 := (h6.pin 1 rfl).symm.trans g12
    have g15 : y5 3 = X 0 := (h5.vert 2 rfl).symm.trans g13
    have g16 : y0 1 = X 0 := (h0.pin 1 rfl).trans g14
    have g17 : y3 1 = X 0 := (h3.pin 1 rfl).trans g14
    have g18 : l5 3 = X 0 := (h5.enter 3 rfl).symm.trans g15
    have g19 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g16
    have g20 : y4 3 = X 0 := (h4.exit 3 rfl).trans g18
    have g21 : y1 1 = X 0 := (h1.enter 1 rfl).trans g19
    have g22 : l4 3 = X 0 := (h4.enter 3 rfl).symm.trans g20
    have g23 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g21
    have g24 : y3 3 = X 0 := (h3.exit 3 rfl).trans g22
    have g25 : y2 1 = X 0 := (h2.enter 1 rfl).trans g23
    have g26 : X 3 = X 0 := (h3.pin 3 rfl).symm.trans g24
    have g27 : y2 0 = X 0 := (h2.vert 0 rfl).trans g25
    have g28 : y6 3 = X 0 := (h6.pin 3 rfl).trans g26
    have g29 : y2 3 = X 0 := (h2.vert 3 rfl).trans g27
    have g30 : l7 3 = X 0 := (h6.exit 3 rfl).symm.trans g28
    have g31 : y2 2 = X 0 := (h2.vert 2 rfl).trans g29
    have g32 : y7 3 = X 0 := (h7.enter 3 rfl).trans g30
    have g33 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g31
    have g34 : y7 0 = X 0 := (h7.vert 3 rfl).symm.trans g32
    have g35 : y1 2 = X 0 := (h1.exit 2 rfl).trans g33
    have g36 : y7 1 = X 0 := (h7.vert 0 rfl).symm.trans g34
    have g37 : y1 3 = X 0 := (h1.vert 2 rfl).symm.trans g35
    have g38 : l8 1 = X 0 := (h7.exit 1 rfl).symm.trans g36
    have g39 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g37
    have g40 : y8 1 = X 0 := (h8.enter 1 rfl).trans g38
    have g41 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g39
    have g42 : y8 0 = X 0 := (h8.vert 0 rfl).trans g40
    have g43 : y0 0 = X 0 := (h0.exit 0 rfl).trans g41
    have g44 : y8 3 = X 0 := (h8.vert 3 rfl).trans g42
    have g45 : y0 3 = X 0 := (h0.vert 3 rfl).trans g43
    have g46 : y8 2 = X 0 := (h8.vert 2 rfl).trans g44
    have g47 : y0 2 = X 0 := (h0.vert 2 rfl).trans g45
    have g48 : l8 2 = X 0 := (h8.enter 2 rfl).symm.trans g46
    have g49 : X 2 = X 0 := (h0.pin 2 rfl).symm.trans g47
    have g50 : y7 2 = X 0 := (h7.exit 2 rfl).trans g48
    have g51 : y3 2 = X 0 := (h3.pin 2 rfl).trans g49
    have g52 : y6 2 = X 0 := (h6.pin 2 rfl).trans g49
    have g53 : l7 2 = X 0 := (h7.enter 2 rfl).symm.trans g50
    exact (e0.mpr ⟨all4 X y0 g43 g16 g47 g45,(e1.mpr ⟨all4 X y1 g39 g21 g35 g37,(e2.mpr ⟨all4 X y2 g27 g25 g31 g29,(e3.mpr ⟨all4 X y3 g1 g17 g51 g24,(e4.mpr ⟨all4 X y4 g5 g7 g9 g20,(e5.mpr ⟨all4 X y5 g6 g8 g13 g15,(e6.mpr ⟨all4 X y6 g2 g12 g52 g28,(e7.mpr ⟨all4 X y7 g34 g36 g50 g32,(e8.mpr ⟨all4 X y8 g42 g40 g46 g44,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4210 : Fixed 4 [⟨1,0,3,1⟩,⟨2,3,6,3⟩,⟨0,6,12,6⟩,⟨0,12,0,4⟩,⟨3,0,9,8⟩,⟨0,9,6,10⟩,⟨4,6,0,2⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l7
  cases w
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g1
    have g3 : y4 3 = X 0 := (h4.vert 3 rfl).trans g1
    have g4 : y3 0 = X 0 := (h3.exit 0 rfl).trans g2
    have g5 : l4 3 = X 0 := (h4.enter 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h4.pin 3 rfl).symm.trans g3
    have g7 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g4
    have g8 : y3 3 = X 0 := (h3.exit 3 rfl).trans g5
    have g9 : y2 0 = X 0 := (h2.exit 0 rfl).trans g7
    have g10 : y3 2 = X 0 := (h3.vert 2 rfl).trans g8
    have g11 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g9
    have g12 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g10
    have g13 : y1 0 = X 0 := (h1.exit 0 rfl).trans g11
    have g14 : y4 2 = X 0 := (h4.enter 2 rfl).trans g12
    have g15 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g13
    have g16 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g14
    have g17 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g14
    have g18 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g15
    have g19 : y5 2 = X 0 := (h5.enter 2 rfl).trans g16
    have g20 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g18
    have g21 : y5 1 = X 0 := (h5.vert 1 rfl).trans g19
    have g22 : y0 2 = X 0 := (h0.exit 2 rfl).trans g20
    have g23 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g21
    have g24 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g22
    have g25 : y4 1 = X 0 := (h4.exit 1 rfl).trans g23
    have g26 : y6 2 = X 0 := (h6.exit 2 rfl).trans g24
    have g27 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g25
    have g28 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g25
    have g29 : y6 1 = X 0 := (h6.vert 1 rfl).trans g26
    have g30 : y3 1 = X 0 := (h3.exit 1 rfl).trans g27
    have g31 : l0 1 = X 0 := (h6.exit 1 rfl).symm.trans g29
    have g32 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g30
    have g33 : y0 1 = X 0 := (h0.enter 1 rfl).trans g31
    have g34 : y2 1 = X 0 := (h2.exit 1 rfl).trans g32
    have g35 : y0 0 = X 0 := (h0.vert 0 rfl).trans g33
    have g36 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g34
    have g37 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g35
    have g38 : y2 3 = X 0 := (h2.vert 2 rfl).symm.trans g36
    have g39 : y6 0 = X 0 := (h6.exit 0 rfl).trans g37
    have g40 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g38
    have g41 : l6 0 = X 0 := (h6.enter 0 rfl).symm.trans g39
    have g42 : y1 3 = X 0 := (h1.exit 3 rfl).trans g40
    have g43 : y5 0 = X 0 := (h5.exit 0 rfl).trans g41
    have g44 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g42
    have g45 : y5 3 = X 0 := (h5.vert 3 rfl).trans g43
    have g46 : y0 3 = X 0 := (h0.exit 3 rfl).trans g44
    have g47 : l6 3 = X 0 := (h5.exit 3 rfl).symm.trans g45
    have g48 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g46
    have g49 : y6 3 = X 0 := (h6.enter 3 rfl).trans g47
    exact (e0.mpr ⟨all4 X y0 g35 g33 g22 g46,(e1.mpr ⟨all4 X y1 g13 g15 g18 g42,(e2.mpr ⟨all4 X y2 g9 g34 g36 g38,(e3.mpr ⟨all4 X y3 g4 g30 g10 g8,(e4.mpr ⟨all4 X y4 g1 g25 g14 g3,(e5.mpr ⟨all4 X y5 g43 g21 g19 g45,(e6.mpr ⟨all4 X y6 g39 g29 g26 g49,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : y6 0 = X 0 := (h6.pin 0 rfl)
    have g3 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g1
    have g4 : y6 3 = X 0 := (h6.vert 3 rfl).trans g2
    have g5 : y5 0 = X 0 := (h5.enter 0 rfl).trans g3
    have g6 : X 3 = X 0 := (h6.pin 3 rfl).symm.trans g4
    have g7 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g5
    have g8 : y4 3 = X 0 := (h4.pin 3 rfl).trans g6
    have g9 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g7
    have g10 : l5 3 = X 0 := (h4.exit 3 rfl).symm.trans g8
    have g11 : y6 1 = X 0 := (h6.enter 1 rfl).trans g9
    have g12 : y5 3 = X 0 := (h5.enter 3 rfl).trans g10
    have g13 : X 1 = X 0 := (h6.pin 1 rfl).symm.trans g11
    have g14 : y5 2 = X 0 := (h5.vert 2 rfl).trans g12
    have g15 : y0 1 = X 0 := (h0.pin 1 rfl).trans g13
    have g16 : y4 1 = X 0 := (h4.pin 1 rfl).trans g13
    have g17 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g14
    have g18 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g15
    have g19 : y6 2 = X 0 := (h6.enter 2 rfl).trans g17
    have g20 : y1 1 = X 0 := (h1.enter 1 rfl).trans g18
    have g21 : X 2 = X 0 := (h6.pin 2 rfl).symm.trans g19
    have g22 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g20
    have g23 : y0 2 = X 0 := (h0.pin 2 rfl).trans g21
    have g24 : y4 2 = X 0 := (h4.pin 2 rfl).trans g21
    have g25 : y2 1 = X 0 := (h2.enter 1 rfl).trans g22
    have g26 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g23
    have g27 : y2 0 = X 0 := (h2.vert 0 rfl).trans g25
    have g28 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g26
    have g29 : y2 3 = X 0 := (h2.vert 3 rfl).trans g27
    have g30 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g28
    have g31 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g29
    have g32 : y1 0 = X 0 := (h1.enter 0 rfl).trans g30
    have g33 : y3 3 = X 0 := (h3.enter 3 rfl).trans g31
    have g34 : y1 3 = X 0 := (h1.vert 3 rfl).trans g32
    have g35 : y3 0 = X 0 := (h3.vert 3 rfl).symm.trans g33
    have g36 : y1 2 = X 0 := (h1.vert 2 rfl).trans g34
    have g37 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g35
    have g38 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g36
    have g39 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g37
    have g40 : y2 2 = X 0 := (h2.enter 2 rfl).trans g38
    have g41 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g39
    exact (e0.mpr ⟨all4 X y0 g28 g15 g23 g26,(e1.mpr ⟨all4 X y1 g32 g20 g36 g34,(e2.mpr ⟨all4 X y2 g27 g25 g40 g29,(e3.mpr ⟨all4 X y3 g35 g37 g39 g33,(e4.mpr ⟨all4 X y4 g1 g16 g24 g8,(e5.mpr ⟨all4 X y5 g5 g7 g14 g12,(e6.mpr ⟨all4 X y6 g2 g11 g19 g4,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4211 : Fixed 4 [⟨1,1,2,1⟩,⟨2,2,13,5⟩,⟨0,13,8,12⟩,⟨0,8,1,8⟩,⟨3,1,8,8⟩,⟨0,8,1,8⟩,⟨4,1,14,10⟩,⟨0,14,1,10⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨y7,l8,p8,h7,g,e7⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l8
  cases w
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g1
    have g3 : y4 3 = X 0 := (h4.vert 3 rfl).trans g1
    have g4 : y5 0 = X 0 := (h5.enter 0 rfl).trans g2
    have g5 : l4 3 = X 0 := (h4.enter 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h4.pin 3 rfl).symm.trans g3
    have g7 : y5 3 = X 0 := (h5.vert 3 rfl).trans g4
    have g8 : y3 3 = X 0 := (h3.exit 3 rfl).trans g5
    have g9 : l6 3 = X 0 := (h5.exit 3 rfl).symm.trans g7
    have g10 : y3 0 = X 0 := (h3.vert 3 rfl).symm.trans g8
    have g11 : y6 3 = X 0 := (h6.enter 3 rfl).trans g9
    have g12 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g10
    have g13 : y6 0 = X 0 := (h6.vert 3 rfl).symm.trans g11
    have g14 : y2 0 = X 0 := (h2.exit 0 rfl).trans g12
    have g15 : l7 0 = X 0 := (h6.exit 0 rfl).symm.trans g13
    have g16 : y2 3 = X 0 := (h2.vert 3 rfl).trans g14
    have g17 : y7 0 = X 0 := (h7.enter 0 rfl).trans g15
    have g18 : y2 2 = X 0 := (h2.vert 2 rfl).trans g16
    have g19 : y7 3 = X 0 := (h7.vert 3 rfl).trans g17
    have g20 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g18
    have g21 : l0 3 = X 0 := (h7.exit 3 rfl).symm.trans g19
    have g22 : y3 2 = X 0 := (h3.enter 2 rfl).trans g20
    have g23 : y0 3 = X 0 := (h0.enter 3 rfl).trans g21
    have g24 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g22
    have g25 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g23
    have g26 : y4 2 = X 0 := (h4.enter 2 rfl).trans g24
    have g27 : y1 3 = X 0 := (h1.enter 3 rfl).trans g25
    have g28 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g26
    have g29 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g26
    have g30 : y1 2 = X 0 := (h1.vert 2 rfl).trans g27
    have g31 : y5 2 = X 0 := (h5.enter 2 rfl).trans g28
    have g32 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g30
    have g33 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g31
    have g34 : y0 2 = X 0 := (h0.exit 2 rfl).trans g32
    have g35 : y6 2 = X 0 := (h6.enter 2 rfl).trans g33
    have g36 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g34
    have g37 : y6 1 = X 0 := (h6.vert 1 rfl).trans g35
    have g38 : y7 2 = X 0 := (h7.exit 2 rfl).trans g36
    have g39 : l6 1 = X 0 := (h6.enter 1 rfl).symm.trans g37
    have g40 : y7 1 = X 0 := (h7.vert 1 rfl).trans g38
    have g41 : y5 1 = X 0 := (h5.exit 1 rfl).trans g39
    have g42 : l0 1 = X 0 := (h7.exit 1 rfl).symm.trans g40
    have g43 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g41
    have g44 : y0 1 = X 0 := (h0.enter 1 rfl).trans g42
    have g45 : y4 1 = X 0 := (h4.exit 1 rfl).trans g43
    have g46 : y0 0 = X 0 := (h0.vert 0 rfl).trans g44
    have g47 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g45
    have g48 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g45
    have g49 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g46
    have g50 : y3 1 = X 0 := (h3.exit 1 rfl).trans g47
    have g51 : y1 0 = X 0 := (h1.enter 0 rfl).trans g49
    have g52 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g50
    have g53 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g51
    have g54 : y2 1 = X 0 := (h2.exit 1 rfl).trans g52
    have g55 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g53
    exact (e0.mpr ⟨all4 X y0 g46 g44 g34 g23,(e1.mpr ⟨all4 X y1 g51 g53 g30 g27,(e2.mpr ⟨all4 X y2 g14 g54 g18 g16,(e3.mpr ⟨all4 X y3 g10 g50 g22 g8,(e4.mpr ⟨all4 X y4 g1 g45 g26 g3,(e5.mpr ⟨all4 X y5 g4 g41 g31 g7,(e6.mpr ⟨all4 X y6 g13 g37 g35 g11,(e7.mpr ⟨all4 X y7 g17 g40 g38 g19,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : y6 0 = X 0 := (h6.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h6.enter 0 rfl).symm.trans g2
    have g5 : y3 0 = X 0 := (h3.exit 0 rfl).trans g3
    have g6 : y5 0 = X 0 := (h5.exit 0 rfl).trans g4
    have g7 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g5
    have g8 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g6
    have g9 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g7
    have g10 : y5 2 = X 0 := (h5.vert 1 rfl).symm.trans g8
    have g11 : y3 3 = X 0 := (h3.vert 2 rfl).symm.trans g9
    have g12 : y5 3 = X 0 := (h5.vert 2 rfl).symm.trans g10
    have g13 : l3 3 = X 0 := (h3.enter 3 rfl).symm.trans g11
    have g14 : l5 3 = X 0 := (h5.enter 3 rfl).symm.trans g12
    have g15 : y2 3 = X 0 := (h2.exit 3 rfl).trans g13
    have g16 : y4 3 = X 0 := (h4.exit 3 rfl).trans g14
    have g17 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g15
    have g18 : X 3 = X 0 := (h4.pin 3 rfl).symm.trans g16
    have g19 : y1 3 = X 0 := (h1.exit 3 rfl).trans g17
    have g20 : y6 3 = X 0 := (h6.pin 3 rfl).trans g18
    have g21 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g19
    have g22 : l7 3 = X 0 := (h6.exit 3 rfl).symm.trans g20
    have g23 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g21
    have g24 : y7 3 = X 0 := (h7.enter 3 rfl).trans g22
    have g25 : y2 0 = X 0 := (h2.enter 0 rfl).trans g23
    have g26 : y7 2 = X 0 := (h7.vert 2 rfl).trans g24
    have g27 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g25
    have g28 : l7 2 = X 0 := (h7.enter 2 rfl).symm.trans g26
    have g29 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g27
    have g30 : y6 2 = X 0 := (h6.exit 2 rfl).trans g28
    have g31 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g29
    have g32 : X 2 = X 0 := (h6.pin 2 rfl).symm.trans g30
    have g33 : y1 2 = X 0 := (h1.exit 2 rfl).trans g31
    have g34 : y0 2 = X 0 := (h0.pin 2 rfl).trans g32
    have g35 : y4 2 = X 0 := (h4.pin 2 rfl).trans g32
    have g36 : y1 1 = X 0 := (h1.vert 1 rfl).trans g33
    have g37 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g34
    have g38 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g36
    have g39 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g37
    have g40 : y0 1 = X 0 := (h0.exit 1 rfl).trans g38
    have g41 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g39
    have g42 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g40
    have g43 : y7 0 = X 0 := (h7.exit 0 rfl).trans g41
    have g44 : y4 1 = X 0 := (h4.pin 1 rfl).trans g42
    have g45 : y6 1 = X 0 := (h6.pin 1 rfl).trans g42
    have g46 : y7 1 = X 0 := (h7.vert 0 rfl).symm.trans g43
    have g47 : l7 1 = X 0 := (h6.exit 1 rfl).symm.trans g45
    exact (e0.mpr ⟨all4 X y0 g39 g40 g34 g37,(e1.mpr ⟨all4 X y1 g21 g36 g33 g19,(e2.mpr ⟨all4 X y2 g25 g27 g29 g15,(e3.mpr ⟨all4 X y3 g5 g7 g9 g11,(e4.mpr ⟨all4 X y4 g1 g44 g35 g16,(e5.mpr ⟨all4 X y5 g6 g8 g10 g12,(e6.mpr ⟨all4 X y6 g2 g45 g30 g20,(e7.mpr ⟨all4 X y7 g43 g46 g26 g24,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4212 : Fixed 4 [⟨1,6,9,5⟩,⟨2,9,15,13⟩,⟨0,15,12,14⟩,⟨0,12,9,12⟩,⟨3,9,0,8⟩,⟨0,0,12,4⟩,⟨4,12,3,10⟩,⟨0,3,12,10⟩,⟨0,12,6,6⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨y7,l8,p8,h7,g,e7⟩ := succRun g
  obtain ⟨y8,l9,p9,h8,g,e8⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l9
  cases w
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g1
    have g3 : y4 3 = X 0 := (h4.vert 3 rfl).trans g1
    have g4 : y5 0 = X 0 := (h5.enter 0 rfl).trans g2
    have g5 : l5 3 = X 0 := (h4.exit 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h4.pin 3 rfl).symm.trans g3
    have g7 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g4
    have g8 : y5 3 = X 0 := (h5.enter 3 rfl).trans g5
    have g9 : y6 0 = X 0 := (h6.enter 0 rfl).trans g7
    have g10 : y5 2 = X 0 := (h5.vert 2 rfl).trans g8
    have g11 : y6 3 = X 0 := (h6.vert 3 rfl).trans g9
    have g12 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g10
    have g13 : l7 3 = X 0 := (h6.exit 3 rfl).symm.trans g11
    have g14 : y4 2 = X 0 := (h4.exit 2 rfl).trans g12
    have g15 : y7 3 = X 0 := (h7.enter 3 rfl).trans g13
    have g16 : l4 2 = X 0 := (h4.enter 2 rfl).symm.trans g14
    have g17 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g14
    have g18 : y7 0 = X 0 := (h7.vert 3 rfl).symm.trans g15
    have g19 : y3 2 = X 0 := (h3.exit 2 rfl).trans g16
    have g20 : l8 0 = X 0 := (h7.exit 0 rfl).symm.trans g18
    have g21 : y3 3 = X 0 := (h3.vert 2 rfl).symm.trans g19
    have g22 : y8 0 = X 0 := (h8.enter 0 rfl).trans g20
    have g23 : y3 0 = X 0 := (h3.vert 3 rfl).symm.trans g21
    have g24 : l0 0 = X 0 := (h8.exit 0 rfl).symm.trans g22
    have g25 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g23
    have g26 : y0 0 = X 0 := (h0.enter 0 rfl).trans g24
    have g27 : y2 0 = X 0 := (h2.exit 0 rfl).trans g25
    have g28 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g26
    have g29 : y2 3 = X 0 := (h2.vert 3 rfl).trans g27
    have g30 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g28
    have g31 : y2 2 = X 0 := (h2.vert 2 rfl).trans g29
    have g32 : y1 1 = X 0 := (h1.enter 1 rfl).trans g30
    have g33 : y2 1 = X 0 := (h2.vert 1 rfl).trans g31
    have g34 : y1 0 = X 0 := (h1.vert 0 rfl).trans g32
    have g35 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g33
    have g36 : y1 3 = X 0 := (h1.vert 3 rfl).trans g34
    have g37 : y3 1 = X 0 := (h3.enter 1 rfl).trans g35
    have g38 : y1 2 = X 0 := (h1.vert 2 rfl).trans g36
    have g39 : l4 1 = X 0 := (h3.exit 1 rfl).symm.trans g37
    have g40 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g38
    have g41 : y4 1 = X 0 := (h4.enter 1 rfl).trans g39
    have g42 : y0 2 = X 0 := (h0.exit 2 rfl).trans g40
    have g43 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g41
    have g44 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g41
    have g45 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g42
    have g46 : y5 1 = X 0 := (h5.enter 1 rfl).trans g43
    have g47 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g45
    have g48 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g46
    have g49 : y8 3 = X 0 := (h8.exit 3 rfl).trans g47
    have g50 : y6 1 = X 0 := (h6.enter 1 rfl).trans g48
    have g51 : y8 2 = X 0 := (h8.vert 2 rfl).trans g49
    have g52 : y6 2 = X 0 := (h6.vert 1 rfl).symm.trans g50
    have g53 : y8 1 = X 0 := (h8.vert 1 rfl).trans g51
    have g54 : l7 2 = X 0 := (h6.exit 2 rfl).symm.trans g52
    have g55 : l8 1 = X 0 := (h8.enter 1 rfl).symm.trans g53
    have g56 : y7 2 = X 0 := (h7.enter 2 rfl).trans g54
    have g57 : y7 1 = X 0 := (h7.exit 1 rfl).trans g55
    exact (e0.mpr ⟨all4 X y0 g26 g28 g42 g45,(e1.mpr ⟨all4 X y1 g34 g32 g38 g36,(e2.mpr ⟨all4 X y2 g27 g33 g31 g29,(e3.mpr ⟨all4 X y3 g23 g37 g19 g21,(e4.mpr ⟨all4 X y4 g1 g41 g14 g3,(e5.mpr ⟨all4 X y5 g4 g46 g10 g8,(e6.mpr ⟨all4 X y6 g9 g50 g52 g11,(e7.mpr ⟨all4 X y7 g18 g57 g56 g15,(e8.mpr ⟨all4 X y8 g22 g53 g51 g49,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : y6 0 = X 0 := (h6.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g1
    have g4 : l7 0 = X 0 := (h6.exit 0 rfl).symm.trans g2
    have g5 : y3 0 = X 0 := (h3.exit 0 rfl).trans g3
    have g6 : y7 0 = X 0 := (h7.enter 0 rfl).trans g4
    have g7 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g5
    have g8 : y7 1 = X 0 := (h7.vert 0 rfl).symm.trans g6
    have g9 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g7
    have g10 : l7 1 = X 0 := (h7.enter 1 rfl).symm.trans g8
    have g11 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g9
    have g12 : y6 1 = X 0 := (h6.exit 1 rfl).trans g10
    have g13 : y2 2 = X 0 := (h2.exit 2 rfl).trans g11
    have g14 : X 1 = X 0 := (h6.pin 1 rfl).symm.trans g12
    have g15 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g13
    have g16 : y0 1 = X 0 := (h0.pin 1 rfl).trans g14
    have g17 : y4 1 = X 0 := (h4.pin 1 rfl).trans g14
    have g18 : y1 2 = X 0 := (h1.exit 2 rfl).trans g15
    have g19 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g16
    have g20 : y1 1 = X 0 := (h1.vert 1 rfl).trans g18
    have g21 : y8 1 = X 0 := (h8.exit 1 rfl).trans g19
    have g22 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g20
    have g23 : y8 0 = X 0 := (h8.vert 0 rfl).trans g21
    have g24 : y2 1 = X 0 := (h2.enter 1 rfl).trans g22
    have g25 : y8 3 = X 0 := (h8.vert 3 rfl).trans g23
    have g26 : y2 0 = X 0 := (h2.vert 0 rfl).trans g24
    have g27 : l8 3 = X 0 := (h8.enter 3 rfl).symm.trans g25
    have g28 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g26
    have g29 : y7 3 = X 0 := (h7.exit 3 rfl).trans g27
    have g30 : y1 0 = X 0 := (h1.exit 0 rfl).trans g28
    have g31 : y7 2 = X 0 := (h7.vert 2 rfl).trans g29
    have g32 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g30
    have g33 : l8 2 = X 0 := (h7.exit 2 rfl).symm.trans g31
    have g34 : y0 0 = X 0 := (h0.exit 0 rfl).trans g32
    have g35 : y8 2 = X 0 := (h8.enter 2 rfl).trans g33
    have g36 : y0 3 = X 0 := (h0.vert 3 rfl).trans g34
    have g37 : l0 2 = X 0 := (h8.exit 2 rfl).symm.trans g35
    have g38 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g36
    have g39 : y0 2 = X 0 := (h0.enter 2 rfl).trans g37
    have g40 : y1 3 = X 0 := (h1.enter 3 rfl).trans g38
    have g41 : X 2 = X 0 := (h0.pin 2 rfl).symm.trans g39
    have g42 : l2 3 = X 0 := (h1.exit 3 rfl).symm.trans g40
    have g43 : y4 2 = X 0 := (h4.pin 2 rfl).trans g41
    have g44 : y6 2 = X 0 := (h6.pin 2 rfl).trans g41
    have g45 : y2 3 = X 0 := (h2.enter 3 rfl).trans g42
    have g46 : l6 2 = X 0 := (h6.enter 2 rfl).symm.trans g44
    have g47 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g45
    have g48 : y5 2 = X 0 := (h5.exit 2 rfl).trans g46
    have g49 : y3 3 = X 0 := (h3.enter 3 rfl).trans g47
    have g50 : y5 1 = X 0 := (h5.vert 1 rfl).trans g48
    have g51 : l4 3 = X 0 := (h3.exit 3 rfl).symm.trans g49
    have g52 : y5 0 = X 0 := (h5.vert 0 rfl).trans g50
    have g53 : y4 3 = X 0 := (h4.enter 3 rfl).trans g51
    have g54 : y5 3 = X 0 := (h5.vert 3 rfl).trans g52
    have g55 : X 3 = X 0 := (h4.pin 3 rfl).symm.trans g53
    have g56 : l6 3 = X 0 := (h5.exit 3 rfl).symm.trans g54
    have g57 : y6 3 = X 0 := (h6.pin 3 rfl).trans g55
    exact (e0.mpr ⟨all4 X y0 g34 g16 g39 g36,(e1.mpr ⟨all4 X y1 g30 g20 g18 g40,(e2.mpr ⟨all4 X y2 g26 g24 g13 g45,(e3.mpr ⟨all4 X y3 g5 g7 g9 g49,(e4.mpr ⟨all4 X y4 g1 g17 g43 g53,(e5.mpr ⟨all4 X y5 g52 g50 g48 g54,(e6.mpr ⟨all4 X y6 g2 g12 g44 g57,(e7.mpr ⟨all4 X y7 g6 g8 g31 g29,(e8.mpr ⟨all4 X y8 g23 g21 g35 g25,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4220 : Fixed 4 [⟨1,0,3,1⟩,⟨2,3,6,3⟩,⟨0,6,12,6⟩,⟨0,12,9,12⟩,⟨3,9,0,8⟩,⟨0,0,12,4⟩,⟨0,12,15,14⟩,⟨4,15,0,10⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨y7,l8,p8,h7,g,e7⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l8
  cases w
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g1
    have g3 : y4 3 = X 0 := (h4.vert 3 rfl).trans g1
    have g4 : y5 0 = X 0 := (h5.enter 0 rfl).trans g2
    have g5 : l5 3 = X 0 := (h4.exit 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h4.pin 3 rfl).symm.trans g3
    have g7 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g4
    have g8 : y5 3 = X 0 := (h5.enter 3 rfl).trans g5
    have g9 : y6 0 = X 0 := (h6.enter 0 rfl).trans g7
    have g10 : y5 2 = X 0 := (h5.vert 2 rfl).trans g8
    have g11 : y6 3 = X 0 := (h6.vert 3 rfl).trans g9
    have g12 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g10
    have g13 : y6 2 = X 0 := (h6.vert 2 rfl).trans g11
    have g14 : y4 2 = X 0 := (h4.exit 2 rfl).trans g12
    have g15 : y6 1 = X 0 := (h6.vert 1 rfl).trans g13
    have g16 : l4 2 = X 0 := (h4.enter 2 rfl).symm.trans g14
    have g17 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g14
    have g18 : l6 1 = X 0 := (h6.enter 1 rfl).symm.trans g15
    have g19 : y3 2 = X 0 := (h3.exit 2 rfl).trans g16
    have g20 : y5 1 = X 0 := (h5.exit 1 rfl).trans g18
    have g21 : y3 3 = X 0 := (h3.vert 2 rfl).symm.trans g19
    have g22 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g20
    have g23 : y3 0 = X 0 := (h3.vert 3 rfl).symm.trans g21
    have g24 : y4 1 = X 0 := (h4.exit 1 rfl).trans g22
    have g25 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g23
    have g26 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g24
    have g27 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g24
    have g28 : y2 0 = X 0 := (h2.exit 0 rfl).trans g25
    have g29 : y3 1 = X 0 := (h3.exit 1 rfl).trans g26
    have g30 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g28
    have g31 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g29
    have g32 : y1 0 = X 0 := (h1.exit 0 rfl).trans g30
    have g33 : y2 1 = X 0 := (h2.exit 1 rfl).trans g31
    have g34 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g32
    have g35 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g33
    have g36 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g34
    have g37 : y2 3 = X 0 := (h2.vert 2 rfl).symm.trans g35
    have g38 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g36
    have g39 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g37
    have g40 : y0 2 = X 0 := (h0.exit 2 rfl).trans g38
    have g41 : y1 3 = X 0 := (h1.exit 3 rfl).trans g39
    have g42 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g40
    have g43 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g41
    have g44 : y7 2 = X 0 := (h7.exit 2 rfl).trans g42
    have g45 : y0 3 = X 0 := (h0.exit 3 rfl).trans g43
    have g46 : y7 1 = X 0 := (h7.vert 1 rfl).trans g44
    have g47 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g45
    have g48 : l0 1 = X 0 := (h7.exit 1 rfl).symm.trans g46
    have g49 : y7 3 = X 0 := (h7.exit 3 rfl).trans g47
    have g50 : y0 1 = X 0 := (h0.enter 1 rfl).trans g48
    have g51 : y7 0 = X 0 := (h7.vert 3 rfl).symm.trans g49
    have g52 : y0 0 = X 0 := (h0.vert 0 rfl).trans g50
    have g53 : l0 0 = X 0 := (h7.exit 0 rfl).symm.trans g51
    exact (e0.mpr ⟨all4 X y0 g52 g50 g40 g45,(e1.mpr ⟨all4 X y1 g32 g34 g36 g41,(e2.mpr ⟨all4 X y2 g28 g33 g35 g37,(e3.mpr ⟨all4 X y3 g23 g29 g19 g21,(e4.mpr ⟨all4 X y4 g1 g24 g14 g3,(e5.mpr ⟨all4 X y5 g4 g20 g10 g8,(e6.mpr ⟨all4 X y6 g9 g15 g13 g11,(e7.mpr ⟨all4 X y7 g51 g46 g44 g49,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : y7 0 = X 0 := (h7.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g1
    have g4 : l7 0 = X 0 := (h7.enter 0 rfl).symm.trans g2
    have g5 : y3 0 = X 0 := (h3.exit 0 rfl).trans g3
    have g6 : y6 0 = X 0 := (h6.exit 0 rfl).trans g4
    have g7 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g5
    have g8 : y6 1 = X 0 := (h6.vert 0 rfl).symm.trans g6
    have g9 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g7
    have g10 : l7 1 = X 0 := (h6.exit 1 rfl).symm.trans g8
    have g11 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g9
    have g12 : y7 1 = X 0 := (h7.enter 1 rfl).trans g10
    have g13 : y2 2 = X 0 := (h2.exit 2 rfl).trans g11
    have g14 : X 1 = X 0 := (h7.pin 1 rfl).symm.trans g12
    have g15 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g13
    have g16 : y0 1 = X 0 := (h0.pin 1 rfl).trans g14
    have g17 : y4 1 = X 0 := (h4.pin 1 rfl).trans g14
    have g18 : y1 2 = X 0 := (h1.exit 2 rfl).trans g15
    have g19 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g16
    have g20 : y1 3 = X 0 := (h1.vert 2 rfl).symm.trans g18
    have g21 : y1 1 = X 0 := (h1.enter 1 rfl).trans g19
    have g22 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g20
    have g23 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g21
    have g24 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g22
    have g25 : y2 1 = X 0 := (h2.enter 1 rfl).trans g23
    have g26 : y0 0 = X 0 := (h0.exit 0 rfl).trans g24
    have g27 : y2 0 = X 0 := (h2.vert 0 rfl).trans g25
    have g28 : y0 3 = X 0 := (h0.vert 3 rfl).trans g26
    have g29 : y2 3 = X 0 := (h2.vert 3 rfl).trans g27
    have g30 : y0 2 = X 0 := (h0.vert 2 rfl).trans g28
    have g31 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g29
    have g32 : X 2 = X 0 := (h0.pin 2 rfl).symm.trans g30
    have g33 : y3 3 = X 0 := (h3.enter 3 rfl).trans g31
    have g34 : y4 2 = X 0 := (h4.pin 2 rfl).trans g32
    have g35 : y7 2 = X 0 := (h7.pin 2 rfl).trans g32
    have g36 : l4 3 = X 0 := (h3.exit 3 rfl).symm.trans g33
    have g37 : l7 2 = X 0 := (h7.enter 2 rfl).symm.trans g35
    have g38 : y4 3 = X 0 := (h4.enter 3 rfl).trans g36
    have g39 : y6 2 = X 0 := (h6.exit 2 rfl).trans g37
    have g40 : X 3 = X 0 := (h4.pin 3 rfl).symm.trans g38
    have g41 : l6 2 = X 0 := (h6.enter 2 rfl).symm.trans g39
    have g42 : y7 3 = X 0 := (h7.pin 3 rfl).trans g40
    have g43 : y5 2 = X 0 := (h5.exit 2 rfl).trans g41
    have g44 : l7 3 = X 0 := (h7.enter 3 rfl).symm.trans g42
    have g45 : y5 1 = X 0 := (h5.vert 1 rfl).trans g43
    have g46 : y6 3 = X 0 := (h6.exit 3 rfl).trans g44
    have g47 : y5 0 = X 0 := (h5.vert 0 rfl).trans g45
    have g48 : l6 3 = X 0 := (h6.enter 3 rfl).symm.trans g46
    have g49 : y5 3 = X 0 := (h5.vert 3 rfl).trans g47
    exact (e0.mpr ⟨all4 X y0 g26 g16 g30 g28,(e1.mpr ⟨all4 X y1 g22 g21 g18 g20,(e2.mpr ⟨all4 X y2 g27 g25 g13 g29,(e3.mpr ⟨all4 X y3 g5 g7 g9 g33,(e4.mpr ⟨all4 X y4 g1 g17 g34 g38,(e5.mpr ⟨all4 X y5 g47 g45 g43 g49,(e6.mpr ⟨all4 X y6 g6 g8 g39 g46,(e7.mpr ⟨all4 X y7 g2 g12 g35 g42,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4221 : Fixed 4 [⟨1,0,3,1⟩,⟨2,3,6,3⟩,⟨0,6,12,6⟩,⟨0,12,0,4⟩,⟨3,0,9,8⟩,⟨0,9,12,12⟩,⟨0,12,6,6⟩,⟨4,6,9,10⟩,⟨0,9,0,8⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨y7,l8,p8,h7,g,e7⟩ := succRun g
  obtain ⟨y8,l9,p9,h8,g,e8⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l9
  cases w
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g1
    have g3 : y4 3 = X 0 := (h4.vert 3 rfl).trans g1
    have g4 : y3 0 = X 0 := (h3.exit 0 rfl).trans g2
    have g5 : l4 3 = X 0 := (h4.enter 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h4.pin 3 rfl).symm.trans g3
    have g7 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g4
    have g8 : y3 3 = X 0 := (h3.exit 3 rfl).trans g5
    have g9 : y2 0 = X 0 := (h2.exit 0 rfl).trans g7
    have g10 : y3 2 = X 0 := (h3.vert 2 rfl).trans g8
    have g11 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g9
    have g12 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g10
    have g13 : y1 0 = X 0 := (h1.exit 0 rfl).trans g11
    have g14 : y4 2 = X 0 := (h4.enter 2 rfl).trans g12
    have g15 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g13
    have g16 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g14
    have g17 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g14
    have g18 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g15
    have g19 : y5 2 = X 0 := (h5.enter 2 rfl).trans g16
    have g20 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g18
    have g21 : y5 3 = X 0 := (h5.vert 2 rfl).symm.trans g19
    have g22 : y0 2 = X 0 := (h0.exit 2 rfl).trans g20
    have g23 : y5 0 = X 0 := (h5.vert 3 rfl).symm.trans g21
    have g24 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g22
    have g25 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g23
    have g26 : y8 2 = X 0 := (h8.exit 2 rfl).trans g24
    have g27 : y6 0 = X 0 := (h6.enter 0 rfl).trans g25
    have g28 : l8 2 = X 0 := (h8.enter 2 rfl).symm.trans g26
    have g29 : l7 0 = X 0 := (h6.exit 0 rfl).symm.trans g27
    have g30 : y7 2 = X 0 := (h7.exit 2 rfl).trans g28
    have g31 : y7 0 = X 0 := (h7.enter 0 rfl).trans g29
    have g32 : y7 1 = X 0 := (h7.vert 1 rfl).trans g30
    have g33 : y7 3 = X 0 := (h7.vert 3 rfl).trans g31
    have g34 : l8 1 = X 0 := (h7.exit 1 rfl).symm.trans g32
    have g35 : l7 3 = X 0 := (h7.enter 3 rfl).symm.trans g33
    have g36 : y8 1 = X 0 := (h8.enter 1 rfl).trans g34
    have g37 : y6 3 = X 0 := (h6.exit 3 rfl).trans g35
    have g38 : l0 1 = X 0 := (h8.exit 1 rfl).symm.trans g36
    have g39 : y6 2 = X 0 := (h6.vert 2 rfl).trans g37
    have g40 : y0 1 = X 0 := (h0.enter 1 rfl).trans g38
    have g41 : y6 1 = X 0 := (h6.vert 1 rfl).trans g39
    have g42 : y0 0 = X 0 := (h0.vert 0 rfl).trans g40
    have g43 : l6 1 = X 0 := (h6.enter 1 rfl).symm.trans g41
    have g44 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g42
    have g45 : y5 1 = X 0 := (h5.exit 1 rfl).trans g43
    have g46 : y8 0 = X 0 := (h8.exit 0 rfl).trans g44
    have g47 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g45
    have g48 : y8 3 = X 0 := (h8.vert 3 rfl).trans g46
    have g49 : y4 1 = X 0 := (h4.exit 1 rfl).trans g47
    have g50 : l0 3 = X 0 := (h8.exit 3 rfl).symm.trans g48
    have g51 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g49
    have g52 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g49
    have g53 : y0 3 = X 0 := (h0.enter 3 rfl).trans g50
    have g54 : y3 1 = X 0 := (h3.exit 1 rfl).trans g51
    have g55 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g53
    have g56 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g54
    have g57 : y1 3 = X 0 := (h1.enter 3 rfl).trans g55
    have g58 : y2 1 = X 0 := (h2.exit 1 rfl).trans g56
    have g59 : l2 3 = X 0 := (h1.exit 3 rfl).symm.trans g57
    have g60 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g58
    have g61 : y2 3 = X 0 := (h2.enter 3 rfl).trans g59
    exact (e0.mpr ⟨all4 X y0 g42 g40 g22 g53,(e1.mpr ⟨all4 X y1 g13 g15 g18 g57,(e2.mpr ⟨all4 X y2 g9 g58 g60 g61,(e3.mpr ⟨all4 X y3 g4 g54 g10 g8,(e4.mpr ⟨all4 X y4 g1 g49 g14 g3,(e5.mpr ⟨all4 X y5 g23 g45 g19 g21,(e6.mpr ⟨all4 X y6 g27 g41 g39 g37,(e7.mpr ⟨all4 X y7 g31 g32 g30 g33,(e8.mpr ⟨all4 X y8 g46 g36 g26 g48,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : y7 0 = X 0 := (h7.pin 0 rfl)
    have g3 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g1
    have g4 : l8 0 = X 0 := (h7.exit 0 rfl).symm.trans g2
    have g5 : y5 0 = X 0 := (h5.enter 0 rfl).trans g3
    have g6 : y8 0 = X 0 := (h8.enter 0 rfl).trans g4
    have g7 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g5
    have g8 : y8 1 = X 0 := (h8.vert 0 rfl).symm.trans g6
    have g9 : y5 2 = X 0 := (h5.vert 1 rfl).symm.trans g7
    have g10 : y8 2 = X 0 := (h8.vert 1 rfl).symm.trans g8
    have g11 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g9
    have g12 : y8 3 = X 0 := (h8.vert 2 rfl).symm.trans g10
    have g13 : y6 2 = X 0 := (h6.enter 2 rfl).trans g11
    have g14 : l8 3 = X 0 := (h8.enter 3 rfl).symm.trans g12
    have g15 : l7 2 = X 0 := (h6.exit 2 rfl).symm.trans g13
    have g16 : y7 3 = X 0 := (h7.exit 3 rfl).trans g14
    have g17 : y7 2 = X 0 := (h7.enter 2 rfl).trans g15
    have g18 : X 3 = X 0 := (h7.pin 3 rfl).symm.trans g16
    have g19 : X 2 = X 0 := (h7.pin 2 rfl).symm.trans g17
    have g20 : y4 3 = X 0 := (h4.pin 3 rfl).trans g18
    have g21 : y0 2 = X 0 := (h0.pin 2 rfl).trans g19
    have g22 : y4 2 = X 0 := (h4.pin 2 rfl).trans g19
    have g23 : l5 3 = X 0 := (h4.exit 3 rfl).symm.trans g20
    have g24 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g21
    have g25 : y5 3 = X 0 := (h5.enter 3 rfl).trans g23
    have g26 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g24
    have g27 : l6 3 = X 0 := (h5.exit 3 rfl).symm.trans g25
    have g28 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g26
    have g29 : y6 3 = X 0 := (h6.enter 3 rfl).trans g27
    have g30 : y1 0 = X 0 := (h1.enter 0 rfl).trans g28
    have g31 : y6 0 = X 0 := (h6.vert 3 rfl).symm.trans g29
    have g32 : y1 3 = X 0 := (h1.vert 3 rfl).trans g30
    have g33 : y6 1 = X 0 := (h6.vert 0 rfl).symm.trans g31
    have g34 : y1 2 = X 0 := (h1.vert 2 rfl).trans g32
    have g35 : l7 1 = X 0 := (h6.exit 1 rfl).symm.trans g33
    have g36 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g34
    have g37 : y7 1 = X 0 := (h7.enter 1 rfl).trans g35
    have g38 : y2 2 = X 0 := (h2.enter 2 rfl).trans g36
    have g39 : X 1 = X 0 := (h7.pin 1 rfl).symm.trans g37
    have g40 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g38
    have g41 : y0 1 = X 0 := (h0.pin 1 rfl).trans g39
    have g42 : y4 1 = X 0 := (h4.pin 1 rfl).trans g39
    have g43 : y3 2 = X 0 := (h3.enter 2 rfl).trans g40
    have g44 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g41
    have g45 : y3 1 = X 0 := (h3.vert 1 rfl).trans g43
    have g46 : y1 1 = X 0 := (h1.enter 1 rfl).trans g44
    have g47 : y3 0 = X 0 := (h3.vert 0 rfl).trans g45
    have g48 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g46
    have g49 : y3 3 = X 0 := (h3.vert 3 rfl).trans g47
    have g50 : y2 1 = X 0 := (h2.enter 1 rfl).trans g48
    have g51 : l3 3 = X 0 := (h3.enter 3 rfl).symm.trans g49
    have g52 : y2 0 = X 0 := (h2.vert 0 rfl).trans g50
    have g53 : y2 3 = X 0 := (h2.exit 3 rfl).trans g51
    exact (e0.mpr ⟨all4 X y0 g26 g41 g21 g24,(e1.mpr ⟨all4 X y1 g30 g46 g34 g32,(e2.mpr ⟨all4 X y2 g52 g50 g38 g53,(e3.mpr ⟨all4 X y3 g47 g45 g43 g49,(e4.mpr ⟨all4 X y4 g1 g42 g22 g20,(e5.mpr ⟨all4 X y5 g5 g7 g9 g25,(e6.mpr ⟨all4 X y6 g31 g33 g13 g29,(e7.mpr ⟨all4 X y7 g2 g37 g17 g16,(e8.mpr ⟨all4 X y8 g6 g8 g10 g12,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog4222 : Fixed 4 [⟨1,1,2,1⟩,⟨2,2,1,1⟩,⟨0,1,8,8⟩,⟨0,8,1,8⟩,⟨3,1,8,8⟩,⟨0,8,4,4⟩,⟨0,4,2,2⟩,⟨4,2,13,10⟩,⟨0,13,14,14⟩,⟨0,14,1,10⟩] := by
  intro w X l0 p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨y3,l4,p4,h3,g,e3⟩ := succRun g
  obtain ⟨y4,l5,p5,h4,g,e4⟩ := succRun g
  obtain ⟨y5,l6,p6,h5,g,e5⟩ := succRun g
  obtain ⟨y6,l7,p7,h6,g,e6⟩ := succRun g
  obtain ⟨y7,l8,p8,h7,g,e7⟩ := succRun g
  obtain ⟨y8,l9,p9,h8,g,e8⟩ := succRun g
  obtain ⟨y9,l10,p10,h9,g,e9⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst l10
  cases w
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g1
    have g3 : y4 3 = X 0 := (h4.vert 3 rfl).trans g1
    have g4 : y5 0 = X 0 := (h5.enter 0 rfl).trans g2
    have g5 : l4 3 = X 0 := (h4.enter 3 rfl).symm.trans g3
    have g6 : X 3 = X 0 := (h4.pin 3 rfl).symm.trans g3
    have g7 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g4
    have g8 : y3 3 = X 0 := (h3.exit 3 rfl).trans g5
    have g9 : y6 0 = X 0 := (h6.enter 0 rfl).trans g7
    have g10 : y3 0 = X 0 := (h3.vert 3 rfl).symm.trans g8
    have g11 : l7 0 = X 0 := (h6.exit 0 rfl).symm.trans g9
    have g12 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g10
    have g13 : y7 0 = X 0 := (h7.enter 0 rfl).trans g11
    have g14 : y2 0 = X 0 := (h2.exit 0 rfl).trans g12
    have g15 : y7 3 = X 0 := (h7.vert 3 rfl).trans g13
    have g16 : y2 3 = X 0 := (h2.vert 3 rfl).trans g14
    have g17 : l7 3 = X 0 := (h7.enter 3 rfl).symm.trans g15
    have g18 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g16
    have g19 : y6 3 = X 0 := (h6.exit 3 rfl).trans g17
    have g20 : y1 3 = X 0 := (h1.exit 3 rfl).trans g18
    have g21 : l6 3 = X 0 := (h6.enter 3 rfl).symm.trans g19
    have g22 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g20
    have g23 : y5 3 = X 0 := (h5.exit 3 rfl).trans g21
    have g24 : y0 3 = X 0 := (h0.exit 3 rfl).trans g22
    have g25 : y5 2 = X 0 := (h5.vert 2 rfl).trans g23
    have g26 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g24
    have g27 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g25
    have g28 : y9 3 = X 0 := (h9.exit 3 rfl).trans g26
    have g29 : y4 2 = X 0 := (h4.exit 2 rfl).trans g27
    have g30 : y9 0 = X 0 := (h9.vert 3 rfl).symm.trans g28
    have g31 : l4 2 = X 0 := (h4.enter 2 rfl).symm.trans g29
    have g32 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g29
    have g33 : l9 0 = X 0 := (h9.enter 0 rfl).symm.trans g30
    have g34 : y3 2 = X 0 := (h3.exit 2 rfl).trans g31
    have g35 : y8 0 = X 0 := (h8.exit 0 rfl).trans g33
    have g36 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g34
    have g37 : y8 3 = X 0 := (h8.vert 3 rfl).trans g35
    have g38 : y2 2 = X 0 := (h2.exit 2 rfl).trans g36
    have g39 : y8 2 = X 0 := (h8.vert 2 rfl).trans g37
    have g40 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g38
    have g41 : y8 1 = X 0 := (h8.vert 1 rfl).trans g39
    have g42 : y1 2 = X 0 := (h1.exit 2 rfl).trans g40
    have g43 : l8 1 = X 0 := (h8.enter 1 rfl).symm.trans g41
    have g44 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g42
    have g45 : y7 1 = X 0 := (h7.exit 1 rfl).trans g43
    have g46 : y0 2 = X 0 := (h0.exit 2 rfl).trans g44
    have g47 : y7 2 = X 0 := (h7.vert 1 rfl).symm.trans g45
    have g48 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g46
    have g49 : l7 2 = X 0 := (h7.enter 2 rfl).symm.trans g47
    have g50 : y9 2 = X 0 := (h9.exit 2 rfl).trans g48
    have g51 : y6 2 = X 0 := (h6.exit 2 rfl).trans g49
    have g52 : y9 1 = X 0 := (h9.vert 1 rfl).trans g50
    have g53 : y6 1 = X 0 := (h6.vert 1 rfl).trans g51
    have g54 : l0 1 = X 0 := (h9.exit 1 rfl).symm.trans g52
    have g55 : l6 1 = X 0 := (h6.enter 1 rfl).symm.trans g53
    have g56 : y0 1 = X 0 := (h0.enter 1 rfl).trans g54
    have g57 : y5 1 = X 0 := (h5.exit 1 rfl).trans g55
    have g58 : y0 0 = X 0 := (h0.vert 0 rfl).trans g56
    have g59 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g57
    have g60 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g58
    have g61 : y4 1 = X 0 := (h4.exit 1 rfl).trans g59
    have g62 : y1 0 = X 0 := (h1.enter 0 rfl).trans g60
    have g63 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g61
    have g64 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g61
    have g65 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g62
    have g66 : y3 1 = X 0 := (h3.exit 1 rfl).trans g63
    have g67 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g65
    have g68 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g66
    have g69 : y2 1 = X 0 := (h2.enter 1 rfl).trans g67
    exact (e0.mpr ⟨all4 X y0 g58 g56 g46 g24,(e1.mpr ⟨all4 X y1 g62 g65 g42 g20,(e2.mpr ⟨all4 X y2 g14 g69 g38 g16,(e3.mpr ⟨all4 X y3 g10 g66 g34 g8,(e4.mpr ⟨all4 X y4 g1 g61 g29 g3,(e5.mpr ⟨all4 X y5 g4 g57 g25 g23,(e6.mpr ⟨all4 X y6 g9 g53 g51 g19,(e7.mpr ⟨all4 X y7 g13 g45 g47 g15,(e8.mpr ⟨all4 X y8 g35 g41 g39 g37,(e9.mpr ⟨all4 X y9 g30 g52 g50 g28,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : y7 0 = X 0 := (h7.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g1
    have g4 : l8 0 = X 0 := (h7.exit 0 rfl).symm.trans g2
    have g5 : y3 0 = X 0 := (h3.exit 0 rfl).trans g3
    have g6 : y8 0 = X 0 := (h8.enter 0 rfl).trans g4
    have g7 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g5
    have g8 : y8 1 = X 0 := (h8.vert 0 rfl).symm.trans g6
    have g9 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g7
    have g10 : l9 1 = X 0 := (h8.exit 1 rfl).symm.trans g8
    have g11 : y3 3 = X 0 := (h3.vert 2 rfl).symm.trans g9
    have g12 : y9 1 = X 0 := (h9.enter 1 rfl).trans g10
    have g13 : l3 3 = X 0 := (h3.enter 3 rfl).symm.trans g11
    have g14 : y9 0 = X 0 := (h9.vert 0 rfl).trans g12
    have g15 : y2 3 = X 0 := (h2.exit 3 rfl).trans g13
    have g16 : l0 0 = X 0 := (h9.exit 0 rfl).symm.trans g14
    have g17 : y2 2 = X 0 := (h2.vert 2 rfl).trans g15
    have g18 : y0 0 = X 0 := (h0.enter 0 rfl).trans g16
    have g19 : y2 1 = X 0 := (h2.vert 1 rfl).trans g17
    have g20 : y0 3 = X 0 := (h0.vert 3 rfl).trans g18
    have g21 : y2 0 = X 0 := (h2.vert 0 rfl).trans g19
    have g22 : y0 2 = X 0 := (h0.vert 2 rfl).trans g20
    have g23 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g21
    have g24 : X 2 = X 0 := (h0.pin 2 rfl).symm.trans g22
    have g25 : y1 0 = X 0 := (h1.exit 0 rfl).trans g23
    have g26 : y4 2 = X 0 := (h4.pin 2 rfl).trans g24
    have g27 : y7 2 = X 0 := (h7.pin 2 rfl).trans g24
    have g28 : y1 3 = X 0 := (h1.vert 3 rfl).trans g25
    have g29 : l8 2 = X 0 := (h7.exit 2 rfl).symm.trans g27
    have g30 : y1 2 = X 0 := (h1.vert 2 rfl).trans g28
    have g31 : y8 2 = X 0 := (h8.enter 2 rfl).trans g29
    have g32 : y1 1 = X 0 := (h1.vert 1 rfl).trans g30
    have g33 : l9 2 = X 0 := (h8.exit 2 rfl).symm.trans g31
    have g34 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g32
    have g35 : y9 2 = X 0 := (h9.enter 2 rfl).trans g33
    have g36 : y0 1 = X 0 := (h0.exit 1 rfl).trans g34
    have g37 : y9 3 = X 0 := (h9.vert 2 rfl).symm.trans g35
    have g38 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g36
    have g39 : l9 3 = X 0 := (h9.enter 3 rfl).symm.trans g37
    have g40 : y4 1 = X 0 := (h4.pin 1 rfl).trans g38
    have g41 : y7 1 = X 0 := (h7.pin 1 rfl).trans g38
    have g42 : y8 3 = X 0 := (h8.exit 3 rfl).trans g39
    have g43 : l7 1 = X 0 := (h7.enter 1 rfl).symm.trans g41
    have g44 : l8 3 = X 0 := (h8.enter 3 rfl).symm.trans g42
    have g45 : y6 1 = X 0 := (h6.exit 1 rfl).trans g43
    have g46 : y7 3 = X 0 := (h7.exit 3 rfl).trans g44
    have g47 : y6 0 = X 0 := (h6.vert 0 rfl).trans g45
    have g48 : X 3 = X 0 := (h7.pin 3 rfl).symm.trans g46
    have g49 : y6 3 = X 0 := (h6.vert 3 rfl).trans g47
    have g50 : y4 3 = X 0 := (h4.pin 3 rfl).trans g48
    have g51 : y6 2 = X 0 := (h6.vert 2 rfl).trans g49
    have g52 : l5 3 = X 0 := (h4.exit 3 rfl).symm.trans g50
    have g53 : l6 2 = X 0 := (h6.enter 2 rfl).symm.trans g51
    have g54 : y5 3 = X 0 := (h5.enter 3 rfl).trans g52
    have g55 : y5 2 = X 0 := (h5.exit 2 rfl).trans g53
    have g56 : y5 0 = X 0 := (h5.vert 3 rfl).symm.trans g54
    have g57 : y5 1 = X 0 := (h5.vert 1 rfl).trans g55
    exact (e0.mpr ⟨all4 X y0 g18 g36 g22 g20,(e1.mpr ⟨all4 X y1 g25 g32 g30 g28,(e2.mpr ⟨all4 X y2 g21 g19 g17 g15,(e3.mpr ⟨all4 X y3 g5 g7 g9 g11,(e4.mpr ⟨all4 X y4 g1 g40 g26 g50,(e5.mpr ⟨all4 X y5 g56 g57 g55 g54,(e6.mpr ⟨all4 X y6 g47 g45 g51 g49,(e7.mpr ⟨all4 X y7 g2 g41 g27 g46,(e8.mpr ⟨all4 X y8 g6 g8 g31 g42,(e9.mpr ⟨all4 X y9 g14 g12 g35 g37,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
end HamDecomp.Strip

end
