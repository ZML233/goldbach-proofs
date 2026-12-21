import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Foundation

section

namespace HamDecomp.Strip

theorem prog3010 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨3,0,0,0⟩,⟨0,0,6,2⟩,⟨4,6,0,2⟩] := by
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
    have g3 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g1
    have g4 : y1 0 = X 0 := (h1.exit 0 rfl).trans g2
    have g5 : y3 0 = X 0 := (h3.enter 0 rfl).trans g3
    have g6 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g4
    have g7 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g5
    have g8 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g6
    have g9 : y4 0 = X 0 := (h4.enter 0 rfl).trans g7
    have g10 : y2 1 = X 0 := (h2.enter 1 rfl).trans g8
    have g11 : l0 0 = X 0 := (h4.exit 0 rfl).symm.trans g9
    have g12 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g10
    have g13 : X 1 = X 0 := (h2.pin 1 rfl).symm.trans g10
    have g14 : y0 0 = X 0 := (h0.enter 0 rfl).trans g11
    have g15 : y3 1 = X 0 := (h3.enter 1 rfl).trans g12
    have g16 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g14
    have g17 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g15
    have g18 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g16
    have g19 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g17
    have g20 : y4 1 = X 0 := (h4.exit 1 rfl).trans g18
    have g21 : y2 2 = X 0 := (h2.exit 2 rfl).trans g19
    have g22 : y4 2 = X 0 := (h4.vert 1 rfl).symm.trans g20
    have g23 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g21
    have g24 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g21
    have g25 : l0 2 = X 0 := (h4.exit 2 rfl).symm.trans g22
    have g26 : y1 2 = X 0 := (h1.exit 2 rfl).trans g23
    have g27 : y0 2 = X 0 := (h0.enter 2 rfl).trans g25
    have g28 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g26
    exact (e0.mpr ⟨all3 X y0 g14 g16 g27,(e1.mpr ⟨all3 X y1 g4 g6 g26,(e2.mpr ⟨all3 X y2 g1 g10 g21,(e3.mpr ⟨all3 X y3 g5 g15 g17,(e4.mpr ⟨all3 X y4 g9 g20 g22,hp⟩)⟩)⟩)⟩)⟩)
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g3 : y2 2 = X 0 := (h2.vert 2 rfl).trans g1
    have g4 : y4 2 = X 0 := (h4.vert 2 rfl).trans g2
    have g5 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g3
    have g6 : l4 2 = X 0 := (h4.enter 2 rfl).symm.trans g4
    have g7 : y0 2 = X 0 := (h0.pin 2 rfl).trans g5
    have g8 : y3 2 = X 0 := (h3.exit 2 rfl).trans g6
    have g9 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g7
    have g10 : y3 0 = X 0 := (h3.vert 2 rfl).symm.trans g8
    have g11 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g9
    have g12 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g10
    have g13 : y1 0 = X 0 := (h1.enter 0 rfl).trans g11
    have g14 : l4 1 = X 0 := (h3.exit 1 rfl).symm.trans g12
    have g15 : y1 2 = X 0 := (h1.vert 2 rfl).trans g13
    have g16 : y4 1 = X 0 := (h4.enter 1 rfl).trans g14
    have g17 : y1 1 = X 0 := (h1.vert 1 rfl).trans g15
    have g18 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g16
    have g19 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g17
    have g20 : y0 1 = X 0 := (h0.pin 1 rfl).trans g18
    have g21 : y2 1 = X 0 := (h2.pin 1 rfl).trans g18
    exact (e0.mpr ⟨all3 X y0 g9 g20 g7,(e1.mpr ⟨all3 X y1 g13 g17 g15,(e2.mpr ⟨all3 X y2 g1 g21 g3,(e3.mpr ⟨all3 X y3 g10 g12 g8,(e4.mpr ⟨all3 X y4 g2 g16 g4,hp⟩)⟩)⟩)⟩)⟩)

theorem prog3011 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨3,0,0,0⟩,⟨0,0,6,2⟩,⟨4,6,5,6⟩,⟨0,5,0,4⟩] := by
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
    have g2 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g1
    have g3 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g1
    have g4 : y1 0 = X 0 := (h1.exit 0 rfl).trans g2
    have g5 : y3 0 = X 0 := (h3.enter 0 rfl).trans g3
    have g6 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g4
    have g7 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g5
    have g8 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g6
    have g9 : y4 0 = X 0 := (h4.enter 0 rfl).trans g7
    have g10 : y2 1 = X 0 := (h2.enter 1 rfl).trans g8
    have g11 : y4 2 = X 0 := (h4.vert 2 rfl).trans g9
    have g12 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g10
    have g13 : X 1 = X 0 := (h2.pin 1 rfl).symm.trans g10
    have g14 : y4 1 = X 0 := (h4.vert 1 rfl).trans g11
    have g15 : y3 1 = X 0 := (h3.enter 1 rfl).trans g12
    have g16 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g14
    have g17 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g15
    have g18 : y5 1 = X 0 := (h5.enter 1 rfl).trans g16
    have g19 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g17
    have g20 : l0 1 = X 0 := (h5.exit 1 rfl).symm.trans g18
    have g21 : y2 2 = X 0 := (h2.exit 2 rfl).trans g19
    have g22 : y0 1 = X 0 := (h0.enter 1 rfl).trans g20
    have g23 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g21
    have g24 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g21
    have g25 : y0 0 = X 0 := (h0.vert 0 rfl).trans g22
    have g26 : y1 2 = X 0 := (h1.exit 2 rfl).trans g23
    have g27 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g25
    have g28 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g26
    have g29 : y5 0 = X 0 := (h5.exit 0 rfl).trans g27
    have g30 : y0 2 = X 0 := (h0.exit 2 rfl).trans g28
    have g31 : y5 2 = X 0 := (h5.vert 2 rfl).trans g29
    have g32 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g30
    exact (e0.mpr ⟨all3 X y0 g25 g22 g30,(e1.mpr ⟨all3 X y1 g4 g6 g26,(e2.mpr ⟨all3 X y2 g1 g10 g21,(e3.mpr ⟨all3 X y3 g5 g15 g17,(e4.mpr ⟨all3 X y4 g9 g14 g11,(e5.mpr ⟨all3 X y5 g29 g18 g31,hp⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g3 : y2 2 = X 0 := (h2.vert 2 rfl).trans g1
    have g4 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g2
    have g5 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g3
    have g6 : y5 0 = X 0 := (h5.enter 0 rfl).trans g4
    have g7 : y0 2 = X 0 := (h0.pin 2 rfl).trans g5
    have g8 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g6
    have g9 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g7
    have g10 : y5 2 = X 0 := (h5.vert 1 rfl).symm.trans g8
    have g11 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g9
    have g12 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g10
    have g13 : y1 0 = X 0 := (h1.enter 0 rfl).trans g11
    have g14 : y4 2 = X 0 := (h4.exit 2 rfl).trans g12
    have g15 : y1 2 = X 0 := (h1.vert 2 rfl).trans g13
    have g16 : l4 2 = X 0 := (h4.enter 2 rfl).symm.trans g14
    have g17 : y1 1 = X 0 := (h1.vert 1 rfl).trans g15
    have g18 : y3 2 = X 0 := (h3.exit 2 rfl).trans g16
    have g19 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g17
    have g20 : y3 0 = X 0 := (h3.vert 2 rfl).symm.trans g18
    have g21 : y0 1 = X 0 := (h0.exit 1 rfl).trans g19
    have g22 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g20
    have g23 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g21
    have g24 : l4 1 = X 0 := (h3.exit 1 rfl).symm.trans g22
    have g25 : y2 1 = X 0 := (h2.pin 1 rfl).trans g23
    have g26 : y4 1 = X 0 := (h4.pin 1 rfl).trans g23
    exact (e0.mpr ⟨all3 X y0 g9 g21 g7,(e1.mpr ⟨all3 X y1 g13 g17 g15,(e2.mpr ⟨all3 X y2 g1 g25 g3,(e3.mpr ⟨all3 X y3 g20 g22 g18,(e4.mpr ⟨all3 X y4 g2 g26 g14,(e5.mpr ⟨all3 X y5 g6 g8 g10,hp⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3012 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨3,0,0,0⟩,⟨0,0,6,2⟩,⟨4,6,5,6⟩,⟨0,5,6,6⟩,⟨0,6,0,2⟩] := by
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
    have g11 : y4 2 = X 0 := (h4.vert 2 rfl).trans g9
    have g12 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g10
    have g13 : X 1 = X 0 := (h2.pin 1 rfl).symm.trans g10
    have g14 : y4 1 = X 0 := (h4.vert 1 rfl).trans g11
    have g15 : y3 1 = X 0 := (h3.enter 1 rfl).trans g12
    have g16 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g14
    have g17 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g15
    have g18 : y5 1 = X 0 := (h5.enter 1 rfl).trans g16
    have g19 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g17
    have g20 : y5 2 = X 0 := (h5.vert 1 rfl).symm.trans g18
    have g21 : y2 2 = X 0 := (h2.exit 2 rfl).trans g19
    have g22 : y5 0 = X 0 := (h5.vert 2 rfl).symm.trans g20
    have g23 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g21
    have g24 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g21
    have g25 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g22
    have g26 : y1 2 = X 0 := (h1.exit 2 rfl).trans g23
    have g27 : y6 0 = X 0 := (h6.enter 0 rfl).trans g25
    have g28 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g26
    have g29 : l0 0 = X 0 := (h6.exit 0 rfl).symm.trans g27
    have g30 : y0 2 = X 0 := (h0.exit 2 rfl).trans g28
    have g31 : y0 0 = X 0 := (h0.enter 0 rfl).trans g29
    have g32 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g30
    have g33 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g31
    have g34 : y6 2 = X 0 := (h6.exit 2 rfl).trans g32
    have g35 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g33
    have g36 : y6 1 = X 0 := (h6.vert 1 rfl).trans g34
    exact (e0.mpr ⟨all3 X y0 g31 g33 g30,(e1.mpr ⟨all3 X y1 g4 g6 g26,(e2.mpr ⟨all3 X y2 g1 g10 g21,(e3.mpr ⟨all3 X y3 g5 g15 g17,(e4.mpr ⟨all3 X y4 g9 g14 g11,(e5.mpr ⟨all3 X y5 g22 g18 g20,(e6.mpr ⟨all3 X y6 g27 g36 g34,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g3 : y2 2 = X 0 := (h2.vert 2 rfl).trans g1
    have g4 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g2
    have g5 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g3
    have g6 : y5 0 = X 0 := (h5.enter 0 rfl).trans g4
    have g7 : y0 2 = X 0 := (h0.pin 2 rfl).trans g5
    have g8 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g6
    have g9 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g7
    have g10 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g8
    have g11 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g9
    have g12 : y6 1 = X 0 := (h6.enter 1 rfl).trans g10
    have g13 : y1 0 = X 0 := (h1.enter 0 rfl).trans g11
    have g14 : y6 0 = X 0 := (h6.vert 0 rfl).trans g12
    have g15 : y1 2 = X 0 := (h1.vert 2 rfl).trans g13
    have g16 : y6 2 = X 0 := (h6.vert 2 rfl).trans g14
    have g17 : y1 1 = X 0 := (h1.vert 1 rfl).trans g15
    have g18 : l6 2 = X 0 := (h6.enter 2 rfl).symm.trans g16
    have g19 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g17
    have g20 : y5 2 = X 0 := (h5.exit 2 rfl).trans g18
    have g21 : y0 1 = X 0 := (h0.exit 1 rfl).trans g19
    have g22 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g20
    have g23 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g21
    have g24 : y4 2 = X 0 := (h4.exit 2 rfl).trans g22
    have g25 : y2 1 = X 0 := (h2.pin 1 rfl).trans g23
    have g26 : y4 1 = X 0 := (h4.pin 1 rfl).trans g23
    have g27 : l4 2 = X 0 := (h4.enter 2 rfl).symm.trans g24
    have g28 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g26
    have g29 : y3 2 = X 0 := (h3.exit 2 rfl).trans g27
    have g30 : y3 1 = X 0 := (h3.exit 1 rfl).trans g28
    have g31 : y3 0 = X 0 := (h3.vert 2 rfl).symm.trans g29
    exact (e0.mpr ⟨all3 X y0 g9 g21 g7,(e1.mpr ⟨all3 X y1 g13 g17 g15,(e2.mpr ⟨all3 X y2 g1 g25 g3,(e3.mpr ⟨all3 X y3 g31 g30 g29,(e4.mpr ⟨all3 X y4 g2 g26 g24,(e5.mpr ⟨all3 X y5 g6 g8 g20,(e6.mpr ⟨all3 X y6 g14 g12 g16,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3020 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨3,0,0,0⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨4,5,0,4⟩] := by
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
    have g2 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g1
    have g3 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g1
    have g4 : y1 0 = X 0 := (h1.exit 0 rfl).trans g2
    have g5 : y3 0 = X 0 := (h3.enter 0 rfl).trans g3
    have g6 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g4
    have g7 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g5
    have g8 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g6
    have g9 : y4 0 = X 0 := (h4.enter 0 rfl).trans g7
    have g10 : y2 1 = X 0 := (h2.enter 1 rfl).trans g8
    have g11 : y4 2 = X 0 := (h4.vert 2 rfl).trans g9
    have g12 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g10
    have g13 : X 1 = X 0 := (h2.pin 1 rfl).symm.trans g10
    have g14 : y4 1 = X 0 := (h4.vert 1 rfl).trans g11
    have g15 : y3 1 = X 0 := (h3.enter 1 rfl).trans g12
    have g16 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g14
    have g17 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g15
    have g18 : y5 1 = X 0 := (h5.enter 1 rfl).trans g16
    have g19 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g17
    have g20 : l0 1 = X 0 := (h5.exit 1 rfl).symm.trans g18
    have g21 : y2 2 = X 0 := (h2.exit 2 rfl).trans g19
    have g22 : y0 1 = X 0 := (h0.enter 1 rfl).trans g20
    have g23 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g21
    have g24 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g21
    have g25 : y0 0 = X 0 := (h0.vert 0 rfl).trans g22
    have g26 : y1 2 = X 0 := (h1.exit 2 rfl).trans g23
    have g27 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g25
    have g28 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g26
    have g29 : y5 0 = X 0 := (h5.exit 0 rfl).trans g27
    have g30 : y0 2 = X 0 := (h0.exit 2 rfl).trans g28
    have g31 : y5 2 = X 0 := (h5.vert 2 rfl).trans g29
    have g32 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g30
    exact (e0.mpr ⟨all3 X y0 g25 g22 g30,(e1.mpr ⟨all3 X y1 g4 g6 g26,(e2.mpr ⟨all3 X y2 g1 g10 g21,(e3.mpr ⟨all3 X y3 g5 g15 g17,(e4.mpr ⟨all3 X y4 g9 g14 g11,(e5.mpr ⟨all3 X y5 g29 g18 g31,hp⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : y5 0 = X 0 := (h5.pin 0 rfl)
    have g3 : y2 2 = X 0 := (h2.vert 2 rfl).trans g1
    have g4 : l5 0 = X 0 := (h5.enter 0 rfl).symm.trans g2
    have g5 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g3
    have g6 : y4 0 = X 0 := (h4.exit 0 rfl).trans g4
    have g7 : y0 2 = X 0 := (h0.pin 2 rfl).trans g5
    have g8 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g6
    have g9 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g7
    have g10 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g8
    have g11 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g9
    have g12 : y3 1 = X 0 := (h3.exit 1 rfl).trans g10
    have g13 : y1 0 = X 0 := (h1.enter 0 rfl).trans g11
    have g14 : y3 0 = X 0 := (h3.vert 0 rfl).trans g12
    have g15 : y1 2 = X 0 := (h1.vert 2 rfl).trans g13
    have g16 : y3 2 = X 0 := (h3.vert 2 rfl).trans g14
    have g17 : y1 1 = X 0 := (h1.vert 1 rfl).trans g15
    have g18 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g16
    have g19 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g17
    have g20 : y4 2 = X 0 := (h4.enter 2 rfl).trans g18
    have g21 : y0 1 = X 0 := (h0.exit 1 rfl).trans g19
    have g22 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g20
    have g23 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g21
    have g24 : y5 2 = X 0 := (h5.enter 2 rfl).trans g22
    have g25 : y2 1 = X 0 := (h2.pin 1 rfl).trans g23
    have g26 : y5 1 = X 0 := (h5.pin 1 rfl).trans g23
    exact (e0.mpr ⟨all3 X y0 g9 g21 g7,(e1.mpr ⟨all3 X y1 g13 g17 g15,(e2.mpr ⟨all3 X y2 g1 g25 g3,(e3.mpr ⟨all3 X y3 g14 g12 g16,(e4.mpr ⟨all3 X y4 g6 g8 g20,(e5.mpr ⟨all3 X y5 g2 g26 g24,hp⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3021 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨3,0,0,0⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨4,5,6,6⟩,⟨0,6,0,2⟩] := by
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
    have g11 : y4 2 = X 0 := (h4.vert 2 rfl).trans g9
    have g12 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g10
    have g13 : X 1 = X 0 := (h2.pin 1 rfl).symm.trans g10
    have g14 : y4 1 = X 0 := (h4.vert 1 rfl).trans g11
    have g15 : y3 1 = X 0 := (h3.enter 1 rfl).trans g12
    have g16 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g14
    have g17 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g15
    have g18 : y5 1 = X 0 := (h5.enter 1 rfl).trans g16
    have g19 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g17
    have g20 : y5 2 = X 0 := (h5.vert 1 rfl).symm.trans g18
    have g21 : y2 2 = X 0 := (h2.exit 2 rfl).trans g19
    have g22 : y5 0 = X 0 := (h5.vert 2 rfl).symm.trans g20
    have g23 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g21
    have g24 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g21
    have g25 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g22
    have g26 : y1 2 = X 0 := (h1.exit 2 rfl).trans g23
    have g27 : y6 0 = X 0 := (h6.enter 0 rfl).trans g25
    have g28 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g26
    have g29 : l0 0 = X 0 := (h6.exit 0 rfl).symm.trans g27
    have g30 : y0 2 = X 0 := (h0.exit 2 rfl).trans g28
    have g31 : y0 0 = X 0 := (h0.enter 0 rfl).trans g29
    have g32 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g30
    have g33 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g31
    have g34 : y6 2 = X 0 := (h6.exit 2 rfl).trans g32
    have g35 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g33
    have g36 : y6 1 = X 0 := (h6.vert 1 rfl).trans g34
    exact (e0.mpr ⟨all3 X y0 g31 g33 g30,(e1.mpr ⟨all3 X y1 g4 g6 g26,(e2.mpr ⟨all3 X y2 g1 g10 g21,(e3.mpr ⟨all3 X y3 g5 g15 g17,(e4.mpr ⟨all3 X y4 g9 g14 g11,(e5.mpr ⟨all3 X y5 g22 g18 g20,(e6.mpr ⟨all3 X y6 g27 g36 g34,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : y5 0 = X 0 := (h5.pin 0 rfl)
    have g3 : y2 2 = X 0 := (h2.vert 2 rfl).trans g1
    have g4 : l5 0 = X 0 := (h5.enter 0 rfl).symm.trans g2
    have g5 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g3
    have g6 : y4 0 = X 0 := (h4.exit 0 rfl).trans g4
    have g7 : y0 2 = X 0 := (h0.pin 2 rfl).trans g5
    have g8 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g6
    have g9 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g7
    have g10 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g8
    have g11 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g9
    have g12 : y3 1 = X 0 := (h3.exit 1 rfl).trans g10
    have g13 : y1 0 = X 0 := (h1.enter 0 rfl).trans g11
    have g14 : y3 0 = X 0 := (h3.vert 0 rfl).trans g12
    have g15 : y1 2 = X 0 := (h1.vert 2 rfl).trans g13
    have g16 : y3 2 = X 0 := (h3.vert 2 rfl).trans g14
    have g17 : y1 1 = X 0 := (h1.vert 1 rfl).trans g15
    have g18 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g16
    have g19 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g17
    have g20 : y4 2 = X 0 := (h4.enter 2 rfl).trans g18
    have g21 : y0 1 = X 0 := (h0.exit 1 rfl).trans g19
    have g22 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g20
    have g23 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g21
    have g24 : y5 2 = X 0 := (h5.enter 2 rfl).trans g22
    have g25 : y2 1 = X 0 := (h2.pin 1 rfl).trans g23
    have g26 : y5 1 = X 0 := (h5.pin 1 rfl).trans g23
    have g27 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g24
    have g28 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g26
    have g29 : y6 2 = X 0 := (h6.enter 2 rfl).trans g27
    have g30 : y6 1 = X 0 := (h6.enter 1 rfl).trans g28
    have g31 : y6 0 = X 0 := (h6.vert 2 rfl).symm.trans g29
    exact (e0.mpr ⟨all3 X y0 g9 g21 g7,(e1.mpr ⟨all3 X y1 g13 g17 g15,(e2.mpr ⟨all3 X y2 g1 g25 g3,(e3.mpr ⟨all3 X y3 g14 g12 g16,(e4.mpr ⟨all3 X y4 g6 g8 g20,(e5.mpr ⟨all3 X y5 g2 g26 g24,(e6.mpr ⟨all3 X y6 g31 g30 g29,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3022 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨3,0,0,0⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨4,5,6,6⟩,⟨0,6,5,6⟩,⟨0,5,0,4⟩] := by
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
    have g2 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g1
    have g3 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g1
    have g4 : y1 0 = X 0 := (h1.exit 0 rfl).trans g2
    have g5 : y3 0 = X 0 := (h3.enter 0 rfl).trans g3
    have g6 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g4
    have g7 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g5
    have g8 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g6
    have g9 : y4 0 = X 0 := (h4.enter 0 rfl).trans g7
    have g10 : y2 1 = X 0 := (h2.enter 1 rfl).trans g8
    have g11 : y4 2 = X 0 := (h4.vert 2 rfl).trans g9
    have g12 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g10
    have g13 : X 1 = X 0 := (h2.pin 1 rfl).symm.trans g10
    have g14 : y4 1 = X 0 := (h4.vert 1 rfl).trans g11
    have g15 : y3 1 = X 0 := (h3.enter 1 rfl).trans g12
    have g16 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g14
    have g17 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g15
    have g18 : y5 1 = X 0 := (h5.enter 1 rfl).trans g16
    have g19 : l3 2 = X 0 := (h3.enter 2 rfl).symm.trans g17
    have g20 : y5 2 = X 0 := (h5.vert 1 rfl).symm.trans g18
    have g21 : y2 2 = X 0 := (h2.exit 2 rfl).trans g19
    have g22 : y5 0 = X 0 := (h5.vert 2 rfl).symm.trans g20
    have g23 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g21
    have g24 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g21
    have g25 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g22
    have g26 : y1 2 = X 0 := (h1.exit 2 rfl).trans g23
    have g27 : y6 0 = X 0 := (h6.enter 0 rfl).trans g25
    have g28 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g26
    have g29 : y6 2 = X 0 := (h6.vert 2 rfl).trans g27
    have g30 : y0 2 = X 0 := (h0.exit 2 rfl).trans g28
    have g31 : y6 1 = X 0 := (h6.vert 1 rfl).trans g29
    have g32 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g30
    have g33 : l7 1 = X 0 := (h6.exit 1 rfl).symm.trans g31
    have g34 : y7 2 = X 0 := (h7.exit 2 rfl).trans g32
    have g35 : y7 1 = X 0 := (h7.enter 1 rfl).trans g33
    have g36 : y7 0 = X 0 := (h7.vert 2 rfl).symm.trans g34
    have g37 : l0 1 = X 0 := (h7.exit 1 rfl).symm.trans g35
    have g38 : l0 0 = X 0 := (h7.exit 0 rfl).symm.trans g36
    have g39 : y0 1 = X 0 := (h0.enter 1 rfl).trans g37
    have g40 : y0 0 = X 0 := (h0.enter 0 rfl).trans g38
    exact (e0.mpr ⟨all3 X y0 g40 g39 g30,(e1.mpr ⟨all3 X y1 g4 g6 g26,(e2.mpr ⟨all3 X y2 g1 g10 g21,(e3.mpr ⟨all3 X y3 g5 g15 g17,(e4.mpr ⟨all3 X y4 g9 g14 g11,(e5.mpr ⟨all3 X y5 g22 g18 g20,(e6.mpr ⟨all3 X y6 g27 g31 g29,(e7.mpr ⟨all3 X y7 g36 g35 g34,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y2 0 = X 0 := (h2.pin 0 rfl)
    have g2 : y5 0 = X 0 := (h5.pin 0 rfl)
    have g3 : y2 2 = X 0 := (h2.vert 2 rfl).trans g1
    have g4 : l5 0 = X 0 := (h5.enter 0 rfl).symm.trans g2
    have g5 : X 2 = X 0 := (h2.pin 2 rfl).symm.trans g3
    have g6 : y4 0 = X 0 := (h4.exit 0 rfl).trans g4
    have g7 : y0 2 = X 0 := (h0.pin 2 rfl).trans g5
    have g8 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g6
    have g9 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g7
    have g10 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g8
    have g11 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g9
    have g12 : y3 1 = X 0 := (h3.exit 1 rfl).trans g10
    have g13 : y1 0 = X 0 := (h1.enter 0 rfl).trans g11
    have g14 : y3 0 = X 0 := (h3.vert 0 rfl).trans g12
    have g15 : y1 2 = X 0 := (h1.vert 2 rfl).trans g13
    have g16 : y3 2 = X 0 := (h3.vert 2 rfl).trans g14
    have g17 : y1 1 = X 0 := (h1.vert 1 rfl).trans g15
    have g18 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g16
    have g19 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g17
    have g20 : y4 2 = X 0 := (h4.enter 2 rfl).trans g18
    have g21 : y0 1 = X 0 := (h0.exit 1 rfl).trans g19
    have g22 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g20
    have g23 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g21
    have g24 : y5 2 = X 0 := (h5.enter 2 rfl).trans g22
    have g25 : y2 1 = X 0 := (h2.pin 1 rfl).trans g23
    have g26 : y5 1 = X 0 := (h5.pin 1 rfl).trans g23
    have g27 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g24
    have g28 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g26
    have g29 : y6 2 = X 0 := (h6.enter 2 rfl).trans g27
    have g30 : y6 1 = X 0 := (h6.enter 1 rfl).trans g28
    have g31 : l7 2 = X 0 := (h6.exit 2 rfl).symm.trans g29
    have g32 : y6 0 = X 0 := (h6.vert 0 rfl).trans g30
    have g33 : y7 2 = X 0 := (h7.enter 2 rfl).trans g31
    have g34 : l7 0 = X 0 := (h6.exit 0 rfl).symm.trans g32
    have g35 : y7 1 = X 0 := (h7.vert 1 rfl).trans g33
    have g36 : y7 0 = X 0 := (h7.enter 0 rfl).trans g34
    exact (e0.mpr ⟨all3 X y0 g9 g21 g7,(e1.mpr ⟨all3 X y1 g13 g17 g15,(e2.mpr ⟨all3 X y2 g1 g25 g3,(e3.mpr ⟨all3 X y3 g14 g12 g16,(e4.mpr ⟨all3 X y4 g6 g8 g20,(e5.mpr ⟨all3 X y5 g2 g26 g24,(e6.mpr ⟨all3 X y6 g32 g30 g29,(e7.mpr ⟨all3 X y7 g36 g35 g33,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3110 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,5,4⟩,⟨3,5,0,4⟩,⟨0,0,6,2⟩,⟨4,6,0,2⟩] := by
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
    have g2 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g1
    have g3 : y3 2 = X 0 := (h3.vert 2 rfl).trans g1
    have g4 : y4 0 = X 0 := (h4.enter 0 rfl).trans g2
    have g5 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g3
    have g6 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g3
    have g7 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g4
    have g8 : y4 2 = X 0 := (h4.enter 2 rfl).trans g5
    have g9 : y5 0 = X 0 := (h5.enter 0 rfl).trans g7
    have g10 : y4 1 = X 0 := (h4.vert 1 rfl).trans g8
    have g11 : l0 0 = X 0 := (h5.exit 0 rfl).symm.trans g9
    have g12 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g10
    have g13 : y0 0 = X 0 := (h0.enter 0 rfl).trans g11
    have g14 : y3 1 = X 0 := (h3.exit 1 rfl).trans g12
    have g15 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g13
    have g16 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h3.pin 1 rfl).symm.trans g14
    have g18 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g15
    have g19 : y2 1 = X 0 := (h2.exit 1 rfl).trans g16
    have g20 : y5 1 = X 0 := (h5.exit 1 rfl).trans g18
    have g21 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g19
    have g22 : y5 2 = X 0 := (h5.vert 1 rfl).symm.trans g20
    have g23 : y1 1 = X 0 := (h1.exit 1 rfl).trans g21
    have g24 : l0 2 = X 0 := (h5.exit 2 rfl).symm.trans g22
    have g25 : y1 0 = X 0 := (h1.vert 0 rfl).trans g23
    have g26 : y0 2 = X 0 := (h0.enter 2 rfl).trans g24
    have g27 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g25
    have g28 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g26
    have g29 : y2 0 = X 0 := (h2.enter 0 rfl).trans g27
    have g30 : y1 2 = X 0 := (h1.enter 2 rfl).trans g28
    have g31 : y2 2 = X 0 := (h2.vert 2 rfl).trans g29
    have g32 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g30
    exact (e0.mpr ⟨all3 X y0 g13 g15 g26,(e1.mpr ⟨all3 X y1 g25 g23 g30,(e2.mpr ⟨all3 X y2 g29 g19 g31,(e3.mpr ⟨all3 X y3 g1 g14 g3,(e4.mpr ⟨all3 X y4 g4 g10 g8,(e5.mpr ⟨all3 X y5 g9 g20 g22,hp⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : y5 0 = X 0 := (h5.pin 0 rfl)
    have g3 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g1
    have g4 : y5 2 = X 0 := (h5.vert 2 rfl).trans g2
    have g5 : y2 0 = X 0 := (h2.exit 0 rfl).trans g3
    have g6 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g4
    have g7 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g5
    have g8 : y4 2 = X 0 := (h4.exit 2 rfl).trans g6
    have g9 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g7
    have g10 : y4 0 = X 0 := (h4.vert 2 rfl).symm.trans g8
    have g11 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g9
    have g12 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g10
    have g13 : y3 2 = X 0 := (h3.enter 2 rfl).trans g11
    have g14 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g12
    have g15 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g13
    have g16 : y5 1 = X 0 := (h5.enter 1 rfl).trans g14
    have g17 : y0 2 = X 0 := (h0.pin 2 rfl).trans g15
    have g18 : X 1 = X 0 := (h5.pin 1 rfl).symm.trans g16
    have g19 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g17
    have g20 : y0 1 = X 0 := (h0.pin 1 rfl).trans g18
    have g21 : y3 1 = X 0 := (h3.pin 1 rfl).trans g18
    have g22 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g19
    have g23 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g20
    have g24 : y1 0 = X 0 := (h1.enter 0 rfl).trans g22
    have g25 : y1 1 = X 0 := (h1.enter 1 rfl).trans g23
    have g26 : y1 2 = X 0 := (h1.vert 2 rfl).trans g24
    exact (e0.mpr ⟨all3 X y0 g19 g20 g17,(e1.mpr ⟨all3 X y1 g24 g25 g26,(e2.mpr ⟨all3 X y2 g5 g7 g9,(e3.mpr ⟨all3 X y3 g1 g21 g13,(e4.mpr ⟨all3 X y4 g10 g12 g8,(e5.mpr ⟨all3 X y5 g2 g16 g4,hp⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3111 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,5,4⟩,⟨3,5,0,4⟩,⟨0,0,6,2⟩,⟨4,6,5,6⟩,⟨0,5,0,4⟩] := by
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
    have g3 : y3 2 = X 0 := (h3.vert 2 rfl).trans g1
    have g4 : y4 0 = X 0 := (h4.enter 0 rfl).trans g2
    have g5 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g3
    have g6 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g3
    have g7 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g4
    have g8 : y4 2 = X 0 := (h4.enter 2 rfl).trans g5
    have g9 : y5 0 = X 0 := (h5.enter 0 rfl).trans g7
    have g10 : y4 1 = X 0 := (h4.vert 1 rfl).trans g8
    have g11 : y5 2 = X 0 := (h5.vert 2 rfl).trans g9
    have g12 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g10
    have g13 : y5 1 = X 0 := (h5.vert 1 rfl).trans g11
    have g14 : y3 1 = X 0 := (h3.exit 1 rfl).trans g12
    have g15 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g13
    have g16 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h3.pin 1 rfl).symm.trans g14
    have g18 : y6 1 = X 0 := (h6.enter 1 rfl).trans g15
    have g19 : y2 1 = X 0 := (h2.exit 1 rfl).trans g16
    have g20 : l0 1 = X 0 := (h6.exit 1 rfl).symm.trans g18
    have g21 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g19
    have g22 : y0 1 = X 0 := (h0.enter 1 rfl).trans g20
    have g23 : y1 1 = X 0 := (h1.exit 1 rfl).trans g21
    have g24 : y0 0 = X 0 := (h0.vert 0 rfl).trans g22
    have g25 : y1 0 = X 0 := (h1.vert 0 rfl).trans g23
    have g26 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g24
    have g27 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g25
    have g28 : y6 0 = X 0 := (h6.exit 0 rfl).trans g26
    have g29 : y2 0 = X 0 := (h2.enter 0 rfl).trans g27
    have g30 : y6 2 = X 0 := (h6.vert 2 rfl).trans g28
    have g31 : y2 2 = X 0 := (h2.vert 2 rfl).trans g29
    have g32 : l0 2 = X 0 := (h6.exit 2 rfl).symm.trans g30
    have g33 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g31
    have g34 : y0 2 = X 0 := (h0.enter 2 rfl).trans g32
    have g35 : y1 2 = X 0 := (h1.exit 2 rfl).trans g33
    have g36 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g34
    exact (e0.mpr ⟨all3 X y0 g24 g22 g34,(e1.mpr ⟨all3 X y1 g25 g23 g35,(e2.mpr ⟨all3 X y2 g29 g19 g31,(e3.mpr ⟨all3 X y3 g1 g14 g3,(e4.mpr ⟨all3 X y4 g4 g10 g8,(e5.mpr ⟨all3 X y5 g9 g13 g11,(e6.mpr ⟨all3 X y6 g28 g18 g30,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : y5 0 = X 0 := (h5.pin 0 rfl)
    have g3 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g2
    have g5 : y2 0 = X 0 := (h2.exit 0 rfl).trans g3
    have g6 : y6 0 = X 0 := (h6.enter 0 rfl).trans g4
    have g7 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g5
    have g8 : y6 1 = X 0 := (h6.vert 0 rfl).symm.trans g6
    have g9 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g7
    have g10 : y6 2 = X 0 := (h6.vert 1 rfl).symm.trans g8
    have g11 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g9
    have g12 : l6 2 = X 0 := (h6.enter 2 rfl).symm.trans g10
    have g13 : y3 2 = X 0 := (h3.enter 2 rfl).trans g11
    have g14 : y5 2 = X 0 := (h5.exit 2 rfl).trans g12
    have g15 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g13
    have g16 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g14
    have g17 : y0 2 = X 0 := (h0.pin 2 rfl).trans g15
    have g18 : y4 2 = X 0 := (h4.exit 2 rfl).trans g16
    have g19 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g17
    have g20 : y4 0 = X 0 := (h4.vert 2 rfl).symm.trans g18
    have g21 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g19
    have g22 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g20
    have g23 : y1 0 = X 0 := (h1.enter 0 rfl).trans g21
    have g24 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g22
    have g25 : y1 2 = X 0 := (h1.vert 2 rfl).trans g23
    have g26 : y5 1 = X 0 := (h5.enter 1 rfl).trans g24
    have g27 : y1 1 = X 0 := (h1.vert 1 rfl).trans g25
    have g28 : X 1 = X 0 := (h5.pin 1 rfl).symm.trans g26
    have g29 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g27
    have g30 : y0 1 = X 0 := (h0.pin 1 rfl).trans g28
    have g31 : y3 1 = X 0 := (h3.pin 1 rfl).trans g28
    exact (e0.mpr ⟨all3 X y0 g19 g30 g17,(e1.mpr ⟨all3 X y1 g23 g27 g25,(e2.mpr ⟨all3 X y2 g5 g7 g9,(e3.mpr ⟨all3 X y3 g1 g31 g13,(e4.mpr ⟨all3 X y4 g20 g22 g18,(e5.mpr ⟨all3 X y5 g2 g26 g14,(e6.mpr ⟨all3 X y6 g6 g8 g10,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3112 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,5,4⟩,⟨3,5,0,4⟩,⟨0,0,6,2⟩,⟨4,6,5,6⟩,⟨0,5,6,6⟩,⟨0,6,0,2⟩] := by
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
    have g2 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g1
    have g3 : y3 2 = X 0 := (h3.vert 2 rfl).trans g1
    have g4 : y4 0 = X 0 := (h4.enter 0 rfl).trans g2
    have g5 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g3
    have g6 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g3
    have g7 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g4
    have g8 : y4 2 = X 0 := (h4.enter 2 rfl).trans g5
    have g9 : y5 0 = X 0 := (h5.enter 0 rfl).trans g7
    have g10 : y4 1 = X 0 := (h4.vert 1 rfl).trans g8
    have g11 : y5 2 = X 0 := (h5.vert 2 rfl).trans g9
    have g12 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g10
    have g13 : y5 1 = X 0 := (h5.vert 1 rfl).trans g11
    have g14 : y3 1 = X 0 := (h3.exit 1 rfl).trans g12
    have g15 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g13
    have g16 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h3.pin 1 rfl).symm.trans g14
    have g18 : y6 1 = X 0 := (h6.enter 1 rfl).trans g15
    have g19 : y2 1 = X 0 := (h2.exit 1 rfl).trans g16
    have g20 : y6 2 = X 0 := (h6.vert 1 rfl).symm.trans g18
    have g21 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g19
    have g22 : y6 0 = X 0 := (h6.vert 2 rfl).symm.trans g20
    have g23 : y1 1 = X 0 := (h1.exit 1 rfl).trans g21
    have g24 : l7 0 = X 0 := (h6.exit 0 rfl).symm.trans g22
    have g25 : y1 0 = X 0 := (h1.vert 0 rfl).trans g23
    have g26 : y7 0 = X 0 := (h7.enter 0 rfl).trans g24
    have g27 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g25
    have g28 : l0 0 = X 0 := (h7.exit 0 rfl).symm.trans g26
    have g29 : y2 0 = X 0 := (h2.enter 0 rfl).trans g27
    have g30 : y0 0 = X 0 := (h0.enter 0 rfl).trans g28
    have g31 : y2 2 = X 0 := (h2.vert 2 rfl).trans g29
    have g32 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g30
    have g33 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g31
    have g34 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g32
    have g35 : y1 2 = X 0 := (h1.exit 2 rfl).trans g33
    have g36 : y7 1 = X 0 := (h7.exit 1 rfl).trans g34
    have g37 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g35
    have g38 : y7 2 = X 0 := (h7.vert 1 rfl).symm.trans g36
    have g39 : y0 2 = X 0 := (h0.exit 2 rfl).trans g37
    have g40 : l0 2 = X 0 := (h7.exit 2 rfl).symm.trans g38
    exact (e0.mpr ⟨all3 X y0 g30 g32 g39,(e1.mpr ⟨all3 X y1 g25 g23 g35,(e2.mpr ⟨all3 X y2 g29 g19 g31,(e3.mpr ⟨all3 X y3 g1 g14 g3,(e4.mpr ⟨all3 X y4 g4 g10 g8,(e5.mpr ⟨all3 X y5 g9 g13 g11,(e6.mpr ⟨all3 X y6 g22 g18 g20,(e7.mpr ⟨all3 X y7 g26 g36 g38,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : y5 0 = X 0 := (h5.pin 0 rfl)
    have g3 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g2
    have g5 : y2 0 = X 0 := (h2.exit 0 rfl).trans g3
    have g6 : y6 0 = X 0 := (h6.enter 0 rfl).trans g4
    have g7 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g5
    have g8 : y6 1 = X 0 := (h6.vert 0 rfl).symm.trans g6
    have g9 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g7
    have g10 : l7 1 = X 0 := (h6.exit 1 rfl).symm.trans g8
    have g11 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g9
    have g12 : y7 1 = X 0 := (h7.enter 1 rfl).trans g10
    have g13 : y3 2 = X 0 := (h3.enter 2 rfl).trans g11
    have g14 : y7 0 = X 0 := (h7.vert 0 rfl).trans g12
    have g15 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g13
    have g16 : y7 2 = X 0 := (h7.vert 2 rfl).trans g14
    have g17 : y0 2 = X 0 := (h0.pin 2 rfl).trans g15
    have g18 : l7 2 = X 0 := (h7.enter 2 rfl).symm.trans g16
    have g19 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g17
    have g20 : y6 2 = X 0 := (h6.exit 2 rfl).trans g18
    have g21 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g19
    have g22 : l6 2 = X 0 := (h6.enter 2 rfl).symm.trans g20
    have g23 : y1 0 = X 0 := (h1.enter 0 rfl).trans g21
    have g24 : y5 2 = X 0 := (h5.exit 2 rfl).trans g22
    have g25 : y1 2 = X 0 := (h1.vert 2 rfl).trans g23
    have g26 : l5 2 = X 0 := (h5.enter 2 rfl).symm.trans g24
    have g27 : y1 1 = X 0 := (h1.vert 1 rfl).trans g25
    have g28 : y4 2 = X 0 := (h4.exit 2 rfl).trans g26
    have g29 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g27
    have g30 : y4 0 = X 0 := (h4.vert 2 rfl).symm.trans g28
    have g31 : y0 1 = X 0 := (h0.exit 1 rfl).trans g29
    have g32 : y4 1 = X 0 := (h4.vert 0 rfl).symm.trans g30
    have g33 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g31
    have g34 : l5 1 = X 0 := (h4.exit 1 rfl).symm.trans g32
    have g35 : y3 1 = X 0 := (h3.pin 1 rfl).trans g33
    have g36 : y5 1 = X 0 := (h5.pin 1 rfl).trans g33
    exact (e0.mpr ⟨all3 X y0 g19 g31 g17,(e1.mpr ⟨all3 X y1 g23 g27 g25,(e2.mpr ⟨all3 X y2 g5 g7 g9,(e3.mpr ⟨all3 X y3 g1 g35 g13,(e4.mpr ⟨all3 X y4 g30 g32 g28,(e5.mpr ⟨all3 X y5 g2 g36 g24,(e6.mpr ⟨all3 X y6 g6 g8 g20,(e7.mpr ⟨all3 X y7 g14 g12 g16,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3120 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,5,4⟩,⟨3,5,0,4⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨4,5,0,4⟩] := by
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
    have g3 : y3 2 = X 0 := (h3.vert 2 rfl).trans g1
    have g4 : y4 0 = X 0 := (h4.enter 0 rfl).trans g2
    have g5 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g3
    have g6 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g3
    have g7 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g4
    have g8 : y4 2 = X 0 := (h4.enter 2 rfl).trans g5
    have g9 : y5 0 = X 0 := (h5.enter 0 rfl).trans g7
    have g10 : y4 1 = X 0 := (h4.vert 1 rfl).trans g8
    have g11 : y5 2 = X 0 := (h5.vert 2 rfl).trans g9
    have g12 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g10
    have g13 : y5 1 = X 0 := (h5.vert 1 rfl).trans g11
    have g14 : y3 1 = X 0 := (h3.exit 1 rfl).trans g12
    have g15 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g13
    have g16 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h3.pin 1 rfl).symm.trans g14
    have g18 : y6 1 = X 0 := (h6.enter 1 rfl).trans g15
    have g19 : y2 1 = X 0 := (h2.exit 1 rfl).trans g16
    have g20 : l0 1 = X 0 := (h6.exit 1 rfl).symm.trans g18
    have g21 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g19
    have g22 : y0 1 = X 0 := (h0.enter 1 rfl).trans g20
    have g23 : y1 1 = X 0 := (h1.exit 1 rfl).trans g21
    have g24 : y0 0 = X 0 := (h0.vert 0 rfl).trans g22
    have g25 : y1 0 = X 0 := (h1.vert 0 rfl).trans g23
    have g26 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g24
    have g27 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g25
    have g28 : y6 0 = X 0 := (h6.exit 0 rfl).trans g26
    have g29 : y2 0 = X 0 := (h2.enter 0 rfl).trans g27
    have g30 : y6 2 = X 0 := (h6.vert 2 rfl).trans g28
    have g31 : y2 2 = X 0 := (h2.vert 2 rfl).trans g29
    have g32 : l0 2 = X 0 := (h6.exit 2 rfl).symm.trans g30
    have g33 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g31
    have g34 : y0 2 = X 0 := (h0.enter 2 rfl).trans g32
    have g35 : y1 2 = X 0 := (h1.exit 2 rfl).trans g33
    have g36 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g34
    exact (e0.mpr ⟨all3 X y0 g24 g22 g34,(e1.mpr ⟨all3 X y1 g25 g23 g35,(e2.mpr ⟨all3 X y2 g29 g19 g31,(e3.mpr ⟨all3 X y3 g1 g14 g3,(e4.mpr ⟨all3 X y4 g4 g10 g8,(e5.mpr ⟨all3 X y5 g9 g13 g11,(e6.mpr ⟨all3 X y6 g28 g18 g30,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : y6 0 = X 0 := (h6.pin 0 rfl)
    have g3 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h6.enter 0 rfl).symm.trans g2
    have g5 : y2 0 = X 0 := (h2.exit 0 rfl).trans g3
    have g6 : y5 0 = X 0 := (h5.exit 0 rfl).trans g4
    have g7 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g5
    have g8 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g6
    have g9 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g7
    have g10 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g8
    have g11 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g9
    have g12 : y4 1 = X 0 := (h4.exit 1 rfl).trans g10
    have g13 : y3 2 = X 0 := (h3.enter 2 rfl).trans g11
    have g14 : y4 0 = X 0 := (h4.vert 0 rfl).trans g12
    have g15 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g13
    have g16 : y4 2 = X 0 := (h4.vert 2 rfl).trans g14
    have g17 : y0 2 = X 0 := (h0.pin 2 rfl).trans g15
    have g18 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g16
    have g19 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g17
    have g20 : y5 2 = X 0 := (h5.enter 2 rfl).trans g18
    have g21 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g19
    have g22 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g20
    have g23 : y1 0 = X 0 := (h1.enter 0 rfl).trans g21
    have g24 : y6 2 = X 0 := (h6.enter 2 rfl).trans g22
    have g25 : y1 2 = X 0 := (h1.vert 2 rfl).trans g23
    have g26 : y6 1 = X 0 := (h6.vert 1 rfl).trans g24
    have g27 : y1 1 = X 0 := (h1.vert 1 rfl).trans g25
    have g28 : X 1 = X 0 := (h6.pin 1 rfl).symm.trans g26
    have g29 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g27
    have g30 : y0 1 = X 0 := (h0.pin 1 rfl).trans g28
    have g31 : y3 1 = X 0 := (h3.pin 1 rfl).trans g28
    exact (e0.mpr ⟨all3 X y0 g19 g30 g17,(e1.mpr ⟨all3 X y1 g23 g27 g25,(e2.mpr ⟨all3 X y2 g5 g7 g9,(e3.mpr ⟨all3 X y3 g1 g31 g13,(e4.mpr ⟨all3 X y4 g14 g12 g16,(e5.mpr ⟨all3 X y5 g6 g8 g20,(e6.mpr ⟨all3 X y6 g2 g26 g24,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3121 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,5,4⟩,⟨3,5,0,4⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨4,5,6,6⟩,⟨0,6,0,2⟩] := by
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
    have g2 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g1
    have g3 : y3 2 = X 0 := (h3.vert 2 rfl).trans g1
    have g4 : y4 0 = X 0 := (h4.enter 0 rfl).trans g2
    have g5 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g3
    have g6 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g3
    have g7 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g4
    have g8 : y4 2 = X 0 := (h4.enter 2 rfl).trans g5
    have g9 : y5 0 = X 0 := (h5.enter 0 rfl).trans g7
    have g10 : y4 1 = X 0 := (h4.vert 1 rfl).trans g8
    have g11 : y5 2 = X 0 := (h5.vert 2 rfl).trans g9
    have g12 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g10
    have g13 : y5 1 = X 0 := (h5.vert 1 rfl).trans g11
    have g14 : y3 1 = X 0 := (h3.exit 1 rfl).trans g12
    have g15 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g13
    have g16 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h3.pin 1 rfl).symm.trans g14
    have g18 : y6 1 = X 0 := (h6.enter 1 rfl).trans g15
    have g19 : y2 1 = X 0 := (h2.exit 1 rfl).trans g16
    have g20 : y6 2 = X 0 := (h6.vert 1 rfl).symm.trans g18
    have g21 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g19
    have g22 : y6 0 = X 0 := (h6.vert 2 rfl).symm.trans g20
    have g23 : y1 1 = X 0 := (h1.exit 1 rfl).trans g21
    have g24 : l7 0 = X 0 := (h6.exit 0 rfl).symm.trans g22
    have g25 : y1 0 = X 0 := (h1.vert 0 rfl).trans g23
    have g26 : y7 0 = X 0 := (h7.enter 0 rfl).trans g24
    have g27 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g25
    have g28 : l0 0 = X 0 := (h7.exit 0 rfl).symm.trans g26
    have g29 : y2 0 = X 0 := (h2.enter 0 rfl).trans g27
    have g30 : y0 0 = X 0 := (h0.enter 0 rfl).trans g28
    have g31 : y2 2 = X 0 := (h2.vert 2 rfl).trans g29
    have g32 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g30
    have g33 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g31
    have g34 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g32
    have g35 : y1 2 = X 0 := (h1.exit 2 rfl).trans g33
    have g36 : y7 1 = X 0 := (h7.exit 1 rfl).trans g34
    have g37 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g35
    have g38 : y7 2 = X 0 := (h7.vert 1 rfl).symm.trans g36
    have g39 : y0 2 = X 0 := (h0.exit 2 rfl).trans g37
    have g40 : l0 2 = X 0 := (h7.exit 2 rfl).symm.trans g38
    exact (e0.mpr ⟨all3 X y0 g30 g32 g39,(e1.mpr ⟨all3 X y1 g25 g23 g35,(e2.mpr ⟨all3 X y2 g29 g19 g31,(e3.mpr ⟨all3 X y3 g1 g14 g3,(e4.mpr ⟨all3 X y4 g4 g10 g8,(e5.mpr ⟨all3 X y5 g9 g13 g11,(e6.mpr ⟨all3 X y6 g22 g18 g20,(e7.mpr ⟨all3 X y7 g26 g36 g38,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : y6 0 = X 0 := (h6.pin 0 rfl)
    have g3 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h6.enter 0 rfl).symm.trans g2
    have g5 : y2 0 = X 0 := (h2.exit 0 rfl).trans g3
    have g6 : y5 0 = X 0 := (h5.exit 0 rfl).trans g4
    have g7 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g5
    have g8 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g6
    have g9 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g7
    have g10 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g8
    have g11 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g9
    have g12 : y4 1 = X 0 := (h4.exit 1 rfl).trans g10
    have g13 : y3 2 = X 0 := (h3.enter 2 rfl).trans g11
    have g14 : y4 0 = X 0 := (h4.vert 0 rfl).trans g12
    have g15 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g13
    have g16 : y4 2 = X 0 := (h4.vert 2 rfl).trans g14
    have g17 : y0 2 = X 0 := (h0.pin 2 rfl).trans g15
    have g18 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g16
    have g19 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g17
    have g20 : y5 2 = X 0 := (h5.enter 2 rfl).trans g18
    have g21 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g19
    have g22 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g20
    have g23 : y1 0 = X 0 := (h1.enter 0 rfl).trans g21
    have g24 : y6 2 = X 0 := (h6.enter 2 rfl).trans g22
    have g25 : y1 2 = X 0 := (h1.vert 2 rfl).trans g23
    have g26 : l7 2 = X 0 := (h6.exit 2 rfl).symm.trans g24
    have g27 : y1 1 = X 0 := (h1.vert 1 rfl).trans g25
    have g28 : y7 2 = X 0 := (h7.enter 2 rfl).trans g26
    have g29 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g27
    have g30 : y7 0 = X 0 := (h7.vert 2 rfl).symm.trans g28
    have g31 : y0 1 = X 0 := (h0.exit 1 rfl).trans g29
    have g32 : y7 1 = X 0 := (h7.vert 0 rfl).symm.trans g30
    have g33 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g31
    have g34 : l7 1 = X 0 := (h7.enter 1 rfl).symm.trans g32
    have g35 : y3 1 = X 0 := (h3.pin 1 rfl).trans g33
    have g36 : y6 1 = X 0 := (h6.pin 1 rfl).trans g33
    exact (e0.mpr ⟨all3 X y0 g19 g31 g17,(e1.mpr ⟨all3 X y1 g23 g27 g25,(e2.mpr ⟨all3 X y2 g5 g7 g9,(e3.mpr ⟨all3 X y3 g1 g35 g13,(e4.mpr ⟨all3 X y4 g14 g12 g16,(e5.mpr ⟨all3 X y5 g6 g8 g20,(e6.mpr ⟨all3 X y6 g2 g36 g24,(e7.mpr ⟨all3 X y7 g30 g32 g28,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3122 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,5,4⟩,⟨3,5,0,4⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨4,5,6,6⟩,⟨0,6,5,6⟩,⟨0,5,0,4⟩] := by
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
    have g2 : l4 0 = X 0 := (h3.exit 0 rfl).symm.trans g1
    have g3 : y3 2 = X 0 := (h3.vert 2 rfl).trans g1
    have g4 : y4 0 = X 0 := (h4.enter 0 rfl).trans g2
    have g5 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g3
    have g6 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g3
    have g7 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g4
    have g8 : y4 2 = X 0 := (h4.enter 2 rfl).trans g5
    have g9 : y5 0 = X 0 := (h5.enter 0 rfl).trans g7
    have g10 : y4 1 = X 0 := (h4.vert 1 rfl).trans g8
    have g11 : y5 2 = X 0 := (h5.vert 2 rfl).trans g9
    have g12 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g10
    have g13 : y5 1 = X 0 := (h5.vert 1 rfl).trans g11
    have g14 : y3 1 = X 0 := (h3.exit 1 rfl).trans g12
    have g15 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g13
    have g16 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h3.pin 1 rfl).symm.trans g14
    have g18 : y6 1 = X 0 := (h6.enter 1 rfl).trans g15
    have g19 : y2 1 = X 0 := (h2.exit 1 rfl).trans g16
    have g20 : y6 2 = X 0 := (h6.vert 1 rfl).symm.trans g18
    have g21 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g19
    have g22 : y6 0 = X 0 := (h6.vert 2 rfl).symm.trans g20
    have g23 : y1 1 = X 0 := (h1.exit 1 rfl).trans g21
    have g24 : l7 0 = X 0 := (h6.exit 0 rfl).symm.trans g22
    have g25 : y1 0 = X 0 := (h1.vert 0 rfl).trans g23
    have g26 : y7 0 = X 0 := (h7.enter 0 rfl).trans g24
    have g27 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g25
    have g28 : y7 2 = X 0 := (h7.vert 2 rfl).trans g26
    have g29 : y2 0 = X 0 := (h2.enter 0 rfl).trans g27
    have g30 : y7 1 = X 0 := (h7.vert 1 rfl).trans g28
    have g31 : y2 2 = X 0 := (h2.vert 2 rfl).trans g29
    have g32 : l8 1 = X 0 := (h7.exit 1 rfl).symm.trans g30
    have g33 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g31
    have g34 : y8 1 = X 0 := (h8.enter 1 rfl).trans g32
    have g35 : y1 2 = X 0 := (h1.exit 2 rfl).trans g33
    have g36 : l0 1 = X 0 := (h8.exit 1 rfl).symm.trans g34
    have g37 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g35
    have g38 : y0 1 = X 0 := (h0.enter 1 rfl).trans g36
    have g39 : y0 2 = X 0 := (h0.exit 2 rfl).trans g37
    have g40 : y0 0 = X 0 := (h0.vert 0 rfl).trans g38
    have g41 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g39
    have g42 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g40
    have g43 : y8 2 = X 0 := (h8.exit 2 rfl).trans g41
    have g44 : y8 0 = X 0 := (h8.exit 0 rfl).trans g42
    exact (e0.mpr ⟨all3 X y0 g40 g38 g39,(e1.mpr ⟨all3 X y1 g25 g23 g35,(e2.mpr ⟨all3 X y2 g29 g19 g31,(e3.mpr ⟨all3 X y3 g1 g14 g3,(e4.mpr ⟨all3 X y4 g4 g10 g8,(e5.mpr ⟨all3 X y5 g9 g13 g11,(e6.mpr ⟨all3 X y6 g22 g18 g20,(e7.mpr ⟨all3 X y7 g26 g30 g28,(e8.mpr ⟨all3 X y8 g44 g34 g43,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y3 0 = X 0 := (h3.pin 0 rfl)
    have g2 : y6 0 = X 0 := (h6.pin 0 rfl)
    have g3 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g1
    have g4 : l6 0 = X 0 := (h6.enter 0 rfl).symm.trans g2
    have g5 : y2 0 = X 0 := (h2.exit 0 rfl).trans g3
    have g6 : y5 0 = X 0 := (h5.exit 0 rfl).trans g4
    have g7 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g5
    have g8 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g6
    have g9 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g7
    have g10 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g8
    have g11 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g9
    have g12 : y4 1 = X 0 := (h4.exit 1 rfl).trans g10
    have g13 : y3 2 = X 0 := (h3.enter 2 rfl).trans g11
    have g14 : y4 0 = X 0 := (h4.vert 0 rfl).trans g12
    have g15 : X 2 = X 0 := (h3.pin 2 rfl).symm.trans g13
    have g16 : y4 2 = X 0 := (h4.vert 2 rfl).trans g14
    have g17 : y0 2 = X 0 := (h0.pin 2 rfl).trans g15
    have g18 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g16
    have g19 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g17
    have g20 : y5 2 = X 0 := (h5.enter 2 rfl).trans g18
    have g21 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g19
    have g22 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g20
    have g23 : y1 0 = X 0 := (h1.enter 0 rfl).trans g21
    have g24 : y6 2 = X 0 := (h6.enter 2 rfl).trans g22
    have g25 : y1 2 = X 0 := (h1.vert 2 rfl).trans g23
    have g26 : l7 2 = X 0 := (h6.exit 2 rfl).symm.trans g24
    have g27 : y1 1 = X 0 := (h1.vert 1 rfl).trans g25
    have g28 : y7 2 = X 0 := (h7.enter 2 rfl).trans g26
    have g29 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g27
    have g30 : l8 2 = X 0 := (h7.exit 2 rfl).symm.trans g28
    have g31 : y0 1 = X 0 := (h0.exit 1 rfl).trans g29
    have g32 : y8 2 = X 0 := (h8.enter 2 rfl).trans g30
    have g33 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g31
    have g34 : y8 1 = X 0 := (h8.vert 1 rfl).trans g32
    have g35 : y3 1 = X 0 := (h3.pin 1 rfl).trans g33
    have g36 : y6 1 = X 0 := (h6.pin 1 rfl).trans g33
    have g37 : y8 0 = X 0 := (h8.vert 0 rfl).trans g34
    have g38 : l7 1 = X 0 := (h6.exit 1 rfl).symm.trans g36
    have g39 : l8 0 = X 0 := (h8.enter 0 rfl).symm.trans g37
    have g40 : y7 1 = X 0 := (h7.enter 1 rfl).trans g38
    have g41 : y7 0 = X 0 := (h7.exit 0 rfl).trans g39
    exact (e0.mpr ⟨all3 X y0 g19 g31 g17,(e1.mpr ⟨all3 X y1 g23 g27 g25,(e2.mpr ⟨all3 X y2 g5 g7 g9,(e3.mpr ⟨all3 X y3 g1 g35 g13,(e4.mpr ⟨all3 X y4 g14 g12 g16,(e5.mpr ⟨all3 X y5 g6 g8 g20,(e6.mpr ⟨all3 X y6 g2 g36 g24,(e7.mpr ⟨all3 X y7 g41 g40 g28,(e8.mpr ⟨all3 X y8 g37 g34 g32,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3210 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨3,5,0,4⟩,⟨0,0,6,2⟩,⟨4,6,0,2⟩] := by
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
    have g2 : l5 0 = X 0 := (h4.exit 0 rfl).symm.trans g1
    have g3 : y4 2 = X 0 := (h4.vert 2 rfl).trans g1
    have g4 : y5 0 = X 0 := (h5.enter 0 rfl).trans g2
    have g5 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g3
    have g6 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g3
    have g7 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g4
    have g8 : y5 2 = X 0 := (h5.enter 2 rfl).trans g5
    have g9 : y6 0 = X 0 := (h6.enter 0 rfl).trans g7
    have g10 : y5 1 = X 0 := (h5.vert 1 rfl).trans g8
    have g11 : l0 0 = X 0 := (h6.exit 0 rfl).symm.trans g9
    have g12 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g10
    have g13 : y0 0 = X 0 := (h0.enter 0 rfl).trans g11
    have g14 : y4 1 = X 0 := (h4.exit 1 rfl).trans g12
    have g15 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g13
    have g16 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g14
    have g18 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g15
    have g19 : y3 1 = X 0 := (h3.exit 1 rfl).trans g16
    have g20 : y6 1 = X 0 := (h6.exit 1 rfl).trans g18
    have g21 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g19
    have g22 : y6 2 = X 0 := (h6.vert 1 rfl).symm.trans g20
    have g23 : y3 0 = X 0 := (h3.vert 2 rfl).symm.trans g21
    have g24 : l0 2 = X 0 := (h6.exit 2 rfl).symm.trans g22
    have g25 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g23
    have g26 : y0 2 = X 0 := (h0.enter 2 rfl).trans g24
    have g27 : y2 0 = X 0 := (h2.exit 0 rfl).trans g25
    have g28 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g26
    have g29 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g27
    have g30 : y1 2 = X 0 := (h1.enter 2 rfl).trans g28
    have g31 : y1 0 = X 0 := (h1.exit 0 rfl).trans g29
    have g32 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g30
    have g33 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g31
    have g34 : y2 2 = X 0 := (h2.enter 2 rfl).trans g32
    have g35 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g33
    have g36 : y2 1 = X 0 := (h2.vert 1 rfl).trans g34
    exact (e0.mpr ⟨all3 X y0 g13 g15 g26,(e1.mpr ⟨all3 X y1 g31 g33 g30,(e2.mpr ⟨all3 X y2 g27 g36 g34,(e3.mpr ⟨all3 X y3 g23 g19 g21,(e4.mpr ⟨all3 X y4 g1 g14 g3,(e5.mpr ⟨all3 X y5 g4 g10 g8,(e6.mpr ⟨all3 X y6 g9 g20 g22,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : y6 0 = X 0 := (h6.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g1
    have g4 : y6 2 = X 0 := (h6.vert 2 rfl).trans g2
    have g5 : y3 0 = X 0 := (h3.exit 0 rfl).trans g3
    have g6 : l6 2 = X 0 := (h6.enter 2 rfl).symm.trans g4
    have g7 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g5
    have g8 : y5 2 = X 0 := (h5.exit 2 rfl).trans g6
    have g9 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g7
    have g10 : y5 0 = X 0 := (h5.vert 2 rfl).symm.trans g8
    have g11 : y2 1 = X 0 := (h2.exit 1 rfl).trans g9
    have g12 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g10
    have g13 : y2 0 = X 0 := (h2.vert 0 rfl).trans g11
    have g14 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g12
    have g15 : y2 2 = X 0 := (h2.vert 2 rfl).trans g13
    have g16 : y6 1 = X 0 := (h6.enter 1 rfl).trans g14
    have g17 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g15
    have g18 : X 1 = X 0 := (h6.pin 1 rfl).symm.trans g16
    have g19 : y3 2 = X 0 := (h3.enter 2 rfl).trans g17
    have g20 : y0 1 = X 0 := (h0.pin 1 rfl).trans g18
    have g21 : y4 1 = X 0 := (h4.pin 1 rfl).trans g18
    have g22 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g19
    have g23 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g20
    have g24 : y4 2 = X 0 := (h4.enter 2 rfl).trans g22
    have g25 : y1 1 = X 0 := (h1.enter 1 rfl).trans g23
    have g26 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g24
    have g27 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g25
    have g28 : y0 2 = X 0 := (h0.pin 2 rfl).trans g26
    have g29 : y1 0 = X 0 := (h1.vert 2 rfl).symm.trans g27
    have g30 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g28
    have g31 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g29
    exact (e0.mpr ⟨all3 X y0 g30 g20 g28,(e1.mpr ⟨all3 X y1 g29 g25 g27,(e2.mpr ⟨all3 X y2 g13 g11 g15,(e3.mpr ⟨all3 X y3 g5 g7 g19,(e4.mpr ⟨all3 X y4 g1 g21 g24,(e5.mpr ⟨all3 X y5 g10 g12 g8,(e6.mpr ⟨all3 X y6 g2 g16 g4,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3211 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨3,5,0,4⟩,⟨0,0,6,2⟩,⟨4,6,5,6⟩,⟨0,5,0,4⟩] := by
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
    have g3 : y4 2 = X 0 := (h4.vert 2 rfl).trans g1
    have g4 : y5 0 = X 0 := (h5.enter 0 rfl).trans g2
    have g5 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g3
    have g6 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g3
    have g7 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g4
    have g8 : y5 2 = X 0 := (h5.enter 2 rfl).trans g5
    have g9 : y6 0 = X 0 := (h6.enter 0 rfl).trans g7
    have g10 : y5 1 = X 0 := (h5.vert 1 rfl).trans g8
    have g11 : y6 2 = X 0 := (h6.vert 2 rfl).trans g9
    have g12 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g10
    have g13 : y6 1 = X 0 := (h6.vert 1 rfl).trans g11
    have g14 : y4 1 = X 0 := (h4.exit 1 rfl).trans g12
    have g15 : l7 1 = X 0 := (h6.exit 1 rfl).symm.trans g13
    have g16 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g14
    have g18 : y7 1 = X 0 := (h7.enter 1 rfl).trans g15
    have g19 : y3 1 = X 0 := (h3.exit 1 rfl).trans g16
    have g20 : l0 1 = X 0 := (h7.exit 1 rfl).symm.trans g18
    have g21 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g19
    have g22 : y0 1 = X 0 := (h0.enter 1 rfl).trans g20
    have g23 : y3 0 = X 0 := (h3.vert 2 rfl).symm.trans g21
    have g24 : y0 0 = X 0 := (h0.vert 0 rfl).trans g22
    have g25 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g23
    have g26 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g24
    have g27 : y2 0 = X 0 := (h2.exit 0 rfl).trans g25
    have g28 : y7 0 = X 0 := (h7.exit 0 rfl).trans g26
    have g29 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g27
    have g30 : y7 2 = X 0 := (h7.vert 2 rfl).trans g28
    have g31 : y1 0 = X 0 := (h1.exit 0 rfl).trans g29
    have g32 : l0 2 = X 0 := (h7.exit 2 rfl).symm.trans g30
    have g33 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g31
    have g34 : y0 2 = X 0 := (h0.enter 2 rfl).trans g32
    have g35 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g33
    have g36 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g34
    have g37 : y2 1 = X 0 := (h2.enter 1 rfl).trans g35
    have g38 : y1 2 = X 0 := (h1.enter 2 rfl).trans g36
    have g39 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g37
    have g40 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g38
    exact (e0.mpr ⟨all3 X y0 g24 g22 g34,(e1.mpr ⟨all3 X y1 g31 g33 g38,(e2.mpr ⟨all3 X y2 g27 g37 g39,(e3.mpr ⟨all3 X y3 g23 g19 g21,(e4.mpr ⟨all3 X y4 g1 g14 g3,(e5.mpr ⟨all3 X y5 g4 g10 g8,(e6.mpr ⟨all3 X y6 g9 g13 g11,(e7.mpr ⟨all3 X y7 g28 g18 g30,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : y6 0 = X 0 := (h6.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g1
    have g4 : l7 0 = X 0 := (h6.exit 0 rfl).symm.trans g2
    have g5 : y3 0 = X 0 := (h3.exit 0 rfl).trans g3
    have g6 : y7 0 = X 0 := (h7.enter 0 rfl).trans g4
    have g7 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g5
    have g8 : y7 1 = X 0 := (h7.vert 0 rfl).symm.trans g6
    have g9 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g7
    have g10 : y7 2 = X 0 := (h7.vert 1 rfl).symm.trans g8
    have g11 : y2 1 = X 0 := (h2.exit 1 rfl).trans g9
    have g12 : l7 2 = X 0 := (h7.enter 2 rfl).symm.trans g10
    have g13 : y2 0 = X 0 := (h2.vert 0 rfl).trans g11
    have g14 : y6 2 = X 0 := (h6.exit 2 rfl).trans g12
    have g15 : y2 2 = X 0 := (h2.vert 2 rfl).trans g13
    have g16 : l6 2 = X 0 := (h6.enter 2 rfl).symm.trans g14
    have g17 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g15
    have g18 : y5 2 = X 0 := (h5.exit 2 rfl).trans g16
    have g19 : y3 2 = X 0 := (h3.enter 2 rfl).trans g17
    have g20 : y5 0 = X 0 := (h5.vert 2 rfl).symm.trans g18
    have g21 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g19
    have g22 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g20
    have g23 : y4 2 = X 0 := (h4.enter 2 rfl).trans g21
    have g24 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g22
    have g25 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g23
    have g26 : y6 1 = X 0 := (h6.enter 1 rfl).trans g24
    have g27 : y0 2 = X 0 := (h0.pin 2 rfl).trans g25
    have g28 : X 1 = X 0 := (h6.pin 1 rfl).symm.trans g26
    have g29 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g27
    have g30 : y0 1 = X 0 := (h0.pin 1 rfl).trans g28
    have g31 : y4 1 = X 0 := (h4.pin 1 rfl).trans g28
    have g32 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g29
    have g33 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g30
    have g34 : y1 0 = X 0 := (h1.enter 0 rfl).trans g32
    have g35 : y1 1 = X 0 := (h1.enter 1 rfl).trans g33
    have g36 : y1 2 = X 0 := (h1.vert 2 rfl).trans g34
    exact (e0.mpr ⟨all3 X y0 g29 g30 g27,(e1.mpr ⟨all3 X y1 g34 g35 g36,(e2.mpr ⟨all3 X y2 g13 g11 g15,(e3.mpr ⟨all3 X y3 g5 g7 g19,(e4.mpr ⟨all3 X y4 g1 g31 g23,(e5.mpr ⟨all3 X y5 g20 g22 g18,(e6.mpr ⟨all3 X y6 g2 g26 g14,(e7.mpr ⟨all3 X y7 g6 g8 g10,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3212 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨3,5,0,4⟩,⟨0,0,6,2⟩,⟨4,6,5,6⟩,⟨0,5,6,6⟩,⟨0,6,0,2⟩] := by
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
    have g3 : y4 2 = X 0 := (h4.vert 2 rfl).trans g1
    have g4 : y5 0 = X 0 := (h5.enter 0 rfl).trans g2
    have g5 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g3
    have g6 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g3
    have g7 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g4
    have g8 : y5 2 = X 0 := (h5.enter 2 rfl).trans g5
    have g9 : y6 0 = X 0 := (h6.enter 0 rfl).trans g7
    have g10 : y5 1 = X 0 := (h5.vert 1 rfl).trans g8
    have g11 : y6 2 = X 0 := (h6.vert 2 rfl).trans g9
    have g12 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g10
    have g13 : y6 1 = X 0 := (h6.vert 1 rfl).trans g11
    have g14 : y4 1 = X 0 := (h4.exit 1 rfl).trans g12
    have g15 : l7 1 = X 0 := (h6.exit 1 rfl).symm.trans g13
    have g16 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g14
    have g18 : y7 1 = X 0 := (h7.enter 1 rfl).trans g15
    have g19 : y3 1 = X 0 := (h3.exit 1 rfl).trans g16
    have g20 : y7 2 = X 0 := (h7.vert 1 rfl).symm.trans g18
    have g21 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g19
    have g22 : y7 0 = X 0 := (h7.vert 2 rfl).symm.trans g20
    have g23 : y3 0 = X 0 := (h3.vert 2 rfl).symm.trans g21
    have g24 : l8 0 = X 0 := (h7.exit 0 rfl).symm.trans g22
    have g25 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g23
    have g26 : y8 0 = X 0 := (h8.enter 0 rfl).trans g24
    have g27 : y2 0 = X 0 := (h2.exit 0 rfl).trans g25
    have g28 : l0 0 = X 0 := (h8.exit 0 rfl).symm.trans g26
    have g29 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g27
    have g30 : y0 0 = X 0 := (h0.enter 0 rfl).trans g28
    have g31 : y1 0 = X 0 := (h1.exit 0 rfl).trans g29
    have g32 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g30
    have g33 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g31
    have g34 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g32
    have g35 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g33
    have g36 : y8 1 = X 0 := (h8.exit 1 rfl).trans g34
    have g37 : y2 1 = X 0 := (h2.enter 1 rfl).trans g35
    have g38 : y8 2 = X 0 := (h8.vert 1 rfl).symm.trans g36
    have g39 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g37
    have g40 : l0 2 = X 0 := (h8.exit 2 rfl).symm.trans g38
    have g41 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g39
    have g42 : y0 2 = X 0 := (h0.enter 2 rfl).trans g40
    have g43 : y1 2 = X 0 := (h1.exit 2 rfl).trans g41
    have g44 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g42
    exact (e0.mpr ⟨all3 X y0 g30 g32 g42,(e1.mpr ⟨all3 X y1 g31 g33 g43,(e2.mpr ⟨all3 X y2 g27 g37 g39,(e3.mpr ⟨all3 X y3 g23 g19 g21,(e4.mpr ⟨all3 X y4 g1 g14 g3,(e5.mpr ⟨all3 X y5 g4 g10 g8,(e6.mpr ⟨all3 X y6 g9 g13 g11,(e7.mpr ⟨all3 X y7 g22 g18 g20,(e8.mpr ⟨all3 X y8 g26 g36 g38,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : y6 0 = X 0 := (h6.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g1
    have g4 : l7 0 = X 0 := (h6.exit 0 rfl).symm.trans g2
    have g5 : y3 0 = X 0 := (h3.exit 0 rfl).trans g3
    have g6 : y7 0 = X 0 := (h7.enter 0 rfl).trans g4
    have g7 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g5
    have g8 : y7 1 = X 0 := (h7.vert 0 rfl).symm.trans g6
    have g9 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g7
    have g10 : l8 1 = X 0 := (h7.exit 1 rfl).symm.trans g8
    have g11 : y2 1 = X 0 := (h2.exit 1 rfl).trans g9
    have g12 : y8 1 = X 0 := (h8.enter 1 rfl).trans g10
    have g13 : y2 0 = X 0 := (h2.vert 0 rfl).trans g11
    have g14 : y8 0 = X 0 := (h8.vert 0 rfl).trans g12
    have g15 : y2 2 = X 0 := (h2.vert 2 rfl).trans g13
    have g16 : y8 2 = X 0 := (h8.vert 2 rfl).trans g14
    have g17 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g15
    have g18 : l8 2 = X 0 := (h8.enter 2 rfl).symm.trans g16
    have g19 : y3 2 = X 0 := (h3.enter 2 rfl).trans g17
    have g20 : y7 2 = X 0 := (h7.exit 2 rfl).trans g18
    have g21 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g19
    have g22 : l7 2 = X 0 := (h7.enter 2 rfl).symm.trans g20
    have g23 : y4 2 = X 0 := (h4.enter 2 rfl).trans g21
    have g24 : y6 2 = X 0 := (h6.exit 2 rfl).trans g22
    have g25 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g23
    have g26 : l6 2 = X 0 := (h6.enter 2 rfl).symm.trans g24
    have g27 : y0 2 = X 0 := (h0.pin 2 rfl).trans g25
    have g28 : y5 2 = X 0 := (h5.exit 2 rfl).trans g26
    have g29 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g27
    have g30 : y5 0 = X 0 := (h5.vert 2 rfl).symm.trans g28
    have g31 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g29
    have g32 : y5 1 = X 0 := (h5.vert 0 rfl).symm.trans g30
    have g33 : y1 0 = X 0 := (h1.enter 0 rfl).trans g31
    have g34 : l6 1 = X 0 := (h5.exit 1 rfl).symm.trans g32
    have g35 : y1 2 = X 0 := (h1.vert 2 rfl).trans g33
    have g36 : y6 1 = X 0 := (h6.enter 1 rfl).trans g34
    have g37 : y1 1 = X 0 := (h1.vert 1 rfl).trans g35
    have g38 : X 1 = X 0 := (h6.pin 1 rfl).symm.trans g36
    have g39 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g37
    have g40 : y0 1 = X 0 := (h0.pin 1 rfl).trans g38
    have g41 : y4 1 = X 0 := (h4.pin 1 rfl).trans g38
    exact (e0.mpr ⟨all3 X y0 g29 g40 g27,(e1.mpr ⟨all3 X y1 g33 g37 g35,(e2.mpr ⟨all3 X y2 g13 g11 g15,(e3.mpr ⟨all3 X y3 g5 g7 g19,(e4.mpr ⟨all3 X y4 g1 g41 g23,(e5.mpr ⟨all3 X y5 g30 g32 g28,(e6.mpr ⟨all3 X y6 g2 g36 g24,(e7.mpr ⟨all3 X y7 g6 g8 g20,(e8.mpr ⟨all3 X y8 g14 g12 g16,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3220 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨3,5,0,4⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨4,5,0,4⟩] := by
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
    have g3 : y4 2 = X 0 := (h4.vert 2 rfl).trans g1
    have g4 : y5 0 = X 0 := (h5.enter 0 rfl).trans g2
    have g5 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g3
    have g6 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g3
    have g7 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g4
    have g8 : y5 2 = X 0 := (h5.enter 2 rfl).trans g5
    have g9 : y6 0 = X 0 := (h6.enter 0 rfl).trans g7
    have g10 : y5 1 = X 0 := (h5.vert 1 rfl).trans g8
    have g11 : y6 2 = X 0 := (h6.vert 2 rfl).trans g9
    have g12 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g10
    have g13 : y6 1 = X 0 := (h6.vert 1 rfl).trans g11
    have g14 : y4 1 = X 0 := (h4.exit 1 rfl).trans g12
    have g15 : l7 1 = X 0 := (h6.exit 1 rfl).symm.trans g13
    have g16 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g14
    have g18 : y7 1 = X 0 := (h7.enter 1 rfl).trans g15
    have g19 : y3 1 = X 0 := (h3.exit 1 rfl).trans g16
    have g20 : l0 1 = X 0 := (h7.exit 1 rfl).symm.trans g18
    have g21 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g19
    have g22 : y0 1 = X 0 := (h0.enter 1 rfl).trans g20
    have g23 : y3 0 = X 0 := (h3.vert 2 rfl).symm.trans g21
    have g24 : y0 0 = X 0 := (h0.vert 0 rfl).trans g22
    have g25 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g23
    have g26 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g24
    have g27 : y2 0 = X 0 := (h2.exit 0 rfl).trans g25
    have g28 : y7 0 = X 0 := (h7.exit 0 rfl).trans g26
    have g29 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g27
    have g30 : y7 2 = X 0 := (h7.vert 2 rfl).trans g28
    have g31 : y1 0 = X 0 := (h1.exit 0 rfl).trans g29
    have g32 : l0 2 = X 0 := (h7.exit 2 rfl).symm.trans g30
    have g33 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g31
    have g34 : y0 2 = X 0 := (h0.enter 2 rfl).trans g32
    have g35 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g33
    have g36 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g34
    have g37 : y2 1 = X 0 := (h2.enter 1 rfl).trans g35
    have g38 : y1 2 = X 0 := (h1.enter 2 rfl).trans g36
    have g39 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g37
    have g40 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g38
    exact (e0.mpr ⟨all3 X y0 g24 g22 g34,(e1.mpr ⟨all3 X y1 g31 g33 g38,(e2.mpr ⟨all3 X y2 g27 g37 g39,(e3.mpr ⟨all3 X y3 g23 g19 g21,(e4.mpr ⟨all3 X y4 g1 g14 g3,(e5.mpr ⟨all3 X y5 g4 g10 g8,(e6.mpr ⟨all3 X y6 g9 g13 g11,(e7.mpr ⟨all3 X y7 g28 g18 g30,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : y7 0 = X 0 := (h7.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g1
    have g4 : l7 0 = X 0 := (h7.enter 0 rfl).symm.trans g2
    have g5 : y3 0 = X 0 := (h3.exit 0 rfl).trans g3
    have g6 : y6 0 = X 0 := (h6.exit 0 rfl).trans g4
    have g7 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g5
    have g8 : y6 1 = X 0 := (h6.vert 0 rfl).symm.trans g6
    have g9 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g7
    have g10 : l6 1 = X 0 := (h6.enter 1 rfl).symm.trans g8
    have g11 : y2 1 = X 0 := (h2.exit 1 rfl).trans g9
    have g12 : y5 1 = X 0 := (h5.exit 1 rfl).trans g10
    have g13 : y2 0 = X 0 := (h2.vert 0 rfl).trans g11
    have g14 : y5 0 = X 0 := (h5.vert 0 rfl).trans g12
    have g15 : y2 2 = X 0 := (h2.vert 2 rfl).trans g13
    have g16 : y5 2 = X 0 := (h5.vert 2 rfl).trans g14
    have g17 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g15
    have g18 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g16
    have g19 : y3 2 = X 0 := (h3.enter 2 rfl).trans g17
    have g20 : y6 2 = X 0 := (h6.enter 2 rfl).trans g18
    have g21 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g19
    have g22 : l7 2 = X 0 := (h6.exit 2 rfl).symm.trans g20
    have g23 : y4 2 = X 0 := (h4.enter 2 rfl).trans g21
    have g24 : y7 2 = X 0 := (h7.enter 2 rfl).trans g22
    have g25 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g23
    have g26 : y7 1 = X 0 := (h7.vert 1 rfl).trans g24
    have g27 : y0 2 = X 0 := (h0.pin 2 rfl).trans g25
    have g28 : X 1 = X 0 := (h7.pin 1 rfl).symm.trans g26
    have g29 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g27
    have g30 : y0 1 = X 0 := (h0.pin 1 rfl).trans g28
    have g31 : y4 1 = X 0 := (h4.pin 1 rfl).trans g28
    have g32 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g29
    have g33 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g30
    have g34 : y1 0 = X 0 := (h1.enter 0 rfl).trans g32
    have g35 : y1 1 = X 0 := (h1.enter 1 rfl).trans g33
    have g36 : y1 2 = X 0 := (h1.vert 2 rfl).trans g34
    exact (e0.mpr ⟨all3 X y0 g29 g30 g27,(e1.mpr ⟨all3 X y1 g34 g35 g36,(e2.mpr ⟨all3 X y2 g13 g11 g15,(e3.mpr ⟨all3 X y3 g5 g7 g19,(e4.mpr ⟨all3 X y4 g1 g31 g23,(e5.mpr ⟨all3 X y5 g14 g12 g16,(e6.mpr ⟨all3 X y6 g6 g8 g20,(e7.mpr ⟨all3 X y7 g2 g26 g24,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3221 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨3,5,0,4⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨4,5,6,6⟩,⟨0,6,0,2⟩] := by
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
    have g3 : y4 2 = X 0 := (h4.vert 2 rfl).trans g1
    have g4 : y5 0 = X 0 := (h5.enter 0 rfl).trans g2
    have g5 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g3
    have g6 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g3
    have g7 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g4
    have g8 : y5 2 = X 0 := (h5.enter 2 rfl).trans g5
    have g9 : y6 0 = X 0 := (h6.enter 0 rfl).trans g7
    have g10 : y5 1 = X 0 := (h5.vert 1 rfl).trans g8
    have g11 : y6 2 = X 0 := (h6.vert 2 rfl).trans g9
    have g12 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g10
    have g13 : y6 1 = X 0 := (h6.vert 1 rfl).trans g11
    have g14 : y4 1 = X 0 := (h4.exit 1 rfl).trans g12
    have g15 : l7 1 = X 0 := (h6.exit 1 rfl).symm.trans g13
    have g16 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g14
    have g18 : y7 1 = X 0 := (h7.enter 1 rfl).trans g15
    have g19 : y3 1 = X 0 := (h3.exit 1 rfl).trans g16
    have g20 : y7 2 = X 0 := (h7.vert 1 rfl).symm.trans g18
    have g21 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g19
    have g22 : y7 0 = X 0 := (h7.vert 2 rfl).symm.trans g20
    have g23 : y3 0 = X 0 := (h3.vert 2 rfl).symm.trans g21
    have g24 : l8 0 = X 0 := (h7.exit 0 rfl).symm.trans g22
    have g25 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g23
    have g26 : y8 0 = X 0 := (h8.enter 0 rfl).trans g24
    have g27 : y2 0 = X 0 := (h2.exit 0 rfl).trans g25
    have g28 : l0 0 = X 0 := (h8.exit 0 rfl).symm.trans g26
    have g29 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g27
    have g30 : y0 0 = X 0 := (h0.enter 0 rfl).trans g28
    have g31 : y1 0 = X 0 := (h1.exit 0 rfl).trans g29
    have g32 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g30
    have g33 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g31
    have g34 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g32
    have g35 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g33
    have g36 : y8 1 = X 0 := (h8.exit 1 rfl).trans g34
    have g37 : y2 1 = X 0 := (h2.enter 1 rfl).trans g35
    have g38 : y8 2 = X 0 := (h8.vert 1 rfl).symm.trans g36
    have g39 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g37
    have g40 : l0 2 = X 0 := (h8.exit 2 rfl).symm.trans g38
    have g41 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g39
    have g42 : y0 2 = X 0 := (h0.enter 2 rfl).trans g40
    have g43 : y1 2 = X 0 := (h1.exit 2 rfl).trans g41
    have g44 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g42
    exact (e0.mpr ⟨all3 X y0 g30 g32 g42,(e1.mpr ⟨all3 X y1 g31 g33 g43,(e2.mpr ⟨all3 X y2 g27 g37 g39,(e3.mpr ⟨all3 X y3 g23 g19 g21,(e4.mpr ⟨all3 X y4 g1 g14 g3,(e5.mpr ⟨all3 X y5 g4 g10 g8,(e6.mpr ⟨all3 X y6 g9 g13 g11,(e7.mpr ⟨all3 X y7 g22 g18 g20,(e8.mpr ⟨all3 X y8 g26 g36 g38,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : y7 0 = X 0 := (h7.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g1
    have g4 : l7 0 = X 0 := (h7.enter 0 rfl).symm.trans g2
    have g5 : y3 0 = X 0 := (h3.exit 0 rfl).trans g3
    have g6 : y6 0 = X 0 := (h6.exit 0 rfl).trans g4
    have g7 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g5
    have g8 : y6 1 = X 0 := (h6.vert 0 rfl).symm.trans g6
    have g9 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g7
    have g10 : l6 1 = X 0 := (h6.enter 1 rfl).symm.trans g8
    have g11 : y2 1 = X 0 := (h2.exit 1 rfl).trans g9
    have g12 : y5 1 = X 0 := (h5.exit 1 rfl).trans g10
    have g13 : y2 0 = X 0 := (h2.vert 0 rfl).trans g11
    have g14 : y5 0 = X 0 := (h5.vert 0 rfl).trans g12
    have g15 : y2 2 = X 0 := (h2.vert 2 rfl).trans g13
    have g16 : y5 2 = X 0 := (h5.vert 2 rfl).trans g14
    have g17 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g15
    have g18 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g16
    have g19 : y3 2 = X 0 := (h3.enter 2 rfl).trans g17
    have g20 : y6 2 = X 0 := (h6.enter 2 rfl).trans g18
    have g21 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g19
    have g22 : l7 2 = X 0 := (h6.exit 2 rfl).symm.trans g20
    have g23 : y4 2 = X 0 := (h4.enter 2 rfl).trans g21
    have g24 : y7 2 = X 0 := (h7.enter 2 rfl).trans g22
    have g25 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g23
    have g26 : l8 2 = X 0 := (h7.exit 2 rfl).symm.trans g24
    have g27 : y0 2 = X 0 := (h0.pin 2 rfl).trans g25
    have g28 : y8 2 = X 0 := (h8.enter 2 rfl).trans g26
    have g29 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g27
    have g30 : y8 0 = X 0 := (h8.vert 2 rfl).symm.trans g28
    have g31 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g29
    have g32 : y8 1 = X 0 := (h8.vert 0 rfl).symm.trans g30
    have g33 : y1 0 = X 0 := (h1.enter 0 rfl).trans g31
    have g34 : l8 1 = X 0 := (h8.enter 1 rfl).symm.trans g32
    have g35 : y1 2 = X 0 := (h1.vert 2 rfl).trans g33
    have g36 : y7 1 = X 0 := (h7.exit 1 rfl).trans g34
    have g37 : y1 1 = X 0 := (h1.vert 1 rfl).trans g35
    have g38 : X 1 = X 0 := (h7.pin 1 rfl).symm.trans g36
    have g39 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g37
    have g40 : y0 1 = X 0 := (h0.pin 1 rfl).trans g38
    have g41 : y4 1 = X 0 := (h4.pin 1 rfl).trans g38
    exact (e0.mpr ⟨all3 X y0 g29 g40 g27,(e1.mpr ⟨all3 X y1 g33 g37 g35,(e2.mpr ⟨all3 X y2 g13 g11 g15,(e3.mpr ⟨all3 X y3 g5 g7 g19,(e4.mpr ⟨all3 X y4 g1 g41 g23,(e5.mpr ⟨all3 X y5 g14 g12 g16,(e6.mpr ⟨all3 X y6 g6 g8 g20,(e7.mpr ⟨all3 X y7 g2 g36 g24,(e8.mpr ⟨all3 X y8 g30 g32 g28,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

theorem prog3222 : Fixed 3 [⟨1,0,3,1⟩,⟨2,3,0,1⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨3,5,0,4⟩,⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨4,5,6,6⟩,⟨0,6,5,6⟩,⟨0,5,0,4⟩] := by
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
    have g3 : y4 2 = X 0 := (h4.vert 2 rfl).trans g1
    have g4 : y5 0 = X 0 := (h5.enter 0 rfl).trans g2
    have g5 : l5 2 = X 0 := (h4.exit 2 rfl).symm.trans g3
    have g6 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g3
    have g7 : l6 0 = X 0 := (h5.exit 0 rfl).symm.trans g4
    have g8 : y5 2 = X 0 := (h5.enter 2 rfl).trans g5
    have g9 : y6 0 = X 0 := (h6.enter 0 rfl).trans g7
    have g10 : y5 1 = X 0 := (h5.vert 1 rfl).trans g8
    have g11 : y6 2 = X 0 := (h6.vert 2 rfl).trans g9
    have g12 : l5 1 = X 0 := (h5.enter 1 rfl).symm.trans g10
    have g13 : y6 1 = X 0 := (h6.vert 1 rfl).trans g11
    have g14 : y4 1 = X 0 := (h4.exit 1 rfl).trans g12
    have g15 : l7 1 = X 0 := (h6.exit 1 rfl).symm.trans g13
    have g16 : l4 1 = X 0 := (h4.enter 1 rfl).symm.trans g14
    have g17 : X 1 = X 0 := (h4.pin 1 rfl).symm.trans g14
    have g18 : y7 1 = X 0 := (h7.enter 1 rfl).trans g15
    have g19 : y3 1 = X 0 := (h3.exit 1 rfl).trans g16
    have g20 : y7 2 = X 0 := (h7.vert 1 rfl).symm.trans g18
    have g21 : y3 2 = X 0 := (h3.vert 1 rfl).symm.trans g19
    have g22 : y7 0 = X 0 := (h7.vert 2 rfl).symm.trans g20
    have g23 : y3 0 = X 0 := (h3.vert 2 rfl).symm.trans g21
    have g24 : l8 0 = X 0 := (h7.exit 0 rfl).symm.trans g22
    have g25 : l3 0 = X 0 := (h3.enter 0 rfl).symm.trans g23
    have g26 : y8 0 = X 0 := (h8.enter 0 rfl).trans g24
    have g27 : y2 0 = X 0 := (h2.exit 0 rfl).trans g25
    have g28 : y8 2 = X 0 := (h8.vert 2 rfl).trans g26
    have g29 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g27
    have g30 : y8 1 = X 0 := (h8.vert 1 rfl).trans g28
    have g31 : y1 0 = X 0 := (h1.exit 0 rfl).trans g29
    have g32 : l9 1 = X 0 := (h8.exit 1 rfl).symm.trans g30
    have g33 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g31
    have g34 : y9 1 = X 0 := (h9.enter 1 rfl).trans g32
    have g35 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g33
    have g36 : l0 1 = X 0 := (h9.exit 1 rfl).symm.trans g34
    have g37 : y2 1 = X 0 := (h2.enter 1 rfl).trans g35
    have g38 : y0 1 = X 0 := (h0.enter 1 rfl).trans g36
    have g39 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g37
    have g40 : y0 0 = X 0 := (h0.vert 0 rfl).trans g38
    have g41 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g39
    have g42 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g40
    have g43 : y1 2 = X 0 := (h1.exit 2 rfl).trans g41
    have g44 : y9 0 = X 0 := (h9.exit 0 rfl).trans g42
    have g45 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g43
    have g46 : y9 2 = X 0 := (h9.vert 2 rfl).trans g44
    have g47 : y0 2 = X 0 := (h0.exit 2 rfl).trans g45
    have g48 : l0 2 = X 0 := (h9.exit 2 rfl).symm.trans g46
    exact (e0.mpr ⟨all3 X y0 g40 g38 g47,(e1.mpr ⟨all3 X y1 g31 g33 g43,(e2.mpr ⟨all3 X y2 g27 g37 g39,(e3.mpr ⟨all3 X y3 g23 g19 g21,(e4.mpr ⟨all3 X y4 g1 g14 g3,(e5.mpr ⟨all3 X y5 g4 g10 g8,(e6.mpr ⟨all3 X y6 g9 g13 g11,(e7.mpr ⟨all3 X y7 g22 g18 g20,(e8.mpr ⟨all3 X y8 g26 g30 g28,(e9.mpr ⟨all3 X y9 g44 g34 g46,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · have g1 : y4 0 = X 0 := (h4.pin 0 rfl)
    have g2 : y7 0 = X 0 := (h7.pin 0 rfl)
    have g3 : l4 0 = X 0 := (h4.enter 0 rfl).symm.trans g1
    have g4 : l7 0 = X 0 := (h7.enter 0 rfl).symm.trans g2
    have g5 : y3 0 = X 0 := (h3.exit 0 rfl).trans g3
    have g6 : y6 0 = X 0 := (h6.exit 0 rfl).trans g4
    have g7 : y3 1 = X 0 := (h3.vert 0 rfl).symm.trans g5
    have g8 : y6 1 = X 0 := (h6.vert 0 rfl).symm.trans g6
    have g9 : l3 1 = X 0 := (h3.enter 1 rfl).symm.trans g7
    have g10 : l6 1 = X 0 := (h6.enter 1 rfl).symm.trans g8
    have g11 : y2 1 = X 0 := (h2.exit 1 rfl).trans g9
    have g12 : y5 1 = X 0 := (h5.exit 1 rfl).trans g10
    have g13 : y2 0 = X 0 := (h2.vert 0 rfl).trans g11
    have g14 : y5 0 = X 0 := (h5.vert 0 rfl).trans g12
    have g15 : y2 2 = X 0 := (h2.vert 2 rfl).trans g13
    have g16 : y5 2 = X 0 := (h5.vert 2 rfl).trans g14
    have g17 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g15
    have g18 : l6 2 = X 0 := (h5.exit 2 rfl).symm.trans g16
    have g19 : y3 2 = X 0 := (h3.enter 2 rfl).trans g17
    have g20 : y6 2 = X 0 := (h6.enter 2 rfl).trans g18
    have g21 : l4 2 = X 0 := (h3.exit 2 rfl).symm.trans g19
    have g22 : l7 2 = X 0 := (h6.exit 2 rfl).symm.trans g20
    have g23 : y4 2 = X 0 := (h4.enter 2 rfl).trans g21
    have g24 : y7 2 = X 0 := (h7.enter 2 rfl).trans g22
    have g25 : X 2 = X 0 := (h4.pin 2 rfl).symm.trans g23
    have g26 : l8 2 = X 0 := (h7.exit 2 rfl).symm.trans g24
    have g27 : y0 2 = X 0 := (h0.pin 2 rfl).trans g25
    have g28 : y8 2 = X 0 := (h8.enter 2 rfl).trans g26
    have g29 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g27
    have g30 : l9 2 = X 0 := (h8.exit 2 rfl).symm.trans g28
    have g31 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g29
    have g32 : y9 2 = X 0 := (h9.enter 2 rfl).trans g30
    have g33 : y1 0 = X 0 := (h1.enter 0 rfl).trans g31
    have g34 : y9 1 = X 0 := (h9.vert 1 rfl).trans g32
    have g35 : y1 2 = X 0 := (h1.vert 2 rfl).trans g33
    have g36 : y9 0 = X 0 := (h9.vert 0 rfl).trans g34
    have g37 : y1 1 = X 0 := (h1.vert 1 rfl).trans g35
    have g38 : l9 0 = X 0 := (h9.enter 0 rfl).symm.trans g36
    have g39 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g37
    have g40 : y8 0 = X 0 := (h8.exit 0 rfl).trans g38
    have g41 : y0 1 = X 0 := (h0.exit 1 rfl).trans g39
    have g42 : y8 1 = X 0 := (h8.vert 0 rfl).symm.trans g40
    have g43 : X 1 = X 0 := (h0.pin 1 rfl).symm.trans g41
    have g44 : l8 1 = X 0 := (h8.enter 1 rfl).symm.trans g42
    have g45 : y4 1 = X 0 := (h4.pin 1 rfl).trans g43
    have g46 : y7 1 = X 0 := (h7.pin 1 rfl).trans g43
    exact (e0.mpr ⟨all3 X y0 g29 g41 g27,(e1.mpr ⟨all3 X y1 g33 g37 g35,(e2.mpr ⟨all3 X y2 g13 g11 g15,(e3.mpr ⟨all3 X y3 g5 g7 g19,(e4.mpr ⟨all3 X y4 g1 g45 g23,(e5.mpr ⟨all3 X y5 g14 g12 g16,(e6.mpr ⟨all3 X y6 g6 g8 g20,(e7.mpr ⟨all3 X y7 g2 g46 g24,(e8.mpr ⟨all3 X y8 g40 g42 g28,(e9.mpr ⟨all3 X y9 g36 g34 g32,hp⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
end HamDecomp.Strip

end
