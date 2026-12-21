import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Foundation

section

namespace HamDecomp.Strip

theorem stretcher3_0 : Pump 3 ⟨0,0,5,4⟩ := by
  refine ⟨[],[⟨0,5,6,6⟩,⟨0,6,5,6⟩],by decide +kernel,rfl,?_⟩
  change Refines 3 [⟨0,0,5,4⟩,⟨0,5,6,6⟩,⟨0,6,5,6⟩] [⟨0,0,5,4⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y0 1,y0 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((((((h0.exit 1 rfl).trans (h1.enter 1 rfl).symm).trans (h1.vert 1 rfl)).trans (h1.vert 2 rfl)).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.vert 2 rfl).symm).trans (h2.vert 1 rfl).symm).trans (h2.exit 1 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.vert 2 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g4 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g5 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g1
      have g6 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g7 : y1 1 = X 0 := (h1.enter 1 rfl).trans g5
      have g8 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g7
      have g9 : y1 0 = X 0 := (h1.vert 2 rfl).symm.trans g8
      have g10 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g9
      have g11 : y2 0 = X 0 := (h2.enter 0 rfl).trans g10
      have g12 : y2 2 = X 0 := (h2.vert 2 rfl).trans g11
      have g13 : y2 1 = X 0 := (h2.vert 1 rfl).trans g12
      have g14 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g13
      exact (e0.mpr ⟨all3 X y0 g0 g1 g2,(e1.mpr ⟨all3 X y1 g9 g7 g8,(e2.mpr ⟨all3 X y2 g11 g13 g12,hp⟩)⟩)⟩)
  · refine contract ![y2 0,y2 0,y2 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => (h2.exit 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 2 rfl)
    · intro i; fin_cases i
      · exact fun _ => rfl
      · exact fun _ => ((((((((((((h2.vert 0 rfl).trans (h2.enter 1 rfl)).trans (h1.exit 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.enter 0 rfl)).trans (h0.exit 0 rfl).symm).trans (h0.vert 0 rfl)).trans (h0.vert 1 rfl)).trans (h0.exit 2 rfl)).trans (h1.enter 2 rfl).symm).trans (h1.exit 2 rfl)).trans (h2.enter 2 rfl).symm)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 0 = X 0 := hA 0
      have g1 : y2 2 = X 0 := hA 2
      have g2 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g0
      have g3 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g0
      have g4 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g1
      have g5 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g1
      have g6 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g3
      have g7 : y1 2 = X 0 := (h1.exit 2 rfl).trans g4
      have g8 : y1 1 = X 0 := (h1.exit 1 rfl).trans g6
      have g9 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g7
      have g10 : y1 0 = X 0 := (h1.vert 0 rfl).trans g8
      have g11 : y0 2 = X 0 := (h0.exit 2 rfl).trans g9
      have g12 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g10
      have g13 : y0 1 = X 0 := (h0.vert 1 rfl).trans g11
      have g14 : y0 0 = X 0 := (h0.exit 0 rfl).trans g12
      exact (e0.mpr ⟨all3 X y0 g14 g13 g11,(e1.mpr ⟨all3 X y1 g10 g8 g7,(e2.mpr ⟨all3 X y2 g0 g3 g1,hp⟩)⟩)⟩)

theorem stretcher3_1 : Pump 3 ⟨0,0,6,2⟩ := by
  refine ⟨[],[⟨0,6,5,6⟩,⟨0,5,6,6⟩],by decide +kernel,rfl,?_⟩
  change Refines 3 [⟨0,0,6,2⟩,⟨0,6,5,6⟩,⟨0,5,6,6⟩] [⟨0,0,6,2⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y0 1,y0 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
    · intro i; fin_cases i
      · exact fun _ => (((((((((h0.exit 0 rfl).trans (h1.enter 0 rfl).symm).trans (h1.vert 2 rfl).symm).trans (h1.vert 1 rfl).symm).trans (h1.exit 1 rfl)).trans (h2.enter 1 rfl).symm).trans (h2.vert 1 rfl)).trans (h2.vert 2 rfl)).trans (h2.exit 0 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.vert 1 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g4 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g0
      have g5 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g6 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g7 : y1 0 = X 0 := (h1.enter 0 rfl).trans g4
      have g8 : y1 2 = X 0 := (h1.vert 2 rfl).trans g7
      have g9 : y1 1 = X 0 := (h1.vert 1 rfl).trans g8
      have g10 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g9
      have g11 : y2 1 = X 0 := (h2.enter 1 rfl).trans g10
      have g12 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g11
      have g13 : y2 0 = X 0 := (h2.vert 2 rfl).symm.trans g12
      have g14 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g13
      exact (e0.mpr ⟨all3 X y0 g0 g1 g2,(e1.mpr ⟨all3 X y1 g7 g9 g8,(e2.mpr ⟨all3 X y2 g13 g11 g12,hp⟩)⟩)⟩)
  · refine contract ![y2 1,y2 1,y2 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 1 rfl)
      · exact fun _ => (h2.exit 2 rfl)
    · intro i; fin_cases i
      · exact fun _ => rfl
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => ((((((((((((h2.enter 2 rfl).trans (h1.exit 2 rfl).symm).trans (h1.enter 2 rfl)).trans (h0.exit 2 rfl).symm).trans (h0.vert 2 rfl)).trans (h0.vert 0 rfl)).trans (h0.exit 1 rfl)).trans (h1.enter 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.vert 0 rfl))
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 1 = X 0 := hA 0
      have g1 : y2 2 = X 0 := hA 2
      have g2 : y2 0 = X 0 := (h2.vert 0 rfl).trans g0
      have g3 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g0
      have g4 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g1
      have g5 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g1
      have g6 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g2
      have g7 : y1 2 = X 0 := (h1.exit 2 rfl).trans g4
      have g8 : y1 0 = X 0 := (h1.exit 0 rfl).trans g6
      have g9 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g7
      have g10 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g8
      have g11 : y0 2 = X 0 := (h0.exit 2 rfl).trans g9
      have g12 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g10
      have g13 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g11
      have g14 : y0 1 = X 0 := (h0.exit 1 rfl).trans g12
      exact (e0.mpr ⟨all3 X y0 g13 g14 g11,(e1.mpr ⟨all3 X y1 g8 g10 g7,(e2.mpr ⟨all3 X y2 g2 g0 g1,hp⟩)⟩)⟩)

theorem stretcher3_2 : Pump 3 ⟨0,5,0,4⟩ := by
  refine ⟨[⟨0,5,6,6⟩,⟨0,6,5,6⟩],[],by decide +kernel,rfl,?_⟩
  change Refines 3 [⟨0,5,6,6⟩,⟨0,6,5,6⟩,⟨0,5,0,4⟩] [⟨0,5,0,4⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y2 0,y0 1,y2 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => (h2.exit 0 rfl)
      · exact fun _ => (((((((((h0.vert 1 rfl).trans (h0.vert 2 rfl)).trans (h0.exit 0 rfl)).trans (h1.enter 0 rfl).symm).trans (h1.vert 2 rfl).symm).trans (h1.vert 1 rfl).symm).trans (h1.exit 1 rfl)).trans (h2.enter 1 rfl).symm).trans (h2.exit 1 rfl))
      · exact fun _ => (h2.exit 2 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.vert 2 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y2 2 = X 0 := hA 2
      have g3 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g0
      have g4 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g5 : y0 2 = X 0 := (h0.vert 1 rfl).symm.trans g1
      have g6 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g2
      have g7 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g5
      have g8 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g7
      have g9 : y1 0 = X 0 := (h1.enter 0 rfl).trans g8
      have g10 : y1 2 = X 0 := (h1.vert 2 rfl).trans g9
      have g11 : y1 1 = X 0 := (h1.vert 1 rfl).trans g10
      have g12 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g11
      have g13 : y2 1 = X 0 := (h2.enter 1 rfl).trans g12
      have g14 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g13
      exact (e0.mpr ⟨all3 X y0 g7 g1 g5,(e1.mpr ⟨all3 X y1 g9 g11 g10,(e2.mpr ⟨all3 X y2 g0 g13 g2,hp⟩)⟩)⟩)
  · refine contract ![y0 0,y0 0,y0 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 2 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => rfl
      · exact fun _ => ((((((((((((h0.vert 0 rfl).trans (h0.exit 1 rfl)).trans (h1.enter 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.vert 0 rfl)).trans (h2.vert 1 rfl)).trans (h2.enter 2 rfl)).trans (h1.exit 2 rfl).symm).trans (h1.enter 2 rfl)).trans (h0.exit 2 rfl).symm)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y0 2 = X 0 := hA 2
      have g2 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g3 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g0
      have g4 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g1
      have g5 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g1
      have g6 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g3
      have g7 : y1 2 = X 0 := (h1.enter 2 rfl).trans g5
      have g8 : y1 1 = X 0 := (h1.enter 1 rfl).trans g6
      have g9 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g7
      have g10 : y1 0 = X 0 := (h1.vert 0 rfl).trans g8
      have g11 : y2 2 = X 0 := (h2.enter 2 rfl).trans g9
      have g12 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g10
      have g13 : y2 1 = X 0 := (h2.vert 1 rfl).trans g11
      have g14 : y2 0 = X 0 := (h2.enter 0 rfl).trans g12
      exact (e0.mpr ⟨all3 X y0 g0 g3 g1,(e1.mpr ⟨all3 X y1 g10 g8 g7,(e2.mpr ⟨all3 X y2 g14 g13 g11,hp⟩)⟩)⟩)

theorem stretcher3_3 : Pump 3 ⟨0,5,6,6⟩ := by
  refine ⟨[],[⟨0,6,5,6⟩,⟨0,5,6,6⟩],by decide +kernel,rfl,?_⟩
  change Refines 3 [⟨0,5,6,6⟩,⟨0,6,5,6⟩,⟨0,5,6,6⟩] [⟨0,5,6,6⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y2 0,y0 1,y0 1] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => (h2.exit 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => rfl
      · exact fun _ => ((((((((((h0.vert 1 rfl).trans (h0.vert 2 rfl)).trans (h0.exit 0 rfl)).trans (h1.enter 0 rfl).symm).trans (h1.vert 2 rfl).symm).trans (h1.vert 1 rfl).symm).trans (h1.exit 1 rfl)).trans (h2.enter 1 rfl).symm).trans (h2.vert 1 rfl)).trans (h2.vert 2 rfl))
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g0
      have g3 : y2 2 = X 0 := (h2.vert 2 rfl).trans g0
      have g4 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g5 : y0 2 = X 0 := (h0.vert 1 rfl).symm.trans g1
      have g6 : y2 1 = X 0 := (h2.vert 1 rfl).trans g3
      have g7 : y0 0 = X 0 := (h0.vert 2 rfl).symm.trans g5
      have g8 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g6
      have g9 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g7
      have g10 : y1 1 = X 0 := (h1.exit 1 rfl).trans g8
      have g11 : y1 0 = X 0 := (h1.enter 0 rfl).trans g9
      have g12 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g10
      exact (e0.mpr ⟨all3 X y0 g7 g1 g5,(e1.mpr ⟨all3 X y1 g11 g10 g12,(e2.mpr ⟨all3 X y2 g0 g6 g3,hp⟩)⟩)⟩)
  · refine contract ![y0 0,y2 1,y0 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 2 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 1 rfl)
      · exact fun _ => (((((h0.exit 2 rfl).trans (h1.enter 2 rfl).symm).trans (h1.exit 2 rfl)).trans (h2.enter 2 rfl).symm).trans (h2.exit 2 rfl))
    · intro i; fin_cases i
      · exact fun _ => (((((((h0.vert 0 rfl).trans (h0.exit 1 rfl)).trans (h1.enter 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.vert 0 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y2 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g4 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g0
      have g5 : y2 0 = X 0 := (h2.vert 0 rfl).trans g1
      have g6 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g1
      have g7 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g8 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g2
      have g9 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g4
      have g10 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g5
      have g11 : y1 2 = X 0 := (h1.enter 2 rfl).trans g8
      have g12 : y1 1 = X 0 := (h1.enter 1 rfl).trans g9
      have g13 : y1 0 = X 0 := (h1.exit 0 rfl).trans g10
      have g14 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g11
      have g15 : y2 2 = X 0 := (h2.enter 2 rfl).trans g14
      have g16 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g15
      exact (e0.mpr ⟨all3 X y0 g0 g4 g2,(e1.mpr ⟨all3 X y1 g13 g12 g11,(e2.mpr ⟨all3 X y2 g5 g1 g15,hp⟩)⟩)⟩)

theorem stretcher3_4 : Pump 3 ⟨0,6,0,2⟩ := by
  refine ⟨[⟨0,6,5,6⟩,⟨0,5,6,6⟩],[],by decide +kernel,rfl,?_⟩
  change Refines 3 [⟨0,6,5,6⟩,⟨0,5,6,6⟩,⟨0,6,0,2⟩] [⟨0,6,0,2⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y2 1,y2 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => (((((((((h0.vert 2 rfl).symm.trans (h0.vert 1 rfl).symm).trans (h0.exit 1 rfl)).trans (h1.enter 1 rfl).symm).trans (h1.vert 1 rfl)).trans (h1.vert 2 rfl)).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.exit 0 rfl))
      · exact fun _ => (h2.exit 1 rfl)
      · exact fun _ => (h2.exit 2 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.vert 1 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y2 1 = X 0 := hA 1
      have g2 : y2 2 = X 0 := hA 2
      have g3 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g4 : y0 2 = X 0 := (h0.vert 2 rfl).trans g0
      have g5 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g1
      have g6 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g2
      have g7 : y0 1 = X 0 := (h0.vert 1 rfl).trans g4
      have g8 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g7
      have g9 : y1 1 = X 0 := (h1.enter 1 rfl).trans g8
      have g10 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g9
      have g11 : y1 0 = X 0 := (h1.vert 2 rfl).symm.trans g10
      have g12 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g11
      have g13 : y2 0 = X 0 := (h2.enter 0 rfl).trans g12
      have g14 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g13
      exact (e0.mpr ⟨all3 X y0 g0 g7 g4,(e1.mpr ⟨all3 X y1 g11 g9 g10,(e2.mpr ⟨all3 X y2 g13 g1 g2,hp⟩)⟩)⟩)
  · refine contract ![y0 1,y0 1,y0 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => rfl
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => ((((((((((((h0.exit 2 rfl).trans (h1.enter 2 rfl).symm).trans (h1.exit 2 rfl)).trans (h2.enter 2 rfl).symm).trans (h2.vert 2 rfl)).trans (h2.vert 0 rfl)).trans (h2.enter 1 rfl)).trans (h1.exit 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.enter 0 rfl)).trans (h0.exit 0 rfl).symm).trans (h0.vert 0 rfl))
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 1 = X 0 := hA 0
      have g1 : y0 2 = X 0 := hA 2
      have g2 : y0 0 = X 0 := (h0.vert 0 rfl).trans g0
      have g3 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g0
      have g4 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g1
      have g5 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g1
      have g6 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g2
      have g7 : y1 2 = X 0 := (h1.enter 2 rfl).trans g5
      have g8 : y1 0 = X 0 := (h1.enter 0 rfl).trans g6
      have g9 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g7
      have g10 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g8
      have g11 : y2 2 = X 0 := (h2.enter 2 rfl).trans g9
      have g12 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g10
      have g13 : y2 0 = X 0 := (h2.vert 2 rfl).symm.trans g11
      have g14 : y2 1 = X 0 := (h2.enter 1 rfl).trans g12
      exact (e0.mpr ⟨all3 X y0 g2 g0 g1,(e1.mpr ⟨all3 X y1 g8 g10 g7,(e2.mpr ⟨all3 X y2 g13 g14 g11,hp⟩)⟩)⟩)

theorem stretcher3_5 : Pump 3 ⟨0,6,5,6⟩ := by
  refine ⟨[],[⟨0,5,6,6⟩,⟨0,6,5,6⟩],by decide +kernel,rfl,?_⟩
  change Refines 3 [⟨0,6,5,6⟩,⟨0,5,6,6⟩,⟨0,6,5,6⟩] [⟨0,6,5,6⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y2 1,y2 1] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 1 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => rfl
      · exact fun _ => ((((((((((h2.vert 1 rfl).trans (h2.vert 2 rfl)).trans (h2.enter 0 rfl)).trans (h1.exit 0 rfl).symm).trans (h1.vert 2 rfl).symm).trans (h1.vert 1 rfl).symm).trans (h1.enter 1 rfl)).trans (h0.exit 1 rfl).symm).trans (h0.vert 1 rfl)).trans (h0.vert 2 rfl))
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y2 1 = X 0 := hA 1
      have g2 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g3 : y0 2 = X 0 := (h0.vert 2 rfl).trans g0
      have g4 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g1
      have g5 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g1
      have g6 : y0 1 = X 0 := (h0.vert 1 rfl).trans g3
      have g7 : y2 0 = X 0 := (h2.vert 2 rfl).symm.trans g5
      have g8 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g6
      have g9 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g7
      have g10 : y1 1 = X 0 := (h1.enter 1 rfl).trans g8
      have g11 : y1 0 = X 0 := (h1.exit 0 rfl).trans g9
      have g12 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g10
      exact (e0.mpr ⟨all3 X y0 g0 g6 g3,(e1.mpr ⟨all3 X y1 g11 g10 g12,(e2.mpr ⟨all3 X y2 g7 g1 g5,hp⟩)⟩)⟩)
  · refine contract ![y2 0,y0 1,y0 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
    · intro i; fin_cases i
      · exact fun _ => (h2.exit 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((h0.exit 2 rfl).trans (h1.enter 2 rfl).symm).trans (h1.exit 2 rfl)).trans (h2.enter 2 rfl).symm).trans (h2.exit 2 rfl))
    · intro i; fin_cases i
      · exact fun _ => (((((((h2.vert 0 rfl).trans (h2.enter 1 rfl)).trans (h1.exit 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.enter 0 rfl)).trans (h0.exit 0 rfl).symm).trans (h0.vert 0 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g0
      have g4 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g0
      have g5 : y0 0 = X 0 := (h0.vert 0 rfl).trans g1
      have g6 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g7 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g8 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g2
      have g9 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g4
      have g10 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g5
      have g11 : y1 2 = X 0 := (h1.enter 2 rfl).trans g8
      have g12 : y1 1 = X 0 := (h1.exit 1 rfl).trans g9
      have g13 : y1 0 = X 0 := (h1.enter 0 rfl).trans g10
      have g14 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g11
      have g15 : y2 2 = X 0 := (h2.enter 2 rfl).trans g14
      have g16 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g15
      exact (e0.mpr ⟨all3 X y0 g5 g1 g2,(e1.mpr ⟨all3 X y1 g13 g12 g11,(e2.mpr ⟨all3 X y2 g0 g4 g15,hp⟩)⟩)⟩)
end HamDecomp.Strip

end
