import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Foundation

section

namespace HamDecomp.Strip

theorem stretcher4_0 : Pump 4 ⟨0,0,6,2⟩ := by
  refine ⟨[],[⟨0,6,12,6⟩,⟨0,12,6,6⟩],by decide +kernel,rfl,?_⟩
  change Refines 4 [⟨0,0,6,2⟩,⟨0,6,12,6⟩,⟨0,12,6,6⟩] [⟨0,0,6,2⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y0 1,y0 2,y0 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
      · exact fun _ => (h0.enter 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (((((h0.exit 0 rfl).trans (h1.enter 0 rfl).symm).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.exit 0 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((((((h0.exit 3 rfl).trans (h1.enter 3 rfl).symm).trans (h1.vert 2 rfl).symm).trans (h1.vert 1 rfl).symm).trans (h1.exit 1 rfl)).trans (h2.enter 1 rfl).symm).trans (h2.vert 1 rfl)).trans (h2.vert 2 rfl)).trans (h2.exit 3 rfl))
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.vert 1 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : y0 3 = X 0 := hA 3
      have g4 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g5 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g0
      have g6 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g7 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g8 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g3
      have g9 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g3
      have g10 : y1 0 = X 0 := (h1.enter 0 rfl).trans g5
      have g11 : y1 3 = X 0 := (h1.enter 3 rfl).trans g9
      have g12 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g10
      have g13 : y1 2 = X 0 := (h1.vert 2 rfl).trans g11
      have g14 : y2 0 = X 0 := (h2.enter 0 rfl).trans g12
      have g15 : y1 1 = X 0 := (h1.vert 1 rfl).trans g13
      have g16 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g14
      have g17 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g15
      have g18 : y2 1 = X 0 := (h2.enter 1 rfl).trans g17
      have g19 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g18
      have g20 : y2 3 = X 0 := (h2.vert 2 rfl).symm.trans g19
      have g21 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g20
      exact (e0.mpr ⟨all4 X y0 g0 g1 g2 g3,(e1.mpr ⟨all4 X y1 g10 g15 g13 g11,(e2.mpr ⟨all4 X y2 g14 g18 g19 g20,hp⟩)⟩)⟩)
  · refine contract ![y2 1,y2 1,y2 2,y2 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 1 rfl)
      · exact fun _ => (h2.exit 2 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => rfl
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => rfl
      · exact fun _ => (((((((((((((((h2.enter 2 rfl).trans (h1.exit 2 rfl).symm).trans (h1.enter 2 rfl)).trans (h0.exit 2 rfl).symm).trans (h0.vert 2 rfl)).trans (h0.vert 3 rfl)).trans (h0.vert 0 rfl)).trans (h0.exit 1 rfl)).trans (h1.enter 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.vert 3 rfl).symm).trans (h1.exit 3 rfl)).trans (h2.enter 3 rfl).symm).trans (h2.vert 3 rfl)).trans (h2.vert 0 rfl))
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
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
      have g6 : y2 3 = X 0 := (h2.vert 3 rfl).trans g2
      have g7 : y1 2 = X 0 := (h1.exit 2 rfl).trans g4
      have g8 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g6
      have g9 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g7
      have g10 : y1 3 = X 0 := (h1.exit 3 rfl).trans g8
      have g11 : y0 2 = X 0 := (h0.exit 2 rfl).trans g9
      have g12 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g10
      have g13 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g11
      have g14 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g12
      have g15 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g13
      have g16 : l1 1 = X 0 := (h1.enter 1 rfl).symm.trans g14
      have g17 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g15
      exact (e0.mpr ⟨all4 X y0 g15 g17 g11 g13,(e1.mpr ⟨all4 X y1 g12 g14 g7 g10,(e2.mpr ⟨all4 X y2 g2 g0 g1 g6,hp⟩)⟩)⟩)

theorem stretcher4_1 : Pump 4 ⟨0,0,9,8⟩ := by
  refine ⟨[],[⟨0,9,12,12⟩,⟨0,12,9,12⟩],by decide +kernel,rfl,?_⟩
  change Refines 4 [⟨0,0,9,8⟩,⟨0,9,12,12⟩,⟨0,12,9,12⟩] [⟨0,0,9,8⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y0 1,y0 2,y0 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
      · exact fun _ => (h0.enter 3 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((h0.exit 1 rfl).trans (h1.enter 1 rfl).symm).trans (h1.exit 1 rfl)).trans (h2.enter 1 rfl).symm).trans (h2.exit 1 rfl))
      · exact fun _ => (((((((((h0.exit 2 rfl).trans (h1.enter 2 rfl).symm).trans (h1.vert 2 rfl)).trans (h1.vert 3 rfl)).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.vert 3 rfl).symm).trans (h2.vert 2 rfl).symm).trans (h2.exit 2 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.vert 3 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : y0 3 = X 0 := hA 3
      have g4 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g5 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g6 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g1
      have g7 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g8 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g2
      have g9 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g3
      have g10 : y1 1 = X 0 := (h1.enter 1 rfl).trans g6
      have g11 : y1 2 = X 0 := (h1.enter 2 rfl).trans g8
      have g12 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g10
      have g13 : y1 3 = X 0 := (h1.vert 2 rfl).symm.trans g11
      have g14 : y2 1 = X 0 := (h2.enter 1 rfl).trans g12
      have g15 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g13
      have g16 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g14
      have g17 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g15
      have g18 : y2 0 = X 0 := (h2.enter 0 rfl).trans g17
      have g19 : y2 3 = X 0 := (h2.vert 3 rfl).trans g18
      have g20 : y2 2 = X 0 := (h2.vert 2 rfl).trans g19
      have g21 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g20
      exact (e0.mpr ⟨all4 X y0 g0 g1 g2 g3,(e1.mpr ⟨all4 X y1 g15 g10 g11 g13,(e2.mpr ⟨all4 X y2 g18 g14 g20 g19,hp⟩)⟩)⟩)
  · refine contract ![y2 0,y2 0,y2 3,y2 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => (h2.exit 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => rfl
      · exact fun _ => (((((((((((((((h2.vert 0 rfl).trans (h2.vert 1 rfl)).trans (h2.enter 2 rfl)).trans (h1.exit 2 rfl).symm).trans (h1.vert 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.enter 0 rfl)).trans (h0.exit 0 rfl).symm).trans (h0.vert 0 rfl)).trans (h0.vert 1 rfl)).trans (h0.vert 2 rfl)).trans (h0.exit 3 rfl)).trans (h1.enter 3 rfl).symm).trans (h1.exit 3 rfl)).trans (h2.enter 3 rfl).symm)
      · exact fun _ => rfl
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 0 = X 0 := hA 0
      have g1 : y2 3 = X 0 := hA 2
      have g2 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g0
      have g3 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g0
      have g4 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g1
      have g5 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g1
      have g6 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g3
      have g7 : y1 3 = X 0 := (h1.exit 3 rfl).trans g4
      have g8 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g6
      have g9 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g7
      have g10 : y1 2 = X 0 := (h1.exit 2 rfl).trans g8
      have g11 : y0 3 = X 0 := (h0.exit 3 rfl).trans g9
      have g12 : y1 1 = X 0 := (h1.vert 1 rfl).trans g10
      have g13 : y0 2 = X 0 := (h0.vert 2 rfl).trans g11
      have g14 : y1 0 = X 0 := (h1.vert 0 rfl).trans g12
      have g15 : y0 1 = X 0 := (h0.vert 1 rfl).trans g13
      have g16 : l1 0 = X 0 := (h1.enter 0 rfl).symm.trans g14
      have g17 : y0 0 = X 0 := (h0.vert 0 rfl).trans g15
      exact (e0.mpr ⟨all4 X y0 g17 g15 g13 g11,(e1.mpr ⟨all4 X y1 g14 g12 g10 g7,(e2.mpr ⟨all4 X y2 g0 g3 g6 g1,hp⟩)⟩)⟩)

theorem stretcher4_2 : Pump 4 ⟨0,0,12,4⟩ := by
  refine ⟨[],[⟨0,12,6,6⟩,⟨0,6,12,6⟩],by decide +kernel,rfl,?_⟩
  change Refines 4 [⟨0,0,12,4⟩,⟨0,12,6,6⟩,⟨0,6,12,6⟩] [⟨0,0,12,4⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y0 1,y0 2,y0 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
      · exact fun _ => (h0.enter 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (((((h0.exit 0 rfl).trans (h1.enter 0 rfl).symm).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.exit 0 rfl))
      · exact fun _ => (((((((((h0.exit 1 rfl).trans (h1.enter 1 rfl).symm).trans (h1.vert 1 rfl)).trans (h1.vert 2 rfl)).trans (h1.exit 3 rfl)).trans (h2.enter 3 rfl).symm).trans (h2.vert 2 rfl).symm).trans (h2.vert 1 rfl).symm).trans (h2.exit 1 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.vert 2 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : y0 3 = X 0 := hA 3
      have g4 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g5 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g0
      have g6 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g7 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g1
      have g8 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g9 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g3
      have g10 : y1 0 = X 0 := (h1.enter 0 rfl).trans g5
      have g11 : y1 1 = X 0 := (h1.enter 1 rfl).trans g7
      have g12 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g10
      have g13 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g11
      have g14 : y2 0 = X 0 := (h2.enter 0 rfl).trans g12
      have g15 : y1 3 = X 0 := (h1.vert 2 rfl).symm.trans g13
      have g16 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g14
      have g17 : l2 3 = X 0 := (h1.exit 3 rfl).symm.trans g15
      have g18 : y2 3 = X 0 := (h2.enter 3 rfl).trans g17
      have g19 : y2 2 = X 0 := (h2.vert 2 rfl).trans g18
      have g20 : y2 1 = X 0 := (h2.vert 1 rfl).trans g19
      have g21 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g20
      exact (e0.mpr ⟨all4 X y0 g0 g1 g2 g3,(e1.mpr ⟨all4 X y1 g10 g11 g13 g15,(e2.mpr ⟨all4 X y2 g14 g20 g19 g18,hp⟩)⟩)⟩)
  · refine contract ![y2 3,y2 2,y2 2,y2 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 2 rfl)
      · exact fun _ => (h2.exit 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (((((((((((((((h2.vert 3 rfl).trans (h2.vert 0 rfl)).trans (h2.enter 1 rfl)).trans (h1.exit 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.vert 3 rfl).symm).trans (h1.enter 3 rfl)).trans (h0.exit 3 rfl).symm).trans (h0.vert 3 rfl)).trans (h0.vert 0 rfl)).trans (h0.vert 1 rfl)).trans (h0.exit 2 rfl)).trans (h1.enter 2 rfl).symm).trans (h1.exit 2 rfl)).trans (h2.enter 2 rfl).symm)
      · exact fun _ => rfl
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => rfl
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 3 = X 0 := hA 0
      have g1 : y2 2 = X 0 := hA 1
      have g2 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g0
      have g3 : y2 0 = X 0 := (h2.vert 3 rfl).symm.trans g0
      have g4 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g1
      have g5 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g1
      have g6 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g3
      have g7 : y1 2 = X 0 := (h1.exit 2 rfl).trans g4
      have g8 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g6
      have g9 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g7
      have g10 : y1 1 = X 0 := (h1.exit 1 rfl).trans g8
      have g11 : y0 2 = X 0 := (h0.exit 2 rfl).trans g9
      have g12 : y1 0 = X 0 := (h1.vert 0 rfl).trans g10
      have g13 : y0 1 = X 0 := (h0.vert 1 rfl).trans g11
      have g14 : y1 3 = X 0 := (h1.vert 3 rfl).trans g12
      have g15 : y0 0 = X 0 := (h0.vert 0 rfl).trans g13
      have g16 : l1 3 = X 0 := (h1.enter 3 rfl).symm.trans g14
      have g17 : y0 3 = X 0 := (h0.vert 3 rfl).trans g15
      exact (e0.mpr ⟨all4 X y0 g15 g13 g11 g17,(e1.mpr ⟨all4 X y1 g12 g10 g7 g14,(e2.mpr ⟨all4 X y2 g3 g6 g1 g0,hp⟩)⟩)⟩)

theorem stretcher4_3 : Pump 4 ⟨0,1,8,8⟩ := by
  refine ⟨[],[⟨0,8,4,4⟩,⟨0,4,8,4⟩],by decide +kernel,rfl,?_⟩
  change Refines 4 [⟨0,1,8,8⟩,⟨0,8,4,4⟩,⟨0,4,8,4⟩] [⟨0,1,8,8⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y2 0,y0 1,y0 2,y0 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
      · exact fun _ => (h0.enter 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (h2.exit 0 rfl)
      · exact fun _ => (((((h0.exit 1 rfl).trans (h1.enter 1 rfl).symm).trans (h1.exit 1 rfl)).trans (h2.enter 1 rfl).symm).trans (h2.exit 1 rfl))
      · exact fun _ => (((((((h0.exit 2 rfl).trans (h1.enter 2 rfl).symm).trans (h1.vert 2 rfl)).trans (h1.exit 3 rfl)).trans (h2.enter 3 rfl).symm).trans (h2.vert 2 rfl).symm).trans (h2.exit 2 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((h0.vert 3 rfl).trans (h0.exit 0 rfl)).trans (h1.enter 0 rfl).symm).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : y0 3 = X 0 := hA 3
      have g4 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g0
      have g5 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g0
      have g6 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g7 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g1
      have g8 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g9 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g2
      have g10 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g3
      have g11 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g3
      have g12 : y1 0 = X 0 := (h1.exit 0 rfl).trans g4
      have g13 : y1 1 = X 0 := (h1.enter 1 rfl).trans g7
      have g14 : y1 2 = X 0 := (h1.enter 2 rfl).trans g9
      have g15 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g11
      have g16 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g13
      have g17 : y1 3 = X 0 := (h1.vert 2 rfl).symm.trans g14
      have g18 : y2 1 = X 0 := (h2.enter 1 rfl).trans g16
      have g19 : l2 3 = X 0 := (h1.exit 3 rfl).symm.trans g17
      have g20 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g18
      have g21 : y2 3 = X 0 := (h2.enter 3 rfl).trans g19
      have g22 : y2 2 = X 0 := (h2.vert 2 rfl).trans g21
      have g23 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g22
      exact (e0.mpr ⟨all4 X y0 g11 g1 g2 g3,(e1.mpr ⟨all4 X y1 g12 g13 g14 g17,(e2.mpr ⟨all4 X y2 g0 g18 g22 g21,hp⟩)⟩)⟩)
  · refine contract ![y0 0,y0 0,y2 3,y2 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => rfl
      · exact fun _ => (((((((((((((h0.vert 0 rfl).trans (h0.vert 1 rfl)).trans (h0.vert 2 rfl)).trans (h0.exit 3 rfl)).trans (h1.enter 3 rfl).symm).trans (h1.vert 3 rfl)).trans (h1.vert 0 rfl)).trans (h1.vert 1 rfl)).trans (h1.exit 2 rfl)).trans (h2.enter 2 rfl).symm).trans (h2.vert 1 rfl).symm).trans (h2.vert 0 rfl).symm).trans (h2.vert 3 rfl).symm)
      · exact fun _ => rfl
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y2 3 = X 0 := hA 2
      have g2 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g3 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g0
      have g4 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g1
      have g5 : y2 0 = X 0 := (h2.vert 3 rfl).symm.trans g1
      have g6 : y0 2 = X 0 := (h0.vert 1 rfl).symm.trans g3
      have g7 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g5
      have g8 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g6
      have g9 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g7
      have g10 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g8
      have g11 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g9
      have g12 : y1 3 = X 0 := (h1.enter 3 rfl).trans g10
      have g13 : y1 2 = X 0 := (h1.exit 2 rfl).trans g11
      have g14 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g12
      have g15 : y1 1 = X 0 := (h1.vert 1 rfl).trans g13
      exact (e0.mpr ⟨all4 X y0 g0 g3 g6 g8,(e1.mpr ⟨all4 X y1 g14 g15 g13 g12,(e2.mpr ⟨all4 X y2 g5 g7 g9 g1,hp⟩)⟩)⟩)

theorem stretcher4_4 : Pump 4 ⟨0,1,14,10⟩ := by
  refine ⟨[⟨0,1,8,8⟩,⟨0,8,1,8⟩],[],by decide +kernel,rfl,?_⟩
  change Refines 4 [⟨0,1,8,8⟩,⟨0,8,1,8⟩,⟨0,1,14,10⟩] [⟨0,1,14,10⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y2 0,y0 1,y0 2,y0 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
      · exact fun _ => (h0.enter 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (h2.exit 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((((((h0.exit 1 rfl).trans (h1.enter 1 rfl).symm).trans (h1.exit 1 rfl)).trans (h2.enter 1 rfl).symm).trans (h2.vert 1 rfl)).trans (h2.enter 2 rfl)).trans (h1.exit 2 rfl).symm).trans (h1.enter 2 rfl)).trans (h0.exit 2 rfl).symm)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((((h0.vert 3 rfl).trans (h0.exit 0 rfl)).trans (h1.enter 0 rfl).symm).trans (h1.vert 3 rfl).symm).trans (h1.exit 3 rfl)).trans (h2.enter 3 rfl).symm).trans (h2.vert 3 rfl))
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : y0 3 = X 0 := hA 3
      have g4 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g0
      have g5 : y2 3 = X 0 := (h2.vert 3 rfl).trans g0
      have g6 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g7 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g1
      have g8 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g9 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g2
      have g10 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g3
      have g11 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g3
      have g12 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g5
      have g13 : y1 1 = X 0 := (h1.enter 1 rfl).trans g7
      have g14 : y1 2 = X 0 := (h1.enter 2 rfl).trans g9
      have g15 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g11
      have g16 : y1 3 = X 0 := (h1.exit 3 rfl).trans g12
      have g17 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g13
      have g18 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g14
      have g19 : y1 0 = X 0 := (h1.enter 0 rfl).trans g15
      have g20 : y2 1 = X 0 := (h2.enter 1 rfl).trans g17
      have g21 : y2 2 = X 0 := (h2.enter 2 rfl).trans g18
      exact (e0.mpr ⟨all4 X y0 g11 g1 g2 g3,(e1.mpr ⟨all4 X y1 g19 g13 g14 g16,(e2.mpr ⟨all4 X y2 g0 g20 g21 g5,hp⟩)⟩)⟩)
  · refine contract ![y0 0,y2 1,y2 2,y2 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 1 rfl)
      · exact fun _ => (h2.exit 2 rfl)
      · exact fun _ => (h2.exit 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (((((((((((h0.vert 0 rfl).trans (h0.vert 1 rfl)).trans (h0.vert 2 rfl)).trans (h0.exit 3 rfl)).trans (h1.enter 3 rfl).symm).trans (h1.vert 2 rfl).symm).trans (h1.vert 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.vert 0 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.vert 2 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y2 1 = X 0 := hA 1
      have g2 : y2 2 = X 0 := hA 2
      have g3 : y2 3 = X 0 := hA 3
      have g4 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g5 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g0
      have g6 : y2 0 = X 0 := (h2.vert 0 rfl).trans g1
      have g7 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g1
      have g8 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g2
      have g9 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g3
      have g10 : y0 2 = X 0 := (h0.vert 1 rfl).symm.trans g5
      have g11 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g6
      have g12 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g10
      have g13 : y1 0 = X 0 := (h1.exit 0 rfl).trans g11
      have g14 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g12
      have g15 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g13
      have g16 : y1 3 = X 0 := (h1.enter 3 rfl).trans g14
      have g17 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g15
      exact (e0.mpr ⟨all4 X y0 g0 g5 g10 g12,(e1.mpr ⟨all4 X y1 g13 g15 g17 g16,(e2.mpr ⟨all4 X y2 g6 g1 g2 g3,hp⟩)⟩)⟩)

theorem stretcher4_5 : Pump 4 ⟨0,3,12,10⟩ := by
  refine ⟨[],[⟨0,12,6,6⟩,⟨0,6,12,6⟩],by decide +kernel,rfl,?_⟩
  change Refines 4 [⟨0,3,12,10⟩,⟨0,12,6,6⟩,⟨0,6,12,6⟩] [⟨0,3,12,10⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y2 0,y2 1,y0 2,y0 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 2 rfl)
      · exact fun _ => (h0.enter 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (h2.exit 0 rfl)
      · exact fun _ => (h2.exit 1 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((((((h2.vert 1 rfl).trans (h2.vert 2 rfl)).trans (h2.enter 3 rfl)).trans (h1.exit 3 rfl).symm).trans (h1.vert 2 rfl).symm).trans (h1.vert 1 rfl).symm).trans (h1.enter 1 rfl)).trans (h0.exit 1 rfl).symm).trans (h0.vert 1 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((h0.vert 3 rfl).trans (h0.exit 0 rfl)).trans (h1.enter 0 rfl).symm).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 0 = X 0 := hA 0
      have g1 : y2 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : y0 3 = X 0 := hA 3
      have g4 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g0
      have g5 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g0
      have g6 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g1
      have g7 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g1
      have g8 : y0 1 = X 0 := (h0.vert 1 rfl).trans g2
      have g9 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g10 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g3
      have g11 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g3
      have g12 : y1 0 = X 0 := (h1.exit 0 rfl).trans g4
      have g13 : y2 3 = X 0 := (h2.vert 2 rfl).symm.trans g7
      have g14 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g8
      have g15 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g11
      have g16 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g13
      have g17 : y1 1 = X 0 := (h1.enter 1 rfl).trans g14
      have g18 : y1 3 = X 0 := (h1.exit 3 rfl).trans g16
      have g19 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g17
      exact (e0.mpr ⟨all4 X y0 g11 g8 g2 g3,(e1.mpr ⟨all4 X y1 g12 g17 g19 g18,(e2.mpr ⟨all4 X y2 g0 g1 g7 g13,hp⟩)⟩)⟩)
  · refine contract ![y0 0,y0 1,y2 2,y2 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 2 rfl)
      · exact fun _ => (h2.exit 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (h0.vert 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((((((((((h2.enter 2 rfl).trans (h1.exit 2 rfl).symm).trans (h1.enter 2 rfl)).trans (h0.exit 2 rfl).symm).trans (h0.vert 2 rfl)).trans (h0.exit 3 rfl)).trans (h1.enter 3 rfl).symm).trans (h1.vert 3 rfl)).trans (h1.vert 0 rfl)).trans (h1.exit 1 rfl)).trans (h2.enter 1 rfl).symm).trans (h2.vert 0 rfl).symm).trans (h2.vert 3 rfl).symm)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y2 2 = X 0 := hA 2
      have g3 : y2 3 = X 0 := hA 3
      have g4 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g5 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g6 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g2
      have g7 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g2
      have g8 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g3
      have g9 : y2 0 = X 0 := (h2.vert 3 rfl).symm.trans g3
      have g10 : y1 2 = X 0 := (h1.exit 2 rfl).trans g6
      have g11 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g9
      have g12 : l1 2 = X 0 := (h1.enter 2 rfl).symm.trans g10
      have g13 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g11
      have g14 : y0 2 = X 0 := (h0.exit 2 rfl).trans g12
      have g15 : y1 1 = X 0 := (h1.exit 1 rfl).trans g13
      have g16 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g14
      have g17 : y1 0 = X 0 := (h1.vert 0 rfl).trans g15
      have g18 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g16
      have g19 : y1 3 = X 0 := (h1.vert 3 rfl).trans g17
      exact (e0.mpr ⟨all4 X y0 g0 g1 g14 g16,(e1.mpr ⟨all4 X y1 g17 g15 g10 g19,(e2.mpr ⟨all4 X y2 g9 g11 g2 g3,hp⟩)⟩)⟩)

theorem stretcher4_6 : Pump 4 ⟨0,4,2,2⟩ := by
  refine ⟨[],[⟨0,2,4,2⟩,⟨0,4,2,2⟩],by decide +kernel,rfl,?_⟩
  change Refines 4 [⟨0,4,2,2⟩,⟨0,2,4,2⟩,⟨0,4,2,2⟩] [⟨0,4,2,2⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y0 1,y2 2,y0 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (((((h0.exit 0 rfl).trans (h1.enter 0 rfl).symm).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.exit 0 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 2 rfl)
      · exact fun _ => (((((h0.exit 3 rfl).trans (h1.enter 3 rfl).symm).trans (h1.exit 3 rfl)).trans (h2.enter 3 rfl).symm).trans (h2.exit 3 rfl))
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((((h0.vert 1 rfl).trans (h0.exit 2 rfl)).trans (h1.enter 2 rfl).symm).trans (h1.vert 1 rfl).symm).trans (h1.exit 1 rfl)).trans (h2.enter 1 rfl).symm).trans (h2.vert 1 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y2 2 = X 0 := hA 2
      have g3 : y0 3 = X 0 := hA 3
      have g4 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g5 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g0
      have g6 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g7 : y0 2 = X 0 := (h0.vert 1 rfl).symm.trans g1
      have g8 : y2 1 = X 0 := (h2.vert 1 rfl).trans g2
      have g9 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g2
      have g10 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g3
      have g11 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g3
      have g12 : y1 0 = X 0 := (h1.enter 0 rfl).trans g5
      have g13 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g7
      have g14 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g8
      have g15 : y1 3 = X 0 := (h1.enter 3 rfl).trans g11
      have g16 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g12
      have g17 : y1 2 = X 0 := (h1.enter 2 rfl).trans g13
      have g18 : y1 1 = X 0 := (h1.exit 1 rfl).trans g14
      have g19 : l2 3 = X 0 := (h1.exit 3 rfl).symm.trans g15
      have g20 : y2 0 = X 0 := (h2.enter 0 rfl).trans g16
      have g21 : y2 3 = X 0 := (h2.enter 3 rfl).trans g19
      have g22 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g20
      have g23 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g21
      exact (e0.mpr ⟨all4 X y0 g0 g1 g7 g3,(e1.mpr ⟨all4 X y1 g12 g18 g17 g15,(e2.mpr ⟨all4 X y2 g20 g8 g2 g21,hp⟩)⟩)⟩)
  · refine contract ![y2 1,y2 1,y0 2,y0 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 2 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 1 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => rfl
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => rfl
      · exact fun _ => (((((((((((((h0.vert 2 rfl).trans (h0.vert 3 rfl)).trans (h0.vert 0 rfl)).trans (h0.exit 1 rfl)).trans (h1.enter 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.vert 3 rfl).symm).trans (h1.vert 2 rfl).symm).trans (h1.exit 2 rfl)).trans (h2.enter 2 rfl).symm).trans (h2.vert 2 rfl)).trans (h2.vert 3 rfl)).trans (h2.vert 0 rfl))
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 1 = X 0 := hA 0
      have g1 : y0 2 = X 0 := hA 2
      have g2 : y2 0 = X 0 := (h2.vert 0 rfl).trans g0
      have g3 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g0
      have g4 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g1
      have g5 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g1
      have g6 : y2 3 = X 0 := (h2.vert 3 rfl).trans g2
      have g7 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g5
      have g8 : y2 2 = X 0 := (h2.vert 2 rfl).trans g6
      have g9 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g7
      have g10 : l2 2 = X 0 := (h2.enter 2 rfl).symm.trans g8
      have g11 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g9
      have g12 : y1 2 = X 0 := (h1.exit 2 rfl).trans g10
      have g13 : y1 1 = X 0 := (h1.enter 1 rfl).trans g11
      have g14 : y1 3 = X 0 := (h1.vert 2 rfl).symm.trans g12
      have g15 : y1 0 = X 0 := (h1.vert 0 rfl).trans g13
      exact (e0.mpr ⟨all4 X y0 g7 g9 g1 g5,(e1.mpr ⟨all4 X y1 g15 g13 g12 g14,(e2.mpr ⟨all4 X y2 g2 g0 g8 g6,hp⟩)⟩)⟩)

theorem stretcher4_7 : Pump 4 ⟨0,6,0,2⟩ := by
  refine ⟨[⟨0,6,12,6⟩,⟨0,12,6,6⟩],[],by decide +kernel,rfl,?_⟩
  change Refines 4 [⟨0,6,12,6⟩,⟨0,12,6,6⟩,⟨0,6,0,2⟩] [⟨0,6,0,2⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y2 1,y2 2,y0 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (((((h0.exit 0 rfl).trans (h1.enter 0 rfl).symm).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.exit 0 rfl))
      · exact fun _ => (h2.exit 1 rfl)
      · exact fun _ => (h2.exit 2 rfl)
      · exact fun _ => (((((((((h0.vert 2 rfl).symm.trans (h0.vert 1 rfl).symm).trans (h0.exit 1 rfl)).trans (h1.enter 1 rfl).symm).trans (h1.vert 1 rfl)).trans (h1.vert 2 rfl)).trans (h1.exit 3 rfl)).trans (h2.enter 3 rfl).symm).trans (h2.exit 3 rfl))
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.vert 1 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y2 1 = X 0 := hA 1
      have g2 : y2 2 = X 0 := hA 2
      have g3 : y0 3 = X 0 := hA 3
      have g4 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g5 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g0
      have g6 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g1
      have g7 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g2
      have g8 : y0 2 = X 0 := (h0.vert 2 rfl).trans g3
      have g9 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g3
      have g10 : y1 0 = X 0 := (h1.enter 0 rfl).trans g5
      have g11 : y0 1 = X 0 := (h0.vert 1 rfl).trans g8
      have g12 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g10
      have g13 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g11
      have g14 : y2 0 = X 0 := (h2.enter 0 rfl).trans g12
      have g15 : y1 1 = X 0 := (h1.enter 1 rfl).trans g13
      have g16 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g14
      have g17 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g15
      have g18 : y1 3 = X 0 := (h1.vert 2 rfl).symm.trans g17
      have g19 : l2 3 = X 0 := (h1.exit 3 rfl).symm.trans g18
      have g20 : y2 3 = X 0 := (h2.enter 3 rfl).trans g19
      have g21 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g20
      exact (e0.mpr ⟨all4 X y0 g0 g11 g8 g3,(e1.mpr ⟨all4 X y1 g10 g15 g17 g18,(e2.mpr ⟨all4 X y2 g14 g1 g2 g20,hp⟩)⟩)⟩)
  · refine contract ![y0 1,y0 1,y0 2,y0 2] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => rfl
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => rfl
      · exact fun _ => (((((((((((((((h0.exit 2 rfl).trans (h1.enter 2 rfl).symm).trans (h1.exit 2 rfl)).trans (h2.enter 2 rfl).symm).trans (h2.vert 2 rfl)).trans (h2.vert 3 rfl)).trans (h2.vert 0 rfl)).trans (h2.enter 1 rfl)).trans (h1.exit 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.vert 3 rfl).symm).trans (h1.enter 3 rfl)).trans (h0.exit 3 rfl).symm).trans (h0.vert 3 rfl)).trans (h0.vert 0 rfl))
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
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
      have g6 : y0 3 = X 0 := (h0.vert 3 rfl).trans g2
      have g7 : y1 2 = X 0 := (h1.enter 2 rfl).trans g5
      have g8 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g6
      have g9 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g7
      have g10 : y1 3 = X 0 := (h1.enter 3 rfl).trans g8
      have g11 : y2 2 = X 0 := (h2.enter 2 rfl).trans g9
      have g12 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g10
      have g13 : y2 3 = X 0 := (h2.vert 2 rfl).symm.trans g11
      have g14 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g12
      have g15 : y2 0 = X 0 := (h2.vert 3 rfl).symm.trans g13
      have g16 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g14
      have g17 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g15
      exact (e0.mpr ⟨all4 X y0 g2 g0 g1 g6,(e1.mpr ⟨all4 X y1 g12 g14 g7 g10,(e2.mpr ⟨all4 X y2 g15 g17 g11 g13,hp⟩)⟩)⟩)

theorem stretcher4_8 : Pump 4 ⟨0,6,12,6⟩ := by
  refine ⟨[],[⟨0,12,6,6⟩,⟨0,6,12,6⟩],by decide +kernel,rfl,?_⟩
  change Refines 4 [⟨0,6,12,6⟩,⟨0,12,6,6⟩,⟨0,6,12,6⟩] [⟨0,6,12,6⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y2 1,y2 1,y0 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (((((h0.exit 0 rfl).trans (h1.enter 0 rfl).symm).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.exit 0 rfl))
      · exact fun _ => (h2.exit 1 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => rfl
      · exact fun _ => ((((((((((h2.vert 1 rfl).trans (h2.vert 2 rfl)).trans (h2.enter 3 rfl)).trans (h1.exit 3 rfl).symm).trans (h1.vert 2 rfl).symm).trans (h1.vert 1 rfl).symm).trans (h1.enter 1 rfl)).trans (h0.exit 1 rfl).symm).trans (h0.vert 1 rfl)).trans (h0.vert 2 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y2 1 = X 0 := hA 1
      have g2 : y0 3 = X 0 := hA 3
      have g3 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g4 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g0
      have g5 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g1
      have g6 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g1
      have g7 : y0 2 = X 0 := (h0.vert 2 rfl).trans g2
      have g8 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g2
      have g9 : y1 0 = X 0 := (h1.enter 0 rfl).trans g4
      have g10 : y2 3 = X 0 := (h2.vert 2 rfl).symm.trans g6
      have g11 : y0 1 = X 0 := (h0.vert 1 rfl).trans g7
      have g12 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g9
      have g13 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g10
      have g14 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g11
      have g15 : y2 0 = X 0 := (h2.enter 0 rfl).trans g12
      have g16 : y1 3 = X 0 := (h1.exit 3 rfl).trans g13
      have g17 : y1 1 = X 0 := (h1.enter 1 rfl).trans g14
      have g18 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g15
      have g19 : y1 2 = X 0 := (h1.vert 2 rfl).trans g16
      exact (e0.mpr ⟨all4 X y0 g0 g11 g7 g2,(e1.mpr ⟨all4 X y1 g9 g17 g19 g16,(e2.mpr ⟨all4 X y2 g15 g1 g6 g10,hp⟩)⟩)⟩)
  · refine contract ![y0 1,y0 1,y0 2,y2 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((h0.exit 2 rfl).trans (h1.enter 2 rfl).symm).trans (h1.exit 2 rfl)).trans (h2.enter 2 rfl).symm).trans (h2.exit 2 rfl))
      · exact fun _ => (h2.exit 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => rfl
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => ((((((((((h2.vert 3 rfl).trans (h2.vert 0 rfl)).trans (h2.enter 1 rfl)).trans (h1.exit 1 rfl).symm).trans (h1.vert 0 rfl).symm).trans (h1.vert 3 rfl).symm).trans (h1.enter 3 rfl)).trans (h0.exit 3 rfl).symm).trans (h0.vert 3 rfl)).trans (h0.vert 0 rfl))
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 1 = X 0 := hA 0
      have g1 : y0 2 = X 0 := hA 2
      have g2 : y2 3 = X 0 := hA 3
      have g3 : y0 0 = X 0 := (h0.vert 0 rfl).trans g0
      have g4 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g0
      have g5 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g1
      have g6 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g1
      have g7 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g2
      have g8 : y2 0 = X 0 := (h2.vert 3 rfl).symm.trans g2
      have g9 : y0 3 = X 0 := (h0.vert 3 rfl).trans g3
      have g10 : y1 2 = X 0 := (h1.enter 2 rfl).trans g6
      have g11 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g8
      have g12 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g9
      have g13 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g10
      have g14 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g11
      have g15 : y1 3 = X 0 := (h1.enter 3 rfl).trans g12
      have g16 : y2 2 = X 0 := (h2.enter 2 rfl).trans g13
      have g17 : y1 1 = X 0 := (h1.exit 1 rfl).trans g14
      have g18 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g15
      have g19 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g16
      exact (e0.mpr ⟨all4 X y0 g3 g0 g1 g9,(e1.mpr ⟨all4 X y1 g18 g17 g10 g15,(e2.mpr ⟨all4 X y2 g8 g11 g16 g2,hp⟩)⟩)⟩)

theorem stretcher4_9 : Pump 4 ⟨0,8,1,8⟩ := by
  refine ⟨[⟨0,8,4,4⟩,⟨0,4,8,4⟩],[],by decide +kernel,rfl,?_⟩
  change Refines 4 [⟨0,8,4,4⟩,⟨0,4,8,4⟩,⟨0,8,1,8⟩] [⟨0,8,1,8⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y0 1,y0 2,y2 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((h0.exit 1 rfl).trans (h1.enter 1 rfl).symm).trans (h1.exit 1 rfl)).trans (h2.enter 1 rfl).symm).trans (h2.exit 1 rfl))
      · exact fun _ => (((((((h0.vert 2 rfl).trans (h0.exit 3 rfl)).trans (h1.enter 3 rfl).symm).trans (h1.vert 2 rfl).symm).trans (h1.exit 2 rfl)).trans (h2.enter 2 rfl).symm).trans (h2.exit 2 rfl))
      · exact fun _ => (h2.exit 3 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((h2.vert 3 rfl).trans (h2.enter 0 rfl)).trans (h1.exit 0 rfl).symm).trans (h1.enter 0 rfl)).trans (h0.exit 0 rfl).symm)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : y2 3 = X 0 := hA 3
      have g4 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g5 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g0
      have g6 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g7 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g1
      have g8 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g9 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g2
      have g10 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g3
      have g11 : y2 0 = X 0 := (h2.vert 3 rfl).symm.trans g3
      have g12 : y1 0 = X 0 := (h1.enter 0 rfl).trans g5
      have g13 : y1 1 = X 0 := (h1.enter 1 rfl).trans g7
      have g14 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g9
      have g15 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g11
      have g16 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g13
      have g17 : y1 3 = X 0 := (h1.enter 3 rfl).trans g14
      have g18 : y2 1 = X 0 := (h2.enter 1 rfl).trans g16
      have g19 : y1 2 = X 0 := (h1.vert 2 rfl).trans g17
      have g20 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g18
      have g21 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g19
      have g22 : y2 2 = X 0 := (h2.enter 2 rfl).trans g21
      have g23 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g22
      exact (e0.mpr ⟨all4 X y0 g0 g1 g2 g9,(e1.mpr ⟨all4 X y1 g12 g13 g19 g17,(e2.mpr ⟨all4 X y2 g11 g18 g22 g3,hp⟩)⟩)⟩)
  · refine contract ![y2 0,y2 0,y0 3,y0 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (h2.exit 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => rfl
      · exact fun _ => (((((((((((((h2.vert 0 rfl).trans (h2.vert 1 rfl)).trans (h2.vert 2 rfl)).trans (h2.enter 3 rfl)).trans (h1.exit 3 rfl).symm).trans (h1.vert 3 rfl)).trans (h1.vert 0 rfl)).trans (h1.vert 1 rfl)).trans (h1.enter 2 rfl)).trans (h0.exit 2 rfl).symm).trans (h0.vert 1 rfl).symm).trans (h0.vert 0 rfl).symm).trans (h0.vert 3 rfl).symm)
      · exact fun _ => rfl
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 0 = X 0 := hA 0
      have g1 : y0 3 = X 0 := hA 2
      have g2 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g0
      have g3 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g0
      have g4 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g1
      have g5 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g1
      have g6 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g3
      have g7 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g5
      have g8 : y2 3 = X 0 := (h2.vert 2 rfl).symm.trans g6
      have g9 : y0 2 = X 0 := (h0.vert 1 rfl).symm.trans g7
      have g10 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g8
      have g11 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g9
      have g12 : y1 3 = X 0 := (h1.exit 3 rfl).trans g10
      have g13 : y1 2 = X 0 := (h1.enter 2 rfl).trans g11
      have g14 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g12
      have g15 : y1 1 = X 0 := (h1.vert 1 rfl).trans g13
      exact (e0.mpr ⟨all4 X y0 g5 g7 g9 g1,(e1.mpr ⟨all4 X y1 g14 g15 g13 g12,(e2.mpr ⟨all4 X y2 g0 g3 g6 g8,hp⟩)⟩)⟩)

theorem stretcher4_10 : Pump 4 ⟨0,8,4,4⟩ := by
  refine ⟨[],[⟨0,4,2,2⟩,⟨0,2,4,2⟩],by decide +kernel,rfl,?_⟩
  change Refines 4 [⟨0,8,4,4⟩,⟨0,4,2,2⟩,⟨0,2,4,2⟩] [⟨0,8,4,4⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y0 1,y0 2,y2 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => (((((h0.exit 0 rfl).trans (h1.enter 0 rfl).symm).trans (h1.exit 0 rfl)).trans (h2.enter 0 rfl).symm).trans (h2.exit 0 rfl))
      · exact fun _ => (((((((h0.exit 1 rfl).trans (h1.enter 1 rfl).symm).trans (h1.vert 1 rfl)).trans (h1.exit 2 rfl)).trans (h2.enter 2 rfl).symm).trans (h2.vert 1 rfl).symm).trans (h2.exit 1 rfl))
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 3 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((h0.vert 2 rfl).trans (h0.exit 3 rfl)).trans (h1.enter 3 rfl).symm).trans (h1.exit 3 rfl)).trans (h2.enter 3 rfl).symm)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : y2 3 = X 0 := hA 3
      have g4 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g5 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g0
      have g6 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g7 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g1
      have g8 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g9 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g2
      have g10 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g3
      have g11 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g3
      have g12 : y1 0 = X 0 := (h1.enter 0 rfl).trans g5
      have g13 : y1 1 = X 0 := (h1.enter 1 rfl).trans g7
      have g14 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g9
      have g15 : y1 3 = X 0 := (h1.exit 3 rfl).trans g10
      have g16 : l2 0 = X 0 := (h1.exit 0 rfl).symm.trans g12
      have g17 : y1 2 = X 0 := (h1.vert 1 rfl).symm.trans g13
      have g18 : y2 0 = X 0 := (h2.enter 0 rfl).trans g16
      have g19 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g17
      have g20 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g18
      have g21 : y2 2 = X 0 := (h2.enter 2 rfl).trans g19
      have g22 : y2 1 = X 0 := (h2.vert 1 rfl).trans g21
      have g23 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g22
      exact (e0.mpr ⟨all4 X y0 g0 g1 g2 g9,(e1.mpr ⟨all4 X y1 g12 g13 g17 g15,(e2.mpr ⟨all4 X y2 g18 g22 g21 g3,hp⟩)⟩)⟩)
  · refine contract ![y0 3,y2 2,y2 2,y0 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 3 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 2 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => (((((((((((((h0.vert 3 rfl).trans (h0.vert 0 rfl)).trans (h0.vert 1 rfl)).trans (h0.exit 2 rfl)).trans (h1.enter 2 rfl).symm).trans (h1.vert 2 rfl)).trans (h1.vert 3 rfl)).trans (h1.vert 0 rfl)).trans (h1.exit 1 rfl)).trans (h2.enter 1 rfl).symm).trans (h2.vert 0 rfl).symm).trans (h2.vert 3 rfl).symm).trans (h2.vert 2 rfl).symm)
      · exact fun _ => rfl
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => rfl
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 3 = X 0 := hA 0
      have g1 : y2 2 = X 0 := hA 1
      have g2 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g0
      have g3 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g0
      have g4 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g1
      have g5 : y2 3 = X 0 := (h2.vert 2 rfl).symm.trans g1
      have g6 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g3
      have g7 : y2 0 = X 0 := (h2.vert 3 rfl).symm.trans g5
      have g8 : y0 2 = X 0 := (h0.vert 1 rfl).symm.trans g6
      have g9 : y2 1 = X 0 := (h2.vert 0 rfl).symm.trans g7
      have g10 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g8
      have g11 : l2 1 = X 0 := (h2.enter 1 rfl).symm.trans g9
      have g12 : y1 2 = X 0 := (h1.enter 2 rfl).trans g10
      have g13 : y1 1 = X 0 := (h1.exit 1 rfl).trans g11
      have g14 : y1 3 = X 0 := (h1.vert 2 rfl).symm.trans g12
      have g15 : y1 0 = X 0 := (h1.vert 0 rfl).trans g13
      exact (e0.mpr ⟨all4 X y0 g3 g6 g8 g0,(e1.mpr ⟨all4 X y1 g15 g13 g12 g14,(e2.mpr ⟨all4 X y2 g7 g9 g1 g5,hp⟩)⟩)⟩)

theorem stretcher4_11 : Pump 4 ⟨0,8,7,10⟩ := by
  refine ⟨[⟨0,8,4,4⟩,⟨0,4,8,4⟩],[],by decide +kernel,rfl,?_⟩
  change Refines 4 [⟨0,8,4,4⟩,⟨0,4,8,4⟩,⟨0,8,7,10⟩] [⟨0,8,7,10⟩]
  intro w X l0 r p g
  obtain ⟨y0,l1,p1,h0,g,e0⟩ := succRun g
  obtain ⟨y1,l2,p2,h1,g,e1⟩ := succRun g
  obtain ⟨y2,l3,p3,h2,g,e2⟩ := succRun g
  obtain ⟨eq,hp⟩ := emptyRun g
  subst r
  cases w
  · refine contract ![y0 0,y0 1,y0 2,y2 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun _ => (h0.enter 0 rfl)
      · exact fun _ => (h0.enter 1 rfl)
      · exact fun _ => (h0.enter 2 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h2.exit 3 rfl)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((((((((h0.exit 1 rfl).trans (h1.enter 1 rfl).symm).trans (h1.exit 1 rfl)).trans (h2.enter 1 rfl).symm).trans (h2.vert 1 rfl)).trans (h2.enter 2 rfl)).trans (h1.exit 2 rfl).symm).trans (h1.vert 2 rfl)).trans (h1.enter 3 rfl)).trans (h0.exit 3 rfl).symm).trans (h0.vert 2 rfl).symm)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((h2.vert 3 rfl).trans (h2.enter 0 rfl)).trans (h1.exit 0 rfl).symm).trans (h1.enter 0 rfl)).trans (h0.exit 0 rfl).symm)
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y0 0 = X 0 := hA 0
      have g1 : y0 1 = X 0 := hA 1
      have g2 : y0 2 = X 0 := hA 2
      have g3 : y2 3 = X 0 := hA 3
      have g4 : l0 0 = X 0 := (h0.enter 0 rfl).symm.trans g0
      have g5 : l1 0 = X 0 := (h0.exit 0 rfl).symm.trans g0
      have g6 : l0 1 = X 0 := (h0.enter 1 rfl).symm.trans g1
      have g7 : l1 1 = X 0 := (h0.exit 1 rfl).symm.trans g1
      have g8 : l0 2 = X 0 := (h0.enter 2 rfl).symm.trans g2
      have g9 : y0 3 = X 0 := (h0.vert 2 rfl).symm.trans g2
      have g10 : l3 3 = X 0 := (h2.exit 3 rfl).symm.trans g3
      have g11 : y2 0 = X 0 := (h2.vert 3 rfl).symm.trans g3
      have g12 : y1 0 = X 0 := (h1.enter 0 rfl).trans g5
      have g13 : y1 1 = X 0 := (h1.enter 1 rfl).trans g7
      have g14 : l1 3 = X 0 := (h0.exit 3 rfl).symm.trans g9
      have g15 : l2 0 = X 0 := (h2.enter 0 rfl).symm.trans g11
      have g16 : l2 1 = X 0 := (h1.exit 1 rfl).symm.trans g13
      have g17 : y1 3 = X 0 := (h1.enter 3 rfl).trans g14
      have g18 : y2 1 = X 0 := (h2.enter 1 rfl).trans g16
      have g19 : y1 2 = X 0 := (h1.vert 2 rfl).trans g17
      have g20 : y2 2 = X 0 := (h2.vert 1 rfl).symm.trans g18
      have g21 : l2 2 = X 0 := (h1.exit 2 rfl).symm.trans g19
      exact (e0.mpr ⟨all4 X y0 g0 g1 g2 g9,(e1.mpr ⟨all4 X y1 g12 g13 g19 g17,(e2.mpr ⟨all4 X y2 g11 g18 g20 g3,hp⟩)⟩)⟩)
  · refine contract ![y2 0,y2 1,y2 2,y0 3] ⟨?_,?_,?_,?_⟩ ?_
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (h0.enter 3 rfl)
    · intro i; fin_cases i
      · exact fun _ => (h2.exit 0 rfl)
      · exact fun _ => (h2.exit 1 rfl)
      · exact fun _ => (h2.exit 2 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun _ => (h2.vert 0 rfl)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun _ => (((((((((((h2.vert 2 rfl).trans (h2.enter 3 rfl)).trans (h1.exit 3 rfl).symm).trans (h1.vert 3 rfl)).trans (h1.vert 0 rfl)).trans (h1.vert 1 rfl)).trans (h1.enter 2 rfl)).trans (h0.exit 2 rfl).symm).trans (h0.vert 1 rfl).symm).trans (h0.vert 0 rfl).symm).trans (h0.vert 3 rfl).symm)
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro i; fin_cases i
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
      · exact fun h => ((by decide) : ¬ _ ) h |>.elim
    · intro hA
      have g0 : y2 0 = X 0 := hA 0
      have g1 : y2 1 = X 0 := hA 1
      have g2 : y2 2 = X 0 := hA 2
      have g3 : y0 3 = X 0 := hA 3
      have g4 : l3 0 = X 0 := (h2.exit 0 rfl).symm.trans g0
      have g5 : l3 1 = X 0 := (h2.exit 1 rfl).symm.trans g1
      have g6 : l3 2 = X 0 := (h2.exit 2 rfl).symm.trans g2
      have g7 : y2 3 = X 0 := (h2.vert 2 rfl).symm.trans g2
      have g8 : l0 3 = X 0 := (h0.enter 3 rfl).symm.trans g3
      have g9 : y0 0 = X 0 := (h0.vert 3 rfl).symm.trans g3
      have g10 : l2 3 = X 0 := (h2.enter 3 rfl).symm.trans g7
      have g11 : y0 1 = X 0 := (h0.vert 0 rfl).symm.trans g9
      have g12 : y1 3 = X 0 := (h1.exit 3 rfl).trans g10
      have g13 : y0 2 = X 0 := (h0.vert 1 rfl).symm.trans g11
      have g14 : y1 0 = X 0 := (h1.vert 3 rfl).symm.trans g12
      have g15 : l1 2 = X 0 := (h0.exit 2 rfl).symm.trans g13
      have g16 : y1 1 = X 0 := (h1.vert 0 rfl).symm.trans g14
      have g17 : y1 2 = X 0 := (h1.enter 2 rfl).trans g15
      exact (e0.mpr ⟨all4 X y0 g9 g11 g13 g3,(e1.mpr ⟨all4 X y1 g14 g16 g17 g12,(e2.mpr ⟨all4 X y2 g0 g1 g2 g7,hp⟩)⟩)⟩)

end HamDecomp.Strip
end
