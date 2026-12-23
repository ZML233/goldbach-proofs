import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4P3K1Case2B

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

private lemma p3_kill (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {a b c d : V} (P : P3Path G_p a b c d) (h : G_p.isCriticalEdge a b) : False := by
  obtain ⟨x,y,Q⟩ := p3_flip G G_p hG hP4 P h
  by_cases k : G_p.isCriticalEdge b c
  · obtain ⟨x',y',R⟩ := p3_flip G G_p hG hP4 P.rev (G_p.isCriticalEdge_symm k)
    exact p3_case2B P Q R h k
  exact p3_case2A P Q hP4 h k

theorem no_P4_P3_K1 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {a b c d : V} (hnod : ([a,b,c,d] : List V).Nodup)
    (hdeg7 : G_p.deg a = 7 ∧ G_p.deg b = 7 ∧ G_p.deg c = 7 ∧ G_p.deg d = 7)
    (hab : G_p.toPlaneTri.adj a b) (hbc : G_p.toPlaneTri.adj b c)
    (hno_ac : ¬ G_p.toPlaneTri.adj a c) (hno_ad : ¬ G_p.toPlaneTri.adj a d)
    (hno_bd : ¬ G_p.toPlaneTri.adj b d) (hno_cd : ¬ G_p.toPlaneTri.adj c d) : False := by
  have P : P3Path G_p a b c d := ⟨hnod,hdeg7,hab,hbc,hno_ac,hno_ad,hno_bd,hno_cd⟩
  simp at hnod
  rcases G_p.rule_isolated (by omega) (by omega) (by omega) (by omega) (by omega)
    hnod.1.1 hnod.1.2.1 hnod.1.2.2 hnod.2.1.1 hnod.2.1.2 hnod.2.2
    hab hbc hno_ac hno_ad hno_bd hno_cd with h | h
  · exact p3_kill G G_p hG hP4 P h
  · exact p3_kill G G_p hG hP4 P.rev (G_p.isCriticalEdge_symm h)

end Conjectures.ArxivProblems.TriangularMinusOneAux
