import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4P3K1

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


open scoped Sym2

private lemma p4_no_two_step (G : HomotopyDiskPlane D V) (B : PhysPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (hP : B.toPlaneTri.totalP = 4)
    (h7 : ∀ v ∈ B.posVerts, B.deg v = 7) (hcard : B.posVerts.card = 4)
    {a b c : V} (ha : a ∈ B.posVerts) (hb : b ∈ B.posVerts) (hc : c ∈ B.posVerts)
    (hab : B.toPlaneTri.adj a b) (hbc : B.toPlaneTri.adj b c) (hac : a ≠ c) : False := by
  have nab := p3_ne (G := B) hab
  have nbc := p3_ne (G := B) hbc
  obtain ⟨d,hd,hn⟩ : ∃ d ∈ B.posVerts, d ∉ ({a,b,c} : Finset V) := by
    by_contra! h
    have := Finset.card_le_card (show B.posVerts ⊆ {a,b,c} from fun v hv => h v hv)
    simp [nab,hac,nbc,hcard] at this
  simp at hn
  have he : B.posVerts = {b,a,c,d} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,ha,hb,hc,hd]
    · simp [hcard,nab.symm,hac,nbc,Ne.symm hn.1,Ne.symm hn.2.1,Ne.symm hn.2.2]
  have hnod : [a,b,c,d].Nodup := by simp [nab,hac,nbc,Ne.symm hn.1,Ne.symm hn.2.1,Ne.symm hn.2.2]
  have hdeg := And.intro (h7 a ha) (And.intro (h7 b hb) (And.intro (h7 c hc) (h7 d hd)))
  have tri := (B.cor_bounds.2.2.2 (by omega)).2.2
  have hs : ∀ {u v}, B.toPlaneTri.adj u v → B.toPlaneTri.adj v u := fun h => B.toPlaneTri.adj_symm h
  have pos : ∀ z ∈ B.posVerts, 1 ≤ B.toPlaneTri.defc z := by
    intro z hz; unfold PlaneTri.defc; rw [h7 z hz]; norm_num
  have noac := tri c b a (pos c hc) (pos b hb) (pos a ha) (hs hbc) (hs hab)
  by_cases bd : B.toPlaneTri.adj b d
  · exact no_P4_K13 G B hG hP
      (by simp [nab.symm,nbc,hac,Ne.symm hn.1,Ne.symm hn.2.1,Ne.symm hn.2.2])
      ⟨h7 _ hb,h7 _ ha,h7 _ hc,h7 _ hd⟩ he (hs hab) hbc bd noac
      (tri d b a (pos d hd) (pos b hb) (pos a ha) (hs bd) (hs hab))
      (tri d b c (pos d hd) (pos b hb) (pos c hc) (hs bd) hbc)
  by_cases ad : B.toPlaneTri.adj a d
  · by_cases cd : B.toPlaneTri.adj c d
    · exact no_P4_C4 G B hG hP hnod hdeg hab hbc cd (hs ad) noac bd
    · exact no_P4_P4 G B hG hP
        (by simp [nbc.symm,hac.symm,nab.symm,Ne.symm hn.1,Ne.symm hn.2.1,Ne.symm hn.2.2])
        ⟨h7 _ hc,h7 _ hb,h7 _ ha,h7 _ hd⟩ (hs hbc) (hs hab) ad (noac ∘ hs) cd bd
  by_cases cd : B.toPlaneTri.adj c d
  · exact no_P4_P4 G B hG hP hnod hdeg hab hbc cd noac ad bd
  exact no_P4_P3_K1 G B hG hP hnod hdeg hab hbc noac ad bd cd

theorem totalP_ne_four (G : HomotopyDiskPlane D V) (B : PhysPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : G.toPlaneTri.totalP ≠ 4 := by
  intro hP
  rw [hG] at hP
  have h7 : ∀ z ∈ B.posVerts, B.deg z = 7 := by
    intro z hz
    have hlo := B.mem_posVerts_iff.mp hz
    have hup := (B.cor_bounds.2.2.2 (by omega)).1 z
    unfold PlaneTri.defc at hup
    have hne : B.deg z ≠ 8 := no_P4_deg8 G B hG hP
    omega
  have hcard : B.posVerts.card = 4 := by
    have h := B.sum_defc_posVerts_eq_totalP
    rw [hP, Finset.sum_congr rfl (fun z hz => show B.toPlaneTri.defc z = 1 by
      unfold PlaneTri.defc; rw [h7 z hz]; norm_num)] at h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    omega
  have he := inducedEdges_lower B B.posVerts
  rw [B.sum_defc_posVerts_eq_totalP,hP] at he
  obtain ⟨e,he,f,hf,hef⟩ := Finset.one_lt_card.mp
    (show 1 < (inducedEdges B.toPlaneTri B.posVerts).card by omega)
  obtain ⟨a,ha,b,hb,nab,hab,rfl⟩ := (mem_inducedEdges_iff _ _).mp he
  obtain ⟨c,hc,d,hd,ncd,hcd,rfl⟩ := (mem_inducedEdges_iff _ _).mp hf
  have hs : ∀ {u v}, B.toPlaneTri.adj u v → B.toPlaneTri.adj v u := fun h => B.toPlaneTri.adj_symm h
  have uniq : ∀ {u v w : V}, u ∈ B.posVerts → v ∈ B.posVerts → w ∈ B.posVerts →
      B.toPlaneTri.adj u v → B.toPlaneTri.adj u w → v = w :=
    fun hu hv hw h1 h2 => Classical.byContradiction
      (p4_no_two_step G B hG hP h7 hcard hv hu hw (hs h1) h2)
  have ac : a ≠ c := by
    rintro rfl; exact hef (by rw [uniq ha hb hd hab hcd])
  have ad : a ≠ d := by
    rintro rfl; exact hef (by rw [uniq ha hb hc hab (hs hcd), Sym2.eq_swap])
  have bc : b ≠ c := by
    rintro rfl; exact hef (by rw [uniq hb ha hd (hs hab) hcd, Sym2.eq_swap])
  have bd : b ≠ d := by
    rintro rfl; exact hef (by rw [uniq hb ha hc (hs hab) (hs hcd)])
  exact no_P4_2K2 G B hG hP (by simp [nab,ac,ad,bc,bd,ncd])
    ⟨h7 a ha,h7 b hb,h7 c hc,h7 d hd⟩ hab hcd
    (fun h => bc (uniq ha hb hc hab h)) (fun h => bd (uniq ha hb hd hab h))
    (fun h => ac (uniq hb ha hc (hs hab) h)) (fun h => ad (uniq hb ha hd (hs hab) h))

theorem totalP_le_three (G : HomotopyDiskPlane D V) (B : PhysPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : G.toPlaneTri.totalP ≤ 3 := by
  have := totalP_le_four G B hG
  have := totalP_ne_four G B hG
  omega

end Conjectures.ArxivProblems.TriangularMinusOneAux
