import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4P3K1Flip

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


open scoped Sym2

variable {G : PhysPlane D V} {a b c d x y w f : V}

lemma p3_ne (h : G.toPlaneTri.adj x y) : x ≠ y := by
  obtain ⟨e, hv, hh⟩ := h
  exact fun he => G.no_loop e (hv.trans (he.trans hh.symm))

lemma P3Gap.separate (h : P3Gap G c d x) (hc : G.deg c = 7)
    (hx : G.toPlaneTri.adj c x) (hw : G.toPlaneTri.adj c w) (hd : G.toPlaneTri.adj d w) :
    w ≠ x ∧ ¬ G.toPlaneTri.adj w x := by
  obtain ⟨e, hev, heh⟩ := hx
  have h0 : nbr7 G.T e 0 = x := heh
  have aux : ∀ i : Fin 7, i = 2 ∨ i = 5 → nbr7 G.T e i ≠ x ∧ ¬ G.toPlaneTri.adj (nbr7 G.T e i) x := by
    intro i hi
    rw [← h0, nbr7_adj_iff G.toSimplePlaneTri hc hev, ne_eq, (nbr7_inj G.toSimplePlaneTri hc hev).eq_iff]
    rcases hi with rfl | rfl <;> decide
  rcases h e hev heh w hw hd with h2 | h5
  · rw [h2]; exact aux _ (Or.inl rfl)
  · rw [h5]; exact aux _ (Or.inr rfl)

lemma p3_common_le_two (h : G.toPlaneTri.adj a b)
    (h1 : G.toPlaneTri.adj a c) (h2 : G.toPlaneTri.adj b c)
    (h3 : G.toPlaneTri.adj a d) (h4 : G.toPlaneTri.adj b d)
    (h5 : G.toPlaneTri.adj a f) (h6 : G.toPlaneTri.adj b f)
    (hcd : c ≠ d) (hcf : c ≠ f) : d = f := by
  obtain ⟨e, hv, hh⟩ := h
  have hc := G.toSimplePlaneTri.common_nbr_of_adj_eq_opp hv hh h1 h2
  have hd := G.toSimplePlaneTri.common_nbr_of_adj_eq_opp hv hh h3 h4
  have hf := G.toSimplePlaneTri.common_nbr_of_adj_eq_opp hv hh h5 h6
  grind

lemma p3_common_link (hac : a ≠ c) (hn : ¬ G.toPlaneTri.adj a c)
    (hab : G.toPlaneTri.adj a b) (hcb : G.toPlaneTri.adj c b)
    (haf : G.toPlaneTri.adj a f) (hcf : G.toPlaneTri.adj c f)
    (hbf : b ≠ f) (h4 : ∀ z, G.deg z = 4 → ¬ (G.toPlaneTri.adj a z ∧ G.toPlaneTri.adj c z)) :
    G.toPlaneTri.adj b f := by
  obtain ⟨N, hN⟩ := exists_nbr_finset' G a
  let S := N.filter (G.toPlaneTri.adj c)
  have hs : ∀ z, z ∈ S ↔ G.toPlaneTri.adj a z ∧ G.toPlaneTri.adj c z :=
    fun z => by simp [S, hN]
  have sub : ({b,f} : Finset V) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (hs _).mpr ⟨hab,hcb⟩
    · exact (hs _).mpr ⟨haf,hcf⟩
  obtain ⟨hmax, h2, h3⟩ := G.lemma_common_neighbors hac hn S hs
  have hcard : ({b,f} : Finset V).card = 2 := by simp [hbf]
  have hmin := Finset.card_le_card sub
  by_cases h : S.card = 3
  · obtain ⟨u,m,v,he,_,_,_,hm,_⟩ := h3 h
    exact False.elim (h4 m hm ((hs m).mp (by simp [he])))
  obtain ⟨u,hu,v,hv,huv,ha⟩ := h2 (by omega)
  have heq : ({b,f} : Finset V) = S := Finset.eq_of_subset_of_card_le sub (by omega)
  simp only [← heq, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · exact ha
  · exact G.toPlaneTri.adj_symm ha
  · exact (huv rfl).elim

private lemma p3_witness_tip (P : P3Path G a b c d) (Q : P3Data G a b c d x y)
    (hab : G.isCriticalEdge a b) (hw : G.deg w = 6)
    (hbw : G.toPlaneTri.adj b w) (hcw : G.toPlaneTri.adj c w) (hdw : G.toPlaneTri.adj d w) :
    ∃ f, 6 ≤ G.deg f ∧ G.toPlaneTri.adj w f ∧ G.toPlaneTri.adj d f ∧ ¬ G.toPlaneTri.adj a f := by
  have hs : ∀ {u v}, G.toPlaneTri.adj u v → G.toPlaneTri.adj v u := fun h => G.toPlaneTri.adj_symm h
  obtain ⟨f, hwf, hdf, hnb⟩ : ∃ f, G.toPlaneTri.adj w f ∧ G.toPlaneTri.adj d f ∧
      ¬ G.toPlaneTri.adj b f := by
    obtain ⟨e, hv, hh⟩ := hdw
    have l := G.toPlaneTri.adj_vert_oppLeft e
    have r := G.toPlaneTri.adj_vert_oppRight e
    have l' := G.toPlaneTri.adj_head_oppLeft e
    have r' := G.toPlaneTri.adj_head_oppRight e
    rw [hv] at l r
    rw [hh] at l' r'
    by_cases h : G.toPlaneTri.adj b (G.toPlaneTri.oppLeft e)
    · refine ⟨_, r', r, fun h' => G.toSimplePlaneTri.oppLeft_ne_oppRight G.deg_ge_four e ?_⟩
      exact p3_common_le_two (G := G) hbw P.bc (hs hcw) h l' h' r'
        (fun he => P.cd (hs (he.symm ▸ l))) (fun he => P.cd (hs (he.symm ▸ r)))
    exact ⟨_, l', l, h⟩
  have hx := Q.gapC.separate P.deg.2.2.1 Q.cx hcw hdw
  have hy := Q.gapD.separate P.deg.2.2.2 Q.dy hdw hcw
  have h4 : ∀ z, G.deg z = 4 → ¬ G.toPlaneTri.adj w z := by
    intro z hz
    rcases Q.four z hz with rfl | rfl
    · exact hx.2
    · exact hy.2
  have haw : ¬ G.toPlaneTri.adj a w := by
    intro haw
    obtain ⟨e,hv,hh,_,_,hl,hr⟩ := hab
    rcases G.toSimplePlaneTri.common_nbr_of_adj_eq_opp hv hh haw hbw with h | h <;>
      rw [h] at hw <;> omega
  have hdeg := P.deg
  refine ⟨f, ?_, hwf, hdf, ?_⟩
  · by_contra! hn
    rcases Q.neg f hn with rfl | rfl | h
    · exact hx.2 hwf
    · exact hy.2 hwf
    · exact hnb h.2
  · intro haf
    exact hnb (p3_common_link (G := G) (fun h => by rw [← h] at hw; omega)
      haw P.ab (hs hbw) haf hwf (fun h => P.bd (hs (h.symm ▸ hdf)))
      (fun z hz h => h4 z hz h.2))


theorem p3_case2A (P : P3Path G a b c d) (Q : P3Data G a b c d x y)
    (hp : G.toPlaneTri.totalP = 4) (hab : G.isCriticalEdge a b)
    (hn : ¬ G.isCriticalEdge b c) : False := by
  have hdeg := P.deg
  obtain ⟨u, hu, hbf⟩ := G.noncritical_has_witness (by omega) (by omega) (by omega) P.bc hn
  obtain ⟨_,hbu,hcu⟩ := boundsFace_adj_pair G.toPlaneTri hbf
  have hs : ∀ {u v}, G.toPlaneTri.adj u v → G.toPlaneTri.adj v u := fun h => G.toPlaneTri.adj_symm h
  have hau : ¬ G.toPlaneTri.adj a u := by
    intro h
    obtain ⟨e,hv,hh,_,_,hl,hr⟩ := hab
    rcases G.toSimplePlaneTri.common_nbr_of_adj_eq_opp hv hh h hbu with he | he <;>
      rw [he] at hu <;> omega
  obtain ⟨v,hv,hav,hvopt⟩ : ∃ v, 6 ≤ G.deg v ∧ ¬ G.toPlaneTri.adj a v ∧
      ((v = u ∧ ¬ G.toPlaneTri.adj d u) ∨
       (G.toPlaneTri.adj d u ∧ G.toPlaneTri.adj u v ∧ G.toPlaneTri.adj d v)) := by
    by_cases h : G.toPlaneTri.adj d u
    · obtain ⟨v,hv,huv,hdv,hav⟩ := p3_witness_tip P Q hab hu hbu hcu h
      exact ⟨v,hv,hav,Or.inr ⟨h,huv,hdv⟩⟩
    exact ⟨u,hu.ge,hau,Or.inl ⟨rfl,h⟩⟩
  let X : Finset V := {v,u,a,b,c,d}
  have hpos : 4 ≤ ∑ z ∈ X, G.toPlaneTri.defc z := by
    have hsub : ({a,b,c,d} : Finset V) ⊆ X := by simp [X, Finset.insert_subset_iff]
    have hn := P.nod
    simp at hn
    have hlo := Finset.sum_le_sum_of_subset_of_nonneg (f := G.toPlaneTri.defc) hsub (by
      intro z hz hout
      simp only [X, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | h
      · unfold PlaneTri.defc; omega
      · unfold PlaneTri.defc; omega
      · exact (hout (by simpa only [Finset.mem_insert] using h)).elim)
    rw [Finset.sum_insert (by simp [hn]), Finset.sum_insert (by simp [hn]),
      Finset.sum_pair hn.2.2] at hlo
    unfold PlaneTri.defc at hlo ⊢
    omega
  have hlink : ∀ z ∈ X, z ≠ a → z ≠ u → G.toPlaneTri.adj u z ∨
      (z = d ∧ ∀ t ∈ X, ¬ G.toPlaneTri.adj d t) := by
    intro z hz hza hzu
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h | h | h
    · rw [h]; rcases hvopt with ⟨he,_⟩ | ⟨_,he,_⟩
      · exact (hzu (h.trans he)).elim
      · exact Or.inl he
    · exact (hzu h).elim
    · exact (hza h).elim
    · rw [h]; exact Or.inl (hs hbu)
    · rw [h]; exact Or.inl (hs hcu)
    · rw [h]
      rcases hvopt with ⟨he,hd⟩ | ⟨hd,_⟩
      · refine Or.inr ⟨rfl, ?_⟩
        intro t ht hadj
        simp only [X, he, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hd hadj
        · exact hd hadj
        · exact P.ad (hs hadj)
        · exact P.bd (hs hadj)
        · exact P.cd (hs hadj)
        · exact p3_ne (G := G) hadj rfl
      · exact Or.inl (hs hd)
  have atU : ∀ z ∈ X, G.toPlaneTri.adj u z →
      ∃ t ∈ X, G.toPlaneTri.adj u t ∧ G.toPlaneTri.adj z t := by
    intro z hz huz
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h | h | h <;> rw [h] at huz ⊢
    · rcases hvopt with ⟨he,_⟩ | ⟨hd,_,hdv⟩
      · exact (p3_ne (G := G) huz he.symm).elim
      · exact ⟨d,by simp [X],hs hd,hs hdv⟩
    · exact (p3_ne (G := G) huz rfl).elim
    · exact (hau (hs huz)).elim
    · exact ⟨c,by simp [X],hs hcu,P.bc⟩
    · exact ⟨b,by simp [X],hs hbu,hs P.bc⟩
    · rcases hvopt with ⟨_,hd⟩ | ⟨_,huv,hdv⟩
      · exact (hd (hs huz)).elim
      · exact ⟨v,by simp [X],huv,hdv⟩
  have atA : ∀ z ∈ X, G.toPlaneTri.adj a z → z = b := by
    intro z hz haz
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hav haz).elim
    · exact (hau haz).elim
    · exact (p3_ne (G := G) haz rfl).elim
    · rfl
    · exact (P.ac haz).elim
    · exact (P.ad haz).elim
  have h := G.lemma_binary_edges X {s(a,b)} (by
    rintro e ⟨hl,hr,hL,hR⟩
    have he : G.toPlaneTri.adj (G.T.vert e) (G.T.head e) := ⟨e,rfl,rfl⟩
    rw [Finset.mem_singleton]
    by_cases h1 : G.T.vert e = a
    · rw [h1] at he; rw [h1, atA _ hr he]
    by_cases h2 : G.T.head e = a
    · rw [h2] at he; rw [h2, atA _ hl (hs he), Sym2.eq_swap]
    exfalso
    have bad : ∀ t ∈ X, G.toPlaneTri.adj (G.T.vert e) t → G.toPlaneTri.adj (G.T.head e) t → False := by
      intro t ht hvt hht
      rcases G.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := e) rfl rfl hvt hht with h | h
      · exact hL (h ▸ ht)
      · exact hR (h ▸ ht)
    by_cases h3 : G.T.vert e = u
    · rw [h3] at he
      obtain ⟨t,ht,hut,hht⟩ := atU _ hr he
      exact bad _ ht (by rwa [h3]) hht
    by_cases h4 : G.T.head e = u
    · rw [h4] at he
      obtain ⟨t,ht,hut,hvt⟩ := atU _ hl (hs he)
      exact bad _ ht hvt (by rwa [h4])
    rcases hlink _ hl h1 h3 with hv | ⟨hv,hne⟩
    · rcases hlink _ hr h2 h4 with hh | ⟨hh,hne⟩
      · exact bad u (by simp [X]) (hs hv) (hs hh)
      · rw [hh] at he; exact hne _ hl (hs he)
    · rw [hv] at he; exact hne _ hr he)
  rw [Finset.card_singleton] at h
  omega

end Conjectures.ArxivProblems.TriangularMinusOneAux
