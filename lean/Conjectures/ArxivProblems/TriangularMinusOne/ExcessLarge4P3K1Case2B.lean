import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4P3K1Case2A

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


variable {G : PhysPlane D V} {a b c d x y z : V}

/-- A negative vertex cannot see all four positives. The two tips
of its edge to the isolated positive would be two further neighbors. -/
private lemma p3_not_all (P : P3Path G a b c d) (hz : G.deg z < 6)
    (ha : G.toPlaneTri.adj a z) (hb : G.toPlaneTri.adj b z)
    (hc : G.toPlaneTri.adj c z) (hd : G.toPlaneTri.adj d z) : False := by
  have hs : ∀ {u v}, G.toPlaneTri.adj u v → G.toPlaneTri.adj v u := fun h => G.toPlaneTri.adj_symm h
  obtain ⟨e,hv,hh⟩ := hd
  have hl := G.toPlaneTri.adj_vert_oppLeft e
  have hr := G.toPlaneTri.adj_vert_oppRight e
  have hl' := G.toPlaneTri.adj_head_oppLeft e
  have hr' := G.toPlaneTri.adj_head_oppRight e
  rw [hv] at hl hr
  rw [hh] at hl' hr'
  have hne : ∀ w, G.toPlaneTri.adj d w → w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d := by
    intro w h
    exact ⟨fun h' => P.ad (hs (h' ▸ h)), fun h' => P.bd (hs (h' ▸ h)),
      fun h' => P.cd (hs (h' ▸ h)), (p3_ne (G := G) h).symm⟩
  have hn := P.nod
  simp at hn
  have hLR := G.toSimplePlaneTri.oppLeft_ne_oppRight G.deg_ge_four e
  have hcard := card_nbrs_le_deg' G (v := z)
    (S := {G.toPlaneTri.oppLeft e, G.toPlaneTri.oppRight e, a,b,c,d}) (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h | h | h <;> rw [h]
      · exact hl'
      · exact hr'
      · exact hs ha
      · exact hs hb
      · exact hs hc
      · exact hs ⟨e,hv,hh⟩)
  simp [hLR,hne _ hl,hne _ hr,hn] at hcard
  omega

lemma p3_d_only (P : P3Path G a b c d) (Q : P3Data G a b c d x y)
    {x' y' : V} (R : P3Data G c b a d x' y')
    (hz : G.deg z < 6) (hd : G.toPlaneTri.adj d z) : z = y := by
  rcases Q.neg z hz with h | h | ⟨ha,hb⟩
  · subst z
    exact ((Q.gapC.separate P.deg.2.2.1 Q.cx Q.cx hd).1 rfl).elim
  · exact h
  · rcases R.neg z hz with h | h | ⟨hc,_⟩
    · subst z
      exact ((R.gapC.separate P.deg.1 R.cx R.cx hd).1 rfl).elim
    · subst z
      exact ((R.gapD.separate P.deg.2.2.2 R.dy R.dy ha).1 rfl).elim
    · exact (p3_not_all P hz ha hb hc hd).elim

private lemma p3_critical_iff (h : G.isCriticalEdge b c) (Q : P3Data G a b c d x y)
    (P : P3Path G a b c d) (hz : G.toPlaneTri.adj c z) :
    G.deg z < 6 ↔ G.toPlaneTri.adj b z := by
  obtain ⟨e,hv,hh,_,_,hl,hr⟩ := h
  have hs : ∀ {u v}, G.toPlaneTri.adj u v → G.toPlaneTri.adj v u := fun h => G.toPlaneTri.adj_symm h
  have ht : ∀ w, G.deg w < 6 → G.toPlaneTri.adj c w → w ≠ x → G.toPlaneTri.adj a w ∧ G.toPlaneTri.adj b w := by
    intro w hw hcw hne
    rcases Q.neg w hw with he | he | he
    · exact (hne he).elim
    · subst w
      exact ((Q.gapD.separate P.deg.2.2.2 Q.dy Q.dy hcw).1 rfl).elim
    · exact he
  constructor
  · intro hneg
    by_contra hno
    have he : z = x := Classical.byContradiction fun hne => hno (ht z hneg hz hne).2
    subst z
    have hcL := G.toPlaneTri.adj_head_oppLeft e
    have hcR := G.toPlaneTri.adj_head_oppRight e
    have hbL := G.toPlaneTri.adj_vert_oppLeft e
    have hbR := G.toPlaneTri.adj_vert_oppRight e
    rw [hh] at hcL hcR
    rw [hv] at hbL hbR
    have haL := (ht _ hl hcL (fun h => hno (h ▸ hbL))).1
    have haR := (ht _ hr hcR (fun h => hno (h ▸ hbR))).1
    obtain ⟨i,hi⟩ := (adj_center_iff_nbr7' G.toSimplePlaneTri P.deg.2.1 hv a).mp (hs P.ab)
    have h1 : G.toPlaneTri.oppLeft e = nbr7 G.T e 6 :=
      oppLeft_eq_nbr7 G.toSimplePlaneTri P.deg.2.1 hv 0
    have h2 : G.toPlaneTri.oppRight e = nbr7 G.T e 1 :=
      oppRight_eq_nbr7 G.toSimplePlaneTri P.deg.2.1 hv 0
    rw [h1, ← hi, nbr7_adj_iff G.toSimplePlaneTri P.deg.2.1 hv] at haL
    rw [h2, ← hi, nbr7_adj_iff G.toSimplePlaneTri P.deg.2.1 hv] at haR
    have hi0 : i = 0 := (by decide : ∀ j : Fin 7, 6 = j+1 ∨ 6 = j+6 → 1 = j+1 ∨ 1 = j+6 → j = 0) i haL haR
    rw [hi0] at hi
    have hn := P.nod
    simp at hn
    exact hn.1.2.1 (hi.symm.trans hh)
  · intro hb
    rcases G.toSimplePlaneTri.common_nbr_of_adj_eq_opp hv hh hb hz with h | h <;> rw [h] <;> assumption


private def p3profile (t : ℤ) (i : Fin 7) : ℤ :=
  if i = 0 then t else if i = 1 ∨ i = 6 then 0 else 2

private lemma p3valid : P3StarValid 6 (p3profile 0) ∧ P3StarValid 6 (p3profile (-2)) := by
  unfold P3StarValid
  decide

private lemma p3profile_eq (G : PhysPlane D V) {v u : V} {e : D}
    (h7 : G.deg v = 7) (hv : G.T.vert e = v) (hu : G.T.head e = u)
    (W : V → ℤ) (t : ℤ) (h : W u = t)
    (hw : ∀ z, G.toPlaneTri.adj v z → z ≠ u → W z = if G.toPlaneTri.adj u z then 0 else 2) :
    (fun i => W (nbr7 G.T e i)) = p3profile t := by
  funext i
  have h0 : nbr7 G.T e 0 = u := hu
  by_cases hi : i = 0
  · subst i
    rw [h0, h]; rfl
  have hn : nbr7 G.T e i ≠ u := fun he => hi ((nbr7_inj G.toSimplePlaneTri h7 hv) (he.trans h0.symm))
  rw [hw _ (nbr7_adj_center' G.toSimplePlaneTri hv i) hn, ← h0,
    nbr7_adj_iff G.toSimplePlaneTri h7 hv, p3profile, ite_eq_right hi, zero_add, zero_add]
  split_ifs <;> rfl

private lemma p3_outer_ring (P : P3Path G a b c d) (Q : P3Data G a b c d x y)
    (hbc : G.isCriticalEdge b c) (W : V → ℤ)
    (hW : ∀ z, G.toPlaneTri.adj c z → W z =
      if z = y then -2 else if z = b ∨ G.deg z < 6 ∨ (G.toPlaneTri.adj d z ∧ G.toPlaneTri.adj z y)
        then 0 else 2)
    (z : V) (hz : G.toPlaneTri.adj c z) (hn : z ≠ b) :
    W z = if G.toPlaneTri.adj b z then 0 else 2 := by
  have hzy : z ≠ y := by
    intro h; subst z
    exact (Q.gapD.separate P.deg.2.2.2 Q.dy Q.dy hz).1 rfl
  have hf : ¬ (G.toPlaneTri.adj d z ∧ G.toPlaneTri.adj z y) := fun h =>
    (Q.gapD.separate P.deg.2.2.2 Q.dy h.1 hz).2 h.2
  rw [hW z hz, ite_eq_right hzy]
  simp only [hn, hf, false_or, or_false, p3_critical_iff hbc Q P hz]

theorem p3_case2B (P : P3Path G a b c d) (Q : P3Data G a b c d x y)
    {x' y' : V} (R : P3Data G c b a d x' y')
    (hab : G.isCriticalEdge a b) (hbc : G.isCriticalEdge b c) : False := by
  have heq := p3_d_only P Q R R.negy R.dy
  subst y'
  have hs : ∀ {u v}, G.toPlaneTri.adj u v → G.toPlaneTri.adj v u := fun h => G.toPlaneTri.adj_symm h
  have hdeg := P.deg
  have hn := P.nod
  simp at hn
  have hy := Q.negy
  have hya : y ≠ a := fun h => by rw [h] at hy; omega
  have hyb : y ≠ b := fun h => by rw [h] at hy; omega
  have hyc : y ≠ c := fun h => by rw [h] at hy; omega
  have hyd : y ≠ d := fun h => by rw [h] at hy; omega
  let S : V → Prop := fun z => z = a ∨ z = c ∨ z = d
  have hind : ∀ u v, S u → G.toPlaneTri.adj u v → ¬ S v := by
    rintro u v (rfl | rfl | rfl) h (rfl | rfl | rfl)
    all_goals first
      | exact p3_ne (G := G) h rfl
      | exact P.ac h | exact P.ad h | exact P.cd h
      | exact P.ac (hs h) | exact P.ad (hs h) | exact P.cd (hs h)
  let W : V → ℤ := fun z => if S z then 6 else if z = y then -2 else
    if z = b ∨ G.deg z < 6 ∨ (G.toPlaneTri.adj d z ∧ G.toPlaneTri.adj z y) then 0 else 2
  have hw : ∀ u, S u → ∀ z, G.toPlaneTri.adj u z → W z =
      if z = y then -2 else if z = b ∨ G.deg z < 6 ∨ (G.toPlaneTri.adj d z ∧ G.toPlaneTri.adj z y)
        then 0 else 2 := fun u hu z hz => ite_eq_right (hind u z hu hz)
  have ha : S a := Or.inl rfl
  have hc : S c := Or.inr (Or.inl rfl)
  have hd : S d := Or.inr (Or.inr rfl)
  have hWa : W a = 6 := ite_eq_left ha
  have hWc : W c = 6 := ite_eq_left hc
  have hWd : W d = 6 := ite_eq_left hd
  have hWb : W b = 0 := by rw [hw a ha b P.ab]; simp [hyb.symm]
  have hWy : W y = -2 := by rw [hw d hd y Q.dy]; simp
  have hstar : ∀ u, S u → ∃ e : D, G.T.vert e = u ∧ G.deg u = 7 ∧
      P3StarValid (W u) (fun i => W (nbr7 G.T e i)) := by
    rintro u (hu | hu | hu) <;> subst u
    · obtain ⟨e,hv,hh⟩ := P.ab
      refine ⟨e,hv,hdeg.1,?_⟩
      rw [hWa,p3profile_eq G hdeg.1 hv hh W 0 hWb
        (p3_outer_ring P.rev R (G.isCriticalEdge_symm hab) W (hw _ ha))]
      exact p3valid.1
    · obtain ⟨e,hv,hh⟩ := hs P.bc
      refine ⟨e,hv,hdeg.2.2.1,?_⟩
      rw [hWc,p3profile_eq G hdeg.2.2.1 hv hh W 0 hWb (p3_outer_ring P Q hbc W (hw _ hc))]
      exact p3valid.1
    · obtain ⟨e,hv,hh⟩ := Q.dy
      refine ⟨e,hv,hdeg.2.2.2,?_⟩
      have hdw : ∀ z, G.toPlaneTri.adj d z → z ≠ y → W z = if G.toPlaneTri.adj y z then 0 else 2 := by
        intro z hz hzy
        have hzb : z ≠ b := fun h => P.bd (hs (h ▸ hz))
        have h6 : ¬ G.deg z < 6 := fun h => hzy (p3_d_only P Q R h hz)
        have hiff : G.toPlaneTri.adj z y ↔ G.toPlaneTri.adj y z := ⟨hs,hs⟩
        rw [hw _ hd _ hz]
        simp only [hzb,hzy,h6,hz,hiff,false_or,true_and,ite_false]
      rw [hWd,p3profile_eq G hdeg.2.2.2 hv hh W (-2) hWy hdw]
      exact p3valid.2

  have hlo : ∀ z, -2 ≤ W z := by intro z; unfold W; split_ifs <;> omega
  have hnn : ∀ z, z ≠ y → 0 ≤ W z := by
    intro z hz; unfold W; rw [ite_eq_right hz]; split_ifs <;> omega
  have hup : ∀ z, ¬ S z → W z ≤ 2 := by
    intro z hz; unfold W; rw [ite_eq_right hz]; split_ifs <;> omega
  apply p3_star_contra G W S hstar
  · intro e h1 h2
    have h := hup _ h1
    have h' := hup _ h2
    have := hlo (G.toPlaneTri.oppLeft e)
    omega
  · intro e h1 h2
    have h := hup _ h1
    have h' := hup _ h2
    have hl := hlo (G.toPlaneTri.oppLeft e)
    have hr := hlo (G.toPlaneTri.oppRight e)
    by_cases he : G.toPlaneTri.oppLeft e = y
    · have := hnn _ (show G.toPlaneTri.oppRight e ≠ y from fun he' =>
        G.toSimplePlaneTri.oppLeft_ne_oppRight G.deg_ge_four e (he.trans he'.symm))
      omega
    · have := hnn _ he
      omega
  · intro z _ hz
    have h := hup z hz
    have hl := hlo (G.wNext z)
    have hr := hlo (G.wPrev z)
    omega
  · have hsub : ({a,c,d,y} : Finset V) ⊆ G.suppV := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      apply mem_suppV_of_ne6 G.toPlaneTri
      rcases hz with h | h | h | h <;> rw [h] <;> omega
    unfold PlaneTri.sigma
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · rw [Finset.sum_insert (by simp [hn,hya.symm]), Finset.sum_insert (by simp [hn,hyc.symm]),
        Finset.sum_pair hyd.symm]
      dsimp only
      rw [hWa,hWc,hWd,hWy]
      unfold PlaneTri.defc
      norm_num [hdeg]
      have hy' : (G.deg y : ℝ) ≤ 5 := by exact_mod_cast (show G.deg y ≤ 5 by omega)
      linarith
    · intro z _ hz
      have hzy : z ≠ y := fun h => hz (by simp [h])
      by_cases h6 : G.deg z < 6
      · have hnS : ¬ S z := fun h => hz (by rcases h with h | h | h <;> simp [h])
        have hwz : W z = 0 := by simp [W,hnS,hzy,h6]
        simp [hwz]
      · exact mul_nonneg (by dsimp only; exact_mod_cast hnn z hzy)
          (by exact_mod_cast (show 0 ≤ G.toPlaneTri.defc z by unfold PlaneTri.defc; omega))

end Conjectures.ArxivProblems.TriangularMinusOneAux
