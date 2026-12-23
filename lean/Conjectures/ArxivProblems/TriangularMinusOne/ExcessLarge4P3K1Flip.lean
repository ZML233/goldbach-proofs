import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4P3K1Case1

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


structure P3Path (G : PhysPlane D V) (a b c d : V) : Prop where
  nod : [a,b,c,d].Nodup
  deg : G.deg a = 7 ∧ G.deg b = 7 ∧ G.deg c = 7 ∧ G.deg d = 7
  ab : G.toPlaneTri.adj a b
  bc : G.toPlaneTri.adj b c
  ac : ¬ G.toPlaneTri.adj a c
  ad : ¬ G.toPlaneTri.adj a d
  bd : ¬ G.toPlaneTri.adj b d
  cd : ¬ G.toPlaneTri.adj c d

lemma P3Path.rev {G : PhysPlane D V} {a b c d : V} (P : P3Path G a b c d) :
    P3Path G c b a d := by
  have h := P.nod
  simp at h
  refine ⟨by simp; grind, ⟨P.deg.2.2.1, P.deg.2.1, P.deg.1, P.deg.2.2.2⟩,
    G.toPlaneTri.adj_symm P.bc, G.toPlaneTri.adj_symm P.ab, P.ac ∘ G.toPlaneTri.adj_symm,
    P.cd, P.bd, P.ad⟩

lemma P3Pair.rev {H : HomotopyDiskPlane D V} {c d x y : V} (P : P3Pair H c d x y) :
    P3Pair H d c y x :=
  ⟨P.cd.symm, P.xy.symm, P.dd, P.dc, P.dy, P.dx, fun w hw =>
    or_left_comm.mp ((P.only w hw).imp_right (Or.imp_right Or.symm)),
    P.apart ∘ H.toPlaneTri.adj_symm, P.dyEdge, P.cx⟩

lemma P3Pair.gap {H : HomotopyDiskPlane D V} {c d x y : V} (P : P3Pair H c d x y)
    {e : D} (hev : H.T.vert e = c) (heh : H.T.head e = x)
    {z : V} (hcz : H.toPlaneTri.adj c z) (hdz : H.toPlaneTri.adj d z) :
    z = nbr7 H.T e 2 ∨ z = nbr7 H.T e 5 := by
  obtain ⟨f, hfv, hfh⟩ := P.dyEdge
  obtain ⟨s, hsv, hsh⟩ := hcz
  obtain ⟨t, htv, hth⟩ := H.toPlaneTri.adj_symm hdz
  have hmin : IsShortestDartPath H.T c d [s,t] := by
    refine ⟨⟨by simp, fun ⟨i, hi⟩ => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [hsh, htv]⟩, hsv, hth, fun Q hQ hQs hQe => ?_⟩
    by_contra! hlt
    have hlen : Q.length = 1 := by have := List.length_pos_of_ne_nil hQ.1; simp at hlt; omega
    match Q, hlen with
    | [q], _ => exact P.apart ⟨q, hQs, hQe⟩
  have hc := P.dc
  have hd := P.dd
  have hx := P.dx
  have hy := P.dy
  have hs := (lemma_strip H c d x y P.cd (fun h => by rw [h] at hc; omega)
    (fun h => by rw [h] at hc; omega) (fun h => by rw [h] at hd; omega)
    (fun h => by rw [h] at hd; omega) P.xy hc hd hx hy P.only e f hev heh hfv hfh [s,t] hmin).2.2.2
  rcases hs with ⟨h, _⟩ | ⟨h, _⟩
  · right; exact hsh.symm.trans (congrArg H.T.head h.symm)
  · left; exact hsh.symm.trans (congrArg H.T.head h.symm)

def P3Gap (G : PhysPlane D V) (c d x : V) : Prop :=
  ∀ e : D, G.T.vert e = c → G.T.head e = x → ∀ z,
    G.toPlaneTri.adj c z → G.toPlaneTri.adj d z →
      z = nbr7 G.T e 2 ∨ z = nbr7 G.T e 5

structure P3Data (G : PhysPlane D V) (a b c d x y : V) : Prop where
  negx : G.deg x < 6
  negy : G.deg y < 6
  cx : G.toPlaneTri.adj c x
  dy : G.toPlaneTri.adj d y
  neg : ∀ z, G.deg z < 6 → z = x ∨ z = y ∨ (G.toPlaneTri.adj a z ∧ G.toPlaneTri.adj b z)
  four : ∀ z, G.deg z = 4 → z = x ∨ z = y
  gapC : P3Gap G c d x
  gapD : P3Gap G d c y

private lemma p3_gap_transfer (G : PhysPlane D V) (H : HomotopyDiskPlane D V)
    {c d x y : V} (P : P3Pair H c d x y)
    (hc : ∀ z, G.toPlaneTri.adj c z → H.toPlaneTri.adj c z)
    (hd : ∀ z, G.toPlaneTri.adj d z → H.toPlaneTri.adj d z)
    (hv : ∀ e, G.T.vert e = c → H.T.vert e = G.T.vert e)
    (hh : ∀ e, G.T.vert e = c → H.T.head e = G.T.head e)
    (hr : ∀ n e, G.T.vert e = c → H.T.rotVInv^[n] e = G.T.rotVInv^[n] e) :
    P3Gap G c d x := by
  intro e he hx z hcz hdz
  have heq : ∀ i, nbr7 H.T e i = nbr7 G.T e i := by
    intro i
    unfold nbr7
    rw [hr _ _ he, hh _ (by rw [vert_rotVInv_iter, he])]
  have := P.gap ((hv e he).trans he) ((hh e he).trans hx) (hc z hcz) (hd z hdz)
  rwa [heq, heq] at this

theorem p3_flip (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) (hP4 : G_p.toPlaneTri.totalP = 4)
    {a b c d : V} (P : P3Path G_p a b c d) (hc_ab : G_p.isCriticalEdge a b) :
    ∃ x y, P3Data G_p a b c d x y := by
  have hnod := P.nod
  have hdeg7 := P.deg
  have hdeg4 : ∀ x : V, 4 ≤ G_p.deg x := G_p.deg_ge_four
  have hn := hnod; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn
  have h_ab : a ≠ b := fun h => hn.1 (Or.inl h)
  have h_ac : a ≠ c := fun h => hn.1 (Or.inr (Or.inl h))
  have h_ad : a ≠ d := fun h => hn.1 (Or.inr (Or.inr h))
  have h_bc : b ≠ c := fun h => hn.2.1 (Or.inl h)
  have h_bd : b ≠ d := fun h => hn.2.1 (Or.inr h)
  have h_cd : c ≠ d := hn.2.2.1
  obtain ⟨dab, hab_v, hab_h, hpa, hpb, hLa, hRa⟩ := crit_dart G_p hc_ab
  set oL := G_p.toPlaneTri.oppLeft dab
  set oR := G_p.toPlaneTri.oppRight dab
  have hne_abcd_neg : ∀ x : V, G_p.deg x < 6 → x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := fun x hx =>
    ⟨fun h => by rw [h] at hx; omega, fun h => by rw [h] at hx; omega,
     fun h => by rw [h] at hx; omega, fun h => by rw [h] at hx; omega⟩
  have hnoL := hne_abcd_neg oL hLa
  have hnoR := hne_abcd_neg oR hRa
  -- Flip `a-b` -> `G'`.
  obtain ⟨G', hG'_P2, hG'_deg4, hG'_deg, hG'_out, hG'_adj, hG'_nadj, hG'_tw, hG'_v⟩ :=
    flip_one_crit_ext G G_p hG hP4 (d := dab) ⟨hpa, hpb, hLa, hRa⟩
  rw [hab_v, hab_h] at hG'_adj
  have hG'_d_eq : ∀ x : V, (G'.deg x : ℤ) = (G_p.deg x : ℤ) -
      (if x = a ∨ x = b then 1 else 0) + (if x = oL ∨ x = oR then 1 else 0) := fun x => by
    have h1 := hG'_deg x; rw [hab_v, hab_h] at h1; exact h1
  have hG'_c : G'.deg c = 7 := by
    have h1 := hG'_d_eq c
    simp only [h_ac.symm, h_bc.symm, hnoL.2.2.1.symm, hnoR.2.2.1.symm, or_self, ite_false] at h1; omega
  have hG'_d : G'.deg d = 7 := by
    have h1 := hG'_d_eq d
    simp only [h_ad.symm, h_bd.symm, hnoL.2.2.2.symm, hnoR.2.2.2.symm, or_self, ite_false] at h1; omega
  have hG'_deg5 := no_deg4_after_flip G' hG'_P2 hG'_deg4 h_cd hG'_c hG'_d
  have hrot_iter_G' : ∀ (n : ℕ) (e : D), G_p.T.vert e ≠ a → G_p.T.vert e ≠ b →
      G_p.T.vert e ≠ oL → G_p.T.vert e ≠ oR → G'.T.rotVInv^[n] e = G_p.T.rotVInv^[n] e :=
    fun n e h1 h2 h3 h4 => flip_rotVInv_iter_eq G_p G' hG'_out hG'_tw n e
      (by rwa [hab_v]) (by rwa [hab_h]) h3 h4
  have hhead_G' : ∀ e : D, G_p.T.vert e ≠ a → G_p.T.vert e ≠ b → G'.T.head e = G_p.T.head e := fun e h1 h2 => by
    unfold DartTri.head; rw [hG'_tw e, hG'_v (G_p.T.twin e)]
    have ht1 : G_p.T.twin e ≠ dab := fun h => h2 (by
      have := congrArg G_p.T.head h; unfold DartTri.head at this; rw [G_p.T.twin_invol] at this; exact this.trans hab_h)
    have ht2 : G_p.T.twin e ≠ G_p.T.twin dab := fun h => h1 (by
      have := congrArg G_p.T.head h; unfold DartTri.head at this; rw [G_p.T.twin_invol, G_p.T.twin_invol] at this; exact this.trans hab_v)
    simp [ht1, ht2]
  have hvert_G' : ∀ e : D, G_p.T.vert e ≠ a → G_p.T.vert e ≠ b → G'.T.vert e = G_p.T.vert e := fun e h1 h2 => by
    rw [hG'_v e]
    simp [show e ≠ dab from fun h => h1 (h ▸ hab_v), show e ≠ G_p.T.twin dab from fun h => h2 (h ▸ hab_h)]
  have hneg : ∀ z, G'.deg z = 5 → G_p.deg z < 6 := by
    intro z hz
    have ht := hG'_d_eq z
    split_ifs at ht <;> first | omega | (rcases ‹z = a ∨ z = b› with rfl | rfl <;> omega)
  have hfour : ∀ z, G_p.deg z = 4 → G'.deg z = 5 := by
    intro z hz
    have ht := hG'_d_eq z
    have := hG'_deg5 z
    split_ifs at ht <;> omega
  have hc := fun z => hG'_adj c z (Or.inl h_ac.symm) (Or.inl h_bc.symm)
  have hd := fun z => hG'_adj d z (Or.inl h_ad.symm) (Or.inl h_bd.symm)
  have hnc := fun z => hG'_nadj c z (Or.inl hnoL.2.2.1.symm) (Or.inl hnoR.2.2.1.symm)
  have hnd := fun z => hG'_nadj d z (Or.inl hnoL.2.2.2.symm) (Or.inl hnoR.2.2.2.symm)
  obtain ⟨x, y, Q⟩ := p3_pair_of_flip G_p G' h_cd hdeg7.2.2.1 hdeg7.2.2.2 P.cd
    (hnc d P.cd) hG'_c hG'_d hG'_P2 hG'_deg5 hneg hfour hc hd
  have hex : ∀ z, G'.deg z = 5 → z = x ∨ z = y := by
    intro z hz
    rcases Q.only z (by omega) with rfl | rfl | h | h
    · omega
    · omega
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨x, y, hneg x Q.dx, hneg y Q.dy, Classical.byContradiction fun h => hnc x h Q.cx,
    Classical.byContradiction fun h => hnd y h Q.dyEdge, ?_, fun z hz => hex z (hfour z hz), ?_, ?_⟩
  · intro z hz
    by_cases h : z = oL ∨ z = oR
    · right; right
      rcases h with rfl | rfl
      · exact ⟨hab_v ▸ G_p.toPlaneTri.adj_vert_oppLeft dab, hab_h ▸ G_p.toPlaneTri.adj_head_oppLeft dab⟩
      · exact ⟨hab_v ▸ G_p.toPlaneTri.adj_vert_oppRight dab, hab_h ▸ G_p.toPlaneTri.adj_head_oppRight dab⟩
    have ht := hG'_d_eq z
    rw [if_neg h] at ht
    have := hG'_deg5 z
    exact (hex z (by split_ifs at ht <;> omega)).imp_right Or.inl
  · apply p3_gap_transfer G_p G' Q hc hd
    · exact fun e he => hvert_G' e (he ▸ h_ac.symm) (he ▸ h_bc.symm)
    · exact fun e he => hhead_G' e (he ▸ h_ac.symm) (he ▸ h_bc.symm)
    · exact fun n e he => hrot_iter_G' n e (he ▸ h_ac.symm) (he ▸ h_bc.symm)
        (he ▸ hnoL.2.2.1.symm) (he ▸ hnoR.2.2.1.symm)
  · apply p3_gap_transfer G_p G' Q.rev hd hc
    · exact fun e he => hvert_G' e (he ▸ h_ad.symm) (he ▸ h_bd.symm)
    · exact fun e he => hhead_G' e (he ▸ h_ad.symm) (he ▸ h_bd.symm)
    · exact fun n e he => hrot_iter_G' n e (he ▸ h_ad.symm) (he ▸ h_bd.symm)
        (he ▸ hnoL.2.2.2.symm) (he ▸ hnoR.2.2.2.symm)

end Conjectures.ArxivProblems.TriangularMinusOneAux
