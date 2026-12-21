import Conjectures.AntimagicGraphs.RegularGraphsComplete.ComponentGeometry

namespace AntimagicResearch.Regular
open SimpleGraph Finset

theorem regular_of_connected (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hd : 0<d) (hreg : G.IsRegularOfDegree d)
    (hconnected : ∀ (W : Type) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], H.Connected →
        H.IsRegularOfDegree d → IsAntimagic H) : IsAntimagic G := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI : ∀ C : G.ConnectedComponent, Fintype C := fun C => Fintype.ofFinite C
  letI : ∀ C : G.ConnectedComponent, DecidableRel C.toSimpleGraph.Adj :=
    fun C u v => inferInstanceAs (Decidable (G.Adj u.val v.val))
  have H (C : G.ConnectedComponent) : IsAntimagic C.toSimpleGraph :=
    hconnected C C.toSimpleGraph C.connected_toSimpleGraph (comp_regular G C hreg)
  choose f hf hinj using H
  choose r hr using fun C => exists_rank C.toSimpleGraph (f C) (hf C)
  let κ := Fintype.equivFin G.ConnectedComponent
  let b (i : Fin (Fintype.card G.ConnectedComponent)) := (κ.symm i).toSimpleGraph.edgeFinset.card
  have hb (C : G.ConnectedComponent) : b (κ C) = C.toSimpleGraph.edgeFinset.card :=
    congrArg (fun D : G.ConnectedComponent => D.toSimpleGraph.edgeFinset.card) (κ.symm_apply_apply C)
  let localS : (Σ C : G.ConnectedComponent, C.toSimpleGraph.edgeSet) ≃ Σ i, Fin (b i) :=
    Equiv.sigmaCongr κ (fun C => (r C).trans (finCongr (hb C).symm))
  let t : G.edgeSet ≃ Fin (∑ i,b i) :=
    (G.edgeSetEquivSigmaConnectedComponent.trans localS).trans finSigmaFinEquiv
  have hcard : (∑ i,b i) = G.edgeFinset.card := by
    simpa only [Fintype.card_fin,← G.edgeFinset_card] using (Fintype.card_congr t).symm
  let R := t.trans (finCongr hcard)
  let F := ofRank G R
  have edge_formula (C : G.ConnectedComponent) (e : C.toSimpleGraph.edgeSet) :
      F (edgeIncl G C e.val) = edgePrefix b (κ C) + f C e.val := by
    rw [← comp_edgeIncl G e]
    change ofRank G R _ = _
    rw [ofRank_apply]
    change (t (G.edgeSetEquivSigmaConnectedComponent.symm ⟨C,e⟩)).val+1 = _
    simp only [t,Equiv.trans_apply,Equiv.apply_symm_apply,localS]
    change ((finSigmaFinEquiv ⟨κ C,((r C) e).cast (hb C).symm⟩ : Fin (∑ i,b i)) : ℕ)+1 = _
    rw [sigma_rank_val,Fin.val_cast,Nat.add_assoc,hr C e]
  let w (v : V) := ∑ e ∈ G.incidenceFinset v, F e
  let a (C : G.ConnectedComponent) (u : C) := ∑ e ∈ C.toSimpleGraph.incidenceFinset u, f C e
  have w_eq (C : G.ConnectedComponent) (u : C) :
      w u.val = d*edgePrefix b (κ C)+a C u := by
    change (∑ e ∈ G.incidenceFinset u.val, F e) = _
    rw [comp_sum G C u F]
    calc
      _ = ∑ e ∈ C.toSimpleGraph.incidenceFinset u, (edgePrefix b (κ C) + f C e) := by
        apply Finset.sum_congr rfl
        intro e he
        exact edge_formula C ⟨e,(mem_incidenceFinset.mp he).1⟩
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,card_incidenceFinset_eq_degree,
          comp_regular G C hreg u]
  have a_lower (C : G.ConnectedComponent) (u : C) : d≤a C u := by
    calc
      d = ∑ e ∈ C.toSimpleGraph.incidenceFinset u, (1:ℕ) := by
        simp only [Finset.sum_const_nat,Nat.mul_one,card_incidenceFinset_eq_degree,
          comp_regular G C hreg u]
      _ ≤ _ := Finset.sum_le_sum fun e he => ((hf C).mapsTo (mem_incidenceFinset.mp he).1).1
  have a_upper (C : G.ConnectedComponent) (u : C) : a C u ≤ d*b (κ C) := by
    calc
      a C u ≤ ∑ e ∈ C.toSimpleGraph.incidenceFinset u, C.toSimpleGraph.edgeFinset.card :=
        Finset.sum_le_sum fun e he => ((hf C).mapsTo (mem_incidenceFinset.mp he).1).2
      _ = _ := by
        simp only [Finset.sum_const,smul_eq_mul,card_incidenceFinset_eq_degree,
          comp_regular G C hreg u,hb C]
  have cross (C D : G.ConnectedComponent) (u : C) (v : D) (hl : κ C<κ D) :
      w u.val < w v.val := by
    have he := Nat.mul_le_mul_left d (prefix_sep b hl)
    rw [Nat.mul_add] at he
    have hu := a_upper C u
    have hv := a_lower D v
    rw [w_eq C u,w_eq D v]
    omega
  refine ⟨F,ofRank_bij G R,?_⟩
  intro u v eq
  let C := G.connectedComponentMk u
  let D := G.connectedComponentMk v
  let uC : C := ⟨u,rfl⟩
  let vD : D := ⟨v,rfl⟩
  change w u=w v at eq
  by_cases H : C=D
  · let vC : C := ⟨v,H.symm⟩
    have hu := w_eq C uC
    have hv := w_eq C vC
    change w u = _ at hu
    change w v = _ at hv
    exact congrArg Subtype.val (hinj C (show a C uC = a C vC by omega))
  · rcases lt_or_gt_of_ne (fun h => H (κ.injective h)) with h|h
    · exact False.elim ((ne_of_lt (cross C D uC vD h)) eq)
    · exact False.elim ((ne_of_gt (cross D C vD uC h)) eq)

end AntimagicResearch.Regular
