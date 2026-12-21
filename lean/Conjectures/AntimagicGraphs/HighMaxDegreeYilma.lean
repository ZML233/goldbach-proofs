import Conjectures.AntimagicGraphs.HighMaxDegreeYilma.Small
open Hub19 Finset SimpleGraph

theorem Conjectures.AntimagicGraphs.HighMaxDegreeYilma : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 3 ≤ Fintype.card V → Fintype.card V ≤ G.maxDegree + 3 →
    IsAntimagic G) := by
  intro IsAntimagic V _ _ G _ h hn hd
  change Magic G
  let _ : Nonempty V := h.nonempty
  obtain ⟨r,e⟩ := G.exists_maximal_degree_vertex
  rw [e] at hd
  have m (v) : G.degree v ≤ G.degree r := (G.degree_le_maxDegree v).trans_eq e
  have t := off_size G r
  simp [rest] at t
  by_cases hi : 4 ≤ G.degree r
  · exact big h hi m (by omega)
  have lo : 2 ≤ G.degree r := by
    by_contra! hh
    have hne : (off G r).Nonempty := card_pos.mp (by omega)
    obtain ⟨y,hy,a,ha,hb⟩ := meets h hne
    have hc : (G.neighborFinset a).card ≤ 1 := by
      rw [card_neighborFinset_eq_degree]
      have := m a
      omega
    exact (mem_off.mp hy).1 (card_le_one.mp hc y ((G.mem_neighborFinset _ _).mpr hb.symm)
      r ((G.mem_neighborFinset _ _).mpr ha.symm))
  exact small h lo (by omega) (degree_lt_card_verts r) hd
