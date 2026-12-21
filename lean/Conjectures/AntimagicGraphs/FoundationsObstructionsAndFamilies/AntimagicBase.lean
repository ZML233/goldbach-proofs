import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.Defs

open scoped BigOperators
open Finset

namespace AntimagicResearch

variable {V W : Type}

theorem isAntimagic_instances (G : SimpleGraph V)
    (F₁ F₂ : Fintype V) (E₁ E₂ : DecidableEq V) (D₁ D₂ : DecidableRel G.Adj) :
    @IsAntimagic V F₁ E₁ G D₁ ↔ @IsAntimagic V F₂ E₂ G D₂ := by
  rw [Subsingleton.elim F₁ F₂, Subsingleton.elim E₁ E₂, Subsingleton.elim D₁ D₂]

section FiniteGraphs
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
private theorem symMapInverse (i : G ≃g H) (e : Sym2 V) :
    Sym2.map i.symm (e.map i) = e := by
  induction e using Sym2.ind with
  | _ a b => simp only [Sym2.map_mk, RelIso.symm_apply_apply]

private theorem sum_incidence_transport (i : G ≃g H) (f : Sym2 V → ℕ) (v : V) :
    ∑ e ∈ H.incidenceFinset (i v), f (e.map i.symm) =
      ∑ e ∈ G.incidenceFinset v, f e := by
  classical
  let j : Sym2 V ↪ Sym2 W := ⟨Sym2.map i, Sym2.map.injective i.injective⟩
  have hinc : (G.incidenceFinset v).map j = H.incidenceFinset (i v) := by
    ext e
    rw [Finset.mem_map, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rw [G.incidenceFinset_eq_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hd
      exact ⟨i.map_mem_edgeSet_iff.mpr hd.1, Sym2.mem_map.mpr ⟨v, hd.2, rfl⟩⟩
    · rintro ⟨he, hv⟩
      refine ⟨e.map i.symm, ?_, symMapInverse H G i.symm e⟩
      rw [G.incidenceFinset_eq_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨i.symm.map_mem_edgeSet_iff.mpr he,
        Sym2.mem_map.mpr ⟨i v, hv, i.symm_apply_apply v⟩⟩
  rw [← hinc, Finset.sum_map]
  exact sum_congr rfl fun e _ => congrArg f (symMapInverse G H i e)

private theorem isAntimagic_map (i : G ≃g H) (hG : IsAntimagic G) : IsAntimagic H := by
  obtain ⟨f, hf, hinj⟩ := hG
  refine ⟨fun e => f (e.map i.symm), ?_, ?_⟩
  · rw [← i.card_edgeFinset_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      exact hf.1 (i.symm.map_mem_edgeSet_iff.mpr he)
    · intro e he d hd hed
      apply Sym2.map.injective i.symm.injective
      exact hf.2.1 (i.symm.map_mem_edgeSet_iff.mpr he) (i.symm.map_mem_edgeSet_iff.mpr hd) hed
    · intro k hk
      obtain ⟨e, he, hef⟩ := hf.2.2 hk
      refine ⟨e.map i, i.map_mem_edgeSet_iff.mpr he, ?_⟩
      simpa only [symMapInverse G H i] using hef
  · intro v w hvw
    obtain ⟨v', rfl⟩ := i.surjective v
    obtain ⟨w', rfl⟩ := i.surjective w
    apply congrArg i
    apply hinj
    change (∑ e ∈ H.incidenceFinset (i v'), f (e.map i.symm)) =
      (∑ e ∈ H.incidenceFinset (i w'), f (e.map i.symm)) at hvw
    simpa only [sum_incidence_transport G H i] using hvw

theorem isAntimagic_iso (i : G ≃g H) : IsAntimagic G ↔ IsAntimagic H :=
  ⟨isAntimagic_map G H i, isAntimagic_map H G i.symm⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connected_card_split (hG : G.Connected) :
    (3 ≤ Fintype.card V ∨ Fintype.card V = 1) ↔ Fintype.card V ≠ 2 := by
  have : Nonempty V := hG.nonempty
  have hp : 0 < Fintype.card V := Fintype.card_pos
  omega

theorem connected_card_ne_two_iff (hG : G.Connected) :
    Fintype.card V ≠ 2 ↔ ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  have hh : Fintype.card V = 2 ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
    constructor
    · intro hc
      let e : V ≃ Fin 2 := (Fintype.equivFin V).trans (finCongr hc)
      have hlocal : ∀ a b : V, G.Adj a b ↔ a ≠ b := by
        intro a b
        refine ⟨SimpleGraph.Adj.ne, ?_⟩
        intro hab
        have hb : ∀ c : V, c ≠ a → c = b := by
          intro c hca
          apply e.injective
          have hca' : e c ≠ e a := fun he => hca (e.injective he)
          have hab' : e a ≠ e b := fun he => hab (e.injective he)
          have hc' : (e c).val ≠ (e a).val := fun he => hca' (Fin.ext he)
          have ha' : (e a).val ≠ (e b).val := fun he => hab' (Fin.ext he)
          apply Fin.ext
          omega
        obtain ⟨c, hAdj⟩ := (SimpleGraph.degree_pos_iff_exists_adj (G := G) (v := a)).mp
          ((hG a b).degree_pos_left hab)
        rwa [hb c hAdj.ne.symm] at hAdj
      refine ⟨{toEquiv := e, map_rel_iff' := ?_}⟩
      intro a b
      exact (SimpleGraph.top_adj _ _).trans (e.injective.ne_iff.trans (hlocal a b).symm)
    · rintro ⟨i⟩
      simpa using Fintype.card_congr i.toEquiv
  exact not_congr hh

theorem isAntimagic_card_le_one (hc : Fintype.card V ≤ 1) : IsAntimagic G := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hc
  have hem : G.edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ a b => simp [Subsingleton.elim a b]
  have hcard : G.edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero]
    ext e
    simp [hem]
  refine ⟨fun _ => 0, ?_, fun _ _ _ => Subsingleton.elim _ _⟩
  simp [hem, hcard]

theorem not_isAntimagic_adj_degree_one {a b : V} (h : G.Adj a b)
    (ha : G.degree a = 1) (hb : G.degree b = 1) : ¬ IsAntimagic G := by
  have hsingle (x y : V) (hxy : G.Adj x y) (hx : G.degree x = 1) :
      G.incidenceFinset x = {s(x, y)} := by
    have hmem : s(x, y) ∈ G.incidenceFinset x := by
      rw [G.incidenceFinset_eq_filter]
      exact mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxy, Sym2.mem_mk_left x y⟩
    exact Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem)
      (by simp [hx]) |>.symm
  rintro ⟨f, _, hi⟩
  exact h.ne (hi (by simp [hsingle a b h ha, hsingle b a h.symm hb, Sym2.eq_swap]))

theorem not_isAntimagic_K2 : ¬ IsAntimagic (⊤ : SimpleGraph (Fin 2)) := by
  apply not_isAntimagic_adj_degree_one (⊤ : SimpleGraph (Fin 2)) (a := (0 : Fin 2)) (b := 1)
  · simp
  · simp [SimpleGraph.complete_graph_degree]
  · simp [SimpleGraph.complete_graph_degree]

theorem not_isAntimagic_two_isolated {a b : V} (hne : a ≠ b)
    (ha : G.IsIsolated a) (hb : G.IsIsolated b) : ¬ IsAntimagic G := by
  have hem (v : V) (hv : G.IsIsolated v) : G.incidenceFinset v = ∅ := by
    exact Finset.card_eq_zero.mp (by
      rw [G.card_incidenceFinset_eq_degree, (G.degree_eq_zero v).mpr hv])
  rintro ⟨f, _, hi⟩
  exact hne (hi (by simp [hem a ha, hem b hb]))

theorem weighted_handshake (f : Sym2 V → ℕ) :
    (∑ v : V, ∑ e ∈ G.incidenceFinset v, f e) = 2 * ∑ e ∈ G.edgeFinset, f e := by
  classical
  simp_rw [G.incidenceFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro e he
  rw [← Finset.sum_filter]
  have h := G.card_toFinset_mem_edgeFinset ⟨e, he⟩
  change e.toFinset.card = 2 at h
  have hf : univ.filter (fun v => v ∈ e) = e.toFinset := by
    ext v
    simp
  rw [hf, Finset.sum_const, h]
  rfl

theorem antimagic_label_sum (f : Sym2 V → ℕ)
    (hf : Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card)) :
    (∑ v : V, ∑ e ∈ G.incidenceFinset v, f e) =
      G.edgeFinset.card * (G.edgeFinset.card + 1) := by
  classical
  let m := G.edgeFinset.card
  have himage : G.edgeFinset.image f = (Finset.range (m + 1)).erase 0 := by
    ext a
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨e, he, rfl⟩
      have h := hf.1 he
      change 1 ≤ f e ∧ f e ≤ m at h
      omega
    · intro h
      obtain ⟨e, he, rfl⟩ := hf.2.2 (show 1 ≤ a ∧ a ≤ m by omega)
      exact ⟨e, he, rfl⟩
  have hsum := Finset.sum_image (s := G.edgeFinset) (g := f) (f := id)
    (fun _ he _ hd hed => hf.2.1 (SimpleGraph.mem_edgeFinset.mp he)
      (SimpleGraph.mem_edgeFinset.mp hd) hed)
  have herase : (∑ a ∈ (Finset.range (m + 1)).erase 0, a) =
      ∑ a ∈ Finset.range (m + 1), a := by
    simpa only [id_eq, Nat.add_zero] using Finset.sum_erase_add _ (f := id)
      (show (0 : ℕ) ∈ Finset.range (m + 1) by simp)
  rw [weighted_handshake]
  change 2 * (∑ e ∈ G.edgeFinset, f e) = m * (m + 1)
  have hp := Finset.sum_range_id_mul_two (m + 1)
  simp only [Nat.add_sub_cancel] at hp
  simp only [id_eq] at hsum
  rw [← hsum, himage]
  change 2 * (∑ a ∈ (Finset.range (m + 1)).erase 0, a) = _
  rw [herase, Nat.mul_comm 2, hp, Nat.mul_comm]

end FiniteGraphs
end AntimagicResearch
