import Mathlib

namespace AntimagicCSE
open Finset Classical SimpleGraph
noncomputable section

/-! ### Part 0: Shared Graph, Antimagic, and Path-Extraction Primitives -/

def vsum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, f e

def IsAntimagicG {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ f : Sym2 V → ℕ,
    Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
    Function.Injective (vsum G f)

def IsStrongLabel {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : Sym2 V → ℕ) : Prop :=
  Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
  Function.Injective (vsum G f) ∧
  ∀ u v : V, G.degree u < G.degree v → vsum G f u < vsum G f v

lemma vsum_eq_sum_neighborFinset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℕ) (v : V) :
    vsum G f v = ∑ u ∈ G.neighborFinset v, f s(v, u) := by
  unfold vsum
  symm
  refine Finset.sum_bij (fun u _ => s(v, u)) ?_ ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet]
    exact (G.mem_neighborFinset v u).mp hu
  · intro u1 hu1 u2 hu2 hEq
    have h1 : G.Adj v u1 := (G.mem_neighborFinset v u1).mp hu1
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h2⟩
    · exact h
    · exact (h1.ne h2.symm).elim
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨heE, hvE⟩ := he
      rcases Sym2.mem_iff.mp hvE with rfl | rfl
      · exact ⟨b, (G.mem_neighborFinset _ _).mpr heE, rfl⟩
      · exact ⟨a, (G.mem_neighborFinset _ _).mpr heE.symm, Sym2.eq_swap⟩
  · intro _ _; rfl

lemma isStrongLabel_of_iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) {f : Sym2 V → ℕ} (hf : IsStrongLabel G f) :
    IsStrongLabel H (fun x => f (Sym2.map e.symm x)) := by
  let g : Sym2 W → ℕ := fun x => f (Sym2.map e.symm x)
  have hcard : G.edgeFinset.card = H.edgeFinset.card := by
    refine Finset.card_bij (fun x _ => Sym2.map e x) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_edgeFinset] at hx ⊢
      rcases x with ⟨a, b⟩
      exact e.map_adj_iff.mpr hx
    · intro x _ y _ hxy
      have := congrArg (Sym2.map e.symm) hxy
      simpa [Sym2.map_map] using this
    · intro y hy
      rw [SimpleGraph.mem_edgeFinset] at hy
      refine ⟨Sym2.map e.symm y, ?_, by simp [Sym2.map_map]⟩
      rw [SimpleGraph.mem_edgeFinset]
      rcases y with ⟨a, b⟩
      exact e.symm.map_adj_iff.mpr hy
  have hvsum : ∀ w : W, vsum H g w = vsum G f (e.symm w) := by
    intro w
    rw [vsum_eq_sum_neighborFinset, vsum_eq_sum_neighborFinset]
    refine Finset.sum_bij (fun u _ => e.symm u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu ⊢
      exact e.symm.map_adj_iff.mpr hu
    · intro u1 _ u2 _ h; exact e.symm.injective h
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      exact ⟨e v, (H.mem_neighborFinset _ _).mpr (by simpa using e.map_adj_iff.mpr hv), by simp⟩
    · intro u _; rfl
  have hdeg : ∀ w : W, H.degree w = G.degree (e.symm w) := fun w => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => e.symm u) ?_ ?_ ?_
    · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu ⊢; exact e.symm.map_adj_iff.mpr hu
    · intro u1 _ u2 _ h; exact e.symm.injective h
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      exact ⟨e v, (H.mem_neighborFinset _ _).mpr (by simpa using e.map_adj_iff.mpr hv), by simp⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [← hcard]
    apply hf.1.1
    rcases x with ⟨a, b⟩
    exact e.symm.map_adj_iff.mpr hx
  · intro x hx y hy hxy
    have hx' : Sym2.map e.symm x ∈ G.edgeSet := by
      rcases x with ⟨a, b⟩; exact e.symm.map_adj_iff.mpr hx
    have hy' : Sym2.map e.symm y ∈ G.edgeSet := by
      rcases y with ⟨a, b⟩; exact e.symm.map_adj_iff.mpr hy
    have heq := hf.1.2.1 hx' hy' hxy
    have := congrArg (Sym2.map e) heq
    simpa [Sym2.map_map] using this
  · intro y hy
    rw [← hcard] at hy
    obtain ⟨x, hx, rfl⟩ := hf.1.2.2 hy
    refine ⟨Sym2.map e x, ?_, by simp [Sym2.map_map]⟩
    rcases x with ⟨a, b⟩
    exact e.map_adj_iff.mpr hx
  · intro w1 w2 h
    rw [hvsum, hvsum] at h
    exact e.symm.injective (hf.2.1 h)
  · intro u v huv
    rw [hvsum, hvsum]
    apply hf.2.2
    rw [← hdeg, ← hdeg]
    exact huv

lemma isAntimagicG_of_iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) (hG : IsAntimagicG G) : IsAntimagicG H := by
  obtain ⟨f, hbij, hinj⟩ := hG
  let g : Sym2 W → ℕ := fun x => f (Sym2.map e.symm x)
  have hcard : G.edgeFinset.card = H.edgeFinset.card := by
    refine Finset.card_bij (fun x _ => Sym2.map e x) ?_ ?_ ?_
    · intro x hx; rw [SimpleGraph.mem_edgeFinset] at hx ⊢; rcases x with ⟨a, b⟩; exact e.map_adj_iff.mpr hx
    · intro x _ y _ hxy; have := congrArg (Sym2.map e.symm) hxy; simpa [Sym2.map_map] using this
    · intro y hy; rw [SimpleGraph.mem_edgeFinset] at hy
      refine ⟨Sym2.map e.symm y, ?_, by simp [Sym2.map_map]⟩
      rw [SimpleGraph.mem_edgeFinset]; rcases y with ⟨a, b⟩; exact e.symm.map_adj_iff.mpr hy
  have hvsum : ∀ w : W, vsum H g w = vsum G f (e.symm w) := by
    intro w
    rw [vsum_eq_sum_neighborFinset, vsum_eq_sum_neighborFinset]
    refine Finset.sum_bij (fun u _ => e.symm u) ?_ ?_ ?_ ?_
    · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu ⊢; exact e.symm.map_adj_iff.mpr hu
    · intro u1 _ u2 _ h; exact e.symm.injective h
    · intro v hv; rw [SimpleGraph.mem_neighborFinset] at hv
      exact ⟨e v, (H.mem_neighborFinset _ _).mpr (by simpa using e.map_adj_iff.mpr hv), by simp⟩
    · intro u _; rfl
  refine ⟨g, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx; rw [← hcard]; apply hbij.1; rcases x with ⟨a, b⟩; exact e.symm.map_adj_iff.mpr hx
  · intro x hx y hy hxy
    have hx' : Sym2.map e.symm x ∈ G.edgeSet := by rcases x with ⟨a, b⟩; exact e.symm.map_adj_iff.mpr hx
    have hy' : Sym2.map e.symm y ∈ G.edgeSet := by rcases y with ⟨a, b⟩; exact e.symm.map_adj_iff.mpr hy
    have := congrArg (Sym2.map e) (hbij.2.1 hx' hy' hxy); simpa [Sym2.map_map] using this
  · intro y hy; rw [← hcard] at hy; obtain ⟨x, hx, rfl⟩ := hbij.2.2 hy
    refine ⟨Sym2.map e x, ?_, by simp [g, Sym2.map_map]⟩
    rcases x with ⟨a, b⟩; exact e.map_adj_iff.mpr hx
  · intro w1 w2 h; rw [hvsum, hvsum] at h; exact e.symm.injective (hinj h)

lemma exists_monotone_equiv {α : Type} [Fintype α] (g : α → ℕ) :
    ∃ e : Fin (Fintype.card α) ≃ α, Monotone (g ∘ e) := by
  classical
  have h : ∀ (n : ℕ) (S : Finset α), S.card = n →
      ∃ e : Fin n ≃ S, Monotone (fun i => g (e i).1) := by
    intro n
    induction n with
    | zero =>
      intro S hS
      have hSe : S = ∅ := Finset.card_eq_zero.mp hS
      refine ⟨⟨fun i => (Nat.not_lt_zero _ i.2).elim,
        fun x => (by rw [hSe] at x; exact (Finset.notMem_empty _ x.2).elim),
        fun i => (Nat.not_lt_zero _ i.2).elim,
        fun x => (by rw [hSe] at x; exact (Finset.notMem_empty _ x.2).elim)⟩,
        fun i => (Nat.not_lt_zero _ i.2).elim⟩
    | succ k ih =>
      intro S hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image S g hne
      have hcard' : (S.erase m).card = k := by rw [Finset.card_erase_of_mem hmS]; omega
      obtain ⟨e', he'⟩ := ih (S.erase m) hcard'
      let fwd : Fin (k + 1) → S := fun i =>
        if hi : i.1 = 0 then ⟨m, hmS⟩
        else ⟨(e' ⟨i.1 - 1, by omega⟩).1, Finset.mem_of_mem_erase (e' ⟨i.1 - 1, by omega⟩).2⟩
      let bwd : S → Fin (k + 1) := fun x =>
        if hx : x.1 = m then ⟨0, Nat.succ_pos k⟩
        else ⟨(e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1 + 1, by
          have := (e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2; omega⟩
      have hleft : Function.LeftInverse bwd fwd := by
        intro i
        apply Fin.ext
        by_cases hi : i.1 = 0
        · simp only [fwd, dite_eq_left hi, bwd, dite_eq_left rfl]; exact hi.symm
        · have hne' : (e' ⟨i.1 - 1, by omega⟩).1 ≠ m :=
            (Finset.mem_erase.mp (e' ⟨i.1 - 1, by omega⟩).2).1
          simp only [fwd, dite_eq_right hi, bwd, dite_eq_right hne']
          have hsub : (⟨(e' ⟨i.1 - 1, by omega⟩).1,
              Finset.mem_erase.mpr ⟨hne', Finset.mem_of_mem_erase (e' ⟨i.1 - 1, by omega⟩).2⟩⟩ :
              ↥(S.erase m)) = e' ⟨i.1 - 1, by omega⟩ := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
          dsimp only; omega
      have hright : Function.RightInverse bwd fwd := by
        intro x
        apply Subtype.ext
        by_cases hx : x.1 = m
        · simp [bwd, fwd, hx]
        · simp only [bwd, dite_eq_right hx, fwd]
          have hne0 : (e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1 + 1 ≠ 0 := by omega
          rw [dite_eq_right hne0]
          have hfin : (⟨(e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1 + 1 - 1, by
              have := (e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2; omega⟩ : Fin k) =
              e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ := by apply Fin.ext; dsimp only; omega
          rw [hfin, Equiv.apply_symm_apply]
      refine ⟨⟨fwd, bwd, hleft, hright⟩, ?_⟩
      intro i j hij
      change g (fwd i).1 ≤ g (fwd j).1
      by_cases hi : i.1 = 0
      · simp only [fwd, dite_eq_left hi]
        exact hmin (fwd j).1 (fwd j).2
      · have hj : j.1 ≠ 0 := by
          have : i.1 ≤ j.1 := hij
          omega
        simp only [fwd, dite_eq_right hi, dite_eq_right hj]
        exact he' (show (⟨i.1 - 1, by omega⟩ : Fin k) ≤ ⟨j.1 - 1, by omega⟩ by
          change i.1 - 1 ≤ j.1 - 1; have : i.1 ≤ j.1 := hij; omega)
  obtain ⟨e, he⟩ := h (Fintype.card α) Finset.univ Finset.card_univ
  let eU : (↥(Finset.univ : Finset α)) ≃ α :=
    ⟨fun x => x.1, fun x => ⟨x, Finset.mem_univ x⟩, fun x => Subtype.ext rfl, fun _ => rfl⟩
  exact ⟨e.trans eU, he⟩

lemma acyclic_exists_deg_le_one {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hAc : G.IsAcyclic)
    (A : Finset V) (hA : A.Nonempty) :
    ∃ v ∈ A, (A.filter (G.Adj v)).card ≤ 1 := by
  classical
  -- Take a maximal simple path whose support lies in A
  let P : Set (Σ u v : V, {p : G.Walk u v // p.IsPath ∧ ∀ w ∈ p.support, w ∈ A}) :=
    Set.univ
  have hne_len : (Finset.univ.filter fun l : Fin (Fintype.card V + 1) =>
      ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ (∀ w ∈ p.support, w ∈ A) ∧ p.length = l.1).Nonempty := by
    obtain ⟨v0, hv0⟩ := hA
    exact ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      v0, v0, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil,
      by intro w hw; simp at hw; rwa [hw], rfl⟩⟩
  obtain ⟨lmax, hlmax, hmax⟩ := Finset.exists_max_image _ (fun l : Fin (Fintype.card V + 1) => l.1) hne_len
  obtain ⟨u, v, p, hp, hpA, hplen⟩ := (Finset.mem_filter.mp hlmax).2
  refine ⟨u, hpA u p.start_mem_support, ?_⟩
  by_contra hgt
  have h2 : 2 ≤ (A.filter (G.Adj u)).card := by omega
  -- If p is nil, any neighbor w of u in A extends p to length 1
  revert hp hpA hplen hgt h2
  cases p with
  | nil =>
    intro hp hpA hplen hgt h2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (A.filter (G.Adj u)).card by omega)
    obtain ⟨hwA, huw⟩ := Finset.mem_filter.mp hw
    let p1 : G.Walk w u := SimpleGraph.Walk.cons huw.symm SimpleGraph.Walk.nil
    have hp1 : p1.IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨SimpleGraph.Walk.IsPath.nil, by simp [huw.ne.symm]⟩
    have hp1A : ∀ z ∈ p1.support, z ∈ A := by
      intro z hz; simp [p1] at hz; rcases hz with rfl | rfl
      · exact hwA
      · exact hpA z (by simp)
    have h1lt : 1 < Fintype.card V + 1 := by
      have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩; omega
    have hmem1 : (⟨1, h1lt⟩ : Fin (Fintype.card V + 1)) ∈ Finset.univ.filter fun l : Fin (Fintype.card V + 1) =>
        ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ (∀ w ∈ p.support, w ∈ A) ∧ p.length = l.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, u, p1, hp1, hp1A, rfl⟩
    have hle := hmax ⟨1, h1lt⟩ hmem1
    simp at hplen hle
    omega
  | @cons _ b _ hub q =>
    intro hp hpA hplen hgt h2
    -- u has a neighbor w ∈ A with w ≠ b
    have hb_in : b ∈ A.filter (G.Adj u) :=
      Finset.mem_filter.mpr ⟨hpA b (by simp), hub⟩
    have hcard_er : 0 < ((A.filter (G.Adj u)).erase b).card := by
      rw [Finset.card_erase_of_mem hb_in]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_er
    obtain ⟨hwb, hw'⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwA, huw⟩ := Finset.mem_filter.mp hw'
    have hq_path : q.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp |>.1
    have hu_not_q : u ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp |>.2
    by_cases hw_in : w ∈ (SimpleGraph.Walk.cons hub q).support
    · have hw_q : w ∈ q.support := by
        simp at hw_in
        rcases hw_in with rfl | hw_q
        · exact (huw.ne rfl).elim
        · exact hw_q
      let q1 : G.Walk b w := q.takeUntil w hw_q
      have hq1_path : q1.IsPath := hq_path.takeUntil hw_q
      have hu_not_q1 : u ∉ q1.support := fun h => hu_not_q (SimpleGraph.Walk.support_takeUntil_subset_support q hw_q h)
      let p_uw : G.Walk u w := SimpleGraph.Walk.cons hub q1
      have hp_uw_path : p_uw.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hq1_path, hu_not_q1⟩
      let cyc : G.Walk w w := SimpleGraph.Walk.cons huw.symm p_uw
      have hcyc : cyc.IsCycle := by
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        refine ⟨hp_uw_path, ?_⟩
        intro hmem
        simp only [p_uw, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact huw.ne h1.symm
          · exact hwb h1
        · exact hu_not_q1 (SimpleGraph.Walk.snd_mem_support_of_mem_edges q1 hmem)
      exact hAc cyc hcyc
    · let p1 : G.Walk w v := SimpleGraph.Walk.cons huw.symm (SimpleGraph.Walk.cons hub q)
      have hp1 : p1.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hp, hw_in⟩
      have hp1A : ∀ z ∈ p1.support, z ∈ A := by
        intro z hz; simp [p1] at hz
        rcases hz with rfl | rfl | hz
        · exact hwA
        · exact hpA z (by simp)
        · exact hpA z (by simp [hz])
      have hlen_le : p1.length + 1 ≤ Fintype.card V := by
        have hnd := hp1.support_nodup
        have hcard_le : p1.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_support] at hcard_le
        exact hcard_le
      have hlt : p1.length < Fintype.card V + 1 := by omega
      have hmem1 : (⟨p1.length, hlt⟩ : Fin (Fintype.card V + 1)) ∈
          Finset.univ.filter fun l : Fin (Fintype.card V + 1) =>
            ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ (∀ w ∈ p.support, w ∈ A) ∧ p.length = l.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, v, p1, hp1, hp1A, rfl⟩
      have hle := hmax ⟨p1.length, hlt⟩ hmem1
      simp [p1] at hplen hle
      omega

lemma acyclic_sum_deg_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hAc : G.IsAcyclic)
    (A : Finset V) (hA : A.Nonempty) :
    ∑ v ∈ A, (A.filter (G.Adj v)).card ≤ 2 * (A.card - 1) := by
  classical
  induction hcard : A.card generalizing A with
  | zero => exact (Finset.card_pos.mpr hA).ne' hcard |>.elim
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      simp
    | succ k' =>
      obtain ⟨v, hvA, hvdeg⟩ := acyclic_exists_deg_le_one hAc A hA
      let A' := A.erase v
      have hA'card : A'.card = k' + 1 := by rw [Finset.card_erase_of_mem hvA]; omega
      have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
      have hih := ih A' hA'ne hA'card
      have hsplit : ∑ x ∈ A, (A.filter (G.Adj x)).card =
          (A.filter (G.Adj v)).card + ∑ x ∈ A', (A.filter (G.Adj x)).card :=
        (Finset.add_sum_erase A _ hvA).symm
      have hdiff : ∑ x ∈ A', (A.filter (G.Adj x)).card =
          (∑ x ∈ A', (A'.filter (G.Adj x)).card) + (A.filter (G.Adj v)).card := by
        have hstep : ∀ x ∈ A', (A.filter (G.Adj x)).card =
            (A'.filter (G.Adj x)).card + if G.Adj x v then 1 else 0 := by
          intro x _
          by_cases hxv : G.Adj x v
          · have hv_in : v ∈ A.filter (G.Adj x) := Finset.mem_filter.mpr ⟨hvA, hxv⟩
            have her : A'.filter (G.Adj x) = (A.filter (G.Adj x)).erase v := by
              ext y; simp only [A', Finset.mem_filter, Finset.mem_erase]; tauto
            rw [her, Finset.card_erase_of_mem hv_in, ite_eq_left hxv]
            have hpos := Finset.card_pos.mpr ⟨v, hv_in⟩
            omega
          · have her : A'.filter (G.Adj x) = A.filter (G.Adj x) := by
              ext y; simp only [A', Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hyA⟩, hxy⟩; exact ⟨hyA, hxy⟩
              · rintro ⟨hyA, hxy⟩; exact ⟨⟨fun h => hxv (h ▸ hxy), hyA⟩, hxy⟩
            rw [her, ite_eq_right hxv, add_zero]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext x
        simp only [A', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hxA⟩, hxv⟩; exact ⟨hxA, hxv.symm⟩
        · rintro ⟨hxA, hvx⟩; exact ⟨⟨hvx.ne.symm, hxA⟩, hvx.symm⟩
      omega

lemma path_enum_of_induced_tree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hAc : G.IsAcyclic)
    (S : Finset V) (hSne : S.Nonempty)
    (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 2)
    (hsum : 2 * S.card ≤ (∑ v ∈ S, (S.filter (G.Adj v)).card) + 2) :
    ∃ π : Fin S.card → V, Function.Injective π ∧
      (∀ i, π i ∈ S) ∧ (∀ v ∈ S, ∃ i, π i = v) ∧
      (∀ i j : Fin S.card, G.Adj (π i) (π j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
  classical
  have hmain : ∀ (k : ℕ) (S : Finset V), S.card = k → 1 ≤ k →
      (∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 2) →
      2 * S.card ≤ (∑ v ∈ S, (S.filter (G.Adj v)).card) + 2 →
      ∃ π : Fin k → V, Function.Injective π ∧
        (∀ i, π i ∈ S) ∧ (∀ v ∈ S, ∃ i, π i = v) ∧
        (∀ i j : Fin k, G.Adj (π i) (π j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ k' ih =>
      intro S hScard _ hdeg hsum
      cases k' with
      | zero =>
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hScard
        refine ⟨fun _ => v, fun i j _ => Fin.ext (by omega),
          fun _ => Finset.mem_singleton_self v,
          fun x hx => ⟨⟨0, Nat.zero_lt_one⟩, (Finset.mem_singleton.mp hx).symm⟩, ?_⟩
        intro i j
        have hi : i.1 = 0 := by omega
        have hj : j.1 = 0 := by omega
        simp only [G.loopless.irrefl, false_iff]; omega
      | succ k'' =>
        have hSne' : S.Nonempty := Finset.card_pos.mp (by omega)
        have hsum_le := acyclic_sum_deg_le hAc S hSne'
        have hsum_eq : ∑ v ∈ S, (S.filter (G.Adj v)).card = 2 * (k'' + 1) := by omega
        obtain ⟨a, haS, hadeg_le⟩ := acyclic_exists_deg_le_one hAc S hSne'
        let S' := S.erase a
        have hS'card : S'.card = k'' + 1 := by rw [Finset.card_erase_of_mem haS]; omega
        have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
        have hsplit : ∑ x ∈ S, (S.filter (G.Adj x)).card =
            2 * (S.filter (G.Adj a)).card + ∑ x ∈ S', (S'.filter (G.Adj x)).card := by
          have h1 : ∑ x ∈ S, (S.filter (G.Adj x)).card =
              (S.filter (G.Adj a)).card + ∑ x ∈ S', (S.filter (G.Adj x)).card :=
            (Finset.add_sum_erase S _ haS).symm
          have h2 : ∑ x ∈ S', (S.filter (G.Adj x)).card =
              (∑ x ∈ S', (S'.filter (G.Adj x)).card) + (S.filter (G.Adj a)).card := by
            have hstep : ∀ x ∈ S', (S.filter (G.Adj x)).card =
                (S'.filter (G.Adj x)).card + if G.Adj x a then 1 else 0 := by
              intro x _
              by_cases hxa : G.Adj x a
              · have ha_in : a ∈ S.filter (G.Adj x) := Finset.mem_filter.mpr ⟨haS, hxa⟩
                have her : S'.filter (G.Adj x) = (S.filter (G.Adj x)).erase a := by
                  ext y; simp only [S', Finset.mem_filter, Finset.mem_erase]; tauto
                rw [her, Finset.card_erase_of_mem ha_in, ite_eq_left hxa]
                have hpos := Finset.card_pos.mpr ⟨a, ha_in⟩
                omega
              · have her : S'.filter (G.Adj x) = S.filter (G.Adj x) := by
                  ext y; simp only [S', Finset.mem_filter, Finset.mem_erase]
                  constructor
                  · rintro ⟨⟨_, hyS⟩, hxy⟩; exact ⟨hyS, hxy⟩
                  · rintro ⟨hyS, hxy⟩; exact ⟨⟨fun h => hxa (h ▸ hxy), hyS⟩, hxy⟩
                rw [her, ite_eq_right hxa, add_zero]
            rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext x
            simp only [S', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hxS⟩, hxa⟩; exact ⟨hxS, hxa.symm⟩
            · rintro ⟨hxS, hax⟩; exact ⟨⟨hax.ne.symm, hxS⟩, hax.symm⟩
          omega
        have hS'le := acyclic_sum_deg_le hAc S' hS'ne
        have hadeg1 : (S.filter (G.Adj a)).card = 1 := by omega
        obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hadeg1
        have hb_mem : b ∈ S.filter (G.Adj a) := by rw [hb_eq]; simp
        obtain ⟨hbS, hab⟩ := Finset.mem_filter.mp hb_mem
        have hba_ne : b ≠ a := hab.ne.symm
        have hbS' : b ∈ S' := Finset.mem_erase.mpr ⟨hba_ne, hbS⟩
        have hS'deg : ∀ v ∈ S', (S'.filter (G.Adj v)).card ≤ 2 := by
          intro v hv
          calc (S'.filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
            _ ≤ 2 := hdeg v (Finset.mem_of_mem_erase hv)
        have hS'sum : 2 * S'.card ≤ (∑ v ∈ S', (S'.filter (G.Adj v)).card) + 2 := by omega
        obtain ⟨π', hπ'inj, hπ'mem, hπ'surj, hπ'adj⟩ := ih S' hS'card (by omega) hS'deg hS'sum
        -- b has degree ≤ 1 in S', so b must be π' 0 or π' k''
        have hb_deg_S' : (S'.filter (G.Adj b)).card ≤ 1 := by
          have ha_in : a ∈ S.filter (G.Adj b) := Finset.mem_filter.mpr ⟨haS, hab.symm⟩
          have her : S'.filter (G.Adj b) = (S.filter (G.Adj b)).erase a := by
            ext y; simp only [S', Finset.mem_filter, Finset.mem_erase]; tauto
          rw [her, Finset.card_erase_of_mem ha_in]
          have := hdeg b hbS
          have hpos := Finset.card_pos.mpr ⟨a, ha_in⟩
          omega
        obtain ⟨ib, hib⟩ := hπ'surj b hbS'
        have hib_end : ib.1 = 0 ∨ ib.1 = k'' := by
          by_contra hmid
          have hgt : 0 < ib.1 := by omega
          have hlt : ib.1 < k'' := by omega
          let i1 : Fin (k'' + 1) := ⟨ib.1 - 1, by omega⟩
          let i2 : Fin (k'' + 1) := ⟨ib.1 + 1, by omega⟩
          have h1 : π' i1 ∈ S'.filter (G.Adj b) := by
            refine Finset.mem_filter.mpr ⟨hπ'mem i1, ?_⟩
            rw [← hib, hπ'adj]; right; dsimp [i1]; omega
          have h2 : π' i2 ∈ S'.filter (G.Adj b) := by
            refine Finset.mem_filter.mpr ⟨hπ'mem i2, ?_⟩
            rw [← hib, hπ'adj]; left; rfl
          have hne12 : π' i1 ≠ π' i2 := fun h => by
            have := congrArg Fin.val (hπ'inj h)
            dsimp [i1, i2] at this; omega
          have hsub : ({π' i1, π' i2} : Finset V) ⊆ S'.filter (G.Adj b) := by
            intro x hx; simp at hx; rcases hx with rfl | rfl; exact h1; exact h2
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hne12] at hle
          omega
        -- Orient π'' so that π'' 0 = b
        let π'' : Fin (k'' + 1) → V :=
          if ib.1 = 0 then π' else fun i => π' ⟨k'' - i.1, by omega⟩
        have hπ''0 : π'' ⟨0, Nat.succ_pos _⟩ = b := by
          by_cases h0 : ib.1 = 0
          · simp only [π'', ite_eq_left h0]
            have : ib = ⟨0, Nat.succ_pos _⟩ := Fin.ext h0
            rw [← this, hib]
          · simp only [π'', ite_eq_right h0]
            have hk : ib.1 = k'' := hib_end.resolve_left h0
            have : ib = ⟨k'' - 0, by omega⟩ := Fin.ext (by omega)
            rw [← this, hib]
        have hπ''inj : Function.Injective π'' := by
          by_cases h0 : ib.1 = 0
          · simpa [π'', h0] using hπ'inj
          · intro i j h
            simp only [π'', ite_eq_right h0] at h
            have := congrArg Fin.val (hπ'inj h)
            apply Fin.ext; dsimp only at this; omega
        have hπ''mem : ∀ i, π'' i ∈ S' := by
          intro i; by_cases h0 : ib.1 = 0 <;> simp [π'', h0, hπ'mem]
        have hπ''surj : ∀ v ∈ S', ∃ i, π'' i = v := by
          intro v hv
          obtain ⟨j, rfl⟩ := hπ'surj v hv
          by_cases h0 : ib.1 = 0
          · exact ⟨j, by simp [π'', h0]⟩
          · refine ⟨⟨k'' - j.1, by omega⟩, ?_⟩
            simp only [π'', ite_eq_right h0]
            congr 1; apply Fin.ext; dsimp only; omega
        have hπ''adj : ∀ i j : Fin (k'' + 1), G.Adj (π'' i) (π'' j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
          intro i j
          by_cases h0 : ib.1 = 0
          · simp only [π'', ite_eq_left h0]; exact hπ'adj i j
          · simp only [π'', ite_eq_right h0, hπ'adj]
            omega
        -- Prepend a to π''
        let π : Fin (k'' + 2) → V := fun i =>
          if hi : i.1 = 0 then a else π'' ⟨i.1 - 1, by omega⟩
        refine ⟨π, ?_, ?_, ?_, ?_⟩
        · intro i j h
          apply Fin.ext
          by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
          · omega
          · simp only [π, dite_eq_left hi, dite_eq_right hj] at h
            exact ((Finset.mem_erase.mp (hπ''mem ⟨j.1 - 1, by omega⟩)).1 h.symm).elim
          · simp only [π, dite_eq_right hi, dite_eq_left hj] at h
            exact ((Finset.mem_erase.mp (hπ''mem ⟨i.1 - 1, by omega⟩)).1 h).elim
          · simp only [π, dite_eq_right hi, dite_eq_right hj] at h
            have := congrArg Fin.val (hπ''inj h)
            dsimp only at this; omega
        · intro i
          by_cases hi : i.1 = 0
          · simp only [π, dite_eq_left hi]; exact haS
          · simp only [π, dite_eq_right hi]
            exact Finset.mem_of_mem_erase (hπ''mem _)
        · intro v hv
          by_cases hva : v = a
          · exact ⟨⟨0, Nat.succ_pos _⟩, by simp [π, hva]⟩
          · obtain ⟨j, rfl⟩ := hπ''surj v (Finset.mem_erase.mpr ⟨hva, hv⟩)
            refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
            simp only [π, dite_eq_right (show j.1 + 1 ≠ 0 by omega), Nat.add_sub_cancel]
        · intro i j
          by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
          · simp only [π, dite_eq_left hi, dite_eq_left hj, G.loopless.irrefl, false_iff]; omega
          · simp only [π, dite_eq_left hi, dite_eq_right hj]
            constructor
            · intro hadj
              have hmem : π'' ⟨j.1 - 1, by omega⟩ ∈ S.filter (G.Adj a) :=
                Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hπ''mem _), hadj⟩
              rw [hb_eq, Finset.mem_singleton] at hmem
              have h0' : (⟨j.1 - 1, by omega⟩ : Fin (k'' + 1)) = ⟨0, Nat.succ_pos _⟩ :=
                hπ''inj (hmem.trans hπ''0.symm)
              have := congrArg Fin.val h0'; dsimp only at this; omega
            · intro h
              have hj1 : j.1 - 1 = 0 := by omega
              have hfin : (⟨j.1 - 1, by omega⟩ : Fin (k'' + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj1
              rw [hfin, hπ''0]; exact hab
          · simp only [π, dite_eq_right hi, dite_eq_left hj]
            constructor
            · intro hadj
              have hmem : π'' ⟨i.1 - 1, by omega⟩ ∈ S.filter (G.Adj a) :=
                Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hπ''mem _), hadj.symm⟩
              rw [hb_eq, Finset.mem_singleton] at hmem
              have h0' : (⟨i.1 - 1, by omega⟩ : Fin (k'' + 1)) = ⟨0, Nat.succ_pos _⟩ :=
                hπ''inj (hmem.trans hπ''0.symm)
              have := congrArg Fin.val h0'; dsimp only at this; omega
            · intro h
              have hi1 : i.1 - 1 = 0 := by omega
              have hfin : (⟨i.1 - 1, by omega⟩ : Fin (k'' + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi1
              rw [hfin, hπ''0]; exact hab.symm
          · simp only [π, dite_eq_right hi, dite_eq_right hj, hπ''adj]
            omega
  exact hmain S.card S rfl (Finset.card_pos.mpr hSne) hdeg hsum


end
end AntimagicCSE
