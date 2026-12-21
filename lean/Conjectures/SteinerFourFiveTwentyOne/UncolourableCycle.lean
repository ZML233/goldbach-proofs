import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

theorem Conjectures.SteinerFourFiveTwentyOne.UncolourableCycle : (by
    classical
    exact
      ∀ L : Finset (Finset (Fin 21)), (∀ Q ∈ L, Q.card = 4) →
      (¬ ∃ c : Finset (Fin 21) → Bool,
        ∀ Q ∈ L, ∀ R ∈ L, (Q ∩ R).card = 3 → c Q ≠ c R) →
      ∃ n : ℕ, ∃ q : Fin (2 * n + 3) → Finset (Fin 21),
        Function.Injective q ∧ (∀ i, q i ∈ L) ∧ (∀ i, (q i ∩ q (i + 1)).card = 3)) := by
  classical
  intro L h4 hnc
  let G : SimpleGraph (Finset (Fin 21)) := {
    Adj := fun Q R => Q ∈ L ∧ R ∈ L ∧ (Q ∩ R).card = 3
    symm := ⟨by
      rintro Q R ⟨hQ, hR, hc⟩
      exact ⟨hR, hQ, by rw [Finset.inter_comm, hc]⟩⟩
    loopless := ⟨by
      rintro Q ⟨hQ, _, hc⟩
      rw [Finset.inter_self, h4 Q hQ] at hc
      contradiction⟩ }
  have hb : ¬ G.IsBipartite := by
    intro h
    let c : G.Coloring Bool := h.toColoring (by simp)
    exact hnc ⟨c, fun _ hQ _ hR hc => c.valid ⟨hQ, hR, hc⟩⟩
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length] at hb
  push Not at hb
  let P := fun k : ℕ => ∃ x, ∃ p : G.Walk x x, p.length = k ∧ ¬ Even p.length
  have hP : ∃ k, P k := by
    obtain ⟨x,p,hp⟩ := hb
    exact ⟨p.length, x, p, rfl, by simpa using hp⟩
  obtain ⟨x, p, hp, hodd⟩ := Nat.find_spec hP
  have short (y) (r : G.Walk y y) (hr : r.length < p.length) : Even r.length := by
    by_contra hn
    exact Nat.find_min hP (hp ▸ hr) ⟨y, r, rfl, hn⟩
  have sep (i j : ℕ) (hij : i < j) (hj : j < p.length) :
      p.getVert i ≠ p.getVert j := by
    intro he
    have he' : (p.drop i).getVert (j - i) = p.getVert i := by
      rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hij.le, he]
    let r := ((p.drop i).take (j - i)).copy rfl he'
    let s := ((p.take i).copy rfl he).append (p.drop j)
    have hr : r.length = j - i := by
      simp only [r, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length, inf_eq_left.mpr (Nat.sub_le_sub_right hj.le i)]
    have hs : s.length = i + (p.length - j) := by
      simp only [s, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.drop_length, SimpleGraph.Walk.take_length,
        inf_eq_left.mpr (hij.trans hj).le]
    have er := short _ r (by omega)
    have es := short _ s (by omega)
    exact hodd ((show r.length + s.length = p.length by omega) ▸ er.add es)
  have ho := Nat.not_even_iff_odd.mp hodd
  have h1 : p.length ≠ 1 := by
    intro he
    have h := p.adj_getVert_succ (i := 0) (by omega)
    rw [Nat.zero_add, ← he, p.getVert_length, p.getVert_zero] at h
    exact h.ne rfl
  rw [Nat.odd_iff] at ho
  obtain ⟨n, hn⟩ : ∃ n, p.length = 2*n+3 := ⟨p.length / 2 - 1, by omega⟩
  let q := fun i : Fin (2*n+3) => p.getVert i.val
  have hadj (i : Fin (2*n+3)) : G.Adj (q i) (q (i+1)) := by
    have ha := p.adj_getVert_succ (i := i.val) (by omega)
    dsimp only [q]
    rw [Fin.val_add, Fin.val_one]
    by_cases hi : i.val + 1 < 2*n+3
    · rw [Nat.mod_eq_of_lt hi]
      exact ha
    · have he : i.val + 1 = 2*n+3 := by omega
      rw [he, Nat.mod_self, p.getVert_zero]
      rw [show i.val + 1 = p.length by omega, p.getVert_length] at ha
      exact ha
  refine ⟨n, q, ?_, fun i => (hadj i).1, fun i => (hadj i).2.2⟩
  intro i j he
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (sep _ _ h (by omega) he).elim
  · exact h
  · exact (sep _ _ h (by omega) he.symm).elim
