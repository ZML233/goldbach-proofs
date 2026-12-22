import Mathlib

theorem Conjectures.Goldbach.TmErasureLiveCellCapacity : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ (k : ℕ) (M : Machine k),
      let State := Fin k × ℤ × (ℤ → Bool)
      let stepAt := fun c : State =>
        let x := c.2.1
        let f := c.2.2
        let row := M c.1
        ((if f x then row.2 else row.1)).map fun (w, right, q) =>
          (q, x + (if right then (1 : ℤ) else -1),
            fun i : ℤ => if i = x then w else f i)
      let valid := fun (z : ℕ → State) (T : ℕ) =>
        (∀ t : ℕ, t < T → stepAt (z t) = some (z (t + 1))) ∧
        stepAt (z T) = none
      ∀ (n h b : ℕ) (a : Fin n → ℕ → State) (T s : Fin n → ℕ)
        (E : ℤ → Prop) (pos : Fin h → ℤ) (live : Fin n → List ℤ),
        (∀ i, valid (a i) (T i) ∧ s i ≤ T i) →
        (∀ i, ∃ j, (a i (s i)).2.1 = pos j) →
        (∀ i x, E x → (a i (s i)).2.2 x = false) →
        (∀ i, (live i).length ≤ b) →
        (∀ i t, s i ≤ t → t ≤ T i →
          ¬ E (a i t).2.1 → (a i t).2.1 ∈ live i) →
        (∀ i j, i ≠ j →
          (a i (T i)).1 ≠ (a j (T j)).1 ∨
          (a i (T i)).2.1 ≠ (a j (T j)).2.1 ∨
          ∃ x : ℤ, E x ∧ (a i (T i)).2.2 x ≠ (a j (T j)).2.2 x) →
        n ≤ k * h * 2 ^ b) := by
  intro Config Move Row Machine k M State stepAt valid n h b a T s E pos live hv hp hE hb hr hd
  classical
  choose j hj using hp
  have same (u v : Fin n) (hq : (a u (s u)).1 = (a v (s v)).1) (hj' : j u = j v)
      (ha : ∀ x, x ∈ live u → x ∈ live v → (a u (s u)).2.2 x = (a v (s v)).2.2 x) : u = v := by
    by_contra ne
    let ok (x : ℤ) := E x ∨ x ∈ live u ∧ x ∈ live v
    have sim (t : ℕ) (hu : s u+t ≤ T u) (hw : s v+t ≤ T v) :
        let p := a u (s u+t)
        let q := a v (s v+t)
        p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ (∀ x, ok x → p.2.2 x = q.2.2 x) ∧
        (stepAt p = none ↔ stepAt q = none) := by
      induction t with
      | zero =>
        have hh : (a u (s u)).2.1 = (a v (s v)).2.1 := by rw [hj,hj,hj']
        have tape (x) (hx : ok x) : (a u (s u)).2.2 x = (a v (s v)).2.2 x := by
          rcases hx with hx|⟨h1,h2⟩
          · rw [hE _ _ hx,hE _ _ hx]
          · exact ha _ h1 h2
        have ho : ok (a v (s v)).2.1 := by
          by_cases hx : E (a v (s v)).2.1
          · exact Or.inl hx
          · refine Or.inr ⟨?_,hr v _ le_rfl (hv v).2 hx⟩
            rw [← hh] at hx ⊢
            exact hr u _ le_rfl (hv u).2 hx
        refine ⟨hq,hh,tape,?_⟩
        dsimp only [stepAt,Nat.add_zero]
        rw [hh,hq,tape _ ho]
        simp
      | succ t ih =>
        obtain ⟨hq',hh,ht,_⟩ := ih (by omega) (by omega)
        have ho : ok (a v (s v+t)).2.1 := by
          by_cases hx : E (a v (s v+t)).2.1
          · exact Or.inl hx
          · refine Or.inr ⟨?_,hr v _ (by omega) (by omega) hx⟩
            rw [← hh] at hx ⊢
            exact hr u _ (by omega) (by omega) hx
        have l := (hv u).1.1 (s u+t) hu
        have r := (hv v).1.1 (s v+t) hw
        dsimp only [stepAt] at l r
        rw [hq',hh,ht _ ho] at l
        generalize he : (if (a v (s v+t)).2.2 (a v (s v+t)).2.1 then
          (M (a v (s v+t)).1).2 else (M (a v (s v+t)).1).1) = m at l r
        rcases m with _|⟨w,d,q⟩
        · contradiction
        simp only [Option.map_some,Option.some.injEq] at l r
        dsimp only [Nat.add_succ]
        have hnew (x) (hx : ok x) :
            (a u (s u+t+1)).2.2 x = (a v (s v+t+1)).2.2 x := by
          rw [← l,← r]
          dsimp only
          rw [ht x hx]
        have hpos : (a u (s u+t+1)).2.1 = (a v (s v+t+1)).2.1 := by rw [← l,← r]
        have hst : (a u (s u+t+1)).1 = (a v (s v+t+1)).1 := by rw [← l,← r]
        refine ⟨hst,hpos,hnew,?_⟩
        have hn : ok (a v (s v+t+1)).2.1 := by
          by_cases hx : E (a v (s v+t+1)).2.1
          · exact Or.inl hx
          · refine Or.inr ⟨?_,hr v _ (by omega) hw hx⟩
            rw [← hpos] at hx ⊢
            exact hr u _ (by omega) hu hx
        dsimp only [stepAt]
        rw [hpos,hst,hnew _ hn]
        simp
    have hu := (hv u).2
    have hw := (hv v).2
    let t := min (T u-s u) (T v-s v)
    obtain ⟨h1,h2,h3,h4⟩ := sim t (by omega) (by omega)
    have ends : s u+t = T u ∧ s v+t = T v := by
      rcases lt_trichotomy (T u-s u) (T v-s v) with h|h|h
      · rw [show s u+t = T u by omega] at h4
        have bad := ((hv v).1.1 (s v+t) (by omega)).symm.trans (h4.mp (hv u).1.2)
        contradiction
      · omega
      · rw [show s v+t = T v by omega] at h4
        have bad := ((hv u).1.1 (s u+t) (by omega)).symm.trans (h4.mpr (hv v).1.2)
        contradiction
    rw [ends.1,ends.2] at h1 h2 h3
    rcases hd u v ne with e|e|⟨x,hx,e⟩
    · exact e h1
    · exact e h2
    · exact e (h3 x (.inl hx))
  let U := Finset.univ.biUnion fun i => (live i).toFinset
  have sub (i : Fin n) (x : ℤ) (hx : x ∈ live i) : x ∈ U :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,List.mem_toFinset.mpr hx⟩
  let store (i : Fin n) (w : U → Bool) (x : U) :=
    if x.val ∈ live i then (a i (s i)).2.2 x.val else w x
  let get (i : Fin n) (w : U → Bool) (z : Fin b) :=
    if hz : z.val < (live i).length then
      w ⟨(live i).get ⟨z.val,hz⟩,sub _ _ (List.get_mem ..)⟩ else false
  let enc : Fin n × (U → Bool) → (Fin k × Fin h) × (Fin b → Bool) × (U → Bool) :=
    fun (i,w) => (((a i (s i)).1,j i),get i w,store i w)
  have inj : Function.Injective enc := by
    rintro ⟨i,w⟩ ⟨l,v⟩ h
    simp only [enc,Prod.mk.injEq] at h
    obtain ⟨⟨hq,hj'⟩,hg,hs⟩ := h
    have hm : i = l := same i l hq hj' (by
      intro x hx hy
      have eq := congrFun hs ⟨x,sub i x hx⟩
      simpa [store,hx,hy] using eq)
    subst l
    suffices w = v by rw [this]
    funext x
    by_cases hx : x.val ∈ live i
    · obtain ⟨z,hz⟩ := List.mem_iff_get.mp hx
      have eq := congrFun hg ⟨z.val,lt_of_lt_of_le z.isLt (hb i)⟩
      dsimp only [get] at eq
      rw [dif_pos z.isLt,dif_pos z.isLt] at eq
      have he : (⟨(live i).get z,sub _ _ (List.get_mem ..)⟩ : U) = x := Subtype.ext hz
      rwa [he] at eq
    · simpa [store,hx] using congrFun hs x
  have hh := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,
    ← Nat.mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_right hh (by positivity)
