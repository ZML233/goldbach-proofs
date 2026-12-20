import Mathlib

theorem Conjectures.Goldbach.Hpz32mPrivate : (by
  classical
  exact
    ∀ (T : Finset ℕ) (F : Finset (Finset ℕ)) (E D : Finset ℕ),
      E ⊆ T → (∀ P ∈ F, P ⊆ T) →
      let hit := fun (G : Finset (Finset ℕ)) (X : Finset ℕ) =>
        X ⊆ T ∧ ∀ P ∈ G, (X ∩ P).Nonempty
      let small := fun (G : Finset (Finset ℕ)) (X : Finset ℕ) =>
        hit G X ∧ ∀ Y : Finset ℕ, Y ⊆ X → hit G Y → X = Y
      (small (insert E F) D ↔ (small F D ∧ (D ∩ E).Nonempty) ∨
        ∃ X : Finset ℕ, small F X ∧ Disjoint X E ∧
          ∃ x ∈ E, D = insert x X ∧ ∀ y ∈ X, ∃ P ∈ F, D ∩ P = {y})) := by
  classical
  intro T F E D he _ hit small
  have crit (A : Finset (Finset ℕ)) (S : Finset ℕ) :
      small A S ↔ hit A S ∧ ∀ y ∈ S, ∃ P ∈ A, S ∩ P = {y} := by
    constructor
    · rintro ⟨hs, hm⟩
      refine ⟨hs,?_⟩
      intro y hy
      by_contra! hn
      have h' : hit A (S.erase y) := by
        refine ⟨(Finset.erase_subset _ _).trans hs.1, ?_⟩
        intro P hp
        obtain ⟨z,hz⟩ := hs.2 P hp
        by_contra hbad
        apply hn P hp
        have hh : ∀ w ∈ S ∩ P, w = y := by
          intro w hw
          by_contra hw'
          exact hbad ⟨w,Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hw',(Finset.mem_inter.mp hw).1⟩,(Finset.mem_inter.mp hw).2⟩⟩
        ext w
        rw [Finset.mem_singleton]
        exact ⟨hh w, fun hw => (hw.trans (hh z hz).symm).symm ▸ hz⟩
      exact Finset.notMem_erase y S ((hm _ (Finset.erase_subset _ _) h') ▸ hy)
    · rintro ⟨hs,hp⟩
      refine ⟨hs, ?_⟩
      intro Y sub hY
      refine Finset.Subset.antisymm ?_ sub
      intro y hy
      obtain ⟨P,hP,eq⟩ := hp y hy
      obtain ⟨z,hz⟩ := hY.2 P hP
      obtain ⟨hzY,hzP⟩ := Finset.mem_inter.mp hz
      have hz' : z ∈ S ∩ P := Finset.mem_inter.mpr ⟨sub hzY,hzP⟩
      rw [eq,Finset.mem_singleton] at hz'
      exact hz' ▸ hzY
  constructor
  · intro h
    obtain ⟨hd,hw⟩ := (crit _ _).mp h
    have hf : hit F D := ⟨hd.1,fun P hp => hd.2 P (Finset.mem_insert_of_mem hp)⟩
    by_cases hsmall : small F D
    · exact Or.inl ⟨hsmall,hd.2 E (by simp)⟩
    right
    rw [crit] at hsmall
    have hu := mt (And.intro hf) hsmall
    push Not at hu
    obtain ⟨x,hx,hx'⟩ := hu
    have hxe : D ∩ E = {x} := by
      obtain ⟨P,hP,eq⟩ := hw x hx
      rcases Finset.mem_insert.mp hP with rfl|hp
      · exact eq
      · exact (hx' P hp eq).elim
    have hxe' : x ∈ E := (Finset.mem_inter.mp (show x ∈ D ∩ E by simp [hxe])).2
    have hy (y : ℕ) (h : y ∈ D.erase x) : ∃ P ∈ F, D ∩ P = {y} := by
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp h
      obtain ⟨P,hP,eq⟩ := hw y hy
      rcases Finset.mem_insert.mp hP with rfl|hp
      · rw [hxe] at eq
        exact (hne (Finset.singleton_inj.mp eq.symm)).elim
      · exact ⟨P,hp,eq⟩
    refine ⟨D.erase x, (crit _ _).mpr ⟨⟨(Finset.erase_subset _ _).trans hd.1,?_⟩,?_⟩,?_,x,hxe',(Finset.insert_erase hx).symm,hy⟩
    · intro P hp
      obtain ⟨z,hz⟩ := hf.2 P hp
      by_contra hn
      have hu : ∀ w ∈ D ∩ P, w = x := by
        intro w hw
        by_contra hm
        obtain ⟨a,b⟩ := Finset.mem_inter.mp hw
        exact hn ⟨w,Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hm,a⟩,b⟩⟩
      apply hx' P hp
      ext w
      rw [Finset.mem_singleton]
      exact ⟨hu w,fun hw => (hw.trans (hu z hz).symm).symm ▸ hz⟩
    · intro y h
      obtain ⟨P,hp,eq⟩ := hy y h
      refine ⟨P,hp,?_⟩
      have hne := (Finset.mem_erase.mp h).1
      ext z
      have hz : z ∈ D ∩ P ↔ z = y := by rw [eq,Finset.mem_singleton]
      simp only [Finset.mem_inter] at hz
      simp only [Finset.mem_inter,Finset.mem_erase,Finset.mem_singleton]
      grind
    · refine Finset.disjoint_left.mpr ?_
      intro y hye hyE
      obtain ⟨hne,hD⟩ := Finset.mem_erase.mp hye
      exact hne (Finset.mem_singleton.mp (hxe ▸ Finset.mem_inter.mpr ⟨hD,hyE⟩))
  · rintro (⟨⟨hf,hm⟩,h⟩ | ⟨X,⟨hx,_⟩,hd,x,hE,rfl,hy⟩)
    · refine ⟨⟨hf.1,?_⟩,fun Y sub hY => hm Y sub ⟨hY.1,fun P hp => hY.2 P (Finset.mem_insert_of_mem hp)⟩⟩
      intro P hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact h
      · exact hf.2 P hp
    · apply (crit _ _).mpr
      refine ⟨⟨Finset.insert_subset (he hE) hx.1,?_⟩,?_⟩
      · intro P hp
        rcases Finset.mem_insert.mp hp with rfl|hp
        · exact ⟨x,by simp [hE]⟩
        · obtain ⟨z,hz⟩ := hx.2 P hp
          obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
          exact ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem a,b⟩⟩
      · intro y h
        rcases Finset.mem_insert.mp h with rfl|h
        · refine ⟨E,by simp,?_⟩
          ext z
          have hd' : z ∈ X → z ∈ E → False := fun a b => Finset.disjoint_left.mp hd a b
          simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
          grind
        · obtain ⟨P,hp,eq⟩ := hy y h
          exact ⟨P,Finset.mem_insert_of_mem hp,eq⟩
