import Mathlib.Computability.Partrec

theorem Conjectures.CenterManuscripts.MordellPartialImages : (by
  classical
  exact ∀ (v : (ℕ × ℕ) →. Option ℕ), Partrec v → ∃ f : (ℕ × List ℕ) →. List ℕ, Partrec f ∧ ∀ c l, (∀ i ∈ l, (v (c,i)).Dom) → ∃ w ∈ f (c,l), ∀ z, (z ∈ w ↔ ∃ i ∈ l, some z ∈ v (c,i))) := by
  classical
  intro v hv
  let add := fun (a : List ℕ) (b : Option ℕ) => Option.casesOn (motive := fun _ => List ℕ) b a (fun x => x :: a)
  have ca : Computable₂ add := by
    change Computable (fun p : List ℕ × Option ℕ => add p.1 p.2)
    exact Computable.option_casesOn Computable.snd Computable.fst
      (Computable.list_cons.comp Computable.snd (Computable.fst.comp Computable.fst)).to₂
  let step := fun (p : ℕ × List ℕ) (q : ℕ × List ℕ) =>
    (v (p.1,p.2.getD q.1 0)).map (add q.2)
  have cs : Partrec₂ step := by
    change Partrec (fun p : (ℕ × List ℕ) × (ℕ × List ℕ) => step p.1 p.2)
    have a : Computable (fun p : (ℕ × List ℕ) × (ℕ × List ℕ) =>
        (p.1.1,p.1.2.getD p.2.1 0)) :=
      (Computable.fst.comp Computable.fst).pair
        ((Primrec.list_getD 0).to_comp.comp (Computable.snd.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
    exact (hv.comp a).map (ca.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd).to₂
  let run := fun (p : ℕ × List ℕ) (n : ℕ) => Nat.rec (motive := fun _ => Part (List ℕ))
    (Part.some []) (fun k acc => acc.bind fun a => step p (k,a)) n
  refine ⟨fun p => run p p.2.length,Partrec.nat_rec
    (Computable.list_length.comp Computable.snd) (Computable.const []).partrec cs,?_⟩
  intro c l dom
  have aux (n : ℕ) (h : n ≤ l.length) : ∃ a ∈ run (c,l) n,
      ∀ z, z ∈ a ↔ ∃ i ∈ l.take n, some z ∈ v (c,i) := by
    induction n with
    | zero => exact ⟨[],Part.mem_some _,by simp⟩
    | succ n ih =>
      obtain ⟨a,ha,H⟩ := ih (by omega)
      have hn : n < l.length := h
      obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp (dom l[n] (List.getElem_mem hn))
      refine ⟨add a b,Part.mem_bind_iff.mpr ⟨a,ha,?_⟩,?_⟩
      · apply (Part.mem_map_iff _).mpr
        refine ⟨b,?_,rfl⟩
        simpa [List.getD,hn] using hb
      intro z
      rw [List.take_succ_eq_append_getElem hn]
      have eq : some z ∈ v (c,l[n]) ↔ some z = b :=
        ⟨fun hz => Part.mem_unique hz hb,fun h => h.symm ▸ hb⟩
      simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left,eq]
      cases b <;> simp [add,H,or_comm]
  simpa using aux l.length le_rfl
