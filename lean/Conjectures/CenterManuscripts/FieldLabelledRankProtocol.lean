import Mathlib

theorem Conjectures.CenterManuscripts.FieldLabelledRankProtocol : (by
  classical
  exact let Red := fun (A B : ℕ → ℕ → Prop) => ∃ step : (ℕ × List ℕ) →. (ℕ ⊕ ℕ), Partrec step ∧ ∀ o : ℕ → ℕ, (∀ q, (∃ z, B q z) → B q (o q)) → ∀ x, (∃ v, A x v) → ∃ (l : List ℕ) (v : ℕ), A x v ∧ Sum.inr v ∈ step (x,l) ∧ ∀ i : Fin l.length, ∃ q, Sum.inl q ∈ step (x,l.take i.val) ∧ (∃ z, B q z) ∧ l.get i = o q; ∀ (T : ℕ → ℕ → Prop) (r : ℕ → ℕ) (labels : ℕ → List ℕ) (torsion : ℕ → ℕ), Computable labels → Computable torsion → (∀ x, 0 < torsion x) → (∀ x, ∀ q ∈ labels x, ∃ z, T q z) → (∀ x, ∀ o : ℕ → ℕ, (∀ q, (∃ z, T q z) → T q (o q)) → ((labels x).filter (fun q => o q == 1)).length = 2^(r x)*torsion x) → Red (fun x z => z = r x) T) := by
  intro Red T r labels torsion cl ct pt ht size
  let lg := fun n : ℕ => Nat.findGreatest (fun i => 2^i = n) n
  have plg : Primrec lg := by
    have hp : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
    exact Primrec.nat_findGreatest Primrec.id
      (Primrec.eq.comp (hp.comp (Primrec.const 2) Primrec.snd) Primrec.fst)
  have gl (n : ℕ) : lg (2^n) = n := by
    apply Nat.pow_right_injective (show 2 ≤ 2 by decide)
    have h : n ≤ 2^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ]; have : 0 < 2^n := by positivity
                     omega
    exact Nat.findGreatest_spec (P := fun i => 2^i = 2^n) h rfl
  let cnt := fun l : List ℕ => (l.filter (fun n => n == 1)).length
  have pc : Primrec cnt := by
    have pf := Primrec.listFilter (Primrec.eq.comp Primrec.id (Primrec.const (1:ℕ)))
    have E : (fun n : ℕ => decide (n = 1)) = (fun n => n == 1) := by
      funext n
      apply Bool.eq_iff_iff.mpr
      simp
    exact (Primrec.list_length.comp pf).of_eq (fun l => by simp only [cnt, id_eq, E])
  let step := fun p : ℕ × List ℕ =>
    Option.casesOn (motive := fun _ => ℕ ⊕ ℕ) ((labels p.1)[p.2.length]?)
      (Sum.inr (lg (cnt p.2 / torsion p.1))) (fun q => Sum.inl q)
  have cs : Computable step := by
    refine Computable.option_casesOn (g := fun _ q => Sum.inl q) ?_ ?_ ?_
    · exact Primrec.list_getElem?.to_comp.comp (cl.comp Computable.fst)
        (Primrec.list_length.to_comp.comp Computable.snd)
    · exact Primrec.sumInr.to_comp.comp (plg.to_comp.comp
        (Primrec.nat_div.to_comp.comp (pc.to_comp.comp Computable.snd) (ct.comp Computable.fst)))
    · exact Primrec.sumInl.to_comp.comp Computable.snd
  refine ⟨fun p => Part.some (step p), cs.partrec, ?_⟩
  intro o ho x _
  refine ⟨(labels x).map o, r x, rfl, ?_, ?_⟩
  · have c : cnt ((labels x).map o) = 2^(r x)*torsion x := by
      simpa [cnt, List.filter_map, Function.comp_def] using size x o ho
    simp [step, c, Nat.mul_div_cancel _ (pt x), gl]
  · intro i
    have hi : i.val < (labels x).length := by simpa using i.isLt
    refine ⟨(labels x)[i.val], ?_, ht x _ (List.getElem_mem hi), ?_⟩
    · simp [step, List.length_take, min_eq_left hi.le, hi]
    · simp
