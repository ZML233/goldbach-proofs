import Mathlib.Computability.Partrec
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Choose

set_option maxHeartbeats 1800000 in
theorem Conjectures.CenterManuscripts.FieldClassificationMerge : (by
  classical
  exact ∀ (Z : ℕ → Set ℕ) (pieces : ℕ → List ℕ) (U : ℕ → Set ℕ) (desc : ℕ → Set ℕ) (solve : ℕ →. (List ℕ ⊕ (ℕ × ℕ))), Computable pieces → Partrec solve → (∀ x, Z x = ⋃ i ∈ (pieces x).toFinset, U i) → (∀ x, ∀ i ∈ pieces x, ∃ a ∈ solve i, (match a with | .inl l => U i = ↑l.toFinset | .inr p => U i = desc p.1 ∧ (U i).Infinite ∧ p.2 ∈ U i)) → ∃ f : ℕ → (List ℕ × List (ℕ × ℕ)), Computable f ∧ ∀ x, (f x).1.Nodup ∧ (∀ p ∈ (f x).2, (desc p.1).Infinite ∧ p.2 ∈ desc p.1) ∧ Z x = ↑(f x).1.toFinset ∪ ⋃ p ∈ (f x).2.toFinset, desc p.1 ∧ ((f x).2 = [] ↔ (Z x).Finite)) := by
  classical
  intro Z pieces U desc solve cp cs cover valid
  let Acc := List ℕ × List (ℕ × ℕ)
  let Ans := List ℕ ⊕ (ℕ × ℕ)
  have pd : Primrec (@List.dedup ℕ _) := by
    let ins : ℕ × List ℕ → List ℕ := fun t =>
      cond (t.2.any (fun y => t.1 == y)) t.2 (t.1 :: t.2)
    have pi : Primrec ins := by
      have pa : Primrec fun t : ℕ × List ℕ => t.2.any (fun y => t.1 == y) :=
        Primrec.list_any Primrec.snd
          (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      exact Primrec.cond pa Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)
    have pf : Primrec (fun l : List ℕ => l.foldr (fun x z => ins (x,z)) []) :=
      Primrec.list_foldr (h := fun _ p => ins p) Primrec.id (Primrec.const [])
        (pi.comp Primrec.snd).to₂
    apply pf.of_eq
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons, ih, List.dedup_cons']
      simp [ins, Bool.cond_eq_ite]
  let combine : Acc → Ans → Acc := fun v a => Sum.casesOn a
    (fun l => ((l ++ v.1).dedup, v.2)) (fun p => (v.1, p :: v.2))
  have cc : Computable₂ combine := by
    have cl : Computable₂ (fun t : Acc × Ans => fun l : List ℕ =>
        ((l ++ t.1.1).dedup, t.1.2)) :=
      ((pd.to_comp.comp (Computable.list_append.comp Computable.snd
        (Computable.fst.comp (Computable.fst.comp Computable.fst)))).pair
        (Computable.snd.comp (Computable.fst.comp Computable.fst))).to₂
    have cr : Computable₂ (fun t : Acc × Ans => fun p : ℕ × ℕ =>
        (t.1.1, p :: t.1.2)) :=
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.list_cons.comp Computable.snd
          (Computable.snd.comp (Computable.fst.comp Computable.fst)))).to₂
    exact Computable.sumCasesOn Computable.snd cl cr
  let step : ℕ → ℕ × Acc → Part Acc := fun x w =>
    (solve ((pieces x).getD w.1 0)).map (combine w.2)
  have cstep : Partrec₂ step := by
    have idx : Computable fun t : ℕ × ℕ × Acc => (pieces t.1).getD t.2.1 0 :=
      (Primrec.list_getD 0).to_comp.comp (cp.comp Computable.fst)
        (Computable.fst.comp Computable.snd)
    have cm : Computable₂ fun t : ℕ × ℕ × Acc => fun a => combine t.2.2 a :=
      (cc.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd).to₂
    exact (cs.comp idx).map cm
  let run : ℕ → ℕ → Part Acc := fun x => Nat.rec (motive := fun _ => Part Acc)
    (Part.some ([], [])) (fun j old => old.bind fun v => step x (j,v))
  have pr : Partrec (fun x => run x (pieces x).length) :=
    Partrec.nat_rec (Computable.list_length.comp cp) (Partrec.const' (Part.some ([],[]))) cstep
  let good := fun (l : List ℕ) (v : Acc) =>
    v.1.Nodup ∧ (∀ p ∈ v.2, (desc p.1).Infinite ∧ p.2 ∈ desc p.1) ∧
    ∀ z, (∃ i ∈ l, z ∈ U i) ↔ z ∈ v.1 ∨ ∃ p ∈ v.2, z ∈ desc p.1
  have invariant (x j : ℕ) (hj : j ≤ (pieces x).length) :
      ∃ v ∈ run x j, good ((pieces x).take j) v := by
    induction j with
    | zero =>
      refine ⟨([], []), Part.mem_some _, ?_⟩
      simp [good]
    | succ j ih =>
      have lt : j < (pieces x).length := hj
      obtain ⟨v, hv, nd, sound, rep⟩ := ih (Nat.le_of_lt lt)
      obtain ⟨a, ha, spec⟩ := valid x (pieces x)[j] (List.getElem_mem lt)
      have hi : (pieces x).getD j 0 = (pieces x)[j] := by
        simp [List.getD_eq_getElem?_getD, lt]
      refine ⟨combine v a, ?_, ?_⟩
      · change combine v a ∈ (run x j).bind (fun w => step x (j,w))
        apply Part.mem_bind hv
        change combine v a ∈ (solve ((pieces x).getD j 0)).map (combine v)
        rw [hi]
        exact Part.mem_map _ ha
      · rw [List.take_succ_eq_append_getElem lt]
        cases a with
        | inl l =>
          change U (pieces x)[j] = ↑l.toFinset at spec
          refine ⟨List.nodup_dedup _, sound, ?_⟩
          intro z
          change (∃ i ∈ (pieces x).take j ++ [(pieces x)[j]], z ∈ U i) ↔
            z ∈ (l ++ v.1).dedup ∨ ∃ p ∈ v.2, z ∈ desc p.1
          simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or,
            exists_eq_left, rep z, spec, Finset.mem_coe, List.mem_toFinset, List.mem_dedup]
          simp only [or_assoc, or_comm]
        | inr p =>
          change U (pieces x)[j] = desc p.1 ∧ (U (pieces x)[j]).Infinite ∧ p.2 ∈ U (pieces x)[j] at spec
          obtain ⟨e, inf, mem⟩ := spec
          rw [e] at inf mem
          refine ⟨nd, ?_, ?_⟩
          · change ∀ q ∈ p :: v.2, (desc q.1).Infinite ∧ q.2 ∈ desc q.1
            simp only [List.mem_cons]
            rintro q (rfl | hq)
            · exact ⟨inf, mem⟩
            · exact sound _ hq
          · intro z
            change (∃ i ∈ (pieces x).take j ++ [(pieces x)[j]], z ∈ U i) ↔
              z ∈ v.1 ∨ ∃ q ∈ p :: v.2, z ∈ desc q.1
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_and_right,
              exists_or, exists_eq_left, rep z, e]
            simp only [or_assoc, or_left_comm, or_comm]
  choose f hf hg using fun x => invariant x (pieces x).length le_rfl
  refine ⟨f, pr.of_eq_tot hf, ?_⟩
  intro x
  obtain ⟨nd, sound, rep⟩ := hg x
  rw [List.take_length] at rep
  have eq : Z x = ↑(f x).1.toFinset ∪ ⋃ p ∈ (f x).2.toFinset, desc p.1 := by
    rw [cover]
    ext z
    simpa only [Set.mem_iUnion, Set.mem_union, Finset.mem_coe, List.mem_toFinset, exists_prop] using rep z
  refine ⟨nd, sound, eq, ?_⟩
  constructor
  · intro hn
    rw [eq, hn]
    simp
  · intro hfin
    by_contra hn
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hn
    apply (sound p hp).1
    apply hfin.subset
    intro z hz
    rw [eq]
    exact Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨List.mem_toFinset.mpr hp,hz⟩⟩)
