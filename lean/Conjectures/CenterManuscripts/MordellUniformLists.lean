import Mathlib.Computability.Partrec
import Mathlib.Data.List.Dedup

/- Mathematical context: Taoyu Zhu, Hilbert Tenth Problem in Two Variables
   over the Rationals, Lemma 4.2 (revision 6a1c1f1dbf).
   We work directly with the given programs on natural number codes. -/

noncomputable section
namespace MordellImages

private abbrev State := ℕ × List ℕ × List ℕ

-- A returned none adds nothing. An undefined computation blocks the step.
private def step (v : (ℕ × ℕ) →. Option ℕ) (s : State) : Part (List ℕ ⊕ State) :=
  Option.casesOn s.2.1.head? (Part.some (Sum.inl s.2.2)) fun i =>
    (v (s.1, i)).map fun o => Sum.inr (s.1, s.2.1.tail, s.2.2 ++ o.toList)

open Computable in
private theorem step_rec {v : (ℕ × ℕ) →. Option ℕ} (hv : Partrec v) : Partrec (step v) := by
  unfold step
  refine Partrec.optionCasesOn_right (Primrec.list_head?.to_comp.comp (fst.comp snd))
    (sumInl.comp (snd.comp snd)) ?_
  unfold Partrec₂
  refine Partrec.map (hv.comp ((fst.comp fst).pair snd)) ?_
  apply Computable₂.mk
  have hs : Computable (fun p : (State × ℕ) × Option ℕ => p.1.1) := fst.comp fst
  have hr := snd.comp hs
  exact sumInr.comp ((fst.comp hs).pair
    ((Primrec.list_tail.to_comp.comp (fst.comp hr)).pair
      (list_append.comp (snd.comp hr) (Primrec.optionToList.to_comp.comp snd))))

private theorem collect (v : (ℕ × ℕ) →. Option ℕ) (c : ℕ) (l a : List ℕ)
    (h : ∀ i ∈ l, (v (c, i)).Dom) :
    ∃ w ∈ PFun.fix (step v) (c, l, a), ∀ z,
      z ∈ w ↔ z ∈ a ∨ ∃ i ∈ l, some z ∈ v (c, i) := by
  induction l generalizing a with
  | nil =>
    exact ⟨a, PFun.fix_stop (Part.mem_some _), by simp⟩
  | cons i l ih =>
    obtain ⟨o, ho⟩ := Part.dom_iff_mem.mp (h i List.mem_cons_self)
    obtain ⟨w, hw, hw'⟩ := ih (a ++ o.toList) (fun j hj => h j (List.mem_cons_of_mem i hj))
    refine ⟨w, PFun.mem_fix_iff.mpr (.inr ⟨(c, l, a ++ o.toList), ?_, hw⟩), ?_⟩
    · exact Part.mem_map (fun b : Option ℕ => Sum.inr (c, l, a ++ b.toList)) ho
    · intro z
      rw [hw']
      simp [Part.eq_some_iff.mpr ho, or_assoc, eq_comm]


open Primrec in
private theorem dedup_rec : Primrec (fun l : List ℕ => l.dedup) := by
  have hm : PrimrecRel (fun (l : List ℕ) (n : ℕ) => n ∈ l) :=
    (Primrec.eq (α := ℕ)).exists_mem_list.of_eq (by simp)
  have hf : Primrec (fun l : List ℕ =>
      l.foldr (fun n a => if n ∈ a then a else n :: a) ([] : List ℕ)) := by
    refine Primrec.list_foldr (h := fun _ p => if p.1 ∈ p.2 then p.2 else p.1 :: p.2)
      Primrec.id (Primrec.const []) ?_
    exact Primrec₂.mk (Primrec.ite (hm.comp (snd.comp snd) (fst.comp snd))
      (snd.comp snd) (list_cons.comp (fst.comp snd) (snd.comp snd)))
  refine hf.of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons n l ih => rw [List.foldr_cons, ih, List.dedup_cons']

end MordellImages
open MordellImages

open Computable in
theorem Conjectures.CenterManuscripts.MordellUniformLists : (by
  classical
  exact let Lists := fun (D : Set ℕ) (A : ℕ → Set ℕ) => ∃ f : ℕ →. List ℕ, Partrec f ∧ ∀ x ∈ D, ∃ l ∈ f x, l.Nodup ∧ ∀ z, (z ∈ l ↔ z ∈ A x); let Bridge := fun (D : Set ℕ) (A : ℕ → Set ℕ) (E : Set ℕ) (B : ℕ → Set ℕ) => ∃ (model : ℕ →. (ℕ × ℕ × List ℕ)) (v : (ℕ × ℕ) →. Option ℕ), Partrec model ∧ Partrec v ∧ ∀ x ∈ D, ∃ t ∈ model x, t.1 ∈ E ∧ (∀ i ∈ B t.1, (v (t.2.1,i)).Dom) ∧ ∀ z, (z ∈ A x ↔ z ∈ t.2.2 ∨ ∃ i ∈ B t.1, some z ∈ v (t.2.1,i)); ∀ (D E : Set ℕ) (A B : ℕ → Set ℕ), Bridge D A E B → Bridge E B D A → (Lists D A ↔ Lists E B)) := by
  intro Lists Bridge
  have transfer : ∀ (D E : Set ℕ) (A B : ℕ → Set ℕ), Bridge D A E B →
      Lists E B → Lists D A := by
    intro D E A B hbr hlist
    obtain ⟨model, v, hm, hv, hs⟩ := hbr
    obtain ⟨f, hf, hl⟩ := hlist
    -- Seed the accumulator with exceptional points, even if no point lifts.
    refine ⟨fun x => (model x).bind fun t => (f t.1).bind fun l =>
      (PFun.fix (step v) (t.2.1, l, t.2.2)).map List.dedup, ?_, ?_⟩
    · refine Partrec.bind hm ?_
      unfold Partrec₂
      refine Partrec.bind (hf.comp (fst.comp snd)) ?_
      unfold Partrec₂
      refine Partrec.map ((step_rec hv).fix.comp ?_) ?_
      · exact (fst.comp (snd.comp (snd.comp fst))).pair
          (snd.pair (snd.comp (snd.comp (snd.comp fst))))
      · exact Computable₂.mk (dedup_rec.to_comp.comp snd)
    · intro x hx
      obtain ⟨t, ht, he, hd, ha⟩ := hs x hx
      obtain ⟨l, hfl, _, hb⟩ := hl t.1 he
      obtain ⟨w, hw, hw'⟩ := collect v t.2.1 l t.2.2 (fun i hi => hd i ((hb i).mp hi))
      refine ⟨w.dedup, Part.mem_bind ht (Part.mem_bind hfl (Part.mem_map _ hw)),
        List.nodup_dedup _, ?_⟩
      intro z
      simp only [List.mem_dedup, hw', ha, hb]
  intro D E A B hab hba
  exact ⟨transfer E D B A hba, transfer D E A B hab⟩

end

