import Conjectures.AntimagicGraphs.RegularGraphsComplete.Intervals

namespace AntimagicResearch.Regular
open Finset
noncomputable section

section Refine
variable {E : Type*} [Fintype E] {n : ℕ} (owner : E → Fin n)

abbrev Fiber (i : Fin n) := {e : E // owner e=i}

def blockSize (i : Fin n) := Fintype.card (Fiber owner i)

abbrev LocalRanks := ∀ i, Fiber owner i ≃ Fin (blockSize owner i)

def packed (r : LocalRanks owner) : E ≃ Fin (∑ i, blockSize owner i) :=
  ((Equiv.sigmaFiberEquiv owner).symm.trans (Equiv.sigmaCongrRight r)).trans finSigmaFinEquiv

theorem packed_val (r : LocalRanks owner) (e : E) :
    (packed owner r e).val =
      edgePrefix (blockSize owner) (owner e) + (r (owner e) ⟨e,rfl⟩).val :=
  sigma_rank_val _ _ _

def globalRank (r : LocalRanks owner) : E ≃ Fin (Fintype.card E) :=
  (packed owner r).trans (finCongr (by simpa only [Fintype.card_fin] using
    (Fintype.card_congr (packed owner r)).symm))

theorem global_rank_val (r : LocalRanks owner) (e : E) :
    (globalRank owner r e).val =
      edgePrefix (blockSize owner) (owner e) + (r (owner e) ⟨e,rfl⟩).val :=
  packed_val owner r e

theorem global_rank_fiber (r : LocalRanks owner) {i : Fin n} (e : Fiber owner i) :
    (globalRank owner r e.val).val = edgePrefix (blockSize owner) i + (r i e).val := by
  obtain ⟨e,h⟩ := e
  subst i
  exact global_rank_val owner r e

theorem global_rank_lt (r : LocalRanks owner) {a b : E} (h : owner a<owner b) :
    globalRank owner r a < globalRank owner r b := by
  change (globalRank owner r a).val < (globalRank owner r b).val
  rw [global_rank_val,global_rank_val]
  have hsep := prefix_sep (blockSize owner) h
  have ha := (r (owner a) ⟨a,rfl⟩).isLt
  omega

theorem rank_eq_of_same (r s : LocalRanks owner) (e : E) (h : r (owner e)=s (owner e)) :
    globalRank owner r e = globalRank owner s e := by
  apply Fin.ext
  rw [global_rank_val,global_rank_val,h]

end Refine

theorem sortedRank {W : Type*} [Fintype W] (score : W → ℕ) :
    ∃ r : W ≃ Fin (Fintype.card W), ∀ a b, r a < r b → score a ≤ score b := by
  classical
  let code (v : W) : ℕ ×ₗ Fin (Fintype.card W) := toLex (score v,Fintype.equivFin W v)
  have hinj : Function.Injective code := by
    intro a b eq
    apply (Fintype.equivFin W).injective
    exact congrArg (fun z => (ofLex z).2) eq
  let S : Finset (ℕ ×ₗ Fin (Fintype.card W)) := Finset.univ.image code
  have hS : S.card = Fintype.card W := by
    simp [S,Finset.card_image_of_injective _ hinj]
  let e : W ≃ S := Equiv.ofBijective
    (fun v => ⟨code v,Finset.mem_image_of_mem _ (mem_univ v)⟩)
    ⟨fun a b eq => hinj (congrArg Subtype.val eq), fun v => by
      obtain ⟨a,_,eq⟩ := mem_image.mp v.prop
      exact ⟨a,Subtype.ext eq⟩⟩
  let er := S.orderIsoOfFin hS
  use e.trans er.symm.toEquiv
  intro a b h
  have hh : e a < e b := er.symm.lt_iff_lt.mp h
  change code a < code b at hh
  rw [Prod.Lex.toLex_lt_toLex] at hh
  exact hh.elim (fun z => z.le) (fun z => z.1.le)

theorem choose_by_blocks {n : ℕ} {R : Fin n → Type*} [∀ i, Nonempty (R i)]
    (Q : (i : Fin n) → ((j : Fin n) → R j) → Prop)
    (causal : ∀ (i : Fin n) (f g : ∀ j, R j), (∀ j, j ≤ i → f j = g j) → (Q i f ↔ Q i g))
    (canExtend : ∀ (i : Fin n) (f : ∀ j, R j), ∃ r : R i, Q i (Function.update f i r)) :
    ∃ f, ∀ i, Q i f := by
  have build (k : ℕ) : k≤n → ∃ f, ∀ i, i.val<k → Q i f := by
    induction k with
    | zero => exact fun _ => ⟨fun _ => Classical.choice inferInstance,fun i h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      intro hk
      have hkn : k<n := hk
      let i : Fin n := ⟨k,hkn⟩
      obtain ⟨f,hf⟩ := ih (by omega)
      obtain ⟨r,hr⟩ := canExtend i f
      refine ⟨Function.update f i r,?_⟩
      intro j hj
      by_cases He : j=i
      · exact He.symm ▸ hr
      · have Hlt : j.val<k := by
          have hn : j.val ≠ k := fun e => He (Fin.ext e)
          omega
        exact (causal j f _ fun z hz => (Function.update_of_ne
          (fun e => by have hz' : z.val≤j.val := hz; rw [e] at hz'; exact (Nat.not_le_of_lt Hlt) hz') r f).symm).mp
          (hf j Hlt)
  obtain ⟨f,hf⟩ := build n le_rfl
  exact ⟨f,fun i => hf i i.isLt⟩

end

end AntimagicResearch.Regular
