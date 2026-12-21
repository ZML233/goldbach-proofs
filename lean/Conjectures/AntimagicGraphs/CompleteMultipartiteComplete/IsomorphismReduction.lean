import Mathlib
import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies

namespace Conjectures.AntimagicGraphs.CompleteMultipartiteCompleteHelpers

open SimpleGraph

lemma completeMultipartite_iso_canonical (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcm : G.IsCompleteMultipartite) (hcard : 3 ≤ Fintype.card V) :
    ∃ (r : ℕ) (n : Fin r → ℕ), 2 ≤ r ∧ Monotone n ∧ (∀ i, 1 ≤ n i) ∧
      Nonempty (G ≃g completeMultipartiteGraph (fun i : Fin r => Fin (n i))) := by
  classical
  let e0 := hcm.iso
  let C := Quotient hcm.setoid
  let P : C → Type := fun c => {x : V // hcm.setoid.r c.out x}
  let _ : Fintype C := Fintype.ofFinite C
  let _ : ∀ c, Fintype (P c) := fun c => Fintype.ofFinite (P c)
  have hnonempty : ∀ c : C, Nonempty (P c) := fun c => ⟨⟨c.out, hcm.setoid.refl c.out⟩⟩
  let r : ℕ := Fintype.card C
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r ≤ 1 := by omega
    have hsub : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hr1
    have hno_adj : ∀ x y : Σ c : C, P c, ¬ (completeMultipartiteGraph P).Adj x y := by
      intro x y hxy
      simp only [completeMultipartiteGraph, comap_adj, top_adj, ne_eq] at hxy
      exact hxy (Subsingleton.elim x.1 y.1)
    have h2 : 1 < Fintype.card V := by omega
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp h2
    obtain ⟨w, hadj⟩ := (SimpleGraph.degree_pos_iff_exists_adj (G := G) (v := u)).mp
      ((hconn u v).degree_pos_left huv)
    exact hno_adj (e0 u) (e0 w) (e0.map_rel_iff.mpr hadj)
  let cEquiv : Fin r ≃ C := (Fintype.equivFin C).symm
  let σ : Equiv.Perm (Fin r) := Tuple.sort (fun i => Fintype.card (P (cEquiv i)))
  let cSort : Fin r ≃ C := σ.trans cEquiv
  let n : Fin r → ℕ := fun i => Fintype.card (P (cSort i))
  have hmono : Monotone n := Tuple.monotone_sort (fun i => Fintype.card (P (cEquiv i)))
  have hn1 : ∀ i, 1 ≤ n i := fun i =>
    @Fintype.card_pos (P (cSort i)) _ (hnonempty (cSort i))
  let eParts : ∀ i : Fin r, P (cSort i) ≃ Fin (n i) := fun i => Fintype.equivFin (P (cSort i))
  let eV : (Σ c : C, P c) ≃ (Σ i : Fin r, Fin (n i)) :=
    (Equiv.sigmaCongrLeft cSort).symm.trans (Equiv.sigmaCongrRight eParts)
  let eGraph : completeMultipartiteGraph P ≃g
      completeMultipartiteGraph (fun i : Fin r => Fin (n i)) :=
    { toEquiv := eV
      map_rel_iff' := by
        intro x y
        rw [completeMultipartiteGraph, comap_adj, top_adj, ne_eq,
          completeMultipartiteGraph, comap_adj, top_adj, ne_eq]
        change cSort.symm x.1 ≠ cSort.symm y.1 ↔ x.1 ≠ y.1
        exact not_congr cSort.symm.injective.eq_iff }
  exact ⟨r, n, hr2, hmono, hn1, ⟨e0.trans eGraph⟩⟩

end Conjectures.AntimagicGraphs.CompleteMultipartiteCompleteHelpers
