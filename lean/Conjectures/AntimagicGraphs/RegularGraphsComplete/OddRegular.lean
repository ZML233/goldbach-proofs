import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddSetup
import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddAdjacentStage
import Conjectures.AntimagicGraphs.RegularGraphsComplete.LayerSorting
import Conjectures.AntimagicGraphs.RegularGraphsComplete.Components

namespace AntimagicResearch.RegularOdd
open SimpleGraph Finset AntimagicResearch.Regular AntimagicResearch.Regular.LayerParents

theorem connected_odd_regular (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 0 < k) (hC : G.Connected)
    (hg : G.IsRegularOfDegree (2*k+1)) : IsAntimagic G := by
  classical
  obtain ⟨root⟩ := hC.nonempty
  obtain ⟨C,hN,hOpen,hEnd⟩ := depth_covers G root hC
  obtain ⟨P,up⟩ := choose_parents_for_cover G root hC C
  have rest (i : ℕ) := cover_rest_eq G root C up i
  let owner := stage G root hC P.tag
  let J := {i : ℕ // i+1 ≤ Fintype.card V}
  have H (j : J) := prepare_layer_rank G root hC P j.val j.prop (C j.val) (rest j.val)
  choose f r₀ hval hGood using H
  let ι : J ↪ Fin (3*(Fintype.card V+1)) :=
    ⟨fun j => restKey (V:=V) j.val,
      fun a b h => Subtype.ext (restKey_inj a.val b.val a.prop b.prop h)⟩
  letI (i : Fin (3*(Fintype.card V+1))) :
      Nonempty (Fiber owner i ≃ Fin (blockSize owner i)) :=
    ⟨Fintype.equivFin _⟩
  obtain ⟨base,hbase⟩ := extend_buckets (fun i => Fiber owner i ≃ Fin (blockSize owner i)) ι r₀
  obtain ⟨r,hfix,hsame⟩ := P.exists_sorted_layers hC base
  apply P.isAntimagic_of_layers hC (show 2 ≤ 2*k+1 by omega) hg r hsame
  intro u v hEq hnear
  let i := level G root v
  have hi : i+1 ≤ Fintype.card V := by
    have Hh := level_lt_card G root hC u
    have HEq : level G root u=i+1 := hEq
    omega
  let j : J := ⟨i,hi⟩
  have hr : r (restKey (V:=V) i)=r₀ j := by
    exact (hfix _ (fun a _ _ => (restKey_ne_sigmaKey i a).symm)).trans (hbase j)
  have hEqOn := P.full_label_on_rest hC i hi (f j) r (fun e => by
    rw [hr]
    exact hval j e)
  have hActual : ∀ t ∈ (C i).trails,
      WalkGood (↑(layer G root (i+1)) : Set V) t.p (fullLabelOf G owner r)
        (blockFirst owner (restKey (V:=V) i)+blockLast owner (restKey (V:=V) i)) := by
    intro t ht
    apply (hGood j t ht).congr
    intro e he
    exact hEqOn ((rest i) ▸ (edge_mem_trailSet ht he))
  exact adjacent_stage_weight G P hC (i:=i) hnear hg hEq rfl (C i) (rest i)
    (hN i) (hOpen i) (hEnd i) r hActual

theorem odd_regular (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d) (ho : Odd d) (hg : G.IsRegularOfDegree d) :
    IsAntimagic G := by
  obtain ⟨k,hk⟩ := ho
  have hd' : d=2*k+1 := by omega
  have hp : 0 < k := by omega
  apply regular_of_connected V G d (by omega) hg
  intro W _ _ H _ hC hreg
  exact connected_odd_regular W H k hp hC (hd' ▸ hreg)

end AntimagicResearch.RegularOdd
