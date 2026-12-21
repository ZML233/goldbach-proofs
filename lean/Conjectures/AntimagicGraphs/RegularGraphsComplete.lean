import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenTrailAssemble
import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenClassifiedPartition

open AntimagicResearch.RegularEven

private theorem connected_even_antimagic (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 0 < k)
    (hC : G.Connected) (hg : G.IsRegularOfDegree (2*k+2)) : AntimagicResearch.IsAntimagic G := by
  classical
  obtain ⟨root⟩ := hC.nonempty
  obtain ⟨D⟩ := exists_context G root k hk hC hg
  apply D.prove_positive_layers hC hg
  intro i _
  obtain ⟨Q,Bad,hN,hQ,hEnd,hBad,hCompat,hStart⟩ := D.exists_classified_partition i.val hC hg
  exact D.label_classified hC i Q Bad hN hQ hEnd hBad hCompat hStart

theorem Conjectures.AntimagicGraphs.RegularGraphsComplete : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    2 ≤ d → G.IsRegularOfDegree d → IsAntimagic G) := by
  exact combine_regular_proofs connected_even_antimagic
