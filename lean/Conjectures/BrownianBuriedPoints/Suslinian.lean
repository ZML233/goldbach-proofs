import Conjectures.BrownianBuriedPoints.Suslinian.Trio

-- SPDX-License-Identifier: Apache-2.0
/-!
At the last visit before a time gap, an unoccupied component would be
imitated by occupied components for every test from a countable family.
Two local marks and an additional far-end constraint suffice. Three distinct
imitators would give three disjoint rows to the same three planar targets.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.SuslinianAux
open ExcursionsBrownianBase FrozenTargets SupportAux MarkedClosureAux.Triple

variable {f : Ω} {x : ℂ} {L M : Set ℂ}

lemma apart (hL : live f L) (hM : live f M) (hn : L ≠ M) :
    Disjoint L (closure M) := by
  obtain ⟨⟨_,_,rfl⟩,_⟩ := hL
  obtain ⟨⟨_,hy,rfl⟩,_⟩ := hM
  apply disjoint_left.mpr
  intro z hz hz'
  have he := (CatalogueProof.restore hy).subset ⟨hz',connectedComponentIn_subset _ _ hz⟩
  exact hn ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq he).symm)

lemma positive_of_imitated (hx : x ∈ KSet (T f 1)) (hn : ¬ (DComp f 1 x).Subsingleton)
    (hi : occMass f 1 (DComp f 1 x) = 0 →
      Imitated pairRule (T f 1) (DComp f 1 x) {L | live f L}) :
    0 < occMass f 1 (DComp f 1 x) := by
  by_contra! hzero
  have hm := le_antisymm hzero zero_le
  have ht : IsClosed (T f 1) := (isCompact_Icc.image (continuous_X f)).isClosed
  have hs : DComp f 1 x ⊆ T f 1 := (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨A,B,D,p,q,y,ha,hb,hd,hd',hab,hbd,hq,hp,hpa,hy,hr⟩ :=
    find_marks ht hs isPreconnected_connectedComponentIn hn (hi hm)
  obtain ⟨L,hL,hL',_⟩ := hr ∅ isClosed_empty (notMem_empty _)
  have hyL := disjoint_left.mp (live_disjoint hx hm hL) hy
  obtain ⟨M,hM,hM',hML⟩ := hr _ isClosed_closure hyL
  have hyM := disjoint_left.mp (live_disjoint hx hm hM) hy
  obtain ⟨N,hN,hN',hNL⟩ := hr _ (isClosed_closure.union isClosed_closure)
    (fun e => e.elim hyL hyM)
  have h10 : M ≠ L := fun e => hML (e.le.trans subset_closure)
  have h20 : N ≠ L := fun e => hNL ((e.le.trans subset_closure).trans subset_union_left)
  have h21 : N ≠ M := fun e => hNL ((e.le.trans subset_closure).trans subset_union_right)
  let Q : Idx → Set ℂ := ![L,M,N]
  have hu (i : Idx) : live f (Q i) ∧ Reaches A B q p D (Q i) := by
    fin_cases i
    · exact ⟨hL,hL'⟩
    · exact ⟨hM,hM'⟩
    · exact ⟨hN,hN'⟩
  have hj : Function.Injective Q := by
    intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h10 e.symm).elim
    · exact (h20 e.symm).elim
    · exact (h10 e).elim
    · rfl
    · exact (h21 e.symm).elim
    · exact (h20 e).elim
    · exact (h21 e).elim
    · rfl
  refine obstruction (T := Q) ha hb hd hd' hab hbd hq hp hpa ?_ ?_
    (fun i j h => apart (hu i).1 (hu j).1 (mt (@hj i j) h)) (fun i => (hu i).2)
  · intro i
    obtain ⟨a,_,he⟩ := (hu i).1.1
    rw [he]
    exact isPreconnected_connectedComponentIn
  · intro i
    obtain ⟨a,ha',he⟩ := (hu i).1.1
    apply disjoint_left.mpr
    intro z hz hz'
    have hz'K := (connectedComponentIn_subset _ _) (he.le hz)
    have hzy := (CatalogueProof.restore hx).subset ⟨hz',hz'K⟩
    exact disjoint_left.mp (live_disjoint hx hm (hu i).1) hzy (subset_closure hz)

theorem all_windows {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : ∀ᵐ f ∂P.prod P, Sus (T f 1))
    (a b : ℕ → ℝ) (hab : ∀ n, 0 ≤ a n ∧ a n < b n) :
    ∀ᵐ f ∂P.prod P, ∀ n, Occupied f (Icc (a n) (b n)) := by
  refine ae_windows hB.toIsPreBrownianReal ?_ a b hab
  filter_upwards [missed_imitated hB hs pair_valid] with f hf
  intro x hx hn
  exact positive_of_imitated hx hn (hf x hx hn)

end Conjectures.BrownianBuriedPoints.SuslinianAux

theorem Conjectures.BrownianBuriedPoints.Suslinian : (by
  classical
  exact
    let F := ContinuousMap NNReal ℝ
    let Ω := F × F
    let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
    let I := Set.Icc (0:ℝ) 1
    let T (f : Ω) (u : ℝ) := X f '' Set.Icc 0 u
    let K (S : Set ℂ) := S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}
    let D (f : Ω) (u : ℝ) := connectedComponentIn (K (T f u))
    let E : Set Ω := {f | ¬IsTotallyDisconnected (K (T f 1))}
    let L := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    ∀ P : MeasureTheory.Measure F, MeasureTheory.IsProbabilityMeasure P →
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    let sus (S : Set ℂ) := ∀ A : Set (Set ℂ), (∀ C ∈ A, C ⊆ S ∧ IsCompact C ∧ IsConnected C ∧ ¬C.Subsingleton) → (∀ C ∈ A, ∀ B ∈ A, C ≠ B → Disjoint C B) → A.Countable
    (∀ᶠ f in MeasureTheory.ae μ, sus (T f 1)) →
    ∀ a b : ℕ → ℝ, (∀ n, 0 ≤ a n ∧ a n < b n) →
    ∀ᶠ f in MeasureTheory.ae μ, ∀ n : ℕ,
    let J := Set.Icc (a n) (b n)
    let S := K (X f '' J)
    ∀ x ∈ S, ¬(connectedComponentIn S x).Subsingleton →
    0 < L {s | s ∈ J ∧ X f s ∈ connectedComponentIn S x}
      |> fun conclusion =>
        let _ : Ω → ℝ → ℂ → Set ℂ := D
        let _ : Set Ω := E
        let _ : Set ℝ := I
        conclusion) := by
  dsimp only
  intro P hP hB hs
  have : IsProbabilityMeasure P := hP
  exact Conjectures.BrownianBuriedPoints.SuslinianAux.all_windows hB hs
