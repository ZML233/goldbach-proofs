import Conjectures.ChromaticTrees.ProperRootedProductReduction
import Conjectures.ChromaticTrees.ParentLosslessProperCoreAssembly
import Conjectures.ChromaticTrees.ThreeBranchingReconstruction
noncomputable section
namespace Wtree
open SimpleGraph Finset UniformPendant
open scoped Classical
def chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
def OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
def branchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v).card
def leafNeighborCount {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ T.degree u = 1).card
def IsProperTree {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n, T.degree v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ T.degree u = 1
def IsTwoWeightedProper {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    IsProperTree T ∧ ∀ v : Fin n, (2 ≤ T.degree v → leafNeighborCount T v = 1)
def coreDeg {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card
def coreBranchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n =>
      2 ≤ T.degree v ∧
      3 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card).card
def coreLeafNeighborCount {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u ∧ coreDeg T u = 1).card
def CoreIsCaterpillar {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n,
      (2 ≤ T.degree v ∧ 2 ≤ coreDeg T v →
       (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u ∧ 2 ≤ coreDeg T u).card ≤ 2)
def CoreIsProper {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n,
      (2 ≤ T.degree v →
       coreDeg T v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ 2 ≤ T.degree u ∧ coreDeg T u = 1)
def CoreIsMultiplicityIsolatedProper {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    CoreIsProper T ∧
    ∀ v : Fin n,
      (2 ≤ T.degree v ∧ 2 ≤ coreDeg T v ∧
       2 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u ∧ 2 ≤ coreDeg T u).card →
       ∀ w : Fin n,
         (2 ≤ T.degree w ∧ 2 ≤ coreDeg T w ∧ coreLeafNeighborCount T w = coreLeafNeighborCount T v → w = v))
def ParentConjecture : Prop :=
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → OrdinaryCSFEq T T' → Nonempty (T ≃g T'))
def WaveTwoProperCoreConjecture : Prop :=
    (∀ (n m : ℕ) (P : SimpleGraph (Fin n)) (P' : SimpleGraph (Fin m)),
      P.IsTree → P'.IsTree → IsTwoWeightedProper P → IsTwoWeightedProper P' →
      4 ≤ coreBranchCount P → 4 ≤ coreBranchCount P' → 9 ≤ P.diam → 26 ≤ n →
      ¬ CoreIsCaterpillar P → ¬ CoreIsCaterpillar P' →
      ¬ CoreIsMultiplicityIsolatedProper P → ¬ CoreIsMultiplicityIsolatedProper P' →
      OrdinaryCSFEq P P' → Nonempty (P ≃g P'))
def FourBranchConjecture : Prop :=
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → branchCount T = 4 → OrdinaryCSFEq T T' → Nonempty (T ≃g T'))
def FiveBranchConjecture : Prop :=
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → branchCount T = 5 → OrdinaryCSFEq T T' → Nonempty (T ≃g T'))
lemma plenty {n : ℕ} (G : SimpleGraph (Fin n)) (ht : G.IsTree) (hn : 4 ≤ n) :
    4 ≤ coreBranchCount (star (star G 3) 1) := by
  unfold coreBranchCount
  rw [branches _ (treeStar G ht 3) (by decide) (by omega), countV]
  have hu : (univ.filter fun i => 3 ≤ (star G 3).degree (root 3 i)) = univ := by
    ext i
    simp [rootDeg]
  rw [hu, card_univ, Fintype.card_fin]
  omega

private lemma algCD {n r : ℕ} (G : SimpleGraph (Fin n)) (ht : G.IsTree)
    (hr : 1 ≤ r) (hn : 2 ≤ n) (i : Fin n) :
    coreDeg (star G r) (root r i) = G.degree i := by
  unfold coreDeg
  rw [countV]
  simp only [rootGe G ht hr hn, rrAdj, and_true,deg_formula,leafDeg]
  simp

private lemma algCoreFilter {n : ℕ} (G : SimpleGraph (Fin n)) (ht : G.IsTree)
    (hn : 2 ≤ n) (i : Fin n) (p : ℕ → Prop) [DecidablePred p] :
    (univ.filter fun u => (star G 1).Adj (root 1 i) u ∧ 2 ≤ (star G 1).degree u ∧
      p (coreDeg (star G 1) u)).card =
    (univ.filter fun j => G.Adj i j ∧ p (G.degree j)).card := by
  rw [countV]
  simp only [rootGe G ht (le_refl 1) hn, rrAdj, true_and, algCD G ht (le_refl 1) hn, leafDeg]
  simp

lemma exCore {n : ℕ} (G : SimpleGraph (Fin n)) (ht : G.IsTree) (hn : 4 ≤ n)
    (hb : ∃ x, 3 ≤ G.degree x) :
    ¬ CoreIsCaterpillar (star (star G 3) 1) ∧
    ¬ CoreIsMultiplicityIsolatedProper (star (star G 3) 1) := by
  have ht' := treeStar G ht 3
  have hn' : 2 ≤ n*(3+1) := by omega
  have hgr := rootGe (star G 3) ht' (le_refl 1) hn'
  have hgi := rootGe G ht (by decide : 1 ≤ 3) (by omega)
  have hcd := algCD (star G 3) ht' (le_refl 1) hn'
  have hhigh (i : Fin n) : 2 ≤ coreDeg (star (star G 3) 1) (root 1 (root 3 i)) := by
    rw [hcd]
    exact hgi i
  have hcount (i : Fin n) :
      (univ.filter fun u => (star (star G 3) 1).Adj (root 1 (root 3 i)) u ∧
        2 ≤ (star (star G 3) 1).degree u ∧ 2 ≤ coreDeg (star (star G 3) 1) u).card = G.degree i := by
    rw [algCoreFilter (star G 3) ht' hn' (root 3 i) (fun j => 2 ≤ j)]
    exact algCD G ht (by decide : 1 ≤ 3) (by omega) i
  have hleaf (i : Fin n) : coreLeafNeighborCount (star (star G 3) 1) (root 1 (root 3 i)) = 3 := by
    unfold coreLeafNeighborCount
    rw [algCoreFilter (star G 3) ht' hn' (root 3 i) (fun j => j = 1)]
    exact (properStar G (by decide : 1 ≤ 3)).2 _ (hgi i)
  obtain ⟨x,hx⟩ := hb
  constructor
  · intro h
    have hle := h _ ⟨hgr (root 3 x),hhigh x⟩
    rw [hcount] at hle
    omega
  · intro h
    have := Fin.nontrivial_iff_two_le.mpr (show 2 ≤ n by omega)
    obtain ⟨y,hy⟩ := exists_ne x
    have ee := h.2 _ ⟨hgr (root 3 x), hhigh x, by rw [hcount]; omega⟩
        _ ⟨hgr (root 3 y), hhigh y,(hleaf y).trans (hleaf x).symm⟩
    exact hy (by simpa only [req] using ee)
private def geoPair (d : ℕ) : Prop :=
  ∀ {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    G.IsTree → H.IsTree → 4 ≤ n → 4 ≤ m →
    (∃ x, 3 ≤ G.degree x) → (∃ x, 3 ≤ H.degree x) →
    d ≤ G.diam → same G H → Nonempty (G ≃g H)

private lemma geoBranch {n : ℕ} (G : SimpleGraph (Fin n)) (ht : G.IsTree) :
    ∃ x, 3 ≤ (star G 3).degree x := by
  obtain ⟨x⟩ := ht.connected.nonempty
  refine ⟨root 3 x, ?_⟩
  rw [rootDeg]
  omega

private lemma geoStep (d : ℕ) (h : geoPair (d+2)) : geoPair d := by
  intro n m G H hg hh hn hm _ _ hd he
  refine (iso_iff G H hg (r := 3) (by decide)).mpr
    (h _ _ (treeStar G hg 3) (treeStar H hh 3) (by omega) (by omega)
      (geoBranch G hg) (geoBranch H hh) ?_
      ((same_star_iff G H (r := 3) (by decide)).mp he))
  rw [diamStar G hg (by decide) (by omega)]
  omega

private lemma geoBase (h : WaveTwoProperCoreConjecture) : geoPair 6 := by
  intro n m G H hg hh hn hm bg bh hd he
  have hg' := treeStar G hg 3
  have hh' := treeStar H hh 3
  have he' := (same_star_iff G H (r := 3) (by decide)).mp he
  have he'' := (same_star_iff _ _ (r := 1) le_rfl).mp he'
  obtain ⟨hcg,hpg⟩ := exCore G hg hn bg
  obtain ⟨hch,hph⟩ := exCore H hh hm bh
  have hd' : 9 ≤ (star (star G 3) 1).diam := by
    rw [diamStar _ hg' le_rfl (by omega), diamStar G hg (by decide) (by omega)]
    omega
  refine (iso_iff G H hg (r := 3) (by decide)).mpr
    ((iso_iff _ _ hg' (r := 1) le_rfl).mpr ?_)
  exact h _ _ _ _ (treeStar _ hg' 1) (treeStar _ hh' 1)
    (properStar _ le_rfl) (properStar _ le_rfl) (plenty G hg hn) (plenty H hh hm)
    hd' (by omega) hcg hch hpg hph he''

lemma forward (h : WaveTwoProperCoreConjecture) : ParentConjecture := by
  intro n m G H hg hh he
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr hg.connected.nonempty
  have hm : 0 < m := Fin.pos_iff_nonempty.mpr hh.connected.nonempty
  have h0 : geoPair 0 := geoStep 0 (geoStep 2 (geoStep 4 (geoBase h)))
  exact (iso_iff G H hg (r := 3) (by decide)).mpr
    (h0 _ _ (treeStar G hg 3) (treeStar H hh 3) (by omega) (by omega)
      (geoBranch G hg) (geoBranch H hh) (Nat.zero_le _)
      ((same_star_iff G H (r := 3) (by decide)).mp he))
lemma upTo (h : FourBranchConjecture)
    (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m))
    (ht : T.IsTree) (hu : T'.IsTree) (hb : branchCount T ≤ 4)
    (he : OrdinaryCSFEq T T') : Nonempty (T ≃g T') := by
  by_cases hx : branchCount T = 4
  · exact h n m T T' ht hu hx he
  exact Conjectures.ChromaticTrees.ParentLosslessProperCoreAssembly.2.2
    Conjectures.ChromaticTrees.ThreeBranchingReconstruction
    n m T T' ht hu (show branchCount T ≤ 3 by omega) he
end Wtree
end
open Wtree
theorem Conjectures.ChromaticTrees.WaveTwoLosslessCoreAssembly : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let branchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v).card
  let leafNeighborCount {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ T.degree u = 1).card
  let IsProperTree {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n, T.degree v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ T.degree u = 1
  let IsTwoWeightedProper {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    IsProperTree T ∧ ∀ v : Fin n, (2 ≤ T.degree v → leafNeighborCount T v = 1)
  let coreDeg {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card
  let coreBranchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n =>
      2 ≤ T.degree v ∧
      3 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card).card
  let coreLeafNeighborCount {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u ∧ coreDeg T u = 1).card
  let CoreIsCaterpillar {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n,
      (2 ≤ T.degree v ∧ 2 ≤ coreDeg T v →
       (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u ∧ 2 ≤ coreDeg T u).card ≤ 2)
  let CoreIsProper {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n,
      (2 ≤ T.degree v →
       coreDeg T v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ 2 ≤ T.degree u ∧ coreDeg T u = 1)
  let CoreIsMultiplicityIsolatedProper {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    CoreIsProper T ∧
    ∀ v : Fin n,
      (2 ≤ T.degree v ∧ 2 ≤ coreDeg T v ∧
       2 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u ∧ 2 ≤ coreDeg T u).card →
       ∀ w : Fin n,
         (2 ≤ T.degree w ∧ 2 ≤ coreDeg T w ∧ coreLeafNeighborCount T w = coreLeafNeighborCount T v → w = v))
  let ParentConjecture : Prop :=
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → OrdinaryCSFEq T T' → Nonempty (T ≃g T'))
  let WaveTwoProperCoreConjecture : Prop :=
    (∀ (n m : ℕ) (P : SimpleGraph (Fin n)) (P' : SimpleGraph (Fin m)),
      P.IsTree → P'.IsTree → IsTwoWeightedProper P → IsTwoWeightedProper P' →
      4 ≤ coreBranchCount P → 4 ≤ coreBranchCount P' → 9 ≤ P.diam → 26 ≤ n →
      ¬ CoreIsCaterpillar P → ¬ CoreIsCaterpillar P' →
      ¬ CoreIsMultiplicityIsolatedProper P → ¬ CoreIsMultiplicityIsolatedProper P' →
      OrdinaryCSFEq P P' → Nonempty (P ≃g P'))
  let FourBranchConjecture : Prop :=
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → branchCount T = 4 → OrdinaryCSFEq T T' → Nonempty (T ≃g T'))
  let FiveBranchConjecture : Prop :=
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → branchCount T = 5 → OrdinaryCSFEq T T' → Nonempty (T ≃g T'))
  exact
    (WaveTwoProperCoreConjecture ↔ ParentConjecture) ∧
    (FourBranchConjecture →
      ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
        T.IsTree → T'.IsTree → branchCount T ≤ 4 →
        OrdinaryCSFEq T T' → Nonempty (T ≃g T')) ∧
    (FourBranchConjecture → FiveBranchConjecture →
      ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
        T.IsTree → T'.IsTree → branchCount T ≤ 5 →
        OrdinaryCSFEq T T' → Nonempty (T ≃g T'))) := by
  classical
  refine ⟨⟨Wtree.forward, ?_⟩, Wtree.upTo, ?_⟩
  · intro h n m T U ht hu _ _ _ _ _ _ _ _ _ _ he
    exact h n m T U ht hu he
  · intro h4 h5 n m T U ht hu hb he
    change Wtree.branchCount T ≤ 5 at hb
    by_cases hx : Wtree.branchCount T = 5
    · exact h5 n m T U ht hu hx he
    exact Wtree.upTo h4 n m T U ht hu (by omega) he
