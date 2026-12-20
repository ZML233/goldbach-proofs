import Mathlib
import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Witness
import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Private
import Conjectures.TuranHypergraphs.ReverseStrictExpansion
import Conjectures.TuranHypergraphs.ConnectedHoleIncidence
import Conjectures.TuranHypergraphs.AlternatingRootReach
import Conjectures.TuranHypergraphs.AggregateSwitchCap
import Conjectures.TuranHypergraphs.HeavyResource
import Conjectures.TuranHypergraphs.JobOverlapIdentity
import Conjectures.TuranHypergraphs.GlobalUnmarkedBudget
import Conjectures.TuranHypergraphs.WideWindowPenalty

-- SPDX-License-Identifier: Apache-2.0
-- This construction adapts the color template of Jie Ma and Ziyuan Zhao
-- as formalized by dango1997 in Conjectures.Cuts.Refute95d5d7f9e06a48230a28a516
-- (commit d4664dbc5488150a6a9c23c28d1ebe03d209e3f7). We use equal copies
-- on both sides and restore internal triples with two marked vertices.
open ScarLift

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem Conjectures.Cuts.Refute1a1d1470d972e58b27792078 : ¬ (by
  classical
  exact ∀ (n : ℕ), 5 ≤ n →
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Marks : Block → Fam → Block → Block := fun B X h => B.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    let Neigh : Block → Block → Fam → Fam → Fam := fun A B X D => D.biUnion (Adj A B X)
    let Back : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => H.filter (fun h => (Adj A B X h ∩ Y).Nonempty)
    let Hall : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D ≠ H → D.card ≤ (Neigh A B X D).card
    let Exact : Block → Block → Fam → Fam → Prop := fun A B H X => Hall A B H X ∧ H.card = X.card + 1
    let Tight : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Back A B H X Y).card
    let Touch : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ D ⊆ H, D.Nonempty → D ≠ H → (Neigh A B X D ∩ Neigh A B X (H \ D)).Nonempty
    let Reach : Block → Block → Fam → Fam → Block → (Block → Block) → Block → Prop := fun A B H X root f => Relation.ReflTransGen (fun i j => i ∈ H ∧ j ∈ H.erase root ∧ f j ∈ Adj A B X i) root
    let Augment : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ h ∈ H, ∃ f : Block → Block, Set.BijOn f (↑(H.erase h)) (↑X) ∧ (∀ g ∈ H.erase h, f g ∈ Adj A B X g) ∧ ∀ g ∈ H, Reach A B H X h f g
    let Incidence : Block → Block → Fam → Fam → Prop := fun A B H X => Exact A B H X ∧ Tight A B H X ∧ Touch A B H X ∧ Augment A B H X
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    let Jobs : Block → Block → Fam → Finset (Block × Block) := fun A B H => (Side A H ×ˢ B.powersetCard 2) ∪ (Side B H ×ˢ A.powersetCard 2)
    let Load : Block → Fam → Block → ℕ := fun A H p => ((Side A H).filter (fun h => p ⊆ h)).card
    let Room : Block → Block → Fam → Block → ℕ := fun A B H x => if (x ∩ A).card = 2 then (n-1)*Load A H (x ∩ A)+Load B H (x ∩ B) else (n-1)*Load B H (x ∩ B)+Load A H (x ∩ A)
    let Overlap : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ j ∈ Jobs A B H, ((Inside X (j.1 ∪ j.2)).card - 1)
    let Unmarked : Block → Block → Fam → Block → ℕ := fun A B X h => ((Opp A B h) \ Marks (Opp A B h) X h).card
    let Unsum : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ h ∈ H, Unmarked A B X h
    let Primary : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ h ∈ H, (First (Opp A B h) X h).card
    let Secondary : Block → Block → Fam → Fam → ℕ := fun A B H X => ∑ h ∈ H, (Second (Opp A B h) X h).card
    let Profile : Block → Block → Fam → Fam → Prop := fun A B H X => n+1 ≤ H.card ∧ (∃ x ∈ X, n.choose 2 < Room A B H x) ∧ (∑ x ∈ X, Room A B H x) = H.card * n.choose 2 + Overlap A B H X ∧ n * H.card ≤ Primary A B H X + Unsum A B H X ∧ Unsum A B H X ^ 2 ≤ H.card * (2 * Secondary A B H X + Unsum A B H X)
    let Degree : Fam → V → ℕ := fun H a => (H.filter (fun h => a ∈ h)).card
    let Enter : Block → Fam → V → V → Fam := fun A X a b => X.filter (fun x => b ∈ x ∧ x.erase b ⊆ A.erase a)
    let Exchange : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ a ∈ A, ∀ b ∈ B, Degree H a + Degree H b + (Enter A X a b).card + (Enter B X b a).card ≤ 2*(n-1).choose 2
    let Average : Fam → Fam → Prop := fun H X => 3*n*H.card + (n-2)*X.card ≤ 2*n^2*(n-1).choose 2
    let Risk : Block → Block → Fam → Fam → Fam → Fam := fun A B H X Y => Wins.filter (fun S => ¬ (Inside (Pack A B H (X \ Y)) S).Nonempty)
    let Wide : Block → Block → Fam → Fam → Block → Block → V → Prop := fun A B H X x D b => D ∈ A.powersetCard 4 ∧ b ∈ B ∧ D.powersetCard 3 ⊆ H ∧ Inside X (insert b D) = {x}
    let Pressure : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ Y ⊆ X, Y.Nonempty → Y.card < (Risk A B H X Y).card
    let Screen : Block → Block → Fam → Fam → Prop := fun A B H X => 4 ≤ n ∧ Legal A B H X ∧ Incidence A B H X ∧ Exchange A B H X ∧ Average H X ∧ Pressure A B H X ∧ Profile A B H X
    let Shared : Fam → Block → Block → V → V → Prop := fun X x D b c => (Inside X (insert c (insert b (D \ x)))).Nonempty
    let Miss : Block → Fam → Block → Block → V → Block := fun B X x D b => (B.erase b).filter (fun c => ¬ Shared X x D b c)
    let Scar : Block → Block → Fam → Fam → Prop := fun A B H X => ∃ x D b, Wide A B H X x D b ∧ n + (Miss B X x D b).card ≤ X.card
    (∀ A B H X, Screen A B H X → (Scar A B H X ∨ Scar B A H X) → False)) := by
  classical
  intro exclude
  obtain ⟨H,g⟩ := makeGood true
  obtain ⟨J,j⟩ := makeGood false
  obtain ⟨⟨x,D,c,hw⟩,bonus⟩ := witness g
  have w : wide (H ∪ J) x D c := wide_union hw
  have h5 : 5 ≤ N := by rw [N_eq]; decide
  have h2 : 2 ≤ N := le_trans (by decide : 2 ≤ 5) h5
  have h4 : 4 ≤ N := le_trans (by decide : 4 ≤ 5) h5
  have leg := legal_of_good g j
  have ex := And.intro (halls g j bonus) (good_count g j)
  have tight := Conjectures.TuranHypergraphs.ReverseStrictExpansion N (side true) (side false)
    (H ∪ J) X ex (neigh_full g j)
  have touch := Conjectures.TuranHypergraphs.ConnectedHoleIncidence N (side true) (side false)
    (H ∪ J) X ex
  have aug := Conjectures.TuranHypergraphs.AlternatingRootReach N (side true) (side false)
    (H ∪ J) X ex
  have exch := exchange_good g j
  have avg := Conjectures.TuranHypergraphs.AggregateSwitchCap N h2 (side true) (side false)
    (H ∪ J) X leg.1 exch
  have lt : X.card < (H ∪ J).card := by rw [good_count g j]; exact Nat.lt_succ_self _
  have heavy := Conjectures.TuranHypergraphs.HeavyResource N (side true) (side false)
    (H ∪ J) X ⟨leg,lt⟩ h2
  have ov := Conjectures.TuranHypergraphs.JobOverlapIdentity N (side true) (side false)
    (H ∪ J) X leg
  have bud := Conjectures.TuranHypergraphs.GlobalUnmarkedBudget N (side true) (side false)
    (H ∪ J) X leg
  have pen := Conjectures.TuranHypergraphs.WideWindowPenalty N (side true) (side false)
    (H ∪ J) X x D c leg w
  exact exclude N h5 (side true) (side false) (H ∪ J) X
    ⟨h4,leg,⟨ex,tight,touch,aug⟩,exch,avg,pressure g j,floor_count g j,heavy,ov,bud.1,bud.2⟩
    (Or.inl ⟨x,D,c,w,pen⟩)
