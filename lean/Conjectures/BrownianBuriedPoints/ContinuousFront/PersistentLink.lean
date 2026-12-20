import Conjectures.BrownianBuriedPoints.ContinuousFront.OldPieces

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community Intersection, FrozenTargets and Excursions modules (Apache-2.0).
-/

open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def Pierces (S D : Set ℂ) : Prop :=
  ∀ C : Set ℂ, C ⊆ S → IsCompact C → IsPreconnected C → Disjoint C D → C.Subsingleton

/-- A single point from a prescribed piercing set can be approached even
when both the finite obstacle and the tolerated endpoint error vary. -/
lemma persistent_link {S W A D : Set ℂ} {p : ℂ} {R : ℝ}
    (hk : IsCompact S) (hd : Pierces S D) (hR : 0 < R)
    (ha : Disjoint A (closedBall p R)) (hold : W ∩ closedBall p R ⊆ S)
    (harc : ∀ r : ℝ, 0 < r → ∀ n : ℕ, arc W A (closedBall p r) n) :
    ∃ d ∈ D, ∀ F : Finset ℂ, ∀ r > 0, d ∈ closure (links S W A p F r) := by
  classical
  let J := Finset ℂ × Ioi (0:ℝ)
  let j₀ : J := (∅,⟨R,hR⟩)
  have : Nonempty J := ⟨j₀⟩
  let K (i : J) := links S W A p i.1 i.2.val
  let G (i : J) := closedBall p i.2.val ∪ closure (K i)
  have hsub (i : J) : closure (K i) ⊆ S := closure_minimal links_sub hk.isClosed
  have hcomp (i : J) : IsCompact (G i) :=
    (isCompact_closedBall _ _).union (hk.of_isClosed_subset isClosed_closure (hsub i))
  have hcon (i : J) : IsPreconnected (G i) := by
    have h := (links_conn (S := S) (W := W) (A := A) (p := p) (D := i.1) (mem_Ioi.mp i.2.property)).closure
    rw [closure_union,isClosed_closedBall.closure_eq] at h
    exact h
  have hdir : Directed (· ⊇ ·) G := by
    intro i j
    let r : Ioi (0:ℝ) := ⟨min i.2.val j.2.val,lt_min (mem_Ioi.mp i.2.property) (mem_Ioi.mp j.2.property)⟩
    refine ⟨(i.1 ∪ j.1,r), ?_, ?_⟩
    · exact union_subset_union (closedBall_subset_closedBall (min_le_left _ _))
        (closure_mono (links_mono Finset.subset_union_left (min_le_left _ _)))
    · exact union_subset_union (closedBall_subset_closedBall (min_le_right _ _))
        (closure_mono (links_mono Finset.subset_union_right (min_le_right _ _)))
  have happrox (i : J) (ε : ℝ) (hε : 0 < ε) :
      (K i ∩ sphere p R).Nonempty ∧ (K i ∩ closedBall p ε).Nonempty := by
    let r := min i.2.val (min ε (R/2))
    have hr : 0 < r := lt_min (mem_Ioi.mp i.2.property) (lt_min hε (half_pos hR))
    have hrr : r < R := (min_le_of_right_le (min_le_right _ _)).trans_lt (half_lt_self hR)
    obtain ⟨h₁,h₂⟩ := old_cross (D := i.1) ha hold hrr (harc r hr _)
    have hm : links S W A p i.1 r ⊆ K i := links_mono Subset.rfl (min_le_left _ _)
    exact ⟨h₁.mono (inter_subset_inter hm Subset.rfl),
      h₂.mono (inter_subset_inter hm (closedBall_subset_closedBall (min_le_of_right_le
        (min_le_left _ _))))⟩
  let C := ⋂ i, G i
  have hp : p ∈ C := mem_iInter.mpr fun i => .inl (mem_closedBall_self (mem_Ioi.mp i.2.property).le)
  have hall (i : J) : C ⊆ closure (K i) := by
    intro z hz
    rcases eq_or_ne z p with rfl | hne
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w,hw,hw'⟩ := (happrox i _ (half_pos hε)).2
      exact ⟨w,hw,by rw [dist_comm]; exact (mem_closedBall.mp hw').trans_lt (half_lt_self hε)⟩
    let j : J := (i.1,⟨min i.2.val (dist z p/2),lt_min (mem_Ioi.mp i.2.property) (half_pos (dist_pos.mpr hne))⟩)
    have he : z ∉ closedBall p j.2.val := fun h =>
      (half_lt_self (dist_pos.mpr hne)).not_ge ((mem_closedBall.mp h).trans (min_le_right _ _))
    exact closure_mono (links_mono Subset.rfl (min_le_left _ _)) ((mem_iInter.mp hz j).resolve_left he)
  have hcs := (hall j₀).trans (hsub j₀)
  have hc := hk.of_isClosed_subset (isClosed_iInter fun i => (hcomp i).isClosed) hcs
  have he : ¬ Disjoint C D := by
    intro h
    obtain ⟨w,hw,hw'⟩ := meet_closed hdir hcomp (fun i => (hcomp i).isClosed) isClosed_sphere
      (fun i => (happrox i R hR).1.mono (inter_subset_inter
        (subset_closure.trans subset_union_right) Subset.rfl))
    have hwp : w = p := hd C hcs hc (connected_limit hdir hcomp hcon) h hw hp
    have hh := mem_sphere.mp hw'
    rw [hwp,dist_self] at hh
    exact hR.ne hh
  obtain ⟨d,hd',hD⟩ := not_disjoint_iff.mp he
  exact ⟨d,hD,fun F r hr => hall (F,⟨r,hr⟩) hd'⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
