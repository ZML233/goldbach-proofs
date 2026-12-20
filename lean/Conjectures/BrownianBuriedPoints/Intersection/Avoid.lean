import Conjectures.BrownianBuriedPoints.Intersection.Split

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

variable {U T D O W : Set ℂ} {p q : ℂ}

/-- If one side touches W, trimming to the opposite side leaves an open route
to W. Keep a compact part of that route free when splitting a second time. -/
lemma good_away (ht : IsCompact T) (ho : IsOpen U) (hp : p ∈ U \ T)
    (hq : q ∈ U \ T) (hf : Fresh U T p q D) (hO : IsOpen O)
    (hg : Good U T p q D O) (hw : IsPreconnected W)
    (hwu : closure W ⊆ U) (hwt : Disjoint W T) :
    Good U T p q D (O \ closure W) := by
  obtain ⟨A, ha, hat, hao, had, hba, hsep⟩ := split_sides ht ho hp hq hf hO hg
  let P := connectedComponentIn (U \ A) p
  let Q := connectedComponentIn (U \ A) q
  have hpa : p ∈ U \ A := ⟨hp.1, fun h => hp.2 (hat h)⟩
  have hqa : q ∈ U \ A := ⟨hq.1, fun h => hq.2 (hat h)⟩
  by_cases h : Disjoint (A ∩ closure P) (closure W)
  · exact ⟨A ∩ closure P, ha.inter isClosed_closure, inter_subset_left.trans hat,
      fun _ hx => ⟨hao hx.1, disjoint_left.mp h hx⟩,
      had.mono_left inter_subset_left, hba.trim ho ha hpa⟩
  obtain ⟨x, hxp, hxw⟩ := not_disjoint_iff.mp h
  let B := A ∩ closure Q
  have hbc : IsClosed B := ha.inter isClosed_closure
  have hbu : B ⊆ A := inter_subset_left
  have hxb : x ∈ U \ B := ⟨hwu hxw, fun e => hsep x (hwu hxw) hxp.2 e.2⟩
  have hx : x ∈ connectedComponentIn (U \ B) p :=
    side_closed ho hbc ⟨hp.1, fun e => hpa.2 (hbu e)⟩
      (closure_mono (connectedComponentIn_mono p (sdiff_subset_sdiff Subset.rfl hbu)) hxp.2) hxb
  obtain ⟨z, hz, hzw⟩ := mem_closure_iff.mp hxw _ (ho.sdiff hbc).connectedComponentIn hx
  obtain ⟨C, hc, hkc, hpc, hzc, hcu⟩ := link_of_mem (ho.sdiff hbc) hz
  have hg' : Good U T p q D (O \ C) :=
    ⟨B, hbc, hbu.trans hat, fun _ hy => ⟨hao (hbu hy), fun e => (hcu e).2 hy⟩,
      had.mono_left hbu, (hba.symm.trim ho ha hqa).symm⟩
  obtain ⟨R, hr, hrt, hro, hrd, hbr, hsep'⟩ :=
    split_sides ht ho hp hq hf (hO.sdiff hc.isClosed) hg'
  have hcr : C ⊆ U \ R := fun _ hy => ⟨(hcu hy).1, fun e => (hro e).2 hy⟩
  have hwr : W ⊆ U \ R := fun _ hy => ⟨hwu (subset_closure hy),
    fun e => disjoint_left.mp hwt hy (hrt e)⟩
  have hwP : W ⊆ connectedComponentIn (U \ R) p := by
    rw [connectedComponentIn_eq (hkc.subset_connectedComponentIn hpc hcr hzc)]
    exact hw.subset_connectedComponentIn hzw hwr
  refine ⟨R ∩ closure (connectedComponentIn (U \ R) q), hr.inter isClosed_closure,
    inter_subset_left.trans hrt, ?_, hrd.mono_left inter_subset_left,
    (hbr.symm.trim ho hr ⟨hq.1, fun e => hq.2 (hrt e)⟩).symm⟩
  exact fun y hy => ⟨(hro hy.1).1, fun e => hsep' y (hwu e) (closure_mono hwP e) hy.2⟩

structure Region (U T : Set ℂ) (p q : ℂ) (D : Set ℂ) where
  carrier : Set ℂ
  op : IsOpen carrier
  good : Good U T p q D carrier

lemma limit_barrier (ht : IsCompact T) (ho : IsOpen U) (hp : p ∈ U \ T)
    (hq : q ∈ U \ T) (hf : Fresh U T p q D) (hg : Good U T p q D univ)
    (V : ℕ → Set ℂ) (hv : ∀ n, IsPreconnected (V n) ∧ closure (V n) ⊆ U ∧ Disjoint (V n) T) :
    ∃ A : Set ℂ, IsClosed A ∧ A ⊆ T ∧ Blocks U p q A ∧ ∀ n, Disjoint A (closure (V n)) := by
  classical
  have step (n : ℕ) (R : Region U T p q D) :
      ∃ S : Region U T p q D, closure S.carrier ⊆ R.carrier \ closure (V n) := by
    obtain ⟨A, ha, hat, hao, had, hb⟩ := good_away ht ho hp hq hf R.op R.good
      (hv n).1 (hv n).2.1 (hv n).2.2
    obtain ⟨O, hO, hao', hs⟩ := normal_exists_closure_subset ha
      (R.op.sdiff isClosed_closure) hao
    exact ⟨⟨O, hO, A, ha, hat, hao', had, hb⟩, hs⟩
  choose next hnext using step
  let R : ℕ → Region U T p q D := Nat.rec ⟨univ, isOpen_univ, hg⟩ next
  let F (n : ℕ) := T ∩ closure (R n).carrier
  have hf' (n : ℕ) : closure (R (n+1)).carrier ⊆ (R n).carrier \ closure (V n) :=
    hnext n (R n)
  have hm : Antitone F := antitone_nat_of_succ_le fun n _ hx =>
    ⟨hx.1, subset_closure (hf' n hx.2).1⟩
  refine ⟨⋂ n, F n, isClosed_iInter fun _ => ht.isClosed.inter isClosed_closure,
    fun _ hx => (mem_iInter.mp hx 0).1, blocks_iInter ho F
      (fun _ => ht.isClosed.inter isClosed_closure) ?_ ?_, ?_⟩
  · exact fun i j => ⟨max i j, hm (le_max_left i j), hm (le_max_right i j)⟩
  · intro i
    obtain ⟨A, _, hat, har, _, hb⟩ := (R i).good
    exact hb.mono (fun _ h => ⟨hat h, subset_closure (har h)⟩)
  · exact fun n => disjoint_left.mpr fun _ hx => (hf' n (mem_iInter.mp hx (n+1)).2).2

end Conjectures.BrownianBuriedPoints.IntersectionAux
