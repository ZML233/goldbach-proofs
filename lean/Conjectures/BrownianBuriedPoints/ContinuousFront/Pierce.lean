import Conjectures.BrownianBuriedPoints.Intersection.Tests
import Conjectures.BrownianBuriedPoints.ContinuousFront.Basic

/-
SPDX-License-Identifier: Apache-2.0
The proof of piercing_thin adapts the Goldbach community's Apache-2.0
Intersection.Tests.piercing_set and Intersection.Piercing.pierce_blocks.
It uses the closure of the smaller connected obstacle to apply thinness.
-/

open Set Topology Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open SpliceAux LocalAccessMain IntersectionAux

def thin (S : Set ℂ) := ∀ C : Set ℂ, C ⊆ S → IsCompact C → IsConnected C → C.Subsingleton

lemma thin_no_barrier {U T A : Set ℂ} {p q : ℂ}
    (ht : IsCompact T) (hthin : thin (K T)) (ho : IsOpen U) (hc : Convex ℝ U)
    (hp : p ∈ U \ T) (hq : q ∈ U \ T) (ha : IsClosed A) (hat : A ⊆ T)
    (hak : A ∩ U ⊆ K T) (hb : Blocks U p q A) : False := by
  let S := segment ℝ p q
  have hs : IsCompact S := by
    unfold S
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r, hr, hrU⟩ := hs.exists_cthickening_subset_open ho (hc.segment_subset hp.1 hq.1)
  let V := thickening r S
  have hvc : Convex ℝ V := (convex_segment p q).thickening r
  have hvo : IsOpen V := isOpen_thickening
  have hvu : closure V ⊆ U := (closure_thickening_subset_cthickening r S).trans hrU
  have hpv : p ∈ V := self_subset_thickening hr S (left_mem_segment ℝ p q)
  have hqv : q ∈ V := self_subset_thickening hr S (right_mem_segment ℝ p q)
  have hblock : Blocks V p q (A ∩ closure V) := by
    intro hm
    apply hb
    refine connectedComponentIn_mono p ?_ hm
    exact fun _ h => ⟨hvu (subset_closure h.1), fun e => h.2 ⟨e, subset_closure h.1⟩⟩
  obtain ⟨C, hca, hcc, hcb⟩ := connected_obstacle (A := A ∩ closure V) hvo hvc
    ⟨hpv, fun e => hp.2 (hat e.1)⟩ (ha.inter isClosed_closure) hblock
  have hsub := closure_minimal hca (ha.inter isClosed_closure)
  have hct : closure C ⊆ T := fun _ h => hat (hsub h).1
  have hcv : IsPreconnected (V \ C) := by
    rcases C.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simpa [he] using hvc.isPreconnected
    have hsing := hthin (closure C) (fun _ h => hak ⟨(hsub h).1,hvu (hsub h).2⟩)
      (ht.of_isClosed_subset isClosed_closure hct) ⟨⟨x,subset_closure hx⟩,hcc.closure⟩
    rw [(hsing.anti subset_closure).eq_singleton_of_mem hx]
    exact puncture hvo hvc x
  exact hcb (hcv.subset_connectedComponentIn ⟨hpv, fun e => hp.2 (hat (hca e).1)⟩
    Subset.rfl ⟨hqv, fun e => hq.2 (hat (hca e).1)⟩)

lemma piercing_thin {T : Set ℂ} (ht : IsCompact T) (hs : PropertyS T)
    (hthin : thin (K T)) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ C : Set ℂ, C ⊆ T → IsCompact C → IsPreconnected C →
      Disjoint C D → C.Subsingleton := by
  classical
  have h (i : Test) : ∃ D : Set ℂ, D.Countable ∧
      (lo i ∈ window i \ T ∧ hi i ∈ window i \ T →
        ∀ A : Set ℂ, IsClosed A → A ⊆ T → Disjoint A D →
          ¬Blocks (window i) (lo i) (hi i) A) := by
    obtain ⟨D,hd,hf⟩ := exists_fresh (window i) T (lo i) (hi i) ht
    refine ⟨D,hd,?_⟩
    rintro ⟨hl,hh⟩ A ha hat had hb
    obtain ⟨B,hbc,hbt,hbb,hbk⟩ := buried_barrier ht hs (window_open i) hl hh hf
      ⟨A,ha,hat,subset_univ _,had,hb⟩
    exact thin_no_barrier ht hthin (window_open i) (window_convex i) hl hh hbc hbt hbk hbb
  choose D hd hD using h
  refine ⟨⋃ i, D i, countable_iUnion hd, ?_⟩
  intro C hct hc hk hcd
  by_contra hn
  obtain ⟨i, hl, hh, hb⟩ := exists_test ht hct hc hk hn
  exact hD i ⟨hl, hh⟩ C hc.isClosed hct (hcd.mono_right (subset_iUnion _ i)) hb

end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
