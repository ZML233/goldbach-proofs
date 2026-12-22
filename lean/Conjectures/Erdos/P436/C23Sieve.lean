import Mathlib
import Conjectures.Erdos.P436.C12Bipartition
import Conjectures.Erdos.P436.C19CentralLift
import Conjectures.Erdos.P436.C22Entropy

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.CentralLift.Overlap
/-! # Regular points and the total size of the seeds -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Points shared with a touching set but without two common labels. -/
def overlap (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α)))
    (J : Finset (Pt α) → Finset (Pt α)) (S : Finset (Pt α)) :=
  ((F.touching C t G S).filter fun T => ¬Meets F.occupancy (J S) (J T)).biUnion
    (fun T => J S ∩ J T)

lemma mem_overlap {S T : Finset (Pt α)} {z : Pt α}
    {J : Finset (Pt α) → Finset (Pt α)}
    (ht : T ∈ G) (hs : z ∈ F.enlarge C t S) (ht' : z ∈ F.enlarge C t T)
    (hw : ¬Meets F.occupancy (J S) (J T)) (hz : z ∈ J S) (hz' : z ∈ J T) :
    z ∈ F.overlap C t G J S :=
  mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr
    ⟨ht, ⟨z, mem_inter.mpr ⟨hs, ht'⟩⟩⟩, hw⟩, mem_inter.mpr ⟨hz, hz'⟩⟩

lemma overlap_le {J : Finset (Pt α) → Finset (Pt α)} :
    (∑ S ∈ G, (F.overlap C t G J S).card) ≤ F.cost C t G := by
  refine sum_le_sum fun S hS => ?_
  unfold overlap
  let H := (F.touching C t G S).filter fun T => ¬Meets F.occupancy (J S) (J T)
  refine le_trans (card_biUnion_le_card_mul H (fun T => J S ∩ J T) F.occupancy ?_)
    (Nat.mul_le_mul_right _ (card_filter_le _ _))
  intro T hT
  exact le_of_not_gt (mem_filter.mp hT).2

/-- Count every point of the seeds once, plus the weak intersections. -/
theorem seed_size (ht : F.occupancy < t) (hG : F.Seeds C t G) :
    (∑ S ∈ G, S.card) ≤ F.pool.card + F.cost C t G := by
  let O := F.overlap C t G id
  let J (S : Finset (Pt α)) := S \ O S
  have hj : (G : Set (Finset (Pt α))).PairwiseDisjoint J := by
    intro S hS T hT hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
    have h₃ := (mem_sdiff.mp hz').1
    exact h₂ (F.mem_overlap (J := id) hT (F.subset_enlarge ht (hG.sub hS) h₁)
      (F.subset_enlarge ht (hG.sub hT) h₃) (not_lt.mpr (hG.pair hS hT hne)) h₁ h₃)
  have hu : G.biUnion J ⊆ F.pool := by
    intro z hz
    obtain ⟨S,hS,hz⟩ := mem_biUnion.mp hz
    exact F.pos.mem_pool.mpr ((F.mem_candidates.mp (hG.sub hS)).1.1 z (mem_sdiff.mp hz).1)
  have ho : (∑ S ∈ G, (O S).card) ≤ F.cost C t G := F.overlap_le
  calc
    _ ≤ ∑ S ∈ G, ((J S).card + (O S).card) := by
      refine sum_le_sum fun S _ => ?_
      have hsub : S ⊆ J S ∪ O S := by
        intro z hz
        by_cases h : z ∈ O S
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← card_biUnion hj]
      exact add_le_add (card_le_card hu) ho

/-- All large candidates through z are mutually compatible. -/
def Regular (C : ℝ) (t : ℕ) (z : Pt α) : Prop :=
  ∀ S T : Finset (Pt α), F.Cluster C S → t ≤ S.card → z ∈ S →
    F.Cluster C T → t ≤ T.card → z ∈ T →
    ∀ u ∈ S, ∀ v ∈ T, F.D (F.grow (F.outer C)) u v

theorem regular_except (hC : 0 ≤ C) (hs : F.Small (F.outer C))
    (ht : F.occupancy < t) (hG : F.Seeds C t G) :
    ∃ bad ⊆ F.pool, bad.card ≤ F.cost C t G ∧ ∀ z ∉ bad, F.Regular C t z := by
  let E := F.enlarge C t
  let O := F.overlap C t G E
  have hE (S) (hS : S ∈ G) : F.Cluster (F.outer C) (E S) :=
    F.enlarge_cluster hC hs ht (hG.sub hS)
  refine ⟨G.biUnion O, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨S, hS, hz⟩ := mem_biUnion.mp hz
    obtain ⟨T, _, hz⟩ := mem_biUnion.mp hz
    exact F.pos.mem_pool.mpr ((hE S hS).1 _ (mem_inter.mp hz).1)
  · exact card_biUnion_le.trans F.overlap_le
  · intro z hz S T hS hsm hzs hT htm hzt u hu v hv
    have hs' := F.mem_candidates.mpr ⟨hS, hsm⟩
    have ht' := F.mem_candidates.mpr ⟨hT, htm⟩
    obtain ⟨A,ha,hsa,-⟩ := hG.dominates S hs'
    obtain ⟨B,hb,htb,-⟩ := hG.dominates T ht'
    have hA : S ⊆ E A := fun _ hx => F.mem_enlarge.mpr ⟨S, hs', hsa, hx⟩
    have hB : T ⊆ E B := fun _ hx => F.mem_enlarge.mpr ⟨T, ht', htb, hx⟩
    have hstr : Meets F.occupancy (E A) (E B) := by
      by_contra hn
      exact hz (mem_biUnion.mpr ⟨A,ha,
        F.mem_overlap hb (hA hzs) (hB hzt) hn (hA hzs) (hB hzt)⟩)
    exact F.between hs (hE _ ha) (hE _ hb)
      hstr (hA hu) (hB hv)

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Cover
/-! # Covering all sufficiently large clusters and regularity

The size threshold t may be taken to be the ceiling of η times the
number of prime labels. The covering and the exceptional set have
a common excess bounded by an explicit constant times |A|N²/t².
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Each covered point has a covering cluster at least as large as any
candidate through that point. -/
def Covers (C : ℝ) (t : ℕ) (K : Finset (Finset (Pt α))) : Prop :=
  (∀ T ∈ K, F.Cluster (F.outer C) T) ∧
  ∀ S, F.Cluster C S → t ≤ S.card → ∀ z ∈ S, ∃ T ∈ K, z ∈ T ∧ S.card ≤ T.card

lemma cover_seeds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hG : F.Seeds C t G) :
    ∃ K, F.Covers C t K ∧
      (∑ T ∈ K, T.card) ≤ 2 * F.pool.card + F.cost C t G := by
  let E := F.enlarge C t
  have chooseSeed (z : Pt α) : ∃ T : Finset (Pt α),
      ∀ S ∈ G, z ∈ E S → T ∈ G ∧ z ∈ E T ∧ S.card ≤ T.card := by
    let L := G.filter fun S => z ∈ E S
    by_cases h : L.Nonempty
    · obtain ⟨T,hT,hmax⟩ := L.exists_max_image card h
      exact ⟨T, fun S hS hz => ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2,
        hmax S (mem_filter.mpr ⟨hS,hz⟩)⟩⟩
    · exact ⟨∅, fun S hS hz => (h ⟨S,mem_filter.mpr ⟨hS,hz⟩⟩).elim⟩
  let A (z : Pt α) := Classical.choose (chooseSeed z)
  let J (S : Finset (Pt α)) := F.pool.filter fun z => A z = S ∧ z ∈ E S
  let L (S : Finset (Pt α)) := S ∪ J S
  have hj : (∑ S ∈ G, (J S).card) ≤ F.pool.card := by
    have hd : (G : Set (Finset (Pt α))).PairwiseDisjoint J := by
      intro S _ T _ hne
      exact disjoint_left.mpr fun _ hz hz' =>
        hne ((mem_filter.mp hz).2.1.symm.trans (mem_filter.mp hz').2.1)
    rw [← card_biUnion hd]
    apply card_le_card
    intro z hz
    obtain ⟨_, _, hz'⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hz').1
  refine ⟨G.image L, ⟨?_, ?_⟩, ?_⟩
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    apply F.cluster_mono (F.enlarge_cluster hC hs ht (hG.sub hS))
    exact union_subset (F.subset_enlarge ht (hG.sub hS)) (fun _ hz => (mem_filter.mp hz).2.2)
  · intro S hS hm z hz
    have hc := F.mem_candidates.mpr ⟨hS, hm⟩
    obtain ⟨T,hT,hst,hsize⟩ := hG.dominates S hc
    have hzT := F.mem_enlarge.mpr ⟨S,hc,hst,hz⟩
    obtain ⟨ha,hza,hle⟩ := Classical.choose_spec (chooseSeed z) T hT hzT
    have hj' : z ∈ J (A z) :=
      mem_filter.mpr ⟨F.pos.mem_pool.mpr (hS.1 z hz), rfl, hza⟩
    exact ⟨L (A z), mem_image_of_mem _ ha, mem_union_right _ hj',
      hsize.trans (hle.trans (card_le_card subset_union_left))⟩
  · calc
      _ ≤ ∑ S ∈ G, (L S).card := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ S ∈ G, (S.card + (J S).card) := sum_le_sum (fun S _ => card_union_le _ _)
      _ ≤ _ := by rw [sum_add_distrib]; have := F.seed_size ht hG; omega

/-- Sum the local estimates and absorb the weak intersection cost. -/
theorem cost_bounds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2)
    (hG : F.Seeds C t G) :
    F.cost C t G ≤ F.pool.card ∧
    F.cost C t G * t^2 ≤ F.packConst C * Fintype.card α * F.P.card^2 := by
  have hloc := F.cost_local hC hs ht hwin hG
  have h₁ : 2 * F.cost C t G ≤ G.card*t := by
    apply le_of_mul_le_mul_right _ ((Nat.zero_le _).trans_lt ht)
    rw [mul_assoc G.card, ← sq]
    exact hloc.trans (Nat.mul_le_mul_left _ hwin)
  have h₂ : G.card*t ≤ F.pool.card + F.cost C t G := by
    apply le_trans _ (F.seed_size ht hG)
    rw [← sum_const_nat (s := G) (f := fun _ => t) (fun _ _ => rfl)]
    exact sum_le_sum fun S hS => (F.mem_candidates.mp (hG.sub hS)).2
  have h₃ : G.card*t ≤ 2 * F.pool.card := by omega
  refine ⟨by omega,?_⟩
  apply le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = 2 * F.cost C t G * t * t := by ring
    _ ≤ G.card * (F.packConst C * F.P.card) * t := Nat.mul_le_mul_right _ hloc
    _ = G.card*t * (F.packConst C * F.P.card) := by ring
    _ ≤ 2 * F.pool.card * (F.packConst C * F.P.card) := Nat.mul_le_mul_right _ h₃
    _ = _ := by rw [pool,F.pos.card_pool]; unfold P; ring

/-- Covering and regularity with explicit constants. -/
theorem covering (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2) :
    ∃ K bad, F.Covers C t K ∧ bad ⊆ F.pool ∧ (∀ z ∉ bad, F.Regular C t z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      bad.card * t^2 ≤ F.packConst C * Fintype.card α * F.P.card^2 := by
  obtain ⟨G,hG⟩ := F.exists_seeds ht
  obtain ⟨K,hK,hsize⟩ := F.cover_seeds hC hs ht hG
  obtain ⟨bad,hpool,hbad,hreg⟩ := F.regular_except hC hs ht hG
  obtain ⟨hc,he⟩ := F.cost_bounds hC hs ht hwin hG
  refine ⟨K,bad,hK,hpool,hreg,?_,(Nat.mul_le_mul_right _ hbad).trans he⟩
  rw [pool,F.pos.card_pool] at hc hsize
  rw [mul_assoc, P]
  omega

/-- Union of the candidates through a marked point. -/
def through (C : ℝ) (t : ℕ) (z : Pt α) :=
  ((F.candidates C t).filter fun S => z ∈ S).biUnion id

lemma subset_through {S : Finset (Pt α)} {z : Pt α}
    (hc : F.Cluster C S) (hm : t ≤ S.card) (hz : z ∈ S) :
    S ⊆ F.through C t z :=
  fun _ h => mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨F.mem_candidates.mpr ⟨hc,hm⟩,hz⟩,h⟩

theorem through_cluster {z : Pt α} (hr : F.Regular C t z) :
    F.Cluster (F.grow (F.outer C)) (F.through C t z) := by
  constructor
  · intro u hu
    obtain ⟨S,hS,hu⟩ := mem_biUnion.mp hu
    exact (F.mem_candidates.mp (mem_filter.mp hS).1).1.1 _ hu
  · intro u hu v hv
    obtain ⟨S,hS,hu⟩ := mem_biUnion.mp hu
    obtain ⟨T,hT,hv⟩ := mem_biUnion.mp hv
    obtain ⟨hS,hzs⟩ := mem_filter.mp hS
    obtain ⟨hT,hzt⟩ := mem_filter.mp hT
    obtain ⟨hc,hm⟩ := F.mem_candidates.mp hS
    obtain ⟨hc',hm'⟩ := F.mem_candidates.mp hT
    exact hr S T hc hm hzs hc' hm' hzt u hu v hv

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Move
/-! # Moving a cluster along a good edge

The movement conclusion retains the marked point, at least half the
input cardinality, and a genuine edge preimage for every retained point.
All geometric exceptions are determined before choosing the subgraph.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.Scheme
variable {α ι : Type*} (F : Scheme α ι) {E : Edges α} {p q r : ℕ} {C : ℝ}
variable {x y : α} {S : Finset (Pt α)}

variable [Fintype α]

lemma allowed_of_edge (he : F.Respects E) (hC : F.base ≤ C) (h : (p,q) ∈ E x y) :
    (x,y,p,q) ∈ F.allowed C :=
  F.mem_allowed.mpr ⟨(he.1 h).1,(he.1 h).2.1,F.D_mono (he.2 h) hC⟩

private def target (f : Pt α → α) (a : Pt α) : Pt α := (f a,a.2)
private def leg (f : Pt α → α) (a : Pt α) : Row α := (a.1,f a,a.2)

omit [Fintype α] in
private theorem leg_inj (f : Pt α → α) : Function.Injective (leg f) := by
  intro a b h
  exact Prod.ext (congrArg (fun z : Row α => z.1) h) (congrArg (fun z : Row α => z.2.2) h)

variable {f : Pt α → α}

omit [Fintype α] in
private theorem failed_of_missing (he : F.Respects E) (hC : F.base ≤ C)
    (hc : F.Cluster C S) (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a))
    {a b : Pt α} (ha : a ∈ S) (hb : b ∈ S)
    (hbad : ¬F.D (F.grow C) (target f a) (target f b)) :
    F.Failed C p q (leg f a) (leg f b) :=
  ⟨F.D_mono (he.2 (hf a ha)) hC,F.D_mono (he.2 (hf b hb)) hC,
    hc.2 _ ha _ hb,hbad⟩

private theorem missing_first (he : F.Respects E) (hC : F.base ≤ C)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hxy : (p,q) ∈ E x y)
    (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a)) :
    (missing S (fun a b => F.D (F.grow C) (target f a) (target f b)) (x,r)).card ≤
      (F.first C r (x,y,p,q)).card := by
  have heq : f (x,r) = y := (F.labelling he).target (hf _ hz) hxy
  apply card_le_card_of_injOn (leg f) _ (leg_inj f).injOn
  rintro ⟨u,s⟩ hu
  obtain ⟨hu,hbad⟩ := mem_filter.mp hu
  have hfail := F.failed_of_missing he hC hc hf hz hu hbad
  change F.Failed C p q (x,f (x,r),r) (u,f (u,s),s) at hfail
  rw [heq] at hfail
  exact F.mem_first.mpr ⟨hc.1 _ hu,hfail⟩

private theorem missing_second (he : F.Respects E) (hC : F.base ≤ C)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a)) (y : α) :
    (missingPairs S (fun a b => F.D (F.grow C) (target f a) (target f b))).card ≤
      (F.second C r (x,y,p,q)).card := by
  apply card_le_card_of_injOn (fun z => (leg f z.1,leg f z.2))
  · rintro ⟨⟨a,s⟩,b,t⟩ h
    obtain ⟨h,hbad⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact F.mem_second.mpr ⟨hc.1 _ ha, hc.1 _ hb, hc.2 _ hz _ ha,
      F.failed_of_missing he hC hc hf ha hb hbad⟩
  · intro a _ b _ h
    exact Prod.ext (leg_inj f (congrArg Prod.fst h)) (leg_inj f (congrArg Prod.snd h))

variable [DecidableEq α]

/-- The hypotheses on the source size give explicit finite versions of the
two negligible failure fractions and of the two-label requirement. -/
theorem move {k : ℕ} (he : F.Respects E) (hC : F.base ≤ C) (hs : F.Small (F.grow C))
    (hxy : (p,q) ∈ E x y) (hg : F.Good C r k (x,y,p,q))
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hL : 2 * F.occupancy < S.card) (h₁ : 4*k ≤ S.card) (h₂ : 8*(F.P.card*k) ≤ S.card^2)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have htotal (a : Pt α) : ∃ b, a ∈ S → (p,q) ∈ E a.1 b := by
    by_cases ha : a ∈ S
    · obtain ⟨b,hb⟩ := hmatch a ha
      exact ⟨b, fun _ => hb⟩
    exact ⟨y, fun h => (ha h).elim⟩
  let f := fun a => Classical.choose (htotal a)
  have hf (a) : a ∈ S → (p,q) ∈ E a.1 (f a) := Classical.choose_spec (htotal a)
  have hi : Set.InjOn (target f) (S : Set (Pt α)) := by
    intro a ha b hb hab
    have hfb : f a = f b := congrArg Prod.fst hab
    have he' := hf a ha
    rw [hfb] at he'
    have hlabel := congrArg Prod.snd hab
    exact Prod.ext ((F.labelling he).source he' (hf b hb)) hlabel
  have h₁' := (Nat.mul_le_mul_left 4
    ((F.missing_first he hC hc hz hxy hf).trans hg.1)).trans h₁
  have h₂' := (Nat.mul_le_mul_left 8
    ((F.missing_second he hC hc hz hf y).trans hg.2)).trans h₂
  obtain ⟨T,hT,hy,hsize,hpre⟩ := F.retain_image hs hc hz hL
    (target f) (fun _ _ => rfl) hi h₁' h₂'
  have hfix : target f (x,r) = (y,r) :=
    Prod.ext ((F.labelling he).target (hf _ hz) hxy) rfl
  rw [hfix] at hy
  refine ⟨T,hT,hy,hsize,?_⟩
  intro v hv
  obtain ⟨a,ha,rfl⟩ := hpre v hv
  exact ⟨a.1,ha,hf a ha⟩

/-- The exceptional set is uniform in the subgraph and in all choices of a
source cluster or of the target witnesses. -/
theorem move_except {k : ℕ} (he : F.Respects E) (hC : F.base ≤ C)
    (hs : F.Small (F.grow C)) (hxy : (p,q) ∈ E x y)
    (hg : (x,y,p,q) ∉ F.exceptional C r k)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hL : 2 * F.occupancy < S.card) (h₁ : 4*k ≤ S.card) (h₂ : 8*(F.P.card*k) ≤ S.card^2)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have hgood : F.Good C r k (x,y,p,q) := by
    by_contra h
    exact hg (mem_filter.mpr ⟨F.allowed_of_edge he hC hxy,h⟩)
  exact F.move he hC hs hxy hgood hc hz hL h₁ h₂ hmatch

end Chowla.CentralLift.Scheme
end
end

-- Chowla.Sieve.Sharpen
/-! # Sharpening a coarse denominator to the original tolerance

Sort the visits according to their nearest lifted integer. One fiber
has a large diameter by interval distribution. On that fiber the
difference between two lifted phase values is at most twice the
tolerance, without an integer error. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {P U D B j : ℕ} {η α : ℝ} {W : ℕ → ℝ}

lemma Near.round_bound {x : ℝ} (h : Near η x) : |x - round x| ≤ η := by
  obtain ⟨a, ha⟩ := h
  exact (round_le x a).trans ha

lemma Near.rescale (h : Near η (α*(P:ℝ)^j))
    {b : ℕ} (hb : b ≤ B) (a : ℤ) :
    Near (B*η) (((b:ℝ)*α-a)*(P:ℝ)^j) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨b*m-a*(P:ℤ)^j, ?_⟩
  push_cast
  rw [show ((b:ℝ)*α-a)*(P:ℝ)^j - (b*(m:ℝ)-a*(P:ℝ)^j) =
      b * (α*(P:ℝ)^j-m) by ring, abs_mul, Nat.abs_cast]
  exact mul_le_mul (Nat.cast_le.mpr hb) hm (abs_nonneg _) (Nat.cast_nonneg _)

private lemma heavy_fiber {S : Finset ℕ} (T : Finset ℤ) (ht : T.Nonempty)
    (f : ℕ → ℤ) (hf : ∀ n ∈ S, f n ∈ T) (W : ℕ → ℝ) :
    ∃ r ∈ T, (∑ n ∈ S, W n) ≤ T.card * ∑ n ∈ S with f n = r, W n := by
  let g (r : ℤ) := ∑ n ∈ S with f n = r, W n
  obtain ⟨r, hr, hmax⟩ := exists_max_image T g ht
  refine ⟨r, hr, ?_⟩
  rw [← sum_fiberwise_of_maps_to hf]
  exact (sum_le_sum hmax).trans_eq (by rw [sum_const, nsmul_eq_mul])

private lemma power_gap {p q L : ℕ} (hj : 0 < j) (hp : P ≤ p) (hq : p ≤ q)
    (hgap : P ≤ L*(q-p)) : (P:ℝ)^j ≤ (L:ℝ)*((q:ℝ)^j - (p:ℝ)^j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hq' : (p:ℝ) ≤ q := Nat.cast_le.mpr hq
  have hp' : (P:ℝ) ≤ p := Nat.cast_le.mpr hp
  have hh := (Nat.cast_le.mpr hgap : (P:ℝ) ≤ (↑(L*(q-p)) : ℝ))
  rw [Nat.cast_mul, Nat.cast_sub hq] at hh
  calc
    _ = (P:ℝ)^k * P := pow_succ _ _
    _ ≤ (P:ℝ)^k * (L*(q-(p:ℝ))) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = L * ((P:ℝ)^k * (q-(p:ℝ))) := by ring
    _ ≤ L * ((p:ℝ)^k * (q-(p:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hp' _) (sub_nonneg.mpr hq')) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [pow_succ, pow_succ]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_sub]
      exact sub_le_sub (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hq' _) (Nat.cast_nonneg _)) le_rfl

/-- Number of possible nearest integers when the scaled leading
coefficient has magnitude at most B. -/
def slots (j B : ℕ) := 2 * (2^j*B + 1) + 1

theorem Accurate.sharpen (h : Accurate j P U W) (hp : 0 < P) (hj : 0 < j)
    (hU : 4*(D * slots j B) ≤ U) (hP : 4*(D * slots j B) ≤ P)
    (S : Finset ℕ) (hs : S ⊆ primes P) (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hη : η ≤ 1) (hnear : ∀ n ∈ S, Near η (α*(n:ℝ)^j))
    (hcoarse : |α| * (P:ℝ)^j ≤ B) :
    |α| * (P:ℝ)^j ≤ 8 * (D * (slots j B : ℝ)) * η := by
  let r := 2^j * B + 1
  let T := Icc (-(r:ℤ)) (r:ℤ)
  let f (n : ℕ) := round (α*(n:ℝ)^j)
  have ht : T.Nonempty := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hc : T.card = slots j B := by
    unfold T slots r
    rw [Int.card_Icc]
    omega
  have hf (n : ℕ) (hn : n ∈ S) : f n ∈ T := by
    have hn' : (n:ℝ) ≤ 2*P := by exact_mod_cast (mem_primes.mp (hs hn)).1.2.le
    have hb : |α*(n:ℝ)^j| ≤ (2:ℝ)^j * B := by
      rw [abs_mul, abs_pow, Nat.abs_cast]
      apply (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' j) (abs_nonneg α)).trans
      rw [mul_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hcoarse (by positivity)
    have hn0 : |α*(n:ℝ)^j - f n| ≤ 1 := (hnear n hn).round_bound.trans hη
    have hreal : |(f n:ℝ)| ≤ (r:ℝ) := by
      unfold r
      push_cast
      rw [abs_le] at hn0 hb ⊢
      constructor <;> linarith
    have hint : |f n| ≤ (r:ℤ) := by exact_mod_cast hreal
    exact mem_Icc.mpr (abs_le.mp hint)
  obtain ⟨a, _, ha⟩ := heavy_fiber T ht f hf W
  rw [hc] at ha
  let V := S.filter fun n => f n = a
  have hvm : (P:ℝ) ≤ (↑(D * slots j B):ℝ) * ∑ n ∈ V, W n := by
    rw [Nat.cast_mul, mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg D))
  have hvs : V ⊆ range (2*P) := fun n hn => mem_range.mpr
    (mem_primes.mp (hs (mem_filter.mp hn).1)).1.2
  obtain ⟨p, hpv, q, hqv, hpq, hgap⟩ := h.separated hp hU hP V hvs hvm
  have hclose (n : ℕ) (hn : n ∈ V) : |α*(n:ℝ)^j - a| ≤ η := by
    rw [← (mem_filter.mp hn).2]
    exact (hnear n (mem_filter.mp hn).1).round_bound
  have hd : |α| * ((q:ℝ)^j - (p:ℝ)^j) ≤ 2*η := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_le.mpr hpq) j
    rw [← abs_of_nonneg (sub_nonneg.mpr hpow), ← abs_mul, mul_sub, abs_le]
    have h1 := abs_le.mp (hclose p hpv)
    have h2 := abs_le.mp (hclose q hqv)
    constructor <;> linarith
  have hpow := power_gap hj (mem_primes.mp (hs (mem_filter.mp hpv).1)).1.1 hpq hgap
  refine (mul_le_mul_of_nonneg_left hpow (abs_nonneg α)).trans ?_
  rw [mul_left_comm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)

end Chowla.Sieve
end
end

-- Chowla.Sieve.FiniteRecurrence
/-! # Finite polynomial recurrence with a single cost bound -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

/-- Cost of the harmonic selection and the subsequent sharpening. Here
A is the denominator budget in an ordinary integer Weyl estimate. -/
def recurrenceCost (j D A : ℕ) : ℕ :=
  let B := 32*D*A
  let F := D * slots j B
  A + 512*D + B + 4*F + 8*F*B

/-- Visits at relative density 1/T in the dyadic prime band force
a rational approximation at the scale η/P^j. -/
def Recurs (j P T U : ℕ) : Prop :=
  ∀ α η : ℝ, 0 ≤ η → (U:ℝ)*η ≤ 1 → ∀ S ⊆ primes P, (primes P).card ≤ T*S.card →
    (∀ n ∈ S, Near η (α*(n:ℝ)^j)) →
      ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*η/(P:ℝ)^j) (b*α)

variable {j P T U D A : ℕ} {W : ℕ → ℝ}

theorem Accurate.recurs (h : Accurate j P U W) (hp : 0 < P)
    (hj : 0 < j) (hd : 0 < D) (hU : U ≤ P) (hc : recurrenceCost j D A ≤ U)
    (hw : MonomialBound j P D A)
    (hm : ∀ S ⊆ primes P, (primes P).card ≤ T*S.card →
      (P:ℝ) ≤ D * ∑ n ∈ S, W n) : Recurs j P T U := by
  intro α η hη hu S hs hcount hnear
  let B := 32*D*A
  have hc' : A + 512*D + B + 4*(D*slots j B) + 8*(D*slots j B)*B ≤ U := hc
  have hb : B ≤ U := by omega
  have hf : 4*(D*slots j B) ≤ U := by omega
  have hbη := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hη).trans hu
  have hdη : 512*(D:ℝ)*η ≤ 1 := (mul_le_mul_of_nonneg_right
    (show 512*(D:ℝ) ≤ U by exact_mod_cast (show 512*D ≤ U by omega)) hη).trans hu
  obtain ⟨b, hpos, hbound, a, hcoarse⟩ :=
    h.coarse hp hd (by omega) S hs (hm S hs hcount) hnear hdη hw
  have hclose (n : ℕ) (hn : n ∈ S) : Near (B*η) ((b*α-a)*(n:ℝ)^j) :=
    (hnear n hn).rescale hbound a
  have hsharp := h.sharpen hp hj hf (hf.trans hU) S hs (hm S hs hcount)
    hbη hclose hcoarse
  refine ⟨b, hpos, hbound.trans hb, a, (le_div_iff₀ (by positivity)).mpr ?_⟩
  refine hsharp.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 8*(D*slots j B)*B ≤ U by omega)) hη

theorem sieve_recurs {R : ℕ} (hj : 0 < j) (hr : 0 < R) (hd : 0 < D)
    (hp : threshold (j+1) R ≤ P) (hP : 200^4 ≤ P)
    (hU : U ≤ P) (hc : recurrenceCost j D A ≤ U)
    (hm : 8*T*loss (j+1) R ≤ (D:ℝ))
    (h : Accurate j P U (weight (j+1) R P))
    (hw : MonomialBound j P D A) : Recurs j P T U :=
  h.recurs (by omega) hj hd hU hc hw (sieve_mass hr hp (prime_count hP) hm)

end Chowla.Sieve
end
end

-- Chowla.Sieve.RecurrenceCost
/-! # One polynomial bounding all recurrence costs -/

noncomputable section
noncomputable section
open Finset Filter OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve

def recurrencePolynomial (j : ℕ) : Polynomial ℕ :=
  let D : Polynomial ℕ := X^12
  let A := (weylBudgetPolynomial (j-1)).comp (C 32 * D)
  let B := C 32 * D * A
  let F := D * (C 2 * (C (2^j) * B + 1) + 1)
  let L := C 26 * (X + 1) * C (2^(j+1)) + 1
  C (200^4) + X * L + (A + C 512 * D + B + C 4 * F + C 8 * F * B)

theorem recurrencePolynomial_eval (j T : ℕ) :
    (recurrencePolynomial j).eval T =
      200^4 + T * level (j+1) T +
      recurrenceCost j (T^12) (weylBudget (j-1) (32*T^12)) := by
  simp only [recurrencePolynomial, recurrenceCost, level, slots, eval_add, eval_mul, eval_pow,
    eval_C, eval_X, eval_one, eval_comp, weylBudgetPolynomial_eval]

theorem eventual_recurrence_cost (j : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop,
      200^4 + T * level (j+1) T +
        recurrenceCost j (T^12) (weylBudget (j-1) (32*T^12)) ≤ T^d := by
  let B := recurrencePolynomial j
  refine ⟨B.natDegree+1, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (B.eval 1)] with T ht hb
  rw [← recurrencePolynomial_eval, pow_succ, mul_comm _ T]
  exact (natPolynomial_eval_le_one_mul_pow B ht).trans (Nat.mul_le_mul_right _ hb)

/-- Arbitrary inverse Weyl bounds with this cost suffice. -/
theorem recurrence_of_monomial (j : ℕ) (hj : 0 < j)
    (hweyl : ∀ {P D : ℕ}, 0 < D → 0 < P → weylBudget (j-1) (32*D) ≤ P →
      MonomialBound j P D (weylBudget (j-1) (32*D))) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ,
      2^(T^d) ≤ P → Recurs j P T (T^d) := by
  obtain ⟨d, hd, hcost⟩ := eventual_recurrence_cost j
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hcost, eventual_accuracy j d,
    eventual_mass_cost (j+1)] with T ht hc ha hm
  intro P hp
  have hu : T^d ≤ P := Nat.lt_two_pow_self.le.trans hp
  have hc' : recurrenceCost j (T^12) (weylBudget (j-1) (32*T^12)) ≤ T^d := by omega
  have hbudget : weylBudget (j-1) (32*T^12) ≤ P := by
    unfold recurrenceCost at hc'
    dsimp only at hc'
    omega
  have hthr : threshold (j+1) T ≤ P :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show T * level (j+1) T ≤ T^d by omega)).trans hp
  exact sieve_recurs hj ht (by positivity : 0 < T^12) hthr (by omega) hu hc' hm
    (ha hthr) (hweyl (by positivity) (by omega) hbudget)

end Chowla.Sieve
end
end

-- Chowla.Sieve.Ordinary
/-! # The unmarked ordinary sample at one starting position -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

/-- A fixed multiple of P containing every integer argument of the sample. -/
def span (s : Finset ℕ) : ℕ := 4 + 2 * ∑ i ∈ s, i

lemma span_ge (s : Finset ℕ) : 4 ≤ span s := by unfold span; omega

def shifts (s : Finset ℕ) (i : Fin (s.erase 0).card) : ℕ := ((s.erase 0).equivFin.symm i).val

lemma shifts_mem (s : Finset ℕ) (i : Fin (s.erase 0).card) :
    shifts s i ∈ s.erase 0 := ((s.erase 0).equivFin.symm i).property

lemma shifts_nonzero (s : Finset ℕ) (i : Fin (s.erase 0).card) : shifts s i ≠ 0 :=
  (mem_erase.mp (shifts_mem s i)).1

lemma shifts_bound (s : Finset ℕ) (i : Fin (s.erase 0).card) :
    shifts s i ≤ ∑ h ∈ s, h :=
  single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _)
    (mem_erase.mp (shifts_mem s i)).2

lemma prod_shifts {s : Finset ℕ} (hs : 0 ∈ s) (F : ℕ → ℂ) :
    ∏ h ∈ s, F h = F 0 * ∏ i, F (shifts s i) := by
  rw [← mul_prod_erase _ _ hs]
  congr 1
  exact (prod_coe_sort (s.erase 0) F).symm.trans
    ((Equiv.prod_comp (s.erase 0).equivFin.symm (fun i => F i.val)).symm)

lemma fits_arguments {P N : ℕ} {s : Finset ℕ} (hP : 0 < P) (hN : span s * P < N) :
    (∀ p ∈ primes P, p.Prime ∧ P ≤ p ∧ p < N) ∧
    (∀ i, (shifts s i : ZMod N) ≠ 0) ∧
    (∀ p ∈ primes P, ∀ v ∈ range P, ∀ i, v + p * shifts s i < N) := by
  have h4 : 4 * P < N := lt_of_le_of_lt (Nat.mul_le_mul_right _ (span_ge s)) hN
  unfold span at hN
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mem_primes.mp hp
    exact ⟨h₃, h₁, by omega⟩
  · intro i
    have hl := shifts_bound s i
    have hm := Nat.le_mul_of_pos_right (∑ h ∈ s, h) hP
    have hu : shifts s i < N := by nlinarith
    intro he
    exact shifts_nonzero s i ((ZMod.val_natCast_of_lt hu).symm.trans (by rw [he]; simp))
  · intro p hp v hv i
    have hm := Nat.mul_le_mul (mem_primes.mp hp).1.2.le (shifts_bound s i)
    have := mem_range.mp hv
    nlinarith

/-- Intrinsic Gowers norm on the actual length-P starting word. -/
def wordNorm (j P : ℕ) (C : Obs) (X n : ℕ) : ℝ :=
  finiteSupportGowersNorm j (Ico 0 (P : ℤ)) (fun v => (C X (n+v.toNat) : ℂ))

private lemma lift_mean {ι : Type*} (T : Finset ι) (f : ι → ℝ) :
    (((𝔼 i ∈ T, f i) : ℝ) : ℂ) = 𝔼 i ∈ T, (f i : ℂ) := by
  simp [expect_eq_sum_div_card]

lemma unmarked_eq {s : Finset ℕ} (hs : 0 ∈ s) (P : ℕ) (C : Obs) (X n : ℕ) :
    (unmarked P s C X n : ℂ) =
      𝔼 p ∈ primes P, (factor P p X n : ℂ) * (𝔼 v ∈ range P, (C X (n+v) : ℂ) *
        ∏ i, (C X (n+(v+p*shifts s i)) : ℂ)) := by
  unfold unmarked
  rw [lift_mean]
  refine expect_congr rfl fun p _ => ?_
  rw [lift_mean, mul_expect]
  refine expect_congr rfl fun v _ => ?_
  rw [Complex.ofReal_mul, step, Complex.ofReal_prod, prod_shifts hs]
  simp [add_assoc]

theorem unmarked_field {s : Finset ℕ} (hs : 0 ∈ s) {P R N j : ℕ} [Fact N.Prime]
    (hj : s.card ≤ j) (hR : 0 < R) (hP : threshold j R ≤ P) (hN : span s * P < N)
    {C : Obs} (hC : UnitBound C) (X n : ℕ) :
    Real.log P * ((primes P).card / (N : ℝ)) *
        ((P / (N : ℝ)) * |unmarked P s C X n|)^2 ≤
      loss j R * (wordNorm j P C X n +
        gowersNorm j (fluctuation j R P 0 N (N := N))) := by
  have hP' := (Nat.zero_lt_one.trans (threshold_gt j hR)).trans_le hP
  have h4 : 4 * P < N := lt_of_le_of_lt (Nat.mul_le_mul_right _ (span_ge s)) hN
  obtain ⟨hS,hne,harg⟩ := fits_arguments hP' hN
  let f (v : ℕ) : ℂ := C X (n+v)
  have hf (v) : ‖f v‖ ≤ 1 := by
    rw [show f v = (C X (n+v) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact hC _ _
  have ha (p) (hp : p ∈ primes P) : ‖(factor P p X n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact unit_factor hp X n
  have hk : (s.erase 0).card + 1 ≤ j := (card_erase_add_one hs).le.trans hj
  have hz := integer_sample hk hR hP (fits_starts h4) (primes P) hS
    (fun p => (factor P p X n : ℂ)) ha (shifts s) hne harg f (fun _ => f) hf (fun _ => hf)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, unmarked_eq hs]
  exact hz

end Chowla.Sieve
end
end

-- Chowla.Sieve.Unmarked
/-! # The unmarked sample is uniformly small on a uniform starting word

Fix a set of shifts containing zero. Quantifiers over the field, the
prime weights, X and n occur after the word threshold has been chosen.
The only remaining input on the primes is the dyadic lower bound. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Filter
open scoped BigOperators Topology

namespace Chowla.Sieve
open Chowla.Law

def normalization (s : Finset ℕ) (K : ℝ) : ℝ := max K 1 * (2 * (span s : ℝ))^3

lemma normalization_pos (s : Finset ℕ) (K : ℝ) : 0 < normalization s K := by
  have h := span_ge s
  have : 0 < span s := by omega
  unfold normalization
  positivity

private lemma normalize_square {p q ℓ c K A x y : ℝ} (hq : 0 < q)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hcnt : p ≤ K * ℓ * c) (hmax : q ≤ A * p)
    (h : ℓ * (c / q) * ((p / q) * x)^2 ≤ y) :
    x^2 ≤ K * A^3 * y := by
  rw [show K * A^3 = K * A * A^2 by ring]
  exact normalize_window hq hA hK hcnt hmax hmax h

variable {s : Finset ℕ} {R P j : ℕ} {K η ε : ℝ}

/-- Use the uniform estimate at a prime characteristic between span P
and twice span P. This proof only invokes Bertrand's theorem to choose
the characteristic. -/
theorem unmarked_bound (hs : 0 ∈ s) (hj : s.card ≤ j)
    (hR : 0 < R) (hP : threshold j R ≤ P)
    (hcnt : (P:ℝ) ≤ K * Real.log P * (primes P).card)
    (herr : ∀ {N : ℕ} [NeZero N], P ≤ N →
      loss j R * gowersNorm j (fluctuation j R P 0 N (N := N)) ≤ η)
    {C : Obs} (hC : UnitBound C) (X n : ℕ) :
    |unmarked P s C X n|^2 ≤ normalization s K * (loss j R * wordNorm j P C X n + η) := by
  have hP' := (Nat.zero_lt_one.trans (threshold_gt j hR)).trans_le hP
  have hspan : 1 ≤ span s := (by decide : 1 ≤ 4).trans (span_ge s)
  have hspan' : 0 < span s := hspan
  obtain ⟨N, hn, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (span s * P) (by positivity)
  have : Fact N.Prime := ⟨hn⟩
  have hNp : P ≤ N := (Nat.le_mul_of_pos_left P hspan').trans hlo.le
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by exact_mod_cast hP')
  have hcnt' : (P:ℝ) ≤ max K 1 * Real.log P * (primes P).card :=
    hcnt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) (Nat.cast_nonneg _))
  have hmax : (N : ℝ) ≤ 2 * (span s : ℝ) * P := by
    rw [mul_assoc]
    exact_mod_cast hhi
  have he := unmarked_field hs hj hR hP hlo hC X n
  rw [mul_add] at he
  have he' := he.trans (add_le_add_right (herr hNp) _)
  exact normalize_square (Nat.cast_pos.mpr hn.pos)
    (zero_le_one.trans (le_max_right _ _)) (by positivity) hcnt' hmax he'

/-- A single threshold works for all observations, shifts in time and
positions of the sliding window. The order j may be any positive
integer at least the number of shifts. -/
theorem unmarked_small_of_order (hs : 0 ∈ s) (hj : s.card ≤ j)
    (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      (P:ℝ) ≤ K * Real.log P * (primes P).card →
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε := by
  have hj' : 0 < j := (card_pos.mpr ⟨0, hs⟩).trans_le hj
  let D := normalization s K
  have hD : 0 < D := normalization_pos _ _
  let η := ε^2 / (2*D)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R, hR, hM⟩ := ((eventually_gt_atTop 0).and
    (eventually_loss_uniformity hj' hη)).exists
  refine ⟨η / loss j R, div_pos hη (loss_pos _ hR), ?_⟩
  filter_upwards [eventually_ge_atTop (threshold j R)] with P hP
  intro hcnt C hC X n hw
  have hval := unmarked_bound hs hj hR hP hcnt
    (fun hN => hM hP hN 0 _) hC X n
  have hw' : loss j R * wordNorm j P C X n ≤ η :=
    (le_div_iff₀' (loss_pos _ hR)).mp hw
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hε.le
  calc
    _ ≤ D * (η + η) := hval.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left hw' _) hD.le)
    _ = ε ^ 2 := by unfold η; field_simp; ring

/-- The word and the sample are those in the ordinary-law reduction. -/
theorem unmarked_small (hs : 0 ∈ s) (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      (P:ℝ) ≤ K * Real.log P * (primes P).card →
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        finiteSupportGowersNorm (max s.card 2) (Ico 0 (P : ℤ))
          (fun v => (C X (n+v.toNat) : ℂ)) ≤ δ → |unmarked P s C X n| ≤ ε :=
  unmarked_small_of_order hs (le_max_left s.card 2) K hε

end Chowla.Sieve
end
end

-- Chowla.Paths.PrimeBudget
/-! # The logarithmic iteration budget for dyadic primes -/

noncomputable section
noncomputable section
open Finset Filter
namespace Chowla.Paths

open Chowla.PrimeTwist ErdosGRH

variable {N Y Q a A C : ℝ}

/-- Even rounding the number of lifts upwards fits the cumulative budget. -/
theorem lift_count_ceil (hN : 0 < N) (hY : 2 ≤ Real.log Y)
    (hl : Real.log Y ^ 440000 ≤ N) :
    (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss N ≤ totalLoss N := by
  have hy : 1 ≤ Real.log Y := by linarith
  have hh : Real.log Y ^ 11 ≤ N ^ ((1:ℝ)/40000) := by
    have hf := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hy) 440000) hl
      (show (0:ℝ) ≤ 1/40000 by norm_num)
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hy),
      show ((440000:ℕ):ℝ) * (1/40000) = (11:ℕ) by norm_num,
      Real.rpow_natCast] at hf
    exact hf
  have hc : (⌈Real.log Y ^ 10⌉₊ : ℝ) ≤ Real.log Y ^ 11 := by
    refine (Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hy) 10)).le.trans ?_
    rw [pow_succ _ 10]
    have h₁ := one_le_pow₀ hy (n := 10)
    linarith [mul_le_mul_of_nonneg_left hY (zero_le_one.trans h₁)]
  unfold stageLoss totalLoss
  refine (mul_le_mul_of_nonneg_right (hc.trans hh) (by positivity : 0 ≤ N ^ (-(1:ℝ)/20000))).trans ?_
  rw [← Real.rpow_add hN, show (1:ℝ)/40000 + -1/20000 = -1/40000 by norm_num]

theorem scale_card_lower (hy : 8 ≤ Real.log Y)
    (hq : Real.log Y ^ 1000000 ≤ Q) (hup : Q ≤ Y)
    (hcount : Q / Real.log Q ≤ 8 * N) : Real.log Y ^ 440000 ≤ N := by
  have h1 : 1 ≤ Real.log Y := by linarith
  have h0 := zero_le_one.trans h1
  have hqy : Real.log Y ≤ Q := by
    exact (show Real.log Y ≤ Real.log Y ^ 1000000 by
      simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 1000000 by decide)).trans hq
  have hq1 : 1 < Q := by linarith
  have hlog := Real.log_le_log (zero_lt_one.trans hq1) hup
  have h2 : 8 * Real.log Y ^ 440000 * Real.log Q ≤ Q := by
    calc
      _ ≤ Real.log Y * Real.log Y ^ 440000 * Real.log Y := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hy (pow_nonneg h0 _)) hlog
          (Real.log_pos hq1).le (mul_nonneg h0 (pow_nonneg h0 _))
      _ = Real.log Y ^ 440002 := by
        rw [pow_succ _ 440001, pow_succ _ 440000, mul_comm (Real.log Y)]
      _ ≤ _ := (pow_le_pow_right₀ h1 (show 440002 ≤ 1000000 by decide)).trans hq
  have h3 := (le_div_iff₀ (Real.log_pos hq1)).mpr h2
  exact le_of_mul_le_mul_left (h3.trans hcount) (by norm_num)

theorem dyadic_upper (hq : 2 ≤ Q) (hy : Q ^ 3 ≤ Y) :
    ((dyadicPrimes Q).card : ℝ) ≤ Y := by
  have hp : 0 < Q := by linarith
  have hcard : (dyadicPrimes Q).card ≤ ⌈2*Q⌉₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  refine (Nat.cast_le.mpr hcard).trans ((Nat.ceil_lt_add_one (by positivity)).le.trans ?_)
  have hh : 4 ≤ Q ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hh hp.le]

/-- Uniform in Q and in both the scalar and central choices of σ. -/
theorem eventually_dyadic_budget (hGRH : DirichletLNonvanishingRightOfHalf)
    (hc : 0 < C) (hA : 0 < A) (k : ℕ)
    (ha : a * ((48 + 16*k : ℕ) : ℝ) < 1/40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let N : ℝ := (dyadicPrimes Q).card
    0 < N ∧ N ≤ Y ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss N ≤ totalLoss N ∧
      ∀ d σ, Range A k d σ → N ^ (-a) ≤ 8*d →
        Admissible (1 / Y) C (spectralError N) d σ (spectralCut N) (totalLoss N) := by
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp (eventually_dyadic_lower hGRH)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (eventually_admissible hc hA k ha)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 8),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop N₀)] with Y hy hq hn
  intro Q hQ hub
  let N : ℝ := (dyadicPrimes Q).card
  have h1 : 1 ≤ Real.log Y := by linarith
  have hpow (i : ℕ) (hi : 1 ≤ i) : Real.log Y ≤ Real.log Y ^ i := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 hi
  have hl : Real.log Y ≤ Q := (hpow _ (by decide)).trans hQ
  have hq2 : 2 ≤ Q := by linarith
  have hqy : Q ≤ Y := by
    have hq1 : 1 ≤ Q := by linarith
    exact (show Q ≤ Q ^ 3 by
      simpa only [pow_one] using pow_le_pow_right₀ hq1 (show 1 ≤ 3 by decide)).trans hub
  have hL : Real.log Y ^ 440000 ≤ N :=
    scale_card_lower hy hQ hqy (hQ₀ Q (hq.trans hl))
  have hN' : Real.log Y ≤ N := (hpow _ (by decide)).trans hL
  have hN : 0 < N := by linarith
  have hNY : N ≤ Y := dyadic_upper hq2 hub
  refine ⟨hN,hNY,lift_count_ceil hN (by linarith) hL,?_⟩
  intro d σ hR hd
  apply hN₀ N (hn.trans hN') _ _ _ _ hR hd
  rw [← one_div]
  exact one_div_le_one_div_of_le hN hNY

end Chowla.Paths
end
end

-- Chowla.Paths.PrimeSetup
/-! # The four-step graph construction for labelled dyadic-prime edges

The ambient threshold is independent of the finite vertex set, the
placement of the vertices, the prescribed edge set and the choice of σ.
-/

noncomputable section
noncomputable section
open Finset Filter
namespace Chowla.Paths

open Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum ErdosGRH
open Chowla.Lift

variable {Y Q d A a : ℝ}

theorem density_kernel {α : Type*} [Fintype α] [DecidableEq α] (hY : 0 < Y)
    {P : Finset ℕ} (hp : 0 < P.card) {E : Edges α}
    (hd : 8 * d * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ) :
    8 * d * mass (1 / Y) (univ : Finset α) ≤
      edges (1 / Y) (kernel Y P E) univ univ := by
  rw [kernel_edges hY, mass, card_univ, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hd
  field_simp

/-- Stable data on the induced labelled graph. -/
def Prepared {α : Type*} [Fintype α] [DecidableEq α] (Y : ℝ) (P : Finset ℕ)
    (E : Edges α) (d σ : ℝ) (U W : Finset α) (V : ℕ → Finset α) : Prop :=
  Stable (1 / Y) arithmeticConst (spectralError P.card)
    (side arithmeticConst d) (floorDeg arithmeticConst d σ)
    (width arithmeticConst d σ) (totalLoss P.card) σ (beta arithmeticConst d σ)
    (kernel Y P (induced E (V 4))) U W V

/-- Direct input from the prime expansion theorem to the uniform construction.
Here 8d is the input edge density. A common lower bound A dᵏ is
permitted for all test-set thresholds used in the applications. -/
theorem eventually_prepare_primes (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 < A) (k : ℕ) (ha : a * ((48 + 16*k : ℕ) : ℝ) < 1/40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let P := dyadicPrimes Q
    0 < P.card ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss P.card ≤ totalLoss P.card ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {X : α → ℝ} {E : Edges α} {d σ : ℝ},
      Positions E X P Y Q → Balanced E → Range A k d σ →
      (P.card : ℝ) ^ (-a) ≤ 8*d →
      8 * d * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
      ∃ U W V, Prepared Y P E d σ U W V := by
  filter_upwards [eventually_dyadic_budget hGRH arithmeticConst_pos hA k ha,
    eventually_majorant hGRH, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
      with Y hb hmaj hy
  intro Q hQ hQY
  let P := dyadicPrimes Q
  obtain ⟨hN,_,hsteps,hadm⟩ := hb Q hQ hQY
  have hP : 0 < P.card := Nat.cast_pos.mp hN
  refine ⟨hP,hsteps,?_⟩
  intro α inst dec ne X E d σ hpos hsym hr hdens hcount
  have hY := hpos.ypos
  have hw : 0 < 1 / Y := by positivity
  have h₁ : Real.log Y ^ 44 ≤ Q :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log Y) (show 44 ≤ 1000000 by decide)).trans hQ
  have h₂ : Q ≤ Y :=
    (show Q ≤ Q ^ 3 by
      simpa only [pow_one] using pow_le_pow_right₀ hpos.hQ (show 1 ≤ 3 by decide)).trans hQY
  have hm : Majorant (1 / Y) arithmeticConst (spectralError P.card) (kernel Y P E) := by
    apply hmaj Q h₁ h₂ X E _ hpos.sep hpos.labels
    · intro x y p q h
      exact (hpos.loc h).trans (by linarith [hpos.hQ])
    · intro x
      constructor <;> linarith [(hpos.scale x).1,(hpos.scale x).2]
  have hm0 : 0 < mass (1 / Y) (univ : Finset α) := by
    rw [mass, card_univ]
    exact mul_pos hw (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨U,W,hs⟩ := prepare (hpos.bounds hsym hP) hw hm hm0 hpos.mass_bound
    (density_kernel hY hP hcount) (hadm d σ hr hdens)
  refine ⟨U,W,layer (1 / Y) (kernel Y P E) (floorDeg arithmeticConst d σ) (U ∪ W),?_⟩
  rw [Prepared, kernel_induced]
  exact hs

end Chowla.Paths
end
end

-- Chowla.Paths.PrimeIteration
/-! # Iterating the lifted graph at the arithmetic scales

This module joins the dyadic-prime comparison, the four-step path theorem,
the two choices of endpoint cutoff, and the labelled pruning iteration.
The single-lift hypothesis is left in a form shared by both applications.
-/

noncomputable section
noncomputable section
open Finset Filter
namespace Chowla.Paths
open Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum ErdosGRH
open Chowla.Lift

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : Finset ℕ} {Y Q d σ c a : ℝ} {X : α → ℝ} {E : Edges α} {U W : Finset α}
  {V : ℕ → Finset α}

/-- The uniform interface for one geometric step and for the terminal graph. -/
structure Ready (Y : ℝ) (P : Finset ℕ) (E : Edges α) (d σ : ℝ)
    (U W : Finset α) (V : ℕ → Finset α) : Prop where
  design : Design (1/Y) (kernel Y P E) U W V (side arithmeticConst d / 2)
    (floorDeg arithmeticConst d σ / 2) σ (beta arithmeticConst d σ / 2)
  majorant : Majorant (1/Y) arithmeticConst (spectralError P.card) (kernel Y P E)

/-- The retained kernel is induced on the original labelled graph, so all
outer deletions can be specified by actual subcollections of labels. -/
theorem Prepared.iterate (h : Prepared Y P E d σ U W V)
    (hpos : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (F : ℕ → Edges α → Prop) (h₀ : F 0 E) (hsub : ∀ ⦃i G H⦄, F i G → H ≤ G → F i H)
    (n : ℕ) (hn : n * stageLoss P.card ≤ totalLoss P.card)
    (lift : ∀ j < n, ∀ G : Edges α, G ≤ E → Balanced G → F j G →
      ∀ U' W' V', Ready Y P G d σ U' W' V' →
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤
          stageLoss P.card * (Y * (P.card : ℝ)^2) ∧ F (j+1) H) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F n G ∧
      ∃ U' W' V', Ready Y P G d σ U' W' V' := by
  unfold Prepared at h
  have hle := induced_le E (V 4)
  have hs : 0 ≤ stageLoss P.card := by unfold stageLoss; positivity
  have hl (j : ℕ) (hj : j < n) (G : Edges α) (hg : G ≤ induced E (V 4))
      (hgs : Balanced G) (hfg : F j G) (R : Finset α)
      (hD : Design (1/Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
          (side arithmeticConst d / 2) (floorDeg arithmeticConst d σ / 2)
          σ (beta arithmeticConst d σ / 2)) :
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤
          stageLoss P.card * (Y * (P.card : ℝ)^2) ∧ F (j+1) H :=
    lift j hj G (hg.trans hle) hgs hfg _ _ _
      ⟨hD,h.majorant.mono (kernel_mono hpos.ypos.le hg _)⟩
  obtain ⟨G,hg,hgs,hfg,R,_,_,hD⟩ := h.iterate_labelled
    (hpos.sub hle) (hsym.induced _) hP F (hsub h₀ hle) hsub n hs hn hl
  exact ⟨G,hg.trans hle,hgs,hfg,_,_,_,hD,h.majorant.mono (kernel_mono hpos.ypos.le hg _)⟩

/-- Given an ordinary labelled graph of density at least 8d, supply all
estimates needed for the adaptive lifting iteration. J = 0 is allowed.
The displayed scale gap controls the allowed density exponent. -/
theorem eventually_ready (hGRH : DirichletLNonvanishingRightOfHalf)
    (hc : 0 < c) (ha : a * 512 < 1/40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let P := dyadicPrimes Q
    0 < P.card ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss P.card ≤ totalLoss P.card ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        {X : ι → ℝ} {E : Edges ι} {d J : ℝ},
      Positions E X P Y Q → Balanced E → 0 < d → d ≤ 1 →
      0 ≤ J → (1 + J) * d ≤ 1 → (P.card : ℝ) ^ (-a) ≤ 8*d →
      8 * d * (Fintype.card ι : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
      ∃ U W V, Prepared Y P E d (testCut arithmeticConst c d J) U W V := by
  obtain ⟨A,hA,hcut⟩ := testCut_range arithmeticConst_pos hc
  have ha' : a * ((48 + 16 * 29 : ℕ) : ℝ) < 1/40000 := by norm_num; exact ha
  filter_upwards [eventually_prepare_primes hGRH hA 29 ha'] with Y hy
  intro Q hlo hup
  obtain ⟨hp,hl,h⟩ := hy Q hlo hup
  refine ⟨hp,hl,?_⟩
  intro ι inst dec ne X E d J hpos hsym hd hd1 hj hj1
  exact h hpos hsym (hcut d J hd hd1 hj hj1)

end Chowla.Paths
end
end

-- Chowla.Paths.Stage
/-! # Quantitative choices for one lift

The same estimates apply for the scalar cutoff and for the smaller
central cutoff. All constants below are independent of the input graph.
-/

noncomputable section
noncomputable section
open Filter
namespace Chowla.Paths

variable {A C c d J N σ a t b α θ w e D : ℝ}

structure StageParams (N t D σ α θ w e : ℝ) : Prop where
  small : 24 * σ ≤ t ^ 3
  large : 8 ≤ t ^ 3 * N
  start : w ≤ σ
  strong : w ≤ θ
  fraction : θ ≤ 1
  major : spectralError N ≤ e
  loss : (2 + 20 * (2/D) ^ 6) * e ≤ stageLoss N

/-- The first two entries pay for the initial and strong cluster thresholds.
The third pays for the propagation over six weak steps. -/
def stageCapacity (C d σ : ℝ) :=
  let t := side C d / 2
  let D := floorDeg C d σ / 2
  let α := t ^ 3 / 4
  min σ (min (α * (beta C d σ / 2) / 3000) (α * D ^ 6 / 1000000))

theorem bound_stageCapacity (hA : 0 < A) (hC : 0 < C) :
    PowerBound A 29 1557 (stageCapacity C) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have hα := (((bound_side A 29 hC).div h2).pow 3).div (show (0:ℝ) < 4 by norm_num)
  have hb := (bound_beta hA 29 hC).div h2
  have hD := (bound_floorDeg hA 29 hC).div h2
  have hθ := (hα.mul hb).div (show (0:ℝ) < 3000 by norm_num)
  have hlast := (hα.mul (hD.pow 6)).div (show (0:ℝ) < 1000000 by norm_num)
  exact ((PowerBound.sigma hA 29).weaken (by decide : 29 ≤ 1557)).min
    ((hθ.weaken (by decide)).min hlast)

theorem stage_loss_bound (hN : 1 ≤ N) (hd : 0 < D) (hd1 : D ≤ 1) (hp : 0 < α)
    (hcap : stageLoss N ≤ α * D ^ 6 / 1000000) :
    (2 + 20 * (2 / D) ^ 6) * (600 * N ^ (-(1:ℝ)/10000) / α) ≤ stageLoss N := by
  have hN' := zero_lt_one.trans_le hN
  have hs : 0 < stageLoss N := by unfold stageLoss; positivity
  have hw : N ^ (-(1:ℝ)/10000) = stageLoss N * stageLoss N := by
    unfold stageLoss
    rw [← Real.rpow_add hN']
    norm_num
  rw [hw]
  have h1 : (2 * D ^ 6 + 20 * 2 ^ 6) * 600 ≤ 1000000 := by
    linarith [pow_le_one₀ hd.le hd1 (n := 6)]
  have h2 : (2 * D ^ 6 + 20 * 2 ^ 6) * 600 * stageLoss N ≤ α * D ^ 6 := by
    linarith [mul_le_mul_of_nonneg_right h1 hs.le]
  field_simp
  linarith [mul_le_mul_of_nonneg_right h2 hs.le]

theorem beta_le_one (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1)
    (hs : 0 ≤ σ) (hs1 : σ ≤ 1) : beta C d σ ≤ 1 := by
  have hk := kappa_pos (zero_lt_one.trans_le hc) hd
  have hk1 := kappa_le_one hc hd hd1
  have hsq := pow_le_one₀ hs hs1 (n := 2)
  have hp := (mul_le_of_le_one_right hk.le hsq).trans hk1
  have h1 : pairThreshold (kappa C d) σ ≤ 1 := by unfold pairThreshold; linarith
  have h2 : 0 ≤ pairThreshold (kappa C d) σ := by unfold pairThreshold; positivity
  have h3 := (mul_le_of_le_one_right (mul_nonneg hk.le h2) hsq).trans
    ((mul_le_of_le_one_right hk.le h1).trans hk1)
  have h4 : kappa C d * pairThreshold (kappa C d) σ * σ ^ 2 / 8 ≤ 1 := by linarith
  unfold beta pathThreshold
  linarith [pow_le_one₀ (by positivity) h4 (n := 2)]

theorem stage_small (hc : 1 ≤ C) (hpos : 0 < c) (hc₁ : 192*c ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (hj : 0 ≤ J) :
    24 * testCut C c d J ≤ (side C d / 2) ^ 3 := by
  have hs := side_pos (zero_lt_one.trans_le hc) hd
  have h1 : side C d ^ 4 ≤ side C d ^ 3 :=
    pow_le_pow_of_le_one hs.le (side_le_one hc hd hd1) (by decide)
  have h2 : testCut C c d J ≤ c * side C d ^ 3 :=
    (div_le_self (by positivity) (by linarith : 1 ≤ 1 + J)).trans
      (mul_le_mul_of_nonneg_left h1 hpos.le)
  linarith [mul_le_mul_of_nonneg_right hc₁ (pow_nonneg hs.le 3)]

theorem stage_of_capacity (hN : 1 ≤ N) (hc : 1 ≤ C) (hd : 0 < d) (hd1 : d ≤ 1)
    (hsmall : 24 * σ ≤ (side C d / 2) ^ 3) (hcap : stageLoss N ≤ stageCapacity C d σ) :
    let t := side C d / 2
    let D := floorDeg C d σ / 2
    let α := t ^ 3 / 4
    let θ := α * (beta C d σ / 2) / 3000
    let w := N ^ (-(1:ℝ)/10000)
    StageParams N t D σ α θ w (600 * w / α) := by
  let t := side C d / 2
  let D := floorDeg C d σ / 2
  let α := t ^ 3 / 4
  let θ := α * (beta C d σ / 2) / 3000
  let w := N ^ (-(1:ℝ)/10000)
  have hN' := zero_lt_one.trans_le hN
  have hC := zero_lt_one.trans_le hc
  have hT : 0 < t := half_pos (side_pos hC hd)
  have ht1 : t ≤ 1 := by unfold t; linarith [side_le_one hc hd hd1]
  have ht3 := pow_le_one₀ hT.le ht1 (n := 3)
  have hα : 0 < α := by unfold α; positivity
  have hα1 : α ≤ 1 := by unfold α; linarith
  have hw : 0 < w := by unfold w; positivity
  have hw₁ : w ≤ stageLoss N :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hw₂ : N⁻¹ ≤ w := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  simp only [stageCapacity, le_min_iff] at hcap
  obtain ⟨ha,hb,hc'⟩ := hcap
  have hs : 0 < σ := hw.trans_le (hw₁.trans ha)
  change 24 * σ ≤ t ^ 3 at hsmall
  have hs1 : σ ≤ 1 := by linarith
  have hβ := beta_le_one hc hd hd1 hs.le hs1
  have hθ : θ ≤ α / 3000 := by
    unfold θ
    linarith [mul_le_of_le_one_right hα.le (by linarith : beta C d σ / 2 ≤ 1)]
  have hD : 0 < D := half_pos (floorDeg_pos hC hd hs)
  have hD1 : D ≤ 1 := by
    have hle : floorDeg C d σ ≤ side C d := min_le_left _ _
    unfold D
    linarith [side_le_one hc hd hd1]
  refine ⟨hsmall,?_,hw₁.trans ha,hw₁.trans hb,?_,?_,stage_loss_bound hN hD hD1 hα hc'⟩
  · have h₁ := hw₂.trans ((hw₁.trans hb).trans hθ)
    rw [← one_div, div_le_iff₀ hN'] at h₁
    change 8 ≤ t ^ 3 * N
    unfold α at h₁
    linarith
  · change θ ≤ 1
    linarith
  · have h₁ : spectralError N ≤ w :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    refine h₁.trans ((le_div_iff₀ hα).mpr ?_)
    change w * α ≤ 600 * w
    linarith [mul_le_of_le_one_right hw.le hα1]

/-- Quantitative geometric stage for either endpoint-size threshold. -/
theorem eventually_stage (hc : 1 ≤ C) (hp : 0 < c) (hc₁ : 192*c ≤ 1)
    (ha : a * 1557 < 1/20000) :
    ∀ᶠ N : ℝ in atTop, ∀ d J, 0 < d → d ≤ 1 → 0 ≤ J → (1+J)*d ≤ 1 → N ^ (-a) ≤ 8*d →
      let σ := testCut C c d J
      let t := side C d / 2
      let D := floorDeg C d σ / 2
      let α := t ^ 3 / 4
      let θ := α * (beta C d σ / 2) / 3000
      let w := N ^ (-(1:ℝ)/10000)
      StageParams N t D σ α θ w (600*w/α) := by
  have hC := zero_lt_one.trans_le hc
  obtain ⟨A,hA,h⟩ := testCut_range hC hp
  have ha' : a * ((1557:ℕ):ℝ) < 1/20000 := by norm_num; exact ha
  filter_upwards [eventually_ge_atTop 1,(bound_stageCapacity hA hC).absorb ha'] with N hN hcap
  intro d J hd hd1 hj hj' hdens
  exact stage_of_capacity hN hc hd hd1 (stage_small hc hp hc₁ hd hd1 hj)
    (by simpa only [stageLoss, neg_div] using hcap d _ (h d J hd hd1 hj hj') hdens)

end Chowla.Paths
end
end

-- Chowla.Lift.PrimeScale
/-! # Uniform dyadic scales from the prime number estimates -/

noncomputable section

namespace Chowla.Lift

open Filter Finset ErdosGRH Chowla.PrimeTwist
noncomputable section

theorem eventually_scale (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      Scale Y Q (dyadicPrimes Q).card := by
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp (eventually_dyadic_lower hGRH)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 16),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀)] with Y hy hy'
  intro Q hq hu
  have hl : 1 ≤ Real.log Y := by linarith
  have hLQ : Real.log Y ≤ Q := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hl (show 1 ≤ 1000000 by decide)).trans hq
  have hQ : 2 ≤ Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQY : Q ≤ Y := by
    simpa only [pow_one] using (pow_le_pow_right₀ hQ1 (show 1 ≤ 3 by decide)).trans hu
  have hp := hQ₀ Q (hy'.trans hLQ)
  have hN := Paths.scale_card_lower (by linarith : 8 ≤ Real.log Y) hq hQY hp
  refine ⟨hy,(pow_le_pow_right₀ hl (show 44 ≤ 1000000 by decide)).trans hq,hQY,
    (pow_le_pow_right₀ hl (show 16 ≤ 440000 by decide)).trans hN,Paths.dyadic_upper hQ hu,?_,?_⟩
  · have hle : 16 * Real.log Q ≤ ((dyadicPrimes Q).card : ℝ) := by
      calc
        _ ≤ Real.log Y * Real.log Y :=
          mul_le_mul hy (Real.log_le_log (by linarith) hQY) (Real.log_nonneg hQ1)
            (zero_le_one.trans hl)
        _ ≤ _ := by
          rw [← sq]
          exact (pow_le_pow_right₀ hl (show 2 ≤ 440000 by decide)).trans hN
    have hq' := (div_le_iff₀ (Real.log_pos (by linarith : 1 < Q))).mp hp
    linarith only [hq',mul_le_mul_of_nonneg_left hle
      (Nat.cast_nonneg (α := ℝ) (dyadicPrimes Q).card)]
  have hcard : (dyadicPrimes Q).card ≤ ⌈2*Q⌉₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  exact (Nat.cast_le.mpr hcard).trans
    ((Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*Q)).le.trans (by linarith))

/-- Apply a large-N assertion uniformly over every admissible dyadic interval. -/
theorem eventually_counts (hGRH : DirichletLNonvanishingRightOfHalf)
    {A : ℝ → Prop} (ha : ∀ᶠ N : ℝ in atTop, A N) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      A (dyadicPrimes Q).card := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp ha
  filter_upwards [eventually_scale hGRH, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop n)] with Y hs hy
  exact fun Q hQ hu => hn _ (hy.trans (hs Q hQ hu).log_n)

end
end Chowla.Lift
end

-- Chowla.Lift.Finish
/-! # Applying both mixing estimates to the last surviving graph -/

noncomputable section

namespace Chowla.Lift

open Finset Filter Chowla.Paths
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {E G : Edges α}
  {X φ ψ : α → ℝ} {P : Finset ℕ} {U W : Finset α} {V : ℕ → Finset α}
  {Y Q H t D σ β : ℝ} {k m : ℕ}

omit [Fintype α] [DecidableEq α] in
theorem Synchronized.larger (h : Synchronized G U X φ P k Y Q H t D σ)
    (hle : G ≤ E) (hu : U ⊆ W) : Synchronized E W X φ P k Y Q H t D σ := by
  obtain ⟨S,b,z,hb,hB,hS,hc,hz,hφ⟩ := h
  refine ⟨S,b,z,hb,hB,hS.trans hu,hc.trans ?_,hz,hφ⟩
  exact Nat.cast_le.mpr (sum_le_sum fun x _ => sum_le_sum fun y _ => card_le_card (hle x y))

theorem left_reserve (h : Design (1/Y) (kernel Y P E) U W V t D σ β)
    (hy : 0 < Y) (ht : t ≤ 1) (hs : 24 * σ ≤ t^3) :
    U ⊆ V 4 ∧ D/2 * Y + 2 * (σ*Y) ≤ U.card := by
  have ht0 := h.dpos.le.trans h.small
  have hl : t^3 ≤ t := by
    simpa only [pow_one] using pow_le_pow_of_le_one ht0 ht (show 1 ≤ 3 by decide)
  have hle : D/2 + 2*σ ≤ t := by linarith [h.small]
  refine ⟨?_,?_⟩
  · apply subset_trans _ (h.nested (Nat.zero_le 4))
    rw [h.start]
    exact subset_union_left
  rw [← mul_assoc,← add_mul]
  exact (mul_le_mul_of_nonneg_right hle hy.le).trans ((mass_ge hy).mp h.left)

/-- All remaining quantitative data at the terminal height. -/
structure LastScale (Y Q : ℝ) (P : Finset ℕ) (k : ℕ) : Prop where
  scale : Scale Y Q P.card
  exponent_small : 16 * (exponent k : ℝ) ≤ Real.log Y
  wide : 2 * width k ≤ Y
  loss : MixingSize P.card k

theorem LastScale.apply (h : LastScale Y Q P k) (hk : 0 < k)
    (hp : Positions E X P Y Q) (hH : 1 ≤ H)
    (hφ : Phase E ψ k (1 / (10*(m*H)))) (hm : Q^(rounds Y) ≤ (m:ℝ))
    (hψ : ∀ x, Near (m * ψ x - φ x) 0)
    (hd : Design (1/Y) (kernel Y P E) U W V t D σ β)
    (ht : t ≤ 1) (hs : 24 * σ ≤ t^3) (hσ : 0 < σ) (hβ : 0 < β)
    (hD : (P.card:ℝ)^(-(1:ℝ)/10) ≤ D/2)
    (htwist : TwistedMix E (V 4) P k (Y^(exponent k)) (residueError P.card) (residueCost k))
    (hspace : SpatialMix E (V 4) X P Y Q (width k) (locationError (width k) P.card) locationCost) :
    Synchronized E (V 4) X φ P k Y Q (1 / (10*H)) (maxDen k (D/2))
      (errorBound k (D/2)) (retained k (D/2)) := by
  have hy := hp.ypos
  have hm' := (pow_pos hp.qpos (rounds Y)).trans_le hm
  have hH' := zero_lt_one.trans_le hH
  have hP := Nat.cast_pos.mp h.scale.npos
  obtain ⟨hu,hU⟩ := left_reserve hd hy ht hs
  have hd' : 0 < D/2 := half_pos hd.dpos
  have hmin (x) (hx : x ∈ V 4) : D/2*(P.card : ℝ)^2 ≤ (row E (V 4) x).card :=
    (mul_le_mul_of_nonneg_right (half_le_self hd.dpos.le) (sq_nonneg _)).trans
      (design_minimum hy hP hd x hx)
  have hwalk := h.scale.walk_size _ (hp.card_bound (V 4))
  have hfinal := hp.high_lift hk hP hφ (by positivity)
    (fun x hx => h.scale.degree hD (hmin x hx)) hwalk
    (h.scale.power_bound k) (h.scale.small_error h.exponent_small hm hH)
    hd' hmin (design_reaches hy hP hβ hd) hu hU (by positivity)
    (h.scale.factors hD h.exponent_small) htwist (h.loss.residue_le hD)
    (maxDen_pos hk hd') le_rfl (h.loss.den_lt h.scale hD)
    h.wide locationCost_pos.le (h.loss.location_le h.scale hk hD) hspace
  have hret := hfinal.return_scale (fun x _ => hψ x)
  rw [show (m:ℝ) * (1/(10*(m*H))) = 1/(10*H) by field_simp] at hret
  exact hret

/-- Terminal statement including its coefficient and denominator constants. -/
def Terminal (Y Q : ℝ) (P : Finset ℕ) (k : ℕ) : Prop :=
  ∀ {α : Type*} [Fintype α] [DecidableEq α] {E : Edges α} {X φ ψ : α → ℝ}
    {U W : Finset α} {V : ℕ → Finset α} {H t D σ β : ℝ} {m : ℕ},
    Positions E X P Y Q → 1 ≤ H →
    Phase E ψ k (1 / (10*(m*H))) → Q^(rounds Y) ≤ (m:ℝ) →
    (∀ x, Near (m * ψ x - φ x) 0) →
    Design (1/Y) (kernel Y P E) U W V t D σ β →
    t ≤ 1 → 24 * σ ≤ t^3 → 0 < σ → 0 < β → (P.card:ℝ)^(-(1:ℝ)/10) ≤ D/2 →
    Synchronized E (V 4) X φ P k Y Q (1 / (10*H)) (maxDen k (D/2))
      (errorBound k (D/2)) (retained k (D/2))

open ErdosGRH Chowla.PrimeTwist

theorem eventually_terminal (hGRH : DirichletLNonvanishingRightOfHalf) (hk : 0 < k) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      Terminal Y Q (dyadicPrimes Q) k := by
  filter_upwards [eventually_scale hGRH,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16 * (exponent k : ℝ))),
    eventually_ge_atTop (2*width k),
    eventually_counts hGRH (eventually_mixing_size k),
    eventually_twisted hGRH (exponent k) (Nat.cast_nonneg _),
    eventually_spatial hGRH] with Y hs hex hw hm htw hsp
  intro Q hq hu α inst dec E X φ ψ U W V H t D σ β m hp hH hφ hl hψ hd ht hs' hσ hβ hD
  have hlast : LastScale Y Q (dyadicPrimes Q) k := ⟨hs Q hq hu,hex,hw,hm Q hq hu⟩
  have hQ := hlast.scale
  have hN := Nat.cast_pos.mp hQ.npos
  refine hlast.apply hk hp hH hφ hl hψ hd ht hs' hσ hβ hD ?_ ?_
  · have hh := htw Q hQ.lower hQ.upper hN E X hp (V 4) k hk
    rw [Real.rpow_natCast] at hh
    exact hh
  exact hsp Q hQ.lower hQ.upper hN E X hp (V 4) (width k) (by unfold width cost; positivity)

end
end Chowla.Lift
end
