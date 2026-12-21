import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterOrbitWings
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.DiagonalCyclicAction

open Finset
open scoped BigOperators Classical

namespace StarterTwoLayer

abbrev allFixed {p : ℕ} (M : Finset (Edge p)) : Prop :=
  ∀ a : ZMod p, diagTranslate a M = M

@[simp] theorem diagTranslate_zero {p : ℕ} (M : Finset (Edge p)) : diagTranslate 0 M = M :=
  matchImage_zero M

theorem diagTranslate_add {p : ℕ} (a b : ZMod p) (M : Finset (Edge p)) :
    diagTranslate (a+b) M = diagTranslate a (diagTranslate b M) :=
  matchImage_add (diagonal a) (diagonal b) M

theorem diagTranslate_difference {p : ℕ} (a b : ZMod p) {M N : Finset (Edge p)}
    (h : diagTranslate a M = diagTranslate b N) : diagTranslate (a-b) M = N := by
  rw [sub_eq_add_neg,add_comm,diagTranslate_add,h, ← diagTranslate_add,neg_add_cancel,
    diagTranslate_zero]

theorem diagTranslate_injective_shift {p : ℕ} [Fact p.Prime] {M : Finset (Edge p)}
    (hm : ¬allFixed M) : Function.Injective (fun a : ZMod p => diagTranslate a M) := by
  intro a b h
  by_contra ne
  have hc := diagTranslate_difference a b h
  exact hm (match_diag_generate M (a-b) (sub_ne_zero.mpr ne) hc)

noncomputable def orbitFamily {p : ℕ} [NeZero p] (M : Finset (Edge p)) : Finset (Finset (Edge p)) :=
  univ.image (fun a : ZMod p => diagTranslate a M)

theorem orbitFamily_subset {p : ℕ} [NeZero p] {F : Finset (Finset (Edge p))}
    (hF : ∀ a : ZMod p, familyImage (diagonal a) F = F)
    {M : Finset (Edge p)} (hM : M ∈ F) : orbitFamily M ⊆ F := by
  intro N hN
  obtain ⟨a,-,rfl⟩ := mem_image.mp hN
  exact hF a ▸ mem_map.mpr ⟨M,hM,rfl⟩

theorem orbitFamily_card {p : ℕ} [Fact p.Prime] {M : Finset (Edge p)}
    (hM : ¬allFixed M) : (orbitFamily M).card = p := by
  rw [orbitFamily, card_image_of_injective _ (diagTranslate_injective_shift hM), card_univ,ZMod.card]

theorem orbitFamily_disjoint_of_not_mem {p : ℕ} [NeZero p] {M N : Finset (Edge p)}
    (hN : N ∉ orbitFamily M) : Disjoint (orbitFamily M) (orbitFamily N) := by
  apply disjoint_left.mpr
  intro K hK hK'
  obtain ⟨a,-,he⟩ := mem_image.mp hK
  obtain ⟨b,-,hf⟩ := mem_image.mp hK'
  exact hN (mem_image.mpr ⟨a-b, mem_univ _, diagTranslate_difference a b (he.trans hf.symm)⟩)

theorem not_fixed_of_mem_orbit {p : ℕ} [NeZero p] {M N : Finset (Edge p)}
    (hM : ¬allFixed M) (hN : N ∈ orbitFamily M) : ¬allFixed N := by
  obtain ⟨a,-,rfl⟩ := mem_image.mp hN
  intro h
  apply hM
  intro b
  have h' := h b
  rw [← diagTranslate_add,add_comm b a,diagTranslate_add] at h'
  have h'' := congrArg (diagTranslate (-a)) h'
  simpa only [← diagTranslate_add,← add_assoc,neg_add_cancel,zero_add,diagTranslate_zero] using h''

theorem actual_moving_orbit (p : ℕ) [Fact p.Prime] (ho : Odd p) (Eset : Finset (Fin p))
    (hr : Eset.card ≤ p-1) (F : Finset (Finset (Edge p))) (hc : F.card = 2*p-1-Eset.card)
    (hF : ∀ a : ZMod p, familyImage (diagonal a) F = F)
    (hAll : ∀ M ∈ F, perfect M ∧
      M ⊆ (StarterResearch.deletedGraph p Eset).map (StarterResearch.edgeEquiv p).toEmbedding) :
    ∃ M ∈ F, ¬allFixed M ∧
      (F.filter allFixed).card = p-1-Eset.card ∧
      ∀ N ∈ F, (∃ d : ZMod p, N = diagonalMatching d) ∨ (∃ a : ZMod p, N = diagTranslate a M) := by
  classical
  have hcap := diagonal_fixed_factors_card p ho Eset F hAll
  change (F.filter allFixed).card ≤ p-Eset.card at hcap
  have hp2 := (Fact.out : Nat.Prime p).two_le
  obtain ⟨M,hMF,hM⟩ : ∃ M ∈ F, ¬allFixed M := by
    by_contra! hh
    rw [filter_true_of_mem hh,hc] at hcap
    omega
  have hOf := orbitFamily_subset hF hMF
  have hCard := orbitFamily_card hM
  have hExclusive (N : Finset (Edge p)) (hNF : N ∈ F) (hn : ¬ allFixed N) : N ∈ orbitFamily M := by
    by_contra hz
    have hO := orbitFamily_subset hF hNF
    have hd := orbitFamily_disjoint_of_not_mem hz
    have hSub : orbitFamily M ∪ orbitFamily N ⊆ F := union_subset hOf hO
    have hb := card_le_card hSub
    rw [card_union_of_disjoint hd,hCard,orbitFamily_card hn,hc] at hb
    omega
  have hFilt : F.filter (fun N => ¬allFixed N) = orbitFamily M := by
    ext N
    constructor
    · intro h
      exact hExclusive N (mem_filter.mp h).1 (mem_filter.mp h).2
    · intro h
      exact mem_filter.mpr ⟨hOf h,not_fixed_of_mem_orbit hM h⟩
  have hTotal := Finset.card_filter_add_card_filter_not (s := F) allFixed
  rw [hFilt,hCard,hc] at hTotal
  refine ⟨M,hMF,hM,by omega,?_⟩
  intro N hN
  by_cases h : allFixed N
  · obtain ⟨d,hd,-⟩ := diagonal_fixed_classification ho (hAll N hN).1 h
    exact Or.inl ⟨d,hd⟩
  · obtain ⟨a,-,ha⟩ := mem_image.mp (hExclusive N hN h)
    exact Or.inr ⟨a,ha.symm⟩

theorem cross_offset_eq {p : ℕ} {x y d e : ZMod p} (h : crossEdge x d = crossEdge y e) : d = e := by
  have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases h' with h|h
  · have hxy : x = y := congrArg Prod.snd h.1
    have hs : x+d=y+e := congrArg Prod.snd h.2
    rw [hxy] at hs
    exact add_left_cancel hs
  · exact (Bool.false_ne_true (congrArg Prod.fst h.1)).elim

theorem internal_survives {p : ℕ} [Fact p.Prime] (Eset : Finset (Fin p))
    (b : Bool) (x y : ZMod p) (e : Edge p) (he : e.1 = s((b,x),(b,y))) :
    e ∈ (StarterResearch.deletedGraph p Eset).map (StarterResearch.edgeEquiv p).toEmbedding := by
  classical
  let f := StarterResearch.edgeEquiv p
  rw [StarterResearch.deletedGraph_eq]
  refine mem_map.mpr ⟨f.symm e,mem_sdiff.mpr ⟨mem_univ _,?_⟩,f.apply_symm_apply e⟩
  intro h
  obtain ⟨i,j,hj,hh⟩ := (mem_filter.mp h).2
  have heq : e = crossEdge (ZMod.finEquiv p i) (ZMod.finEquiv p j) := by
    rw [← equiv_horizontal i j,← hh]
    exact (f.apply_symm_apply e).symm
  have hS := Sym2.eq_iff.mp (he.symm.trans (congrArg Subtype.val heq))
  rcases hS with hS|hS
  · exact Bool.false_ne_true ((congrArg Prod.fst hS.1).symm.trans (congrArg Prod.fst hS.2))
  · exact Bool.false_ne_true ((congrArg Prod.fst hS.2).symm.trans (congrArg Prod.fst hS.1))


end StarterTwoLayer
