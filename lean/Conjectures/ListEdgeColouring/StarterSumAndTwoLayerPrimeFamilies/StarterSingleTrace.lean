import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterBaseSign
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.PrimeCyclicWeight
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterConsequence
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.DeletedGraphRegular

open scoped Classical BigOperators
open Finset StarterResearch

namespace StarterSingle

variable {p : ℕ} [Fact p.Prime]

theorem complete_regular (p : ℕ) [Fact p.Prime] :
    LecCross.Reg (Subtype.val : Edge p → Sym2 (Vertex p)) univ p := by
  intro e he
  refine ⟨parallel_single univ he,?_⟩
  intro v _
  rw [star_complete v]
  simp [Vertex,ZMod.card]


noncomputable def matchShift (t : ZMod p) : Equiv.Perm (Finset (Edge p)) :=
  (edgeTranslate t).finsetCongr

noncomputable def familyShift (t : ZMod p) : Equiv.Perm (Finset (Finset (Edge p))) :=
  (matchShift t).finsetCongr

theorem familyShift_zero (T : Finset (Finset (Edge p))) :
    familyShift (0 : ZMod p) T = T := by
  have hh : (matchShift (0:ZMod p)).toEmbedding = Function.Embedding.refl _ := by
    ext M : 1
    exact translate_zero M
  change T.map (matchShift (0:ZMod p)).toEmbedding = T
  rw [hh,Finset.map_refl]

theorem familyShift_add (t u : ZMod p) (T : Finset (Finset (Edge p))) :
    familyShift (t+u) T = familyShift t (familyShift u T) := by
  change T.map (matchShift (t+u)).toEmbedding =
    (T.map (matchShift u).toEmbedding).map (matchShift t).toEmbedding
  rw [Finset.map_map]
  congr 1
  ext M : 1
  exact (translate_add t u M).symm

theorem familyShift_facts (t : ZMod p) {T : Finset (Finset (Edge p))} (hT : T∈F p) :
    familyShift t T ∈ F p := by
  classical
  obtain ⟨hc,hu,hm,hd⟩ := LecCross.facts_iff.mp hT
  refine LecCross.facts_iff.mpr ⟨(card_map _).trans hc,?_,?_,?_⟩
  · ext e
    simp only [Finset.mem_biUnion,id_eq,mem_univ,iff_true]
    obtain ⟨e',rfl⟩ := (edgeTranslate t).surjective e
    have he := hu.symm ▸ (mem_univ e')
    simp only [Finset.mem_biUnion,id_eq] at he
    obtain ⟨M,hM,he⟩ := he
    exact ⟨translate t M, mem_map.mpr ⟨M,hM,rfl⟩,mem_map.mpr ⟨e',he,rfl⟩⟩
  · intro N hN
    obtain ⟨M,hM,rfl⟩ := mem_map.mp hN
    exact (perfect_iff_pm _).mp (translate_perfect t ((perfect_iff_pm _).mpr (hm M hM)))
  · intro N hN P hP hNP
    obtain ⟨M,hM,rfl⟩ := mem_map.mp hN
    obtain ⟨Q,hQ,rfl⟩ := mem_map.mp hP
    exact (Finset.disjoint_map _).mpr (hd M hM Q hQ (fun h => hNP (by rw [h])))

noncomputable instance singleFamilyAction (p : ℕ) [Fact p.Prime] : AddAction (ZMod p) (F p) :=
  @AddAction.mk _ _ _
    (@AddSemigroupAction.mk _ _ _ ⟨fun t T => ⟨familyShift t T.val, familyShift_facts t T.prop⟩⟩
      (fun t u T => Subtype.ext (familyShift_add t u T.val)))
    (fun T => Subtype.ext (familyShift_zero T.val))

theorem familyShift_preserves_sign (hp : Odd p) (t : ZMod p) {T : Finset (Finset (Edge p))}
    (hT : T∈F p) :
    LecCross.factorizationSign (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p)
      (familyShift t T) =
    LecCross.factorizationSign (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) T := by
  let g : Edge p → Sym2 (Vertex p) := Subtype.val
  have hAct : univ.map (singleOrder p) = LecCross.Act g univ := by
    rw [singleOrder_map,complete_active]
  have hl : LecCross.Loop g := fun e => e.prop
  have hR : LecCross.Reg g univ ((p+1)-1) := by simpa only [Nat.add_sub_cancel] using complete_regular p
  have hEven : Even (p+1) := by obtain ⟨m,hm⟩ := hp; exact ⟨m+1,by omega⟩
  have hMove := LecCross.fs_move hl hAct (rankRotate t) hT
  have hFactor := LecCross.complete_factor hl hAct hR hEven (rankRotate t)
  rw [Nat.add_sub_cancel] at hFactor
  rw [hFactor,one_mul] at hMove
  rw [← hMove]
  unfold LecCross.factorizationSign
  change (∏ M ∈ T.map (matchShift t).toEmbedding, _) = _
  rw [prod_map]
  refine Finset.prod_congr rfl fun M _ => ?_
  exact rotate_MS t M

theorem single_action_fixed_iff (T : F p) : (1 : ZMod p) +ᵥ T = T ↔ fixed T.val := by
  constructor
  · intro h a
    have hA : a +ᵥ T = T := by
      by_cases ha : a=0
      · simp [ha]
      · exact (StarterBurnside.prime_fixed_iff ha T).mpr h
    exact congrArg Subtype.val hA
  · intro h
    exact Subtype.ext (h 1)

theorem single_mod_eq_trace (hp : Odd p) :
    (LecCross.PF (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) univ p : ZMod p) =
    ((-1 : ℤ)^((p-1)/2)*signedStarterCount p : ZMod p) := by
  let w : F p → ZMod p := fun T => (LecCross.factorizationSign
      (Subtype.val : Edge p→Sym2 (Vertex p)) (singleOrder p) T.val : ZMod p)
  have hW (t : ZMod p) (T : F p) : w (t +ᵥ T) = w T := by
    exact congrArg (fun x : ℤ => (x : ZMod p)) (familyShift_preserves_sign hp t T.prop)
  have h := StarterBurnside.prime_cyclic_mod w hW
  change (∑ T : F p, (LecCross.factorizationSign
    (Subtype.val : Edge p → Sym2 (Vertex p)) (singleOrder p) T.val : ZMod p)) = _ at h
  rw [Finset.sum_coe_sort (F p) (fun T => (LecCross.factorizationSign
    (Subtype.val : Edge p → Sym2 (Vertex p)) (singleOrder p) T : ZMod p)),← Int.cast_sum] at h
  rw [LecCross.PF,h,StarterBurnside.fixedWeight]
  simp only [single_action_fixed_iff,w]
  rw [Finset.sum_coe_sort (F p) (fun T => if fixed T then (LecCross.factorizationSign
    (Subtype.val : Edge p → Sym2 (Vertex p)) (singleOrder p) T : ZMod p) else 0),
    ← Finset.sum_filter,← Int.cast_sum,single_fixed_trace hp]
  push_cast
  norm_num


end StarterSingle
