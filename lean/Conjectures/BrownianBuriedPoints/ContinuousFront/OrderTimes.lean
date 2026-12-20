import Conjectures.BrownianBuriedPoints.ContinuousFront.Prefix

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {ι : Type} [Fintype ι] {n m : ℕ} {t : ℝ}
  {Z : ι → Ω → ℝ} {f g : Ω}

def checked (Z : ι → Ω → ℝ) (f : Ω) (t : ℝ) :=
  Finset.univ.filter fun i => Z i f ≤ t

lemma mem_checked {i : ι} : i ∈ checked Z f t ↔ Z i f ≤ t := by simp [checked]

def arrival (Z : ι → Ω → ℝ) (n : ℕ) (f : Ω) :=
  sInf {t | n < (checked Z f t).card}

lemma seen_max {S : Finset ι} (hs : S.Nonempty) (Z : ι → Ω → ℝ) (f : Ω) :
    ∃ i ∈ S, S ⊆ checked Z f (Z i f) := by
  obtain ⟨i,hi,hm⟩ := S.exists_max_image (fun i => Z i f) hs
  exact ⟨i,hi,fun j hj => mem_checked.mpr (hm j hj)⟩

lemma arrival_exists (hn : n < Fintype.card ι) (Z : ι → Ω → ℝ) (f : Ω) :
    ∃ i, Z i f = arrival Z n f ∧ n < (checked Z f (arrival Z n f)).card ∧
      ∀ t, n < (checked Z f t).card → arrival Z n f ≤ t := by
  let S := Finset.univ.filter fun i => n < (checked Z f (Z i f)).card
  have hne : S.Nonempty := by
    obtain ⟨i,_,hi⟩ := seen_max (S := (Finset.univ : Finset ι))
      (Finset.card_pos.mp (by rw [Finset.card_univ]; omega)) Z f
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn.trans_le (Finset.card_le_card hi)⟩⟩
  obtain ⟨i,hi,hm⟩ := S.exists_min_image (fun i => Z i f) hne
  have hleast : IsLeast {t | n < (checked Z f t).card} (Z i f) := by
    refine ⟨(Finset.mem_filter.mp hi).2,fun t ht => ?_⟩
    change n < (checked Z f t).card at ht
    obtain ⟨j,hj,hj'⟩ := seen_max (S := checked Z f t)
      (Finset.card_pos.mp (Nat.zero_le n |>.trans_lt ht)) Z f
    exact (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ht.trans_le (Finset.card_le_card hj')⟩)).trans (mem_checked.mp hj)
  have he : arrival Z n f = Z i f := hleast.csInf_eq
  rw [he]
  exact ⟨i,rfl,hleast.1,fun _ h => hleast.2 h⟩

lemma arrival_le (hn : n < Fintype.card ι) :
    arrival Z n f ≤ t ↔ n < (checked Z f t).card := by
  obtain ⟨_,_,hc,h⟩ := arrival_exists hn Z f
  exact ⟨fun he => hc.trans_le (Finset.card_le_card fun _ hm =>
    mem_checked.mpr ((mem_checked.mp hm).trans he)),h t⟩

lemma arrival_mono (hnm : n ≤ m) (hm : m < Fintype.card ι) :
    arrival Z n f ≤ arrival Z m f :=
  (arrival_le (hnm.trans_lt hm)).mpr (hnm.trans_lt ((arrival_le hm).mp le_rfl))

lemma arrival_past (hz : ∀ i, Past (Z i) univ) (hn : n < Fintype.card ι) :
    Past (arrival Z n) univ := by
  refine ⟨fun f => ?_,MeasurableSet.univ,fun t ht => ⟨?_,?_⟩⟩
  · obtain ⟨i,hi,_⟩ := arrival_exists hn Z f
    exact ((hz i).1 f).trans_eq hi
  · have he : {f | arrival Z n f ≤ t} =
        ⋃ S : Finset ι, ⋃ (_ : S.card = n+1), ⋂ i ∈ S, {f | Z i f ≤ t} := by
      ext f
      simp only [mem_ofPred_eq,arrival_le hn,mem_iUnion,mem_iInter]
      constructor
      · intro h
        obtain ⟨S,hs,hc⟩ := Finset.le_card_iff_exists_subset_card.mp h
        exact ⟨S,hc,fun _ hi => mem_checked.mp (hs hi)⟩
      rintro ⟨S,hc,hs⟩
      exact Nat.lt_of_succ_le (hc.symm.trans_le (Finset.card_le_card (show S ⊆ checked Z f t from
        fun _ hi => mem_checked.mpr (hs _ hi))))
    rw [he]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ((hz i).2.2 t ht).1
  intro f g he h
  exact ⟨(arrival_le hn).mpr (((arrival_le hn).mp h).trans_le (Finset.card_le_card
    fun i hi => mem_checked.mpr (((hz i).2.2 t ht).2 f g he (mem_checked.mp hi)).1)),Iff.rfl⟩

lemma arrival_strict (hn : n+1 < Fintype.card ι)
    (hd : ∀ i j, Z i f = arrival Z n f → Z j f = arrival Z n f → i = j) :
    arrival Z n f < arrival Z (n+1) f := by
  classical
  by_contra! h
  obtain ⟨i,hi,_,_⟩ := arrival_exists (Nat.lt_of_succ_lt hn) Z f
  let S := checked Z f (arrival Z n f)
  have hi' : i ∈ S := mem_checked.mpr hi.le
  have hs : n < (S.erase i).card := by
    have h' : n+1 < S.card := (arrival_le hn).mp h
    have hc := Finset.card_erase_add_one hi'
    omega
  obtain ⟨j,hj,hj'⟩ := seen_max (S := S.erase i)
    (Finset.card_pos.mp ((Nat.zero_le n).trans_lt hs)) Z f
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hj
  have hge := (arrival_le (Nat.lt_of_succ_lt hn)).mpr (hs.trans_le (Finset.card_le_card hj'))
  exact hne (hd _ _ (le_antisymm (mem_checked.mp hmem) hge) hi)

lemma arrival_same (hz : ∀ i, Past (Z i) univ) (hn : n < Fintype.card ι)
    (he : EqOn (X f) (X g) (Icc 0 (arrival Z n f))) :
    arrival Z n g = arrival Z n f :=
  ((arrival_past hz hn).same he).1

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
