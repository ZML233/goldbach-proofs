import Conjectures.BookProblems.BookProblem499.Base
noncomputable section
open Set Filter Topology Function MeasureTheory
namespace Local499

open Cardinal hiding univ

private lemma countableSetsBound : #CSet ≤ 𝔠 := by
  let decode : Option (ℕ → O) → CSet
    | none => ⟨∅, countable_empty⟩
    | some f => ⟨range f, countable_range f⟩
  have onto : Surjective decode := by
    rintro ⟨s, hs⟩
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨none, rfl⟩
    obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
    exact ⟨some f, rfl⟩
  refine (mk_le_of_surjective onto).trans ?_
  rw [mk_option, mk_arrow, lift_id, lift_id, mk_nat, mkO,
    power_aleph0_of_le_continuum _ aleph_one_le_continuum,
    show (𝔠 : Cardinal.{0}) + 1 = 𝔠 by simpa using (continuum_add_nat.{0} 1)]
  exact (ofNat_lt_aleph0 (n := 2)).le.trans aleph0_lt_aleph_one.le

private abbrev Entry := ℕ × CSet × CSet × CSet × CSet

private lemma schedule (h : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ f : O → Entry, ∀ e : Entry, ∀ b : O, ∃ x > b, f x = e := by
  have prodBound {α β : Type} (ha : #α ≤ 𝔠) (hb : #β ≤ 𝔠) : #(α × β) ≤ 𝔠 := by
    rw [mk_prod, lift_id, lift_id, ← continuum_mul_self]
    exact mul_le_mul' ha hb
  have bound : #(Entry × O) ≤ #O := by
    rw [mkO, ← h]
    refine prodBound ?_ (mkO.le.trans aleph_one_le_continuum)
    have c := countableSetsBound
    exact prodBound (mk_nat.le.trans aleph0_le_continuum)
      (prodBound c (prodBound c (prodBound c c)))
  obtain ⟨j⟩ := (le_def _ _).mp bound
  let empty : CSet := ⟨∅, countable_empty⟩
  let : Nonempty (Entry × O) := ⟨(⟨0, empty, empty, empty, empty⟩, ⊥)⟩
  refine ⟨fun x => (invFun j x).1, fun e b => ?_⟩
  let k : O → O := fun y => j (e, y)
  have hk : Injective k := fun _ _ he => congrArg Prod.snd (j.injective he)
  have hex : ∃ y, b < k y := by
    by_contra! hn
    exact not_countable_univ (((O.countable_Iic b).preimage hk).mono fun y _ => hn y)
  obtain ⟨y, hy⟩ := hex
  exact ⟨k y, hy, congrArg Prod.fst (leftInverse_invFun j.injective (e, y))⟩

private lemma denseTail (A : Set O) (hA : ¬ A.Countable) (b : O) :
    ∃ D : Set O, D.Countable ∧ D ⊆ A \ Iic b ∧ ¬ (closure (tag '' D)).Countable := by
  obtain ⟨t, ht, hsub, hd⟩ :=
    TopologicalSpace.exists_countable_dense_subset (tag '' (A \ Iic b))
  have eq : tag '' (tag ⁻¹' t) = t :=
    image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))
  refine ⟨tag ⁻¹' t, ht.preimage tag.injective, ?_, ?_⟩
  · exact (preimage_mono hsub).trans (tag.injective.preimage_image _).subset
  · rw [eq]
    intro hc
    have htail := (hc.mono hd).preimage tag.injective
    rw [tag.injective.preimage_image] at htail
    exact hA (htail.of_sdiff (O.countable_Iic b))

private lemma countableWitness (p : O → Sample)
    (test : ∀ D : Set O, D.Countable → ¬ (closure (tag '' D)).Countable →
      ∃ i, ¬ Null (p i) D)
    (A : Set O) (hA : ¬ A.Countable) :
    ∃ B ⊆ A, B.Countable ∧ ¬ Small p B := by
  choose D hc hsub hd using denseTail A hA
  choose i hi using fun b => test (D b) (hc b) (hd b)
  have step (b : O) : ∃ c : O, b < c ∧ i b < c ∧ D b ⊆ Iio c := by
    obtain ⟨a, ha⟩ := O.bddAbove_of_countable (hc b)
    obtain ⟨c, h⟩ := exists_gt (max (max b (i b)) a)
    obtain ⟨hbi, hac⟩ := max_lt_iff.mp h
    exact ⟨c, (max_lt_iff.mp hbi).1, (max_lt_iff.mp hbi).2,
      fun x hx => (ha hx).trans_lt hac⟩
  choose advance hn hin hDn using step
  let b : ℕ → O := fun n => advance^[n] ⊥
  let δ := ⨆ n, b n
  have bound (n : ℕ) : advance (b n) ≤ δ := by
    have h := le_ciSup (O.bddAbove_of_countable (countable_range b)) (n + 1)
    exact (iterate_succ_apply' advance n ⊥) ▸ h
  refine ⟨⋃ n, D (b n), iUnion_subset fun n => (hsub (b n)).trans sdiff_subset,
    countable_iUnion fun n => hc (b n), ?_⟩
  intro hs
  obtain ⟨a, ha, hnull⟩ := hs δ ((hn (b 0)).trans_le (bound 0))
  obtain ⟨n, han⟩ := exists_lt_of_lt_ciSup ha
  apply hi (b n)
  refine (hnull _ ((hin (b n)).trans_le (bound n))).mono ?_
  intro x hx
  have hbx : b n < x := lt_of_not_ge (hsub (b n) hx).2
  have hxc : x < advance (b n) := hDn (b n) hx
  exact ⟨⟨mem_iUnion.mpr ⟨n, hx⟩, hxc.trans_le (bound n)⟩, not_le.mpr (han.trans hbx)⟩

theorem richPlan (h : (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1) : ∃ g : Plan, Rich g := by
  obtain ⟨f, hf⟩ := schedule h
  choose q _hs hq using choose_sample
  let g : Plan := {
    p := fun x => q (f x).2.2.2.2.val
    level := fun x => (f x).1
    left := fun x => (f x).2.1.val
    right := fun x => (f x).2.2.1.val
    cover := fun x => (f x).2.2.2.1.val
  }
  let empty : CSet := ⟨∅, countable_empty⟩
  refine ⟨g, countableWitness g.p ?_, ?_, ?_, ?_⟩
  · intro D hc hd
    obtain ⟨i, _, hi⟩ := hf (0, empty, empty, empty, ⟨D, hc⟩) ⊥
    refine ⟨i, ?_⟩
    change ¬ Null (q (f i).2.2.2.2.val) D
    rw [hi]
    exact hq D hd
  · intro A B hA hB n b
    obtain ⟨x, hx, he⟩ := hf (n + 1, ⟨A, hA⟩, ⟨B, hB⟩, empty, empty) b
    exact ⟨x, hx, by simp [g, he]⟩
  · intro A hA b
    obtain ⟨x, hx, he⟩ := hf (0, empty, empty, ⟨A, hA⟩, empty) b
    exact ⟨x, hx, by simp [g, he]⟩
  · intro hc
    obtain ⟨b, hb⟩ := O.bddAbove_of_countable hc
    obtain ⟨x, hx, he⟩ := hf (0, empty, empty, empty, empty) b
    exact hx.not_ge (hb (show g.level x = 0 from congrArg Prod.fst he))

end Local499

