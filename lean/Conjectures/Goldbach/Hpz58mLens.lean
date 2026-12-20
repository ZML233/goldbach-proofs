import Mathlib

theorem Conjectures.Goldbach.Hpz58mLens : (by
  classical
  exact
    ∀ (I A B : Finset ℕ) (w : ℕ → ℕ) (t : ℕ), A ⊆ I → B ⊆ I →
      let W := fun S : Finset ℕ => ∑ i ∈ S, w i
      let err := fun S C : Finset ℕ => W ((S \ C) ∪ (C \ S))
      let D := (A \ B) ∪ (B \ A)
      (I.powerset.filter (fun S => err S A ≤ t ∧ err S B ≤ t)).card =
        ((D.powerset.product (I \ D).powerset).filter (fun p =>
          W p.2 + max (W p.1) (W (D \ p.1)) ≤ t)).card) := by
  classical
  intro I A B w t hA hB W err D
  let flip (S : Finset ℕ) := (S \ A) ∪ (A \ S)
  let encode (S : Finset ℕ) := (flip S ∩ D, flip S \ D)
  let decode (p : Finset ℕ × Finset ℕ) := flip (p.2 ∪ p.1)
  have valid (S : Finset ℕ) (hs : S ⊆ I) :
      (encode S).1 ⊆ D ∧ (encode S).2 ⊆ I \ D := by
    refine ⟨Finset.inter_subset_right, ?_⟩
    intro i hi
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp h).elim
      (fun e => hs (Finset.mem_sdiff.mp e).1) (fun e => hA (Finset.mem_sdiff.mp e).1), hn⟩
  have left (S : Finset ℕ) : decode (encode S) = S := by
    ext i
    simp only [decode, encode, flip, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  -- On disagreement rows the two error sets are complementary.
  have pair (U V : Finset ℕ) (hu : U ⊆ D) (hv : V ⊆ I \ D) :
      decode (U,V) ⊆ I ∧ encode (decode (U,V)) = (U,V) ∧
      max (err (decode (U,V)) A) (err (decode (U,V)) B) =
        W V + max (W U) (W (D \ U)) := by
    have hd : D ⊆ I := Finset.union_subset
      (Finset.sdiff_subset.trans hA) (Finset.sdiff_subset.trans hB)
    have hdis : Disjoint V D := Finset.disjoint_left.mpr fun _ h =>
      (Finset.mem_sdiff.mp (hv h)).2
    have ea : flip (decode (U,V)) = V ∪ U := by
      ext i
      simp only [flip, decode, Finset.mem_union, Finset.mem_sdiff]
      tauto
    have eb : (decode (U,V) \ B) ∪ (B \ decode (U,V)) = V ∪ (D \ U) := by
      ext i
      have h₁ : i ∈ U → i ∈ D := fun h => hu h
      have h₂ : i ∈ V → i ∉ D := fun h => (Finset.mem_sdiff.mp (hv h)).2
      simp only [D, decode, flip, Finset.mem_union, Finset.mem_sdiff] at h₁ h₂ ⊢
      tauto
    refine ⟨Finset.union_subset (Finset.sdiff_subset.trans
      (Finset.union_subset (hv.trans Finset.sdiff_subset) (hu.trans hd)))
      (Finset.sdiff_subset.trans hA), ?_, ?_⟩
    · unfold encode
      rw [ea]
      apply Prod.ext <;> ext i <;>
        have h₁ : i ∈ U → i ∈ D := fun h => hu h
      all_goals
        have h₂ : i ∈ V → i ∉ D := fun h => (Finset.mem_sdiff.mp (hv h)).2
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        tauto
    · change max (W (flip (decode (U,V)))) (W _) = _
      rw [ea, eb, add_max]
      unfold W
      rw [Finset.sum_union (hdis.mono_right hu),
        Finset.sum_union (hdis.mono_right (show D \ U ⊆ D from Finset.sdiff_subset))]
  refine Finset.card_bij' (fun S _ => encode S) (fun p _ => decode p) ?_ ?_ (fun S _ => left S) ?_
  · intro S h
    obtain ⟨hs, h₁, h₂⟩ := Finset.mem_filter.mp h
    obtain ⟨hu,hv⟩ := valid S (Finset.mem_powerset.mp hs)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr hu, Finset.mem_powerset.mpr hv⟩, ?_⟩
    rw [← (pair _ _ hu hv).2.2, Prod.mk.eta, left]
    exact max_le h₁ h₂
  · rintro ⟨U,V⟩ h
    obtain ⟨hp, ht⟩ := Finset.mem_filter.mp h
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    obtain ⟨hs, _, he⟩ := pair U V (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, max_le_iff.mp (he.trans_le ht)⟩
  · rintro ⟨U,V⟩ h
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    exact (pair U V (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv)).2.1
