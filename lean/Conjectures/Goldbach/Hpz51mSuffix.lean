import Mathlib

theorem Conjectures.Goldbach.Hpz51mSuffix : (by
  classical
  exact
    ∀ (B U : Finset ℕ) (f : Finset ℕ → ℚ), Disjoint B U →
      let D := fun S V : Finset ℕ =>
        ∑ T ∈ S.powerset, (-1:ℚ)^(S.card-T.card) * f (T ∪ V)
      (∑ W ∈ U.powerset, D (B ∪ W) ∅) = D B U) := by
  classical
  intro B U f hBU D
  have hsplit (a : ℕ) (S : Finset ℕ) (g : Finset ℕ → ℚ) (ha : a ∉ S) :
      (∑ T ∈ (insert a S).powerset, g T) =
        (∑ T ∈ S.powerset, g T) + ∑ T ∈ S.powerset, g (insert a T) := by
    have hd : Disjoint S.powerset (S.powerset.image (insert a)) := by
      apply Finset.disjoint_left.mpr
      intro T hT hT'
      obtain ⟨R,hR,he⟩ := Finset.mem_image.mp hT'
      have ha' : a ∈ T := he ▸ Finset.mem_insert_self a R
      exact ha (Finset.mem_powerset.mp hT ha')
    have hinj : Set.InjOn (insert a) (↑S.powerset : Set (Finset ℕ)) := by
      intro T ht R hr he
      have hT : a ∉ T := fun h => ha (Finset.mem_powerset.mp ht h)
      have hR : a ∉ R := fun h => ha (Finset.mem_powerset.mp hr h)
      have he' := congrArg (fun V : Finset ℕ => V.erase a) he
      simpa only [Finset.erase_insert hT, Finset.erase_insert hR] using he'
    rw [Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image hinj]
  have hD (a : ℕ) (S V : Finset ℕ) (ha : a ∉ S) :
      D (insert a S) V = D S (insert a V) - D S V := by
    dsimp only [D]
    rw [hsplit a S _ ha]
    have hneg : (∑ T ∈ S.powerset, (-1:ℚ)^((insert a S).card-T.card)*f (T ∪ V)) =
        -(∑ T ∈ S.powerset, (-1:ℚ)^(S.card-T.card)*f (T ∪ V)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hle := Finset.card_le_card (Finset.mem_powerset.mp hT)
      have he : (insert a S).card - T.card = (S.card-T.card)+1 := by
        rw [Finset.card_insert_of_notMem ha]
        omega
      rw [he,pow_succ]
      ring
    have hpos : (∑ T ∈ S.powerset,
        (-1:ℚ)^((insert a S).card-(insert a T).card)*f (insert a T ∪ V)) =
        ∑ T ∈ S.powerset, (-1:ℚ)^(S.card-T.card)*f (T ∪ insert a V) := by
      refine Finset.sum_congr rfl fun T hT => ?_
      have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
      rw [Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem haT,
        Nat.add_sub_add_right,Finset.insert_union,Finset.union_insert]
    rw [hneg,hpos]
    ring
  have hmain (U V : Finset ℕ) (hBU : Disjoint B U) :
      (∑ W ∈ U.powerset, D (B ∪ W) V) = D B (U ∪ V) := by
    induction U using Finset.induction_on generalizing V with
    | empty => simp
    | @insert a S ha ih =>
        have haB : a ∉ B := fun h => Finset.disjoint_left.mp hBU h (Finset.mem_insert_self a S)
        have hBS : Disjoint B S := Finset.disjoint_left.mpr fun _ hB hS =>
          Finset.disjoint_left.mp hBU hB (Finset.mem_insert_of_mem hS)
        rw [hsplit a S _ ha, ← Finset.sum_add_distrib]
        calc
          _ = ∑ W ∈ S.powerset, D (B ∪ W) (insert a V) := by
            refine Finset.sum_congr rfl fun W hW => ?_
            have haW : a ∉ W := fun h => ha (Finset.mem_powerset.mp hW h)
            have haBW : a ∉ B ∪ W := by simp [haB,haW]
            rw [Finset.union_insert, hD a (B ∪ W) V haBW]
            ring
          _ = D B (S ∪ insert a V) := ih (insert a V) hBS
          _ = _ := by rw [Finset.union_insert, Finset.insert_union]
  simpa only [Finset.union_empty] using hmain U ∅ hBU

