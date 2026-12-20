import Mathlib
import ResearchSupport.Defs

private theorem cmpPowSplit (s : Finset ℕ) (i : ℕ) (hi : i ∉ s)
    (f : Finset ℕ → ℚ) :
    (∑ A ∈ (insert i s).powerset, f A) =
      ∑ A ∈ s.powerset, (f A + f (insert i A)) := by
  classical
  have hd : Disjoint s.powerset (s.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro A hA hAi
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hAi
    exact hi ((Finset.mem_powerset.mp hA) (Finset.mem_insert_self _ _))
  have hinj : Set.InjOn (insert i : Finset ℕ → Finset ℕ) ↑s.powerset := by
    intro A hA B hB heq
    have ha : i ∉ A := fun h => hi (Finset.mem_powerset.mp hA h)
    have hb : i ∉ B := fun h => hi (Finset.mem_powerset.mp hB h)
    have h := congrArg (fun C : Finset ℕ => C.erase i) heq
    simpa only [Finset.erase_insert ha, Finset.erase_insert hb] using h
  rw [Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image hinj,
    ← Finset.sum_add_distrib]

open scoped Classical in
private noncomputable def cmpJ (I : Finset ℕ) (w : Finset ℕ → ℚ) (S : Finset ℕ) : ℚ :=
  ∑ A ∈ I.powerset, if S ⊆ A then w A else 0

private def cmpFront (F : Finset ℕ → Prop) (B : Finset ℕ) : Prop :=
  ¬ F B ∧ ∃ m ∈ B, (∀ j ∈ B, j ≤ m) ∧ F (B.erase m)

open scoped Classical in
private noncomputable def cmpCost (I : Finset ℕ) (F : Finset ℕ → Prop)
    (p q : Finset ℕ → ℚ) (M : ℚ) (S : Finset ℕ) : ℚ :=
  (if F S then M * (2 : ℚ)^S.card * |cmpJ I p S - cmpJ I q S| else 0) +
  (if cmpFront F S then M * (2 : ℚ)^S.card * (cmpJ I p S + cmpJ I q S) else 0)

private theorem cmpJ0 (s : Finset ℕ) (i : ℕ) (hi : i ∉ s)
    (w : Finset ℕ → ℚ) (S : Finset ℕ) (hS : S ⊆ s) :
    cmpJ (insert i s) w S = cmpJ s (fun A => w A + w (insert i A)) S := by
  classical
  unfold cmpJ
  rw [cmpPowSplit s i hi]
  apply Finset.sum_congr rfl
  intro A _
  have hs0 : i ∉ S := fun h => hi (hS h)
  have he : S ⊆ insert i A ↔ S ⊆ A := by
    constructor
    · intro h x hx
      rcases Finset.mem_insert.mp (h hx) with heq | ha
      · subst x
        exact False.elim (hs0 hx)
      · exact ha
    · exact fun h => h.trans (Finset.subset_insert i A)
  rw [if_congr he rfl rfl]
  by_cases h : S ⊆ A <;> simp [h]

private theorem cmpJ1 (s : Finset ℕ) (i : ℕ) (hi : i ∉ s)
    (w : Finset ℕ → ℚ) (S : Finset ℕ) (hS : S ⊆ s) :
    cmpJ (insert i s) w (insert i S) = cmpJ s (fun A => w (insert i A)) S := by
  classical
  unfold cmpJ
  rw [cmpPowSplit s i hi]
  apply Finset.sum_congr rfl
  intro A hA
  have hs0 : i ∉ S := fun h => hi (hS h)
  have ha0 : i ∉ A := fun h => hi (Finset.mem_powerset.mp hA h)
  have hn : ¬ insert i S ⊆ A := fun h => ha0 (h (Finset.mem_insert_self _ _))
  have he : insert i S ⊆ insert i A ↔ S ⊆ A := by
    constructor
    · intro h x hx
      rcases Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hx)) with heq | ha
      · subst x
        exact False.elim (hs0 hx)
      · exact ha
    · intro h
      exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _, h.trans (Finset.subset_insert i A)⟩
  rw [ite_eq_right hn, if_congr he rfl rfl, zero_add]

private theorem cmpFrontInsert (F : Finset ℕ → Prop) (i : ℕ) (S : Finset ℕ)
    (hsmall : ∀ x ∈ S, i < x) (hFi : F {i}) :
    cmpFront F (insert i S) ↔ cmpFront (fun B => F (insert i B)) S := by
  classical
  have hnoti : i ∉ S := fun h => (not_lt_of_ge (le_refl i)) (hsmall i h)
  have he (m : ℕ) (hm : m ∈ S) : (insert i S).erase m = insert i (S.erase m) := by
    have hne : i ≠ m := ne_of_lt (hsmall m hm)
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxm, hxi | hxS⟩
      · exact Or.inl hxi
      · exact Or.inr ⟨hxm, hxS⟩
    · rintro (hxi | ⟨hxm,hxS⟩)
      · subst x
        exact ⟨hne, Or.inl rfl⟩
      · exact ⟨hxm, Or.inr hxS⟩
  constructor
  · rintro ⟨hn, m, hm, hmax, herase⟩
    have hmS : m ∈ S := by
      rcases Finset.mem_insert.mp hm with rfl | hmS
      · by_contra h
        have hS0 : S = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro j hj
          exact (not_lt_of_ge (hmax j (Finset.mem_insert_of_mem hj))) (hsmall j hj)
        exact hn (by simpa [hS0] using hFi)
      · exact hmS
    refine ⟨hn,m,hmS,?_ ,?_⟩
    · intro j hj
      exact hmax j (Finset.mem_insert_of_mem hj)
    · change F (insert i (S.erase m))
      rwa [← he m hmS]
  · rintro ⟨hn,m,hm,hmax,herase⟩
    refine ⟨hn,m,Finset.mem_insert_of_mem hm,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hsmall m hm).le
      · exact hmax j hj
    · rwa [he m hm]

private theorem cmpJNonneg (I : Finset ℕ) (w : Finset ℕ → ℚ)
    (hw : ∀ A ∈ I.powerset, 0 ≤ w A) (S : Finset ℕ) :
    0 ≤ cmpJ I w S := by
  classical
  unfold cmpJ
  apply Finset.sum_nonneg
  intro A hA
  split_ifs
  · exact hw A hA
  · exact le_refl 0

private theorem cmpCostNonneg (I : Finset ℕ) (F : Finset ℕ → Prop)
    (p q : Finset ℕ → ℚ) (M : ℚ) (hM : 0 ≤ M)
    (hp : ∀ A ∈ I.powerset, 0 ≤ p A) (hq : ∀ A ∈ I.powerset, 0 ≤ q A)
    (S : Finset ℕ) : 0 ≤ cmpCost I F p q M S := by
  classical
  unfold cmpCost
  apply add_nonneg
  · split_ifs
    · positivity
    · exact le_refl 0
  · split_ifs
    · exact mul_nonneg (mul_nonneg hM (by positivity))
        (add_nonneg (cmpJNonneg I p hp S) (cmpJNonneg I q hq S))
    · exact le_refl 0

private def cmpProp (I : Finset ℕ) : Prop :=
  ∀ (F : Finset ℕ → Prop) (p q f : Finset ℕ → ℚ) (M : ℚ),
    F ∅ → (∀ S, F S → ∀ T ⊆ S, F T) →
    (∀ A ∈ I.powerset, 0 ≤ p A) → (∀ A ∈ I.powerset, 0 ≤ q A) →
    0 ≤ M → (∀ A ∈ I.powerset, |f A| ≤ M) →
    |∑ A ∈ I.powerset, (p A - q A) * f A| ≤
      ∑ S ∈ I.powerset, cmpCost I F p q M S

private theorem cmpBase : cmpProp ∅ := by
  classical
  intro F p q f M hF hd hp hq hM hf
  have hf0 := hf ∅ (Finset.mem_powerset.mpr (by simp))
  simp only [Finset.powerset_empty, Finset.sum_singleton, cmpCost, hF, ite_true,
    cmpJ, Finset.empty_subset, Finset.card_empty, pow_zero, mul_one, cmpFront, not_true_eq_false,
    false_and, ite_false, add_zero, abs_mul]
  exact mul_le_mul_of_nonneg_left hf0 (abs_nonneg _) |>.trans_eq (mul_comm _ _)

private theorem cmpStep (s : Finset ℕ) (i : ℕ) (hi : i ∉ s)
    (hsmall : ∀ x ∈ s, i < x) (ih : cmpProp s) : cmpProp (insert i s) := by
  classical
  intro F p q f M hF hd hp hq hM hf
  let p0 := fun A => p A + p (insert i A)
  let q0 := fun A => q A + q (insert i A)
  let p1 := fun A => p (insert i A)
  let q1 := fun A => q (insert i A)
  let g := fun A => f (insert i A) - f A
  have hA0 (A : Finset ℕ) (hA : A ∈ s.powerset) : A ∈ (insert i s).powerset :=
    Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hA).trans (Finset.subset_insert i s))
  have hA1 (A : Finset ℕ) (hA : A ∈ s.powerset) : insert i A ∈ (insert i s).powerset :=
    Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_insert_self _ _, (Finset.mem_powerset.mp hA).trans (Finset.subset_insert i s)⟩)
  have hp0 : ∀ A ∈ s.powerset, 0 ≤ p0 A := by
    intro A hA
    exact add_nonneg (hp A (hA0 A hA)) (hp (insert i A) (hA1 A hA))
  have hq0 : ∀ A ∈ s.powerset, 0 ≤ q0 A := by
    intro A hA
    exact add_nonneg (hq A (hA0 A hA)) (hq (insert i A) (hA1 A hA))
  have hp1 : ∀ A ∈ s.powerset, 0 ≤ p1 A := fun A hA =>
    hp (insert i A) (hA1 A hA)
  have hq1 : ∀ A ∈ s.powerset, 0 ≤ q1 A := fun A hA =>
    hq (insert i A) (hA1 A hA)
  have hf0 : ∀ A ∈ s.powerset, |f A| ≤ M := fun A hA => hf A (hA0 A hA)
  have hf1 : ∀ A ∈ s.powerset, |g A| ≤ 2*M := by
    intro A hA
    change |f (insert i A) - f A| ≤ 2*M
    have h := (abs_sub (f (insert i A)) (f A)).trans
      (add_le_add (hf (insert i A) (hA1 A hA)) (hf A (hA0 A hA)))
    linarith
  have hsplit :
      (∑ A ∈ (insert i s).powerset, (p A - q A) * f A) =
        (∑ A ∈ s.powerset, (p0 A - q0 A) * f A) +
          ∑ A ∈ s.powerset, (p1 A - q1 A) * g A := by
    rw [cmpPowSplit s i hi, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    dsimp [p0,q0,p1,q1,g]
    ring
  have hE0 : |∑ A ∈ s.powerset, (p0 A - q0 A) * f A| ≤
      ∑ S ∈ s.powerset, cmpCost (insert i s) F p q M S := by
    calc
      _ ≤ ∑ S ∈ s.powerset, cmpCost s F p0 q0 M S :=
        ih F p0 q0 f M hF hd hp0 hq0 hM hf0
      _ = _ := by
        apply Finset.sum_congr rfl
        intro S hS
        have hs := Finset.mem_powerset.mp hS
        simp only [cmpCost, cmpJ0 s i hi p S hs, cmpJ0 s i hi q S hs, p0,q0]
  have hE1 : |∑ A ∈ s.powerset, (p1 A - q1 A) * g A| ≤
      ∑ S ∈ s.powerset, cmpCost (insert i s) F p q M (insert i S) := by
    by_cases hFi : F {i}
    · let F1 := fun S => F (insert i S)
      have hF1 : F1 ∅ := by simpa [F1] using hFi
      have hd1 : ∀ S, F1 S → ∀ T ⊆ S, F1 T := by
        intro S hS T hTS
        exact hd (insert i S) hS (insert i T)
          (Finset.insert_subset_iff.mpr
            ⟨Finset.mem_insert_self _ _, hTS.trans (Finset.subset_insert i S)⟩)
      calc
        _ ≤ ∑ S ∈ s.powerset, cmpCost s F1 p1 q1 (2*M) S :=
          ih F1 p1 q1 g (2*M) hF1 hd1 hp1 hq1 (by positivity) hf1
        _ = _ := by
          apply Finset.sum_congr rfl
          intro S hS
          have hs := Finset.mem_powerset.mp hS
          have hnoti : i ∉ S := fun h => hi (hs h)
          have hfront := cmpFrontInsert F i S (fun x hx => hsmall x (hs hx)) hFi
          simp only [cmpCost,F1,cmpJ1 s i hi p S hs,cmpJ1 s i hi q S hs,
            hfront,Finset.card_insert_of_notMem hnoti,pow_succ,p1,q1]
          split_ifs <;> ring
    · have hfront : cmpFront F {i} := by
        refine ⟨hFi,i,Finset.mem_singleton_self i,?_,?_⟩
        · intro j hj
          exact (Finset.mem_singleton.mp hj).le
        · simpa using hF
      calc
        |∑ A ∈ s.powerset, (p1 A - q1 A) * g A| ≤
            ∑ A ∈ s.powerset, |(p1 A - q1 A) * g A| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ A ∈ s.powerset, (2*M)*(p1 A + q1 A) := by
          apply Finset.sum_le_sum
          intro A hA
          rw [abs_mul]
          have hh : |p1 A - q1 A| ≤ p1 A + q1 A := by
            simpa only [abs_of_nonneg (hp1 A hA),abs_of_nonneg (hq1 A hA)] using
              abs_sub (p1 A) (q1 A)
          calc
            _ ≤ (p1 A + q1 A)*(2*M) :=
              mul_le_mul hh (hf1 A hA) (abs_nonneg _)
                (add_nonneg (hp1 A hA) (hq1 A hA))
            _ = _ := mul_comm _ _
        _ = (2*M)*(cmpJ (insert i s) p {i} + cmpJ (insert i s) q {i}) := by
          have hjp := cmpJ1 s i hi p ∅ (Finset.empty_subset s)
          have hjq := cmpJ1 s i hi q ∅ (Finset.empty_subset s)
          simp only [Finset.insert_empty] at hjp hjq
          rw [hjp,hjq]
          simp only [cmpJ,Finset.empty_subset,ite_true,← Finset.sum_add_distrib,
            Finset.mul_sum,p1,q1]
        _ = cmpCost (insert i s) F p q M (insert i ∅) := by
          change (2*M)*(cmpJ (insert i s) p {i} + cmpJ (insert i s) q {i}) =
            cmpCost (insert i s) F p q M {i}
          unfold cmpCost
          rw [ite_eq_right hFi, ite_eq_left hfront]
          simp only [zero_add, Finset.card_singleton, pow_one]
          ring
        _ ≤ ∑ S ∈ s.powerset, cmpCost (insert i s) F p q M (insert i S) := by
          exact Finset.single_le_sum
            (f := fun S : Finset ℕ => cmpCost (insert i s) F p q M (insert i S))
            (fun S _ => cmpCostNonneg _ _ _ _ _ hM hp hq _)
            (show (∅ : Finset ℕ) ∈ s.powerset from by simp)
  rw [hsplit]
  calc
    _ ≤ |∑ A ∈ s.powerset, (p0 A - q0 A) * f A| +
        |∑ A ∈ s.powerset, (p1 A - q1 A) * g A| := abs_add_le _ _
    _ ≤ (∑ S ∈ s.powerset, cmpCost (insert i s) F p q M S) +
        ∑ S ∈ s.powerset, cmpCost (insert i s) F p q M (insert i S) := by
      exact add_le_add hE0 hE1
    _ = _ := by rw [cmpPowSplit s i hi,Finset.sum_add_distrib]

private theorem cmpAll (I : Finset ℕ) : cmpProp I := by
  classical
  refine Finset.strongInductionOn I ?_
  intro I ih
  by_cases hI : I.Nonempty
  · let i := I.min' hI
    have hiI : i ∈ I := Finset.min'_mem _ _
    have hmin : ∀ x ∈ I.erase i, i < x := by
      intro x hx
      have h := Finset.mem_erase.mp hx
      exact lt_of_le_of_ne (Finset.min'_le I x h.2) h.1.symm
    have hs := ih (I.erase i) (Finset.erase_ssubset hiI)
    rw [← Finset.insert_erase hiI]
    exact cmpStep (I.erase i) i (Finset.notMem_erase _ _) hmin hs
  · have h := Finset.not_nonempty_iff_eq_empty.mp hI
    rw [h]
    exact cmpBase

theorem Conjectures.Goldbach.Hpz51mCompare : by
  classical
  exact
    ∀ (I : Finset ℕ) (F : Finset (Finset ℕ)) (p q : Finset ℕ → ℚ)
        (E : Finset (Finset ℕ)),
      ∅ ∈ F → (∀ S ∈ F, ∀ T ⊆ S, T ∈ F) →
      (∀ A ∈ I.powerset, 0 ≤ p A ∧ 0 ≤ q A) →
      (∑ A ∈ I.powerset, p A) = 1 → (∑ A ∈ I.powerset, q A) = 1 →
      let J := fun (w : Finset ℕ → ℚ) (S : Finset ℕ) =>
        ∑ A ∈ I.powerset.filter (fun A => S ⊆ A), w A
      let H := I.powerset.filter (fun B => B ∉ F ∧ ∃ m ∈ B, (∀ j ∈ B, j ≤ m) ∧ B.erase m ∈ F)
      |∑ A ∈ I.powerset.filter (fun A => A ∈ E), (p A - q A)| ≤
        (∑ S ∈ I.powerset.filter (fun S => S ∈ F ∧ S.Nonempty),
          (2:ℚ)^(S.card-1) * |J p S - J q S|) +
        ∑ B ∈ H, (2:ℚ)^(B.card-1) * (J p B + J q B) := by
  classical
  intro I F p q E hempty hd hnon hpMass hqMass
  let J := fun (w : Finset ℕ → ℚ) (S : Finset ℕ) =>
    ∑ A ∈ I.powerset.filter (fun A => S ⊆ A), w A
  let H := I.powerset.filter (fun B => B ∉ F ∧ ∃ m ∈ B, (∀ j ∈ B, j ≤ m) ∧ B.erase m ∈ F)
  let Fp := fun S : Finset ℕ => S ∈ F
  let f := fun A : Finset ℕ => (if A ∈ E then (1:ℚ) else 0) - 1/2
  change |∑ A ∈ I.powerset.filter (fun A => A ∈ E), (p A - q A)| ≤
    (∑ S ∈ I.powerset.filter (fun S => S ∈ F ∧ S.Nonempty),
      (2:ℚ)^(S.card-1) * |J p S - J q S|) +
    ∑ B ∈ H, (2:ℚ)^(B.card-1) * (J p B + J q B)
  have hf : ∀ A ∈ I.powerset, |f A| ≤ (1/2:ℚ) := by
    intro A _
    by_cases h : A ∈ E <;> norm_num [f,h]
  have hgen := cmpAll I Fp p q f (1/2) hempty hd
    (fun A hA => (hnon A hA).1) (fun A hA => (hnon A hA).2) (by norm_num) hf
  have hmass : (∑ A ∈ I.powerset, (p A - q A)) = 0 := by
    rw [Finset.sum_sub_distrib, hpMass, hqMass]
    norm_num
  have heq : (∑ A ∈ I.powerset, (p A - q A) * f A) =
      ∑ A ∈ I.powerset.filter (fun A => A ∈ E), (p A - q A) := by
    rw [Finset.sum_filter]
    calc
      _ = ∑ A ∈ I.powerset, ((if A ∈ E then p A - q A else 0) -
          (p A - q A)*(1/2:ℚ)) := by
        apply Finset.sum_congr rfl
        intro A _
        by_cases h : A ∈ E <;> simp [f,h] <;> ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.sum_mul,hmass]
        ring
  have hj (w : Finset ℕ → ℚ) (S : Finset ℕ) : cmpJ I w S = J w S := by
    unfold cmpJ J
    rw [Finset.sum_filter]
  have hscale (S : Finset ℕ) (hS : S.Nonempty) :
      (1/2:ℚ)*(2:ℚ)^S.card = (2:ℚ)^(S.card-1) := by
    have hc : S.card = (S.card-1)+1 := by
      have hpos := Finset.card_pos.mpr hS
      omega
    calc
      _ = (1/2:ℚ)*(2:ℚ)^((S.card-1)+1) := congrArg (fun n : ℕ => (1/2:ℚ)*(2:ℚ)^n) hc
      _ = _ := by rw [pow_succ]; ring
  have hHeq : H = I.powerset.filter (cmpFront Fp) := by
    ext B
    simp [H,cmpFront,Fp]
  have hcost :
      (∑ S ∈ I.powerset, cmpCost I Fp p q (1/2) S) =
        (∑ S ∈ I.powerset.filter (fun S => S∈F ∧ S.Nonempty),
          (2:ℚ)^(S.card-1) * |J p S - J q S|) +
        ∑ B ∈ H, (2:ℚ)^(B.card-1) * (J p B + J q B) := by
    rw [hHeq, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    by_cases hne : S.Nonempty
    · have hs' : (2:ℚ)⁻¹ * (2:ℚ)^S.card = (2:ℚ)^(S.card-1) := by
        simpa using hscale S hne
      by_cases hSF : S ∈ F <;> by_cases hfr : cmpFront Fp S <;>
        simp [cmpCost,Fp,hSF,hfr,hne,hs',hj]
    · have hs0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst S
      simp [cmpCost,Fp,hempty,cmpJ,hpMass,hqMass,cmpFront]
  rw [heq,hcost] at hgen
  exact hgen
