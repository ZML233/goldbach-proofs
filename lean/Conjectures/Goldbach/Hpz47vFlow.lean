import Mathlib
import ResearchSupport.Defs

private theorem dotFlowInc (X Y : Finset ℕ) (x : ℕ) (hx : x ∉ X) :
    (insert x X ∩ Y).card = (X ∩ Y).card + (if x ∈ Y then 1 else 0) := by
  classical
  by_cases hxY : x ∈ Y
  · have heq : insert x X ∩ Y = insert x (X ∩ Y) := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hy⟩
        · exact Or.inl h
        · exact Or.inr ⟨h,hy⟩
      · rintro (h | ⟨h,hy⟩)
        · subst y
          exact ⟨Or.inl rfl, hxY⟩
        · exact ⟨Or.inr h,hy⟩
    have hnot : x ∉ X ∩ Y := fun h => hx (Finset.mem_inter.mp h).1
    simp [heq, Finset.card_insert_of_notMem hnot, hxY]
  · have heq : insert x X ∩ Y = X ∩ Y := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h,hy⟩
        · subst y
          exact False.elim (hxY hy)
        · exact ⟨h,hy⟩
      · rintro ⟨h,hy⟩
        exact ⟨Or.inr h,hy⟩
    simp [heq,hxY]

theorem Conjectures.Goldbach.Hpz47vFlow : by
  classical
  exact
    ∀ (L R : Finset ℕ) (a d k : ℕ), a ≤ L.card →
      let T := fun m => ((L.powersetCard m) ×ˢ (R.powersetCard d))
      let H := fun m => ((T m).filter (fun z => (z.1 ∩ z.2).card ≤ k)).card
      (L.card-a) * H a = (a+1) * H (a+1) +
        ∑ z ∈ (T a).filter (fun z => (z.1 ∩ z.2).card = k), ((L ∩ z.2) \ z.1).card := by
  classical
  intro L R a d k ha
  let T := fun m => ((L.powersetCard m) ×ˢ (R.powersetCard d))
  let G := fun m => ((T m).filter (fun z => (z.1 ∩ z.2).card ≤ k))
  let good := fun (z : Finset ℕ × Finset ℕ) (x : ℕ) => (insert x z.1 ∩ z.2).card ≤ k
  let goodX := fun z : Finset ℕ × Finset ℕ => (L \ z.1).filter (good z)
  let badX := fun z : Finset ℕ × Finset ℕ => (L \ z.1).filter (fun x => ¬ good z x)
  change (L.card-a) * (G a).card = (a+1) * (G (a+1)).card +
    ∑ z ∈ (T a).filter (fun z => (z.1 ∩ z.2).card = k), ((L ∩ z.2) \ z.1).card
  have hG (m : ℕ) (z : Finset ℕ × Finset ℕ) :
      z ∈ G m ↔ z.1 ⊆ L ∧ z.1.card = m ∧ z.2 ⊆ R ∧ z.2.card = d ∧ (z.1 ∩ z.2).card ≤ k := by
    simp [G,T,Finset.mem_powersetCard,and_assoc]
  let AS := (G a).sigma goodX
  let BS := (G (a+1)).sigma (fun z => z.1)
  have hbij : AS.card = BS.card := by
    refine Finset.card_bij (fun s _ => ⟨(insert s.2 s.1.1,s.1.2),s.2⟩) ?_ ?_ ?_
    · rintro ⟨⟨X,Y⟩,x⟩ hs
      have h := Finset.mem_sigma.mp hs
      obtain ⟨hXL,hXa,hYR,hYd,hXY⟩ := (hG a (X,Y)).mp h.1
      have hx := Finset.mem_filter.mp h.2
      have hx' := Finset.mem_sdiff.mp hx.1
      apply Finset.mem_sigma.mpr
      refine ⟨?_, ?_⟩
      · apply (hG (a+1) _).mpr
        refine ⟨?_, ?_, hYR,hYd,hx.2⟩
        · exact Finset.insert_subset hx'.1 hXL
        · rw [Finset.card_insert_of_notMem hx'.2,hXa]
      · exact Finset.mem_insert_self _ _
    · rintro ⟨⟨X,Y⟩,x⟩ hs ⟨⟨X',Y'⟩,x'⟩ hs' heq
      have hx := Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).1
      have hx' := Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hs').2).1
      have hxx : x = x' := congrArg (fun s : Σ _ : Finset ℕ × Finset ℕ, ℕ => s.2) heq
      subst x'
      have hYY : Y = Y' := congrArg (fun s : Σ _ : Finset ℕ × Finset ℕ, ℕ => s.1.2) heq
      have hIns : insert x X = insert x X' := congrArg (fun s : Σ _ : Finset ℕ × Finset ℕ, ℕ => s.1.1) heq
      have hXX : X = X' := by
        have h := congrArg (fun S : Finset ℕ => S.erase x) hIns
        simpa only [Finset.erase_insert hx.2, Finset.erase_insert hx'.2] using h
      simp [hXX,hYY]
    · rintro ⟨⟨X,Y⟩,x⟩ hs
      have h := Finset.mem_sigma.mp hs
      obtain ⟨hXL,hXa,hYR,hYd,hXY⟩ := (hG (a+1) (X,Y)).mp h.1
      have hx : x ∈ X := h.2
      refine ⟨⟨(X.erase x,Y),x⟩, ?_, ?_⟩
      · apply Finset.mem_sigma.mpr
        constructor
        · apply (hG a _).mpr
          refine ⟨(Finset.erase_subset x X).trans hXL, ?_, hYR,hYd,?_⟩
          · change (X.erase x).card = a
            change X.card = a+1 at hXa
            have hc := Finset.card_erase_add_one hx
            omega
          · exact (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset x X))).trans hXY
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_sdiff.mpr ⟨hXL hx, Finset.notMem_erase _ _⟩, ?_⟩
          change (insert x (X.erase x) ∩ Y).card ≤ k
          rwa [Finset.insert_erase hx]
      · simp [Finset.insert_erase hx]
  have hgood : (∑ z ∈ G a, (goodX z).card) = (a+1) * (G (a+1)).card := by
    calc
      (∑ z ∈ G a, (goodX z).card) = AS.card := (Finset.card_sigma _ _).symm
      _ = BS.card := hbij
      _ = ∑ z ∈ G (a+1), z.1.card := Finset.card_sigma _ _
      _ = ∑ _z ∈ G (a+1), (a+1) := by
        apply Finset.sum_congr rfl
        intro z hz
        exact ((hG (a+1) z).mp hz).2.1
      _ = (a+1) * (G (a+1)).card := by simp [Nat.mul_comm]
  have hbadEq (z : Finset ℕ × Finset ℕ) (hz : z ∈ G a) :
      badX z = ((L ∩ z.2) \ z.1).filter (fun _ => (z.1 ∩ z.2).card = k) := by
    have hle := ((hG a z).mp hz).2.2.2.2
    ext x
    simp only [badX, good, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨⟨hxL,hxX⟩,hnot⟩
      have hinc := dotFlowInc z.1 z.2 x hxX
      by_cases hxY : x ∈ z.2
      · refine ⟨⟨⟨hxL,hxY⟩,hxX⟩, ?_⟩
        simp only [ite_eq_left hxY] at hinc
        omega
      · simp only [ite_eq_right hxY, add_zero] at hinc
        omega
    · rintro ⟨⟨⟨hxL,hxY⟩,hxX⟩,heq⟩
      refine ⟨⟨hxL,hxX⟩, ?_⟩
      have hinc := dotFlowInc z.1 z.2 x hxX
      simp only [ite_eq_left hxY] at hinc
      omega
  have hbad : (∑ z ∈ G a, (badX z).card) =
      ∑ z ∈ (T a).filter (fun z => (z.1 ∩ z.2).card = k), ((L ∩ z.2) \ z.1).card := by
    calc
      (∑ z ∈ G a, (badX z).card) =
          ∑ z ∈ G a, if (z.1 ∩ z.2).card = k then ((L ∩ z.2) \ z.1).card else 0 := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [hbadEq z hz]
        by_cases heq : (z.1 ∩ z.2).card = k <;> simp [heq]
      _ = ∑ z ∈ (G a).filter (fun z => (z.1 ∩ z.2).card = k), ((L ∩ z.2) \ z.1).card :=
        (Finset.sum_filter _ _).symm
      _ = _ := by
        congr 1
        ext z
        simp only [G, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
  calc
    (L.card-a) * (G a).card = ∑ _z ∈ G a, (L.card-a) := by simp [Nat.mul_comm]
    _ = ∑ z ∈ G a, (L \ z.1).card := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨hzL,hza,_,_,_⟩ := (hG a z).mp hz
      rw [Finset.card_sdiff_of_subset hzL,hza]
    _ = ∑ z ∈ G a, ((goodX z).card + (badX z).card) := by
      apply Finset.sum_congr rfl
      intro z _
      exact (Finset.card_filter_add_card_filter_not (good z)).symm
    _ = _ := by rw [Finset.sum_add_distrib,hgood,hbad]
