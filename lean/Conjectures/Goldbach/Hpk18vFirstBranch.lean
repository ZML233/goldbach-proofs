import Mathlib

theorem Conjectures.Goldbach.Hpk18vFirstBranch : (by
  classical
  exact
    ∀ (S : Finset ℕ) (F : Finset (Finset ℕ)) (W : Finset ℕ) (k : ℕ), W ∈ F →
    let hit := fun (G : Finset (Finset ℕ)) (X : Finset ℕ) =>
      ∀ W ∈ G, (W ∩ X).Nonempty
    let N := fun (U : Finset ℕ) (G : Finset (Finset ℕ)) (j : ℕ) =>
      ((U.powersetCard j).filter (fun X => hit G X)).card
    N S F (k+1) =
      ∑ x ∈ W ∩ S, N (S.filter (fun y => y ∉ W ∨ x < y)) (F.filter (fun V => x ∉ V)) k) := by
  classical
  intro S F W k hW hit N
  let D := (S.powersetCard (k+1)).filter (fun X => hit F X)
  let key (X : Finset ℕ) : ℕ := if h : (W ∩ X).Nonempty then (W ∩ X).min' h else 0
  have keySpec (X : Finset ℕ) (h : (W∩X).Nonempty) :
      key X ∈ W∩X ∧ ∀ y ∈ W∩X, key X ≤ y := by
    have hkey : key X = (W∩X).min' h := by simp [key,h]
    rw [hkey]
    exact ⟨Finset.min'_mem _ _, fun y hy => Finset.min'_le _ _ hy⟩
  have keyMaps : (D : Set (Finset ℕ)).MapsTo key ((W∩S : Finset ℕ) : Set ℕ) := by
    intro X hX
    have hXd : X ∈ D := hX
    obtain ⟨hsize,hHit⟩ := Finset.mem_filter.mp hXd
    have hm := (keySpec X (hHit W hW)).1
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm).1,
      (Finset.mem_powersetCard.mp hsize).1 (Finset.mem_inter.mp hm).2⟩
  change D.card = ∑ x ∈ W∩S, N (S.filter (fun y => y∉W ∨ x<y)) (F.filter (fun V => x∉V)) k
  rw [Finset.card_eq_sum_card_fiberwise keyMaps]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hxW,hxS⟩ := Finset.mem_inter.mp hx
  let Sx := S.filter (fun y => y∉W ∨ x<y)
  let Fx := F.filter (fun V => x∉V)
  let C := (Sx.powersetCard k).filter (fun Y => hit Fx Y)
  change (D.filter (fun X => key X = x)).card = C.card
  have absent (Y : Finset ℕ) (hY : Y ∈ C) : x∉Y := by
    intro hm
    have hh := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY).1).1 hm
    exact ((Finset.mem_filter.mp hh).2.elim (fun h => h hxW) (fun h => (lt_irrefl _) h))
  have present (X : Finset ℕ) (hX : X ∈ D.filter (fun X => key X=x)) : x∈X := by
    obtain ⟨hh,hkey⟩ := Finset.mem_filter.mp hX
    have hWn := (Finset.mem_filter.mp hh).2 W hW
    exact hkey ▸ (Finset.mem_inter.mp (keySpec X hWn).1).2
  refine Finset.card_bij' (fun X _ => X.erase x) (fun Y _ => insert x Y) ?hi ?hj ?hl ?hr
  · intro X hX
    obtain ⟨hXD,hkey⟩ := Finset.mem_filter.mp hX
    obtain ⟨hXP,hHit⟩ := Finset.mem_filter.mp hXD
    obtain ⟨hXS,hcard⟩ := Finset.mem_powersetCard.mp hXP
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨hyx,hyX⟩ := Finset.mem_erase.mp hy
      apply Finset.mem_filter.mpr
      refine ⟨hXS hyX, ?_⟩
      by_cases hyW : y ∈ W
      · right
        have hle := (keySpec X (hHit W hW)).2 y (Finset.mem_inter.mpr ⟨hyW,hyX⟩)
        omega
      · exact Or.inl hyW
    · have hh := Finset.card_erase_add_one (present X hX)
      omega
    · intro V hV
      obtain ⟨hVF, hxV⟩ := Finset.mem_filter.mp hV
      obtain ⟨y,hy⟩ := hHit V hVF
      obtain ⟨hyV,hyX⟩ := Finset.mem_inter.mp hy
      exact ⟨y, Finset.mem_inter.mpr ⟨hyV,Finset.mem_erase.mpr ⟨
        (fun h => hxV (h ▸ hyV)), hyX⟩⟩⟩
  · intro Y hY
    obtain ⟨hYP,hHit⟩ := Finset.mem_filter.mp hY
    obtain ⟨hYS,hcard⟩ := Finset.mem_powersetCard.mp hYP
    have hins := Finset.mem_insert_self x Y
    have hXhit : hit F (insert x Y) := by
      intro V hVF
      by_cases h : x∈V
      · exact ⟨x, Finset.mem_inter.mpr ⟨h,hins⟩⟩
      · obtain ⟨y,hy⟩ := hHit V (Finset.mem_filter.mpr ⟨hVF,h⟩)
        obtain ⟨hyV,hyY⟩ := Finset.mem_inter.mp hy
        exact ⟨y, Finset.mem_inter.mpr ⟨hyV, Finset.mem_insert_of_mem hyY⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hXhit⟩, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyY
      · exact hxS
      · exact (Finset.mem_filter.mp (hYS hyY)).1
    · rw [Finset.card_insert_of_notMem (absent Y hY), hcard]
    · obtain ⟨hm, hle⟩ := keySpec (insert x Y) (hXhit W hW)
      apply le_antisymm (hle _ (Finset.mem_inter.mpr ⟨hxW,hins⟩))
      obtain ⟨hyW,hyins⟩ := Finset.mem_inter.mp hm
      rcases Finset.mem_insert.mp hyins with hyx | hyY
      · exact hyx.ge
      · rcases (Finset.mem_filter.mp (hYS hyY)).2 with hyNot | hyLt
        · exact (hyNot hyW).elim
        · exact hyLt.le
  · intro X hX
    exact Finset.insert_erase (present X hX)
  · intro Y hY
    exact Finset.erase_insert (absent Y hY)
