import Mathlib

theorem Conjectures.Bsd.ClosureSupbsdExistsOfJoin : (by classical exact ∀ {L : Type*} [Lattice L] [PseudoMetricSpace L] [OrderBot L] (len : L → ℝ), Monotone len → (∀ x y, len (x ⊓ y) + len (x ⊔ y) = len x + len y) → (∀ x y, dist x y = (len x - len (x ⊓ y)) + (len y - len (y ⊓ x))) → ∀ {ι : Type*} [Nonempty ι] {s : ι → Set L} {u : L}, IsComplete (Set.Iic u) → (∀ i, IsClosed (s i)) → (∀ i, s i ⊆ Set.Iic u) → (∀ i, (s i).Nonempty) → Directed (· ⊇ ·) s → (∀ i, ∃ j, ∀ x ∈ s j, ∀ y ∈ s j, x ⊔ y ∈ s i) → ∃ x, ∀ i, x ∈ s i) := by
  classical
  intro L _ _ _ len mono val metric ι hi s u complete closed le ne dir join
  let H := fun i => sSup (len '' s i)
  have upper (i) {x} (hx : x ∈ s i) : len x ≤ H i := by
    have bd : BddAbove (len '' s i) := by
      refine ⟨len u,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact mono (le i hy)
    exact le_csSup bd ⟨x,hx,rfl⟩
  let c := sInf (Set.range H)
  have lower (i) : c ≤ H i := by
    have bd : BddBelow (Set.range H) := by
      refine ⟨len ⊥,?_⟩
      rintro _ ⟨j,rfl⟩
      obtain ⟨x,hx⟩ := ne j
      exact (mono bot_le).trans (upper j hx)
    exact csInf_le bd (Set.mem_range_self i)
  let _ : Nonempty (Set.Iio c) := ⟨⟨c-1,by simp⟩⟩
  let B : ι × Set.Iio c → Set L := fun p => {x ∈ s p.1 | p.2.val < len x}
  have directed : Directed (· ⊇ ·) B := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    obtain ⟨k,hki,hkj⟩ := dir i j
    exact ⟨(k,⟨max a.val b.val,by exact max_lt (show a.val < c from a.property) b.property⟩),
      fun x hx => ⟨hki hx.1,(le_max_left ..).trans_lt hx.2⟩,
      fun x hx => ⟨hkj hx.1,(le_max_right ..).trans_lt hx.2⟩⟩
  let F := ⨅ p, Filter.principal (B p)
  have base := Filter.hasBasis_iInf_principal directed
  have nb : F.NeBot := by
    apply base.neBot_iff.mpr
    rintro ⟨i,b⟩ _
    obtain ⟨_,⟨x,hx,rfl⟩,good⟩ := exists_lt_of_lt_csSup ((ne i).image len)
      (lt_of_lt_of_le b.property (lower i))
    exact ⟨x,hx,good⟩
  have member (i) : s i ∈ F :=
    base.mem_iff.mpr ⟨(i,⟨c-1,by simp⟩),trivial,fun _ hx => hx.1⟩
  have ca : Cauchy F := by
    refine Metric.cauchy_iff.mpr ⟨nb,?_⟩
    intro ε pos
    obtain ⟨_,⟨i,rfl⟩,small⟩ := exists_lt_of_csInf_lt (Set.range_nonempty H)
      (show c < c + ε/4 by linarith)
    obtain ⟨j,hj⟩ := join i
    let p : ι × Set.Iio c := (j,⟨c-ε/4,by change c-ε/4 < c; linarith⟩)
    refine ⟨B p,base.mem_of_mem (i:=p) trivial,?_⟩
    rintro x ⟨hx,lx⟩ y ⟨hy,ly⟩
    have hh := upper i (hj x hx y hy)
    change c-ε/4 < len x at lx
    change c-ε/4 < len y at ly
    rw [metric x y,inf_comm y x]
    linarith [val x y]
  obtain ⟨i⟩ := hi
  obtain ⟨x,_,lim⟩ := complete F ca (Filter.le_principal_iff.mpr (Filter.mem_of_superset (member i) (le i)))
  have ht : Filter.Tendsto id F (nhds x) := by simpa [Filter.Tendsto] using lim
  exact ⟨x,fun j => (closed j).mem_of_tendsto ht (member j)⟩
