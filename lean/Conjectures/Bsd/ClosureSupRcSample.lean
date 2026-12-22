import Mathlib

open MeasureTheory
set_option maxHeartbeats 1200000 in
theorem Conjectures.Bsd.ClosureSupRcSample : (by classical exact ∀ {X I : Type*} [MeasurableSpace X] [Fintype I] (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m] {D : Set X} {S : I → Set X} (hs : ∀ i, MeasurableSet (S i)) (d : Pairwise (Function.onFun Disjoint S)) (cover : (⋃ i, S i) = D) (pos : 0 < m.real Set.univ) (e : ℝ) (lt : e < 1) (high : (1 - e) * m.real Set.univ ≤ m.real D) (N : ℕ), ∃ f : Fin N → X, (∀ k, f k ∈ D) ∧ ∀ T : X → X, MeasureTheory.MeasurePreserving T m m → ∃ σ : Equiv.Perm (Fin N), ∃ good : Set (Fin N), (1 - 2 * e) * N - (Fintype.card I : ℝ) ^ 2 ≤ Nat.card good ∧ ∀ k ∈ good, ∃ x i j, x ∈ S i ∧ f k ∈ S i ∧ T x ∈ S j ∧ f (σ k) ∈ S j) := by
  classical
  intro X I mx fi m fm D S hs d cover pos e lt high N
  have mD : MeasurableSet D := cover ▸ MeasurableSet.iUnion hs
  have dp : 0 < m.real D := lt_of_lt_of_le (mul_pos (sub_pos.mpr lt) pos) high
  have ex (s : Set X) (hp : 0 < m.real s) : s.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hp
    simp at hp
  obtain ⟨x0,h0⟩ := ex D dp
  let a : ℝ := N / m.real Set.univ
  have ha : 0 ≤ a := div_nonneg (by positivity) pos.le
  have cap : a * m.real Set.univ = N := div_mul_cancel₀ _ pos.ne'
  let c (i : I) := ⌊a * m.real (S i)⌋₊
  have floor (s : Set X) : (⌊a * m.real s⌋₊ : ℝ) ≤ a * m.real s :=
    Nat.floor_le (mul_nonneg ha measureReal_nonneg)
  have ne (s : Set X) (k : Fin ⌊a * m.real s⌋₊) : s.Nonempty := by
    apply ex
    have hp : (0:ℝ) < ⌊a * m.real s⌋₊ := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
    exact pos_of_mul_pos_right (lt_of_lt_of_le hp (floor s)) ha
  have total : ∑ i, c i ≤ N := by
    have t : ∑ i, (c i : ℝ) ≤ (N:ℝ) := calc
      _ ≤ ∑ i, a * m.real (S i) := Finset.sum_le_sum fun i _ => floor _
      _ = a * m.real D := by rw [←Finset.mul_sum,←measureReal_iUnion_fintype d hs,cover]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ D)) ha).trans_eq cap
    exact_mod_cast t
  let A := Σ i, Fin (c i)
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α:=A) (β:=Fin N)
    (by simpa [A,Fintype.card_sigma] using total)
  let f0 : A → D := fun z =>
    ⟨(ne (S z.1) z.2).choose, by rw [←cover];exact Set.mem_iUnion.mpr ⟨z.1,(ne (S z.1) z.2).choose_spec⟩⟩
  let f : Fin N → D := Function.extend u f0 (fun _ => ⟨x0,h0⟩)
  have fmbr (z : A) : (f (u z)).val ∈ S z.1 := by
    dsimp only [f]
    rw [u.injective.extend_apply];exact (ne (S z.1) z.2).choose_spec
  refine ⟨fun k => (f k).val,fun k => (f k).property,?_⟩
  intro T hT
  let U (i j : I) := S i ∩ T ⁻¹' S j
  let b (i j : I) := ⌊a * m.real (U i j)⌋₊
  have mu (i j : I) : MeasurableSet (U i j) := (hs i).inter (hT.measurable (hs j))
  have dr (i : I) : Pairwise (Function.onFun Disjoint (U i)) := by
    intro j k h
    exact Set.disjoint_left.mpr fun _ hj hk => Set.disjoint_left.mp (d h) hj.2 hk.2
  have dc (j : I) : Pairwise (Function.onFun Disjoint (fun i => U i j)) := by
    intro i k h
    exact Set.disjoint_left.mpr fun _ hi hk => Set.disjoint_left.mp (d h) hi.1 hk.1
  have rows (i : I) : ∑ j, b i j ≤ c i := by
    apply Nat.le_floor
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun j _ => floor (U i j)).trans ?_
    rw [←Finset.mul_sum,←measureReal_iUnion_fintype (dr i) (mu i)]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.iUnion_subset fun j => Set.inter_subset_left)) ha
  have cols (j : I) : ∑ i, b i j ≤ c j := by
    apply Nat.le_floor
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun i _ => floor (U i j)).trans ?_
    rw [←Finset.mul_sum,←measureReal_iUnion_fintype (dc j) (fun i => mu i j)]
    have hsub : (⋃ i, U i j) ⊆ T ⁻¹' S j := Set.iUnion_subset fun _ => Set.inter_subset_right
    exact mul_le_mul_of_nonneg_left ((measureReal_mono hsub).trans_eq
      (hT.measureReal_preimage (hs j).nullMeasurableSet)) ha
  have pick (B : I → I → ℕ) (hb : ∀ i, ∑ j, B i j ≤ c i) :
      ∃ v : (Σ i, Σ j, Fin (B i j)) ↪ A, ∀ z, (v z).1 = z.1 := by
    have hh (i : I) : Nonempty ((Σ j, Fin (B i j)) ↪ Fin (c i)) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sigma] using hb i)
    exact ⟨Function.Embedding.sigmaMap (β':=fun i => Fin (c i)) (Function.Embedding.refl I)
      (fun i => (hh i).some), fun _ => rfl⟩
  obtain ⟨v,hv⟩ := pick b rows
  obtain ⟨w,hw⟩ := pick (fun j i => b i j) cols
  let P := Σ i, Σ j, Fin (b i j)
  let sw : P ↪ (Σ j, Σ i, Fin (b i j)) :=
    ⟨fun z => ⟨z.2.1,z.1,z.2.2⟩,Function.LeftInverse.injective
      (g:=fun z => ⟨z.2.1,z.1,z.2.2⟩) (fun _ => rfl)⟩
  let L : P ↪ Fin N := v.trans u
  let R : P ↪ Fin N := (sw.trans w).trans u
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair L R L.injective R.injective
  refine ⟨σ, Set.range L, ?_, ?_⟩
  · have mass : (1 - 2*e) * m.real Set.univ ≤ m.real (D ∩ T ⁻¹' D) := by
      have z := measureReal_union_add_inter (μ:=m) (s:=D) (hT.measurable mD)
      rw [hT.measureReal_preimage mD.nullMeasurableSet] at z
      have w := measureReal_mono (μ:=m) (Set.subset_univ (D ∪ T ⁻¹' D))
      linarith
    have bound : (1-2*e)*(N:ℝ) ≤ ∑ i, ∑ j, ((b i j:ℝ)+1) := calc
      _ = a * ((1-2*e) * m.real Set.univ) := by rw [mul_left_comm,cap]
      _ ≤ a * m.real (D ∩ T ⁻¹' D) := mul_le_mul_of_nonneg_left mass ha
      _ ≤ ∑ i, ∑ j, a * m.real (U i j) := by
        simp only [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ ha
        have eq : D ∩ T ⁻¹' D = ⋃ i, ⋃ j, U i j := by
          rw [← cover]
          ext x
          simp only [U, Set.mem_inter_iff,Set.mem_preimage,Set.mem_iUnion]
          exact ⟨fun ⟨⟨i,hi⟩,⟨j,hj⟩⟩ => ⟨i,j,hi,hj⟩,fun ⟨i,j,hi,hj⟩ => ⟨⟨i,hi⟩,⟨j,hj⟩⟩⟩
        rw [eq]
        exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => measureReal_iUnion_fintype_le _)
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => (Nat.lt_floor_add_one _).le
    rw [← Nat.card_congr L.toEquivRange,Nat.card_eq_fintype_card]
    simp only [P,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at bound
    rw [sq]
    linarith
  · rintro k ⟨z,rfl⟩
    obtain ⟨x,hx,hy⟩ := ne (U z.1 z.2.1) z.2.2
    refine ⟨x,z.1,z.2.1,hx,?_,hy,?_⟩
    · exact (hv z) ▸ fmbr (v z)
    · rw [hσ]
      have hh := fmbr (w (sw z))
      rw [hw] at hh
      exact hh
