import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.Hpl18mPivotCount : (by
  classical
  exact
    ∀ (S : Finset ℤ) (w : ℤ → ℤ) (d : ℕ),
    let H := fun (k : ℕ) (t : ℝ) => Matrix.of (fun i j : Fin k =>
      (∑ x ∈ S, (w x : ℝ) * (x : ℝ)^(i.val+j.val)) - (if i = j then t else 0))
    let N := fun t : ℝ => ((Finset.range d).filter (fun i =>
      0 < (H i t).det * (H (i+1) t).det)).card

    ∀ t : ℝ, 0 ≤ t → (∀ k : ℕ, k ≤ d → (H k t).det ≠ 0) →
      N t ≤ (S.filter (fun x => 0 < w x)).card ∧
      (t = 0 → d = (S.filter (fun x => w x ≠ 0)).card →
        N t = (S.filter (fun x => 0 < w x)).card)) := by
  classical
  intro S w d H N t ht hn
  let D (i : ℕ) := (H i t).det
  let a (i : ℕ) (j : Fin (i+1)) := (H (i+1) t).adjugate j (Fin.last i)
  let b (i k : ℕ) := if h : k < i+1 then a i ⟨k,h⟩ else 0
  let P (i : ℕ) (x : ℤ) := ∑ l : Fin (i+1), a i l * (x:ℝ)^l.val
  have last (i : ℕ) : b i i = D i := by
    have eq : (H (i+1) t).submatrix (Fin.last i).succAbove (Fin.last i).succAbove =
        H i t := by
      ext u v
      simp [H]
    have ee : b i i = a i (Fin.last i) := by simp [b,Fin.last]
    rw [ee]
    unfold a D
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix,eq]
    simp [← two_mul,pow_mul]
  have line (j k : ℕ) (hk : k ≤ j) :
      (∑ x ∈ S, (w x : ℝ) * (x:ℝ)^k * P j x) - t * b j k =
      if k = j then D (j+1) else 0 := by
    let u : Fin (j+1) := ⟨k,by omega⟩
    have dot := congrArg (fun M : Matrix (Fin (j+1)) (Fin (j+1)) ℝ =>
      M u (Fin.last j)) (Matrix.mul_adjugate (H (j+1) t))
    have hu : u = Fin.last j ↔ k = j := by simp [Fin.ext_iff,u]
    have ub : b j k = a j u := by simp [b,u,hk]
    rw [ub]
    have id : (∑ l : Fin (j+1), (H (j+1) t) u l * a j l) =
        if k = j then D (j+1) else 0 := by
      simpa only [Matrix.mul_apply, a, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        hu, mul_ite,mul_one,mul_zero,D] using dot
    rw [← id]
    simp only [H,Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true,Finset.sum_mul]
    unfold P
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := S)]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro x _
    dsimp [u]
    rw [pow_add]
    ring
  let pair (i j : ℕ) := (∑ x ∈ S, (w x : ℝ) * (P i x * P j x)) -
    t * ∑ k ∈ Finset.range d, b i k * b j k
  have half (i j : ℕ) (hi : i < d) (hij : i ≤ j) :
      pair i j = if i = j then D i * D (i+1) else 0 := by
    have trim : (∑ k ∈ Finset.range d, b i k * b j k) =
        ∑ l : Fin (i+1), a i l * b j l.val := by
      rw [← Finset.sum_subset (Finset.range_mono (show i+1 ≤ d by omega))
        (f := fun k => b i k * b j k) (by
          intro k _ hk
          simp only [Finset.mem_range] at hk
          simp only [b, dite_eq_right hk, zero_mul])]
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun l _ => by rw [show b i l.val = a i l by unfold b; rw [dif_pos l.isLt]]
    have expand : pair i j = ∑ l : Fin (i+1), a i l *
        ((∑ x ∈ S, (w x : ℝ) * (x:ℝ)^l.val * P j x) - t * b j l.val) := by
      unfold pair
      rw [trim]
      simp only [mul_sub,Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (w x : ℝ) * ((∑ l : Fin (i+1), a i l * (x:ℝ)^l.val) * P j x) = _
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      · exact Finset.sum_congr rfl fun l _ => by ring
    rw [expand]
    by_cases eq : i = j
    · subst j
      rw [Fintype.sum_eq_single (Fin.last i)]
      · have hlast : a i (Fin.last i) = D i := by simpa [b, Fin.last] using last i
        rw [line i _ (by simp), hlast]
        simp
      · intro l h
        have ne : l.val ≠ i := fun eq => h (Fin.ext eq)
        rw [line i _ (by omega)]
        simp [ne]
    · rw [ite_eq_right eq]
      apply Finset.sum_eq_zero
      intro l _
      rw [line j _ (by omega), ite_eq_right (show l.val ≠ j by omega),mul_zero]
  have ortho (i j : ℕ) (hi : i < d) (hj : j < d) :
      pair i j = if i = j then D i * D (i+1) else 0 := by
    rcases le_or_gt i j with h|h
    · exact half i j hi h
    · have e : pair i j = pair j i := by
        unfold pair
        congr 1
        · exact Finset.sum_congr rfl fun x _ => by rw [mul_comm (P i x)]
        · congr 1
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [e,half j i hj h.le,ite_eq_right h.ne,ite_eq_right h.ne']
  have rankBound (I : Finset ℕ) (W : Finset ℤ) (r : ℝ)
      (hi : ∀ i ∈ I, i < d ∧ 0 < r * (D i * D (i+1)))
      (hw : ∀ x ∈ S, x ∉ W → r * (w x : ℝ) ≤ 0) (rt : 0 ≤ r*t) : I.card ≤ W.card := by
    let L : (↥I → ℝ) →ₗ[ℝ] (↥W → ℝ) :=
      Matrix.mulVecLin (Matrix.of (fun (x : ↥W) (i : ↥I) => P i.val x.val))
    have inj : Function.Injective L := by
      apply (injective_iff_map_eq_zero _).mpr
      intro u hu
      by_contra ne
      obtain ⟨i0,h0⟩ : ∃ i, u i ≠ 0 := by
        by_contra! h
        exact ne (funext h)
      let val := fun v : ↥I → ℝ => ∑ i, v i * u i
      have zero (x : ℤ) (hx : x ∈ W) : val (fun i => P i.val x) = 0 := by
        have he := congrFun hu (⟨x,hx⟩ : ↥W)
        change (∑ i : ↥I, P i.val x * u i) = 0 at he
        exact he
      have expand (v : ↥I → ℝ) (a : ℝ) :
          (∑ i, ∑ j, u i * u j * (a * (v i * v j))) = a * (val v)^2 := by
        unfold val
        rw [sq,Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have pos : 0 < r * ∑ i : ↥I, ∑ j : ↥I, u i * u j * pair i.val j.val := by
        rw [Finset.mul_sum]
        have red (i : ↥I) :
            r * (∑ j : ↥I, u i * u j * pair i.val j.val) =
              (u i)^2 * (r * (D i.val * D (i.val+1))) := by
          rw [Fintype.sum_eq_single i]
          · rw [ortho i i (hi _ i.2).1 (hi _ i.2).1, ite_eq_left rfl]
            ring
          · intro j h
            rw [ortho i j (hi _ i.2).1 (hi _ j.2).1, if_neg
              (show i.val ≠ j.val from fun eq => h (Subtype.ext eq.symm)),mul_zero]
        simp_rw [red]
        exact Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hi _ i.2).2.le)
          ⟨i0,Finset.mem_univ _,mul_pos (sq_pos_of_ne_zero h0) (hi _ i0.2).2⟩
      have rearrange {α : Type} (T : Finset α) (v : ↥I → α → ℝ) (a : α → ℝ) :
          (∑ i, ∑ j, u i * u j * (∑ x ∈ T, a x * (v i x * v j x))) =
          ∑ x ∈ T, a x * (val (fun i => v i x))^2 := by
        simp only [Finset.mul_sum]
        conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm (s := (Finset.univ : Finset ↥I)) (t := T)]
        apply Finset.sum_congr rfl
        intro x _
        exact expand (fun i => v i x) (a x)
      have first : r * (∑ i : ↥I, ∑ j : ↥I, u i * u j *
          (∑ x ∈ S, (w x : ℝ) * (P i.val x * P j.val x))) ≤ 0 := by
        rw [rearrange S (fun i => P i.val) (fun x => (w x : ℝ)),Finset.mul_sum]
        apply Finset.sum_nonpos
        intro x hx
        by_cases h : x ∈ W
        · simp [zero x h]
        rw [← mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg (hw x hx h) (sq_nonneg _)
      have second : 0 ≤ r * (∑ i : ↥I, ∑ j : ↥I, u i * u j *
          (t * ∑ k ∈ Finset.range d, b i.val k * b j.val k)) := by
        simp_rw [Finset.mul_sum _ _ t]
        rw [rearrange (Finset.range d) (fun i => b i.val) (fun _ => t),Finset.mul_sum]
        apply Finset.sum_nonneg
        intro x _
        rw [← mul_assoc]
        exact mul_nonneg rt (sq_nonneg _)
      simp only [pair, mul_sub, Finset.sum_sub_distrib] at pos
      exact (not_lt_of_ge (sub_nonpos.mpr (first.trans second))) pos
    have z := LinearMap.finrank_le_finrank_of_injective inj
    simpa using z
  let pos := (Finset.range d).filter (fun i => 0 < D i * D (i+1))
  let neg := (Finset.range d).filter (fun i => D i * D (i+1) < 0)
  have hp : pos.card ≤ (S.filter (fun x => 0 < w x)).card := by
    apply rankBound _ _ 1
    · simpa [pos,Finset.mem_filter,Finset.mem_range] using
        (fun i (hi : i ∈ pos) => Finset.mem_filter.mp hi :
          ∀ i ∈ pos, i ∈ Finset.range d ∧ 0 < D i * D (i+1))
    · intro x hx h
      simp [hx] at h
      simpa using h
    · simpa
  refine ⟨hp,?_⟩
  intro tz eq
  have hm : neg.card ≤ (S.filter (fun x => w x < 0)).card := by
    apply rankBound _ _ (-1)
    · intro i hi
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
      exact ⟨Finset.mem_range.mp a,by simpa using b⟩
    · intro x hx h
      simp [hx] at h
      simpa using h
    · simp [tz]
  have sum1 : pos.card + neg.card = d := by
    have u : pos ∪ neg = Finset.range d := by
      ext i
      simp only [pos,neg,Finset.mem_union,Finset.mem_filter,Finset.mem_range]
      refine ⟨fun h => h.elim And.left And.left,fun h => ?_⟩
      have n : D i * D (i+1) ≠ 0 := mul_ne_zero (hn _ h.le) (hn _ h)
      rcases lt_or_gt_of_ne n with q|q
      · exact Or.inr ⟨h,q⟩
      · exact Or.inl ⟨h,q⟩
    have dis : Disjoint pos neg := Finset.disjoint_left.mpr fun _ hx hy =>
      (not_lt_of_ge (Finset.mem_filter.mp hx).2.le) (Finset.mem_filter.mp hy).2
    rw [← Finset.card_union_of_disjoint dis,u,Finset.card_range]
  have sum2 : (S.filter fun x => 0 < w x).card + (S.filter fun x => w x < 0).card =
      (S.filter fun x => w x ≠ 0).card := by
    rw [← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_filter]
      intros
      omega)]
    congr 1
    ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    by_cases hi : i ∈ S <;> simp [hi] <;> omega
  change pos.card = _
  omega
