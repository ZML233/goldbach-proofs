import Mathlib

theorem Conjectures.TwinPrimes.OddtwinBoxSquareInsertion : (by
  classical
  exact
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    let R := min ((1-2*e)/6) (199/100*dY)
    let dX := min l (1-2*e-2*R) - 1/10000
    let refl := 17 ≤ 50*l ∧ 0 < 2*a+3*l-2 ∧ 0 < 4*a+3*l-3 ∧ 0 < 9*a+2*l-5 ∧ 0 < 1-3*b+2*l
    ¬ (e ≤ dY ∨ refl) →
    ∀ lam : ℝ → ℕ → ℕ → ℝ, (∀ κ n, lam κ n 0 = 1) →
    (∀ κ n j, 0 ≤ lam κ n j ∧ lam κ n j ≤ 1) →
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let mass := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) => ∑ x ∈ U, wt n m x
    let valid := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Ico l e
    let sq := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∑ V : Finset ↥(labels m),
        if Disjoint V U ∧ mass n m V ≤ R/2 then
          (-1:ℝ)^V.card * lam κ n (∑ x ∈ V, x.1.1) else 0)^2
    let T := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) =>
      ∑ U : Finset ↥(labels m), if valid n m U then
        (mass n m U-c) * (-1:ℝ)^Uᶜ.card * sq κ n m U else 0
    ∀ (κ : ℝ) (n : ℕ), 0 < n → ∀ m : Multiset ℕ,
      (∀ j ∈ m, dY * (n:ℝ) < (j:ℝ)) → T κ n m = Zc n c (Set.Ico l e) m) := by
  intro knots i j hi hj a b l e c dY R dX refl hbox lam hlam _ labels wt Z Zc mass valid sq T κ n hn m hm
  have he : e < 1/2 := by
    have hj' : j < 4 := hj.trans_lt hi
    unfold e
    interval_cases j <;> norm_num [e, knots]
  have hy : 0 < dY := by
    unfold dY a b
    interval_cases i <;> norm_num [dY, a, b, knots, lt_min_iff]
  have hr : R/2 ≤ dY := by
    have hh : R ≤ 199/100*dY := min_le_right _ _
    linarith
  have hp (x : ↥(labels m)) : dY < wt n m x := by
    apply (lt_div_iff₀ (by positivity : (0:ℝ) < n)).2
    have hx := x.property
    simp only [labels, Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_image] at hx
    obtain ⟨d,hd,j',_,h⟩ := hx
    rw [← h]
    exact hm d hd
  have hf (U : Finset ↥(labels m)) : sq κ n m U = 1 := by
    unfold sq
    rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
    · simp [mass, hlam, (show 0 ≤ R/2 from by
        have : 0 < (1-2*e)/6 := by linarith
        unfold R
        positivity)]
    · intro V _ hv
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hv
      have hl : wt n m x ≤ mass n m V :=
        Finset.single_le_sum (f := wt n m) (fun y _ => hy.le.trans (hp y).le) hx
      exact if_neg fun h => (hp x).not_ge (hl.trans (h.2.trans hr))
  unfold T Zc Z
  apply Finset.sum_congr rfl
  intro U _
  by_cases hu : mass n m U ∈ Set.Ico l e
  · have hne : mass n m U ≠ 1/2 := (hu.2.trans he).ne
    rw [if_pos (show valid n m U from ⟨fun x _ => hp x, hu⟩), hf]
    dsimp only
    rw [if_pos hu, if_neg hne, mul_one, one_mul]
  · rw [if_neg (show ¬valid n m U from fun h => hu h.2)]
    exact (if_neg hu).symm
