import Mathlib

theorem Conjectures.Goldbach.DswStepEvenProduct : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let I := {P : Polynomial K // P.Monic ∧ Irreducible P}
    let f := fun (h : Polynomial K) (P : I) =>
      let x : ℝ := (q : ℝ)^P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    ringChar K = 2 → ∀ h : Polynomial K, h ≠ 0 →
    (q = 2 → Polynomial.X * (Polynomial.X+1) ∣ h) →
    let pref := fun d : ℕ => ∏ᶠ P : Polynomial K,
      if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then
        let x := (q : ℝ)^P.natDegree
        if P ∣ h then x/(x-1) else 1-1/(x-1)^2
      else 1
    (⨅ k : ℕ, pref (h.natDegree+k)) = ∏' P : I, f h P) := by
  classical
  intro K _ _ q I f hc h hh _ pref
  have two : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q from Fintype.one_lt_card)
  have big (P : I) : (2:ℝ) ≤ (q:ℝ)^P.val.natDegree :=
    two.trans (le_self_pow₀ (by linarith) P.property.2.natDegree_pos.ne')
  have nn (P : I) : 0 ≤ f h P := by
    have b := big P
    have a : 0 < (q:ℝ)^P.val.natDegree := by linarith
    have c : 0 < (q:ℝ)^P.val.natDegree - 1 := by linarith
    dsimp [f]
    split
    · exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_iff₀ a).mpr (by linarith)))
    · apply sub_nonneg.mpr
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  have fin (d : ℕ) : Set.Finite {P : I | P.val.natDegree ≤ d} := by
    let e : I → Fin (d+1) → K := fun P i => P.val.coeff i.val
    refine Set.Finite.of_injOn (Set.mapsTo_univ e _) ?_ Set.finite_univ
    · intro P hP Q hQ he
      change P.val.natDegree ≤ d at hP
      change Q.val.natDegree ≤ d at hQ
      apply Subtype.ext
      ext i
      by_cases hi : i ≤ d
      · exact congrFun he ⟨i,by omega⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.val.natDegree < i),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.val.natDegree < i)]
  let s := fun d => (fin d).toFinset
  have mem (d) (P : I) : P ∈ s d ↔ P.val.natDegree ≤ d := by simp [s]
  have pe (d) : pref d = ∏ P ∈ s d, f h P := by
    unfold pref
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := (s d).image Subtype.val)]
    · rw [Finset.prod_image Subtype.val_injective.injOn]
      apply Finset.prod_congr rfl
      intro P hp
      rw [if_pos ⟨P.property.1,P.property.2,(mem d P).mp hp⟩]
      dsimp [f]
      split
      · have b := big P
        have a : (q:ℝ)^P.val.natDegree ≠ 0 := by linarith
        rw [one_sub_div (by exact a), inv_div]
      · rfl
    · intro P hP
      by_cases a : P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d
      · exact Finset.mem_image.mpr ⟨⟨P,a.1,a.2.1⟩,(mem d _).mpr a.2.2,rfl⟩
      · exact (hP (if_neg a)).elim
  let v := fun k => pref (h.natDegree+k)
  have bd : BddBelow (Set.range v) := by
    refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    unfold v
    rw [pe]
    exact Finset.prod_nonneg fun i _ => nn i
  have drop (t u : Finset I) (a : s h.natDegree ⊆ t) (b : t ⊆ u) :
      (∏ P ∈ u, f h P) ≤ ∏ P ∈ t, f h P := by
    apply Finset.prod_le_prod_of_subset_of_le_one₀ b (fun P _ => nn P)
    intro P _ ht
    have nd : ¬ P.val ∣ h := fun e => ht (a ((mem _ _).mpr (Polynomial.natDegree_le_of_dvd e hh)))
    simp only [f,if_neg nd]
    exact sub_le_self _ (by positivity)
  have mono (i j : ℕ) (hij : i ≤ j) : s i ⊆ s j :=
    fun P hp => (mem _ _).mpr (((mem _ _).mp hp).trans hij)
  suffices hp : HasProd (f h) (⨅ k, v k) from hp.tprod_eq.symm
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [Filter.eventually_ge_atTop (s h.natDegree)] with t ht
    let k := t.sup (fun P => P.val.natDegree)
    have sub : t ⊆ s (h.natDegree+k) := fun P hP => (mem _ _).mpr
      ((Finset.le_sup (f := fun P : I => P.val.natDegree) hP).trans (Nat.le_add_left _ _))
    apply lt_of_lt_of_le hb
    exact (ciInf_le bd k).trans (by unfold v; rw [pe]; exact drop _ _ ht sub)
  · intro b hb
    obtain ⟨k,hk⟩ := exists_lt_of_ciInf_lt hb
    filter_upwards [Filter.eventually_ge_atTop (s (h.natDegree+k))] with t ht
    unfold v at hk
    rw [pe] at hk
    exact lt_of_le_of_lt (drop _ _ (mono _ _ (Nat.le_add_right _ _)) ht) hk
