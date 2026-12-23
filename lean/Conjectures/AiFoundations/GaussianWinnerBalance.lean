import Mathlib

set_option maxHeartbeats 3200000 in
theorem Conjectures.AiFoundations.GaussianWinnerBalance : (by
  classical
  exact
    ∀ n : ℕ, ∀ e : Fin 4 ↪ Fin n, let w := fun x : Fin n → ℝ => Real.exp (-(∑ j, (x j)^2) / 2)
    ∀ i : Fin 4, 4 * (∫ x : Fin n → ℝ,
      if ∀ j : Fin 4, x (e j) ≤ x (e i) then w x else 0) = ∫ x : Fin n → ℝ, w x) := by
  classical
  intro n e w i
  let P (k : Fin 4) (x : Fin n → ℝ) := ∀ j : Fin 4, x (e j) ≤ x (e k)
  let g (k : Fin 4) (x : Fin n → ℝ) := if P k x then w x else 0
  have iw : MeasureTheory.Integrable w := by
    have h := MeasureTheory.Integrable.fintype_prod
      (μ:=fun _ : Fin n => MeasureTheory.volume (α:=ℝ))
      (f:=fun _ => fun z : ℝ => Real.exp (-(1/2:ℝ)*z^2))
      (fun _ => integrable_exp_neg_mul_sq (by norm_num))
    have eq : w = fun x => ∏ j, Real.exp (-(1/2:ℝ)*(x j)^2) := by
      funext x
      rw [← Real.exp_sum, ← Finset.mul_sum]
      unfold w
      congr 1
      ring
    rw [eq]
    exact h
  have ig (k : Fin 4) : MeasureTheory.Integrable (g k) := by
    have hm : MeasurableSet {x | P k x} := by
      unfold P
      rw [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro j
      exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    have hG : g k = Set.indicator {x | P k x} w := by
      funext x
      by_cases h : P k x <;> simp [g,Set.indicator,h]
    rw [hG]
    exact iw.indicator hm
  have tie : ∀ᵐ x : Fin n → ℝ, Function.Injective (fun j : Fin 4 => x (e j)) := by
    change ∀ᵐ x : Fin n → ℝ, ∀ j k : Fin 4, x (e j) = x (e k) → j=k
    refine MeasureTheory.ae_all_iff.mpr fun j => MeasureTheory.ae_all_iff.mpr fun k => ?_
    by_cases he : j=k
    · exact Filter.Eventually.of_forall fun _ _ => he
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) (e j) - LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) (e k)
    have ne : LinearMap.ker L ≠ ⊤ := by
      intro h
      let x : Fin n → ℝ := fun a => if a=e j then 1 else 0
      have m : x ∈ LinearMap.ker L := by rw [h];trivial
      have z := LinearMap.mem_ker.mp m
      simp [L,x,he,Ne.symm he,e.injective.eq_iff] at z
    have hn : ∀ᵐ x : Fin n → ℝ, x ∉ LinearMap.ker L :=
      MeasureTheory.ae_iff.mpr (by
        simp only [not_not]
        exact MeasureTheory.Measure.addHaar_submodule _ _ ne)
    exact hn.mono fun x hx eq => (hx (LinearMap.mem_ker.mpr (sub_eq_zero.mpr eq))).elim
  have symm (k : Fin 4) : (∫ x, g k x) = ∫ x, g i x := by
    let a := Equiv.swap (e i) (e k)
    let b := Equiv.swap i k
    let M := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) a
    have eq (x : Fin n → ℝ) (l : Fin n) : M x (a l) = x l :=
      Equiv.piCongrLeft_apply_apply (fun _ => ℝ) a x l
    have comm (j) : e (b j) = a (e j) := by
      unfold a b
      rw [Equiv.swap_apply_def,Equiv.swap_apply_def]
      simp only [e.injective.eq_iff]
      split_ifs <;> rfl
    rw [← (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin n => ℝ) a).integral_comp' (g k)]
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    have single : M x (e k) = x (e i) := by
      simpa only [a,Equiv.swap_apply_left] using eq x (e i)
    have hw : w (M x) = w x := by
      have e1 := Equiv.sum_comp a (fun l => (M x l)^2)
      simp only [eq] at e1
      unfold w
      rw [← e1]
    have hp : P k (M x) ↔ P i x := by
      unfold P
      constructor
      · intro h j
        simpa only [comm,eq,single] using h (b j)
      · intro h j
        obtain ⟨l,rfl⟩ := b.surjective j
        rw [comm,eq,single]
        exact h l
    change g k (M x) = g i x
    simp only [g,hp,hw]
  have sm : (∫ x, ∑ k, g k x) = ∫ x, w x := by
    apply MeasureTheory.integral_congr_ae
    refine tie.mono fun x hx => ?_
    obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ
      (fun k => x (e k)) Finset.univ_nonempty
    have im : P m x := fun k => hm k (Finset.mem_univ _)
    change (∑ k, g k x) = w x
    rw [Finset.sum_eq_single m]
    · exact ite_eq_left im
    · intro k _ hk
      exact ite_eq_right fun hh => hk (hx (le_antisymm (im k) (hh m)))
    · simp
  rw [MeasureTheory.integral_finsetSum _ (fun k _ => ig k)] at sm
  simp only [symm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at sm
  exact sm
