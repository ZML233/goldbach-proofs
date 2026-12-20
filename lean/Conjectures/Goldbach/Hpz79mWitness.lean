import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz79mWitness : (by
  classical
  exact
    ∀ (n : ℕ) (w b : ℕ → ℝ) (E : ℝ), 0 ≤ E → (∀ i < n, 0 < w i) →
    ((∃ s : ℕ → ℝ, (∑ i ∈ Finset.range n, w i * (s i)^2) ≤ E ∧
      ∀ i < n, b i ≤ ∑ j ∈ Finset.range (i+1), w j * s j) ↔
     (∀ a : ℕ → ℝ, (∀ i < n, 0 ≤ a i) →
      (max 0 (∑ i ∈ Finset.range n, a i * b i))^2 ≤
        E * ∑ j ∈ Finset.range n, w j * (∑ i ∈ Finset.Ico j n, a i)^2))) := by
  classical
  intro n w b E hE hw
  constructor
  · rintro ⟨s, hsE, hsbar⟩ a ha
    let A : ℕ → ℝ := fun j => ∑ i ∈ Finset.Ico j n, a i
    have hswap : (∑ i ∈ Finset.range n, a i * (∑ j ∈ Finset.range (i+1), w j * s j))
        = ∑ j ∈ Finset.range n, (w j * s j) * A j := by
      calc
        (∑ i ∈ Finset.range n, a i * (∑ j ∈ Finset.range (i+1), w j * s j))
          = ∑ i ∈ Finset.range n, a i * (∑ j ∈ Finset.range n, if j ≤ i then w j * s j else 0) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi' : i < n := Finset.mem_range.mp hi
              congr 1
              have hf : Finset.range (i+1) = (Finset.range n).filter (fun j => j ≤ i) := by
                ext j
                simp only [Finset.mem_range, Finset.mem_filter]
                omega
              rw [hf, Finset.sum_filter]
        _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a i * (if j ≤ i then w j * s j else 0) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mul_sum]
        _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, a i * (if j ≤ i then w j * s j else 0) := by
              rw [Finset.sum_comm]
        _ = ∑ j ∈ Finset.range n, (w j * s j) * ∑ i ∈ Finset.range n, if j ≤ i then a i else 0 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              by_cases hji : j ≤ i
              · simp only [hji, if_true]; ring
              · simp only [hji, if_false, mul_zero]
        _ = ∑ j ∈ Finset.range n, (w j * s j) * A j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              congr 1
              dsimp only [A]
              have hj' : j < n := Finset.mem_range.mp hj
              have hf : (Finset.range n).filter (fun i => j ≤ i) = Finset.Ico j n := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
                omega
              rw [← Finset.sum_filter, hf]
    let B : ℝ := ∑ i ∈ Finset.range n, a i * b i
    let H : ℝ := ∑ i ∈ Finset.range n, a i * (∑ j ∈ Finset.range (i+1), w j * s j)
    let Q : ℝ := ∑ j ∈ Finset.range n, w j * (A j)^2
    have hH_eq : H = ∑ j ∈ Finset.range n, (w j * s j) * A j := hswap
    have hQ_nonneg : 0 ≤ Q := by
      dsimp only [Q]
      refine Finset.sum_nonneg fun j hj => ?_
      exact mul_nonneg (le_of_lt (hw j (Finset.mem_range.mp hj))) (sq_nonneg _)
    have hBle : B ≤ H := by
      dsimp only [B, H]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      exact mul_le_mul_of_nonneg_left (hsbar i hi') (ha i hi')
    have hHsq : H^2 ≤ (∑ j ∈ Finset.range n, w j * (s j)^2) * Q := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
        (fun j => Real.sqrt (w j) * s j) (fun j => Real.sqrt (w j) * A j)
      have hL : (∑ j ∈ Finset.range n, (Real.sqrt (w j) * s j) * (Real.sqrt (w j) * A j))
          = ∑ j ∈ Finset.range n, (w j * s j) * A j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hwj : 0 < w j := hw j (Finset.mem_range.mp hj)
        have hsqrt : (Real.sqrt (w j))^2 = w j := Real.sq_sqrt (le_of_lt hwj)
        calc (Real.sqrt (w j) * s j) * (Real.sqrt (w j) * A j)
            = (Real.sqrt (w j))^2 * s j * A j := by ring
          _ = (w j * s j) * A j := by rw [hsqrt]
      have hR1 : (∑ j ∈ Finset.range n, (Real.sqrt (w j) * s j)^2)
          = ∑ j ∈ Finset.range n, w j * (s j)^2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hwj : 0 < w j := hw j (Finset.mem_range.mp hj)
        have hsqrt : (Real.sqrt (w j))^2 = w j := Real.sq_sqrt (le_of_lt hwj)
        calc (Real.sqrt (w j) * s j)^2 = (Real.sqrt (w j))^2 * (s j)^2 := by ring
          _ = w j * (s j)^2 := by rw [hsqrt]
      have hR2 : (∑ j ∈ Finset.range n, (Real.sqrt (w j) * A j)^2) = Q := by
        dsimp only [Q]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hwj : 0 < w j := hw j (Finset.mem_range.mp hj)
        have hsqrt : (Real.sqrt (w j))^2 = w j := Real.sq_sqrt (le_of_lt hwj)
        calc (Real.sqrt (w j) * A j)^2 = (Real.sqrt (w j))^2 * (A j)^2 := by ring
          _ = w j * (A j)^2 := by rw [hsqrt]
      rw [hL, hR1, hR2] at hcs
      rw [hH_eq]
      exact hcs
    have hHsq2 : H^2 ≤ E * Q := by
      have hSQ : (∑ j ∈ Finset.range n, w j * (s j)^2) * Q ≤ E * Q := by
        exact mul_le_mul_of_nonneg_right hsE hQ_nonneg
      exact le_trans hHsq hSQ
    by_cases hBpos : 0 < B
    · have hmax : max 0 B = B := max_eq_right (le_of_lt hBpos)
      rw [hmax]
      have hB2 : B^2 ≤ H^2 := by nlinarith [sq_nonneg (H - B), hBpos, hBle]
      exact le_trans hB2 hHsq2
    · have hBnonpos : B ≤ 0 := le_of_not_gt hBpos
      have hmax : max 0 B = 0 := max_eq_left hBnonpos
      rw [hmax, zero_pow two_ne_zero]
      exact mul_nonneg hE hQ_nonneg
  · intro Hdual
    let fn : (Fin n → ℝ) → ℕ → ℝ := fun x i => if hi : i < n then x ⟨i, hi⟩ else 0
    let Ef : (Fin n → ℝ) → ℝ := fun x => ∑ i ∈ Finset.range n, (fn x i - (if i = 0 then 0 else fn x (i - 1)))^2 / w i
    let Feas : Set (Fin n → ℝ) := {x | ∀ i : Fin n, b i.val ≤ x i}
    have hfn_cont : ∀ i, Continuous (fun x : Fin n → ℝ => fn x i) := by
      intro i
      by_cases hi : i < n
      · have hx : (fun x : Fin n → ℝ => fn x i) = fun x => x ⟨i, hi⟩ := by
          funext x; simp only [fn, hi, dif_pos]
        rw [hx]
        exact continuous_apply _
      · have hx : (fun x : Fin n → ℝ => fn x i) = fun _ => (0 : ℝ) := by
          funext x; dsimp only [fn]; rw [dif_neg hi]
        rw [hx]
        exact continuous_const
    have hEf_cont : Continuous Ef := by
      dsimp only [Ef]
      refine continuous_finsetSum _ fun i hi => ?_
      have h1 := hfn_cont i
      have h2 : Continuous (fun x : Fin n → ℝ => (if i = 0 then (0 : ℝ) else fn x (i - 1))) := by
        by_cases h0 : i = 0
        · simp only [h0, if_true]; exact continuous_const
        · simp only [h0, if_false]; exact hfn_cont (i - 1)
      exact Continuous.div_const (Continuous.pow (h1.sub h2) 2) _
    let B0 : ℝ := (∑ i ∈ Finset.range n, |b i|) + 1
    let x0 : Fin n → ℝ := fun _ => B0
    have hx0 : x0 ∈ Feas := by
      intro i
      have h1 : b i.val ≤ |b i.val| := le_abs_self _
      have h2 : |b i.val| ≤ ∑ j ∈ Finset.range n, |b j| := by
        exact Finset.single_le_sum (f := fun j => |b j|) (fun j hj => abs_nonneg _) (Finset.mem_range.mpr i.isLt)
      dsimp only [x0, B0, Feas]
      linarith
    have hEf_nonneg : ∀ x, 0 ≤ Ef x := by
      intro x
      dsimp only [Ef]
      refine Finset.sum_nonneg fun i hi => ?_
      exact div_nonneg (sq_nonneg _) (le_of_lt (hw i (Finset.mem_range.mp hi)))
    let M0 : ℝ := Ef x0
    have hM0 : 0 ≤ M0 := hEf_nonneg x0
    let W : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k + 1), w j
    have hWpos : ∀ k, k < n → 0 < W k := by
      intro k hk
      dsimp only [W]
      refine Finset.sum_pos (fun j hj => hw j ?_) ?_
      · have := Finset.mem_range.mp hj; omega
      · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
    let R : ℝ := 1 + ∑ k ∈ Finset.range n, Real.sqrt (M0 * W k)
    have hbound : ∀ x : Fin n → ℝ, Ef x ≤ M0 → ∀ i : Fin n, |x i| ≤ R := by
      intro x hxE i
      have hi : i.val < n := i.isLt
      let d : ℕ → ℝ := fun j => fn x j - (if j = 0 then 0 else fn x (j - 1))
      have hEf_eq : Ef x = ∑ j ∈ Finset.range n, d j^2 / w j := rfl
      have hWpos_i : 0 < W i.val := hWpos i.val hi
      have htitu := Finset.sq_sum_div_le_sum_sq_div (Finset.range (i.val + 1)) d
        (g := fun j => w j) (fun j hj => hw j (by have := Finset.mem_range.mp hj; omega))
      have htel : ∑ j ∈ Finset.range (i.val + 1), d j = fn x i.val := by
        let u : ℕ → ℝ := fun j => if j = 0 then 0 else fn x (j - 1)
        have hu : ∀ j, d j = u (j + 1) - u j := by
          intro j
          dsimp only [d, u]
          have hj1 : j + 1 ≠ 0 := by omega
          simp only [hj1, if_false, Nat.add_sub_cancel]
        calc ∑ j ∈ Finset.range (i.val + 1), d j
            = ∑ j ∈ Finset.range (i.val + 1), (u (j + 1) - u j) := by
              refine Finset.sum_congr rfl fun j hj => hu j
          _ = u (i.val + 1) - u 0 := Finset.sum_range_sub u (i.val + 1)
          _ = fn x i.val := by
              dsimp only [u]
              simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel, sub_zero]
      have hle_sum : (∑ j ∈ Finset.range (i.val + 1), d j^2 / w j) ≤ Ef x := by
        rw [hEf_eq]
        have hsubset : Finset.range (i.val + 1) ⊆ Finset.range n := by
          intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
        refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
        intro j hjn hjs
        exact div_nonneg (sq_nonneg _) (le_of_lt (hw j (Finset.mem_range.mp hjn)))
      have hsqdiv : (fn x i.val)^2 / W i.val ≤ Ef x := by
        have ht := htitu
        dsimp only [W]
        rw [htel] at ht
        exact le_trans ht hle_sum
      have hsq_le : (fn x i.val)^2 ≤ M0 * W i.val := by
        have h1 := (div_le_iff₀ hWpos_i).mp hsqdiv
        nlinarith
      have hfnAbs : |fn x i.val| ≤ Real.sqrt (M0 * W i.val) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq_le
      have hxeq : x i = fn x i.val := by
        simp only [fn, hi, dif_pos]
      have hterm : Real.sqrt (M0 * W i.val) ≤ ∑ k ∈ Finset.range n, Real.sqrt (M0 * W k) := by
        exact Finset.single_le_sum (f := fun k => Real.sqrt (M0 * W k)) (fun k hk => Real.sqrt_nonneg _) (Finset.mem_range.mpr hi)
      rw [hxeq]
      dsimp only [R]
      linarith
    let S : Set (Fin n → ℝ) := {x | x ∈ Feas ∧ Ef x ≤ M0}
    have hSsub : S ⊆ Set.pi Set.univ (fun i : Fin n => Set.Icc (-R) R) := by
      intro x hx i hi
      have hab := hbound x hx.2 i
      exact ⟨(abs_le.mp hab).1, (abs_le.mp hab).2⟩
    have hFeas_closed : IsClosed Feas := by
      have hfeq : Feas = ⋂ i : Fin n, {x : Fin n → ℝ | b i.val ≤ x i} := by
        ext x; simp only [Feas, Set.mem_setOf_eq, Set.mem_iInter]
      rw [hfeq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hSclosed : IsClosed S := by
      have h1 : IsClosed {x : Fin n → ℝ | Ef x ≤ M0} := isClosed_le hEf_cont continuous_const
      have h2 : S = Feas ∩ {x : Fin n → ℝ | Ef x ≤ M0} := by ext x; simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq]
      rw [h2]
      exact hFeas_closed.inter h1
    have hSne : S.Nonempty := ⟨x0, hx0, le_rfl⟩
    have hKcompact : IsCompact (Set.pi Set.univ (fun i : Fin n => Set.Icc (-R) R)) := isCompact_univ_pi fun _ => isCompact_Icc
    have hScompact : IsCompact S := hKcompact.of_isClosed_subset hSclosed hSsub
    obtain ⟨xstar, hxstar, hminS⟩ := hScompact.exists_isMinOn hSne hEf_cont.continuousOn
    have hmin : ∀ y : Fin n → ℝ, y ∈ Feas → Ef xstar ≤ Ef y := by
      intro y hy
      by_cases hyE : Ef y ≤ M0
      · exact hminS ⟨hy, hyE⟩
      · have h1 : Ef xstar ≤ M0 := hxstar.2
        linarith
    let slope : ℕ → ℝ := fun j => (fn xstar j - (if j = 0 then 0 else fn xstar (j - 1))) / w j
    let g : ℕ → ℝ := fun j => slope j - (if j + 1 < n then slope (j + 1) else 0)
    let cst : ℕ → ℝ := fun j => 1 / w j + (if j + 1 < n then 1 / w (j + 1) else 0)
    have hcpos : ∀ j, j < n → 0 < cst j := by
      intro j hj
      dsimp only [cst]
      have h1 : 0 < 1 / w j := one_div_pos.mpr (hw j hj)
      by_cases hnext : j + 1 < n
      · rw [if_pos hnext]
        have h2 : 0 < 1 / w (j + 1) := one_div_pos.mpr (hw (j + 1) hnext)
        linarith
      · rw [if_neg hnext]
        linarith
    have hfn_update : ∀ (i : Fin n) (t : ℝ) (j : ℕ),
        fn (Function.update xstar i (xstar i + t)) j = fn xstar j + (if j = i.val then t else 0) := by
      intro i t j
      dsimp only [fn]
      by_cases hj : j < n
      · simp only [hj, dif_pos]
        by_cases hji : j = i.val
        · have hfin : (⟨j, hj⟩ : Fin n) = i := Fin.ext hji
          rw [if_pos hji, hfin]
          simp
        · have hne : (⟨j, hj⟩ : Fin n) ≠ i := by intro h; exact hji (congrArg Fin.val h)
          have hup : (Function.update xstar i (xstar i + t)) ⟨j, hj⟩ = xstar ⟨j, hj⟩ := by
            simp only [Function.update_apply, hne, if_false]
          rw [if_neg hji, add_zero]
          exact hup
      · have hji : j ≠ i.val := by omega
        simp only [hj, dif_neg, not_false_eq_true, hji, if_false, add_zero]
    have hEf_update : ∀ (i : Fin n) (t : ℝ),
        Ef (Function.update xstar i (xstar i + t)) = Ef xstar + 2 * g i.val * t + cst i.val * t^2 := by
      intro i t
      let y : Fin n → ℝ := Function.update xstar i (xstar i + t)
      let T : (Fin n → ℝ) → ℕ → ℝ := fun x j => (fn x j - (if j = 0 then 0 else fn x (j - 1)))^2 / w j
      let Δ : ℕ → ℝ := fun j => T y j - T xstar j
      have hΔzero : ∀ j, j ∈ Finset.range n → j ≠ i.val → j ≠ i.val + 1 → Δ j = 0 := by
        intro j hj hji hjnext
        have h1 : fn y j = fn xstar j := by
          have := hfn_update i t j
          simpa [y, hji] using this
        have h2 : (if j = 0 then 0 else fn y (j - 1)) = (if j = 0 then 0 else fn xstar (j - 1)) := by
          by_cases h0 : j = 0
          · simp only [h0, if_true]
          · have hj1 : j - 1 ≠ i.val := by omega
            have := hfn_update i t (j - 1)
            simp only [hj1, if_false, add_zero] at this
            simp only [h0, if_false]
            exact this
        dsimp only [Δ, T]
        rw [h1, h2]
        ring
      have hΔi : Δ i.val = 2 * slope i.val * t + (1 / w i.val) * t^2 := by
        have hfi : fn y i.val = fn xstar i.val + t := by
          have := hfn_update i t i.val
          simpa [y] using this
        have hprev : (if i.val = 0 then 0 else fn y (i.val - 1)) = (if i.val = 0 then 0 else fn xstar (i.val - 1)) := by
          by_cases h0 : i.val = 0
          · simp only [h0, if_true]
          · have hj1 : i.val - 1 ≠ i.val := by omega
            have := hfn_update i t (i.val - 1)
            simp only [hj1, if_false, add_zero] at this
            simp only [h0, if_false]
            exact this
        dsimp only [Δ, T]
        rw [hfi, hprev]
        dsimp only [slope]
        have hwne : w i.val ≠ 0 := (hw i.val i.isLt).ne'
        field_simp [hwne]
        ring
      have hΔnext : ∀ hnext : i.val + 1 < n,
          Δ (i.val + 1) = -2 * slope (i.val + 1) * t + (1 / w (i.val + 1)) * t^2 := by
        intro hnext
        have hfi : fn y (i.val + 1) = fn xstar (i.val + 1) := by
          have := hfn_update i t (i.val + 1)
          have hne : i.val + 1 ≠ i.val := by omega
          simpa [y, hne] using this
        have hprev : (if i.val + 1 = 0 then 0 else fn y (i.val + 1 - 1)) = fn xstar i.val + t := by
          have h0 : i.val + 1 ≠ 0 := by omega
          have hsub : i.val + 1 - 1 = i.val := by omega
          simp only [h0, if_false, hsub]
          have := hfn_update i t i.val
          simpa [y] using this
        dsimp only [Δ, T]
        rw [hfi, hprev]
        have hsub : i.val + 1 - 1 = i.val := by omega
        dsimp only [slope]
        simp only [Nat.succ_ne_zero, if_false, hsub]
        have hwne : w (i.val + 1) ≠ 0 := (hw (i.val + 1) hnext).ne'
        field_simp [hwne]
        ring
      have hsumΔ : Ef y - Ef xstar = ∑ j ∈ Finset.range n, Δ j := by
        dsimp only [Ef, Δ, T]
        rw [Finset.sum_sub_distrib]
      have hmem : i.val ∈ Finset.range n := Finset.mem_range.mpr i.isLt
      let Er := (Finset.range n).erase i.val
      have hErsum : ∑ j ∈ Er, Δ j = if h : i.val + 1 < n then Δ (i.val + 1) else 0 := by
        by_cases h : i.val + 1 < n
        · rw [dif_pos h]
          refine Finset.sum_eq_single (i.val + 1) ?_ ?_
          · intro j hj hne
            have hjlt : j < n := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
            have hji : j ≠ i.val := (Finset.mem_erase.mp hj).1
            exact hΔzero j (Finset.mem_range.mpr hjlt) hji hne
          · intro hnot
            exfalso
            apply hnot
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr h⟩
        · rw [dif_neg h]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt : j < n := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
          have hji : j ≠ i.val := (Finset.mem_erase.mp hj).1
          have hjne : j ≠ i.val + 1 := by omega
          exact hΔzero j (Finset.mem_range.mpr hjlt) hji hjne
      have hΔsum : ∑ j ∈ Finset.range n, Δ j = Δ i.val + (if h : i.val + 1 < n then Δ (i.val + 1) else 0) := by
        rw [← Finset.add_sum_erase (Finset.range n) Δ hmem]
        rw [show (Finset.range n).erase i.val = Er from rfl, hErsum]
      have hcombine : Ef y = Ef xstar + (Δ i.val + (if h : i.val + 1 < n then Δ (i.val + 1) else 0)) := by
        have h := hsumΔ
        rw [hΔsum] at h
        linarith
      rw [hcombine, hΔi]
      by_cases hnext : i.val + 1 < n
      · rw [dif_pos hnext, hΔnext hnext]
        dsimp only [g, cst]
        rw [if_pos hnext, if_pos hnext]
        ring
      · rw [dif_neg hnext]
        dsimp only [g, cst]
        rw [if_neg hnext, if_neg hnext]
        ring
    have hfeas_up : ∀ (i : Fin n) (t : ℝ), 0 ≤ t → Function.update xstar i (xstar i + t) ∈ Feas := by
      intro i t ht j
      by_cases hji : j = i
      · subst hji
        have hup : (Function.update xstar j (xstar j + t)) j = xstar j + t := by simp
        rw [hup]
        have h1 := hxstar.1 j
        linarith
      · have hup : (Function.update xstar i (xstar i + t)) j = xstar j := by
          simp only [Function.update_apply, hji, if_false]
        rw [hup]
        exact hxstar.1 j
    have hfeas_small : ∀ (i : Fin n) (t : ℝ), |t| < xstar i - b i.val → Function.update xstar i (xstar i + t) ∈ Feas := by
      intro i t ht j
      by_cases hji : j = i
      · subst hji
        have hup : (Function.update xstar j (xstar j + t)) j = xstar j + t := by simp
        rw [hup]
        have hab := (abs_lt.mp ht).1
        linarith
      · have hup : (Function.update xstar i (xstar i + t)) j = xstar j := by
          simp only [Function.update_apply, hji, if_false]
        rw [hup]
        exact hxstar.1 j
    have hg_props : ∀ i : Fin n, 0 ≤ g i.val ∧ (g i.val ≠ 0 → xstar i = b i.val) := by
      intro i
      have hi := i.isLt
      have hc := hcpos i.val hi
      have hcne : cst i.val ≠ 0 := hc.ne'
      by_cases hact : xstar i = b i.val
      · have hg_nonneg : 0 ≤ g i.val := by
          by_contra hnegnot
          have hneg : g i.val < 0 := lt_of_not_ge hnegnot
          let t : ℝ := - g i.val / cst i.val
          have htpos : 0 < t := div_pos (by linarith) hc
          have hyfeas : Function.update xstar i (xstar i + t) ∈ Feas := hfeas_up i t (le_of_lt htpos)
          have hle := hmin (Function.update xstar i (xstar i + t)) hyfeas
          have hupd := hEf_update i t
          have hdiffneg : 2 * g i.val * t + cst i.val * t^2 < 0 := by
            have hg2pos : 0 < (g i.val)^2 := sq_pos_of_ne_zero (ne_of_lt hneg)
            have heq : 2 * g i.val * t + cst i.val * t^2 = - (g i.val)^2 / cst i.val := by
              dsimp only [t]
              field_simp [hcne]
              ring
            rw [heq]
            have hpos : 0 < (g i.val)^2 / cst i.val := div_pos hg2pos hc
            rw [neg_div]
            exact neg_lt_zero.mpr hpos
          linarith [hle, hupd, hdiffneg]
        exact ⟨hg_nonneg, fun _ => hact⟩
      · have hgt : b i.val < xstar i := lt_of_le_of_ne (hxstar.1 i) (Ne.symm hact)
        have hdelta : 0 < xstar i - b i.val := sub_pos.mpr hgt
        have hg0 : g i.val = 0 := by
          by_contra hgne
          let δ : ℝ := xstar i - b i.val
          let s : ℝ := min (1 / cst i.val) (δ / (|g i.val| + 1))
          have hs1pos : 0 < 1 / cst i.val := one_div_pos.mpr hc
          have hs2pos : 0 < δ / (|g i.val| + 1) := div_pos hdelta (by positivity)
          have hspos : 0 < s := lt_min hs1pos hs2pos
          have hsle1 : s ≤ 1 / cst i.val := min_le_left _ _
          have hsle2 : s ≤ δ / (|g i.val| + 1) := min_le_right _ _
          let t : ℝ := - g i.val * s
          have hcsle : cst i.val * s ≤ 1 := by
            have hmul := mul_le_mul_of_nonneg_left hsle1 (le_of_lt hc)
            have hc1 : cst i.val * (1 / cst i.val) = 1 := by field_simp [hcne]
            linarith
          have htabs : |t| < δ := by
            have htabs_eq : |t| = |g i.val| * s := by
              dsimp only [t]
              rw [abs_mul, abs_neg, abs_of_pos hspos]
            rw [htabs_eq]
            have hglt : |g i.val| * s ≤ |g i.val| * (δ / (|g i.val| + 1)) := mul_le_mul_of_nonneg_left hsle2 (abs_nonneg _)
            have hlt : |g i.val| * (δ / (|g i.val| + 1)) < δ := by
              have hpos : 0 < |g i.val| + 1 := by positivity
              rw [← mul_div_assoc, div_lt_iff₀ hpos]
              nlinarith [abs_nonneg (g i.val), hdelta]
            linarith
          have hyfeas : Function.update xstar i (xstar i + t) ∈ Feas := hfeas_small i t htabs
          have hle := hmin (Function.update xstar i (xstar i + t)) hyfeas
          have hupd := hEf_update i t
          have hnegdiff : 2 * g i.val * t + cst i.val * t^2 < 0 := by
            have heq : 2 * g i.val * t + cst i.val * t^2 = (g i.val)^2 * s * (cst i.val * s - 2) := by
              dsimp only [t]
              ring
            rw [heq]
            have hg2pos : 0 < (g i.val)^2 := sq_pos_of_ne_zero hgne
            have hcs2 : cst i.val * s - 2 ≤ -1 := by linarith
            have hprodpos : 0 < (g i.val)^2 * s := mul_pos hg2pos hspos
            nlinarith
          linarith [hle, hupd, hnegdiff]
        constructor
        · rw [hg0]
        · intro hne; exact absurd hne (by rw [hg0]; norm_num)
    let a : ℕ → ℝ := fun i => if hi : i < n then g i else 0
    have ha_nonneg : ∀ i < n, 0 ≤ a i := by
      intro i hi
      dsimp only [a]
      rw [dif_pos hi]
      exact (hg_props ⟨i, hi⟩).1
    have ha_contact : ∀ i : Fin n, a i.val ≠ 0 → xstar i = b i.val := by
      intro i hne
      have h := (hg_props i).2 ?_
      · exact h
      · intro hg0
        apply hne
        dsimp only [a]
        rw [dif_pos i.isLt]
        exact hg0
    have hsum_contact : ∑ i ∈ Finset.range n, a i * b i = ∑ i ∈ Finset.range n, a i * fn xstar i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      by_cases hzero : a i = 0
      · simp only [hzero, zero_mul]
      · have hcont : xstar ⟨i, hi'⟩ = b i := ha_contact ⟨i, hi'⟩ hzero
        have hfn : fn xstar i = xstar ⟨i, hi'⟩ := by
          dsimp only [fn]
          rw [dif_pos hi']
        rw [hfn, hcont]
    have hdecomp : ∀ i, i < n → fn xstar i = ∑ j ∈ Finset.range (i + 1), w j * slope j := by
      intro i hi
      let d : ℕ → ℝ := fun j => fn xstar j - (if j = 0 then 0 else fn xstar (j - 1))
      let u : ℕ → ℝ := fun j => if j = 0 then 0 else fn xstar (j - 1)
      have hd : ∀ j, d j = u (j + 1) - u j := by
        intro j
        dsimp only [d, u]
        have hj1 : j + 1 ≠ 0 := by omega
        simp only [hj1, if_false, Nat.add_sub_cancel]
      have htel : ∑ j ∈ Finset.range (i + 1), d j = fn xstar i := by
        calc ∑ j ∈ Finset.range (i + 1), d j = ∑ j ∈ Finset.range (i + 1), (u (j + 1) - u j) := by
              refine Finset.sum_congr rfl fun j hj => hd j
          _ = u (i + 1) - u 0 := Finset.sum_range_sub u (i + 1)
          _ = fn xstar i := by
              dsimp only [u]
              simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel, sub_zero]
      have hmul : ∀ j < n, w j * slope j = d j := by
        intro j hj
        dsimp only [d, slope]
        have hwne : w j ≠ 0 := (hw j hj).ne'
        field_simp [hwne]
      rw [← htel]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < n := by have := Finset.mem_range.mp hj; omega
      exact (hmul j hjlt).symm
    let sv : ℕ → ℝ := fun j => if hj : j < n then slope j else 0
    have ha_sv : ∀ i, a i = sv i - sv (i + 1) := by
      intro i
      dsimp only [a, sv, g]
      by_cases hi : i < n
      · have hsv_i : (if hj : i < n then slope i else 0) = slope i := dif_pos hi
        have hg_i : (if hi : i < n then slope i - (if i + 1 < n then slope (i + 1) else 0) else 0) = slope i - (if i + 1 < n then slope (i + 1) else 0) := dif_pos hi
        rw [hg_i]
        by_cases hnext : i + 1 < n
        · have hsv_n : (if hj : i + 1 < n then slope (i + 1) else 0) = slope (i + 1) := dif_pos hnext
          rw [hsv_i, hsv_n, if_pos hnext]
        · have hsv_n : (if hj : i + 1 < n then slope (i + 1) else 0) = 0 := dif_neg hnext
          rw [hsv_i, hsv_n, if_neg hnext, sub_zero]
      · have hsv_i : (if hj : i < n then slope i else 0) = 0 := dif_neg hi
        have hnot : ¬ i + 1 < n := by omega
        have hsv_n : (if hj : i + 1 < n then slope (i + 1) else 0) = 0 := dif_neg hnot
        have hg_i : (if hi : i < n then slope i - (if i + 1 < n then slope (i + 1) else 0) else 0) = 0 := dif_neg hi
        rw [hg_i, hsv_i, hsv_n, sub_self]
    have hsum_a_slope : ∀ j < n, ∑ i ∈ Finset.Ico j n, a i = slope j := by
      intro j hj
      have hmn : j ≤ n := le_of_lt hj
      have hprefix : ∀ m, ∑ i ∈ Finset.range m, a i = sv 0 - sv m := by
        intro m
        have hsubst : ∑ i ∈ Finset.range m, a i = ∑ i ∈ Finset.range m, (sv i - sv (i + 1)) := by
          refine Finset.sum_congr rfl fun i hi => ha_sv i
        rw [hsubst]
        have hsr := Finset.sum_range_sub sv m
        calc ∑ i ∈ Finset.range m, (sv i - sv (i + 1)) = - ∑ i ∈ Finset.range m, (sv (i + 1) - sv i) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i hi => by ring
          _ = -(sv m - sv 0) := by rw [hsr]
          _ = sv 0 - sv m := by ring
      rw [Finset.sum_Ico_eq_sub _ hmn, hprefix n, hprefix j]
      have hsv0 : sv 0 = slope 0 := by dsimp only [sv]; rw [dif_pos (by omega)]
      have hsvn : sv n = 0 := by dsimp only [sv]; rw [dif_neg (lt_irrefl n)]
      have hsvj : sv j = slope j := by dsimp only [sv]; rw [dif_pos hj]
      rw [hsv0, hsvn, hsvj]
      ring
    have hswap2 : (∑ i ∈ Finset.range n, a i * (∑ j ∈ Finset.range (i + 1), w j * slope j))
        = ∑ j ∈ Finset.range n, (w j * slope j) * (∑ i ∈ Finset.Ico j n, a i) := by
      calc
        (∑ i ∈ Finset.range n, a i * (∑ j ∈ Finset.range (i + 1), w j * slope j))
          = ∑ i ∈ Finset.range n, a i * (∑ j ∈ Finset.range n, if j ≤ i then w j * slope j else 0) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi' : i < n := Finset.mem_range.mp hi
              congr 1
              have hf : Finset.range (i + 1) = (Finset.range n).filter (fun j => j ≤ i) := by
                ext j
                simp only [Finset.mem_range, Finset.mem_filter]
                omega
              rw [hf, Finset.sum_filter]
        _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a i * (if j ≤ i then w j * slope j else 0) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mul_sum]
        _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, a i * (if j ≤ i then w j * slope j else 0) := by
              rw [Finset.sum_comm]
        _ = ∑ j ∈ Finset.range n, (w j * slope j) * ∑ i ∈ Finset.range n, if j ≤ i then a i else 0 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              by_cases hji : j ≤ i
              · simp only [hji, if_true]; ring
              · simp only [hji, if_false, mul_zero]
        _ = ∑ j ∈ Finset.range n, (w j * slope j) * (∑ i ∈ Finset.Ico j n, a i) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              congr 1
              have hj' : j < n := Finset.mem_range.mp hj
              have hf : (Finset.range n).filter (fun i => j ≤ i) = Finset.Ico j n := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
                omega
              rw [← Finset.sum_filter, hf]
    have hsum_hx : ∑ i ∈ Finset.range n, a i * fn xstar i = ∑ j ∈ Finset.range n, w j * (slope j)^2 := by
      calc ∑ i ∈ Finset.range n, a i * fn xstar i
          = ∑ i ∈ Finset.range n, a i * (∑ j ∈ Finset.range (i + 1), w j * slope j) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hdecomp i (Finset.mem_range.mp hi)]
        _ = ∑ j ∈ Finset.range n, (w j * slope j) * (∑ i ∈ Finset.Ico j n, a i) := hswap2
        _ = ∑ j ∈ Finset.range n, w j * (slope j)^2 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [hsum_a_slope j (Finset.mem_range.mp hj)]
              ring
    have hsum_slope_E : ∑ j ∈ Finset.range n, w j * (slope j)^2 = Ef xstar := by
      dsimp only [Ef]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := Finset.mem_range.mp hj
      dsimp only [slope]
      have hwne : w j ≠ 0 := (hw j hj').ne'
      field_simp [hwne]
    have hB_eq : ∑ i ∈ Finset.range n, a i * b i = Ef xstar := by
      rw [hsum_contact, hsum_hx, hsum_slope_E]
    have hEfs_nonneg : 0 ≤ Ef xstar := hEf_nonneg xstar
    have hdual := Hdual a ha_nonneg
    have hR : ∑ j ∈ Finset.range n, w j * (∑ i ∈ Finset.Ico j n, a i)^2 = ∑ j ∈ Finset.range n, w j * (slope j)^2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hsum_a_slope j (Finset.mem_range.mp hj)]
    rw [hB_eq, hR, hsum_slope_E, max_eq_right hEfs_nonneg] at hdual
    have hEfs_le : Ef xstar ≤ E := by
      by_cases hzero : Ef xstar = 0
      · rw [hzero]; exact hE
      · have hpos : 0 < Ef xstar := lt_of_le_of_ne hEfs_nonneg (Ne.symm hzero)
        nlinarith [hdual, hpos]
    refine ⟨slope, ?_, ?_⟩
    · rw [hsum_slope_E]; exact hEfs_le
    · intro i hi
      have hx := hxstar.1 ⟨i, hi⟩
      have hfn : fn xstar i = xstar ⟨i, hi⟩ := by
        dsimp only [fn]; rw [dif_pos hi]
      rw [← hdecomp i hi, hfn]
      exact hx
