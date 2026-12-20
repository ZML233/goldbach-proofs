import Mathlib

open Finset

private lemma cross_sum_gen (s t : Finset ℕ) (u x : ℕ → ℝ) :
    (∑ T ∈ (s ∩ t).powerset,
      (∏ p ∈ T, (1 - u p)) *
      (∏ p ∈ (s ∩ t).filter (fun p => p ∉ T), u p) *
      (∏ p ∈ (T ∪ (s.filter fun p => p ∉ t) ∪ (t.filter fun p => p ∉ s)), x p))
    = (∏ p ∈ s.filter (fun p => p ∉ t), x p) *
      (∏ p ∈ t.filter (fun p => p ∉ s), x p) *
      (∏ p ∈ s ∩ t, ((1 - u p) * x p + u p)) := by
  classical
  have hprod : ∀ T ∈ (s ∩ t).powerset,
      (∏ p ∈ (T ∪ (s.filter fun p => p ∉ t) ∪ (t.filter fun p => p ∉ s)), x p)
      = (∏ p ∈ T, x p) * (∏ p ∈ (s.filter fun p => p ∉ t), x p) *
        (∏ p ∈ (t.filter fun p => p ∉ s), x p) := by
    intro T hT
    have hTsub : T ⊆ s ∩ t := Finset.mem_powerset.mp hT
    have h1 : Disjoint T (s.filter fun p => p ∉ t) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      have ha' := hTsub ha
      simp only [Finset.mem_inter] at ha'
      simp only [Finset.mem_filter] at hb
      exact hb.2 ha'.2
    have h2 : Disjoint (T ∪ (s.filter fun p => p ∉ t)) (t.filter fun p => p ∉ s) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_union, Finset.mem_filter] at ha hb
      rcases ha with ha | ha
      · have ha' := hTsub ha
        simp only [Finset.mem_inter] at ha'
        exact hb.2 ha'.1
      · exact hb.2 ha.1
    rw [Finset.prod_union h2, Finset.prod_union h1]
  have hstep1 :
      (∑ T ∈ (s ∩ t).powerset,
        (∏ p ∈ T, (1 - u p)) *
        (∏ p ∈ (s ∩ t).filter (fun p => p ∉ T), u p) *
        (∏ p ∈ (T ∪ (s.filter fun p => p ∉ t) ∪ (t.filter fun p => p ∉ s)), x p))
      = (∏ p ∈ (s.filter fun p => p ∉ t), x p) *
        (∏ p ∈ (t.filter fun p => p ∉ s), x p) *
        ∑ T ∈ (s ∩ t).powerset,
          ((∏ p ∈ T, (1 - u p)) * (∏ p ∈ T, x p)) *
          (∏ p ∈ (s ∩ t).filter (fun p => p ∉ T), u p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [hprod T hT]
    ring
  have hstep2 :
      (∑ T ∈ (s ∩ t).powerset,
          ((∏ p ∈ T, (1 - u p)) * (∏ p ∈ T, x p)) *
          (∏ p ∈ (s ∩ t).filter (fun p => p ∉ T), u p))
      = ∑ T ∈ (s ∩ t).powerset,
          (∏ p ∈ T, ((1 - u p) * x p)) * (∏ p ∈ (s ∩ t) \ T, u p) := by
    apply Finset.sum_congr rfl
    intro T hT
    have hfil : (s ∩ t).filter (fun p => p ∉ T) = (s ∩ t) \ T := by
      rw [Finset.sdiff_eq_filter]
    rw [hfil, ← Finset.prod_mul_distrib]
  have hstep3 :
      (∑ T ∈ (s ∩ t).powerset,
          (∏ p ∈ T, ((1 - u p) * x p)) * (∏ p ∈ (s ∩ t) \ T, u p))
      = ∏ p ∈ s ∩ t, ((1 - u p) * x p + u p) := by
    rw [Finset.prod_add (s := s ∩ t) (f := fun p => (1 - u p) * x p) (g := fun p => u p)]
  rw [hstep1, hstep2, hstep3]

private lemma cross_identity (s t : Finset ℕ) (F : ℕ → Finset ℕ) (u : ℕ → ℝ) (i : ℕ) :
    (∑ T ∈ (s ∩ t).powerset,
      (∏ p ∈ T, (1 - u p)) *
      (∏ p ∈ (s ∩ t).filter (fun p => p ∉ T), u p) *
      (∏ p ∈ (T ∪ (s.filter fun p => p ∉ t) ∪ (t.filter fun p => p ∉ s)),
        (if p ∈ F i then -(u p) else 1)))
    = (∏ p ∈ s, (if p ∈ F i then -(u p) else 1)) *
      (∏ p ∈ t, (if p ∈ F i then -(u p) else 1)) := by
  classical
  rw [cross_sum_gen s t u (fun p => if p ∈ F i then -(u p) else 1)]
  have hpt : ∀ p : ℕ,
      (1 - u p) * (if p ∈ F i then -(u p) else 1) + u p
      = (if p ∈ F i then -(u p) else 1) * (if p ∈ F i then -(u p) else 1) := by
    intro p
    by_cases hp : p ∈ F i
    · simp only [hp, ite_true]
      ring
    · simp only [hp, ite_false]
      ring
  rw [Finset.prod_congr rfl (fun p _ => hpt p), Finset.prod_mul_distrib]
  have hTP : Disjoint (s ∩ t) (s.filter (fun p => p ∉ t)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_inter] at ha
    simp only [Finset.mem_filter] at hb
    exact hb.2 ha.2
  have hTQ : Disjoint (s ∩ t) (t.filter (fun p => p ∉ s)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_inter] at ha
    simp only [Finset.mem_filter] at hb
    exact hb.2 ha.1
  have hs_eq : (s ∩ t) ∪ (s.filter (fun p => p ∉ t)) = s := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
    tauto
  have ht_eq : (s ∩ t) ∪ (t.filter (fun p => p ∉ s)) = t := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
    tauto
  have hs : (∏ p ∈ s, (if p ∈ F i then -(u p) else 1))
      = (∏ p ∈ s ∩ t, (if p ∈ F i then -(u p) else 1)) *
        (∏ p ∈ s.filter (fun p => p ∉ t), (if p ∈ F i then -(u p) else 1)) := by
    calc (∏ p ∈ s, (if p ∈ F i then -(u p) else 1))
        = ∏ p ∈ (s ∩ t) ∪ (s.filter (fun p => p ∉ t)),
            (if p ∈ F i then -(u p) else 1) := by rw [hs_eq]
      _ = _ := Finset.prod_union hTP
  have ht : (∏ p ∈ t, (if p ∈ F i then -(u p) else 1))
      = (∏ p ∈ s ∩ t, (if p ∈ F i then -(u p) else 1)) *
        (∏ p ∈ t.filter (fun p => p ∉ s), (if p ∈ F i then -(u p) else 1)) := by
    calc (∏ p ∈ t, (if p ∈ F i then -(u p) else 1))
        = ∏ p ∈ (s ∩ t) ∪ (t.filter (fun p => p ∉ s)),
            (if p ∈ F i then -(u p) else 1) := by rw [ht_eq]
      _ = _ := Finset.prod_union hTQ
  rw [hs, ht]
  ring

private lemma quad_bound {n : ℕ} (R : Fin n → Fin n → ℝ) (d w : Fin n → ℝ)
    (hsym : ∀ i j, R i j = R j i)
    (hR : ∀ i, R i i + (∑ j ∈ Finset.univ.erase i, |R i j|) ≤ d i) :
    (∑ i, ∑ j, w i * w j * R i j) ≤ ∑ i, d i * (w i) ^ 2 := by
  classical
  have hswap : (∑ i, ∑ j, w j ^ 2 * |R i j|) = ∑ i, ∑ j, w i ^ 2 * |R i j| := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
  have hP : 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, |w i| * |w j| * |R i j|)
      ≤ (∑ i, ∑ j ∈ Finset.univ.erase i, w i ^ 2 * |R i j|)
        + (∑ i, ∑ j ∈ Finset.univ.erase i, w j ^ 2 * |R i j|) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have h1 : 0 ≤ |R i j| := abs_nonneg _
    have h2 : 2 * |w i| * |w j| ≤ w i ^ 2 + w j ^ 2 := by
      nlinarith [sq_abs (w i), sq_abs (w j), sq_nonneg (|w i| - |w j|)]
    calc 2 * (|w i| * |w j| * |R i j|)
        = (2 * |w i| * |w j|) * |R i j| := by ring
      _ ≤ (w i ^ 2 + w j ^ 2) * |R i j| := mul_le_mul_of_nonneg_right h2 h1
      _ = w i ^ 2 * |R i j| + w j ^ 2 * |R i j| := by ring
  have hexp : ∀ (f : Fin n → Fin n → ℝ),
      (∑ i, ∑ j ∈ Finset.univ.erase i, f i j)
        = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
    intro f
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_erase_eq_sub (f := fun j => f i j) (Finset.mem_univ i)
  have hBA : (∑ i, ∑ j ∈ Finset.univ.erase i, w j ^ 2 * |R i j|)
      = ∑ i, ∑ j ∈ Finset.univ.erase i, w i ^ 2 * |R i j| := by
    rw [hexp (fun i j => w j ^ 2 * |R i j|),
      hexp (fun i j => w i ^ 2 * |R i j|), hswap]
  have hPA : (∑ i, ∑ j ∈ Finset.univ.erase i, |w i| * |w j| * |R i j|)
      ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, w i ^ 2 * |R i j| := by
    rw [hBA] at hP
    linarith
  have hoff : (∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * R i j)
      ≤ ∑ i, w i ^ 2 * ∑ j ∈ Finset.univ.erase i, |R i j| := by
    calc (∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * R i j)
        ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, |w i| * |w j| * |R i j| := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          calc w i * w j * R i j ≤ |w i * w j * R i j| := le_abs_self _
            _ = |w i| * |w j| * |R i j| := by rw [abs_mul, abs_mul]
      _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, w i ^ 2 * |R i j| := hPA
      _ = ∑ i, w i ^ 2 * ∑ j ∈ Finset.univ.erase i, |R i j| := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
  calc (∑ i, ∑ j, w i * w j * R i j)
      = ∑ i, (w i * w i * R i i +
          ∑ j ∈ Finset.univ.erase i, w i * w j * R i j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.add_sum_erase Finset.univ (fun j => w i * w j * R i j)
          (Finset.mem_univ i)).symm
    _ = ∑ i, w i * w i * R i i +
          ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * R i j := by
        rw [Finset.sum_add_distrib]
    _ ≤ ∑ i, w i * w i * R i i +
          ∑ i, w i ^ 2 * ∑ j ∈ Finset.univ.erase i, |R i j| := by
        linarith
    _ = ∑ i, w i ^ 2 * (R i i + ∑ j ∈ Finset.univ.erase i, |R i j|) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ ∑ i, w i ^ 2 * d i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hR i) (sq_nonneg _)
    _ = ∑ i, d i * (w i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        ring

theorem Conjectures.Goldbach.Hpz76vSurvivors : ((by
  classical
  exact
    ∀ (I : Finset ℕ) (F : ℕ → Finset ℕ) (u : ℕ → ℝ)
      (n : ℕ) (A : Fin n → Finset ℕ) (d v : Fin n → ℝ) (r : ℝ),
      0 < n → (∀ j, 0 < d j) →
      let X := fun (i p : ℕ) => if p ∈ F i then -(u p) else 1
      let Y := fun i (A : Finset ℕ) => ∏ p ∈ A, X i p
      let M := fun A => ∑ i ∈ I, Y i A
      let K := fun A B : Finset ℕ =>
        ∑ T ∈ (A ∩ B).powerset, (∏ p ∈ T, (1 - u p)) *
          (∏ p ∈ (A ∩ B).filter (fun p => p ∉ T), u p) *
          M (T ∪ (A.filter fun p => p ∉ B) ∪ (B.filter fun p => p ∉ A))
      let R := fun i j => K (A i) (A j) - r*v i*v j
      (∀ i, R i i + (∑ j ∈ Finset.univ.erase i, |R i j|) ≤ d i) →
      let C := 1 + r * (∑ i, (v i)^2 / d i)
      0 < C →
      let H := (∑ i, 1 / d i) - r*(∑ i, v i / d i)^2/C
      0 < H ∧ (((I.filter fun i => F i = ∅).card : ℝ) ≤ 1/H) ) ) := by
  intro I F u n A d v r hn hd
  dsimp only
  intro hR hC
  set S : ℝ := ∑ i, 1 / d i with hS
  set U : ℝ := ∑ i, v i / d i with hU
  set T : ℝ := ∑ i, (v i)^2 / d i with hT
  set C : ℝ := 1 + r * T with hCdef
  set H : ℝ := S - r * U^2 / C with hHdef
  have hCpos : 0 < C := by
    rw [hCdef]
    rw [hT]
    exact hC
  have hCne : C ≠ 0 := ne_of_gt hCpos
  have hSpos : 0 < S := by
    rw [hS]
    apply Finset.sum_pos
    · intro i _
      exact one_div_pos.mpr (hd i)
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hCS : U^2 ≤ S * T := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun i : Fin n => v i / Real.sqrt (d i))
      (g := fun i : Fin n => 1 / Real.sqrt (d i))
    have e1 : ∀ i : Fin n,
        (v i / Real.sqrt (d i)) * (1 / Real.sqrt (d i)) = v i / d i := by
      intro i
      have hsq : Real.sqrt (d i) * Real.sqrt (d i) = d i :=
        Real.mul_self_sqrt (le_of_lt (hd i))
      rw [div_mul_div_comm, mul_one, hsq]
    have e2 : ∀ i : Fin n, (v i / Real.sqrt (d i)) ^ 2 = (v i)^2 / d i := by
      intro i
      rw [div_pow, Real.sq_sqrt (le_of_lt (hd i))]
    have e3 : ∀ i : Fin n, (1 / Real.sqrt (d i)) ^ 2 = 1 / d i := by
      intro i
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt (hd i))]
    simp only [e1, e2, e3, one_pow] at h
    rw [hU, hS, hT]
    simpa [mul_comm] using h
  have hHpos : 0 < H := by
    by_cases hr : r ≤ 0
    · have h1 : 0 ≤ - (r * U^2 / C) := by
        have h2 : 0 ≤ -r * U^2 / C := by
          apply div_nonneg
          · exact mul_nonneg (by linarith) (sq_nonneg U)
          · exact le_of_lt hCpos
        calc (0 : ℝ) ≤ -r * U^2 / C := h2
          _ = - (r * U^2 / C) := by ring
      rw [hHdef]
      linarith
    · push_neg at hr
      have hSC : S * C = S + r * (S * T) := by
        rw [hCdef]
        ring
      have hle : r * U^2 ≤ r * (S * T) :=
        mul_le_mul_of_nonneg_left hCS (le_of_lt hr)
      have hdiff : 0 < S * C - r * U^2 := by
        nlinarith [hSpos, hSC, hle]
      have hEq : H = (S * C - r * U^2) / C := by
        rw [hHdef]
        field_simp
      rw [hEq]
      exact div_pos hdiff hCpos
  have hK : ∀ s t : Finset ℕ,
      (∑ T ∈ (s ∩ t).powerset,
        (∏ p ∈ T, (1 - u p)) *
        (∏ p ∈ (s ∩ t).filter (fun p => p ∉ T), u p) *
        (∑ i ∈ I, ∏ p ∈ (T ∪ (s.filter fun p => p ∉ t) ∪ (t.filter fun p => p ∉ s)),
          (if p ∈ F i then -(u p) else 1)))
      = ∑ i ∈ I, (∏ p ∈ s, (if p ∈ F i then -(u p) else 1)) *
          (∏ p ∈ t, (if p ∈ F i then -(u p) else 1)) := by
    intro s t
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact cross_identity s t F u i
  let R' : Fin n → Fin n → ℝ := fun i j =>
    (∑ k ∈ I, (∏ p ∈ A i, (if p ∈ F k then -(u p) else 1)) *
      (∏ p ∈ A j, (if p ∈ F k then -(u p) else 1))) - r * v i * v j
  have hR' : ∀ i : Fin n, R' i i + (∑ j ∈ Finset.univ.erase i, |R' i j|) ≤ d i := by
    intro i
    have h := hR i
    simp only [hK] at h
    exact h
  have hRsym : ∀ i j : Fin n, R' i j = R' j i := by
    intro i j
    dsimp only [R']
    have hsum : (∑ k ∈ I, (∏ p ∈ A i, (if p ∈ F k then -(u p) else 1)) *
        (∏ p ∈ A j, (if p ∈ F k then -(u p) else 1)))
        = ∑ k ∈ I, (∏ p ∈ A j, (if p ∈ F k then -(u p) else 1)) *
        (∏ p ∈ A i, (if p ∈ F k then -(u p) else 1)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsum]
    ring
  have main_ineq : ∀ w : Fin n → ℝ,
      ((I.filter (fun i => F i = ∅)).card : ℝ) * (∑ j, w j) ^ 2
        ≤ ∑ j, d j * (w j) ^ 2 + r * (∑ j, w j * v j) ^ 2 := by
    intro w
    have hsurv : ∀ i ∈ I, F i = ∅ →
        ∀ s : Finset ℕ, (∏ p ∈ s, (if p ∈ F i then -(u p) else 1)) = 1 := by
      intro i _ hFi s
      simp [hFi]
    have stepA : ((I.filter (fun i => F i = ∅)).card : ℝ) * (∑ j, w j) ^ 2
        ≤ ∑ i ∈ I, (∑ j, w j * (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1))) ^ 2 := by
      have h1 : ∑ i ∈ I.filter (fun i => F i = ∅),
          (∑ j, w j * (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1))) ^ 2
          = ((I.filter (fun i => F i = ∅)).card : ℝ) * (∑ j, w j) ^ 2 := by
        have h2 : ∀ i ∈ I.filter (fun i => F i = ∅),
            (∑ j, w j * (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1))) ^ 2
              = (∑ j, w j) ^ 2 := by
          intro i hi
          rw [Finset.mem_filter] at hi
          simp [hi.2]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
      rw [← h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => sq_nonneg _)
    have stepB :
        ∑ i ∈ I, (∑ j, w j * (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1))) ^ 2
        = ∑ j, ∑ k, w j * w k *
            (∑ i ∈ I, (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1)) *
              (∏ p ∈ A k, (if p ∈ F i then -(u p) else 1))) := by
      calc
        ∑ i ∈ I, (∑ j, w j * (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1))) ^ 2
            = ∑ i ∈ I, ∑ j, ∑ k,
                w j * w k * ((∏ p ∈ A j, (if p ∈ F i then -(u p) else 1)) *
                  (∏ p ∈ A k, (if p ∈ F i then -(u p) else 1))) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [pow_two, Finset.sum_mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              apply Finset.sum_congr rfl
              intro k _
              ring
          _ = ∑ j, ∑ k, ∑ i ∈ I,
                w j * w k * ((∏ p ∈ A j, (if p ∈ F i then -(u p) else 1)) *
                  (∏ p ∈ A k, (if p ∈ F i then -(u p) else 1))) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.sum_comm]
          _ = ∑ j, ∑ k, w j * w k *
                (∑ i ∈ I, (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1)) *
                  (∏ p ∈ A k, (if p ∈ F i then -(u p) else 1))) := by
              apply Finset.sum_congr rfl
              intro j _
              apply Finset.sum_congr rfl
              intro k _
              rw [Finset.mul_sum]
    have stepC :
        (∑ j, ∑ k, w j * w k *
            (∑ i ∈ I, (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1)) *
              (∏ p ∈ A k, (if p ∈ F i then -(u p) else 1))))
        ≤ ∑ j, d j * (w j) ^ 2 + r * (∑ j, w j * v j) ^ 2 := by
      have hB : ∑ j, ∑ k, r * (w j * v j) * (w k * v k)
          = r * (∑ j, w j * v j) ^ 2 := by
        rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      have hdecomp :
          (∑ j, ∑ k, w j * w k *
            (∑ i ∈ I, (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1)) *
              (∏ p ∈ A k, (if p ∈ F i then -(u p) else 1))))
          = (∑ j, ∑ k, w j * w k * R' j k) + r * (∑ j, w j * v j) ^ 2 := by
        have hterm : ∀ j k : Fin n,
            w j * w k *
              (∑ i ∈ I, (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1)) *
                (∏ p ∈ A k, (if p ∈ F i then -(u p) else 1)))
            = w j * w k * R' j k + r * (w j * v j) * (w k * v k) := by
          intro j k
          dsimp only [R']
          ring
        calc ∑ j, ∑ k, w j * w k *
              (∑ i ∈ I, (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1)) *
                (∏ p ∈ A k, (if p ∈ F i then -(u p) else 1)))
            = ∑ j, ∑ k, (w j * w k * R' j k + r * (w j * v j) * (w k * v k)) := by
              apply Finset.sum_congr rfl
              intro j _
              apply Finset.sum_congr rfl
              intro k _
              exact hterm j k
          _ = (∑ j, ∑ k, w j * w k * R' j k) +
                ∑ j, ∑ k, r * (w j * v j) * (w k * v k) := by
              simp only [Finset.sum_add_distrib]
          _ = (∑ j, ∑ k, w j * w k * R' j k) + r * (∑ j, w j * v j) ^ 2 := by
              rw [hB]
      rw [hdecomp]
      have hq := quad_bound R' d w hRsym hR'
      linarith
    calc ((I.filter (fun i => F i = ∅)).card : ℝ) * (∑ j, w j) ^ 2
        ≤ ∑ i ∈ I, (∑ j, w j * (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1))) ^ 2 := stepA
      _ = ∑ j, ∑ k, w j * w k *
            (∑ i ∈ I, (∏ p ∈ A j, (if p ∈ F i then -(u p) else 1)) *
              (∏ p ∈ A k, (if p ∈ F i then -(u p) else 1))) := stepB
      _ ≤ ∑ j, d j * (w j) ^ 2 + r * (∑ j, w j * v j) ^ 2 := stepC
  let t0 : ℝ := r * U / C
  let w0 : Fin n → ℝ := fun j => (1 - t0 * v j) / d j
  have hw_sum : ∑ j, w0 j = H := by
    have e : ∀ j : Fin n, w0 j = 1 / d j - t0 * (v j / d j) := by
      intro j
      dsimp only [w0]
      field_simp
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [← hS, ← hU]
    dsimp only [t0]
    rw [hHdef]
    field_simp
  have hw_v : ∑ j, w0 j * v j = U / C := by
    have e : ∀ j : Fin n, w0 j * v j = v j / d j - t0 * ((v j)^2 / d j) := by
      intro j
      dsimp only [w0]
      field_simp
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [← hU, ← hT]
    dsimp only [t0]
    field_simp
    nlinarith [hCdef]
  have hw_sq : ∑ j, d j * (w0 j) ^ 2 = S - 2 * t0 * U + t0 ^ 2 * T := by
    have e : ∀ j : Fin n, d j * (w0 j) ^ 2
        = 1 / d j - 2 * t0 * (v j / d j) + t0 ^ 2 * ((v j)^2 / d j) := by
      intro j
      dsimp only [w0]
      field_simp
      ring
    calc ∑ j, d j * (w0 j) ^ 2
        = ∑ j, (1 / d j - 2 * t0 * (v j / d j) + t0 ^ 2 * ((v j)^2 / d j)) :=
          Finset.sum_congr rfl (fun j _ => e j)
      _ = (∑ j, 1 / d j) - 2 * t0 * (∑ j, v j / d j) +
            t0 ^ 2 * (∑ j, (v j)^2 / d j) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
            Finset.mul_sum]
      _ = S - 2 * t0 * U + t0 ^ 2 * T := by rw [← hS, ← hU, ← hT]
  have hRHSeq : S - 2 * t0 * U + t0 ^ 2 * T + r * (U / C) ^ 2 = H := by
    dsimp only [t0]
    rw [hHdef]
    field_simp
    rw [hCdef]
    ring
  have hmain := main_ineq w0
  rw [hw_sum, hw_sq, hw_v, hRHSeq] at hmain
  have hNle : ((I.filter (fun i => F i = ∅)).card : ℝ) ≤ 1 / H := by
    have hNH : ((I.filter (fun i => F i = ∅)).card : ℝ) * H ≤ 1 := by
      nlinarith [hHpos, hmain]
    rw [le_div_iff₀ hHpos]
    exact hNH
  exact ⟨hHpos, hNle⟩
