import Mathlib

private lemma exists_le_list : ∀ l : List ℚ, ∃ t : ℚ, ∀ u ∈ l, t ≤ u
  | [] => ⟨0, by simp⟩
  | u :: l => by
    obtain ⟨t, ht⟩ := exists_le_list l
    refine ⟨min u t, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact min_le_left x t
    · exact le_trans (min_le_right u t) (ht x hx')

private lemma exists_max_mem : ∀ l : List ℚ, l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, x ≤ m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm_mem, hm_le⟩ := exists_max_mem (b :: l) (by simp)
    by_cases h : a ≤ m
    · refine ⟨m, by simp [hm_mem], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h
      · exact hm_le x hx'
    · refine ⟨a, by simp, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · have := hm_le x hx'
        linarith

private lemma exists_between_lists (lo hi : List ℚ)
    (h : ∀ l ∈ lo, ∀ u ∈ hi, l ≤ u) :
    ∃ t : ℚ, (∀ l ∈ lo, l ≤ t) ∧ (∀ u ∈ hi, t ≤ u) := by
  by_cases hlo : lo = []
  · subst hlo
    obtain ⟨t, ht⟩ := exists_le_list hi
    exact ⟨t, by simp, ht⟩
  · obtain ⟨m, hm_mem, hm_le⟩ := exists_max_mem lo hlo
    exact ⟨m, hm_le, fun u hu => h m hm_mem u hu⟩

private lemma fourier_motzkin
    {α ι : Type*} [DecidableEq α]
    (idx : Finset ι) (A : ι → α → ℚ) (b : ι → ℚ)
    (S : Finset α) :
    ∀ (P : (ι → ℚ) → Prop),
      (∀ u v : ι → ℚ, ∀ c d : ℚ, 0 ≤ c → 0 ≤ d → P u → P v →
        P (fun i => c * u i + d * v i)) →
      ∀ L : List (ι → ℚ),
        (∀ w ∈ L, P w) →
        (∃ x : α → ℚ, ∀ w ∈ L,
          (∑ j ∈ S, (∑ i ∈ idx, w i * A i j) * x j) ≤ ∑ i ∈ idx, w i * b i) ∨
        (∃ w : ι → ℚ, P w ∧
          (∀ j ∈ S, (∑ i ∈ idx, w i * A i j) = 0) ∧
          (∑ i ∈ idx, w i * b i) < 0) := by
  refine Finset.induction_on S ?_ ?_
  · intro P _ L hL
    by_cases h : ∀ w ∈ L, (0 : ℚ) ≤ ∑ i ∈ idx, w i * b i
    · left
      refine ⟨fun _ => 0, fun w hw => ?_⟩
      simpa using h w hw
    · right
      push_neg at h
      obtain ⟨w, hwL, hw_neg⟩ := h
      exact ⟨w, hL w hwL, by simp, hw_neg⟩
  · intro a S' ha ih P hP L hL
    let coeff (w : ι → ℚ) (j : α) : ℚ := ∑ i ∈ idx, w i * A i j
    let rhs (w : ι → ℚ) : ℚ := ∑ i ∈ idx, w i * b i
    have hcoeff_lin : ∀ (u v : ι → ℚ) (c d : ℚ) (j : α),
        coeff (fun i => c * u i + d * v i) j = c * coeff u j + d * coeff v j := by
      intro u v c d j
      simp only [coeff, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    have hrhs_lin : ∀ (u v : ι → ℚ) (c d : ℚ),
        rhs (fun i => c * u i + d * v i) = c * rhs u + d * rhs v := by
      intro u v c d
      simp only [rhs, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    let P' : (ι → ℚ) → Prop := fun w => P w ∧ coeff w a = 0
    have hP' : ∀ u v : ι → ℚ, ∀ c d : ℚ, 0 ≤ c → 0 ≤ d → P' u → P' v →
        P' (fun i => c * u i + d * v i) := by
      intro u v c d hc hd ⟨huP, hu0⟩ ⟨hvP, hv0⟩
      refine ⟨hP u v c d hc hd huP hvP, ?_⟩
      rw [hcoeff_lin, hu0, hv0]
      ring
    let L_zero : List (ι → ℚ) := L.filter (fun w => decide (coeff w a = 0))
    let L_pos : List (ι → ℚ) := L.filter (fun w => decide (0 < coeff w a))
    let L_neg : List (ι → ℚ) := L.filter (fun w => decide (coeff w a < 0))
    let comb (u v : ι → ℚ) : ι → ℚ := fun i => (-coeff v a) * u i + coeff u a * v i
    let L' : List (ι → ℚ) := L_zero ++ L_pos.flatMap (fun u => L_neg.map (fun v => comb u v))
    have hL' : ∀ w ∈ L', P' w := by
      intro w hw
      rcases List.mem_append.mp hw with hw0 | hw1
      · rw [List.mem_filter] at hw0
        exact ⟨hL w hw0.1, of_decide_eq_true hw0.2⟩
      · rw [List.mem_flatMap] at hw1
        obtain ⟨u, hu, hw2⟩ := hw1
        rw [List.mem_map] at hw2
        obtain ⟨v, hv, rfl⟩ := hw2
        rw [List.mem_filter] at hu hv
        have hu_pos : 0 < coeff u a := of_decide_eq_true hu.2
        have hv_neg : coeff v a < 0 := of_decide_eq_true hv.2
        refine ⟨hP u v (-coeff v a) (coeff u a) (by linarith) (by linarith)
          (hL u hu.1) (hL v hv.1), ?_⟩
        rw [hcoeff_lin]
        ring
    rcases ih P' hP' L' hL' with ⟨x', hx'⟩ | ⟨w, ⟨hwP, hwa⟩, hwS', hw_neg⟩
    · let res (w : ι → ℚ) : ℚ := rhs w - ∑ j ∈ S', coeff w j * x' j
      let lo : List ℚ := L_neg.map (fun v => res v / coeff v a)
      let hi : List ℚ := L_pos.map (fun u => res u / coeff u a)
      have h_lo_hi : ∀ l ∈ lo, ∀ r ∈ hi, l ≤ r := by
        intro l hl r hr
        rw [List.mem_map] at hl hr
        obtain ⟨v, hv, rfl⟩ := hl
        obtain ⟨u, hu, rfl⟩ := hr
        have huv_mem : comb u v ∈ L' := by
          apply List.mem_append_right
          rw [List.mem_flatMap]
          exact ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
        have hcomb := hx' (comb u v) huv_mem
        have hcomb_sum : (∑ j ∈ S', coeff (comb u v) j * x' j) =
            (-coeff v a) * (∑ j ∈ S', coeff u j * x' j) +
            coeff u a * (∑ j ∈ S', coeff v j * x' j) := by
          have h1 : ∀ j ∈ S', coeff (comb u v) j * x' j =
              (-coeff v a) * (coeff u j * x' j) + coeff u a * (coeff v j * x' j) := by
            intro j _
            rw [hcoeff_lin]
            ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        change (∑ j ∈ S', coeff (comb u v) j * x' j) ≤ rhs (comb u v) at hcomb
        rw [hcomb_sum, hrhs_lin] at hcomb
        have hu_pos : 0 < coeff u a := of_decide_eq_true (List.mem_filter.mp hu).2
        have hv_neg : coeff v a < 0 := of_decide_eq_true (List.mem_filter.mp hv).2
        have hcu : coeff u a ≠ 0 := ne_of_gt hu_pos
        have hcv : coeff v a ≠ 0 := ne_of_lt hv_neg
        have h_ineq : 0 ≤ (-coeff v a) * res u + coeff u a * res v := by
          dsimp only [res]
          linarith
        have h_prod_pos : 0 < coeff u a * (-coeff v a) := mul_pos hu_pos (by linarith)
        have h1 : res v / coeff v a * (coeff u a * (-coeff v a)) = -(coeff u a * res v) := by
          calc res v / coeff v a * (coeff u a * (-coeff v a))
              = -(coeff u a * (res v / coeff v a * coeff v a)) := by ring
            _ = -(coeff u a * res v) := by rw [div_mul_cancel₀ _ hcv]
        have h2 : res u / coeff u a * (coeff u a * (-coeff v a)) = (-coeff v a) * res u := by
          calc res u / coeff u a * (coeff u a * (-coeff v a))
              = (-coeff v a) * (res u / coeff u a * coeff u a) := by ring
            _ = (-coeff v a) * res u := by rw [div_mul_cancel₀ _ hcu]
        have h_mul : res v / coeff v a * (coeff u a * (-coeff v a)) ≤
            res u / coeff u a * (coeff u a * (-coeff v a)) := by
          rw [h1, h2]
          linarith
        exact le_of_mul_le_mul_right h_mul h_prod_pos
      obtain ⟨t, ht_lo, ht_hi⟩ := exists_between_lists lo hi h_lo_hi
      left
      refine ⟨fun j => if j = a then t else x' j, ?_⟩
      intro w hw
      rw [Finset.sum_insert ha]
      simp only [ite_true]
      have hS'_eq : (∑ j ∈ S', coeff w j * (if j = a then t else x' j)) =
          ∑ j ∈ S', coeff w j * x' j := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        simp [hja]
      rw [hS'_eq]
      change coeff w a * t + ∑ j ∈ S', coeff w j * x' j ≤ rhs w
      rcases lt_trichotomy (coeff w a) 0 with hneg | hzero | hpos
      · have hw_neg : w ∈ L_neg := List.mem_filter.mpr ⟨hw, decide_eq_true hneg⟩
        have ht : res w / coeff w a ≤ t := ht_lo _ (List.mem_map.mpr ⟨w, hw_neg, rfl⟩)
        have hmul : (res w / coeff w a) * (-coeff w a) ≤ t * (-coeff w a) :=
          mul_le_mul_of_nonneg_right ht (by linarith)
        have hsimp : (res w / coeff w a) * (-coeff w a) = -res w := by
          calc (res w / coeff w a) * (-coeff w a)
              = -((res w / coeff w a) * coeff w a) := by ring
            _ = -res w := by rw [div_mul_cancel₀ _ (ne_of_lt hneg)]
        rw [hsimp] at hmul
        dsimp only [res] at hmul
        linarith
      · have hw_zero : w ∈ L' :=
          List.mem_append_left _ (List.mem_filter.mpr ⟨hw, decide_eq_true hzero⟩)
        have hwx := hx' w hw_zero
        change (∑ j ∈ S', coeff w j * x' j) ≤ rhs w at hwx
        rw [hzero]
        linarith
      · have hw_pos : w ∈ L_pos := List.mem_filter.mpr ⟨hw, decide_eq_true hpos⟩
        have ht : t ≤ res w / coeff w a := ht_hi _ (List.mem_map.mpr ⟨w, hw_pos, rfl⟩)
        have hmul : t * coeff w a ≤ (res w / coeff w a) * coeff w a :=
          mul_le_mul_of_nonneg_right ht (le_of_lt hpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
        dsimp only [res] at hmul
        linarith
    · right
      refine ⟨w, hwP, ?_, hw_neg⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hwa
      · exact hwS' j hj'

private lemma farkas_rat
    {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (idx : Finset ι) (A : ι → α → ℚ) (b : ι → ℚ) (S : Finset α) :
    (∃ x : α → ℚ, ∀ i ∈ idx, (∑ j ∈ S, A i j * x j) ≤ b i) ∨
    (∃ w : ι → ℚ, (∀ i ∈ idx, 0 ≤ w i) ∧
      (∀ j ∈ S, (∑ i ∈ idx, w i * A i j) = 0) ∧
      (∑ i ∈ idx, w i * b i) < 0) := by
  let P : (ι → ℚ) → Prop := fun w => ∀ i ∈ idx, 0 ≤ w i
  have hP : ∀ u v : ι → ℚ, ∀ c d : ℚ, 0 ≤ c → 0 ≤ d → P u → P v →
      P (fun i => c * u i + d * v i) := by
    intro u v c d hc hd hu hv i hi
    exact add_nonneg (mul_nonneg hc (hu i hi)) (mul_nonneg hd (hv i hi))
  let e (i : ι) : ι → ℚ := fun i' => if i' = i then 1 else 0
  let L : List (ι → ℚ) := idx.toList.map e
  have hL : ∀ w ∈ L, P w := by
    intro w hw
    rw [List.mem_map] at hw
    obtain ⟨i, _, rfl⟩ := hw
    intro i' _
    dsimp only [e]
    split_ifs <;> norm_num
  rcases fourier_motzkin idx A b S P hP L hL with ⟨x, hx⟩ | ⟨w, hwP, hwS, hw_neg⟩
  · left
    refine ⟨x, fun i hi => ?_⟩
    have hei : e i ∈ L := List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩
    have hxi := hx (e i) hei
    have hsumA : ∀ j : α, (∑ i' ∈ idx, e i i' * A i' j) = A i j := by
      intro j
      simp [e, ite_mul, hi]
    have hsumb : (∑ i' ∈ idx, e i i' * b i') = b i := by
      simp [e, ite_mul, hi]
    simp only [hsumA, hsumb] at hxi
    exact hxi
  · right
    exact ⟨w, hwP, hwS, hw_neg⟩

private lemma double_sum_subset {K : Type*} [CommSemiring K]
    (P J : Finset (Finset ℤ)) (x y : Finset ℤ → K)
    [∀ V U : Finset ℤ, Decidable (V ⊆ U)] :
    (∑ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), x U) * y V) =
    ∑ U ∈ P, (∑ V ∈ J.filter (fun V => V ⊆ U), y V) * x U := by
  calc (∑ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), x U) * y V)
      = ∑ V ∈ J, ∑ U ∈ P.filter (fun U => V ⊆ U), x U * y V := by
          refine Finset.sum_congr rfl (fun V _ => Finset.sum_mul _ _ _)
    _ = ∑ V ∈ J, ∑ U ∈ P, if V ⊆ U then x U * y V else 0 := by
          refine Finset.sum_congr rfl (fun V _ => Finset.sum_filter _ _)
    _ = ∑ U ∈ P, ∑ V ∈ J, if V ⊆ U then x U * y V else 0 := Finset.sum_comm
    _ = ∑ U ∈ P, ∑ V ∈ J.filter (fun V => V ⊆ U), x U * y V := by
          refine Finset.sum_congr rfl (fun U _ => (Finset.sum_filter _ _).symm)
    _ = ∑ U ∈ P, (∑ V ∈ J.filter (fun V => V ⊆ U), y V) * x U := by
          refine Finset.sum_congr rfl (fun U _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun V _ => mul_comm _ _)

private inductive PrimalCon
  | nonneg (U : Finset ℤ)
  | le (V : Finset ℤ)
  | ge (V : Finset ℤ)
  deriving DecidableEq

private lemma primal_rat_of_real
    (P J : Finset (Finset ℤ)) (m : Finset ℤ → ℕ)
    [∀ V U : Finset ℤ, Decidable (V ⊆ U)]
    (hxR : ∃ x : Finset ℤ → ℝ, (∀ U ∈ P, 0 ≤ x U) ∧
      ∀ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), x U) = (m V : ℝ)) :
    ∃ x : Finset ℤ → ℚ, (∀ U ∈ P, 0 ≤ x U) ∧
      ∀ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), x U) = (m V : ℚ) := by
  let idx₁ : Finset PrimalCon :=
    P.image PrimalCon.nonneg ∪ J.image PrimalCon.le ∪ J.image PrimalCon.ge
  let A₁ : PrimalCon → Finset ℤ → ℚ
    | .nonneg U₀, U => if U = U₀ then -1 else 0
    | .le V, U => if V ⊆ U then 1 else 0
    | .ge V, U => if V ⊆ U then -1 else 0
  let b₁ : PrimalCon → ℚ
    | .nonneg _ => 0
    | .le V => (m V : ℚ)
    | .ge V => -(m V : ℚ)
  have hsum_idx₁ : ∀ f : PrimalCon → ℚ,
      (∑ c ∈ idx₁, f c) =
      (∑ U ∈ P, f (.nonneg U)) + (∑ V ∈ J, f (.le V)) + (∑ V ∈ J, f (.ge V)) := by
    intro f
    have hd1 : Disjoint (P.image PrimalCon.nonneg) (J.image PrimalCon.le) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rw [Finset.mem_image] at hc1 hc2
      obtain ⟨_, _, rfl⟩ := hc1
      obtain ⟨_, _, h⟩ := hc2
      cases h
    have hd2 : Disjoint (P.image PrimalCon.nonneg ∪ J.image PrimalCon.le)
        (J.image PrimalCon.ge) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_union, Finset.mem_image] at hc1 hc2
      obtain ⟨_, _, rfl⟩ := hc2
      rcases hc1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    dsimp only [idx₁]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
    rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
    rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
    rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
  rcases farkas_rat idx₁ A₁ b₁ P with ⟨x, hx⟩ | ⟨w, hw, hA, hb⟩
  · refine ⟨x, ?_, ?_⟩
    · intro U₀ hU₀
      have h := hx (.nonneg U₀) (by simp [idx₁, hU₀])
      dsimp only [A₁, b₁] at h
      have hsum : (∑ U ∈ P, (if U = U₀ then (-1 : ℚ) else 0) * x U) = -x U₀ := by
        simp [ite_mul, hU₀]
      linarith
    · intro V hV
      have hle := hx (.le V) (by simp [idx₁, hV])
      have hge := hx (.ge V) (by simp [idx₁, hV])
      dsimp only [A₁, b₁] at hle hge
      have hsum_le : (∑ U ∈ P, (if V ⊆ U then (1 : ℚ) else 0) * x U) =
          ∑ U ∈ P.filter (fun U => V ⊆ U), x U := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun U _ => ?_)
        split_ifs <;> simp
      have hsum_ge : (∑ U ∈ P, (if V ⊆ U then (-1 : ℚ) else 0) * x U) =
          -(∑ U ∈ P.filter (fun U => V ⊆ U), x U) := by
        rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun U _ => ?_)
        split_ifs <;> simp
      linarith
  · exfalso
    obtain ⟨xR, hxR_nonneg, hxR_eq⟩ := hxR
    let y (V : Finset ℤ) : ℚ := w (.ge V) - w (.le V)
    have hyU : ∀ U ∈ P, (∑ V ∈ J.filter (fun V => V ⊆ U), y V) ≤ 0 := by
      intro U hU
      have hAU := hA U hU
      rw [hsum_idx₁] at hAU
      dsimp only [A₁] at hAU
      have h1 : (∑ U₀ ∈ P, w (.nonneg U₀) * (if U = U₀ then (-1 : ℚ) else 0)) =
          -w (.nonneg U) := by
        simp [mul_ite, hU]
      have h2 : (∑ V ∈ J, w (.le V) * (if V ⊆ U then (1 : ℚ) else 0)) =
          ∑ V ∈ J.filter (fun V => V ⊆ U), w (.le V) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun V _ => ?_)
        split_ifs <;> simp
      have h3 : (∑ V ∈ J, w (.ge V) * (if V ⊆ U then (-1 : ℚ) else 0)) =
          -(∑ V ∈ J.filter (fun V => V ⊆ U), w (.ge V)) := by
        rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun V _ => ?_)
        split_ifs <;> simp
      have hy_eq : (∑ V ∈ J.filter (fun V => V ⊆ U), y V) =
          (∑ V ∈ J.filter (fun V => V ⊆ U), w (.ge V)) -
          (∑ V ∈ J.filter (fun V => V ⊆ U), w (.le V)) := by
        simp only [y, Finset.sum_sub_distrib]
      have hw_nn : 0 ≤ w (.nonneg U) := hw (.nonneg U) (by simp [idx₁, hU])
      linarith
    have hmy_pos : 0 < ∑ V ∈ J, (m V : ℚ) * y V := by
      rw [hsum_idx₁] at hb
      dsimp only [b₁] at hb
      simp only [mul_zero, Finset.sum_const_zero, zero_add] at hb
      have hsum_eq : (∑ V ∈ J, w (.le V) * (m V : ℚ)) + (∑ V ∈ J, w (.ge V) * -(m V : ℚ)) =
          -(∑ V ∈ J, (m V : ℚ) * y V) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun V _ => ?_)
        dsimp only [y]
        ring
      linarith
    have hmy_pos_R : (0 : ℝ) < ∑ V ∈ J, (m V : ℝ) * (y V : ℝ) := by
      have hcast : ((∑ V ∈ J, (m V : ℚ) * y V : ℚ) : ℝ) = ∑ V ∈ J, (m V : ℝ) * (y V : ℝ) := by
        push_cast
        rfl
      rw [← hcast]
      exact_mod_cast hmy_pos
    have hmy_le_R : ∑ V ∈ J, (m V : ℝ) * (y V : ℝ) ≤ 0 := by
      have h1 : (∑ V ∈ J, (m V : ℝ) * (y V : ℝ)) =
          ∑ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), xR U) * (y V : ℝ) := by
        refine Finset.sum_congr rfl (fun V hV => ?_)
        rw [hxR_eq V hV]
      rw [h1, double_sum_subset]
      refine Finset.sum_nonpos (fun U hU => ?_)
      have hyU_R : (∑ V ∈ J.filter (fun V => V ⊆ U), (y V : ℝ)) ≤ 0 := by
        have hcast : ((∑ V ∈ J.filter (fun V => V ⊆ U), y V : ℚ) : ℝ) =
            ∑ V ∈ J.filter (fun V => V ⊆ U), (y V : ℝ) := by
          push_cast
          rfl
        rw [← hcast]
        exact_mod_cast hyU U hU
      exact mul_nonpos_of_nonpos_of_nonneg hyU_R (hxR_nonneg U hU)
    linarith

private inductive PDVar
  | x (U : Finset ℤ)
  | y (V : Finset ℤ)
  deriving DecidableEq

private inductive PDCon
  | nonneg (U : Finset ℤ)
  | primalLe (V : Finset ℤ)
  | primalGe (V : Finset ℤ)
  | dualLe (U : Finset ℤ)
  | gap
  deriving DecidableEq

private lemma lp_strong_duality_rat
    (P J : Finset (Finset ℤ)) (m : Finset ℤ → ℕ) (cost : Finset ℤ → ℚ)
    [∀ V U : Finset ℤ, Decidable (V ⊆ U)]
    (hcost : ∀ U ∈ P, 0 ≤ cost U)
    (x₀ : Finset ℤ → ℚ) (hx₀_nn : ∀ U ∈ P, 0 ≤ x₀ U)
    (hx₀_eq : ∀ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), x₀ U) = (m V : ℚ)) :
    ∃ x y : Finset ℤ → ℚ, (∀ U ∈ P, 0 ≤ x U) ∧
      (∀ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), x U) = (m V : ℚ)) ∧
      (∀ U ∈ P, (∑ V ∈ J.filter (fun V => V ⊆ U), y V) ≤ cost U) ∧
      (∑ U ∈ P, cost U * x U) = ∑ V ∈ J, (m V : ℚ) * y V := by
  let S₂ : Finset PDVar := P.image PDVar.x ∪ J.image PDVar.y
  let idx₂ : Finset PDCon :=
    P.image PDCon.nonneg ∪ J.image PDCon.primalLe ∪ J.image PDCon.primalGe ∪
      P.image PDCon.dualLe ∪ {PDCon.gap}
  let A₂ : PDCon → PDVar → ℚ
    | .nonneg U₀, .x U => if U = U₀ then -1 else 0
    | .nonneg _, .y _ => 0
    | .primalLe V, .x U => if V ⊆ U then 1 else 0
    | .primalLe _, .y _ => 0
    | .primalGe V, .x U => if V ⊆ U then -1 else 0
    | .primalGe _, .y _ => 0
    | .dualLe _, .x _ => 0
    | .dualLe U, .y V => if V ⊆ U then 1 else 0
    | .gap, .x U => cost U
    | .gap, .y V => -(m V : ℚ)
  let b₂ : PDCon → ℚ
    | .nonneg _ => 0
    | .primalLe V => (m V : ℚ)
    | .primalGe V => -(m V : ℚ)
    | .dualLe U => cost U
    | .gap => 0
  have hsum_S₂ : ∀ f : PDVar → ℚ,
      (∑ v ∈ S₂, f v) = (∑ U ∈ P, f (.x U)) + (∑ V ∈ J, f (.y V)) := by
    intro f
    have hd : Disjoint (P.image PDVar.x) (J.image PDVar.y) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_image] at hv1 hv2
      obtain ⟨_, _, rfl⟩ := hv1
      obtain ⟨_, _, h⟩ := hv2
      cases h
    dsimp only [S₂]
    rw [Finset.sum_union hd]
    rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
    rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
  have hsum_idx₂ : ∀ f : PDCon → ℚ,
      (∑ c ∈ idx₂, f c) =
      (∑ U ∈ P, f (.nonneg U)) + (∑ V ∈ J, f (.primalLe V)) + (∑ V ∈ J, f (.primalGe V)) +
        (∑ U ∈ P, f (.dualLe U)) + f .gap := by
    intro f
    have hd1 : Disjoint (P.image PDCon.nonneg) (J.image PDCon.primalLe) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, h⟩ := h2
      cases h
    have hd2 : Disjoint (P.image PDCon.nonneg ∪ J.image PDCon.primalLe)
        (J.image PDCon.primalGe) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [Finset.mem_union, Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h2
      rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    have hd3 : Disjoint (P.image PDCon.nonneg ∪ J.image PDCon.primalLe ∪ J.image PDCon.primalGe)
        (P.image PDCon.dualLe) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [Finset.mem_union, Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h2
      rcases h1 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
    have hd4 : Disjoint (P.image PDCon.nonneg ∪ J.image PDCon.primalLe ∪ J.image PDCon.primalGe ∪
        P.image PDCon.dualLe) {PDCon.gap} := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      rw [Finset.mem_singleton] at h2
      subst h2
      simp only [Finset.mem_union, Finset.mem_image] at h1
      rcases h1 with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
    dsimp only [idx₂]
    rw [Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    rw [Finset.sum_singleton]
    rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
    rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
    rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
    rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
  rcases farkas_rat idx₂ A₂ b₂ S₂ with ⟨z, hz⟩ | ⟨w, hw, hA, hb⟩
  · let x (U : Finset ℤ) : ℚ := z (.x U)
    let y (V : Finset ℤ) : ℚ := z (.y V)
    have hx_nn : ∀ U₀ ∈ P, 0 ≤ x U₀ := by
      intro U₀ hU₀
      have h := hz (.nonneg U₀) (by simp [idx₂, hU₀])
      rw [hsum_S₂] at h
      dsimp only [A₂, b₂] at h
      simp only [zero_mul, Finset.sum_const_zero, add_zero] at h
      have hsum : (∑ U ∈ P, (if U = U₀ then (-1 : ℚ) else 0) * z (.x U)) = -x U₀ := by
        simp [x, ite_mul, hU₀]
      linarith
    have hx_eq : ∀ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), x U) = (m V : ℚ) := by
      intro V hV
      have hle := hz (.primalLe V) (by simp [idx₂, hV])
      have hge := hz (.primalGe V) (by simp [idx₂, hV])
      rw [hsum_S₂] at hle hge
      dsimp only [A₂, b₂] at hle hge
      simp only [zero_mul, Finset.sum_const_zero, add_zero] at hle hge
      have h1 : (∑ U ∈ P, (if V ⊆ U then (1 : ℚ) else 0) * z (.x U)) =
          ∑ U ∈ P.filter (fun U => V ⊆ U), x U := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun U _ => ?_)
        split_ifs <;> simp [x]
      have h2 : (∑ U ∈ P, (if V ⊆ U then (-1 : ℚ) else 0) * z (.x U)) =
          -(∑ U ∈ P.filter (fun U => V ⊆ U), x U) := by
        rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun U _ => ?_)
        split_ifs <;> simp [x]
      linarith
    have hy_le : ∀ U ∈ P, (∑ V ∈ J.filter (fun V => V ⊆ U), y V) ≤ cost U := by
      intro U hU
      have h := hz (.dualLe U) (by simp [idx₂, hU])
      rw [hsum_S₂] at h
      dsimp only [A₂, b₂] at h
      simp only [zero_mul, Finset.sum_const_zero, zero_add] at h
      have h1 : (∑ V ∈ J, (if V ⊆ U then (1 : ℚ) else 0) * z (.y V)) =
          ∑ V ∈ J.filter (fun V => V ⊆ U), y V := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun V _ => ?_)
        split_ifs <;> simp [y]
      linarith
    have hgap : (∑ U ∈ P, cost U * x U) ≤ ∑ V ∈ J, (m V : ℚ) * y V := by
      have h := hz .gap (by simp [idx₂])
      rw [hsum_S₂] at h
      dsimp only [A₂, b₂] at h
      have h1 : (∑ V ∈ J, -(m V : ℚ) * z (.y V)) = -(∑ V ∈ J, (m V : ℚ) * y V) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun V _ => ?_)
        dsimp only [y]
        ring
      linarith
    have hweak : (∑ V ∈ J, (m V : ℚ) * y V) ≤ ∑ U ∈ P, cost U * x U := by
      have h1 : (∑ V ∈ J, (m V : ℚ) * y V) =
          ∑ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), x U) * y V := by
        refine Finset.sum_congr rfl (fun V hV => ?_)
        rw [hx_eq V hV]
      rw [h1, double_sum_subset]
      refine Finset.sum_le_sum (fun U hU => ?_)
      exact mul_le_mul_of_nonneg_right (hy_le U hU) (hx_nn U hU)
    exact ⟨x, y, hx_nn, hx_eq, hy_le, le_antisymm hgap hweak⟩
  · exfalso
    let u (U : Finset ℤ) : ℚ := w (.dualLe U)
    let v (V : Finset ℤ) : ℚ := w (.primalGe V) - w (.primalLe V)
    let t : ℚ := w .gap
    have hu_nn : ∀ U ∈ P, 0 ≤ u U := fun U hU => hw (.dualLe U) (by simp [idx₂, hU])
    have ht_nn : 0 ≤ t := hw .gap (by simp [idx₂])
    have hdual : ∀ U ∈ P, (∑ V ∈ J.filter (fun V => V ⊆ U), v V) ≤ t * cost U := by
      intro U hU
      have hAU := hA (.x U) (by simp [S₂, hU])
      rw [hsum_idx₂] at hAU
      dsimp only [A₂] at hAU
      simp only [mul_zero, Finset.sum_const_zero, add_zero] at hAU
      have h1 : (∑ U₀ ∈ P, w (.nonneg U₀) * (if U = U₀ then (-1 : ℚ) else 0)) =
          -w (.nonneg U) := by
        simp [mul_ite, hU]
      have h2 : (∑ V ∈ J, w (.primalLe V) * (if V ⊆ U then (1 : ℚ) else 0)) =
          ∑ V ∈ J.filter (fun V => V ⊆ U), w (.primalLe V) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun V _ => ?_)
        split_ifs <;> simp
      have h3 : (∑ V ∈ J, w (.primalGe V) * (if V ⊆ U then (-1 : ℚ) else 0)) =
          -(∑ V ∈ J.filter (fun V => V ⊆ U), w (.primalGe V)) := by
        rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun V _ => ?_)
        split_ifs <;> simp
      have hv_eq : (∑ V ∈ J.filter (fun V => V ⊆ U), v V) =
          (∑ V ∈ J.filter (fun V => V ⊆ U), w (.primalGe V)) -
          (∑ V ∈ J.filter (fun V => V ⊆ U), w (.primalLe V)) := by
        simp only [v, Finset.sum_sub_distrib]
      have hw_nn : 0 ≤ w (.nonneg U) := hw (.nonneg U) (by simp [idx₂, hU])
      dsimp only [t]
      linarith
    have hprimal : ∀ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), u U) = t * (m V : ℚ) := by
      intro V hV
      have hAV := hA (.y V) (by simp [S₂, hV])
      rw [hsum_idx₂] at hAV
      dsimp only [A₂] at hAV
      simp only [mul_zero, Finset.sum_const_zero, zero_add] at hAV
      have h1 : (∑ U ∈ P, w (.dualLe U) * (if V ⊆ U then (1 : ℚ) else 0)) =
          ∑ U ∈ P.filter (fun U => V ⊆ U), u U := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun U _ => ?_)
        split_ifs <;> simp [u]
      dsimp only [t]
      linarith
    have hstrict : (∑ U ∈ P, cost U * u U) < ∑ V ∈ J, (m V : ℚ) * v V := by
      rw [hsum_idx₂] at hb
      dsimp only [b₂] at hb
      simp only [mul_zero, Finset.sum_const_zero, zero_add, add_zero] at hb
      have h1 : (∑ V ∈ J, w (.primalLe V) * (m V : ℚ)) +
          (∑ V ∈ J, w (.primalGe V) * -(m V : ℚ)) = -(∑ V ∈ J, (m V : ℚ) * v V) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun V _ => ?_)
        dsimp only [v]
        ring
      have h2 : (∑ U ∈ P, w (.dualLe U) * cost U) = ∑ U ∈ P, cost U * u U := by
        refine Finset.sum_congr rfl (fun U _ => ?_)
        dsimp only [u]
        ring
      linarith
    rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
    · have hmv_le : (∑ V ∈ J, (m V : ℚ) * v V) ≤ 0 := by
        have h1 : (∑ V ∈ J, (m V : ℚ) * v V) =
            ∑ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), x₀ U) * v V := by
          refine Finset.sum_congr rfl (fun V hV => ?_)
          rw [hx₀_eq V hV]
        rw [h1, double_sum_subset]
        refine Finset.sum_nonpos (fun U hU => ?_)
        have hdU := hdual U hU
        rw [← ht0, zero_mul] at hdU
        exact mul_nonpos_of_nonpos_of_nonneg hdU (hx₀_nn U hU)
      have hcu_nn : 0 ≤ ∑ U ∈ P, cost U * u U :=
        Finset.sum_nonneg (fun U hU => mul_nonneg (hcost U hU) (hu_nn U hU))
      linarith
    · have hchain : t * (∑ V ∈ J, (m V : ℚ) * v V) ≤ t * (∑ U ∈ P, cost U * u U) := by
        calc t * (∑ V ∈ J, (m V : ℚ) * v V)
            = ∑ V ∈ J, (t * (m V : ℚ)) * v V := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun V _ => by ring)
          _ = ∑ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), u U) * v V := by
                refine Finset.sum_congr rfl (fun V hV => ?_)
                rw [hprimal V hV]
          _ = ∑ U ∈ P, (∑ V ∈ J.filter (fun V => V ⊆ U), v V) * u U := double_sum_subset P J u v
          _ ≤ ∑ U ∈ P, (t * cost U) * u U := by
                refine Finset.sum_le_sum (fun U hU => ?_)
                exact mul_le_mul_of_nonneg_right (hdual U hU) (hu_nn U hU)
          _ = t * (∑ U ∈ P, cost U * u U) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun U _ => by ring)
      nlinarith

theorem Conjectures.Goldbach.Hph18aPatternDuality : (by
  classical
  exact
    ∀ I : Finset ℤ, ∀ m : Finset ℤ → ℕ,
    let P := I.powerset
    let J := P.filter (fun U => U.card ≤ 2)
    let cost := fun U : Finset ℤ => (U.card.descFactorial 3 : ℚ)
    (∃ x : Finset ℤ → ℝ, (∀ U ∈ P, 0 ≤ x U) ∧
      ∀ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), x U) = (m V : ℝ)) →
    ∃ x y : Finset ℤ → ℚ, (∀ U ∈ P, 0 ≤ x U) ∧
      (∀ V ∈ J, (∑ U ∈ P.filter (fun U => V ⊆ U), x U) = (m V : ℚ)) ∧
      (∀ U ∈ P, (∑ V ∈ J.filter (fun V => V ⊆ U), y V) ≤ cost U) ∧
      (∑ U ∈ P, cost U * x U) = ∑ V ∈ J, (m V : ℚ) * y V) := by
  classical
  intro I m P J cost hxR
  obtain ⟨x₀, hx₀_nn, hx₀_eq⟩ := primal_rat_of_real P J m hxR
  have hcost : ∀ U ∈ P, 0 ≤ cost U := fun U _ => Nat.cast_nonneg _
  exact lp_strong_duality_rat P J m cost hcost x₀ hx₀_nn hx₀_eq
