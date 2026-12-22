import Conjectures.TriangleLogSaving.Je05.Basic
import Conjectures.TriangleLogSaving.Je05.Dist

namespace Je05
open Finset

lemma K_ne {x i j : ℕ} (hx : x < 171) (hi : i < 173) (hj : j < 173) (hne : i ≠ j)
    (hp : prt i = prt j) : K x i ≠ K x j := by
  have h : chkDist (if x < 57 then 0 else if x < 114 then 57 else 114) 57 = true := by
    split_ifs
    · exact chkDist0
    · exact chkDist1
    · exact chkDist2
  unfold chkDist at h
  rw [List.all_eq_true] at h
  have h' := h x (by rw [List.mem_range'_1]; split_ifs <;> omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨h0, h1⟩, h2⟩ := h'
  intro hK
  have hraw : Kraw x i = Kraw x j := by
    unfold K at hK
    omega
  unfold prt at hp
  split_ifs at hp <;> first
    | omega
    | exact hne (List.inj_on_of_nodup_map h0 (List.mem_range.2 (by omega))
        (List.mem_range.2 (by omega)) hraw)
    | exact hne (List.inj_on_of_nodup_map h1 (by rw [List.mem_range'_1]; omega)
        (by rw [List.mem_range'_1]; omega) hraw)
    | exact hne (List.inj_on_of_nodup_map h2 (by rw [List.mem_range'_1]; omega)
        (by rw [List.mem_range'_1]; omega) hraw)

lemma bad_unique {Bad : Finset ℕ} (hB : Bad ⊆ range 173)
    (hpw : ∀ i ∈ Bad, ∀ j ∈ Bad, i ≠ j → (cellT i ∩ cellT j).Nonempty)
    {i j : ℕ} (hi : i ∈ Bad) (hj : j ∈ Bad) (hp : prt i = prt j) : i = j := by
  by_contra hne
  have hd := disjoint_same (mem_range.1 (hB hi)) (mem_range.1 (hB hj)) hne hp
  obtain ⟨y, hy⟩ := hpw i hi j hj hne
  rw [Finset.disjoint_left] at hd
  rw [mem_inter] at hy
  exact hd hy.1 hy.2

/-- sums of `d` over the cells of a partition `p`, all cells except `u` vanishing -/
lemma single_of_part (d : ℕ → ℝ) {p u : ℕ} (hp : p < 3) (hu : u < 173) (hpu : prt u = p)
    (h0 : ∀ i < 173, prt i = p → i ≠ u → ∑ y ∈ cellT i, d y = 0) :
    ∑ y ∈ cellT u, d y = ∑ y ∈ range 171, d y := by
  rw [← part_sum d hp]
  symm
  apply Finset.sum_eq_single_of_mem u (mem_filter.2 ⟨mem_range.2 hu, hpu⟩)
  intro i hi hiu
  rw [mem_filter, mem_range] at hi
  exact h0 i hi.1 hi.2 hiu

lemma pair_of_part (d : ℕ → ℝ) {p u v : ℕ} (hp : p < 3) (hu : u < 173) (hv : v < 173) (huv : u ≠ v)
    (hpu : prt u = p) (hpv : prt v = p)
    (h0 : ∀ i < 173, prt i = p → i ≠ u → i ≠ v → ∑ y ∈ cellT i, d y = 0) :
    ∑ y ∈ cellT u, d y + ∑ y ∈ cellT v, d y = ∑ y ∈ range 171, d y := by
  rw [← part_sum d hp]
  symm
  apply Finset.sum_eq_add_of_mem u v (mem_filter.2 ⟨mem_range.2 hu, hpu⟩)
    (mem_filter.2 ⟨mem_range.2 hv, hpv⟩) huv
  intro i hi hiuv
  rw [mem_filter, mem_range] at hi
  exact h0 i hi.1 hi.2 hiuv.1 hiuv.2

/-- all cell sums vanish → `d = 0` on `D` -/
lemma zero_of_cells (d : ℕ → ℝ) (h : ∀ i < 173, ∑ y ∈ cellT i, d y = 0) :
    ∀ x ∈ range 171, d x = 0 := by
  intro x hx
  have := solve d (mem_range.1 hx)
  rw [Finset.sum_eq_zero (fun i hi => by rw [h i (mem_range.1 hi), mul_zero])] at this
  have hD : (Delta : ℝ) ≠ 0 := by norm_num [Delta]
  exact (mul_eq_zero.1 this).resolve_left hD

theorem core0 (e : ℕ) (he : e < 173) (Bad : Finset ℕ) (hB : Bad ⊆ range 173) (heB : e ∉ Bad)
    (hpw : ∀ i ∈ Bad, ∀ j ∈ Bad, i ≠ j → (cellT i ∩ cellT j).Nonempty)
    (d : ℕ → ℝ) (htot : ∑ x ∈ range 171, d x = 0)
    (hc : ∀ i < 173, i ≠ e → i ∉ Bad → ∑ x ∈ cellT i, d x = 0) :
    (∀ x ∈ range 171, d x = 0) ∨ ((range 171).filter (fun x => d x = 0)).card ≤ 3 := by
  -- cells outside the partition of `e` all vanish
  have hout : ∀ i < 173, prt i ≠ prt e → ∑ x ∈ cellT i, d x = 0 := by
    intro i hi hpi
    by_cases hib : i ∈ Bad
    · rw [single_of_part d (prt_lt i) hi rfl ?_, htot]
      intro j hj hpj hji
      have hjb : j ∉ Bad := fun hjb => hji (bad_unique hB hpw hjb hib hpj)
      exact hc j hj (fun h => hpi (h ▸ hpj.symm)) hjb
    · exact hc i hi (fun h => hpi (h ▸ rfl)) hib
  by_cases hu : ∃ u ∈ Bad, prt u = prt e
  · obtain ⟨u, huB, hpu⟩ := hu
    have hu173 : u < 173 := mem_range.1 (hB huB)
    have hue : u ≠ e := fun h => heB (h ▸ huB)
    have hin : ∀ i < 173, prt i = prt e → i ≠ e → i ≠ u → ∑ x ∈ cellT i, d x = 0 := by
      intro i hi hpi hie hiu
      have hib : i ∉ Bad := fun hib => hiu (bad_unique hB hpw hib huB (hpi.trans hpu.symm))
      exact hc i hi hie hib
    have hsum := pair_of_part d (prt_lt e) he hu173 (Ne.symm hue) rfl hpu hin
    rw [htot] at hsum
    set t := ∑ y ∈ cellT e, d y with ht
    have hx : ∀ x < 171, (Delta : ℝ) * d x = t * ((K x e : ℝ) - (K x u : ℝ)) := by
      intro x hx
      rw [solve d hx, Finset.sum_eq_add_of_mem (s := range 173) e u (mem_range.2 he)
        (mem_range.2 hu173) (Ne.symm hue)]
      · rw [show ∑ y ∈ cellT u, d y = -t by linarith]
        ring
      · intro i hi hieu
        have hi' := mem_range.1 hi
        by_cases hpi : prt i = prt e
        · rw [hin i hi' hpi hieu.1 hieu.2, mul_zero]
        · rw [hout i hi' hpi, mul_zero]
    by_cases ht0 : t = 0
    · left
      intro x hxr
      have := hx x (mem_range.1 hxr)
      rw [ht0, zero_mul] at this
      have hD : (Delta : ℝ) ≠ 0 := by norm_num [Delta]
      exact (mul_eq_zero.1 this).resolve_left hD
    · right
      have : (range 171).filter (fun x => d x = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hxr hdx
        have h1 := hx x (mem_range.1 hxr)
        rw [hdx, mul_zero] at h1
        have h2 : (K x e : ℝ) - (K x u : ℝ) ≠ 0 := by
          rw [sub_ne_zero]
          exact_mod_cast K_ne (mem_range.1 hxr) he hu173 (Ne.symm hue) hpu.symm
        exact (mul_ne_zero ht0 h2) h1.symm
      rw [this, card_empty]
      omega
  · left
    simp only [not_exists, not_and] at hu
    apply zero_of_cells d
    intro i hi
    by_cases hpi : prt i = prt e
    · by_cases hie : i = e
      · subst hie
        rw [single_of_part d (prt_lt i) hi rfl ?_, htot]
        intro j hj hpj hji
        have hjb : j ∉ Bad := fun hjb => hu j hjb hpj
        exact hc j hj hji hjb
      · exact hc i hi hie (fun hib => hu i hib hpi)
    · exact hout i hi hpi

end Je05
