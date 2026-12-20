import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma rat_den_of_coprime (w : ℚ) (m : ℤ) (d : ℕ) (hd : 0 < d)
    (heq : w * (d : ℚ) = (m : ℚ)) (hcop : Nat.Coprime m.natAbs d) :
    w.den = d := by
  have hw : w * (w.den : ℚ) = (w.num : ℚ) := Rat.mul_den_eq_num w
  have hq : (w.num : ℚ) * (d : ℚ) = (m : ℚ) * (w.den : ℚ) := by
    calc
      (w.num : ℚ) * (d : ℚ) = (w * (w.den : ℚ)) * (d : ℚ) := by rw [hw]
      _ = (w * (d : ℚ)) * (w.den : ℚ) := by ring
      _ = (m : ℚ) * (w.den : ℚ) := by rw [heq]
  have hz : w.num * (d : ℤ) = m * (w.den : ℤ) := by
    exact_mod_cast hq
  have hn : w.num.natAbs * d = m.natAbs * w.den := by
    have h1 := congrArg Int.natAbs hz
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
  have h1 : w.den ∣ d := by
    have hdvd : w.den ∣ w.num.natAbs * d := ⟨m.natAbs, by rw [hn, mul_comm]⟩
    exact w.reduced.symm.dvd_of_dvd_mul_left hdvd
  have h2 : d ∣ w.den := by
    have hdvd : d ∣ m.natAbs * w.den := ⟨w.num.natAbs, by rw [← hn, mul_comm]⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  have _ := hd
  exact Nat.dvd_antisymm h1 h2

private lemma coprime_num_add_mul_den (x : ℚ) (j : ℕ) :
    Nat.Coprime (x.num + (x.den : ℤ) * (j : ℤ)).natAbs x.den := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set N : ℤ := x.num + (x.den : ℤ) * (j : ℤ)
  set g := Nat.gcd N.natAbs x.den
  have hgN : (g : ℤ) ∣ N := Int.natCast_dvd.mpr (Nat.gcd_dvd_left N.natAbs x.den)
  have hgq : (g : ℤ) ∣ (x.den : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right N.natAbs x.den)
  have hgp : (g : ℤ) ∣ x.num := by
    have hsub : x.num = N - (x.den : ℤ) * (j : ℤ) := by simp [N]
    rw [hsub]
    exact dvd_sub hgN (dvd_mul_of_dvd_left hgq _)
  have hgp' : g ∣ x.num.natAbs := Int.natCast_dvd.mp hgp
  have hg1 : g ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hgp' (Nat.gcd_dvd_right N.natAbs x.den)
  rw [x.reduced.gcd_eq_one] at hg1
  exact Nat.eq_one_of_dvd_one hg1

private lemma shifted_div_den_formula (D : ℕ) (hD : 0 < D) (x : ℚ) (j : ℕ) :
    let g := Nat.gcd (x.num + (x.den : ℤ) * (j : ℤ)).natAbs D
    let k := D / g
    k ∈ D.divisors ∧
    ((x + (j : ℚ)) / (D : ℚ)).den = x.den * k ∧
    ((g : ℤ) ∣ x.num + (x.den : ℤ) * (j : ℤ)) ∧
    Nat.Coprime g x.den ∧
    g * k = D := by
  set N : ℤ := x.num + (x.den : ℤ) * (j : ℤ)
  set g := Nat.gcd N.natAbs D
  set k := D / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right N.natAbs hD
  have hgD : g ∣ D := Nat.gcd_dvd_right N.natAbs D
  have hgk : g * k = D := Nat.mul_div_cancel' hgD
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
    rw [hk0, mul_zero] at hgk
    omega
  have hkD : k ∈ D.divisors := Nat.mem_divisors.mpr ⟨⟨g, by rw [mul_comm, hgk]⟩, Nat.ne_of_gt hD⟩
  have hgN_nat : g ∣ N.natAbs := Nat.gcd_dvd_left N.natAbs D
  have hgN : (g : ℤ) ∣ N := Int.natCast_dvd.mpr hgN_nat
  have hcopNq : Nat.Coprime N.natAbs x.den := coprime_num_add_mul_den x j
  have hcop_gq : Nat.Coprime g x.den := hcopNq.coprime_dvd_left hgN_nat
  obtain ⟨m, hm⟩ := hgN
  have hm_abs : m.natAbs = N.natAbs / g := by
    have h1 : N.natAbs = g * m.natAbs := by
      have := congrArg Int.natAbs hm
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    rw [h1, Nat.mul_div_cancel_left _ hg_pos]
  have hcop_mq : Nat.Coprime m.natAbs x.den := by
    have hmdvd : m.natAbs ∣ N.natAbs := by
      rw [hm_abs]
      exact Nat.div_dvd_of_dvd hgN_nat
    exact hcopNq.coprime_dvd_left hmdvd
  have hcop_mk : Nat.Coprime m.natAbs k := by
    rw [hm_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_mqk : Nat.Coprime m.natAbs (x.den * k) := hcop_mq.mul_right hcop_mk
  have hden_eq : ((x + (j : ℚ)) / (D : ℚ)).den = x.den * k := by
    apply rat_den_of_coprime _ m (x.den * k) (Nat.mul_pos x.den_pos hk_pos) _ hcop_mqk
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
    have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    have hgk_q : (g : ℚ) * (k : ℚ) = (D : ℚ) := by exact_mod_cast hgk
    have hx_q : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    have hN_q : (x.num : ℚ) + (x.den : ℚ) * (j : ℚ) = (g : ℚ) * (m : ℚ) := by
      have : (N : ℚ) = (g : ℚ) * (m : ℚ) := by exact_mod_cast hm
      simpa only [N, Int.cast_add, Int.cast_mul, Int.cast_natCast] using this
    rw [Nat.cast_mul]
    have hcalc : (g : ℚ) * (((x + (j : ℚ)) / (D : ℚ)) * ((x.den : ℚ) * (k : ℚ))) =
        (g : ℚ) * (m : ℚ) := by
      calc
        (g : ℚ) * (((x + (j : ℚ)) / (D : ℚ)) * ((x.den : ℚ) * (k : ℚ)))
            = ((g : ℚ) * (k : ℚ)) / (D : ℚ) * (x * (x.den : ℚ) + (x.den : ℚ) * (j : ℚ)) := by
              ring
        _ = (D : ℚ) / (D : ℚ) * ((x.num : ℚ) + (x.den : ℚ) * (j : ℚ)) := by
              rw [hgk_q, hx_q]
        _ = (g : ℚ) * (m : ℚ) := by
              rw [div_self hD_ne, one_mul, hN_q]
    exact mul_left_cancel₀ hg_ne hcalc
  exact ⟨hkD, hden_eq, ⟨m, hm⟩, hcop_gq, hgk⟩

private lemma mod_eq_of_dvd_int_sub {g a b : ℕ} (h : (g : ℤ) ∣ (a : ℤ) - (b : ℤ)) :
    a % g = b % g := by
  by_cases hab : b ≤ a
  · have hnat : g ∣ a - b := by
      have h1 : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := Int.ofNat_sub hab
      rw [← h1] at h
      exact Int.natCast_dvd_natCast.mp h
    obtain ⟨t, ht⟩ := hnat
    have ha : a = b + g * t := by omega
    rw [ha, Nat.add_mul_mod_self_left]
  · have hba : a ≤ b := by omega
    have h' : (g : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
      have : (b : ℤ) - (a : ℤ) = -((a : ℤ) - (b : ℤ)) := by ring
      rw [this]
      exact dvd_neg.mpr h
    have hnat : g ∣ b - a := by
      have h1 : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := Int.ofNat_sub hba
      rw [← h1] at h'
      exact Int.natCast_dvd_natCast.mp h'
    obtain ⟨t, ht⟩ := hnat
    have hb : b = a + g * t := by omega
    rw [hb, Nat.add_mul_mod_self_left]

private lemma fiber_layer_card_le (D : ℕ) (hD : 0 < D) (x : ℚ) (k : ℕ) :
    ((Finset.range D).filter (fun j : ℕ => ((x + (j : ℚ)) / (D : ℚ)).den = x.den * k)).card ≤ k := by
  classical
  set F := (Finset.range D).filter (fun j : ℕ => ((x + (j : ℚ)) / (D : ℚ)).den = x.den * k)
  by_cases hne : F.Nonempty
  · obtain ⟨j0, hj0⟩ := hne
    have hj0_den : ((x + (j0 : ℚ)) / (D : ℚ)).den = x.den * k := (Finset.mem_filter.mp hj0).2
    have h0 := shifted_div_den_formula D hD x j0
    set g := Nat.gcd (x.num + (x.den : ℤ) * (j0 : ℤ)).natAbs D
    have hk_eq : D / g = k := by
      have hmul : x.den * (D / g) = x.den * k := h0.2.1.symm.trans hj0_den
      exact Nat.eq_of_mul_eq_mul_left x.den_pos hmul
    have hgk : g * k = D := by
      rw [← hk_eq]
      exact h0.2.2.2.2
    have hg0 : (g : ℤ) ∣ x.num + (x.den : ℤ) * (j0 : ℤ) := h0.2.2.1
    have hcop_gq : Nat.Coprime g x.den := h0.2.2.2.1
    have hmod : ∀ j ∈ F, j % g = j0 % g := by
      intro j hj
      have hj_den : ((x + (j : ℚ)) / (D : ℚ)).den = x.den * k := (Finset.mem_filter.mp hj).2
      have hf := shifted_div_den_formula D hD x j
      set gj := Nat.gcd (x.num + (x.den : ℤ) * (j : ℤ)).natAbs D
      have hkj : D / gj = k := by
        have hmul : x.den * (D / gj) = x.den * k := hf.2.1.symm.trans hj_den
        exact Nat.eq_of_mul_eq_mul_left x.den_pos hmul
      have hgj_k : gj * k = D := by
        rw [← hkj]
        exact hf.2.2.2.2
      have hk_pos : 0 < k := by
        by_contra h
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hgk
        omega
      have hgj_eq : gj = g := Nat.eq_of_mul_eq_mul_right hk_pos (hgj_k.trans hgk.symm)
      have hgj_dvd : (g : ℤ) ∣ x.num + (x.den : ℤ) * (j : ℤ) := by
        rw [← hgj_eq]
        exact hf.2.2.1
      have hdiff : (g : ℤ) ∣ (x.den : ℤ) * ((j : ℤ) - (j0 : ℤ)) := by
        have : (x.den : ℤ) * ((j : ℤ) - (j0 : ℤ)) =
            (x.num + (x.den : ℤ) * (j : ℤ)) - (x.num + (x.den : ℤ) * (j0 : ℤ)) := by ring
        rw [this]
        exact dvd_sub hgj_dvd hg0
      have hdiff_nat : g ∣ x.den * ((j : ℤ) - (j0 : ℤ)).natAbs := by
        have h1 := Int.natCast_dvd.mp hdiff
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
      have hdvd_abs : g ∣ ((j : ℤ) - (j0 : ℤ)).natAbs := hcop_gq.dvd_of_dvd_mul_left hdiff_nat
      exact mod_eq_of_dvd_int_sub (Int.natCast_dvd.mpr hdvd_abs)
    have hsub : F.image (fun j => j / g) ⊆ Finset.range k := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
      have hjD : j < D := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      rw [← hgk] at hjD
      exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hjD)
    have hinj : (F.image (fun j => j / g)).card = F.card := by
      apply Finset.card_image_of_injOn
      intro j1 hj1 j2 hj2 heq
      have hm1 : j1 % g = j0 % g := hmod j1 hj1
      have hm2 : j2 % g = j0 % g := hmod j2 hj2
      dsimp only at heq
      have hd1 := Nat.div_add_mod j1 g
      have hd2 := Nat.div_add_mod j2 g
      rw [← hd1, ← hd2, heq, hm1, hm2]
    calc
      F.card = (F.image (fun j => j / g)).card := hinj.symm
      _ ≤ (Finset.range k).card := Finset.card_le_card hsub
      _ = k := Finset.card_range k
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le k

private lemma farey_gap_real {M : ℕ} {q1 q2 : ℚ} (hlt : q1 < q2)
    (hd1 : q1.den ≤ M) (hd2 : q2.den ≤ M) :
    (1 : ℝ) / (q2.den : ℝ) ≤ (M : ℝ) * ((q2 : ℝ) - (q1 : ℝ)) ∧
    (1 : ℝ) / (q1.den : ℝ) ≤ (M : ℝ) * ((q2 : ℝ) - (q1 : ℝ)) := by
  have h1pos_q : (0 : ℚ) < (q1.den : ℚ) := Nat.cast_pos.mpr q1.den_pos
  have h2pos_q : (0 : ℚ) < (q2.den : ℚ) := Nat.cast_pos.mpr q2.den_pos
  have h1ne_q : (q1.den : ℚ) ≠ 0 := ne_of_gt h1pos_q
  have h2ne_q : (q2.den : ℚ) ≠ 0 := ne_of_gt h2pos_q
  have hdiff_q : (q2 - q1) * ((q2.den : ℚ) * (q1.den : ℚ)) =
      ((q2.num * (q1.den : ℤ) - q1.num * (q2.den : ℤ) : ℤ) : ℚ) := by
    have h1 := Rat.mul_den_eq_num q1
    have h2 := Rat.mul_den_eq_num q2
    push_cast
    calc
      (q2 - q1) * ((q2.den : ℚ) * (q1.den : ℚ))
          = (q2 * (q2.den : ℚ)) * (q1.den : ℚ) - (q1 * (q1.den : ℚ)) * (q2.den : ℚ) := by ring
      _ = (q2.num : ℚ) * (q1.den : ℚ) - (q1.num : ℚ) * (q2.den : ℚ) := by rw [h1, h2]
  have hnum_pos_q : (0 : ℚ) < ((q2.num * (q1.den : ℤ) - q1.num * (q2.den : ℤ) : ℤ) : ℚ) := by
    rw [← hdiff_q]
    exact mul_pos (sub_pos.mpr hlt) (mul_pos h2pos_q h1pos_q)
  have hnum_pos_z : (0 : ℤ) < q2.num * (q1.den : ℤ) - q1.num * (q2.den : ℤ) := by
    exact_mod_cast hnum_pos_q
  have hnum_ge_1 : (1 : ℚ) ≤ ((q2.num * (q1.den : ℤ) - q1.num * (q2.den : ℤ) : ℤ) : ℚ) := by
    have : (1 : ℤ) ≤ q2.num * (q1.den : ℤ) - q1.num * (q2.den : ℤ) := by omega
    exact_mod_cast this
  have hprod_ge_q : (1 : ℚ) ≤ (q2 - q1) * ((q2.den : ℚ) * (q1.den : ℚ)) := by
    rw [hdiff_q]
    exact hnum_ge_1
  have hprod_ge_r : (1 : ℝ) ≤ ((q2 : ℝ) - (q1 : ℝ)) * ((q2.den : ℝ) * (q1.den : ℝ)) := by
    exact_mod_cast hprod_ge_q
  have h1pos_r : (0 : ℝ) < (q1.den : ℝ) := Nat.cast_pos.mpr q1.den_pos
  have h2pos_r : (0 : ℝ) < (q2.den : ℝ) := Nat.cast_pos.mpr q2.den_pos
  have hd1_r : (q1.den : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hd1
  have hd2_r : (q2.den : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hd2
  have hsub_nn : 0 ≤ (q2 : ℝ) - (q1 : ℝ) := by
    have : (q1 : ℝ) < (q2 : ℝ) := Rat.cast_lt.mpr hlt
    linarith
  constructor
  · rw [div_le_iff₀ h2pos_r]
    calc
      (1 : ℝ) ≤ ((q2 : ℝ) - (q1 : ℝ)) * ((q2.den : ℝ) * (q1.den : ℝ)) := hprod_ge_r
      _ = (q1.den : ℝ) * (((q2 : ℝ) - (q1 : ℝ)) * (q2.den : ℝ)) := by ring
      _ ≤ (M : ℝ) * (((q2 : ℝ) - (q1 : ℝ)) * (q2.den : ℝ)) :=
          mul_le_mul_of_nonneg_right hd1_r (mul_nonneg hsub_nn (le_of_lt h2pos_r))
      _ = (M : ℝ) * ((q2 : ℝ) - (q1 : ℝ)) * (q2.den : ℝ) := by ring
  · rw [div_le_iff₀ h1pos_r]
    calc
      (1 : ℝ) ≤ ((q2 : ℝ) - (q1 : ℝ)) * ((q2.den : ℝ) * (q1.den : ℝ)) := hprod_ge_r
      _ = (q2.den : ℝ) * (((q2 : ℝ) - (q1 : ℝ)) * (q1.den : ℝ)) := by ring
      _ ≤ (M : ℝ) * (((q2 : ℝ) - (q1 : ℝ)) * (q1.den : ℝ)) :=
          mul_le_mul_of_nonneg_right hd2_r (mul_nonneg hsub_nn (le_of_lt h1pos_r))
      _ = (M : ℝ) * ((q2 : ℝ) - (q1 : ℝ)) * (q1.den : ℝ) := by ring

private lemma farey_spacing_span (M : ℕ) :
    ∀ k : ℕ, ∀ (T : Finset ℚ) (hne : T.Nonempty) (a : ℚ),
      T.card = k → a ∈ T → (∀ x ∈ T, x.den ≤ M) →
      (∑ x ∈ T.erase a, (1 : ℝ) / (x.den : ℝ)) ≤
        (M : ℝ) * ((T.max' hne : ℝ) - (T.min' hne : ℝ)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro T hne _ hcard _ _
    have hpos := Finset.card_pos.mpr hne
    omega
  | succ k ih =>
    intro T hne a hcard ha hden
    by_cases hk0 : k = 0
    · have hcard1 : T.card = 1 := by omega
      have hT : T = {a} := Finset.card_eq_one.mp hcard1 |>.elim fun b hb => by
        rw [hb] at ha
        have hab : a = b := Finset.mem_singleton.mp ha
        rw [hb, hab]
      have her : T.erase a = ∅ := by rw [hT]; simp
      have hmin_le : (T.min' hne : ℝ) ≤ (T.max' hne : ℝ) :=
        Rat.cast_le.mpr (Finset.min'_le T (T.max' hne) (Finset.max'_mem T hne))
      rw [her, Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr hmin_le)
    · set mx := T.max' hne
      set mn := T.min' hne
      have hmx_mem : mx ∈ T := Finset.max'_mem T hne
      have hmn_mem : mn ∈ T := Finset.min'_mem T hne
      by_cases hmx_ne : mx ≠ a
      · set T' := T.erase mx
        have ha' : a ∈ T' := Finset.mem_erase.mpr ⟨hmx_ne.symm, ha⟩
        have hne' : T'.Nonempty := ⟨a, ha'⟩
        have hcard' : T'.card = k := by rw [Finset.card_erase_of_mem hmx_mem, hcard]; omega
        have hden' : ∀ x ∈ T', x.den ≤ M := fun x hx => hden x (Finset.mem_of_mem_erase hx)
        have hih := ih T' hne' a hcard' ha' hden'
        set mx' := T'.max' hne'
        set mn' := T'.min' hne'
        have hmx'_memT' : mx' ∈ T' := Finset.max'_mem T' hne'
        have hmx'_memT : mx' ∈ T := Finset.mem_of_mem_erase hmx'_memT'
        have hmx'_ne : mx' ≠ mx := (Finset.mem_erase.mp hmx'_memT').1
        have hmx'_le : mx' ≤ mx := Finset.le_max' T mx' hmx'_memT
        have hmx'_lt : mx' < mx := lt_of_le_of_ne hmx'_le hmx'_ne
        have hgap := (farey_gap_real hmx'_lt (hden mx' hmx'_memT) (hden mx hmx_mem)).1
        have hmn_le : (mn : ℝ) ≤ (mn' : ℝ) :=
          Rat.cast_le.mpr (Finset.min'_le T mn' (Finset.mem_of_mem_erase (Finset.min'_mem T' hne')))
        have hsum_eq : (∑ x ∈ T.erase a, (1 : ℝ) / (x.den : ℝ)) =
            (1 : ℝ) / (mx.den : ℝ) + ∑ x ∈ T'.erase a, (1 : ℝ) / (x.den : ℝ) := by
          have hins : T.erase a = insert mx (T'.erase a) := by
            ext x
            simp only [T', Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxa, hxT⟩
              by_cases hxmx : x = mx
              · exact Or.inl hxmx
              · exact Or.inr ⟨hxa, hxmx, hxT⟩
            · rintro (rfl | ⟨hxa, _, hxT⟩)
              · exact ⟨hmx_ne, hmx_mem⟩
              · exact ⟨hxa, hxT⟩
          have hnm : mx ∉ T'.erase a := by simp [T']
          rw [hins, Finset.sum_insert hnm]
        rw [hsum_eq]
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        calc
          (1 : ℝ) / (mx.den : ℝ) + ∑ x ∈ T'.erase a, (1 : ℝ) / (x.den : ℝ)
              ≤ (M : ℝ) * ((mx : ℝ) - (mx' : ℝ)) + (M : ℝ) * ((mx' : ℝ) - (mn' : ℝ)) := add_le_add hgap hih
          _ ≤ (M : ℝ) * ((mx : ℝ) - (mx' : ℝ)) + (M : ℝ) * ((mx' : ℝ) - (mn : ℝ)) := by
                have : (mx' : ℝ) - (mn' : ℝ) ≤ (mx' : ℝ) - (mn : ℝ) := by linarith
                linarith [mul_le_mul_of_nonneg_left this hM_nn]
          _ = (M : ℝ) * ((mx : ℝ) - (mn : ℝ)) := by ring
      · have hmx_eq : mx = a := not_not.mp hmx_ne
        have hmn_ne : mn ≠ a := by
          intro hmn_eq
          have hall : ∀ x ∈ T, x = a := by
            intro x hx
            have h1 : a ≤ x := hmn_eq ▸ Finset.min'_le T x hx
            have h2 : x ≤ a := hmx_eq ▸ Finset.le_max' T x hx
            exact le_antisymm h2 h1
          have hsub : T ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_singleton] at hle
          omega
        set T' := T.erase mn
        have ha' : a ∈ T' := Finset.mem_erase.mpr ⟨hmn_ne.symm, ha⟩
        have hne' : T'.Nonempty := ⟨a, ha'⟩
        have hcard' : T'.card = k := by rw [Finset.card_erase_of_mem hmn_mem, hcard]; omega
        have hden' : ∀ x ∈ T', x.den ≤ M := fun x hx => hden x (Finset.mem_of_mem_erase hx)
        have hih := ih T' hne' a hcard' ha' hden'
        set mx' := T'.max' hne'
        set mn' := T'.min' hne'
        have hmn'_memT' : mn' ∈ T' := Finset.min'_mem T' hne'
        have hmn'_memT : mn' ∈ T := Finset.mem_of_mem_erase hmn'_memT'
        have hmn'_ne : mn' ≠ mn := (Finset.mem_erase.mp hmn'_memT').1
        have hmn_le' : mn ≤ mn' := Finset.min'_le T mn' hmn'_memT
        have hmn_lt : mn < mn' := lt_of_le_of_ne hmn_le' hmn'_ne.symm
        have hgap := (farey_gap_real hmn_lt (hden mn hmn_mem) (hden mn' hmn'_memT)).2
        have hmx'_le : (mx' : ℝ) ≤ (mx : ℝ) :=
          Rat.cast_le.mpr (Finset.le_max' T mx' (Finset.mem_of_mem_erase (Finset.max'_mem T' hne')))
        have hsum_eq : (∑ x ∈ T.erase a, (1 : ℝ) / (x.den : ℝ)) =
            (1 : ℝ) / (mn.den : ℝ) + ∑ x ∈ T'.erase a, (1 : ℝ) / (x.den : ℝ) := by
          have hins : T.erase a = insert mn (T'.erase a) := by
            ext x
            simp only [T', Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxa, hxT⟩
              by_cases hxmn : x = mn
              · exact Or.inl hxmn
              · exact Or.inr ⟨hxa, hxmn, hxT⟩
            · rintro (rfl | ⟨hxa, _, hxT⟩)
              · exact ⟨hmn_ne, hmn_mem⟩
              · exact ⟨hxa, hxT⟩
          have hnm : mn ∉ T'.erase a := by simp [T']
          rw [hins, Finset.sum_insert hnm]
        rw [hsum_eq]
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        calc
          (1 : ℝ) / (mn.den : ℝ) + ∑ x ∈ T'.erase a, (1 : ℝ) / (x.den : ℝ)
              ≤ (M : ℝ) * ((mn' : ℝ) - (mn : ℝ)) + (M : ℝ) * ((mx' : ℝ) - (mn' : ℝ)) := add_le_add hgap hih
          _ ≤ (M : ℝ) * ((mn' : ℝ) - (mn : ℝ)) + (M : ℝ) * ((mx : ℝ) - (mn' : ℝ)) := by
                have : (mx' : ℝ) - (mn' : ℝ) ≤ (mx : ℝ) - (mn' : ℝ) := by linarith
                linarith [mul_le_mul_of_nonneg_left this hM_nn]
          _ = (M : ℝ) * ((mx : ℝ) - (mn : ℝ)) := by ring

theorem Conjectures.Goldbach.Hpz64sAnchor : (by
  classical
  exact
    ∀ (D M R : ℕ) (S : Finset ℕ) (z : ℕ → ℚ) (y e : ℝ) (a : ℕ),
      0 < D → 0 < M → 0 ≤ e → S ⊆ Finset.range D → a ∈ S →
      (∀ q : ℕ, 1 ≤ q → q ≤ M →
        q * (∑ k ∈ D.divisors.filter (fun k => q*k ≤ M), k) ≤ R) →
      (∀ j ∈ S, (z j).den ≤ M ∧ |y + (j : ℝ)/(D : ℝ) - (z j : ℝ)| ≤ e) →
      let C := fun j : ℕ => (D : ℚ) * z j - (j : ℚ)
      ((S.filter (fun j => C j ≠ C a)).card : ℝ) ≤ 2*(D : ℝ)*e*(M : ℝ)*(R : ℝ)) := by
  classical
  intro D M R S z y e a hD hM he hSD haS hR hz
  set C : ℕ → ℚ := fun j => (D : ℚ) * z j - (j : ℚ)
  set S' := S.filter (fun j => C j ≠ C a)
  set T := S.image C
  have haT : C a ∈ T := Finset.mem_image.mpr ⟨a, haS, rfl⟩
  have hTne : T.Nonempty := ⟨C a, haT⟩
  have hD_ne_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_ne_r : (D : ℝ) ≠ 0 := ne_of_gt hD_pos_r
  have hzj_eq : ∀ j : ℕ, z j = (C j + (j : ℚ)) / (D : ℚ) := by
    intro j
    simp only [C]
    field_simp [hD_ne_q]
    ring
  have hT_props : ∀ x ∈ T, x.den ≤ M ∧
      (D : ℝ) * y - (D : ℝ) * e ≤ (x : ℝ) ∧ (x : ℝ) ≤ (D : ℝ) * y + (D : ℝ) * e := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hjS, rfl⟩
    have hzj := hz j hjS
    have hform := shifted_div_den_formula D hD (C j) j
    have hden_z : (z j).den = (C j).den * (D / Nat.gcd ((C j).num + ((C j).den : ℤ) * (j : ℤ)).natAbs D) := by
      rw [hzj_eq j]
      exact hform.2.1
    have hk_pos : 0 < D / Nat.gcd ((C j).num + ((C j).den : ℤ) * (j : ℤ)).natAbs D :=
      Nat.pos_of_mem_divisors hform.1
    have hden_le : (C j).den ≤ M := by
      have h1 : (C j).den ≤ (z j).den := by
        rw [hden_z]
        exact Nat.le_mul_of_pos_right _ hk_pos
      exact le_trans h1 hzj.1
    have hdiff_r : (C j : ℝ) - (D : ℝ) * y = (D : ℝ) * ((z j : ℝ) - (y + (j : ℝ) / (D : ℝ))) := by
      simp only [C]
      push_cast
      field_simp [hD_ne_r]
      ring
    have habs : |(z j : ℝ) - (y + (j : ℝ) / (D : ℝ))| ≤ e := by
      rw [abs_sub_comm]
      exact hzj.2
    have hbounds := abs_le.mp habs
    have hlo : (D : ℝ) * y - (D : ℝ) * e ≤ (C j : ℝ) := by
      have := mul_le_mul_of_nonneg_left hbounds.1 (le_of_lt hD_pos_r)
      linarith [hdiff_r]
    have hhi : (C j : ℝ) ≤ (D : ℝ) * y + (D : ℝ) * e := by
      have := mul_le_mul_of_nonneg_left hbounds.2 (le_of_lt hD_pos_r)
      linarith [hdiff_r]
    exact ⟨hden_le, hlo, hhi⟩
  have hfiber_bound : ∀ x ∈ T, ((S'.filter (fun j => C j = x)).card : ℝ) ≤
      (R : ℝ) * ((1 : ℝ) / (x.den : ℝ)) := by
    intro x hx
    set K := D.divisors.filter (fun k => x.den * k ≤ M)
    have hcov : S'.filter (fun j => C j = x) ⊆
        K.biUnion (fun k => (Finset.range D).filter (fun j : ℕ => ((x + (j : ℚ)) / (D : ℚ)).den = x.den * k)) := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjS : j ∈ S := (Finset.mem_filter.mp hj'.1).1
      have hCx : C j = x := hj'.2
      have hform := shifted_div_den_formula D hD x j
      set k := D / Nat.gcd (x.num + (x.den : ℤ) * (j : ℤ)).natAbs D
      have hden_eq : (z j).den = x.den * k := by
        rw [hzj_eq j, hCx]
        exact hform.2.1
      have hkK : k ∈ K := Finset.mem_filter.mpr ⟨hform.1, by rw [← hden_eq]; exact (hz j hjS).1⟩
      exact Finset.mem_biUnion.mpr ⟨k, hkK, Finset.mem_filter.mpr ⟨hSD hjS, hform.2.1⟩⟩
    have hcard_nat : (S'.filter (fun j => C j = x)).card ≤ ∑ k ∈ K, k := by
      calc
        (S'.filter (fun j => C j = x)).card
            ≤ (K.biUnion (fun k => (Finset.range D).filter
                (fun j : ℕ => ((x + (j : ℚ)) / (D : ℚ)).den = x.den * k))).card :=
              Finset.card_le_card hcov
        _ ≤ ∑ k ∈ K, ((Finset.range D).filter
              (fun j : ℕ => ((x + (j : ℚ)) / (D : ℚ)).den = x.den * k)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ k ∈ K, k := Finset.sum_le_sum fun k _ => fiber_layer_card_le D hD x k
    have hmul_nat : x.den * (S'.filter (fun j => C j = x)).card ≤ R := by
      have h1 : x.den * (S'.filter (fun j => C j = x)).card ≤ x.den * ∑ k ∈ K, k :=
        Nat.mul_le_mul_left x.den hcard_nat
      have h2 := hR x.den x.den_pos (hT_props x hx).1
      exact le_trans h1 h2
    have hmul_r : (x.den : ℝ) * ((S'.filter (fun j => C j = x)).card : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast hmul_nat
    have hxpos : (0 : ℝ) < (x.den : ℝ) := Nat.cast_pos.mpr x.den_pos
    calc
      ((S'.filter (fun j => C j = x)).card : ℝ)
          ≤ (R : ℝ) / (x.den : ℝ) := (le_div_iff₀ hxpos).mpr (by linarith)
      _ = (R : ℝ) * ((1 : ℝ) / (x.den : ℝ)) := by ring
  have hmaps : ∀ j ∈ S', C j ∈ T.erase (C a) := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨hj'.2, Finset.mem_image.mpr ⟨j, hj'.1, rfl⟩⟩
  have hS'_card : S'.card = ∑ x ∈ T.erase (C a), (S'.filter (fun j => C j = x)).card := by
    have h1 := Finset.sum_fiberwise_of_maps_to (f := fun _ => (1 : ℕ)) hmaps
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one] at h1
    exact h1.symm
  have hspan := farey_spacing_span M T.card T hTne (C a) rfl haT (fun x hx => (hT_props x hx).1)
  have hmax_le : (T.max' hTne : ℝ) ≤ (D : ℝ) * y + (D : ℝ) * e :=
    (hT_props (T.max' hTne) (Finset.max'_mem T hTne)).2.2
  have hmin_ge : (D : ℝ) * y - (D : ℝ) * e ≤ (T.min' hTne : ℝ) :=
    (hT_props (T.min' hTne) (Finset.min'_mem T hTne)).2.1
  have hsum_spacing : (∑ x ∈ T.erase (C a), (1 : ℝ) / (x.den : ℝ)) ≤
      (M : ℝ) * (2 * (D : ℝ) * e) := by
    have hdiff : (T.max' hTne : ℝ) - (T.min' hTne : ℝ) ≤ 2 * (D : ℝ) * e := by linarith
    calc
      (∑ x ∈ T.erase (C a), (1 : ℝ) / (x.den : ℝ))
          ≤ (M : ℝ) * ((T.max' hTne : ℝ) - (T.min' hTne : ℝ)) := hspan
      _ ≤ (M : ℝ) * (2 * (D : ℝ) * e) := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg M)
  have hS'_r : (S'.card : ℝ) = ∑ x ∈ T.erase (C a), ((S'.filter (fun j => C j = x)).card : ℝ) := by
    rw [hS'_card, Nat.cast_sum]
  calc
    (S'.card : ℝ) = ∑ x ∈ T.erase (C a), ((S'.filter (fun j => C j = x)).card : ℝ) := hS'_r
    _ ≤ ∑ x ∈ T.erase (C a), (R : ℝ) * ((1 : ℝ) / (x.den : ℝ)) :=
        Finset.sum_le_sum fun x hx => hfiber_bound x (Finset.mem_of_mem_erase hx)
    _ = (R : ℝ) * ∑ x ∈ T.erase (C a), (1 : ℝ) / (x.den : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (R : ℝ) * ((M : ℝ) * (2 * (D : ℝ) * e)) :=
        mul_le_mul_of_nonneg_left hsum_spacing (Nat.cast_nonneg R)
    _ = 2 * (D : ℝ) * e * (M : ℝ) * (R : ℝ) := by ring
