import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

private lemma x_mem_Ioc {N q r : ℕ} (_ : 4 ≤ N) (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≤ r) (hlt : q * r < N) :
    let x := Real.pi * (1 - |Real.log (r : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ))
    0 < x ∧ x ≤ Real.pi := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q from lt_of_lt_of_le (by norm_num) hq.two_le)
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r from lt_of_lt_of_le (by norm_num) hr.two_le)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hqr_le : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hlog_le : Real.log (q : ℝ) ≤ Real.log (r : ℝ) := Real.log_le_log hq_pos hqr_le
  have habs : |Real.log (r : ℝ) - Real.log (q : ℝ)| = Real.log (r : ℝ) - Real.log (q : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr hlog_le)
  have hprod_lt : (q : ℝ) * (r : ℝ) < (N : ℝ) := by exact_mod_cast hlt
  have hlogN_gt : Real.log ((q : ℝ) * (r : ℝ)) < Real.log (N : ℝ) :=
    Real.log_lt_log (mul_pos hq_pos hr_pos) hprod_lt
  have hlog_mul : Real.log ((q : ℝ) * (r : ℝ)) = Real.log (q : ℝ) + Real.log (r : ℝ) :=
    Real.log_mul hq_pos.ne' hr_pos.ne'
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have : 0 < Real.log (r : ℝ) := Real.log_pos hr1
    linarith
  have hdiv_nonneg : 0 ≤ (Real.log (r : ℝ) - Real.log (q : ℝ)) / Real.log (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr hlog_le) hlogN_pos.le
  have hdiv_lt : (Real.log (r : ℝ) - Real.log (q : ℝ)) / Real.log (N : ℝ) < 1 :=
    (div_lt_one hlogN_pos).mpr (by linarith)
  dsimp only
  rw [habs]
  exact ⟨mul_pos Real.pi_pos (by linarith), mul_le_of_le_one_right Real.pi_pos.le (by linarith)⟩

private lemma y_pos_of_mem {N q r : ℕ} (hN : 4 ≤ N) (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≤ r) (hlt : q * r < N) :
    0 < 1 - Real.cos (Real.pi * (1 - |Real.log (r : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ))) := by
  have hx := x_mem_Ioc hN hq hr hqr hlt
  have hcos : Real.cos (Real.pi * (1 - |Real.log (r : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ))) <
      Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
  rw [Real.cos_zero] at hcos
  linarith

private lemma y_eq_two_of_diag (N q : ℕ) :
    1 - Real.cos (Real.pi * (1 - |Real.log (q : ℝ) - Real.log (q : ℝ)| / Real.log (N : ℝ))) = 2 := by
  simp [Real.cos_pi]
  norm_num

private lemma pair_diag_or_eq_of_y_eq {N : ℕ} (hN : 4 ≤ N) {a b : ℕ × ℕ}
    (ha1 : a.1.Prime) (ha2 : a.2.Prime) (ha_le : a.1 ≤ a.2) (ha_lt : a.1 * a.2 < N)
    (hb1 : b.1.Prime) (hb2 : b.2.Prime) (hb_le : b.1 ≤ b.2) (hb_lt : b.1 * b.2 < N)
    (hy : 1 - Real.cos (Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))) =
          1 - Real.cos (Real.pi * (1 - |Real.log (b.2 : ℝ) - Real.log (b.1 : ℝ)| / Real.log (N : ℝ)))) :
    (a.1 = a.2 ∧ b.1 = b.2) ∨ a = b := by
  have hxa := x_mem_Ioc hN ha1 ha2 ha_le ha_lt
  have hxb := x_mem_Ioc hN hb1 hb2 hb_le hb_lt
  have hcos :
      Real.cos (Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))) =
      Real.cos (Real.pi * (1 - |Real.log (b.2 : ℝ) - Real.log (b.1 : ℝ)| / Real.log (N : ℝ))) := by
    linarith
  have hx_eq :
      Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ)) =
      Real.pi * (1 - |Real.log (b.2 : ℝ) - Real.log (b.1 : ℝ)| / Real.log (N : ℝ)) :=
    Real.strictAntiOn_cos.injOn ⟨hxa.1.le, hxa.2⟩ ⟨hxb.1.le, hxb.2⟩ hcos
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have habs_eq :
      |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| =
      |Real.log (b.2 : ℝ) - Real.log (b.1 : ℝ)| := by
    have h1 : 1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ) =
              1 - |Real.log (b.2 : ℝ) - Real.log (b.1 : ℝ)| / Real.log (N : ℝ) :=
      mul_left_cancel₀ hpi_ne hx_eq
    have h2 : |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ) =
              |Real.log (b.2 : ℝ) - Real.log (b.1 : ℝ)| / Real.log (N : ℝ) := by linarith
    exact (div_left_inj₀ hlogN_pos.ne').mp h2
  have ha1_pos : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast ha1.pos
  have ha2_pos : (0 : ℝ) < (a.2 : ℝ) := by exact_mod_cast ha2.pos
  have hb1_pos : (0 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hb1.pos
  have hb2_pos : (0 : ℝ) < (b.2 : ℝ) := by exact_mod_cast hb2.pos
  have hlog_sub_eq :
      Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ) =
      Real.log (b.2 : ℝ) - Real.log (b.1 : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha1_pos (by exact_mod_cast ha_le))),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb1_pos (by exact_mod_cast hb_le)))] at habs_eq
    exact habs_eq
  rw [← Real.log_div ha2_pos.ne' ha1_pos.ne', ← Real.log_div hb2_pos.ne' hb1_pos.ne'] at hlog_sub_eq
  have hdiv_eq : (a.2 : ℝ) / (a.1 : ℝ) = (b.2 : ℝ) / (b.1 : ℝ) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos ha2_pos ha1_pos))
      (Set.mem_Ioi.mpr (div_pos hb2_pos hb1_pos)) hlog_sub_eq
  have hmul_r : (a.2 : ℝ) * (b.1 : ℝ) = (b.2 : ℝ) * (a.1 : ℝ) := by
    field_simp [ha1_pos.ne', hb1_pos.ne'] at hdiv_eq
    linarith
  have hmul : a.2 * b.1 = b.2 * a.1 := by exact_mod_cast hmul_r
  by_cases hdiag : a.1 = a.2
  · left
    refine ⟨hdiag, ?_⟩
    rw [hdiag] at hmul
    have hb_eq : b.1 = b.2 := Nat.eq_of_mul_eq_mul_left ha2.pos (by linarith)
    exact hb_eq
  · right
    have hdvd_mul : a.1 ∣ a.2 * b.1 := ⟨b.2, by linarith⟩
    have hndvd : ¬ a.1 ∣ a.2 := fun hd => hdiag ((Nat.prime_dvd_prime_iff_eq ha1 ha2).mp hd)
    have hdvd_b1 : a.1 ∣ b.1 := (ha1.dvd_mul.mp hdvd_mul).resolve_left hndvd
    have h1 : a.1 = b.1 := (Nat.prime_dvd_prime_iff_eq ha1 hb1).mp hdvd_b1
    have h2 : a.2 = b.2 := by
      rw [h1] at hmul
      exact Nat.eq_of_mul_eq_mul_right hb1.pos hmul
    exact Prod.ext h1 h2

private lemma coeffs_eq_zero_of_rational_sum {α : Type*} [DecidableEq α]
    (S : Finset α) (y c : α → ℝ)
    (hy_pos : ∀ a ∈ S, 0 < y a)
    (hy_inj : ∀ a ∈ S, ∀ b ∈ S, y a = y b → a = b)
    (hsum : ∀ t : ℝ, 0 ≤ t → ∑ a ∈ S, c a / (1 + t * y a) = 0) :
    ∀ a ∈ S, c a = 0 := by
  let P : Polynomial ℝ :=
    ∑ a ∈ S, Polynomial.C (c a) * ∏ b ∈ S.erase a, (1 + Polynomial.X * Polynomial.C (y b))
  have hPeval : ∀ t : ℝ,
      P.eval t = ∑ a ∈ S, c a * ∏ b ∈ S.erase a, (1 + t * y b) := by
    intro t
    change Polynomial.evalRingHom t P = _
    simp only [P, map_sum, map_mul, map_prod, map_add, map_one]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  have hroot_nat : ∀ n : ℕ, P.IsRoot (n : ℝ) := by
    intro n
    show P.eval (n : ℝ) = 0
    rw [hPeval]
    have hmul :
        (∏ b ∈ S, (1 + (n : ℝ) * y b)) * ∑ a ∈ S, c a / (1 + (n : ℝ) * y a) =
        ∑ a ∈ S, c a * ∏ b ∈ S.erase a, (1 + (n : ℝ) * y b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hden_pos : 0 < 1 + (n : ℝ) * y a := by
        have := mul_nonneg (Nat.cast_nonneg n) (hy_pos a ha).le
        linarith
      rw [← Finset.mul_prod_erase S (fun b => 1 + (n : ℝ) * y b) ha]
      field_simp [hden_pos.ne']
    rw [← hmul, hsum (n : ℝ) (Nat.cast_nonneg n), mul_zero]
  have hinf : Set.Infinite {t : ℝ | P.IsRoot t} :=
    Set.infinite_of_injective_forall_mem Nat.cast_injective hroot_nat
  have hPzero : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
  intro a ha
  let t0 : ℝ := -(y a)⁻¹
  have hya_ne : y a ≠ 0 := (hy_pos a ha).ne'
  have hzero_t0 : ∑ a' ∈ S, c a' * ∏ b ∈ S.erase a', (1 + t0 * y b) = 0 := by
    rw [← hPeval t0, hPzero, Polynomial.eval_zero]
  have hsingle :
      ∑ a' ∈ S, c a' * ∏ b ∈ S.erase a', (1 + t0 * y b) =
      c a * ∏ b ∈ S.erase a, (1 + t0 * y b) := by
    refine Finset.sum_eq_single a ?_ (fun h => (h ha).elim)
    intro a' ha' hne
    have hmem : a ∈ S.erase a' := Finset.mem_erase.mpr ⟨hne.symm, ha⟩
    have hterm_zero : 1 + t0 * y a = 0 := by
      dsimp only [t0]
      field_simp [hya_ne]
      ring
    rw [Finset.prod_eq_zero hmem hterm_zero, mul_zero]
  rw [hsingle] at hzero_t0
  have hprod_ne : ∏ b ∈ S.erase a, (1 + t0 * y b) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro b hb hzero_b
    have hb_ne : b ≠ a := (Finset.mem_erase.mp hb).1
    have hb_mem : b ∈ S := (Finset.mem_erase.mp hb).2
    have hy_eq : y b = y a := by
      dsimp only [t0] at hzero_b
      have h1 : (y a)⁻¹ * y b = 1 := by linarith
      have h2 := congr_arg (fun u => y a * u) h1
      field_simp [hya_ne] at h2
      linarith
    exact hb_ne (hy_inj b hb_mem a ha hy_eq)
  exact (mul_eq_zero.mp hzero_t0).resolve_right hprod_ne

private lemma exists_weights_of_two_diag (S : Finset (ℕ × ℕ)) (y : ℕ × ℕ → ℝ) (G : ℝ)
    (hdiag_y : ∀ a ∈ S, a.1 = a.2 → y a = 2)
    (hcard : 2 ≤ (S.filter (fun a => a.1 = a.2)).card) :
    ∃ w : ℕ × ℕ → ℝ,
      (∀ a ∈ S, 0 ≤ w a) ∧
      (∃ a ∈ S, w a ≠ 1) ∧
      (∀ t : ℝ, 0 ≤ t → G + ∑ a ∈ S, (1 + t * y a)⁻¹ = G + ∑ a ∈ S, w a / (1 + t * y a)) := by
  have hlt1 : 1 < (S.filter (fun a => a.1 = a.2)).card := by omega
  rcases Finset.one_lt_card.mp hlt1 with ⟨a1, ha1f, a2, ha2f, hne⟩
  have ha1S : a1 ∈ S := (Finset.mem_filter.mp ha1f).1
  have hd1 : a1.1 = a1.2 := (Finset.mem_filter.mp ha1f).2
  have ha2S : a2 ∈ S := (Finset.mem_filter.mp ha2f).1
  have hd2 : a2.1 = a2.2 := (Finset.mem_filter.mp ha2f).2
  have hy1 : y a1 = 2 := hdiag_y a1 ha1S hd1
  have hy2 : y a2 = 2 := hdiag_y a2 ha2S hd2
  let w : ℕ × ℕ → ℝ := fun a => if a = a1 then 0 else if a = a2 then 2 else 1
  refine ⟨w, ?_, ⟨a1, ha1S, by simp [w]⟩, ?_⟩
  · intro a _
    dsimp only [w]
    split_ifs <;> norm_num
  · intro t _
    congr 1
    have hdiff : ∑ a ∈ S, (w a / (1 + t * y a) - (1 + t * y a)⁻¹) = 0 := by
      have hterm :
          ∀ a ∈ S, w a / (1 + t * y a) - (1 + t * y a)⁻¹ =
            if a = a1 then -(1 + t * 2)⁻¹ else if a = a2 then (1 + t * 2)⁻¹ else 0 := by
        intro a _
        dsimp only [w]
        by_cases h1 : a = a1
        · subst h1
          simp [hy1]
        · by_cases h2 : a = a2
          · subst h2
            simp [h1, hy2]
            ring
          · simp [h1, h2]
      rw [Finset.sum_congr rfl hterm]
      have hsub : {a1, a2} ⊆ S := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · simp [Finset.sum_pair hne, hne.symm]
      · intro a _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2]
    rw [Finset.sum_sub_distrib] at hdiff
    linarith

theorem Conjectures.Goldbach.ExplorepBRatioSquareAmbiguity : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
    let G : ℝ := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card : ℝ)
    let x : ℕ × ℕ → ℝ := fun a => Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
    let y : ℕ × ℕ → ℝ := fun a => 1 - Real.cos (x a)
    let R : ℝ → ℝ := fun t => G + ∑ a ∈ S, (1 + t * y a)⁻¹
    ((∃ w : ℕ × ℕ → ℝ, (∀ a ∈ S, 0 ≤ w a) ∧ (∃ a ∈ S, w a ≠ 1) ∧ (∀ t : ℝ, 0 ≤ t → R t = G + ∑ a ∈ S, w a / (1 + t * y a))) ↔ 2 ≤ (S.filter (fun a => a.1 = a.2)).card)) := by
  classical
  intro N hN _ S G x y R
  constructor
  · rintro ⟨w, _, ⟨a0, ha0S, hw0⟩, hR⟩
    by_contra hlt2
    have hcard_le1 : (S.filter (fun a => a.1 = a.2)).card ≤ 1 := by omega
    have hy_pos : ∀ a ∈ S, 0 < y a := by
      intro a ha
      have hprop := (Finset.mem_filter.mp ha).2
      exact y_pos_of_mem hN hprop.1 hprop.2.1 hprop.2.2.1 hprop.2.2.2.1
    have hy_inj : ∀ a ∈ S, ∀ b ∈ S, y a = y b → a = b := by
      intro a ha b hb hyab
      have hpa := (Finset.mem_filter.mp ha).2
      have hpb := (Finset.mem_filter.mp hb).2
      rcases pair_diag_or_eq_of_y_eq hN hpa.1 hpa.2.1 hpa.2.2.1 hpa.2.2.2.1
        hpb.1 hpb.2.1 hpb.2.2.1 hpb.2.2.2.1 hyab with ⟨hda, hdb⟩ | heq
      · exact Finset.card_le_one.mp hcard_le1 a
          (Finset.mem_filter.mpr ⟨ha, hda⟩) b (Finset.mem_filter.mpr ⟨hb, hdb⟩)
      · exact heq
    have hsum : ∀ t : ℝ, 0 ≤ t → ∑ a ∈ S, (w a - 1) / (1 + t * y a) = 0 := by
      intro t ht
      have hEq : ∑ a ∈ S, w a / (1 + t * y a) = ∑ a ∈ S, (1 + t * y a)⁻¹ := by
        have := hR t ht
        dsimp only [R] at this
        linarith
      calc ∑ a ∈ S, (w a - 1) / (1 + t * y a)
          = ∑ a ∈ S, (w a / (1 + t * y a) - 1 / (1 + t * y a)) := by
              refine Finset.sum_congr rfl fun a _ => sub_div _ _ _
        _ = ∑ a ∈ S, w a / (1 + t * y a) - ∑ a ∈ S, (1 + t * y a)⁻¹ := by
              rw [Finset.sum_sub_distrib]
              simp only [one_div]
        _ = 0 := sub_eq_zero.mpr hEq
    have hzero := coeffs_eq_zero_of_rational_sum S y (fun a => w a - 1) hy_pos hy_inj hsum a0 ha0S
    exact hw0 (sub_eq_zero.mp hzero)
  · intro hcard
    exact exists_weights_of_two_diag S y G (fun a _ hd => by dsimp only [y, x]; rw [hd]; exact y_eq_two_of_diag N a.2) hcard
