import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

private lemma hpz72v_noise_spine (q r d n c : ℕ) (hq : 0 < q) (hqr : q < r)
    (hd : d = Nat.gcd q r) (hn : n = q / d) (hc : c < d) :
    ∃ f : ℕ → ℕ,
      Set.InjOn f (Set.Iio n) ∧
      (Finset.range n).image f = (Finset.range q).filter (fun a => a % d = c) ∧
      f 0 = (r - d + c) % q ∧
      f (n - 1) = q - d + c ∧
      (Finset.range (n - 1)).image f = (Finset.range (q - d)).filter (fun a => a % d = c) ∧
      ∀ j < n - 1, f (j + 1) = (f j + r) % q := by
  subst hd
  subst hn
  set d := Nat.gcd q r
  set n := q / d
  let f : ℕ → ℕ := fun j => (r - d + c + j * r) % q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hq
  have hdq : d ∣ q := Nat.gcd_dvd_left q r
  have hdr : d ∣ r := Nat.gcd_dvd_right q r
  have hdn : d * n = q := Nat.mul_div_cancel' hdq
  set m := r / d
  have hdm : d * m = r := Nat.mul_div_cancel' hdr
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    rw [hn0, mul_zero] at hdn
    omega
  have hnm : n < m := by
    by_contra hle
    have hmn : m ≤ n := by omega
    have := Nat.mul_le_mul_left d hmn
    omega
  have hm_pos : 1 ≤ m := by omega
  have hcop : Nat.Coprime n m := Nat.coprime_div_gcd_div_gcd hd_pos
  have hd_le_q : d ≤ q := Nat.le_of_dvd hq hdq
  have hd_le_r : d ≤ r := by omega
  have hinj : Set.InjOn f (Set.Iio n) := by
    intro j1 hj1 j2 hj2 heq
    have hj1lt : j1 < n := hj1
    have hj2lt : j2 < n := hj2
    have hdiff : ∀ u v : ℕ, u < n → v < n → u ≤ v → f u = f v → u = v := by
      intro u v hu hv huv hfeq
      have hdv_q : q ∣ (r - d + c + v * r) - (r - d + c + u * r) := by
        have h1 := Nat.div_add_mod (r - d + c + u * r) q
        have h2 := Nat.div_add_mod (r - d + c + v * r) q
        have hle : u * r ≤ v * r := Nat.mul_le_mul_right r huv
        refine ⟨(r - d + c + v * r) / q - (r - d + c + u * r) / q, ?_⟩
        rw [Nat.mul_sub]
        dsimp only [f] at hfeq
        omega
      have hsub : (r - d + c + v * r) - (r - d + c + u * r) = (v - u) * r := by
        rw [Nat.add_sub_add_left, ← Nat.sub_mul]
      rw [hsub, ← hdn, ← hdm] at hdv_q
      have hdv_n : n ∣ (v - u) * m := by
        have h1 : d * n ∣ d * ((v - u) * m) := by
          have : (v - u) * (d * m) = d * ((v - u) * m) := by ring
          rwa [this] at hdv_q
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp h1
      have hdv_vu : n ∣ v - u := hcop.dvd_of_dvd_mul_right hdv_n
      have h0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hdv_vu (by omega)
      omega
    rcases le_total j1 j2 with h12 | h21
    · exact hdiff j1 j2 hj1lt hj2lt h12 heq
    · exact (hdiff j2 j1 hj2lt hj1lt h21 heq.symm).symm
  have hf_mod_d : ∀ j : ℕ, f j % d = c := by
    intro j
    dsimp only [f]
    rw [Nat.mod_mod_of_dvd _ hdq]
    have hmul : r - d + c + j * r = c + d * (m - 1 + j * m) := by
      have h1 : d * (m - 1) = r - d := by rw [Nat.mul_sub, mul_one, hdm]
      have h2 : d * (m - 1 + j * m) = d * (m - 1) + j * (d * m) := by ring
      rw [h2, h1, hdm]
      omega
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hf_last : f (n - 1) = q - d + c := by
    dsimp only [f]
    have hexp : r - d + c + (n - 1) * r = (q - d + c) + q * (m - 1) := by
      have hnr : r + (n - 1) * r = n * r := by
        conv_rhs => rw [show n = (n - 1) + 1 by omega, Nat.add_mul, one_mul]
        omega
      have hnr2 : n * r = q * m := by
        calc n * r = n * (d * m) := by rw [hdm]
          _ = (d * n) * m := by ring
          _ = q * m := by rw [hdn]
      have hqm : q + q * (m - 1) = q * m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, Nat.mul_add, mul_one]
        omega
      omega
    rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have himg_n : (Finset.range n).image f = (Finset.range q).filter (fun a => a % d = c) := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), hf_mod_d j⟩
    · have hcard_lhs : ((Finset.range n).image f).card = n := by
        rw [Finset.card_image_of_injOn (fun a ha b hb hab =>
          hinj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab), Finset.card_range]
      have hcard_rhs : ((Finset.range q).filter (fun a => a % d = c)).card = n := by
        symm
        conv_lhs => rw [← Finset.card_range n]
        refine Finset.card_bij (fun k _ => c + d * k) ?_ ?_ ?_
        · intro k hk
          have hklt : k < n := Finset.mem_range.mp hk
          have hltq : c + d * k < q := by
            have hle : d * (k + 1) ≤ d * n := Nat.mul_le_mul_left d (by omega)
            rw [Nat.mul_add, mul_one, hdn] at hle
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltq, by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]⟩
        · intro a _ b _ hab
          have : d * a = d * b := by omega
          exact Nat.eq_of_mul_eq_mul_left hd_pos this
        · intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haq, hamod⟩
          have haq' : a < q := Finset.mem_range.mp haq
          have hdiv := Nat.div_add_mod a d
          have hklt : a / d < n := by
            by_contra hge
            have hle : d * n ≤ d * (a / d) := Nat.mul_le_mul_left d (by omega)
            omega
          exact ⟨a / d, Finset.mem_range.mpr hklt, by omega⟩
      omega
  have himg_pred : (Finset.range (n - 1)).image f =
      (Finset.range (q - d)).filter (fun a => a % d = c) := by
    have hrange_eq : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
    have hnotmem1 : f (n - 1) ∉ (Finset.range (n - 1)).image f := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, hfeq⟩
      have hjlt : j < n - 1 := Finset.mem_range.mp hj
      have := hinj (by show j < n; omega) (by show n - 1 < n; omega) hfeq
      omega
    have hlhs : ((Finset.range n).image f).erase (q - d + c) = (Finset.range (n - 1)).image f := by
      rw [hrange_eq, Finset.image_insert, ← hf_last, Finset.erase_insert hnotmem1]
    have hrhs : ((Finset.range q).filter (fun a => a % d = c)).erase (q - d + c) =
        (Finset.range (q - d)).filter (fun a => a % d = c) := by
      ext a
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hne, haq, hamod⟩
        refine ⟨?_, hamod⟩
        by_contra hge
        have hge' : q - d ≤ a := by omega
        have hdiv : a - (q - d) < d := by omega
        have hmod2 : (a - (q - d)) % d = c := by
          have hqd : d ∣ q - d := ⟨n - 1, by rw [Nat.mul_sub, mul_one, hdn]⟩
          rcases hqd with ⟨k, hk⟩
          have ha_eq : a = (a - (q - d)) + d * k := by omega
          rw [ha_eq, Nat.add_mul_mod_self_left] at hamod
          exact hamod
        rw [Nat.mod_eq_of_lt hdiv] at hmod2
        omega
      · rintro ⟨haqd, hamod⟩
        exact ⟨by omega, by omega, hamod⟩
    rw [← hlhs, himg_n, hrhs]
  refine ⟨f, hinj, himg_n, ?_, hf_last, himg_pred, ?_⟩
  · dsimp only [f]; simp
  · intro j _
    dsimp only [f]
    rw [Nat.mod_add_mod, show r - d + c + (j + 1) * r = r - d + c + j * r + r by ring]

private lemma hpz72v_noise_path_bound (n : ℕ) (hn : 0 < n) (e w : ℕ → ℕ)
    (h0 : e 0 ≤ w 0)
    (hL : ∀ t < 2 * n - 2, e (t + 1) ≤ e t + w (t + 1))
    (hR : ∀ t < 2 * n - 2, e t ≤ e (t + 1) + w (t + 1))
    (hlast : e (2 * n - 2) ≤ w (2 * n - 1)) :
    ∑ t ∈ Finset.range (2 * n - 1), e t ≤
      (n - 1) * ∑ u ∈ Finset.range (2 * n - 1), w u + n * w (2 * n - 1) := by
  have hpref : ∀ t < 2 * n - 1, e t ≤ ∑ u ∈ Finset.range (t + 1), w u := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using h0
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ]
      have h1 := hL k (by omega)
      have h2 := ih (by omega)
      omega
  have hsuff : ∀ d : ℕ, d ≤ 2 * n - 2 →
      e (2 * n - 2 - d) ≤ ∑ u ∈ Finset.Ico (2 * n - 1 - d) (2 * n), w u := by
    intro d
    induction d with
    | zero =>
      intro _
      have hico : Finset.Ico (2 * n - 1) (2 * n) = {2 * n - 1} := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [Nat.sub_zero, Nat.sub_zero, hico, Finset.sum_singleton]
      exact hlast
    | succ k ih =>
      intro hk
      have hstep : e (2 * n - 2 - (k + 1)) ≤
          e (2 * n - 2 - k) + w (2 * n - 1 - (k + 1)) := by
        have h1 := hR (2 * n - 2 - (k + 1)) (by omega)
        have heq1 : 2 * n - 2 - (k + 1) + 1 = 2 * n - 2 - k := by omega
        have heq2 : 2 * n - 2 - (k + 1) + 1 = 2 * n - 1 - (k + 1) := by omega
        rw [heq1] at h1
        simpa [show 2 * n - 2 - k = 2 * n - 1 - (k + 1) by omega] using h1
      have hih := ih (by omega)
      have hico_ins : Finset.Ico (2 * n - 1 - (k + 1)) (2 * n) =
          insert (2 * n - 1 - (k + 1)) (Finset.Ico (2 * n - 1 - k) (2 * n)) := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : 2 * n - 1 - (k + 1) ∉ Finset.Ico (2 * n - 1 - k) (2 * n) := by
        simp only [Finset.mem_Ico]; omega
      rw [hico_ins, Finset.sum_insert hnotmem]
      omega
  have hsuff' : ∀ t < 2 * n - 1, e t ≤ ∑ u ∈ Finset.Ico (t + 1) (2 * n), w u := by
    intro t ht
    have h := hsuff (2 * n - 2 - t) (by omega)
    have h1 : 2 * n - 2 - (2 * n - 2 - t) = t := by omega
    have h2 : 2 * n - 1 - (2 * n - 2 - t) = t + 1 := by omega
    rw [h1, h2] at h
    exact h
  have hsplit : ∑ t ∈ Finset.range (2 * n - 1), e t =
      ∑ t ∈ Finset.range (n - 1), e t + ∑ t ∈ Finset.Ico (n - 1) (2 * n - 1), e t := by
    have hunion : Finset.range (2 * n - 1) =
        Finset.range (n - 1) ∪ Finset.Ico (n - 1) (2 * n - 1) := by
      ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (n - 1)) (Finset.Ico (n - 1) (2 * n - 1)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_range] at ht1
      simp only [Finset.mem_Ico] at ht2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hleft : ∑ t ∈ Finset.range (n - 1), e t ≤
      (n - 1) * ∑ u ∈ Finset.range (n - 1), w u := by
    calc ∑ t ∈ Finset.range (n - 1), e t
        ≤ ∑ t ∈ Finset.range (n - 1), ∑ u ∈ Finset.range (t + 1), w u := by
          refine Finset.sum_le_sum fun t ht => hpref t ?_
          have := Finset.mem_range.mp ht; omega
      _ ≤ ∑ t ∈ Finset.range (n - 1), ∑ u ∈ Finset.range (n - 1), w u := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hsub : Finset.range (t + 1) ⊆ Finset.range (n - 1) := by
            intro u hu
            simp only [Finset.mem_range] at ht hu ⊢
            omega
          exact Finset.sum_le_sum_of_subset hsub
      _ = (n - 1) * ∑ u ∈ Finset.range (n - 1), w u := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
  have hright : ∑ t ∈ Finset.Ico (n - 1) (2 * n - 1), e t ≤
      (n - 1) * ∑ u ∈ Finset.Ico n (2 * n - 1), w u + n * w (2 * n - 1) := by
    have h1 : ∑ t ∈ Finset.Ico (n - 1) (2 * n - 1), e t ≤
        ∑ t ∈ Finset.Ico (n - 1) (2 * n - 1),
          ((∑ u ∈ Finset.Ico (t + 1) (2 * n - 1), w u) + w (2 * n - 1)) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht' := Finset.mem_Ico.mp ht
      have hle := hsuff' t (by omega)
      have hico_eq : Finset.Ico (t + 1) (2 * n) =
          insert (2 * n - 1) (Finset.Ico (t + 1) (2 * n - 1)) := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnm : 2 * n - 1 ∉ Finset.Ico (t + 1) (2 * n - 1) := by
        simp only [Finset.mem_Ico]; omega
      rw [hico_eq, Finset.sum_insert hnm, Nat.add_comm] at hle
      exact hle
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      show 2 * n - 1 - (n - 1) = n by omega, nsmul_eq_mul, Nat.cast_id] at h1
    have h2 : ∑ t ∈ Finset.Ico (n - 1) (2 * n - 1),
        ∑ u ∈ Finset.Ico (t + 1) (2 * n - 1), w u ≤
        (n - 1) * ∑ u ∈ Finset.Ico n (2 * n - 1), w u := by
      have hterm : ∑ t ∈ Finset.Ico (n - 1) (2 * n - 1),
          ∑ u ∈ Finset.Ico (t + 1) (2 * n - 1), w u =
          ∑ t ∈ Finset.Ico (n - 1) (2 * n - 2),
          ∑ u ∈ Finset.Ico (t + 1) (2 * n - 1), w u := by
        have hico_ins : Finset.Ico (n - 1) (2 * n - 1) =
            insert (2 * n - 2) (Finset.Ico (n - 1) (2 * n - 2)) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnm : 2 * n - 2 ∉ Finset.Ico (n - 1) (2 * n - 2) := by
          simp only [Finset.mem_Ico]; omega
        rw [hico_ins, Finset.sum_insert hnm]
        have hemp : Finset.Ico (2 * n - 2 + 1) (2 * n - 1) = ∅ := by
          ext u; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty, zero_add]
      rw [hterm]
      calc ∑ t ∈ Finset.Ico (n - 1) (2 * n - 2),
            ∑ u ∈ Finset.Ico (t + 1) (2 * n - 1), w u
          ≤ ∑ t ∈ Finset.Ico (n - 1) (2 * n - 2),
            ∑ u ∈ Finset.Ico n (2 * n - 1), w u := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht' := Finset.mem_Ico.mp ht
            refine Finset.sum_le_sum_of_subset fun u hu => ?_
            simp only [Finset.mem_Ico] at hu ⊢; omega
        _ = (n - 1) * ∑ u ∈ Finset.Ico n (2 * n - 1), w u := by
            rw [Finset.sum_const, Nat.card_Ico,
              show 2 * n - 2 - (n - 1) = n - 1 by omega, nsmul_eq_mul, Nat.cast_id]
    omega
  have hsub_u : ∑ u ∈ Finset.range (n - 1), w u + ∑ u ∈ Finset.Ico n (2 * n - 1), w u ≤
      ∑ u ∈ Finset.range (2 * n - 1), w u := by
    have hdisj : Disjoint (Finset.range (n - 1)) (Finset.Ico n (2 * n - 1)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_range] at hu1
      simp only [Finset.mem_Ico] at hu2
      omega
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset fun u hu => ?_
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hu ⊢
    omega
  have hmul_sub : (n - 1) * (∑ u ∈ Finset.range (n - 1), w u +
      ∑ u ∈ Finset.Ico n (2 * n - 1), w u) ≤
      (n - 1) * ∑ u ∈ Finset.range (2 * n - 1), w u :=
    Nat.mul_le_mul_left (n - 1) hsub_u
  rw [Nat.mul_add] at hmul_sub
  omega

private lemma hpz72v_noise_natAbs_sum_le {α : Type*} (s : Finset α) (g : α → ℤ) :
    (∑ x ∈ s, g x).natAbs ≤ ∑ x ∈ s, (g x).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem Conjectures.Goldbach.Hpz72vNoise : (by
  classical
  exact
    ∀ (q r : ℕ), 0 < q → q < r →
      let d := Nat.gcd q r
      let n := q / d
      let I := Finset.range (q+r-d)
      let H := fun (A : Finset ℕ) (m i : ℕ) => (A.filter fun x => x % m = i).card
      let D := fun (A B : Finset ℕ) (m : ℕ) =>
        ∑ i ∈ Finset.range m, Nat.dist (H A m i) (H B m i)
      let L := fun A B : Finset ℕ => (A \ B).card + (B \ A).card
      (∀ A ⊆ I, ∀ B ⊆ I, L A B ≤ n * (D A B q + D A B r)) ∧
        ∃ A ⊆ I, ∃ B ⊆ I, A ≠ B ∧ L A B = n * (D A B q + D A B r)) := by
  intro q r hq hqr d n I H D L
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hq
  have hdq : d ∣ q := Nat.gcd_dvd_left q r
  have hdr : d ∣ r := Nat.gcd_dvd_right q r
  have hdn : d * n = q := Nat.mul_div_cancel' hdq
  set m := r / d
  have hdm : d * m = r := Nat.mul_div_cancel' hdr
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    rw [hn0, mul_zero] at hdn
    omega
  have hnm : n < m := by
    by_contra hle
    have hmn : m ≤ n := by omega
    have := Nat.mul_le_mul_left d hmn
    omega
  have hd_le_q : d ≤ q := Nat.le_of_dvd hq hdq
  have hd_le_r : d ≤ r := by omega
  have hq_le_rd : q ≤ r - d := by
    have hle : d * n ≤ d * (m - 1) := Nat.mul_le_mul_left d (by omega)
    rw [hdn, Nat.mul_sub, mul_one, hdm] at hle
    exact hle
  constructor
  · intro A hAI B hBI
    let Δ : ℕ → ℤ := fun x => (if x ∈ A then 1 else 0) - (if x ∈ B then 1 else 0)
    have hdist_natAbs : ∀ a b : ℕ, Nat.dist a b = ((a : ℤ) - (b : ℤ)).natAbs := by
      intro a b; unfold Nat.dist; omega
    have hsum_L : ∑ x ∈ I, (Δ x).natAbs = L A B := by
      have h1 : (A \ B).card = ∑ x ∈ I, if x ∈ A \ B then 1 else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans hAI)]
        simp
      have h2 : (B \ A).card = ∑ x ∈ I, if x ∈ B \ A then 1 else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans hBI)]
        simp
      dsimp only [L]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [Δ]
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    have hsum_mod : ∀ (modv i : ℕ),
        ∑ x ∈ I.filter (fun x => x % modv = i), Δ x =
          (H A modv i : ℤ) - (H B modv i : ℤ) := by
      intro modv i
      dsimp only [Δ, H]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_boole]
        congr 2
        ext x; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨_, hxm⟩, hxA⟩; exact ⟨hxA, hxm⟩
        · rintro ⟨hxA, hxm⟩; exact ⟨⟨hAI hxA, hxm⟩, hxA⟩
      · rw [Finset.sum_boole]
        congr 2
        ext x; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨_, hxm⟩, hxB⟩; exact ⟨hxB, hxm⟩
        · rintro ⟨hxB, hxm⟩; exact ⟨⟨hBI hxB, hxm⟩, hxB⟩
    have hcomp : ∀ c ∈ Finset.range d,
        ∑ x ∈ I.filter (fun x => x % d = c), (Δ x).natAbs ≤
          n * ((∑ a ∈ (Finset.range q).filter (fun a => a % d = c), Nat.dist (H A q a) (H B q a)) +
               (∑ b ∈ (Finset.range r).filter (fun b => b % d = c), Nat.dist (H A r b) (H B r b))) := by
      intro c hc_mem
      have hc : c < d := Finset.mem_range.mp hc_mem
      rcases hpz72v_noise_spine q r d n c hq hqr rfl rfl hc with
        ⟨f, hinj, himg_n, hf0, hflast, himg_pred, hfstep⟩
      have hf_lt_q : ∀ j < n, f j < q := by
        intro j hj
        have hmem : f j ∈ (Finset.range n).image f :=
          Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
        rw [himg_n] at hmem
        exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      have hf_mod_d : ∀ j < n, f j % d = c := by
        intro j hj
        have hmem : f j ∈ (Finset.range n).image f :=
          Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
        rw [himg_n] at hmem
        exact (Finset.mem_filter.mp hmem).2
      have hf_lt_qd : ∀ j < n - 1, f j < q - d := by
        intro j hj
        have hmem : f j ∈ (Finset.range (n - 1)).image f :=
          Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
        rw [himg_pred] at hmem
        exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      let Leaf : Finset ℕ := (Finset.Ico q r).filter (fun b => b % d = c)
      let E0 : Finset ℕ := (Finset.range n).image f
      have hE0_eq : E0 = (Finset.range q).filter (fun a => a % d = c) := himg_n
      let E1 : Finset ℕ := (Finset.range (n - 1)).image (fun j => f j + r)
      have hE1_eq : E1 = (Finset.Ico r (q + r - d)).filter (fun x => x % d = c) := by
        ext x
        simp only [E1, Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hfj := hf_lt_qd j hj
          have hmd := hf_mod_d j (by omega)
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rcases hdr with ⟨kr, hkr⟩
          rw [hkr, Nat.add_mul_mod_self_left, hmd]
        · rintro ⟨⟨hrx, hxu⟩, hxm⟩
          have ha_mem : x - r ∈ (Finset.range (q - d)).filter (fun a => a % d = c) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            rcases hdr with ⟨kr, hkr⟩
            have hx_eq : x = (x - r) + d * kr := by omega
            rw [hx_eq, Nat.add_mul_mod_self_left] at hxm
            exact hxm
          rw [← himg_pred] at ha_mem
          rcases Finset.mem_image.mp ha_mem with ⟨j, hj, hfj⟩
          exact ⟨j, Finset.mem_range.mp hj, by omega⟩
      have hIc_part : I.filter (fun x => x % d = c) = E0 ∪ (Leaf ∪ E1) := by
        ext x
        simp only [I, E0, himg_n, Leaf, hE1_eq, Finset.mem_union, Finset.mem_filter,
          Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj_LE1 : Disjoint Leaf E1 := by
        rw [Finset.disjoint_left]
        intro x hxL hx1
        rw [hE1_eq] at hx1
        simp only [Leaf, Finset.mem_filter, Finset.mem_Ico] at hxL hx1
        omega
      have hdisj_E0 : Disjoint E0 (Leaf ∪ E1) := by
        rw [Finset.disjoint_left]
        intro x hx0 hxU
        rw [hE0_eq] at hx0
        simp only [Finset.mem_filter, Finset.mem_range] at hx0
        simp only [Finset.mem_union, Leaf, hE1_eq, Finset.mem_filter, Finset.mem_Ico] at hxU
        omega
      have hleaf_eq : ∀ b ∈ Leaf, (Δ b).natAbs = Nat.dist (H A r b) (H B r b) := by
        intro b hb
        simp only [Leaf, Finset.mem_filter, Finset.mem_Ico] at hb
        have hfib : I.filter (fun x => x % r = b) = {b} := by
          ext x
          simp only [I, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hxI, hxr⟩
            have hdiv := Nat.div_add_mod x r
            have hq0 : x / r = 0 := by
              by_contra hne
              have h1 : 1 ≤ x / r := Nat.pos_of_ne_zero hne
              have hmul : r * 1 ≤ r * (x / r) := Nat.mul_le_mul_left r h1
              rw [mul_one] at hmul
              omega
            rw [hq0, mul_zero, zero_add] at hdiv
            omega
          · rintro rfl
            exact ⟨by omega, Nat.mod_eq_of_lt hb.1.2⟩
        have hsum := hsum_mod r b
        rw [hfib, Finset.sum_singleton] at hsum
        rw [hdist_natAbs, ← hsum]
      let wL : ℕ → ℕ := fun j =>
        Nat.dist (H A q (f j)) (H B q (f j)) +
          ∑ b ∈ Leaf.filter (fun b => b % q = f j), Nat.dist (H A r b) (H B r b)
      let wR : ℕ → ℕ := fun j => Nat.dist (H A r (f j)) (H B r (f j))
      have hR_pair : ∀ j < n - 1,
          (Δ (f j) + Δ (f j + r)).natAbs = wR j := by
        intro j hj
        have hfj := hf_lt_qd j hj
        have hfib : I.filter (fun x => x % r = f j) = {f j, f j + r} := by
          ext x
          simp only [I, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hxI, hxr⟩
            have hdiv := Nat.div_add_mod x r
            have hlt2 : x / r < 2 := by
              by_contra hge
              have h2 : 2 ≤ x / r := Nat.le_of_not_lt hge
              have hmul : r * 2 ≤ r * (x / r) := Nat.mul_le_mul_left r h2
              rw [Nat.mul_two] at hmul
              omega
            cases hxrq : x / r with
            | zero => left; rw [hxrq, mul_zero, zero_add] at hdiv; omega
            | succ k =>
              have hk0 : k = 0 := by rw [hxrq] at hlt2; omega
              right; rw [hxrq, hk0, zero_add, mul_one] at hdiv; omega
          · rintro (rfl | rfl)
            · exact ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩
            · exact ⟨by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]⟩
        have hne : f j ≠ f j + r := by omega
        have hsum := hsum_mod r (f j)
        rw [hfib, Finset.sum_pair hne] at hsum
        dsimp only [wR]
        rw [hdist_natAbs, ← hsum]
      have hR_last : (Δ (f (n - 1))).natAbs = wR (n - 1) := by
        have hfib : I.filter (fun x => x % r = f (n - 1)) = {f (n - 1)} := by
          ext x
          simp only [I, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hxI, hxr⟩
            have hdiv := Nat.div_add_mod x r
            have hq0 : x / r = 0 := by
              by_contra hne
              have h1 : 1 ≤ x / r := Nat.pos_of_ne_zero hne
              have hmul : r * 1 ≤ r * (x / r) := Nat.mul_le_mul_left r h1
              rw [mul_one] at hmul
              omega
            rw [hq0, mul_zero, zero_add] at hdiv
            omega
          · rintro rfl
            exact ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩
        have hsum := hsum_mod r (f (n - 1))
        rw [hfib, Finset.sum_singleton] at hsum
        dsimp only [wR]
        rw [hdist_natAbs, ← hsum]
      have hL_zero : (Δ (f 0)).natAbs ≤ wL 0 := by
        let L0 := Leaf.filter (fun b => b % q = f 0)
        have hfib : I.filter (fun x => x % q = f 0) = insert (f 0) L0 := by
          ext x
          simp only [I, L0, Leaf, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_Ico]
          constructor
          · rintro ⟨hxI, hxq⟩
            have hxmd : x % d = c := by
              have h1 : x % d = (x % q) % d := (Nat.mod_mod_of_dvd x hdq).symm
              rw [h1, hxq, hf_mod_d 0 hn_pos]
            by_cases hltq : x < q
            · left; rw [Nat.mod_eq_of_lt hltq] at hxq; exact hxq
            · by_cases hltr : x < r
              · right; exact ⟨⟨⟨by omega, hltr⟩, hxmd⟩, hxq⟩
              · exfalso
                have hxE1 : x ∈ E1 := by
                  rw [hE1_eq]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hxI⟩, hxmd⟩
                rcases Finset.mem_image.mp hxE1 with ⟨k, hk, hxk⟩
                have hklt : k < n - 1 := Finset.mem_range.mp hk
                have hmod : x % q = f (k + 1) := by rw [← hxk, ← hfstep k hklt]
                have heq : f (k + 1) = f 0 := by omega
                have := hinj (by show k + 1 < n; omega) (by show 0 < n; omega) heq
                omega
          · rintro (rfl | ⟨⟨⟨hqx, hxr⟩, _⟩, hxq⟩)
            · exact ⟨by have := hf_lt_q 0 hn_pos; omega, Nat.mod_eq_of_lt (hf_lt_q 0 hn_pos)⟩
            · exact ⟨by omega, hxq⟩
        have hnm : f 0 ∉ L0 := by
          simp only [L0, Leaf, Finset.mem_filter, Finset.mem_Ico]
          have := hf_lt_q 0 hn_pos
          omega
        have hsum := hsum_mod q (f 0)
        rw [hfib, Finset.sum_insert hnm] at hsum
        have hrew : Δ (f 0) = ((H A q (f 0) : ℤ) - (H B q (f 0) : ℤ)) +
            (-(∑ b ∈ L0, Δ b)) := by omega
        have hle1 : (Δ (f 0)).natAbs ≤
            ((H A q (f 0) : ℤ) - (H B q (f 0) : ℤ)).natAbs + (∑ b ∈ L0, Δ b).natAbs := by
          rw [hrew]
          simpa [Int.natAbs_neg] using
            Int.natAbs_add_le ((H A q (f 0) : ℤ) - (H B q (f 0) : ℤ)) (-(∑ b ∈ L0, Δ b))
        have hle2 : (∑ b ∈ L0, Δ b).natAbs ≤
            ∑ b ∈ L0, Nat.dist (H A r b) (H B r b) := by
          calc (∑ b ∈ L0, Δ b).natAbs
              ≤ ∑ b ∈ L0, (Δ b).natAbs := hpz72v_noise_natAbs_sum_le L0 Δ
            _ = ∑ b ∈ L0, Nat.dist (H A r b) (H B r b) :=
                Finset.sum_congr rfl fun b hb => hleaf_eq b (Finset.mem_filter.mp hb).1
        dsimp only [wL]
        rw [hdist_natAbs]
        exact hle1.trans (Nat.add_le_add_left hle2 _)
      have hL_step : ∀ k < n - 1,
          (Δ (f (k + 1)) + Δ (f k + r)).natAbs ≤ wL (k + 1) := by
        intro k hk
        let Lk := Leaf.filter (fun b => b % q = f (k + 1))
        have hfib : I.filter (fun x => x % q = f (k + 1)) =
            insert (f (k + 1)) (insert (f k + r) Lk) := by
          ext x
          simp only [I, Lk, Leaf, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_Ico]
          constructor
          · rintro ⟨hxI, hxq⟩
            have hxmd : x % d = c := by
              have h1 : x % d = (x % q) % d := (Nat.mod_mod_of_dvd x hdq).symm
              rw [h1, hxq, hf_mod_d (k + 1) (by omega)]
            by_cases hltq : x < q
            · left; rw [Nat.mod_eq_of_lt hltq] at hxq; exact hxq
            · by_cases hltr : x < r
              · right; right; exact ⟨⟨⟨by omega, hltr⟩, hxmd⟩, hxq⟩
              · right; left
                have hxE1 : x ∈ E1 := by
                  rw [hE1_eq]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hxI⟩, hxmd⟩
                rcases Finset.mem_image.mp hxE1 with ⟨k', hk', hxk'⟩
                have hk'lt : k' < n - 1 := Finset.mem_range.mp hk'
                have hmod : x % q = f (k' + 1) := by rw [← hxk', ← hfstep k' hk'lt]
                have heq : f (k' + 1) = f (k + 1) := by omega
                have hkeq := hinj (by show k' + 1 < n; omega) (by show k + 1 < n; omega) heq
                have : k' = k := by omega
                rw [← hxk', this]
          · rintro (rfl | rfl | ⟨⟨⟨hqx, hxr⟩, _⟩, hxq⟩)
            · exact ⟨by have := hf_lt_q (k + 1) (by omega); omega,
                Nat.mod_eq_of_lt (hf_lt_q (k + 1) (by omega))⟩
            · exact ⟨by have := hf_lt_qd k hk; omega, (hfstep k hk).symm⟩
            · exact ⟨by omega, hxq⟩
        have hnm1 : f (k + 1) ∉ insert (f k + r) Lk := by
          simp only [Finset.mem_insert, Lk, Leaf, Finset.mem_filter, Finset.mem_Ico]
          have := hf_lt_q (k + 1) (by omega)
          omega
        have hnm2 : f k + r ∉ Lk := by
          simp only [Lk, Leaf, Finset.mem_filter, Finset.mem_Ico]
          omega
        have hsum := hsum_mod q (f (k + 1))
        rw [hfib, Finset.sum_insert hnm1, Finset.sum_insert hnm2] at hsum
        have hrew : Δ (f (k + 1)) + Δ (f k + r) =
            ((H A q (f (k + 1)) : ℤ) - (H B q (f (k + 1)) : ℤ)) +
            (-(∑ b ∈ Lk, Δ b)) := by omega
        have hle1 : (Δ (f (k + 1)) + Δ (f k + r)).natAbs ≤
            ((H A q (f (k + 1)) : ℤ) - (H B q (f (k + 1)) : ℤ)).natAbs +
            (∑ b ∈ Lk, Δ b).natAbs := by
          rw [hrew]
          simpa [Int.natAbs_neg] using
            Int.natAbs_add_le ((H A q (f (k + 1)) : ℤ) - (H B q (f (k + 1)) : ℤ))
              (-(∑ b ∈ Lk, Δ b))
        have hle2 : (∑ b ∈ Lk, Δ b).natAbs ≤
            ∑ b ∈ Lk, Nat.dist (H A r b) (H B r b) := by
          calc (∑ b ∈ Lk, Δ b).natAbs
              ≤ ∑ b ∈ Lk, (Δ b).natAbs := hpz72v_noise_natAbs_sum_le Lk Δ
            _ = ∑ b ∈ Lk, Nat.dist (H A r b) (H B r b) :=
                Finset.sum_congr rfl fun b hb => hleaf_eq b (Finset.mem_filter.mp hb).1
        dsimp only [wL]
        rw [hdist_natAbs]
        exact hle1.trans (Nat.add_le_add_left hle2 _)
      let e : ℕ → ℕ := fun t =>
        if t % 2 = 0 then (Δ (f (t / 2))).natAbs else (Δ (f (t / 2) + r)).natAbs
      let w : ℕ → ℕ := fun u =>
        if u % 2 = 0 then wL (u / 2) else wR (u / 2)
      have he0 : e 0 ≤ w 0 := by simpa [e, w] using hL_zero
      have helast : e (2 * n - 2) ≤ w (2 * n - 1) := by
        have hmod1 : (2 * n - 2) % 2 = 0 := by omega
        have hdiv1 : (2 * n - 2) / 2 = n - 1 := by omega
        have hmod2 : (2 * n - 1) % 2 = 1 := by omega
        have hdiv2 : (2 * n - 1) / 2 = n - 1 := by omega
        dsimp only [e, w]
        simp only [hmod1, hdiv1, hmod2, hdiv2, ↓reduceIte, one_ne_zero]
        omega
      have heL : ∀ t < 2 * n - 2, e (t + 1) ≤ e t + w (t + 1) := by
        intro t ht
        by_cases heven : t % 2 = 0
        · have hmod1 : (t + 1) % 2 = 1 := by omega
          have hdiv1 : (t + 1) / 2 = t / 2 := by omega
          have hk : t / 2 < n - 1 := by omega
          dsimp only [e, w]
          simp only [heven, hmod1, hdiv1, ↓reduceIte, one_ne_zero]
          have hp := hR_pair (t / 2) hk
          have hrew : Δ (f (t / 2) + r) = (Δ (f (t / 2)) + Δ (f (t / 2) + r)) +
              (-(Δ (f (t / 2)))) := by omega
          have htri := Int.natAbs_add_le (Δ (f (t / 2)) + Δ (f (t / 2) + r)) (-(Δ (f (t / 2))))
          rw [← hrew, Int.natAbs_neg, hp] at htri
          omega
        · have hmod1 : (t + 1) % 2 = 0 := by omega
          have hdiv1 : (t + 1) / 2 = t / 2 + 1 := by omega
          have hk : t / 2 < n - 1 := by omega
          dsimp only [e, w]
          simp only [heven, hmod1, hdiv1, ↓reduceIte]
          have hp := hL_step (t / 2) hk
          have hrew : Δ (f (t / 2 + 1)) = (Δ (f (t / 2 + 1)) + Δ (f (t / 2) + r)) +
              (-(Δ (f (t / 2) + r))) := by omega
          have htri := Int.natAbs_add_le (Δ (f (t / 2 + 1)) + Δ (f (t / 2) + r))
            (-(Δ (f (t / 2) + r)))
          rw [← hrew, Int.natAbs_neg] at htri
          omega
      have heR : ∀ t < 2 * n - 2, e t ≤ e (t + 1) + w (t + 1) := by
        intro t ht
        by_cases heven : t % 2 = 0
        · have hmod1 : (t + 1) % 2 = 1 := by omega
          have hdiv1 : (t + 1) / 2 = t / 2 := by omega
          have hk : t / 2 < n - 1 := by omega
          dsimp only [e, w]
          simp only [heven, hmod1, hdiv1, ↓reduceIte, one_ne_zero]
          have hp := hR_pair (t / 2) hk
          have hrew : Δ (f (t / 2)) = (Δ (f (t / 2)) + Δ (f (t / 2) + r)) +
              (-(Δ (f (t / 2) + r))) := by omega
          have htri := Int.natAbs_add_le (Δ (f (t / 2)) + Δ (f (t / 2) + r))
            (-(Δ (f (t / 2) + r)))
          rw [← hrew, Int.natAbs_neg, hp] at htri
          omega
        · have hmod1 : (t + 1) % 2 = 0 := by omega
          have hdiv1 : (t + 1) / 2 = t / 2 + 1 := by omega
          have hk : t / 2 < n - 1 := by omega
          dsimp only [e, w]
          simp only [heven, hmod1, hdiv1, ↓reduceIte]
          have hp := hL_step (t / 2) hk
          have hrew : Δ (f (t / 2) + r) = (Δ (f (t / 2 + 1)) + Δ (f (t / 2) + r)) +
              (-(Δ (f (t / 2 + 1)))) := by omega
          have htri := Int.natAbs_add_le (Δ (f (t / 2 + 1)) + Δ (f (t / 2) + r))
            (-(Δ (f (t / 2 + 1))))
          rw [← hrew, Int.natAbs_neg] at htri
          omega
      have hpath := hpz72v_noise_path_bound n hn_pos e w he0 heL heR helast
      have hsum_e : ∑ x ∈ E0, (Δ x).natAbs + ∑ x ∈ E1, (Δ x).natAbs =
          ∑ t ∈ Finset.range (2 * n - 1), e t := by
        have hE0_sum : ∑ x ∈ E0, (Δ x).natAbs = ∑ j ∈ Finset.range n, (Δ (f j)).natAbs := by
          dsimp only [E0]
          exact Finset.sum_image (fun a ha b hb hab =>
            hinj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab)
        have hE1_sum : ∑ x ∈ E1, (Δ x).natAbs =
            ∑ j ∈ Finset.range (n - 1), (Δ (f j + r)).natAbs := by
          dsimp only [E1]
          refine Finset.sum_image fun a ha b hb hab => ?_
          have ha' : a < n - 1 := Finset.mem_range.mp ha
          have hb' : b < n - 1 := Finset.mem_range.mp hb
          have hfeq : f a = f b := by omega
          exact hinj (by show a < n; omega) (by show b < n; omega) hfeq
        rw [hE0_sum, hE1_sum]
        have hpart_t : Finset.range (2 * n - 1) =
            (Finset.range n).image (fun j => 2 * j) ∪
              (Finset.range (n - 1)).image (fun j => 2 * j + 1) := by
          ext t
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · intro ht
            by_cases hmod : t % 2 = 0
            · left; exact ⟨t / 2, by omega, by omega⟩
            · right; exact ⟨t / 2, by omega, by omega⟩
          · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
        have hdisj_t : Disjoint ((Finset.range n).image (fun j => 2 * j))
            ((Finset.range (n - 1)).image (fun j => 2 * j + 1)) := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          rcases Finset.mem_image.mp ht1 with ⟨j1, _, rfl⟩
          rcases Finset.mem_image.mp ht2 with ⟨j2, _, h2⟩
          omega
        rw [hpart_t, Finset.sum_union hdisj_t,
          Finset.sum_image (fun a _ b _ hab => by omega),
          Finset.sum_image (fun a _ b _ hab => by omega)]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [e]
          have hm : (2 * j) % 2 = 0 := by omega
          have hd : (2 * j) / 2 = j := by omega
          simp only [hm, hd, ↓reduceIte]
        · refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [e]
          have hm : (2 * j + 1) % 2 = 1 := by omega
          have hd : (2 * j + 1) / 2 = j := by omega
          simp only [hm, hd, ↓reduceIte, one_ne_zero]
      have hsum_w : ∑ u ∈ Finset.range (2 * n), w u =
          ∑ j ∈ Finset.range n, wL j + ∑ j ∈ Finset.range n, wR j := by
        have hpart_u : Finset.range (2 * n) =
            (Finset.range n).image (fun j => 2 * j) ∪
              (Finset.range n).image (fun j => 2 * j + 1) := by
          ext u
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hu
            by_cases hmod : u % 2 = 0
            · left; exact ⟨u / 2, by omega, by omega⟩
            · right; exact ⟨u / 2, by omega, by omega⟩
          · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
        have hdisj_u : Disjoint ((Finset.range n).image (fun j => 2 * j))
            ((Finset.range n).image (fun j => 2 * j + 1)) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          rcases Finset.mem_image.mp hu1 with ⟨j1, _, rfl⟩
          rcases Finset.mem_image.mp hu2 with ⟨j2, _, h2⟩
          omega
        rw [hpart_u, Finset.sum_union hdisj_u,
          Finset.sum_image (fun a _ b _ hab => by omega),
          Finset.sum_image (fun a _ b _ hab => by omega)]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [w]
          have hm : (2 * j) % 2 = 0 := by omega
          have hd : (2 * j) / 2 = j := by omega
          simp only [hm, hd, ↓reduceIte]
        · refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [w]
          have hm : (2 * j + 1) % 2 = 1 := by omega
          have hd : (2 * j + 1) / 2 = j := by omega
          simp only [hm, hd, ↓reduceIte, one_ne_zero]
      have hleaf_sum_eq : ∑ j ∈ Finset.range n,
          ∑ b ∈ Leaf.filter (fun b => b % q = f j), Nat.dist (H A r b) (H B r b) =
          ∑ b ∈ Leaf, Nat.dist (H A r b) (H B r b) := by
        have h1 : ∑ j ∈ Finset.range n,
            ∑ b ∈ Leaf.filter (fun b => b % q = f j), Nat.dist (H A r b) (H B r b) =
            ∑ a ∈ E0, ∑ b ∈ Leaf.filter (fun b => b % q = a), Nat.dist (H A r b) (H B r b) := by
          dsimp only [E0]
          rw [Finset.sum_image (fun a ha b hb hab =>
            hinj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab)]
        rw [h1]
        refine Finset.sum_fiberwise_of_maps_to (fun b hb => ?_) _
        rw [hE0_eq]
        simp only [Leaf, Finset.mem_filter, Finset.mem_Ico] at hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt b hq), ?_⟩
        rw [Nat.mod_mod_of_dvd b hdq]
        exact hb.2
      have hleaf_le_w : ∑ b ∈ Leaf, (Δ b).natAbs ≤
          ∑ u ∈ Finset.range (2 * n - 1), w u := by
        have h1 : ∑ b ∈ Leaf, (Δ b).natAbs = ∑ b ∈ Leaf, Nat.dist (H A r b) (H B r b) :=
          Finset.sum_congr rfl fun b hb => hleaf_eq b hb
        rw [h1, ← hleaf_sum_eq]
        have h2 : ∑ j ∈ Finset.range n,
            ∑ b ∈ Leaf.filter (fun b => b % q = f j), Nat.dist (H A r b) (H B r b) ≤
            ∑ j ∈ Finset.range n, wL j := by
          refine Finset.sum_le_sum fun j _ => ?_
          dsimp only [wL]; omega
        have h3 : ∑ j ∈ Finset.range n, wL j =
            ∑ u ∈ (Finset.range n).image (fun j => 2 * j), w u := by
          rw [Finset.sum_image (fun a _ b _ hab => by omega)]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [w]
          have hm : (2 * j) % 2 = 0 := by omega
          have hd : (2 * j) / 2 = j := by omega
          simp only [hm, hd, ↓reduceIte]
        have h4 : (Finset.range n).image (fun j => 2 * j) ⊆ Finset.range (2 * n - 1) := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
          have hj' := Finset.mem_range.mp hj
          exact Finset.mem_range.mpr (by omega)
        exact h2.trans (h3.le.trans (Finset.sum_le_sum_of_subset h4))
      have hw_split : ∑ u ∈ Finset.range (2 * n), w u =
          ∑ u ∈ Finset.range (2 * n - 1), w u + w (2 * n - 1) := by
        conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, Finset.sum_range_succ]
      have hw_rhs : ∑ u ∈ Finset.range (2 * n), w u =
          (∑ a ∈ (Finset.range q).filter (fun a => a % d = c), Nat.dist (H A q a) (H B q a)) +
          (∑ b ∈ (Finset.range r).filter (fun b => b % d = c), Nat.dist (H A r b) (H B r b)) := by
        rw [hsum_w]
        have hL_tot : ∑ j ∈ Finset.range n, wL j =
            (∑ a ∈ E0, Nat.dist (H A q a) (H B q a)) +
            (∑ b ∈ Leaf, Nat.dist (H A r b) (H B r b)) := by
          dsimp only [wL]
          rw [Finset.sum_add_distrib, hleaf_sum_eq]
          congr 1
          dsimp only [E0]
          rw [Finset.sum_image (fun a ha b hb hab =>
            hinj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab)]
        have hR_tot : ∑ j ∈ Finset.range n, wR j =
            ∑ b ∈ E0, Nat.dist (H A r b) (H B r b) := by
          dsimp only [wR, E0]
          rw [Finset.sum_image (fun a ha b hb hab =>
            hinj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab)]
        have hr_part : (Finset.range r).filter (fun b => b % d = c) = E0 ∪ Leaf := by
          ext b
          simp only [E0, himg_n, Leaf, Finset.mem_union, Finset.mem_filter,
            Finset.mem_range, Finset.mem_Ico]
          omega
        have hdisj_E0L : Disjoint E0 Leaf := by
          rw [Finset.disjoint_left]
          intro b hb0 hbL
          rw [hE0_eq] at hb0
          simp only [Leaf, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hb0 hbL
          omega
        rw [hL_tot, hR_tot, hr_part, Finset.sum_union hdisj_E0L]
        conv_rhs => rw [← hE0_eq]
        omega
      rw [hIc_part, Finset.sum_union hdisj_E0, Finset.sum_union hdisj_LE1]
      have htot : ∑ x ∈ E0, (Δ x).natAbs + (∑ b ∈ Leaf, (Δ b).natAbs +
          ∑ x ∈ E1, (Δ x).natAbs) =
          (∑ x ∈ E0, (Δ x).natAbs + ∑ x ∈ E1, (Δ x).natAbs) +
          ∑ b ∈ Leaf, (Δ b).natAbs := by omega
      rw [htot, hsum_e, ← hw_rhs, hw_split, Nat.mul_add]
      set Sw := ∑ u ∈ Finset.range (2 * n - 1), w u
      have hmul_id : (n - 1) * Sw + Sw = n * Sw := by
        have h := Nat.add_mul (n - 1) 1 Sw
        rw [one_mul, show n - 1 + 1 = n by omega] at h
        exact h.symm
      omega
    have hL_fib : ∑ c ∈ Finset.range d,
        ∑ x ∈ I.filter (fun x => x % d = c), (Δ x).natAbs = L A B := by
      rw [← hsum_L]
      exact Finset.sum_fiberwise_of_maps_to
        (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hd_pos)) _
    have hDq_fib : ∑ c ∈ Finset.range d,
        ∑ a ∈ (Finset.range q).filter (fun a => a % d = c), Nat.dist (H A q a) (H B q a) =
        D A B q :=
      Finset.sum_fiberwise_of_maps_to
        (fun a _ => Finset.mem_range.mpr (Nat.mod_lt a hd_pos)) _
    have hDr_fib : ∑ c ∈ Finset.range d,
        ∑ b ∈ (Finset.range r).filter (fun b => b % d = c), Nat.dist (H A r b) (H B r b) =
        D A B r :=
      Finset.sum_fiberwise_of_maps_to
        (fun b _ => Finset.mem_range.mpr (Nat.mod_lt b hd_pos)) _
    calc L A B
        = ∑ c ∈ Finset.range d, ∑ x ∈ I.filter (fun x => x % d = c), (Δ x).natAbs :=
          hL_fib.symm
      _ ≤ ∑ c ∈ Finset.range d,
          n * ((∑ a ∈ (Finset.range q).filter (fun a => a % d = c), Nat.dist (H A q a) (H B q a)) +
               (∑ b ∈ (Finset.range r).filter (fun b => b % d = c), Nat.dist (H A r b) (H B r b))) :=
          Finset.sum_le_sum hcomp
      _ = n * (D A B q + D A B r) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hDq_fib, hDr_fib]
  · rcases hpz72v_noise_spine q r d n 0 hq hqr rfl rfl hd_pos with
      ⟨f, hinj, himg_n, hf0, hflast, himg_pred, hfstep⟩
    have hf0' : f 0 = (r - d) % q := by rw [hf0, Nat.add_zero]
    have hflast' : f (n - 1) = q - d := by rw [hflast, Nat.add_zero]
    have hf_lt_q : ∀ j < n, f j < q := by
      intro j hj
      have hmem : f j ∈ (Finset.range n).image f :=
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      rw [himg_n] at hmem
      exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    have hf_mod_d : ∀ j < n, f j % d = 0 := by
      intro j hj
      have hmem : f j ∈ (Finset.range n).image f :=
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      rw [himg_n] at hmem
      exact (Finset.mem_filter.mp hmem).2
    have hf_lt_qd : ∀ j < n - 1, f j < q - d := by
      intro j hj
      have hmem : f j ∈ (Finset.range (n - 1)).image f :=
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      rw [himg_pred] at hmem
      exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    let A1 : Finset ℕ := (Finset.range (n - 1)).image (fun j => f j + r)
    let A : Finset ℕ := insert (r - d) A1
    let B : Finset ℕ := (Finset.range n).image f
    have hAI : A ⊆ I := by
      intro x hx
      simp only [A, A1, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
      rcases hx with rfl | ⟨j, hj, rfl⟩
      · exact Finset.mem_range.mpr (by omega)
      · have := hf_lt_qd j hj; exact Finset.mem_range.mpr (by omega)
    have hBI : B ⊆ I := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have := hf_lt_q j (Finset.mem_range.mp hj)
      exact Finset.mem_range.mpr (by omega)
    have hdisj_AB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp hxB with ⟨jb, hjb, rfl⟩
      have hltq := hf_lt_q jb (Finset.mem_range.mp hjb)
      simp only [A, A1, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hxA
      rcases hxA with heq | ⟨ja, _, heq⟩ <;> omega
    have hne_AB : A ≠ B := by
      intro hAB
      have hmem : f 0 ∈ B := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn_pos, rfl⟩
      have hmemA : f 0 ∈ A := by rwa [hAB]
      exact (Finset.disjoint_left.mp hdisj_AB hmemA hmem).elim
    have hnm_rd : r - d ∉ A1 := by
      simp only [A1, Finset.mem_image, Finset.mem_range]
      rintro ⟨j, _, heq⟩; omega
    have hcard_A : A.card = n := by
      dsimp only [A]
      rw [Finset.card_insert_of_notMem hnm_rd]
      have hcard_A1 : A1.card = n - 1 := by
        dsimp only [A1]
        have hinj1 : Set.InjOn (fun j => f j + r) ↑(Finset.range (n - 1)) := by
          intro a ha b hb hab
          have ha' : a < n - 1 := Finset.mem_range.mp ha
          have hb' : b < n - 1 := Finset.mem_range.mp hb
          have hfeq : f a = f b := by dsimp only at hab; omega
          exact hinj (by show a < n; omega) (by show b < n; omega) hfeq
        rw [Finset.card_image_of_injOn hinj1, Finset.card_range]
      omega
    have hcard_B : B.card = n := by
      dsimp only [B]
      rw [Finset.card_image_of_injOn (fun a ha b hb hab =>
        hinj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab), Finset.card_range]
    have hL_val : L A B = 2 * n := by
      dsimp only [L]
      rw [Finset.sdiff_eq_self_of_disjoint hdisj_AB,
        Finset.sdiff_eq_self_of_disjoint hdisj_AB.symm, hcard_A, hcard_B]
      omega
    have hDq_zero : D A B q = 0 := by
      dsimp only [D]
      refine Finset.sum_eq_zero fun a ha => ?_
      have halt : a < q := Finset.mem_range.mp ha
      suffices heq : H A q a = H B q a by rw [heq, Nat.dist_self]
      by_cases hmod : a % d = 0
      · have hamem : a ∈ (Finset.range n).image f := by
          rw [himg_n]
          exact Finset.mem_filter.mpr ⟨ha, hmod⟩
        rcases Finset.mem_image.mp hamem with ⟨j, hj, rfl⟩
        have hjlt : j < n := Finset.mem_range.mp hj
        have hBf : B.filter (fun x => x % q = f j) = {f j} := by
          ext x
          simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_range,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨k, hk, rfl⟩, hxm⟩
            rw [Nat.mod_eq_of_lt (hf_lt_q k hk)] at hxm
            exact hxm
          · rintro rfl
            exact ⟨⟨j, hjlt, rfl⟩, Nat.mod_eq_of_lt (hf_lt_q j hjlt)⟩
        have hHB : H B q (f j) = 1 := by dsimp only [H]; rw [hBf, Finset.card_singleton]
        have hHA : H A q (f j) = 1 := by
          dsimp only [H]
          cases j with
          | zero =>
            have hAf : A.filter (fun x => x % q = f 0) = {r - d} := by
              ext x
              simp only [A, A1, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
                Finset.mem_range, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | ⟨k, hk, rfl⟩, hxm⟩
                · rfl
                · exfalso
                  rw [← hfstep k hk] at hxm
                  have := hinj (by show k + 1 < n; omega) (by show 0 < n; omega) hxm
                  omega
              · rintro rfl
                exact ⟨Or.inl rfl, hf0'.symm⟩
            rw [hAf, Finset.card_singleton]
          | succ k =>
            have hk : k < n - 1 := by omega
            have hAf : A.filter (fun x => x % q = f (k + 1)) = {f k + r} := by
              ext x
              simp only [A, A1, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
                Finset.mem_range, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | ⟨k', hk', rfl⟩, hxm⟩
                · exfalso
                  rw [← hf0'] at hxm
                  have := hinj (by show 0 < n; omega) (by show k + 1 < n; omega) hxm
                  omega
                · rw [← hfstep k' hk'] at hxm
                  have heq := hinj (by show k' + 1 < n; omega) (by show k + 1 < n; omega) hxm
                  have : k' = k := by omega
                  rw [this]
              · rintro rfl
                exact ⟨Or.inr ⟨k, hk, rfl⟩, (hfstep k hk).symm⟩
            rw [hAf, Finset.card_singleton]
        omega
      · have hAf : A.filter (fun x => x % q = a) = ∅ := by
          ext x
          simp only [A, A1, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
            Finset.mem_range, Finset.notMem_empty, iff_false]
          rintro ⟨rfl | ⟨k, hk, rfl⟩, hxm⟩
          · have h1 : (r - d) % d = 0 := by
              have hdiv : d ∣ r - d := ⟨m - 1, by rw [Nat.mul_sub, mul_one, hdm]⟩
              exact Nat.mod_eq_zero_of_dvd hdiv
            have h2 : a % d = ((r - d) % q) % d := by rw [hxm]
            rw [Nat.mod_mod_of_dvd _ hdq, h1] at h2
            exact hmod h2
          · have h1 : (f k + r) % d = 0 := by
              rcases hdr with ⟨kr, hkr⟩
              rw [hkr, Nat.add_mul_mod_self_left, hf_mod_d k (by omega)]
            have h2 : a % d = ((f k + r) % q) % d := by rw [hxm]
            rw [Nat.mod_mod_of_dvd _ hdq, h1] at h2
            exact hmod h2
        have hBf : B.filter (fun x => x % q = a) = ∅ := by
          ext x
          simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_range,
            Finset.notMem_empty, iff_false]
          rintro ⟨⟨k, hk, rfl⟩, hxm⟩
          rw [Nat.mod_eq_of_lt (hf_lt_q k hk)] at hxm
          rw [← hxm] at hmod
          exact hmod (hf_mod_d k hk)
        dsimp only [H]
        rw [hAf, hBf]
    have hDr_two : D A B r = 2 := by
      dsimp only [D]
      have hterm : ∀ b ∈ Finset.range r,
          Nat.dist (H A r b) (H B r b) =
            if b = r - d then 1 else if b = q - d then 1 else 0 := by
        intro b hb
        have hblt : b < r := Finset.mem_range.mp hb
        by_cases hbrd : b = r - d
        · subst hbrd
          have hAf : A.filter (fun x => x % r = r - d) = {r - d} := by
            ext x
            simp only [A, A1, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
              Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | ⟨k, hk, rfl⟩, hxm⟩
              · rfl
              · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := hf_lt_qd k hk; omega)] at hxm
                have := hf_lt_qd k hk
                omega
            · rintro rfl
              exact ⟨Or.inl rfl, Nat.mod_eq_of_lt (by omega)⟩
          have hBf : B.filter (fun x => x % r = r - d) = ∅ := by
            ext x
            simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_range,
              Finset.notMem_empty, iff_false]
            rintro ⟨⟨k, hk, rfl⟩, hxm⟩
            have := hf_lt_q k hk
            rw [Nat.mod_eq_of_lt (by omega)] at hxm
            omega
          dsimp only [H]
          rw [hAf, hBf, Finset.card_singleton, Finset.card_empty]
          simp [Nat.dist]
        · by_cases hbqd : b = q - d
          · subst hbqd
            have hAf : A.filter (fun x => x % r = q - d) = ∅ := by
              ext x
              simp only [A, A1, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
                Finset.mem_range, Finset.notMem_empty, iff_false]
              rintro ⟨rfl | ⟨k, hk, rfl⟩, hxm⟩
              · rw [Nat.mod_eq_of_lt (by omega)] at hxm; omega
              · have := hf_lt_qd k hk
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hxm
                omega
            have hBf : B.filter (fun x => x % r = q - d) = {q - d} := by
              ext x
              simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_range,
                Finset.mem_singleton]
              constructor
              · rintro ⟨⟨k, hk, rfl⟩, hxm⟩
                have := hf_lt_q k hk
                rw [Nat.mod_eq_of_lt (by omega)] at hxm
                exact hxm
              · rintro rfl
                exact ⟨⟨n - 1, by omega, hflast'⟩, Nat.mod_eq_of_lt (by omega)⟩
            dsimp only [H]
            rw [hAf, hBf, Finset.card_singleton, Finset.card_empty]
            simp [hbrd, Nat.dist]
          · simp only [hbrd, hbqd, ↓reduceIte]
            suffices heq : H A r b = H B r b by rw [heq, Nat.dist_self]
            by_cases hbimg : b ∈ (Finset.range (n - 1)).image f
            · rcases Finset.mem_image.mp hbimg with ⟨j, hj, rfl⟩
              have hjlt : j < n - 1 := Finset.mem_range.mp hj
              have hAf : A.filter (fun x => x % r = f j) = {f j + r} := by
                ext x
                simp only [A, A1, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
                  Finset.mem_range, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | ⟨k, hk, rfl⟩, hxm⟩
                  · rw [Nat.mod_eq_of_lt (by omega)] at hxm
                    have := hf_lt_qd j hjlt
                    omega
                  · have hfk := hf_lt_qd k hk
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hxm
                    rw [hxm]
                · rintro rfl
                  have := hf_lt_qd j hjlt
                  exact ⟨Or.inr ⟨j, hjlt, rfl⟩, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]⟩
              have hBf : B.filter (fun x => x % r = f j) = {f j} := by
                ext x
                simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_range,
                  Finset.mem_singleton]
                constructor
                · rintro ⟨⟨k, hk, rfl⟩, hxm⟩
                  have := hf_lt_q k hk
                  rw [Nat.mod_eq_of_lt (by omega)] at hxm
                  exact hxm
                · rintro rfl
                  have := hf_lt_q j (by omega)
                  exact ⟨⟨j, by omega, rfl⟩, Nat.mod_eq_of_lt (by omega)⟩
              dsimp only [H]
              rw [hAf, hBf, Finset.card_singleton, Finset.card_singleton]
            · have hAf : A.filter (fun x => x % r = b) = ∅ := by
                ext x
                simp only [A, A1, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
                  Finset.mem_range, Finset.notMem_empty, iff_false]
                rintro ⟨rfl | ⟨k, hk, rfl⟩, hxm⟩
                · rw [Nat.mod_eq_of_lt (by omega)] at hxm; exact hbrd hxm.symm
                · have hfk := hf_lt_qd k hk
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hxm
                  exact hbimg (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hxm⟩)
              have hBf : B.filter (fun x => x % r = b) = ∅ := by
                ext x
                simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_range,
                  Finset.notMem_empty, iff_false]
                rintro ⟨⟨k, hk, rfl⟩, hxm⟩
                have hfk := hf_lt_q k hk
                rw [Nat.mod_eq_of_lt (by omega)] at hxm
                by_cases hkpred : k < n - 1
                · exact hbimg (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkpred, hxm⟩)
                · have hklast : k = n - 1 := by omega
                  rw [hklast, hflast'] at hxm
                  exact hbqd hxm.symm
              dsimp only [H]
              rw [hAf, hBf]
      rw [Finset.sum_congr rfl hterm]
      have h1 : (Finset.range r).filter (fun b => b = r - d) = {r - d} := by
        ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨by omega, rfl⟩
      have h2 : (Finset.range r).filter (fun b => b = q - d) = {q - d} := by
        ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨by omega, rfl⟩
      have hrew : ∀ b ∈ Finset.range r,
          (if b = r - d then 1 else if b = q - d then 1 else 0) =
            (if b = r - d then 1 else 0) + (if b = q - d then 1 else 0) := by
        intro b _
        by_cases h1' : b = r - d <;> by_cases h2' : b = q - d <;> simp [h1', h2'] <;> omega
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib,
        Finset.sum_boole, Finset.sum_boole, h1, h2]
      simp
    exact ⟨A, hAI, B, hBI, hne_AB, by rw [hL_val, hDq_zero, hDr_two]; omega⟩
