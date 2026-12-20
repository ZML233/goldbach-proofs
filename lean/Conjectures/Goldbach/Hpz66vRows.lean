import Mathlib

open Finset


private noncomputable def lw (p r : ℕ) : ℚ :=
  1 + ((if p ∣ r then (p : ℚ) else 0) - 1) / ((p : ℚ) * ((p : ℚ) - 1))

private noncomputable def cf (a b p : ℕ) : ℚ :=
  1 + ((if a % p = b % p then (p : ℚ) else 0) - 1) / (((p : ℚ) * ((p : ℚ) - 1))^2)

private lemma lw_periodic (p : ℕ) : ∀ x : ℕ, lw p (x + p) = lw p x := by
  intro x
  have h : p ∣ x + p ↔ p ∣ x := by
    rw [add_comm]
    exact (Nat.dvd_add_iff_right (dvd_refl p)).symm
  simp only [lw, h]

private lemma fun_eq_mod_of_periodic {f : ℕ → ℚ} {m : ℕ} (hm : 0 < m)
    (hf : ∀ x, f (x + m) = f x) (r : ℕ) : f r = f (r % m) := by
  have hq : ∀ q : ℕ, f (r % m + q * m) = f (r % m) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 : r % m + (q + 1) * m = (r % m + q * m) + m := by ring
      rw [h1, hf, ih]
  have hr : r = r % m + (r / m) * m := by
    rw [mul_comm (r / m) m]
    exact (Nat.mod_add_div r m).symm
  conv_lhs => rw [hr]
  exact hq (r / m)

private lemma sum_crt (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (hcop : Nat.Coprime M N)
    (f g : ℕ → ℚ) (hf : ∀ x, f (x + M) = f x) (hg : ∀ y, g (y + N) = g y) :
    ∑ r ∈ Finset.range (M * N), f r * g r
      = (∑ x ∈ Finset.range M, f x) * (∑ y ∈ Finset.range N, g y) := by
  have hfm : ∀ r, f r = f (r % M) := fun r => fun_eq_mod_of_periodic hM hf r
  have hgn : ∀ r, g r = g (r % N) := fun r => fun_eq_mod_of_periodic hN hg r
  have hklt : ∀ q : ℕ × ℕ, q.1 < M → q.2 < N →
      (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2 : ℕ) < M * N := by
    intro q h1 h2
    exact Nat.chineseRemainder_lt_mul (n := M) (m := N) hcop q.1 q.2 (by omega) (by omega)
  have key : ∑ q ∈ Finset.range M ×ˢ Finset.range N, f q.1 * g q.2
      = ∑ r ∈ Finset.range (M * N), f r * g r := by
    refine Finset.sum_nbij'
      (i := fun q : ℕ × ℕ => (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2 : ℕ))
      (j := fun r : ℕ => (r % M, r % N)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqx, hqy⟩ := Finset.mem_product.mp hq
      exact Finset.mem_range.mpr (hklt q (Finset.mem_range.mp hqx) (Finset.mem_range.mp hqy))
    · intro r hr
      rw [Finset.mem_product]
      exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM), Finset.mem_range.mpr (Nat.mod_lt _ hN)⟩
    · intro q hq
      obtain ⟨hqx, hqy⟩ := Finset.mem_product.mp hq
      rw [Finset.mem_range] at hqx hqy
      have hk := (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2).prop
      have hk1 : (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2 : ℕ) % M = q.1 :=
        (show (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2 : ℕ) % M = q.1 % M from hk.1).trans
          (Nat.mod_eq_of_lt hqx)
      have hk2 : (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2 : ℕ) % N = q.2 :=
        (show (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2 : ℕ) % N = q.2 % N from hk.2).trans
          (Nat.mod_eq_of_lt hqy)
      exact Prod.ext hk1 hk2
    · intro r hr
      rw [Finset.mem_range] at hr
      have hk := (Nat.chineseRemainder (n := M) (m := N) hcop (r % M) (r % N)).prop
      have h1 : (Nat.chineseRemainder (n := M) (m := N) hcop (r % M) (r % N) : ℕ) ≡ r [MOD M] :=
        hk.1.trans (Nat.mod_modEq r M)
      have h2 : (Nat.chineseRemainder (n := M) (m := N) hcop (r % M) (r % N) : ℕ) ≡ r [MOD N] :=
        hk.2.trans (Nat.mod_modEq r N)
      have h3 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
      exact h3.eq_of_lt_of_lt (hklt (r % M, r % N) (Nat.mod_lt _ hM) (Nat.mod_lt _ hN)) hr
    · intro q hq
      obtain ⟨hqx, hqy⟩ := Finset.mem_product.mp hq
      rw [Finset.mem_range] at hqx hqy
      have hk := (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2).prop
      have hk1 : (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2 : ℕ) % M = q.1 :=
        (show (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2 : ℕ) % M = q.1 % M from hk.1).trans
          (Nat.mod_eq_of_lt hqx)
      have hk2 : (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2 : ℕ) % N = q.2 :=
        (show (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2 : ℕ) % N = q.2 % N from hk.2).trans
          (Nat.mod_eq_of_lt hqy)
      have e1 : f (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2 : ℕ) = f q.1 := by
        rw [hfm, hk1]
      have e2 : g (Nat.chineseRemainder (n := M) (m := N) hcop q.1 q.2 : ℕ) = g q.2 := by
        rw [hgn, hk2]
      rw [e1, e2]
  rw [← key, Finset.sum_product, Finset.sum_mul_sum]

private lemma dvd_mod_sub_add (p a : ℕ) (hp : 0 < p) : p ∣ (p - a % p) % p + a := by
  have ha : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
  have hlt : a % p < p := Nat.mod_lt _ hp
  rcases Nat.eq_zero_or_pos (a % p) with hr | hr
  · have hpa : p ∣ a := ⟨a / p, by omega⟩
    rw [hr, Nat.sub_zero, Nat.mod_self, zero_add]
    exact hpa
  · have hsub : p - a % p < p := by omega
    rw [Nat.mod_eq_of_lt hsub]
    have hsum : p - a % p + a = p * (a / p + 1) := by
      have h1 : p - a % p + a = p * (a / p) + p := by omega
      have h2 : p * (a / p) + p = p * (a / p + 1) := by ring
      exact h1.trans h2
    exact ⟨a / p + 1, hsum⟩

private lemma filter_dvd_add_eq (p a : ℕ) (hp : 0 < p) :
    (Finset.range p).filter (fun x => p ∣ x + a) = {((p - a % p) % p)} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hd⟩
    have h1 : x + a ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hd
    have h2 : ((p - a % p) % p) + a ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mod_sub_add p a hp)
    have h3 : x + a ≡ ((p - a % p) % p) + a [MOD p] := h1.trans h2.symm
    have h5 : a + x ≡ a + ((p - a % p) % p) [MOD p] := by
      rw [Nat.add_comm a x, Nat.add_comm a ((p - a % p) % p)]
      exact h3
    have h6 : x ≡ ((p - a % p) % p) [MOD p] := Nat.ModEq.add_left_cancel' a h5
    exact h6.eq_of_lt_of_lt hx (Nat.mod_lt _ hp)
  · intro hx
    rw [hx]
    exact ⟨Nat.mod_lt _ hp, dvd_mod_sub_add p a hp⟩

private lemma card_filter_dvd_add (p a : ℕ) (hp : 0 < p) :
    ((Finset.range p).filter (fun x => p ∣ x + a)).card = 1 := by
  rw [filter_dvd_add_eq p a hp, Finset.card_singleton]

private lemma card_filter_dvd_add_both (p a b : ℕ) (hp : 0 < p) :
    ((Finset.range p).filter (fun x => p ∣ x + a ∧ p ∣ x + b)).card
      = if a % p = b % p then 1 else 0 := by
  have h1 : (Finset.range p).filter (fun x => p ∣ x + a ∧ p ∣ x + b)
      = ((Finset.range p).filter (fun x => p ∣ x + a)).filter (fun x => p ∣ x + b) := by
    ext x
    simp only [Finset.mem_filter]
    tauto
  rw [h1, filter_dvd_add_eq p a hp, Finset.filter_singleton]
  have hb : p ∣ ((p - a % p) % p) + b ↔ a % p = b % p := by
    constructor
    · intro hbd
      have hxa : p ∣ ((p - a % p) % p) + a := dvd_mod_sub_add p a hp
      have h1' : (((p - a % p) % p) + a) % p = (((p - a % p) % p) + b) % p := by
        rw [Nat.mod_eq_zero_of_dvd hxa, Nat.mod_eq_zero_of_dvd hbd]
      have h2' : ((p - a % p) % p) + a ≡ ((p - a % p) % p) + b [MOD p] := h1'
      have h3' : a ≡ b [MOD p] := by
        apply Nat.ModEq.add_left_cancel' ((p - a % p) % p)
        exact h2'
      exact h3'
    · intro hab
      have h2' : ((p - a % p) % p) + a ≡ ((p - a % p) % p) + b [MOD p] :=
        Nat.ModEq.add_left ((p - a % p) % p) hab
      have h0 : ((p - a % p) % p) + a ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mod_sub_add p a hp)
      exact Nat.modEq_zero_iff_dvd.mp (h2'.symm.trans h0)
  by_cases hab : a % p = b % p
  · rw [if_pos hab, if_pos (hb.mpr hab)]
    simp
  · rw [if_neg hab, if_neg (fun h => hab (hb.mp h))]
    simp

private lemma lw_sum (p : ℕ) (hp2 : 2 < p) :
    ∑ x ∈ Finset.range p, lw p x = (p : ℚ) := by
  have hp0 : 0 < p := by omega
  have h3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (by omega : (3 : ℕ) ≤ p)
  have hpq : (p : ℚ) ≠ 0 := by linarith
  have hpq1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have h0mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp0
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem h0mem (fun x => lw p x)]
  have h0 : lw p 0 = 1 + ((p : ℚ) - 1) / ((p : ℚ) * ((p : ℚ) - 1)) := by
    simp [lw]
  rw [h0]
  have hrest : ∀ x ∈ Finset.range p \ {0},
      lw p x = 1 + ((0 : ℚ) - 1) / ((p : ℚ) * ((p : ℚ) - 1)) := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_range] at hx
    obtain ⟨hxlt, hxne⟩ := hx
    have hnd : ¬ p ∣ x := by
      intro hd
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hxne) hd) (by omega)
    simp [lw, hnd]
  rw [Finset.sum_congr rfl hrest]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.range p \ {0}).card = p - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h0mem, Finset.card_range]
  rw [hcard]
  have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hcast]
  field_simp
  ring

private lemma lw_mul_sum (p : ℕ) (hp2 : 2 < p) (a b : ℕ) :
    ∑ x ∈ Finset.range p, lw p (x + a) * lw p (x + b)
      = (p : ℚ) * (1 + ((if a % p = b % p then (p : ℚ) else 0) - 1) / (((p : ℚ) * ((p : ℚ) - 1))^2)) := by
  have hp0 : 0 < p := by omega
  have h3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (by omega : (3 : ℕ) ≤ p)
  have hpq : (p : ℚ) ≠ 0 := by linarith
  have hpq1 : (p : ℚ) - 1 ≠ 0 := by linarith
  set α : ℚ := 1 + ((p : ℚ) - 1) / ((p : ℚ) * ((p : ℚ) - 1)) with hα
  set β : ℚ := 1 + ((0 : ℚ) - 1) / ((p : ℚ) * ((p : ℚ) - 1)) with hβ
  have hloc : ∀ y : ℕ, lw p y = if p ∣ y then α else β := by
    intro y
    by_cases h : p ∣ y
    · rw [if_pos h]
      simp [lw, h, hα]
    · rw [if_neg h]
      simp [lw, h, hβ]
  have hIa : ∀ x : ℕ, lw p (x + a) = β + (α - β) * (if p ∣ x + a then (1 : ℚ) else 0) := by
    intro x
    rw [hloc (x + a)]
    split_ifs <;> ring
  have hIb : ∀ x : ℕ, lw p (x + b) = β + (α - β) * (if p ∣ x + b then (1 : ℚ) else 0) := by
    intro x
    rw [hloc (x + b)]
    split_ifs <;> ring
  have hterm : ∀ x : ℕ, lw p (x + a) * lw p (x + b)
      = β^2 + (α - β) * β * ((if p ∣ x + a then (1:ℚ) else 0) + (if p ∣ x + b then (1:ℚ) else 0))
        + (α - β)^2 * ((if p ∣ x + a then (1:ℚ) else 0) * (if p ∣ x + b then (1:ℚ) else 0)) := by
    intro x
    rw [hIa x, hIb x]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsumIa : ∑ x ∈ Finset.range p, (if p ∣ x + a then (1 : ℚ) else 0) = 1 := by
    have h := Finset.sum_boole (fun x => p ∣ x + a) (Finset.range p) (R := ℚ)
    rw [h, card_filter_dvd_add p a hp0]
    norm_num
  have hsumIb : ∑ x ∈ Finset.range p, (if p ∣ x + b then (1 : ℚ) else 0) = 1 := by
    have h := Finset.sum_boole (fun x => p ∣ x + b) (Finset.range p) (R := ℚ)
    rw [h, card_filter_dvd_add p b hp0]
    norm_num
  have hsumIab : ∑ x ∈ Finset.range p,
      ((if p ∣ x + a then (1:ℚ) else 0) * (if p ∣ x + b then (1:ℚ) else 0))
      = if a % p = b % p then (1 : ℚ) else 0 := by
    have hcongr : ∀ x ∈ Finset.range p,
        ((if p ∣ x + a then (1:ℚ) else 0) * (if p ∣ x + b then (1:ℚ) else 0))
          = if (p ∣ x + a ∧ p ∣ x + b) then (1:ℚ) else 0 := by
      intro x _
      by_cases h1 : p ∣ x + a <;> by_cases h2 : p ∣ x + b <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hcongr]
    have h := Finset.sum_boole (fun x => p ∣ x + a ∧ p ∣ x + b) (Finset.range p) (R := ℚ)
    rw [h, card_filter_dvd_add_both p a b hp0]
    simp
  have h1 : ∑ x ∈ Finset.range p, β^2 = (p : ℚ) * β^2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ∑ x ∈ Finset.range p,
      (α - β) * β * ((if p ∣ x + a then (1:ℚ) else 0) + (if p ∣ x + b then (1:ℚ) else 0))
      = (α - β) * β * (1 + 1) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsumIa, hsumIb]
  have h3 : ∑ x ∈ Finset.range p,
      (α - β)^2 * ((if p ∣ x + a then (1:ℚ) else 0) * (if p ∣ x + b then (1:ℚ) else 0))
      = (α - β)^2 * (if a % p = b % p then (1 : ℚ) else 0) := by
    rw [← Finset.mul_sum, hsumIab]
  rw [h1, h2, h3]
  by_cases hab : a % p = b % p
  · rw [if_pos hab, if_pos hab, hα, hβ]
    field_simp
    ring
  · rw [if_neg hab, if_neg hab, hα, hβ]
    field_simp
    ring

private lemma main_aux (a b : ℕ) :
    ∀ (P : Finset ℕ), (∀ q ∈ P, Nat.Prime q ∧ 2 < q) →
      (∑ r ∈ Finset.range (∏ q ∈ P, q), ∏ q ∈ P, lw q r) = (((∏ q ∈ P, q) : ℕ) : ℚ) ∧
      (∑ r ∈ Finset.range (∏ q ∈ P, q), (∏ q ∈ P, lw q (r + a)) * (∏ q ∈ P, lw q (r + b)))
        = (((∏ q ∈ P, q) : ℕ) : ℚ) * ∏ q ∈ P, cf a b q := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro hP
    constructor
    · simp
    · simp
  | insert p P' hpnot ih =>
    intro hP
    have hpp : Nat.Prime p ∧ 2 < p := hP p (Finset.mem_insert_self p P')
    have hP' : ∀ q ∈ P', Nat.Prime q ∧ 2 < q := by
      intro q hq
      exact hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨ihA, ihB⟩ := ih hP'
    set W' : ℕ := ∏ q ∈ P', q with hW'
    have hWpos : 0 < W' := by
      rw [hW']
      exact Finset.prod_pos (fun q hq => (hP' q hq).1.pos)
    have hcop : Nat.Coprime p W' := by
      rw [hW', Nat.coprime_prod_right_iff]
      intro q hq
      have hqprime : Nat.Prime q := (hP' q hq).1
      rw [hpp.1.coprime_iff_not_dvd]
      intro hdvd
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpp.1 hqprime).mp hdvd
      exact hpnot (by rw [heq]; exact hq)
    have hFins : ∀ r, (∏ q ∈ insert p P', lw q r) = lw p r * ∏ q ∈ P', lw q r := by
      intro r
      rw [Finset.prod_insert hpnot]
    have hFper : ∀ y : ℕ, (∏ q ∈ P', lw q (y + W')) = ∏ q ∈ P', lw q y := by
      intro y
      apply Finset.prod_congr rfl
      intro q hq
      have hqW : q ∣ W' := by
        rw [hW']
        exact Finset.dvd_prod_of_mem (fun t => t) hq
      have hiff : q ∣ y + W' ↔ q ∣ y := by
        rw [add_comm]
        exact (Nat.dvd_add_iff_right hqW).symm
      simp only [lw, hiff]
    have hW : (∏ q ∈ insert p P', q) = p * W' := by
      rw [hW']
      exact Finset.prod_insert hpnot
    have hA : (∑ r ∈ Finset.range (p * W'), ∏ q ∈ insert p P', lw q r)
        = ((p * W' : ℕ) : ℚ) := by
      calc ∑ r ∈ Finset.range (p * W'), ∏ q ∈ insert p P', lw q r
          = ∑ r ∈ Finset.range (p * W'), lw p r * ∏ q ∈ P', lw q r := by
            apply Finset.sum_congr rfl
            intro r _
            exact hFins r
        _ = (∑ x ∈ Finset.range p, lw p x) * (∑ y ∈ Finset.range W', ∏ q ∈ P', lw q y) :=
            sum_crt p W' (by omega) hWpos hcop (lw p) (fun y => ∏ q ∈ P', lw q y)
              (lw_periodic p) hFper
        _ = (p : ℚ) * ((W' : ℕ) : ℚ) := by rw [lw_sum p hpp.2, ihA]
        _ = ((p * W' : ℕ) : ℚ) := by push_cast; ring
    have hB : (∑ r ∈ Finset.range (p * W'),
          (∏ q ∈ insert p P', lw q (r + a)) * (∏ q ∈ insert p P', lw q (r + b)))
        = ((p * W' : ℕ) : ℚ) * ∏ q ∈ insert p P', cf a b q := by
      calc ∑ r ∈ Finset.range (p * W'),
            (∏ q ∈ insert p P', lw q (r + a)) * (∏ q ∈ insert p P', lw q (r + b))
          = ∑ r ∈ Finset.range (p * W'),
              (lw p (r + a) * lw p (r + b)) *
                ((∏ q ∈ P', lw q (r + a)) * (∏ q ∈ P', lw q (r + b))) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [hFins (r + a), hFins (r + b)]
            ring
        _ = (∑ x ∈ Finset.range p, lw p (x + a) * lw p (x + b)) *
              (∑ y ∈ Finset.range W',
                (∏ q ∈ P', lw q (y + a)) * (∏ q ∈ P', lw q (y + b))) := by
            apply sum_crt p W' (by omega) hWpos hcop
              (fun x => lw p (x + a) * lw p (x + b))
              (fun y => (∏ q ∈ P', lw q (y + a)) * (∏ q ∈ P', lw q (y + b)))
            · intro x
              have h1 : x + p + a = x + a + p := by ring
              have h2 : x + p + b = x + b + p := by ring
              rw [h1, h2, lw_periodic p (x + a), lw_periodic p (x + b)]
            · intro y
              have h1 : y + W' + a = y + a + W' := by ring
              have h2 : y + W' + b = y + b + W' := by ring
              rw [h1, h2, hFper (y + a), hFper (y + b)]
        _ = ((p : ℚ) * (1 + ((if a % p = b % p then (p : ℚ) else 0) - 1) /
                (((p : ℚ) * ((p : ℚ) - 1))^2))) * (((W' : ℕ) : ℚ) * ∏ q ∈ P', cf a b q) := by
            rw [lw_mul_sum p hpp.2 a b, ihB]
        _ = ((p * W' : ℕ) : ℚ) * ∏ q ∈ insert p P', cf a b q := by
            rw [Finset.prod_insert hpnot]
            simp only [cf]
            push_cast
            ring
    constructor
    · rw [hW]
      exact hA
    · rw [hW]
      exact hB

theorem Conjectures.Goldbach.Hpz66vRows : ((by
  classical
  exact
    ∀ (P : Finset ℕ) (a b : ℕ), (∀ p ∈ P, Nat.Prime p ∧ 2 < p) →
      let W := ∏ p ∈ P, p
      let t := fun p : ℕ => (p : ℚ) * ((p : ℚ) - 1)
      let F := fun r : ℕ => ∏ p ∈ P, (1 + ((if p ∣ r then (p : ℚ) else 0) - 1) / t p)
      (∑ r ∈ Finset.range W, F r) = (W : ℚ) ∧
      (∑ r ∈ Finset.range W, F (r+a) * F (r+b)) =
        (W : ℚ) * ∏ p ∈ P, (1 + ((if a % p = b % p then (p : ℚ) else 0) - 1) / (t p)^2))) := by
  intro P a b hP
  dsimp only
  exact ⟨(main_aux a b P hP).1, (main_aux a b P hP).2⟩

