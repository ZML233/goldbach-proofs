import Mathlib

open Finset

section Defs

variable (p : ℕ) [Fact (Nat.Prime p)]

private noncomputable def Lset (v : ZMod p) (b : ZMod p → ZMod p) (i : Option (ZMod p)) :
    Finset (ZMod p × ZMod p) := by
  classical
  exact (Finset.univ : Finset (ZMod p × ZMod p)).filter fun z =>
    match i with
    | none => z.1 = v
    | some t => z.2 = t * z.1 + b t

private noncomputable def hcount (v : ZMod p) (b : ZMod p → ZMod p) (z : ZMod p × ZMod p) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Option (ZMod p))).filter fun i => z ∈ Lset p v b i).card

private noncomputable def Tcount (v : ZMod p) (b : ZMod p → ZMod p) (i : Option (ZMod p)) : ℕ := by
  classical
  exact ((Lset p v b i).filter fun z => 3 ≤ hcount p v b z).card

end Defs

section Basic

variable {p : ℕ} [Fact (Nat.Prime p)]

private lemma mem_Lset_none {v : ZMod p} {b : ZMod p → ZMod p} {z : ZMod p × ZMod p} :
    z ∈ Lset p v b none ↔ z.1 = v := by
  simp [Lset]

private lemma mem_Lset_some {v : ZMod p} {b : ZMod p → ZMod p} {t : ZMod p} {z : ZMod p × ZMod p} :
    z ∈ Lset p v b (some t) ↔ z.2 = t * z.1 + b t := by
  simp [Lset]

private lemma hcount_ge_three {v : ZMod p} {b : ZMod p → ZMod p} {z : ZMod p × ZMod p}
    {i1 i2 i3 : Option (ZMod p)} (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (h1 : z ∈ Lset p v b i1) (h2 : z ∈ Lset p v b i2) (h3 : z ∈ Lset p v b i3) :
    3 ≤ hcount p v b z := by
  have hsub : ({i1, i2, i3} : Finset (Option (ZMod p))) ⊆
      Finset.univ.filter (fun i => z ∈ Lset p v b i) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hcard : ({i1, i2, i3} : Finset (Option (ZMod p))).card = 3 := by
    simp [h12, h13, h23]
  rw [← hcard]
  exact Finset.card_le_card hsub

private lemma hcount_le_two {v : ZMod p} {b : ZMod p → ZMod p} {i : Option (ZMod p)}
    (hi : Tcount p v b i = 0) {z : ZMod p × ZMod p} (hz : z ∈ Lset p v b i) :
    hcount p v b z ≤ 2 := by
  have hempty : (Lset p v b i).filter (fun z => 3 ≤ hcount p v b z) = ∅ :=
    Finset.card_eq_zero.mp hi
  have hnot : ¬ (3 ≤ hcount p v b z) := by
    intro h3
    have hmem : z ∈ (Lset p v b i).filter (fun z => 3 ≤ hcount p v b z) :=
      Finset.mem_filter.mpr ⟨hz, h3⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  omega

private lemma vert_inj {v : ZMod p} {b : ZMod p → ZMod p} (h : Tcount p v b none = 0) :
    Function.Injective (fun t : ZMod p => t * v + b t) := by
  intro t1 t2 ht
  by_contra hne
  have hz1 : ((v, t1 * v + b t1) : ZMod p × ZMod p) ∈ Lset p v b none :=
    mem_Lset_none.mpr rfl
  have hz2 : ((v, t1 * v + b t1) : ZMod p × ZMod p) ∈ Lset p v b (some t1) :=
    mem_Lset_some.mpr rfl
  have hz3 : ((v, t1 * v + b t1) : ZMod p × ZMod p) ∈ Lset p v b (some t2) :=
    mem_Lset_some.mpr ht
  have hge := hcount_ge_three (i1 := none) (i2 := some t1) (i3 := some t2)
    (by simp) (by simp) (by simpa using hne) hz1 hz2 hz3
  have hle := hcount_le_two h hz1
  omega

private lemma hit_v {v : ZMod p} {b : ZMod p → ZMod p} {s : ZMod p}
    (hs : Tcount p v b (some s) = 0) {t : ZMod p} (hts : t ≠ s)
    (h : (t - s) * v = b s - b t) : False := by
  have hz0 : ((v, s * v + b s) : ZMod p × ZMod p) ∈ Lset p v b none :=
    mem_Lset_none.mpr rfl
  have hzs : ((v, s * v + b s) : ZMod p × ZMod p) ∈ Lset p v b (some s) :=
    mem_Lset_some.mpr rfl
  have hzt : ((v, s * v + b s) : ZMod p × ZMod p) ∈ Lset p v b (some t) :=
    mem_Lset_some.mpr (by linear_combination -h)
  have hge := hcount_ge_three (i1 := none) (i2 := some s) (i3 := some t)
    (by simp) (by simp) (by simpa using hts.symm) hz0 hzs hzt
  have hle := hcount_le_two hs hzs
  omega

private lemma hit_two {v : ZMod p} {b : ZMod p → ZMod p} {s x : ZMod p}
    (hs : Tcount p v b (some s) = 0) {t1 t2 : ZMod p}
    (ht1 : t1 ≠ s) (ht2 : t2 ≠ s) (ht12 : t1 ≠ t2)
    (e1 : (t1 - s) * x = b s - b t1) (e2 : (t2 - s) * x = b s - b t2) : False := by
  have hzs : ((x, s * x + b s) : ZMod p × ZMod p) ∈ Lset p v b (some s) :=
    mem_Lset_some.mpr rfl
  have hz1 : ((x, s * x + b s) : ZMod p × ZMod p) ∈ Lset p v b (some t1) :=
    mem_Lset_some.mpr (by linear_combination -e1)
  have hz2 : ((x, s * x + b s) : ZMod p × ZMod p) ∈ Lset p v b (some t2) :=
    mem_Lset_some.mpr (by linear_combination -e2)
  have hge := hcount_ge_three (i1 := some s) (i2 := some t1) (i3 := some t2)
    (by simpa using ht1.symm) (by simpa using ht2.symm) (by simpa using ht12) hzs hz1 hz2
  have hle := hcount_le_two hs hzs
  omega

end Basic

-- normalized key lemma
section Key

variable {p : ℕ} [Fact (Nat.Prime p)]

private lemma key (hp : Odd p) (c : ZMod p → ZMod p) (hc0 : c 0 = 0)
    (hinj : Function.Injective c)
    (hfib : ∀ x : ZMod p, x ≠ 0 → ∀ m1 m2 : ZMod p, m1 ≠ 0 → m2 ≠ 0 →
      c m1 = -m1 * x → c m2 = -m2 * x → m1 = m2) : False := by
  set S : Finset (ZMod p) := Finset.univ.erase 0 with hS
  have hS0 : ∀ m ∈ S, m ≠ 0 := fun m hm => (Finset.mem_erase.mp hm).1
  have hcne : ∀ m ∈ S, c m ≠ 0 := by
    intro m hm h
    exact hS0 m hm (hinj (by rw [h, hc0]))
  have h4 : ∏ x ∈ S, x = -1 := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [← ZMod.prod_Ico_one_prime p]
    refine Finset.prod_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := hS0 x hx
      rw [Finset.mem_Ico]
      refine ⟨?_, ZMod.val_lt x⟩
      rcases Nat.eq_zero_or_pos x.val with h | h
      · exfalso
        apply hx0
        rw [← ZMod.natCast_zmod_val x, h]
        simp
      · exact h
    · intro a _ b _ hab
      exact ZMod.val_injective p hab
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨(k : ZMod p), ?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h0
        have hd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
        have := Nat.le_of_dvd (by omega) hd
        omega
      · rw [ZMod.val_natCast]
        exact Nat.mod_eq_of_lt hk.2
    · intro x _
      exact (ZMod.natCast_zmod_val x).symm
  have h1 : ∏ x ∈ S, x = ∏ m ∈ S, c m := by
    have himg : S.image c = S := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_erase]
        exact ⟨hcne m hm, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injOn (fun a _ b _ h => hinj h)]
    calc ∏ x ∈ S, x = ∏ x ∈ S.image c, x := by rw [himg]
      _ = ∏ m ∈ S, c m := Finset.prod_image (fun a _ b _ h => hinj h)
  have hfinj : Set.InjOn (fun m : ZMod p => c m / m) S := by
    intro a ha b hb hab
    have ha0 : a ≠ 0 := hS0 a ha
    have hb0 : b ≠ 0 := hS0 b hb
    have hx : -(c a / a) ≠ 0 := by
      intro h
      exact div_ne_zero (hcne a ha) ha0 (neg_eq_zero.mp h)
    refine hfib (-(c a / a)) hx a b ha0 hb0 ?_ ?_
    · have h : -a * (-(c a / a)) = c a := by
        rw [neg_mul_neg, mul_div_cancel₀ _ ha0]
      exact h.symm
    · have hab' : c a / a = c b / b := hab
      have h : -b * (-(c a / a)) = c b := by
        rw [neg_mul_neg, hab', mul_div_cancel₀ _ hb0]
      exact h.symm
  have h2 : ∏ x ∈ S, x = ∏ m ∈ S, c m / m := by
    have himg : S.image (fun m : ZMod p => c m / m) = S := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_erase]
        exact ⟨div_ne_zero (hcne m hm) (hS0 m hm), Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injOn hfinj]
    calc ∏ x ∈ S, x = ∏ x ∈ S.image (fun m : ZMod p => c m / m), x := by rw [himg]
      _ = ∏ m ∈ S, c m / m := Finset.prod_image hfinj
  have hne : ∏ m ∈ S, m ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact hS0
  have hval : ∏ m ∈ S, c m / m = 1 := by
    rw [Finset.prod_div_distrib, ← h1, h4]
    simp
  have hneg : (-1 : ZMod p) = 1 := by
    calc (-1 : ZMod p) = ∏ x ∈ S, x := h4.symm
      _ = ∏ m ∈ S, c m / m := h2
      _ = 1 := hval
  have h2zero : (2 : ZMod p) = 0 := by
    linear_combination -hneg
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hp_eq : p = 2 := by omega
  rw [hp_eq] at hp
  exact absurd hp (by norm_num)

end Key




section Cfun

variable {p : ℕ} [Fact (Nat.Prime p)]

private noncomputable def tf (s s' m : ZMod p) : ZMod p := (m * s - s') / (m - 1)

private noncomputable def cfun (v : ZMod p) (b : ZMod p → ZMod p) (s s' : ZMod p)
    (m : ZMod p) : ZMod p :=
  if m = 1 then (s - s') * v + b s - b s'
  else (b (tf s s' m) - b s') - m * (b (tf s s' m) - b s)

end Cfun

section Cases

variable {p : ℕ} [Fact (Nat.Prime p)]

private lemma case_none_some (hp : Odd p) {v : ZMod p} {b : ZMod p → ZMod p} {s : ZMod p}
    (h1 : Tcount p v b none = 0) (h2 : Tcount p v b (some s) = 0) : False := by
  let c : ZMod p → ZMod p := fun m => m * v + b (s + m) - b s
  have hc0 : c 0 = 0 := by simp [c]
  have hinj : Function.Injective c := by
    intro m1 m2 hc
    have hc' : m1 * v + b (s + m1) = m2 * v + b (s + m2) := by
      have := congrArg (· + b s) hc
      simpa [c] using this
    have h' : (s + m1) * v + b (s + m1) = (s + m2) * v + b (s + m2) := by
      rw [add_mul, add_mul]
      linear_combination hc'
    have hsm : s + m1 = s + m2 := vert_inj h1 h'
    exact add_left_cancel hsm
  have hfib : ∀ x : ZMod p, x ≠ 0 → ∀ m1 m2 : ZMod p, m1 ≠ 0 → m2 ≠ 0 →
      c m1 = -m1 * x → c m2 = -m2 * x → m1 = m2 := by
    intro x hx m1 m2 hm1 hm2 e1 e2
    have e1' : (s + m1 - s) * (v + x) = b s - b (s + m1) := by
      have := e1
      simp only [c] at this
      linear_combination this
    have e2' : (s + m2 - s) * (v + x) = b s - b (s + m2) := by
      have := e2
      simp only [c] at this
      linear_combination this
    by_cases h : s + m1 = s + m2
    · exact add_left_cancel h
    · exfalso
      refine hit_two (v := v) (b := b) (s := s) (x := v + x) h2 (t1 := s + m1) (t2 := s + m2) ?_ ?_ h e1' e2'
      · intro hh
        exact hm1 (by linear_combination hh)
      · intro hh
        exact hm2 (by linear_combination hh)
  exact key hp c hc0 hinj hfib


private lemma case_some_some (hp : Odd p) {v : ZMod p} {b : ZMod p → ZMod p} {s s' : ZMod p}
    (hss : s ≠ s') (hs : Tcount p v b (some s) = 0) (hs' : Tcount p v b (some s') = 0) : False := by
  have hsne : s - s' ≠ 0 := sub_ne_zero.mpr hss
  have hs'ne : s' - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hss)
  have T1 : ∀ m, m ≠ 1 → tf s s' m ≠ s := by
    intro m hm h
    have hm1 : m - 1 ≠ 0 := sub_ne_zero.mpr hm
    rw [tf] at h
    have h' : m * s - s' = s * (m - 1) := by
      have := congrArg (· * (m - 1)) h
      rwa [div_mul_cancel₀ _ hm1] at this
    exact hss (by linear_combination h')
  have T2 : ∀ m, m ≠ 1 → (tf s s' m = s' ↔ m = 0) := by
    intro m hm
    constructor
    · intro h
      have hm1 : m - 1 ≠ 0 := sub_ne_zero.mpr hm
      rw [tf] at h
      have h' : m * s - s' = s' * (m - 1) := by
        have := congrArg (· * (m - 1)) h
        rwa [div_mul_cancel₀ _ hm1] at this
      have h2 : m * (s - s') = 0 := by linear_combination h'
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact h3
      · exact absurd h3 hsne
    · intro h0
      subst h0
      simp [tf]
  have T3 : ∀ m, m ≠ 1 → (tf s s' m - s) * m = tf s s' m - s' := by
    intro m hm
    have hm1 : m - 1 ≠ 0 := sub_ne_zero.mpr hm
    simp only [tf]
    field_simp
    ring
  have cfun_one' : cfun v b s s' 1 = (s - s') * v + b s - b s' := by
    unfold cfun
    exact ite_eq_left rfl
  have cfun_ne_one' : ∀ m : ZMod p, m ≠ 1 →
      cfun v b s s' m = (b (tf s s' m) - b s') - m * (b (tf s s' m) - b s) := by
    intro m hm
    unfold cfun
    exact ite_eq_right hm
  have T4 : ∀ m, m ≠ 1 →
      cfun v b s s' m = (s - s') * ((b s - b (tf s s' m)) / (tf s s' m - s)) + b s - b s' := by
    intro m hm
    have hts : tf s s' m - s ≠ 0 := sub_ne_zero.mpr (T1 m hm)
    have hrel : (tf s s' m - s) * m = tf s s' m - s' := T3 m hm
    rw [cfun_ne_one' m hm]
    apply mul_right_cancel₀ hts
    have hR : ((s - s') * ((b s - b (tf s s' m)) / (tf s s' m - s)) + b s - b s') * (tf s s' m - s)
        = (s - s') * (b s - b (tf s s' m)) + (b s - b s') * (tf s s' m - s) := by
      have h1 : ((s - s') * ((b s - b (tf s s' m)) / (tf s s' m - s)) + b s - b s') * (tf s s' m - s)
          = ((s - s') * ((b s - b (tf s s' m)) / (tf s s' m - s))) * (tf s s' m - s)
            + (b s - b s') * (tf s s' m - s) := by ring
      rw [h1, mul_assoc, div_mul_cancel₀ (b s - b (tf s s' m)) hts]
    rw [hR]
    linear_combination -(b (tf s s' m) - b s) * hrel
  have T5 : ∀ m, m ≠ 1 → ∀ ξ : ZMod p,
      (tf s s' m - s) * (cfun v b s s' m + m * ((s' - s) * ξ + b s' - b s)) =
        (s' - s) * ((tf s s' m - s') * ξ - (b s' - b (tf s s' m))) := by
    intro m hm ξ
    have hrel : (tf s s' m - s) * m = tf s s' m - s' := T3 m hm
    rw [cfun_ne_one' m hm]
    linear_combination (-(b (tf s s' m) - b s) + (s' - s) * ξ + (b s' - b s)) * hrel
  have T6 : ∀ ξ : ZMod p,
      cfun v b s s' 1 = -((s' - s) * ξ + b s' - b s) ↔ ξ = v := by
    intro ξ
    rw [cfun_one']
    constructor
    · intro h
      have h' : (s - s') * (v - ξ) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h2 | h2
      · exact absurd h2 hsne
      · exact (sub_eq_zero.mp h2).symm
    · intro h
      subst h
      ring
  have hc0 : cfun v b s s' 0 = 0 := by
    have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
    have ht0 : tf s s' 0 = s' := (T2 0 h01).mpr rfl
    rw [cfun_ne_one' 0 h01, ht0]
    simp
  have hinj : Function.Injective (cfun v b s s') := by
    intro m1 m2 hcm
    have hcontra : ∀ m, m ≠ 1 → cfun v b s s' m = (s - s') * v + b s - b s' → False := by
      intro m hm h
      have hT4 := T4 m hm
      have hd : (b s - b (tf s s' m)) / (tf s s' m - s) = v := by
        have heq : (s - s') * v + b s - b s' =
            (s - s') * ((b s - b (tf s s' m)) / (tf s s' m - s)) + b s - b s' := by
          rw [← h, hT4]
        have h2' : (s - s') * v = (s - s') * ((b s - b (tf s s' m)) / (tf s s' m - s)) := by
          linear_combination heq
        exact (mul_left_cancel₀ hsne h2').symm
      have hts : tf s s' m - s ≠ 0 := sub_ne_zero.mpr (T1 m hm)
      have hit : (tf s s' m - s) * v = b s - b (tf s s' m) := by
        have h' := congrArg (· * (tf s s' m - s)) hd.symm
        rw [div_mul_cancel₀ _ hts] at h'
        linear_combination h'
      exact hit_v hs (T1 m hm) hit
    by_cases h1 : m1 = 1
    · subst h1
      by_cases h2 : m2 = 1
      · exact h2.symm
      · exfalso
        exact hcontra m2 h2 (by rw [← hcm, cfun_one'])
    · by_cases h2 : m2 = 1
      · exfalso
        exact hcontra m1 h1 (by rw [hcm, h2, cfun_one'])
      · have hT41 := T4 m1 h1
        have hT42 := T4 m2 h2
        have hd : (b s - b (tf s s' m1)) / (tf s s' m1 - s) =
            (b s - b (tf s s' m2)) / (tf s s' m2 - s) := by
          have heq := hcm
          rw [hT41, hT42] at heq
          have h2' : (s - s') * ((b s - b (tf s s' m1)) / (tf s s' m1 - s)) =
              (s - s') * ((b s - b (tf s s' m2)) / (tf s s' m2 - s)) := by
            linear_combination heq
          exact mul_left_cancel₀ hsne h2'
        set d : ZMod p := (b s - b (tf s s' m1)) / (tf s s' m1 - s) with hddef
        have he1 : (tf s s' m1 - s) * d = b s - b (tf s s' m1) := by
          rw [hddef]
          exact mul_div_cancel₀ _ (sub_ne_zero.mpr (T1 m1 h1))
        have he2 : (tf s s' m2 - s) * d = b s - b (tf s s' m2) := by
          rw [hd]
          exact mul_div_cancel₀ _ (sub_ne_zero.mpr (T1 m2 h2))
        by_cases ht : tf s s' m1 = tf s s' m2
        · have h3 := T3 m1 h1
          have h4 := T3 m2 h2
          rw [ht] at h3
          exact mul_left_cancel₀ (sub_ne_zero.mpr (T1 m2 h2)) (by rw [h3, h4])
        · exfalso
          exact hit_two (v := v) (b := b) (s := s) (x := d) hs (t1 := tf s s' m1) (t2 := tf s s' m2)
            (T1 m1 h1) (T1 m2 h2) ht he1 he2
  have hfib : ∀ x : ZMod p, x ≠ 0 → ∀ m1 m2 : ZMod p, m1 ≠ 0 → m2 ≠ 0 →
      cfun v b s s' m1 = -m1 * x → cfun v b s s' m2 = -m2 * x → m1 = m2 := by
    intro x hx m1 m2 hm1 hm2 e1 e2
    let ξ : ZMod p := (x + b s - b s') / (s' - s)
    have hξ : (s' - s) * ξ + b s' - b s = x := by
      simp only [ξ]
      field_simp
      ring
    have T1' : ∀ m, m ≠ 1 → m ≠ 0 → tf s s' m ≠ s' := fun m hm hm0 h => hm0 ((T2 m hm).mp h)
    by_cases h1 : m1 = 1
    · subst h1
      have hξv : ξ = v := by
        rw [← T6 ξ]
        have h' := e1
        rw [← hξ] at h'
        simpa using h'
      by_cases h2 : m2 = 1
      · exact h2.symm
      · exfalso
        have H := T5 m2 h2 ξ
        have Z : cfun v b s s' m2 + m2 * ((s' - s) * ξ + b s' - b s) = 0 := by
          have : m2 * ((s' - s) * ξ + b s' - b s) = m2 * x := by rw [hξ]
          rw [this]
          linear_combination e2
        rw [Z, mul_zero] at H
        have E : (tf s s' m2 - s') * ξ = b s' - b (tf s s' m2) := by
          rcases mul_eq_zero.mp H.symm with h | h
          · exact absurd h hs'ne
          · linear_combination h
        exact hit_v hs' (T1' m2 h2 hm2) (by rw [← hξv]; exact E)
    · by_cases h2 : m2 = 1
      · subst h2
        exfalso
        have hξv : ξ = v := by
          rw [← T6 ξ]
          have h' := e2
          rw [← hξ] at h'
          simpa using h'
        have H := T5 m1 h1 ξ
        have Z : cfun v b s s' m1 + m1 * ((s' - s) * ξ + b s' - b s) = 0 := by
          have : m1 * ((s' - s) * ξ + b s' - b s) = m1 * x := by rw [hξ]
          rw [this]
          linear_combination e1
        rw [Z, mul_zero] at H
        have E : (tf s s' m1 - s') * ξ = b s' - b (tf s s' m1) := by
          rcases mul_eq_zero.mp H.symm with h | h
          · exact absurd h hs'ne
          · linear_combination h
        exact hit_v hs' (T1' m1 h1 hm1) (by rw [← hξv]; exact E)
      · have H1 := T5 m1 h1 ξ
        have H2 := T5 m2 h2 ξ
        have Z1 : cfun v b s s' m1 + m1 * ((s' - s) * ξ + b s' - b s) = 0 := by
          have : m1 * ((s' - s) * ξ + b s' - b s) = m1 * x := by rw [hξ]
          rw [this]
          linear_combination e1
        have Z2 : cfun v b s s' m2 + m2 * ((s' - s) * ξ + b s' - b s) = 0 := by
          have : m2 * ((s' - s) * ξ + b s' - b s) = m2 * x := by rw [hξ]
          rw [this]
          linear_combination e2
        rw [Z1, mul_zero] at H1
        rw [Z2, mul_zero] at H2
        have E1 : (tf s s' m1 - s') * ξ = b s' - b (tf s s' m1) := by
          rcases mul_eq_zero.mp H1.symm with h | h
          · exact absurd h hs'ne
          · linear_combination h
        have E2 : (tf s s' m2 - s') * ξ = b s' - b (tf s s' m2) := by
          rcases mul_eq_zero.mp H2.symm with h | h
          · exact absurd h hs'ne
          · linear_combination h
        by_cases hξv : ξ = v
        · exfalso
          exact hit_v hs' (T1' m1 h1 hm1) (by rw [← hξv]; exact E1)
        · by_cases ht : tf s s' m1 = tf s s' m2
          · have h3 := T3 m1 h1
            have h4 := T3 m2 h2
            rw [ht] at h3
            exact mul_left_cancel₀ (sub_ne_zero.mpr (T1 m2 h2)) (by rw [h3, h4])
          · exfalso
            exact hit_two (v := v) (b := b) (s := s') (x := ξ) hs'
              (t1 := tf s s' m1) (t2 := tf s s' m2) (T1' m1 h1 hm1) (T1' m2 h2 hm2) ht E1 E2
  exact key hp (cfun v b s s') hc0 hinj hfib
end Cases

theorem Conjectures.Goldbach.Hpz74vPencil : ((by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)], Odd p →
      ∀ (v : ZMod p) (b : ZMod p → ZMod p),
        let I := (Finset.univ : Finset (Option (ZMod p)))
        let L := fun i : Option (ZMod p) =>
          (Finset.univ : Finset (ZMod p × ZMod p)).filter fun z =>
            match i with
            | none => z.1 = v
            | some t => z.2 = t*z.1 + b t
        let h := fun z : ZMod p × ZMod p => (I.filter fun i => z ∈ L i).card
        let T := fun i => ((L i).filter fun z => 3 ≤ h z).card
        (I.filter fun i => T i = 0).card ≤ 1)) := by
  intro p hpinst hpodd v b
  dsimp only
  change (Finset.univ.filter (fun i : Option (ZMod p) => Tcount p v b i = 0)).card ≤ 1
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some s => exact (case_none_some hpodd hi hj).elim
  | some s =>
    cases j with
    | none => exact (case_none_some hpodd hj hi).elim
    | some s' =>
      by_cases h : s = s'
      · subst h; rfl
      · exact (case_some_some hpodd h hi hj).elim
