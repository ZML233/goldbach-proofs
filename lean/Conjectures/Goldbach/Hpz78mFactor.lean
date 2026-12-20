import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial

private lemma my_eval_sum {α : Type*} (s : Finset α) (f : α → ℝ[X]) (x : ℝ) :
    (∑ a ∈ s, f a).eval x = ∑ a ∈ s, (f a).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, eval_add, ih, Finset.sum_insert ha]

private lemma my_sum_coeff {α : Type*} (s : Finset α) (f : α → ℝ[X]) (d : ℕ) :
    (∑ a ∈ s, f a).coeff d = ∑ a ∈ s, (f a).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma my_continuous_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma my_continuous_prod {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x => ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∏ b ∈ insert a s, f b x) = fun x => f a x * ∏ b ∈ s, f b x := by
      funext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma prod_X_add_C_dvd {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℝ) (hf : Set.InjOn f s) (P : ℝ[X])
    (hroot : ∀ a ∈ s, P.eval (-f a) = 0) :
    (∏ a ∈ s, (X + C (f a))) ∣ P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : Set.InjOn f s := hf.mono (Finset.subset_insert a s)
    have hroots : ∀ b ∈ s, P.eval (-f b) = 0 := fun b hb => hroot b (Finset.mem_insert_of_mem hb)
    rcases ih hfs hroots with ⟨Q, hQ⟩
    have hQa : Q.eval (-f a) = 0 := by
      have hPa : P.eval (-f a) = 0 := hroot a (Finset.mem_insert_self a s)
      rw [hQ, eval_mul, eval_prod] at hPa
      have hprod_ne : (∏ b ∈ s, (X + C (f b)).eval (-f a)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro b hb
        simp only [eval_add, eval_X, eval_C]
        intro hzero
        have hfeq : f a = f b := by linarith
        have habe : a = b := hf (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) hfeq
        exact ha (habe ▸ hb)
      exact (mul_eq_zero.mp hPa).resolve_left hprod_ne
    have hdvd_a : (X + C (f a)) ∣ Q := by
      have hrew : X + C (f a) = X - C (-f a) := by simp [sub_neg_eq_add]
      rw [hrew, dvd_iff_isRoot]
      exact hQa
    rcases hdvd_a with ⟨R, hR⟩
    refine ⟨R, ?_⟩
    rw [Finset.prod_insert ha, hQ, hR]
    ring

private lemma eval_H_sign {k : ℕ} (c : Fin (k + 1) → ℝ) (hc : StrictMono c)
    (m : Fin (k + 1) → ℝ) (hm : ∀ a, 0 < m a) (a : Fin (k + 1)) :
    let H : ℝ[X] := ∑ b : Fin (k + 1), C (m b) * ∏ j ∈ Finset.univ.erase b, (X + C (c j))
    0 < (-1 : ℝ) ^ (a : ℕ) * H.eval (-c a) := by
  intro H
  have hev : H.eval (-c a) = m a * ∏ j ∈ Finset.univ.erase a, (c j - c a) := by
    dsimp only [H]
    rw [my_eval_sum]
    rw [Finset.sum_eq_single a]
    · rw [eval_mul, eval_C, eval_prod]
      congr 1
      apply Finset.prod_congr rfl; intro j _
      simp only [eval_add, eval_X, eval_C]; ring
    · intro b _ hba
      rw [eval_mul, eval_C, eval_prod]
      have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hba.symm, Finset.mem_univ a⟩
      have h0 : (∏ j ∈ Finset.univ.erase b, (X + C (c j)).eval (-c a)) = 0 :=
        Finset.prod_eq_zero ha_mem (by simp only [eval_add, eval_X, eval_C]; ring)
      rw [h0, mul_zero]
    · intro h; exact (h (Finset.mem_univ a)).elim
  rw [hev]
  let L := Finset.univ.filter (fun j : Fin (k + 1) => j < a)
  let R := Finset.univ.filter (fun j : Fin (k + 1) => a < j)
  have hsplit : Finset.univ.erase a = L ∪ R := by
    ext j
    simp only [L, R, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    exact lt_asymm (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
  have hLcard : L.card = a.val := by
    have hbij : L.card = (Finset.range a.val).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro x _ y _ h; exact Fin.ext h
      · intro n hn
        have hn' : n < a.val := Finset.mem_range.mp hn
        exact ⟨⟨n, lt_trans hn' a.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hLprod : (∏ j ∈ L, (c j - c a)) = (-1 : ℝ) ^ (a : ℕ) * ∏ j ∈ L, (c a - c j) := by
    have hrew : (∏ j ∈ L, (c j - c a)) = ∏ j ∈ L, (-1 : ℝ) * (c a - c j) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, hLcard]
  rw [hsplit, Finset.prod_union hdisj, hLprod]
  have hsq : (-1 : ℝ) ^ (a : ℕ) * (-1 : ℝ) ^ (a : ℕ) = 1 := by
    rw [← mul_pow]; norm_num
  have hcalc : (-1 : ℝ) ^ (a : ℕ) * (m a * ((-1 : ℝ) ^ (a : ℕ) * (∏ j ∈ L, (c a - c j)) *
        ∏ j ∈ R, (c j - c a))) =
      m a * (∏ j ∈ L, (c a - c j)) * ∏ j ∈ R, (c j - c a) := by
    calc
      (-1 : ℝ) ^ (a : ℕ) * (m a * ((-1 : ℝ) ^ (a : ℕ) * (∏ j ∈ L, (c a - c j)) *
            ∏ j ∈ R, (c j - c a)))
        = ((-1 : ℝ) ^ (a : ℕ) * (-1 : ℝ) ^ (a : ℕ)) *
            (m a * (∏ j ∈ L, (c a - c j)) * ∏ j ∈ R, (c j - c a)) := by ring
      _ = 1 * (m a * (∏ j ∈ L, (c a - c j)) * ∏ j ∈ R, (c j - c a)) := by rw [hsq]
      _ = m a * (∏ j ∈ L, (c a - c j)) * ∏ j ∈ R, (c j - c a) := by ring
  rw [hcalc]
  have hposL : 0 < ∏ j ∈ L, (c a - c j) :=
    Finset.prod_pos fun j hj => sub_pos.mpr (hc (Finset.mem_filter.mp hj).2)
  have hposR : 0 < ∏ j ∈ R, (c j - c a) :=
    Finset.prod_pos fun j hj => sub_pos.mpr (hc (Finset.mem_filter.mp hj).2)
  exact mul_pos (mul_pos (hm a) hposL) hposR

private lemma poly_H_factor {k : ℕ} (c : Fin (k + 1) → ℝ) (hc : StrictMono c)
    (m : Fin (k + 1) → ℝ) (hm : ∀ a, 0 < m a) :
    ∃ q0 : Fin k → ℝ,
      (∀ a : Fin k, c a.castSucc < q0 a ∧ q0 a < c a.succ) ∧
      (∑ b : Fin (k + 1), C (m b) * ∏ j ∈ Finset.univ.erase b, (X + C (c j))) =
        C (∑ b : Fin (k + 1), m b) * ∏ a : Fin k, (X + C (q0 a)) := by
  let H : ℝ[X] := ∑ b : Fin (k + 1), C (m b) * ∏ j ∈ Finset.univ.erase b, (X + C (c j))
  have hcont : Continuous (fun x : ℝ => H.eval x) := by
    have hfun : (fun x : ℝ => H.eval x) =
        fun x => ∑ b : Fin (k + 1), m b * ∏ j ∈ Finset.univ.erase b, (x + c j) := by
      funext x; dsimp only [H]
      rw [my_eval_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [eval_mul, eval_C, eval_prod]
      congr 1; apply Finset.prod_congr rfl; intro j _; simp
    rw [hfun]
    exact my_continuous_sum (Finset.univ : Finset (Fin (k + 1)))
      (fun b x => m b * ∏ j ∈ Finset.univ.erase b, (x + c j)) fun b _ =>
      continuous_const.mul (my_continuous_prod (Finset.univ.erase b) (fun j x => x + c j)
        fun j _ => continuous_id.add continuous_const)
  have hex_root : ∀ a : Fin k, ∃ r : ℝ, c a.castSucc < r ∧ r < c a.succ ∧ H.eval (-r) = 0 := by
    intro a
    have hlt : -c a.succ < -c a.castSucc := neg_lt_neg (hc Fin.castSucc_lt_succ)
    have hs1 := eval_H_sign c hc m hm a.castSucc
    have hs2 := eval_H_sign c hc m hm a.succ
    change 0 < (-1 : ℝ) ^ (a.val) * H.eval (-c a.castSucc) at hs1
    change 0 < (-1 : ℝ) ^ (a.val + 1) * H.eval (-c a.succ) at hs2
    have hpow : (-1 : ℝ) ^ (a.val + 1) = -((-1 : ℝ) ^ a.val) := by rw [pow_succ]; ring
    rw [hpow] at hs2
    rcases lt_or_gt_of_ne (pow_ne_zero a.val (by norm_num : (-1 : ℝ) ≠ 0)) with hneg | hpos
    · have h1 : H.eval (-c a.castSucc) < 0 := by nlinarith
      have h2 : 0 < H.eval (-c a.succ) := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Ioo (H.eval (-c a.castSucc)) (H.eval (-c a.succ)) := ⟨h1, h2⟩
      have hivt := intermediate_value_Ioo' (le_of_lt hlt) hcont.continuousOn hmem
      rcases hivt with ⟨t, ht, hteq⟩
      exact ⟨-t, by linarith [ht.2], by linarith [ht.1], by rw [neg_neg]; exact hteq⟩
    · have h1 : 0 < H.eval (-c a.castSucc) := by nlinarith
      have h2 : H.eval (-c a.succ) < 0 := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Ioo (H.eval (-c a.succ)) (H.eval (-c a.castSucc)) := ⟨h2, h1⟩
      have hivt := intermediate_value_Ioo (le_of_lt hlt) hcont.continuousOn hmem
      rcases hivt with ⟨t, ht, hteq⟩
      exact ⟨-t, by linarith [ht.2], by linarith [ht.1], by rw [neg_neg]; exact hteq⟩
  choose q0 hq0_lo hq0_hi hq0_root using hex_root
  have hq0_strict : StrictMono q0 := by
    intro a b hab
    have hle : a.succ ≤ b.castSucc := hab
    exact lt_trans (hq0_hi a) (lt_of_le_of_lt (hc.monotone hle) (hq0_lo b))
  let G : ℝ[X] := ∏ a : Fin k, (X + C (q0 a))
  have hdvd : G ∣ H :=
    prod_X_add_C_dvd Finset.univ q0 (fun a _ b _ h => hq0_strict.injective h) H (fun a _ => hq0_root a)
  rcases hdvd with ⟨Q, hQ⟩
  have hGmonic : G.Monic := by
    refine monic_prod_of_monic _ _ fun a _ => ?_
    simpa [sub_neg_eq_add] using monic_X_sub_C (-q0 a)
  have hGdeg : G.natDegree = k := by
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin k)), (X + C (q0 a)).Monic := fun a _ => by
      simpa [sub_neg_eq_add] using monic_X_sub_C (-q0 a)
    rw [natDegree_prod_of_monic _ _ h1]
    have h2 : ∀ a ∈ (Finset.univ : Finset (Fin k)), (X + C (q0 a)).natDegree = 1 := fun a _ => by
      simp
    rw [Finset.sum_congr rfl h2]
    simp
  have hterm_deg : ∀ b : Fin (k + 1),
      (C (m b) * ∏ j ∈ Finset.univ.erase b, (X + C (c j))).natDegree ≤ k := by
    intro b
    have hpd : (∏ j ∈ Finset.univ.erase b, (X + C (c j))).natDegree = k := by
      rw [natDegree_prod_of_monic _ _ (fun j _ => by simpa [sub_neg_eq_add] using monic_X_sub_C (-c j))]
      have h2 : ∀ j ∈ Finset.univ.erase b, (X + C (c j)).natDegree = 1 := fun j _ => by
        simp
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b),
        Finset.card_fin, smul_eq_mul]
      omega
    exact le_trans natDegree_mul_le (by rw [natDegree_C, hpd]; omega)
  have hHdeg : H.natDegree ≤ k := by
    dsimp only [H]
    exact natDegree_sum_le_of_forall_le _ _ fun b _ => hterm_deg b
  have hHcoeff : H.coeff k = ∑ b : Fin (k + 1), m b := by
    dsimp only [H]
    rw [my_sum_coeff]
    apply Finset.sum_congr rfl; intro b _
    rw [coeff_C_mul]
    have hpm : (∏ j ∈ Finset.univ.erase b, (X + C (c j))).Monic :=
      monic_prod_of_monic _ _ fun j _ => by simpa [sub_neg_eq_add] using monic_X_sub_C (-c j)
    have hpd : (∏ j ∈ Finset.univ.erase b, (X + C (c j))).natDegree = k := by
      rw [natDegree_prod_of_monic _ _ (fun j _ => by simpa [sub_neg_eq_add] using monic_X_sub_C (-c j))]
      have h2 : ∀ j ∈ Finset.univ.erase b, (X + C (c j)).natDegree = 1 := fun j _ => by
        simp
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b),
        Finset.card_fin, smul_eq_mul]
      omega
    have hlc : (∏ j ∈ Finset.univ.erase b, (X + C (c j))).coeff k = 1 := by
      have hl := hpm.leadingCoeff
      rw [Polynomial.leadingCoeff, hpd] at hl
      exact hl
    rw [hlc, mul_one]
  have hsum_pos : 0 < ∑ b : Fin (k + 1), m b :=
    Finset.sum_pos (fun b _ => hm b) ⟨0, Finset.mem_univ _⟩
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ
    have : H.coeff k = 0 := by rw [hQ, coeff_zero]
    linarith
  have hQdeg : Q.natDegree = 0 := by
    have hmul := natDegree_mul hGmonic.ne_zero hQne
    rw [← hQ, hGdeg] at hmul
    omega
  let qv : ℝ := Q.coeff 0
  have hQeq : Q = C qv := eq_C_of_natDegree_eq_zero hQdeg
  have hQ0 : qv = ∑ b : Fin (k + 1), m b := by
    have hck : H.coeff k = qv := by
      rw [hQ, hQeq, mul_comm, coeff_C_mul]
      have hglc : G.coeff k = 1 := by rw [← hGdeg]; exact hGmonic.leadingCoeff
      rw [hglc, mul_one]
    linarith
  refine ⟨q0, fun a => ⟨hq0_lo a, hq0_hi a⟩, ?_⟩
  change H = C (∑ b : Fin (k + 1), m b) * G
  rw [hQ, hQeq, hQ0, mul_comm]

private lemma poly_eq_of_eval_eq (P Q : ℝ[X]) (h : ∀ z : ℝ, P.eval z = Q.eval z) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let N := (P - Q).natDegree + 1
  let s := Finset.range N
  have hdvd : (∏ a ∈ s, (X + C (-(a : ℝ)))) ∣ (P - Q) :=
    prod_X_add_C_dvd s (fun a : ℕ => -(a : ℝ))
      (fun a _ b _ hab => Nat.cast_injective (neg_injective hab)) (P - Q)
      (fun a _ => by rw [eval_sub, h, sub_self])
  rcases hdvd with ⟨R, hR⟩
  have hmonic : (∏ a ∈ s, (X + C (-(a : ℝ)))).Monic :=
    monic_prod_of_monic _ _ fun a _ => by
      have heq : X + C (-(a : ℝ)) = X - C (a : ℝ) := by rw [map_neg, ← sub_eq_add_neg]
      rw [heq]; exact monic_X_sub_C (a : ℝ)
  have hdeg : (∏ a ∈ s, (X + C (-(a : ℝ)))).natDegree = N := by
    rw [natDegree_prod_of_monic _ _ (fun a _ => by
      have heq : X + C (-(a : ℝ)) = X - C (a : ℝ) := by rw [map_neg, ← sub_eq_add_neg]
      rw [heq]; exact monic_X_sub_C (a : ℝ))]
    have ht : ∀ a ∈ s, (X + C (-(a : ℝ))).natDegree = 1 := fun a _ => by
      have heq : X + C (-(a : ℝ)) = X - C (a : ℝ) := by rw [map_neg, ← sub_eq_add_neg]
      rw [heq]; exact natDegree_X_sub_C (a : ℝ)
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hRne : R ≠ 0 := fun h0 => hsub (by rw [hR, h0, mul_zero])
  have hmul := natDegree_mul hmonic.ne_zero hRne
  rw [← hR, hdeg] at hmul
  omega

private lemma erase_poly (n : ℕ) (p : Fin (n + 1) → ℝ) (hp : Monotone p) :
    ∃ q : Fin n → ℝ,
      (∀ i, p i.castSucc ≤ q i ∧ q i ≤ p i.succ) ∧
      (∑ i : Fin (n + 1), ∏ j ∈ Finset.univ.erase i, (1 + C (p j) * (X - 1))) =
        C ((n : ℝ) + 1) * ∏ i : Fin n, (1 + C (q i) * (X - 1)) := by
  classical
  let S : Finset ℝ := Finset.univ.image p
  have hSne : S.Nonempty := ⟨p 0, Finset.mem_image_of_mem p (Finset.mem_univ 0)⟩
  have hScard_pos : 0 < S.card := Finset.card_pos.mpr hSne
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let e : Fin (k + 1) ≃o S := S.orderIsoOfFin hk
  let c : Fin (k + 1) → ℝ := fun a => (e a : ℝ)
  have hc_strict : StrictMono c := fun a b hab => e.strictMono hab
  have hc_mem : ∀ a : Fin (k + 1), c a ∈ S := fun a => (e a).2
  have hc_surj : ∀ y ∈ S, ∃ a : Fin (k + 1), c a = y := fun y hy =>
    ⟨e.symm ⟨y, hy⟩, by dsimp only [c]; simp⟩
  let fib : Fin (k + 1) → Finset (Fin (n + 1)) := fun a => Finset.univ.filter fun j => p j = c a
  have hfib_pos : ∀ a : Fin (k + 1), 0 < (fib a).card := by
    intro a
    rcases Finset.mem_image.mp (hc_mem a) with ⟨j, _, hj⟩
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let m : Fin (k + 1) → ℝ := fun a => ((fib a).card : ℝ)
  have hm_pos : ∀ a : Fin (k + 1), 0 < m a := fun a => Nat.cast_pos.mpr (hfib_pos a)
  have hdisj_fib : ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint fib := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro j hja hjb
    exact hab (hc_strict.injective ((Finset.mem_filter.mp hja).2.symm.trans (Finset.mem_filter.mp hjb).2))
  have hm_sum : (∑ a : Fin (k + 1), m a) = (n : ℝ) + 1 := by
    have hnat : (∑ a : Fin (k + 1), (fib a).card) = n + 1 := by
      have hunion : Finset.univ.biUnion fib = (Finset.univ : Finset (Fin (n + 1))) := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fib, Finset.mem_filter, iff_true]
        rcases hc_surj (p j) (Finset.mem_image_of_mem p (Finset.mem_univ j)) with ⟨a, ha⟩
        exact ⟨a, ha.symm⟩
      rw [← Finset.card_biUnion hdisj_fib, hunion, Finset.card_fin]
    have hcast : (∑ a : Fin (k + 1), m a) = ((∑ a : Fin (k + 1), (fib a).card : ℕ) : ℝ) := by
      dsimp only [m]; push_cast; rfl
    rw [hcast, hnat]; push_cast; ring
  rcases poly_H_factor c hc_strict m hm_pos with ⟨q0, hq0_bnd, hH_eq⟩
  have hidx : ∀ j : Fin (n + 1), ∃ a : Fin (k + 1), p j = c a := fun j => by
    rcases hc_surj (p j) (Finset.mem_image_of_mem p (Finset.mem_univ j)) with ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  choose idx hidx_eq using hidx
  have hidx_mono : Monotone idx := by
    intro i j hij
    by_contra hlt
    have hgt : idx j < idx i := lt_of_not_ge hlt
    have : p j < p i := by rw [hidx_eq i, hidx_eq j]; exact hc_strict hgt
    exact not_lt_of_ge (hp hij) this
  have hidx_step : ∀ i : Fin n, idx i.succ = idx i.castSucc ∨ (idx i.succ).val = (idx i.castSucc).val + 1 := by
    intro i
    have hle : (idx i.castSucc).val ≤ (idx i.succ).val := hidx_mono (le_of_lt Fin.castSucc_lt_succ)
    rcases eq_or_lt_of_le hle with heq | hlt
    · left; exact Fin.ext heq.symm
    · right
      by_contra hne
      have hgap : (idx i.castSucc).val + 1 < (idx i.succ).val := by omega
      let b : Fin (k + 1) := ⟨(idx i.castSucc).val + 1, by omega⟩
      rcases Finset.mem_image.mp (hc_mem b) with ⟨j, _, hj⟩
      have hidxj : idx j = b := hc_strict.injective (by rw [← hidx_eq j, hj])
      have hj_gt : i.castSucc < j := by
        by_contra hnot
        have : idx j ≤ idx i.castSucc := hidx_mono (le_of_not_gt hnot)
        rw [hidxj] at this
        change (idx i.castSucc).val + 1 ≤ (idx i.castSucc).val at this
        omega
      have hj_lt : j < i.succ := by
        by_contra hnot
        have : idx i.succ ≤ idx j := hidx_mono (le_of_not_gt hnot)
        rw [hidxj] at this
        change (idx i.succ).val ≤ (idx i.castSucc).val + 1 at this
        omega
      have : j.val ≤ i.val ∨ i.val + 1 ≤ j.val := by omega
      rcases this with h1 | h2
      · exact not_le_of_gt hj_gt h1
      · exact not_le_of_gt hj_lt h2
  let q : Fin n → ℝ := fun i =>
    if h : (idx i.castSucc).val < k ∧ idx i.castSucc < idx i.succ then
      q0 ⟨(idx i.castSucc).val, h.1⟩
    else
      p i.castSucc
  have hq_bnd : ∀ i : Fin n, p i.castSucc ≤ q i ∧ q i ≤ p i.succ := by
    intro i
    dsimp only [q]
    split_ifs with h
    · let a : Fin k := ⟨(idx i.castSucc).val, h.1⟩
      have ha1 : a.castSucc = idx i.castSucc := Fin.ext rfl
      have ha2 : a.succ = idx i.succ := by
        rcases hidx_step i with heq | hsucc
        · exact (ne_of_lt h.2 heq.symm).elim
        · exact Fin.ext hsucc.symm
      have hbnd := hq0_bnd a
      have hp1 : p i.castSucc = c a.castSucc := by rw [hidx_eq i.castSucc, ha1]
      have hp2 : p i.succ = c a.succ := by rw [hidx_eq i.succ, ha2]
      exact ⟨by rw [hp1]; exact le_of_lt hbnd.1, by rw [hp2]; exact le_of_lt hbnd.2⟩
    · exact ⟨le_rfl, hp (le_of_lt Fin.castSucc_lt_succ)⟩
  let Jjump := Finset.univ.filter (fun i : Fin n => idx i.castSucc < idx i.succ)
  let Jstay := Finset.univ.filter (fun i : Fin n => idx i.castSucc = idx i.succ)
  have hJsplit : (Finset.univ : Finset (Fin n)) = Jjump ∪ Jstay := by
    ext i
    simp only [Jjump, Jstay, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    have hle := hidx_mono (le_of_lt (Fin.castSucc_lt_succ (i := i)))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr heq
  have hJdisj : Disjoint Jjump Jstay := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hprod_jump : (∏ i ∈ Jjump, (X + C (q i))) = ∏ a : Fin k, (X + C (q0 a)) := by
    refine Finset.prod_bij (fun i hi => ⟨(idx i.castSucc).val, by
        have hlt := (Finset.mem_filter.mp hi).2
        have hlt2 := (idx i.succ).isLt
        omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 hi1 i2 hi2 heq
      have hv : (idx i1.castSucc).val = (idx i2.castSucc).val :=
        congrArg (fun x : Fin k => x.val) heq
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : i1.succ ≤ i2.castSucc := hlt
        have hm := hidx_mono hle
        have : (idx i1.castSucc).val < (idx i2.castSucc).val := lt_of_lt_of_le h1 hm
        omega
      · have hle : i2.succ ≤ i1.castSucc := hgt
        have hm := hidx_mono hle
        have : (idx i2.castSucc).val < (idx i1.castSucc).val := lt_of_lt_of_le h2 hm
        omega
    · intro a _
      have hne_a : (fib a.castSucc).Nonempty := Finset.card_pos.mp (hfib_pos a.castSucc)
      let jmax := (fib a.castSucc).max' hne_a
      have hjmax_idx : idx jmax = a.castSucc :=
        hc_strict.injective (by rw [← hidx_eq jmax, (Finset.mem_filter.mp (Finset.max'_mem _ hne_a)).2])
      have hjmax_lt : jmax.val < n := by
        rcases Finset.card_pos.mp (hfib_pos a.succ) with ⟨j2, hj2⟩
        have hj2_idx : idx j2 = a.succ :=
          hc_strict.injective (by rw [← hidx_eq j2, (Finset.mem_filter.mp hj2).2])
        have hlt2 : jmax < j2 := by
          by_contra hnot
          have := hidx_mono (le_of_not_gt hnot)
          rw [hjmax_idx, hj2_idx] at this
          exact not_le_of_gt Fin.castSucc_lt_succ this
        have := j2.isLt
        omega
      let i0 : Fin n := ⟨jmax.val, hjmax_lt⟩
      have hi0_cast : i0.castSucc = jmax := Fin.ext rfl
      have hi0_jump : idx i0.castSucc < idx i0.succ := by
        rw [hi0_cast]
        by_contra hnot
        have hle := hidx_mono (le_of_lt (Fin.castSucc_lt_succ (i := i0)))
        rw [hi0_cast] at hle
        have heq : idx i0.succ = idx jmax := le_antisymm (le_of_not_gt hnot) hle
        have hmem : i0.succ ∈ fib a.castSucc :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hidx_eq, heq, hjmax_idx]⟩
        have hle_max := Finset.le_max' (fib a.castSucc) i0.succ hmem
        change jmax.val + 1 ≤ jmax.val at hle_max
        omega
      refine ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0_jump⟩, ?_⟩
      apply Fin.ext; dsimp only; rw [hi0_cast, hjmax_idx]; rfl
    · intro i hi
      have hlt := (Finset.mem_filter.mp hi).2
      have hklt : (idx i.castSucc).val < k := by have := (idx i.succ).isLt; omega
      have hcond : (idx i.castSucc).val < k ∧ idx i.castSucc < idx i.succ := ⟨hklt, hlt⟩
      dsimp only [q]
      split_ifs
      rfl
  have hstay_card : ∀ a : Fin (k + 1),
      (Jstay.filter (fun i => idx i.castSucc = a)).card = (fib a).card - 1 := by
    intro a
    have hne : (fib a).Nonempty := Finset.card_pos.mp (hfib_pos a)
    let jmax := (fib a).max' hne
    have hbij : (Jstay.filter (fun i => idx i.castSucc = a)).card = ((fib a).erase jmax).card := by
      refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
      · intro i hi
        have hstay : idx i.castSucc = idx i.succ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have ha : idx i.castSucc = a := (Finset.mem_filter.mp hi).2
        have hmem1 : i.castSucc ∈ fib a :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hidx_eq, ha]⟩
        have hmem2 : i.succ ∈ fib a :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hidx_eq, ← hstay, ha]⟩
        have hle2 : i.succ ≤ jmax := Finset.le_max' (fib a) i.succ hmem2
        have hne_max : i.castSucc ≠ jmax := by
          intro heq
          have : i.succ ≤ i.castSucc := heq ▸ hle2
          exact not_le_of_gt Fin.castSucc_lt_succ this
        exact Finset.mem_erase.mpr ⟨hne_max, hmem1⟩
      · intro i1 _ i2 _ heq; exact Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) heq)
      · intro j hj
        have hne_max : j ≠ jmax := (Finset.mem_erase.mp hj).1
        have hjmem : j ∈ fib a := (Finset.mem_erase.mp hj).2
        have hjle : j ≤ jmax := Finset.le_max' (fib a) j hjmem
        have hjlt : j < jmax := lt_of_le_of_ne hjle hne_max
        have hjlt_n : j.val < n := by have := jmax.isLt; omega
        let i0 : Fin n := ⟨j.val, hjlt_n⟩
        have hi0_cast : i0.castSucc = j := Fin.ext rfl
        have hi0_le_max : i0.succ ≤ jmax := hjlt
        have hj_idx : idx j = a := hc_strict.injective (by rw [← hidx_eq j, (Finset.mem_filter.mp hjmem).2])
        have hmax_idx : idx jmax = a :=
          hc_strict.injective (by rw [← hidx_eq jmax, (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2])
        have h1 : a ≤ idx i0.succ := by
          rw [← hj_idx, ← hi0_cast]; exact hidx_mono (le_of_lt Fin.castSucc_lt_succ)
        have h2 : idx i0.succ ≤ a := by rw [← hmax_idx]; exact hidx_mono hi0_le_max
        have hsucc_idx : idx i0.succ = a := le_antisymm h2 h1
        refine ⟨i0, ?_, hi0_cast⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, by rw [hi0_cast, hj_idx, hsucc_idx]⟩, by rw [hi0_cast, hj_idx]⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.max'_mem _ hne)]
  have hprod_stay : (∏ i ∈ Jstay, (X + C (q i))) =
      ∏ a : Fin (k + 1), (X + C (c a)) ^ ((fib a).card - 1) := by
    have hdisj : ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
        (fun a => Jstay.filter fun i => idx i.castSucc = a) := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]; intro i h1 h2
      exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hunion : Finset.univ.biUnion (fun a => Jstay.filter fun i => idx i.castSucc = a) = Jstay := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => ⟨idx i.castSucc, hi, rfl⟩⟩
    rw [← hunion, Finset.prod_biUnion hdisj]
    apply Finset.prod_congr rfl; intro a _
    have hterm : ∀ i ∈ Jstay.filter (fun i => idx i.castSucc = a),
        X + C (q i) = X + C (c a) := by
      intro i hi
      have hstay : idx i.castSucc = idx i.succ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have ha : idx i.castSucc = a := (Finset.mem_filter.mp hi).2
      have hnot : ¬ ((idx i.castSucc).val < k ∧ idx i.castSucc < idx i.succ) := fun h => ne_of_lt h.2 hstay
      dsimp only [q]
      simp only [hnot, ↓reduceDIte]
      rw [hidx_eq i.castSucc, ha]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hstay_card a]
  have hpoly_eq :
      (∑ i : Fin (n + 1), ∏ j ∈ Finset.univ.erase i, (X + C (p j))) =
        C ((n : ℝ) + 1) * ∏ i : Fin n, (X + C (q i)) := by
    have hRHS : C ((n : ℝ) + 1) * ∏ i : Fin n, (X + C (q i)) =
        (∏ a : Fin (k + 1), (X + C (c a)) ^ ((fib a).card - 1)) *
          (∑ b : Fin (k + 1), C (m b) * ∏ j ∈ Finset.univ.erase b, (X + C (c j))) := by
      rw [hJsplit, Finset.prod_union hJdisj, hprod_jump, hprod_stay, ← hm_sum, hH_eq]
      ring
    rw [hRHS, Finset.mul_sum]
    have hunion_fib : Finset.univ.biUnion fib = (Finset.univ : Finset (Fin (n + 1))) := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fib, Finset.mem_filter, iff_true]
      exact ⟨idx j, hidx_eq j⟩
    have hLHS_split : (∑ i : Fin (n + 1), ∏ j ∈ Finset.univ.erase i, (X + C (p j))) =
        ∑ b : Fin (k + 1), ∑ i ∈ fib b, ∏ j ∈ Finset.univ.erase i, (X + C (p j)) := by
      symm
      rw [← Finset.sum_biUnion hdisj_fib]
      congr 1
    rw [hLHS_split]
    apply Finset.sum_congr rfl; intro b _
    have hterm_eq : ∀ i ∈ fib b,
        (∏ j ∈ Finset.univ.erase i, (X + C (p j))) =
          (∏ a : Fin (k + 1), (X + C (c a)) ^ ((fib a).card - 1)) *
            ∏ j ∈ Finset.univ.erase b, (X + C (c j)) := by
      intro i hi
      have hdisj_er : ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint
          (fun a => (fib a).erase i) := by
        intro a _ a' _ haa
        exact (hdisj_fib (Finset.mem_univ a) (Finset.mem_univ a') haa).mono
          (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      have hunion_er : Finset.univ.biUnion (fun a => (fib a).erase i) = Finset.univ.erase i := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
          fib, Finset.mem_filter]
        constructor
        · rintro ⟨_, hne, _⟩; exact hne
        · intro hne; exact ⟨idx j, hne, hidx_eq j⟩
      rw [← hunion_er, Finset.prod_biUnion hdisj_er]
      have hfac : ∀ a : Fin (k + 1),
          (∏ j ∈ (fib a).erase i, (X + C (p j))) =
            (X + C (c a)) ^ ((fib a).card - 1) * if a = b then 1 else (X + C (c a)) := by
        intro a
        have hconst : ∀ j ∈ (fib a).erase i, X + C (p j) = X + C (c a) := fun j hj => by
          rw [(Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
        by_cases hab : a = b
        · subst hab; rw [Finset.card_erase_of_mem hi]; simp
        · have hnot : i ∉ fib a := fun hia =>
            hab (hc_strict.injective ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hi).2))
          rw [Finset.erase_eq_of_notMem hnot]
          simp only [hab, ↓reduceIte]
          rw [← pow_succ, Nat.sub_add_cancel (hfib_pos a)]
      rw [Finset.prod_congr rfl fun a _ => hfac a, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
      simp only [↓reduceIte, one_mul]
      apply Finset.prod_congr rfl; intro a ha
      have hne : a ≠ b := (Finset.mem_erase.mp ha).1
      simp only [hne, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    dsimp only [m]
    rw [← C_eq_natCast]
    ring
  refine ⟨q, hq_bnd, poly_eq_of_eval_eq _ _ fun z => ?_⟩
  rw [my_eval_sum, eval_mul, eval_C, eval_prod]
  have hevL : (∑ i : Fin (n + 1), (∏ j ∈ Finset.univ.erase i, (1 + C (p j) * (X - 1))).eval z) =
      ∑ i : Fin (n + 1), ∏ j ∈ Finset.univ.erase i, (1 + p j * (z - 1)) := by
    apply Finset.sum_congr rfl; intro i _
    rw [eval_prod]; apply Finset.prod_congr rfl; intro j _; simp
  have hevR : (∏ i : Fin n, (1 + C (q i) * (X - 1)).eval z) = ∏ i : Fin n, (1 + q i * (z - 1)) := by
    apply Finset.prod_congr rfl; intro i _; simp
  rw [hevL, hevR]
  by_cases hz : z = 1
  · subst hz; simp
  · let u : ℝ := z - 1
    have hu : u ≠ 0 := sub_ne_zero.mpr hz
    have hev := congrArg (fun P : ℝ[X] => P.eval (1 / u)) hpoly_eq
    have hL : (∑ i : Fin (n + 1), ∏ j ∈ Finset.univ.erase i, (1 + p j * u)) =
        u ^ n * (∑ i : Fin (n + 1), ∏ j ∈ Finset.univ.erase i, (X + C (p j))).eval (1 / u) := by
      rw [my_eval_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [eval_prod]
      have hu_pow : u ^ n = ∏ _j ∈ Finset.univ.erase i, u := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        have : n + 1 - 1 = n := by omega
        rw [this]
      rw [hu_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      simp only [eval_add, eval_X, eval_C]
      field_simp [hu]
    have hR : ((n : ℝ) + 1) * (∏ i : Fin n, (1 + q i * u)) =
        u ^ n * (C ((n : ℝ) + 1) * ∏ i : Fin n, (X + C (q i))).eval (1 / u) := by
      rw [eval_mul, eval_C, eval_prod]
      have hprod : u ^ n * ∏ i : Fin n, (X + C (q i)).eval (1 / u) = ∏ i : Fin n, (1 + q i * u) := by
        have hu_pow : u ^ n = ∏ _i : Fin n, u := by simp
        rw [hu_pow, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _
        simp only [eval_add, eval_X, eval_C]
        field_simp [hu]
      rw [← hprod]; ring
    change (∑ i : Fin (n + 1), ∏ j ∈ Finset.univ.erase i, (1 + p j * u)) =
      ((n : ℝ) + 1) * ∏ i : Fin n, (1 + q i * u)
    rw [hL, hR, hev]

private noncomputable def opL (s : ℕ) (P : ℝ[X]) : ℝ[X] :=
  C ((s : ℝ) + 1) * P + (1 - X) * P.derivative

private lemma opL_sum {α : Type*} (s : ℕ) (t : Finset α) (f : α → ℝ[X]) :
    opL s (∑ a ∈ t, f a) = ∑ a ∈ t, opL s (f a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [opL]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    dsimp only [opL]
    rw [derivative_add]
    ring

private lemma opL_C_mul (s : ℕ) (c : ℝ) (P : ℝ[X]) :
    opL s (C c * P) = C c * opL s P := by
  dsimp only [opL]
  rw [derivative_C_mul]
  ring

private lemma opL_X_pow (s k : ℕ) (hk : k ≤ s + 1) :
    opL s (X ^ k) = C (((s + 1 - k : ℕ) : ℝ)) * X ^ k + C (k : ℝ) * X ^ (k - 1) := by
  dsimp only [opL]
  rw [derivative_X_pow]
  rcases k with _ | k
  · simp
  · have hcast : (((s + 1 - (k + 1) : ℕ) : ℝ)) = (s : ℝ) + 1 - ((k : ℝ) + 1) := by
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [hcast]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_sub, map_add, map_one]
    ring

private lemma my_derivative_prod {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ[X]) :
    (∏ a ∈ s, f a).derivative = ∑ a ∈ s, (f a).derivative * ∏ b ∈ s.erase a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro b hb
    have hne : a ≠ b := fun h => ha (h ▸ hb)
    have hnot : a ∉ s.erase b := fun h => ha (Finset.mem_of_mem_erase h)
    have her : (insert a s).erase b = insert a (s.erase b) := Finset.erase_insert_of_ne hne
    rw [her, Finset.prod_insert hnot]
    ring

private lemma opL_prod_affine (n : ℕ) (p : Fin (n + 1) → ℝ) :
    opL n (∏ j : Fin (n + 1), (1 + C (p j) * (X - 1))) =
      ∑ i : Fin (n + 1), ∏ j ∈ Finset.univ.erase i, (1 + C (p j) * (X - 1)) := by
  dsimp only [opL]
  have hder : (∏ j : Fin (n + 1), (1 + C (p j) * (X - 1))).derivative =
      ∑ i : Fin (n + 1), C (p i) * ∏ j ∈ Finset.univ.erase i, (1 + C (p j) * (X - 1)) := by
    rw [my_derivative_prod]
    apply Finset.sum_congr rfl; intro i _
    have hd : (1 + C (p i) * (X - 1)).derivative = C (p i) := by
      rw [derivative_add, derivative_one, zero_add, derivative_C_mul, derivative_sub,
        derivative_X, derivative_one, sub_zero, mul_one]
    rw [hd]
  have h1 : C ((n : ℝ) + 1) * (∏ j : Fin (n + 1), (1 + C (p j) * (X - 1))) =
      ∑ i : Fin (n + 1), (1 + C (p i) * (X - 1)) *
        ∏ j ∈ Finset.univ.erase i, (1 + C (p j) * (X - 1)) := by
    have hterm : ∀ i : Fin (n + 1),
        (1 + C (p i) * (X - 1)) * ∏ j ∈ Finset.univ.erase i, (1 + C (p j) * (X - 1)) =
          ∏ j : Fin (n + 1), (1 + C (p j) * (X - 1)) := fun i =>
      Finset.mul_prod_erase Finset.univ (fun j => 1 + C (p j) * (X - 1)) (Finset.mem_univ i)
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← C_eq_natCast]; push_cast; ring
  rw [hder, h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  ring

private lemma powersetCard_poly_step (B S : Finset ℕ) (s : ℕ) (_hs : s < B.card) :
    C ((B.card - s : ℕ) : ℝ) * (∑ T ∈ B.powersetCard s, X ^ (S ∩ T).card) =
      opL s (∑ T ∈ B.powersetCard (s + 1), X ^ (S ∩ T).card) := by
  classical
  rw [opL_sum]
  have hterm : ∀ T ∈ B.powersetCard (s + 1),
      opL s (X ^ (S ∩ T).card) = ∑ x ∈ T, X ^ (S ∩ T.erase x).card := by
    intro T hT
    have hTcard : T.card = s + 1 := (Finset.mem_powersetCard.mp hT).2
    have hle : (S ∩ T).card ≤ s + 1 := by
      rw [← hTcard]; exact Finset.card_le_card Finset.inter_subset_right
    rw [opL_X_pow s (S ∩ T).card hle]
    let T1 := T.filter (fun x => x ∈ S)
    let T2 := T.filter (fun x => x ∉ S)
    have hTsplit : T = T1 ∪ T2 := by
      ext x; simp only [T1, T2, Finset.mem_union, Finset.mem_filter]; tauto
    have hTdisj : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hT1eq : T1 = S ∩ T := by
      ext x; simp only [T1, Finset.mem_filter, Finset.mem_inter]; exact and_comm
    have hT2card : T2.card = s + 1 - (S ∩ T).card := by
      have hc := Finset.card_union_of_disjoint hTdisj
      rw [← hTsplit, hTcard, hT1eq] at hc
      omega
    have hsum_split : (∑ x ∈ T1, (X : ℝ[X]) ^ (S ∩ T.erase x).card) +
        (∑ x ∈ T2, (X : ℝ[X]) ^ (S ∩ T.erase x).card) =
        ∑ x ∈ T, (X : ℝ[X]) ^ (S ∩ T.erase x).card := by
      rw [← Finset.sum_union hTdisj]
      congr 1
      exact hTsplit.symm
    rw [← hsum_split]
    have hs1 : (∑ x ∈ T1, X ^ (S ∩ T.erase x).card) = C ((S ∩ T).card : ℝ) * X ^ ((S ∩ T).card - 1) := by
      have ht : ∀ x ∈ T1, (S ∩ T.erase x).card = (S ∩ T).card - 1 := by
        intro x hx
        have hxe : S ∩ T.erase x = (S ∩ T).erase x := by
          ext y; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
        rw [hxe, Finset.card_erase_of_mem (hT1eq ▸ hx)]
      rw [Finset.sum_congr rfl fun x hx => by rw [ht x hx], Finset.sum_const, hT1eq, nsmul_eq_mul,
        ← C_eq_natCast]
    have hs2 : (∑ x ∈ T2, X ^ (S ∩ T.erase x).card) =
        C (((s + 1 - (S ∩ T).card : ℕ) : ℝ)) * X ^ (S ∩ T).card := by
      have ht : ∀ x ∈ T2, S ∩ T.erase x = S ∩ T := by
        intro x hx
        have hxnot : x ∉ S := (Finset.mem_filter.mp hx).2
        ext y; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨hyS, _, hyT⟩ => ⟨hyS, hyT⟩, fun ⟨hyS, hyT⟩ => ⟨hyS, fun h => hxnot (h ▸ hyS), hyT⟩⟩
      rw [Finset.sum_congr rfl fun x hx => by rw [ht x hx], Finset.sum_const, hT2card, nsmul_eq_mul,
        ← C_eq_natCast]
    rw [hs1, hs2]; ring
  rw [Finset.sum_congr rfl hterm]
  have hbij : (∑ T ∈ B.powersetCard (s + 1), ∑ x ∈ T, (X : ℝ[X]) ^ (S ∩ T.erase x).card) =
      ∑ T' ∈ B.powersetCard s, ∑ _x ∈ B \ T', (X : ℝ[X]) ^ (S ∩ T').card := by
    rw [Finset.sum_sigma' (B.powersetCard (s + 1)) (fun T => T)
        (fun T x => (X : ℝ[X]) ^ (S ∩ T.erase x).card),
      Finset.sum_sigma' (B.powersetCard s) (fun T' => B \ T')
        (fun T' _ => (X : ℝ[X]) ^ (S ∩ T').card)]
    refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hT, hx⟩
      rcases Finset.mem_powersetCard.mp hT with ⟨hTB, hTcard⟩
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
      refine ⟨⟨Finset.Subset.trans (Finset.erase_subset _ _) hTB, ?_⟩, hTB hx, Finset.notMem_erase _ _⟩
      rw [Finset.card_erase_of_mem hx, hTcard]; omega
    · intro p1 hp1 p2 hp2 heq
      have hx1 : p1.2 ∈ p1.1 := (Finset.mem_sigma.mp hp1).2
      have hx2 : p2.2 ∈ p2.1 := (Finset.mem_sigma.mp hp2).2
      have h2 : p1.2 = p2.2 := by simpa using congrArg Sigma.snd heq
      have h1 : p1.1.erase p1.2 = p2.1.erase p2.2 := by simpa using congrArg Sigma.fst heq
      have hset : p1.1 = p2.1 := by
        rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, h1, h2]
      exact Sigma.ext hset (by rw [h2])
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hT', hx⟩
      rcases Finset.mem_powersetCard.mp hT' with ⟨hT'B, hT'card⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxnot⟩
      refine ⟨⟨insert q.2 q.1, q.2⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_powersetCard]
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hxB, hT'B⟩, ?_⟩, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem hxnot, hT'card]
      · exact Sigma.ext (Finset.erase_insert hxnot) HEq.rfl
    · intro p _; rfl
  rw [hbij, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro T' hT'
  rcases Finset.mem_powersetCard.mp hT' with ⟨hT'B, hT'card⟩
  rw [Finset.sum_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hT'B, hT'card, nsmul_eq_mul,
    ← C_eq_natCast]

private lemma powersetCard_card_step (B : Finset ℕ) (s : ℕ) (hs : s < B.card) :
    ((B.card - s : ℕ) : ℝ) * ((B.powersetCard s).card : ℝ) =
      ((s : ℝ) + 1) * ((B.powersetCard (s + 1)).card : ℝ) := by
  have h := congrArg (fun P : ℝ[X] => P.eval 1) (powersetCard_poly_step B ∅ s hs)
  simp only [opL, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, sub_self, zero_mul, add_zero, my_eval_sum, eval_pow, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

private lemma descent_poly (B : Finset ℕ) (P : ℕ → ℝ[X]) (m : ℕ) (_hm : m ≤ B.card)
    (hstep : ∀ s < B.card, C ((B.card - s : ℕ) : ℝ) * P s = opL s (P (s + 1)))
    (p_top : Fin B.card → ℝ) (hmono_top : Monotone p_top)
    (hbnd_top : ∀ i, 0 ≤ p_top i ∧ p_top i ≤ 1)
    (hzero_top : ∀ i : Fin B.card, i.val < B.card - m → p_top i = 0)
    (hbase : P B.card = C ((B.powersetCard B.card).card : ℝ) *
      ∏ i : Fin B.card, (1 + C (p_top i) * (X - 1))) :
    ∀ k : ℕ, k ≤ B.card →
      let s := B.card - k
      ∃ p : Fin s → ℝ, Monotone p ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
        (∀ i : Fin s, i.val < s - m → p i = 0) ∧
        P s = C ((B.powersetCard s).card : ℝ) * ∏ i : Fin s, (1 + C (p i) * (X - 1)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    exact ⟨p_top, hmono_top, hbnd_top, hzero_top, hbase⟩
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨p, hmono, hbnd, hzero, hP⟩
    let s := B.card - (k + 1)
    have hs_lt : s < B.card := by omega
    have hs_eq : B.card - k = s + 1 := by omega
    let p' : Fin (s + 1) → ℝ := fun i => p ⟨i.val, by omega⟩
    have hmono' : Monotone p' := fun i j hij => hmono hij
    have hbnd' : ∀ i, 0 ≤ p' i ∧ p' i ≤ 1 := fun i => hbnd ⟨i.val, by omega⟩
    have hzero' : ∀ i : Fin (s + 1), i.val < s + 1 - m → p' i = 0 := fun i hi =>
      hzero ⟨i.val, by omega⟩ (by dsimp only; omega)
    have hP' : P (s + 1) = C ((B.powersetCard (s + 1)).card : ℝ) *
        ∏ i : Fin (s + 1), (1 + C (p' i) * (X - 1)) := by
      have heq_prod : (∏ i : Fin (B.card - k), (1 + C (p i) * (X - 1))) =
          ∏ i : Fin (s + 1), (1 + C (p' i) * (X - 1)) := by
        refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin (s + 1) => x.val) h)
        · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [heq_prod] at hP
      rw [hs_eq] at hP
      exact hP
    rcases erase_poly s p' hmono' with ⟨q, hq_bnd, hq_eq⟩
    have hq_mono : Monotone q := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hle : i.succ ≤ j.castSucc := hlt
        exact le_trans (hq_bnd i).2 (le_trans (hmono' hle) (hq_bnd j).1)
    have hq_01 : ∀ i : Fin s, 0 ≤ q i ∧ q i ≤ 1 := fun i =>
      ⟨le_trans (hbnd' i.castSucc).1 (hq_bnd i).1, le_trans (hq_bnd i).2 (hbnd' i.succ).2⟩
    have hq_zero : ∀ i : Fin s, i.val < s - m → q i = 0 := by
      intro i hi
      have hlo : 0 ≤ q i := (hq_01 i).1
      have hhi : q i ≤ p' i.succ := (hq_bnd i).2
      have hp0 : p' i.succ = 0 := hzero' i.succ (by change i.val + 1 < s + 1 - m; omega)
      linarith
    have hPs : P s = C ((B.powersetCard s).card : ℝ) * ∏ i : Fin s, (1 + C (q i) * (X - 1)) := by
      have hs1 := hstep s hs_lt
      rw [hP', opL_C_mul, opL_prod_affine, hq_eq] at hs1
      have hcard := powersetCard_card_step B s hs_lt
      have hmul : C ((B.card - s : ℕ) : ℝ) * P s =
          C ((B.card - s : ℕ) : ℝ) *
            (C ((B.powersetCard s).card : ℝ) * ∏ i : Fin s, (1 + C (q i) * (X - 1))) := by
        rw [hs1, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
        congr 2
        linarith
      have hne : C ((B.card - s : ℕ) : ℝ) ≠ 0 := by
        intro hc
        have h0 : ((B.card - s : ℕ) : ℝ) = 0 := by simpa using congrArg (fun P => P.coeff 0) hc
        have hpos : (0 : ℝ) < ((B.card - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith
      exact mul_left_cancel₀ hne hmul
    exact ⟨q, hq_mono, hq_01, hq_zero, hPs⟩

private lemma trim_zeros (n d : ℕ) (hd : d ≤ n) (p : Fin n → ℝ)
    (hzero : ∀ i : Fin n, i.val < n - d → p i = 0) :
    (∏ i : Fin n, (1 + C (p i) * (X - 1))) =
      ∏ i : Fin d, (1 + C (p ⟨n - d + i.val, by omega⟩) * (X - 1)) := by
  let L := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < n - d)
  let R := (Finset.univ : Finset (Fin n)).filter (fun i => n - d ≤ i.val)
  have hsplit : (Finset.univ : Finset (Fin n)) = L ∪ R := by
    ext i; simp only [L, R, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hL : (∏ i ∈ L, (1 + C (p i) * (X - 1))) = 1 := by
    apply Finset.prod_eq_one; intro i hi
    rw [hzero i (Finset.mem_filter.mp hi).2]; simp
  rw [hL, one_mul]
  refine Finset.prod_bij (fun i hi => ⟨i.val - (n - d), by
      have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb heq
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    have hv := congrArg Fin.val heq
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨n - d + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
    exact Fin.ext (by dsimp only; omega)
  · intro i hi
    have h1 := (Finset.mem_filter.mp hi).2
    have heq : i = ⟨n - d + (i.val - (n - d)), by omega⟩ := Fin.ext (by dsimp only; omega)
    conv_lhs => rw [heq]

theorem Conjectures.Goldbach.Hpz78mFactor : (by
  classical
  exact
    ∀ (A B : Finset ℕ) (r s : ℕ), r ≤ A.card → s ≤ B.card →
      let U := A.powersetCard r ×ˢ B.powersetCard s
      let d := min (min r s) (A ∩ B).card
      ∃ p : Fin d → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
        ∀ z : ℝ, (∑ t ∈ U, z^((t.1 ∩ t.2).card)) =
          (U.card:ℝ) * ∏ i, (1 + p i*(z-1))) := by
  classical
  intro A B r s hr hs U d
  let m0 := (A ∩ B).card
  have hm0A : m0 ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hm0B : m0 ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  -- Phase 1: fix B, descend on r from A.card to r
  let P1 : ℕ → ℝ[X] := fun k => ∑ S ∈ A.powersetCard k, X ^ (B ∩ S).card
  have hstep1 : ∀ k < A.card, C ((A.card - k : ℕ) : ℝ) * P1 k = opL k (P1 (k + 1)) :=
    fun k hk => powersetCard_poly_step A B k hk
  let pA_top : Fin A.card → ℝ := fun i => if i.val < A.card - m0 then 0 else 1
  have hpA_mono : Monotone pA_top := by
    intro i j hij; dsimp only [pA_top]; split_ifs <;> linarith [show i.val ≤ j.val from hij]
  have hpA_bnd : ∀ i, 0 ≤ pA_top i ∧ pA_top i ≤ 1 := by
    intro i; dsimp only [pA_top]; split_ifs <;> norm_num
  have hpA_zero : ∀ i : Fin A.card, i.val < A.card - m0 → pA_top i = 0 := by
    intro i hi; dsimp only [pA_top]; simp [hi]
  have hbase1 : P1 A.card = C ((A.powersetCard A.card).card : ℝ) *
      ∏ i : Fin A.card, (1 + C (pA_top i) * (X - 1)) := by
    have hpc : A.powersetCard A.card = {A} := Finset.powersetCard_self A
    dsimp only [P1]
    rw [hpc, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, map_one, one_mul]
    rw [trim_zeros A.card m0 hm0A pA_top hpA_zero]
    have hterm : ∀ i : Fin m0, 1 + C (pA_top ⟨A.card - m0 + i.val, by omega⟩) * (X - 1) = X := by
      intro i
      have hnot : ¬ (A.card - m0 + i.val < A.card - m0) := by omega
      dsimp only [pA_top]
      simp only [hnot, ↓reduceIte, map_one, one_mul]
      ring
    rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_const, Finset.card_fin]
    have hinter : (B ∩ A).card = m0 := by rw [Finset.inter_comm]
    rw [hinter]
  have hdesc1 := descent_poly A P1 m0 hm0A hstep1 pA_top hpA_mono hpA_bnd hpA_zero hbase1
    (A.card - r) (Nat.sub_le _ _)
  have hAr : A.card - (A.card - r) = r := by omega
  rcases hdesc1 with ⟨pr, hpr_mono, hpr_bnd, hpr_zero, hPr⟩
  let m1 := min r m0
  have hm1r : m1 ≤ r := min_le_left _ _
  have hm1B : m1 ≤ B.card := le_trans (min_le_right _ _) hm0B
  let pr' : Fin r → ℝ := fun i => pr ⟨i.val, by omega⟩
  have hPr' : P1 r = C ((A.powersetCard r).card : ℝ) * ∏ i : Fin m1,
      (1 + C (pr' ⟨r - m1 + i.val, by omega⟩) * (X - 1)) := by
    have hprod_eq : (∏ i : Fin (A.card - (A.card - r)), (1 + C (pr i) * (X - 1))) =
        ∏ i : Fin r, (1 + C (pr' i) * (X - 1)) := by
      refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin r => x.val) h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hprod_eq] at hPr
    rw [hAr] at hPr
    rw [hPr]
    congr 1
    exact trim_zeros r m1 hm1r pr' (fun i hi => hpr_zero ⟨i.val, by omega⟩ (by dsimp only; omega))
  -- Phase 2: fix r, descend on s from B.card to s
  let P2 : ℕ → ℝ[X] := fun k =>
    ∑ S ∈ A.powersetCard r, ∑ T ∈ B.powersetCard k, X ^ (S ∩ T).card
  have hstep2 : ∀ k < B.card, C ((B.card - k : ℕ) : ℝ) * P2 k = opL k (P2 (k + 1)) := by
    intro k hk
    dsimp only [P2]
    rw [Finset.mul_sum, opL_sum]
    exact Finset.sum_congr rfl fun S _ => powersetCard_poly_step B S k hk
  let pB_top : Fin B.card → ℝ := fun i =>
    if h : i.val < B.card - m1 then 0 else pr' ⟨r - m1 + (i.val - (B.card - m1)), by omega⟩
  have hpB_mono : Monotone pB_top := by
    intro i j hij
    dsimp only [pB_top]
    split_ifs with hi hj hj
    · exact le_rfl
    · exact (hpr_bnd _).1
    · have : i.val ≤ j.val := hij; omega
    · apply hpr_mono
      change r - m1 + (i.val - (B.card - m1)) ≤ r - m1 + (j.val - (B.card - m1))
      have : i.val ≤ j.val := hij; omega
  have hpB_bnd : ∀ i, 0 ≤ pB_top i ∧ pB_top i ≤ 1 := by
    intro i; dsimp only [pB_top]
    split_ifs
    · norm_num
    · exact hpr_bnd _
  have hpB_zero : ∀ i : Fin B.card, i.val < B.card - m1 → pB_top i = 0 := by
    intro i hi; dsimp only [pB_top]; simp [hi]
  have hP2_top : P2 B.card = C ((B.powersetCard B.card).card : ℝ) *
      (C ((A.powersetCard r).card : ℝ) * ∏ i : Fin B.card, (1 + C (pB_top i) * (X - 1))) := by
    have hpc : B.powersetCard B.card = {B} := Finset.powersetCard_self B
    dsimp only [P2]
    rw [hpc, Finset.card_singleton, Nat.cast_one, map_one, one_mul]
    have hsum_eq : (∑ S ∈ A.powersetCard r, ∑ T ∈ ({B} : Finset (Finset ℕ)), X ^ (S ∩ T).card) = P1 r := by
      dsimp only [P1]
      apply Finset.sum_congr rfl; intro S _
      rw [Finset.sum_singleton, Finset.inter_comm]
    rw [hsum_eq, hPr', trim_zeros B.card m1 hm1B pB_top hpB_zero]
    congr 1
    apply Finset.prod_congr rfl; intro i _
    have hnot : ¬ (B.card - m1 + i.val < B.card - m1) := by omega
    dsimp only [pB_top]
    simp only [hnot, ↓reduceDIte]
    have hsub : B.card - m1 + i.val - (B.card - m1) = i.val := by omega
    simp only [hsub]
  -- Normalize P2 by 1 / |A.powersetCard r| (nonzero since r ≤ A.card)
  have hArcard_pos : 0 < (A.powersetCard r).card := by
    rw [Finset.card_powersetCard]; exact Nat.choose_pos hr
  have hAr_ne : ((A.powersetCard r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hArcard_pos)
  let cA : ℝ := ((A.powersetCard r).card : ℝ)
  let P2n : ℕ → ℝ[X] := fun k => C cA⁻¹ * P2 k
  have hstep2n : ∀ k < B.card, C ((B.card - k : ℕ) : ℝ) * P2n k = opL k (P2n (k + 1)) := by
    intro k hk
    dsimp only [P2n]
    rw [opL_C_mul, ← hstep2 k hk]
    ring
  have hbase2n : P2n B.card = C ((B.powersetCard B.card).card : ℝ) *
      ∏ i : Fin B.card, (1 + C (pB_top i) * (X - 1)) := by
    dsimp only [P2n]
    rw [hP2_top]
    have hinv : C cA⁻¹ * C cA = 1 := by rw [← map_mul, inv_mul_cancel₀ hAr_ne, map_one]
    calc
      C cA⁻¹ * (C ((B.powersetCard B.card).card : ℝ) *
          (C cA * ∏ i : Fin B.card, (1 + C (pB_top i) * (X - 1))))
        = (C cA⁻¹ * C cA) * (C ((B.powersetCard B.card).card : ℝ) *
            ∏ i : Fin B.card, (1 + C (pB_top i) * (X - 1))) := by ring
      _ = C ((B.powersetCard B.card).card : ℝ) *
            ∏ i : Fin B.card, (1 + C (pB_top i) * (X - 1)) := by rw [hinv, one_mul]
  have hdesc2 := descent_poly B P2n m1 hm1B hstep2n pB_top hpB_mono hpB_bnd hpB_zero hbase2n
    (B.card - s) (Nat.sub_le _ _)
  have hBs : B.card - (B.card - s) = s := by omega
  rcases hdesc2 with ⟨ps, _, hps_bnd, hps_zero, hPsn⟩
  let ps' : Fin s → ℝ := fun i => ps ⟨i.val, by omega⟩
  have hd_eq : d = min s m1 := by dsimp only [d, m1, m0]; omega
  have hds : d ≤ s := by rw [hd_eq]; exact min_le_left _ _
  let p_fin : Fin d → ℝ := fun i => ps' ⟨s - d + i.val, by omega⟩
  refine ⟨p_fin, fun i => hps_bnd _, fun z => ?_⟩
  have hP2_eq : P2 s = C (U.card : ℝ) * ∏ i : Fin d, (1 + C (p_fin i) * (X - 1)) := by
    have hprod_eq : (∏ i : Fin (B.card - (B.card - s)), (1 + C (ps i) * (X - 1))) =
        ∏ i : Fin s, (1 + C (ps' i) * (X - 1)) := by
      refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin s => x.val) h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hprod_eq] at hPsn
    rw [hBs] at hPsn
    have hmulA : P2 s = C cA * P2n s := by
      dsimp only [P2n]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hAr_ne, map_one, one_mul]
    rw [hmulA, hPsn, trim_zeros s d hds ps' (fun i hi => hps_zero ⟨i.val, by omega⟩ (by dsimp only; omega))]
    have hUcard : (U.card : ℝ) = cA * ((B.powersetCard s).card : ℝ) := by
      dsimp only [U, cA]; rw [Finset.card_product]; push_cast; rfl
    rw [hUcard, map_mul]
    ring
  have hev := congrArg (fun P : ℝ[X] => P.eval z) hP2_eq
  have hLHS : (P2 s).eval z = ∑ t ∈ U, z ^ (t.1 ∩ t.2).card := by
    dsimp only [P2, U]
    rw [Finset.sum_product, my_eval_sum]
    apply Finset.sum_congr rfl; intro S _
    rw [my_eval_sum]
    apply Finset.sum_congr rfl; intro T _
    simp
  have hRHS : (C (U.card : ℝ) * ∏ i : Fin d, (1 + C (p_fin i) * (X - 1))).eval z =
      (U.card : ℝ) * ∏ i : Fin d, (1 + p_fin i * (z - 1)) := by
    rw [eval_mul, eval_C, eval_prod]
    congr 1; apply Finset.prod_congr rfl; intro i _; simp
  rw [← hLHS, ← hRHS]
  exact hev
