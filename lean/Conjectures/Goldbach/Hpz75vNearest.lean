import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace Hpz75vNearestAux

private def rZ (k : ℕ) (x : ZMod (3 * k + 2)) : ℕ := min x.val (-x).val

private def RZ (k : ℕ) (x : ZMod (3 * k + 2) × ZMod (3 * k + 2)) : ℕ :=
  max (max (rZ k x.1) (rZ k x.2)) (rZ k (x.1 + x.2))

private def HZ (k : ℕ) (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2)) :=
  Finset.univ.filter fun x => RZ k (x - z) ≤ k

private def DZ (k : ℕ) (A B : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2))) : ℕ :=
  (A.filter fun i => i ∉ B).card + (B.filter fun i => i ∉ A).card

private def fZ (k : ℕ) (a : ZMod (3 * k + 2)) : ℕ :=
  if rZ k a ≤ k then 2 * k + 1 - rZ k a else 0

private lemma val_neg_eq {n : ℕ} [NeZero n] (x : ZMod n) :
    (-x).val = if x.val = 0 then 0 else n - x.val := by
  have hxlt : x.val < n := x.val_lt
  have hnxlt : (-x).val < n := (-x).val_lt
  have hsum : (x.val + (-x).val) % n = 0 := by
    rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum
  rcases q with _ | _ | q
  · split_ifs <;> omega
  · split_ifs <;> omega
  · exfalso
    have h2n : 2 * n ≤ n * (q + 1 + 1) := by
      calc 2 * n = n * 2 := by ring
        _ ≤ n * (q + 1 + 1) := Nat.mul_le_mul_left n (by omega)
    omega

private lemma rZ_neg (k : ℕ) (x : ZMod (3 * k + 2)) : rZ k (-x) = rZ k x := by
  simp only [rZ, neg_neg, min_comm]

private lemma rZ_natCast_of_lt (k a : ℕ) (ha : a < 3 * k + 2) :
    rZ k (a : ZMod (3 * k + 2)) = min a (3 * k + 2 - a) := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  have hval : ((a : ZMod (3 * k + 2))).val = a := ZMod.val_natCast_of_lt ha
  have hnval : (-((a : ZMod (3 * k + 2)))).val = if a = 0 then 0 else 3 * k + 2 - a := by
    rw [val_neg_eq, hval]
  dsimp only [rZ]
  rw [hval, hnval]
  split_ifs with h0
  · subst h0; simp
  · rfl

private lemma rZ_intCast_eq (k : ℕ) (i : ℤ) (hi : i.natAbs < 3 * k + 2) :
    rZ k (i : ZMod (3 * k + 2)) = min i.natAbs (3 * k + 2 - i.natAbs) := by
  by_cases h0 : 0 ≤ i
  · lift i to ℕ using h0
    simpa only [Int.natAbs_natCast, Int.cast_natCast] using rZ_natCast_of_lt k i hi
  · push Not at h0
    have h0' : 0 ≤ -i := by omega
    lift -i to ℕ using h0' with a ha
    have hi_eq : i = -(a : ℤ) := by omega
    subst hi_eq
    have habs : (-(a : ℤ)).natAbs = a := by simp
    rw [habs, Int.cast_neg, Int.cast_natCast, rZ_neg]
    exact rZ_natCast_of_lt k a (by simpa [habs] using hi)

private lemma rZ_intCast_le_iff (k : ℕ) (_hk : 0 < k) (i : ℤ)
    (hlo : -(2 * (k : ℤ) + 1) ≤ i) (hhi : i ≤ 2 * (k : ℤ) + 1) :
    rZ k (i : ZMod (3 * k + 2)) ≤ k ↔ -(k : ℤ) ≤ i ∧ i ≤ (k : ℤ) := by
  have habs : i.natAbs ≤ 2 * k + 1 := by omega
  rw [rZ_intCast_eq k i (by omega)]
  omega

private lemma exists_int_of_rZ_le (k : ℕ) (x : ZMod (3 * k + 2)) (hx : rZ k x ≤ k) :
    ∃ i : ℤ, -(k : ℤ) ≤ i ∧ i ≤ (k : ℤ) ∧ (i : ZMod (3 * k + 2)) = x ∧ rZ k x = i.natAbs := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  dsimp only [rZ] at hx ⊢
  by_cases h : x.val ≤ (-x).val
  · refine ⟨(x.val : ℤ), by omega, by omega, ?_, ?_⟩
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [min_eq_left h, Int.natAbs_natCast]
  · push Not at h
    refine ⟨-((-x).val : ℤ), by omega, by omega, ?_, ?_⟩
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_neg]
    · rw [min_eq_right (le_of_lt h), Int.natAbs_neg, Int.natAbs_natCast]

private lemma intCast_inj_small (k : ℕ) (i j : ℤ)
    (hi : -(k : ℤ) ≤ i ∧ i ≤ (k : ℤ)) (hj : -(k : ℤ) ≤ j ∧ j ≤ (k : ℤ))
    (heq : (i : ZMod (3 * k + 2)) = (j : ZMod (3 * k + 2))) : i = j := by
  have hsub : ((i - j : ℤ) : ZMod (3 * k + 2)) = 0 := by
    rw [Int.cast_sub, heq, sub_self]
  have habs : (i - j).natAbs < 3 * k + 2 := by omega
  have hr0 : rZ k ((i - j : ℤ) : ZMod (3 * k + 2)) = 0 := by
    rw [hsub]; simp [rZ]
  rw [rZ_intCast_eq k (i - j) habs] at hr0
  omega

private lemma RZ_neg (k : ℕ) (w : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    RZ k (-w) = RZ k w := by
  rcases w with ⟨a, b⟩
  dsimp only [RZ]
  have h1 : (-a + -b) = -(a + b) := by ring
  change max (max (rZ k (-a)) (rZ k (-b))) (rZ k (-a + -b)) =
    max (max (rZ k a) (rZ k b)) (rZ k (a + b))
  rw [h1, rZ_neg, rZ_neg, rZ_neg]

private lemma RZ_swap (k : ℕ) (w : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    RZ k (w.2, w.1) = RZ k w := by
  rcases w with ⟨a, b⟩
  dsimp only [RZ]
  rw [max_comm (rZ k b) (rZ k a), add_comm b a]

private lemma RZ_shear (k : ℕ) (w : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    RZ k (w.1 + w.2, -w.2) = RZ k w := by
  rcases w with ⟨a, b⟩
  dsimp only [RZ]
  have h1 : (a + b) + (-b) = a := by ring
  rw [h1, rZ_neg]
  omega

private lemma DZ_equiv (k : ℕ)
    (e : (ZMod (3 * k + 2) × ZMod (3 * k + 2)) ≃ (ZMod (3 * k + 2) × ZMod (3 * k + 2)))
    (A B A' B' : Finset (ZMod (3 * k + 2) × ZMod (3 * k + 2)))
    (hA : ∀ w, e w ∈ A' ↔ w ∈ A) (hB : ∀ w, e w ∈ B' ↔ w ∈ B) :
    DZ k A' B' = DZ k A B := by
  dsimp only [DZ]
  have h1 : (A'.filter fun i => i ∉ B').card = (A.filter fun i => i ∉ B).card := by
    symm
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨(hA w).mpr hw.1, fun h => hw.2 ((hB w).mp h)⟩
    · intro w1 _ w2 _ h; exact e.injective h
    · intro u hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨(hA (e.symm u)).mp (by simpa using hu.1),
        fun h => hu.2 (by simpa using (hB (e.symm u)).mpr h)⟩
  have h2 : (B'.filter fun i => i ∉ A').card = (B.filter fun i => i ∉ A).card := by
    symm
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨(hB w).mpr hw.1, fun h => hw.2 ((hA w).mp h)⟩
    · intro w1 _ w2 _ h; exact e.injective h
    · intro u hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨(hB (e.symm u)).mp (by simpa using hu.1),
        fun h => hu.2 (by simpa using (hA (e.symm u)).mpr h)⟩
  rw [h1, h2]

private lemma DZ_translate (k : ℕ) (x y : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    DZ k (HZ k (x - y)) (HZ k 0) = DZ k (HZ k x) (HZ k y) := by
  refine DZ_equiv k (Equiv.subRight y) (HZ k x) (HZ k y) (HZ k (x - y)) (HZ k 0) ?_ ?_
  · intro w
    simp only [HZ, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
    have h : (w - y) - (x - y) = w - x := Prod.ext (by dsimp; ring) (by dsimp; ring)
    rw [h]
  · intro w
    simp only [HZ, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply, sub_zero]

private lemma DZ_neg_center (k : ℕ) (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    DZ k (HZ k (-z)) (HZ k 0) = DZ k (HZ k z) (HZ k 0) := by
  refine DZ_equiv k (Equiv.neg _) (HZ k z) (HZ k 0) (HZ k (-z)) (HZ k 0) ?_ ?_
  · intro w
    simp only [HZ, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.neg_apply]
    have h : -w - -z = -(w - z) := Prod.ext (by dsimp; ring) (by dsimp; ring)
    rw [h, RZ_neg]
  · intro w
    simp only [HZ, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.neg_apply, sub_zero, RZ_neg]

private lemma DZ_swap_center (k : ℕ) (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    DZ k (HZ k (z.2, z.1)) (HZ k 0) = DZ k (HZ k z) (HZ k 0) := by
  let e : (ZMod (3 * k + 2) × ZMod (3 * k + 2)) ≃ (ZMod (3 * k + 2) × ZMod (3 * k + 2)) :=
    { toFun := fun w => (w.2, w.1)
      invFun := fun w => (w.2, w.1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  refine DZ_equiv k e (HZ k z) (HZ k 0) (HZ k (z.2, z.1)) (HZ k 0) ?_ ?_
  · intro w
    simp only [HZ, Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk]
    have h : (w.2, w.1) - (z.2, z.1) = ((w - z).2, (w - z).1) := rfl
    rw [h, RZ_swap]
  · intro w
    simp only [HZ, Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk,
      sub_zero, RZ_swap]

private lemma DZ_shear_center (k : ℕ) (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    DZ k (HZ k (z.1 + z.2, -z.2)) (HZ k 0) = DZ k (HZ k z) (HZ k 0) := by
  let e : (ZMod (3 * k + 2) × ZMod (3 * k + 2)) ≃ (ZMod (3 * k + 2) × ZMod (3 * k + 2)) :=
    { toFun := fun w => (w.1 + w.2, -w.2)
      invFun := fun w => (w.1 + w.2, -w.2)
      left_inv := fun ⟨a, b⟩ => Prod.ext (by ring) (by ring)
      right_inv := fun ⟨a, b⟩ => Prod.ext (by ring) (by ring) }
  refine DZ_equiv k e (HZ k z) (HZ k 0) (HZ k (z.1 + z.2, -z.2)) (HZ k 0) ?_ ?_
  · intro w
    simp only [HZ, Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk]
    have h : (w.1 + w.2, -w.2) - (z.1 + z.2, -z.2) = ((w - z).1 + (w - z).2, -(w - z).2) :=
      Prod.ext (by simp only [Prod.fst_sub, Prod.snd_sub]; ring) (by simp only [Prod.snd_sub]; ring)
    rw [h, RZ_shear]
  · intro w
    simp only [HZ, Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk,
      sub_zero, RZ_shear]

private lemma DZ_unit_one_zero (k : ℕ) (hk : 0 < k) :
    DZ k (HZ k (1, 0)) (HZ k 0) = 4 * k + 2 := by
  have hsymm :
      ((HZ k (1, 0)).filter fun i => i ∉ HZ k 0).card =
      ((HZ k 0).filter fun i => i ∉ HZ k (1, 0)).card := by
    let e : (ZMod (3 * k + 2) × ZMod (3 * k + 2)) ≃ (ZMod (3 * k + 2) × ZMod (3 * k + 2)) :=
      { toFun := fun w => (1 - w.1, -w.2)
        invFun := fun w => (1 - w.1, -w.2)
        left_inv := fun ⟨a, b⟩ => Prod.ext (by ring) (by ring)
        right_inv := fun ⟨a, b⟩ => Prod.ext (by ring) (by ring) }
    symm
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, HZ, Finset.mem_univ, true_and, sub_zero, e,
        Equiv.coe_fn_mk] at hw ⊢
      have h1 : (1 - w.1, -w.2) - (1, 0) = -w :=
        Prod.ext (by simp only [Prod.fst_sub, Prod.fst_neg]; ring)
          (by simp only [Prod.snd_sub, Prod.snd_neg]; ring)
      have h2 : (1 - w.1, -w.2) = -(w - (1, 0)) :=
        Prod.ext (by simp only [Prod.fst_neg, Prod.fst_sub]; ring)
          (by simp only [Prod.snd_neg, Prod.snd_sub]; ring)
      rw [h1, RZ_neg, h2, RZ_neg]
      exact hw
    · intro w1 _ w2 _ h; exact e.injective h
    · intro u hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      simp only [Finset.mem_filter, HZ, Finset.mem_univ, true_and, sub_zero, e,
        Equiv.coe_fn_symm_mk] at hu ⊢
      have h1 : (1 - u.1, -u.2) = -(u - (1, 0)) :=
        Prod.ext (by simp only [Prod.fst_neg, Prod.fst_sub]; ring)
          (by simp only [Prod.snd_neg, Prod.snd_sub]; ring)
      have h2 : (1 - u.1, -u.2) - (1, 0) = -u :=
        Prod.ext (by simp only [Prod.fst_sub, Prod.fst_neg]; ring)
          (by simp only [Prod.snd_sub, Prod.snd_neg]; ring)
      rw [h2, RZ_neg, h1, RZ_neg]
      exact hu
  have hdiff : ((HZ k 0).filter fun i => i ∉ HZ k (1, 0)).card = 2 * k + 1 := by
    let gI : ℕ → ℤ := fun m => if m ≤ k then -(k : ℤ) else (m : ℤ) - 2 * (k : ℤ)
    let gJ : ℕ → ℤ := fun m => if m ≤ k then (m : ℤ) else (k : ℤ) - (m : ℤ)
    let g : ℕ → ZMod (3 * k + 2) × ZMod (3 * k + 2) := fun m =>
      ((gI m : ZMod (3 * k + 2)), (gJ m : ZMod (3 * k + 2)))
    symm
    have hcard : (Finset.range (2 * k + 1)).card = ((HZ k 0).filter fun i => i ∉ HZ k (1, 0)).card := by
      refine Finset.card_bij (fun m _ => g m) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_range] at hm
        simp only [Finset.mem_filter, HZ, Finset.mem_univ, true_and, sub_zero, RZ, max_le_iff,
          not_and_or, not_le]
        have hgI : -(k : ℤ) ≤ gI m ∧ gI m ≤ (k : ℤ) := by dsimp only [gI]; split_ifs <;> omega
        have hgJ : -(k : ℤ) ≤ gJ m ∧ gJ m ≤ (k : ℤ) := by dsimp only [gJ]; split_ifs <;> omega
        have hgS : -(k : ℤ) ≤ gI m + gJ m ∧ gI m + gJ m ≤ (k : ℤ) := by
          dsimp only [gI, gJ]; split_ifs <;> omega
        have hr1 : rZ k (gI m : ZMod (3 * k + 2)) ≤ k :=
          (rZ_intCast_le_iff k hk (gI m) (by omega) (by omega)).mpr hgI
        have hr2 : rZ k (gJ m : ZMod (3 * k + 2)) ≤ k :=
          (rZ_intCast_le_iff k hk (gJ m) (by omega) (by omega)).mpr hgJ
        have hr3 : rZ k ((gI m : ZMod (3 * k + 2)) + (gJ m : ZMod (3 * k + 2))) ≤ k := by
          rw [← Int.cast_add]
          exact (rZ_intCast_le_iff k hk (gI m + gJ m) (by omega) (by omega)).mpr hgS
        refine ⟨⟨⟨hr1, hr2⟩, hr3⟩, ?_⟩
        by_cases hmk : m ≤ k
        · left; left
          have h1 : (g m - (1, 0)).1 = ((gI m - 1 : ℤ) : ZMod (3 * k + 2)) := by
            simp only [g, Prod.fst_sub, Int.cast_sub, Int.cast_one]
          rw [h1]
          have hnot : ¬ (-(k : ℤ) ≤ gI m - 1 ∧ gI m - 1 ≤ (k : ℤ)) := by
            dsimp only [gI]; simp only [hmk, ↓reduceIte]; omega
          have hnot' : ¬ rZ k ((gI m - 1 : ℤ) : ZMod (3 * k + 2)) ≤ k :=
            mt (rZ_intCast_le_iff k hk (gI m - 1) (by omega) (by omega)).mp hnot
          omega
        · right
          have h1 : (g m - (1, 0)).1 + (g m - (1, 0)).2 =
              ((gI m + gJ m - 1 : ℤ) : ZMod (3 * k + 2)) := by
            simp only [g, Prod.fst_sub, Prod.snd_sub, sub_zero, Int.cast_sub, Int.cast_add,
              Int.cast_one]
            ring
          rw [h1]
          have hnot : ¬ (-(k : ℤ) ≤ gI m + gJ m - 1 ∧ gI m + gJ m - 1 ≤ (k : ℤ)) := by
            dsimp only [gI, gJ]; simp only [hmk, ↓reduceIte]; omega
          have hnot' : ¬ rZ k ((gI m + gJ m - 1 : ℤ) : ZMod (3 * k + 2)) ≤ k :=
            mt (rZ_intCast_le_iff k hk (gI m + gJ m - 1) (by omega) (by omega)).mp hnot
          omega
      · intro m1 hm1 m2 hm2 heq
        simp only [Finset.mem_range] at hm1 hm2
        have hI1 : -(k : ℤ) ≤ gI m1 ∧ gI m1 ≤ (k : ℤ) := by dsimp only [gI]; split_ifs <;> omega
        have hI2 : -(k : ℤ) ≤ gI m2 ∧ gI m2 ≤ (k : ℤ) := by dsimp only [gI]; split_ifs <;> omega
        have hJ1 : -(k : ℤ) ≤ gJ m1 ∧ gJ m1 ≤ (k : ℤ) := by dsimp only [gJ]; split_ifs <;> omega
        have hJ2 : -(k : ℤ) ≤ gJ m2 ∧ gJ m2 ≤ (k : ℤ) := by dsimp only [gJ]; split_ifs <;> omega
        have heqI : gI m1 = gI m2 :=
          intCast_inj_small k (gI m1) (gI m2) hI1 hI2 (congrArg Prod.fst heq)
        have heqJ : gJ m1 = gJ m2 :=
          intCast_inj_small k (gJ m1) (gJ m2) hJ1 hJ2 (congrArg Prod.snd heq)
        dsimp only [gI, gJ] at heqI heqJ
        split_ifs at heqI heqJ <;> omega
      · intro w hw
        rcases w with ⟨a, b⟩
        simp only [Finset.mem_filter, HZ, Finset.mem_univ, true_and, sub_zero, RZ, max_le_iff] at hw
        obtain ⟨⟨⟨hra, hrb⟩, hrab⟩, hnot⟩ := hw
        obtain ⟨i, hi1, hi2, rfl, _⟩ := exists_int_of_rZ_le k a hra
        obtain ⟨j, hj1, hj2, rfl, _⟩ := exists_int_of_rZ_le k b hrb
        have hij : -(k : ℤ) ≤ i + j ∧ i + j ≤ (k : ℤ) := by
          rw [← Int.cast_add] at hrab
          exact (rZ_intCast_le_iff k hk (i + j) (by omega) (by omega)).mp hrab
        have hfail : ¬ (-(k : ℤ) ≤ i - 1 ∧ i - 1 ≤ (k : ℤ)) ∨
            ¬ (-(k : ℤ) ≤ i + j - 1 ∧ i + j - 1 ≤ (k : ℤ)) := by
          by_contra hall
          push Not at hall
          apply hnot
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have h1 : (((i : ZMod (3 * k + 2)), (j : ZMod (3 * k + 2))) - (1, 0)).1 =
                ((i - 1 : ℤ) : ZMod (3 * k + 2)) := by
              simp only [Prod.fst_sub, Int.cast_sub, Int.cast_one]
            rw [h1]
            exact (rZ_intCast_le_iff k hk (i - 1) (by omega) (by omega)).mpr hall.1
          · simpa only [Prod.snd_sub, sub_zero] using hrb
          · have h1 : (((i : ZMod (3 * k + 2)), (j : ZMod (3 * k + 2))) - (1, 0)).1 +
                (((i : ZMod (3 * k + 2)), (j : ZMod (3 * k + 2))) - (1, 0)).2 =
                ((i + j - 1 : ℤ) : ZMod (3 * k + 2)) := by
              simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Int.cast_sub, Int.cast_add,
                Int.cast_one]
              ring
            rw [h1]
            exact (rZ_intCast_le_iff k hk (i + j - 1) (by omega) (by omega)).mpr hall.2
        by_cases hik : i = -(k : ℤ)
        · refine ⟨j.toNat, ?_, ?_⟩
          · simp only [Finset.mem_range]; omega
          · have hmk : j.toNat ≤ k := by omega
            have hj_eq : (j.toNat : ℤ) = j := by omega
            dsimp only [g, gI, gJ]
            simp only [hmk, ↓reduceIte, hik, hj_eq]
        · have hij_eq : i + j = -(k : ℤ) := by omega
          refine ⟨(i + 2 * (k : ℤ)).toNat, ?_, ?_⟩
          · simp only [Finset.mem_range]; omega
          · have hmk : ¬ (i + 2 * (k : ℤ)).toNat ≤ k := by omega
            have hm_eq : ((i + 2 * (k : ℤ)).toNat : ℤ) = i + 2 * (k : ℤ) := by omega
            dsimp only [g, gI, gJ]
            simp only [hmk, ↓reduceIte, hm_eq]
            refine Prod.ext ?_ ?_
            · exact congrArg (Int.cast : ℤ → ZMod (3 * k + 2)) (by omega)
            · exact congrArg (Int.cast : ℤ → ZMod (3 * k + 2)) (by omega)
    simpa only [Finset.card_range] using hcard
  dsimp only [DZ]
  rw [hsymm, hdiff]
  omega

private lemma DZ_of_R_le_one (k : ℕ) (hk : 0 < k)
    (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) (hz : z ≠ 0) (hR : RZ k z ≤ 1) :
    DZ k (HZ k z) (HZ k 0) = 4 * k + 2 := by
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  rcases z with ⟨a, b⟩
  dsimp only [RZ] at hR
  have hra : rZ k a ≤ 1 := by omega
  have hrb : rZ k b ≤ 1 := by omega
  have hrab : rZ k (a + b) ≤ 1 := by omega
  obtain ⟨i, hi1, hi2, rfl, _⟩ := exists_int_of_rZ_le k a (by omega)
  obtain ⟨j, hj1, hj2, rfl, _⟩ := exists_int_of_rZ_le k b (by omega)
  have hi_small : -(1 : ℤ) ≤ i ∧ i ≤ 1 := by
    rw [rZ_intCast_eq k i (by omega)] at hra; omega
  have hj_small : -(1 : ℤ) ≤ j ∧ j ≤ 1 := by
    rw [rZ_intCast_eq k j (by omega)] at hrb; omega
  have hij_small : -(1 : ℤ) ≤ i + j ∧ i + j ≤ 1 := by
    rw [← Int.cast_add, rZ_intCast_eq k (i + j) (by omega)] at hrab; omega
  have hnz : ¬ (i = 0 ∧ j = 0) := by
    rintro ⟨rfl, rfl⟩; exact hz (by simp)
  have hcases :
      (i = 1 ∧ j = 0) ∨ (i = -1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨
      (i = 0 ∧ j = -1) ∨ (i = 1 ∧ j = -1) ∨ (i = -1 ∧ j = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using DZ_unit_one_zero k hk
  · rw [← DZ_neg_center]
    have h : -(((-1 : ℤ) : ZMod (3 * k + 2)), ((0 : ℤ) : ZMod (3 * k + 2))) = (1, 0) := by
      simp
    rw [h]; exact DZ_unit_one_zero k hk
  · rw [← DZ_swap_center]
    simpa using DZ_unit_one_zero k hk
  · rw [← DZ_neg_center]
    have h : -(((0 : ℤ) : ZMod (3 * k + 2)), ((-1 : ℤ) : ZMod (3 * k + 2))) = (0, 1) := by
      ext <;> simp
    rw [h, ← DZ_swap_center]
    exact DZ_unit_one_zero k hk
  · rw [← DZ_shear_center]
    have h : (((1 : ℤ) : ZMod (3 * k + 2)) + ((-1 : ℤ) : ZMod (3 * k + 2)),
        -((-1 : ℤ) : ZMod (3 * k + 2))) = (0, 1) := by simp
    rw [h, ← DZ_swap_center]
    exact DZ_unit_one_zero k hk
  · rw [← DZ_neg_center, ← DZ_shear_center]
    have h : (-((-1 : ℤ) : ZMod (3 * k + 2)) + -((1 : ℤ) : ZMod (3 * k + 2)),
        -(-((1 : ℤ) : ZMod (3 * k + 2)))) = (0, 1) := by simp
    change DZ k (HZ k (-((-1 : ℤ) : ZMod (3 * k + 2)) + -((1 : ℤ) : ZMod (3 * k + 2)),
        -(-((1 : ℤ) : ZMod (3 * k + 2))))) (HZ k 0) = 4 * k + 2
    rw [h, ← DZ_swap_center]
    exact DZ_unit_one_zero k hk

private lemma fiber_card_zero (k : ℕ) (hk : 0 < k) (a : ZMod (3 * k + 2)) :
    ((Finset.univ : Finset (ZMod (3 * k + 2))).filter fun b => RZ k (a, b) ≤ k).card = fZ k a := by
  dsimp only [fZ]
  by_cases ha : rZ k a ≤ k
  · simp only [ha, ↓reduceIte]
    obtain ⟨i, hi1, hi2, rfl, hri⟩ := exists_int_of_rZ_le k a ha
    rw [hri]
    let lo : ℤ := max (-(k : ℤ)) (-(k : ℤ) - i)
    let hi : ℤ := min (k : ℤ) ((k : ℤ) - i)
    have hlen : hi - lo + 1 = (2 * k + 1 - i.natAbs : ℕ) := by dsimp only [lo, hi]; omega
    symm
    let phi : ℕ → ZMod (3 * k + 2) := fun m => (((lo + (m : ℤ)) : ℤ) : ZMod (3 * k + 2))
    have hcard : (Finset.range (2 * k + 1 - i.natAbs)).card =
        ((Finset.univ : Finset (ZMod (3 * k + 2))).filter fun b =>
          RZ k ((i : ZMod (3 * k + 2)), b) ≤ k).card := by
      refine Finset.card_bij (fun m _ => phi m) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_range] at hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, RZ, max_le_iff, phi]
        have hj : -(k : ℤ) ≤ lo + m ∧ lo + m ≤ (k : ℤ) := by dsimp only [lo, hi] at hlen ⊢; omega
        have hij : -(k : ℤ) ≤ i + (lo + m) ∧ i + (lo + m) ≤ (k : ℤ) := by
          dsimp only [lo, hi] at hlen ⊢; omega
        refine ⟨⟨ha, (rZ_intCast_le_iff k hk (lo + m) (by omega) (by omega)).mpr hj⟩, ?_⟩
        rw [← Int.cast_add]
        exact (rZ_intCast_le_iff k hk (i + (lo + m)) (by omega) (by omega)).mpr hij
      · intro m1 hm1 m2 hm2 heq
        simp only [Finset.mem_range] at hm1 hm2
        have h1 : -(k : ℤ) ≤ lo + m1 ∧ lo + m1 ≤ (k : ℤ) := by dsimp only [lo, hi] at hlen ⊢; omega
        have h2 : -(k : ℤ) ≤ lo + m2 ∧ lo + m2 ≤ (k : ℤ) := by dsimp only [lo, hi] at hlen ⊢; omega
        have heq' := intCast_inj_small k (lo + m1) (lo + m2) h1 h2 heq
        omega
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, RZ, max_le_iff] at hb
        obtain ⟨⟨_, hrb⟩, hrab⟩ := hb
        obtain ⟨j, hj1, hj2, rfl, _⟩ := exists_int_of_rZ_le k b hrb
        have hij : -(k : ℤ) ≤ i + j ∧ i + j ≤ (k : ℤ) := by
          rw [← Int.cast_add] at hrab
          exact (rZ_intCast_le_iff k hk (i + j) (by omega) (by omega)).mp hrab
        refine ⟨(j - lo).toNat, ?_, ?_⟩
        · simp only [Finset.mem_range]; dsimp only [lo, hi] at hlen ⊢; omega
        · dsimp only [phi]
          exact congrArg (Int.cast : ℤ → ZMod (3 * k + 2)) (by dsimp only [lo, hi] at hlen ⊢; omega)
    simpa only [Finset.card_range] using hcard
  · simp only [ha, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _
    simp only [RZ, max_le_iff]
    tauto

private lemma fiber_card_shift (k : ℕ) (hk : 0 < k)
    (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) (a : ZMod (3 * k + 2)) :
    ((Finset.univ : Finset (ZMod (3 * k + 2))).filter fun b => RZ k ((a, b) - z) ≤ k).card =
      fZ k (a - z.1) := by
  rw [← fiber_card_zero k hk (a - z.1)]
  refine Finset.card_bij (fun b _ => b - z.2) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb
  · intro b1 _ b2 _ h; exact sub_left_inj.mp h
  · intro b hb
    refine ⟨b + z.2, ?_, add_sub_cancel_right b z.2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have h : ((a, b + z.2) - z) = (a - z.1, b) := Prod.ext rfl (add_sub_cancel_right b z.2)
    rw [h]
    exact hb

private lemma card_prod_filter_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (α × β)).filter P).card =
      ∑ a : α, ((Finset.univ : Finset β).filter fun b => P (a, b)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.card_filter]

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then (1 : ℕ) else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _; split_ifs <;> omega
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

private lemma nat_dist_le_symm_diff {α : Type*} [DecidableEq α] (U V : Finset α) :
    Nat.dist U.card V.card ≤ (U.filter fun x => x ∉ V).card + (V.filter fun x => x ∉ U).card := by
  have hU : U.card = (U.filter fun x => x ∈ V).card + (U.filter fun x => x ∉ V).card :=
    (card_filter_add_not U (fun x => x ∈ V)).symm
  have hV : V.card = (V.filter fun x => x ∈ U).card + (V.filter fun x => x ∉ U).card :=
    (card_filter_add_not V (fun x => x ∈ U)).symm
  have hUV : (U.filter fun x => x ∈ V).card ≤ V.card :=
    Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
  have hVU : (V.filter fun x => x ∈ U).card ≤ U.card :=
    Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
  rw [Nat.dist]
  omega

private lemma sum_dist_fZ_le_DZ (k : ℕ) (hk : 0 < k)
    (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) :
    (∑ a : ZMod (3 * k + 2), Nat.dist (fZ k a) (fZ k (a - z.1))) ≤ DZ k (HZ k z) (HZ k 0) := by
  dsimp only [DZ]
  have h1 : ((HZ k z).filter fun w => w ∉ HZ k 0).card =
      ∑ a : ZMod (3 * k + 2),
        ((Finset.univ.filter fun b => RZ k ((a, b) - z) ≤ k).filter
          fun b => b ∉ Finset.univ.filter fun b => RZ k (a, b) ≤ k).card := by
    have heq : (HZ k z).filter (fun w => w ∉ HZ k 0) =
        Finset.univ.filter fun w => RZ k (w - z) ≤ k ∧ ¬ RZ k w ≤ k := by
      ext w; simp [HZ]
    rw [heq, card_prod_filter_eq_sum]
    refine Finset.sum_congr rfl (fun a _ => congrArg Finset.card ?_)
    ext b; simp
  have h2 : ((HZ k 0).filter fun w => w ∉ HZ k z).card =
      ∑ a : ZMod (3 * k + 2),
        ((Finset.univ.filter fun b => RZ k (a, b) ≤ k).filter
          fun b => b ∉ Finset.univ.filter fun b => RZ k ((a, b) - z) ≤ k).card := by
    have heq : (HZ k 0).filter (fun w => w ∉ HZ k z) =
        Finset.univ.filter fun w => RZ k w ≤ k ∧ ¬ RZ k (w - z) ≤ k := by
      ext w; simp [HZ]
    rw [heq, card_prod_filter_eq_sum]
    refine Finset.sum_congr rfl (fun a _ => congrArg Finset.card ?_)
    ext b; simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun a _ => ?_)
  have hdist := nat_dist_le_symm_diff
    (Finset.univ.filter fun b => RZ k ((a, b) - z) ≤ k)
    (Finset.univ.filter fun b => RZ k (a, b) ≤ k)
  rw [fiber_card_shift k hk z a, fiber_card_zero k hk a, Nat.dist_comm] at hdist
  exact hdist

private lemma fZ_eq_levels (k : ℕ) (a : ZMod (3 * k + 2)) :
    fZ k a = (k + 1) * (if rZ k a ≤ k then 1 else 0) +
      ∑ j ∈ Finset.range k, (if rZ k a ≤ j then 1 else 0) := by
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range n, (if rZ k a ≤ j then (1 : ℕ) else 0)) =
      n - rZ k a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      split_ifs <;> omega
  rw [hsum k]
  dsimp only [fZ]
  split_ifs <;> omega

private lemma dist_fZ_eq_levels (k : ℕ) (a b : ZMod (3 * k + 2)) :
    Nat.dist (fZ k a) (fZ k b) =
      (k + 1) * Nat.dist (if rZ k a ≤ k then 1 else 0) (if rZ k b ≤ k then 1 else 0) +
      ∑ j ∈ Finset.range k,
        Nat.dist (if rZ k a ≤ j then 1 else 0) (if rZ k b ≤ j then 1 else 0) := by
  have hmono : ∀ x y : ZMod (3 * k + 2), rZ k x ≤ rZ k y →
      Nat.dist (fZ k x) (fZ k y) =
        (k + 1) * Nat.dist (if rZ k x ≤ k then 1 else 0) (if rZ k y ≤ k then 1 else 0) +
        ∑ j ∈ Finset.range k,
          Nat.dist (if rZ k x ≤ j then 1 else 0) (if rZ k y ≤ j then 1 else 0) := by
    intro x y hxy
    have hfx : fZ k y ≤ fZ k x := by dsimp only [fZ]; split_ifs <;> omega
    have hsub_ind : ∀ m : ℕ,
        Nat.dist (if rZ k x ≤ m then 1 else 0) (if rZ k y ≤ m then 1 else 0) =
        (if rZ k x ≤ m then 1 else 0) - (if rZ k y ≤ m then 1 else 0) := by
      intro m; rw [Nat.dist]; split_ifs <;> omega
    have h1 : (if rZ k y ≤ k then (1 : ℕ) else 0) ≤ (if rZ k x ≤ k then 1 else 0) := by
      split_ifs <;> omega
    have h2 : ∀ j ∈ Finset.range k,
        (if rZ k y ≤ j then (1 : ℕ) else 0) ≤ (if rZ k x ≤ j then 1 else 0) := by
      intro j _; split_ifs <;> omega
    have hsum_add :
        (∑ j ∈ Finset.range k, ((if rZ k x ≤ j then (1 : ℕ) else 0) -
          (if rZ k y ≤ j then 1 else 0))) +
        (∑ j ∈ Finset.range k, (if rZ k y ≤ j then 1 else 0)) =
        ∑ j ∈ Finset.range k, (if rZ k x ≤ j then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => Nat.sub_add_cancel (h2 j hj))
    have hterm_add :
        (k + 1) * ((if rZ k x ≤ k then 1 else 0) - (if rZ k y ≤ k then 1 else 0)) +
        (k + 1) * (if rZ k y ≤ k then 1 else 0) =
        (k + 1) * (if rZ k x ≤ k then 1 else 0) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel h1]
    have hfx_eq := fZ_eq_levels k x
    have hfy_eq := fZ_eq_levels k y
    rw [hsub_ind k]
    have hcongr : (∑ j ∈ Finset.range k,
        Nat.dist (if rZ k x ≤ j then 1 else 0) (if rZ k y ≤ j then 1 else 0)) =
        ∑ j ∈ Finset.range k,
          ((if rZ k x ≤ j then 1 else 0) - (if rZ k y ≤ j then 1 else 0)) :=
      Finset.sum_congr rfl (fun j _ => hsub_ind j)
    rw [hcongr, Nat.dist]
    omega
  by_cases h : rZ k a ≤ rZ k b
  · exact hmono a b h
  · rw [Nat.dist_comm (fZ k a) (fZ k b), Nat.dist_comm (if rZ k a ≤ k then 1 else 0)]
    have hcongr : (∑ j ∈ Finset.range k,
        Nat.dist (if rZ k a ≤ j then 1 else 0) (if rZ k b ≤ j then 1 else 0)) =
        ∑ j ∈ Finset.range k,
          Nat.dist (if rZ k b ≤ j then 1 else 0) (if rZ k a ≤ j then 1 else 0) :=
      Finset.sum_congr rfl (fun j _ => Nat.dist_comm _ _)
    rw [hcongr]
    exact hmono b a (by omega)

private lemma level_symm_diff_eq (k m : ℕ) (h : ZMod (3 * k + 2)) :
    (∑ a : ZMod (3 * k + 2),
      Nat.dist (if rZ k a ≤ m then 1 else 0) (if rZ k (a - h) ≤ m then 1 else 0)) =
    2 * ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
      fun a => rZ k a ≤ m ∧ ¬ rZ k (a - h) ≤ m).card := by
  let A : Finset (ZMod (3 * k + 2)) := Finset.univ.filter fun a => rZ k a ≤ m
  let B : Finset (ZMod (3 * k + 2)) := Finset.univ.filter fun a => rZ k (a - h) ≤ m
  have hcardAB : A.card = B.card := by
    refine Finset.card_bij (fun a _ => a + h) ?_ ?_ ?_
    · intro a ha
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right] at ha ⊢
      exact ha
    · intro a1 _ a2 _ heq; exact add_right_cancel heq
    · intro b hb
      refine ⟨b - h, ?_, sub_add_cancel b h⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb
  have hAB : (A.filter fun a => a ∉ B).card = (B.filter fun a => a ∉ A).card := by
    have h1 := card_filter_add_not A (fun a => a ∈ B)
    have h2 := card_filter_add_not B (fun a => a ∈ A)
    have h3 : (A.filter fun a => a ∈ B) = (B.filter fun a => a ∈ A) := by
      ext a; simp only [Finset.mem_filter, and_comm]
    rw [h3] at h1
    omega
  have hpw : ∀ a : ZMod (3 * k + 2),
      Nat.dist (if rZ k a ≤ m then 1 else 0) (if rZ k (a - h) ≤ m then 1 else 0) =
      (if a ∈ A ∧ a ∉ B then 1 else 0) + (if a ∈ B ∧ a ∉ A then 1 else 0) := by
    intro a
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Nat.dist]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun a _ => hpw a), Finset.sum_add_distrib]
  have hs1 : (∑ a : ZMod (3 * k + 2), (if a ∈ A ∧ a ∉ B then (1 : ℕ) else 0)) =
      (A.filter fun a => a ∉ B).card := by
    rw [← Finset.card_filter]
    congr 1; ext a; simp
  have hs2 : (∑ a : ZMod (3 * k + 2), (if a ∈ B ∧ a ∉ A then (1 : ℕ) else 0)) =
      (B.filter fun a => a ∉ A).card := by
    rw [← Finset.card_filter]
    congr 1; ext a; simp
  rw [hs1, hs2, ← hAB]
  have hfilt : (A.filter fun a => a ∉ B) =
      Finset.univ.filter fun a => rZ k a ≤ m ∧ ¬ rZ k (a - h) ≤ m := by
    ext a; simp [A, B]
  rw [hfilt]
  omega

private lemma level_diff_neg_h (k m : ℕ) (h : ZMod (3 * k + 2)) :
    ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
      fun a => rZ k a ≤ m ∧ ¬ rZ k (a - (-h)) ≤ m).card =
    ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
      fun a => rZ k a ≤ m ∧ ¬ rZ k (a - h) ≤ m).card := by
  refine Finset.card_bij (fun a _ => -a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have heq : -a - h = -(a - -h) := by ring
    rw [rZ_neg, heq, rZ_neg]
    exact ha
  · intro a1 _ a2 _ heq; exact neg_inj.mp heq
  · intro b hb
    refine ⟨-b, ?_, neg_neg b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have heq : -b - -h = -(b - h) := by ring
    rw [rZ_neg, heq, rZ_neg]
    exact hb

private lemma level_diff_ge_one_zero (k : ℕ) (h : ZMod (3 * k + 2)) (hh : 2 ≤ rZ k h) :
    1 ≤ ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
      fun a => rZ k a ≤ 0 ∧ ¬ rZ k (a - h) ≤ 0).card := by
  refine Finset.card_pos.mpr ⟨0, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_sub, rZ_neg]
  exact ⟨by simp [rZ], by omega⟩

private lemma level_diff_ge_two_pos (k m : ℕ) (hk : 0 < k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (h : ZMod (3 * k + 2)) (hh : 2 ≤ rZ k h) :
    2 ≤ ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
      fun a => rZ k a ≤ m ∧ ¬ rZ k (a - h) ≤ m).card := by
  have hmain : ∀ h0 : ZMod (3 * k + 2), 2 ≤ rZ k h0 → h0.val = rZ k h0 →
      2 ≤ ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
        fun a => rZ k a ≤ m ∧ ¬ rZ k (a - h0) ≤ m).card := by
    intro h0 hh0 hval0
    have : NeZero (3 * k + 2) := ⟨by omega⟩
    let t : ℕ := h0.val
    have ht_lt : t < 3 * k + 2 := h0.val_lt
    have ht_ge : 2 ≤ t := by omega
    have h2t : 2 * t ≤ 3 * k + 2 := by
      have hmin : t ≤ (-h0).val := by
        dsimp only [t]; rw [hval0]; exact min_le_right _ _
      have hneg := val_neg_eq h0
      have hne0 : h0.val ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hneg
      omega
    have hh0_eq : (t : ZMod (3 * k + 2)) = h0 := ZMod.natCast_zmod_val h0
    let S := (Finset.univ : Finset (ZMod (3 * k + 2))).filter
      fun a => rZ k a ≤ m ∧ ¬ rZ k (a - h0) ≤ m
    by_cases hcase : 2 * m + t < 3 * k + 2
    · let x1 : ZMod (3 * k + 2) := -(m : ZMod (3 * k + 2))
      let x2 : ZMod (3 * k + 2) := -((m - 1 : ℕ) : ZMod (3 * k + 2))
      have hne : x1 ≠ x2 := by
        intro heq
        have hsub : x2 - x1 = 0 := sub_eq_zero.mpr heq.symm
        have h1 : x2 - x1 = (1 : ZMod (3 * k + 2)) := by
          dsimp only [x1, x2]
          have hm_cast : (m : ZMod (3 * k + 2)) = ((m - 1 : ℕ) : ZMod (3 * k + 2)) + 1 := by
            calc (m : ZMod (3 * k + 2)) = (((m - 1) + 1 : ℕ) : ZMod (3 * k + 2)) := by
                  rw [Nat.sub_add_cancel hm1]
              _ = ((m - 1 : ℕ) : ZMod (3 * k + 2)) + 1 := by rw [Nat.cast_add, Nat.cast_one]
          rw [hm_cast]; ring
        rw [h1] at hsub
        have hv : ((1 : ℕ) : ZMod (3 * k + 2)).val = 1 := ZMod.val_natCast_of_lt (by omega)
        simp only [Nat.cast_one, hsub, ZMod.val_zero] at hv
        omega
      have hx1 : x1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · dsimp only [x1]; rw [rZ_neg, rZ_natCast_of_lt k m (by omega)]; omega
        · have heq : x1 - h0 = -(((m + t : ℕ) : ZMod (3 * k + 2))) := by
            dsimp only [x1]; rw [← hh0_eq, Nat.cast_add]; ring
          rw [heq, rZ_neg, rZ_natCast_of_lt k (m + t) (by omega)]
          omega
      have hx2 : x2 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · dsimp only [x2]; rw [rZ_neg, rZ_natCast_of_lt k (m - 1) (by omega)]; omega
        · have heq : x2 - h0 = -(((m - 1 + t : ℕ) : ZMod (3 * k + 2))) := by
            dsimp only [x2]; rw [← hh0_eq, Nat.cast_add]; ring
          rw [heq, rZ_neg, rZ_natCast_of_lt k (m - 1 + t) (by omega)]
          omega
      have hsub : ({x1, x2} : Finset (ZMod (3 * k + 2))) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({x1, x2} : Finset (ZMod (3 * k + 2))).card := (Finset.card_pair hne).symm
        _ ≤ S.card := Finset.card_le_card hsub
    · let x1 : ZMod (3 * k + 2) := 0
      let x2 : ZMod (3 * k + 2) := 1
      have hne : x1 ≠ x2 := by
        intro heq
        have h01 : (0 : ZMod (3 * k + 2)) = 1 := heq
        have hv : ((1 : ℕ) : ZMod (3 * k + 2)).val = 1 := ZMod.val_natCast_of_lt (by omega)
        simp only [Nat.cast_one] at hv
        rw [← h01, ZMod.val_zero] at hv
        omega
      have hx1 : x1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp [x1, rZ], ?_⟩
        have heq : x1 - h0 = -(t : ZMod (3 * k + 2)) := by dsimp only [x1]; rw [hh0_eq]; ring
        rw [heq, rZ_neg, rZ_natCast_of_lt k t (by omega)]
        omega
      have hx2 : x2 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · have h1 : (1 : ZMod (3 * k + 2)) = ((1 : ℕ) : ZMod (3 * k + 2)) := by simp
          dsimp only [x2]; rw [h1, rZ_natCast_of_lt k 1 (by omega)]; omega
        · have heq : x2 - h0 = -(((t - 1 : ℕ) : ZMod (3 * k + 2))) := by
            dsimp only [x2]
            have ht_cast : (t : ZMod (3 * k + 2)) = ((t - 1 : ℕ) : ZMod (3 * k + 2)) + 1 := by
              calc (t : ZMod (3 * k + 2)) = (((t - 1) + 1 : ℕ) : ZMod (3 * k + 2)) := by
                    rw [Nat.sub_add_cancel (by omega)]
                _ = ((t - 1 : ℕ) : ZMod (3 * k + 2)) + 1 := by rw [Nat.cast_add, Nat.cast_one]
            rw [← hh0_eq, ht_cast]; ring
          rw [heq, rZ_neg, rZ_natCast_of_lt k (t - 1) (by omega)]
          omega
      have hsub : ({x1, x2} : Finset (ZMod (3 * k + 2))) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({x1, x2} : Finset (ZMod (3 * k + 2))).card := (Finset.card_pair hne).symm
        _ ≤ S.card := Finset.card_le_card hsub
  by_cases hv : h.val ≤ (-h).val
  · exact hmain h hh (by simp [rZ, min_eq_left hv])
  · push Not at hv
    rw [← level_diff_neg_h k m h]
    exact hmain (-h) (by rw [rZ_neg]; exact hh) (by
      have hle : (-h).val ≤ h.val := le_of_lt hv
      dsimp only [rZ]
      rw [neg_neg, min_eq_left hle])

private lemma eight_k_plus_two_of_rZ_ge_two (k : ℕ) (hk : 0 < k)
    (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) (hh : 2 ≤ rZ k z.1) :
    8 * k + 2 ≤ DZ k (HZ k z) (HZ k 0) := by
  have h1 := sum_dist_fZ_le_DZ k hk z
  let h := z.1
  have hsum :
      (∑ a : ZMod (3 * k + 2), Nat.dist (fZ k a) (fZ k (a - h))) =
      (k + 1) * (2 * ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
        fun a => rZ k a ≤ k ∧ ¬ rZ k (a - h) ≤ k).card) +
      ∑ j ∈ Finset.range k,
        (2 * ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
          fun a => rZ k a ≤ j ∧ ¬ rZ k (a - h) ≤ j).card) := by
    have hcongr : (∑ a : ZMod (3 * k + 2), Nat.dist (fZ k a) (fZ k (a - h))) =
        ∑ a : ZMod (3 * k + 2),
          ((k + 1) * Nat.dist (if rZ k a ≤ k then 1 else 0) (if rZ k (a - h) ≤ k then 1 else 0) +
          ∑ j ∈ Finset.range k,
            Nat.dist (if rZ k a ≤ j then 1 else 0) (if rZ k (a - h) ≤ j then 1 else 0)) :=
      Finset.sum_congr rfl (fun a _ => dist_fZ_eq_levels k a (a - h))
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, level_symm_diff_eq]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => level_symm_diff_eq k j h)
  have htop : 4 ≤ 2 * ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
      fun a => rZ k a ≤ k ∧ ¬ rZ k (a - h) ≤ k).card := by
    have := level_diff_ge_two_pos k k hk hk le_rfl h hh
    omega
  have hbot : 2 + 4 * (k - 1) ≤ ∑ j ∈ Finset.range k,
      (2 * ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
        fun a => rZ k a ≤ j ∧ ¬ rZ k (a - h) ≤ j).card) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk, zero_add]
    have h0 : 2 ≤ 2 * ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
        fun a => rZ k a ≤ 0 ∧ ¬ rZ k (a - h) ≤ 0).card := by
      have := level_diff_ge_one_zero k h hh
      omega
    have hrest : 4 * (k - 1) ≤ ∑ j ∈ Finset.Ico 1 k,
        (2 * ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
          fun a => rZ k a ≤ j ∧ ¬ rZ k (a - h) ≤ j).card) := by
      calc 4 * (k - 1) = ∑ _j ∈ Finset.Ico 1 k, 4 := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ Finset.Ico 1 k,
              (2 * ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
                fun a => rZ k a ≤ j ∧ ¬ rZ k (a - h) ≤ j).card) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            simp only [Finset.mem_Ico] at hj
            have := level_diff_ge_two_pos k j hk hj.1 (by omega) h hh
            omega
    omega
  have hmul : 4 * (k + 1) ≤ (k + 1) * (2 * ((Finset.univ : Finset (ZMod (3 * k + 2))).filter
      fun a => rZ k a ≤ k ∧ ¬ rZ k (a - h) ≤ k).card) := by
    calc 4 * (k + 1) = (k + 1) * 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left (k + 1) htop
  have hcomb : 8 * k + 2 ≤ ∑ a : ZMod (3 * k + 2), Nat.dist (fZ k a) (fZ k (a - h)) := by
    rw [hsum]
    omega
  exact le_trans hcomb h1

private lemma DZ_of_R_gt_one (k : ℕ) (hk : 0 < k)
    (z : ZMod (3 * k + 2) × ZMod (3 * k + 2)) (hR : 1 < RZ k z) :
    8 * k + 2 ≤ DZ k (HZ k z) (HZ k 0) := by
  dsimp only [RZ] at hR
  by_cases h1 : 2 ≤ rZ k z.1
  · exact eight_k_plus_two_of_rZ_ge_two k hk z h1
  · by_cases h2 : 2 ≤ rZ k z.2
    · rw [← DZ_swap_center]
      exact eight_k_plus_two_of_rZ_ge_two k hk (z.2, z.1) h2
    · have h3 : 2 ≤ rZ k (z.1 + z.2) := by omega
      rw [← DZ_shear_center]
      exact eight_k_plus_two_of_rZ_ge_two k hk (z.1 + z.2, -z.2) h3

end Hpz75vNearestAux

theorem Conjectures.Goldbach.Hpz75vNearest : (by
  classical
  exact
    ∀ k : ℕ, 0 < k →
      let r := fun x : ZMod (3*k+2) => min x.val (-x).val
      let P := (Finset.univ : Finset (ZMod (3*k+2) × ZMod (3*k+2)))
      let R := fun x : ZMod (3*k+2) × ZMod (3*k+2) => max (max (r x.1) (r x.2)) (r (x.1+x.2))
      let H := fun z => P.filter fun x => R (x-z) ≤ k
      let D := fun A B : Finset (ZMod (3*k+2) × ZMod (3*k+2)) =>
        (A.filter fun i => i ∉ B).card + (B.filter fun i => i ∉ A).card
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
        (R (x-y) ≤ 1 → D (H x) (H y) = 4*k+2) ∧
        (1 < R (x-y) → 8*k+2 ≤ D (H x) (H y))) := by
  intro k hk
  dsimp only
  intro x _ y _ hxy
  have hnz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have htr : Hpz75vNearestAux.DZ k (Hpz75vNearestAux.HZ k (x - y)) (Hpz75vNearestAux.HZ k 0) =
      Hpz75vNearestAux.DZ k (Hpz75vNearestAux.HZ k x) (Hpz75vNearestAux.HZ k y) :=
    Hpz75vNearestAux.DZ_translate k x y
  refine ⟨fun hle => ?_, fun hgt => ?_⟩
  · change Hpz75vNearestAux.DZ k (Hpz75vNearestAux.HZ k x) (Hpz75vNearestAux.HZ k y) = 4 * k + 2
    rw [← htr]
    exact Hpz75vNearestAux.DZ_of_R_le_one k hk (x - y) hnz hle
  · change 8 * k + 2 ≤ Hpz75vNearestAux.DZ k (Hpz75vNearestAux.HZ k x) (Hpz75vNearestAux.HZ k y)
    rw [← htr]
    exact Hpz75vNearestAux.DZ_of_R_gt_one k hk (x - y) hgt
