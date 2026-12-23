import Conjectures.TriangleLogSaving.Jg05.Data
import Conjectures.TriangleLogSaving.Jg05.C0
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Conjectures.TriangleLogSaving.Jg05Proof
open Finset Matrix
open scoped BigOperators

/-! ## Section 1: Domain, Incidence Table, and 179-Cut Family K -/

def seeds : ℕ → Finset (ℕ × ℕ) := fun i =>
  if i = 0 then {(0,0),(29,1),(34,2)} else
  if i = 1 then {(29,1),(21,3),(2,4)} else
  if i = 2 then {(34,2),(21,4),(12,3)} else
  if i = 3 then {(0,4),(15,4),(2,3)} else {(0,4),(8,3),(23,3)}

def I : Finset ℕ := Finset.range 175
def D : Finset ℕ := Finset.range 175 \ {105,109,115,129}

open scoped Classical in
noncomputable def rowDef (r : ℕ) : Finset ℕ :=
  D.filter fun x =>
    ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35)

def decode (m : ℕ) : Finset ℕ := D.filter fun x => m.testBit x = true
def kRow (i : ℕ) : Finset ℕ := decode (kMask i)

theorem cnt_eq_card (m : ℕ) : ∀ n, cnt m n = ((Finset.range n).filter fun x => m.testBit x = true).card
  | 0 => by simp [cnt]
  | n + 1 => by
    rw [cnt, cnt_eq_card m n, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

set_option maxRecDepth 2048 in
theorem decode_card (m : ℕ) (h105 : m.testBit 105 = false) (h109 : m.testBit 109 = false)
    (h115 : m.testBit 115 = false) (h129 : m.testBit 129 = false) :
    (decode m).card = cnt m 175 := by
  rw [cnt_eq_card]
  congr 1
  ext x
  simp only [decode, D, mem_filter, mem_sdiff, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hx, _⟩, hm⟩; exact ⟨hx, hm⟩
  · rintro ⟨hx, hm⟩
    refine ⟨⟨hx, ?_⟩, hm⟩
    rintro (rfl | rfl | rfl | rfl) <;> simp_all

theorem hitBool_iff (x r : ℕ) :
    hitBool x r = true ↔ ∃ e ∈ seeds (x / 35), (e.1 + x % 35) % 35 = r % 35 ∧ (r / 35 = 0 ∨ e.2 = r / 35) := by
  unfold hitBool seeds
  split_ifs <;> simp [Bool.or_eq_true, Bool.and_eq_true, or_assoc]

theorem rowDef_eq_decode {r : ℕ} (hr : r < 175) : rowDef r = decode (rawMask r) := by
  ext x
  simp only [rowDef, decode, mem_filter]
  refine and_congr_right fun hx => ?_
  have hx' : x < 175 ∧ x ≠ 105 ∧ x ≠ 109 ∧ x ≠ 115 ∧ x ≠ 129 := by
    simp only [D, mem_sdiff, mem_range, mem_insert, mem_singleton] at hx
    omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp rawMask_match r (List.mem_range.mpr hr)) x
    (List.mem_range.mpr hx'.1)
  simp only [beq_iff_eq] at h
  rw [← hitBool_iff]
  simp [hx'.2] at h
  rw [h]

theorem dMask_testBit (x : ℕ) : dMask.testBit x = true ↔ x ∈ D := by
  have h : (List.range 175).all (fun z => dMask.testBit z == decide (z ≠ 105 ∧ z ≠ 109 ∧ z ≠ 115 ∧ z ≠ 129)) = true ∧
      dMask < 2 ^ 175 := by decide +kernel
  constructor
  · intro ht
    have hlt : x < 175 := by
      by_contra hge
      have hpow : 2 ^ 175 ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) (by omega)
      have hbf := Nat.testBit_lt_two_pow (lt_of_lt_of_le h.2 hpow)
      rw [hbf] at ht; contradiction
    have h1 := List.all_eq_true.mp h.1 x (List.mem_range.mpr hlt)
    simp only [beq_iff_eq, ht, true_eq_decide_iff] at h1
    simp only [D, mem_sdiff, mem_range, mem_insert, mem_singleton]
    omega
  · intro hx
    simp only [D, mem_sdiff, mem_range, mem_insert, mem_singleton] at hx
    have h1 := List.all_eq_true.mp h.1 x (List.mem_range.mpr hx.1)
    simp only [beq_iff_eq] at h1
    rw [h1]
    simp only [decide_eq_true_eq]; omega

theorem clean_bit_false {m : ℕ} (hsub : m &&& dMask = m) {x : ℕ} (hx : x ∉ D) :
    m.testBit x = false := by
  have h0 : dMask.testBit x = false := Bool.eq_false_iff.mpr (mt (dMask_testBit x).mp hx)
  have e := congrArg (fun n => n.testBit x) hsub
  simp only [Nat.testBit_and, h0, Bool.and_false] at e
  exact e.symm

theorem decode_eq_iff {a b : ℕ} (ha : a &&& dMask = a) (hb : b &&& dMask = b) :
    decode a = decode b ↔ a = b := by
  constructor
  · intro heq
    apply Nat.eq_of_testBit_eq; intro x
    by_cases hx : x ∈ D
    · have := congrArg (fun S : Finset ℕ => x ∈ S) heq
      simpa [decode, hx] using this
    · rw [clean_bit_false ha hx, clean_bit_false hb hx]
  · intro h; rw [h]

theorem decode_inter (a b : ℕ) : decode (a &&& b) = decode a ∩ decode b := by
  ext x; simp [decode, Nat.testBit_and, and_assoc, and_left_comm]

theorem decode_dMask : decode dMask = D := by
  ext x; simp [decode, dMask_testBit]

theorem decode_zero : decode 0 = ∅ := by
  ext x; simp [decode]

theorem kMask_sub {i : ℕ} (hi : i < 177) : kMask i &&& dMask = kMask i := by
  have h := masks_clean
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact (h.1.1.2 i (List.mem_range.mpr hi)).1.1.1.1

theorem rawMask_sub {r : ℕ} (hr : r < 175) : rawMask r &&& dMask = rawMask r := by
  have h := masks_clean
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact (h.1.1.1.2 r (List.mem_range.mpr hr)).1

theorem s0Mask_sub : s0Mask &&& dMask = s0Mask := by decide +kernel

theorem kRow_inj : ∀ {i j : ℕ}, i < 177 → j < 177 → kRow i = kRow j → i = j := by
  intro i j hi hj heq
  have hm := (decode_eq_iff (kMask_sub hi) (kMask_sub hj)).mp heq
  have hd := masks_distinct
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hd
  exact (hd.2 i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)).resolve_right (not_not.mpr hm)

theorem rawMask_inj : ∀ {r s : ℕ}, r < 175 → s < 175 → decode (rawMask r) = decode (rawMask s) → r = s := by
  intro r s hr hs heq
  have hm := (decode_eq_iff (rawMask_sub hr) (rawMask_sub hs)).mp heq
  have hd := masks_distinct
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hd
  exact (hd.1 r (List.mem_range.mpr hr) s (List.mem_range.mpr hs)).resolve_right (not_not.mpr hm)

def S0 : Finset ℕ := decode s0Mask
def KCore : Finset (Finset ℕ) := (Finset.range 177).image kRow
def KFam : Finset (Finset ℕ) := insert ∅ (insert D KCore)

theorem card_D : D.card = 171 := by decide +kernel
theorem card_S0 : S0.card = 80 := by
  have h : (decode s0Mask).card = cnt s0Mask 175 :=
    decode_card s0Mask (by decide) (by decide) (by decide) (by decide)
  rw [S0, h]; decide +kernel

theorem kRow_ne_empty {i : ℕ} (hi : i < 177) : kRow i ≠ ∅ := by
  intro heq
  rw [kRow, ← decode_zero, decode_eq_iff (kMask_sub hi) (by decide)] at heq
  have h := masks_clean
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  exact (h.1.1.2 i (List.mem_range.mpr hi)).1.1.2 heq

theorem kRow_ne_D {i : ℕ} (hi : i < 177) : kRow i ≠ D := by
  intro heq
  rw [kRow, ← decode_dMask, decode_eq_iff (kMask_sub hi) (by decide)] at heq
  have h := masks_clean
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  exact (h.1.1.2 i (List.mem_range.mpr hi)).1.2 heq

theorem empty_ne_D : (∅ : Finset ℕ) ≠ D := by
  intro h; have := congrArg Finset.card h; rw [card_empty, card_D] at this; omega

theorem card_KFam : KFam.card = 179 := by
  have h1 : (∅ : Finset ℕ) ∉ insert D KCore := by
    simp only [mem_insert, empty_ne_D, false_or, KCore, mem_image, mem_range]
    rintro ⟨i, hi, heq⟩; exact kRow_ne_empty hi heq
  have h2 : D ∉ KCore := by
    simp only [KCore, mem_image, mem_range]
    rintro ⟨i, hi, heq⟩; exact kRow_ne_D hi heq
  have h3 : KCore.card = 177 := by
    rw [KCore, Finset.card_image_of_injOn (fun a ha b hb h => kRow_inj (mem_range.mp ha) (mem_range.mp hb) h), card_range]
  rw [KFam, card_insert_of_notMem h1, card_insert_of_notMem h2, h3]

theorem kRow_even {i : ℕ} (hi : i < 177) : Even (kRow i ∩ S0).card := by
  rw [kRow, S0, ← decode_inter]
  have hsub : (kMask i &&& s0Mask) &&& dMask = kMask i &&& s0Mask := by
    rw [Nat.and_assoc, show s0Mask &&& dMask = s0Mask from s0Mask_sub]
  have hc := decode_card (kMask i &&& s0Mask)
    (clean_bit_false hsub (by decide)) (clean_bit_false hsub (by decide))
    (clean_bit_false hsub (by decide)) (clean_bit_false hsub (by decide))
  rw [hc, Nat.even_iff]
  have h := masks_clean
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact (h.1.1.2 i (List.mem_range.mpr hi)).2

theorem fits_S0_KFam :
    let H := (Finset.range 175).image rowDef
    let bad := H.filter fun U => Odd (U ∩ S0).card
    let fixed := H \ bad
    S0 ∈ D.powersetCard 80 ∧ bad.card = 7 ∧ KFam ⊆ D.powerset ∧
    fixed ⊆ KFam ∧ (∀ U ∈ KFam, Even (U ∩ S0).card) := by
  classical
  dsimp only
  have raw_odd_iff (r : ℕ) (hr : r < 175) :
      Odd (decode (rawMask r) ∩ S0).card ↔ cnt (rawMask r &&& s0Mask) 175 % 2 = 1 := by
    rw [S0, ← decode_inter]
    have hsub : (rawMask r &&& s0Mask) &&& dMask = rawMask r &&& s0Mask := by
      rw [Nat.and_assoc, show s0Mask &&& dMask = s0Mask from s0Mask_sub]
    rw [decode_card _ (clean_bit_false hsub (by decide)) (clean_bit_false hsub (by decide))
      (clean_bit_false hsub (by decide)) (clean_bit_false hsub (by decide)), Nat.odd_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mem_powersetCard.mpr ⟨filter_subset _ _, card_S0⟩
  · have hImg : (Finset.range 175).image rowDef = (Finset.range 175).image (fun r => decode (rawMask r)) :=
      Finset.image_congr fun r hr => rowDef_eq_decode (mem_range.mp hr)
    rw [hImg, Finset.filter_image, Finset.card_image_of_injOn (fun a ha b hb h =>
      rawMask_inj (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1) h)]
    have hf : ((Finset.range 175).filter fun r => Odd (decode (rawMask r) ∩ S0).card) =
        ((List.range 175).filter fun r => cnt (rawMask r &&& s0Mask) 175 % 2 == 1).toFinset := by
      ext r; simp only [mem_filter, mem_range, List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
      exact and_congr_right fun hr => raw_odd_iff r hr
    rw [hf, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    exact bad_check.1
  · intro U hU
    simp only [KFam, mem_insert, KCore, mem_image, mem_range] at hU
    rw [mem_powerset]
    rcases hU with rfl | rfl | ⟨i, _, rfl⟩
    · exact empty_subset _
    · exact Subset.rfl
    · exact filter_subset _ _
  · intro U hU
    obtain ⟨hH, hnb⟩ := mem_sdiff.mp hU
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hH
    have hr' := mem_range.mp hr
    have hnotOdd : ¬ Odd (decode (rawMask r) ∩ S0).card := by
      rw [← rowDef_eq_decode hr']
      intro ho; exact hnb (mem_filter.mpr ⟨mem_image_of_mem _ hr, ho⟩)
    have hmod : cnt (rawMask r &&& s0Mask) 175 % 2 = 0 := by
      have := mt (raw_odd_iff r hr').mpr hnotOdd; omega
    have hbc := List.all_eq_true.mp bad_check.2 r (List.mem_range.mpr hr')
    rw [beq_iff_eq] at hbc
    have hbc' : (origToIdx r < 168 && (origId (origToIdx r) == r)) = true := by
      rw [← hbc, hmod]; rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbc'
    have hmc := masks_clean
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hmc
    have hkm := (hmc.1.2 (origToIdx r) (List.mem_range.mpr hbc'.1)).2
    rw [hbc'.2] at hkm
    have heq : rowDef r = kRow (origToIdx r) := by
      rw [rowDef_eq_decode hr', kRow, hkm]
    rw [heq]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega))))
  · intro U hU
    simp only [KFam, mem_insert, KCore, mem_image, mem_range] at hU
    rcases hU with rfl | rfl | ⟨i, hi, rfl⟩
    · simp
    · rw [show D ∩ S0 = S0 from inter_eq_right.mpr (filter_subset _ _), card_S0]; decide
    · exact kRow_even hi

/-! ## Section 2: Bit-Parallel ZMod 3 Inverse for Full-Rank Inversion -/

theorem dPt_mem : ∀ j : Fin 171, dPt j ∈ D := by decide +kernel
theorem dPt_inj : Function.Injective dPt := fun _ _ h => dPt_inj_k _ _ h
theorem dPt_image : Finset.univ.image dPt = D := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact dPt_mem j
  · rw [card_image_of_injective _ dPt_inj, card_univ, Fintype.card_fin, card_D]

def trit (p : ℕ × ℕ) (c : ℕ) : ZMod 3 :=
  if p.1.testBit c then 1 else if p.2.testBit c then 2 else 0

theorem add3_disj (a b : ℕ × ℕ) : (add3 a b).1 &&& (add3 a b).2 = 0 := by
  apply Nat.eq_of_testBit_eq; intro c
  simp only [add3, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.zero_testBit]
  cases a.1.testBit c <;> cases a.2.testBit c <;> cases b.1.testBit c <;> cases b.2.testBit c <;> rfl

theorem add3_trit (a b : ℕ × ℕ) (ha : a.1 &&& a.2 = 0) (hb : b.1 &&& b.2 = 0) (c : ℕ) :
    trit (add3 a b) c = trit a c + trit b c := by
  have ha' : (a.1.testBit c && a.2.testBit c) = false := by
    rw [← Nat.testBit_and, ha, Nat.zero_testBit]
  have hb' : (b.1.testBit c && b.2.testBit c) = false := by
    rw [← Nat.testBit_and, hb, Nat.zero_testBit]
  simp only [trit, add3, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and]
  cases h1 : a.1.testBit c <;> cases h2 : a.2.testBit c <;>
    cases h3 : b.1.testBit c <;> cases h4 : b.2.testBit c <;>
    simp_all <;> decide

def aInt (r k : Fin 171) : ℤ :=
  if (kMask (pivIdx r)).testBit (dPt k) then 1 else 0

def X3 : Matrix (Fin 171) (Fin 171) (ZMod 3) :=
  fun k c => trit (xPos k, xNeg k) c.val

theorem stepRow3_spec (r k : Fin 171) (acc : ℕ × ℕ) (hacc : acc.1 &&& acc.2 = 0) (c : Fin 171) :
    (stepRow3 r acc k).1 &&& (stepRow3 r acc k).2 = 0 ∧
    trit (stepRow3 r acc k) c.val = trit acc c.val + (aInt r k : ZMod 3) * X3 k c := by
  unfold stepRow3 aInt
  cases h : (kMask (pivIdx r)).testBit (dPt k)
  · simp [hacc]
  · refine ⟨add3_disj _ _, ?_⟩
    simp only [ite_true, X3, Int.cast_one, one_mul]
    exact add3_trit acc (xPos k, xNeg k) hacc (x_disj k) c.val

theorem foldl_stepRow3 (r c : Fin 171) (L : List (Fin 171)) (acc : ℕ × ℕ)
    (hacc : acc.1 &&& acc.2 = 0) :
    (L.foldl (stepRow3 r) acc).1 &&& (L.foldl (stepRow3 r) acc).2 = 0 ∧
    trit (L.foldl (stepRow3 r) acc) c.val =
      trit acc c.val + (L.map fun k => (aInt r k : ZMod 3) * X3 k c).sum := by
  induction L generalizing acc with
  | nil => simp [hacc]
  | cons k ks ih =>
    obtain ⟨hd, ht⟩ := stepRow3_spec r k acc hacc c
    obtain ⟨hd2, ht2⟩ := ih (stepRow3 r acc k) hd
    refine ⟨hd2, ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ht2, ht, add_assoc]

def AMatZ : Matrix (Fin 171) (Fin 171) ℤ := fun r j => aInt r j

theorem AMat3_mul_X3 : AMatZ.map (Int.castRingHom (ZMod 3)) * X3 = 1 := by
  ext r c
  have h := (foldl_stepRow3 r c (List.finRange 171) (0, 0) (by decide)).2
  change trit (mulRow3 r) c.val = trit (0, 0) c.val + _ at h
  rw [mulRow3_check r] at h
  have hzero : trit (0, 0) c.val = 0 := by simp [trit]
  have hsum : ((List.finRange 171).map fun k => (aInt r k : ZMod 3) * X3 k c).sum =
      ∑ k : Fin 171, (aInt r k : ZMod 3) * X3 k c := by rw [Fin.sum_univ_def]
  rw [hzero, zero_add, hsum] at h
  change (∑ k : Fin 171, ((Int.castRingHom (ZMod 3)) (aInt r k)) * X3 k c) =
    (1 : Matrix (Fin 171) (Fin 171) (ZMod 3)) r c
  simp only [eq_intCast]
  rw [← h]
  simp only [trit, Nat.testBit_two_pow, Nat.zero_testBit, Bool.false_eq_true, ite_false, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : r.val ≠ c.val := fun e => hrc (Fin.ext e)
    simp [hrc, hne]

theorem map_det_hom {n : Type*} [DecidableEq n] [Fintype n] {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix n n R) :
    (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

theorem det_AMatR_ne_zero : (AMatZ.map (Int.castRingHom ℝ)).det ≠ 0 := by
  have h3 : (AMatZ.map (Int.castRingHom (ZMod 3))).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det AMat3_mul_X3
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hZ : AMatZ.det ≠ 0 := by
    intro h0
    apply h3
    rw [map_det_hom, h0, map_zero]
  rw [map_det_hom, Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr hZ

theorem from_zero_rows (d : ℕ → ℝ) (h : ∀ r < 177, ∑ x ∈ kRow r, d x = 0) :
    ∀ x ∈ D, d x = 0 := by
  let v : Fin 171 → ℝ := fun j => d (dPt j)
  have hv : (AMatZ.map (Int.castRingHom ℝ)).mulVec v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, AMatZ, Pi.zero_apply, v, eq_intCast]
    have hr := h (pivIdx r) (pivIdx_lt r)
    rw [kRow, decode, ← dPt_image, Finset.sum_filter, Finset.sum_image (fun a _ b _ e => dPt_inj e)] at hr
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hr
    unfold aInt
    cases (kMask (pivIdx r)).testBit (dPt j) <;> simp
  have hv0 : v = 0 := by
    have hmul := congrArg (AMatZ.map (Int.castRingHom ℝ)).adjugate.mulVec hv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left det_AMatR_ne_zero
  intro x hx
  rw [← dPt_image] at hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hx
  exact congrFun hv0 j

/-! ## Section 3: Touch, Parent Geometry, and Core Scene -/

def touch (i j : ℕ) : Prop := ¬ Disjoint (kRow i) (kRow j)

theorem touch_iff {i j : ℕ} (hi : i < 177) (_hj : j < 177) :
    touchBool i j = true ↔ touch i j := by
  unfold touchBool touch
  rw [bne_iff_ne]
  constructor
  · intro hne hd
    obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero hne
    rw [Nat.testBit_and, Bool.and_eq_true] at hx
    have hxD : x ∈ D := by
      by_contra hnot
      rw [clean_bit_false (kMask_sub hi) hnot] at hx
      simp at hx
    exact disjoint_left.mp hd (mem_filter.mpr ⟨hxD, hx.1⟩) (mem_filter.mpr ⟨hxD, hx.2⟩)
  · intro hnd h0
    obtain ⟨x, hxi, hxj⟩ := not_disjoint_iff.mp hnd
    have hbit : (kMask i &&& kMask j).testBit x = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨(mem_filter.mp hxi).2, (mem_filter.mp hxj).2⟩
    rw [h0] at hbit; simp at hbit

theorem u_touch_eq {a b : ℕ} (ha : a < 9) (hb : b < 9) (ht : touch (168 + a) (168 + b)) : a = b := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp u_disjoint a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine h.resolve_right fun h0 => ?_
  have ht' := (touch_iff (by omega) (by omega)).mpr ht
  simp [touchBool, h0] at ht'

theorem label_lt {i : ℕ} (hi : i < 168) : label i < 35 := by
  have h := parent_prop; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact (h.1.1 i (List.mem_range.mpr hi)).1.1.1

theorem label_idem {i : ℕ} (hi : i < 168) : label (label i) = label i := by
  have h := parent_prop; simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact (h.1.1 i (List.mem_range.mpr hi)).1.1.2

theorem par_sub {i : ℕ} (hi : i < 168) : kRow i ⊆ kRow (label i) := by
  have h := parent_prop; simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have hm := (h.1.1 i (List.mem_range.mpr hi)).1.2
  intro x hx
  obtain ⟨hxD, hxi⟩ := mem_filter.mp hx
  have hb := congrArg (fun n => n.testBit x) hm
  simp only [Nat.testBit_and, hxi, Bool.true_and] at hb
  exact mem_filter.mpr ⟨hxD, hb⟩

theorem sibling {i j : ℕ} (hi : i < 168) (hj : j < 168) (ht : touch i j)
    (hl : label i = label j) (bi : 35 ≤ i) (bj : 35 ≤ j) : i = j := by
  have h := parent_prop; simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.2 i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
  have ht' := (touch_iff (by omega) (by omega)).mpr ht
  simp only [touchBool] at ht'
  simp [ht', bi, bj, hl] at h1
  exact h1.1

theorem meeting {i j : ℕ} (hi : i < 168) (hj : j < 168) (ht : touch i j) :
    (label i % 7 = label j % 7 → label i = label j) ∧ (label i + 3) % 7 ≠ label j % 7 := by
  have h := parent_prop; simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.2 i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
  have ht' := (touch_iff (by omega) (by omega)).mpr ht
  simp only [touchBool] at ht'
  simp only [ht', Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq, bne_iff_ne] at h1
  exact ⟨fun e => h1.1.2.resolve_left (not_not.mpr e), h1.2⟩

theorem label_of_lt35 {p : ℕ} (hp : p < 35) : label p = p := by
  have h := masks_clean; simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have ho := h.2 p (List.mem_range.mpr hp)
  unfold label; rw [ho]; exact Nat.mod_eq_of_lt hp

theorem dPtsArr_size : dPtsArr.size = 171 := by decide +kernel

theorem dPt_mem_dPtsList (j : Fin 171) : dPt j ∈ dPtsList := by
  change dPtsArr[j.val]! ∈ dPtsArr.toList
  have hlt : j.val < dPtsArr.size := by rw [dPtsArr_size]; exact j.isLt
  simp [hlt]

theorem three_parents {x : ℕ} (hx : x ∈ D) :
    ((Finset.range 35).filter fun p => x ∈ kRow p).card = 3 := by
  rw [← dPt_image] at hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hx
  have h := parent_prop; simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hlen := h.2 (dPt j) (dPt_mem_dPtsList j)
  have heq : ((Finset.range 35).filter fun p => dPt j ∈ kRow p) =
      ((List.range 35).filter fun p => (kMask p).testBit (dPt j)).toFinset := by
    ext p; simp [kRow, decode, dPt_mem j]
  rw [heq, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  exact hlen

noncomputable section
open scoped Classical

def live (m : ℕ → ℝ) : Finset ℕ := D.filter fun x => 0 < m x
def diff (d : ℕ → ℝ) : Finset ℕ := D.filter fun x => d x ≠ 0
def Half (m : ℕ → ℝ) (B : Finset ℕ) : Prop := 2 * ∑ x ∈ B, m x = ∑ x ∈ D, m x
def score (d : ℕ → ℝ) (i : ℕ) : ℝ := ∑ x ∈ kRow i, d x
def active (e : ℕ) (d : ℕ → ℝ) : Finset ℕ :=
  ((Finset.range 177).erase e).filter fun i => score d i ≠ 0

structure Scene (e : ℕ) (m d : ℕ → ℝ) : Prop where
  nn : ∀ x ∈ D, 0 ≤ m x
  incl : diff d ⊆ live m
  size : 3 ≤ (live m).card
  zeroSum : ∑ x ∈ D, d x = 0
  bal : ∀ i ∈ active e d, Half m (kRow i)

theorem kRow_sub (i : ℕ) : kRow i ⊆ D := filter_subset _ _
theorem act_in (e d) : active e d ⊆ Finset.range 177 := (filter_subset ..).trans (erase_subset ..)
theorem live_in (m) : live m ⊆ D := filter_subset _ _
theorem diff_in (d) : diff d ⊆ D := filter_subset _ _

theorem vanish {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d) {A B : Finset ℕ}
    (ab : A ⊆ B) (hb : B ⊆ D) (eq : ∑ x ∈ A, m x = ∑ x ∈ B, m x)
    {z : ℕ} (hz : z ∈ live m) (bz : z ∈ B) : z ∈ A := by
  by_contra out
  have hh := sum_sdiff_eq_sub (f := m) ab
  rw [eq, sub_self] at hh
  have h0 := (sum_eq_zero_iff_of_nonneg (fun x hx => h.nn x (hb (mem_sdiff.mp hx).1))).mp hh
  exact (mem_filter.mp hz).2.ne' (h0 z (mem_sdiff.mpr ⟨bz, out⟩))

theorem full_half {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d) {A B : Finset ℕ}
    (ha : A ⊆ D) (hb : B ⊆ D) (u : Half m A) (v : Half m B) (hd : Disjoint A B) :
    live m ⊆ A ∪ B := by
  intro x hx
  apply vanish h (union_subset ha hb) Subset.rfl _ hx (live_in _ hx)
  rw [sum_union hd]; unfold Half at u v; linarith

theorem tied_half {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d) {i : ℕ} (hi168 : i < 168)
    (hi : Half m (kRow i)) (hp : Half m (kRow (label i))) :
    score d (label i) = score d i := by
  have sub : kRow i ⊆ kRow (label i) := par_sub hi168
  unfold score
  symm
  apply sum_subset sub
  intro x hx hn
  by_contra hh
  have hl := h.incl (mem_filter.mpr ⟨kRow_sub _ hx, hh⟩)
  exact hn (vanish h sub (kRow_sub _) (by unfold Half at hi hp; linarith) hl hx)

end
end Conjectures.TriangleLogSaving.Jg05Proof
