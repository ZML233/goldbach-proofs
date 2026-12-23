import Conjectures.TriangleLogSaving.Jg05.Base
import Conjectures.TriangleLogSaving.Jg05.S1
import Conjectures.TriangleLogSaving.Jg05.S2
import Conjectures.TriangleLogSaving.Jg05.S3

namespace Conjectures.TriangleLogSaving.Jg05Proof
open Finset Matrix
open scoped BigOperators

/-! ## Sparse / Bucket Recovery (ZERO heavy decide — uses S1, S2, S3 leaves) -/

def genRow (g : ℕ) : Finset ℕ := decode (genMask g)

private theorem rot_lt {x : ℕ} (hx : x < 175) (u : ℕ) : rot u x < 175 := by
  unfold rot; omega

private theorem rot_inj (u : ℕ) : Function.Injective (rot u) := by
  intro x y h; unfold rot at h; omega

private theorem rot_range (u : ℕ) : I.image (rot u) = I := by
  apply eq_of_subset_of_card_le
  · intro z hz; obtain ⟨x, hx, rfl⟩ := mem_image.mp hz; exact mem_range.mpr (rot_lt (mem_range.mp hx) u)
  · rw [card_image_of_injective _ (rot_inj u)]

private theorem markList (v : List ℕ) (x : ℕ) : (maskList v).testBit x = true ↔ x ∈ v := by
  induction v with
  | nil => simp [maskList]
  | cons y ys ih =>
    simp only [maskList, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    tauto

private def RI (i : ℕ) : Finset ℕ := I.filter fun x => hitBool x i = true

private theorem rot_hitBool (u x i : ℕ) : hitBool (rot u x) (rot u i) = hitBool x i := by
  unfold hitBool
  have h1 : rot u x / 35 = x / 35 := by unfold rot; omega
  have h2 : rot u i / 35 = i / 35 := by unfold rot; omega
  have h3 (a : ℕ) : ((a + rot u x % 35) % 35 == rot u i % 35) = ((a + x % 35) % 35 == i % 35) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; unfold rot; omega
  rw [h1]
  split_ifs <;> simp only [h2, h3]

private theorem rotRI (u i : ℕ) : (RI i).image (rot u) = RI (rot u i) := by
  ext z; constructor
  · intro hz; obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_range.mpr (rot_lt (mem_range.mp (mem_filter.mp hx).1) u),
      by rw [rot_hitBool]; exact (mem_filter.mp hx).2⟩
  · intro hz
    have h : z ∈ I.image (rot u) := by rw [rot_range]; exact (mem_filter.mp hz).1
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, by rw [← rot_hitBool u]; exact (mem_filter.mp hz).2⟩, rfl⟩

private theorem initialI : ∀ i : Fin 5, (seedsOf i.val).toFinset = RI (35 * i.val) := by decide +kernel

private theorem tabI {i : ℕ} (hi : i < 175) : (rowsI i).toFinset = RI i := by
  have hl : (rowsI i).toFinset = (seedsOf (i / 35)).toFinset.image (rot (i % 35)) := by
    ext x; simp [rowsI]
  have e := initialI ⟨i / 35, by omega⟩
  dsimp only at e
  rw [hl, e, rotRI]; congr 1; unfold rot; omega

private theorem bitIFast {i : ℕ} (hi : i < 175) (x : ℕ) : (rbIFast i).testBit x = true ↔ x ∈ RI i := by
  have heq : rbIFast i = rbI i := beq_iff_eq.mp (List.all_eq_true.mp rbIFast_eq i (List.mem_range.mpr hi))
  rw [heq, rbI, markList, ← tabI hi, List.mem_toFinset]

private theorem worldI_ok {z : ℕ} (hz : z < 175) : worldI.testBit z = true := by
  unfold worldI; rw [Nat.testBit_two_pow_sub_one]; simp [hz]

private def fitsPt (z : ℕ) (A B : Finset ℕ) : Prop :=
  (Disjoint A B → z ∈ A ∪ B) ∧ (A ⊆ B → z ∉ B ∨ z ∈ A)

private theorem cutM_ok {z : ℕ} {w : ℕ} (hw : w.testBit z = true) {a b : ℕ} {A B : Finset ℕ}
    (ha : ∀ x, a.testBit x = true ↔ x ∈ A) (hb : ∀ x, b.testBit x = true ↔ x ∈ B)
    (hf : fitsPt z A B) : (cutM w a b).testBit z = true := by
  unfold cutM
  dsimp only
  split
  · next he =>
    have hd : Disjoint A B := disjoint_left.mpr fun x hx hy => by
      have e : (a &&& b).testBit x = true := by rw [Nat.testBit_and, Bool.and_eq_true, ha, hb]; exact ⟨hx, hy⟩
      simp [he] at e
    rw [Nat.testBit_or, Bool.or_eq_true, ha, hb]; exact mem_union.mp (hf.1 hd)
  split
  · next he =>
    have hs : A ⊆ B := fun x hx => by
      have hx' : (a &&& b).testBit x = true := by rw [he, ha]; exact hx
      rw [Nat.testBit_and, Bool.and_eq_true, ha, hb] at hx'; exact hx'.2
    rcases hf.2 hs with h' | h'
    · have hbf := Bool.eq_false_iff.mpr (mt (hb z).mp h')
      simp [Nat.testBit_or, Nat.testBit_xor, hw, hbf]
    · simp [Nat.testBit_or, (ha z).mpr h']
  exact hw

private theorem boxMasksFast_step {z w am : ℕ} {s : ℕ} (hs : s.testBit z = true)
    (ms : List ℕ) (a : ℕ) (hcut : ∀ b ∈ ms, (cutM w a b).testBit z = true) :
    (ms.foldl (fun s2 b => if s2 == am then am else s2 &&& cutM w a b) s).testBit z = true := by
  induction ms generalizing s with
  | nil => exact hs
  | cons b bs ih =>
    apply ih
    · dsimp only
      split_ifs with h
      · rw [beq_iff_eq] at h; rw [← h]; exact hs
      · rw [Nat.testBit_and, hs, hcut b (by simp)]; rfl
    · exact fun c hc => hcut c (by simp [hc])

private theorem boxMasksFast_ok {z w am : ℕ} (hw : w.testBit z = true) (ms : List ℕ)
    (hcut : ∀ a ∈ ms, ∀ b ∈ ms, (cutM w a b).testBit z = true) :
    (boxMasksFast w am ms).testBit z = true := by
  have hgen : ∀ (L : List ℕ) (s : ℕ), s.testBit z = true →
      (∀ a ∈ L, ∀ b ∈ ms, (cutM w a b).testBit z = true) →
      (L.foldl (fun s a => if s == am then am else
        ms.foldl (fun s2 b => if s2 == am then am else s2 &&& cutM w a b) s) s).testBit z = true := by
    intro L; induction L with
    | nil => intro s hs _; exact hs
    | cons a as ih =>
      intro s hs hL
      apply ih
      · dsimp only
        split_ifs with h
        · rw [beq_iff_eq] at h; rw [← h]; exact hs
        · exact boxMasksFast_step hs ms a (hL a (by simp))
      · exact fun x hx => hL x (by simp [hx])
  exact hgen ms w hw hcut

private def SingleI (x y e i : ℕ) : Prop := i < 175 ∧ i ≠ e ∧ (RI i ∩ {x, y}).card = 1

private theorem pairI_ok {x y z e : ℕ} (hz : z < 175) (h : pairTestI x y = true)
    (hf : ∀ i, SingleI x y e i → ∀ j, SingleI x y e j → fitsPt z (RI i) (RI j)) :
    z ∈ ({x, y} : Finset ℕ) := by
  let am := 2 ^ x ||| 2 ^ y
  let vs := ((colsI x).filter fun i => decide (i < 175) && ((rbIFast i &&& am) == 2 ^ x)) ++
            ((colsI y).filter fun i => decide (i < 175) && ((rbIFast i &&& am) == 2 ^ y))
  let e' := if e ∈ vs then e else 175
  have he' : e' ∈ 175 :: vs := by unfold e'; split <;> simp_all
  have eq : boxMasksFast worldI am (((vs.map fun i => (i, rbIFast i)).filter fun p => p.1 != e').map Prod.snd) = am :=
    beq_iff_eq.mp (List.all_eq_true.mp h e' he')
  have hmem_vs (i : ℕ) (hi : i ∈ vs) : i < 175 ∧ (RI i ∩ {x, y}).card = 1 := by
    have iso_xy (u : ℕ) (h1 : i < 175) (h2 : rbIFast i &&& am = 2 ^ u) : (RI i ∩ {x, y}).card = 1 := by
      have heq : RI i ∩ {x, y} = {u} := by
        ext t
        have ht := congrArg (fun n => n.testBit t = true) h2
        simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true,
          bitIFast h1, Nat.testBit_two_pow, decide_eq_true_eq, am] at ht
        rw [mem_inter, mem_insert, mem_singleton, mem_singleton]
        exact ⟨fun ⟨hri, hxy⟩ => (Iff.of_eq ht).mp ⟨hri, by rcases hxy with rfl | rfl <;> simp⟩ |>.symm,
          fun htu => by
            subst htu
            have := (Iff.of_eq ht).mpr rfl
            exact ⟨this.1, by rcases this.2 with h1 | h1 <;> simp [h1]⟩⟩
      rw [heq, card_singleton]
    rcases List.mem_append.mp hi with h1 | h2
    · obtain ⟨_, hlt, heq⟩ := by simpa [List.mem_filter, Bool.and_eq_true] using h1
      exact ⟨hlt, iso_xy x hlt heq⟩
    · obtain ⟨_, hlt, heq⟩ := by simpa [List.mem_filter, Bool.and_eq_true] using h2
      exact ⟨hlt, iso_xy y hlt heq⟩
  have hms (m : ℕ) (hm : m ∈ ((vs.map fun i => (i, rbIFast i)).filter fun p => p.1 != e').map Prod.snd) :
      ∃ i, m = rbIFast i ∧ SingleI x y e i := by
    obtain ⟨⟨i, m'⟩, h1, rfl⟩ := List.mem_map.mp hm
    obtain ⟨h2, hne⟩ := List.mem_filter.mp h1
    obtain ⟨i', hi', hiEq⟩ := List.mem_map.mp h2
    obtain ⟨rfl, hEq2⟩ := Prod.mk.inj hiEq
    have hne' : i' ≠ e := by intro he; subst he; dsimp only [e'] at hne; rw [if_pos hi'] at hne; simp at hne
    obtain ⟨hlt, hc⟩ := hmem_vs i' hi'
    exact ⟨i', hEq2.symm, hlt, hne', hc⟩
  have hbit := boxMasksFast_ok (am := am) (worldI_ok hz) _ fun a ha b hb => by
    obtain ⟨i, haEq, hi⟩ := hms a ha
    obtain ⟨j, hbEq, hj⟩ := hms b hb
    rw [haEq, hbEq]
    exact cutM_ok (worldI_ok hz) (bitIFast hi.1) (bitIFast hj.1) (hf i hi j hj)
  rw [eq] at hbit
  simp only [am, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hbit
  rcases hbit with rfl | rfl <;> simp

private theorem pairI_core {x y z e : ℕ} (hx : x < 175) (hy : y < 175) (hz : z < 175)
    (hxy : x ≠ y) (hle : x / 35 ≤ y / 35)
    (hf : ∀ i, SingleI x y e i → ∀ j, SingleI x y e j → fitsPt z (RI i) (RI j)) :
    z ∈ ({x, y} : Finset ℕ) := by
  let u := 35 - x % 35
  have hrot {i : ℕ} (hi : i < 175) : rot u i < 175 := rot_lt hi u
  have hne := (rot_inj u).ne hxy
  have ht : rot u x < rot u y := by unfold rot u at *; omega
  have htest : pairTestI (rot u x) (rot u y) = true := by
    have hl := hrot hx
    have hm : rot u x % 35 = 0 := by unfold rot u; omega
    have hp : rot u x = 0 ∨ rot u x = 35 ∨ rot u x = 70 ∨ rot u x = 105 ∨ rot u x = 140 := by omega
    let k : Fin 175 := ⟨rot u y, hrot hy⟩
    rcases hp with eq | eq | eq | eq | eq <;> rw [eq] at ht ⊢
    · exact (pI0 k).resolve_left ht.not_ge
    · exact (pI1 k).resolve_left ht.not_ge
    · exact (pI2 k).resolve_left ht.not_ge
    · exact (pI3 k).resolve_left ht.not_ge
    · exact (pI4 k).resolve_left ht.not_ge
  have lift (i : ℕ) (hi : SingleI (rot u x) (rot u y) (rot u e) i) :
      ∃ a, rot u a = i ∧ SingleI x y e a := by
    obtain ⟨hi, he, hc⟩ := hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (show i ∈ I.image (rot u) by rw [rot_range]; exact mem_range.mpr hi)
    have hset : ({x, y} : Finset ℕ).image (rot u) = {rot u x, rot u y} := by simp
    rw [← rotRI, ← hset, ← image_inter _ _ (rot_inj u), card_image_of_injective _ (rot_inj u)] at hc
    exact ⟨a, rfl, mem_range.mp ha, fun h => he (congrArg _ h), hc⟩
  have h' : rot u z ∈ ({rot u x, rot u y} : Finset ℕ) := by
    apply pairI_ok (hrot hz) htest (e := rot u e)
    intro i hi j hj
    obtain ⟨a, rfl, ha⟩ := lift i hi
    obtain ⟨b, rfl, hb⟩ := lift j hj
    rw [← rotRI, ← rotRI]
    have hf' := hf a ha b hb
    constructor
    · intro hd
      rw [← image_union]
      exact mem_image_of_mem _ (hf'.1 (disjoint_left.mpr fun t ht hs =>
        disjoint_left.mp hd (mem_image_of_mem _ ht) (mem_image_of_mem _ hs)))
    · intro hs
      have im (v : Finset ℕ) (t : ℕ) : rot u t ∈ v.image (rot u) ↔ t ∈ v := by
        simp [mem_image, (rot_inj u).eq_iff]
      have hs' : RI a ⊆ RI b := fun t ht => (im _ _).mp (hs ((im _ _).mpr ht))
      simp only [im]; exact hf'.2 hs'
  simpa only [mem_insert, mem_singleton, (rot_inj u).eq_iff] using h'

private theorem pairB13_test {x y : ℕ} (hx : x ∈ B13List) (hy : y ∈ D) : pairTestB13 x y = true := by
  rw [← dPt_image] at hy; obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  have hc : checkB13Pt x = true := by
    simp only [B13List, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.all_eq_true.mp b13_all_0 2 (by simp)
    · exact List.all_eq_true.mp b13_all_0 4 (by simp)
    · exact List.all_eq_true.mp b13_all_0 6 (by simp)
    · exact List.all_eq_true.mp b13_all_0 8 (by simp)
    · exact List.all_eq_true.mp b13_all_1 22 (by simp)
    · exact List.all_eq_true.mp b13_all_1 23 (by simp)
    · exact List.all_eq_true.mp b13_all_1 37 (by simp)
    · exact List.all_eq_true.mp b13_all_1 39 (by simp)
    · exact List.all_eq_true.mp b13_all_2 41 (by simp)
    · exact List.all_eq_true.mp b13_all_2 58 (by simp)
    · exact List.all_eq_true.mp b13_all_2 74 (by simp)
    · exact List.all_eq_true.mp b13_all_2 78 (by simp)
    · exact List.all_eq_true.mp b13_all_2 92 (by simp)
  exact List.all_eq_true.mp hc (dPt j) (dPt_mem_dPtsList j)

private theorem twice_ok {ps : List (ℕ × ℕ)} (h : twice ps = true) (e : ℕ) :
    ∃ z ∈ ps, avoids e z = true := by
  rcases ps with _ | ⟨z, zs⟩
  · contradiction
  simp only [twice, Bool.and_eq_true, List.any_eq_true] at h
  by_cases ha : e = z.1
  · obtain ⟨u, hu, hw⟩ := h.1; exact ⟨u, List.mem_cons_of_mem _ hu, ha.symm ▸ hw⟩
  by_cases hb : e = z.2
  · obtain ⟨u, hu, hw⟩ := h.2; exact ⟨u, List.mem_cons_of_mem _ hu, hb.symm ▸ hw⟩
  exact ⟨z, by simp, by simp [avoids, Ne.symm ha, Ne.symm hb]⟩

private theorem checkBucket_all {a b : ℕ} (ha : a < 44) (hb : b < 44)
    (hab : a ≤ b) (hne : a < 35 ∨ a < b) : checkBucket a b = true := by
  have hR : ∀ s n, checkBucketRange s n = true → ∀ x, s ≤ x → x < s + n → checkBucketFrom x = true := by
    intro s n hr x hs hx
    have := List.all_eq_true.mp hr (x - s) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_cancel' hs] at this
  have hFrom : checkBucketFrom a = true := by
    by_cases h0 : a < 4
    · exact hR 0 4 cb0 a (by omega) h0
    by_cases h1 : a < 8
    · exact hR 4 4 cb1 a (by omega) h1
    by_cases h2 : a < 12
    · exact hR 8 4 cb2 a (by omega) h2
    by_cases h3 : a < 16
    · exact hR 12 4 cb3 a (by omega) h3
    by_cases h4 : a < 21
    · exact hR 16 5 cb4 a (by omega) h4
    by_cases h5 : a < 26
    · exact hR 21 5 cb5 a (by omega) h5
    by_cases h6 : a < 31
    · exact hR 26 5 cb6 a (by omega) h6
    by_cases h7 : a < 35
    · exact hR 31 4 cb7 a (by omega) h7
    by_cases h8 : a < 40
    · exact hR 35 5 cb8 a (by omega) h8
    · exact hR 40 4 cb9 a (by omega) ha
  unfold checkBucketFrom at hFrom
  dsimp only at hFrom
  set bStart := if a < 35 then a else a + 1
  have hbs : bStart ≤ b := by unfold bStart; split_ifs <;> omega
  have hres := List.all_eq_true.mp hFrom (b - bStart) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_cancel' hbs] at hres

private def ClashK (B A : Finset ℕ) (e : ℕ) : Prop :=
  ∃ i < 177, i ≠ e ∧ ∃ j < 177, j ≠ e ∧
    (kRow i ∩ A).card = 1 ∧ (kRow j ∩ A).card = 1 ∧ Disjoint (kRow i ∩ B) (kRow j ∩ B)

private theorem optsK_spec {B : ℕ} (_hB : B &&& dMask = B) {A : List ℕ} (hAD : ∀ x ∈ A, x ∈ D)
    {r m : ℕ} (hm : (r, m) ∈ optsK B (maskList A) A) :
    r < 177 ∧ m = kMask r &&& B ∧ (kRow r ∩ A.toFinset).card = 1 := by
  simp only [optsK, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq, beq_iff_eq] at hm
  obtain ⟨x, hxA, r', ⟨hrcol, hbit⟩, hrr, hrm⟩ := hm
  subst hrr; subst hrm
  have hrlt : r' < 177 := by
    have hxlt : x < 175 := mem_range.mp (mem_sdiff.mp (hAD x hxA)).1
    have hc := List.all_eq_true.mp (List.all_eq_true.mp colsK_ok x (List.mem_range.mpr hxlt)) r' hrcol
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1
  refine ⟨hrlt, rfl, ?_⟩
  have heq : kRow r' ∩ A.toFinset = {x} := by
    ext y
    have hy := congrArg (fun n => n.testBit y = true) hbit
    simp only [Nat.testBit_and, Bool.and_eq_true, markList, Nat.testBit_two_pow, decide_eq_true_eq] at hy
    rw [mem_inter, kRow, decode, mem_filter, List.mem_toFinset, mem_singleton]
    constructor
    · rintro ⟨⟨_, hky⟩, hyA⟩; exact ((Iff.of_eq hy).mp ⟨hky, hyA⟩).symm
    · rintro rfl
      have h1 := (Iff.of_eq hy).mpr rfl
      exact ⟨⟨hAD _ hxA, h1.1⟩, h1.2⟩
  rw [heq, card_singleton]

private theorem disj_of_and_zero {B : ℕ} {i j : ℕ}
    (h0 : (kMask i &&& B) &&& (kMask j &&& B) = 0) :
    Disjoint (kRow i ∩ decode B) (kRow j ∩ decode B) := by
  apply disjoint_left.mpr; intro x hxi hxj
  have h1 := (mem_filter.mp (mem_inter.mp hxi).1).2
  have h2 := (mem_filter.mp (mem_inter.mp hxj).1).2
  have h3 := (mem_filter.mp (mem_inter.mp hxi).2).2
  have hb : ((kMask i &&& B) &&& (kMask j &&& B)).testBit x = true := by
    simp [Nat.testBit_and, h1, h2, h3]
  rw [h0] at hb; simp at hb

private theorem isosOf_spec {B : ℕ} (_hB : B &&& dMask = B) {x : ℕ} (hxD : x ∈ D)
    {r : ℕ} (hr : r ∈ isosOf B x) :
    r < 177 ∧ kRow r ∩ decode B = {x} := by
  obtain ⟨hcol, hbit⟩ := List.mem_filter.mp hr
  rw [beq_iff_eq] at hbit
  have hxlt : x < 175 := mem_range.mp (mem_sdiff.mp hxD).1
  have hrlt : r < 177 := by
    have hc := List.all_eq_true.mp (List.all_eq_true.mp colsK_ok x (List.mem_range.mpr hxlt)) r hcol
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
  refine ⟨hrlt, ?_⟩
  ext y
  have hy := congrArg (fun n => n.testBit y = true) hbit
  simp only [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hy
  rw [mem_inter, kRow, decode, decode, mem_filter, mem_filter, mem_singleton]
  constructor
  · rintro ⟨⟨_, hky⟩, ⟨_, hBy⟩⟩; exact ((Iff.of_eq hy).mp ⟨hky, hBy⟩).symm
  · rintro rfl; have h1 := (Iff.of_eq hy).mpr rfl; exact ⟨⟨hxD, h1.1⟩, ⟨hxD, h1.2⟩⟩

private theorem clash_bucket {a b : ℕ} (ha : a < 44) (hb : b < 44) (hab : a ≤ b) (hne : a < 35 ∨ a < b)
    {A : Finset ℕ} (hA : A ⊆ genRow a ∪ genRow b) (hc : 1 < A.card) (e : ℕ)
    (hlight : ∀ x ∈ A, ∀ r < 177, kRow r ∩ (genRow a ∪ genRow b) = {x} → r = e) :
    ClashK (genRow a ∪ genRow b) A e := by
  let B := genMask a ||| genMask b
  have hga : genMask a &&& dMask = genMask a := by unfold genMask; split_ifs <;> exact kMask_sub (by omega)
  have hgb : genMask b &&& dMask = genMask b := by unfold genMask; split_ifs <;> exact kMask_sub (by omega)
  have hBsub : B &&& dMask = B := by
    apply Nat.eq_of_testBit_eq; intro x
    have e1 := congrArg (fun n => n.testBit x) hga
    have e2 := congrArg (fun n => n.testBit x) hgb
    simp only [B, Nat.testBit_and, Nat.testBit_or] at e1 e2 ⊢
    cases ha1 : (genMask a).testBit x <;> cases hb1 : (genMask b).testBit x <;> cases hd1 : dMask.testBit x <;>
      simp_all
  have hBdec : decode B = genRow a ∪ genRow b := by
    ext x; simp only [decode, genRow, B, mem_filter, mem_union, Nat.testBit_or, Bool.or_eq_true]; tauto
  rw [← hBdec] at hA hlight ⊢
  have hchk := checkBucket_all ha hb hab hne
  unfold checkBucket at hchk
  simp only [Bool.and_eq_true] at hchk
  let pts := dPtsList.filter fun x => B.testBit x
  have hpts_mem (x : ℕ) : x ∈ pts ↔ x ∈ decode B := by
    simp only [pts, List.mem_filter, decode, mem_filter]
    constructor
    · rintro ⟨hx, hb⟩
      have hxD : x ∈ D := by
        rw [← dPt_image]
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        have hk' : k < 171 := by
          have : dPtsList.length = 171 := by decide +kernel
          omega
        exact mem_image.mpr ⟨⟨k, hk'⟩, mem_univ _, by
          change dPtsArr[k]! = dPtsList[k]
          have hsz : k < dPtsArr.size := by rw [dPtsArr_size]; exact hk'
          simp [dPtsList, hsz]⟩
      exact ⟨hxD, hb⟩
    · rintro ⟨hxD, hb⟩
      rw [← dPt_image] at hxD; obtain ⟨j, _, rfl⟩ := mem_image.mp hxD
      exact ⟨dPt_mem_dPtsList j, hb⟩
  let tagged := pts.map fun x => (x, isosOf B x)
  let uniso := (tagged.filter fun p => p.2.isEmpty).map Prod.fst
  let once := tagged.filterMap fun p => match p.2 with | [r] => some (p.1, r) | _ => none
  have hA_sub_D : ∀ x ∈ A, x ∈ D := fun x hx => (mem_filter.mp (hA hx)).1
  have hA_isos (x : ℕ) (hx : x ∈ A) : isosOf B x = [] ∨ isosOf B x = [e] := by
    have hxB : x ∈ decode B := hA hx
    have hxD : x ∈ D := (mem_filter.mp hxB).1
    have hall : ∀ r ∈ isosOf B x, r = e := fun r hr => by
      obtain ⟨hrlt, heq⟩ := isosOf_spec hBsub hxD hr
      exact hlight x hx r hrlt heq
    have hnd_col : (colsK x).Nodup :=
      of_decide_eq_true (List.all_eq_true.mp colsK_nodup x (List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hxD).1)))
    have hnd_iso : (isosOf B x).Nodup := hnd_col.filter _
    cases hiso : isosOf B x with
    | nil => exact .inl rfl
    | cons r1 rs =>
      have hr1 : r1 = e := hall r1 (by simp [hiso])
      cases rs with
      | nil => exact .inr (by rw [hr1])
      | cons r2 rs' =>
        have hr2 : r2 = e := hall r2 (by simp [hiso])
        rw [hiso, hr1, hr2] at hnd_iso
        simp at hnd_iso
  let t := uniso.filter fun x => decide (x ∈ A)
  let s := ((once.filter fun p => p.2 == e).map Prod.fst).filter fun x => decide (x ∈ A)
  have ht_sub : t ∈ uniso.sublists := List.mem_sublists.mpr List.filter_sublist
  have hts_eq : (t ++ s).toFinset = A := by
    ext x
    simp only [List.mem_toFinset, List.mem_append, t, s, List.mem_filter, decide_eq_true_eq,
      uniso, once, tagged, List.mem_map, List.mem_filterMap, beq_iff_eq]
    constructor
    · rintro (⟨_, hxA⟩ | ⟨_, hxA⟩) <;> exact hxA
    · intro hxA
      have hxpts : x ∈ pts := (hpts_mem x).mpr (hA hxA)
      rcases hA_isos x hxA with h0 | h1
      · left; exact ⟨⟨(x, []), ⟨⟨x, hxpts, by rw [h0]⟩, rfl⟩, rfl⟩, hxA⟩
      · right; exact ⟨⟨(x, e), ⟨⟨(x, [e]), ⟨x, hxpts, by rw [h1]⟩, rfl⟩, rfl⟩, rfl⟩, hxA⟩
  have hts_D : ∀ x ∈ t ++ s, x ∈ D := fun x hx => hA_sub_D x (by rw [← hts_eq]; exact List.mem_toFinset.mpr hx)
  by_cases hsEmpty : s.isEmpty
  · have hsNil : s = [] := List.isEmpty_iff.mp hsEmpty
    have ht_eq : t.toFinset = A := by simpa [hsNil] using hts_eq
    have ht_len : 2 ≤ t.length := lt_of_lt_of_le (ht_eq.symm ▸ hc) (List.toFinset_card_le t)
    have htw := List.all_eq_true.mp hchk.1 t ht_sub
    simp only [show ¬ t.length < 2 from by omega, decide_false, Bool.false_or] at htw
    obtain ⟨⟨i, j⟩, hmem, hav⟩ := twice_ok htw e
    simp only [conflictsK, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq, beq_iff_eq] at hmem
    obtain ⟨⟨i', mi⟩, hi_opt, ⟨j', mj⟩, ⟨hj_opt, hdisj⟩, rfl, rfl⟩ := hmem
    simp only [avoids, Bool.and_eq_true, bne_iff_ne] at hav
    obtain ⟨hi_lt, rfl, hi_c⟩ := optsK_spec hBsub (fun x hx => hts_D x (by simp [hx])) hi_opt
    obtain ⟨hj_lt, rfl, hj_c⟩ := optsK_spec hBsub (fun x hx => hts_D x (by simp [hx])) hj_opt
    rw [ht_eq] at hi_c hj_c
    exact ⟨i', hi_lt, hav.1, j', hj_lt, hav.2, hi_c, hj_c, disj_of_and_zero hdisj⟩
  · obtain ⟨x0, xs', hs_cons⟩ := List.exists_cons_of_ne_nil (mt List.isEmpty_iff.mpr hsEmpty)
    have hx0 : x0 ∈ s := by rw [hs_cons]; simp
    have he_es : e ∈ (once.map Prod.snd).dedup := by
      rw [List.mem_dedup]
      simp only [s, List.mem_filter, List.mem_map, beq_iff_eq] at hx0
      obtain ⟨⟨⟨y, r⟩, ⟨hyo, hre⟩, _⟩, _⟩ := hx0
      subst hre
      exact List.mem_map.mpr ⟨(y, r), hyo, rfl⟩
    have hE1 := List.all_eq_true.mp hchk.2 e he_es
    have hs_sub : s ∈ ((once.filter fun p => p.2 == e).map Prod.fst).sublists :=
      List.mem_sublists.mpr List.filter_sublist
    have hE1s := List.all_eq_true.mp hE1 s hs_sub
    simp only [hsEmpty, Bool.false_or] at hE1s
    have hE2 := List.all_eq_true.mp hE1s t ht_sub
    have hlen : 2 ≤ (t ++ s).length := lt_of_lt_of_le (hts_eq.symm ▸ hc) (List.toFinset_card_le (t ++ s))
    simp only [show ¬ (t ++ s).length < 2 from by omega, decide_false, Bool.false_or] at hE2
    unfold hasDisjAvoid at hE2
    simp only [List.any_eq_true, List.mem_filter, bne_iff_ne, beq_iff_eq] at hE2
    obtain ⟨⟨i, mi⟩, ⟨hi_opt, hi_ne⟩, ⟨j, mj⟩, ⟨hj_opt, hj_ne⟩, hdisj⟩ := hE2
    obtain ⟨hi_lt, rfl, hi_c⟩ := optsK_spec hBsub hts_D hi_opt
    obtain ⟨hj_lt, rfl, hj_c⟩ := optsK_spec hBsub hts_D hj_opt
    rw [hts_eq] at hi_c hj_c
    exact ⟨i, hi_lt, hi_ne, j, hj_lt, hj_ne, hi_c, hj_c, disj_of_and_zero hdisj⟩

noncomputable section
open scoped Classical

private theorem restrict_sum {B C : Finset ℕ} (hb : B ⊆ D) {d : ℕ → ℝ} (hc : diff d ⊆ C) :
    ∑ x ∈ B ∩ C, d x = ∑ x ∈ B, d x :=
  sum_subset inter_subset_left fun _ hx hout => by_contra fun hn =>
    hout (mem_inter.mpr ⟨hx, hc (mem_filter.mpr ⟨hb hx, hn⟩)⟩)

private theorem one_nonzero {B : Finset ℕ} (hb : B ⊆ D) {d : ℕ → ℝ} (hc : (B ∩ diff d).card = 1) :
    ∑ x ∈ B, d x ≠ 0 := by
  obtain ⟨x, hx⟩ := card_eq_one.mp hc
  have h : x ∈ diff d := (mem_inter.mp (show x ∈ B ∩ diff d by rw [hx]; simp)).2
  rw [← restrict_sum hb (Subset.rfl : diff d ⊆ diff d), hx, sum_singleton]
  exact (mem_filter.mp h).2

private theorem iso_bal {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d) {i : ℕ} (hi : i < 177)
    (hne : i ≠ e) (hc : (kRow i ∩ diff d).card = 1) : Half m (kRow i) := by
  apply h.bal
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne, mem_range.mpr hi⟩, ?_⟩
  exact one_nonzero (kRow_sub i) hc

private theorem bind_half {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d) {A B : Finset ℕ}
    (ha : A ⊆ D) (hb : B ⊆ D) (u : Half m A) (v : Half m B) {z : ℕ} (hz : z ∈ live m) :
    fitsPt z A B := by
  refine ⟨fun hd => full_half h ha hb u v hd hz, fun hs => ?_⟩
  apply or_iff_not_imp_left.mpr
  intro hzb
  exact vanish h hs hb (by unfold Half at u v; linarith) hz (not_not.mp hzb)

private theorem restrict_bal {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d) {A B : Finset ℕ}
    (ha : A ⊆ D) (hs : live m ⊆ B) (hi : Half m A) : Half m (A ∩ B) := by
  have eq : ∑ y ∈ A ∩ B, m y = ∑ y ∈ A, m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (ha hy))
    exact hout (mem_inter.mpr ⟨hy, hs (mem_filter.mpr ⟨ha hy, hpos⟩)⟩)
  rw [Half, eq]; exact hi

private theorem pair_bad_B13 {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d)
    {x y : ℕ} (hxy : diff d = {x, y}) (ne : x ≠ y) (hxB : x ∈ B13List) : False := by
  have hxD : x ∈ D := diff_in d (by simp [hxy])
  have hyD : y ∈ D := diff_in d (by simp [hxy])
  have htest := pairB13_test hxB hyD
  unfold pairTestB13 at htest
  simp only [show (x == y) = false from beq_false_of_ne ne, Bool.false_eq_true, ↓reduceIte] at htest
  let am := 2 ^ x ||| 2 ^ y
  let vs := ((colsK x).filter fun i => (kMask i &&& am) == 2 ^ x) ++
            ((colsK y).filter fun i => (kMask i &&& am) == 2 ^ y)
  let e' := if e ∈ vs then e else 177
  have he' : e' ∈ 177 :: vs := by unfold e'; split <;> simp_all
  let ms := ((vs.map fun i => (i, kMask i)).filter fun p => p.1 != e').map Prod.snd
  have hbox2 : box2 ms am = true := List.all_eq_true.mp htest e' he'
  have hms_half (a : ℕ) (ha : a ∈ ms) : ∃ i < 177, a = kMask i ∧ Half m (kRow i) := by
    obtain ⟨⟨i, m'⟩, h1, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h2, hne⟩ := List.mem_filter.mp h1
    obtain ⟨i', hi', hiEq⟩ := List.mem_map.mp h2
    obtain ⟨rfl, hEq2⟩ := Prod.mk.inj hiEq
    have hne' : i' ≠ e := by intro he; subst he; dsimp only [e'] at hne; rw [if_pos hi'] at hne; simp at hne
    have hcol_lt (u : ℕ) (huD : u ∈ D) (hcol : i' ∈ colsK u) : i' < 177 := by
      have hc := List.all_eq_true.mp (List.all_eq_true.mp colsK_ok u
        (List.mem_range.mpr (mem_range.mp (mem_sdiff.mp huD).1))) i' hcol
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
    have iso_xy (u : ℕ) (huD : u ∈ D) (hcol : i' ∈ colsK u) (hbit : kMask i' &&& am = 2 ^ u) :
        i' < 177 ∧ Half m (kRow i') := by
      have hlt := hcol_lt u huD hcol
      refine ⟨hlt, iso_bal h hlt hne' ?_⟩
      have heq : kRow i' ∩ {x, y} = {u} := by
        ext t
        have ht := congrArg (fun n => n.testBit t = true) hbit
        simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true,
          Nat.testBit_two_pow, decide_eq_true_eq, am] at ht
        rw [mem_inter, kRow, decode, mem_filter, mem_insert, mem_singleton, mem_singleton]
        constructor
        · rintro ⟨⟨_, hkt⟩, htxy⟩
          exact ((Iff.of_eq ht).mp ⟨hkt, by rcases htxy with rfl | rfl <;> simp⟩).symm
        · rintro rfl
          have h1 := (Iff.of_eq ht).mpr rfl
          exact ⟨⟨huD, h1.1⟩, by rcases h1.2 with h1' | h1' <;> simp [h1']⟩
      rw [hxy, heq, card_singleton]
    rcases List.mem_append.mp hi' with h1 | h2
    · obtain ⟨hc, hb⟩ := List.mem_filter.mp h1
      obtain ⟨hlt, hh⟩ := iso_xy x hxD hc (beq_iff_eq.mp hb)
      exact ⟨i', hlt, hEq2.symm, hh⟩
    · obtain ⟨hc, hb⟩ := List.mem_filter.mp h2
      obtain ⟨hlt, hh⟩ := iso_xy y hyD hc (beq_iff_eq.mp hb)
      exact ⟨i', hlt, hEq2.symm, hh⟩
  have hS1_live : live m ⊆ decode (boxMasksFast dMask am ms) := by
    intro z hz
    have hzD : z ∈ D := live_in m hz
    refine mem_filter.mpr ⟨hzD, boxMasksFast_ok (am := am) ((dMask_testBit z).mpr hzD) ms fun a ha b hb => ?_⟩
    obtain ⟨i, hi, haEq, hhi⟩ := hms_half a ha
    obtain ⟨j, hj, hbEq, hhj⟩ := hms_half b hb
    rw [haEq, hbEq]
    exact cutM_ok ((dMask_testBit z).mpr hzD)
      (fun t => ⟨fun ht => mem_filter.mpr ⟨by
          by_contra hnot; rw [clean_bit_false (kMask_sub hi) hnot] at ht; simp at ht, ht⟩,
        fun ht => (mem_filter.mp ht).2⟩)
      (fun t => ⟨fun ht => mem_filter.mpr ⟨by
          by_contra hnot; rw [clean_bit_false (kMask_sub hj) hnot] at ht; simp at ht, ht⟩,
        fun ht => (mem_filter.mp ht).2⟩)
      (bind_half h (kRow_sub i) (kRow_sub j) hhi hhj hz)
  have hfinal : live m ⊆ {x, y} := by
    unfold box2 at hbox2
    dsimp only at hbox2
    split_ifs at hbox2 with h1
    · rw [beq_iff_eq] at h1
      intro z hz
      have hbit := (mem_filter.mp (hS1_live hz)).2
      rw [h1] at hbit
      simp only [am, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hbit
      rcases hbit with rfl | rfl <;> simp
    · rw [beq_iff_eq] at hbox2
      set s1 := boxMasksFast dMask am ms
      intro z hz
      have hzS1 : s1.testBit z = true := (mem_filter.mp (hS1_live hz)).2
      have hbit : (boxMasksFast s1 am (ms.map (· &&& s1))).testBit z = true := by
        apply boxMasksFast_ok (am := am) hzS1
        intro a' ha' b' hb'
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
        obtain ⟨i, hi, haEq, hhi⟩ := hms_half a ha
        obtain ⟨j, hj, hbEq, hhj⟩ := hms_half b hb
        rw [haEq, hbEq]
        have hbi (k : ℕ) (hk : k < 177) (t : ℕ) : (kMask k &&& s1).testBit t = true ↔ t ∈ kRow k ∩ decode s1 := by
          rw [Nat.testBit_and, Bool.and_eq_true, mem_inter, kRow, decode, decode, mem_filter, mem_filter]
          constructor
          · rintro ⟨h1, h2⟩
            have htD : t ∈ D := by
              by_contra hnot; rw [clean_bit_false (kMask_sub hk) hnot] at h1; simp at h1
            exact ⟨⟨htD, h1⟩, ⟨htD, h2⟩⟩
          · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
        exact cutM_ok hzS1 (hbi i hi) (hbi j hj)
          (bind_half h (inter_subset_left.trans (kRow_sub i)) (inter_subset_left.trans (kRow_sub j))
            (restrict_bal h (kRow_sub i) hS1_live hhi) (restrict_bal h (kRow_sub j) hS1_live hhj) hz)
      rw [hbox2] at hbit
      simp only [am, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hbit
      rcases hbit with rfl | rfl <;> simp
  have le := h.size.trans (card_le_card hfinal)
  rw [card_pair ne] at le; omega

private theorem pair_bad_outer {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d)
    {x y : ℕ} (hxy : diff d = {x, y}) (ne : x ≠ y) (hle : x / 35 ≤ y / 35)
    (hxO : x ∉ B13List) (hyO : y ∉ B13List) : False := by
  have hxD : x ∈ D := diff_in d (by simp [hxy])
  have hyD : y ∈ D := diff_in d (by simp [hxy])
  have hxlt : x < 175 := mem_range.mp (mem_sdiff.mp hxD).1
  have hylt : y < 175 := mem_range.mp (mem_sdiff.mp hyD).1
  let eOrig := if e < 168 then origId e else 175
  have hsub : live m ⊆ {x, y} := by
    intro z hz
    have hzD : z ∈ D := live_in m hz
    have hzlt : z < 175 := mem_range.mp (mem_sdiff.mp hzD).1
    apply pairI_core (e := eOrig) hxlt hylt hzlt ne hle
    have one (r : ℕ) (hr : SingleI x y eOrig r) :
        ∃ idx < 168, kRow idx = RI r ∩ D ∧ Half m (kRow idx) := by
      obtain ⟨hrlt, hrne, hrc⟩ := hr
      have hbad := List.all_eq_true.mp bad0_in_B13 r (List.mem_range.mpr hrlt)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbad
      have hgood : origToIdx r < 168 ∧ origId (origToIdx r) = r := by
        refine hbad.resolve_right fun hB => ?_
        obtain ⟨u, hu⟩ := card_eq_one.mp hrc
        have huM : u ∈ RI r ∩ {x, y} := by rw [hu]; simp
        obtain ⟨huR, huXY⟩ := mem_inter.mp huM
        have hult : u < 175 := mem_range.mp (mem_filter.mp huR).1
        have h1 := List.all_eq_true.mp hB u (List.mem_range.mpr hult)
        have hbit : (rbIFast r).testBit u = true := (bitIFast hrlt u).mpr huR
        simp only [hbit, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at h1
        simp only [mem_insert, mem_singleton] at huXY
        rcases huXY with rfl | rfl
        · exact hxO h1
        · exact hyO h1
      let idx := origToIdx r
      have hidx_lt : idx < 168 := hgood.1
      have hidx_ne : idx ≠ e := by
        intro heq; subst heq; apply hrne
        unfold eOrig; simp only [hidx_lt, ite_true]; exact hgood.2.symm
      have hkm : kMask idx = rawMask r := by
        have hm := masks_clean; simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hm
        have := (hm.1.2 idx (List.mem_range.mpr hidx_lt)).2
        rwa [hgood.2] at this
      have hkEq : kRow idx = RI r ∩ D := by
        rw [kRow, hkm, ← rowDef_eq_decode hrlt]
        ext t; simp only [rowDef, RI, mem_inter, mem_filter, ← hitBool_iff]
        constructor
        · rintro ⟨htD, hhit⟩; exact ⟨⟨(mem_sdiff.mp htD).1, hhit⟩, htD⟩
        · rintro ⟨⟨_, hhit⟩, htD⟩; exact ⟨htD, hhit⟩
      have hcard1 : (kRow idx ∩ diff d).card = 1 := by
        rw [hkEq, hxy]
        have : RI r ∩ D ∩ {x, y} = RI r ∩ {x, y} := by
          rw [inter_assoc, show D ∩ ({x, y} : Finset ℕ) = {x, y} from
            inter_eq_right.mpr (by simp [insert_subset_iff, hxD, hyD])]
        rw [this, hrc]
      exact ⟨idx, hidx_lt, hkEq, iso_bal h (by omega) hidx_ne hcard1⟩
    intro i hi j hj
    obtain ⟨ii, _, hei, hhi⟩ := one i hi
    obtain ⟨jj, _, hej, hhj⟩ := one j hj
    have hbf := bind_half h (kRow_sub ii) (kRow_sub jj) hhi hhj hz
    constructor
    · intro hd
      have hd' : Disjoint (kRow ii) (kRow jj) := by
        rw [hei, hej]; exact hd.mono inter_subset_left inter_subset_left
      have hu := hbf.1 hd'
      rw [hei, hej] at hu
      exact union_subset_union inter_subset_left inter_subset_left hu
    · intro hs
      have hs' : kRow ii ⊆ kRow jj := by
        rw [hei, hej]; exact inter_subset_inter hs Subset.rfl
      rcases hbf.2 hs' with h1 | h1
      · left; intro hzR; exact h1 (by rw [hej]; exact mem_inter.mpr ⟨hzR, hzD⟩)
      · right; rw [hei] at h1; exact (mem_inter.mp h1).1
  have le := h.size.trans (card_le_card hsub)
  rw [card_pair ne] at le; omega

private theorem many_diff {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d) (ex : (diff d).Nonempty) :
    3 ≤ (diff d).card := by
  have lo := card_pos.mpr ex
  have neq : (diff d).card ≠ 1 := by
    intro one
    exact one_nonzero Subset.rfl (by rw [inter_eq_right.mpr (diff_in d), one]) h.zeroSum
  by_contra lt
  obtain ⟨x, y, hn, hxy⟩ := card_eq_two.mp (show (diff d).card = 2 by omega)
  by_cases hx : x ∈ B13List
  · exact pair_bad_B13 h hxy hn hx
  by_cases hy : y ∈ B13List
  · rw [pair_comm] at hxy; exact pair_bad_B13 h hxy (Ne.symm hn) hy
  rcases le_total (x / 35) (y / 35) with hle | hle
  · exact pair_bad_outer h hxy hn hle hx hy
  · rw [pair_comm] at hxy; exact pair_bad_outer h hxy (Ne.symm hn) hle hy hx

private def light (m d : ℕ → ℝ) : Finset ℕ := (diff d).filter fun x => ¬ Half m {x}

private theorem bright_unique {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d)
    {x y : ℕ} (hx : x ∈ diff d) (hy : y ∈ diff d) (u : Half m {x}) (v : Half m {y}) : x = y := by
  by_contra ne
  have hc := h.size.trans (card_le_card (full_half h (singleton_subset_iff.mpr (diff_in d hx))
    (singleton_subset_iff.mpr (diff_in d hy)) u v (by simpa using ne)))
  simp [card_pair ne] at hc

private theorem light_size {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d) (hd : 3 ≤ (diff d).card) :
    1 < (light m d).card := by
  have hsub : light m d ⊆ diff d := filter_subset _ _
  have one : (diff d \ light m d).card ≤ 1 := by
    apply card_le_one.mpr; intro x hx y hy
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx; obtain ⟨hy, hm⟩ := mem_sdiff.mp hy
    exact bright_unique h hx hy (by_contra fun e => hn (mem_filter.mpr ⟨hx, e⟩))
      (by_contra fun e => hm (mem_filter.mpr ⟨hy, e⟩))
  have := card_sdiff_add_card_eq_card hsub; omega

private theorem expose_light {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d)
    {B : Finset ℕ} (hs : live m ⊆ B) (x : ℕ) (hx : x ∈ light m d)
    (r : ℕ) (hr : r < 177) (he : kRow r ∩ B = {x}) : r = e := by
  by_contra ne
  obtain ⟨hxd, hl⟩ := mem_filter.mp hx
  have hxr : x ∈ kRow r := (mem_inter.mp (show x ∈ kRow r ∩ B by rw [he]; simp)).1
  have hh : kRow r ∩ diff d = {x} := by
    apply Subset.antisymm
    · rw [← he]; exact inter_subset_inter Subset.rfl (h.incl.trans hs)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hxr, hxd⟩)
  have bal := iso_bal h hr ne (by rw [hh, card_singleton])
  have hrb := restrict_bal h (kRow_sub r) hs bal
  rw [he] at hrb; exact hl hrb

private theorem no_bright {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d) (hc : 1 < (light m d).card)
    {i : ℕ} (hi : i < 177) (hne : i ≠ e) (one : (kRow i ∩ light m d).card = 1)
    {y : ℕ} (hy : y ∈ diff d) (hy' : Half m {y}) (out : y ∉ kRow i) : False := by
  have eq : kRow i ∩ diff d = kRow i ∩ light m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z hz; obtain ⟨hr, hd⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hr, mem_filter.mpr ⟨hd, fun u => out ((bright_unique h hd hy u hy') ▸ hr)⟩⟩
  have hh := iso_bal h hi hne (by rw [eq, one])
  have sub := full_half h (kRow_sub i) (singleton_subset_iff.mpr (diff_in d hy)) hh hy' (by simpa using out)
  have inc : light m d ⊆ kRow i := by
    intro z hz; obtain ⟨hd, hn⟩ := mem_filter.mp hz
    rcases mem_union.mp (sub (h.incl hd)) with hr | hr
    · exact hr
    · rw [mem_singleton.mp hr] at hn; exact (hn hy').elim
  rw [inter_eq_right.mpr inc] at one; omega

theorem recover_bucket {e a b : ℕ} {m d : ℕ → ℝ} (h : Scene e m d)
    (ha : a < 44) (hb : b < 44) (hab : a ≤ b) (hne : a < 35 ∨ a < b)
    (hs : live m ⊆ genRow a ∪ genRow b) : ∀ x ∈ D, d x = 0 := by
  intro x hx
  by_contra hn
  have hc := many_diff h ⟨x, mem_filter.mpr ⟨hx, hn⟩⟩
  have hlt := light_size h hc
  have sub := h.incl.trans hs
  obtain ⟨i, hi, ie, j, hj, je, oi, oj, ds⟩ :=
    clash_bucket ha hb hab hne ((filter_subset ..).trans sub) hlt e (expose_light h hs)
  have hd : diff d = light m d := by
    refine Subset.antisymm ?_ (filter_subset ..)
    intro y hy
    refine mem_filter.mpr ⟨hy, fun u => ?_⟩
    by_cases iy : y ∈ kRow i
    · apply no_bright h hlt hj je oj hy u
      exact fun jy => disjoint_left.mp ds (mem_inter.mpr ⟨iy, sub hy⟩) (mem_inter.mpr ⟨jy, sub hy⟩)
    · exact no_bright h hlt hi ie oi hy u iy
  change (kRow i ∩ light m d).card = 1 at oi
  change (kRow j ∩ light m d).card = 1 at oj
  rw [← hd] at oi oj
  have hh := full_half h (inter_subset_left.trans (kRow_sub i)) (inter_subset_left.trans (kRow_sub j))
    (restrict_bal h (kRow_sub i) hs (iso_bal h hi ie oi))
    (restrict_bal h (kRow_sub j) hs (iso_bal h hj je oj)) ds
  have le : diff d ⊆ (kRow i ∩ diff d) ∪ (kRow j ∩ diff d) := by
    intro z hz
    rcases mem_union.mp (hh (h.incl hz)) with hi' | hj'
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi').1, hz⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hj').1, hz⟩)
  have le' := (hc.trans (card_le_card le)).trans (card_union_le _ _)
  omega

end
end Conjectures.TriangleLogSaving.Jg05Proof
