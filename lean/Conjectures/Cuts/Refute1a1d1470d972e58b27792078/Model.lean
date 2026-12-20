import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Colors

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dango1997, Goldbach Conjectures.Cuts.Refute95d5d7f9e06a48230a28a516
-- (commit d4664dbc5488150a6a9c23c28d1ebe03d209e3f7), based on the construction
-- of Jie Ma and Ziyuan Zhao. The color on a loop is kept for cloning.
namespace ScarLift
open Finset
open scoped BigOperators Classical

def slot (n d x y : ℕ) : Prop :=
  ∃ i : Fin d, (x*d+i.val) % n = y

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem slot_index_unique (n d x : ℕ) (h : d ≤ n) (i j : Fin d)
    (hh : (x*d+i.val) % n = (x*d+j.val) % n) : i = j := by
  apply Fin.ext
  have hm : x*d+i.val ≡ x*d+j.val [MOD n] := hh
  have hm' := Nat.ModEq.add_left_cancel' (x*d) hm
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (i.isLt.trans_le h),
    Nat.mod_eq_of_lt (j.isLt.trans_le h)] using hm'

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem row_slots (n d x : ℕ) (hn : 0 < n) (hd : d ≤ n) :
    ((univ : Finset (Fin n)).filter (fun y => slot n d x y.val)).card = d := by
  classical
  suffices H : (univ : Finset (Fin d)).card =
      ((univ : Finset (Fin n)).filter (fun y => slot n d x y.val)).card by
    simpa using H.symm
  apply Finset.card_bij (fun i _ => ⟨(x*d+i.val) % n,Nat.mod_lt _ hn⟩)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,⟨i,rfl⟩⟩
  · intro i hi j hj he
    exact slot_index_unique n d x hd i j (congrArg Fin.val he)
  · intro y hy
    obtain ⟨j,hj⟩ := (mem_filter.mp hy).2
    exact ⟨j,mem_univ _,Fin.ext hj⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem slot_bound (n a b y j : ℕ) (hn : 0 < n) (hb : b < n) (hy : y < n) :
    n*j+y < n*a+b ↔ j < a + (if y < b then 1 else 0) := by
  rcases lt_trichotomy j a with h|h|h
  · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    split <;> omega
  · subst j
    split <;> omega
  · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    split <;> omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem column_slots (m n d a b : ℕ) (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (ha : m*d = n*a+b) (hb : b < n) (y : Fin n) :
    ((univ : Finset (Fin m)).filter (fun x => slot n d x.val y.val)).card =
      a + (if y.val < b then 1 else 0) := by
  classical
  let K := a + (if y.val < b then 1 else 0)
  have hB (j : ℕ) : n*j+y.val < m*d ↔ j < K := by
    rw [ha]; exact slot_bound n a b y.val j hn hb y.isLt
  let f (j : Fin K) : Fin m :=
    ⟨(n*j.val+y.val)/d, (Nat.div_lt_iff_lt_mul hd).mpr ((hB j.val).mpr j.isLt)⟩
  have hf (j : Fin K) : (f j).val*d+((n*j.val+y.val) % d) = n*j.val+y.val := by
    exact (by simpa [f, Nat.mul_comm] using Nat.div_add_mod (n*j.val+y.val) d)
  rw [show a + (if y.val < b then 1 else 0) = K from rfl, ← Fintype.card_fin K, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun j _ => f j)
  · intro j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,⟨⟨(n*j.val+y.val) % d,Nat.mod_lt _ hd⟩,?_⟩⟩
    rw [hf,Nat.mul_add_mod,Nat.mod_eq_of_lt y.isLt]
  · intro i hi j hj he
    have hu := hf i
    have hv := hf j
    have hm (k : Fin K) : ((f k).val*d+((n*k.val+y.val) % d)) % n = y.val := by
      rw [hf,Nat.mul_add_mod,Nat.mod_eq_of_lt y.isLt]
    let ei : Fin d := ⟨(n*i.val+y.val) % d,Nat.mod_lt _ hd⟩
    let ej : Fin d := ⟨(n*j.val+y.val) % d,Nat.mod_lt _ hd⟩
    have hs : ei = ej := by
      apply slot_index_unique n d (f i).val hdn
      change ((f i).val*d+((n*i.val+y.val) % d)) % n =
        ((f i).val*d+((n*j.val+y.val) % d)) % n
      nth_rw 2 [he]
      rw [hm,hm]
    have hsval : (n*i.val+y.val) % d = (n*j.val+y.val) % d := congrArg Fin.val hs
    rw [he, hsval] at hu
    have hmul : n*i.val = n*j.val := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn hmul)
  · intro x hx
    obtain ⟨i, hi⟩ := (mem_filter.mp hx).2
    let X := x.val*d+i.val
    have hX : X < m*d := by
      have hle := Nat.mul_le_mul_right d (Nat.succ_le_of_lt x.isLt)
      rw [Nat.succ_mul] at hle
      have := i.isLt
      dsimp [X]
      omega
    have eq : n*(X/n)+y.val = X := by
      have h := Nat.div_add_mod X n
      change X % n = y.val at hi
      rwa [hi] at h
    let j : Fin K := ⟨X/n, (hB _).mp (by rwa [eq])⟩
    refine ⟨j,mem_univ _,Fin.ext ?_⟩
    change (n*(X/n)+y.val)/d = x.val
    rw [eq]
    change (x.val*d+i.val)/d = x.val
    rw [Nat.mul_comm x.val d, Nat.add_comm (d*x.val), Nat.add_mul_div_left _ _ hd,
      Nat.div_eq_of_lt i.isLt, Nat.zero_add]

def size : Cls → ℕ :=
  ![3600,3600,3600,182399000000,91200,182399,182398715601,18000,34800,42000,18000,34800,42000]

abbrev Tv := Σ i : Cls, Fin (size i)

abbrev halfOrder : ℕ := 182399094800
abbrev shortfall : ℕ := 42571977600

def slotLow (i j : ℕ) (x y : ℕ) : Prop :=
  match i, j with
  | 3, 5 => slot 182399 91200 x y
  | 5, 6 => slot 182398715601 91198624401 x y
  | 7, 9 | 10, 12 => slot 42000 25200 x y
  | _, _ => False

def freeR (i j : Cls) (x y : ℕ) : Prop :=
  if i = j then False else
  if i < j then slotLow i.val j.val x y else slotLow j.val i.val y x

def blockR (i j : Cls) (x y : ℕ) : Prop :=
  if (redMask i).testBit j.val then True else
  if (freeMask i).testBit j.val then freeR i j x y else False

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem red_mask_sym (i j : Cls) :
    (redMask i).testBit j.val = (redMask j).testBit i.val := by
  have hh : ∀ i j : Cls, (redMask i).testBit j.val = (redMask j).testBit i.val := by decide +kernel
  exact hh i j

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem free_mask_sym (i j : Cls) :
    (freeMask i).testBit j.val = (freeMask j).testBit i.val := by
  have hh : ∀ i j : Cls, (freeMask i).testBit j.val = (freeMask j).testBit i.val := by decide +kernel
  exact hh i j

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem free_color_sym (i j : Cls) (x y : ℕ) : freeR i j x y ↔ freeR j i y x := by
  obtain h|h|h := lt_trichotomy i j
  · simp [freeR,h,h.ne,h.ne.symm,h.not_gt]
  · simp [freeR,h]
  · simp [freeR,h,h.ne,h.ne.symm,h.not_gt]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem order_Tv : Fintype.card Tv = 2*halfOrder := by
  rw [Fintype.card_sigma]
  norm_num [halfOrder, size, Fin.sum_univ_succ]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem class_Tv (i : Cls) :
    ((univ : Finset Tv).filter (fun a => a.1 = i)).card = size i := by
  suffices H : (univ : Finset (Fin (size i))).card =
      ((univ : Finset Tv).filter (fun a => a.1 = i)).card by simpa using H.symm
  apply Finset.card_bij (fun z _ => ⟨i,z⟩)
  · simp
  · intro a ha b hb e
    exact eq_of_heq (Sigma.mk.inj_iff.mp e).2
  · rintro ⟨j,y⟩ hy
    have hji : j = i := (mem_filter.mp hy).2
    subst j
    exact ⟨y,mem_univ _,rfl⟩

noncomputable def rawNbr (a : Tv) : Finset Tv := by
  classical
  exact univ.filter (fun b => blockR a.1 b.1 a.2.val b.2.val)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem raw_card (i : Cls) (x : Fin (size i)) :
    (rawNbr ⟨i,x⟩).card = ∑ j : Cls,
      ((univ : Finset (Fin (size j))).filter
        (fun (y : Fin (size j)) => blockR i j x.val y.val)).card := by
  classical
  simp only [rawNbr, Finset.card_filter]
  exact Fintype.sum_sigma _

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem YQrow (x : ℕ) :
    ((univ : Finset (Fin 182399)).filter (fun y => slot 182399 91200 x y.val)).card = 91200 :=
  row_slots _ _ _ (by decide) (by decide)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem YQcol (y : Fin 182399) :
    ((univ : Finset (Fin 182399000000)).filter (fun x => slot 182399 91200 x.val y.val)).card =
      91200000000 := by
  have h := column_slots 182399000000 182399 91200 91200000000 0
    (by decide) (by decide) (by decide) (by decide) (by decide) y
  simpa using h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem QSrow (x : ℕ) :
    ((univ : Finset (Fin 182398715601)).filter
      (fun y => slot 182398715601 91198624401 x y.val)).card = 91198624401 :=
  row_slots _ _ _ (by decide) (by decide)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem QScol (y : Fin 182398715601) :
    ((univ : Finset (Fin 182399)).filter
      (fun x => slot 182398715601 91198624401 x.val y.val)).card =
      91198 + (if y.val < 139826738001 then 1 else 0) :=
  column_slots 182399 182398715601 91198624401 91198 139826738001
    (by decide) (by decide) (by decide) (by decide) (by decide) y

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem UZrow (x : ℕ) :
    ((univ : Finset (Fin 42000)).filter (fun y => slot 42000 25200 x y.val)).card = 25200 :=
  row_slots _ _ _ (by decide) (by decide)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem UZcol (y : Fin 42000) :
    ((univ : Finset (Fin 18000)).filter (fun x => slot 42000 25200 x.val y.val)).card = 10800 := by
  have h := column_slots 18000 42000 25200 10800 0
    (by decide) (by decide) (by decide) (by decide) (by decide) y
  simpa using h

def flaw (a : Tv) : Prop := a.1 = 6 ∧ 139826738001 ≤ a.2.val

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem sum13 (f : Cls → ℕ) :
    (∑ j, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
      f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp [Fin.sum_univ_succ, Nat.add_assoc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem cls_cases (i : Cls) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by
  have h : ∀ j : Cls, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by decide +kernel
  exact h i

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem flaw_count :
    ((univ : Finset Tv).filter flaw).card = shortfall := by
  suffices H : (univ : Finset (Fin shortfall)).card =
      ((univ : Finset Tv).filter flaw).card by simpa using H.symm
  have hs : size (6 : Cls) = 182398715601 := rfl
  let f (i : Fin shortfall) : Tv := ⟨6, ⟨139826738001 + i.val, by have hi := i.isLt; change i.val < 42571977600 at hi; change _ < 182398715601; omega⟩⟩
  apply Finset.card_bij (fun i _ => f i)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,rfl, by change 139826738001 ≤ 139826738001+a.val; omega⟩
  · intro a ha b hb h
    have hxy : 139826738001 + a.val = 139826738001 + b.val :=
      congrArg (fun z : Tv => z.2.val) h
    exact Fin.ext (by omega)
  · rintro ⟨j,x⟩ h
    have hh : flaw ⟨j,x⟩ := (mem_filter.mp h).2
    obtain ⟨(he : j = 6),hx⟩ := hh
    subst j
    let i : Fin shortfall := ⟨x.val-139826738001, by
      have hl := x.isLt
      change x.val < 182398715601 at hl
      change 139826738001 ≤ x.val at hx
      change _ < 42571977600
      omega⟩
    refine ⟨i,mem_univ _,congrArg (Sigma.mk (6 : Cls)) (Fin.ext ?_)⟩
    change 139826738001+(x.val-139826738001) = x.val
    change 139826738001 ≤ x.val at hx
    omega




noncomputable def red (a b : Tv) : Bool := by
  classical
  exact decide (blockR a.1 b.1 a.2.val b.2.val)

theorem red_sym (a b : Tv) : red a b = red b a := by
  classical
  unfold red blockR
  rw [red_mask_sym a.1 b.1, free_mask_sym a.1 b.1]
  simp only [decide_eq_decide]
  rw [propext (free_color_sym a.1 b.1 _ _)]

theorem red_valid (a b : Tv) : red a b ∈ colors a.1 b.1 := by
  classical
  by_cases h : (redMask a.1).testBit b.1.val = true
  · simp [colors, red, blockR, h]
  have hr : (redMask a.1).testBit b.1.val = false := (Bool.not_eq_true _).mp h
  by_cases hh : (freeMask a.1).testBit b.1.val = true
  · cases red a b <;> simp [colors, hr, hh]
  have hf : (freeMask a.1).testBit b.1.val = false := (Bool.not_eq_true _).mp hh
  simp [colors, red, blockR, hr, hf]

end ScarLift
