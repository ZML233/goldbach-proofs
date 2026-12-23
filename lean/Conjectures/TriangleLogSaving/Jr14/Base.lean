import Conjectures.TriangleLogSaving.Jr14.Board

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS14
open Finset

/- Class mask of the main part: bit x is set iff the main point x lies in the first of the two
classes on which every row of the board is even. -/
def xcls : ℕ := 0x362794acc096c6fb32315ea29ecf4008f4f1046886f87c39287b266a08e27c0707d89b03f00003f000ffffc0fff03ffc003ffc003f03f03f000000fff00000000003f000000fff000000fc0fc0fff000000fc0ffffff000000fff000000ffffc000003fffffff03fffffc0000ffffc0ffffc0000000fc0fc0ffffff000000000fc0000fffffffc003ffff03f

def entry (x r : ℕ) : Prop := 1124 ≤ r → 1120 ≤ x

instance (x r : ℕ) : Decidable (entry x r) := by unfold entry; infer_instance

def rowOK (r : ℕ) : Prop :=
  (∀ x ∈ R r, x < 1129 ∧ (cb x).testBit r = true ∧ entry x r) ∧
  (∃ x ∈ R r, r < 1124 → x < 1120) ∧ par r < 140 ∧
  ((R r).filter (fun x => x < 1120 ∧ xcls.testBit x = true)).card % 2 = 0 ∧
  ((R r).filter (fun x => x < 1120 ∧ xcls.testBit x = false)).card % 2 = 0 ∧
  ((R r).filter (fun x => 1120 ≤ x ∧ x < 1123)).card % 2 =
    ((R r).filter (fun x => 1123 ≤ x ∧ x < 1126)).card % 2 ∧
  ((R r).filter (fun x => 1123 ≤ x ∧ x < 1126)).card % 2 =
    ((R r).filter (fun x => 1126 ≤ x ∧ x < 1129)).card % 2

instance (r : ℕ) : Decidable (rowOK r) := by unfold rowOK; infer_instance

def pointOK (x : ℕ) : Prop :=
  (∀ r ∈ C x, r < 1133 ∧ (rb r).testBit x = true ∧ par r ∈ C x) ∧
  (parents x).card = 3 ∧
  (∀ r ∈ C x, ∀ t ∈ C x, 140 ≤ r → 140 ≤ t → par r = par t → r = t) ∧
  (∀ p ∈ parents x, ∀ q ∈ parents x, p ≠ q →
    shade p ≠ shade q ∧ (shade p + 3) % 7 ≠ shade q)

instance (x : ℕ) : Decidable (pointOK x) := by unfold pointOK; infer_instance

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma row_cert0 : ∀ z : Fin 50, rowOK (0 + z.val) := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma row_cert1 : ∀ z : Fin 50, rowOK (50 + z.val) := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma row_cert2 : ∀ z : Fin 40, rowOK (100 + z.val) := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma row_cert3 : ∀ z : Fin 310, rowOK (140 + z.val) := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma row_cert4 : ∀ z : Fin 340, rowOK (450 + z.val) := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma row_cert5 : ∀ z : Fin 343, rowOK (790 + z.val) := by decide +kernel

lemma row_cert {i : ℕ} (hi : i < 1133) : rowOK i := by
  by_cases h0 : i < 50
  · have h : rowOK (0 + (i - 0)) := row_cert0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 100
  · have h : rowOK (50 + (i - 50)) := row_cert1 ⟨i - 50, by omega⟩
    rwa [show 50 + (i - 50) = i by omega] at h
  by_cases h2 : i < 140
  · have h : rowOK (100 + (i - 100)) := row_cert2 ⟨i - 100, by omega⟩
    rwa [show 100 + (i - 100) = i by omega] at h
  by_cases h3 : i < 450
  · have h : rowOK (140 + (i - 140)) := row_cert3 ⟨i - 140, by omega⟩
    rwa [show 140 + (i - 140) = i by omega] at h
  by_cases h4 : i < 790
  · have h : rowOK (450 + (i - 450)) := row_cert4 ⟨i - 450, by omega⟩
    rwa [show 450 + (i - 450) = i by omega] at h
  have h : rowOK (790 + (i - 790)) := row_cert5 ⟨i - 790, by omega⟩
  rwa [show 790 + (i - 790) = i by omega] at h

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma point_cert0 : ∀ z : Fin 160, pointOK (0 + z.val) := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma point_cert1 : ∀ z : Fin 160, pointOK (160 + z.val) := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma point_cert2 : ∀ z : Fin 160, pointOK (320 + z.val) := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma point_cert3 : ∀ z : Fin 160, pointOK (480 + z.val) := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma point_cert4 : ∀ z : Fin 160, pointOK (640 + z.val) := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma point_cert5 : ∀ z : Fin 160, pointOK (800 + z.val) := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma point_cert6 : ∀ z : Fin 169, pointOK (960 + z.val) := by decide +kernel

lemma point_cert {i : ℕ} (hi : i < 1129) : pointOK i := by
  by_cases h0 : i < 160
  · have h : pointOK (0 + (i - 0)) := point_cert0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 320
  · have h : pointOK (160 + (i - 160)) := point_cert1 ⟨i - 160, by omega⟩
    rwa [show 160 + (i - 160) = i by omega] at h
  by_cases h2 : i < 480
  · have h : pointOK (320 + (i - 320)) := point_cert2 ⟨i - 320, by omega⟩
    rwa [show 320 + (i - 320) = i by omega] at h
  by_cases h3 : i < 640
  · have h : pointOK (480 + (i - 480)) := point_cert3 ⟨i - 480, by omega⟩
    rwa [show 480 + (i - 480) = i by omega] at h
  by_cases h4 : i < 800
  · have h : pointOK (640 + (i - 640)) := point_cert4 ⟨i - 640, by omega⟩
    rwa [show 640 + (i - 640) = i by omega] at h
  by_cases h5 : i < 960
  · have h : pointOK (800 + (i - 800)) := point_cert5 ⟨i - 800, by omega⟩
    rwa [show 800 + (i - 800) = i by omega] at h
  have h : pointOK (960 + (i - 960)) := point_cert6 ⟨i - 960, by omega⟩
  rwa [show 960 + (i - 960) = i by omega] at h


lemma row_info {r : ℕ} (hr : r ∈ I) : rowOK r := row_cert (mem_range.mp hr)
lemma point_info {x : ℕ} (hx : x ∈ D) : pointOK x := point_cert (mem_range.mp hx)

lemma row_col {x r : ℕ} (hr : r ∈ I) (h : x ∈ R r) : x ∈ D ∧ r ∈ C x :=
  ⟨mem_range.mpr ((row_info hr).1 _ h).1,
    (cbit x r).mp ((row_info hr).1 _ h).2.1⟩

lemma col_row {x r : ℕ} (hx : x ∈ D) (h : r ∈ C x) : r ∈ I ∧ x ∈ R r :=
  ⟨mem_range.mpr ((point_info hx).1 _ h).1,
    (bit r x).mp ((point_info hx).1 _ h).2.1⟩

lemma col_subset {x : ℕ} (hx : x ∈ D) : C x ⊆ I := fun _ h => (col_row hx h).1
lemma row_subset {r : ℕ} (hr : r ∈ I) : R r ⊆ D := fun _ h => (row_col hr h).1
lemma par_lt {r : ℕ} (hr : r ∈ I) : par r < 140 := (row_info hr).2.2.1

lemma par_in {x r : ℕ} (hx : x ∈ D) (hr : r ∈ C x) : par r ∈ parents x :=
  mem_filter.mpr ⟨((point_info hx).1 r hr).2.2,par_lt (col_subset hx hr)⟩

lemma parent_sup {r : ℕ} (hr : r ∈ I) : R r ⊆ R (par r) := by
  intro x hx
  obtain ⟨hd,hc⟩ := row_col hr hx
  exact (col_row hd (mem_filter.mp (par_in hd hc)).1).2

lemma parent_three {x : ℕ} (hx : x ∈ D) : (parents x).card = 3 :=
  (point_info hx).2.1

lemma relative {x r t : ℕ} (hx : x ∈ D) (hr : r ∈ C x) (ht : t ∈ C x)
    (hc : 140 ≤ r) (hc' : 140 ≤ t) (he : par r = par t) : r = t :=
  (point_info hx).2.2.1 _ hr _ ht hc hc' he

lemma color_rule {x p q : ℕ} (hx : x ∈ D) (hp : p ∈ parents x)
    (hq : q ∈ parents x) (hne : p ≠ q) :
    shade p ≠ shade q ∧ (shade p + 3) % 7 ≠ shade q :=
  (point_info hx).2.2.2 p hp q hq hne

end TLS14
