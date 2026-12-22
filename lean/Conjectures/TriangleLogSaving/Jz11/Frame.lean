import Conjectures.TriangleLogSaving.Je02

/- A switch on three points of the public JE02 family (goldbach-proofs,
Conjectures.TriangleLogSaving.Je02, SHA256 of the main file
ad99af930632cac37dcaf682ed80efec4a2a25b4041484ebbf9e896182993c51).
Move point 136 within label 0 and exchange 20 and 121 within label 4.
The changes preserve even intersection but create several four-row
dependencies in the dual. No change to the 29 large cuts is required. -/

namespace Switch29
open Finset
open Puncture (I mask mark)
open TLS02 (D S label)

def rows (i : ℕ) : List ℕ :=
  if i = 87 then [20,66,149] else
  if i = 91 then [54,72,86,118,121] else
  if i = 116 then [106,121,134,136] else
  if i = 149 then [20,125,133,139] else TLS02.rows i

def cols (x : ℕ) : List ℕ :=
  if x = 20 then [0,4,8,87,95,149] else
  if x = 121 then [0,4,8,91,116,124] else
  if x = 136 then [0,25,27,83,114,116] else TLS02.cols x

def R (i : ℕ) := (rows i).toFinset
def H := I.image R
def rb (i : ℕ) := mask (rows i)
def hit (x i : ℕ) := (rb i).testBit x = true
instance (x i : ℕ) : Decidable (hit x i) := by unfold hit; infer_instance
def traceCol (x : ℕ) := I.filter (hit x)
def points (x : ℕ) := (cols x).toFinset
def edits : Finset ℕ := {87,91,116,149}

lemma mem {x i : ℕ} : x ∈ R i ↔ hit x i := by
  rw [R,List.mem_toFinset,hit,rb,mark]

lemma old {i : ℕ} (hi : i ∈ I) (h : i ∉ edits) : R i = TLS02.R i := by
  simp only [edits,mem_insert,mem_singleton,not_or] at h
  simp only [R,rows,h.1,h.2.1,h.2.2.1,h.2.2.2,↓reduceIte,TLS02.tab hi]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
lemma basics : ∀ i : Fin 175, R i ⊆ D ∧ (R i ∩ S).card % 2 = 0 ∧
    (R i).card ≤ 19 ∧ R i ⊆ (TLS02.rows (label i)).toFinset := by decide +kernel

lemma inside (i : ℕ) (h : i ∈ I) : R i ⊆ D := (basics ⟨i,mem_range.mp h⟩).1
lemma domain : H ⊆ D.powerset := image_subset_iff.mpr fun i h => mem_powerset.mpr (inside i h)

lemma even {U} (h : U ∈ H) : Even (U ∩ S).card := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact Nat.even_iff.mpr (basics ⟨_,mem_range.mp hi⟩).2.1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 90000000 in
lemma codes : (I.image rb).card = I.card := by decide +kernel

lemma distinct : Set.InjOn R (I : Set ℕ) := by
  intro i hi j hj e
  apply injOn_of_card_image_eq codes hi hj
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  change hit x i ↔ hit x j
  rw [← mem, ← mem,e]

lemma size : H.card = 175 := by rw [H,card_image_of_injOn distinct,I,card_range]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma colTest : ∀ x : Fin 171, traceCol x = points x := by decide +kernel

lemma point_eq {x : ℕ} (hx : x ∈ D) : traceCol x = points x := colTest ⟨_,mem_range.mp hx⟩

noncomputable def score (v : ℕ → ℝ) (i : ℕ) :=
  ∑ x ∈ D, if x ∈ R i then -v x else v x

lemma readout {i : ℕ} (hi : i ∈ I) (d : ℕ → ℝ) : score d i =
    (∑ x ∈ D, d x) - 2 * ∑ x ∈ R i, d x := by
  have h : D.filter (fun x => x ∈ R i) = R i := by
    ext x
    exact mem_filter.trans ⟨And.right,fun a => ⟨inside i hi a,a⟩⟩
  rw [score,← h,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  simp only [mem_filter,hx,true_and]
  split <;> ring

end Switch29
