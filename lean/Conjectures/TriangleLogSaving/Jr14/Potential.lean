import Conjectures.TriangleLogSaving.Jr14.Base
import Conjectures.TriangleLogSaving.Jr14.Ratio
import Conjectures.TriangleLogSaving.Jr14.Coord0
import Conjectures.TriangleLogSaving.Jr14.Coord1
import Conjectures.TriangleLogSaving.Jr14.Coord2
import Conjectures.TriangleLogSaving.Jr14.Coord3

/- SPDX-License-Identifier: Apache-2.0
The recovery strategy and some finite set lemmas are adapted from the community
proof Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The tile, certificates and chain construction are new. -/

namespace TLS14
open Finset
open Puncture (V)

def vec (r : ℕ) : V := ![coord0 r,coord1 r,coord2 r,coord3 r]

def increase : V := ![2920057425126074049026501021512494428575023857412537814222654059419079261244087423003706052075,4005313043514197780059579672044168267164862634811313063761870969014471310986581174026715721281,4712469720338846796215646276750128003704927512862856958127385469267690598229248977267749802621,0]

def level : ℤ := 174460446251882249546838194624251919621843574547718646900327693019609284520901426793693908283540

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma starts : ∀ i : Fin 3, vec i 3 = 0 := by decide +kernel

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma ends : (∀ j : Fin 4, j ≠ 3 → vec 4 j = vec 3 j) ∧
    vec 4 3 * den = vec 3 3 * num := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 16384 in
lemma level_eq : ∀ j : Fin 4, (∑ r ∈ Ico 4 1124, vec r j) = if j = 3 then level else 0 := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 16384 in
lemma balanced0 : ∀ z : Fin 190, ∀ j : Fin 4, (∑ r ∈ C (0 + z.val), vec r j) = increase j := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 16384 in
lemma balanced1 : ∀ z : Fin 190, ∀ j : Fin 4, (∑ r ∈ C (190 + z.val), vec r j) = increase j := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 16384 in
lemma balanced2 : ∀ z : Fin 190, ∀ j : Fin 4, (∑ r ∈ C (380 + z.val), vec r j) = increase j := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 16384 in
lemma balanced3 : ∀ z : Fin 190, ∀ j : Fin 4, (∑ r ∈ C (570 + z.val), vec r j) = increase j := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 16384 in
lemma balanced4 : ∀ z : Fin 190, ∀ j : Fin 4, (∑ r ∈ C (760 + z.val), vec r j) = increase j := by decide +kernel

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 16384 in
lemma balanced5 : ∀ z : Fin 179, ∀ j : Fin 4, (∑ r ∈ C (950 + z.val), vec r j) = increase j := by decide +kernel

lemma balanced {i : ℕ} (hi : i < 1129) : ∀ j : Fin 4, (∑ r ∈ C i, vec r j) = increase j := by
  by_cases h0 : i < 190
  · have h : ∀ j : Fin 4, (∑ r ∈ C (0 + (i - 0)), vec r j) = increase j := balanced0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 380
  · have h : ∀ j : Fin 4, (∑ r ∈ C (190 + (i - 190)), vec r j) = increase j := balanced1 ⟨i - 190, by omega⟩
    rwa [show 190 + (i - 190) = i by omega] at h
  by_cases h2 : i < 570
  · have h : ∀ j : Fin 4, (∑ r ∈ C (380 + (i - 380)), vec r j) = increase j := balanced2 ⟨i - 380, by omega⟩
    rwa [show 380 + (i - 380) = i by omega] at h
  by_cases h3 : i < 760
  · have h : ∀ j : Fin 4, (∑ r ∈ C (570 + (i - 570)), vec r j) = increase j := balanced3 ⟨i - 570, by omega⟩
    rwa [show 570 + (i - 570) = i by omega] at h
  by_cases h4 : i < 950
  · have h : ∀ j : Fin 4, (∑ r ∈ C (760 + (i - 760)), vec r j) = increase j := balanced4 ⟨i - 760, by omega⟩
    rwa [show 760 + (i - 760) = i by omega] at h
  have h : ∀ j : Fin 4, (∑ r ∈ C (950 + (i - 950)), vec r j) = increase j := balanced5 ⟨i - 950, by omega⟩
  rwa [show 950 + (i - 950) = i by omega] at h

lemma bump {x : ℕ} (hx : x ∈ D) (j : Fin 4) :
    (∑ r ∈ C x, vec r j) = increase j := balanced (mem_range.mp hx) j

lemma last_bump : increase 3 = 0 := by decide +kernel

lemma join_value : (vec 4 3 : ℝ) = vec 3 3 * rate := by
  rw [rate,← mul_div_assoc,eq_div_iff den_ne]
  exact_mod_cast ends.2

end TLS14
