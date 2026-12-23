import Conjectures.TriangleLogSaving.Jr16.Balance
import Conjectures.TriangleLogSaving.Jr16.Five

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset
open Puncture (V bil normal nulls)

lemma tvec_mod (i r : ℕ) : tvec i r = tvec (i % 2) r := by
  simp only [tvec,Nat.mod_mod]

lemma tvec_even {i : ℕ} (h : i % 2 = 0) (r : ℕ) : tvec i r = vecA r := by simp [tvec,h]
lemma tvec_odd {i : ℕ} (h : i % 2 = 1) (r : ℕ) : tvec i r = vecB r := by simp [tvec,h]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma top_facts : ¬ modulus ∣ vecA 3 3 ∧ ¬ modulus ∣ vecA 4 3 ∧
    vecA 4 3 ≠ vecA 3 3 ∧ vecB 4 3 ≠ 0 := by decide +kernel

lemma pow_gap {x y : ℤ} (hx : ¬ modulus ∣ x) (hy : ¬ modulus ∣ y) (hxy : x ≠ y) (p q : ℕ) :
    (x : ℝ) * rate ^ p - y * rate ^ q ≠ 0 := by
  rcases lt_trichotomy p q with lt|rfl|lt
  · have h := lead_mod (y := -y) lt hx
    push_cast at h
    intro e
    exact h (by linear_combination e)
  · rw [← sub_mul,← Int.cast_sub]
    exact mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr hxy) (pow_ne_zero _ rate_ne)
  · have hy' : ¬ modulus ∣ -y := fun h => hy (dvd_neg.mp h)
    have h := lead_mod (y := x) lt hy'
    push_cast at h
    intro e
    exact h (by linear_combination e)

lemma bv_port {i s : ℕ} {u : Bool} (hu : u = true → 140 ≤ s) (hs : s < 140) :
    bv i s u = tvec i s := by
  have : u = false := by
    cases u
    · rfl
    · exact absurd (hu rfl) (by omega)
  simp [bv,this]

lemma link_out {i r : ℕ} (h : outPort i r) : link i r = (i+1,fore r) := by
  simp [link,h]

lemma link_stay {i r : ℕ} (h : ¬ outPort i r) : link i r = (i,r) := by
  simp [link,h]

/- The analogue of Je09 `clear_cert`, with the residue facts as hypotheses. -/
lemma clear_core {i j a b c t : ℕ} {u v w : Bool}
    (hu : u = true → 140 ≤ a) (hv : v = true → 140 ≤ b) (hw : w = true → 140 ≤ c)
    (hout : ¬ outPort j t)
    (da : link j t ≠ link i a) (db : link j t ≠ link i b) (dc : link j t ≠ link i c)
    (RY : ∀ q, ¬ outPort q t → ¬ modulus ∣ Y (normal (bv i a u) (bv i b v) (bv i c w)) (tvec q t))
    (RX : ∀ q, t ≠ 4 → (i % 2 = 1 → t < 3 → Avoid a b c t) → (i % 2 = 1 → t = 3 → Avoid a b c 4) →
      ¬ modulus ∣ X (normal (bv i a u) (bv i b v) (bv i c w)) (tvec q t))
    (RS : ¬ outPort i t → Avoid a b c t →
      ¬ modulus ∣ X (normal (bv i a u) (bv i b v) (bv i c w)) (tvec i t) +
        Y (normal (bv i a u) (bv i b v) (bv i c w)) (tvec i t))
    (RD : ∀ q, q % 2 ≠ i % 2 → ¬ outPort q t → (i % 2 = 0 → inPort q t → Avoid a b c (back t)) →
      ¬ modulus ∣ X (normal (bv i a u) (bv i b v) (bv i c w)) (tvec q t) +
        Y (normal (bv i a u) (bv i b v) (bv i c w)) (tvec q t)) :
    Clear (bv i a u) (bv i b v) (bv i c w) (tvec j t) (i/2) (j/2) := by
  set n := normal (bv i a u) (bv i b v) (bv i c w) with hn
  have t4 : t ≠ 4 := fun h => hout (by unfold outPort; omega)
  have hY := RY j hout
  have hY0 := nonzero_of_no_div hY
  have noSame (s : ℕ) (h : s = a ∨ s = b ∨ s = c) : link j t ≠ link i s := by
    rcases h with rfl|rfl|rfl
    · exact da
    · exact db
    · exact dc
  by_cases hb : i % 2 = 1 ∧ ((t < 3 ∧ ¬ Avoid a b c t) ∨ (t = 3 ∧ ¬ Avoid a b c 4))
  · obtain ⟨hi,hcase⟩ := hb
    -- the triangle row `s` shares its first three coordinates with the fourth row
    obtain ⟨s,hs3,hst,hmem⟩ : ∃ s, (s < 3 ∨ s = 4) ∧ fore s = t ∧ (s = a ∨ s = b ∨ s = c) := by
      rcases hcase with ⟨h1,h2⟩|⟨h1,h2⟩
      · refine ⟨t,.inl h1,by unfold fore; split_ifs <;> omega,?_⟩
        unfold Avoid at h2
        tauto
      · refine ⟨4,.inr rfl,by unfold fore; simp [h1],?_⟩
        unfold Avoid at h2
        tauto
    have hs140 : s < 140 := by omega
    have hsout : outPort i s := by unfold outPort; omega
    have hnull : bil n (tvec i s) = 0 := by
      obtain ⟨hA,hB,hC⟩ := nulls (bv i a u) (bv i b v) (bv i c w)
      rcases hmem with rfl|rfl|rfl
      · rw [← bv_port hu hs140]; exact hA
      · rw [← bv_port hv hs140]; exact hB
      · rw [← bv_port hw hs140]; exact hC
    rw [tvec_odd hi] at hnull
    rcases Nat.mod_two_eq_zero_or_one j with hj|hj
    · -- the fourth row lies in an even block
      have low : ∀ l : Fin 4, l ≠ 3 → vecB s l = tvec j t l := by
        intro l hl
        rw [tvec_even hj,← hst]
        have := fore_rel s
        exact low_table _ _ (by omega) l hl
      have top : (vecB s 3 : ℝ) = tvec j t 3 * rate := by
        rw [tvec_even hj,← hst]
        exact glue_B hs3
      obtain ⟨h1,h2⟩ := clear_bridge (i := i/2) (j := j/2) hnull low top hY0 (fun e => by
        have hj' : j = i + 1 := by omega
        apply noSame s hmem
        rw [hj',link_stay (hj' ▸ hout),link_out hsout,hst])
      exact ⟨h1,fun _ => hY0,h2⟩
    · -- the fourth row is the input 3 of an odd block, the triangle holds the output 4
      have ht3 : t = 3 := by
        rcases hcase with ⟨h1,_⟩|⟨h1,_⟩
        · exact absurd (show outPort j t by unfold outPort; omega) hout
        · exact h1
      subst ht3
      have hs4 : s = 4 := by unfold fore at hst; split_ifs at hst <;> omega
      subst hs4
      rw [tvec_odd hj] at hY hY0 ⊢
      obtain ⟨fa,fb,fne,f4⟩ := top_facts
      have hlow : ∀ l : Fin 4, l ≠ 3 → vecB 4 l = vecB 3 l := fun l hl => low_43 beta l hl
      have hX : (X n (vecB 3) : ℝ) = -(n 3 * vecB 4 3 : ℤ) := by
        have h' : (n 0 * vecB 4 0 + n 1 * vecB 4 1 + n 2 * vecB 4 2 + n 3 * vecB 4 3 : ℤ) = 0 :=
          hnull
        rw [hlow 0 (by decide),hlow 1 (by decide),hlow 2 (by decide)] at h'
        simp only [X]
        push_cast
        have h'' : ((n 0 * vecB 3 0 + n 1 * vecB 3 1 + n 2 * vecB 3 2 + n 3 * vecB 4 3 : ℤ) : ℝ) = 0 := by
          exact_mod_cast h'
        push_cast at h''
        linear_combination h''
      have hn3 : n 3 ≠ 0 := by
        intro h0
        apply hY0
        simp only [Y,h0,zero_mul]
      have hB4 : (vecB 4 3 : ℝ) = vecA 3 3 * rate := glue_B (by omega)
      have hB3 : vecB 3 3 = vecA 4 3 := glue_A (r := 4) (by omega)
      refine ⟨fun h0 => ?_,fun _ => hY0,?_⟩
      · have e : ((n 3 * vecB 4 3 : ℤ) : ℝ) = 0 := by
          rw [← neg_eq_zero,← hX,h0]
          simp
        have : n 3 * vecB 4 3 = 0 := by exact_mod_cast e
        exact (mul_ne_zero hn3 f4) this
      · rw [hX]
        simp only [Y]
        push_cast
        rw [hB4,hB3]
        have hg := pow_gap fb fa fne (j/2) (i/2+1)
        intro e
        apply hg
        have hn3' : (n 3 : ℝ) ≠ 0 := by exact_mod_cast hn3
        apply mul_left_cancel₀ hn3'
        rw [pow_succ]
        linear_combination e
  · -- regular case
    have hX : ¬ modulus ∣ X n (tvec j t) := RX j t4
      (fun h1 h2 => by_contra fun hh => hb ⟨h1,.inl ⟨h2,hh⟩⟩)
      (fun h1 h2 => by_contra fun hh => hb ⟨h1,.inr ⟨h2,hh⟩⟩)
    refine ⟨nonzero_of_no_div hX,fun _ => hY0,clear_regular hX (fun _ => hY) ?_⟩
    intro hji
    by_cases hij : j = i
    · subst hij
      apply RS hout
      refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
      · exact da (by rw [e])
      · exact db (by rw [e])
      · exact dc (by rw [e])
    · have hq : j % 2 ≠ i % 2 := by omega
      apply RD j hq hout
      intro hi0 hin
      have hj : j = i + 1 := by omega
      subst hj
      obtain ⟨ho,hf⟩ := back_out hin
      have e : link i (back t) = link (i+1) t := by
        rw [link_out ho,hf,link_stay hout]
      refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
      · exact da (by rw [← e,h])
      · exact db (by rw [← e,h])
      · exact dc (by rw [← e,h])

end TLS09.J16
