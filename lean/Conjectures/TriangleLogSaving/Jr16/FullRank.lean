import Conjectures.TriangleLogSaving.Jr16.Rank
import Conjectures.TriangleLogSaving.Jr16.Readings

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The alternating two-tile chain and its certificates are new. -/

namespace TLS09.J16
open Finset

lemma block_monotone {i r j t : ℕ} (hr : ¬ inPort i r) (he : link i r = link j t) :
    i ≤ j := by
  unfold link at he
  split_ifs at he with h1 h2 h2 <;> simp only [Prod.mk.injEq] at he
  · omega
  · omega
  · have hi := out_in h2
    rw [← he.1,← he.2] at hi
    exact (hr hi).elim
  · omega

lemma backward_step {L : Layout} (d : Pos → ℝ)
    (h : ∀ a, (∑ z ∈ region L a, d z) = 0)
    (i : ℕ) (ht : ∀ z ∈ pts L, i < z.1 → d z = 0) :
    ∀ x : ℕ, (i,x) ∈ pts L → d (i,x) = 0 := by
  let v : ℕ → ℝ := fun x => if (i,x) ∈ pts L then d (i,x) else 0
  have hl (r : ℕ) (hr : r ∈ I) (h4 : ¬ inPort i r) : (∑ x ∈ R r, v x) = 0 := by
    let A := (R r).filter (fun x => (i,x) ∈ pts L)
    let f := fun x : ℕ => (i,x)
    have sub : A.image f ⊆ region L (link i r) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact (here h2 hr).mpr h1
    have zero (z : Pos) (hz : z ∈ region L (link i r)) (hn : z ∉ A.image f) : d z = 0 := by
      obtain ⟨h1,h2⟩ := region_mem.mp hz
      obtain ⟨t,_,he⟩ := mem_image.mp h2
      have le := block_monotone h4 he.symm
      apply ht z h1
      refine lt_of_le_of_ne le ?_
      intro eq
      apply hn
      refine mem_image.mpr ⟨z.2,?_,Prod.ext eq rfl⟩
      have h3 : (i,z.2) ∈ pts L := by rwa [eq]
      exact mem_filter.mpr ⟨(here h3 hr).mp (by rw [show (i,z.2) = z from Prod.ext eq rfl]; exact hz),h3⟩
    have inj : Set.InjOn f (A : Set ℕ) := fun _ _ _ _ he => congrArg Prod.snd he
    have ha := (sum_subset sub zero).trans (h (link i r))
    rw [sum_image inj] at ha
    unfold v
    rw [← sum_filter]
    exact ha
  intro x hx
  have hv := local_rank_at i v hl x (pt_mem hx)
  simpa only [v,hx,ite_true] using hv

lemma from_zero {L : Layout} (d : Pos → ℝ)
    (h : ∀ a ∈ readers L, score L d a = 0) : ∀ z ∈ pts L, d z = 0 := by
  have hp := parent_equation L d
  have ht : total L d = 0 := by
    have hz : (∑ a ∈ readers L, (countRow a.2 : ℝ) * score L d a) = 0 :=
      sum_eq_zero fun a ha => by rw [h a ha,mul_zero]
    rw [hz] at hp
    refine (mul_eq_zero.mp hp.symm).resolve_left ?_
    have hK : (1 : ℝ) ≤ L.K := by exact_mod_cast L.pos
    linarith
  have ha (a : Pos) : (∑ z ∈ region L a, d z) = 0 := by
    by_cases hr : a ∈ readers L
    · have he := h a hr
      rw [score,ht] at he
      linarith
    · exact sum_eq_zero fun _ hz => (hr (col_in (region_sub _ _ hz) (region_mem.mp hz).2)).elim
  have hu (n : ℕ) : ∀ z ∈ pts L, L.K - z.1 ≤ n → d z = 0 := by
    induction n with
    | zero =>
      intro z hz hn
      have := pt_block hz
      omega
    | succ n ih =>
      rintro ⟨i,x⟩ hz hn
      apply backward_step d ha i _ x hz
      intro y hy hh
      exact ih y hy (by simp only at hn; omega)
  exact fun z hz => hu L.K z hz (Nat.sub_le ..)

end TLS09.J16
