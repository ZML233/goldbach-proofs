import Conjectures.BrownianBuriedPoints.Intersection.Barriers

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

open Complex

lemma constant_exp {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → ℂ} {a b : X} {v : ℂ} (hc : IsPreconnected s) (hf : ContinuousOn f s)
    (he : ∀ x ∈ s, exp (f x) = v) (ha : a ∈ s) (hb : b ∈ s) : f a = f b :=
  isCoveringMap_exp.constOn_of_comp hc hf (fun x hx y hy =>
    Subtype.ext ((he x hx).trans (he y hy).symm)) ha hb

lemma log_comparison {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → ℂ} {a b : X} (hc : IsPreconnected s) (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (he : ∀ x ∈ s, exp (f x) = exp (g x))
    (ha : a ∈ s) (hb : b ∈ s) : f a - g a = f b - g b := by
  apply constant_exp (f := fun x => f x - g x) (v := 1) hc (hf.sub hg) _ ha hb
  intro x hx
  rw [exp_sub, he x hx, div_self (exp_ne_zero _)]

variable {U A B : Set ℂ} {p q : ℂ}

/-- The two choices zero and one on the two obstacles give two branches
of the same logarithm. Their differences at the endpoints are incompatible
if neither obstacle alone separates. -/
lemma blocks_union (ho : IsOpen U) (hc : Convex ℝ U)
    (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B)
    (hp : p ∈ U \ (A ∪ B)) (h : Blocks U p q (A ∪ B)) :
    Blocks U p q A ∨ Blocks U p q B := by
  classical
  let P := connectedComponentIn (U \ (A ∪ B)) p
  have hpP : p ∈ P := mem_connectedComponentIn hp
  have hqP : q ∉ P := h
  have hfront : U ∩ frontier P ⊆ A ∪ B := by
    rintro x ⟨hxu, hx, hn⟩
    by_contra he
    apply hn
    exact mem_interior_iff_mem_nhds.mpr ((ho.sdiff (ha.union hb)).connectedComponentIn.mem_nhds
      (side_closed ho (ha.union hb) hp hx ⟨hxu, he⟩))
  obtain ⟨t, hta, htb, _⟩ := exists_continuous_zero_one_of_isClosed ha hb hd
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  have hce : exp c = 1 := exp_two_pi_mul_I
  have hcn : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  let g (x : ℂ) := if x ∈ P then exp (t x * c) else 1
  have hg : ContinuousOn g U := by
    apply ContinuousOn.if
    · intro x hx
      rcases hfront hx with e | e
      · have ht : t x = 0 := hta e
        simp [ht]
      · have ht : t x = 1 := htb e
        simp [ht, hce]
    · fun_prop
    · fun_prop
  have hgn : 0 ∉ g '' U := by
    rintro ⟨x, _, he⟩
    dsimp [g] at he
    split at he
    · exact exp_ne_zero _ he
    · exact one_ne_zero he
  have := hc.contractibleSpace ⟨p, hp.1⟩
  obtain ⟨L, hl, hle⟩ := exists_continuousOn_eqOn_exp_comp
    (show IsSimplyConnected U from inferInstanceAs (SimplyConnectedSpace U)) ho hg hgn
  have key (S : Set ℂ) (a : ℂ) (he : exp a = 1)
      (hz : ∀ x ∈ U ∩ frontier P, x ∉ S → (t x : ℂ) * c = a)
      (hq : q ∈ connectedComponentIn (U \ S) p) :
      L p - (t p * c - a) = L q := by
    let C := connectedComponentIn (U \ S) p
    have hsub : C ⊆ U \ S := connectedComponentIn_subset _ _
    have hcu : C ⊆ U := hsub.trans sdiff_subset
    let F (x : ℂ) := if x ∈ P then (t x : ℂ) * c - a else 0
    have hfc : ContinuousOn F C := by
      apply ContinuousOn.if
      · intro x hx
        exact sub_eq_zero.mpr (hz x ⟨hcu hx.1, hx.2⟩ (hsub hx.1).2)
      · fun_prop
      · fun_prop
    have hfe (x : ℂ) (hx : x ∈ C) : exp (L x) = exp (F x) := by
      change (exp ∘ L) x = _
      rw [hle (hcu hx)]
      by_cases e : x ∈ P <;> simp [F, g, e, exp_sub, he]
    have hpc : p ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q, hq⟩)
    simpa [F, hpP, hqP] using log_comparison isPreconnected_connectedComponentIn
      (hl.mono hcu) hfc hfe hpc hq
  by_contra! hn
  have ea := key A c hce (fun x hx hxa => by
    have ht : t x = 1 := htb ((hfront hx).resolve_left hxa)
    simp [ht]) (not_not.mp hn.1)
  have eb := key B 0 exp_zero (fun x hx hxb => by
    have ht : t x = 0 := hta ((hfront hx).resolve_right hxb)
    simp [ht]) (not_not.mp hn.2)
  exact hcn (by linear_combination ea - eb)

end Conjectures.BrownianBuriedPoints.IntersectionAux
