import Conjectures.Erdos.P931.Base04

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- TriC2Exp -/
section
noncomputable section

namespace JSP773.TriC2

open JSP773.TriC0 MvPolynomial

lemma binom_eq_choose (n : ℕ) : ∀ k : ℕ, binom n k = n.choose k
  | 0 => by simp [binom]
  | k + 1 => by
    rw [binom, List.range_succ, List.foldl_append, ← binom, binom_eq_choose n k]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

lemma facI_eq_zero_of_gt {center : Bool} {sBase aBase Z a w : ℕ} (ha : a ≤ w)
    (h : sBase + aBase + 2 * w < Z) : facI center sBase aBase Z a = 0 := by
  rw [facI]
  split
  · rw [if_neg (show ¬((sBase + 2 * a == Z) = true) by simp; omega)]
  · split
    · rfl
    · rw [binom_eq_choose, Nat.choose_eq_zero_of_lt (by omega)]
      simp

private lemma getD_mem_or_eq {α : Type*} :
    ∀ (l : List α) (k : ℕ) (d : α), l.getD k d ∈ l ∨ l.getD k d = d
  | [], _, _ => Or.inr (by simp)
  | x :: l, 0, d => Or.inl (by simp)
  | x :: l, k + 1, d => by
    rcases getD_mem_or_eq l k d with h | h
    · exact Or.inl (by simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem x h)
    · exact Or.inr (by simp only [List.getD_cons_succ]; exact h)

lemma foldl_add_sum {α : Type*} (G : α → ℤ) : ∀ (l : List α) (z : ℤ),
    l.foldl (fun acc x => acc + G x) z = z + (l.map G).sum
  | [], z => by simp
  | x :: l, z => by
    rw [List.foldl_cons, foldl_add_sum G l, List.map_cons, List.sum_cons]
    ring

lemma sum_range_eq_listSum {n : ℕ} (G : ℕ → ℤ) :
    ∑ k ∈ Finset.range n, G k = ((List.range n).map G).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

private lemma listSum_mul_left (a : ℤ) {α : Type*} (f : α → ℤ) : ∀ l : List α,
    a * (l.map f).sum = (l.map fun x => a * f x).sum
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add,
      listSum_mul_left a f l]

lemma coeff_listSum (m : Var →₀ ℕ) : ∀ L : List Pol, (AddMonoidAlgebra.coeff (L.sum)) m = (L.map (fun b : Pol => AddMonoidAlgebra.coeff b m)).sum
  | [] => by simp
  | P :: L => by
    rw [List.sum_cons, MvPolynomial.coeff_add, coeff_listSum m L, List.map_cons, List.sum_cons]

def lev (center : Bool) (u : ℕ) : ℤ := if center then (-2) ^ u else 1

def lbound (c : Cert) : ℕ := c.s + c.t0 + c.A + c.B + 2 * c.w

def jpol (p q : ℕ) (j : Jet) : Pol :=
  (j.ms.map fun m =>
    C ((m.zp : ℤ) - m.zn) * prodL Var.S (p : ℤ) m.c * prodL Var.T (q : ℤ) m.d).sum

def rpol (c : Cert) (centF centG : Bool) (k : ℕ) : Pol :=
  ((c.rows.getD k []).map fun r =>
    C ((r.cp : ℤ) - r.cn) * wpol centF c.s c.A (lbound c) r.a Var.wf
      * wpol centG c.t0 c.B (lbound c) r.b Var.wg).sum

def Pi (c : Cert) (centF centG : Bool) (p q : ℕ) : Pol :=
  ∑ k ∈ Finset.range c.jets.length,
    C (lev centF (c.jets.getD k ⟨0, 0, []⟩).u * lev centG (c.jets.getD k ⟨0, 0, []⟩).v)
      * (rpol c centF centG k * jpol p q (c.jets.getD k ⟨0, 0, []⟩))

lemma avoids_jpol {v : Var} (h : v = Var.wf ∨ v = Var.wg) (p q : ℕ) (j : Jet) :
    Avoids v (jpol p q j) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨m, -, rfl⟩ := hP
  refine avoids_mul (avoids_mul (avoids_C v _) (avoids_prodL ?_ _ _)) (avoids_prodL ?_ _ _)
  · rintro i rfl
    rcases h with h | h <;> exact absurd h (by simp)
  · rintro i rfl
    rcases h with h | h <;> exact absurd h (by simp)

lemma avoids_rpol {v : Var} (h : v ≠ Var.wf ∧ v ≠ Var.wg) (c : Cert) (centF centG : Bool)
    (k : ℕ) : Avoids v (rpol c centF centG k) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨r, -, rfl⟩ := hP
  exact avoids_mul (avoids_mul (avoids_C v _) (avoids_wpol (Ne.symm h.1) _ _ _ _ _))
    (avoids_wpol (Ne.symm h.2) _ _ _ _ _)

lemma key_eq (Xf Yg : ℕ) (D₁ D₂ : List ℕ) :
    key Xf Yg D₁ D₂
      = (Finsupp.single Var.wf Xf + Finsupp.single Var.wg Yg) + (mon Var.S D₁ + mon Var.T D₂) := by
  rw [key, add_assoc]

lemma coeff_jpol {c : Cert} {j : Jet} (hj : jetOK c j = true) (p q : ℕ) (D₁ D₂ : List ℕ) :
    (AddMonoidAlgebra.coeff (jpol p q j)) (mon Var.S D₁ + mon Var.T D₂)
      = (p : ℤ) ^ (j.u - D₁.length) * (q : ℤ) ^ (j.v - D₂.length)
        * (j.ms.map fun m => ((m.zp : ℤ) - m.zn) * subCoef m.c D₁ * subCoef m.d D₂).sum := by
  rw [jpol, coeff_listSum, List.map_map, listSum_mul_left]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  have hmo : monoOK c j m = true := by
    rw [jetOK, List.all_eq_true] at hj
    exact hj m hm
  have hc : m.c.length = j.u ∧ m.d.length = j.v := by
    rw [monoOK] at hmo
    simp only [Bool.and_eq_true, beq_iff_eq] at hmo
    exact ⟨hmo.1.1.1.1, hmo.1.1.1.2⟩
  have hsplit := coeff_mul_split (P := C ((m.zp : ℤ) - m.zn) * prodL Var.S (p : ℤ) m.c)
    (Q := prodL Var.T (q : ℤ) m.d) (A := fun v => ∀ i, v ≠ Var.S i)
    (fun v hv => avoids_mul (avoids_C v _) (avoids_prodL (fun i hi => hv i hi.symm) _ _))
    (fun v hv => by
      push_neg at hv
      obtain ⟨i, rfl⟩ := hv
      exact avoids_prodL (fun j => by simp) _ _)
    (mon Var.S D₁) (mon Var.T D₂)
    (fun v hv => mon_apply_of_ne (fun i hi => hv i hi.symm) D₁)
    (fun v hv => by
      push_neg at hv
      obtain ⟨i, rfl⟩ := hv
      exact mon_apply_of_ne (fun j => by simp) D₂)
  simp only [Function.comp_apply]
  rw [hsplit, coeff_C_mul, coeff_prodL injective_S, coeff_prodL injective_T, hc.1, hc.2]
  ring

lemma coeff_rpol {c : Cert} {k : ℕ} (hrow : ∀ r ∈ c.rows.getD k [], r.a ≤ c.w ∧ r.b ≤ c.w)
    (centF centG : Bool) (Xf Yg : ℕ) :
    (AddMonoidAlgebra.coeff (rpol c centF centG k)) (Finsupp.single Var.wf Xf + Finsupp.single Var.wg Yg)
      = ((c.rows.getD k []).map fun r => ((r.cp : ℤ) - r.cn)
          * facI centF c.s c.A Xf r.a * facI centG c.t0 c.B Yg r.b).sum := by
  rw [rpol, coeff_listSum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have hsplit := coeff_mul_split
    (P := C ((r.cp : ℤ) - r.cn) * wpol centF c.s c.A (lbound c) r.a Var.wf)
    (Q := wpol centG c.t0 c.B (lbound c) r.b Var.wg) (A := fun v => v ≠ Var.wf)
    (fun v hv => avoids_mul (avoids_C v _) (avoids_wpol (Ne.symm hv) _ _ _ _ _))
    (fun v hv => by
      have hvf : v = Var.wf := by simpa using hv
      subst hvf
      exact avoids_wpol (by simp) _ _ _ _ _)
    (Finsupp.single Var.wf Xf) (Finsupp.single Var.wg Yg)
    (fun v hv => by rw [Finsupp.single_apply, if_neg (fun hc => hv hc.symm)])
    (fun v hv => by
      have hvf : v = Var.wf := by simpa using hv
      subst hvf
      rw [Finsupp.single_apply, if_neg (by simp)])
  simp only [Function.comp_apply]
  rw [hsplit, coeff_C_mul, coeff_wpol, coeff_wpol]
  have hra := (hrow r hr).1
  have hrb := (hrow r hr).2
  by_cases hX : Xf < lbound c + 1
  · by_cases hY : Yg < lbound c + 1
    · rw [if_pos hX, if_pos hY]
    · rw [if_pos hX, if_neg hY,
        facI_eq_zero_of_gt (center := centG) (w := c.w) hrb (by rw [lbound] at hY; omega)]
  · rw [if_neg hX, facI_eq_zero_of_gt (center := centF) (w := c.w) hra
      (by rw [lbound] at hX; omega)]
    ring

lemma rowAgg_eq (c : Cert) (centF centG : Bool) (Xf Yg k : ℕ) :
    rowAgg c centF centG Xf Yg k
      = ((c.rows.getD k []).map fun r => ((r.cp : ℤ) - r.cn)
            * facI centF c.s c.A Xf r.a * facI centG c.t0 c.B Yg r.b).sum
          * lev centF (c.jets.getD k ⟨0, 0, []⟩).u
          * lev centG (c.jets.getD k ⟨0, 0, []⟩).v := by
  rw [rowAgg]
  simp only [facI, lev]
  rw [foldl_add_sum]
  ring

theorem coeff_Pi (c : Cert) (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    (hrows : ∀ rs ∈ c.rows, ∀ r ∈ rs, r.a ≤ c.w ∧ r.b ≤ c.w)
    (centF centG : Bool) (p q Xf Yg : ℕ) (D₁ D₂ : List ℕ) :
    (AddMonoidAlgebra.coeff (Pi c centF centG p q)) (key Xf Yg D₁ D₂) = specCoef c centF centG Xf Yg p q D₁ D₂ := by
  rw [Pi, coeff_sum, specCoef, foldl_add_sum, zero_add, ← sum_range_eq_listSum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkk : k < c.jets.length := Finset.mem_range.1 hk
  have hjk : jetOK c (c.jets.getD k ⟨0, 0, []⟩) = true := by
    rcases getD_mem_or_eq c.jets k ⟨0, 0, []⟩ with h | h
    · exact hjets _ h
    · rw [h, jetOK]
      rfl
  have hrk : ∀ r ∈ c.rows.getD k [], r.a ≤ c.w ∧ r.b ≤ c.w := by
    intro r hr
    rcases getD_mem_or_eq c.rows k ([] : List Row) with h | h
    · exact hrows _ h r hr
    · rw [h] at hr
      exact absurd hr (by simp)
  have hsplit := coeff_mul_split (P := rpol c centF centG k)
    (Q := jpol p q (c.jets.getD k ⟨0, 0, []⟩))
    (A := fun v => v ≠ Var.wf ∧ v ≠ Var.wg)
    (fun v hv => avoids_rpol hv c centF centG k)
    (fun v hv => by
      rw [not_and_or] at hv
      rcases hv with hv | hv
      · exact avoids_jpol (Or.inl (by simpa using hv)) _ _ _
      · exact avoids_jpol (Or.inr (by simpa using hv)) _ _ _)
    (Finsupp.single Var.wf Xf + Finsupp.single Var.wg Yg) (mon Var.S D₁ + mon Var.T D₂)
    (fun v hv => by
      rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
        if_neg (fun hc => hv.1 hc.symm), if_neg (fun hc => hv.2 hc.symm)]
      rfl)
    (fun v hv => by
      rw [not_and_or] at hv
      rw [Finsupp.add_apply]
      rcases hv with hv | hv
      · have : v = Var.wf := by simpa using hv
        subst this
        rw [mon_apply_of_ne (fun i => by simp), mon_apply_of_ne (fun i => by simp)]
      · have : v = Var.wg := by simpa using hv
        subst this
        rw [mon_apply_of_ne (fun i => by simp), mon_apply_of_ne (fun i => by simp)])
  rw [coeff_C_mul, key_eq, hsplit, coeff_rpol hrk, coeff_jpol hjk, rowAgg_eq, foldl_add_sum,
    zero_add]
  ring

end JSP773.TriC2
end
end

/- TriC2Ord -/
section
noncomputable section

namespace JSP773.TriC2

open Polynomial MvPolynomial JSP773.TriC0

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma sum_map_cast : ∀ l : List ℕ, (l.map (fun (i : ℕ) => (i : ℤ))).sum = (l.sum : ℤ)
  | [] => by simp
  | i :: l => by
    have ih := sum_map_cast l
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    ring

lemma ne_zero_of_mem_labsOf {ctor : ℕ → Var} {mm : Var →₀ ℕ} {N i : ℕ}
    (hi : i ∈ labsOf ctor mm N) : mm (ctor i) ≠ 0 := by
  rw [labsOf, List.mem_flatMap] at hi
  obtain ⟨j, -, hji⟩ := hi
  rw [List.mem_replicate] at hji
  obtain ⟨hne, rfl⟩ := hji
  exact hne

lemma aeval_prod_X (val : Var → RatFunc 𝕜) (ctor : ℕ → Var) : ∀ D : List ℕ,
    MvPolynomial.aeval val ((D.map fun i => (X (ctor i) : Pol)).prod) = (D.map fun i => val (ctor i)).prod
  | [] => by simp
  | i :: D => by
    rw [List.map_cons, List.prod_cons, map_mul, MvPolynomial.aeval_X,
      aeval_prod_X val ctor D, List.map_cons, List.prod_cons]

theorem ordGE_aeval (P : Pol) (val : Var → RatFunc 𝕜) (τ : 𝕜) (p q w N : ℕ)
    (hwf : RF.OrdGE τ (p : ℤ) (val Var.wf)) (hwg : RF.OrdGE τ (q : ℤ) (val Var.wg))
    (hS : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (val (Var.S i)))
    (hT : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (val (Var.T i)))
    (hS0 : Avoids (Var.S 0) P) (hT0 : Avoids (Var.T 0) P)
    (hSN : ∀ i, N ≤ i → Avoids (Var.S i) P) (hTN : ∀ i, N ≤ i → Avoids (Var.T i) P)
    (hcoef : ∀ (Xf Yg : ℕ) (D₁ D₂ : List ℕ),
      p * Xf + q * Yg + D₁.sum + D₂.sum < w → (AddMonoidAlgebra.coeff P) (key Xf Yg D₁ D₂) = 0) :
    RF.OrdGE τ (w : ℤ) (MvPolynomial.aeval val P) := by
  have hP : MvPolynomial.aeval val P = ∑ mm ∈ P.support, MvPolynomial.aeval val (monomial mm ((AddMonoidAlgebra.coeff P) mm)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hP]
  refine RF.OrdGE.sum fun mm hmm => ?_
  have hne : (AddMonoidAlgebra.coeff P) mm ≠ 0 := by
    rw [MvPolynomial.mem_support_iff] at hmm
    exact hmm

  have hSz : ∀ i, N ≤ i → mm (Var.S i) = 0 := by
    intro i hi
    by_contra hc
    exact hne (hSN i hi mm hc)
  have hTz : ∀ i, N ≤ i → mm (Var.T i) = 0 := by
    intro i hi
    by_contra hc
    exact hne (hTN i hi mm hc)
  set D₁ := labsOf Var.S mm N with hD₁
  set D₂ := labsOf Var.T mm N with hD₂
  have hkey : mm = key (mm Var.wf) (mm Var.wg) D₁ D₂ := eq_key mm N hSz hTz
  have hlab₁ : ∀ i ∈ D₁, 1 ≤ i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact absurd (hS0 mm (ne_zero_of_mem_labsOf hi)) hne
    · exact h
  have hlab₂ : ∀ i ∈ D₂, 1 ≤ i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact absurd (hT0 mm (ne_zero_of_mem_labsOf hi)) hne
    · exact h

  have hval : MvPolynomial.aeval val (monomial mm ((AddMonoidAlgebra.coeff P) mm))
      = (((AddMonoidAlgebra.coeff P) mm : ℤ) : RatFunc 𝕜) * val Var.wf ^ (mm Var.wf) * val Var.wg ^ (mm Var.wg)
        * (D₁.map fun i => val (Var.S i)).prod * (D₂.map fun i => val (Var.T i)).prod := by
    conv_lhs => rw [hkey]
    rw [monomial_key, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      aeval_prod_X, aeval_prod_X, MvPolynomial.aeval_C, eq_intCast]
    rw [← hkey]
  rw [hval]
  have h1 : RF.OrdGE τ ((D₁.map (fun (i : ℕ) => (i : ℤ))).sum)
      ((D₁.map fun i => val (Var.S i)).prod) :=
    ordGE_listProd' _ _ D₁ fun i hi => hS i (hlab₁ i hi)
  have h2 : RF.OrdGE τ ((D₂.map (fun (i : ℕ) => (i : ℤ))).sum)
      ((D₂.map fun i => val (Var.T i)).prod) :=
    ordGE_listProd' _ _ D₂ fun i hi => hT i (hlab₂ i hi)
  rw [sum_map_cast] at h1 h2
  have hbig := ((((ordGE_intCast τ ((AddMonoidAlgebra.coeff P) mm)).mul (hwf.pow (mm Var.wf))).mul
    (hwg.pow (mm Var.wg))).mul h1).mul h2
  refine hbig.mono ?_
  have hge : ¬ (p * (mm Var.wf) + q * (mm Var.wg) + D₁.sum + D₂.sum < w) := by
    intro hlt
    exact hne (by rw [hkey]; exact hcoef _ _ _ _ hlt)
  have hge' : (w : ℤ) ≤ (p : ℤ) * ((mm Var.wf : ℕ) : ℤ) + (q : ℤ) * ((mm Var.wg : ℕ) : ℤ)
      + ((D₁.sum : ℕ) : ℤ) + ((D₂.sum : ℕ) : ℤ) := by
    have hnat : w ≤ p * (mm Var.wf) + q * (mm Var.wg) + D₁.sum + D₂.sum := Nat.le_of_not_lt hge
    exact_mod_cast hnat
  push_cast at hge' ⊢
  linarith

private lemma avoids_prodL_mem {v : Var} {ctor : ℕ → Var} {a : ℤ} : ∀ (l : List ℕ),
    (∀ i ∈ l, ctor i ≠ v) → Avoids v (prodL ctor a l)
  | [], _ => avoids_one v
  | i :: l, h => by
    rw [prodL, facL]
    exact avoids_mul (avoids_add (avoids_C v _) (avoids_X (h i (by simp))))
      (avoids_prodL_mem l fun j hj => h j (by simp [hj]))

private lemma avoids_jpol_S {c : Cert} {i : ℕ} (hi : i = 0 ∨ c.o < i) {j : Jet}
    (hj : jetOK c j = true) (p q : ℕ) : Avoids (Var.S i) (jpol p q j) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨mm, hmm, rfl⟩ := hP
  obtain ⟨-, -, -, hc1, -⟩ := monoOK_spec (monoOK_of_mem hj hmm)
  refine avoids_mul (avoids_mul (avoids_C _ _) (avoids_prodL_mem mm.c ?_))
    (avoids_prodL_mem mm.d ?_)
  · intro i' hi' hc
    have hii : i' = i := injective_S hc
    subst hii
    obtain ⟨h1, h2⟩ := hc1 i' hi'
    omega
  · intro i' _ hc
    exact absurd hc (by simp)

private lemma avoids_jpol_T {c : Cert} {i : ℕ} (hi : i = 0 ∨ c.o < i) {j : Jet}
    (hj : jetOK c j = true) (p q : ℕ) : Avoids (Var.T i) (jpol p q j) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨mm, hmm, rfl⟩ := hP
  obtain ⟨-, -, -, -, hd1⟩ := monoOK_spec (monoOK_of_mem hj hmm)
  refine avoids_mul (avoids_mul (avoids_C _ _) (avoids_prodL_mem mm.c ?_))
    (avoids_prodL_mem mm.d ?_)
  · intro i' _ hc
    exact absurd hc (by simp)
  · intro i' hi' hc
    have hii : i' = i := injective_T hc
    subst hii
    obtain ⟨h1, h2⟩ := hd1 i' hi'
    omega

lemma avoids_Pi_S (c : Cert) (hjets : ∀ j ∈ c.jets, jetOK c j = true) {i : ℕ}
    (hi : i = 0 ∨ c.o < i) (centF centG : Bool) (p q : ℕ) :
    Avoids (Var.S i) (Pi c centF centG p q) := by
  rw [Pi]
  refine avoids_sum fun k _ => avoids_mul (avoids_C _ _) (avoids_mul ?_ ?_)
  · exact avoids_rpol ⟨by simp, by simp⟩ c centF centG k
  · exact avoids_jpol_S hi (jetOK_getD hjets k) p q

lemma avoids_Pi_T (c : Cert) (hjets : ∀ j ∈ c.jets, jetOK c j = true) {i : ℕ}
    (hi : i = 0 ∨ c.o < i) (centF centG : Bool) (p q : ℕ) :
    Avoids (Var.T i) (Pi c centF centG p q) := by
  rw [Pi]
  refine avoids_sum fun k _ => avoids_mul (avoids_C _ _) (avoids_mul ?_ ?_)
  · exact avoids_rpol ⟨by simp, by simp⟩ c centF centG k
  · exact avoids_jpol_T hi (jetOK_getD hjets k) p q

lemma facI_zero {center : Bool} {sBase aBase a : ℕ} (hs : 1 ≤ sBase) (hA : 1 ≤ aBase) :
    facI center sBase aBase 0 a = 0 := by
  rw [facI]
  split
  · rw [if_neg (show ¬((sBase + 2 * a == 0) = true) by simp; omega)]
  · rw [if_pos (show 0 < aBase by omega)]

lemma specCoef_eq_zero_of_Xzero (c : Cert) (hs : 1 ≤ c.s) (hA : 1 ≤ c.A) (centF centG : Bool)
    (Yg p q : ℕ) (D₁ D₂ : List ℕ) : specCoef c centF centG 0 Yg p q D₁ D₂ = 0 := by
  have hrow : ∀ k, rowAgg c centF centG 0 Yg k = 0 := by
    intro k
    rw [rowAgg_eq]
    have hz : ((c.rows.getD k []).map fun r => ((r.cp : ℤ) - r.cn)
        * facI centF c.s c.A 0 r.a * facI centG c.t0 c.B Yg r.b).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, -, rfl⟩ := hx
      rw [facI_zero hs hA]
      ring
    rw [hz]
    ring
  rw [specCoef, foldl_add_sum, zero_add]
  refine List.sum_eq_zero fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨k, -, rfl⟩ := hx
  rw [hrow k]
  ring

lemma specCoef_eq_zero_of_Yzero (c : Cert) (ht : 1 ≤ c.t0) (hB : 1 ≤ c.B) (centF centG : Bool)
    (Xf p q : ℕ) (D₁ D₂ : List ℕ) : specCoef c centF centG Xf 0 p q D₁ D₂ = 0 := by
  have hrow : ∀ k, rowAgg c centF centG Xf 0 k = 0 := by
    intro k
    rw [rowAgg_eq]
    have hz : ((c.rows.getD k []).map fun r => ((r.cp : ℤ) - r.cn)
        * facI centF c.s c.A Xf r.a * facI centG c.t0 c.B 0 r.b).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, -, rfl⟩ := hx
      rw [facI_zero ht hB]
      ring
    rw [hz]
    ring
  rw [specCoef, foldl_add_sum, zero_add]
  refine List.sum_eq_zero fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨k, -, rfl⟩ := hx
  rw [hrow k]
  ring

theorem ordGE_Jval_mark (c : Cert) (hc : certOK c = true) (centF centG : Bool)
    {f g : RatFunc 𝕜} {τ : 𝕜} {p q : ℕ} (val : Var → RatFunc 𝕜) (uf ug : RatFunc 𝕜)
    (hwf : RF.OrdGE τ (p : ℤ) (val Var.wf)) (hwg : RF.OrdGE τ (q : ℤ) (val Var.wg))
    (hS : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (val (Var.S i)))
    (hT : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (val (Var.T i)))
    (hufne : uf ≠ 0) (hugne : ug ≠ 0)
    (huf : RF.ordAt τ uf = 0) (hug : RF.ordAt τ ug = 0)
    (hexp : (RatFunc.X - RatFunc.C τ) ^ c.w * Jval c f g
      = uf * ug * MvPolynomial.aeval val (Pi c centF centG p q))
    (hmarks : ∀ (Xf Yg : ℕ) (D₁ D₂ : List ℕ), 1 ≤ Xf → 1 ≤ Yg →
      p * Xf + q * Yg + D₁.sum + D₂.sum < c.w → specCoef c centF centG Xf Yg p q D₁ D₂ = 0) :
    RF.OrdGE τ 0 (Jval c f g) := by
  obtain ⟨hs, ht0, hA, hB, ho, hw3, hlen, hjets, hrows⟩ := certOK_spec hc
  have hcoef : ∀ (Xf Yg : ℕ) (D₁ D₂ : List ℕ),
      p * Xf + q * Yg + D₁.sum + D₂.sum < c.w →
      (AddMonoidAlgebra.coeff (Pi c centF centG p q)) (key Xf Yg D₁ D₂) = 0 := by
    intro Xf Yg D₁ D₂ hlt
    refine Eq.trans (coeff_Pi c hjets hrows centF centG p q Xf Yg D₁ D₂) ?_
    rcases Nat.eq_zero_or_pos Xf with rfl | hX
    · exact specCoef_eq_zero_of_Xzero c hs hA centF centG Yg p q D₁ D₂
    rcases Nat.eq_zero_or_pos Yg with rfl | hY
    · exact specCoef_eq_zero_of_Yzero c ht0 hB centF centG Xf p q D₁ D₂
    exact hmarks Xf Yg D₁ D₂ hX hY hlt
  have hord := ordGE_aeval (Pi c centF centG p q) val τ p q c.w (c.o + 1) hwf hwg hS hT
    (avoids_Pi_S c hjets (Or.inl rfl) centF centG p q)
    (avoids_Pi_T c hjets (Or.inl rfl) centF centG p q)
    (fun i hi => avoids_Pi_S c hjets (Or.inr (by omega)) centF centG p q)
    (fun i hi => avoids_Pi_T c hjets (Or.inr (by omega)) centF centG p q) hcoef

  have hx : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := by
    intro h
    have h1 := RF.ordAt_X_sub_C (F := 𝕜) τ
    rw [h] at h1
    have h0 : RF.ordAt τ (0 : RatFunc 𝕜) = 0 := by
      unfold RF.ordAt
      simp [RatFunc.num_zero, RatFunc.denom_zero]
    omega
  rcases eq_or_ne (Jval c f g) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have hxw : ((RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ^ c.w) ≠ 0 := pow_ne_zero _ hx
  have hA0 : MvPolynomial.aeval val (Pi c centF centG p q) ≠ 0 := by
    intro hcz
    rw [hcz, mul_zero] at hexp
    exact h0 ((mul_eq_zero.1 hexp).resolve_left hxw)
  have hlhs : RF.ordAt τ ((RatFunc.X - RatFunc.C τ) ^ c.w * Jval c f g)
      = (c.w : ℤ) + RF.ordAt τ (Jval c f g) := by
    rw [RF.ordAt_mul τ hxw h0, RF.ordAt_pow, RF.ordAt_X_sub_C, mul_one]
  have hrhs : (c.w : ℤ) ≤ RF.ordAt τ (uf * ug * MvPolynomial.aeval val (Pi c centF centG p q)) := by
    rw [RF.ordAt_mul τ (mul_ne_zero hufne hugne) hA0, RF.ordAt_mul τ hufne hugne, huf, hug]
    simpa using hord.resolve_left hA0
  rw [hexp] at hlhs
  omega

end JSP773.TriC2
end
end

/- TriC5Exp -/
section
noncomputable section

namespace JSP773.TriC2

open MvPolynomial JSP773.TriC0

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def markR : Bool → ℤ
  | true => -2
  | false => 1

def markRInv (𝕜 : Type*) [Field 𝕜] : Bool → 𝕜
  | true => (-2 : 𝕜)⁻¹
  | false => 1

def markU (sB aB : ℕ) (center : Bool) (h : RatFunc 𝕜) : RatFunc 𝕜 :=
  if center then (h ^ 2 - 1) ^ aB else h ^ sB

def markVal (centF centG : Bool) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ) : Var → RatFunc 𝕜
  | Var.wf => if centF then f else f ^ 2 - 1
  | Var.wg => if centG then g else g ^ 2 - 1
  | Var.S i => RatFunc.C (markRInv 𝕜 centF) * ((RatFunc.X - RatFunc.C τ) ^ i * jet f i)
      - RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))
  | Var.T i => RatFunc.C (markRInv 𝕜 centG) * ((RatFunc.X - RatFunc.C τ) ^ i * jet g i)
      - RatFunc.C ((((q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))

private lemma markU_true (sB aB : ℕ) (h : RatFunc 𝕜) :
    markU sB aB true h = (h ^ 2 - 1) ^ aB := by
  rw [markU]; simp

private lemma markU_false (sB aB : ℕ) (h : RatFunc 𝕜) : markU sB aB false h = h ^ sB := by
  rw [markU]; simp

private lemma lev_true (u : ℕ) : lev true u = (-2 : ℤ) ^ u := by rw [lev]; simp

private lemma lev_false (u : ℕ) : lev false u = 1 := by rw [lev]; simp

private lemma facI_true (sB aB Z a : ℕ) :
    facI true sB aB Z a = if sB + 2 * a == Z then 1 else 0 := by
  rw [facI]; simp

private lemma facI_false (sB aB Z a : ℕ) :
    facI false sB aB Z a = if Z < aB then 0 else ((a.choose (Z - aB) : ℕ) : ℤ) := by
  rw [facI, if_neg (by simp), binom_eq_choose]

private lemma eps_succ (j : ℕ) : eps (j + 1) = (-1 : ℤ) ^ j := by
  rcases Nat.even_or_odd j with hj | hj
  · have h2 : (j + 1) % 2 = 1 := by have := Nat.even_iff.1 hj; omega
    rw [eps, hj.neg_one_pow, if_neg (by simp [h2])]
  · have h2 : (j + 1) % 2 = 0 := by have := Nat.odd_iff.1 hj; omega
    rw [eps, hj.neg_one_pow, if_pos (by simp [h2])]

private lemma eps_eq {i : ℕ} (hi : 1 ≤ i) : eps i = (-1 : ℤ) ^ (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact eps_succ j

private lemma mark_lev_inv (center : Bool) (u : ℕ) :
    ((lev center u : ℤ) : RatFunc 𝕜) * RatFunc.C (markRInv 𝕜 center) ^ u = 1 := by
  have h2 : (-2 : 𝕜) ≠ 0 := by norm_num
  rw [← map_intCast (RatFunc.C (K := 𝕜)), ← map_pow, ← map_mul]
  refine Eq.trans (congrArg RatFunc.C ?_) (map_one _)
  cases center with
  | false =>
    rw [lev_false, markRInv]
    norm_num
  | true =>
    rw [lev_true, markRInv]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ h2, one_pow]

private lemma getD_mem_or_eq' {α : Type*} :
    ∀ (l : List α) (k : ℕ) (d : α), l.getD k d ∈ l ∨ l.getD k d = d
  | [], _, _ => Or.inr (by simp)
  | x :: l, 0, d => Or.inl (by simp)
  | x :: l, k + 1, d => by
    rcases getD_mem_or_eq' l k d with h | h
    · exact Or.inl (by simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem x h)
    · exact Or.inr (by simp only [List.getD_cons_succ]; exact h)

private lemma aeval_listSum (val : Var → RatFunc 𝕜) :
    ∀ L : List Pol, MvPolynomial.aeval val L.sum
      = (L.map (fun P => MvPolynomial.aeval val P)).sum
  | [] => by simp
  | P :: L => by
    rw [List.sum_cons, map_add, aeval_listSum val L, List.map_cons, List.sum_cons]

private lemma listSum_mul_congr {α : Type*} {a b : RatFunc 𝕜} (φ ψ : α → RatFunc 𝕜) :
    ∀ (l : List α), (∀ x ∈ l, a * φ x = b * ψ x) →
      a * (l.map φ).sum = b * (l.map ψ).sum
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, mul_add,
      h x (by simp), listSum_mul_congr φ ψ l fun y hy => h y (by simp [hy])]

private lemma cancel_two (LF LG CF CG z xc xd Pc Pd : RatFunc 𝕜)
    (hF : LF * CF = 1) (hG : LG * CG = 1) :
    LF * LG * (z * (CF * xc * Pc) * (CG * xd * Pd)) = xc * xd * (z * Pc * Pd) := by
  linear_combination (LG * CG * (z * xc * xd * Pc * Pd)) * hF + (z * xc * xd * Pc * Pd) * hG

private lemma mul_rearrange (uF uG WF WG z XF XG : RatFunc 𝕜)
    (hF : uF * WF = XF) (hG : uG * WG = XG) :
    uF * uG * (z * WF * WG) = XF * XG * z := by
  linear_combination (uG * WG * z) * hF + XF * z * hG

private lemma mul_rearrange3 (A B L aR aJ PR XJ : RatFunc 𝕜)
    (h1 : A * B * aR = PR) (h2 : L * aJ = XJ) :
    A * B * (L * (aR * aJ)) = XJ * PR := by
  linear_combination (L * aJ) * h1 + PR * h2

private lemma aeval_prodL_mark (val : Var → RatFunc 𝕜) (ctor : ℕ → Var) (F : ℕ → RatFunc 𝕜)
    (ρ : 𝕜) (τ : 𝕜) (p : ℕ)
    (hval : ∀ i, 1 ≤ i → val (ctor i)
      = RatFunc.C ρ * ((RatFunc.X - RatFunc.C τ) ^ i * F i)
        - RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))) :
    ∀ (l : List ℕ), (∀ i ∈ l, 1 ≤ i) →
      MvPolynomial.aeval val (prodL ctor (p : ℤ) l)
        = RatFunc.C ρ ^ l.length * (RatFunc.X - RatFunc.C τ) ^ l.sum * (l.map F).prod
  | [], _ => by
    rw [prodL, List.length_nil, List.sum_nil, List.map_nil, List.prod_nil, map_one]
    ring
  | i :: l, hl => by
    have hi : 1 ≤ i := hl i (by simp)
    have ih := aeval_prodL_mark val ctor F ρ τ p hval l fun j hj => hl j (by simp [hj])
    have hcast : (algebraMap ℤ (RatFunc 𝕜)) ((p : ℤ) * eps i)
        = RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜)) := by
      rw [eps_eq hi, eq_intCast, ← map_intCast (RatFunc.C (K := 𝕜))]
    have hfac : MvPolynomial.aeval val (facL ctor (p : ℤ) i)
        = RatFunc.C ρ * ((RatFunc.X - RatFunc.C τ) ^ i * F i) := by
      rw [facL, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hcast, hval i hi]
      ring
    rw [prodL, map_mul, hfac, ih, List.length_cons, List.sum_cons, List.map_cons, List.prod_cons,
      pow_succ, pow_add]
    ring

lemma mark_jpol (c : Cert) (centF centG : Bool) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ)
    {j : Jet} (hj : jetOK c j = true) :
    ((lev centF j.u * lev centG j.v : ℤ) : RatFunc 𝕜)
        * MvPolynomial.aeval (markVal centF centG f g τ p q) (jpol p q j)
      = (RatFunc.X - RatFunc.C τ) ^ c.w * jetSum f g j := by
  rw [jpol, aeval_listSum, List.map_map, jetSum]
  refine listSum_mul_congr _ _ j.ms fun m hm => ?_
  obtain ⟨hcu, hdv, hw, hc1, hd1⟩ := monoOK_spec (monoOK_of_mem hj hm)
  simp only [Function.comp_apply]
  rw [map_mul, map_mul, MvPolynomial.aeval_C, eq_intCast,
    aeval_prodL_mark (markVal centF centG f g τ p q) Var.S (jet f) (markRInv 𝕜 centF) τ p
      (fun i _ => rfl) m.c (fun i hi => (hc1 i hi).1),
    aeval_prodL_mark (markVal centF centG f g τ p q) Var.T (jet g) (markRInv 𝕜 centG) τ q
      (fun i _ => rfl) m.d (fun i hi => (hd1 i hi).1),
    jetMono, hcu, hdv, ← hw, pow_add, Int.cast_mul]
  exact cancel_two _ _ _ _ _ _ _ _ _ (mark_lev_inv centF j.u) (mark_lev_inv centG j.v)

private lemma aeval_wpol_mark (center : Bool) (sB aB bd a : ℕ) (v : Var)
    (val : Var → RatFunc 𝕜) (h : RatFunc 𝕜) (hv : val v = if center then h else h ^ 2 - 1)
    (hb1 : sB + 2 * a ≤ bd) (hb2 : aB + a ≤ bd) :
    markU sB aB center h * MvPolynomial.aeval val (wpol center sB aB bd a v)
      = h ^ sB * (h ^ 2 - 1) ^ aB * h ^ (2 * a) := by
  have hsum : MvPolynomial.aeval val (wpol center sB aB bd a v)
      = ∑ Z ∈ Finset.range (bd + 1),
          ((facI center sB aB Z a : ℤ) : RatFunc 𝕜) * val v ^ Z := by
    rw [wpol, map_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X, eq_intCast]
  rw [hsum]
  cases center with
  | true =>
    have hv' : val v = h := by rw [hv]; simp
    have hone : ∑ Z ∈ Finset.range (bd + 1),
        ((facI true sB aB Z a : ℤ) : RatFunc 𝕜) * val v ^ Z = h ^ (sB + 2 * a) := by
      rw [Finset.sum_eq_single (sB + 2 * a)]
      · rw [facI_true, if_pos (by simp), hv']
        norm_num
      · intro Z _ hZ
        rw [facI_true, if_neg (by simp; omega)]
        norm_num
      · intro hmem
        exact absurd (Finset.mem_range.2 (by omega)) hmem
    rw [hone, markU_true, pow_add]
    ring
  | false =>
    have hv' : val v = h ^ 2 - 1 := by rw [hv]; simp
    have hstep1 : ∑ Z ∈ Finset.range (bd + 1),
          ((facI false sB aB Z a : ℤ) : RatFunc 𝕜) * val v ^ Z
        = ∑ Z ∈ Finset.range (aB + (a + 1)),
          ((facI false sB aB Z a : ℤ) : RatFunc 𝕜) * val v ^ Z := by
      refine (Finset.sum_subset (Finset.range_subset.2 fun x hx => Finset.mem_range.2 (by omega))
        ?_).symm
      intro Z hZ hZ'
      simp only [Finset.mem_range] at hZ hZ'
      rw [facI_false, if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      norm_num
    have hstep2 : ∑ Z ∈ Finset.range (aB + (a + 1)),
          ((facI false sB aB Z a : ℤ) : RatFunc 𝕜) * val v ^ Z
        = (h ^ 2 - 1) ^ aB * ((h ^ 2 - 1) + 1) ^ a := by
      rw [Finset.sum_range_add]
      have hz1 : ∑ Z ∈ Finset.range aB,
          ((facI false sB aB Z a : ℤ) : RatFunc 𝕜) * val v ^ Z = 0 := by
        refine Finset.sum_eq_zero fun Z hZ => ?_
        rw [Finset.mem_range] at hZ
        rw [facI_false, if_pos hZ]
        norm_num
      rw [hz1, zero_add, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [facI_false, if_neg (by omega), Nat.add_sub_cancel_left, hv', pow_add]
      push_cast
      ring
    have hone : ((h ^ 2 - 1 : RatFunc 𝕜) + 1) = h ^ 2 := by ring
    rw [hstep1, hstep2, markU_false, hone, ← pow_mul]
    ring

lemma mark_rpol (c : Cert) (centF centG : Bool) (f g : RatFunc 𝕜) (τ : 𝕜) (p q k : ℕ)
    (hrk : ∀ r ∈ c.rows.getD k [], r.a ≤ c.w ∧ r.b ≤ c.w) :
    markU c.s c.A centF f * markU c.t0 c.B centG g
        * MvPolynomial.aeval (markVal centF centG f g τ p q) (rpol c centF centG k)
      = f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B
        * rowSum f g (c.rows.getD k []) := by
  rw [rpol, aeval_listSum, List.map_map, rowSum]
  refine listSum_mul_congr _ _ (c.rows.getD k []) fun r hr => ?_
  have hra := (hrk r hr).1
  have hrb := (hrk r hr).2
  have hA := aeval_wpol_mark centF c.s c.A (lbound c) r.a Var.wf
    (markVal centF centG f g τ p q) f rfl (by rw [lbound]; omega) (by rw [lbound]; omega)
  have hB := aeval_wpol_mark centG c.t0 c.B (lbound c) r.b Var.wg
    (markVal centF centG f g τ p q) g rfl (by rw [lbound]; omega) (by rw [lbound]; omega)
  simp only [Function.comp_apply]
  rw [map_mul, map_mul, MvPolynomial.aeval_C, eq_intCast, mul_rearrange _ _ _ _ _ _ _ hA hB]
  ring

theorem Jval_mark_expand (c : Cert) (hc : certOK c = true) (centF centG : Bool)
    (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ) :
    (RatFunc.X - RatFunc.C τ) ^ c.w * Jval c f g
      = markU c.s c.A centF f * markU c.t0 c.B centG g
        * MvPolynomial.aeval (markVal centF centG f g τ p q) (Pi c centF centG p q) := by
  obtain ⟨hs, ht0, hA, hB, ho, hw3, hlen, hjets, hrows⟩ := certOK_spec hc
  have hL : (RatFunc.X - RatFunc.C τ) ^ c.w * Jval c f g
      = ∑ k ∈ Finset.range c.jets.length,
        ((RatFunc.X - RatFunc.C τ) ^ c.w
            * (f ^ c.s * g ^ c.t0 * (f ^ 2 - 1) ^ c.A * (g ^ 2 - 1) ^ c.B))
          * (rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    rw [Jval, ← mul_assoc, Finset.mul_sum]
  rw [hL, Pi, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hjk : jetOK c (c.jets.getD k ⟨0, 0, []⟩) = true := jetOK_getD hjets k
  have hrk : ∀ r ∈ c.rows.getD k [], r.a ≤ c.w ∧ r.b ≤ c.w := by
    intro r hr
    rcases getD_mem_or_eq' c.rows k ([] : List Row) with h | h
    · exact hrows _ h r hr
    · rw [h] at hr
      exact absurd hr (by simp)
  refine Eq.symm ?_
  rw [map_mul (MvPolynomial.aeval (markVal centF centG f g τ p q)),
    map_mul (MvPolynomial.aeval (markVal centF centG f g τ p q)), MvPolynomial.aeval_C,
    eq_intCast, mul_rearrange3 _ _ _ _ _ _ _ (mark_rpol c centF centG f g τ p q k hrk)
      (mark_jpol c centF centG f g τ p q hjk)]
  ring

private lemma markRInv_mul_markR (center : Bool) :
    (markRInv 𝕜 center) * ((markR center : ℤ) : 𝕜) = 1 := by
  cases center with
  | false =>
    simp only [markRInv, markR]
    norm_num
  | true =>
    simp only [markRInv, markR]
    rw [show (((-2 : ℤ) : 𝕜)) = (-2 : 𝕜) by norm_num]
    exact inv_mul_cancel₀ (by norm_num)

lemma markVal_S_ordGE (centF centG : Bool) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ)
    (hres : Res f τ (markR centF * (p : ℤ))) {i : ℕ} (hi : 1 ≤ i) :
    RF.OrdGE τ (i : ℤ) (markVal centF centG f g τ p q (Var.S i)) := by
  have hc : RatFunc.C (markRInv 𝕜 centF)
        * RatFunc.C (((markR centF * (p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))
      = RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜)) := by
    rw [← map_mul]
    congr 1
    push_cast
    linear_combination ((p : 𝕜) * (-1 : 𝕜) ^ (i - 1)) * markRInv_mul_markR (𝕜 := 𝕜) centF
  have hval : markVal centF centG f g τ p q (Var.S i)
      = RatFunc.C (markRInv 𝕜 centF)
        * ((RatFunc.X - RatFunc.C τ) ^ i * jet f i
          - RatFunc.C (((markR centF * (p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))) := by
    rw [markVal, mul_sub, hc]
  rw [hval]
  simpa using (RF.OrdGE.C τ (markRInv 𝕜 centF)).mul (jet_at_mark hres hi)

lemma markVal_T_ordGE (centF centG : Bool) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ)
    (hres : Res g τ (markR centG * (q : ℤ))) {i : ℕ} (hi : 1 ≤ i) :
    RF.OrdGE τ (i : ℤ) (markVal centF centG f g τ p q (Var.T i)) := by
  have hc : RatFunc.C (markRInv 𝕜 centG)
        * RatFunc.C (((markR centG * (q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))
      = RatFunc.C ((((q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜)) := by
    rw [← map_mul]
    congr 1
    push_cast
    linear_combination ((q : 𝕜) * (-1 : 𝕜) ^ (i - 1)) * markRInv_mul_markR (𝕜 := 𝕜) centG
  have hval : markVal centF centG f g τ p q (Var.T i)
      = RatFunc.C (markRInv 𝕜 centG)
        * ((RatFunc.X - RatFunc.C τ) ^ i * jet g i
          - RatFunc.C (((markR centG * (q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))) := by
    rw [markVal, mul_sub, hc]
  rw [hval]
  simpa using (RF.OrdGE.C τ (markRInv 𝕜 centG)).mul (jet_at_mark hres hi)

theorem ordGE_Jval_mark_expand (c : Cert) (hc : certOK c = true) (centF centG : Bool)
    {f g : RatFunc 𝕜} {τ : 𝕜} {p q : ℕ}
    (hwf : RF.OrdGE τ (p : ℤ) (markVal centF centG f g τ p q Var.wf))
    (hwg : RF.OrdGE τ (q : ℤ) (markVal centF centG f g τ p q Var.wg))
    (hS : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (markVal centF centG f g τ p q (Var.S i)))
    (hT : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (markVal centF centG f g τ p q (Var.T i)))
    (hufne : markU c.s c.A centF f ≠ 0) (hugne : markU c.t0 c.B centG g ≠ 0)
    (huf : RF.ordAt τ (markU c.s c.A centF f) = 0)
    (hug : RF.ordAt τ (markU c.t0 c.B centG g) = 0)
    (hmarks : ∀ (Xf Yg : ℕ) (D₁ D₂ : List ℕ), 1 ≤ Xf → 1 ≤ Yg →
      p * Xf + q * Yg + D₁.sum + D₂.sum < c.w → specCoef c centF centG Xf Yg p q D₁ D₂ = 0) :
    RF.OrdGE τ 0 (Jval c f g) :=
  ordGE_Jval_mark c hc centF centG (markVal centF centG f g τ p q) (markU c.s c.A centF f)
    (markU c.t0 c.B centG g) hwf hwg hS hT hufne hugne huf hug
    (Jval_mark_expand c hc centF centG f g τ p q) hmarks

end JSP773.TriC2
end
end

/- TriC7Mark -/
section
noncomputable section

namespace JSP773.TriC7

open JSP773.TriC0 JSP773.TriC2

private lemma natSum_eq_sum : ∀ l : List ℕ, JSP773.TriC3.natSum l = l.sum
  | [] => by rw [JSP773.TriC3.natSum, List.sum_nil]
  | i :: l => by rw [JSP773.TriC3.natSum, List.sum_cons, natSum_eq_sum l]

private lemma monoOK_of_monoWF {c : Cert} {j : Jet} {m : Mono}
    (h : JSP773.TriC3.monoWF c.w c.o j.u j.v (JSP773.TriC3.facN c.w) m = true) :
    monoOK c j m = true := by
  rw [JSP773.TriC3.monoWF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, hc1⟩, hd1⟩, -⟩ := h
  rw [monoOK]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hu, hv⟩, ?_⟩, hc1⟩, hd1⟩
  rw [← natSum_eq_sum, ← natSum_eq_sum]
  exact hw

theorem certOK_of_wf {c : Cert} (h1 : JSP773.TriC1.certWF c = true)
    (h3 : JSP773.TriC3.certWF3 c = true) : certOK c = true := by
  rw [JSP773.TriC1.certWF] at h1
  rw [JSP773.TriC3.certWF3] at h3
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h1 h3
  obtain ⟨⟨⟨⟨⟨⟨⟨hw3, -⟩, -⟩, -⟩, -⟩, hlen⟩, -⟩, hrows⟩ := h1
  obtain ⟨⟨⟨⟨⟨⟨⟨-, ho⟩, hs⟩, ht0⟩, hA⟩, hB⟩, -⟩, hjets⟩ := h3
  rw [certOK]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hs, ht0⟩, hA⟩, hB⟩, ho⟩, hw3⟩, hlen⟩, ?_⟩, hrows⟩
  rw [JSP773.TriC3.jetsWF] at hjets
  simp only [List.all_eq_true] at hjets
  intro j hj
  rw [jetOK]
  simp only [List.all_eq_true]
  intro m hm
  exact monoOK_of_monoWF (hjets j hj m hm)

theorem ph_smul : ∀ (P : List ℤ) (M N t : ℤ),
    JSP773.TriC3.ph P (t * M) (t * N) = t ^ (P.length - 1) * JSP773.TriC3.ph P M N
  | [], M, N, t => by rw [JSP773.TriC3.ph, JSP773.TriC3.ph, mul_zero]
  | [p], M, N, t => by
      rw [JSP773.TriC3.ph, JSP773.TriC3.ph, JSP773.TriC3.ph, JSP773.TriC3.ph]
      simp
  | p :: q :: Q, M, N, t => by
      have ih := ph_smul (q :: Q) M N t
      show p * (t * M) ^ (q :: Q).length + t * N * JSP773.TriC3.ph (q :: Q) (t * M) (t * N)
        = t ^ ((p :: q :: Q).length - 1)
          * (p * M ^ (q :: Q).length + N * JSP773.TriC3.ph (q :: Q) M N)
      rw [ih]
      simp only [List.length_cons, Nat.add_sub_cancel, mul_pow]
      ring

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma C_ne_zero_rf {c : 𝕜} (hc : c ≠ 0) : (RatFunc.C c : RatFunc 𝕜) ≠ 0 := by
  rw [show (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) from
    (RatFunc.algebraMap_C c).symm]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.2 hc)

private lemma ordAt_one' (τ : 𝕜) : RF.ordAt τ (1 : RatFunc 𝕜) = 0 := by
  rw [show (1 : RatFunc 𝕜) = RatFunc.C 1 from (map_one _).symm, RF.ordAt_C τ one_ne_zero]

private lemma ordGE_one' (τ : 𝕜) : RF.OrdGE τ 0 (1 : RatFunc 𝕜) :=
  Or.inr (le_of_eq (ordAt_one' τ).symm)

private lemma ordAt_eq_zero_aux {τ : 𝕜} {x y : RatFunc 𝕜} {c : 𝕜} (hc : c ≠ 0)
    (hxy : x - y = RatFunc.C c) (hx : 0 < RF.ordAt τ x) (hy0 : 0 ≤ RF.ordAt τ y) :
    RF.ordAt τ y = 0 := by
  rcases eq_or_lt_of_le hy0 with h | h
  · exact h.symm
  · exfalso
    have h1 : RF.OrdGE τ 1 x := Or.inr (by omega)
    have h2 : RF.OrdGE τ 1 y := Or.inr (by omega)
    have h3 : RF.OrdGE τ 1 (x - y) := h1.sub h2
    rw [hxy] at h3
    rcases h3 with h4 | h4
    · exact C_ne_zero_rf hc h4
    · rw [RF.ordAt_C τ hc] at h4
      omega

theorem mark_data (s A : ℕ) {f : RatFunc 𝕜} {τ : 𝕜}
    (hf : RF.OrdGE τ 0 f) (hfne : f ≠ 0) (hf1 : f - 1 ≠ 0) (hf2 : f + 1 ≠ 0)
    (hmark : IsMarkC f τ) :
    ∃ (cen : Bool) (p : ℕ), 1 ≤ p ∧
      RF.ordAt τ (if cen then f else f ^ 2 - 1) = (p : ℤ) ∧
      markU s A cen f ≠ 0 ∧ RF.ordAt τ (markU s A cen f) = 0 ∧
      Res f τ (markR cen * (p : ℤ)) := by
  have hone : RF.OrdGE τ 0 (1 : RatFunc 𝕜) := ordGE_one' τ
  have hwne : (f ^ 2 - 1 : RatFunc 𝕜) ≠ 0 := by
    intro hcon
    refine hf1 ?_
    have h : (f - 1) * (f + 1) = 0 := by linear_combination hcon
    rcases mul_eq_zero.1 h with h' | h'
    · exact h'
    · exact absurd h' hf2
  have hab : RF.ordAt τ (f ^ 2 - 1) = RF.ordAt τ (f - 1) + RF.ordAt τ (f + 1) := by
    rw [show (f ^ 2 - 1 : RatFunc 𝕜) = (f - 1) * (f + 1) from by ring, RF.ordAt_mul τ hf1 hf2]
  have hc0 : 0 ≤ RF.ordAt τ f := hf.resolve_left hfne
  have ha : 0 ≤ RF.ordAt τ (f - 1) := (hf.sub hone).resolve_left hf1
  have hb : 0 ≤ RF.ordAt τ (f + 1) := (hf.add hone).resolve_left hf2
  have hsplit : RF.ordAt τ (f * (f ^ 2 - 1)) = RF.ordAt τ f + RF.ordAt τ (f ^ 2 - 1) :=
    RF.ordAt_mul τ hfne hwne
  rw [IsMarkC, hsplit, hab] at hmark
  have hres := res_of τ hfne hf1 hf2
  by_cases hcen : 0 < RF.ordAt τ f
  ·
    have ha0 : RF.ordAt τ (f - 1) = 0 := by
      refine ordAt_eq_zero_aux (c := (1 : 𝕜)) one_ne_zero ?_ hcen ha
      rw [show (RatFunc.C (1 : 𝕜) : RatFunc 𝕜) = 1 from map_one _]
      ring
    have hb0 : RF.ordAt τ (f + 1) = 0 := by
      refine ordAt_eq_zero_aux (c := (-1 : 𝕜)) (by norm_num) ?_ hcen hb
      rw [show (RatFunc.C (-1 : 𝕜) : RatFunc 𝕜) = -1 from by rw [map_neg, map_one]]
      ring
    refine ⟨true, (RF.ordAt τ f).toNat, by omega, ?_, ?_, ?_, ?_⟩
    · show RF.ordAt τ f = (((RF.ordAt τ f).toNat : ℕ) : ℤ)
      omega
    · show ((f ^ 2 - 1 : RatFunc 𝕜) ^ A) ≠ 0
      exact pow_ne_zero A hwne
    · show RF.ordAt τ ((f ^ 2 - 1 : RatFunc 𝕜) ^ A) = 0
      rw [RF.ordAt_pow, hab, ha0, hb0]
      ring
    · have hN : RF.ordAt τ (f - 1) + RF.ordAt τ (f + 1) - 2 * RF.ordAt τ f
          = markR true * ((RF.ordAt τ f).toNat : ℤ) := by
        simp only [markR]
        omega
      rw [hN] at hres
      exact hres
  ·
    have hc0' : RF.ordAt τ f = 0 := by omega
    refine ⟨false, (RF.ordAt τ (f ^ 2 - 1)).toNat, by omega, ?_, ?_, ?_, ?_⟩
    · show RF.ordAt τ (f ^ 2 - 1) = (((RF.ordAt τ (f ^ 2 - 1)).toNat : ℕ) : ℤ)
      omega
    · show (f ^ s) ≠ 0
      exact pow_ne_zero s hfne
    · show RF.ordAt τ (f ^ s) = 0
      rw [RF.ordAt_pow, hc0', mul_zero]
    · have hN : RF.ordAt τ (f - 1) + RF.ordAt τ (f + 1) - 2 * RF.ordAt τ f
          = markR false * ((RF.ordAt τ (f ^ 2 - 1)).toNat : ℤ) := by
        simp only [markR]
        omega
      rw [hN] at hres
      exact hres

theorem ordGE_Jval_common_mark (c : Cert) (hc : certOK c = true) {f g : RatFunc 𝕜} {τ : 𝕜}
    (hf : RF.OrdGE τ 0 f) (hfne : f ≠ 0) (hf1 : f - 1 ≠ 0) (hf2 : f + 1 ≠ 0)
    (hg : RF.OrdGE τ 0 g) (hgne : g ≠ 0) (hg1 : g - 1 ≠ 0) (hg2 : g + 1 ≠ 0)
    (hmarks : ∀ (centF centG : Bool) (X Y p q : ℕ) (D₁ D₂ : List ℕ),
      1 ≤ X → 1 ≤ Y → 1 ≤ p → 1 ≤ q → p * X + q * Y + D₁.sum + D₂.sum < c.w →
      specCoef c centF centG X Y p q D₁ D₂ = 0)
    (hmf : IsMarkC f τ) (hmg : IsMarkC g τ) : RF.OrdGE τ 0 (Jval c f g) := by
  obtain ⟨hs, ht0, hA, hB, ho, hw3, hlen, hjets, hrows⟩ := certOK_spec hc
  obtain ⟨cenF, p, hp, hpord, hufne, huf, hresf⟩ := mark_data c.s c.A hf hfne hf1 hf2 hmf
  obtain ⟨cenG, q, hq, hqord, hugne, hug, hresg⟩ := mark_data c.t0 c.B hg hgne hg1 hg2 hmg
  have hvf : markVal cenF cenG f g τ p q Var.wf = (if cenF then f else f ^ 2 - 1) := rfl
  have hvg : markVal cenF cenG f g τ p q Var.wg = (if cenG then g else g ^ 2 - 1) := rfl
  refine ordGE_Jval_mark_expand c hc cenF cenG (p := p) (q := q) ?_ ?_
    (fun i hi => markVal_S_ordGE cenF cenG f g τ p q hresf hi)
    (fun i hi => markVal_T_ordGE cenF cenG f g τ p q hresg hi)
    hufne hugne huf hug
    (fun X Y D₁ D₂ hX hY hlt => hmarks cenF cenG X Y p q D₁ D₂ hX hY hp hq hlt)
  · refine Or.inr (le_of_eq ?_)
    rw [hvf, hpord]
  · refine Or.inr (le_of_eq ?_)
    rw [hvg, hqord]

end JSP773.TriC7

end
end

/- TriC7Coord -/
section
noncomputable section

namespace JSP773.TriC7

open Polynomial JSP773.TriC0 JSP773.TriC2

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def triP (F : 𝕜[X]) : RatFunc 𝕜 := RF.ofPoly (F + C 2)

def triL (m : ℕ) (F : 𝕜[X]) : RatFunc 𝕜 :=
  RF.ofPoly (F + C 2 * X ^ m) / RF.ofPoly (X ^ m : 𝕜[X])

private lemma prod3' (y : 𝕜) :
    (y + 2) * ((y + 2) ^ 2 - 1) = ∏ i ∈ Finset.Icc (1 : ℕ) 3, (y + (i : 𝕜)) := by
  have h : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  push_cast
  ring

private lemma prod3L (y z : 𝕜) :
    (y + 2 * z) * ((y + 2 * z) ^ 2 - z ^ 2) = ∏ i ∈ Finset.Icc (1 : ℕ) 3, (y + (i : 𝕜) * z) := by
  have h : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  push_cast
  ring

private lemma ordAt_ofPoly_pos {Q : 𝕜[X]} (hQ : Q ≠ 0) (τ : 𝕜) :
    0 < RF.ordAt τ (RF.ofPoly Q) ↔ Q.eval τ = 0 := by
  rw [RF.ordAt_ofPoly τ hQ]
  constructor
  · intro h
    have h1 : 0 < Q.rootMultiplicity τ := by exact_mod_cast h
    exact (rootMultiplicity_pos hQ).1 h1
  · intro h
    exact_mod_cast (rootMultiplicity_pos hQ).2 h

private lemma add_C_ne_zero {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) (a : 𝕜) : F + C a ≠ 0 := by
  intro hc
  have h := natDegree_add_C (p := F) (a := a)
  rw [hc, natDegree_zero] at h
  omega

lemma triP_reg (F : 𝕜[X]) (τ : 𝕜) : RF.OrdGE τ 0 (triP F) := RF.OrdGE.ofPoly τ _

lemma ordInf_triP (F : 𝕜[X]) : RF.ordInf (triP F) = -(F.natDegree : ℤ) := by
  rw [triP, RF.ordInf_ofPoly, natDegree_add_C]

lemma isMarkC_triP {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) (τ : 𝕜) :
    IsMarkC (triP F) τ ↔ (∏ i ∈ Finset.Icc (1 : ℕ) 3, (F.eval τ + (i : 𝕜))) = 0 := by
  set P : 𝕜[X] := F + C 2 with hP
  have hP0 : P ≠ 0 := add_C_ne_zero hF 2
  have hPm : P ^ 2 - 1 ≠ 0 := by
    intro hc
    have h2 : P ^ 2 = 1 := by linear_combination hc
    have h3 : (P ^ 2).natDegree = 0 := by rw [h2, natDegree_one]
    rw [natDegree_pow, hP, natDegree_add_C] at h3
    omega
  have hmap : triP F * ((triP F) ^ 2 - 1) = RF.ofPoly (P * (P ^ 2 - 1)) := by
    rw [triP, ← hP]
    show _ = algebraMap 𝕜[X] (RatFunc 𝕜) _
    rw [map_mul, map_sub, map_pow, map_one]
  have hev : (P * (P ^ 2 - 1)).eval τ = ∏ i ∈ Finset.Icc (1 : ℕ) 3, (F.eval τ + (i : 𝕜)) := by
    rw [← prod3', hP]
    simp only [eval_mul, eval_sub, eval_pow, eval_one, eval_add, eval_C]
  rw [IsMarkC, hmap, ordAt_ofPoly_pos (mul_ne_zero hP0 hPm) τ, hev]

private lemma lauN_ne_zero {m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) (a : 𝕜) :
    F + C a * X ^ m ≠ 0 := by
  intro hc
  refine hF0 ?_
  have h := congrArg (fun p => Polynomial.eval 0 p) hc
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero,
    zero_pow (by omega : m ≠ 0), mul_zero, add_zero] at h
  exact h

private lemma ofPoly_Xpow_ne_zero (m : ℕ) : (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) ≠ 0 :=
  RatFunc.algebraMap_ne_zero (pow_ne_zero m X_ne_zero)

private lemma rm_Xpow_ne {m : ℕ} (hm : 1 ≤ m) {τ : 𝕜} (hτ : τ ≠ 0) :
    (X ^ m : 𝕜[X]).rootMultiplicity τ = 0 :=
  rootMultiplicity_eq_zero (by simp [IsRoot, hτ, (by omega : m ≠ 0)])

private lemma rm_Xpow_zero (m : ℕ) : (X ^ m : 𝕜[X]).rootMultiplicity (0 : 𝕜) = m := by
  rw [show (X : 𝕜[X]) ^ m = (X - C (0 : 𝕜)) ^ m from by rw [map_zero, sub_zero],
    rootMultiplicity_X_sub_C_pow]

lemma triL_reg {m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) {τ : 𝕜} (hτ : τ ≠ 0) :
    RF.OrdGE τ 0 (triL m F) := by
  refine Or.inr ?_
  rw [triL, RF.ordAt_div_poly τ (lauN_ne_zero hm hF0 2) (pow_ne_zero m X_ne_zero),
    rm_Xpow_ne hm hτ]
  simp

lemma ordAt_triL_zero {m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) :
    RF.ordAt 0 (triL m F) = -(m : ℤ) := by
  have hN : (F + C 2 * X ^ m).eval (0 : 𝕜) ≠ 0 := by
    simpa [zero_pow (by omega : m ≠ 0)] using hF0
  rw [triL, RF.ordAt_div_poly 0 (lauN_ne_zero hm hF0 2) (pow_ne_zero m X_ne_zero),
    rm_Xpow_zero, rootMultiplicity_eq_zero (by rwa [IsRoot])]
  simp

lemma ordInf_triL {m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hdF : F.natDegree = 2 * m) :
    RF.ordInf (triL m F) = -(m : ℤ) := by
  have hdeg : (F + C 2 * X ^ m : 𝕜[X]).natDegree = 2 * m := by
    have h1 : (C (2 : 𝕜) * X ^ m).natDegree ≤ m :=
      (natDegree_C_mul_le _ _).trans (le_of_eq (natDegree_X_pow m))
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hdF]
  have hF : F + C 2 * X ^ m ≠ (0 : 𝕜[X]) := by
    intro hc
    rw [hc, natDegree_zero] at hdeg
    omega
  rw [triL, RF.ordInf_div_poly hF (pow_ne_zero m X_ne_zero), natDegree_X_pow, hdeg]
  push_cast
  ring

lemma isMarkC_triL {m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) {τ : 𝕜} (hτ : τ ≠ 0) :
    IsMarkC (triL m F) τ ↔ (∏ i ∈ Finset.Icc (1 : ℕ) 3, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 := by
  set N : 𝕜[X] := F + C 2 * X ^ m with hN
  have hXm : (X ^ m : 𝕜[X]) ≠ 0 := pow_ne_zero m X_ne_zero
  have hN0 : N ≠ 0 := lauN_ne_zero hm hF0 2
  have hNm : N - X ^ m ≠ (0 : 𝕜[X]) := by
    intro hc
    refine hF0 ?_
    have h := congrArg (Polynomial.eval (0 : 𝕜)) hc
    simpa [hN, zero_pow (by omega : m ≠ 0)] using h
  have hNp : N + X ^ m ≠ (0 : 𝕜[X]) := by
    intro hc
    refine hF0 ?_
    have h := congrArg (Polynomial.eval (0 : 𝕜)) hc
    simpa [hN, zero_pow (by omega : m ≠ 0)] using h
  have hsq : N ^ 2 - (X ^ m) ^ 2 ≠ (0 : 𝕜[X]) := by
    rw [show N ^ 2 - (X ^ m : 𝕜[X]) ^ 2 = (N - X ^ m) * (N + X ^ m) from by ring]
    exact mul_ne_zero hNm hNp
  have hQ : N * (N ^ 2 - (X ^ m) ^ 2) ≠ (0 : 𝕜[X]) := mul_ne_zero hN0 hsq
  have hD : ((X ^ m : 𝕜[X]) ^ 3) ≠ 0 := pow_ne_zero 3 hXm
  have key : triL m F * ((triL m F) ^ 2 - 1)
      = RF.ofPoly (N * (N ^ 2 - (X ^ m) ^ 2)) / RF.ofPoly ((X ^ m : 𝕜[X]) ^ 3) := by
    have e1 : (RF.ofPoly (N * (N ^ 2 - (X ^ m) ^ 2)) : RatFunc 𝕜)
        = RF.ofPoly N * ((RF.ofPoly N) ^ 2 - (RF.ofPoly (X ^ m : 𝕜[X])) ^ 2) := by
      show algebraMap 𝕜[X] (RatFunc 𝕜) _ = _
      rw [map_mul, map_sub, map_pow, map_pow]
    have e2 : (RF.ofPoly ((X ^ m : 𝕜[X]) ^ 3) : RatFunc 𝕜) = (RF.ofPoly (X ^ m : 𝕜[X])) ^ 3 := by
      show algebraMap 𝕜[X] (RatFunc 𝕜) _ = _
      rw [map_pow]
    have hvne : (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) ≠ 0 := ofPoly_Xpow_ne_zero m
    rw [triL, ← hN, e1, e2]
    field_simp
  have hev : (N * (N ^ 2 - (X ^ m) ^ 2)).eval τ
      = ∏ i ∈ Finset.Icc (1 : ℕ) 3, (F.eval τ + (i : 𝕜) * τ ^ m) := by
    rw [← prod3L, hN]
    simp only [eval_mul, eval_sub, eval_pow, eval_add, eval_C, eval_X]
  have hrm : ((X ^ m : 𝕜[X]) ^ 3).rootMultiplicity τ = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot, hτ, (by omega : m ≠ 0)])
  rw [IsMarkC, key, RF.ordAt_div_poly τ hQ hD, hrm, Nat.cast_zero, sub_zero]
  constructor
  · intro h
    have h1 : 0 < (N * (N ^ 2 - (X ^ m) ^ 2)).rootMultiplicity τ := by exact_mod_cast h
    have h2 := (rootMultiplicity_pos hQ).1 h1
    rw [IsRoot, hev] at h2
    exact h2
  · intro h
    have h2 : (N * (N ^ 2 - (X ^ m) ^ 2)).IsRoot τ := by rw [IsRoot, hev]; exact h
    exact_mod_cast (rootMultiplicity_pos hQ).2 h2

end JSP773.TriC7

end
end

/- PackCore -/
section
namespace JSP773.Pack

open JSP773.TriC0 JSP773.TriC1

structure Grid where
  bits : ℕ
  stride : ℕ
  extra : List ℕ

def dig (g : Grid) (i : ℕ) : ℕ := g.stride*i + g.extra.getD i 0

def word (g : Grid) : List ℕ → ℕ
 | [] => 1
 | i :: t =>
   let a := word g t
   a + (a <<< (g.bits * dig g i))

def polySum (g : Grid) : List Mono → Int
 | [] => 0
 | m :: ms => ((m.zp : Int) - m.zn) * (word g m.d : Int) + polySum g ms

def valJ (g : Grid) (w : ℕ) (j : Jet) : Int :=
 if (w+j.u+j.v) % 2 == 0 then polySum g j.ms else -(polySum g j.ms)

def contrib (g : Grid) (w : ℕ) (a b : Bool) (ft gt : List ℕ) (p q : ℕ)
    (j : Jet) (rs : List Row) : Int :=
 let z := zOf a b ft gt j rs
 if z.2 == 0 then 0 else
 let f := (z.2 * p^j.u * q^j.v : ℕ)
 (if z.1 then -(f : Int) else (f : Int)) * valJ g w j

def linSum (g : Grid) (w : ℕ) (a b : Bool) (ft gt : List ℕ) (p q : ℕ) :
    List Jet → List (List Row) → Int
 | j :: js, rs :: rss =>
   contrib g w a b ft gt p q j rs + linSum g w a b ft gt p q js rss
 | _, _ => 0

def chk (g : Grid) (c : Cert) (a b : Bool) (x y p q : ℕ) : Bool :=
 let ft := facTab a c.s c.A x c.w
 let gt := facTab b c.t0 c.B y c.w
 let z := linSum g c.w a b ft gt p q c.jets c.rows
 z.natAbs % (1 <<< (g.bits*g.stride*(c.w-(p*x+q*y)))) == 0

def eligible (a : Bool) (s h x : ℕ) : Bool :=
 if a then s ≤ x && s % 2==x % 2 else decide (h ≤ x)

def block (g : Grid) (c : Cert) (r : Bool × Bool × ℕ × ℕ) : Bool :=
 let a:=r.1
 let b:=r.2.1
 let x:=r.2.2.1
 let y:=r.2.2.2
 if eligible a c.s c.A x && eligible b c.t0 c.B y then
  (pqList c.w x y).all (fun z => chk g c a b x y z.1 z.2)
 else true

def gridLow : Grid := ⟨750,58,[0,0,11,13,19,1]⟩
def gridMiddle : Grid := ⟨1430,40,[0,0,2,11,14]⟩
def gridHigh : Grid := ⟨455,40,[0,0,2,11,14]⟩

end JSP773.Pack
end

/- PackEval -/
section
noncomputable section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 MvPolynomial

variable {c : Cert} {j : Jet}

lemma mData {m : Mono} (h : monoOK c j m = true) :
    m.c.length = j.u ∧ m.d.length = j.v ∧ m.c.sum + m.d.sum = c.w ∧
    (∀ i ∈ m.c, 1 ≤ i ∧ i ≤ c.o) ∧ (∀ i ∈ m.d, 1 ≤ i ∧ i ≤ c.o) := by
  simpa only [monoOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    and_assoc] using h

lemma mValid (hj : jetOK c j = true) {m : Mono} (hm : m ∈ j.ms) : monoOK c j m = true :=
  List.all_eq_true.mp hj m hm

def linear (c : Cert) (a b : Bool) (x y p q : ℕ) : List Jet → List (List Row) → Pol
  | j :: js, r :: rs => C (rowAggJ c a b x y j r) * jpol p q j + linear c a b x y p q js rs
  | _, _ => 0

lemma linear_coeff (a b : Bool) (x y p q : ℕ) (s t : List ℕ) {js : List Jet}
    (hj : ∀ j ∈ js, jetOK c j = true) (rs : List (List Row)) :
    (AddMonoidAlgebra.coeff (linear c a b x y p q js rs)) (JSP773.TriC2.mon Var.S s + JSP773.TriC2.mon Var.T t) =
      specList c a b x y p q s t js rs := by
  induction js generalizing rs with
  | nil => cases rs <;> simp [linear, specList]
  | cons j js ih =>
    cases rs with
    | nil => simp [linear, specList]
    | cons r rs =>
      rw [linear, specList, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_jpol (hj j (by simp)),
        ih (fun u hu => hj u (by simp [hu])), specTermJ, foldl_add_eq_sum, zero_add]
      ring

lemma goal_coeff (a b : Bool) (x y p q : ℕ) (s t : List ℕ)
    (hj : ∀ j ∈ c.jets, jetOK c j = true) (hlen : c.rows.length = c.jets.length) :
    (AddMonoidAlgebra.coeff (linear c a b x y p q c.jets c.rows)) (JSP773.TriC2.mon Var.S s + JSP773.TriC2.mon Var.T t) =
      specCoef c a b x y p q s t := by
  rw [linear_coeff a b x y p q s t hj, specCoef_eq_range,
    specList_eq_range c a b x y p q s t c.jets c.rows hlen.symm]

def radix (g : Grid) : ℤ := 2 ^ g.bits

def input (g : Grid) (q : ℕ) : Var → ℤ
  | Var.T i => q * eps i * radix g ^ dig g i
  | Var.S _ => 0
  | _ => 0

lemma sign_eps (i : ℕ) : eps i = (-1 : ℤ) ^ (i+1) := by
  rw [eps, pow_succ, neg_one_pow_mod]
  simp only [beq_iff_eq]
  split_ifs <;> first | omega | norm_num

lemma eval_f (g : Grid) (p q : ℕ) (l : List ℕ) :
    eval (input g q) (prodL Var.S (p : ℤ) l) =
      (p : ℤ)^l.length * (-1 : ℤ)^(l.sum+l.length) := by
  induction l with
  | nil => simp [prodL]
  | cons i l ih =>
    rw [prodL, map_mul, ih, facL, map_add, eval_C, eval_X, input, sign_eps,
        List.length_cons, List.sum_cons, pow_succ,
        show i + l.sum + (l.length + 1) = (i+1)+(l.sum+l.length) by omega, pow_add]
    ring

lemma eval_g (g : Grid) (q : ℕ) (l : List ℕ) :
    eval (input g q) (prodL Var.T (q : ℤ) l) =
      (q : ℤ)^l.length * (-1 : ℤ)^(l.sum+l.length) * word g l := by
  induction l with
  | nil => simp [prodL, word]
  | cons i l ih =>
    rw [prodL, map_mul, ih, facL, map_add, eval_C, eval_X, input, sign_eps,
        List.length_cons, List.sum_cons, pow_succ, word, Nat.shiftLeft_eq,
        show i + l.sum + (l.length + 1) = (i+1)+(l.sum+l.length) by omega, pow_add]
    simp only [radix, ← pow_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

lemma psum (g : Grid) (l : List Mono) :
    polySum g l = (l.map (fun m => ((m.zp:ℤ)-m.zn)*(word g m.d:ℤ))).sum := by
  induction l <;> simp_all [polySum]

lemma distSum {α : Type*} (z : ℤ) (f : α → ℤ) (l : List α) :
    z * (l.map f).sum = (l.map fun t => z * f t).sum := by
  induction l <;> simp_all [mul_add]

lemma jEval (g : Grid) (p q : ℕ) (hj : jetOK c j = true) :
    eval (input g q) (jpol p q j) = (p:ℤ)^j.u * (q:ℤ)^j.v * valJ g c.w j := by
  have he : valJ g c.w j = (-1:ℤ) ^ (c.w+j.u+j.v) * polySum g j.ms := by
    rw [valJ, neg_one_pow_mod]
    simp only [beq_iff_eq]
    split_ifs <;> first | omega | ring
  rw [he, psum, ← mul_assoc, jpol, map_list_sum, List.map_map, distSum]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  obtain ⟨hu,hv,hw,_,_⟩ := mData (mValid hj hm)
  simp only [Function.comp_apply, map_mul, eval_C, eval_f, eval_g, hu, hv]
  rw [show c.w+j.u+j.v = (m.c.sum+j.u)+(m.d.sum+j.v) by omega, pow_add]
  ring

lemma cEval (g : Grid) (a b : Bool) (ft gt : List ℕ) (p q : ℕ) (hj : jetOK c j = true)
    (rs : List Row) :
    contrib g c.w a b ft gt p q j rs =
    zVal (zOf a b ft gt j rs) * eval (input g q) (jpol p q j) := by
  rw [jEval g p q hj, contrib, zVal]
  generalize zOf a b ft gt j rs = z
  rcases z with ⟨e,n⟩
  cases e <;> simp only [beq_iff_eq, Bool.false_eq_true, ite_false, ite_true, Nat.cast_mul, Nat.cast_pow]
  all_goals split_ifs with h
  all_goals first | subst n; simp | ring

lemma linear_eval (g : Grid) (a b : Bool) (x y p q : ℕ) (h : WF c)
    {js : List Jet} (hj : ∀ j ∈ js, jetOK c j = true) {rs : List (List Row)}
    (hr : ∀ r ∈ rs, ∀ v ∈ r, v.a ≤ c.w ∧ v.b ≤ c.w) :
    eval (input g q) (linear c a b x y p q js rs) =
      linSum g c.w a b (facTab a c.s c.A x c.w) (facTab b c.t0 c.B y c.w) p q js rs := by
  induction js generalizing rs with
  | nil => cases rs <;> simp [linear, linSum]
  | cons j js ih =>
    cases rs with
    | nil => simp [linear, linSum]
    | cons r rs =>
      rw [linear, linSum, map_add, map_mul, eval_C, cEval _ _ _ _ _ _ _ (hj j (by simp)),
        zVal_zOf h a b x y j r (hr r (by simp)),
        ih (fun u hu => hj u (by simp [hu])) (fun v hv => hr v (by simp [hv]))]

end JSP773.Pack
end
end

/- PackDigits -/
section
noncomputable section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 MvPolynomial

lemma digits_clear {ι : Type*} {s : Finset ι} {e : ι → ℕ} {v : ι → ℤ} {B : ℤ} {k : ℕ}
    (hB : 0 < B)
    (small : ∀ i ∈ s, v i ≠ 0 → e i < k → (v i).natAbs < B.natAbs)
    (sep : ∀ i ∈ s, ∀ j ∈ s, v i ≠ 0 → v j ≠ 0 → e i < k → e i = e j → i = j)
    (hd : B^k ∣ ∑ i ∈ s, v i * B^(e i)) :
    ∀ i ∈ s, e i < k → v i = 0 := by
  classical
  intro i hi hk
  by_contra hn
  let t := s.filter (fun a => v a ≠ 0)
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image t e
    ⟨i, Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  have hjk : e j < k := lt_of_le_of_lt (hmin i (Finset.mem_filter.mpr ⟨hi,hn⟩)) hk
  obtain ⟨hj0,hjn⟩ := Finset.mem_filter.mp hj
  have hrest : B^(e j+1) ∣ ∑ r ∈ s.erase j, v r * B^(e r) := by
    apply Finset.dvd_sum
    intro r hr
    obtain ⟨hne,hr0⟩ := Finset.mem_erase.mp hr
    by_cases hvr : v r = 0
    · simp [hvr]
    have hlt : e j < e r := lt_of_le_of_ne (hmin r (Finset.mem_filter.mpr ⟨hr0,hvr⟩))
      (fun he => hne (sep j hj0 r hr0 hjn hvr hjk he).symm)
    exact dvd_mul_of_dvd_right (pow_dvd_pow B hlt) _
  have hsum := dvd_trans (pow_dvd_pow B hjk) hd
  rw [← Finset.add_sum_erase s _ hj0] at hsum
  have hterm : B^(e j+1) ∣ v j * B^(e j) := by
    simpa using dvd_sub hsum hrest
  rw [pow_succ, mul_comm (v j)] at hterm
  have hv : B ∣ v j := (mul_dvd_mul_iff_left (pow_ne_zero _ hB.ne')).mp hterm
  exact hjn (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (small j hj0 hjn hjk))

def cost (g : Grid) : Var → ℕ
  | Var.T i => dig g i
  | _ => 0

def wt (g : Grid) (d : Var →₀ ℕ) : ℕ := d.sum fun v m => cost g v * m

def scale (q : ℕ) : Var → ℤ
  | Var.T i => q * eps i
  | _ => 0

def factor (q : ℕ) (d : Var →₀ ℕ) : ℤ := d.prod fun v m => scale q v ^ m

def digit (q : ℕ) (f : Pol) (d : Var →₀ ℕ) : ℤ := (AddMonoidAlgebra.coeff f) d * factor q d

theorem packed_eval (g : Grid) (q : ℕ) (f : Pol) :
    eval (input g q) f = ∑ d ∈ f.support, digit q f d * radix g ^ wt g d := by
  rw [eval_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [digit, mul_assoc, wt, factor, Finsupp.sum, Finsupp.prod]
  apply congrArg ((AddMonoidAlgebra.coeff f) d * ·)
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_mul, ← mul_pow]
  congr 1
  cases i <;> simp [scale, cost, input]

lemma wt_add (g : Grid) (x y : Var →₀ ℕ) : wt g (x+y) = wt g x + wt g y := by
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

lemma fact_add (q : ℕ) (x y : Var →₀ ℕ) : factor q (x+y) = factor q x * factor q y := by
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma wt_single (g : Grid) (x : Var) (n : ℕ) :
    wt g (Finsupp.single x n) = cost g x * n := by
  exact Finsupp.sum_single_index (mul_zero _)

lemma fact_single (q : ℕ) (x : Var) (n : ℕ) :
    factor q (Finsupp.single x n) = scale q x ^ n := by
  exact Finsupp.prod_single_index (pow_zero _)

lemma mon_append (l r : List ℕ) :
    JSP773.TriC2.mon Var.T (l ++ r) = JSP773.TriC2.mon Var.T l + JSP773.TriC2.mon Var.T r := by
  induction l <;> simp_all [JSP773.TriC2.mon, add_assoc]

lemma mon_repl (a n : ℕ) :
    JSP773.TriC2.mon Var.T (List.replicate n a) = Finsupp.single (Var.T a) n := by
  induction n with
  | zero => simp [JSP773.TriC2.mon]
  | succ n ih =>
    rw [List.replicate_succ, JSP773.TriC2.mon, ih, ← Finsupp.single_add, add_comm]

lemma fact_mem (q : ℕ) (d : Var →₀ ℕ) :
    factor q d ≠ 0 → ∃ l, d = JSP773.TriC2.mon Var.T l := by
  induction d using Finsupp.induction_linear with
  | zero => exact fun _ => ⟨[],rfl⟩
  | add x y ix iy =>
    rw [fact_add, mul_ne_zero_iff]
    rintro ⟨hx,hy⟩
    obtain ⟨l,rfl⟩ := ix hx
    obtain ⟨r,rfl⟩ := iy hy
    exact ⟨l++r,(mon_append l r).symm⟩
  | single a n =>
    cases n with
    | zero => exact fun _ => ⟨[],by simp [JSP773.TriC2.mon]⟩
    | succ n =>
      rw [fact_single]
      cases a with
      | T i => exact fun _ => ⟨_,(mon_repl i (n+1)).symm⟩
      | _ => simp [scale]

lemma fact_size (q : ℕ) (l : List ℕ) :
    (factor q (JSP773.TriC2.mon Var.T l)).natAbs = q^l.length := by
  induction l with
  | nil => simp [JSP773.TriC2.mon, factor]
  | cons i l ih =>
    rw [JSP773.TriC2.mon, fact_add, Int.natAbs_mul, ih, fact_single, scale, pow_one, Int.natAbs_mul,
      sign_eps, Int.natAbs_pow, List.length_cons, pow_succ]
    simp [pow_succ, mul_comm]

def code (g : Grid) (l : List ℕ) := (l.map (dig g)).sum

lemma wt_code (g : Grid) (l : List ℕ) :
    wt g (JSP773.TriC2.mon Var.T l) = code g l := by
  induction l with
  | nil => simp [JSP773.TriC2.mon, wt, code]
  | cons i l ih => rw [JSP773.TriC2.mon, wt_add, wt_single, cost, ih]; simp [code]

lemma code_lb (g : Grid) (l : List ℕ) : g.stride * l.sum ≤ code g l := by
  induction l with
  | nil => simp [code]
  | cons i l ih =>
    simp only [code, List.map_cons, List.sum_cons, dig, mul_add] at *
    omega

end JSP773.Pack
end
end

/- PackKey -/
section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 MvPolynomial

def labels : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, m => (List.range (m/(n+1)+1)).flatMap (fun k =>
      (labels n (m-k*(n+1))).map (List.replicate k (n+1) ++ ·))

lemma labels_ok {n m : ℕ} {t : List ℕ} (h : ∀ i ∈ t, 1 ≤ i ∧ i ≤ n)
    (hs : t.sum ≤ m) : ∃ s ∈ labels n m, t.Perm s := by
  induction n generalizing t m with
  | zero =>
    cases t with
    | nil => exact ⟨[], by simp [labels], List.Perm.refl _⟩
    | cons i t => have := h i (by simp); omega
  | succ n ih =>
    let a := t.filter (fun i => i == n+1)
    let b := t.filter (fun i => !(i == n+1))
    have hab : (a ++ b).Perm t := List.filter_append_perm _ _
    have ea : a = List.replicate a.length (n+1) := List.eq_replicate_of_mem
      (fun i hi => beq_iff_eq.mp (List.mem_filter.mp hi).2)
    have hp : (List.replicate a.length (n+1) ++ b).Perm t := by
      exact ea ▸ hab
    have hb : ∀ i ∈ b, 1 ≤ i ∧ i ≤ n := by
      intro i hi
      obtain ⟨hi,hn⟩ := List.mem_filter.mp hi
      have := h i hi
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hn
      omega
    have sum := hp.sum_eq
    rw [List.sum_append, List.sum_replicate, smul_eq_mul] at sum
    have hle : a.length * (n+1) ≤ m := by omega
    obtain ⟨s,hsm,hps⟩ := ih (m:=m-a.length*(n+1)) hb (by omega)
    refine ⟨_,?_,hp.symm.trans (hps.append_left _)⟩
    rw [labels]
    exact List.mem_flatMap.mpr ⟨a.length, List.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr hle)), List.mem_map.mpr ⟨s,hsm,rfl⟩⟩

def validGrid (g : Grid) (o r : ℕ) : Bool :=
  decide (0 < g.stride) && decide (((labels o r).map (code g)).Nodup) &&
    (labels o r).all fun l => decide (code g l < g.stride*(l.sum+1))

lemma key_ok {g : Grid} {o r : ℕ} (hg : validGrid g o r = true) :
    0 < g.stride ∧ ((labels o r).map (code g)).Nodup ∧
      ∀ l ∈ labels o r, code g l < g.stride*(l.sum+1) := by
  simpa only [validGrid, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
    List.all_eq_true] using hg

lemma key_bound {g : Grid} {o r : ℕ} (hg : validGrid g o r = true)
    {l : List ℕ} (hl : ∀ i ∈ l, 1 ≤ i ∧ i ≤ o) (hs : l.sum ≤ r) :
    code g l < g.stride*(l.sum+1) := by
  obtain ⟨s,hsm,hps⟩ := labels_ok hl hs
  have eq : code g l = code g s := (hps.map _).sum_eq
  rw [eq,hps.sum_eq]
  exact (key_ok hg).2.2 s hsm

lemma key_sep {g : Grid} {o r : ℕ} (hg : validGrid g o r = true)
    {l t : List ℕ} (hl : ∀ i ∈ l, 1 ≤ i ∧ i ≤ o) (ht : ∀ i ∈ t, 1 ≤ i ∧ i ≤ o)
    (hs : l.sum ≤ r) (hts : t.sum ≤ r) (he : code g l = code g t) :
    JSP773.TriC2.mon Var.T l = JSP773.TriC2.mon Var.T t := by
  obtain ⟨s,hsm,hps⟩ := labels_ok hl hs
  obtain ⟨s',hsm',hps'⟩ := labels_ok ht hts
  have e : code g s = code g s' :=
    ((hps.map _).sum_eq.symm.trans he).trans (hps'.map _).sum_eq
  have hss := List.inj_on_of_nodup_map (key_ok hg).2.1 hsm hsm' e
  exact mon_perm _ (hps.trans (hss.symm ▸ hps'.symm))

set_option maxRecDepth 8192 in
theorem keysLow : validGrid gridLow 5 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem keysMiddle : validGrid gridMiddle 4 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem keysHigh : validGrid gridHigh 4 11 = true := by decide +kernel

end JSP773.Pack
end

/- PackBound -/
section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 MvPolynomial

def rSize (r : List Row) := (r.map (fun x => x.cp+x.cn)).sum
def jSize (j : Jet) := (j.ms.map (fun m => m.zp+m.zn)).sum

def budget : List Jet → List (List Row) → ℕ
  | j :: js, r :: rs => rSize r * jSize j + budget js rs
  | _, _ => 0

def scaleBound (w : ℕ) := 2^(5*w)*w^(2*w)

def fits (g : Grid) (c : Cert) : Bool :=
  decide (budget c.jets c.rows * scaleBound c.w < 2^g.bits)

lemma sum_size {α : Type*} (f : α → ℤ) (a : α → ℕ) (B : ℕ) (l : List α)
    (h : ∀ t ∈ l, (f t).natAbs ≤ a t * B) :
    (l.map f).sum.natAbs ≤ (l.map a).sum * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_mul]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (h x (by simp)) (ih fun t ht => h t (by simp [ht])))

lemma subSize (l d : List ℕ) : (subCoef l d).natAbs ≤ 2^l.length := by
  induction l generalizing d with
  | nil => cases d <;> simp [subCoef]
  | cons i l ih =>
    rw [subCoef, List.length_cons, pow_succ, mul_two]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · split_ifs
      · exact ih _
      · simp
    · rw [Int.natAbs_mul]
      split_ifs <;> simpa using ih d

lemma subEmpty (l : List ℕ) : (subCoef l []).natAbs = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [subCoef, if_neg (by simp), zero_add, Int.natAbs_mul, ih]
    split_ifs <;> rfl

lemma facSize (a : Bool) (s h x t w : ℕ) (ht : t ≤ w) :
    (JSP773.TriC1.facI a s h x t).natAbs ≤ 2^w := by
  have h1 : (1:ℕ) ≤ 2^w := Nat.one_le_two_pow
  unfold JSP773.TriC1.facI
  split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero, Int.natAbs_natCast]
  all_goals first | exact h1 | exact Nat.zero_le _ |
    rw [binom_eq_choose]; exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) ht)

lemma lev_size (a : Bool) (u w : ℕ) (hu : u ≤ w) :
    (if a then (-2:ℤ)^u else 1).natAbs ≤ 2^w := by
  split
  · rw [Int.natAbs_pow]
    exact Nat.pow_le_pow_right (by decide) hu
  · rw [Int.natAbs_one]
    exact Nat.one_le_two_pow

variable {c : Cert}

lemma rowSize (a b : Bool) (x y : ℕ) (j : Jet) (r : List Row)
    (hu : j.u ≤ c.w) (hv : j.v ≤ c.w) (hr : ∀ t ∈ r, t.a ≤ c.w ∧ t.b ≤ c.w) :
    (rowAggJ c a b x y j r).natAbs ≤ rSize r * ((2^c.w*2^c.w)*(2^c.w*2^c.w)) := by
  rw [rowAggJ, foldl_add_eq_sum, zero_add, Int.natAbs_mul, Int.natAbs_mul, ← mul_assoc (rSize r)]
  refine Nat.mul_le_mul ?_ (Nat.mul_le_mul (lev_size _ _ _ hu) (lev_size _ _ _ hv))
  unfold rSize
  apply sum_size
  intro z hz
  simp only [Int.natAbs_mul, ← mul_assoc]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Int.natAbs_sub_le _ _) (facSize _ _ _ _ _ _ (hr z hz).1))
    (facSize _ _ _ _ _ _ (hr z hz).2)

lemma jetSize {j : Jet} (t : List ℕ) (hj : jetOK c j = true) (hv : j.v ≤ c.w) :
    (j.ms.foldl (fun a m => a + ((m.zp:ℤ)-m.zn)*subCoef m.c []*subCoef m.d t) 0).natAbs ≤
      jSize j * 2^c.w := by
  rw [foldl_add_eq_sum, zero_add, jSize]
  apply sum_size
  intro m hm
  have hd := (mData (mValid hj hm)).2.1
  simp only [Int.natAbs_mul, subEmpty, mul_one]
  exact Nat.mul_le_mul (Int.natAbs_sub_le _ _)
    ((subSize _ _).trans (Nat.pow_le_pow_right (by decide) (hd.le.trans hv)))

lemma termSize (a b : Bool) (x y p q : ℕ) (t : List ℕ) (j : Jet) (r : List Row)
    (hw : 1 ≤ c.w) (hp : p ≤ c.w) (hq : q ≤ c.w)
    (hj : jetOK c j = true) (hu : j.u ≤ c.w) (hv : j.v ≤ c.w)
    (hr : ∀ u ∈ r, u.a ≤ c.w ∧ u.b ≤ c.w) :
    (specTermJ c a b x y p q [] t j r).natAbs * q^t.length ≤
      rSize r * jSize j * scaleBound c.w := by
  rw [specTermJ]
  by_cases h : j.v < t.length
  · have hz : j.ms.foldl (fun a m => a + ((m.zp:ℤ)-m.zn)*subCoef m.c []*subCoef m.d t) 0 = 0 := by
      rw [foldl_add_eq_sum, zero_add]
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hz
      have hd := (mData (mValid hj hm)).2.1
      rw [subCoef_eq_zero_of_length _ _ (hd.trans_lt h), mul_zero]
    simp [hz]
  have ht : t.length ≤ j.v := by omega
  have hp' := (Nat.pow_le_pow_left hp j.u).trans (Nat.pow_le_pow_right hw hu)
  have hq' := (Nat.pow_le_pow_left hq j.v).trans (Nat.pow_le_pow_right hw hv)
  simp only [List.length_nil, Nat.sub_zero, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  rw [mul_assoc _ (q^(j.v-t.length)), ← pow_add, Nat.sub_add_cancel ht]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (rowSize a b x y j r hu hv hr)
    (jetSize t hj hv)) hp') hq').trans ?_
  unfold scaleBound
  rw [pow_mul' 2 5, pow_mul' c.w 2]
  exact le_of_eq (by ring)

lemma listSize (a b : Bool) (x y p q : ℕ) (t : List ℕ)
    (hw : 1 ≤ c.w) (hp : p ≤ c.w) (hq : q ≤ c.w)
    {js : List Jet} (hj : ∀ j ∈ js, jetOK c j = true)
    (hWF : ∀ j ∈ js, jetWF c j = true) {rs : List (List Row)}
    (hr : ∀ r ∈ rs, ∀ u ∈ r, u.a ≤ c.w ∧ u.b ≤ c.w) :
    (specList c a b x y p q [] t js rs).natAbs * q^t.length ≤
      budget js rs * scaleBound c.w := by
  induction js generalizing rs with
  | nil => cases rs <;> simp [specList, budget]
  | cons j js ih =>
    cases rs with
    | nil => simp [specList, budget]
    | cons r rs =>
      obtain ⟨hu,hv,_⟩ := jetWF_spec (hWF j (by simp))
      rw [specList, budget, add_mul]
      refine (Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)).trans ?_
      rw [add_mul]
      exact Nat.add_le_add (termSize a b x y p q t j r hw hp hq (hj j (by simp))
          hu hv (hr r (by simp)))
        (ih (fun u hu => hj u (by simp [hu])) (fun u hu => hWF u (by simp [hu]))
          (fun u hu => hr u (by simp [hu])))

end JSP773.Pack
end

/- PackSound -/
section
noncomputable section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 MvPolynomial

variable {c : Cert} {g : Grid} {a b : Bool} {x y p q r : ℕ}

lemma spec_bad (a b : Bool) (x y p q : ℕ) (s t : List ℕ) {js : List Jet}
    (hj : ∀ j ∈ js, jetOK c j = true) (rs : List (List Row))
    (bad : ¬LabOK c s ∨ ¬LabOK c t) :
    specList c a b x y p q s t js rs = 0 := by
  induction js generalizing rs with
  | nil => cases rs <;> simp [specList]
  | cons j js ih =>
    cases rs with
    | nil => rfl
    | cons z rs =>
      rw [specList, ih (fun j h => hj j (by simp [h])), specTermJ, foldl_add_eq_sum]
      have hz : (j.ms.map fun m => ((m.zp:ℤ)-m.zn)*subCoef m.c s*subCoef m.d t).sum = 0 := by
        apply List.sum_eq_zero
        intro u hu
        obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hu
        obtain ⟨_,_,_,hf,hg⟩ := mData (mValid (hj j (by simp)) hm)
        rcases bad with hs | ht
        · unfold LabOK at hs
          push Not at hs
          obtain ⟨i,hi,hi'⟩ := hs
          have hne : i ∉ m.c := by
            intro h
            have := hf i h
            omega
          rw [subCoef_eq_zero_of_not_mem m.c s i hi hne]
          ring
        · unfold LabOK at ht
          push Not at ht
          obtain ⟨i,hi,hi'⟩ := ht
          have hne : i ∉ m.d := by
            intro h
            have := hg i h
            omega
          rw [subCoef_eq_zero_of_not_mem m.d t i hi hne]
          ring
      rw [hz]
      ring

lemma spec_bad' (h : WF c) (hj : ∀ j ∈ c.jets, jetOK c j = true)
    (a b : Bool) (x y p q : ℕ) (s t : List ℕ)
    (bad : ¬LabOK c s ∨ ¬LabOK c t) : specCoef c a b x y p q s t = 0 := by
  rw [specCoef_eq_range, ← specList_eq_range c a b x y p q s t c.jets c.rows h.rlen.symm]
  exact spec_bad a b x y p q s t hj _ bad

lemma scaled_coeff (h : WF c) (hj : ∀ j ∈ c.jets, jetOK c j = true)
    (a b : Bool) (x y p q : ℕ) (t : List ℕ) :
    (AddMonoidAlgebra.coeff (linear c a b x y p q c.jets c.rows)) (JSP773.TriC2.mon Var.T t) =
      specList c a b x y p q [] t c.jets c.rows := by
  simpa only [JSP773.TriC2.mon, zero_add] using linear_coeff a b x y p q [] t hj c.rows

lemma exists_label (h : WF c) (hj : ∀ j ∈ c.jets, jetOK c j = true)
    {d : Var →₀ ℕ} (hd : digit q (linear c a b x y p q c.jets c.rows) d ≠ 0) :
    ∃ t, LabOK c t ∧ d = JSP773.TriC2.mon Var.T t := by
  rw [digit, mul_ne_zero_iff] at hd
  obtain ⟨t,rfl⟩ := fact_mem q d hd.2
  refine ⟨t, ?_,rfl⟩
  by_contra hbad
  exact hd.1 ((scaled_coeff h hj a b x y p q t).trans
    (spec_bad a b x y p q [] t hj _ (Or.inr hbad)))

lemma digSize (h : WF c) (hj : ∀ j ∈ c.jets, jetOK c j = true)
    (hf : fits g c = true) (hp : p ≤ c.w) (hq : q ≤ c.w)
    {d : Var →₀ ℕ} (hd : digit q (linear c a b x y p q c.jets c.rows) d ≠ 0) :
    (digit q (linear c a b x y p q c.jets c.rows) d).natAbs < (radix g).natAbs := by
  obtain ⟨t,_,rfl⟩ := exists_label h hj hd
  rw [digit, Int.natAbs_mul, scaled_coeff h hj, fact_size]
  have hs := listSize a b x y p q t (le_trans (by decide : 1 ≤ 3) h.w3) hp hq hj h.jets h.rows
  rw [fits, decide_eq_true_eq] at hf
  rw [radix, Int.natAbs_pow]
  exact lt_of_le_of_lt hs hf

lemma digSep (h : WF c) (hj : ∀ j ∈ c.jets, jetOK c j = true)
    (hg : validGrid g c.o r = true) {k : ℕ} (hk : k ≤ r+1)
    {d e : Var →₀ ℕ} (hd : digit q (linear c a b x y p q c.jets c.rows) d ≠ 0)
    (he : digit q (linear c a b x y p q c.jets c.rows) e ≠ 0)
    (hl : wt g d < g.stride*k) (eq : wt g d = wt g e) : d = e := by
  obtain ⟨s,hs,rfl⟩ := exists_label h hj hd
  obtain ⟨t,ht,rfl⟩ := exists_label h hj he
  rw [wt_code] at hl
  rw [wt_code, wt_code] at eq
  have h1 := Nat.lt_of_mul_lt_mul_left ((code_lb g s).trans_lt hl)
  have h2 := Nat.lt_of_mul_lt_mul_left ((code_lb g t).trans_lt (eq ▸ hl))
  exact key_sep hg hs ht (by omega) (by omega) eq

lemma checked_zero (h : WF c) (hj : ∀ j ∈ c.jets, jetOK c j = true)
    (hg : validGrid g c.o r = true) (hf : fits g c = true)
    (hp : p ≤ c.w) (hq : q ≤ c.w) (hq0 : 1 ≤ q)
    (hk : c.w - (p*x+q*y) ≤ r+1) (check : chk g c a b x y p q = true)
    (t : List ℕ) (lt : p*x+q*y+t.sum < c.w) :
    specCoef c a b x y p q [] t = 0 := by
  by_cases ht : LabOK c t
  · let f := linear c a b x y p q c.jets c.rows
    have hpos : 0 < radix g := by unfold radix; positivity
    have heval : radix g ^ (g.stride*(c.w-(p*x+q*y))) ∣ eval (input g q) f := by
      simp only [chk, beq_iff_eq, Nat.shiftLeft_eq, one_mul, mul_assoc g.bits] at check
      unfold f
      rw [linear_eval g a b x y p q h hj h.rows, radix, ← pow_mul]
      rw [← Nat.cast_ofNat (R:=ℤ) (n:=2), ← Nat.cast_pow, Int.natCast_dvd]
      exact Nat.dvd_of_mod_eq_zero check
    rw [packed_eval] at heval
    have allz := digits_clear hpos (fun d _ hd _ => digSize h hj hf hp hq hd)
      (fun d _ e _ hd he => digSep h hj hg hk hd he) heval
    have ht0 : t.sum < c.w-(p*x+q*y) := by omega
    have he : digit q f (JSP773.TriC2.mon Var.T t) = 0 := by
      by_cases hm : JSP773.TriC2.mon Var.T t ∈ f.support
      · apply allz _ hm
        rw [wt_code]
        exact (key_bound hg ht (by omega)).trans_le (Nat.mul_le_mul_left _ ht0)
      · rw [digit, notMem_support_iff.mp hm, zero_mul]
    rw [digit, mul_eq_zero] at he
    have hf0 : factor q (JSP773.TriC2.mon Var.T t) ≠ 0 := by
      intro hz
      have h0 := fact_size q t
      rw [hz, Int.natAbs_zero] at h0
      exact (pow_ne_zero _ (by omega : q ≠ 0)) h0.symm
    rw [← goal_coeff a b x y p q [] t hj h.rlen, JSP773.TriC2.mon, zero_add]
    exact he.resolve_right hf0
  · exact spec_bad' h hj _ _ _ _ _ _ _ _ (Or.inr ht)

end JSP773.Pack
end
end

/- PackFast -/
section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1

def smallTerm (g : Grid) (w m : ℕ) (a b : Bool) (ft gt : List ℕ) (p q : ℕ)
    (j : Jet) (rs : List Row) : Int :=
 let z := zOf a b ft gt j rs
 if z.2 == 0 then 0 else
 let f := (z.2 * p^j.u * q^j.v : ℕ)
 (if z.1 then -(f : Int) else (f : Int)) * (valJ g w j % (m : Int))

def smallSum (g : Grid) (w m : ℕ) (a b : Bool) (ft gt : List ℕ) (p q : ℕ) :
    List Jet → List (List Row) → Int
 | j :: js, rs :: rss =>
   smallTerm g w m a b ft gt p q j rs + smallSum g w m a b ft gt p q js rss
 | _, _ => 0

def smallChk (g : Grid) (c : Cert) (a b : Bool) (x y p q : ℕ) : Bool :=
 let ft := facTab a c.s c.A x c.w
 let gt := facTab b c.t0 c.B y c.w
 let m := (1 <<< (g.bits*g.stride*(c.w-(p*x+q*y))) : ℕ)
 let z := smallSum g c.w m a b ft gt p q c.jets c.rows
 z.natAbs % m == 0

def shortBlock (g : Grid) (c : Cert) (r : Bool × Bool × ℕ × ℕ) : Bool :=
 let a:=r.1
 let b:=r.2.1
 let x:=r.2.2.1
 let y:=r.2.2.2
 if eligible a c.s c.A x && eligible b c.t0 c.B y then
  (pqList c.w x y).all (fun z => smallChk g c a b x y z.1 z.2)
 else true

end JSP773.Pack
end

/- PackWrap -/
section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2

lemma smallSum_mod (g : Grid) (w m : ℕ) (a b : Bool) (ft gt : List ℕ) (p q : ℕ)
    (js : List Jet) (rs : List (List Row)) :
    smallSum g w m a b ft gt p q js rs ≡ linSum g w a b ft gt p q js rs [ZMOD (m:ℤ)] := by
  induction js generalizing rs with
  | nil => cases rs <;> rfl
  | cons j js ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      rw [smallSum, linSum]
      refine Int.ModEq.add ?_ (ih rs)
      simp only [smallTerm, contrib]
      split
      · rfl
      · exact Int.ModEq.mul (Int.ModEq.refl _) (Int.mod_modEq _ _)

lemma chk_of_small {g : Grid} {c : Cert} {a b : Bool} {x y p q : ℕ}
    (h : smallChk g c a b x y p q = true) : chk g c a b x y p q = true := by
  rw [smallChk, beq_iff_eq] at h
  rw [chk, beq_iff_eq]
  let m := (1 <<< (g.bits*g.stride*(c.w-(p*x+q*y))) : ℕ)
  have he := smallSum_mod g c.w m a b (facTab a c.s c.A x c.w)
    (facTab b c.t0 c.B y c.w) p q c.jets c.rows
  apply Nat.mod_eq_zero_of_dvd
  rw [← Int.natCast_dvd, ← Int.modEq_zero_iff_dvd]
  refine he.symm.trans ?_
  rw [Int.modEq_zero_iff_dvd,Int.natCast_dvd]
  exact Nat.dvd_of_mod_eq_zero h

variable {c : Cert} {g : Grid} {a b : Bool} {x y p q r : ℕ}

lemma eligible_min {s h x : ℕ} {a : Bool} (he : eligible a s h x = true) : min s h ≤ x := by
  cases a <;> simp [eligible] at he <;> omega

lemma eligible_of_fac {a : Bool} {s h x i : ℕ}
    (hv : JSP773.TriC1.facI a s h x i ≠ 0) : eligible a s h x = true := by
  cases a
  · simp only [JSP773.TriC1.facI, Bool.false_eq_true, ite_false] at hv
    simp [eligible]
    by_contra! he
    exact hv (if_pos he)
  · simp only [JSP773.TriC1.facI, ite_true] at hv
    have e : s+2*i=x := by
      by_contra hn
      exact hv (if_neg (by simpa using hn))
    simp [eligible]
    omega

lemma skip_row (bad : ¬(eligible a c.s c.A x = true ∧ eligible b c.t0 c.B y = true))
    (j : Jet) (rs : List Row) : rowAggJ c a b x y j rs = 0 := by
  rw [rowAggJ, foldl_add_eq_sum, zero_add]
  apply mul_eq_zero_of_left
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  by_contra he
  have h1 := (mul_ne_zero_iff.mp he)
  exact bad ⟨eligible_of_fac (mul_ne_zero_iff.mp h1.1).2, eligible_of_fac h1.2⟩

lemma skip_spec (h : WF c)
    (bad : ¬(eligible a c.s c.A x = true ∧ eligible b c.t0 c.B y = true))
    (p q : ℕ) (s t : List ℕ) : specCoef c a b x y p q s t = 0 := by
  rw [specCoef_eq_range]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
  rw [specTermJ, skip_row bad]
  ring

lemma belongs (c : Cert) (a b : Bool) (hx : 1 ≤ x) (hy : 1 ≤ y) (h : x+y < c.w) :
    (a,b,x,y) ∈ blockList c := by
  rw [blockList, List.mem_flatMap]
  refine ⟨a,by cases a <;> simp,List.mem_flatMap.mpr
    ⟨b,by cases b <;> simp,List.mem_flatMap.mpr
      ⟨x-1,List.mem_range.mpr (by omega),List.mem_filterMap.mpr
        ⟨y-1,List.mem_range.mpr (by omega),?_⟩⟩⟩⟩
  simp [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, h]

def OneSide (c : Cert) : Prop :=
  ∀ (a b : Bool) (x y p q : ℕ) (t : List ℕ),
    1 ≤ x → 1 ≤ y → 1 ≤ p → 1 ≤ q → p*x+q*y+t.sum < c.w →
    specCoef c a b x y p q [] t = 0

theorem checked_blocks (h : WF c) (hj : ∀ j ∈ c.jets, jetOK c j = true)
    (hg : validGrid g c.o r = true) (hf : fits g c = true)
    (hk : c.w ≤ min c.s c.A + min c.t0 c.B + r + 1)
    (ha : ∀ u ∈ blockList c, shortBlock g c u = true) : OneSide c := by
  intro a b x y p q t hx hy hp hq hlt
  have hpx := Nat.mul_le_mul_right x hp
  have hqy := Nat.mul_le_mul_right y hq
  have hxp := Nat.mul_le_mul_left p hx
  have hyq := Nat.mul_le_mul_left q hy
  have hp' : p ≤ c.w := by omega
  have hq' : q ≤ c.w := by omega
  by_cases valid : eligible a c.s c.A x = true ∧ eligible b c.t0 c.B y = true
  · have hs := ha _ (belongs c a b hx hy (by omega))
    simp only [shortBlock,valid.1,valid.2,Bool.and_self,ite_true,List.all_eq_true] at hs
    have hm := mem_pqList (w:=c.w) (X:=x) (Y:=y) hp hq hp' hq'
      (by rw [mul_comm x, mul_comm y]; omega)
    have hfx := eligible_min valid.1
    have hfy := eligible_min valid.2
    exact checked_zero h hj hg hf hp' hq' hq (by omega) (chk_of_small (hs (p,q) hm)) t hlt
  · exact skip_spec h valid _ _ _ _

end JSP773.Pack
end

/- DiffCore -/
section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1

def changeEnt (sh : List ℕ) (h base pos neg i : ℕ) : Ent :=
  ⟨base - sh.getD (i-1) 0 + sh.getD (i-h) 0, 0, 0, 0, 0, i*pos, i*neg⟩

def pickEnts (sh : List ℕ) (h base pos neg : ℕ) : List ℕ → List (List Ent)
  | [] => []
  | i :: l =>
    let rest := pickEnts sh h base pos neg l
    if i < h then rest else [changeEnt sh h base pos neg i] :: rest

def diffEnts (c : Cert) (h : ℕ) (m : Mono) : List (List Ent) :=
  let key := codeOf c m.c m.d
  pickEnts c.shF h key m.zp m.zn m.c ++ pickEnts c.shG h key m.zp m.zn m.d

def diffOK (c : Cert) (h : ℕ) (j : Jet) : Bool :=
  (mergeAll (j.ms.flatMap (diffEnts c h))).all fun e => e.p == e.n

def jetInv (c : Cert) (j : Jet) : Bool :=
  (List.range c.o).all (fun h => diffOK c (h+2) j)

end JSP773.Pack
end

/- DiffOp -/
section
noncomputable section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 MvPolynomial

def shift (f : ℕ → Var) (a h i : ℕ) : Pol :=
  if i < h then 0 else C (i : ℤ) * facL f a (i-h+1)

def fieldD (o p q h : ℕ) (P : Pol) : Pol :=
  ∑ i ∈ Finset.range (o+1), (shift Var.S p h i * pderiv (Var.S i) P +
                             shift Var.T q h i * pderiv (Var.T i) P)

variable {o p q h i : ℕ} {P Q : Pol} {z : ℤ} {c : Cert} {j : Jet}

lemma field_add (o p q h : ℕ) (P Q : Pol) :
    fieldD o p q h (P + Q) = fieldD o p q h P + fieldD o p q h Q := by
  rw [fieldD,fieldD,fieldD,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_add]
  ring

lemma field_mul (o p q h : ℕ) (P Q : Pol) :
    fieldD o p q h (P * Q) = fieldD o p q h P * Q + P * fieldD o p q h Q := by
  rw [fieldD,fieldD,fieldD,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pderiv_mul]
  ring

lemma field_zero (o p q h : ℕ) : fieldD o p q h 0 = 0 := by simp [fieldD]

lemma field_const (o p q h : ℕ) (z : ℤ) : fieldD o p q h (C z) = 0 := by simp [fieldD]

lemma field_scal (o p q h : ℕ) (z : ℤ) (P : Pol) :
    fieldD o p q h (C z * P) = C z * fieldD o p q h P := by
  rw [field_mul, field_const, zero_mul, zero_add]

lemma field_S (hi : i ≤ o) (p q h : ℕ) : fieldD o p q h (facL Var.S p i) = shift Var.S p h i := by
  rw [facL,field_add,field_const,zero_add,fieldD,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · simp [pderiv_X]
  · intro k _ hk
    rw [pderiv_X_of_ne (show Var.S i ≠ Var.S k from fun e => hk (injective_S e).symm),
        pderiv_X_of_ne (show Var.S i ≠ Var.T k by simp)]
    ring

lemma field_T (hi : i ≤ o) (p q h : ℕ) : fieldD o p q h (facL Var.T q i) = shift Var.T q h i := by
  rw [facL,field_add,field_const,zero_add,fieldD,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · simp [pderiv_X]
  · intro k _ hk
    rw [pderiv_X_of_ne (show Var.T i ≠ Var.S k by simp),
        pderiv_X_of_ne (show Var.T i ≠ Var.T k from fun e => hk (injective_T e).symm)]
    ring

lemma prodL_perm (f : ℕ → Var) (a : ℕ) {l d : List ℕ} (he : l.Perm d) :
    prodL f a l = prodL f a d := by
  induction he with
  | nil => rfl
  | cons _ _ ih => rw [prodL,prodL,ih]
  | swap => simp only [prodL]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma field_euler {f : ℕ → Var} {a : ℕ}
    (he : ∀ i ≤ c.o, fieldD c.o p q 1 (facL f a i) = shift f a 1 i)
    {l : List ℕ} (hl : LabOK c l) :
    fieldD c.o p q 1 (prodL f a l) = C (l.sum : ℤ) * prodL f a l := by
  induction l with
  | nil => simp [prodL,fieldD]
  | cons i l ih =>
    obtain ⟨hi, hi'⟩ := hl i (by simp)
    rw [prodL,field_mul,he i hi',ih (fun j hj => hl j (by simp [hj])),shift,
        if_neg (by omega), Nat.sub_add_cancel hi,List.sum_cons,Nat.cast_add,map_add]
    ring

lemma field_jEuler (p q : ℕ) (hj : jetOK c j = true) :
    fieldD c.o p q 1 (jpol p q j) = C (c.w : ℤ) * jpol p q j := by
  rw [jpol]
  have hok := fun m hm => mData (mValid hj (m:=m) hm)
  clear hj
  generalize ej : j.ms = l at *
  clear ej
  induction l with
  | nil => simp [field_zero]
  | cons m l ih =>
    have hm := hok m (by simp)
    simp only [List.map_cons,List.sum_cons]
    rw [field_add,ih (fun n hn => hok n (by simp [hn])),field_mul,field_scal,
      field_euler (c:=c) (fun _ hi => field_S hi p q 1) hm.2.2.2.1,
      field_euler (c:=c) (fun _ hi => field_T hi p q 1) hm.2.2.2.2,← hm.2.2.1, Nat.cast_add,map_add]
    ring

end JSP773.Pack
end
end

/- DiffProduct -/
section
noncomputable section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 MvPolynomial

variable {c : Cert} {p q h a : ℕ} {f : ℕ → Var}

def tweak (f : ℕ → Var) (a h : ℕ) (l : List ℕ) (i : ℕ) : Pol :=
  shift f a h i * prodL f a (l.erase i)

lemma tweak_cons (f : ℕ → Var) (a h u : ℕ) (l : List ℕ) {i : ℕ} (hi : i ∈ l) :
    tweak f a h (u :: l) i = facL f a u * tweak f a h l i := by
  have pe : ((u :: l).erase i).Perm (u :: l.erase i) := by
    have p1 := List.perm_cons_erase (show i ∈ u :: l by simp [hi])
    have p2 := (List.Perm.cons u (List.perm_cons_erase hi)).trans (List.Perm.swap i u _)
    exact (p1.symm.trans p2).cons_inv
  rw [tweak,tweak,prodL_perm f a pe,prodL]
  ring

lemma field_prod (he : ∀ i ≤ c.o, fieldD c.o p q h (facL f a i) = shift f a h i)
    {l : List ℕ} (hl : LabOK c l) :
    fieldD c.o p q h (prodL f a l) = (l.map (tweak f a h l)).sum := by
  induction l with
  | nil => simp [prodL,fieldD]
  | cons i l ih =>
    rw [prodL,field_mul,he i (hl i (by simp)).2,ih (fun j hj => hl j (by simp [hj])),
      List.map_cons,List.sum_cons,← List.sum_map_mul_left,
      List.map_congr_left (l:=l) (fun _ hi => tweak_cons f a h i l hi)]
    simp [tweak]

lemma code_value (hc : WF c) (p q : ℕ) :
    ∃ value : ℕ → Pol, ∀ s t, LabOK c s → LabOK c t → s.sum + t.sum < c.w →
      value (codeOf c s t) = prodL Var.S p s * prodL Var.T q t := by
  classical
  have : ∀ k, ∃ P : Pol, ∀ s t, LabOK c s → LabOK c t → s.sum + t.sum < c.w →
      k = codeOf c s t → P = prodL Var.S p s * prodL Var.T q t := by
    intro k
    by_cases ex : ∃ s t, LabOK c s ∧ LabOK c t ∧ s.sum + t.sum < c.w ∧ k = codeOf c s t
    · obtain ⟨s,t,hs,ht,hm,rfl⟩ := ex
      refine ⟨prodL Var.S p s * prodL Var.T q t,?_⟩
      intro u v hu hv hn hk
      obtain ⟨pu,pv⟩ := codeOf_inj hc hs ht hu hv hm hn hk
      rw [prodL_perm Var.S p pu,prodL_perm Var.T q pv]
    · refine ⟨0,?_⟩
      intro u v hu hv hn hk
      exact (ex ⟨u,v,hu,hv,hn,hk⟩).elim
  choose value he using this
  exact ⟨value, fun s t hs ht hm => he _ _ _ hs ht hm rfl⟩

lemma picking {v : ℕ → Pol} {sh : List ℕ} {k pos neg : ℕ} {P : Pol} {d : Var →₀ ℕ}
    {l : List ℕ} (e : List ℕ)
    (hv : ∀ i ∈ e, h ≤ i → v (k - sh.getD (i-1) 0 + sh.getD (i-h) 0) =
       P * prodL f a ((i-h+1) :: l.erase i)) :
    ((pickEnts sh h k pos neg e).map (denK fun u => (AddMonoidAlgebra.coeff (v u)) d)).sum =
      (AddMonoidAlgebra.coeff (C ((pos:ℤ)-neg) * P * (e.map (tweak f a h l)).sum)) d := by
  induction e with
  | nil => simp [pickEnts]
  | cons i e ih =>
    specialize ih (fun j hj => hv j (by simp [hj]))
    rw [pickEnts,List.map_cons,List.sum_cons,mul_add,MvPolynomial.coeff_add]
    by_cases hi : i < h
    · simpa only [hi,ite_true,tweak,shift,zero_mul,mul_zero,MvPolynomial.coeff_zero,Finsupp.zero_apply,zero_add] using ih
    · simp only [hi,ite_false,List.map_cons,List.sum_cons,ih]
      congr 1
      simp only [denK,changeEnt,hv i (by simp) (by omega),tweak,shift,hi,ite_false,add_zero]
      rw [prodL,show (C ((pos:ℤ)-neg) * P * (C (i:ℤ) * facL f a (i-h+1) * prodL f a (l.erase i))) =
            C (((pos:ℤ)-neg)*i) * (P * (facL f a (i-h+1) * prodL f a (l.erase i))) by
              rw [map_mul]; ring, coeff_C_mul]
      push_cast
      ring

lemma lab_reindex {l : List ℕ} (hl : LabOK c l) {i : ℕ} (hi : i ∈ l)
    (hh : 2 ≤ h) (he : h ≤ i) :
    LabOK c ((i-h+1) :: l.erase i) ∧ ((i-h+1) :: l.erase i).sum < l.sum := by
  have hs := (List.perm_cons_erase hi).sum_eq
  rw [List.sum_cons] at hs ⊢
  refine ⟨?_,by omega⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hm
  · have := hl i hi
    omega
  · exact hl.erase i _ hm

end JSP773.Pack
end
end

/- DiffCheck -/
section
noncomputable section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 MvPolynomial

variable {c : Cert} {m : Mono} {j : Jet} {p q h : ℕ}

lemma ecode_change (sh l : List ℕ) (i : ℕ) (hi : i ∈ l) :
    ecode sh l = sh.getD (i-1) 0 + ecode sh (l.erase i) := by
  rw [ecode_perm sh (List.perm_cons_erase hi),ecode]

lemma diff_mono (hh : 2 ≤ h) (hm : monoOK c j m = true) (d : Var →₀ ℕ)
    (v : ℕ → Pol) (hv : ∀ s t, LabOK c s → LabOK c t → s.sum + t.sum < c.w →
      v (codeOf c s t) = prodL Var.S p s * prodL Var.T q t) :
    ((diffEnts c h m).map (denK fun u => (AddMonoidAlgebra.coeff (v u)) d)).sum =
    (AddMonoidAlgebra.coeff (fieldD c.o p q h
      (C ((m.zp:ℤ)-m.zn) * prodL Var.S p m.c * prodL Var.T q m.d))) d := by
  have hs : LabOK c m.c := (mData hm).2.2.2.1
  have ht : LabOK c m.d := (mData hm).2.2.2.2
  have hw := (mData hm).2.2.1
  rw [diffEnts,List.map_append,List.sum_append,
    picking (P:=prodL Var.T q m.d) (f:=Var.S) (a:=p) (l:=m.c),
    picking (P:=prodL Var.S p m.c) (f:=Var.T) (a:=q) (l:=m.d),
    field_mul,field_scal,field_prod (c:=c) (fun _ hi => field_S hi p q h) hs,
    field_prod (c:=c) (fun _ hi => field_T hi p q h) ht,← MvPolynomial.coeff_add]
  · apply congrArg (fun P : Pol => (AddMonoidAlgebra.coeff P) d)
    ring
  · intro i hi hi'
    obtain ⟨hr,hl⟩ := lab_reindex ht hi hh hi'
    rw [← hv _ _ hs hr (by omega)]
    congr 1
    rw [codeOf,codeOf,ecode,Nat.add_sub_cancel,ecode_change c.shG m.d i hi]
    omega
  · intro i hi hi'
    obtain ⟨hr,hl⟩ := lab_reindex hs hi hh hi'
    rw [mul_comm,← hv _ _ hr ht (by omega)]
    congr 1
    rw [codeOf,codeOf,ecode,Nat.add_sub_cancel,ecode_change c.shF m.c i hi]
    omega

lemma diff_jet (hh : 2 ≤ h) (hj : jetOK c j = true) (d : Var →₀ ℕ)
    (v : ℕ → Pol) (hv : ∀ s t, LabOK c s → LabOK c t → s.sum + t.sum < c.w →
      v (codeOf c s t) = prodL Var.S p s * prodL Var.T q t) :
    denK (fun u => (AddMonoidAlgebra.coeff (v u)) d) (mergeAll (j.ms.flatMap (diffEnts c h))) =
      (AddMonoidAlgebra.coeff (fieldD c.o p q h (jpol p q j))) d := by
  rw [denK_mergeAll,jpol]
  have hok := fun m hm => mValid hj (m:=m) hm
  clear hj
  generalize ej : j.ms = l at *
  clear ej
  induction l with
  | nil => simp [field_zero]
  | cons m l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,field_add,
      MvPolynomial.coeff_add,diff_mono hh (hok m (by simp)) d v hv,ih (fun n hn => hok n (by simp [hn]))]

lemma field_closed (hc : WF c) (hh : 2 ≤ h) (hj : jetOK c j = true)
    (hk : diffOK c h j = true) (p q : ℕ) : fieldD c.o p q h (jpol p q j) = 0 := by
  obtain ⟨v,hv⟩ := code_value hc p q
  apply MvPolynomial.ext
  intro d
  rw [← diff_jet hh hj d v hv]
  suffices ∀ l : List Ent, (∀ e ∈ l, e.p=e.n) → denK (fun u => (AddMonoidAlgebra.coeff (v u)) d) l = 0 by
    apply this
    intro e he
    exact beq_iff_eq.mp (List.all_eq_true.mp hk e he)
  intro l hl
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [denK,hl e (by simp),sub_self,mul_zero,zero_add]
    exact ih (fun e he => hl e (by simp [he]))

def Equivariant (o w p q : ℕ) (P : Pol) : Prop :=
  ∀ h : ℕ, 1 ≤ h → h ≤ o+1 →
    fieldD o p q h P = (if h=1 then C (w:ℤ) * P else 0)

lemma jet_equivariant (hc : WF c) (hj : jetOK c j = true) (hk : jetInv c j = true)
    (p q : ℕ) : Equivariant c.o c.w p q (jpol p q j) := by
  intro h hl hu
  split
  · next he => subst h; exact field_jEuler p q hj
  · have hg : diffOK c (h-2+2) j = true :=
      List.all_eq_true.mp hk (h-2) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel (by omega)] at hg
    exact field_closed hc (by omega) hj hg p q

lemma lin_equivariant (hc : WF c) (a b : Bool) (x y p q : ℕ)
    {js : List Jet} (hj : ∀ j ∈ js, jetOK c j = true)
    (hk : ∀ j ∈ js, jetInv c j = true) (rs : List (List Row)) :
    Equivariant c.o c.w p q (linear c a b x y p q js rs) := by
  intro h hl hu
  induction js generalizing rs with
  | nil => cases rs <;> simp [linear,field_zero]
  | cons j js ih =>
    cases rs with
    | nil => simp [linear,field_zero]
    | cons r rs =>
      rw [linear,field_add,field_scal,jet_equivariant hc (hj _ (by simp)) (hk _ (by simp)) p q h hl hu,
        ih (fun u hm => hj u (by simp [hm])) (fun u hm => hk u (by simp [hm])) rs]
      split <;> ring

end JSP773.Pack
end
end

/- DiffCoeff -/
section
noncomputable section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 MvPolynomial

variable {o w p q h i : ℕ} {P : Pol} {d : Var →₀ ℕ}

def SmallDeriv (P : Pol) (d : Var →₀ ℕ) (f : ℕ → Var) (h : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ h+j → ((AddMonoidAlgebra.coeff (X (f j) * pderiv (f i) P : Pol)) d) = 0

lemma small_deriv {f : ℕ → Var} (hf : Function.Injective f)
    {l : List ℕ} {b : Var →₀ ℕ} (hb : ∀ i, b (f i) = 0)
    (hind : ∀ u : List ℕ, u.length = l.length → u.sum ≤ l.sum + h →
      (AddMonoidAlgebra.coeff P) (JSP773.TriC2.mon f u + b) = 0) :
    SmallDeriv P (JSP773.TriC2.mon f l + b) f h := by
  intro i j hij
  rw [MvPolynomial.coeff_X_mul']
  split
  · next hj =>
    have hm : j ∈ l := by
      rw [Finsupp.mem_support_iff,Finsupp.add_apply,hb,add_zero,mon_apply hf] at hj
      exact List.count_pos_iff.mp (by omega)
    have ht := List.length_erase_of_mem hm
    have hs := (List.perm_cons_erase hm).sum_eq
    have hl := (List.perm_cons_erase hm).length_eq
    rw [List.sum_cons] at hs
    have he := hind (i :: l.erase j) (by simpa using hl.symm) (by rw [List.sum_cons]; omega)
    rw [mon_cons_erase f hm,add_assoc,add_tsub_cancel_left,coeff_pderiv, add_comm _ (Finsupp.single (f i) 1),← add_assoc]
    change (AddMonoidAlgebra.coeff P) (JSP773.TriC2.mon f (i :: l.erase j) + b) * _ = 0
    rw [he,zero_mul]
  · rfl

lemma fac_adj (f : ℕ → Var) (a j : ℕ) :
    facL f (a:ℤ) (j+1) + facL f (a:ℤ) j = X (f (j+1)) + X (f j) := by
  have hu : eps (j+1) = - eps j := by rw [sign_eps,sign_eps,pow_succ,mul_neg_one]
  rw [facL,facL,hu,mul_neg,map_neg]
  ring

lemma shift_pair (f : ℕ → Var) (a : ℕ) (he : SmallDeriv P d f h) (i : ℕ) :
    (AddMonoidAlgebra.coeff ((shift f a h i + shift f a (h+1) i) * pderiv (f i) P)) d =
      if i=h then (i:ℤ) * (a:ℤ) * (AddMonoidAlgebra.coeff (pderiv (f i) P)) d else 0 := by
  rcases lt_trichotomy i h with hl|rfl|hl
  · rw [shift,shift,if_pos hl,if_pos (by omega),if_neg (by omega)]
    simp
  · rw [shift,shift,if_neg (by omega),if_pos (by omega),if_pos rfl,add_zero,
      Nat.sub_self,zero_add,facL,show eps 1 = 1 from rfl,mul_one,mul_assoc,add_mul,
      coeff_C_mul,MvPolynomial.coeff_add,coeff_C_mul,he _ _ (by omega)]
    ring
  · rw [shift,shift,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      show i-(h+1)+1=i-h by omega,← mul_add,fac_adj,mul_assoc,add_mul,
      coeff_C_mul,MvPolynomial.coeff_add,he _ _ (by omega),he _ _ (by omega)]
    ring

lemma derive_relation (h₁ : 1 ≤ h) (h₂ : h ≤ o)
    (he : Equivariant o w p q P) (hs : SmallDeriv P d Var.S h)
    (ht : SmallDeriv P d Var.T h) (hc : (AddMonoidAlgebra.coeff P) d = 0) :
    (h:ℤ) * (p:ℤ) * (AddMonoidAlgebra.coeff (pderiv (Var.S h) P)) d +
    (h:ℤ) * (q:ℤ) * (AddMonoidAlgebra.coeff (pderiv (Var.T h) P)) d = 0 := by
  have hz : (AddMonoidAlgebra.coeff (fieldD o p q h P + fieldD o p q (h+1) P)) d = 0 := by
    rw [he h h₁ (by omega),he (h+1) (by omega) (by omega),if_neg (by omega : h+1≠1),add_zero]
    split
    · rw [coeff_C_mul,hc,mul_zero]
    · simp
  rw [fieldD,fieldD,← Finset.sum_add_distrib,coeff_sum] at hz
  rw [Finset.sum_eq_single_of_mem h (Finset.mem_range.mpr (by omega))] at hz
  · rw [add_add_add_comm,← add_mul,← add_mul,MvPolynomial.coeff_add,shift_pair _ _ hs,
      shift_pair _ _ ht,if_pos rfl,if_pos rfl] at hz
    exact hz
  · intro i _ hn
    rw [add_add_add_comm,← add_mul,← add_mul,MvPolynomial.coeff_add,shift_pair _ _ hs,
      shift_pair _ _ ht,if_neg hn,if_neg hn,add_zero]

end JSP773.Pack
end
end

/- DiffFinish -/
section
noncomputable section
namespace JSP773.Pack
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 MvPolynomial

variable {o w p q h u : ℕ} {P : Pol} {c : Cert}

lemma extend_left {s t : List ℕ} (h₁ : 1 ≤ h) (h₂ : h ≤ o) (hp : 1 ≤ p)
    (he : Equivariant o w p q P)
    (hind : ∀ l r : List ℕ, l.length = s.length → l.sum+r.sum ≤ h+s.sum+t.sum →
      (AddMonoidAlgebra.coeff P) (JSP773.TriC2.mon Var.S l + JSP773.TriC2.mon Var.T r) = 0) :
    (AddMonoidAlgebra.coeff P) (JSP773.TriC2.mon Var.S (h :: s) + JSP773.TriC2.mon Var.T t) = 0 := by
  have hs : SmallDeriv P (JSP773.TriC2.mon Var.S s + JSP773.TriC2.mon Var.T t) Var.S h :=
    small_deriv injective_S (l:=s)
      (fun _ => mon_apply_of_ne (fun _ => by simp) _)
      (fun l hl ht => hind l _ hl (by omega))
  have ht : SmallDeriv P (JSP773.TriC2.mon Var.S s + JSP773.TriC2.mon Var.T t) Var.T h := by
    rw [add_comm]
    apply small_deriv injective_T (l:=t) (fun _ => mon_apply_of_ne (fun _ => by simp) _)
    intro l hl hm
    rw [add_comm]
    exact hind _ _ rfl (by omega)
  have hz := derive_relation h₁ h₂ he hs ht (hind s t rfl (by omega))
  have hdt : (AddMonoidAlgebra.coeff (pderiv (Var.T h) P)) (JSP773.TriC2.mon Var.S s + JSP773.TriC2.mon Var.T t) = 0 := by
    rw [coeff_pderiv,add_assoc,add_comm (JSP773.TriC2.mon Var.T t)]
    change (AddMonoidAlgebra.coeff P) (JSP773.TriC2.mon Var.S s + JSP773.TriC2.mon Var.T (h::t)) * _ = 0
    rw [hind _ _ rfl (by rw [List.sum_cons]; omega), zero_mul]
  rw [hdt,mul_zero,add_zero,coeff_pderiv,add_comm _ (Finsupp.single (Var.S h) 1),← add_assoc] at hz
  have hhp : (h:ℤ) * (p:ℤ) ≠ 0 := by positivity
  have hval : ((JSP773.TriC2.mon Var.S s + JSP773.TriC2.mon Var.T t) (Var.S h):ℤ) + 1 ≠ 0 := by positivity
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hhp)).resolve_right hval

def TwoSide (c : Cert) : Prop :=
  ∀ (a b : Bool) (x y p q : ℕ) (s t : List ℕ),
    1 ≤ x → 1 ≤ y → 1 ≤ p → 1 ≤ q → p*x+q*y+s.sum+t.sum < c.w →
    specCoef c a b x y p q s t = 0

theorem both_sides (hc : WF c) (hj : ∀ j ∈ c.jets, jetOK c j = true)
    (hk : ∀ j ∈ c.jets, jetInv c j = true)
    (ha : OneSide c) : TwoSide c := by
  intro a b x y p q s t hx hy hp hq hm
  rw [← goal_coeff a b x y p q s t hj hc.rlen]
  generalize hs : s.length = n
  induction n generalizing s t with
  | zero =>
    have e := List.length_eq_zero_iff.mp hs
    subst s
    rw [goal_coeff a b x y p q [] t hj hc.rlen]
    exact ha _ _ _ _ _ _ _ hx hy hp hq (by simpa using hm)
  | succ n ih =>
    cases s with
    | nil => simp at hs
    | cons h s =>
      rw [List.sum_cons] at hm
      rw [List.length_cons,Nat.succ.injEq] at hs
      by_cases hh : 1 ≤ h ∧ h ≤ c.o
      · refine extend_left hh.1 hh.2 hp (lin_equivariant hc a b x y p q hj hk c.rows) ?_
        intro l r hl ht
        exact ih l r (by omega) (by omega)
      · rw [goal_coeff a b x y p q _ t hj hc.rlen]
        exact spec_bad' hc hj _ _ _ _ _ _ _ _ (Or.inl fun e => hh (e h (by simp)))

end JSP773.Pack
end
end
