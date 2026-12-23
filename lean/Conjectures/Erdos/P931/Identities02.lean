import Conjectures.Erdos.P931.Identities01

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

/- TriE1 -/
section
noncomputable section

namespace JSP773.TriE

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma getD_mem_or_eq {α : Type*} :
    ∀ (l : List α) (k : ℕ) (d : α), l.getD k d ∈ l ∨ l.getD k d = d
  | [], _, _ => Or.inr (by simp)
  | x :: l, 0, d => Or.inl (by simp)
  | x :: l, k + 1, d => by
    rcases getD_mem_or_eq l k d with h | h
    · exact Or.inl (by simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem x h)
    · exact Or.inr (by simp only [List.getD_cons_succ]; exact h)

private lemma sum_map_const' {α : Type*} (c : ℤ) : ∀ L : List α,
    (L.map (fun _ => c)).sum = (L.length : ℤ) * c
  | [] => by simp
  | _ :: L => by
    have ih := sum_map_const' c L
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

private lemma sum_map_mul_const {α : Type*} (w : α → ℕ) (c : ℤ) : ∀ L : List α,
    (L.map (fun x => ((w x : ℕ) : ℤ) * c)).sum = (((L.map w).sum : ℕ) : ℤ) * c
  | [] => by simp
  | x :: L => by
    have ih := sum_map_mul_const w c L
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    ring

private lemma ordGE_prodMap {α : Type*} {τ : 𝕜} (b : α → ℤ) (h : α → RatFunc 𝕜) :
    ∀ (L : List α), (∀ x ∈ L, RF.OrdGE τ (b x) (h x)) →
      RF.OrdGE τ ((L.map b).sum) ((L.map h).prod)
  | [], _ => Or.inr (by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [show (1 : RatFunc 𝕜) = RatFunc.C 1 from (map_one _).symm, RF.ordAt_C τ one_ne_zero])
  | x :: L, hb => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb x (by simp)).mul (ordGE_prodMap b h L fun y hy => hb y (by simp [hy]))

private lemma infGE_prodMap {α : Type*} (b : α → ℤ) (h : α → RatFunc 𝕜) :
    ∀ (L : List α), (∀ x ∈ L, RF.InfGE (b x) (h x)) →
      RF.InfGE ((L.map b).sum) ((L.map h).prod)
  | [], _ => Or.inr (by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [show (1 : RatFunc 𝕜) = RF.ofPoly 1 from (map_one _).symm, RF.ordInf_ofPoly]
      simp)
  | x :: L, hb => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (hb x (by simp)).mul (infGE_prodMap b h L fun y hy => hb y (by simp [hy]))

private lemma ordGE_prodMap_zero {α : Type*} {τ : 𝕜} (h : α → RatFunc 𝕜) :
    ∀ (L : List α), (∀ x ∈ L, RF.OrdGE τ 0 (h x)) → RF.OrdGE τ 0 ((L.map h).prod) := by
  intro L hL
  have := ordGE_prodMap (fun _ => (0 : ℤ)) h L hL
  rwa [sum_map_const', mul_zero] at this

private lemma ordGE_prodMap_one {α : Type*} {τ : 𝕜} (h : α → RatFunc 𝕜) :
    ∀ (L : List α), (∀ x ∈ L, RF.OrdGE τ 0 (h x)) → ∀ x₀ ∈ L, RF.OrdGE τ 1 (h x₀) →
      RF.OrdGE τ 1 ((L.map h).prod) := by
  intro L
  induction L with
  | nil => intro _ x₀ hx₀ _; simp at hx₀
  | cons y L ih =>
    intro hL x₀ hx₀ h₀
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 hx₀ with rfl | hx'
    · exact (h₀.mul (ordGE_prodMap_zero h L fun z hz => hL z (by simp [hz]))).mono (by omega)
    · exact ((hL y (by simp)).mul (ih (fun z hz => hL z (by simp [hz])) x₀ hx' h₀)).mono (by omega)

private lemma exists_pos_of_sum_pos : ∀ (L : List ℤ), 0 < L.sum → ∃ x ∈ L, 0 < x := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons y L ih =>
    intro h
    rw [List.sum_cons] at h
    rcases lt_or_ge 0 y with hy | hy
    · exact ⟨y, by simp, hy⟩
    · obtain ⟨x, hx, hxp⟩ := ih (by omega)
      exact ⟨x, by simp [hx], hxp⟩

theorem ordGE_preG {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) :
    RF.OrdGE τ 0 (preG S f) := by
  rw [preG]
  refine ordGE_prodMap_zero _ S.levs fun l _ => ?_
  have h1 : RF.OrdGE τ 0 (f - ((l.1 : Int) : RatFunc 𝕜)) := hf.sub (ordGE_intCast τ l.1)
  simpa using h1.pow l.2.2

theorem ordGE_preG_of_mark {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {τ : 𝕜}
    (hf : RF.OrdGE τ 0 f) (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0)
    (hmark : IsMarkS S f τ) : RF.OrdGE τ 1 (preG S f) := by
  obtain ⟨-, -, -, -, hexp, -, -⟩ := sideOK_spec hS
  rw [IsMarkS, ordAt_denG hne] at hmark
  obtain ⟨x, hx, hxp⟩ := exists_pos_of_sum_pos _ hmark
  rw [List.mem_map] at hx
  obtain ⟨l, hl, rfl⟩ := hx
  rw [levVR, List.mem_map] at hl
  obtain ⟨l0, hl0, rfl⟩ := hl
  have he : 1 ≤ l0.2.2 := hexp l0.2.2 (List.mem_map.2 ⟨l0, hl0, rfl⟩)
  rw [preG]
  refine ordGE_prodMap_one _ S.levs (fun l _ => ?_) l0 hl0 ?_
  · have h1 : RF.OrdGE τ 0 (f - ((l.1 : Int) : RatFunc 𝕜)) := hf.sub (ordGE_intCast τ l.1)
    simpa using h1.pow l.2.2
  · have h1 : RF.OrdGE τ 1 (f - ((l0.1 : Int) : RatFunc 𝕜)) := Or.inr hxp
    refine (h1.pow l0.2.2).mono ?_
    have : (1 : ℤ) ≤ (l0.2.2 : ℤ) := by exact_mod_cast he
    omega

theorem ordGE_preG_pole {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {τ : 𝕜} {m : ℕ}
    (hf : RF.OrdGE τ (-(m : ℤ)) f) : RF.OrdGE τ (-(m : ℤ) * S.pre) (preG S f) := by
  obtain ⟨-, -, -, hpre, -, -, -⟩ := sideOK_spec hS
  have hstep : ∀ l ∈ S.levs,
      RF.OrdGE τ (((l.2.2 : ℕ) : ℤ) * (-(m : ℤ))) ((f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2) := by
    intro l _
    have h1 : RF.OrdGE τ (-(m : ℤ)) (f - ((l.1 : Int) : RatFunc 𝕜)) :=
      hf.sub ((ordGE_intCast τ l.1).mono (by omega))
    exact h1.pow l.2.2
  have := ordGE_prodMap (fun l => ((l.2.2 : ℕ) : ℤ) * (-(m : ℤ)))
    (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2) S.levs hstep
  rw [sum_map_mul_const] at this
  rw [preG]
  refine this.mono (le_of_eq ?_)
  rw [show ((S.levs.map (fun l => l.2.2)).sum : ℕ) = natSum (levExp S) from by
      rw [natSum_eq, levExp]]
  rw [hpre]
  ring

theorem infGE_preG_pole {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {m : ℕ}
    (hf : RF.InfGE (-(m : ℤ)) f) : RF.InfGE (-(m : ℤ) * S.pre) (preG S f) := by
  obtain ⟨-, -, -, hpre, -, -, -⟩ := sideOK_spec hS
  have hstep : ∀ l ∈ S.levs,
      RF.InfGE (((l.2.2 : ℕ) : ℤ) * (-(m : ℤ))) ((f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2) := by
    intro l _
    have h1 : RF.InfGE (-(m : ℤ)) (f - ((l.1 : Int) : RatFunc 𝕜)) :=
      hf.sub ((infGE_intCast l.1).mono (by omega))
    exact h1.pow l.2.2
  have := infGE_prodMap (fun l => ((l.2.2 : ℕ) : ℤ) * (-(m : ℤ)))
    (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2) S.levs hstep
  rw [sum_map_mul_const] at this
  rw [preG]
  refine this.mono (le_of_eq ?_)
  rw [show ((S.levs.map (fun l => l.2.2)).sum : ℕ) = natSum (levExp S) from by
      rw [natSum_eq, levExp]]
  rw [hpre]
  ring

lemma monoWF_getD {c : Cert} (hwf : certWFG c = true) (k : ℕ) :
    ∀ mm ∈ (c.jets.getD k ⟨0, 0, []⟩).ms,
      monoWF c.w c.o (c.jets.getD k ⟨0, 0, []⟩).u (c.jets.getD k ⟨0, 0, []⟩).v (facN c.w) mm
        = true := by
  obtain ⟨-, -, -, hjets⟩ := certWFG_spec hwf
  rcases getD_mem_or_eq c.jets k (⟨0, 0, []⟩ : Jet) with hm | hm
  · exact hjets _ hm
  · rw [hm]
    intro mm hmm
    simp at hmm

lemma ordGE_rowSumG (S T : SideG) {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hg : RF.OrdGE τ 0 g) (rs : List Row) : RF.OrdGE τ 0 (rowSumG S T f g rs) := by
  refine ordGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨r, -, rfl⟩ := hx
  have hfa : RF.OrdGE τ 0 (f ^ (S.str * r.a)) := by simpa using hf.pow (S.str * r.a)
  have hgb : RF.OrdGE τ 0 (g ^ (T.str * r.b)) := by simpa using hg.pow (T.str * r.b)
  have h1 : RF.OrdGE τ 0 ((((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (S.str * r.a)) := by
    simpa using (ordGE_intCast τ ((r.cp : ℤ) - r.cn)).mul hfa
  simpa using h1.mul hgb

lemma ordGE_jetSumG_regular (S T : SideG) {f g : RatFunc 𝕜} {τ : 𝕜}
    (hef : RF.OrdGE τ 0 (ellG S f)) (heg : RF.OrdGE τ 0 (ellG T g)) (j : Jet) :
    RF.OrdGE τ 0 (jetSumG S T f g j) := by
  have hjf : ∀ i, RF.OrdGE τ 0 (jetG S f i) := fun i => jetG_regular hef i
  have hjg : ∀ i, RF.OrdGE τ 0 (jetG T g i) := fun i => jetG_regular heg i
  refine ordGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨mm, -, rfl⟩ := hx
  rw [jetMonoG]
  have h1 : RF.OrdGE τ 0 ((((mm.zp : ℤ) - mm.zn : ℤ) : RatFunc 𝕜)
      * (mm.c.map (jetG S f)).prod) := by
    have := (ordGE_intCast τ ((mm.zp : ℤ) - mm.zn)).mul
      (ordGE_prodMap_zero (jetG S f) mm.c fun i _ => hjf i)
    simpa using this
  have h2 : RF.OrdGE τ 0 ((mm.d.map (jetG T g)).prod) :=
    ordGE_prodMap_zero (jetG T g) mm.d fun i _ => hjg i
  simpa using h1.mul h2

lemma ordGE_jetSumG_lone (c : Cert) (S T : SideG) {f g : RatFunc 𝕜} {τ : 𝕜}
    (hef : RF.OrdGE τ (-1) (ellG S f)) (heg : RF.OrdGE τ (-1) (ellG T g)) {j : Jet}
    (hj : ∀ mm ∈ j.ms, monoWF c.w c.o j.u j.v (facN c.w) mm = true) :
    RF.OrdGE τ (-(c.w : ℤ)) (jetSumG S T f g j) := by
  have hjet : ∀ (U : SideG) (h : RatFunc 𝕜), RF.OrdGE τ (-1) (ellG U h) → ∀ (i : ℕ), 1 ≤ i →
      RF.OrdGE τ (-(i : ℤ)) (jetG U h i) := by
    intro U h hh i hi
    refine (jetG_ordGE hh i).mono ?_
    have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by push_cast [Nat.cast_sub hi]; ring
    omega
  refine ordGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨mm, hmm, rfl⟩ := hx
  obtain ⟨hcu, hdv, hwt, -⟩ := monoWF_spec (hj mm hmm)
  obtain ⟨hc1, hd1⟩ := monoWF_labels (hj mm hmm)
  have h1 : RF.OrdGE τ ((mm.c.map (fun (i : ℕ) => -(i : ℤ))).sum) ((mm.c.map (jetG S f)).prod) :=
    ordGE_listProd' _ _ mm.c fun i hi => hjet S f hef i (hc1 i hi)
  have h2 : RF.OrdGE τ ((mm.d.map (fun (i : ℕ) => -(i : ℤ))).sum) ((mm.d.map (jetG T g)).prod) :=
    ordGE_listProd' _ _ mm.d fun i hi => hjet T g heg i (hd1 i hi)
  rw [jetMonoG]
  refine (((ordGE_intCast τ _).mul h1).mul h2).mono ?_
  rw [sum_map_neg, sum_map_neg]
  have hwz : (mm.c.sum : ℤ) + (mm.d.sum : ℤ) = (c.w : ℤ) := by
    rw [← natSum_eq, ← natSum_eq]
    exact_mod_cast hwt
  omega

lemma ordGE_jetSumG_pole (c : Cert) (S T : SideG) (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {τ : 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : RF.ordAt τ f = -(m : ℤ)) (hg : RF.ordAt τ g = -(n : ℤ)) {j : Jet}
    (hj : ∀ mm ∈ j.ms, monoWF c.w c.o j.u j.v (facN c.w) mm = true) :
    RF.OrdGE τ ((S.dA : ℤ) * (m : ℤ) * j.u + (T.dA : ℤ) * (n : ℤ) * j.v - (c.w : ℤ))
      (jetSumG S T f g j) := by
  refine ordGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨mm, hmm, rfl⟩ := hx
  obtain ⟨hcu, hdv, hwt, -⟩ := monoWF_spec (hj mm hmm)
  obtain ⟨hc1, hd1⟩ := monoWF_labels (hj mm hmm)
  have h1 : RF.OrdGE τ ((mm.c.map (fun (i : ℕ) => (S.dA : ℤ) * (m : ℤ) - (i : ℤ))).sum)
      ((mm.c.map (jetG S f)).prod) :=
    ordGE_listProd' _ _ mm.c fun i hi => jetG_ordGE_pole hS hm (hc1 i hi) hf
  have h2 : RF.OrdGE τ ((mm.d.map (fun (i : ℕ) => (T.dA : ℤ) * (n : ℤ) - (i : ℤ))).sum)
      ((mm.d.map (jetG T g)).prod) :=
    ordGE_listProd' _ _ mm.d fun i hi => jetG_ordGE_pole hT hn (hd1 i hi) hg
  rw [jetMonoG]
  refine (((ordGE_intCast τ _).mul h1).mul h2).mono ?_
  rw [sum_map_const_sub, sum_map_const_sub]
  have hcu' : (mm.c.length : ℤ) = (j.u : ℤ) := by exact_mod_cast hcu
  have hdv' : (mm.d.length : ℤ) = (j.v : ℤ) := by exact_mod_cast hdv
  have hwz : (mm.c.sum : ℤ) + (mm.d.sum : ℤ) = (c.w : ℤ) := by
    rw [← natSum_eq, ← natSum_eq]
    exact_mod_cast hwt
  rw [hcu', hdv']
  omega

lemma infGE_jetSumG (c : Cert) (S T : SideG) (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ)) {j : Jet}
    (hj : ∀ mm ∈ j.ms, monoWF c.w c.o j.u j.v (facN c.w) mm = true) :
    RF.InfGE ((S.dA : ℤ) * (m : ℤ) * j.u + (T.dA : ℤ) * (n : ℤ) * j.v + (c.w : ℤ))
      (jetSumG S T f g j) := by
  refine JSP773.TriC2.infGE_listSum fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨mm, hmm, rfl⟩ := hx
  obtain ⟨hcu, hdv, hwt, -⟩ := monoWF_spec (hj mm hmm)
  obtain ⟨hc1, hd1⟩ := monoWF_labels (hj mm hmm)
  have h1 : RF.InfGE ((mm.c.map (fun (i : ℕ) => (S.dA : ℤ) * (m : ℤ) + (i : ℤ))).sum)
      ((mm.c.map (jetG S f)).prod) :=
    infGE_listProd' _ _ mm.c fun i hi => jetG_infGE hS hm (hc1 i hi) hf
  have h2 : RF.InfGE ((mm.d.map (fun (i : ℕ) => (T.dA : ℤ) * (n : ℤ) + (i : ℤ))).sum)
      ((mm.d.map (jetG T g)).prod) :=
    infGE_listProd' _ _ mm.d fun i hi => jetG_infGE hT hn (hd1 i hi) hg
  rw [jetMonoG]
  refine (((infGE_intCast _).mul h1).mul h2).mono ?_
  rw [sum_map_const_add, sum_map_const_add]
  have hcu' : (mm.c.length : ℤ) = (j.u : ℤ) := by exact_mod_cast hcu
  have hdv' : (mm.d.length : ℤ) = (j.v : ℤ) := by exact_mod_cast hdv
  have hwz : (mm.c.sum : ℤ) + (mm.d.sum : ℤ) = (c.w : ℤ) := by
    rw [← natSum_eq, ← natSum_eq]
    exact_mod_cast hwt
  rw [hcu', hdv']
  omega

theorem ordGE_JvalG_regular (c : Cert) (S T : SideG) {f g : RatFunc 𝕜} {τ : 𝕜}
    (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g) (hef : RF.OrdGE τ 0 (ellG S f))
    (heg : RF.OrdGE τ 0 (ellG T g)) : RF.OrdGE τ 0 (JvalG S T c f g) := by
  rw [JvalG]
  have hsum : RF.OrdGE τ 0 (∑ k ∈ Finset.range c.jets.length,
      rowSumG S T f g (c.rows.getD k []) * jetSumG S T f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.OrdGE.sum fun k _ => ?_
    simpa using (ordGE_rowSumG S T hf hg _).mul (ordGE_jetSumG_regular S T hef heg _)
  have hpre : RF.OrdGE τ 0 (preG S f * preG T g) := by
    simpa using (ordGE_preG (S := S) hf).mul (ordGE_preG (S := T) hg)
  simpa using hpre.mul hsum

theorem ordGE_JvalG_lone (c : Cert) (S T : SideG) (hwf : certWFG c = true) {f g : RatFunc 𝕜}
    {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hef : RF.OrdGE τ (-1) (ellG S f)) (heg : RF.OrdGE τ (-1) (ellG T g))
    (hpre : RF.OrdGE τ 1 (preG S f) ∨ RF.OrdGE τ 1 (preG T g)) :
    RF.OrdGE τ (1 - (c.w : ℤ)) (JvalG S T c f g) := by
  have hpre1 : RF.OrdGE τ 1 (preG S f * preG T g) := by
    rcases hpre with h | h
    · simpa using h.mul (ordGE_preG (S := T) hg)
    · simpa using (ordGE_preG (S := S) hf).mul h
  have hsum : RF.OrdGE τ (-(c.w : ℤ)) (∑ k ∈ Finset.range c.jets.length,
      rowSumG S T f g (c.rows.getD k []) * jetSumG S T f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.OrdGE.sum fun k _ => ?_
    simpa using (ordGE_rowSumG S T hf hg _).mul
      (ordGE_jetSumG_lone c S T hef heg (monoWF_getD hwf k))
  rw [JvalG]
  exact (hpre1.mul hsum).mono (by omega)

theorem ordGE_JvalG_pole (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) {f g : RatFunc 𝕜} {τ : 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hf : RF.ordAt τ f = -(m : ℤ)) (hg : RF.ordAt τ g = -(n : ℤ))
    (hslack : SlackG c S T I J m n) :
    RF.OrdGE τ ((m : ℤ) * I + (n : ℤ) * J - (c.w : ℤ)) (JvalG S T c f g) := by
  have hfo : RF.OrdGE τ (-(m : ℤ)) f := Or.inr (le_of_eq hf.symm)
  have hgo : RF.OrdGE τ (-(n : ℤ)) g := Or.inr (le_of_eq hg.symm)
  have hpre : RF.OrdGE τ (-(m : ℤ) * S.pre + -(n : ℤ) * T.pre) (preG S f * preG T g) :=
    (ordGE_preG_pole hS hfo).mul (ordGE_preG_pole hT hgo)
  have hsum : RF.OrdGE τ (((m : ℤ) * I + (n : ℤ) * J - (c.w : ℤ))
      - (-(m : ℤ) * S.pre + -(n : ℤ) * T.pre))
      (∑ k ∈ Finset.range c.jets.length,
        rowSumG S T f g (c.rows.getD k []) * jetSumG S T f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.OrdGE.sum fun k _ => ?_
    have hjsum := ordGE_jetSumG_pole c S T hS hT hm hn hf hg (monoWF_getD hwf k)
    have hrsum : RF.OrdGE τ ((((m : ℤ) * I + (n : ℤ) * J - (c.w : ℤ))
        - (-(m : ℤ) * S.pre + -(n : ℤ) * T.pre))
        - ((S.dA : ℤ) * (m : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).u : ℤ)
          + (T.dA : ℤ) * (n : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).v : ℤ) - (c.w : ℤ)))
        (rowSumG S T f g (c.rows.getD k [])) := by
      refine ordGE_listSum fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hsl := hslack k r hr
      rw [sideI, sideI] at hsl
      refine (((ordGE_intCast τ ((r.cp : ℤ) - r.cn)).mul (hfo.pow (S.str * r.a))).mul
        (hgo.pow (T.str * r.b))).mono ?_
      push_cast at hsl ⊢
      linarith
    exact (hrsum.mul hjsum).mono (le_of_eq (by ring))
  rw [JvalG]
  exact (hpre.mul hsum).mono (le_of_eq (by ring))

theorem infGE_JvalG (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ))
    (hslack : SlackG c S T I J m n) :
    RF.InfGE ((m : ℤ) * I + (n : ℤ) * J + (c.w : ℤ)) (JvalG S T c f g) := by
  have hfo : RF.InfGE (-(m : ℤ)) f := Or.inr (le_of_eq hf.symm)
  have hgo : RF.InfGE (-(n : ℤ)) g := Or.inr (le_of_eq hg.symm)
  have hpre : RF.InfGE (-(m : ℤ) * S.pre + -(n : ℤ) * T.pre) (preG S f * preG T g) :=
    (infGE_preG_pole hS hfo).mul (infGE_preG_pole hT hgo)
  have hsum : RF.InfGE (((m : ℤ) * I + (n : ℤ) * J + (c.w : ℤ))
      - (-(m : ℤ) * S.pre + -(n : ℤ) * T.pre))
      (∑ k ∈ Finset.range c.jets.length,
        rowSumG S T f g (c.rows.getD k []) * jetSumG S T f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    refine RF.InfGE.sum fun k _ => ?_
    have hjsum := infGE_jetSumG c S T hS hT hm hn hf hg (monoWF_getD hwf k)
    have hrsum : RF.InfGE ((((m : ℤ) * I + (n : ℤ) * J + (c.w : ℤ))
        - (-(m : ℤ) * S.pre + -(n : ℤ) * T.pre))
        - ((S.dA : ℤ) * (m : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).u : ℤ)
          + (T.dA : ℤ) * (n : ℤ) * ((c.jets.getD k ⟨0, 0, []⟩).v : ℤ) + (c.w : ℤ)))
        (rowSumG S T f g (c.rows.getD k [])) := by
      refine JSP773.TriC2.infGE_listSum fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hsl := hslack k r hr
      rw [sideI, sideI] at hsl
      refine (((infGE_intCast ((r.cp : ℤ) - r.cn)).mul (hfo.pow (S.str * r.a))).mul
        (hgo.pow (T.str * r.b))).mono ?_
      push_cast at hsl ⊢
      linarith
    exact (hrsum.mul hjsum).mono (le_of_eq (by ring))
  rw [JvalG]
  exact (hpre.mul hsum).mono (le_of_eq (by ring))

end JSP773.TriE

end
end

/- TriC9Grid -/
section
noncomputable section

namespace JSP773.TriC9

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

lemma gridV_three_zero : gridV 3 0 = -2 := by decide
lemma gridV_three_one : gridV 3 1 = 0 := by decide
lemma gridV_three_two : gridV 3 2 = 2 := by decide

lemma gridR_three_zero : gridR 3 0 = markR false := by decide
lemma gridR_three_one : gridR 3 1 = markR true := by decide
lemma gridR_three_two : gridR 3 2 = markR false := by decide

lemma gridE_three_outer_lo (sB aB : ℕ) : gridE sB aB 3 0 = aB := by
  norm_num [gridE, gridV]
lemma gridE_three_centre (sB aB : ℕ) : gridE sB aB 3 1 = sB := by
  norm_num [gridE, gridV]
lemma gridE_three_outer_hi (sB aB : ℕ) : gridE sB aB 3 2 = aB := by
  norm_num [gridE, gridV]

lemma preLev_three (sB aB : ℕ) : preLev sB aB 3 = 2 * (aB : ℤ) + (sB : ℤ) := by
  norm_num [preLev]

lemma rowIG_three (c : Cert) (u a : ℕ) : rowIG c 3 u (2 * a) = rowI c u a := by
  rw [rowIG, rowI, preLev_three]
  push_cast
  ring

lemma rowJG_three (c : Cert) (v b : ℕ) : rowJG c 3 v (2 * b) = rowJ c v b := by
  rw [rowJG, rowJ, preLev_three]
  push_cast
  ring

def gridNum (k : ℕ) (σ sh : ℤ) (f : RatFunc 𝕜) : RatFunc 𝕜 :=
  ∏ i ∈ Finset.Icc (1 : ℕ) k, (f + (((σ * (i : ℤ) - sh : ℤ)) : RatFunc 𝕜))

def gridPoly (k : ℕ) (F : 𝕜[X]) : 𝕜[X] :=
  ∏ i ∈ Finset.Icc (1 : ℕ) k, (F + Polynomial.C ((i : ℕ) : 𝕜))

def gridPolyL (k m : ℕ) (F : 𝕜[X]) : 𝕜[X] :=
  ∏ i ∈ Finset.Icc (1 : ℕ) k, (F + Polynomial.C ((i : ℕ) : 𝕜) * X ^ m)

def IsMarkG (k : ℕ) (σ sh : ℤ) (f : RatFunc 𝕜) (τ : 𝕜) : Prop :=
  0 < RF.ordAt τ (gridNum k σ sh f)

lemma gridNum_one_two (f : RatFunc 𝕜) : gridNum 3 1 2 f = f * (f ^ 2 - 1) := by
  rw [gridNum, show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} from by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  push_cast
  ring

lemma isMarkG_one_two (f : RatFunc 𝕜) (τ : 𝕜) : IsMarkG 3 1 2 f τ ↔ IsMarkC f τ := by
  rw [IsMarkG, IsMarkC, gridNum_one_two]

lemma gridNum_scale_two (k : ℕ) (f : RatFunc 𝕜) :
    gridNum k 2 ((k : ℤ) + 1) f
      = ∏ i ∈ Finset.Icc (1 : ℕ) k, (f + (((gridV k (i - 1)) : ℤ) : RatFunc 𝕜)) := by
  rw [gridNum]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  have hv : (2 * (i : ℤ) - ((k : ℤ) + 1)) = gridV k (i - 1) := by
    rw [gridV]
    have h1 : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
    rw [h1]
    ring
  rw [hv]

def coordP (σ sh : ℤ) (F : 𝕜[X]) : RatFunc 𝕜 :=
  RF.ofPoly (Polynomial.C ((σ : ℤ) : 𝕜) * F + Polynomial.C ((sh : ℤ) : 𝕜))

def coordL (σ sh : ℤ) (m : ℕ) (F : 𝕜[X]) : RatFunc 𝕜 :=
  RF.ofPoly (Polynomial.C ((σ : ℤ) : 𝕜) * F + Polynomial.C ((sh : ℤ) : 𝕜) * X ^ m)
    / RF.ofPoly (X ^ m : 𝕜[X])

lemma coordP_one_two (F : 𝕜[X]) : coordP 1 2 F = JSP773.TriC7.triP F := by
  rw [coordP, JSP773.TriC7.triP]
  norm_num

lemma coordL_one_two (m : ℕ) (F : 𝕜[X]) : coordL 1 2 m F = JSP773.TriC7.triL m F := by
  rw [coordL, JSP773.TriC7.triL]
  norm_num

private lemma add_C_ne_zero' {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) (a : 𝕜) :
    F + Polynomial.C a ≠ 0 := by
  intro hc
  have h := natDegree_add_C (p := F) (a := a)
  rw [hc, natDegree_zero] at h
  omega

private lemma lauN_ne_zero' {m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) (a : 𝕜) :
    F + Polynomial.C a * X ^ m ≠ 0 := by
  intro hc
  refine hF0 ?_
  have h := congrArg (fun p => Polynomial.eval 0 p) hc
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero,
    zero_pow (by omega : m ≠ 0), mul_zero, add_zero] at h
  exact h

lemma gridPoly_ne_zero {k : ℕ} {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) : gridPoly k F ≠ 0 := by
  rw [gridPoly]
  exact Finset.prod_ne_zero_iff.2 fun i _ => add_C_ne_zero' hF _

lemma gridPolyL_ne_zero {k m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) :
    gridPolyL k m F ≠ 0 := by
  rw [gridPolyL]
  exact Finset.prod_ne_zero_iff.2 fun i _ => lauN_ne_zero' hm hF0 _

private lemma intCast_ofPoly (z : ℤ) :
    ((z : ℤ) : RatFunc 𝕜) = RF.ofPoly ((z : ℤ) : 𝕜[X]) :=
  (map_intCast (algebraMap 𝕜[X] (RatFunc 𝕜)) z).symm

lemma gridNum_coordP (k : ℕ) (σ sh : ℤ) (F : 𝕜[X]) :
    gridNum k σ sh (coordP σ sh F)
      = RF.ofPoly (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPoly k F) := by
  have hfac : (∏ i ∈ Finset.Icc (1 : ℕ) k,
        (Polynomial.C ((σ : ℤ) : 𝕜) * (F + Polynomial.C ((i : ℕ) : 𝕜))))
      = Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPoly k F := by
    rw [gridPoly, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp
  rw [gridNum, ← hfac]
  show _ = algebraMap 𝕜[X] (RatFunc 𝕜) (∏ i ∈ Finset.Icc (1 : ℕ) k,
      (Polynomial.C ((σ : ℤ) : 𝕜) * (F + Polynomial.C ((i : ℕ) : 𝕜))))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [coordP, intCast_ofPoly]
  show algebraMap 𝕜[X] (RatFunc 𝕜) _ + algebraMap 𝕜[X] (RatFunc 𝕜) _
      = algebraMap 𝕜[X] (RatFunc 𝕜) _
  rw [← map_add]
  congr 1
  rw [show (Polynomial.C ((σ : ℤ) : 𝕜)) = ((σ : ℤ) : 𝕜[X]) from map_intCast Polynomial.C σ,
    show (Polynomial.C ((sh : ℤ) : 𝕜)) = ((sh : ℤ) : 𝕜[X]) from map_intCast Polynomial.C sh,
    show (Polynomial.C (((i : ℕ)) : 𝕜)) = ((i : ℕ) : 𝕜[X]) from map_natCast Polynomial.C i]
  push_cast
  ring

theorem isMarkG_coordP {k : ℕ} {σ sh : ℤ} (hσ : σ ≠ 0) {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) (τ : 𝕜) :
    IsMarkG k σ sh (coordP σ sh F) τ
      ↔ (∏ i ∈ Finset.Icc (1 : ℕ) k, (F.eval τ + (i : 𝕜))) = 0 := by
  have hσk : ((σ : ℤ) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 hσ
  have hQ : Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPoly k F ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.C_ne_zero.2 hσk)) (gridPoly_ne_zero hF)
  have hev : (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPoly k F).eval τ
      = ((σ : ℤ) : 𝕜) ^ k * ∏ i ∈ Finset.Icc (1 : ℕ) k, (F.eval τ + (i : 𝕜)) := by
    rw [eval_mul, eval_pow, eval_C, gridPoly, eval_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp
  rw [IsMarkG, gridNum_coordP, RF.ordAt_ofPoly τ hQ]
  constructor
  · intro h
    have h1 : 0 < (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPoly k F).rootMultiplicity τ := by
      exact_mod_cast h
    have h2 := (rootMultiplicity_pos hQ).1 h1
    rw [IsRoot, hev] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hσk)
  · intro h
    have h2 : (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPoly k F).IsRoot τ := by
      rw [IsRoot, hev, h, mul_zero]
    exact_mod_cast (rootMultiplicity_pos hQ).2 h2

lemma gridNum_coordL (k : ℕ) (σ sh : ℤ) (m : ℕ) (F : 𝕜[X]) :
    gridNum k σ sh (coordL σ sh m F)
      = RF.ofPoly (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPolyL k m F)
          / (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) ^ k := by
  have hD : (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero m X_ne_zero)
  have hcard : ((RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜)) ^ k
      = ∏ _i ∈ Finset.Icc (1 : ℕ) k, (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) := by
    simp [Finset.prod_const, Nat.card_Icc]
  have hfac : (∏ i ∈ Finset.Icc (1 : ℕ) k,
        (Polynomial.C ((σ : ℤ) : 𝕜) * (F + Polynomial.C ((i : ℕ) : 𝕜) * X ^ m)))
      = Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPolyL k m F := by
    rw [gridPolyL, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp
  rw [gridNum, ← hfac]
  show _ = algebraMap 𝕜[X] (RatFunc 𝕜) (∏ i ∈ Finset.Icc (1 : ℕ) k,
      (Polynomial.C ((σ : ℤ) : 𝕜) * (F + Polynomial.C ((i : ℕ) : 𝕜) * X ^ m)))
      / (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) ^ k
  rw [map_prod, hcard, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eq_div_iff hD, coordL, add_mul, div_mul_cancel₀ _ hD, intCast_ofPoly]
  show algebraMap 𝕜[X] (RatFunc 𝕜) _
      + algebraMap 𝕜[X] (RatFunc 𝕜) _ * algebraMap 𝕜[X] (RatFunc 𝕜) _
      = algebraMap 𝕜[X] (RatFunc 𝕜) _
  rw [← map_mul, ← map_add]
  congr 1
  rw [show (Polynomial.C ((σ : ℤ) : 𝕜)) = ((σ : ℤ) : 𝕜[X]) from map_intCast Polynomial.C σ,
    show (Polynomial.C ((sh : ℤ) : 𝕜)) = ((sh : ℤ) : 𝕜[X]) from map_intCast Polynomial.C sh,
    show (Polynomial.C (((i : ℕ)) : 𝕜)) = ((i : ℕ) : 𝕜[X]) from map_natCast Polynomial.C i]
  push_cast
  ring

theorem isMarkG_coordL {k m : ℕ} (hm : 1 ≤ m) {σ sh : ℤ} (hσ : σ ≠ 0) {F : 𝕜[X]}
    (hF0 : F.eval 0 ≠ 0) {τ : 𝕜} (hτ : τ ≠ 0) :
    IsMarkG k σ sh (coordL σ sh m F) τ
      ↔ (∏ i ∈ Finset.Icc (1 : ℕ) k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 := by
  have hσk : ((σ : ℤ) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 hσ
  have hXm : (X ^ m : 𝕜[X]) ≠ 0 := pow_ne_zero m X_ne_zero
  have hQ : Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPolyL k m F ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.C_ne_zero.2 hσk)) (gridPolyL_ne_zero hm hF0)
  have hDk : ((X ^ m : 𝕜[X]) ^ k) ≠ 0 := pow_ne_zero k hXm
  have hpow : ((RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜)) ^ k
      = RF.ofPoly ((X ^ m : 𝕜[X]) ^ k) := by
    show _ = algebraMap 𝕜[X] (RatFunc 𝕜) _
    rw [map_pow]
  have hrm : ((X ^ m : 𝕜[X]) ^ k).rootMultiplicity τ = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot, hτ])
  have hev : (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPolyL k m F).eval τ
      = ((σ : ℤ) : 𝕜) ^ k * ∏ i ∈ Finset.Icc (1 : ℕ) k, (F.eval τ + (i : 𝕜) * τ ^ m) := by
    rw [eval_mul, eval_pow, eval_C, gridPolyL, eval_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp
  rw [IsMarkG, gridNum_coordL, hpow, RF.ordAt_div_poly τ hQ hDk, hrm, Nat.cast_zero, sub_zero]
  constructor
  · intro h
    have h1 : 0 < (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPolyL k m F).rootMultiplicity τ := by
      exact_mod_cast h
    have h2 := (rootMultiplicity_pos hQ).1 h1
    rw [IsRoot, hev] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hσk)
  · intro h
    have h2 : (Polynomial.C ((σ : ℤ) : 𝕜) ^ k * gridPolyL k m F).IsRoot τ := by
      rw [IsRoot, hev, h, mul_zero]
    exact_mod_cast (rootMultiplicity_pos hQ).2 h2

end JSP773.TriC9

end
end

/- TriE2 -/
section
noncomputable section

namespace JSP773.TriE

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriC9 JSP773.TriD

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

section Excl

variable [IsAlgClosed 𝕜]

theorem exclusion_onePoleG (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hpos : 0 ≤ (m : ℤ) * I + (n : ℤ) * J)
    (hfreg : ∀ τ : 𝕜, RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackG c S T I J m n) {δ : 𝕜}
    (hmatch : ∀ τ : 𝕜, τ ≠ δ → (IsMarkS S f τ ↔ IsMarkS T g τ))
    (hmark : ∀ τ : 𝕜, IsMarkS S f τ → IsMarkS T g τ → RF.OrdGE τ 0 (JvalG S T c f g))
    (hJne : JvalG S T c f g ≠ 0) : False := by
  obtain ⟨hw1, -, -, -⟩ := certWFG_spec hwf
  have hfne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l _ =>
    sub_intCast_ne_zero_of_ordInf hm hfinf l.1
  have hgne : ∀ l ∈ levVR T, g - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l _ =>
    sub_intCast_ne_zero_of_ordInf hn hginf l.1
  have hwz : ((c.w - 1 : ℕ) : ℤ) = (c.w : ℤ) - 1 := by
    push_cast [Nat.cast_sub hw1]
    ring
  have hef : ∀ τ : 𝕜, RF.OrdGE τ (-1) (ellG S f) := fun τ => ordGE_ellG_neg_one hfne
  have heg : ∀ τ : 𝕜, RF.OrdGE τ (-1) (ellG T g) := fun τ => ordGE_ellG_neg_one hgne

  have hfin : ∀ τ : 𝕜, τ ≠ δ → RF.OrdGE τ 0 (JvalG S T c f g) := by
    intro τ hτ
    by_cases hmk : IsMarkS S f τ
    · exact hmark τ hmk ((hmatch τ hτ).1 hmk)
    · have hmg : ¬ IsMarkS T g τ := fun h2 => hmk ((hmatch τ hτ).2 h2)
      exact ordGE_JvalG_regular c S T (hfreg τ) (hgreg τ)
        (ordGE_ellG_of_not_mark (hfreg τ) hfne hmk)
        (ordGE_ellG_of_not_mark (hgreg τ) hgne hmg)

  have hδ : RF.OrdGE δ (-((c.w - 1 : ℕ) : ℤ)) (JvalG S T c f g) := by
    have hbound : RF.OrdGE δ (1 - (c.w : ℤ)) (JvalG S T c f g) := by
      by_cases hmk : IsMarkS S f δ
      · exact ordGE_JvalG_lone c S T hwf (hfreg δ) (hgreg δ) (hef δ) (heg δ)
          (Or.inl (ordGE_preG_of_mark hS (hfreg δ) hfne hmk))
      · by_cases hmg : IsMarkS T g δ
        · exact ordGE_JvalG_lone c S T hwf (hfreg δ) (hgreg δ) (hef δ) (heg δ)
            (Or.inr (ordGE_preG_of_mark hT (hgreg δ) hgne hmg))
        · exact (ordGE_JvalG_regular c S T (hfreg δ) (hgreg δ)
            (ordGE_ellG_of_not_mark (hfreg δ) hfne hmk)
            (ordGE_ellG_of_not_mark (hgreg δ) hgne hmg)).mono (by omega)
    exact hbound.mono (by omega)

  have hinf : RF.InfGE (((c.w - 1 : ℕ) : ℤ) + 1) (JvalG S T c f g) := by
    refine (infGE_JvalG c S T I J hS hT hwf hm hn hfinf hginf hslack).mono ?_
    omega
  exact hJne (RF.eq_zero_of_orders _ δ (c.w - 1) hfin hδ hinf)

theorem exclusion_twoPoleG (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hpos : 0 < (m : ℤ) * I + (n : ℤ) * J)
    (hfreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hf0 : RF.ordAt 0 f = -(m : ℤ)) (hg0 : RF.ordAt 0 g = -(n : ℤ))
    (hslack : SlackG c S T I J m n)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → (IsMarkS S f τ ↔ IsMarkS T g τ))
    (hmark : ∀ τ : 𝕜, τ ≠ 0 → IsMarkS S f τ → IsMarkS T g τ → RF.OrdGE τ 0 (JvalG S T c f g))
    (hJne : JvalG S T c f g ≠ 0) : False := by
  have hfne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l _ =>
    sub_intCast_ne_zero_of_ordInf hm hfinf l.1
  have hgne : ∀ l ∈ levVR T, g - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l _ =>
    sub_intCast_ne_zero_of_ordInf hn hginf l.1
  have hfin : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 (JvalG S T c f g) := by
    intro τ hτ
    by_cases hmk : IsMarkS S f τ
    · exact hmark τ hτ hmk ((hmatch τ hτ).1 hmk)
    · have hmg : ¬ IsMarkS T g τ := fun h2 => hmk ((hmatch τ hτ).2 h2)
      exact ordGE_JvalG_regular c S T (hfreg τ hτ) (hgreg τ hτ)
        (ordGE_ellG_of_not_mark (hfreg τ hτ) hfne hmk)
        (ordGE_ellG_of_not_mark (hgreg τ hτ) hgne hmg)
  have hzero : RF.OrdGE 0 (-((c.w : ℤ) - ((m : ℤ) * I + (n : ℤ) * J))) (JvalG S T c f g) :=
    (ordGE_JvalG_pole c S T I J hS hT hwf hm hn hf0 hg0 hslack).mono (by omega)
  have hinf : RF.InfGE (((c.w : ℤ) - ((m : ℤ) * I + (n : ℤ) * J)) + 1) (JvalG S T c f g) := by
    refine (infGE_JvalG c S T I J hS hT hwf hm hn hfinf hginf hslack).mono ?_
    omega
  exact hJne (RF.eq_zero_of_orders_two _ ((c.w : ℤ) - ((m : ℤ) * I + (n : ℤ) * J))
    hfin hzero hinf)

end Excl

private lemma prod_list_range {M : Type*} [CommMonoid M] (F : ℕ → M) : ∀ k : ℕ,
    ((List.range k).map F).prod = ∏ i ∈ Finset.range k, F i
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_list_range F k,
      Finset.prod_range_succ]
    simp

lemma denG_triSide (s A : ℕ) (f : RatFunc 𝕜) : denG (triSide s A) f = f * (f ^ 2 - 1) := by
  rw [denG, triSide, levVR]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  push_cast
  ring

lemma isMarkS_triSide (s A : ℕ) (f : RatFunc 𝕜) (τ : 𝕜) :
    IsMarkS (triSide s A) f τ ↔ IsMarkC f τ := by
  rw [IsMarkS, IsMarkC, denG_triSide]

lemma denG_gridSideOf (sB aB k : ℕ) (f : RatFunc 𝕜) :
    denG (gridSideOf sB aB k) f = gridNum k 2 ((k : ℤ) + 1) f := by
  have hmap : (levVR (gridSideOf sB aB k)).map (fun l => f - ((l.1 : Int) : RatFunc 𝕜))
      = (List.range k).map (fun i => f - ((gridV k i : Int) : RatFunc 𝕜)) := by
    rw [levVR, gridSideOf]
    simp [List.map_map, Function.comp]
  have hIcc : (Finset.Icc 1 k) = Finset.Ico 1 (k + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [denG, hmap, prod_list_range, gridNum, hIcc, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  refine (Finset.prod_range_reflect (fun j => f - ((gridV k j : Int) : RatFunc 𝕜)) k).symm.trans ?_
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - (j : ℤ) := by omega
  rw [gridV, h1]
  push_cast
  ring

lemma isMarkS_gridSideOf (sB aB k : ℕ) (f : RatFunc 𝕜) (τ : 𝕜) :
    IsMarkS (gridSideOf sB aB k) f τ ↔ IsMarkG k 2 ((k : ℤ) + 1) f τ := by
  rw [IsMarkS, IsMarkG, denG_gridSideOf]

lemma isMarkS_gridSideF (c : Cert) (k : ℕ) (f : RatFunc 𝕜) (τ : 𝕜) :
    IsMarkS (gridSideF c k) f τ ↔ IsMarkG k 2 ((k : ℤ) + 1) f τ :=
  isMarkS_gridSideOf c.s c.A k f τ

lemma isMarkS_gridSideG (c : Cert) (l : ℕ) (g : RatFunc 𝕜) (τ : 𝕜) :
    IsMarkS (gridSideG c l) g τ ↔ IsMarkG l 2 ((l : ℤ) + 1) g τ :=
  isMarkS_gridSideOf c.t0 c.B l g τ

section Grid

variable [IsAlgClosed 𝕜]

theorem exclusion_onePoleG_grid (c : Cert) (k l : ℕ) (I J : ℤ)
    (hS : sideOK (gridSideF c k) = true) (hT : sideOK (gridSideG c l) = true)
    (hwf : certWFG c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hpos : 0 ≤ (m : ℤ) * I + (n : ℤ) * J)
    (hfreg : ∀ τ : 𝕜, RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackG c (gridSideF c k) (gridSideG c l) I J m n) {δ : 𝕜}
    (hmatch : ∀ τ : 𝕜, τ ≠ δ →
      (IsMarkG k 2 ((k : ℤ) + 1) f τ ↔ IsMarkG l 2 ((l : ℤ) + 1) g τ))
    (hmark : ∀ τ : 𝕜, IsMarkG k 2 ((k : ℤ) + 1) f τ → IsMarkG l 2 ((l : ℤ) + 1) g τ →
      RF.OrdGE τ 0 (JvalG (gridSideF c k) (gridSideG c l) c f g))
    (hJne : JvalG (gridSideF c k) (gridSideG c l) c f g ≠ 0) : False :=
  exclusion_onePoleG c (gridSideF c k) (gridSideG c l) I J hS hT hwf hm hn hpos hfreg hgreg
    hfinf hginf hslack
    (fun τ hτ => by
      rw [isMarkS_gridSideF, isMarkS_gridSideG]
      exact hmatch τ hτ)
    (fun τ h1 h2 => hmark τ ((isMarkS_gridSideF c k f τ).1 h1)
      ((isMarkS_gridSideG c l g τ).1 h2))
    hJne

theorem exclusion_twoPoleG_grid (c : Cert) (k l : ℕ) (I J : ℤ)
    (hS : sideOK (gridSideF c k) = true) (hT : sideOK (gridSideG c l) = true)
    (hwf : certWFG c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hpos : 0 < (m : ℤ) * I + (n : ℤ) * J)
    (hfreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hf0 : RF.ordAt 0 f = -(m : ℤ)) (hg0 : RF.ordAt 0 g = -(n : ℤ))
    (hslack : SlackG c (gridSideF c k) (gridSideG c l) I J m n)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      (IsMarkG k 2 ((k : ℤ) + 1) f τ ↔ IsMarkG l 2 ((l : ℤ) + 1) g τ))
    (hmark : ∀ τ : 𝕜, τ ≠ 0 → IsMarkG k 2 ((k : ℤ) + 1) f τ → IsMarkG l 2 ((l : ℤ) + 1) g τ →
      RF.OrdGE τ 0 (JvalG (gridSideF c k) (gridSideG c l) c f g))
    (hJne : JvalG (gridSideF c k) (gridSideG c l) c f g ≠ 0) : False :=
  exclusion_twoPoleG c (gridSideF c k) (gridSideG c l) I J hS hT hwf hm hn hpos hfreg hgreg
    hfinf hginf hf0 hg0 hslack
    (fun τ hτ => by
      rw [isMarkS_gridSideF, isMarkS_gridSideG]
      exact hmatch τ hτ)
    (fun τ hτ h1 h2 => hmark τ hτ ((isMarkS_gridSideF c k f τ).1 h1)
      ((isMarkS_gridSideG c l g τ).1 h2))
    hJne

end Grid

end JSP773.TriE

end
end

/- TriF0 -/
section
namespace JSP773.TriF

open JSP773.TriC0 JSP773.TriC3 JSP773.TriD

def linForm (r : Int × Int) : List Int := [-r.1, r.2]

def linVal (r : Int × Int) (M N : Int) : Int := r.2 * N - r.1 * M

def mulRoots : List (Int × Int) → List Int → List Int
  | [], A => A
  | r :: rs, A => mulLin (-r.1) r.2 (mulRoots rs A)

def rootsVal : List (Int × Int) → Int → Int → Int
  | [], _, _ => 1
  | r :: rs, M, N => linVal r M N * rootsVal rs M N

def linOutside (ln ld hn hd : Int) (r : Int × Int) : Bool :=
  sameSign (bern hd ld hn ln (linForm r))

def modPairOK (p : Int) (Q : List Int) (a b : Int) : Bool :=
  ((a == 0) && (b == 0)) || !(ph Q a b % p == 0)

def modRowOK (p : Int) (Q : List Int) (a : Int) : Bool :=
  (List.range p.toNat).all (fun j => modPairOK p Q a (j : Int))

def modPairsOK (p : Int) (Q : List Int) : Bool :=
  (List.range p.toNat).all (fun i => modRowOK p Q (i : Int))

def norootRatOK (ln ld hn hd : Int) (cont : Int) (roots : List (Int × Int)) (Qc : List Int)
    (p : Int) (P : List Int) : Bool :=
  intervalOK ln ld hn hd && decide (cont ≠ 0) && decide (1 < p) &&
    roots.all (linOutside ln ld hn hd) &&
    decide (P = (mulRoots roots Qc).map (fun z => cont * z)) &&
    modPairsOK p Qc

def norootRatOKG (c : Cert) (S T : SideG) (ln ld hn hd I J : Int)
    (cont : Int) (roots : List (Int × Int)) (Qc : List Int) (p : Int) : Bool :=
  norootRatOK ln ld hn hd cont roots Qc p (classPolyG c S T I J)

theorem all_linOutside_append (ln ld hn hd : Int) (a b : List (Int × Int)) :
    (a ++ b).all (linOutside ln ld hn hd)
      = (a.all (linOutside ln ld hn hd) && b.all (linOutside ln ld hn hd)) :=
  List.all_append

theorem modRows_append (p : Int) (Q : List Int) (a b : List Nat) :
    (a ++ b).all (fun i => modRowOK p Q (i : Int))
      = ((a.all (fun i => modRowOK p Q (i : Int))) && b.all (fun i => modRowOK p Q (i : Int))) :=
  List.all_append

theorem modPairs_append (p : Int) (Q : List Int) (a : Int) (u v : List Nat) :
    (u ++ v).all (fun j => modPairOK p Q a (j : Int))
      = ((u.all (fun j => modPairOK p Q a (j : Int))) && v.all (fun j => modPairOK p Q a (j : Int))) :=
  List.all_append

end JSP773.TriF
end

/- TriF1 -/
section
namespace JSP773.TriF

open JSP773.TriC0 JSP773.TriC3 JSP773.TriD

theorem ph_ne_zero_of_sameSign {ln ld hn hd : ℤ} (hint : intervalOK ln ld hn hd = true)
    {P : List ℤ} (hsign : sameSign (bern hd ld hn ln P) = true)
    {m n : ℤ} (hm : 0 < m) (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    ph P m n ≠ 0 := by
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  obtain ⟨hU, hV⟩ := uv_nonneg hlo hhi
  have hUV := uv_pos hΔ hm hlo hhi
  rw [sameSign, Bool.and_eq_true, Bool.or_eq_true] at hsign
  obtain ⟨hne, hsg⟩ := hsign
  have hne' : bern hd ld hn ln P ≠ [] := by
    intro hcon
    rw [hcon] at hne
    simp at hne
  have hmain : ph (bern hd ld hn ln P) (ld * n - ln * m) (hn * m - hd * n) ≠ 0 := by
    rcases hsg with hsg | hsg
    · have := ph_lt_zero_of_allNeg hU hV hUV _ hne'
        (by
          intro a ha
          rw [allNeg, List.all_eq_true] at hsg
          simpa using hsg a ha)
      omega
    · have := ph_pos_of_allPos hU hV hUV _ hne'
        (by
          intro a ha
          rw [allPos, List.all_eq_true] at hsg
          simpa using hsg a ha)
      omega
  rw [ph_bern_eq] at hmain
  intro hcon
  rw [hcon, mul_zero] at hmain
  exact hmain rfl

theorem ph_linForm (r : ℤ × ℤ) (M N : ℤ) : ph (linForm r) M N = linVal r M N := by
  rw [linForm, ph_cons, ph_cons, ph_nil, linVal]
  simp only [List.length_cons, List.length_nil, pow_zero]
  ring

theorem ph_mulRoots : ∀ (roots : List (ℤ × ℤ)) (A : List ℤ) (M N : ℤ),
    ph (mulRoots roots A) M N = rootsVal roots M N * ph A M N
  | [], A, M, N => by rw [mulRoots, rootsVal, one_mul]
  | r :: rs, A, M, N => by
    rw [mulRoots, ph_mulLin, ph_mulRoots rs A M N, rootsVal, linVal]
    ring

theorem linVal_ne_zero {ln ld hn hd : ℤ} (hint : intervalOK ln ld hn hd = true) {r : ℤ × ℤ}
    (hr : linOutside ln ld hn hd r = true) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    linVal r m n ≠ 0 := by
  rw [← ph_linForm]
  rw [linOutside] at hr
  exact ph_ne_zero_of_sameSign hint hr hm hlo hhi

theorem rootsVal_ne_zero {ln ld hn hd : ℤ} (hint : intervalOK ln ld hn hd = true) {m n : ℤ}
    (hm : 0 < m) (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    ∀ roots : List (ℤ × ℤ), roots.all (linOutside ln ld hn hd) = true →
      rootsVal roots m n ≠ 0
  | [], _ => by rw [rootsVal]; exact one_ne_zero
  | r :: rs, hall => by
    rw [List.all_cons, Bool.and_eq_true] at hall
    rw [rootsVal]
    exact mul_ne_zero (linVal_ne_zero hint hall.1 hm hlo hhi)
      (rootsVal_ne_zero hint hm hlo hhi rs hall.2)

theorem ph_modEq (p : ℤ) : ∀ (Q : List ℤ) {m m' n n' : ℤ}, m ≡ m' [ZMOD p] → n ≡ n' [ZMOD p] →
    ph Q m n ≡ ph Q m' n' [ZMOD p]
  | [], _, _, _, _, _, _ => by rw [ph_nil, ph_nil]
  | q :: R, m, m', n, n', hm, hn => by
    rw [ph_cons, ph_cons]
    exact Int.ModEq.add (Int.ModEq.mul_left q (Int.ModEq.pow R.length hm))
      (Int.ModEq.mul hn (ph_modEq p R hm hn))

theorem ph_ne_zero_of_modPairsOK_coprime {p : ℤ} {Q : List ℤ} (hp : 1 < p)
    (h : modPairsOK p Q = true) {m n : ℤ} (hcop : Int.gcd m n = 1) :
    ph Q m n ≠ 0 := by
  intro hzero
  have hp0 : (0 : ℤ) < p := by omega
  have ha0 : 0 ≤ m % p := Int.emod_nonneg _ (by omega)
  have hb0 : 0 ≤ n % p := Int.emod_nonneg _ (by omega)
  have hap : m % p < p := Int.emod_lt_of_pos _ hp0
  have hbp : n % p < p := Int.emod_lt_of_pos _ hp0
  rw [modPairsOK, List.all_eq_true] at h
  have hrow : modRowOK p Q (m % p) = true := by
    have := h (m % p).toNat (List.mem_range.mpr (by omega))
    simpa [Int.toNat_of_nonneg ha0] using this
  rw [modRowOK, List.all_eq_true] at hrow
  have hpair : modPairOK p Q (m % p) (n % p) = true := by
    have := hrow (n % p).toNat (List.mem_range.mpr (by omega))
    simpa [Int.toNat_of_nonneg hb0] using this
  rw [modPairOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hpair
  rcases hpair with ⟨h1, h2⟩ | h2
  ·
    have hdm : p ∣ m := Int.dvd_of_emod_eq_zero h1
    have hdn : p ∣ n := Int.dvd_of_emod_eq_zero h2
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
    have hd1 : p ∣ (1 : ℤ) := by
      rw [← huv]
      exact dvd_add (Dvd.dvd.mul_left hdm u) (Dvd.dvd.mul_left hdn v)
    have := Int.le_of_dvd one_pos hd1
    omega
  ·
    refine h2 ?_
    have hcong : ph Q (m % p) (n % p) ≡ ph Q m n [ZMOD p] :=
      ph_modEq p Q (Int.emod_emod m p) (Int.emod_emod n p)
    rw [hzero] at hcong
    exact Int.emod_eq_zero_of_dvd (Int.modEq_zero_iff_dvd.mp hcong)

theorem ph_ne_zero_of_modPairsOK {p : ℤ} {Q : List ℤ} (hp : 1 < p) (h : modPairsOK p Q = true)
    {m n : ℤ} (hm : m ≠ 0) : ph Q m n ≠ 0 := by
  have hg : 0 < Int.gcd m n := Int.gcd_pos_of_ne_zero_left n hm
  obtain ⟨m', n', hcop, hme, hne⟩ := Int.exists_gcd_one hg
  set d : ℕ := Int.gcd m n with hdeq
  clear_value d
  have hd0 : ((d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  intro hzero
  rw [hme, hne, mul_comm m' ((d : ℕ) : ℤ), mul_comm n' ((d : ℕ) : ℤ), ph_smul] at hzero
  rcases mul_eq_zero.mp hzero with h' | h'
  · exact pow_ne_zero _ hd0 h'
  · exact ph_ne_zero_of_modPairsOK_coprime hp h hcop h'

theorem ph_ne_zero_of_norootRatOK {ln ld hn hd cont p : ℤ} {roots : List (ℤ × ℤ)} {Qc P : List ℤ}
    (h : norootRatOK ln ld hn hd cont roots Qc p P = true) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    ph P m n ≠ 0 := by
  rw [norootRatOK] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hint, hc0⟩, hp⟩, hroots⟩, heq⟩, hmod⟩ := h
  rw [heq, ph_map_mul, ph_mulRoots]
  exact mul_ne_zero hc0
    (mul_ne_zero (rootsVal_ne_zero hint hm hlo hhi roots hroots)
      (ph_ne_zero_of_modPairsOK hp hmod hm.ne'))

theorem classPolyG_ne_zero_of_norootRatOKG {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    {cont p : ℤ} {roots : List (ℤ × ℤ)} {Qc : List ℤ}
    (h : norootRatOKG c S T ln ld hn hd I J cont roots Qc p = true) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    ph (classPolyG c S T I J) m n ≠ 0 :=
  ph_ne_zero_of_norootRatOK h hm hlo hhi

theorem norootRatOKG_of_classPolyG_eq {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    {cont p : ℤ} {roots : List (ℤ × ℤ)} {Qc P : List ℤ} (hP : classPolyG c S T I J = P)
    (h : norootRatOK ln ld hn hd cont roots Qc p P = true) :
    norootRatOKG c S T ln ld hn hd I J cont roots Qc p = true := by
  rw [norootRatOKG, hP]
  exact h

end JSP773.TriF
end

/- TriD4 -/
section
noncomputable section

namespace JSP773.TriD

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma length_le_natSum : ∀ (l : List ℕ), (∀ i ∈ l, 1 ≤ i) → l.length ≤ natSum l
  | [], _ => by simp [natSum]
  | i :: l, h => by
    have h1 : 1 ≤ i := h i (by simp)
    have := length_le_natSum l fun x hx => h x (by simp [hx])
    rw [List.length_cons, natSum]
    omega

lemma sum_map_mul_rightG {α : Type*} (φ : α → RatFunc 𝕜) (J : RatFunc 𝕜) : ∀ l : List α,
    (l.map φ).sum * J = (l.map (fun x => φ x * J)).sum
  | [] => by simp
  | r :: l => by
    rw [List.map_cons, List.sum_cons, add_mul, sum_map_mul_rightG φ J l, List.map_cons,
      List.sum_cons]

def monoLeadG (S T : SideG) (M N : 𝕜) (mm : Mono) : 𝕜 :=
  (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜)
    * (mm.c.map (jetCoG ((S.cLead : ℤ) : 𝕜) ((S.dA : ℕ) : 𝕜) M)).prod
    * (mm.d.map (jetCoG ((T.cLead : ℤ) : 𝕜) ((T.dA : ℕ) : 𝕜) N)).prod

def jetLeadG (S T : SideG) (M N : 𝕜) (jt : Jet) : 𝕜 := (jt.ms.map (monoLeadG S T M N)).sum

private lemma prod_jetCoG (cL AA x : 𝕜) : ∀ l : List ℕ,
    (l.map (jetCoG cL AA x)).prod * ((facProd l : ℕ) : 𝕜)
      = (-(cL * AA⁻¹)) ^ l.length * ffProd (-(AA * x)) l
  | [] => by simp [ffProd, facProd]
  | i :: l => by
    have hfac : (((i - 1).factorial : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [List.map_cons, List.prod_cons, facProd, facN_eq, ffProd_cons, List.length_cons, jetCoG,
      Nat.cast_mul, pow_succ]
    calc -(cL * AA⁻¹ * ffR (-(AA * x)) i) * (((i - 1).factorial : ℕ) : 𝕜)⁻¹
            * (l.map (jetCoG cL AA x)).prod
            * ((((i - 1).factorial : ℕ) : 𝕜) * ((facProd l : ℕ) : 𝕜))
        = (((i - 1).factorial : ℕ) : 𝕜)⁻¹ * (((i - 1).factorial : ℕ) : 𝕜)
            * (-(cL * AA⁻¹) * ffR (-(AA * x)) i)
            * ((l.map (jetCoG cL AA x)).prod * ((facProd l : ℕ) : 𝕜)) := by ring
      _ = (-(cL * AA⁻¹) * ffR (-(AA * x)) i)
            * ((-(cL * AA⁻¹)) ^ l.length * ffProd (-(AA * x)) l) := by
              rw [inv_mul_cancel₀ hfac, one_mul, prod_jetCoG cL AA x l]
      _ = _ := by ring

lemma jetMonoG_leadInf {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {w o u v fw : ℕ} {mm : Mono} (hwf : monoWF w o u v fw mm = true) :
    LeadInf (-((S.dA : ℤ) * (m : ℤ)) * (u : ℤ) - (T.dA : ℤ) * (n : ℤ) * (v : ℤ) - (w : ℤ))
      (monoLeadG S T (m : 𝕜) (n : 𝕜) mm * ((lam ^ S.dA)⁻¹) ^ u * ((mu ^ T.dA)⁻¹) ^ v)
      (jetMonoG S T f g mm) := by
  obtain ⟨hcu, hdv, hwt, -⟩ := monoWF_spec hwf
  obtain ⟨hc1, hd1⟩ := monoWF_labels hwf
  have hcf : LeadInf ((mm.c.map (fun (i : ℕ) => -((S.dA : ℤ) * (m : ℤ)) - (i : ℤ))).sum)
      ((mm.c.map (fun (i : ℕ) =>
        jetCoG ((S.cLead : ℤ) : 𝕜) ((S.dA : ℕ) : 𝕜) (m : 𝕜) i * (lam ^ S.dA)⁻¹)).prod)
      ((mm.c.map (jetG S f)).prod) :=
    leadInf_listProd _ _ _ mm.c fun i hi => jetG_leadInf hS hm (hc1 i hi) hlam hf
  have hdg : LeadInf ((mm.d.map (fun (i : ℕ) => -((T.dA : ℤ) * (n : ℤ)) - (i : ℤ))).sum)
      ((mm.d.map (fun (i : ℕ) =>
        jetCoG ((T.cLead : ℤ) : 𝕜) ((T.dA : ℕ) : 𝕜) (n : 𝕜) i * (mu ^ T.dA)⁻¹)).prod)
      ((mm.d.map (jetG T g)).prod) :=
    leadInf_listProd _ _ _ mm.d fun i hi => jetG_leadInf hT hn (hd1 i hi) hmu hg
  rw [sum_map_const_sub, hcu] at hcf
  rw [sum_map_const_sub, hdv] at hdg
  rw [prod_map_mul_const, hcu] at hcf
  rw [prod_map_mul_const, hdv] at hdg
  have hz := leadInf_intCast (𝕜 := 𝕜) ((mm.zp : ℤ) - mm.zn)
  have hall := (hz.mul hcf).mul hdg
  have hws : ((mm.c.sum : ℕ) : ℤ) + ((mm.d.sum : ℕ) : ℤ) = (w : ℤ) := by
    have h2 : mm.c.sum + mm.d.sum = w := by
      rw [← natSum_eq, ← natSum_eq]; exact hwt
    exact_mod_cast h2
  have hdeg : (0 : ℤ) + (-((S.dA : ℤ) * (m : ℤ)) * (u : ℤ) - ((mm.c.sum : ℕ) : ℤ))
      + (-((T.dA : ℤ) * (n : ℤ)) * (v : ℤ) - ((mm.d.sum : ℕ) : ℤ))
      = -((S.dA : ℤ) * (m : ℤ)) * (u : ℤ) - (T.dA : ℤ) * (n : ℤ) * (v : ℤ) - (w : ℤ) := by
    linarith
  rw [jetMonoG, monoLeadG, ← hdeg,
    show (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜)
          * (mm.c.map (jetCoG ((S.cLead : ℤ) : 𝕜) ((S.dA : ℕ) : 𝕜) (m : 𝕜))).prod
          * (mm.d.map (jetCoG ((T.cLead : ℤ) : 𝕜) ((T.dA : ℕ) : 𝕜) (n : 𝕜))).prod
          * ((lam ^ S.dA)⁻¹) ^ u * ((mu ^ T.dA)⁻¹) ^ v
        = (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜)
          * ((mm.c.map (jetCoG ((S.cLead : ℤ) : 𝕜) ((S.dA : ℕ) : 𝕜) (m : 𝕜))).prod
              * ((lam ^ S.dA)⁻¹) ^ u)
          * ((mm.d.map (jetCoG ((T.cLead : ℤ) : 𝕜) ((T.dA : ℕ) : 𝕜) (n : 𝕜))).prod
              * ((mu ^ T.dA)⁻¹) ^ v) from by ring]
  exact hall

private lemma jetSumG_aux {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {w o u v fw : ℕ} : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF w o u v fw mm = true) →
      LeadInf (-((S.dA : ℤ) * (m : ℤ)) * (u : ℤ) - (T.dA : ℤ) * (n : ℤ) * (v : ℤ) - (w : ℤ))
        ((ms.map (monoLeadG S T (m : 𝕜) (n : 𝕜))).sum * ((lam ^ S.dA)⁻¹) ^ u
          * ((mu ^ T.dA)⁻¹) ^ v)
        ((ms.map (jetMonoG S T f g)).sum)
  | [], _ => by
      simp only [List.map_nil, List.sum_nil, zero_mul]
      exact leadInf_zero _
  | mm :: ms, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := jetMonoG_leadInf hS hT hm hn hlam hmu hf hg (h mm (by simp))
    have h2 := jetSumG_aux hS hT hm hn hlam hmu hf hg ms fun x hx => h x (by simp [hx])
    have := h1.add h2
    convert this using 2
    ring

lemma jetSumG_leadInf {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {w o fw : ℕ} {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF w o jt.u jt.v fw mm = true) :
    LeadInf (-((S.dA : ℤ) * (m : ℤ)) * (jt.u : ℤ) - (T.dA : ℤ) * (n : ℤ) * (jt.v : ℤ) - (w : ℤ))
      (jetLeadG S T (m : 𝕜) (n : 𝕜) jt * ((lam ^ S.dA)⁻¹) ^ jt.u * ((mu ^ T.dA)⁻¹) ^ jt.v)
      (jetSumG S T f g jt) := by
  rw [jetSumG, jetLeadG]
  exact jetSumG_aux hS hT hm hn hlam hmu hf hg jt.ms hwf

private lemma monoLeadG_eq {S T : SideG} {w o u v : ℕ} {mm : Mono}
    (hwf : monoWF w o u v (facN w) mm = true) (M N : 𝕜) :
    monoLeadG S T M N mm * (w.factorial : 𝕜)
      = ((kappa (facN w) mm : ℤ) : 𝕜)
        * ((-(((S.cLead : ℤ) : 𝕜) * ((S.dA : ℕ) : 𝕜)⁻¹)) ^ u
            * (-(((T.cLead : ℤ) : 𝕜) * ((T.dA : ℕ) : 𝕜)⁻¹)) ^ v)
        * (ffProd (-(((S.dA : ℕ) : 𝕜) * M)) mm.c * ffProd (-(((T.dA : ℕ) : 𝕜) * N)) mm.d) := by
  obtain ⟨hcu, hdv, hwt, hdvd⟩ := monoWF_spec hwf
  have hk : ((kappa (facN w) mm : ℤ) : 𝕜)
      = (((mm.zp : ℤ) - (mm.zn : ℤ) : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜) := by
    rw [kappa, Int.cast_mul, Int.cast_natCast]
  have hdiv : ((facProd mm.c : ℕ) : 𝕜) * ((facProd mm.d : ℕ) : 𝕜)
      * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜) = (w.factorial : 𝕜) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← facProd_append, hdvd, facN_eq]
  rw [monoLeadG, hk, ← hdiv, ← hcu, ← hdv]
  calc (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜)
          * (mm.c.map (jetCoG ((S.cLead : ℤ) : 𝕜) ((S.dA : ℕ) : 𝕜) M)).prod
          * (mm.d.map (jetCoG ((T.cLead : ℤ) : 𝕜) ((T.dA : ℕ) : 𝕜) N)).prod
          * (((facProd mm.c : ℕ) : 𝕜) * ((facProd mm.d : ℕ) : 𝕜)
            * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜))
      = (((mm.zp : ℤ) - mm.zn : ℤ) : 𝕜) * ((facN w / facProd (mm.c ++ mm.d) : ℕ) : 𝕜)
          * (((mm.c.map (jetCoG ((S.cLead : ℤ) : 𝕜) ((S.dA : ℕ) : 𝕜) M)).prod
              * ((facProd mm.c : ℕ) : 𝕜))
            * ((mm.d.map (jetCoG ((T.cLead : ℤ) : 𝕜) ((T.dA : ℕ) : 𝕜) N)).prod
              * ((facProd mm.d : ℕ) : 𝕜))) := by ring
    _ = _ := by
          rw [prod_jetCoG, prod_jetCoG]
          ring

lemma jetLeadG_eq {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {c : Cert} {jt : Jet}
    (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) (C : ℤ) {m n : ℕ} :
    ((C : ℤ) : 𝕜) * jetLeadG S T (m : 𝕜) (n : 𝕜) jt * (c.w.factorial : 𝕜)
      = ((monoSpecG (facN c.w) S T jt.u jt.v C (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) := by
  obtain ⟨hA1, -, -, -, -, -, -⟩ := sideOK_spec hS
  obtain ⟨hB1, -, -, -, -, -, -⟩ := sideOK_spec hT
  have hA0 : ((S.dA : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hB0 : ((T.dA : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set KA : 𝕜 := -(((S.cLead : ℤ) : 𝕜) * ((S.dA : ℕ) : 𝕜)⁻¹) with hKA
  set KB : 𝕜 := -(((T.cLead : ℤ) : 𝕜) * ((T.dA : ℕ) : 𝕜)⁻¹) with hKB

  have hL : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (ms.map (monoLeadG S T (m : 𝕜) (n : 𝕜))).sum * (c.w.factorial : 𝕜)
        = KA ^ jt.u * KB ^ jt.v
          * (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
              * (ffProd (-(((S.dA : ℕ) : 𝕜) * (m : 𝕜))) mm.c
                * ffProd (-(((T.dA : ℕ) : 𝕜) * (n : 𝕜))) mm.d))).sum := by
    intro ms
    induction ms with
    | nil => intro _; simp
    | cons mm ms ih =>
      intro h
      rw [List.map_cons, List.sum_cons, add_mul, ih (fun x hx => h x (by simp [hx])),
        monoLeadG_eq (S := S) (T := T) (h mm (by simp)), List.map_cons, List.sum_cons]
      rw [← hKA, ← hKB]
      ring

  have hR : ∀ (ms : List Mono), (∀ mm ∈ ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      ((C : ℤ) : 𝕜) * (KA ^ jt.u * KB ^ jt.v)
          * (ms.map (fun mm => ((kappa (facN c.w) mm : ℤ) : 𝕜)
              * ((-(((S.dA : ℕ) : 𝕜) * (m : 𝕜))) ^ natSum mm.c
                * (-(((T.dA : ℕ) : 𝕜) * (n : 𝕜))) ^ natSum mm.d))).sum
        = ((monoSpecG (facN c.w) S T jt.u jt.v C (m : ℤ) (n : ℤ) ms : ℤ) : 𝕜) := by
    intro ms
    induction ms with
    | nil => intro _; simp [monoSpecG]
    | cons mm ms ih =>
      intro h
      obtain ⟨hcu, hdv, -, -⟩ := monoWF_spec (h mm (by simp))
      obtain ⟨hc1, hd1⟩ := monoWF_labels (h mm (by simp))
      have hcge : jt.u ≤ natSum mm.c := by
        have := length_le_natSum mm.c fun i hi => hc1 i hi
        omega
      have hdge : jt.v ≤ natSum mm.d := by
        have := length_le_natSum mm.d fun i hi => hd1 i hi
        omega
      have hsplitA : (-(((S.dA : ℕ) : 𝕜) * (m : 𝕜))) ^ natSum mm.c
          = (-((S.dA : ℕ) : 𝕜)) ^ (natSum mm.c - jt.u) * (-((S.dA : ℕ) : 𝕜)) ^ jt.u
            * (m : 𝕜) ^ natSum mm.c := by
        rw [← pow_add, Nat.sub_add_cancel hcge]
        rw [show (-(((S.dA : ℕ) : 𝕜) * (m : 𝕜))) = (-((S.dA : ℕ) : 𝕜)) * (m : 𝕜) from by ring,
          mul_pow]
      have hsplitB : (-(((T.dA : ℕ) : 𝕜) * (n : 𝕜))) ^ natSum mm.d
          = (-((T.dA : ℕ) : 𝕜)) ^ (natSum mm.d - jt.v) * (-((T.dA : ℕ) : 𝕜)) ^ jt.v
            * (n : 𝕜) ^ natSum mm.d := by
        rw [← pow_add, Nat.sub_add_cancel hdge]
        rw [show (-(((T.dA : ℕ) : 𝕜) * (n : 𝕜))) = (-((T.dA : ℕ) : 𝕜)) * (n : 𝕜) from by ring,
          mul_pow]
      have hKAp : KA ^ jt.u * (-((S.dA : ℕ) : 𝕜)) ^ jt.u = ((S.cLead : ℤ) : 𝕜) ^ jt.u := by
        rw [← mul_pow, hKA]
        congr 1
        field_simp
      have hKBp : KB ^ jt.v * (-((T.dA : ℕ) : 𝕜)) ^ jt.v = ((T.cLead : ℤ) : 𝕜) ^ jt.v := by
        rw [← mul_pow, hKB]
        congr 1
        field_simp
      have hmc : ((monoCoefG (facN c.w) S T jt.u jt.v C mm : ℤ) : 𝕜)
          = ((C : ℤ) : 𝕜) * ((kappa (facN c.w) mm : ℤ) : 𝕜)
            * ((S.cLead : ℤ) : 𝕜) ^ jt.u * ((T.cLead : ℤ) : 𝕜) ^ jt.v
            * (-((S.dA : ℕ) : 𝕜)) ^ (natSum mm.c - jt.u)
            * (-((T.dA : ℕ) : 𝕜)) ^ (natSum mm.d - jt.v) := by
        rw [monoCoefG, kappa]
        push_cast
        ring
      rw [List.map_cons, List.sum_cons, monoSpecG, mul_add,
        ih (fun x hx => h x (by simp [hx])), Int.cast_add]
      congr 1
      push_cast [hmc, hsplitA, hsplitB]
      rw [show (((C : ℤ) : 𝕜) * (KA ^ jt.u * KB ^ jt.v))
            * (((kappa (facN c.w) mm : ℤ) : 𝕜)
              * ((-((S.dA : ℕ) : 𝕜)) ^ (natSum mm.c - jt.u) * (-((S.dA : ℕ) : 𝕜)) ^ jt.u
                  * (m : 𝕜) ^ natSum mm.c
                * ((-((T.dA : ℕ) : 𝕜)) ^ (natSum mm.d - jt.v) * (-((T.dA : ℕ) : 𝕜)) ^ jt.v
                  * (n : 𝕜) ^ natSum mm.d)))
          = (KA ^ jt.u * (-((S.dA : ℕ) : 𝕜)) ^ jt.u) * (KB ^ jt.v * (-((T.dA : ℕ) : 𝕜)) ^ jt.v)
            * (((C : ℤ) : 𝕜) * ((kappa (facN c.w) mm : ℤ) : 𝕜)
              * (-((S.dA : ℕ) : 𝕜)) ^ (natSum mm.c - jt.u)
              * (-((T.dA : ℕ) : 𝕜)) ^ (natSum mm.d - jt.v)
              * ((n : 𝕜) ^ natSum mm.d * (m : 𝕜) ^ natSum mm.c)) from by ring,
        hKAp, hKBp]
      ring
  have hfinal := hR jt.ms hwf
  rw [← descJet_sound (R := 𝕜) hdesc (-(((S.dA : ℕ) : 𝕜) * (m : 𝕜)))
    (-(((T.dA : ℕ) : 𝕜) * (n : 𝕜)))] at hfinal
  rw [jetLeadG, ← hfinal]
  linear_combination ((C : ℤ) : 𝕜) * hL jt.ms hwf

def GroupOKG (S T : SideG) (I J : ℤ) (m n : ℕ) (jt : Jet) (rs : List Row) : Prop :=
  ∀ r ∈ rs,
    ((m : ℤ) * I + (n : ℤ) * J
        ≤ (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b)
      ∧ ((m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b = (m : ℤ) * I + (n : ℤ) * J →
          sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J)

def RowsOKG (c : Cert) (S T : SideG) (I J : ℤ) (m n : ℕ) : Prop :=
  ∀ k : ℕ, GroupOKG S T I J m n (c.jets.getD k ⟨0, 0, []⟩) (c.rows.getD k [])

theorem slackG_of_rowsOKG {c : Cert} {S T : SideG} {I J : ℤ} {m n : ℕ}
    (h : RowsOKG c S T I J m n) : SlackG c S T I J m n := fun k r hr => (h k r hr).1

theorem rowsOKG_of_slackOKG {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    (hwf : certWFG c = true) (h : slackOKG c S T ln ld hn hd I J = true) {m n : ℕ} (hm : 1 ≤ m)
    (hlo : ln * (m : ℤ) < ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hn * (m : ℤ)) :
    RowsOKG c S T I J m n := by
  obtain ⟨-, -, hlen, -⟩ := certWFG_spec hwf
  intro k r hr
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  refine ⟨slack_soundG h (mem_rowClassesG S T hlen k hr) hm0 hlo.le hhi.le, fun heq => ?_⟩
  exact slack_eqG h (mem_rowClassesG S T hlen k hr) hm0 hlo hhi heq

def rowsLeadG (S T : SideG) (I J : ℤ) (M N lam mu : 𝕜) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      (if sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J then
        (((r.cp : ℤ) - r.cn : ℤ) : 𝕜) * lam ^ (S.str * r.a) * mu ^ (T.str * r.b)
          * (jetLeadG S T M N jt * ((lam ^ S.dA)⁻¹) ^ jt.u * ((mu ^ T.dA)⁻¹) ^ jt.v)
      else 0) + rowsLeadG S T I J M N lam mu jt rs

def classLeadG (S T : SideG) (I J : ℤ) (M N lam mu : 𝕜) : List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss =>
      rowsLeadG S T I J M N lam mu jt rs + classLeadG S T I J M N lam mu js rss

def preDegG (S T : SideG) (m n : ℕ) : ℤ := (m : ℤ) * S.pre + (n : ℤ) * T.pre

private lemma rowsLeadG_aux {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) :
    ∀ (rs : List Row), GroupOKG S T I J m n jt rs →
      LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
        (rowsLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu jt rs)
        ((rs.map (fun r => (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜)
          * f ^ (S.str * r.a) * g ^ (T.str * r.b) * jetSumG S T f g jt)).sum)
  | [], _ => by
      rw [rowsLeadG]
      simpa using
        leadInf_zero (𝕜 := 𝕜) (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
  | r :: rs, hG => by
    simp only [List.map_cons, List.sum_cons]
    rw [rowsLeadG]
    have hrest := rowsLeadG_aux hS hT hm hn hlam hmu hf hg hwf rs fun x hx => hG x (by simp [hx])
    have hjs := jetSumG_leadInf hS hT hm hn hlam hmu hf hg hwf
    have hfa : LeadInf ((S.str : ℤ) * (r.a : ℤ) * (m : ℤ)) (lam ^ (S.str * r.a))
        (f ^ (S.str * r.a)) := by
      have := hf.pow (S.str * r.a)
      rwa [show (((S.str * r.a : ℕ)) : ℤ) * (m : ℤ) = (S.str : ℤ) * (r.a : ℤ) * (m : ℤ) from by
        push_cast; ring] at this
    have hgb : LeadInf ((T.str : ℤ) * (r.b : ℤ) * (n : ℤ)) (mu ^ (T.str * r.b))
        (g ^ (T.str * r.b)) := by
      have := hg.pow (T.str * r.b)
      rwa [show (((T.str * r.b : ℕ)) : ℤ) * (n : ℤ) = (T.str : ℤ) * (r.b : ℤ) * (n : ℤ) from by
        push_cast; ring] at this
    have hterm := ((leadInf_intCast (𝕜 := 𝕜) ((r.cp : ℤ) - r.cn)).mul hfa).mul hgb |>.mul hjs
    have hDr : (0 + (S.str : ℤ) * (r.a : ℤ) * (m : ℤ) + (T.str : ℤ) * (r.b : ℤ) * (n : ℤ))
          + (-((S.dA : ℤ) * (m : ℤ)) * (jt.u : ℤ) - (T.dA : ℤ) * (n : ℤ) * (jt.v : ℤ)
            - (c.w : ℤ))
        = (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
          - (((m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b)
            - ((m : ℤ) * I + (n : ℤ) * J)) := by
      rw [sideI, sideI, preDegG]
      ring
    rw [hDr] at hterm
    obtain ⟨hslk, hmain⟩ := hG r (by simp)
    by_cases hc : sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J
    · have heq : (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b
          = (m : ℤ) * I + (n : ℤ) * J := by rw [hc.1, hc.2]
      rw [heq, sub_self, sub_zero] at hterm
      rw [if_pos hc]
      exact hterm.add hrest
    · have hlt : (m : ℤ) * I + (n : ℤ) * J
          < (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b := by
        rcases lt_or_eq_of_le hslk with h | h
        · exact h
        · exact absurd (hmain h.symm) hc
      rw [if_neg hc, zero_add]
      refine hrest.lower_add (hterm.lower ?_)
      linarith

private lemma classLeadG_aux {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g) :
    ∀ (js : List Jet) (rss : List (List Row)), rss.length = js.length →
      (∀ jt ∈ js, ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (∀ k : ℕ, GroupOKG S T I J m n (js.getD k ⟨0, 0, []⟩) (rss.getD k [])) →
      LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
        (classLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu js rss)
        (∑ k ∈ Finset.range js.length,
          rowSumG S T f g (rss.getD k []) * jetSumG S T f g (js.getD k ⟨0, 0, []⟩))
  | [], rss, _, _, _ => by
      rw [show classLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl]
      simpa using
        leadInf_zero (𝕜 := 𝕜) (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
  | jt :: js, [], hlen, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, hwf, hG => by
    have hlen' : rss.length = js.length := by simpa using hlen
    rw [List.length_cons, Finset.sum_range_succ']
    have hrec := classLeadG_aux hS hT hm hn hlam hmu hf hg js rss hlen'
      (fun x hx => hwf x (by simp [hx])) (fun k => by simpa using hG (k + 1))
    have hhead : LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
        (rowsLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu jt rs)
        (rowSumG S T f g rs * jetSumG S T f g jt) := by
      rw [rowSumG, sum_map_mul_rightG]
      exact rowsLeadG_aux hS hT hm hn hlam hmu hf hg (hwf jt (by simp)) rs (by simpa using hG 0)
    rw [classLeadG, add_comm (rowsLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu jt rs)]
    simpa using hrec.add hhead

private lemma preG_leadInf_aux {f : RatFunc 𝕜} {m : ℕ} {lam : 𝕜} (hm : 1 ≤ m)
    (hf : LeadInf (m : ℤ) lam f) : ∀ l : List (Int × Int × Nat),
      LeadInf ((natSum (l.map (fun x => x.2.2)) : ℤ) * (m : ℤ))
        (lam ^ natSum (l.map (fun x => x.2.2)))
        ((l.map (fun x => (f - ((x.1 : Int) : RatFunc 𝕜)) ^ x.2.2)).prod)
  | [] => by
      simp only [List.map_nil, List.prod_nil, natSum, Nat.cast_zero, zero_mul, pow_zero]
      simpa using leadInf_C (𝕜 := 𝕜) 1
  | x :: l => by
    simp only [List.map_cons, List.prod_cons, natSum]
    have h1 : LeadInf (((x.2.2 : ℕ) : ℤ) * (m : ℤ)) (lam ^ x.2.2)
        ((f - ((x.1 : Int) : RatFunc 𝕜)) ^ x.2.2) :=
      (leadInf_sub_intCast hm hf x.1).pow x.2.2
    have h2 := h1.mul (preG_leadInf_aux hm hf l)
    rwa [show ((x.2.2 : ℕ) : ℤ) * (m : ℤ)
            + ((natSum (l.map (fun y => y.2.2)) : ℕ) : ℤ) * (m : ℤ)
          = (((x.2.2 + natSum (l.map (fun y => y.2.2)) : ℕ)) : ℤ) * (m : ℤ) from by
        push_cast; ring,
      show lam ^ x.2.2 * lam ^ natSum (l.map (fun y => y.2.2))
          = lam ^ (x.2.2 + natSum (l.map (fun y => y.2.2))) from (pow_add lam _ _).symm] at h2

theorem preG_leadInf {S : SideG} {f : RatFunc 𝕜} {m : ℕ} {lam : 𝕜} (hm : 1 ≤ m)
    (hf : LeadInf (m : ℤ) lam f) :
    LeadInf ((natSum (levExp S) : ℤ) * (m : ℤ)) (lam ^ natSum (levExp S)) (preG S f) := by
  rw [preG, levExp]
  exact preG_leadInf_aux hm hf S.levs

lemma zpow_collapse {S : SideG} (hpre : (natSum (levExp S) : ℤ) = S.pre) {lam : 𝕜}
    (hlam : lam ≠ 0) (u a : ℕ) :
    lam ^ natSum (levExp S) * lam ^ (S.str * a) * ((lam ^ S.dA)⁻¹) ^ u
      = lam ^ (-(sideI S u a)) := by
  have hz : -(sideI S u a)
      = ((natSum (levExp S) + S.str * a : ℕ) : ℤ) - ((S.dA * u : ℕ) : ℤ) := by
    rw [sideI, ← hpre]
    push_cast
    ring
  rw [show ((lam ^ S.dA)⁻¹) ^ u = (lam ^ (S.dA * u))⁻¹ from by rw [inv_pow, ← pow_mul],
    hz, zpow_sub₀ hlam, zpow_natCast, zpow_natCast, pow_add, div_eq_mul_inv]

private lemma rowsLeadG_eq {S T : SideG} (hpreS : (natSum (levExp S) : ℤ) = S.pre)
    (hpreT : (natSum (levExp T) : ℤ) = T.pre) (hS : sideOK S = true) (hT : sideOK T = true)
    {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) : ∀ rs : List Row,
      lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
          * rowsLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu jt rs
        = lam ^ (-I) * mu ^ (-J)
          * ((rowsSpecG S T (facN c.w) I J (m : ℤ) (n : ℤ) jt rs : ℤ) : 𝕜)
          / (c.w.factorial : 𝕜)
  | [] => by rw [rowsLeadG, rowsSpecG]; simp
  | r :: rs => by
    have hfacne : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [rowsLeadG, rowsSpecG, mul_add, rowsLeadG_eq hpreS hpreT hS hT hlam hmu hwf hdesc rs]
    push_cast
    rw [mul_add, add_div]
    congr 1
    by_cases hc : sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J
    · have hguard : (sideI S jt.u r.a == I && sideI T jt.v r.b == J) = true := by
        rw [hc.1, hc.2]
        simp
      have hlamp := zpow_collapse hpreS hlam jt.u r.a
      have hmup := zpow_collapse hpreT hmu jt.v r.b
      rw [hc.1] at hlamp
      rw [hc.2] at hmup
      have hjl : ((r.cp : 𝕜) - (r.cn : 𝕜)) * jetLeadG S T (m : 𝕜) (n : 𝕜) jt
            * (c.w.factorial : 𝕜)
          = ((monoSpecG (facN c.w) S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ))
              (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) := by
        have hcast : ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ)) : 𝕜) = (r.cp : 𝕜) - (r.cn : 𝕜) := by
          push_cast
          ring
        have hx := jetLeadG_eq (𝕜 := 𝕜) hS hT hwf hdesc ((r.cp : ℤ) - (r.cn : ℤ)) (m := m) (n := n)
        rwa [hcast] at hx
      rw [if_pos hc, if_pos hguard, eq_div_iff hfacne]
      calc lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
              * (((r.cp : 𝕜) - (r.cn : 𝕜)) * lam ^ (S.str * r.a) * mu ^ (T.str * r.b)
                * (jetLeadG S T (m : 𝕜) (n : 𝕜) jt * ((lam ^ S.dA)⁻¹) ^ jt.u
                  * ((mu ^ T.dA)⁻¹) ^ jt.v))
              * (c.w.factorial : 𝕜)
          = (lam ^ natSum (levExp S) * lam ^ (S.str * r.a) * ((lam ^ S.dA)⁻¹) ^ jt.u)
              * (mu ^ natSum (levExp T) * mu ^ (T.str * r.b) * ((mu ^ T.dA)⁻¹) ^ jt.v)
              * (((r.cp : 𝕜) - (r.cn : 𝕜)) * jetLeadG S T (m : 𝕜) (n : 𝕜) jt
                * (c.w.factorial : 𝕜)) := by ring
        _ = lam ^ (-I) * mu ^ (-J)
              * ((monoSpecG (facN c.w) S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ))
                  (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) := by rw [hlamp, hmup, hjl]
    · have hguard : ¬ ((sideI S jt.u r.a == I && sideI T jt.v r.b == J) = true) := by
        intro hcon
        simp only [Bool.and_eq_true, beq_iff_eq] at hcon
        exact hc ⟨hcon.1, hcon.2⟩
      rw [if_neg hc, if_neg hguard]
      simp

private lemma classLeadG_eq {S T : SideG} (hpreS : (natSum (levExp S) : ℤ) = S.pre)
    (hpreT : (natSum (levExp T) : ℤ) = T.pre) (hS : sideOK S = true) (hT : sideOK T = true)
    {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ jt ∈ js, (∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
        ∧ descJetOK c.w jt = true) →
      lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
          * classLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu js rss
        = lam ^ (-I) * mu ^ (-J)
          * ((classSpecG S T (facN c.w) I J (m : ℤ) (n : ℤ) js rss : ℤ) : 𝕜)
          / (c.w.factorial : 𝕜)
  | [], rss, _ => by
      rw [show classLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl,
        show classSpecG S T (facN c.w) I J (m : ℤ) (n : ℤ) [] rss = 0 from rfl]
      simp
  | jt :: js, [], _ => by
      rw [show classLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu (jt :: js) [] = 0 from rfl,
        show classSpecG S T (facN c.w) I J (m : ℤ) (n : ℤ) (jt :: js) [] = 0 from rfl]
      simp
  | jt :: js, rs :: rss, h => by
    obtain ⟨hwf, hdesc⟩ := h jt (by simp)
    rw [classLeadG, classSpecG, mul_add,
      classLeadG_eq hpreS hpreT hS hT hlam hmu js rss (fun x hx => h x (by simp [hx])),
      rowsLeadG_eq hpreS hpreT hS hT hlam hmu hwf hdesc rs]
    push_cast
    ring

private lemma ne_zero_of_ordInfG {h : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hh : RF.ordInf h = -(m : ℤ)) : h ≠ 0 := by
  intro h0
  have hz : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
    unfold RF.ordInf RatFunc.intDegree
    simp [RatFunc.num_zero, RatFunc.denom_zero]
  rw [h0, hz] at hh
  have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

theorem leadInf_JvalG (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) (hdesc : certDescOK c = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜} {lam mu : 𝕜}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    (hrows : RowsOKG c S T I J m n) :
    LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ))
      (lam ^ (-I) * mu ^ (-J)
        * ((ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) / (c.w.factorial : 𝕜))
      (JvalG S T c f g) := by
  obtain ⟨-, -, -, -, -, hpreS, -⟩ := sideOK_spec hS
  obtain ⟨-, -, -, -, -, hpreT, -⟩ := sideOK_spec hT
  obtain ⟨hw1, ho1, hlen, hjets⟩ := certWFG_spec hwf
  obtain ⟨-, -, -, hpreS', -, -, -⟩ := sideOK_spec hS
  obtain ⟨-, -, -, hpreT', -, -, -⟩ := sideOK_spec hT
  have hdesc' : ∀ jt ∈ c.jets, descJetOK c.w jt = true := by
    rw [certDescOK, descOK, List.all_eq_true] at hdesc
    exact hdesc
  have hpre : LeadInf (preDegG S T m n)
      (lam ^ natSum (levExp S) * mu ^ natSum (levExp T)) (preG S f * preG T g) := by
    have h1 := (preG_leadInf (S := S) hm hf).mul (preG_leadInf (S := T) hn hg)
    rwa [show ((natSum (levExp S) : ℤ) * (m : ℤ)) + ((natSum (levExp T) : ℤ) * (n : ℤ))
        = preDegG S T m n from by rw [preDegG, ← hpreS', ← hpreT']; ring] at h1
  have hsum := classLeadG_aux hS hT hm hn hlam hmu hf hg c.jets c.rows hlen hjets hrows
  have hall := hpre.mul hsum
  rw [show preDegG S T m n
      + (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
      = -((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) from by ring] at hall
  rw [JvalG]
  rw [show lam ^ (-I) * mu ^ (-J)
        * ((ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) / (c.w.factorial : 𝕜)
      = lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
        * classLeadG S T I J (m : 𝕜) (n : 𝕜) lam mu c.jets c.rows from ?_]
  · exact hall
  · rw [classLeadG_eq hpreS' hpreT' hS hT hlam hmu c.jets c.rows
      (fun jt hjt => ⟨hjets jt hjt, hdesc' jt hjt⟩), ph_classPolyG hwf, classValG]

theorem JvalG_ne_zero (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) (hdesc : certDescOK c = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hrows : RowsOKG c S T I J m n)
    (hP : ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) ≠ 0) :
    JvalG S T c f g ≠ 0 := by
  obtain ⟨lam, hlam, hfl⟩ := exists_leadInf (ne_zero_of_ordInfG hm hfinf)
  obtain ⟨mu, hmu, hgl⟩ := exists_leadInf (ne_zero_of_ordInfG hn hginf)
  rw [hfinf, neg_neg] at hfl
  rw [hginf, neg_neg] at hgl
  refine (leadInf_JvalG c S T I J hS hT hwf hdesc hm hn hlam hmu hfl hgl hrows).ne_zero ?_
  have hPk : ((ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) ≠ 0 := by exact_mod_cast hP
  have hfac : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hz1 : (lam ^ (-I)) ≠ 0 := zpow_ne_zero _ hlam
  have hz2 : (mu ^ (-J)) ≠ 0 := zpow_ne_zero _ hmu
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hz1 hz2) hPk) hfac

theorem JvalG_ne_zero_interior (c : Cert) (S T : SideG) (I J ln ld hnum hd : ℤ)
    (hS : sideOK S = true) (hT : sideOK T = true) (hwf : certWFG c = true)
    (hdesc : certDescOK c = true)
    (hslk : slackOKG c S T ln ld hnum hd I J = true)
    (hnr : norootOKG c S T ln ld hnum hd I J = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : ln * (m : ℤ) < ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hnum * (m : ℤ))
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    JvalG S T c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact JvalG_ne_zero c S T I J hS hT hwf hdesc hm hn hfinf hginf
    (rowsOKG_of_slackOKG hwf hslk hm hlo hhi)
    (classPolyG_ne_zero_of_norootOKG hnr hm0 hlo.le hhi.le)

end JSP773.TriD

end
end

/- TriD6 -/
section
noncomputable section

namespace JSP773.TriD

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def indG (I J : ℤ) : ℤ → ℤ → 𝕜 := fun i j => if i = I ∧ j = J then 1 else 0

def rowsWG (S T : SideG) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      ψ (sideI S jt.u r.a) (sideI T jt.v r.b)
          * ((monoSpecG fw S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ)) M N jt.ms : ℤ) : 𝕜)
        + rowsWG S T fw ψ M N jt rs

def classWG (S T : SideG) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) :
    List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss => rowsWG S T fw ψ M N jt rs + classWG S T fw ψ M N js rss

private lemma guard_iffG (S T : SideG) (jt : Jet) (r : Row) (I J : ℤ) :
    (sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J)
      ↔ (sideI S jt.u r.a == I && sideI T jt.v r.b == J) = true := by simp

lemma rowsWG_ind (S T : SideG) (fw : ℕ) (I J M N : ℤ) (jt : Jet) : ∀ rs : List Row,
    rowsWG S T fw (indG I J : ℤ → ℤ → 𝕜) M N jt rs
      = ((rowsSpecG S T fw I J M N jt rs : ℤ) : 𝕜)
  | [] => by rw [rowsWG, rowsSpecG]; simp
  | r :: rs => by
    rw [rowsWG, rowsSpecG, rowsWG_ind S T fw I J M N jt rs]
    simp only [indG]
    by_cases hc : sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J
    · rw [if_pos hc, if_pos ((guard_iffG S T jt r I J).mp hc)]
      push_cast
      ring
    · rw [if_neg hc, if_neg (fun h => hc ((guard_iffG S T jt r I J).mpr h))]
      push_cast
      ring

lemma classWG_ind (S T : SideG) (fw : ℕ) (I J M N : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)),
      classWG S T fw (indG I J : ℤ → ℤ → 𝕜) M N js rss
        = ((classSpecG S T fw I J M N js rss : ℤ) : 𝕜)
  | [], rss => by
      rw [classWG, show classSpecG S T fw I J M N ([] : List Jet) rss = 0 from rfl]
      simp
  | jt :: js, [] => by
      rw [classWG, show classSpecG S T fw I J M N (jt :: js) ([] : List (List Row)) = 0 from rfl]
      simp
  | jt :: js, rs :: rss => by
    rw [classWG, classSpecG, rowsWG_ind, classWG_ind S T fw I J M N js rss]
    push_cast
    ring

lemma rowsWG_peel (S T : SideG) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N I J : ℤ) (jt : Jet) :
    ∀ rs : List Row,
      rowsWG S T fw ψ M N jt rs
        = rowsWG S T fw (fun i j => if i = I ∧ j = J then 0 else ψ i j) M N jt rs
          + ψ I J * rowsWG S T fw (indG I J : ℤ → ℤ → 𝕜) M N jt rs
  | [] => by rw [rowsWG, rowsWG, rowsWG]; ring
  | r :: rs => by
    rw [rowsWG, rowsWG, rowsWG, rowsWG_peel S T fw ψ M N I J jt rs]
    simp only [indG]
    by_cases hc : sideI S jt.u r.a = I ∧ sideI T jt.v r.b = J
    · simp only [if_pos hc]
      rw [hc.1, hc.2]
      ring
    · simp only [if_neg hc]
      ring

lemma classWG_peel (S T : SideG) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N I J : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)),
      classWG S T fw ψ M N js rss
        = classWG S T fw (fun i j => if i = I ∧ j = J then 0 else ψ i j) M N js rss
          + ψ I J * classWG S T fw (indG I J : ℤ → ℤ → 𝕜) M N js rss
  | [], rss => by rw [classWG, classWG, classWG]; ring
  | jt :: js, [] => by rw [classWG, classWG, classWG]; ring
  | jt :: js, rs :: rss => by
    rw [classWG, classWG, classWG, classWG_peel S T fw ψ M N I J js rss,
      rowsWG_peel S T fw ψ M N I J jt rs]
    ring

lemma rowsWG_eq_zero (S T : SideG) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) (jt : Jet) :
    ∀ rs : List Row, (∀ r ∈ rs, ψ (sideI S jt.u r.a) (sideI T jt.v r.b) = 0) →
      rowsWG S T fw ψ M N jt rs = 0
  | [], _ => by rw [rowsWG]
  | r :: rs, h => by
    rw [rowsWG, h r (by simp),
      rowsWG_eq_zero S T fw ψ M N jt rs (fun x hx => h x (by simp [hx]))]
    ring

lemma classWG_eq_zero (S T : SideG) (fw : ℕ) (ψ : ℤ → ℤ → 𝕜) (M N : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ i j : ℤ, (i, j) ∈ classesGoG S T js rss → ψ i j = 0) →
      classWG S T fw ψ M N js rss = 0
  | [], rss, _ => by rw [classWG]
  | jt :: js, [], _ => by rw [classWG]
  | jt :: js, rs :: rss, h => by
    have h1 : ∀ r ∈ rs, ψ (sideI S jt.u r.a) (sideI T jt.v r.b) = 0 := by
      intro r hr
      refine h _ _ ?_
      rw [classesGoG, List.mem_append]
      exact Or.inl (List.mem_map.2 ⟨r, hr, rfl⟩)
    have h2 : ∀ i j : ℤ, (i, j) ∈ classesGoG S T js rss → ψ i j = 0 := by
      intro i j hij
      refine h i j ?_
      rw [classesGoG, List.mem_append]
      exact Or.inr hij
    rw [classWG, rowsWG_eq_zero S T fw ψ M N jt rs h1,
      classWG_eq_zero S T fw ψ M N js rss h2, add_zero]

lemma classWG_peelList (S T : SideG) (fw : ℕ) (M N : ℤ) (js : List Jet) (rss : List (List Row)) :
    ∀ (L : List (ℤ × ℤ)) (ψ : ℤ → ℤ → 𝕜),
      (∀ x ∈ L, ψ x.1 x.2 * classWG S T fw (indG x.1 x.2 : ℤ → ℤ → 𝕜) M N js rss = 0) →
      classWG S T fw ψ M N js rss
        = classWG S T fw (fun i j => if (i, j) ∈ L then 0 else ψ i j) M N js rss
  | [], ψ, _ => by simp
  | x :: L, ψ, h => by
    have hfun :
        (fun i j => if (i, j) ∈ L then (0 : 𝕜) else (if i = x.1 ∧ j = x.2 then 0 else ψ i j))
          = (fun i j => if (i, j) ∈ x :: L then (0 : 𝕜) else ψ i j) := by
      funext i j
      by_cases h1 : (i, j) ∈ L
      · rw [if_pos h1, if_pos (by simp [h1])]
      · by_cases h2 : i = x.1 ∧ j = x.2
        · have hx : (i, j) = x := by
            rw [Prod.ext_iff]
            exact h2
          rw [if_neg h1, if_pos h2, if_pos (by rw [hx]; simp)]
        · have hne : (i, j) ∉ x :: L := by
            rw [List.mem_cons]
            rintro (he | he)
            · rw [Prod.ext_iff] at he
              exact h2 he
            · exact h1 he
          rw [if_neg h1, if_neg h2, if_neg hne]
    have hrec := classWG_peelList S T fw M N js rss L
      (fun i j => if i = x.1 ∧ j = x.2 then (0 : 𝕜) else ψ i j) (by
        intro y hy
        by_cases h2 : y.1 = x.1 ∧ y.2 = x.2
        · simp only [if_pos h2, zero_mul]
        · simpa only [if_neg h2] using h y (by simp [hy]))
    rw [classWG_peel S T fw ψ M N x.1 x.2 js rss, h x (by simp), add_zero, hrec, hfun]

def psiTieD (I J : ℤ) (m n : ℕ) (lam mu : 𝕜) : ℤ → ℤ → 𝕜 :=
  fun i j =>
    if (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J then lam ^ (-i) * mu ^ (-j) else 0

def rowsLeadTG (S T : SideG) (I J : ℤ) (m n : ℕ) (M N lam mu : 𝕜) (jt : Jet) : List Row → 𝕜
  | [] => 0
  | r :: rs =>
      (if (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b
            = (m : ℤ) * I + (n : ℤ) * J then
        (((r.cp : ℤ) - r.cn : ℤ) : 𝕜) * lam ^ (S.str * r.a) * mu ^ (T.str * r.b)
          * (jetLeadG S T M N jt * ((lam ^ S.dA)⁻¹) ^ jt.u * ((mu ^ T.dA)⁻¹) ^ jt.v)
      else 0) + rowsLeadTG S T I J m n M N lam mu jt rs

def classLeadTG (S T : SideG) (I J : ℤ) (m n : ℕ) (M N lam mu : 𝕜) :
    List Jet → List (List Row) → 𝕜
  | [], _ => 0
  | _ :: _, [] => 0
  | jt :: js, rs :: rss =>
      rowsLeadTG S T I J m n M N lam mu jt rs + classLeadTG S T I J m n M N lam mu js rss

private lemma rowsLeadTG_aux {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) :
    ∀ (rs : List Row),
      (∀ r ∈ rs, (m : ℤ) * I + (n : ℤ) * J
        ≤ (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b) →
      LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
        (rowsLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs)
        ((rs.map (fun r => (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜)
          * f ^ (S.str * r.a) * g ^ (T.str * r.b) * jetSumG S T f g jt)).sum)
  | [], _ => by
      rw [rowsLeadTG]
      simpa using
        leadInf_zero (𝕜 := 𝕜) (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
  | r :: rs, hG => by
    simp only [List.map_cons, List.sum_cons]
    rw [rowsLeadTG]
    have hrest := rowsLeadTG_aux hS hT hm hn hlam hmu hf hg hwf rs fun x hx => hG x (by simp [hx])
    have hjs := jetSumG_leadInf hS hT hm hn hlam hmu hf hg hwf
    have hfa : LeadInf ((S.str : ℤ) * (r.a : ℤ) * (m : ℤ)) (lam ^ (S.str * r.a))
        (f ^ (S.str * r.a)) := by
      have := hf.pow (S.str * r.a)
      rwa [show (((S.str * r.a : ℕ)) : ℤ) * (m : ℤ) = (S.str : ℤ) * (r.a : ℤ) * (m : ℤ) from by
        push_cast; ring] at this
    have hgb : LeadInf ((T.str : ℤ) * (r.b : ℤ) * (n : ℤ)) (mu ^ (T.str * r.b))
        (g ^ (T.str * r.b)) := by
      have := hg.pow (T.str * r.b)
      rwa [show (((T.str * r.b : ℕ)) : ℤ) * (n : ℤ) = (T.str : ℤ) * (r.b : ℤ) * (n : ℤ) from by
        push_cast; ring] at this
    have hterm := ((leadInf_intCast (𝕜 := 𝕜) ((r.cp : ℤ) - r.cn)).mul hfa).mul hgb |>.mul hjs
    have hDr : (0 + (S.str : ℤ) * (r.a : ℤ) * (m : ℤ) + (T.str : ℤ) * (r.b : ℤ) * (n : ℤ))
          + (-((S.dA : ℤ) * (m : ℤ)) * (jt.u : ℤ) - (T.dA : ℤ) * (n : ℤ) * (jt.v : ℤ)
            - (c.w : ℤ))
        = (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
          - (((m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b)
            - ((m : ℤ) * I + (n : ℤ) * J)) := by
      rw [sideI, sideI, preDegG]
      ring
    rw [hDr] at hterm
    have hslk := hG r (by simp)
    by_cases hc : (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b
        = (m : ℤ) * I + (n : ℤ) * J
    · rw [hc, sub_self, sub_zero] at hterm
      rw [if_pos hc]
      exact hterm.add hrest
    · have hlt : (m : ℤ) * I + (n : ℤ) * J
          < (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b :=
        lt_of_le_of_ne hslk (fun h => hc h.symm)
      rw [if_neg hc, zero_add]
      refine hrest.lower_add (hterm.lower ?_)
      linarith

private lemma classLeadTG_aux {S T : SideG} (hS : sideOK S = true) (hT : sideOK T = true)
    {f g : RatFunc 𝕜} {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g) :
    ∀ (js : List Jet) (rss : List (List Row)), rss.length = js.length →
      (∀ jt ∈ js, ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true) →
      (∀ k : ℕ, ∀ r ∈ rss.getD k [], (m : ℤ) * I + (n : ℤ) * J
        ≤ (m : ℤ) * sideI S (js.getD k ⟨0, 0, []⟩).u r.a
          + (n : ℤ) * sideI T (js.getD k ⟨0, 0, []⟩).v r.b) →
      LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
        (classLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu js rss)
        (∑ k ∈ Finset.range js.length,
          rowSumG S T f g (rss.getD k []) * jetSumG S T f g (js.getD k ⟨0, 0, []⟩))
  | [], rss, _, _, _ => by
      rw [show classLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl]
      simpa using
        leadInf_zero (𝕜 := 𝕜) (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
  | jt :: js, [], hlen, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, hwf, hG => by
    have hlen' : rss.length = js.length := by simpa using hlen
    rw [List.length_cons, Finset.sum_range_succ']
    have hrec := classLeadTG_aux hS hT hm hn hlam hmu hf hg js rss hlen'
      (fun x hx => hwf x (by simp [hx])) (fun k => by simpa using hG (k + 1))
    have hhead : LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
        (rowsLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs)
        (rowSumG S T f g rs * jetSumG S T f g jt) := by
      rw [rowSumG, sum_map_mul_rightG]
      exact rowsLeadTG_aux hS hT hm hn hlam hmu hf hg (hwf jt (by simp)) rs
        (by simpa using hG 0)
    rw [classLeadTG, add_comm (rowsLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs)]
    simpa using hrec.add hhead

private lemma rowsLeadTG_eq {S T : SideG} (hpreS : (natSum (levExp S) : ℤ) = S.pre)
    (hpreT : (natSum (levExp T) : ℤ) = T.pre) (hS : sideOK S = true) (hT : sideOK T = true)
    {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {jt : Jet} (hwf : ∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
    (hdesc : descJetOK c.w jt = true) : ∀ rs : List Row,
      lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
          * rowsLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu jt rs
        = rowsWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) jt rs
          / (c.w.factorial : 𝕜)
  | [] => by rw [rowsLeadTG, rowsWG]; simp
  | r :: rs => by
    have hfacne : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [rowsLeadTG, rowsWG, mul_add, rowsLeadTG_eq hpreS hpreT hS hT hlam hmu hwf hdesc rs, add_div]
    congr 1
    have hlamp := zpow_collapse hpreS hlam jt.u r.a
    have hmup := zpow_collapse hpreT hmu jt.v r.b
    have hjl : ((r.cp : 𝕜) - (r.cn : 𝕜)) * jetLeadG S T (m : 𝕜) (n : 𝕜) jt
          * (c.w.factorial : 𝕜)
        = ((monoSpecG (facN c.w) S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ))
            (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) := by
      have hcast : ((((r.cp : ℤ) - (r.cn : ℤ) : ℤ)) : 𝕜) = (r.cp : 𝕜) - (r.cn : 𝕜) := by
        push_cast
        ring
      have hx := jetLeadG_eq (𝕜 := 𝕜) hS hT hwf hdesc ((r.cp : ℤ) - (r.cn : ℤ)) (m := m) (n := n)
      rwa [hcast] at hx
    by_cases hc : (m : ℤ) * sideI S jt.u r.a + (n : ℤ) * sideI T jt.v r.b
        = (m : ℤ) * I + (n : ℤ) * J
    · rw [if_pos hc, eq_div_iff hfacne, psiTieD, if_pos hc]
      push_cast
      calc lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
              * (((r.cp : 𝕜) - (r.cn : 𝕜)) * lam ^ (S.str * r.a) * mu ^ (T.str * r.b)
                * (jetLeadG S T (m : 𝕜) (n : 𝕜) jt * ((lam ^ S.dA)⁻¹) ^ jt.u
                  * ((mu ^ T.dA)⁻¹) ^ jt.v))
              * (c.w.factorial : 𝕜)
          = (lam ^ natSum (levExp S) * lam ^ (S.str * r.a) * ((lam ^ S.dA)⁻¹) ^ jt.u)
              * (mu ^ natSum (levExp T) * mu ^ (T.str * r.b) * ((mu ^ T.dA)⁻¹) ^ jt.v)
              * (((r.cp : 𝕜) - (r.cn : 𝕜)) * jetLeadG S T (m : 𝕜) (n : 𝕜) jt
                * (c.w.factorial : 𝕜)) := by ring
        _ = lam ^ (-(sideI S jt.u r.a)) * mu ^ (-(sideI T jt.v r.b))
              * ((monoSpecG (facN c.w) S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ))
                  (m : ℤ) (n : ℤ) jt.ms : ℤ) : 𝕜) := by rw [hlamp, hmup, hjl]
    · rw [if_neg hc, psiTieD, if_neg hc]
      simp

private lemma classLeadTG_eq {S T : SideG} (hpreS : (natSum (levExp S) : ℤ) = S.pre)
    (hpreT : (natSum (levExp T) : ℤ) = T.pre) (hS : sideOK S = true) (hT : sideOK T = true)
    {c : Cert} {I J : ℤ} {m n : ℕ} {lam mu : 𝕜} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    ∀ (js : List Jet) (rss : List (List Row)),
      (∀ jt ∈ js, (∀ mm ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) mm = true)
        ∧ descJetOK c.w jt = true) →
      lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
          * classLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu js rss
        = classWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) js rss
          / (c.w.factorial : 𝕜)
  | [], rss, _ => by
      rw [show classLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu [] rss = 0 from rfl,
        show classWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) [] rss = 0 from rfl]
      simp
  | jt :: js, [], _ => by
      rw [show classLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu (jt :: js) [] = 0 from rfl,
        show classWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) (jt :: js) []
          = 0 from rfl]
      simp
  | jt :: js, rs :: rss, h => by
    obtain ⟨hwf, hdesc⟩ := h jt (by simp)
    rw [classLeadTG, classWG, mul_add,
      classLeadTG_eq hpreS hpreT hS hT hlam hmu js rss (fun x hx => h x (by simp [hx])),
      rowsLeadTG_eq hpreS hpreT hS hT hlam hmu hwf hdesc rs, add_div]

theorem leadInf_JvalG_tie (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) (hdesc : certDescOK c = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {f g : RatFunc 𝕜} {lam mu : 𝕜}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hf : LeadInf (m : ℤ) lam f) (hg : LeadInf (n : ℤ) mu g)
    (hslack : SlackG c S T I J m n) :
    LeadInf (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ))
      (classWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜))
      (JvalG S T c f g) := by
  obtain ⟨-, -, -, hpreS, -, -, -⟩ := sideOK_spec hS
  obtain ⟨-, -, -, hpreT, -, -, -⟩ := sideOK_spec hT
  obtain ⟨hw1, ho1, hlen, hjets⟩ := certWFG_spec hwf
  have hdesc' : ∀ jt ∈ c.jets, descJetOK c.w jt = true := by
    rw [certDescOK, descOK, List.all_eq_true] at hdesc
    exact hdesc
  have hpre : LeadInf (preDegG S T m n)
      (lam ^ natSum (levExp S) * mu ^ natSum (levExp T)) (preG S f * preG T g) := by
    have h1 := (preG_leadInf (S := S) hm hf).mul (preG_leadInf (S := T) hn hg)
    rwa [show ((natSum (levExp S) : ℤ) * (m : ℤ)) + ((natSum (levExp T) : ℤ) * (n : ℤ))
        = preDegG S T m n from by rw [preDegG, ← hpreS, ← hpreT]; ring] at h1
  have hsum := classLeadTG_aux hS hT hm hn hlam hmu hf hg c.jets c.rows hlen hjets hslack
  have hall := hpre.mul hsum
  rw [show preDegG S T m n
      + (-((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) - preDegG S T m n)
      = -((m : ℤ) * I + (n : ℤ) * J) - (c.w : ℤ) from by ring] at hall
  rw [JvalG]
  rw [show classWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
        / (c.w.factorial : 𝕜)
      = lam ^ natSum (levExp S) * mu ^ natSum (levExp T)
        * classLeadTG S T I J m n (m : 𝕜) (n : 𝕜) lam mu c.jets c.rows from
      (classLeadTG_eq hpreS hpreT hS hT hlam hmu c.jets c.rows
        (fun jt hjt => ⟨hjets jt hjt, hdesc' jt hjt⟩)).symm]
  exact hall

theorem classWG_eq_mainG {c : Cert} {S T : SideG} (hwf : certWFG c = true) (I J : ℤ) {m n : ℕ}
    (ψ : ℤ → ℤ → 𝕜)
    (hsupp : ∀ i j : ℤ, (i, j) ∈ rowClassesG c S T → ¬(i = I ∧ j = J) →
      ψ i j * ((ph (classPolyG c S T i j) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) = 0) :
    classWG S T (facN c.w) ψ (m : ℤ) (n : ℤ) c.jets c.rows
      = ψ I J * ((ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
  have hind : ∀ I' J' : ℤ,
      classWG S T (facN c.w) (indG I' J' : ℤ → ℤ → 𝕜) (m : ℤ) (n : ℤ) c.jets c.rows
        = ((ph (classPolyG c S T I' J') (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
    intro I' J'
    rw [classWG_ind, ph_classPolyG hwf]
    rfl
  obtain ⟨L, hLdef⟩ : ∃ L : List (ℤ × ℤ),
      L = (rowClassesG c S T).filter (fun x => decide ¬(x.1 = I ∧ x.2 = J)) := ⟨_, rfl⟩
  have hmemL : ∀ i j : ℤ, (i, j) ∈ rowClassesG c S T → ¬(i = I ∧ j = J) → (i, j) ∈ L := by
    intro i j hij h1
    rw [hLdef, List.mem_filter]
    exact ⟨hij, decide_eq_true h1⟩
  have hnotL : ((I : ℤ), (J : ℤ)) ∉ L := by
    rw [hLdef, List.mem_filter]
    rintro ⟨-, hp⟩
    exact absurd (of_decide_eq_true hp) (by simp)
  obtain ⟨ψ1, hψ1⟩ : ∃ f : ℤ → ℤ → 𝕜, f = fun i j => if (i, j) ∈ L then 0 else ψ i j := ⟨_, rfl⟩
  have hpeel : classWG S T (facN c.w) ψ (m : ℤ) (n : ℤ) c.jets c.rows
      = classWG S T (facN c.w) ψ1 (m : ℤ) (n : ℤ) c.jets c.rows := by
    rw [hψ1]
    refine classWG_peelList S T (facN c.w) (m : ℤ) (n : ℤ) c.jets c.rows L ψ ?_
    intro x hx
    rw [hLdef, List.mem_filter] at hx
    obtain ⟨hmem, hp⟩ := hx
    rw [hind]
    exact hsupp x.1 x.2 (by simpa using hmem) (of_decide_eq_true hp)
  have hzero : classWG S T (facN c.w) (fun i j => if i = I ∧ j = J then (0 : 𝕜) else ψ1 i j)
      (m : ℤ) (n : ℤ) c.jets c.rows = 0 := by
    refine classWG_eq_zero S T (facN c.w) _ (m : ℤ) (n : ℤ) c.jets c.rows ?_
    intro i j hij
    show (if i = I ∧ j = J then (0 : 𝕜) else ψ1 i j) = 0
    by_cases h1 : i = I ∧ j = J
    · rw [if_pos h1]
    · rw [if_neg h1, hψ1]
      exact if_pos (hmemL i j hij h1)
  have hval : ψ1 I J = ψ I J := by
    rw [hψ1]
    exact if_neg hnotL
  rw [hpeel, classWG_peel S T (facN c.w) ψ1 (m : ℤ) (n : ℤ) I J c.jets c.rows, hzero, zero_add,
    hval, hind]

private lemma zpow_ne_zero'' {a : 𝕜} (ha : a ≠ 0) (e : ℤ) : a ^ e ≠ 0 := zpow_ne_zero _ ha

private lemma ne_zero_of_ordInfT {h : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hh : RF.ordInf h = -(m : ℤ)) : h ≠ 0 := by
  intro h0
  have hz : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
    unfold RF.ordInf RatFunc.intDegree
    simp [RatFunc.num_zero, RatFunc.denom_zero]
  rw [h0, hz] at hh
  have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

theorem JvalG_ne_zero_ends (c : Cert) (S T : SideG) (I J : ℤ) (hS : sideOK S = true)
    (hT : sideOK T = true) (hwf : certWFG c = true) (hdesc : certDescOK c = true)
    (f g : RatFunc 𝕜) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackG c S T I J m n) (hP : ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) ≠ 0)
    (hvan : ∀ i j : ℤ, (i, j) ∈ rowClassesG c S T →
      (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J →
      ¬(i = I ∧ j = J) → ph (classPolyG c S T i j) (m : ℤ) (n : ℤ) = 0) :
    JvalG S T c f g ≠ 0 := by
  obtain ⟨lam, hlam, hfl⟩ := exists_leadInf (ne_zero_of_ordInfT hm hfinf)
  obtain ⟨mu, hmu, hgl⟩ := exists_leadInf (ne_zero_of_ordInfT hn hginf)
  rw [hfinf, neg_neg] at hfl
  rw [hginf, neg_neg] at hgl
  refine (leadInf_JvalG_tie c S T I J hS hT hwf hdesc hm hn hlam hmu hfl hgl hslack).ne_zero ?_
  have hmainw : psiTieD I J m n lam mu I J = lam ^ (-I) * mu ^ (-J) := by
    simp [psiTieD]
  have hW : classWG S T (facN c.w) (psiTieD I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
      = lam ^ (-I) * mu ^ (-J) * ((ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
    rw [← hmainw]
    refine classWG_eq_mainG hwf I J _ ?_
    intro i j hij hne
    by_cases htie : (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J
    · rw [hvan i j hij htie hne]
      simp
    · simp only [psiTieD, if_neg htie, zero_mul]
  rw [hW]
  have hPk : ((ph (classPolyG c S T I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) ≠ 0 := by exact_mod_cast hP
  have hfac : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (zpow_ne_zero'' hlam (-I)) (zpow_ne_zero'' hmu (-J))) hPk) hfac

theorem JvalG_ne_zero_atPoint (c : Cert) (S T : SideG) (I J xn xd : ℤ) (others : List (ℤ × ℤ))
    (hS : sideOK S = true) (hT : sideOK T = true) (hwf : certWFG c = true)
    (hdesc : certDescOK c = true) (hxd : 0 < xd)
    (hslk : ptSlackOKG c S T I J xn xd = true)
    (hends : endsOKG c S T I J xn xd others = true)
    (hmain : ph (classPolyG c S T I J) xd xn ≠ 0)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : xd * (n : ℤ) = xn * (m : ℤ))
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    JvalG S T c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hr' : (n : ℤ) * xd = (m : ℤ) * xn := by linear_combination hr
  refine JvalG_ne_zero_ends c S T I J hS hT hwf hdesc f g m n hm hn hfinf hginf
    (slackG_of_ptSlackOKG hwf hslk hm hr)
    (ph_ne_zero_of_ratio hm0.ne' hr' hmain) ?_
  intro i j hij htie hne
  exact ph_eq_zero_of_ratio hxd.ne' hr'
    (ends_soundG hends hij (tiesAt_of_slope hm0.ne' hr htie) hne)

theorem JvalG_ne_zero_leftClosed (c : Cert) (S T : SideG) (I J ln ld hnum hd : ℤ)
    (others : List (ℤ × ℤ)) (hS : sideOK S = true) (hT : sideOK T = true)
    (hwf : certWFG c = true) (hdesc : certDescOK c = true)
    (hslk : slackOKG c S T ln ld hnum hd I J = true)
    (hnr : norootOKG c S T ln ld hnum hd I J = true)
    (hends : endsOKG c S T I J ln ld others = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hnum * (m : ℤ))
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    JvalG S T c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hint : intervalOK ln ld hnum hd = true := by
    rw [slackOKG, Bool.and_eq_true] at hslk
    exact hslk.1
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  refine JvalG_ne_zero_ends c S T I J hS hT hwf hdesc f g m n hm hn hfinf hginf
    (slackG_of_slackOKG hwf hslk hm hlo hhi.le)
    (classPolyG_ne_zero_of_norootOKG hnr hm0 hlo hhi.le) ?_
  intro i j hij htie hne
  rcases eq_or_lt_of_le hlo with heq | hlt
  · have hr : ld * (n : ℤ) = ln * (m : ℤ) := heq.symm
    have hr' : (n : ℤ) * ld = (m : ℤ) * ln := by linear_combination hr
    exact ph_eq_zero_of_ratio hld.ne' hr'
      (ends_soundG hends hij (tiesAt_of_slope hm0.ne' hr htie) hne)
  · exact absurd (slack_eqG hslk hij hm0 hlt hhi htie) hne

end JSP773.TriD

end
end

/- JSP773.Cert.TriDSmall -/
section
namespace JSP773.Cert.TriDSmall

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

def cert : Cert :=
  { w := 5, o := 2, s := 1, t0 := 2, A := 1, B := 2,
    shF := [1, 6], shG := [36, 216],
    jets := [⟨0, 5, [⟨[], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨1, 4, [⟨[1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 3, [⟨[1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨3, 2, [⟨[1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨5, 0, [⟨[1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨2, 2, [⟨[1, 1], [2, 1], 1, 0⟩, ⟨[2, 1], [1, 1], 0, 1⟩]⟩, ⟨3, 1, [⟨[1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨0, 0, 32755370022810546477465600000, 0⟩], [⟨2, 0, 4697797028321831052810240000, 0⟩, ⟨0, 0, 0, 71089981112702422040739840000⟩], [⟨0, 2, 0, 39345029990767181693675520000⟩, ⟨4, 0, 585604706835537236203776000, 0⟩, ⟨2, 0, 0, 24565465431873440052636672000⟩, ⟨0, 0, 158522677165568815763521536000, 0⟩], [⟨2, 2, 1370741368875725989868544000, 0⟩, ⟨6, 0, 16871849544412484513841600, 0⟩, ⟨0, 2, 0, 30588548610465261862101504000⟩, ⟨4, 0, 0, 1056102561027002982138508800⟩, ⟨2, 0, 12995106946708237593566284800, 0⟩, ⟨0, 0, 18424612067080892115791462400, 0⟩], [⟨0, 4, 360570841414058890736640000, 0⟩, ⟨4, 2, 15791367820342576289385600, 0⟩, ⟨8, 0, 0, 1216281706381531377571200⟩, ⟨2, 2, 0, 113100750523594075844851200⟩, ⟨6, 0, 72537297939928634652991200, 0⟩, ⟨0, 2, 0, 2043754472765340199350374400⟩, ⟨4, 0, 0, 1288884846388825572564652800⟩, ⟨2, 0, 7550172678929811334868620800, 0⟩, ⟨0, 0, 0, 5410891298815190595283968000⟩], [⟨10, 0, 0, 5830952263571405957203⟩, ⟨0, 4, 49368416350944356974080000, 0⟩, ⟨4, 2, 3069740895881113991745600, 0⟩, ⟨8, 0, 301329298836339641613060, 0⟩, ⟨2, 2, 0, 20552407497833685645427200⟩, ⟨6, 0, 0, 2796066917135154277783280⟩, ⟨0, 2, 0, 281353475102881052521958400⟩, ⟨4, 0, 0, 21695184298325977163851840⟩, ⟨2, 0, 148868781555213628560529920, 0⟩, ⟨0, 0, 205101776456183459346259968, 0⟩], [⟨0, 0, 18721187335190238063943680000, 0⟩], [⟨2, 0, 0, 5979074224516291871788032000⟩, ⟨0, 0, 53362465069053933910720512000, 0⟩]] }

def sideF : SideG := gridSideF cert 7
def sideG' : SideG := gridSideG cert 3

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel

theorem desc : certDescOK cert = true := by decide +kernel
theorem slack : slackOKG cert sideF sideG' 2 1 17 8 (17) (-8) = true := by decide +kernel
theorem noroot : norootOKG cert sideF sideG' 2 1 17 8 (17) (-8) = true := by
  decide +kernel
theorem pos : posOKGopen 2 1 17 8 (17) (-8) = true := by decide +kernel

theorem classPolyG_eq : classPolyG cert sideF sideG' (17) (-8) = [0, 1560672284889207452514452926940131098624000000000, 0, 0, 0, 0] := by decide +kernel

end JSP773.Cert.TriDSmall
end

/- JSP773.Cert.TriFSmall -/
section
namespace JSP773.Cert.TriFSmall

open JSP773.TriC0 JSP773.TriD JSP773.TriF

def cont : Int := 1560672284889207452514452926940131098624000000000

def roots : List (Int × Int) := [(1, 0), (1, 0), (1, 0), (1, 0), (0, 1)]

def Qc : List Int := [1]

theorem norootRat :
    norootRatOK 2 1 17 8 cont roots Qc 2
      (classPolyG TriDSmall.cert TriDSmall.sideF TriDSmall.sideG' 17 (-8)) = true := by
  decide +kernel

end JSP773.Cert.TriFSmall
end

/- TriF2 -/
section
noncomputable section

namespace JSP773.TriF

open Polynomial JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

theorem JvalG_ne_zero_interiorRat (c : Cert) (S T : SideG) (I J ln ld hnum hd : ℤ)
    (cont p : ℤ) (roots : List (ℤ × ℤ)) (Qc : List ℤ)
    (hS : sideOK S = true) (hT : sideOK T = true) (hwf : certWFG c = true)
    (hdesc : certDescOK c = true)
    (hslk : slackOKG c S T ln ld hnum hd I J = true)
    (hnr : norootRatOKG c S T ln ld hnum hd I J cont roots Qc p = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : ln * (m : ℤ) < ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hnum * (m : ℤ))
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    JvalG S T c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact JvalG_ne_zero c S T I J hS hT hwf hdesc hm hn hfinf hginf
    (rowsOKG_of_slackOKG hwf hslk hm hlo hhi)
    (classPolyG_ne_zero_of_norootRatOKG hnr hm0 hlo.le hhi.le)

theorem JvalG_ne_zero_leftClosedRat (c : Cert) (S T : SideG) (I J ln ld hnum hd : ℤ)
    (cont p : ℤ) (roots : List (ℤ × ℤ)) (Qc : List ℤ) (others : List (ℤ × ℤ))
    (hS : sideOK S = true) (hT : sideOK T = true)
    (hwf : certWFG c = true) (hdesc : certDescOK c = true)
    (hslk : slackOKG c S T ln ld hnum hd I J = true)
    (hnr : norootRatOKG c S T ln ld hnum hd I J cont roots Qc p = true)
    (hends : endsOKG c S T I J ln ld others = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hnum * (m : ℤ))
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    JvalG S T c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hint : intervalOK ln ld hnum hd = true := by
    rw [slackOKG, Bool.and_eq_true] at hslk
    exact hslk.1
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  refine JvalG_ne_zero_ends c S T I J hS hT hwf hdesc f g m n hm hn hfinf hginf
    (slackG_of_slackOKG hwf hslk hm hlo hhi.le)
    (classPolyG_ne_zero_of_norootRatOKG hnr hm0 hlo hhi.le) ?_
  intro i j hij htie hne
  rcases eq_or_lt_of_le hlo with heq | hlt
  · have hr : ld * (n : ℤ) = ln * (m : ℤ) := heq.symm
    have hr' : (n : ℤ) * ld = (m : ℤ) * ln := by linear_combination hr
    exact ph_eq_zero_of_ratio hld.ne' hr'
      (ends_soundG hends hij (tiesAt_of_slope hm0.ne' hr htie) hne)
  · exact absurd (slack_eqG hslk hij hm0 hlt hhi htie) hne

open JSP773.Cert.TriDSmall in

theorem JvalG_ne_zero_small73_rat {f g : RatFunc 𝕜}
    (hf : RF.ordInf f = -((10 : ℕ) : ℤ)) (hg : RF.ordInf g = -((21 : ℕ) : ℤ)) :
    JvalG sideF sideG' cert f g ≠ 0 :=
  JvalG_ne_zero_interiorRat cert sideF sideG' 17 (-8) 2 1 17 8
    JSP773.Cert.TriFSmall.cont 2 JSP773.Cert.TriFSmall.roots JSP773.Cert.TriFSmall.Qc
    sideOK_F sideOK_G certWF desc slack JSP773.Cert.TriFSmall.norootRat
    (m := 10) (n := 21) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf hg

end JSP773.TriF

end
end

/- SmallReady -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.DChain JSP773.TriC9 JSP773.TriE
structure Ready (R : SHead) (c : Cert) : Prop where
  left : sideOK (gridSideF c R.k) = true
  right : sideOK (gridSideG c R.l) = true
  wf : certWFG c = true
  pos : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → (srecLink R).covers m n → 0 < (m : ℤ)*R.I + (n : ℤ)*R.J
  slack : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → (srecLink R).covers m n →
    SlackG c (gridSideF c R.k) (gridSideG c R.l) R.I R.J m n
  jne : ∀ {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {m n : ℕ}, 1 ≤ m → 1 ≤ n →
    (srecLink R).covers m n → ∀ {f g : RatFunc 𝕜}, RF.ordInf f = -(m : ℤ) →
    RF.ordInf g = -(n : ℤ) → JvalG (gridSideF c R.k) (gridSideG c R.l) c f g ≠ 0



def CheckedMarks (R : SHead) (c : Cert) : Prop :=
  sideMarkOK (gridSideF c R.k) = true ∧ sideMarkOK (gridSideG c R.l) = true ∧
  (∃ bnd, bndOK c (gridSideF c R.k) (gridSideG c R.l) bnd = true) ∧
  Marked c (gridSideF c R.k) (gridSideG c R.l)

variable {R : SHead} {c : Cert} {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
  {m n : ℕ} {f g : RatFunc 𝕜}

theorem Ready.mark (h : Ready R c) (data : CheckedMarks R c)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ))
    {τ : 𝕜} (fr : RF.OrdGE τ 0 f) (gr : RF.OrdGE τ 0 g)
    (mf : IsMarkG R.k 2 ((R.k : ℤ) + 1) f τ) (mg : IsMarkG R.l 2 ((R.l : ℤ) + 1) g τ) :
    RF.OrdGE τ 0 (JvalG (gridSideF c R.k) (gridSideG c R.l) c f g) := by
  obtain ⟨sf,sg,⟨b,hb⟩,blk⟩ := data
  exact common_mark c _ _ h.wf h.left h.right sf sg b hb blk fr gr
      (fun l _ => sub_intCast_ne_zero_of_ordInf hm hf l.1)
      (fun l _ => sub_intCast_ne_zero_of_ordInf hn hg l.1)
      ((isMarkS_gridSideF ..).mpr mf) ((isMarkS_gridSideG ..).mpr mg)

variable [IsAlgClosed 𝕜]

theorem Ready.one (h : Ready R c) (data : CheckedMarks R c)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (cov : (srecLink R).covers m n)
    (fr : ∀ τ, RF.OrdGE τ 0 f) (gr : ∀ τ, RF.OrdGE τ 0 g)
    (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ)) {δ : 𝕜}
    (match' : ∀ τ, τ ≠ δ → (IsMarkG R.k 2 ((R.k : ℤ) + 1) f τ ↔ IsMarkG R.l 2 ((R.l : ℤ) + 1) g τ)) :
    False :=
  exclusion_onePoleG_grid c R.k R.l R.I R.J h.left h.right h.wf hm hn
    (h.pos hm hn cov).le fr gr hf hg (h.slack hm hn cov) match'
    (fun τ => h.mark data hm hn hf hg (fr τ) (gr τ)) (h.jne hm hn cov hf hg)

theorem Ready.two (h : Ready R c) (data : CheckedMarks R c)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (cov : (srecLink R).covers m n)
    (fr : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 f) (gr : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 g)
    (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ))
    (hf0 : RF.ordAt 0 f = -(m : ℤ)) (hg0 : RF.ordAt 0 g = -(n : ℤ))
    (match' : ∀ τ : 𝕜, τ ≠ 0 → (IsMarkG R.k 2 ((R.k : ℤ) + 1) f τ ↔ IsMarkG R.l 2 ((R.l : ℤ) + 1) g τ)) :
    False :=
  exclusion_twoPoleG_grid c R.k R.l R.I R.J h.left h.right h.wf hm hn
    (h.pos hm hn cov) fr gr hf hg hf0 hg0 (h.slack hm hn cov) match'
    (fun τ hτ => h.mark data hm hn hf hg (fr τ hτ) (gr τ hτ)) (h.jne hm hn cov hf hg)

open JSP773.TriC6 JSP773.TriC3 JSP773.TriF

structure Bundle where
  head : SHead
  cert : Cert
  grid : Grid
  r : ℕ
  u : ℕ
  v : ℕ
  bnd : ℕ
  rest : List (ℤ × ℤ)

def basic (a : Bundle) : Bool :=
  let R := a.head
  let c := a.cert
  let S := gridSideF c R.k
  let T := gridSideG c R.l
  sideOK S && sideOK T && certWFG c && certWFX c &&
    sideMarkOK S && sideMarkOK T && bndOK c S T a.bnd &&
    aligned (R.k-1) S && aligned (R.l-1) T && uniform c (R.k-1) (R.l-1) a.u a.v &&
    validGrid a.grid c.o a.r && c.jets.all (jetInv c) && certDescOK c

def checkMarks (a : Bundle) := sampleMarks a.grid a.cert a.head.k a.head.l a.r

def Checked (a : Bundle) : Prop := Ready a.head a.cert ∧ CheckedMarks a.head a.cert

lemma checked {a : Bundle} (hb : basic a = true) (hm : checkMarks a = true)
    (h : Ready a.head a.cert) : Checked a := by
  simp only [basic,Bool.and_eq_true,List.all_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,hx⟩,hms⟩,hmt⟩,hh⟩,ha⟩,hb⟩,hu⟩,hg⟩,hi⟩,_⟩ := hb
  exact ⟨h,hms,hmt,⟨a.bnd,hh⟩,marked hc hx hi hg ha hb hs ht hu hm⟩

lemma basic_data {a : Bundle} (hb : basic a=true) :
    sideOK (gridSideF a.cert a.head.k)=true ∧ sideOK (gridSideG a.cert a.head.l)=true ∧
    certWFG a.cert=true ∧ certDescOK a.cert=true := by
  simp only [basic,Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hd⟩ := hb
  exact ⟨hs,ht,hc,hd⟩

end JSP773.Sm
end

/- SmallPoint -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.DChain JSP773.TriC6 JSP773.TriC3 JSP773.TriF JSP773.TriC9

def pointTest (a : Bundle) : Bool :=
  let R := a.head
  let c := a.cert
  let S := gridSideF c R.k
  let T := gridSideG c R.l
  R.pt && decide (0<R.aD) && decide (0<R.I*R.aD+R.J*R.aN) &&
    ptSlackOKG c S T R.I R.J R.aN R.aD &&
    endsOKG c S T R.I R.J R.aN R.aD a.rest &&
    decide (ph (classPolyG c S T R.I R.J) R.aD R.aN ≠ 0)

lemma positive_pt {R : SHead} (hd : 0<R.aD) (hp : 0<R.I*R.aD+R.J*R.aN)
    {m n : ℕ} (hm : 1 ≤ m) (he : (n:ℤ)*R.aD=R.aN*m) :
    0<(m:ℤ)*R.I+(n:ℤ)*R.J := by
  have hm' : 0<(m:ℤ) := by exact_mod_cast hm
  apply lt_of_mul_lt_mul_right _ hd.le
  rw [zero_mul]
  exact lt_of_lt_of_eq (mul_pos hm' hp) (by linear_combination -R.J * he)

theorem point_ready {a : Bundle} (hb : basic a=true) (h : pointTest a=true) :
    Ready a.head a.cert := by
  obtain ⟨hs,ht,hg,hd⟩ := basic_data hb
  simp only [pointTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hpt,hD⟩,hpos⟩,hsl⟩,hend⟩,hmain⟩ := h
  refine ⟨hs,ht,hg,?_,?_,?_⟩
  · intro m n hm hn hc
    exact positive_pt hD hpos hm (srecLink_covers_pt hpt hc)
  · intro m n hm hn hc
    exact slackG_of_ptSlackOKG hg hsl hm (by rw [mul_comm a.head.aD];exact srecLink_covers_pt hpt hc)
  · intro 𝕜 _ _ m n hm hn hc f g hf hh
    exact JvalG_ne_zero_atPoint _ _ _ _ _ _ _ _ hs ht hg hd hD hsl hend hmain hm hn
      (by rw [mul_comm a.head.aD]; exact srecLink_covers_pt hpt hc) hf hh

end JSP773.Sm
end

/- SmallEdge -/
section
namespace JSP773.Sm
open JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriD JSP773.TriH JSP773.Pack

open JSP773.DChain JSP773.TriC6 JSP773.TriC3 JSP773.TriF JSP773.TriC9

structure Factor where
  cont : ℤ
  d : ℤ
  roots : List (ℤ × ℤ)
  poly : List ℤ

def intervalTest (a : Bundle) : Bool :=
  let R := a.head
  let c := a.cert
  let S := gridSideF c R.k
  let T := gridSideG c R.l
  let h := R.I*R.aD+R.J*R.aN
  let t := R.I*R.bD+R.J*R.bN
  decide (R.pt=false ∧ 0<R.aD ∧ 0<R.bD ∧ 0≤h ∧ 0≤t ∧ 0<h*R.bD+t*R.aD ∧ (R.op=false → 0<h)) &&
    slackOKG c S T R.aN R.aD R.bN R.bD R.I R.J &&
    (R.op || endsOKG c S T R.I R.J R.aN R.aD a.rest)

def rootTest (a : Bundle) : Bool :=
  let R := a.head
  let c := a.cert
  norootOKG c (gridSideF c R.k) (gridSideG c R.l) R.aN R.aD R.bN R.bD R.I R.J

def rationalTest (a : Bundle) (f : Factor) : Bool :=
  let R := a.head
  let c := a.cert
  norootRatOKG c (gridSideF c R.k) (gridSideG c R.l) R.aN R.aD R.bN R.bD R.I R.J
    f.cont f.roots f.poly f.d

theorem interval_ready {a : Bundle} (hb : basic a=true) (h : intervalTest a=true)
    (hx : rootTest a=true ∨ ∃ t, rationalTest a t=true) : Ready a.head a.cert := by
  obtain ⟨hs,ht,hg,hd⟩ := basic_data hb
  simp only [intervalTest,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨⟨⟨hpt,hD,hE,h1,h2,h3,h4⟩,hsl⟩,hend⟩ := h
  refine ⟨hs,ht,hg,?_,?_,?_⟩
  · intro m n hm hn hc
    obtain ⟨hl,hu,hn⟩ := srecLink_covers_iv hpt hc
    apply DCheck.endpoint_pos hD hE (by exact_mod_cast hm) hu hl h1 h2 h3
    intro he
    apply h4
    exact Bool.eq_false_iff.mpr (fun ho => hn ho he)
  · intro m n hm hn hc
    obtain ⟨hl,hu,_⟩ := srecLink_covers_iv hpt hc
    rw [mul_comm _ a.head.aD] at hl
    rw [mul_comm _ a.head.bD] at hu
    exact slackG_of_slackOKG hg hsl hm hl hu.le
  · intro 𝕜 _ _ m n hm hn hc f g hf hh
    obtain ⟨hl,hu,hne⟩ := srecLink_covers_iv hpt hc
    rw [mul_comm _ a.head.bD] at hu
    rcases hend with hop|he
    · have hlo := lt_of_le_of_ne hl (hne hop)
      rw [mul_comm _ a.head.aD] at hlo
      rcases hx with hr|⟨t,hr⟩
      · exact JvalG_ne_zero_interior _ _ _ _ _ _ _ _ _ hs ht hg hd hsl hr hm hn hlo hu hf hh
      · exact JvalG_ne_zero_interiorRat _ _ _ _ _ _ _ _ _ t.cont t.d t.roots t.poly
          hs ht hg hd hsl hr hm hn hlo hu hf hh
    · rw [mul_comm _ a.head.aD] at hl
      rcases hx with hr|⟨t,hr⟩
      · exact JvalG_ne_zero_leftClosed _ _ _ _ _ _ _ _ _ a.rest
          hs ht hg hd hsl hr he hm hn hl hu hf hh
      · exact JvalG_ne_zero_leftClosedRat _ _ _ _ _ _ _ _ _ t.cont t.d t.roots t.poly a.rest
          hs ht hg hd hsl hr he hm hn hl hu hf hh

end JSP773.Sm
end
