import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Sweep

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

theorem replicate_prim {α : Type} [Primcodable α] : Primrec₂ (@List.replicate α) := by
  refine (Primrec.nat_iterate (α:=ℕ × α) (h:=fun a u => a.2 :: u) .fst (.const [])
    (Primrec.list_cons.comp (Primrec.snd.comp .fst) .snd).to₂).of_eq ?_
  rintro ⟨n, a⟩
  change (List.cons a)^[n] [] = List.replicate n a
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ]

theorem copies_prim {α : Type} [Primcodable α] : Primrec₂ (@copies α) :=
  (Primrec.list_flatten.comp (replicate_prim.comp .fst .snd)).to₂

theorem pow2_prim : Primrec (fun n : ℕ => 2^n) := by
  refine (Primrec.nat_iterate (h:=fun _ a => a*2) .id (.const 1)
    (Primrec.nat_mul.comp .snd (.const 2)).to₂).of_eq ?_
  intro n
  change (fun a : ℕ => a*2)^[n] 1 = 2^n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]

def seed (K x : ℕ) := Affine.dataWord 0 (K * 2^x + 1)

theorem seed_prim (K : ℕ) : Primrec (seed K) :=
  Primrec.list_append.comp
    (copies_prim.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const K) pow2_prim) (.const 1))
      (.const (Affine.token 0 1 1))) (.const (Affine.token 0 2 1))

theorem seed_small (K x : ℕ) {v : ℕ} (h : v ∈ seed K x) : v < 10 := by
  simp only [seed, Affine.dataWord, copies, List.mem_append, List.mem_flatten, List.mem_replicate,
    Affine.token, List.mem_cons] at h
  rcases h with ⟨l, ⟨_, rfl⟩, e⟩ | e
  · simp only [List.mem_cons, List.mem_replicate] at e
    omega
  · omega

def Tiles := List (List Bool × List Bool)

def solves (P : List (List Bool × List Bool)) : Prop :=
  P.length = 3 ∧ ∃ I : List ℕ, I ≠ [] ∧ (∀ i ∈ I, i < P.length) ∧
    (I.flatMap fun i => (P.getD i ([],[])).1) = (I.flatMap fun i => (P.getD i ([],[])).2)

theorem from_loom
    (build : ∀ L : Loom, 10 ≤ L.p → L.target < L.p →
      ∃ f : List ℕ → List (List Bool × List Bool), Computable f ∧
        ∀ w, (∀ v ∈ w, v < L.p) → (solves (f w) ↔ L.Reaches 0 w)) :
    ¬ComputablePred solves := by
  obtain ⟨A, K, h⟩ := Search.universal
  have hp : 10 ≤ A.loom.p := by change 10 ≤ 10*A.m; have := A.pos; omega
  obtain ⟨f, hc, he⟩ := build A.loom hp (by change 6 < A.loom.p; omega)
  apply reduce (hc.comp (seed_prim K).to_comp)
  intro x
  exact (he _ (fun _ hv => lt_of_lt_of_le (seed_small K x hv) hp)).trans
    ((A.simulate _ 0).trans (h x))

end ThreePCP
