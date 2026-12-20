import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Quota
import Mathlib.Data.Nat.ModEq

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

/-- A fixed multiple of the period is reserved for every label. Thus all
labels in a payload see the same translation, also across a wrap. -/
def waitFor (D k v : ℕ) := D - k % D + (qSize*v) % D
def cell (D k v : ℕ) :=
  black (waitFor D k v) ++ pulse ++ black (4102*D-(waitFor D k v+packSize))
def payload (D k : ℕ) (l : List ℕ) := l.flatMap (cell D k)

theorem wait_bound {D : ℕ} (hD : qSize ≤ D) (k v : ℕ) :
    waitFor D k v + packSize ≤ 4102*D := by
  have hd : 0 < D := lt_of_lt_of_le (by unfold qSize; decide) hD
  have := Nat.mod_lt (qSize*v) hd
  unfold waitFor packSize
  unfold qSize at hD
  omega

theorem cell_length {D : ℕ} (hD : qSize ≤ D) (k v : ℕ) :
    (cell D k v).length = 4102*D := by
  rw [cell, List.length_append, List.length_append, black_length, pulse_length, black_length]
  exact Nat.add_sub_of_le (wait_bound hD k v)

theorem payload_length {D : ℕ} (hD : qSize ≤ D) (k : ℕ) (l : List ℕ) :
    (payload D k l).length = l.length*(4102*D) := by
  induction l with
  | nil => simp [payload]
  | cons a l ih =>
    rw [show payload D k (a::l) = cell D k a ++ payload D k l by rfl,
      List.length_append, cell_length hD, ih, List.length_cons, Nat.succ_mul l.length, Nat.add_comm]

theorem cell_place {P D k i j : ℕ} (hd : D = qSize*P) (hD : qSize ≤ D)
    (he : i ≡ k+qSize*j [MOD D]) (v : ℕ) :
    (i+waitFor D k v) % D = qSize*((j+v) % P) := by
  have hp : 0 < D := lt_of_lt_of_le (by unfold qSize; decide) hD
  have h₀ : (k+(D-k % D)) % D = 0 := by
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.mod_lt k hp).le, Nat.mod_self]
  unfold waitFor
  rw [show (i+_) % D = (k+qSize*j+(D-k % D + qSize*v % D)) % D from
    he.add_right (D-k % D+qSize*v % D),
    show k+qSize*j+(D-k % D+qSize*v % D) =
      k+(D-k % D) + (qSize*j + qSize*v % D) by omega,
    ← Nat.mod_add_mod, h₀, Nat.zero_add, Nat.add_mod_mod, ← Nat.mul_add,
    hd, Nat.mul_mod_mul_left]

theorem payload_chain {P D k i j : ℕ} (hd : D = qSize*P) (hD : qSize ≤ D)
    (he : i ≡ k+qSize*j [MOD D]) (l : List ℕ) :
    Chain D i (payload D k l) (shift P j l) := by
  induction l generalizing i with
  | nil => exact .nil _
  | cons v l ih =>
    have hc : Chain D i (cell D k v) [(j+v) % P] := by
      unfold cell
      apply Chain.join _ (Chain.pad _ _)
      exact (Chain.pad _ _).append (Chunk.single (.packet (by
        rw [black_length]; exact cell_place hd hD he _)))
    have hh : i+(cell D k v).length ≡ k+qSize*j [MOD D] := by
      rw [cell_length hD, Nat.add_mul_modulus_modEq_iff]; exact he
    exact hc.append (ih hh)

theorem black_count (n : ℕ) : (black n).count true = 0 := by simp [black, List.count_replicate]

theorem group_count (n : ℕ) : (copies n group32).count true = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies.last, List.count_append, ih, group32, List.count_cons, black_count]
    rfl

theorem dummy_chain {D i : ℕ} (h : i % 32 = 3) (n : ℕ) :
    Chain D i (copies n group32) [] := by
  induction n generalizing i with
  | zero => exact .nil _
  | succ n ih =>
    rw [copies.succ]
    have hg : Chain D i group32 [] :=
      .cons (.dummy h) (Chain.pad _ 31)
    exact hg.join (ih (by rw [group_length]; omega))

def extras (k n : ℕ) := black (35 - k % 32) ++ copies n group32

theorem extras_chain {D i k : ℕ} (h : i % 32 = k % 32) (n : ℕ) :
    Chain D i (extras k n) [] :=
  (Chain.pad _ _).join (dummy_chain (by rw [black_length]; omega) n)

def page (D k m n : ℕ) (pre : Word) (l : List ℕ) :=
  let body := pre ++ payload D (k+pre.length) l
  let padded := body ++ extras (k+body.length) (n-body.count true)
  padded ++ black (m-padded.length)

def Content (D i : ℕ) (pre a : Word) (l : List ℕ) : Prop :=
  ∃ r, a = pre++r ∧ Chain D (i+pre.length) r l

structure Page (D i m n : ℕ) (pre a : Word) (l : List ℕ) : Prop where
  size : a.length = m
  count : a.count true = n
  first : ∃ tail, a = false::tail
  last : ∃ front, a = front++[false]
  form : Form Writer i a
  body : Content D i pre a l

theorem make_page {P D i k j t R c u : ℕ} {pre : Word} {l : List ℕ}
    (hd : D = qSize*P) (hD : qSize ≤ D) (ha : 32 ∣ D) (hq : Quota t R c)
    (h32 : i % 32 = k % 32) (he : l ≠ [] → i ≡ k+qSize*j [MOD D])
    (hp : Form Writer i pre) (hf : ∃ tail, pre = false::tail)
    (hl : pre.length + l.length*(4102*D) ≤ R)
    (hz : 128*c ≤ u → pre = [false] ∧ l = []) :
    Page D i (slots t c u) (load R c u) pre (page D k (slots t c u) (load R c u) pre l)
      (shift P j l) := by
  let m := slots t c u
  let n := load R c u
  let a := payload D (k+pre.length) l
  let b := pre++a
  let d := extras (k+b.length) (n-b.count true)
  let e := b++d
  have hb : b.length ≤ R := by
    rw [show b = pre++a from rfl, List.length_append, payload_length hD]
    exact hl
  have hc : b.count true ≤ n := by
    rcases hq.load_bound u with ⟨_,h,_⟩ | ⟨h,_⟩
    · exact le_trans List.count_le_length (le_trans hb h)
    · obtain ⟨h₁,h₂⟩ := hz h
      simp [b,a,h₁,h₂,payload]
  have hg : e.length < m := by
    have hn : n ≤ 3*R := hq.load_le u
    have := hq.big
    have := hq.scale
    unfold e d extras m slots
    simp only [List.length_append, black_length, copies.length, group_length]
    omega
  have hca : Chain D (i+pre.length) a (shift P j l) := by
    by_cases h : l = []
    · subst l; exact .nil _
    apply payload_chain hd hD
    rw [show k+pre.length+qSize*j=k+qSize*j+pre.length by omega]
    exact (he h).add_right _
  have hd' : Chain D (i+pre.length+a.length) d [] :=
    extras_chain (by unfold b; rw [List.length_append]; omega) _
  have hchain : Chain D (i+pre.length) (a++d++black (m-e.length)) (shift P j l) :=
    (hca.join hd').join (Chain.pad _ _)
  have eq : page D k m n pre l = pre ++ (a++d++black (m-e.length)) := by
    change e ++ black (m-e.length) = _
    unfold e b
    simp only [List.append_assoc]
  refine ⟨?_,?_,?_,?_,?_,⟨_,eq,hchain⟩⟩
  · change (e++black (m-e.length)).length = m
    rw [List.length_append, black_length]; omega
  · change (e++black (m-e.length)).count true = n
    unfold e d extras
    simp only [List.count_append, black_count, group_count]
    omega
  · obtain ⟨tail, ht⟩ := hf
    change ∃ _, page D k m n pre l = _
    rw [eq, ht]
    exact ⟨_,rfl⟩
  · refine ⟨e ++ black (m-e.length-1), ?_⟩
    change e ++ black (m-e.length) = _
    rw [List.append_assoc e (black _) [false], show [false] = List.replicate 1 false from rfl]
    unfold black
    rw [List.replicate_append_replicate, Nat.sub_add_cancel (by omega)]
  · change Form Writer i (page D k m n pre l)
    rw [eq]
    exact Form.add.mpr ⟨hp,hchain.form ha⟩

end ThreePCP
