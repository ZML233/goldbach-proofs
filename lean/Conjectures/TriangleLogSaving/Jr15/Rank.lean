import Conjectures.TriangleLogSaving.Jr15.RankCert

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset

def entry3 (v : ℕ × ℕ) (j : ℕ) : ZMod 3 :=
  (if v.1.testBit j then 1 else 0) - (if v.2.testBit j then 1 else 0)

lemma plus3_ok (s t : ℕ × ℕ) (j : ℕ) :
    entry3 (plus3 s t) j = entry3 s j + entry3 t j := by
  simp only [entry3,plus3,minusBits,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  generalize s.1.testBit j = a
  generalize s.2.testBit j = b
  generalize t.1.testBit j = c
  generalize t.2.testBit j = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma combine3_ok (s : List ℕ) (j : ℕ) (h : s.Nodup) :
    entry3 (combine3 s) j = ∑ i ∈ s.toFinset, entry3 (key i) j := by
  induction s with
  | nil => simp [combine3,entry3]
  | cons r s ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp h
    rw [combine3,plus3_ok,ih hs,List.toFinset_cons,sum_insert (by simpa using hn)]

lemma dual_card {x : ℕ} (hx : x ∈ D) {j : ℕ} (hj : j < 505) :
    (∑ i ∈ C x, entry3 (key i) j) = if slot x = j then 1 else 0 := by
  obtain ⟨hn,hc,-⟩ := key_cert (mem_range.mp hx)
  rw [C,← combine3_ok _ _ hn,hc]
  by_cases h : slot x < 505
  · simp [entry3,h,Nat.testBit_two_pow]
  · simp [entry3,h,show slot x ≠ j by omega]

lemma key_small {i : ℕ} (hi : i < 4) : key i = (0,0) :=
  (show ∀ k : Fin 4, key k = (0,0) by decide +kernel) ⟨i,hi⟩

lemma row_filter {r : ℕ} (hr : r ∈ I) : D.filter (fun x => r ∈ C x) = R r := by
  ext x
  rw [mem_filter]
  exact ⟨fun h => (col_row h.1 h.2).2, row_col hr⟩

lemma col_filter {x : ℕ} (hx : x ∈ D) : I.filter (fun r => r ∈ C x) = C x := by
  ext r
  rw [mem_filter]
  exact ⟨And.right,fun h => ⟨col_subset hx h,h⟩⟩

section
variable {v : ℕ → ZMod 3} (h : ∀ r ∈ I, 4 ≤ r → (∑ x ∈ R r, v x) = 0)
include h

lemma chosen_zero {x : ℕ} (hx : x ∈ D) (hs : slot x < 505) : v x = 0 := by
  have e : (∑ i ∈ I, entry3 (key i) (slot x) * ∑ y ∈ R i, v y) = 0 := by
    apply sum_eq_zero
    intro i hi
    rcases lt_or_ge i 4 with h'|h'
    · simp [key_small h',entry3]
    · rw [h i hi h',mul_zero]
  have e' : (∑ i ∈ I, entry3 (key i) (slot x) * ∑ y ∈ R i, v y) =
      ∑ y ∈ D, (∑ i ∈ C y, entry3 (key i) (slot x)) * v y := by
    have e1 (i) (hi : i ∈ I) : entry3 (key i) (slot x) * ∑ y ∈ R i, v y =
        ∑ y ∈ D, if i ∈ C y then entry3 (key i) (slot x) * v y else 0 := by
      rw [← sum_filter,row_filter hi,mul_sum]
    have e2 (y) (hy : y ∈ D) : (∑ i ∈ C y, entry3 (key i) (slot x)) * v y =
        ∑ i ∈ I, if i ∈ C y then entry3 (key i) (slot x) * v y else 0 := by
      rw [← sum_filter,col_filter hy,sum_mul]
    rw [sum_congr rfl e1,sum_congr rfl e2,sum_comm]
  rw [e',sum_eq_single_of_mem x hx] at e
  · rwa [dual_card hx hs,ite_eq_left rfl,one_mul] at e
  · intro y hy hne
    rw [dual_card hy hs,ite_eq_right,zero_mul]
    intro he
    have h1 := (key_cert (mem_range.mp hy)).2.2 (he ▸ hs)
    have h2 := (key_cert (mem_range.mp hx)).2.2 hs
    rw [he,h2] at h1
    exact hne h1.symm

lemma mod_rank (n : ℕ) : ∀ x ∈ D, turn x < n → v x = 0 := by
  induction n with
  | zero => intro x _ hx; omega
  | succ n ih =>
    intro x hx hn
    rcases turn_cert (mem_range.mp hx) with hs|⟨⟨h1,h2⟩,hl,hm,ho⟩
    · exact chosen_zero h hx hs
    have hu : via x ∈ I := mem_range.mpr h2
    obtain ⟨S,hS,hz,hxS,hr⟩ : ∃ S ⊆ R (via x), (∑ y ∈ S, v y) = 0 ∧ x ∉ S ∧
        ∀ y ∈ R (via x), y ∉ S → y = x ∨ turn y < turn x := by
      rcases hl with hl|⟨h3,h4,h5,h6⟩
      · refine ⟨∅,empty_subset _,sum_empty,notMem_empty _,fun y hy _ => ?_⟩
        rcases ho y (row_mem.mp hy) with h|h|h
        · exact .inl h
        · exact (h.1 hl).elim
        · exact .inr h
      · refine ⟨R (less x),?_,h _ (mem_range.mpr h4) h3,?_,fun y hy hn => ?_⟩
        · intro y hy
          rw [← bit] at hy ⊢
          rw [← h5,Nat.testBit_and,Bool.and_eq_true] at hy
          exact hy.2
        · rw [← bit,h6]
          exact Bool.false_ne_true
        · rcases ho y (row_mem.mp hy) with h|h|h
          · exact .inl h
          · exact (hn ((bit _ _).mp h.2)).elim
          · exact .inr h
    have hd := sum_sdiff (f := v) hS
    rw [hz,h _ hu h1,add_zero,sum_eq_single_of_mem x (mem_sdiff.mpr ⟨(bit _ _).mp hm,hxS⟩)] at hd
    · exact hd
    · intro y hy hne
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      exact ih y (row_col hu hy).1 (by have := (hr y hy hy').resolve_left hne; omega)

end

/- The incidence matrix without the first four rows. -/
def incidence : Matrix (Fin 2958) (Fin 2958) ℤ :=
  Matrix.of fun r x => if x.val ∈ R (r.val + 4) then 1 else 0

lemma incidence_sum {S : Type} [CommRing S] (v : ℕ → S) (r : Fin 2958) :
    (incidence.map (fun z => (z : S))).mulVec (fun x => v x.val) r =
      ∑ x ∈ R (r.val + 4), v x := by
  have hr : r.val + 4 ∈ I := mem_range.mpr (by omega)
  have e : (incidence.map (fun z => (z : S))).mulVec (fun x => v x.val) r =
      ∑ x : Fin 2958, (fun y : ℕ => if y ∈ R (r.val + 4) then v y else 0) x.val := by
    unfold Matrix.mulVec dotProduct
    apply sum_congr rfl
    intro x _
    simp only [incidence,Matrix.map_apply,Matrix.of_apply]
    split_ifs <;> simp
  rw [e,Fin.sum_univ_eq_sum_range (fun y : ℕ => if y ∈ R (r.val + 4) then v y else 0),
    sum_ite_mem,inter_eq_right.mpr (show R (r.val + 4) ⊆ range 2958 from row_subset hr)]

lemma incidence_det : incidence.det ≠ 0 := by
  intro h0
  have hm : (incidence.map (fun z => (z : ZMod 3))).det = 0 := by
    rw [← Int.cast_det,h0,Int.cast_zero]
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨w,hw,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hm
  apply hw
  let v : ℕ → ZMod 3 := fun n => if h : n < 2958 then w ⟨n,h⟩ else 0
  have hv : (fun x : Fin 2958 => v x.val) = w := by
    funext x
    simp [v]
  have hs : ∀ r ∈ I, 4 ≤ r → (∑ x ∈ R r, v x) = 0 := by
    intro r hr h4
    have := incidence_sum v ⟨r-4,by have := mem_range.mp hr; omega⟩
    rw [hv,he] at this
    simpa [Nat.sub_add_cancel h4] using this.symm
  rw [← hv]
  funext x
  exact mod_rank hs _ x.val (mem_range.mpr x.isLt) (Nat.lt_succ_self _)

/- All rows but the four input rows determine the points of a tile. -/
lemma local_rank (d : ℕ → ℝ)
    (h : ∀ i ∈ I, 4 ≤ i → (∑ x ∈ R i, d x) = 0) :
    ∀ x ∈ D, d x = 0 := by
  have hu : (incidence.map (fun z => (z : ℝ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast incidence_det
  have he : (incidence.map (fun z => (z : ℝ))).mulVec (fun x => d x.val) = 0 := by
    funext r
    rw [incidence_sum]
    exact h _ (mem_range.mpr (by omega)) (by omega)
  have hv : (fun x : Fin 2958 => d x.val) = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hu
    rw [he,Matrix.mulVec_zero]
  intro x hx
  exact congrFun hv ⟨x,mem_range.mp hx⟩

end TLS09.J15
