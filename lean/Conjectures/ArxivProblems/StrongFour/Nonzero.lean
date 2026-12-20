import Conjectures.ArxivProblems.StrongFour.Summation

namespace FourBlocks
open Finset Function
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

variable {V : Type} [DecidableEq V] [Fintype V]

lemma two_cells : (∑ c, ∑ d, ∑ r, ∑ s, cell 3 r s * cell 3 c d) = 4 := by
  simp only [← sum_mul,cell_sum,← mul_sum]
  decide +kernel

lemma unlink {i j : V} {M : Edges V} (hne : i ≠ j) (hi : deg M i = 0) (hj : deg M j = 0)
    (he : (i,j) ∉ M) (a b : V → ℕ)
    (hai : a i = 1) (haj : a j = 1) (hbi : b i = 3) (hbj : b j = 3)
    (ho : ∀ k, k ≠ i → k ≠ j → b k = a k) :
    total (isolated M b) = 4 * total (isolated (insert (i,j) M) a) := by
  rw [← total_smul]
  apply two_slot_total hne
  intro x y
  have hout : outside i j M b x y = outside i j M a x y := by
    unfold outside
    congr 1
    refine prod_congr rfl fun k hk => ?_
    rw [ho k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  have h₁ : along j (along i (isolated M b)) x y =
      (∑ c, ∑ d, ∑ r, ∑ s, cell 3 r s * cell 3 c d) * outside i j M a x y := by
    change (∑ c, ∑ d, ∑ r, ∑ s, isolated M b (pin i j x r c) (pin i j y s d)) = _
    simp only [isolated_pin hne hi hj, hbi, hbj, hout, sum_mul]
  have h₂ : along j (along i (isolated (insert (i,j) M) a)) x y =
      (∑ c, ∑ d, ∑ r, ∑ s, cell 1 r s * cell 1 c d * link r s c d) *
        outside i j M a x y := by
    change (∑ c, ∑ d, ∑ r, ∑ s, isolated (insert (i,j) M) a
      (pin i j x r c) (pin i j y s d)) = _
    simp only [insert_pin hne hi hj he, hai, haj, sum_mul]
  have scale (D : Form V) : along j (along i (fun x y => 4 * D x y)) x y =
      4 * along j (along i D) x y := by simp only [along, mul_sum]
  rw [h₁, scale, h₂, two_cells, link_sum, one_mul]

theorem isolated_ne {M : Edges V} (hm : Clean M) (a : V → ℕ)
    (ha : ∀ i, a i + 2 * deg M i = 3) : total (isolated M a) ≠ 0 := by
  induction M using Finset.induction_on generalizing a with
  | empty =>
    have he : a = fun _ => 3 := by funext i; simpa [deg] using ha i
    rw [he, empty_total]
    exact pow_ne_zero _ (by decide)
  | @insert e M he ih =>
    obtain ⟨i,j⟩ := e
    have hne : i ≠ j := hm _ (mem_insert_self ..)
    have h₁ := ha i
    have h₂ := ha j
    rw [deg_ins he, show hit (i,j) i = 1 from hit_fst _] at h₁
    rw [deg_ins he, show hit (i,j) j = 1 from hit_snd _] at h₂
    have hi : deg M i = 0 := by omega
    have hj : deg M j = 0 := by omega
    let b (k : V) := if k = i ∨ k = j then 3 else a k
    have hb (k : V) : b k + 2 * deg M k = 3 := by
      by_cases h : k = i
      · subst k
        simp [b,hi]
      by_cases g : k = j
      · subst k
        simp [b,hj]
      simpa [b,h,g,deg_ins he,hit] using ha k
    have hn := ih (hm.sub (subset_insert ..)) b hb
    rw [unlink hne hi hj he a b (by omega) (by omega) (by simp [b])
      (by simp [b]) (fun k hk h' => by simp [b,hk,h'])] at hn
    exact right_ne_zero_of_mul hn

theorem network_ne {M U : Edges V} {a : V → ℕ} (hm : Clean M)
    (hu : Clean U) (hc : Covered M U) (hb : Balanced M U a) :
    test (network M U a) ≠ 0 := by
  apply reduce_rails hm hu hc hb
  intro b h
  rw [isolated_eq]
  exact isolated_ne hm b fun i => by simpa [deg] using h i

end FourBlocks
