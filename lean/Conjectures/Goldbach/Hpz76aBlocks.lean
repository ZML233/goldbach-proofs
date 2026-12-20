import Mathlib
import Conjectures.Goldbach.Hpz76aPeriod
import Conjectures.Goldbach.Hpz76aMoments

/- L-goldbach-hpz76a-blocks. Use the verified one-period count and the
   first conclusion of the verified two-moment bound. All sums here count
   ordered choices, including a pair consisting of the same choice twice. -/
namespace Hpz76aBlocks

open Finset

private lemma shift (n L : ℕ) (f : ℕ → ℕ) :
    (∑ i : Fin L, f (n+i.val)) = ∑ x ∈ Ico n (n+L), f x := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact Fin.sum_univ_eq_sum_range (fun j => f (n+j)) L

private lemma many (P : Finset ℕ) (F : ℕ → Finset ℕ) (n k : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ F p ⊆ range p) :
    let D := ∏ p ∈ P, p
    (∑ i : Fin (k*D), if ∀ p ∈ P, (2*(n+i.val)) % p ∉ F p then 1 else 0) =
      k * ∏ p ∈ P, (p - (F p).card) := by
  classical
  intro D
  let g := fun x : ℕ => if ∀ p ∈ P, (2*x) % p ∉ F p then 1 else 0
  change (∑ i : Fin (k*D), g (n+i.val)) = _
  rw [shift n (k*D) g]
  induction k with
  | zero => simp
  | succ k ih =>
    have he : (∑ x ∈ Ico (n+k*D) (n+k*D+D), g x) = ∏ p ∈ P, (p - (F p).card) := by
      have h := Conjectures.Goldbach.Hpz76aPeriod P F (n+k*D) hp
      dsimp only at h
      rw [card_filter] at h
      exact h
    rw [Nat.succ_mul, ← add_assoc, ← sum_Ico_consecutive g
      (Nat.le_add_right n (k*D)) (Nat.le_add_right (n+k*D) D), ih, he, Nat.succ_mul]

private lemma survive {s p x j : ℕ} (hp : Nat.Prime p) (hs : s+p < 2*x)
    (hq : Nat.Prime (2*(x+j)-s)) :
    (2*x) % p ≠ (s+p-(2*j) % p) % p := by
  intro he
  have hr : (2*j) % p < p := Nat.mod_lt _ hp.pos
  have ha : 2*x + 2*j ≡ s+p-(2*j) % p + (2*j) % p [MOD p] :=
    Nat.ModEq.add (show 2*x ≡ s+p-(2*j) % p [MOD p] from he) (Nat.mod_modEq _ _).symm
  rw [Nat.sub_add_cancel (by omega : (2*j) % p ≤ s+p), ← Nat.mul_add] at ha
  have hb : s ≡ 2*(x+j) [MOD p] := (Nat.modEq_add_modulus_iff.mp ha).symm
  have hd := hb.dvd'
  rcases hq.eq_one_or_self_of_dvd p hd with hh | hh
  · exact hp.ne_one hh
  · omega

end Hpz76aBlocks

open Finset Hpz76aBlocks

theorem Conjectures.Goldbach.Hpz76aBlocks : (by
  classical
  exact
    ∀ (P S : Finset ℕ) (n h k : ℕ),
      (∀ p ∈ P, Nat.Prime p ∧ 2 < p) → (∀ s ∈ S, Nat.Prime s) →
      (∀ s ∈ S, ∀ p ∈ P, s+p < 2*n) →
      let T := S ×ˢ Finset.range h
      let m := T.card
      2 ≤ m →
      let D := ∏ p ∈ P, p
      let A := m * ∏ p ∈ P, (p-1)
      let R := fun (t : ℕ × ℕ) (p : ℕ) => (t.1+p-(2*t.2) % p) % p
      let B := ∑ t ∈ T, ∑ u ∈ T, ∏ p ∈ P, (if R t p = R u p then p-1 else p-2)
      let Z := ((Finset.Ico n (n+k*D)).filter fun x =>
        ∀ s ∈ S, ∀ j < h, ¬ Nat.Prime (2*(x+j)-s)).card
      k*(m*D+B) ≤ m*Z + k*(m+1)*A) := by
  classical
  intro P S n h k hp _hs hgap T m hm D A R B Z
  let good := fun (x : ℕ) (t : ℕ × ℕ) => ∀ p ∈ P, (2*x) % p ≠ R t p
  let a := fun (i : Fin (k*D)) (t : ℕ × ℕ) => if good (n+i.val) t then 1 else 0
  let c := fun i : Fin (k*D) => ∑ t ∈ T, a i t
  have hR (t : ℕ × ℕ) (p : ℕ) (hP : p ∈ P) : R t p ∈ range p :=
    mem_range.mpr (Nat.mod_lt _ (hp p hP).1.pos)
  have single (t : ℕ × ℕ) : (∑ i, a i t) = k * ∏ p ∈ P, (p-1) := by
    have hf : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ ({R t p} : Finset ℕ) ⊆ range p := by
      intro p hP
      exact ⟨(hp p hP).1, (hp p hP).2, singleton_subset_iff.mpr (hR t p hP)⟩
    simpa only [a, good, D, mem_singleton, card_singleton, ne_eq] using
      many P (fun p => {R t p}) n k hf
  have pair (t u : ℕ × ℕ) :
      (∑ i, a i t * a i u) = k * ∏ p ∈ P, (if R t p = R u p then p-1 else p-2) := by
    let f := fun p => ({R t p, R u p} : Finset ℕ)
    have hf : ∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ f p ⊆ range p := by
      intro p hP
      refine ⟨(hp p hP).1, (hp p hP).2, ?_⟩
      exact insert_subset (hR t p hP) (singleton_subset_iff.mpr (hR u p hP))
    refine Eq.trans ?_ ((many P f n k hf).trans ?_)
    · apply sum_congr rfl
      intro i _
      have hi : (∀ p ∈ P, (2*(n+i.val)) % p ∉ f p) ↔
          good (n+i.val) t ∧ good (n+i.val) u := by
        simp only [f, good, mem_insert, mem_singleton, not_or, forall_and, ne_eq]
      simp only [hi, a]
      by_cases ht : good (n+i.val) t <;> simp [ht]
    · apply congrArg (k * ·)
      apply prod_congr rfl
      intro p _
      by_cases he : R t p = R u p
      · simp [f, he]
      · simp [he, show (f p).card = 2 from card_pair_eq_two_iff.mpr he]
  have hA : (∑ i, c i) = k*A := by
    unfold c
    rw [sum_comm]
    simp only [single, sum_const, smul_eq_mul, A, m]
    ring
  have hB : (∑ i, (c i)^2) = k*B := by
    unfold c
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    unfold B
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun u _ => pair t u
  have hc (i : Fin (k*D)) : c i ≤ m := by
    calc
      c i ≤ ∑ _ ∈ T, 1 := sum_le_sum fun t _ => by unfold a; split <;> simp
      _ = m := by simp [m]
  have hZ : (univ.filter fun i => c i = 0).card ≤ Z := by
    unfold Z
    rw [card_filter, card_filter, ← shift n (k*D)]
    apply sum_le_sum
    intro i _
    split
    · rename_i hi
      have miss : ∀ s ∈ S, ∀ j < h, ¬ Nat.Prime (2*(n+i.val+j)-s) := by
        intro s hs j hj hq
        have ok : good (n+i.val) (s,j) := by
          intro p hP
          have := hgap s hs p hP
          exact survive (hp p hP).1 (by omega) hq
        have hmem : (s,j) ∈ T := mem_product.mpr ⟨hs, mem_range.mpr hj⟩
        have hle : a i (s,j) ≤ c i := single_le_sum (f := a i) (fun _ _ => Nat.zero_le _) hmem
        simp [a, ok, hi] at hle
      split
      · exact le_rfl
      · contradiction
    · exact Nat.zero_le _
  have hM := (Conjectures.Goldbach.Hpz76aMoments (k*D) m c hm hc).1
  rw [hA, hB] at hM
  calc
    k*(m*D+B) = m*(k*D)+k*B := by ring
    _ ≤ m*(univ.filter fun i => c i = 0).card + (m+1)*(k*A) := hM
    _ ≤ m*Z + (m+1)*(k*A) := Nat.add_le_add_right (Nat.mul_le_mul_left _ hZ) _
    _ = m*Z + k*(m+1)*A := by ring
