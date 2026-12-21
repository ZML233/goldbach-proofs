import Conjectures.Goldbach.FctBalanced.DyadSquare

/-
SPDX-License-Identifier: Apache-2.0
The local inequality at two, obtained by summing over the fibre.
-/
noncomputable section
namespace SquareProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Finset

variable {p : Nat.Primes} {Y i : PadicAlgCl p.val} {x y n : ℝ}
    (u : Entry Y x y n) (hi : i^2 = -1) (hp : p.val = 2)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 1) (h3 : VExact p.val (3 : PadicAlgCl p.val) 0)
include u hi hp h2 h3

section
variable {a e : PadicAlgCl p.val} (v : Point Y a e)
include v

lemma high (hn : 0 < n) : Net p (mark i a e) (pole n) := by
  have ha := val v.nz
  have hA := val (v.ne u.cube.val.ne).1
  have hB := val (v.ne u.cube.val.ne).2
  rcases lt_trichotomy (padVal a) (1/2) with h|h|h
  · linarith [(below u v h2 h3 ha hA hB h).2.1]
  · rw [h] at ha
    linarith [(middle u v h2 h3 ha hA hB).1]
  obtain ⟨hk,hb,_,hh⟩ := above u v h2 h3 ha hA hB h
  rw [hk] at hA
  rw [hb] at hB
  exact at_pole u v hi hp h2 h3 ha hA hB hn hh

lemma cube (hy : 0 < y) : Net p (mark i a e) (score (padVal a) (padVal (A a))) := by
  have ha := val v.nz
  have hA := val (v.ne u.cube.val.ne).1
  have hB := val (v.ne u.cube.val.ne).2
  rcases lt_trichotomy (padVal a) (1/2) with h|h|h
  · obtain ⟨hk,_,hh⟩ := below u v h2 h3 ha hA hB h
    rw [hk] at hA ⊢
    rcases hh with g|g
    · linarith [g.2.1]
    exact at_low u v hi hp h2 ha hA g.2
  · rw [h] at ha ⊢
    rcases (middle u v h2 h3 ha hA hB).2 with g|g
    · linarith [g.2.2]
    exact at_mid u v hi hp h2 ha hA g.2
  linarith [(above u v h2 h3 ha hA hB h).2.2.1,(u.at_y hy).2]

lemma square (hx : 2 ≤ x) : Net p (mark i a e) ((3*padVal a-2)/7) := by
  obtain ⟨hy,hn⟩ := u.at_x (by linarith)
  have ha := val v.nz
  have hA := val (v.ne u.cube.val.ne).1
  have hB := val (v.ne u.cube.val.ne).2
  rcases lt_trichotomy (padVal a) (1/2) with h|h|h
  · obtain ⟨hk,_,hh⟩ := below u v h2 h3 ha hA hB h
    rcases hh with ⟨ha',_,hb⟩|g
    · rw [ha'] at ha ⊢
      rw [show padVal (A a)=0 by linarith] at hA
      rw [hb] at hB
      exact (square_unit (p:=p) u v hi hp h2 ha hA hB hx hn).mono (by norm_num)
    linarith [g.1]
  · rw [h] at ha ⊢
    rcases (middle u v h2 h3 ha hA hB).2 with ⟨hk,hb,_⟩|g
    · rw [hk] at hA
      rw [hb] at hB
      exact (square_half (p:=p) u v hi hp h2 h3 ha hA hB hx hn).mono (by norm_num)
    linarith [g.1]
  linarith [(above u v h2 h3 ha hA hB h).2.2.1]
end

lemma total {a e : Index → PadicAlgCl p.val} (f : Family Y a e)
    (he : 2 ≤ x ∨ 0 < y ∨ 0 < n) :
    Earnings p (fun j => mark i (a j) (e j))
      (0.09266*y - 12/7 - (if n=11 then 3/7 else 0)) := by
  rcases he with hx|hy|hn
  · obtain ⟨hy,hn⟩ := u.at_x (by linarith)
    refine ⟨fun j => (3*padVal (a j)-2)/7,fun j => square u hi hp h2 h3 (f.pt j) hx,?_⟩
    rw [← sum_div,sum_sub_distrib,← mul_sum,prod_constant u f h2 h3]
    norm_num [Index,hy,hn]
  · refine ⟨fun j => score (padVal (a j)) (padVal (A (a j))),
      fun j => cube u hi hp h2 h3 (f.pt j) hy,?_⟩
    simp only [score,sum_sub_distrib,← mul_sum,prod_A u f h2,neg_product u f hy h2 h3 (.inl rfl)]
    norm_num [Index,(u.at_y hy).2]
    linarith
  refine ⟨fun _ => pole n,fun j => high u hi hp h2 h3 (f.pt j) hn,?_⟩
  norm_num [Index,(u.at_n hn).2,pole]
  split <;> norm_num

end SquareProfile.Dyad
end
