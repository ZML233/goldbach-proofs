import Conjectures.Goldbach.FctBalanced.Entries

/-
SPDX-License-Identifier: Apache-2.0
Arithmetic input for the square profile. Signed lifts allow either
order of the two powers and normalize their difference to be positive.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OrderTriple

def parameter (K : Type*) [Field K] (X Y : ℤ) : K := -(Y:K)/((X:K)-Y)

variable {p : ℕ} [Fact p.Prime] {t u v y : ℕ} {X Y : ℤ}

lemma quotient {a b : PadicAlgCl p} (ht : 0 < t) (hu : 0 < u) (hc : t.Coprime u)
    (ha : JExact a (u.factorization p) ((u.factorization p:ℝ)-1))
    (hb : JExact b (t.factorization p) ((t.factorization p:ℝ)-1))
    (ha' : ¬p ∣ u → JExact a 0 0) (hb' : ¬p ∣ t → JExact b 0 0) :
    JExact (a/b) ((u.factorization p:ℝ)-t.factorization p)
      ((u.factorization p:ℝ)-t.factorization p-toll ((u.factorization p:ℝ)-t.factorization p)) := by
  unfold toll
  split
  next h =>
    have he : u.factorization p = t.factorization p := by exact_mod_cast sub_eq_zero.mp h
    have hp := Fact.out (p:=p.Prime)
    have hv : ¬p ∣ u := by
      intro hd
      have h₁ := hp.factorization_pos_of_dvd hu.ne' hd
      rw [he,vanishes (cop_not hc.symm hd)] at h₁
      omega
    have hw : ¬p ∣ t := by
      intro hd
      have h₁ := hp.factorization_pos_of_dvd ht.ne' hd
      rw [← he,vanishes hv] at h₁
      omega
    simp only [h,sub_zero]
    simpa using (ha' hv).div (hb' hw)
  exact ha.div_loss hb

lemma even_term (g : Signed t u v X Y) (fv : Full 2 v) (hp : p=2) :
    2 ≤ (v.factorization p:ℝ) ∨ 0 < (u.factorization p:ℝ) ∨ 0 < (t.factorization p:ℝ) := by
  subst p
  by_cases h : 2 ∣ t
  · exact .inr (.inr (by exact_mod_cast Nat.prime_two.factorization_pos_of_dvd g.sum.a_pos.ne' h))
  by_cases h' : 2 ∣ u
  · exact .inr (.inl (by exact_mod_cast Nat.prime_two.factorization_pos_of_dvd g.sum.b_pos.ne' h'))
  exact .inl (by exact_mod_cast fv _ Nat.prime_two (g.even h h'))

lemma cube_shape (p y : ℕ) : ((y^3).factorization p : ℝ) = 0 ∨
    ((y^3).factorization p : ℝ) = 3 ∨ ((y^3).factorization p : ℝ) = 6 ∨
    9 ≤ ((y^3).factorization p : ℝ) := by
  norm_cast
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  omega

lemma arithmetic (g : Signed t (y^3) v X Y) (fv : Full 2 v) (ft : Full 11 t) :
    Entry (parameter (PadicAlgCl p) X Y) (v.factorization p) ((y^3).factorization p)
      (t.factorization p) := by
  have hp := Fact.out (p:=p.Prime)
  constructor
  · have hd := (g.jet_diff (p:=p)).val.ne
    rw [parameter,show 1- -(Y:PadicAlgCl p)/(X-Y) = (X:PadicAlgCl p)/(X-Y) by
      field_simp; ring]
    exact quotient g.sum.a_pos g.sum.c_pos g.sum.ac g.jet_left g.jet_diff g.at_left g.at_diff
  · exact quotient g.sum.a_pos g.sum.b_pos g.sum.ab g.jet_right.neg g.jet_diff
      (fun h => (g.at_right h).neg) g.at_diff
  · by_cases hv : p ∣ v
    · exact .inr (by exact_mod_cast fv p hp hv)
    exact .inl (by simp [vanishes hv])
  · exact cube_shape p y
  · by_cases ht : p ∣ t
    · have h := ft p hp ht
      norm_cast
      omega
    exact .inl (by simp [vanishes ht])
  by_cases hv : p ∣ v
  · exact .inr (.inl (by simp only [Nat.cast_zero,and_self,vanishes (cop_not g.sum.bc.symm hv),
      vanishes (cop_not g.sum.ac.symm hv)]))
  by_cases ht : p ∣ t
  · exact .inl (by simp only [Nat.cast_zero,and_self,vanishes hv,vanishes (cop_not g.sum.ab ht)])
  exact .inr (.inr (by simp [vanishes hv,vanishes ht]))

end SquareProfile
end
