import Conjectures.Goldbach.FctBalanced.Arithmetic
import Conjectures.Goldbach.FctBalanced.OddTotal
import Conjectures.Goldbach.FctBalanced.DyadTotal
import Conjectures.Goldbach.FctBalanced.Infinity

/-
SPDX-License-Identifier: Apache-2.0
Global inequality for a square and cube separated by an integer with
all prime valuations large. The term for variation at ordinary primes
disappears once the minimum positive valuation exceeds eleven.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OrderTriple Real

def charge (k : ℕ) : ℝ := if k=11 then 3/77 else 0

def target (t u k : ℕ) (p : Nat.Primes) :=
  0.09266*u.factorization p.val - 12/7*(if p.val=2 then 1 else 0) -
    27/7*(if p.val=3 then 1 else 0) - charge k*t.factorization p.val

lemma sum_target (t u k : ℕ) : HasPrimeSum (target t u k)
    (0.09266*log u - 12/7*log 2 - 27/7*log 3 - charge k*log t) :=
  ((((HasPrimeSum.factorization u).const_mul 0.09266).sub
    (HasPrimeSum.two.const_mul (12/7))).sub (HasPrimeSum.three.const_mul (27/7))).sub
    ((HasPrimeSum.factorization t).const_mul (charge k))

variable {t y v k : ℕ} {X Y : ℤ}

lemma danger (p : Nat.Primes) (ft : Full k t) (hk : 11 ≤ k) :
    (if (t.factorization p.val:ℝ)=11 then 3/7 else 0) ≤ charge k*t.factorization p.val := by
  by_cases hd : p.val ∣ t
  · have h := ft p.val p.prop hd
    have he : (k:ℝ) ≤ t.factorization p.val := by exact_mod_cast h
    have hk' : (11:ℝ) ≤ k := by exact_mod_cast hk
    unfold charge
    split <;> split <;> try linarith
    have hv : t.factorization p.val = 11 := by exact_mod_cast (by assumption :
      (t.factorization p.val:ℝ)=11)
    omega
  norm_num [vanishes hd]

lemma earnings {p : Nat.Primes} {i : PadicAlgCl p.val} {a e : Index → PadicAlgCl p.val}
    (g : Signed t (y^3) v X Y) (fv : Full 2 v) (ft : Full k t) (hk : 11 ≤ k)
    (hi : i^2 = -1) (f : Family (parameter (PadicAlgCl p.val) X Y) a e) :
    Earnings p (fun j => mark i (a j) (e j)) (target t (y^3) k p) := by
  have u := arithmetic (p:=p.val) g fv (ft.mono hk)
  have hd := danger p ft hk
  have h₂ := VExact.two (p:=p.val)
  have h₃ := threes (p:=p.val)
  unfold target
  by_cases h : p.val=2
  · have h' : p.val ≠ 3 := by omega
    rw [ite_eq_left h] at h₂ ⊢
    rw [ite_eq_right h'] at h₃ ⊢
    obtain ⟨d,hd',hl⟩ := Dyad.total (p:=p) u hi h h₂ h₃ f (even_term g fv h)
    exact ⟨d,hd',by linarith⟩
  rw [ite_eq_right h] at h₂ ⊢
  obtain ⟨d,hd',hl⟩ := Odd.total (p:=p) u f hi h₂ h₃ (by split <;> simp)
  exact ⟨d,hd',by linarith⟩

lemma parameter_far (g : Signed t (y^3) v X Y) (hf : 3000000000000000*t ≤ y^3) :
    far (parameter ℂ X Y) := by
  have hv : ‖(Y:ℂ)‖ = ((y^3:ℕ):ℝ) := by
    simpa using g.norm_right (y:=Y) (n:=1) (by simp)
  have ht := g.sum.a_pos
  rw [far,parameter,norm_div,norm_neg,hv,← Int.cast_sub,g.diff,Int.cast_natCast,
    Complex.norm_natCast,le_div_iff₀ (by exact_mod_cast ht : 0 < (t:ℝ))]
  exact_mod_cast hf

theorem global_inequality (g : PrimitiveSum t (y^3) v) (fv : Full 2 v) (ft : Full k t)
    (hk : 11 ≤ k) (hf : 3000000000000000*t ≤ y^3) :
    0.09266*log ((y^3:ℕ):ℝ) ≤ 8.879 + charge k*log t := by
  obtain ⟨X,Y,h⟩ := signed g
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:Qbar) (by decide : 0<2)
  have hn : parameter Qbar X Y ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr h.right_ne))
      (sub_ne_zero.mpr (Int.cast_injective.ne h.ne))
  obtain ⟨a,e,f⟩ := family _ hn hi
  have hs := sum_target t (y^3) k
  have hh := compare_family hi f (g:=target t (y^3) k)
    (by intro σ; simpa only [parameter,map_div₀,map_neg,map_sub,map_intCast] using parameter_far h hf)
    hs.fin (by
      intro p σ
      have hm := f.map σ
      simp only [parameter,map_div₀,map_neg,map_sub,map_intCast] at hm
      exact earnings h fv ft hk (by rw [← map_pow,hi,map_neg,map_one]) hm)
  rw [hs.eq] at hh
  linarith only [hh,log_two_lt_d9,log_three_lt_d9]

end SquareProfile
end
