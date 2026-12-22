import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedFinalData
import Conjectures.Goldbach.DswStepRoughFourthMoment.StrongShortChildren

section
-- ShortDegreeAggregate
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWSharedEnd
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def oneMark (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ) (P:K[X]) : ℝ :=
  (∑ x∈Seat6Conclude.sample K r j, ‖Score4DSW.markedRow ψ f b a H d ds P x.1 x.2.1 x.2.2‖^4) /
    (Fintype.card K:ℝ)^(4*(a+H)+r+j)

theorem degree_from_per_prime (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ)
    (s Z:ℝ) (hZ:0≤Z) (hh:∀ P ∈ primes K d,
      (Fintype.card K:ℝ)^(s+2*d)*oneMark ψ f b a H d r j ds P ≤ Z) :
    (Fintype.card K:ℝ)^s*degreeMoment ψ f b a H d r j ds ≤ Z := by
  classical
  let q:ℝ:=Fintype.card K
  let p:=primes K d
  let S:=Seat6Conclude.sample K r j
  let m:=(4*(a+H)+r+j)
  let w:=fun (x:K[X]×K[X]×K[X]) (P:K[X]) => Score4DSW.markedRow ψ f b a H d ds P x.1 x.2.1 x.2.2
  let Y:=fun P=>oneMark ψ f b a H d r j ds P
  have hq:1<q:=by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp:0<q:=zero_lt_one.trans hq
  have shape : degreeMoment ψ f b a H d r j ds ≤ p.card*∑ P∈p,Y P := by
    have z:= Score4DSW.short_mark_card S p (fun _=>1) w (fun _ _ => zero_le_one)
    simp only [Score4DSW.avg,one_mul] at z
    rw [sum_comm (s:=S) (t:=p)] at z
    change (∑ x∈S,(∑ P∈p,‖w x P‖^2)^2)/q^m ≤ _
    refine (div_le_div_of_nonneg_right z (pow_nonneg hp.le _)).trans_eq ?_
    unfold Y oneMark
    rw [mul_div_assoc,Finset.sum_div]
  have card : (p.card:ℝ)≤q^d := by
    dsimp [p,primes,q]
    exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (Mi.cardM K d)
  have hcard : (p.card:ℝ)^2 ≤ q^((2:ℝ)*d) := by
    have eq:q^((2:ℝ)*d)=(q^d)^2 := by rw [mul_comm,Real.rpow_mul hp.le,Real.rpow_natCast];norm_num
    rw [eq]; gcongr
  have per (P:K[X]) (hP:P∈p):q^s*Y P≤Z/q^((2:ℝ)*d) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
    calc q^s*Y P*q^((2:ℝ)*d) = q^(s+2*d)*Y P := by rw [Real.rpow_add hp];ring
         _ ≤ Z := hh P hP
  have z:=sum_le_sum (s:=p) per
  simp only [sum_const,nsmul_eq_mul] at z
  calc q^s*degreeMoment ψ f b a H d r j ds ≤ q^s*(p.card*∑ P∈p,Y P) := mul_le_mul_of_nonneg_left shape (Real.rpow_nonneg hp.le _)
       _ = p.card*(∑P∈p,q^s*Y P) := by rw [←Finset.mul_sum];ring
       _ ≤ p.card*(p.card*(Z/q^((2:ℝ)*d))) := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)
       _ = (p.card:ℝ)^2*Z / q^((2:ℝ)*d) := by ring
       _ ≤ Z := (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr (by rw [mul_comm Z];gcongr)

theorem child_budget_combine (q s U A B : ℝ) (d H : ℕ) (hq:0<q) (hU:0≤U)
    (h1:q^(s-2*d)*A≤U) (h2:d<H→q^(s-6*d)*B≤U) :
    q^(s+2*d)*(8*(A/q^(4*d)+(if d<H then B/q^(8*d) else 0))) ≤ 16*U := by
  have exp (l:ℕ) (x:ℝ) : q^(s+2*d)*(x/q^(l*d)) = q^(s+(2-(l:ℝ))*d)*x := by
    rw [show q^(l*d) = q^((l:ℝ)*d) by rw [←Nat.cast_mul,Real.rpow_natCast]]
    rw [div_eq_mul_inv,←Real.rpow_neg hq.le]
    calc _ = (q^(s+2*d)*q^(-((l:ℝ)*d)))*x := by ring
         _ = _ := by rw [←Real.rpow_add hq];congr 2;ring
  have a:=exp 4 A
  have b:=exp 8 B
  norm_num at a b
  ring_nf at a b
  by_cases h:d<H
  · rw [if_pos h]
    have hx:q^(s+2*d)*(A/q^(4*d))≤U := by convert! h1 using 1 <;> first | exact a | (rw [←a];ring_nf) | (convert! a using 1 <;> ring_nf)
    have hy:q^(s+2*d)*(B/q^(8*d))≤U := by convert! h2 h using 1 <;> first | exact b | (rw [←b];ring_nf) | (convert! b using 1 <;> ring_nf)
    nlinarith only [hx,hy]
  · rw [if_neg h,add_zero]
    have hx:q^(s+2*d)*(A/q^(4*d))≤U := by convert! h1 using 1 <;> first | exact a | (convert! a using 1 <;> ring_nf)
    nlinarith only [hx,hU]
end DSWSharedEnd
end
end
