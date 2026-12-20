import Conjectures.Erdos.P114.M0408
import Conjectures.Erdos.P114.M2758
section
noncomputable section
open Polynomial Finset Metric Set
open scoped Topology BigOperators
namespace EHP.Certificates.SexticDeformation
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
def quotientCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => (5/54) * (a 1) * (a 4) + (1/9) * (a 2) * (a 3) - (5/108) * (a 3) * (a 4)^2
  | 1 => (1/3) * (a 0) + (2/27) * (a 2) * (a 4) + (1/24) * (a 3)^2 - (1/81) * (a 4)^3
  | 2 => (11/36) * (a 1) + (1/18) * (a 3) * (a 4)
  | 3 => (5/18) * (a 2) + (1/54) * (a 4)^2
  | 4 => (1/4) * (a 3)
  | 5 => (2/9) * (a 4)
  | 6 => 0
  | 7 => (1/6)
  | _ => 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
def remainderCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => (a 0)^2 - (5/54) * (a 1)^2 * (a 4) - (1/9) * (a 1) * (a 2) * (a 3) + (5/108) * (a 1) * (a 3) * (a 4)^2
  | 1 => (5/3) * (a 0) * (a 1) - (7/27) * (a 1) * (a 2) * (a 4) - (1/24) * (a 1) * (a 3)^2 - (2/9) * (a 2)^2 * (a 3) + (1/81) * (a 1) * (a 4)^3 + (5/54) * (a 2) * (a 3) * (a 4)^2
  | 2 => (4/3) * (a 0) * (a 2) + (25/36) * (a 1)^2 - (1/3) * (a 1) * (a 3) * (a 4) - (4/27) * (a 2)^2 * (a 4) - (5/12) * (a 2) * (a 3)^2 + (2/81) * (a 2) * (a 4)^3 + (5/36) * (a 3)^2 * (a 4)^2
  | 3 => (a 0) * (a 3) + (10/9) * (a 1) * (a 2) - (7/18) * (a 1) * (a 4)^2 - (7/9) * (a 2) * (a 3) * (a 4) - (1/8) * (a 3)^3 + (2/9) * (a 3) * (a 4)^3
  | 4 => (2/3) * (a 0) * (a 4) + (5/6) * (a 1) * (a 3) + (4/9) * (a 2)^2 - (1/3) * (a 2) * (a 4)^2 - (1/3) * (a 3)^2 * (a 4) + (4/81) * (a 4)^4
  | _ => 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem division_coefficients (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6)
    (hc : IsCentered p) :
    (∀ j≤7, (deformationQuotient p).coeff j = quotientCoeff p.coeff j) ∧
    (∀ j≤4, (deformationRemainder p).coeff j = remainderCoeff p.coeff j) := by
  have pt : p.coeff 6=1 := hd ▸ hp.coeff_natDegree
  have pc : p.coeff 5=0 := by simpa [IsCentered,hd] using hc
  have pz (j : ℕ) (hj : 6<j) : p.coeff j=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have qd := deformationQuotient_natDegree p (by omega)
  have qz (j : ℕ) (hj : 7<j) : (deformationQuotient p).coeff j=0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have rd := deformationRemainder_natDegree_lt p (by omega)
  have rz (j : ℕ) (hj : 4<j) : (deformationRemainder p).coeff j=0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have eqn (j : ℕ) : (∑ i∈range (j+1), p.coeff i * p.coeff (j-i)) =
      (∑ i∈range (j+1), p.coeff (i+1) * ((i:ℂ)+1) * (deformationQuotient p).coeff (j-i))
        + (deformationRemainder p).coeff j := by
    have h := congrArg (fun f : ℂ[X] => f.coeff j) (deformation_division p)
    simpa only [pow_two,coeff_add,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      coeff_derivative] using h
  have q7 : (deformationQuotient p).coeff 7 = (1/6) := by
    have h := eqn 12
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),pz 12 (by decide),pz 13 (by decide),qz 8 (by decide),qz 9 (by decide),qz 10 (by decide),qz 11 (by decide),qz 12 (by decide),rz 12 (by decide)] at h
    linear_combination -h/6
  have q6 : (deformationQuotient p).coeff 6 = 0 := by
    have h := eqn 11
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),pz 12 (by decide),qz 8 (by decide),qz 9 (by decide),qz 10 (by decide),qz 11 (by decide),rz 11 (by decide),q7] at h
    exact h
  have q5 : (deformationQuotient p).coeff 5 = (2/9) * (p.coeff 4) := by
    have h := eqn 10
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),qz 8 (by decide),qz 9 (by decide),qz 10 (by decide),rz 10 (by decide),q6,q7] at h
    linear_combination -h/6
  have q4 : (deformationQuotient p).coeff 4 = (1/4) * (p.coeff 3) := by
    have h := eqn 9
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),qz 8 (by decide),qz 9 (by decide),rz 9 (by decide),q5,q6,q7] at h
    linear_combination -h/6
  have q3 : (deformationQuotient p).coeff 3 = (5/18) * (p.coeff 2) + (1/54) * (p.coeff 4)^2 := by
    have h := eqn 8
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),qz 8 (by decide),rz 8 (by decide),q4,q5,q6,q7] at h
    linear_combination -h/6
  have q2 : (deformationQuotient p).coeff 2 = (11/36) * (p.coeff 1) + (1/18) * (p.coeff 3) * (p.coeff 4) := by
    have h := eqn 7
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),pz 8 (by decide),rz 7 (by decide),q3,q4,q5,q6,q7] at h
    linear_combination -h/6
  have q1 : (deformationQuotient p).coeff 1 = (1/3) * (p.coeff 0) + (2/27) * (p.coeff 2) * (p.coeff 4) + (1/24) * (p.coeff 3)^2 - (1/81) * (p.coeff 4)^3 := by
    have h := eqn 6
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),rz 6 (by decide),q2,q3,q4,q5,q6] at h
    linear_combination -h/6
  have q0 : (deformationQuotient p).coeff 0 = (5/54) * (p.coeff 1) * (p.coeff 4) + (1/9) * (p.coeff 2) * (p.coeff 3) - (5/108) * (p.coeff 3) * (p.coeff 4)^2 := by
    have h := eqn 5
    norm_num [sum_range_succ,pt,pc,rz 5 (by decide),q1,q2,q3,q4,q5] at h
    linear_combination -h/6
  have r4 : (deformationRemainder p).coeff 4 = (2/3) * (p.coeff 0) * (p.coeff 4) + (5/6) * (p.coeff 1) * (p.coeff 3) + (4/9) * (p.coeff 2)^2 - (1/3) * (p.coeff 2) * (p.coeff 4)^2 - (1/3) * (p.coeff 3)^2 * (p.coeff 4) + (4/81) * (p.coeff 4)^4 := by
    have h := eqn 4
    norm_num [sum_range_succ,pt,pc,q0,q1,q2,q3,q4] at h
    linear_combination -h
  have r3 : (deformationRemainder p).coeff 3 = (p.coeff 0) * (p.coeff 3) + (10/9) * (p.coeff 1) * (p.coeff 2) - (7/18) * (p.coeff 1) * (p.coeff 4)^2 - (7/9) * (p.coeff 2) * (p.coeff 3) * (p.coeff 4) - (1/8) * (p.coeff 3)^3 + (2/9) * (p.coeff 3) * (p.coeff 4)^3 := by
    have h := eqn 3
    norm_num [sum_range_succ,pt,pc,q0,q1,q2,q3] at h
    linear_combination -h
  have r2 : (deformationRemainder p).coeff 2 = (4/3) * (p.coeff 0) * (p.coeff 2) + (25/36) * (p.coeff 1)^2 - (1/3) * (p.coeff 1) * (p.coeff 3) * (p.coeff 4) - (4/27) * (p.coeff 2)^2 * (p.coeff 4) - (5/12) * (p.coeff 2) * (p.coeff 3)^2 + (2/81) * (p.coeff 2) * (p.coeff 4)^3 + (5/36) * (p.coeff 3)^2 * (p.coeff 4)^2 := by
    have h := eqn 2
    norm_num [sum_range_succ,pt,pc,q0,q1,q2] at h
    linear_combination -h
  have r1 : (deformationRemainder p).coeff 1 = (5/3) * (p.coeff 0) * (p.coeff 1) - (7/27) * (p.coeff 1) * (p.coeff 2) * (p.coeff 4) - (1/24) * (p.coeff 1) * (p.coeff 3)^2 - (2/9) * (p.coeff 2)^2 * (p.coeff 3) + (1/81) * (p.coeff 1) * (p.coeff 4)^3 + (5/54) * (p.coeff 2) * (p.coeff 3) * (p.coeff 4)^2 := by
    have h := eqn 1
    norm_num [sum_range_succ,pt,pc,q0,q1] at h
    linear_combination -h
  have r0 : (deformationRemainder p).coeff 0 = (p.coeff 0)^2 - (5/54) * (p.coeff 1)^2 * (p.coeff 4) - (1/9) * (p.coeff 1) * (p.coeff 2) * (p.coeff 3) + (5/108) * (p.coeff 1) * (p.coeff 3) * (p.coeff 4)^2 := by
    have h := eqn 0
    norm_num [sum_range_succ,pt,pc,q0] at h
    linear_combination -h
  constructor
  · intro j hj; interval_cases j <;> first | exact q0 | exact q1 | exact q2 | exact q3 | exact q4 | exact q5 | exact q6 | exact q7
  · intro j hj; interval_cases j <;> first | exact r0 | exact r1 | exact r2 | exact r3 | exact r4
end EHP.Certificates.SexticDeformation
end
end
section
noncomputable section
open Polynomial Finset Metric Set
open scoped Topology BigOperators
namespace EHP.Certificates.SexticDeformation
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
def quotientVelocity (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => (35/162) * (a 0) * (a 1) * (a 4) + (7/27) * (a 0) * (a 2) * (a 3) + (25/162) * (a 1)^2 * (a 3) + (40/243) * (a 1) * (a 2)^2 - (35/324) * (a 0) * (a 3) * (a 4)^2 - (109/729) * (a 1) * (a 2) * (a 4)^2 - (193/1296) * (a 1) * (a 3)^2 * (a 4) - (40/243) * (a 2)^2 * (a 3) * (a 4) - (13/216) * (a 2) * (a 3)^3 + (415/17496) * (a 1) * (a 4)^4 + (25/243) * (a 2) * (a 3) * (a 4)^3 + (5/96) * (a 3)^3 * (a 4)^2 - (65/4374) * (a 3) * (a 4)^5
  | 1 => (1/3) * (a 0)^2 + (4/27) * (a 0) * (a 2) * (a 4) + (1/12) * (a 0) * (a 3)^2 + (5/243) * (a 1)^2 * (a 4) + (19/162) * (a 1) * (a 2) * (a 3) + (8/243) * (a 2)^3 - (2/81) * (a 0) * (a 4)^3 - (47/648) * (a 1) * (a 3) * (a 4)^2 - (38/729) * (a 2)^2 * (a 4)^2 - (13/108) * (a 2) * (a 3)^2 * (a 4) - (1/96) * (a 3)^4 + (13/729) * (a 2) * (a 4)^4 + (10/243) * (a 3)^2 * (a 4)^3 - (4/2187) * (a 4)^6
  | 2 => (55/108) * (a 0) * (a 1) + (5/54) * (a 0) * (a 3) * (a 4) - (17/972) * (a 1) * (a 2) * (a 4) + (29/864) * (a 1) * (a 3)^2 - (7/162) * (a 2)^2 * (a 3) - (13/729) * (a 1) * (a 4)^3 - (65/1944) * (a 2) * (a 3) * (a 4)^2 - (11/432) * (a 3)^3 * (a 4) + (11/729) * (a 3) * (a 4)^4
  | 3 => (10/27) * (a 0) * (a 2) + (125/648) * (a 1)^2 + (2/81) * (a 0) * (a 4)^2 - (5/81) * (a 1) * (a 3) * (a 4) - (2/81) * (a 2)^2 * (a 4) - (25/216) * (a 2) * (a 3)^2 - (4/729) * (a 2) * (a 4)^3 + (17/648) * (a 3)^2 * (a 4)^2 + (4/2187) * (a 4)^5
  | 4 => (1/4) * (a 0) * (a 3) + (5/18) * (a 1) * (a 2) - (7/72) * (a 1) * (a 4)^2 - (7/36) * (a 2) * (a 3) * (a 4) - (1/32) * (a 3)^3 + (1/18) * (a 3) * (a 4)^3
  | 5 => (4/27) * (a 0) * (a 4) + (5/27) * (a 1) * (a 3) + (8/81) * (a 2)^2 - (2/27) * (a 2) * (a 4)^2 - (2/27) * (a 3)^2 * (a 4) + (8/729) * (a 4)^4
  | 6 => 0
  | 7 => 0
  | _ => 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
def weightCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => (7/72) * (a 0)^2 + (7/162) * (a 0) * (a 2) * (a 4) + (7/288) * (a 0) * (a 3)^2 + (25/1296) * (a 1)^2 * (a 4) + (5/108) * (a 1) * (a 2) * (a 3) + (2/243) * (a 2)^3 - (7/972) * (a 0) * (a 4)^3 - (11/486) * (a 1) * (a 3) * (a 4)^2 - (1/81) * (a 2)^2 * (a 4)^2 - (17/648) * (a 2) * (a 3)^2 * (a 4) - (11/4608) * (a 3)^4 + (37/8748) * (a 2) * (a 4)^4 + (23/2592) * (a 3)^2 * (a 4)^3 - (23/52488) * (a 4)^6
  | 1 => (77/216) * (a 0) * (a 1) + (7/108) * (a 0) * (a 3) * (a 4) + (17/324) * (a 1) * (a 2) * (a 4) + (17/576) * (a 1) * (a 3)^2 + (2/81) * (a 2)^2 * (a 3) - (59/5832) * (a 1) * (a 4)^3 - (7/243) * (a 2) * (a 3) * (a 4)^2 - (1/96) * (a 3)^3 * (a 4) + (65/11664) * (a 3) * (a 4)^4
  | 2 => (35/72) * (a 0) * (a 2) + (617/2592) * (a 1)^2 + (7/216) * (a 0) * (a 4)^2 + (37/648) * (a 1) * (a 3) * (a 4) + (1/36) * (a 2)^2 * (a 4) + (13/576) * (a 2) * (a 3)^2 - (17/1944) * (a 2) * (a 4)^3 - (53/5184) * (a 3)^2 * (a 4)^2 + (5/5832) * (a 4)^5
  | 3 => (7/12) * (a 0) * (a 3) + (745/1296) * (a 1) * (a 2) + (11/432) * (a 1) * (a 4)^2 + (37/648) * (a 2) * (a 3) * (a 4) + (1/96) * (a 3)^3 - (1/216) * (a 3) * (a 4)^3
  | 4 => (35/54) * (a 0) * (a 4) + (563/864) * (a 1) * (a 3) + (845/2592) * (a 2)^2 + (145/3888) * (a 2) * (a 4)^2 + (1/24) * (a 3)^2 * (a 4) - (59/23328) * (a 4)^4
  | 5 => (457/648) * (a 1) * (a 4) + (103/144) * (a 2) * (a 3) + (17/324) * (a 3) * (a 4)^2
  | 6 => (49/72) * (a 0) + (127/162) * (a 2) * (a 4) + (229/576) * (a 3)^2 + (11/648) * (a 4)^3
  | 7 => (319/432) * (a 1) + (185/216) * (a 3) * (a 4)
  | 8 => (115/144) * (a 2) + (589/1296) * (a 4)^2
  | 9 => (41/48) * (a 3)
  | 10 => (97/108) * (a 4)
  | 11 => 0
  | 12 => (133/288)
  | _ => 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem quotientCoeff_hasDerivAt (a : ℂ → ℕ → ℂ)
    (ha : ∀ j≤4, HasDerivAt (fun t => a t j) (remainderCoeff (a 0) j) 0)
    (j : ℕ) (hj : j≤7) : HasDerivAt (fun t => quotientCoeff (a t) j)
      (quotientVelocity (a 0) j) 0 := by
  interval_cases j
  · convert (((((hasDerivAt_const (0:ℂ) ((5/54):ℂ)).mul (ha 1 (by decide))).mul (ha 4 (by decide))).add (((hasDerivAt_const (0:ℂ) ((1/9):ℂ)).mul (ha 2 (by decide))).mul (ha 3 (by decide)))).sub (((hasDerivAt_const (0:ℂ) ((5/108):ℂ)).mul (ha 3 (by decide))).mul ((ha 4 (by decide)).pow 2))) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
    ring
  · convert (((((hasDerivAt_const (0:ℂ) ((1/3):ℂ)).mul (ha 0 (by decide))).add (((hasDerivAt_const (0:ℂ) ((2/27):ℂ)).mul (ha 2 (by decide))).mul (ha 4 (by decide)))).add ((hasDerivAt_const (0:ℂ) ((1/24):ℂ)).mul ((ha 3 (by decide)).pow 2))).sub ((hasDerivAt_const (0:ℂ) ((1/81):ℂ)).mul ((ha 4 (by decide)).pow 3))) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
    ring
  · convert (((hasDerivAt_const (0:ℂ) ((11/36):ℂ)).mul (ha 1 (by decide))).add (((hasDerivAt_const (0:ℂ) ((1/18):ℂ)).mul (ha 3 (by decide))).mul (ha 4 (by decide)))) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
    ring
  · convert (((hasDerivAt_const (0:ℂ) ((5/18):ℂ)).mul (ha 2 (by decide))).add ((hasDerivAt_const (0:ℂ) ((1/54):ℂ)).mul ((ha 4 (by decide)).pow 2))) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
    ring
  · convert ((hasDerivAt_const (0:ℂ) ((1/4):ℂ)).mul (ha 3 (by decide))) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
    ring
  · convert ((hasDerivAt_const (0:ℂ) ((2/9):ℂ)).mul (ha 4 (by decide))) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
    ring
  · convert (hasDerivAt_const (0:ℂ) (0:ℂ)) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
  · convert (hasDerivAt_const (0:ℂ) ((1/6):ℂ)) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem secondSourceWeight_eval (a : ℕ → ℂ) (j : ℕ) (hj : j≤12) :
    secondSourceWeight 6 (quotientCoeff a) (quotientVelocity a) j = weightCoeff a j := by
  interval_cases j <;> norm_num [secondSourceWeight,sum_range_succ,quotientCoeff,
    quotientVelocity,weightCoeff] <;> ring
end EHP.Certificates.SexticDeformation
end
end
