import Conjectures.Erdos.P114.M0521
import Conjectures.Erdos.P114.M0018
section
noncomputable section
open Polynomial Finset
namespace EHP.Certificates.SignedVariance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
def terms8 : List (ℚ × List (Fin 6)) :=
  [(-49/32, [0,0,5]),
   (-63/16, [0,1,4]),
   (-35/8, [0,2,3]),
   (-9/4, [1,1,3]),
   (-75/32, [1,2,2]),
   (153/64, [0,2,5,5]),
   (41/8, [0,3,4,5]),
   (225/256, [0,4,4,4]),
   (201/224, [1,1,5,5]),
   (1017/224, [1,2,4,5]),
   (65/28, [1,3,3,5]),
   (45/16, [1,3,4,4]),
   (45/16, [2,2,3,5]),
   (3345/3584, [2,2,4,4]),
   (269/112, [2,3,3,4]),
   (3/28, [3,3,3,3]),
   (-477/256, [0,4,5,5,5]),
   (-333/224, [1,3,5,5,5]),
   (-9015/3584, [1,4,4,5,5]),
   (-513/512, [2,2,5,5,5]),
   (-5067/896, [2,3,4,5,5]),
   (-10725/7168, [2,4,4,4,5]),
   (-83/112, [3,3,3,5,5]),
   (-2605/896, [3,3,4,4,5]),
   (-1125/2048, [3,4,4,4,4]),
   (405/1792, [1,5,5,5,5,5]),
   (11097/7168, [2,4,5,5,5,5]),
   (135/224, [3,3,5,5,5,5]),
   (10935/3584, [3,4,4,5,5,5]),
   (38625/57344, [4,4,4,4,5,5]),
   (-1215/7168, [3,5,5,5,5,5,5]),
   (-37341/57344, [4,4,5,5,5,5,5]),
   (3645/229376, [5,5,5,5,5,5,5,5])]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem expansion8 (p : ℂ[X]) (hc : p.coeff 7=0) (S : ℕ → ℂ)
    (hs : ∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p 8 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 8 (j+1)*S (k-(j+1))) :
    criticalVarianceFromSums p 8 S =
      variancePolynomialValue (fun i : Fin 6 => p.coeff (i.val+1)) terms8 := by
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  have s6 := hs 6 (by decide)
  have s7 := hs 7 (by decide)
  have s8 := hs 8 (by decide)
  have s9 := hs 9 (by decide)
  have s10 := hs 10 (by decide)
  have s11 := hs 11 (by decide)
  have s12 := hs 12 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  norm_num [criticalVarianceFromSums,reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ,hc,terms8,variancePolynomialValue,List.prod_cons]
  simp only [s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1]
  ring
end EHP.Certificates.SignedVariance
end
end
section
noncomputable section
open Polynomial Finset
namespace EHP.Certificates.SignedVariance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
def terms7 : List (ℚ × List (Fin 5)) :=
  [(-72/49, [0,0,4]),
   (-180/49, [0,1,3]),
   (-96/49, [0,2,2]),
   (-100/49, [1,1,2]),
   (760/343, [0,2,4,4]),
   (792/343, [0,3,3,4]),
   (820/1029, [1,1,4,4]),
   (1396/343, [1,2,3,4]),
   (288/343, [1,3,3,3]),
   (288/343, [2,2,2,4]),
   (276/343, [2,2,3,3]),
   (-1000/2401, [0,4,4,4,4]),
   (-9400/7203, [1,3,4,4,4]),
   (-2200/2401, [2,2,4,4,4]),
   (-5360/2401, [2,3,3,4,4]),
   (-1152/2401, [3,3,3,3,4]),
   (5000/16807, [2,4,4,4,4,4]),
   (29500/50421, [3,3,4,4,4,4]),
   (-25000/823543, [4,4,4,4,4,4,4])]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem expansion7 (p : ℂ[X]) (hc : p.coeff 6=0) (S : ℕ → ℂ)
    (hs : ∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p 7 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 7 (j+1)*S (k-(j+1))) :
    criticalVarianceFromSums p 7 S =
      variancePolynomialValue (fun i : Fin 5 => p.coeff (i.val+1)) terms7 := by
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  have s6 := hs 6 (by decide)
  have s7 := hs 7 (by decide)
  have s8 := hs 8 (by decide)
  have s9 := hs 9 (by decide)
  have s10 := hs 10 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  norm_num [criticalVarianceFromSums,reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ,hc,terms7,variancePolynomialValue,List.prod_cons]
  simp only [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1]
  ring
end EHP.Certificates.SignedVariance
end
end
section
noncomputable section
open Polynomial Finset
namespace EHP.Certificates.SignedVariance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
def terms6 : List (ℚ × List (Fin 4)) :=
  [(-25/18, [0,0,3]),
   (-10/3, [0,1,2]),
   (-16/27, [1,1,1]),
   (2, [0,2,3,3]),
   (92/135, [1,1,3,3]),
   (53/30, [1,2,2,3]),
   (3/40, [2,2,2,2]),
   (-32/135, [1,3,3,3,3]),
   (-98/135, [2,2,3,3,3]),
   (32/1215, [3,3,3,3,3,3])]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem expansion6 (p : ℂ[X]) (hc : p.coeff 5=0) (S : ℕ → ℂ)
    (hs : ∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p 6 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 6 (j+1)*S (k-(j+1))) :
    criticalVarianceFromSums p 6 S =
      variancePolynomialValue (fun i : Fin 4 => p.coeff (i.val+1)) terms6 := by
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  have s6 := hs 6 (by decide)
  have s7 := hs 7 (by decide)
  have s8 := hs 8 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6 s7 s8
  norm_num [criticalVarianceFromSums,reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ,hc,terms6,variancePolynomialValue,List.prod_cons]
  simp only [s8,s7,s6,s5,s4,s3,s2,s1]
  ring
end EHP.Certificates.SignedVariance
end
end
section
noncomputable section
open Polynomial Finset
namespace EHP.Certificates.SignedVariance
set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
def terms9 : List (ℚ × List (Fin 7)) :=
  [(-128/81, [0,0,6]),
   (-112/27, [0,1,5]),
   (-128/27, [0,2,4]),
   (-200/81, [0,3,3]),
   (-196/81, [1,1,4]),
   (-140/27, [1,2,3]),
   (-8/9, [2,2,2]),
   (616/243, [0,2,6,6]),
   (1348/243, [0,3,5,6]),
   (2080/729, [0,4,4,6]),
   (236/81, [0,4,5,5]),
   (1435/1458, [1,1,6,6]),
   (401/81, [1,2,5,6]),
   (3758/729, [1,3,4,6]),
   (248/81, [1,3,5,5]),
   (760/243, [1,4,4,5]),
   (248/81, [2,2,4,6]),
   (19/18, [2,2,5,5]),
   (760/243, [2,3,3,6]),
   (434/81, [2,3,4,5]),
   (800/729, [2,4,4,4]),
   (800/729, [3,3,3,5]),
   (770/729, [3,3,4,4]),
   (-13328/6561, [0,4,6,6,6]),
   (-28/9, [0,5,5,6,6]),
   (-10829/6561, [1,3,6,6,6]),
   (-4081/729, [1,4,5,6,6]),
   (-502/243, [1,5,5,5,6]),
   (-784/729, [2,2,6,6,6]),
   (-1505/243, [2,3,5,6,6]),
   (-280/81, [2,4,4,6,6]),
   (-463/81, [2,4,5,5,6]),
   (-10/27, [2,5,5,5,5]),
   (-6202/2187, [3,3,4,6,6]),
   (-32/9, [3,3,5,5,6]),
   (-4210/729, [3,4,4,5,6]),
   (-532/243, [3,4,5,5,5]),
   (-4000/6561, [4,4,4,4,6]),
   (-100/81, [4,4,4,5,5]),
   (19208/59049, [0,6,6,6,6,6]),
   (27097/19683, [1,5,6,6,6,6]),
   (35672/19683, [2,4,6,6,6,6]),
   (7007/2187, [2,5,5,6,6,6]),
   (86779/118098, [3,3,6,6,6,6]),
   (122647/19683, [3,4,5,6,6,6]),
   (8050/2187, [3,5,5,5,6,6]),
   (225400/177147, [4,4,4,6,6,6]),
   (21665/4374, [4,4,5,5,6,6]),
   (1214/729, [4,5,5,5,5,6]),
   (10/243, [5,5,5,5,5,5]),
   (-134456/531441, [2,6,6,6,6,6,6]),
   (-228095/177147, [3,5,6,6,6,6,6]),
   (-422576/531441, [4,4,6,6,6,6,6]),
   (-201341/59049, [4,5,5,6,6,6,6]),
   (-24598/19683, [5,5,5,5,6,6,6]),
   (941192/4782969, [4,6,6,6,6,6,6,6]),
   (621859/1062882, [5,5,6,6,6,6,6,6]),
   (-6588344/387420489, [6,6,6,6,6,6,6,6,6])]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem expansion9 (p : ℂ[X]) (hc : p.coeff 8=0) (S : ℕ → ℂ)
    (hs : ∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p 9 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 9 (j+1)*S (k-(j+1))) :
    criticalVarianceFromSums p 9 S =
      variancePolynomialValue (fun i : Fin 7 => p.coeff (i.val+1)) terms9 := by
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  have s6 := hs 6 (by decide)
  have s7 := hs 7 (by decide)
  have s8 := hs 8 (by decide)
  have s9 := hs 9 (by decide)
  have s10 := hs 10 (by decide)
  have s11 := hs 11 (by decide)
  have s12 := hs 12 (by decide)
  have s13 := hs 13 (by decide)
  have s14 := hs 14 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14
  norm_num [criticalVarianceFromSums,reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ,hc,terms9,variancePolynomialValue,List.prod_cons]
  simp only [s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1]
  ring
end EHP.Certificates.SignedVariance
end
end
