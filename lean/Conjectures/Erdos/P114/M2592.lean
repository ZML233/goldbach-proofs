import Conjectures.Erdos.P114.M0053
section
noncomputable section
open Polynomial Finset Metric Set
open scoped Topology BigOperators
namespace EHP.Certificates.SexticDeformation
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
def powerCoeff (s : ℂ) (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => s*(g 2)
  | 3 => s*(g 3)
  | 4 => s*(s-1)*(g 2)^2/2 + s*(g 4)
  | 5 => s*(s-1)*(g 2)*(g 3) + s*(g 5)
  | 6 => s*(s-1)*(s-2)*(g 2)^3/6 + s*(s-1)*(g 2)*(g 4) + s*(s-1)*(g 3)^2/2 + s*(g 6)
  | 7 => s*(s-1)*(s-2)*(g 2)^2*(g 3)/2 + s*(s-1)*(g 2)*(g 5) + s*(s-1)*(g 3)*(g 4) + s*(g 7)
  | 8 => s*(s-1)*(s-2)*(s-3)*(g 2)^4/24 + s*(s-1)*(s-2)*(g 2)^2*(g 4)/2 + s*(s-1)*(s-2)*(g 2)*(g 3)^2/2 + s*(s-1)*(g 2)*(g 6) + s*(s-1)*(g 3)*(g 5) + s*(s-1)*(g 4)^2/2 + s*(g 8)
  | 9 => s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 3)/6 + s*(s-1)*(s-2)*(g 2)^2*(g 5)/2 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 4) + s*(s-1)*(g 2)*(g 7) + s*(s-1)*(s-2)*(g 3)^3/6 + s*(s-1)*(g 3)*(g 6) + s*(s-1)*(g 4)*(g 5) + s*(g 9)
  | 10 => s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^5/120 + s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 4)/6 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 3)^2/4 + s*(s-1)*(s-2)*(g 2)^2*(g 6)/2 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 5) + s*(s-1)*(s-2)*(g 2)*(g 4)^2/2 + s*(s-1)*(g 2)*(g 8) + s*(s-1)*(s-2)*(g 3)^2*(g 4)/2 + s*(s-1)*(g 3)*(g 7) + s*(s-1)*(g 4)*(g 6) + s*(s-1)*(g 5)^2/2 + s*(g 10)
  | 11 => s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^4*(g 3)/24 + s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 5)/6 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 3)*(g 4)/2 + s*(s-1)*(s-2)*(g 2)^2*(g 7)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)*(g 3)^3/6 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 6) + s*(s-1)*(s-2)*(g 2)*(g 4)*(g 5) + s*(s-1)*(g 2)*(g 9) + s*(s-1)*(s-2)*(g 3)^2*(g 5)/2 + s*(s-1)*(s-2)*(g 3)*(g 4)^2/2 + s*(s-1)*(g 3)*(g 8) + s*(s-1)*(g 4)*(g 7) + s*(s-1)*(g 5)*(g 6) + s*(g 11)
  | 12 => s*(s-1)*(s-2)*(s-3)*(s-4)*(s-5)*(g 2)^6/720 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^4*(g 4)/24 + s*(s-1)*(s-2)*(s-3)*(s-4)*(g 2)^3*(g 3)^2/12 + s*(s-1)*(s-2)*(s-3)*(g 2)^3*(g 6)/6 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 3)*(g 5)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)^2*(g 4)^2/4 + s*(s-1)*(s-2)*(g 2)^2*(g 8)/2 + s*(s-1)*(s-2)*(s-3)*(g 2)*(g 3)^2*(g 4)/2 + s*(s-1)*(s-2)*(g 2)*(g 3)*(g 7) + s*(s-1)*(s-2)*(g 2)*(g 4)*(g 6) + s*(s-1)*(s-2)*(g 2)*(g 5)^2/2 + s*(s-1)*(g 2)*(g 10) + s*(s-1)*(s-2)*(s-3)*(g 3)^4/24 + s*(s-1)*(s-2)*(g 3)^2*(g 6)/2 + s*(s-1)*(s-2)*(g 3)*(g 4)*(g 5) + s*(s-1)*(g 3)*(g 9) + s*(s-1)*(s-2)*(g 4)^3/6 + s*(s-1)*(g 4)*(g 8) + s*(s-1)*(g 5)*(g 7) + s*(s-1)*(g 6)^2/2 + s*(g 12)
  | _ => 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem powerCoeff_succ (s : ℂ) (g : ℕ → ℂ) (h0 : g 0=1) (h1 : g 1=0)
    (k : ℕ) (hk : k≤12) :
    (∑ j∈range (k+1), powerCoeff s g j * g (k-j)) = powerCoeff (s+1) g k := by
  interval_cases k <;> norm_num [sum_range_succ,powerCoeff,h0,h1] <;> ring
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem coeff_power (G : PowerSeries ℂ) (g0 : PowerSeries.coeff 0 G=1)
    (g1 : PowerSeries.coeff 1 G=0) (m k : ℕ) (hk : k≤12) :
    PowerSeries.coeff k (G^m) = powerCoeff (m:ℂ) (fun j => PowerSeries.coeff j G) k := by
  induction m generalizing k with
  | zero => interval_cases k <;> norm_num [PowerSeries.coeff_one,powerCoeff]
  | succ m ih =>
    rw [pow_succ,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    rw [← powerCoeff_succ _ _ g0 g1 k hk]
    apply sum_congr rfl
    intro j hj
    rw [ih j (by have := mem_range.mp hj; omega)]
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
def inverseCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => -(1/6) * (a 4)
  | 3 => -(1/6) * (a 3)
  | 4 => -(1/6) * (a 2) + (1/24) * (a 4)^2
  | 5 => -(1/6) * (a 1) + (1/18) * (a 3) * (a 4)
  | 6 => -(1/6) * (a 0) + (1/36) * (a 2) * (a 4) + (1/72) * (a 3)^2 - (7/1296) * (a 4)^3
  | 7 => 0
  | 8 => -(1/36) * (a 0) * (a 4) - (1/36) * (a 1) * (a 3) - (1/72) * (a 2)^2 + (5/432) * (a 2) * (a 4)^2 + (5/432) * (a 3)^2 * (a 4) - (55/31104) * (a 4)^4
  | 9 => -(1/18) * (a 0) * (a 3) - (1/18) * (a 1) * (a 2) + (1/54) * (a 1) * (a 4)^2 + (1/27) * (a 2) * (a 3) * (a 4) + (1/162) * (a 3)^3 - (5/486) * (a 3) * (a 4)^3
  | 10 => -(1/12) * (a 0) * (a 2) - (1/24) * (a 1)^2 + (1/48) * (a 0) * (a 4)^2 + (1/24) * (a 1) * (a 3) * (a 4) + (1/48) * (a 2)^2 * (a 4) + (1/48) * (a 2) * (a 3)^2 - (1/96) * (a 2) * (a 4)^3 - (1/64) * (a 3)^2 * (a 4)^2 + (1/768) * (a 4)^5
  | 11 => -(1/9) * (a 0) * (a 1) + (1/27) * (a 0) * (a 3) * (a 4) + (1/27) * (a 1) * (a 2) * (a 4) + (1/54) * (a 1) * (a 3)^2 + (1/54) * (a 2)^2 * (a 3) - (2/243) * (a 1) * (a 4)^3 - (2/81) * (a 2) * (a 3) * (a 4)^2 - (2/243) * (a 3)^3 * (a 4) + (7/1458) * (a 3) * (a 4)^4
  | 12 => -(5/72) * (a 0)^2 + (5/216) * (a 0) * (a 2) * (a 4) + (5/432) * (a 0) * (a 3)^2 + (5/432) * (a 1)^2 * (a 4) + (5/216) * (a 1) * (a 2) * (a 3) + (5/1296) * (a 2)^3 - (35/7776) * (a 0) * (a 4)^3 - (35/2592) * (a 1) * (a 3) * (a 4)^2 - (35/5184) * (a 2)^2 * (a 4)^2 - (35/2592) * (a 2) * (a 3)^2 * (a 4) - (35/31104) * (a 3)^4 + (455/186624) * (a 2) * (a 4)^4 + (455/93312) * (a 3)^2 * (a 4)^3 - (1729/6718464) * (a 4)^6
  | _ => 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
def sqrtCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => (1/12) * (a 4)
  | 3 => (1/6) * (a 3)
  | 4 => (1/4) * (a 2) - (19/288) * (a 4)^2
  | 5 => (1/3) * (a 1) - (1/8) * (a 3) * (a 4)
  | 6 => (5/12) * (a 0) - (13/144) * (a 2) * (a 4) - (7/144) * (a 3)^2 + (197/10368) * (a 4)^3
  | 7 => -(1/36) * (a 1) * (a 4) - (1/24) * (a 2) * (a 3) + (37/1728) * (a 3) * (a 4)^2
  | 8 => (1/16) * (a 0) * (a 4) + (1/24) * (a 1) * (a 3) + (5/288) * (a 2)^2 - (19/1152) * (a 2) * (a 4)^2 - (1/64) * (a 3)^2 * (a 4) + (403/165888) * (a 4)^4
  | 9 => (11/72) * (a 0) * (a 3) + (5/36) * (a 1) * (a 2) - (43/864) * (a 1) * (a 4)^2 - (85/864) * (a 2) * (a 3) * (a 4) - (43/2592) * (a 3)^3 + (1739/62208) * (a 3) * (a 4)^3
  | 10 => (13/48) * (a 0) * (a 2) + (19/144) * (a 1)^2 - (247/3456) * (a 0) * (a 4)^2 - (125/864) * (a 1) * (a 3) * (a 4) - (251/3456) * (a 2)^2 * (a 4) - (43/576) * (a 2) * (a 3)^2 + (173/4608) * (a 2) * (a 4)^3 + (2365/41472) * (a 3)^2 * (a 4)^2 - (28715/5971968) * (a 4)^5
  | 11 => (5/12) * (a 0) * (a 1) - (5/32) * (a 0) * (a 3) * (a 4) - (23/144) * (a 1) * (a 2) * (a 4) - (1/12) * (a 1) * (a 3)^2 - (49/576) * (a 2)^2 * (a 3) + (385/10368) * (a 1) * (a 4)^3 + (265/2304) * (a 2) * (a 3) * (a 4)^2 + (5/128) * (a 3)^3 * (a 4) - (7615/331776) * (a 3) * (a 4)^4
  | 12 => (85/288) * (a 0)^2 - (221/1728) * (a 0) * (a 2) * (a 4) - (119/1728) * (a 0) * (a 3)^2 - (113/1728) * (a 1)^2 * (a 4) - (127/864) * (a 1) * (a 2) * (a 3) - (265/10368) * (a 2)^3 + (3349/124416) * (a 0) * (a 4)^3 + (1799/20736) * (a 1) * (a 3) * (a 4)^2 + (409/9216) * (a 2)^2 * (a 4)^2 + (1891/20736) * (a 2) * (a 3)^2 * (a 4) + (967/124416) * (a 3)^4 - (98645/5971968) * (a 2) * (a 4)^4 - (50255/1492992) * (a 3)^2 * (a 4)^3 + (772193/429981696) * (a 4)^6
  | _ => 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
def exteriorWeight (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => -(1/4) * (a 4)
  | 3 => -(1/3) * (a 3)
  | 4 => -(5/12) * (a 2) + (61/288) * (a 4)^2
  | 5 => -(1/2) * (a 1) + (1/2) * (a 3) * (a 4)
  | 6 => -(7/12) * (a 0) + (83/144) * (a 2) * (a 4) + (41/144) * (a 3)^2 - (1999/10368) * (a 4)^3
  | 7 => (47/72) * (a 1) * (a 4) + (23/36) * (a 2) * (a 3) - (559/864) * (a 3) * (a 4)^2
  | 8 => (35/48) * (a 0) * (a 4) + (17/24) * (a 1) * (a 3) + (101/288) * (a 2)^2 - (2473/3456) * (a 2) * (a 4)^2 - (409/576) * (a 3)^2 * (a 4) + (29779/165888) * (a 4)^4
  | 9 => (7/9) * (a 0) * (a 3) + (55/72) * (a 1) * (a 2) - (1355/1728) * (a 1) * (a 4)^2 - (167/108) * (a 2) * (a 3) * (a 4) - (83/324) * (a 3)^3 + (379/486) * (a 3) * (a 4)^3
  | 10 => (119/144) * (a 0) * (a 2) + (59/144) * (a 1)^2 - (2947/3456) * (a 0) * (a 4)^2 - (1445/864) * (a 1) * (a 3) * (a 4) - (319/384) * (a 2)^2 * (a 4) - (1429/1728) * (a 2) * (a 3)^2 + (104711/124416) * (a 2) * (a 4)^3 + (52085/41472) * (a 3)^2 * (a 4)^2 - (1009631/5971968) * (a 4)^5
  | 11 => (7/8) * (a 0) * (a 1) - (259/144) * (a 0) * (a 3) * (a 4) - (1535/864) * (a 1) * (a 2) * (a 4) - (85/96) * (a 1) * (a 3)^2 - (761/864) * (a 2)^2 * (a 3) + (18733/20736) * (a 1) * (a 4)^3 + (27829/10368) * (a 2) * (a 3) * (a 4)^2 + (4619/5184) * (a 3)^3 * (a 4) - (49847/55296) * (a 3) * (a 4)^4
  | 12 => (133/288) * (a 0)^2 - (3269/1728) * (a 0) * (a 2) * (a 4) - (1631/1728) * (a 0) * (a 3)^2 - (1625/1728) * (a 1)^2 * (a 4) - (1615/864) * (a 1) * (a 2) * (a 3) - (3217/10368) * (a 2)^3 + (120085/124416) * (a 0) * (a 4)^3 + (59231/20736) * (a 1) * (a 3) * (a 4)^2 + (39307/27648) * (a 2)^2 * (a 4)^2 + (58771/20736) * (a 2) * (a 3)^2 * (a 4) + (29287/124416) * (a 3)^4 - (5718797/5971968) * (a 2) * (a 4)^4 - (2849063/1492992) * (a 3)^2 * (a 4)^3 + (68971889/429981696) * (a 4)^6
  | _ => 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem inverse_coefficients (p : ℂ[X]) (pt : p.coeff 6=1) (pc : p.coeff 5=0)
    (G : PowerSeries ℂ) (g0 : PowerSeries.coeff 0 G=1) (g1 : PowerSeries.coeff 1 G=0)
    (he : ∀ k, (∑ j∈range (6+1), p.coeff j *
      (if 6-j≤k then PowerSeries.coeff (k-(6-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ)) :
    ∀ k≤12, PowerSeries.coeff k G = inverseCoeff p.coeff k := by
  have pw := coeff_power G g0 g1
  have g2 : PowerSeries.coeff 2 G = inverseCoeff p.coeff 2 := by
    have e := he 2
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 4 0 (by decide),pw 6 2 (by decide)] at e ⊢
    linear_combination e/6
  have g3 : PowerSeries.coeff 3 G = inverseCoeff p.coeff 3 := by
    have e := he 3
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 3 0 (by decide),pw 4 1 (by decide),pw 6 3 (by decide),g2] at e ⊢
    linear_combination e/6
  have g4 : PowerSeries.coeff 4 G = inverseCoeff p.coeff 4 := by
    have e := he 4
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 2 0 (by decide),pw 3 1 (by decide),pw 4 2 (by decide),pw 6 4 (by decide),g2,g3] at e ⊢
    linear_combination e/6
  have g5 : PowerSeries.coeff 5 G = inverseCoeff p.coeff 5 := by
    have e := he 5
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 1 0 (by decide),pw 2 1 (by decide),pw 3 2 (by decide),pw 4 3 (by decide),pw 6 5 (by decide),g2,g3,g4] at e ⊢
    linear_combination e/6
  have g6 : PowerSeries.coeff 6 G = inverseCoeff p.coeff 6 := by
    have e := he 6
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 0 (by decide),pw 1 1 (by decide),pw 2 2 (by decide),pw 3 3 (by decide),pw 4 4 (by decide),pw 6 6 (by decide),g2,g3,g4,g5] at e ⊢
    linear_combination e/6
  have g7 : PowerSeries.coeff 7 G = inverseCoeff p.coeff 7 := by
    have e := he 7
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 1 (by decide),pw 1 2 (by decide),pw 2 3 (by decide),pw 3 4 (by decide),pw 4 5 (by decide),pw 6 7 (by decide),g2,g3,g4,g5,g6] at e ⊢
    linear_combination e/6
  have g8 : PowerSeries.coeff 8 G = inverseCoeff p.coeff 8 := by
    have e := he 8
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 2 (by decide),pw 1 3 (by decide),pw 2 4 (by decide),pw 3 5 (by decide),pw 4 6 (by decide),pw 6 8 (by decide),g2,g3,g4,g5,g6,g7] at e ⊢
    linear_combination e/6
  have g9 : PowerSeries.coeff 9 G = inverseCoeff p.coeff 9 := by
    have e := he 9
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 3 (by decide),pw 1 4 (by decide),pw 2 5 (by decide),pw 3 6 (by decide),pw 4 7 (by decide),pw 6 9 (by decide),g2,g3,g4,g5,g6,g7,g8] at e ⊢
    linear_combination e/6
  have g10 : PowerSeries.coeff 10 G = inverseCoeff p.coeff 10 := by
    have e := he 10
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 4 (by decide),pw 1 5 (by decide),pw 2 6 (by decide),pw 3 7 (by decide),pw 4 8 (by decide),pw 6 10 (by decide),g2,g3,g4,g5,g6,g7,g8,g9] at e ⊢
    linear_combination e/6
  have g11 : PowerSeries.coeff 11 G = inverseCoeff p.coeff 11 := by
    have e := he 11
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 5 (by decide),pw 1 6 (by decide),pw 2 7 (by decide),pw 3 8 (by decide),pw 4 9 (by decide),pw 6 11 (by decide),g2,g3,g4,g5,g6,g7,g8,g9,g10] at e ⊢
    linear_combination e/6
  have g12 : PowerSeries.coeff 12 G = inverseCoeff p.coeff 12 := by
    have e := he 12
    norm_num [sum_range_succ,pc,pt,PowerSeries.coeff_one,powerCoeff,inverseCoeff,g0,g1,pw 0 6 (by decide),pw 1 7 (by decide),pw 2 8 (by decide),pw 3 9 (by decide),pw 4 10 (by decide),pw 6 12 (by decide),g2,g3,g4,g5,g6,g7,g8,g9,g10,g11] at e ⊢
    linear_combination e/6
  intro k hk
  interval_cases k <;> first | exact g0 | exact g1 | exact g2 | exact g3 | exact g4 | exact g5 | exact g6 | exact g7 | exact g8 | exact g9 | exact g10 | exact g11 | exact g12
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem sqrt_coefficients (a : ℕ → ℂ) (G U : PowerSeries ℂ)
    (u0 : PowerSeries.coeff 0 U=1) (ge : ∀ k≤12, PowerSeries.coeff k G=inverseCoeff a k)
    (he : ∀ k, PowerSeries.coeff k (U^2) = (1-(k:ℂ))*PowerSeries.coeff k G) :
    ∀ k≤12, PowerSeries.coeff k U=sqrtCoeff a k := by
  have u1 : PowerSeries.coeff 1 U = sqrtCoeff a 1 := by
    have e := he 1
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,u0,ge 1 (by decide),inverseCoeff,sqrtCoeff] at e ⊢
    exact e
  have u2 : PowerSeries.coeff 2 U = sqrtCoeff a 2 := by
    have e := he 2
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,u0,ge 2 (by decide),inverseCoeff,sqrtCoeff,u1] at e ⊢
    linear_combination e/2
  have u3 : PowerSeries.coeff 3 U = sqrtCoeff a 3 := by
    have e := he 3
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,u0,ge 3 (by decide),inverseCoeff,sqrtCoeff,u1,u2] at e ⊢
    linear_combination e/2
  have u4 : PowerSeries.coeff 4 U = sqrtCoeff a 4 := by
    have e := he 4
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,u0,ge 4 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3] at e ⊢
    linear_combination e/2
  have u5 : PowerSeries.coeff 5 U = sqrtCoeff a 5 := by
    have e := he 5
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,u0,ge 5 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4] at e ⊢
    linear_combination e/2
  have u6 : PowerSeries.coeff 6 U = sqrtCoeff a 6 := by
    have e := he 6
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,u0,ge 6 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5] at e ⊢
    linear_combination e/2
  have u7 : PowerSeries.coeff 7 U = sqrtCoeff a 7 := by
    have e := he 7
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,u0,ge 7 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6] at e ⊢
    linear_combination e/2
  have u8 : PowerSeries.coeff 8 U = sqrtCoeff a 8 := by
    have e := he 8
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,u0,ge 8 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7] at e ⊢
    linear_combination e/2
  have u9 : PowerSeries.coeff 9 U = sqrtCoeff a 9 := by
    have e := he 9
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,u0,ge 9 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8] at e ⊢
    linear_combination e/2
  have u10 : PowerSeries.coeff 10 U = sqrtCoeff a 10 := by
    have e := he 10
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,u0,ge 10 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8,u9] at e ⊢
    linear_combination e/2
  have u11 : PowerSeries.coeff 11 U = sqrtCoeff a 11 := by
    have e := he 11
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,u0,ge 11 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10] at e ⊢
    linear_combination e/2
  have u12 : PowerSeries.coeff 12 U = sqrtCoeff a 12 := by
    have e := he 12
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,u0,ge 12 (by decide),inverseCoeff,sqrtCoeff,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11] at e ⊢
    linear_combination e/2
  intro k hk
  interval_cases k <;> first | exact u0 | exact u1 | exact u2 | exact u3 | exact u4 | exact u5 | exact u6 | exact u7 | exact u8 | exact u9 | exact u10 | exact u11 | exact u12
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem weighted_coefficients (a : ℕ → ℂ) (G U : PowerSeries ℂ)
    (g0 : PowerSeries.coeff 0 G=1) (g1 : PowerSeries.coeff 1 G=0)
    (ge : ∀ k≤12, PowerSeries.coeff k G=inverseCoeff a k)
    (ue : ∀ k≤12, PowerSeries.coeff k U=sqrtCoeff a k) :
    ∀ k≤12, PowerSeries.coeff k (G^k * U)=exteriorWeight a k := by
  have pw (m k : ℕ) (hk : k≤12) : PowerSeries.coeff k (G^m) =
      powerCoeff (m:ℂ) (inverseCoeff a) k := by
    rw [coeff_power G g0 g1 m k hk]
    interval_cases k <;> simp (disch := decide) only [powerCoeff,ge]
  intro k hk
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  interval_cases k <;> simp (disch := decide) only [sum_range_succ,Finset.sum_range_zero,
    Nat.zero_sub,Nat.reduceSub,Nat.sub_zero,zero_add,pw,ue]
    <;> norm_num [powerCoeff,inverseCoeff,sqrtCoeff,exteriorWeight] <;> ring
end EHP.Certificates.SexticDeformation
end
end
