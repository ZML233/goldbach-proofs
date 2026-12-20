import Conjectures.Goldbach.FnsIrreducibility.Proof057

/- Link11 -/
section
namespace FNSBridge.Mod11
variable {K : Type*} [Field K]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
def link (q r : K) := q^2*r^2-2*q*r+q+r-1
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
def xn (q : K) := -q^5 + 3*q^4 - 5*q^3 + 7*q^2 - 4*q + 1
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
def yn (q : K) := (q^3 - 4*q^2 + 6*q - 2)*(q^3 + q^2 - q + 1)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
def xd (q : K) := q^2*(q-1)^2
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
def yd (q : K) := q^3*(q-1)^3
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
def tx (q : K) := xn q/xd q
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
def ty (q r : K) := yn q*(2*q^2*r-2*q+1)/yd q
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in

theorem linked {q r : K} (h : link q r=0) (hq : q ≠ 0) (hq1 : q ≠ 1)
    (hr : r ≠ 0) (hr1 : r ≠ 1) :
    tx q=tx r ∧ ty q r= -ty r q ∧ (ty q r)^2=4*(tx q)^3-4*(tx q)^2-40*tx q-79 := by
  have nq : xd q ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ (sub_ne_zero.mpr hq1))
  have nr : xd r ≠ 0 := mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ (sub_ne_zero.mpr hr1))
  have mq : yd q ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ (sub_ne_zero.mpr hq1))
  have mr : yd r ≠ 0 := mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ (sub_ne_zero.mpr hr1))
  unfold link at h
  refine ⟨?_,?_,?_⟩
  · unfold tx
    rw [div_eq_div_iff nq nr]
    unfold xn xd
    linear_combination (-(q - r)*(q^2*r^2 - 2*q^2*r + q^2 - 2*q*r^2 + 4*q*r - q + r^2 - r))*h
  · unfold ty
    rw [← neg_div,div_eq_div_iff mq mr]
    unfold yn yd
    linear_combination (2*(q^6*r^5 - 3*q^6*r^4 + 3*q^6*r^3 - q^6*r^2 + q^5*r^6 - 6*q^5*r^5 + 11*q^5*r^4 - 4*q^5*r^3 -
      3*q^5*r^2 + 4*q^5*r - q^5 - 3*q^4*r^6 + 11*q^4*r^5 - 13*q^4*r^4 - 5*q^4*r^3 + 12*q^4*r^2 - 9*q^4*r +
      2*q^4 + 3*q^3*r^6 - 4*q^3*r^5 - 5*q^3*r^4 + 15*q^3*r^3 - 9*q^3*r^2 + 5*q^3*r - q^3 - q^2*r^6 -
      3*q^2*r^5 + 12*q^2*r^4 - 9*q^2*r^3 + 4*q*r^5 - 9*q*r^4 + 5*q*r^3 - r^5 + 2*r^4 - r^3))*h
  · unfold tx ty
    rw [div_pow,show yd q^2=xd q^3 by unfold yd xd;ring]
    field_simp
    unfold yn xn xd
    linear_combination (4*q^2*(q^3 - 4*q^2 + 6*q - 2)^2*(q^3 + q^2 - q + 1)^2)*h

end FNSBridge.Mod11
end
