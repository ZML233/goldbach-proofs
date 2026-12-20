import Conjectures.Goldbach.FnsIrreducibility.Proof057

/- OrbitRec13 -/
section
namespace FNSBridge.Mod13
variable {K : Type*} [Field K]
set_option maxHeartbeats 2700000 in

theorem close_rec {k t q u v : K} (ht : t ≠ 0) (ht1 : t ≠ 1) (hq : q ≠ 0)
    (hq1 : q ≠ 1) (hu : u ≠ 0)
    (e3 : t^2*q = k*(1-t)) (e4 : q^2*u*t = k*(1-q))
    (e5 : u^2*v*q = k*(1-u)) (e6 : v^2*v*u = k*(1-v)) :
    k=q*t^2/(1-t) ∧ curve q t = 0 ∧
    -(1-q)*(q-u)*(u-t)*(t-v)*v = orbitQ q t := by
  have ht' := sub_ne_zero.mpr ht1
  have ht'' := sub_ne_zero.mpr ht1.symm
  have hq' := sub_ne_zero.mpr hq1
  have ek : k=q*t^2/(1-t) := by rw [eq_div_iff ht'',← e3,mul_comm]
  have eu : u=t*(q-1)/(q*(t-1)) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hq) ht)
    rw [show q^2*t*u=q^2*u*t by ring,e4,ek]
    field_simp
    ring
  have ev : v=q*(q-t)/(q-1)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu) hq)
    rw [show u^2*q*v=u^2*v*q by ring,e5,ek,eu]
    field_simp
    ring
  refine ⟨ek,?_,?_⟩
  · have e : v^2*v*u-k*(1-v) = -q*t/((q-1)^5*(t-1))*curve q t := by
      rw [ev,ek,eu]
      unfold curve
      field_simp
      ring
    rw [e6,sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq) ht) (mul_ne_zero (pow_ne_zero _ hq') ht'))
  · rw [ev,eu]
    unfold orbitQ orbitN orbitD
    field_simp
    ring

end FNSBridge.Mod13
end

/- OrbitScale13 -/
section
namespace FNSBridge.Mod13
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in

theorem compute_invariants {q t k X A B : K} (hq : q ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1)
    (ek : k=q*t^2/(1-t))
    (et : t=k+2*(3*X^2+A)) (ex : k*(1+3*X)=(3*X^2+A)^2)
    (eb : k=4*(X^3+A*X+B)) :
    -48*A = fourQ q t ∧ -16*(4*A^3+27*B^2) = discQ q t := by
  have ht' := sub_ne_zero.mpr ht1
  have ht'' := sub_ne_zero.mpr ht1.symm
  have hk : k ≠ 0 := by rw [ek]; exact div_ne_zero (mul_ne_zero hq (pow_ne_zero _ ht)) ht''
  have ea : A=(t-k)/2-3*X^2 := by linear_combination -et / 2
  have eb' : B=k/4-X^3-A*X := by linear_combination -eb / 4
  have eg : 4*k*(1+3*X)=(t-k)^2 := by rw [et]; linear_combination 4*ex
  have eh : X= -(q^2*t^2+2*q*t^2+2*q*t-4*q+t^2-2*t+1)/(12*q*(t-1)) := by
    apply mul_left_cancel₀ (mul_ne_zero (show (12:K) ≠ 0 by norm_num) hk)
    rw [show 12*k*X=(t-k)^2-4*k by linear_combination eg,ek]
    field_simp
    ring
  rw [eb',ea,eh,ek]
  constructor
  · unfold fourQ fourN fourD
    field_simp
    ring
  · unfold discQ discN discD
    field_simp
    ring

end FNSBridge.Mod13
end
