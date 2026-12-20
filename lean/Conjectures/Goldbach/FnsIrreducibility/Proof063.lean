import Conjectures.Goldbach.FnsIrreducibility.Proof060
import Conjectures.Goldbach.FnsIrreducibility.Proof062

/- Geom11 -/
section
noncomputable section
namespace FNSBridge.Mod11
open WeierstrassCurve WeierstrassCurve.Affine FNS29 Mod13
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

section
variable {E : WeierstrassCurve ℚ} {P : GeometricPoint E}
set_option maxHeartbeats 1400000 in

theorem mult_ne_zero (ho : addOrderOf P=11) {i : ℕ} (lo : 0 < i) (hi : i < 11) : i • P ≠ 0 := by
  intro h
  have he := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rw [ho] at he
  exact Nat.not_dvd_of_pos_of_lt lo hi he
set_option maxHeartbeats 1400000 in

theorem ax_distinct (ho : addOrderOf P=11) {i j : ℕ} (li : 0 < i) (lj : 0 < j)
    (hi : i≤5) (hj : j≤5) (ne : i≠j) : ax (i • P) ≠ ax (j • P) := by
  apply ax_ne_of (mult_ne_zero ho li (by omega)) (mult_ne_zero ho lj (by omega))
  · intro e
    rw [nsmul_eq_nsmul_iff_modEq,ho,Nat.ModEq,Nat.mod_eq_of_lt (by omega : i < 11),
      Nat.mod_eq_of_lt (by omega : j < 11)] at e
    exact ne e
  · intro e
    exact mult_ne_zero ho (by omega : 0 < i+j) (by omega) (by rw [add_smul,e,neg_add_cancel])
set_option maxHeartbeats 1400000 in

theorem ax_mult (ho : addOrderOf P=11) {i j : ℕ}
    (h : i % 11=j ∨ i % 11+j=11) : ax (i • P) = ax (j • P) := by
  have he : i • P=(i % 11) • P := by
    rw [nsmul_eq_nsmul_iff_modEq,ho,Nat.ModEq,Nat.mod_mod]
  rw [he]
  rcases h with h|h
  · rw [h]
  have hh : (i % 11) • P= -(j • P) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add_smul,h,← ho,addOrderOf_nsmul_eq_zero]
  rw [hh,ax_neg]

end
variable {a b : ℤ} {P : GeometricPoint (frey a b)}
set_option maxHeartbeats 1400000 in

theorem step_ne (ho : addOrderOf P=11) : step P ≠ 0 := by
  apply sub_ne_zero.mpr
  simpa using ax_distinct ho (i:=2) (j:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 1400000 in

theorem ratio_ne (ho : addOrderOf P=11) {i : ℕ} (hi : 3 ≤ i) (hj : i ≤ 5) :
    ratio P i ≠ 0 ∧ ratio P i ≠ 1 := by
  have hn : ax (i • P) ≠ ax P := by
    simpa using ax_distinct ho (i:=i) (j:=1) (by omega) (by decide) hj (by decide) (by omega)
  refine ⟨div_ne_zero (sub_ne_zero.mpr hn) (step_ne ho),fun e => ?_⟩
  rw [ratio,div_eq_one_iff_eq (step_ne ho),step,sub_left_inj] at e
  exact ax_distinct ho (i:=i) (j:=2) (by omega) (by decide) hj (by decide) (by omega) e
set_option maxHeartbeats 1400000 in

theorem ratio_rec (ho : addOrderOf P=11) {i : ℕ} (hi : 3 ≤ i) (hj : i ≤ 5) :
    ratio P i ^2*ratio P (i+1)*ratio P (i-1) = coeff P*(1-ratio P i) := by
  have hp : P ≠ 0 := by simpa using mult_ne_zero ho (i:=1) (by decide) (by decide)
  have hn : ax (i • P) ≠ ax P := by
    simpa using ax_distinct ho (i:=i) (j:=1) (by omega) (by decide) hj (by decide) (by omega)
  have e := abscissa_rec hp (mult_ne_zero ho (i:=2) (by decide) (by decide))
    (mult_ne_zero ho (i:=i) (by omega) (by omega)) hn
  rw [← succ_nsmul,show i • P-P=(i-1) • P from
    (by rw [sub_eq_iff_eq_add,← succ_nsmul,show i-1+1=i by omega])] at e
  unfold ratio coeff
  field_simp [step_ne ho]
  unfold step
  linear_combination e
set_option maxHeartbeats 1400000 in

theorem close11 {k q t u : (AlgebraicClosure ℚ)} (ht : t ≠ 0) (ht1 : t ≠ 1) (hq : q ≠ 0)
    (hq1 : q ≠ 1) (hu : u ≠ 0)
    (e3 : t^2*q=k*(1-t)) (e4 : q^2*u*t=k*(1-q))
    (e5 : u^2*u*q=k*(1-u)) :
    k=q*t^2/(1-t) ∧ u=t*(q-1)/(q*(t-1)) ∧ link q ((t-1)/(q-1))=0 := by
  have ht' := sub_ne_zero.mpr ht1
  have ht'' := sub_ne_zero.mpr ht1.symm
  have hq' := sub_ne_zero.mpr hq1
  have ek : k=q*t^2/(1-t) := by rw [eq_div_iff ht'',← e3,mul_comm]
  have eu : u=t*(q-1)/(q*(t-1)) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hq) ht)
    rw [show q^2*t*u=q^2*u*t by ring,e4,ek]
    field_simp
    ring
  have ev : u=q*(q-t)/(q-1)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu) hq)
    rw [show u^2*q*u=u^2*u*q by ring,e5,ek,eu]
    field_simp
    ring
  refine ⟨ek,eu,?_⟩
  rw [eu] at ev
  unfold link
  field_simp at ev ⊢
  linear_combination ev
set_option maxHeartbeats 1400000 in

theorem chain (ho : addOrderOf P=11) :
    let t := ratio P 3
    let q := ratio P 4
    coeff P=q*t^2/(1-t) ∧ ratio P 5=t*(q-1)/(q*(t-1)) ∧ link q ((t-1)/(q-1))=0 := by
  have h2 : ratio P 2 = 1 := div_self (step_ne ho)
  have h6 : ratio P 6=ratio P 5 := by unfold ratio; rw [ax_mult ho (i:=6) (j:=5) (by decide)]
  have h3 := ratio_ne ho (i:=3) (by decide) (by decide)
  have h4 := ratio_ne ho (i:=4) (by decide) (by decide)
  have h5 := ratio_ne ho (i:=5) (by decide) (by decide)
  apply close11 h3.1 h3.2 h4.1 h4.2 h5.1
  · simpa only [show 3-1=2 by rfl,h2,mul_one] using ratio_rec ho (i:=3) (by decide) (by decide)
  · exact ratio_rec ho (i:=4) (by decide) (by decide)
  · simpa only [show 5+1=6 by rfl,h6] using ratio_rec ho (i:=5) (by decide) (by decide)

end FNSBridge.Mod11
end
end

/- Action11 -/
section
noncomputable section
namespace FNSBridge.Mod11
open WeierstrassCurve WeierstrassCurve.Affine FNS29 Mod13
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {a b : ℤ} {P : GeometricPoint (frey a b)}
set_option maxHeartbeats 1400000 in

theorem double_order (ho : addOrderOf P=11) : addOrderOf (2 • P)=11 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply addOrderOf_eq_prime _ (mult_ne_zero ho (by decide) (by decide))
  rw [smul_comm,← ho,addOrderOf_nsmul_eq_zero,nsmul_zero]
set_option maxHeartbeats 1400000 in

theorem shifted (ho : addOrderOf P=11) :
    ratio (2 • P) 4=(ratio P 3-1)/(ratio P 4-1) ∧
    ratio (2 • P) 3=(ratio P 5-1)/(ratio P 4-1) := by
  have ha := step_ne ho
  have hb := step_ne (double_order ho)
  have hc := sub_ne_zero.mpr (ratio_ne ho (i:=4) (by decide) (by decide)).2
  constructor <;> apply (eq_div_iff hc).mpr <;> unfold ratio <;>
    rw [← mul_smul] <;> norm_num <;>
    first | rw [ax_mult ho (i:=8) (j:=3) (by decide)] | rw [ax_mult ho (i:=6) (j:=5) (by decide)]
  all_goals
    field_simp
    unfold step
    rw [← mul_smul]
    norm_num
    ring
set_option maxHeartbeats 1400000 in

theorem law {q r t u : (AlgebraicClosure ℚ)} (hq : q ≠ 0) (hq1 : q ≠ 1) (hr : r ≠ 0) (hr1 : r ≠ 1)
    (ht : t=1+r*(q-1)) (hu : u=t*(q-1)/(q*(t-1))) (h : link q r=0) :
    ty r (((u-1)/(q-1)-1)/(r-1))= -ty r q := by
  have hq' := sub_ne_zero.mpr hq1
  have hr' := sub_ne_zero.mpr hr1
  have he : q*r*u=t := by
    rw [hu,ht,add_sub_cancel_left]
    field_simp
  have hh : r^2*(u-q)+(r^2*q-2*r+1)*(t-q)=0 := by
    apply mul_left_cancel₀ hq
    unfold link at h
    rw [ht] at he ⊢
    linear_combination r*he+(q*r-q-r)*h
  have hx : 2*r^2*(((u-1)/(q-1)-1)/(r-1))-2*r+1= -(2*r^2*q-2*r+1) := by
    rw [ht] at hh
    field_simp
    linear_combination 2*hh
  unfold ty
  rw [hx,mul_neg,neg_div]
set_option maxHeartbeats 1400000 in

def pair (P : GeometricPoint (frey a b)) :=
  (tx (ratio P 4),ty (ratio P 4) (ratio (2 • P) 4))
set_option maxHeartbeats 1400000 in

theorem on_quotient (ho : addOrderOf P=11) :
    pair (2 • P)=pair P ∧
    (pair P).2^2=4*(pair P).1^3-4*(pair P).1^2-40*(pair P).1-79 := by
  have hq := ratio_ne ho (i:=4) (by decide) (by decide)
  have hr := ratio_ne (double_order ho) (i:=4) (by decide) (by decide)
  obtain ⟨_,hu,h⟩ := chain ho
  rw [← (shifted ho).1] at h
  obtain ⟨e,f,g⟩ := linked h hq.1 hq.2 hr.1 hr.2
  refine ⟨Prod.ext e.symm ?_,g⟩
  have ht : ratio P 3=1+ratio (2 • P) 4*(ratio P 4-1) := by
    rw [(shifted ho).1,div_mul_cancel₀ _ (sub_ne_zero.mpr hq.2)]
    ring
  change ty _ (ratio (2 • 2 • P) 4)=ty (ratio P 4) (ratio (2 • P) 4)
  rw [(shifted (double_order ho)).1,(shifted ho).2,law hq.1 hq.2 hr.1 hr.2 ht hu h,f]

end FNSBridge.Mod11
end
end

/- Rational11 -/
section
noncomputable section
namespace FNSBridge.Mod11
open WeierstrassCurve WeierstrassCurve.Affine FNS29 Mod13
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {a b : ℤ} {P : GeometricPoint (frey a b)}
set_option maxHeartbeats 1400000 in

theorem pair_fixed (ho : addOrderOf P=11) (m : ℤ) (hn : m • P ≠ 0) :
    pair (m • P)=pair P := by
  have ht : 11 • P = 0 := by rw [← ho,addOrderOf_nsmul_eq_zero]
  have he : ∀ n : ℕ, pair ((2^n:ℕ) • P) = pair P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_smul]
      have hh : addOrderOf ((2^n:ℕ) • P)=11 := by
        have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
        apply addOrderOf_eq_prime (by rw [smul_comm,ht,nsmul_zero])
        intro hz
        have hh := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
        rw [ho] at hh
        exact (by decide : ¬ 11 ∣ (2:ℕ)) ((by decide : Nat.Prime 11).dvd_of_dvd_pow hh)
      exact (on_quotient hh).1.trans ih
  have hu : ¬ (11:ℤ) ∣ m := by
    intro hm
    apply hn
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero,ho]
    exact hm
  have hv : ∀ x : ZMod 11, x ≠ 0 → ∃ n : Fin 10, (2:ZMod 11)^n.val=x := by decide +kernel
  obtain ⟨n,hn⟩ := hv m (fun e => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e))
  have hq : ((2:ℕ)^n.val) • P = m • P := by
    rw [← natCast_zsmul,← addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,ho,
      ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    exact hn.symm
  rw [← hq,he]
set_option maxHeartbeats 1400000 in

theorem rational_pair (ho : addOrderOf P=11)
    (hs : ∀ g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))), ∃ m : ℤ, Point.map (W':=(frey a b).toAffine) g.toAlgHom P = m • P) :
    ∃ x y : ℚ, (x:(AlgebraicClosure ℚ))=(pair P).1 ∧ (y:(AlgebraicClosure ℚ))=(pair P).2 ∧ y^2=4*x^3-4*x^2-40*x-79 := by
  have hh (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) : g (pair P).1=(pair P).1 ∧ g (pair P).2=(pair P).2 := by
    obtain ⟨m,hm⟩ := hs g
    have hn : m • P ≠ 0 := by
      rw [← hm]
      intro hz
      have h0 := Point.map_injective (W':=(frey a b).toAffine) g.toAlgHom
        (hz.trans (map_zero _).symm)
      rw [h0,addOrderOf_zero] at ho
      omega
    have ht := pair_fixed ho m hn
    rw [← hm] at ht
    simp only [pair,tx,ty,xd,yd,xn,yn,ratio,step,← map_nsmul,ax_map,Prod.mk.injEq] at ht
    simpa only [pair,tx,ty,xd,yd,xn,yn,ratio,step,map_mul,map_sub,map_add,map_pow,
      map_neg,map_one,map_ofNat,map_div₀] using ht
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) (pair P).1).mpr
    (fun g => (hh g).1)
  obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) (pair P).2).mpr
    (fun g => (hh g).2)
  refine ⟨x,y,by simpa using hx,by simpa using hy,?_⟩
  apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  rw [map_pow,map_sub,map_sub,map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,hx,hy]
  simpa using (on_quotient ho).2

end FNSBridge.Mod11
end
end
