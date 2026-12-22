import Conjectures.Goldbach.DswStepRamanujanRoughCoeff

section
-- SharedFourier4
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWSharedFourier
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma add_orth (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1) (s:K) :
    (∑ v:K, ψ (v*s))=if s=0 then (Fintype.card K:ℂ) else 0 := by
  have hz : ψ 0=1 := by
    have hn0 : ψ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn];norm_num)
    apply mul_left_cancel₀ hn0
    rw [←ha,add_zero,mul_one]
  split_ifs with h
  · simp [h,hz]
  · obtain ⟨c,hc⟩ := hnt
    let u:=c/s
    have hu : u*s=c := div_mul_cancel₀ c h
    let T:=∑v:K,ψ (v*s)
    have he : T*ψ c=T := by
      dsimp only [T];rw [Finset.sum_mul]
      apply Finset.sum_nbij' (fun v=>v+u) (fun v=>v-u)
      · simp
      · simp
      · intro v _;exact add_sub_cancel_right _ _
      · intro v _;exact sub_add_cancel _ _
      · intro v hv;rw [add_mul,hu,ha]
    exact (mul_eq_zero.mp (show T*(ψ c-1)=0 by rw [mul_sub,he,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hc)

def weight (ψ b:K→ℂ) (v:K) := (∑ y:K, b y*ψ (-(v*y)))/(Fintype.card K:ℂ)

theorem fourier (ψ b:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1) (x:K) :
    b x = ∑v:K, weight ψ b v*ψ (v*x) := by
  let q : ℂ:=Fintype.card K
  have hq : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  symm
  calc _ = (∑ v:K, ∑ y:K, b y*ψ (v*(x-y)))/q := by
         rw [div_eq_mul_inv,Finset.sum_mul]
         apply sum_congr rfl; intro v hv
         unfold weight; change _/q*_=_*q⁻¹
         rw [div_mul_eq_mul_div,div_eq_mul_inv,Finset.sum_mul]
         congr 1;apply sum_congr rfl;intro y _
         rw [mul_assoc,←ha,show -(v*y)+v*x=v*(x-y) by ring]
       _ = (∑ y:K, b y*(if x-y=0 then q else 0))/q := by
         rw [sum_comm];congr 1;apply sum_congr rfl;intro y hy
         rw [←mul_sum,add_orth ψ ha hn hnt]
       _ = b x := by
         simp only [sub_eq_zero,ite_mul,mul_ite,mul_zero]
         simp [hq]

theorem weight_le (ψ b:K→ℂ) (hψ:∀x,‖ψ x‖=1) (hb:∀x,‖b x‖≤1) (v:K) : ‖weight ψ b v‖≤1 := by
  have hq : 0 < ‖(Fintype.card K:ℂ)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  unfold weight;rw [norm_div,div_le_one hq]
  calc _ ≤ ∑ y : K, ‖b y*ψ (-(v*y))‖ := norm_sum_le _ _
       _ ≤ ∑ _y:K,(1:ℝ) := by apply sum_le_sum;intro y _;rw [norm_mul,hψ,mul_one];exact hb y
       _ = _ := by simp


theorem digit_phase (ψ:K→ℂ) (v:K) (x:K[X]) (h:ℕ) (hh:0<h) (hx:x∈Mi.V K h) :
    ψ (v*x.coeff (h-1))=Mi.E ψ (X^h) (C v*x) := by
  unfold Mi.E
  rw [natDegree_X_pow,(Polynomial.mod_eq_self_iff (pow_ne_zero _ X_ne_zero)).mpr ?_,coeff_C_mul]
  by_cases hv : v=0
  · simp [hv]
  · rw [degree_C_mul hv,degree_X_pow];exact Mi.memV.mp hx
end DSWSharedFourier
end
end
