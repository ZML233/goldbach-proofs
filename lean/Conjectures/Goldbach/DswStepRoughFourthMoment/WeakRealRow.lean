import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakUnits

section
-- WeakRealRow
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def invC (A c : Polynomial K) : Polynomial K :=
  if h : IsCoprime A c then (Classical.choose h) % c else 0

theorem invC_ok {A c : Polynomial K} (h : IsCoprime A c) : c ∣ A*invC A c-1 := by
  let B := Classical.choose h
  let W := Classical.choose (Classical.choose_spec h)
  have hBW : B*A+W*c=1 := Classical.choose_spec (Classical.choose_spec h)
  have h1 : c ∣ A*B-1 := Seat6ReducedResidue.div_bezout A B W c (by simpa only [mul_comm B A] using hBW)
  have h2 := dvd_mul_of_dvd_right (Seat6ReducedResidue.remainder_diff B c) A
  rw [invC,dif_pos h]
  convert dvd_sub h1 h2 using 1 <;> dsimp [B] <;> ring

theorem inverse_selection (A c : Polynomial K) (r : ℕ) (hm : c.Monic) (hd : c.natDegree=r)
    (F : Polynomial K→ℂ) :
    (∑ z ∈ (Mi.V K r).filter (fun z => c ∣ A*z-1), F z) =
       if IsCoprime A c then F (invC A c) else 0 := by
  classical
  by_cases h : IsCoprime A c
  · rw [if_pos h]
    have hi : invC A c ∈ Mi.V K r := by
      rw [←hd,Mi.memV,←degree_eq_natDegree hm.ne_zero,invC,dif_pos h]
      exact degree_mod_lt _ hm.ne_zero
    have he : (Mi.V K r).filter (fun z => c ∣ A*z-1) = {invC A c} := by
      ext z
      rw [mem_singleton,mem_filter]
      constructor
      · rintro ⟨hz,he⟩
        have h0 : c ∣ A*(z-invC A c) := by
          convert dvd_sub he (invC_ok h) using 1 <;> ring
        have eq := Polynomial.mod_eq_of_dvd_sub (h.symm.dvd_of_dvd_mul_left h0)
        have H (y : Polynomial K) (hy : y∈Mi.V K r) : y % c=y := by
          apply (Polynomial.mod_eq_self_iff hm.ne_zero).mpr
          simpa [degree_eq_natDegree hm.ne_zero,hd] using Mi.memV.mp hy
        simpa only [H _ hz,H _ hi] using eq
      · rintro rfl; exact ⟨hi,invC_ok h⟩
    rw [he,sum_singleton]
  · rw [if_neg h]
    apply sum_eq_zero
    intro z hz
    obtain ⟨w,hw⟩ := (mem_filter.mp hz).2
    exfalso
    apply h
    exact ⟨z,-w,by linear_combination hw⟩

def rowweight (f : Polynomial K→ℂ) (b : K→ℂ) (H : ℕ) (ds : Multiset ℕ)
    (v : Polynomial K×Polynomial K) : ℂ :=
  if IsCoprime v.2 v.1 ∧ Squarefree v.1 ∧ Seat6PrimitiveRow.dt v.1 = ds
    then Seat6PrimitiveRow.W f v.1 * b (v.2.coeff (H-1)) else 0

def rowphase (ψ : K→ℂ) (θ u c w : Polynomial K) (v : Polynomial K×Polynomial K) :=
  if IsCoprime v.1 c then
    Mi.E ψ v.1 (θ*u*v.2) * Mi.E ψ c (w*v.2*invC v.1 c) else 0

theorem primitive_row (ψ : K→ℂ) (f : Polynomial K→ℂ) (b : K→ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : Polynomial K) (hc : c∈Mi.M K r) :
    Seat6ExactRow.prim ψ f b a H r ds u c w =
    ∑ v ∈ (Mi.M K a) ×ˢ (Mi.V K H).erase 0,
       rowweight f b H ds v * rowphase ψ (X^(a-H)) u c w v := by
  obtain ⟨hm,hd⟩ := Mi.miff.mp hc
  rw [sum_product]
  unfold Seat6ExactRow.prim
  apply sum_congr rfl;intro A _
  apply sum_congr rfl;intro t _
  simp only [Seat6PrimitiveRow.term, rowweight, rowphase,
    inverse_selection A c r hm hd]
  by_cases h : IsCoprime t A <;> by_cases h' : Squarefree A ∧ Seat6PrimitiveRow.dt A = ds <;>
      by_cases h'' : IsCoprime A c <;> simp [h,h',h'',mul_assoc]

end DSWWeak
end
end
