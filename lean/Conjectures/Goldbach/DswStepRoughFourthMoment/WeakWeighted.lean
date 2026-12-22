import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakRealRow
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakTuple

section
-- WeakWeighted
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def pick4 (i : Fin 4) (z : ℂ) := if i.val<2 then z else conj z
def wt4 (wt : Polynomial K×Polynomial K → ℂ) (x : Rows K) := ∏ i, pick4 i (wt (x i))
def invNum (c : Polynomial K) (x : Rows K) :=
    ∑ i, signed i (x i).2 * invC (x i).1 c

lemma pick_mul (i : Fin 4) (z t : ℂ) : pick4 i (z*t)=pick4 i z*pick4 i t := by
  by_cases h : i.val<2 <;> simp [pick4,h]

theorem weighted_four (s : Finset (Polynomial K×Polynomial K)) (v : Polynomial K×Polynomial K→ℂ) :
    ((‖∑ z ∈ s, v z‖^4:ℝ):ℂ) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => s), ∏ i, pick4 i (v (x i)) := by
  classical
  let S := ∑ z ∈ s,v z
  have f (i : Fin 4) : (∑ z ∈ s,pick4 i (v z))=pick4 i S := by
    by_cases h : i.val<2 <;> simp [pick4,h,S,map_sum]
  rw [←Finset.prod_univ_sum (fun _ : Fin 4 => s) (fun i z => pick4 i (v z))]
  simp_rw [f]
  rw [Fin.prod_univ_four]
  simp only [pick4, show ((0:Fin 4):ℕ)<2 by decide, show ((1:Fin 4):ℕ)<2 by decide,
     show ¬ ((2:Fin 4):ℕ)<2 by decide, show ¬ ((3:Fin 4):ℕ)<2 by decide,ite_true,ite_false]
  change ((‖S‖^4:ℝ):ℂ)=_
  push_cast
  calc
    _ = (S*conj S)^2 := by rw [Complex.mul_conj'];ring
    _ = _ := by ring

theorem finite_char_sum (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) {ι : Type*} (s : Finset ι) (v : ι → Polynomial K) (D : Polynomial K) :
    (∏ i ∈ s, Mi.E ψ D (v i)) = Mi.E ψ D (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Mi.E,char_zero ψ ha hn]
  | insert i s hi ih => simp [sum_insert hi,prod_insert hi,Mi.eadd ψ ha,ih]

theorem four_phase (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖=1)
    (wt : Polynomial K×Polynomial K → ℂ) (x : Rows K)
    (hm : ∀ i, (x i).1.Monic) (θ u c w : Polynomial K) :
    (∏ i, pick4 i (wt (x i)*rowphase ψ θ u c w (x i))) =
     if IsCoprime c (prodD x) then wt4 wt x *
       Mi.E ψ (prodD x) (θ*u*num4 x) * Mi.E ψ c (w*invNum c x) else 0 := by
  classical
  have all : IsCoprime c (prodD x) ↔ ∀ i, IsCoprime (x i).1 c := by
    rw [prodD,Fin.prod_univ_four]
    simp only [IsCoprime.mul_right_iff]
    constructor
    · rintro ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ i; fin_cases i <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm
    · intro h;exact ⟨⟨⟨(h 0).symm,(h 1).symm⟩,(h 2).symm⟩,(h 3).symm⟩
  by_cases h : ∀ i, IsCoprime (x i).1 c
  · rw [if_pos (all.mpr h)]
    have hfac (i : Fin 4) :
        pick4 i (wt (x i)*rowphase ψ θ u c w (x i)) =
          pick4 i (wt (x i)) *
            Mi.E ψ (x i).1 (θ*u*signed i (x i).2) *
              Mi.E ψ c (w*(signed i (x i).2*invC (x i).1 c)) := by
      simp only [rowphase,if_pos (h i),pick_mul]
      by_cases hi : i.val<2
      · simp [signed,pick4,hi,mul_assoc]
      · simp [signed,pick4,hi,mul_neg,neg_mul,mul_assoc,E_neg ψ ha hn]
    simp_rw [hfac]
    rw [prod_mul_distrib,prod_mul_distrib,common_phase ψ ha hn _ _ hm,
      finite_char_sum ψ ha hn]
    simp only [wt4,num4,prodD,invNum,mul_sum]
  · rw [if_neg (fun h' => h (all.mp h'))]
    obtain ⟨i,hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (mem_univ i)
    simp [rowphase,hi,pick4]

end DSWWeak
end
end
