import Conjectures.Goldbach.DswStepRoughFourthMoment.FrozenZeroMain
import Conjectures.Goldbach.DswStepRoughFourthMoment.ZeroLossAbsorb

section
-- FrozenZeroUniform
open Finset Polynomial UniqueFactorizationMonoid Filter
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



theorem actual_zero_uniform (κ δ : ℝ) (hκ : 0<κ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (a H r j : ℕ), H≤a → a≤n → ∀ ds : Multiset ℕ,
    (∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) →
    ∀ (ψ : K→ℂ) (_hn : ∀ z, ‖ψ z‖=1) (f : K[X]→ℂ) (b : K→ℂ),
    (∀ p, ‖f p‖≤1) → (∀ s, ‖b s‖≤1) →
    let q : ℝ := Fintype.card K
    ‖∑ x ∈ zeroSet K a H, zeroWt4 (rowweight f b H ds) x * zeroKern ψ r x‖ *
      q^j / q^(4*(a+H)+r+j) ≤ q^((δ*n+(r:ℝ))-2*((a:ℝ)+H)) := by
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have pos := zero_lt_one.trans hq
  filter_upwards [absorb_zero_coeff q κ δ hq hκ hδ] with n loss
  intro a H r j hha han ds hd ψ hn f b hf hb
  change _ ≤ q^_
  by_cases hs : ds.sum ≤ n
  · have t := actual_zero_parameters ψ hn f b hf hb a H r j hha ds
    have ll := loss a H hha han ds hs hd
    calc
      _ ≤ (((2*(a+H)+1)*16^(4*ds.card):ℕ):ℝ)*q^r/q^(2*(a+H)) := t
      _ ≤ q^(δ*(n:ℝ))*q^r/q^(2*(a+H)) := by gcongr
      _ = _ := by
        rw [←Real.rpow_natCast q r, ←Real.rpow_natCast q (2*(a+H)),← Real.rpow_add pos, ← Real.rpow_sub pos]
        congr 1
        push_cast
        ring
  · have van (x : Rows K) (hx : x ∈ zeroSet K a H) : zeroWt4 (rowweight f b H ds) x=0 := by
      let i : Fin 4 := 0
      have hm := (Mi.miff.mp (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)).1).2
      have nog : ¬(IsCoprime (x i).2 (x i).1 ∧ Squarefree (x i).1 ∧ Seat6PrimitiveRow.dt (x i).1=ds) := by
        intro hg
        have z := hg.2.2
        apply hs
        rw [←z,Seat6PrimitiveRow.dt,sum_natDegree_normalizedFactors,hm]
        exact han
      apply Finset.prod_eq_zero (mem_univ i)
      have hzero : rowweight f b H ds (x i)=0 := if_neg nog
      simp only [zeroPick4,hzero]; split_ifs <;> simp
    rw [Finset.sum_eq_zero (fun x hx => by rw [van x hx,zero_mul])]
    simp [Real.rpow_nonneg pos.le]
end DSWWeak
end
end
