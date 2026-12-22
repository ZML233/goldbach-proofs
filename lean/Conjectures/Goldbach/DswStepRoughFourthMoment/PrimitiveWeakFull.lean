import Conjectures.Goldbach.DswStepRoughFourthMoment.MainAssembly
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakPass
import Conjectures.Goldbach.DswStepRoughFourthMoment.ZeroToWeakPass

section
-- PrimitiveWeakFull
open Finset Polynomial Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



set_option maxHeartbeats 600000 in
theorem full_primitive_weak (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (κ ε : ℝ) (hκ : 0<κ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a H r j : ℕ, 0<H → H≤a → a≤n →
    ∀ ds : Multiset ℕ, (∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) →
    ∀ (f : Polynomial K→ℂ) (b : K→ℂ), (∀ v, ‖f v‖≤1) → (∀ z, ‖b z‖≤1) →
    let q : ℝ := Fintype.card K
    DSWMain.K4 ψ f b a H ds r j ≤ q^(ε*(n:ℝ))*
      (1/q^j+1/q^(4*H)+q^r/q^(2*(a+H))) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨N0,h0⟩ := Filter.eventually_atTop.mp (exact_split_zero_bound (K:=K) κ ε hκ hε)
  obtain ⟨N1,h1⟩ := weak_offdiag_uniform ψ hadd hnorm hne κ ε hκ hε
  refine ⟨max N0 N1,?_⟩
  intro n hn a H r j hH hHa han ds hd f b hf hb
  let B := Fintype.piFinset (fun _ : Fin 4 => denA K a ds ×ˢ Mi.V K H)
  let W := wt4 (wtA f b H ds)
  let θ : Polynomial K := X^(a-H)
  let P := (Fintype.card K:ℂ)^(4*(a+H)+r)
  let z : ℂ := ∑ x ∈ B.filter (fun x => num4 x=0), W x*kernel ψ r (prodD x) (num4 x)
  let u : ℂ := ∑ x ∈ B.filter (fun x => num4 x≠0 ∧ window (prodD x) (θ*num4 x) j),
    W x*kernel ψ r (prodD x) (num4 x)
  have hz : ‖z/P‖ ≤ q^(ε*(n:ℝ))* (q^r/q^(2*(a+H))) := by
    rw [norm_div]
    have hp : ‖P‖=q^(4*(a+H)+r) := by simp [P,q,norm_pow,Complex.norm_natCast]
    rw [hp]
    have H0 := h0 n (le_trans (le_max_left _ _) hn) a H r hHa han ds hd ψ hnorm f b hf hb
    have e : q^(ε*n+(r:ℝ)-2*((a:ℝ)+H))=q^(ε*(n:ℝ))*(q^r/q^(2*(a+H))) := by
      rw [show 2*((a:ℝ)+H)=((2*(a+H):ℕ):ℝ) by push_cast;ring]
      rw [Real.rpow_sub hq, Real.rpow_add hq,Real.rpow_natCast,Real.rpow_natCast]
      ring
    exact H0.trans_eq e
  have hu : ‖u/P‖ ≤ q^(ε*(n:ℝ))*(1/q^j+1/q^(4*H)) :=
    by
      rw [norm_div]
      have hp : ‖P‖=q^(4*(a+H)+r) := by simp [P,q,norm_pow,Complex.norm_natCast]
      rw [hp]
      exact h1 n (le_trans (le_max_right _ _) hn) a H r j hH hHa han ds hd
        (wt4 (wtA f b H ds)) (weight_abs f b H ds hf hb)
  have e : (DSWMain.K4 ψ f b a H ds r j:ℂ)=(z+u)/P := exact_split ψ hadd hnorm hne f b a H r j ds
  have ne := congrArg norm e
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (DSWMain.K4_nonneg ..),add_div] at ne
  calc
    _ = ‖z/P+u/P‖ := ne
    _ ≤ ‖z/P‖+‖u/P‖ := norm_add_le _ _
    _ ≤ _ := by change _ ≤ q^(ε*(n:ℝ))*_;rw [mul_add];linarith only [hz,hu]

end DSWWeak
end
end
