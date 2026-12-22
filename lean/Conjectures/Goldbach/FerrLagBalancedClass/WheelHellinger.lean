import Conjectures.Goldbach.FerrLagBalancedClass.WheelOrbit

/- Hellinger estimate for opposite signs on the short side.
   The scalar square-root inequality is from Goldbach Proofs BaseMoment. -/
noncomputable section
open Finset GBLin.Alias GoldbachLiLiuCanonicalPrefix Five.Contract Five.Base
open scoped BigOperators Classical ComplexConjugate
namespace LagBalanced.Moment
open LagBalanced.Quartic


section
variable {X : Type} [AddCommGroup X] [Fintype X]

private theorem sqrt_gap {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u+v - 2 * Real.sqrt (u*v) ≤ 1.21*((u-1)^2+(v-1)^2) := by
  let t := Real.sqrt (u*v)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t^2 = u*v := Real.sq_sqrt (mul_nonneg hu hv)
  have hh : 2*t ≤ u+v := by
    nlinarith only [ht', sq_nonneg (u-v), hu, hv, ht]
  change u+v-2*t ≤ _
  rcases le_total 0 (1-1.21*t) with h|h
  · linarith only [mul_nonneg ht h, ht', sq_nonneg (121*(u+v)-171)]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h,
      mul_nonneg (add_nonneg hu hv) (sub_nonneg.mpr hh), ht', sq_nonneg (u+v-2)]

private theorem affinity (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hm : (𝔼 x, f x) = 1) (hn : (𝔼 x, g x) = 1)
    (hv : (𝔼 x, (f x-1)^2) + (𝔼 x, (g x-1)^2) ≤ 0.082522) (n : X) :
    0.9497 ≤ 𝔼 x, Real.sqrt (f x * g (n-x)) := by
  have shift (G : X → ℝ) : (𝔼 x, G (n-x)) = 𝔼 x, G x :=
    Fintype.expect_equiv (Equiv.subLeft n) _ _ fun _ => rfl
  have h : (𝔼 x, (f x + g (n-x) - 2*Real.sqrt (f x*g (n-x)))) ≤
      𝔼 x, 1.21*((f x-1)^2+(g (n-x)-1)^2) :=
    expect_le_expect fun x _ => sqrt_gap (hf x) (hg _)
  rw [expect_sub_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, expect_add_distrib,
    shift g, shift (fun x => (g x-1)^2), hm, hn] at h
  linarith only [h,hv]

end


variable {Q d : ℕ} [NeZero Q] [NeZero d]

theorem hellinger (hk : Cert.InputBound) (ho : Odd Q) (hs : Squarefree Q)
    (hn : ¬ 3 ∣ Q) (hp : 2^d ≡ 1 [MOD Q]) (l r b c : Bool) (n : ZMod Q) :
    0.9497 ≤ 𝔼 t, Real.sqrt (d2 (sideD Q d l) (pos Q d (!l)) t *
      Cross.twoRight (sideD Q d r) (pos Q d b) (pos Q d c) (n-t)) := by
  let v := pair (pos Q d (!l)) (pos Q d l)
  let w := pair (pos Q d b) (pair (pos Q d c) (pos Q d r))
  have hv : d2 (sideD Q d l) (pos Q d (!l)) = d2 (baseWeight Q) v := by
    funext x
    exact (pair_d2 _ _ _).symm
  have hw : Cross.twoRight (sideD Q d r) (pos Q d b) (pos Q d c) =
      d2 (baseWeight Q) w := by
    funext x
    simp only [w,pair,prod_mean,Cross.twoRight,d2,sideD,sub_add_eq_sub_sub]
  rw [hv,hw]
  apply affinity
  · intro x
    exact expect_nonneg fun _ _ => by unfold baseWeight; split <;> positivity
  · intro x
    exact expect_nonneg fun _ _ => by unfold baseWeight; split <;> positivity
  · rw [d2_mean,wmean]
  · rw [d2_mean,wmean]
  · have hS : Cert.GoodSet (Q.divisors.erase 1) := by
      intro q hq
      have hd := Nat.dvd_of_mem_divisors (mem_erase.mp hq).2
      exact ⟨ho.of_dvd_nat hd,hs.squarefree_of_dvd hd,fun h => hn (dvd_trans h hd)⟩
    rw [pair_variance v hs, pair_variance w hs, ← sum_add_distrib]
    refine (sum_le_sum ?_).trans (Cert.total hk _ hS (notMem_erase _ _))
    intro q hq
    have hd := Nat.dvd_of_mem_divisors (mem_erase.mp hq).2
    rw [Cert.X,add_div]
    exact add_le_add (opposite ho hp hd l).le (triple_le ho hp hd r b c)

end LagBalanced.Moment
