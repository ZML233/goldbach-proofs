import Conjectures.Goldbach.DswStepRoughFourthMoment.MixedK4
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedFinalData

section
-- SharedHolderFull
open Finset Polynomial DSWWeak DSWStrong
namespace DSWSharedEnd
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]


def mixedMark (ψ:K→ℂ) (f₀ f₁ f₂ f₃:K[X]→ℂ) (β:K→ℂ)
    (a H d r j:ℕ) (ds:Multiset ℕ) : ℝ :=
   (∑x∈Seat6Conclude.sample K r j,
     (∑P∈primes K d, ‖Score4DSW.markedRow ψ f₀ β a H d ds P x.1 x.2.1 x.2.2‖*
                     ‖Score4DSW.markedRow ψ f₁ β a H d ds P x.1 x.2.1 x.2.2‖)*
      (‖Seat6Mixed.valR ψ β a H r ds f₂ x‖*‖Seat6Mixed.valR ψ β a H r ds f₃ x‖)) /
      (Fintype.card K:ℝ)^(4*(a+H)+r+j)
theorem holder (ψ:K→ℂ) (f₀ f₁ f₂ f₃:K[X]→ℂ) (β:K→ℂ)
    (a H d r j:ℕ) (ds:Multiset ℕ) :
    (mixedMark ψ f₀ f₁ f₂ f₃ β a H d r j ds)^4 ≤
     (degreeMoment ψ f₀ β a H d r j ds*degreeMoment ψ f₁ β a H d r j ds)*
        (DSWMain.K4 ψ f₂ β a H ds r j*DSWMain.K4 ψ f₃ β a H ds r j) := by
  let s:=Seat6Conclude.sample K r j
  let p:=primes K d
  let Q:ℝ:=(Fintype.card K:ℝ)^(4*(a+H)+r+j)
  have hq:0≤1/Q:=by dsimp [Q];positivity
  let l (x:Seat6Mixed.Obs K) (P:K[X]):=Score4DSW.markedRow ψ f₀ β a H d ds P x.1 x.2.1 x.2.2
  let r' (x:Seat6Mixed.Obs K) (P:K[X]):=Score4DSW.markedRow ψ f₁ β a H d ds P x.1 x.2.1 x.2.2
  let R:=Seat6Mixed.valR ψ β a H r ds
  have hh:=Score4DSW.four_row s p (fun _=>1/Q) l r' (R f₂) (R f₃) (fun _ _=>hq)
  have mean (F:Seat6Mixed.Obs K→ℝ):Score4DSW.avg s (fun _=>1/Q) F=(∑x∈s,F x)/Q :=by
    unfold Score4DSW.avg;rw [←mul_sum];ring
  have hr (f:K[X]→ℂ):(∑x∈s,‖R f x‖^4)/Q = DSWMain.K4 ψ f β a H ds r j :=by
    simp only [s,Q,Seat6Conclude.sample,Seat6Mixed.valR,R,sum_product,sum_filter,DSWMain.K4]
  dsimp only at hh
  simp only [mean,hr] at hh
  exact hh
theorem aggregate (ψ:K→ℂ) (f₀ f₁ f₂ f₃:K[X]→ℂ) (β:K→ℂ)
    (a H d r j:ℕ) (ds:Multiset ℕ) (scale big x y:ℝ)
    (hs:0≤scale) (hb:1≤big) (hx:0≤x) (hy:0≤y)
    (h0:scale*degreeMoment ψ f₀ β a H d r j ds≤big*(1+y^2*x))
    (h1:scale*degreeMoment ψ f₁ β a H d r j ds≤big*(1+y^2*x))
    (h2:scale*DSWMain.K4 ψ f₂ β a H ds r j≤x)
    (h3:scale*DSWMain.K4 ψ f₃ β a H ds r j≤x) :
    scale*mixedMark ψ f₀ f₁ f₂ f₃ β a H d r j ds ≤ big*(Real.sqrt x+y*x) :=by
  let m:=mixedMark ψ f₀ f₁ f₂ f₃ β a H d r j ds
  let D:=(fun F=>degreeMoment ψ F β a H d r j ds)
  let W:=(fun F=>DSWMain.K4 ψ F β a H ds r j)
  have hD(F):0≤D F:=by dsimp[D,degreeMoment];positivity
  have hW(F):0≤W F:=DSWMain.K4_nonneg ..
  have hb0:0≤big:=zero_le_one.trans hb
  have hx0:=Real.sqrt_nonneg x
  have hx2:=Real.sq_sqrt hx
  have hn:0≤1+y^2*x:=by positivity
  let T:=big*(Real.sqrt x+y*x)
  have ht:0≤T:=mul_nonneg hb0 (add_nonneg hx0 (mul_nonneg hy hx))
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) ht
  calc
    (scale*m)^4 ≤ scale^4*((D f₀*D f₁)*(W f₂*W f₃)) := by
      rw [mul_pow];apply mul_le_mul_of_nonneg_left (holder ..) (by positivity)
    _ = ((scale*D f₀)*(scale*D f₁))*((scale*W f₂)*(scale*W f₃)) := by ring
    _ ≤ ((big*(1+y^2*x))*(big*(1+y^2*x)))*(x*x) :=by
      exact mul_le_mul (mul_le_mul h0 h1 (mul_nonneg hs (hD _)) (mul_nonneg hb0 hn))
        (mul_le_mul h2 h3 (mul_nonneg hs (hW _)) hx) (mul_nonneg (mul_nonneg hs (hW _)) (mul_nonneg hs (hW _))) (mul_nonneg (mul_nonneg hb0 hn) (mul_nonneg hb0 hn))
    _ ≤ T^4 :=by
      have hsum : big*(1+y^2*x)*x ≤ T^2 := by
        have hb2:big≤big^2:=by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb)]
        have hsmall : (1+y^2*x)*x ≤ (Real.sqrt x+y*x)^2:=by nlinarith [mul_nonneg hx0 (mul_nonneg hy hx)]
        dsimp [T];rw [mul_pow]
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hsmall hb0).trans (mul_le_mul_of_nonneg_right hb2 (sq_nonneg _))
      have hz:=pow_le_pow_left₀ (by positivity : 0 ≤ big*(1+y^2*x)*x) hsum 2
      nlinarith only [hz]
end
end DSWSharedEnd
end
