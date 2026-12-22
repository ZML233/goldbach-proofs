import Conjectures.Goldbach.DswStepRoughFourthMoment.MainAssembly
import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore
import Conjectures.Goldbach.DswStepRoughFourthMoment.ShortPerm4

section
-- ShortMoment4
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak Seat6PrimitiveRow
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def avgSum (r j:ℕ) (F:K[X]→K[X]→K[X]→ℝ) : ℝ :=
  ∑ u∈Mi.V K j,∑ c∈Mi.M K r,∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),F u c w
lemma sample_sum (r j:ℕ) (F:K[X]→K[X]→K[X]→ℝ) :
  (∑ x∈Seat6Conclude.sample K r j,F x.1 x.2.1 x.2.2) = avgSum r j F := by
  simp only [Seat6Conclude.sample,avgSum,sum_product,sum_filter]
lemma shift_sample_le (P:K[X]) (d r j:ℕ) (hP:P.Monic) (hpd:P.natDegree=d)
    (F:K[X]→K[X]→K[X]→ℝ) (hf:∀u c w,0≤F u c w) :
    avgSum r j (fun u c w=>if IsCoprime P c then F ((X^d*u)/P) c ((w*invC P c) % c) else 0) ≤
    avgSum r j F := by
  unfold avgSum
  rw [←sum_quotient P d j hP hpd (fun u=>∑ c∈Mi.M K r,∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),F u c w)]
  apply sum_le_sum;intro u _
  apply sum_le_sum;intro c hc
  by_cases h:IsCoprime P c
  · simpa only [h,if_true] using (sum_mark_w P c r hc h (F ((X^d*u)/P) c)).le
  · simp only [h,if_false,sum_const_zero];exact sum_nonneg fun w _=>hf _ _ _
lemma avg_add (r j:ℕ) (F G:K[X]→K[X]→K[X]→ℝ) :
    avgSum r j (fun u c w=>8*(F u c w+G u c w))=8*(avgSum r j F+avgSum r j G) := by
  simp only [avgSum,mul_sum,sum_add_distrib,mul_add]
set_option maxHeartbeats 900000 in
lemma short_P_moment (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ)
   (P:K[X]) (hf:∀z, ‖f z‖≤1) (hP:P.Monic) (hi:Irreducible P) (hpd:P.natDegree=d)
   (hd:0<d) (hH:0<H) (hshort:H+d≤a) :
    (∑x∈Seat6Conclude.sample K r j,‖markedRow ψ f β a H d ds P x.1 x.2.1 x.2.2‖^4) /
    (Fintype.card K:ℝ)^(4*(a+H)+r+j) ≤
    8*(DSWMain.K4 ψ (Seat6SliceWeights.mask P f) β (a-d) H (ds-dt P) r j / (Fintype.card K:ℝ)^(4*d) +
      if d<H then DSWMain.K4 ψ (Seat6SliceWeights.mask P f) β (a-d) (H-d) (ds-dt P) r j / (Fintype.card K:ℝ)^(8*d) else 0) := by
  classical
  let R:=fun h=>Seat6ExactRow.prim ψ (Seat6SliceWeights.mask P f) β (a-d) h r (ds-dt P)
  let F:=fun u c w=>‖R H u c w‖^4
  let G:=fun u c w=>‖R (H-d) u c w‖^4
  let S:=fun u c w=>if IsCoprime P c then F ((X^d*u)/P) c ((w*invC P c) % c) else 0
  let T:=fun u c w=>if d<H then G u c w else 0
  let L:=fun u c w=>‖markedRow ψ f β a H d ds P u c w‖^4
  let q:ℝ:=Fintype.card K
  let D:=q^(4*(a+H)+r+j)
  have hq:0<q:=by dsimp [q];exact_mod_cast Fintype.card_pos
  have hD:0<D:=pow_pos hq _
  have hsl:=shift_sample_le P d r j hP hpd F (fun _ _ _=>by dsimp [F];positivity)
  change avgSum r j S≤avgSum r j F at hsl
  have hpw (u c w:K[X]) (hc:c∈Mi.M K r) : L u c w ≤ 8*(S u c w + T u c w) := by
    unfold L
    rw [short_row ψ f β a H d r ds P c u w hP hi hpd hc hd hH hshort]
    change ‖markWeight P c f ds*(R H ((X^d*u)/P) c ((w*invC P c) % c) - (if d<H then R (H-d) u c w else 0))‖^4 ≤ _
    by_cases hpc:IsCoprime P c
    · have hm : ‖markWeight P c f ds‖≤1 := by
        unfold markWeight;split_ifs
        · exact Seat6Terminal.coef_bound f hf P
        · simp
      rw [norm_mul]
      refine (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) hm) 4).trans ?_
      refine (two_four _ _).trans_eq ?_
      by_cases h:d<H <;> simp [S,F,T,G,hpc,h]
    · simp [markWeight,hpc,S]
      by_cases h:d<H <;> simp [T,G,h]
  have main : avgSum r j L≤8*(avgSum r j F+avgSum r j T) := by
    calc
      _ ≤ avgSum r j (fun u c w=>8*(S u c w+T u c w)) :=
        sum_le_sum fun u _=>sum_le_sum fun c hc=>sum_le_sum fun w _=>hpw u c w hc
      _ = 8*(avgSum r j S+avgSum r j T) := avg_add r j S T
      _ ≤ _ := by linarith
  have h1 : D=q^(4*((a-d)+H)+r+j)*q^(4*d) := by dsimp [D];rw [←pow_add];congr 1;omega
  have one : avgSum r j F / D=DSWMain.K4 ψ (Seat6SliceWeights.mask P f) β (a-d) H (ds-dt P) r j / q^(4*d) := by
    unfold DSWMain.K4
    rw [div_div,h1];rfl
  have two : avgSum r j T / D = if d<H then DSWMain.K4 ψ (Seat6SliceWeights.mask P f) β (a-d) (H-d) (ds-dt P) r j / q^(8*d) else 0 := by
    by_cases h:d<H
    · have h2 : D=q^(4*((a-d)+(H-d))+r+j)*q^(8*d) := by dsimp [D];rw [←pow_add];congr 1;omega
      rw [if_pos h];unfold DSWMain.K4;rw [div_div,h2]
      simp only [T,h,if_true,G,R,avgSum,q]
    · simp [T,h,avgSum]
  change (∑x∈Seat6Conclude.sample K r j,L x.1 x.2.1 x.2.2)/D≤_
  rw [sample_sum,←one,←two]
  calc
    _ ≤ (8*(avgSum r j F+avgSum r j T))/D := (div_le_div_iff_of_pos_right hD).mpr main
    _ = _ := by ring
end Score4DSW
end
end
