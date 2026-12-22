import Conjectures.Goldbach.DswStepRoughFourthMoment.PairVisible4
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting

section
-- PairMass4
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma factor_two_budget (G U V:K[X]) (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) :
    (normalizedFactors (G*U*V)).toFinset.card ≤
      (normalizedFactors (G*U)).card+(normalizedFactors (G*V)).card := by
  have h0 : (normalizedFactors (G*U*V)).toFinset.card ≤ (normalizedFactors (G*U*V)).card := by
    simpa [Multiset.card_toFinset] using Multiset.card_le_card (Multiset.dedup_le (normalizedFactors (G*U*V)))
  apply h0.trans
  rw [normalizedFactors_mul (mul_ne_zero hG.ne_zero hU.ne_zero) hV.ne_zero,normalizedFactors_mul hG.ne_zero hV.ne_zero]
  simp only [Multiset.card_add]
  omega




theorem pair_off_mass (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hne:∃ x,ψ x≠1) (G U V:K[X]) (a H b r j k m:ℕ)
    (hG:G.Monic) (hU:U.Monic) (hV:V.Monic) (hgd:G.natDegree+b=a)
    (hu:U.natDegree=b) (hv:V.natDegree=b) (hHa:H≤a) (hb:b<H) (hcop:IsCoprime U V)
    (hk:0<k) (hm:(normalizedFactors (G*U*V)).toFinset.card≤m)
    (weight:K[X]×K[X]→ℂ) (hwt:∀t s,‖weight (t,s)‖≤1) :
    let q:ℝ:=Fintype.card K
    let τ:ℕ:=(H+b+1)^((Fintype.card K)^k)*2^((H+b)/k)
    ∑ p ∈ (Mi.V K H ×ˢ Mi.V K H).filter (fun p=>p.1*V-p.2*U≠0),
      ‖weight p * pairIntegral ψ (G*U) (G*V) p.1 p.2 (X^(a-H)) r j‖ ≤
       q^(2*H)*q^r*(2*τ)*primeConstant m := by
  intro q τ
  let D:=G*U*V
  let wt:=fun p:K[X]×K[X]=> ‖weight p * pairIntegral ψ (G*U) (G*V) p.1 p.2 (X^(a-H)) r j‖
  let B:=(Mi.V K H ×ˢ Mi.V K H).filter (fun p=>p.1*V-p.2*U≠0)
  let S:=visPairs G U V a H j
  have sub : S⊆B := by intro p hp;exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  have e : ∑ p∈B, wt p = ∑ p∈S,wt p := by
    symm;apply sum_subset sub;intro p hp hnp
    have hwin : ¬window D ((X^(a-H))*(p.1*V-p.2*U)) j :=
      fun h=>hnp (mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2,h⟩)
    dsimp only [wt]
    rw [pair_integral ψ ha hn hne G U V _ _ _ hG hU hV, if_neg hwin,mul_zero,norm_zero]
  have hD:D≠0 := ((hG.mul hU).mul hV).ne_zero
  have hq : 0≤q:=by dsimp [q]; positivity
  have hprime : 0≤primeConstant m:=tsum_nonneg (fun _=>by positivity)
  have hPt (p:K[X]×K[X]) (hp:p∈S) : wt p ≤ q^j*(q^r*(2*(τ:ℝ))*primeConstant m) := by
    obtain ⟨hpS,hZ,hwin⟩:=mem_filter.mp hp
    let Z:=p.1*V-p.2*U
    have hd : Z.natDegree ≤ H+b := by
      have hh:=(window_nonzero G U V p.1 p.2 a H b j hG hU hV hgd hu hv hHa (by omega) (mem_product.mp hpS).1 (mem_product.mp hpS).2 hZ).mp hwin
      dsimp [Z]; omega
    have hg : (Z.natDegree+1)^((Fintype.card K)^k)*2^(Z.natDegree/k) ≤ τ := by
      dsimp [τ]; apply Nat.mul_le_mul
      · exact Nat.pow_le_pow_left (by omega) _
      · exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hd)
    have hh' := ramanujan_bound ψ ha hn hne D Z hD hZ r k m hk hm
    change ‖cfreq ψ r D Z‖≤q^r*(2*((Z.natDegree+1)^((Fintype.card K)^k)*2^(Z.natDegree/k):ℕ))*primeConstant m at hh'
    dsimp only [wt]
    rw [pair_integral ψ ha hn hne G U V _ _ _ hG hU hV,if_pos hwin,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_right (hwt p.1 p.2) (by positivity)).trans
    rw [one_mul]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
    refine hh'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq _)) hprime)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hg) (by norm_num)
  change (∑ p∈B,wt p) ≤ _
  rw [e]
  calc _ ≤ ∑ _p∈S, q^j*(q^r*(2*(τ:ℝ))*primeConstant m) := sum_le_sum hPt
       _ = ((S.card:ℝ)*q^j)*(q^r*(2*(τ:ℝ))*primeConstant m) := by simp [mul_assoc]
       _ ≤ q^(2*H)*(q^r*(2*(τ:ℝ))*primeConstant m) := by
         apply mul_le_mul_of_nonneg_right _ (by positivity)
         dsimp only [S,q]
         exact_mod_cast vis_card_mul G U V a H b j hG hU hV hgd hu hv hHa hb hcop
       _ = _ := by ring
end Score4DSW
end
end
