import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMomentExplicit6
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting

section
-- LongShellBudget6
open Finset Polynomial Filter DSWWeak
open scoped Classical Topology
noncomputable section
namespace Seat6Long
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
lemma scale_shell (q Z U C:ℝ) (N P r t:ℕ) (hq:1≤q) (hU:0≤U) (hC:0≤C)
    (ht:t≤N+P) (htr:t+r≤N+N) (hz:Z≤U/q^N*(C/q^P+q^r/q^N)) :
    q^t*Z ≤ U*(C+1) := by
  have hq0:0<q:=by linarith
  have h1:q^t/(q^N*q^P)≤1:=by rw [div_le_one (by positivity),←pow_add];exact pow_le_pow_right₀ hq ht
  have h2:q^t*q^r/(q^N*q^N)≤1:=by rw [div_le_one (by positivity),←pow_add,←pow_add];exact pow_le_pow_right₀ hq htr
  calc _ ≤ q^t*(U/q^N*(C/q^P+q^r/q^N)) := mul_le_mul_of_nonneg_left hz (by positivity)
       _ = U*(C*(q^t/(q^N*q^P))+q^t*q^r/(q^N*q^N)) := by field_simp
       _ ≤ U*(C*1+1) := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hC) h2) hU
       _ = _ := by ring
lemma polynomial_loss (s q H m c T:ℝ) (hs:2≤s) (hq:0≤q) (hq':q≤s) (hH:0≤H) (hH':H≤s)
    (hm:0≤m) (hm':m≤s) (hc:0≤c) (hc':c≤s) (hT:0≤T) (hT':T≤s) :
    (2*m*q^3*H^2*(2*s)^2)*(2*T*c+1) ≤ s^16 := by
  have hs0:0≤s:=by linarith
  have hbase:2*m*q^3*H^2*(2*s)^2 ≤ s^11 := by
    calc _ ≤ s*s*s^3*s^2*(s*s)^2 := by gcongr
         _ = s^11 := by ring
  have h2:2*T*c+1≤s^5:=by
    calc _ ≤ s*s*s+1 := by gcongr
         _ ≤ s^3+s^3 := by rw [show s*s*s=s^3 by ring];gcongr;exact one_le_pow₀ (by linarith)
         _ ≤ s*s^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (pow_nonneg hs0 3)]
         _ ≤ s^5 := by calc _ = s^4 := by ring
                            _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  calc _ ≤ s^11*s^5 := mul_le_mul hbase h2 (by positivity) (by positivity)
       _ = _ := by ring
theorem uniform_gates (κ δ:ℝ) (hκ:0<κ) (hδ:0<δ) :
    ∃ (M k:ℕ), 1≤κ*(M:ℝ) ∧ 0<k ∧ ∀ᶠ n:ℕ in atTop, let q:ℝ:=Fintype.card K
      let s:=q^(δ/16*(n:ℝ))
      0<n ∧ 2≤s ∧ q≤s ∧ (n:ℝ)≤s ∧ (M:ℝ)≤s ∧ primeConstant (2*M)≤s ∧ s^16=q^(δ*n) ∧
      ∀ e:ℕ,e≤10*n → env (Fintype.card K) k e≤s := by
  let q:ℝ:=Fintype.card K
  let c:=δ/16
  have hc:0<c:=by dsimp[c];positivity
  have hq:1<q:=by dsimp[q];exact_mod_cast Fintype.one_lt_card (α:=K)
  obtain ⟨M,hM⟩:=exists_nat_gt (1/κ)
  have hM':1≤κ*(M:ℝ):=by have h:=(div_lt_iff₀ hκ).mp hM;linarith
  obtain ⟨k,hk,he⟩:=tau_uniform (K:=K) c hc 10
  have hg:Tendsto (fun n:ℕ=>q^(c*(n:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one q hq).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hc)
  refine ⟨M,k,hM',hk,?_⟩
  filter_upwards [he,hg.eventually_ge_atTop 2,hg.eventually_ge_atTop q,hg.eventually_ge_atTop (M:ℝ),
    hg.eventually_ge_atTop (primeConstant (2*M)),eventually_ge_atTop (1:ℕ)] with n hg h2 hq' hm hpc hn
  change 0<n ∧ 2≤q^(c*(n:ℝ)) ∧ q≤_ ∧ (n:ℝ)≤_ ∧ (M:ℝ)≤_ ∧ primeConstant (2*M)≤_ ∧ _ ∧ _
  have hn1: (n:ℝ) ≤ ((n:ℝ)+1)^((Fintype.card K)^k) * (2:ℝ)^(n/k) := by
    have hpos : 0<(Fintype.card K)^k := pow_pos Fintype.card_pos _
    calc _ ≤ (n:ℝ)+1 := by linarith
         _ = ((n:ℝ)+1)^1 := (pow_one _).symm
         _ ≤ ((n:ℝ)+1)^((Fintype.card K)^k) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hpos
         _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  refine ⟨hn,h2,hq',hn1.trans (hg n (by omega)),hm,hpc,?_,?_⟩
  · rw [←Real.rpow_natCast (q^(c*(n:ℝ))) 16,←Real.rpow_mul (by linarith:0≤q)]
    congr 1;dsimp[c];ring
  · intro e h;simpa only [env,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using hg e h
lemma constant_mono : Monotone primeConstant := by
  intro m l h
  unfold primeConstant
  exact (summable_shifted m).tsum_le_tsum (fun i=>div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) i]) h) (by positivity)) (summable_shifted l)
end Seat6Long
end
end
