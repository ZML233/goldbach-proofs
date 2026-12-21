import Conjectures.Goldbach.ZwsAll.Batch24
import Conjectures.Goldbach.ZwsAll.Batch28
import Conjectures.Goldbach.ZwsAll.Batch13
import Conjectures.Goldbach.ZwsAll.Batch38
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.ZwsAll.Batch01
import Conjectures.Goldbach.ZwsAll.Batch40
import Conjectures.Goldbach.ZwsAll.Batch06
import Conjectures.Goldbach.ZwsAll.Batch41

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedEarlyCost -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark.Early
open Real Finset SignedReflection.Targets
open SpectralChen.Resolvent.Finite (log_bound)
open SignedReflection.Targets.Micro (weight)
variable {N f q p : ℕ} {s : Finset ℕ} {z : ℝ}
set_option maxHeartbeats 1800000 in
theorem short (h : ∀ p ∈ s, p.Prime ∧ p ≤ 10) :
    ∑ p ∈ s, Micro.weight p ≤ 6.4 := by
  have hs : s ⊆ (range 11).filter Nat.Prime := fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h p hp).2),(h p hp).1⟩
  have ht : s.card ≤ 4 := (card_le_card hs).trans (by decide +kernel)
  have he := log_bound (a:=24) (b:=10) (x:=10) (by decide) (by decide) (by decide +kernel)
  norm_num at he
  have hb : ∀ p ∈ s, Micro.weight p ≤ 1.6 := by
    intro p hp
    have hq : (1:ℝ) < p := by exact_mod_cast (h p hp).1.one_lt
    have hv : (0:ℝ) < p := by linarith
    have hu := (log_le_log hv (show (p:ℝ) ≤ 10 by exact_mod_cast (h p hp).2)).trans he
    have hr := (div_le_one (sub_pos.mpr hq)).mpr (log_le_sub_one_of_pos hv)
    unfold Micro.weight
    rw [mul_add,←div_eq_mul_one_div,←div_eq_mul_one_div]
    linarith only [hu,hr]
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul]
  have hh : (s.card:ℝ) ≤ 4 := by exact_mod_cast ht
  linarith

set_option maxHeartbeats 1800000 in
theorem long (hn : 0 < N) (hb : log N ≤ 21) (hq : (q:ℝ) ≤ √N)
    (h : ∀ p ∈ s, Nat.Prime p ∧ 10 < p ∧ (p ∣ N ∨ p = q)) :
    ∑ p ∈ s, Micro.weight p ≤ 11.025 := by
  let a := s.erase q
  have hs : a ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    obtain ⟨hpr,_,hor⟩ := h p hp
    exact hpr.mem_primeFactors (hor.resolve_right hne) hn.ne'
  have hd : (∏ p ∈ a, p) ∣ N :=
    (prod_dvd_prod_of_subset _ _ (fun t : ℕ => t) hs).trans (Nat.prod_primeFactors_dvd N)
  have ha : (∑ p ∈ a, log p) ≤ log N := by
    rw [←exp_le_exp,exp_sum,exp_log (by positivity : (0:ℝ)<N)]
    apply le_trans (b:=∏ p ∈ a, (p:ℝ))
    · apply le_of_eq
      exact prod_congr rfl fun p hp => exp_log
        (by exact_mod_cast (Nat.mem_primeFactors.mp (hs hp)).1.pos)
    rw [←Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hn hd)
  have hu : (∑ p ∈ s, log p) ≤ 31.5 := by
    by_cases hm : q ∈ s
    · have hp : (0:ℝ)<q := by exact_mod_cast (h q hm).1.pos
      have hx := log_le_log hp hq
      rw [log_sqrt (Nat.cast_nonneg _)] at hx
      rw [←add_sum_erase _ _ hm]
      change log q + (∑ p ∈ a, log p) ≤ _
      linarith
    · simp only [a,erase_eq_of_notMem hm] at ha
      linarith
  apply le_trans (b:=∑ p ∈ s, log p * 0.35)
  · apply sum_le_sum
    intro p hp
    have hh : (11:ℝ) ≤ p := by exact_mod_cast (h p hp).2.1
    exact mul_le_mul_of_nonneg_left (by
      linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10)
        (show 10 ≤ (p:ℝ)-1 by linarith)]) (log_natCast_nonneg _)
  rw [← sum_mul]
  linarith

set_option maxHeartbeats 1800000 in
theorem bound [NeZero q] (hN : 0 < N) (hl : 14 ≤ log N) (hu : log N ≤ 21)
    (hf : (q:ℝ) ≤ √N) :
    6.4 + 11.025 + (1/2+(log q+70)*(N:ℝ)^(-(1/4:ℝ))) ≤ √N*0.02 := by
  have hn : (0:ℝ) < N := by positivity
  have he : 1090 ≤ √N := by
    have ht := log_bound (a:=14) (b:=2) (x:=1090) (by decide) (by decide) (by decide +kernel)
    norm_num at ht
    rw [←log_le_log_iff (by norm_num) (by positivity),log_sqrt hn.le]
    linarith
  have hq := log_le_log (by exact_mod_cast NeZero.pos q : (0:ℝ) < q) hf
  rw [log_sqrt hn.le] at hq
  have hx : (N:ℝ)^(-(1/4:ℝ)) ≤ 1/32 := by
    rw [rpow_def_of_pos hn,mul_neg,exp_neg,←one_div]
    have ht := log_bound (a:=7) (b:=2) (x:=32) (by decide) (by decide) (by decide +kernel)
    norm_num at ht
    apply one_div_le_one_div_of_le (by norm_num)
    rw [← log_le_log_iff (by norm_num) (by positivity),log_exp]
    linarith
  have hv := mul_le_mul (show log q+70 ≤ 81 by linarith) hx
    (by positivity : 0 ≤ (N:ℝ)^(-(1/4:ℝ))) (by norm_num)
  linarith

set_option maxHeartbeats 1800000 in
theorem early_cost (hl : 14 ≤ log N) (hu : log N ≤ 21) (hz : z < 11)
    (hq : (q:ℝ) ≤ √N) : Cost N z q 0.02 := by
  intro f inst hf χ
  have hn : 0 < N := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  let s := starPrimes N z q
  have hs := starQ_geometric hn (E:=s)
    (fun p h => ((mem_starPrimes hn).mp h).1) χ
  have hc := sum_filter_add_sum_filter_not s (fun p => p ≤ 10) Micro.weight
  have ha := Early.short (s:=s.filter (fun p => p ≤ 10))
    (fun p h => ⟨((mem_starPrimes hn).mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have hb := Early.long hn hu hq (s:=s.filter (fun p => ¬p ≤ 10)) (by
    intro p h
    obtain ⟨hm,hp⟩ := mem_filter.mp h
    obtain ⟨hpr,hh⟩ := (mem_starPrimes hn).mp hm
    have ht : (11:ℝ) ≤ p := by exact_mod_cast (show 11 ≤ p by omega)
    exact ⟨hpr,lt_of_not_ge hp,hh.resolve_left (by linarith)⟩)
  have hd := add_le_add ha hb
  rw [hc] at hd
  have he := hs.trans hd
  unfold s at he
  unfold tail
  linarith only [he,Early.bound hn hl hu hf]

end SpectralChen.Intervals.Rows.Quadratic.Mark.Early
end
end

/- SpectralChen.Reflection.GlobalOrderedEarlyBand -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Mark.Early
open Real Finset SignedReflection.Targets Local
open scoped Classical
variable {N q Q d : ℕ} [NeZero Q] [NeZero d] {z : ℝ}

omit [NeZero Q] [NeZero d] in
set_option maxHeartbeats 1800000 in
theorem facts (hl : 14 ≤ log N) (hp : q.Prime) (hb : 11 ≤ q)
    (he : Q=q ∨ Q=q^2)
    (hd : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) :
    16 ≤ (N:ℝ) ∧ q ≤ Q ∧ q-1 ≤ Q.totient ∧ (∀ n ∈ tiny, n.Coprime Q) ∧
    (∀ p, Nat.Prime p → p ∣ Q*d → p ∈ starPrimes N z q) := by
  have hn : 0 < N := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  have ht := add_one_le_exp (log N)
  have ht' := add_one_le_exp (log N/2)
  have hu' : exp (log N/2)^2 = N := by rw [pow_two,←exp_add,add_halves,exp_log (by positivity)]
  rw [exp_log (by positivity)] at ht
  refine ⟨by nlinarith only [hl,ht',hu'],?_,?_,?_,?_⟩
  · rcases he with rfl|rfl
    · exact le_rfl
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hp.pos
  · rcases he with rfl|rfl
    · exact (Nat.totient_prime hp).ge
    rw [Nat.totient_prime_pow_succ hp 1,pow_one]
    exact Nat.le_mul_of_pos_left _ hp.pos
  · intro n h
    obtain ⟨ha,hb'⟩ := mem_Icc.mp h
    have hc := (hp.coprime_iff_not_dvd.mpr (show ¬q∣n from
      fun hh => (show n < q by omega).not_ge (Nat.le_of_dvd (by omega) hh))).symm
    rcases he with he|he <;> rw [he]
    · exact hc
    exact hc.pow_right _
  intro p hpr h
  rcases hpr.dvd_mul.mp h with h|h
  · have hq : p ∣ q := by
      rcases he with he|he <;> rw [he] at h
      · exact h
      exact hpr.dvd_of_dvd_pow h
    exact (mem_starPrimes hn).mpr ⟨hpr,Or.inr (Or.inr
      ((Nat.dvd_prime hp).mp hq |>.resolve_left hpr.ne_one))⟩
  exact hd p hpr h

set_option maxHeartbeats 1800000 in
theorem band_early (g : GRH) (hl : 14 ≤ log N) (hu : log N ≤ 21) (hz : z < 11)
    (hp : q.Prime) (hb : 11 ≤ q) (he : Q=q ∨ Q=q^2)
    (hc : Q.Coprime d) (hN : N.Coprime Q) (h : ((Q*d:ℕ):ℝ) ≤ √N)
    (hd : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z q) :
    Local.Band N d (fun n => if Q ∣ N-n then starWeight N (starPrimes N z q) n else 0)
      ((N:ℝ)/6/Q.totient) (√N*(eta*log ((Q*d:ℕ):ℝ)-0.205)) := by
  obtain ⟨hm,hq,hφ,hs,hp'⟩ := facts (by linarith only [hl] : 14 ≤ log N) hp (by omega) he hd
  have hqd : (q:ℝ) ≤ ((Q*d:ℕ):ℝ) := Nat.cast_le.mpr
    (hq.trans (Nat.le_mul_of_pos_right _ (NeZero.pos d)))
  have hlog : 2.39 ≤ log ((Q*d:ℕ):ℝ) := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 11)
      (le_trans (by exact_mod_cast hb : (11:ℝ) ≤ q) hqd))
    have ht := log_lower (by norm_num : (0:ℝ) < 11) 111
    norm_num at ht
    linarith only [ht]
  refine Early.band (K:=0.45) g hm (early_cost hl hu hz (hqd.trans h)) (by omega) hs hc hN h hp' ?_ (by norm_num) ?_
  · unfold eta
    linarith only [hlog]
  have hφ' : (10:ℝ) ≤ Q.totient := by exact_mod_cast (show 10 ≤ Q.totient by omega)
  linarith only [hφ']

end SpectralChen.Intervals.Rows.Quadratic.Mark.Early

namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
variable {N q b : ℕ} {z : ℝ}

theorem marked (g : GRH) (hl : 14 ≤ log N) (hu : log N ≤ 21) (hz : z < 11)
    (hp : b.Prime) (hb : 11 ≤ b) (he : q=b ∨ q=b^2)
    (hN : N.Coprime q) : Uniform N q b z (-0.205) := by
  have hq : b ≤ q := by
    rcases he with h|h <;> rw [h]
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hp.pos
  have : NeZero q := ⟨by omega⟩
  have hlq : 1 ≤ log q := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 11)
      (show 11 ≤ (q:ℝ) by exact_mod_cast hb.trans hq))
    rw [← exp_le_exp,exp_log (by norm_num)]
    linarith only [exp_one_lt_d9]
  refine ⟨by unfold eta; linarith only [hlq],?_⟩
  intro d hd hc hx hdel
  exact Mark.Early.band_early g hl hu hz hp hb he hc hN hx hdel

theorem plain (G : GRH)
    (hL : 14 ≤ log N) (hu : log N ≤ 21) (hz : z < 11) (hn : 0 < N) :
    Uniform N 1 1 z 0.558 := by
  refine ⟨by norm_num,?_⟩
  intro d inst _ h he
  rw [one_mul] at h
  suffices hx :
    Band N d (starWeight N (starPrimes N z 1)) ((N:ℝ)/6)
      (√N * (eta * log d + 0.558)) by
    rw [show weights N 1 1 z = starWeight N (starPrimes N z 1) by ext n; simp [weights]]
    simpa using hx
  intro χ
  have hc := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hf := (Nat.cast_le.mpr hc).trans h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hlog := log_le_log (Nat.cast_pos.mpr (NeZero.pos χ.conductor) :
    (0:ℝ) < χ.conductor) (Nat.cast_le.mpr hc)
  rw [induced_star he]
  have h₀ := Mark.Early.early_cost (q:=1) hL hu hz
    (by simpa using Real.one_le_sqrt.mpr (show (1:ℝ) ≤ N by exact_mod_cast hn))
    hf χ.primitiveCharacter
  have hstar := G.quadratic hn χ.primitiveCharacter_isPrimitive
  have hstar' : ‖starQ N (starPrimes N z 1) χ.primitiveCharacter -
      centerTerm N χ.conductor‖ ≤ √N * (eta * log d + 0.558) := by
    rw [← sub_add_sub_cancel _ (Q N χ.primitiveCharacter) (centerTerm N χ.conductor)]
    apply (norm_add_le _ _).trans
    apply le_trans (b:= √N * (C χ.conductor + 0.02))
    · unfold Mark.tail at h₀
      linarith only [h₀,hstar]

    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    unfold C eta delta
    split <;> linarith only [hlog]
  by_cases hh : χ = 1 <;>
    simpa [hh, centerTerm,delta,← DirichletCharacter.eq_one_iff_conductor_eq_one] using hstar'

end SpectralChen.Resolvent.Finite.Early
end
end

/- SpectralChen.Reflection.GlobalOrderedEarlyList -/
section
namespace SpectralChen.Resolvent.Finite.Early
open Finset Real

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def U := 10000000000
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
noncomputable def scale (x : ℕ) : ℝ := (x:ℝ)/U
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def l (p : ℕ) := (0x8834f8e83000000000000000000000000000000000000000000000022087642100000000000000000000000000002205438b0e000000000880ea571480000000000000000000000000008801cd59f00000000021fed77e9e0000000000000000000000000000000000000000000000000000000000000000000000000000000000087db0f99b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087b4009c7000000000000000000000000000000000000000000000021e8168ef80000000008799c8d308000000000000000000000000000878c9f0a98000000000000000000000000000000000000000000000000000000000000000087722f706800000000000000000000000000000000000000000000021d790c00e00000000000000000000000000021d43bb528000000000874a412978000000000000000000000000000873cde9fe80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c36e5b5e0000000000000000000000000000000000000000000000000000000000000000000000000000000000086ebc2ec9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ab80c25e000000000000000000000000000000000000000000000000000000000000000021a493c3d40000000000000000000000000000000000000000000000867d6ce800000000000000000000000000000000000000000000000219a1ccf160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085efd0b4c000000000000000000000000000000000000000000000021768d33cc00000000085d2fb42400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085a766b7880000000000000000000000000008598c918600000000021645d7e640000000000000000000000000002160b1c4880000000000000000000000000000000000000000000000856caaec280000000021595196fc0000000000000000000000000000000000000000000000854f06fff8000000000000000000000000000854023470000000000214e2b3c62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084f4fc0f2800000000000000000000000000000000000000000000000000000000000000000000000000000000002133bd621c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021283b2c9800000000000000000000000000000000000000000000008489bd56700000000021207f1d100000000000000000000000000000000000000000000000846aa65d680000000000000000000000000000000000000000000002114ccb9440000000000000000000000000002110e0076400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210505f1da000000000000000000000000000000000000000000000000000000000000000020fd0e553a000000000000000000000000000000000000000000000083dc2e835800000000000000000000000000000000000000000000020f101204400000000000000000000000000000000000000000000000000000000000000000000000000000000000839b7850200000000000000000000000000000000000000000000000000000000000000000837ac822b0000000000000000000000000000000000000000000000000000000000000000000000000000000000020d466a5e600000000083495350c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020bb5349f4000000000000000000000000000000000000000000000082d3e4816000000000000000000000000000000000000000000000020ae96408e000000000000000000000000000000000000000000000000000000000000000020a604b4c40000000000000000000000000000000000000000000000827e348c8800000000000000000000000000000000000000000000020990c89b60000000000000000000000000002094b1bd44000000000824a0b3c980000000000000000000000000008238877940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000207a3a0cee000000000000000000000000000000000000000000000081ce116f4000000000207145a3b6000000000000000000000000000000000000000000000000000000000000000000000000000000000008197eec868000000002063b668880000000000000000000000000000000000000000000000000000000000000000000000000000000000081612cfc38000000000000000000000000000000000000000000000205163d068000000000813c518d480000000000000000000000000000000000000000000000000000000000000000000000000000000000204375f10c00000000081047e3ae8000000000000000000000000000000000000000000000203a15554600000000000000000000000000020355de8f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020271ab5e80000000000000000000000000000000000000000000000807fa2640000000000000000000000000000000000000000000000000000000000000000008058fc1610000000000000000000000000000000000000000000000200ef297b20000000000000000000000000000000000000000000000801e6a9d58000000000000000000000000000800abb95d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff14c565a00000000000000000000000000000000000000000000007fa7139ea00000000000000000000000000000000000000000000001fe23138c80000000000000000000000000001fdd1d376e00000000000000000000000000000000000000000000000000000000000000001fd2e4793a000000000000000000000000000000000000000000000000000000000000000000000000000000000007f17f6b14000000000000000000000000000000000000000000000000000000000000000007eee45cf680000000000000000000000000007ed94a2bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e6ef795000000000000000000000000000007e596a4538000000001f93a68f080000000000000000000000000001f8e39d0c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dec2b56f80000000000000000000000000007dd6043c20000000001f72b9b1640000000000000000000000000001f6d25f7a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d65aea5c800000000000000000000000000000000000000000000000000000000000000000000000000000000001f4b206fa00000000007d20fd2f380000000000000000000000000007d09de9cb8000000001f3f9121ee000000000000000000000000000000000000000000000000000000000000000000000000000000000007cc3d4bef0000000001f2e03aa66000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f1c330bc8000000000000000000000000000000000000000000000000000000000000000000000000000000000007c34970fa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef7c01aac0000000000000000000000000001ef190d40000000000000000000000000000000000000000000000000000000000000000001ee5196b160000000000000000000000000001eded11c2e00000000000000000000000000000000000000000000007b5552923000000000000000000000000000000000000000000000000000000000000000007b224152000000000000000000000000000007b0883d0500000000000000000000000000000000000000000000001eb86917f600000000000000000000000000000000000000000000007aba73244000000000000000000000000000000000000000000000000000000000000000007a85afea5000000000000000000000000000000000000000000000000000000000000000000000000000000000001e90b9bd0400000000000000000000000000000000000000000000000000000000000000001e8332b6ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000079c847b6f000000000000000000000000000000000000000000000000000000000000000007990c0aba00000000000000000000000000000000000000000000001e59ab6c340000000000000000000000000001e529af7e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e3d2866be00000000078e62e80900000000000000000000000000000000000000000000001e2ea45d3a0000000000000000000000000000000000000000000000788e8d59100000000000000000000000000007870fb1258000000001e18881054000000000000000000000000000000000000000000000000000000000000000000000000000000000007817266a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077bb9831b8000000001deb0a6c800000000000000000000000000001de34988a00000000000000000000000000000000000000000000000775e3f1f380000000000000000000000000000000000000000000001dcbb83544000000000771efbd1700000000000000000000000000000000000000000000001dbbbeb06c000000000000000000000000000000000000000000000076be7cb83800000000000000000000000000000000000000000000000000000000000000000000000000000000001d9b237b140000000000000000000000000000000000000000000000763ab5d808000000001d8a7eaaec000000000000000000000000000000000000000000000075f76e3bd00000000000000000000000000000000000000000000001d7115c96000000000000000000000000000000000000000000000000000000000000000000000000000000000000756df45ac80000000000000000000000000000000000000000000001d4e57252a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000749802a788000000001d216f6804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d05a8314c000000000000000000000000000000000000000000000073de15dc2800000000000000000000000000073b803acf00000000000000000000000000000000000000000000000000000000000000000736af2b5f00000000000000000000000000007343f15a78000000000000000000000000000000000000000000000000000000000000000072f4f634b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000727bfb55080000000000000000000000000007252f69868000000001c8f948a1c0000000000000000000000000001c853109ea00000000000000000000000000000000000000000000000000000000000000001c70237b1c0000000000000000000000000000000000000000000000718067a92800000000000000000000000000071552772980000000000000000000000000000000000000000000001c44e2210200000000070fd751a3000000000000000000000000000000000000000000000000000000000000000000000000000000000001c236132220000000007076cfe68000000000000000000000000000000000000000000000000000000000000000000000000000000000001c00e8389200000000000000000000000000000000000000000000000000000000000000001be95bdc840000000000000000000000000001bdd686dee00000000000000000000000000000000000000000000000000000000000000001bc523fc3a00000000000000000000000000000000000000000000006eca70e6200000000000000000000000000006e986100180000000000000000000000000000000000000000000001b9312520a00000000000000000000000000000000000000000000006dfef5a98800000000000000000000000000000000000000000000000000000000000000006d95de06680000000000000000000000000000000000000000000001b515ff8f40000000000000000000000000001b43ca25ee0000000006cf3c109c000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1a145af000000000000000000000000000000000000000000000006c12a80850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad12559160000000000000000000000000001ac2020c440000000006ae97725100000000000000000000000000006aabbcf120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a734b1d1600000000000000000000000000000000000000000000000000000000000000000000000000000000000692796ab88000000001a41714a8c0000000000000000000000000001a3059efac00000000000000000000000000000000000000000000006858fbf388000000001a0d6a6a8a000000000000000000000000000000000000000000000067ca19d71000000000000000000000000000000000000000000000019d703a122000000000000000000000000000000000000000000000066eb69ab800000000000000000000000000000000000000000000000000000000000000000000000000000000000198a63306e0000000006601d02c00000000000000000000000000000000000000000000000196224eb30000000000000000000000000000194d805b88000000000650c2d707800000000000000000000000000064b7677a980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063afa5f2b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629871bdc000000000189a11d35000000000000000000000000000018819d970400000000061d4ca964800000000000000000000000000000000000000000000000000000000000000000000000000000000001835176492000000000609f62105800000000000000000000000000000000000000000000017ff33c9d200000000000000000000000000000000000000000000005f547f0a680000000000000000000000000005ee0e4c9c8000000000000000000000000000000000000000000000178b83c38c00000000000000000000000000000000000000000000005d74412d0800000000174d2b3928000000000000000000000000000000000000000000000000000000000000000000000000000000000005be967c0200000000016e91305d600000000000000000000000000000000000000000000005acec09b880000000000000000000000000005a3ae250880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016037c455800000000000000000000000000015d885c14e0000000005709c8c2c800000000000000000000000000056541c28d800000000157da70262000000000000000000000000000154d7aff34000000000000000000000000000000000000000000000000000000000000000014e6df1c640000000000000000000000000000000000000000000000524eac89f0000000000000000000000000000516326a5e800000000000000000000000000000000000000000000013faa04fd80000000004f660aa5980000000000000000000000000004e51896b9000000000000000000000000000000000000000000000013248b24a40000000004bf336b340000000000000000000000000000000000000000000000127cf4efc0000000000000000000000000000000000000000000000047b6ef3590000000000000000000000000000460eccbc2800000000114aec41b800000000000000000000000000010d08cb1ee00000000000000000000000000000000000000000000003ff686e968000000000fae2122b800000000000000000000000000000000000000000000003a6733968000000000000000000000000000036d82ddd00000000000d317418820000000000000000000000000000bf1a86c8e0000000002caa0e40c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (37*p))  %  2^37
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def ok (p : ℕ) : Bool := decide (p*prec ≤ lower (l p) U)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def factor (p : ℕ) := (0x20020c21420020c20020020c20020020c21c21420c20023420c21421c20c20027c20c20020020c20021420c22c20020c21420020c20020020c20021c20c23421420c24420020c21425c20c20022c20c21c23420c24c21420c20021c20c21420020c29420020c27420020c25c21420c21c24c20c21424420c23421c20c27c22c20c20021420c20020020c21423420c21c20020c20020020c20021420c20020020c21420020c20020020c24c27c20c21c21420c23420020c21421c20c20027420c22c24420c20021420c20020020c21420020c25c20020c20021c20c24421420c20022c20c21420020c27420020c21c20020c22c21420c20021c20c21420020c24c23420c20020020c27c21420c21c24420c21422c20c20021c20c20024c20c20021420c22c20020c21420020c21c20020c20020020c20021420c25c23420c21427420c20022c20c20020020c21c21420c20020020c21421c20c20024420c20020020c23421420c20020020c21420020c20024c20c24421c20c20021420c20025c20c21420020c22c20020c21c20020c20021420c27c21c20c21420020c23420020c25c20020c20021420c21c20020c21423420c20021c20c22c20020c20021420c24427420c21424c20c21c20020c20020020c20021420c23422c20c21420020c20020020c20025c20c21c21420c27420020c21421c20c20020020c20020020c24c21420c20020020c21422c20c24420020c23421c20c20021420c22c24c20c21420020c20023420c21c20020c20021420c20021c20c21420020c20022c20c20024420c20021420c21c20020c21425c20c20021c20c24c20020c24421420c20023420c21420020c21c20020c20022c20c25c21420c20020020c21420020c22c20020c20020020c21c21420c20024420c21421c20c20020020c20023420c20021420c20020020c21420020c24c20020c22c21c20c20021420c20020020c21420020c23420020c21c24c20c20021420c20021c20c21423420c25c24420c20020020c22c21420c21c20020c21420020c20021c20c24420020c20021420c23420020c21422c20c21c20020c20020020c20021420c22c20020c21420020c20024c20c20020020c21c21420c20020020c21421c20c20022c20c23420020c20021420c24420020c21420020c20023420c20021c20c20021420c24c20020c21420020c20020020c21c22c20c20021420c20021c20c21424420c22c20020c20020020c20021420c21c23420c21420020c24421c20c20020020c20021420c20020020c21420020c21c20020c22c20020c23421420c20020020c21420020c20020020c20023420c21c21420c20022c20c21421c20c20020020c20020020c22c21420c20020020c21420020c23420020c20021c20c20021420c20020020c21422c20c20020020c21c20020c20021420c22c21c20c21420020c20020020c20020020c20021420c21c20020c21420020c20021c20c20020020c20021420c20020020c21420020c21c20020c20020020c20021420c20020020c21420020c20020020c2002000000000000000000 >>> (6*p))  %  64
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def part0 : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem part0_ok : part0.all ok = true := by decide +kernel
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def part30 : List ℕ := [149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem part30_ok : part30.all ok = true := by decide +kernel
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def part60 : List ℕ := [313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem part60_ok : part60.all ok = true := by decide +kernel
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def part90 : List ℕ := [499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem part90_ok : part90.all ok = true := by decide +kernel
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def part120 : List ℕ := [691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem part120_ok : part120.all ok = true := by decide +kernel
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def part150 : List ℕ := [907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem part150_ok : part150.all ok = true := by decide +kernel
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def part180 : List ℕ := [1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem part180_ok : part180.all ok = true := by decide +kernel
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def part210 : List ℕ := [1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem part210_ok : part210.all ok = true := by decide +kernel
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def basis := part0 ++ part30 ++ part60 ++ part90 ++ part120 ++ part150 ++ part180 ++ part210
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
def kept (p : ℕ) := decide (11 ≤ p ∧ ¬(1 < factor p ∧ factor p < p ∧ p % factor p = 0))
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem certified : (List.range 1501).filter kept = basis := by decide +kernel
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem listed : basis.Nodup ∧ basis.all ok = true := by
  refine ⟨?_,by simp only [basis,List.all_append,part0_ok,part30_ok,part60_ok,part90_ok,part120_ok,part150_ok,part180_ok,part210_ok,Bool.and_true]⟩
  rw [← certified]
  exact List.nodup_range.filter _

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem listed_prime {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (hu : p ≤ 1500) :
    p ∈ basis := by
  rw [← certified,List.mem_filter]
  have hm : p ∈ List.range 1501 := List.mem_range.mpr (by omega)
  refine ⟨hm,?_⟩
  rw [kept,decide_eq_true_eq]
  refine ⟨hl,?_⟩
  rintro ⟨ha,hb,hc⟩
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc) with h|h <;> omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem upper {p : ℕ} (hp : p.Prime) (h : p ∈ basis) : log p ≤ scale (l p) :=
  log_bound hp.pos (by decide) (of_decide_eq_true (List.all_eq_true.mp listed.2 p h))

end SpectralChen.Resolvent.Finite.Early
end

/- Chen.Finite.BitSound -/
section
namespace SignedReflection.FiniteBits
variable {d k j m x n : Nat}

theorem period (hd : 0 < d) (k : Nat) :
    (2^d - 1) * stripes d k + 1 = 2^(d*k) := by
  have h : (2:Nat)^d - 1 ∣ 2^(d*k)-1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      have h₀ := Nat.two_pow_pos (d*k)
      have he : 2^(d*k) = (2^d - 1)*a + 1 := by omega
      refine ⟨2^d*a+1,?_⟩
      rw [Nat.mul_succ, Nat.pow_add,he,Nat.add_mul,Nat.one_mul,
        Nat.mul_add (2^d-1),Nat.mul_one,Nat.mul_right_comm _ a,Nat.mul_assoc]
      have h₁ := Nat.two_pow_pos d
      omega
  unfold stripes
  simp only [Nat.shiftLeft_eq,Nat.one_mul]
  rw [Nat.mul_div_cancel' h,Nat.sub_add_cancel (Nat.two_pow_pos _)]

theorem next (hd : 0 < d) (k : Nat) :
    stripes d (k+1) = 2^d * stripes d k + 1 := by
  have hp := Nat.one_lt_two_pow (Nat.ne_of_gt hd)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^d - 1 by omega)
  have h1 := period hd (k+1)
  rw [Nat.mul_succ,Nat.pow_add,←period hd k,Nat.add_mul,Nat.one_mul,
    Nat.mul_right_comm _ (stripes d k),Nat.mul_assoc] at h1
  rw [Nat.mul_add (2^d-1),Nat.mul_one]
  omega

theorem stripe_bit (hd : 0 < d) (hj : j < k) : (stripes d k).testBit (d*j) = true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [next hd,Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (Nat.ne_of_gt hd))]
    cases j with
    | zero => simp [hd]
    | succ j =>
      rw [Nat.mul_succ,ite_eq_right (by omega),Nat.add_sub_cancel]
      exact ih (by omega)

theorem excluded (hd : 0 < d) (hdx : d ∣ x) (h : d < x) (hx : x ≤ bound) :
    (strike d).testBit x = true := by
  have he := Nat.mul_div_cancel' hdx
  have h2 : 2 ≤ x/d := by
    apply Nat.le_of_not_gt
    intro hc
    have hu : d*(x/d) ≤ d*1 := Nat.mul_le_mul_left _ (by omega)
    rw [he,Nat.mul_one] at hu
    omega
  have hl : 2*d ≤ x := by
    have hu := Nat.mul_le_mul_left d h2
    rwa [he,Nat.mul_comm d 2] at hu
  have hlow : x-2*d = d*(x/d-2) := by
    rw [Nat.mul_sub,he,Nat.mul_comm d 2]
  rw [strike,Nat.testBit_shiftLeft,decide_eq_true hl,Bool.true_and,hlow]
  exact stripe_bit hd (by have := Nat.div_le_div_right (c:=d) hx;omega)

theorem found (f : Nat → Nat) (xs : List Nat) :
    (combine f xs).testBit n = true ↔ ∃ p ∈ xs, (f p).testBit n = true := by
  induction xs with
  | nil => simp [combine]
  | cons a xs ih =>
    rw [combine,Nat.testBit_or,Bool.or_eq_true,ih]
    simp [List.mem_cons,or_and_right,exists_or]

theorem goal_bit (ha : n ≤ m) (hm : m ≤ bound) (hn : n % 2=0) (he : m % 2=0) :
    (goal n).testBit m = true := by
  rw [goal,Nat.testBit_shiftLeft,decide_eq_true ha,Bool.true_and,
    show m-n = 2*((m-n)/2) by omega]
  exact stripe_bit (by decide) (by omega)

theorem witness (b : Block) (a : Nat) (hb : blockOK a b = true)
    (ha : a ≤ m) (hm : m ≤ bound) (he : m % 2=0) (hea : a % 2=0) :
    ∃ p, b.lo ≤ p ∧ p ≤ b.hi ∧ p ≤ m ∧ candidates.testBit p = true ∧
      candidates.testBit (m-p) = true := by
  simp only [blockOK,Bool.and_eq_true,beq_iff_eq] at hb
  have hh := congrArg (fun t : Nat => t.testBit m) hb.2
  simp only [Nat.testBit_and,goal_bit ha hm hea he,Bool.and_true] at hh
  obtain ⟨p,hp,hy⟩ := (found _ _).mp hh
  have h₁ := List.all_eq_true.mp hb.1 p hp
  rw [Bool.and_eq_true,decide_eq_true_eq] at h₁
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hy
  exact ⟨p,h₁.1.1,h₁.1.2,hy.1,h₁.2,hy.2⟩

end SignedReflection.FiniteBits
end

/- Chen.Finite.BitPrime -/
section
namespace SignedReflection.FiniteBits
variable {p n : ℕ}

theorem captures (hp : p.Prime) (hle : p ≤ 1100) : p ∈ moduli := by
  rw [moduli,List.mem_filter,possible,Bool.and_eq_true,List.all_eq_true]
  refine ⟨List.mem_range.mpr (by omega),decide_eq_true hp.two_le,?_⟩
  intro d _
  apply decide_eq_true
  rintro ⟨hd,hl⟩ h
  rcases (Nat.dvd_prime hp).mp h with h|h <;> omega

theorem clean (hn : n ≤ bound) (h : candidates.testBit n = true) :
    (3:ℕ).testBit n = false ∧ (combine strike moduli).testBit n = false := by
  have hh : ((1 <<< (bound+1))-1:ℕ).testBit n = true := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  rw [candidates,Nat.testBit_xor,hh,bad,Nat.testBit_or] at h
  simp only [Bool.true_xor,Bool.not_eq_true',Bool.or_eq_false_iff] at h
  exact h

theorem prime (hn : n ≤ bound) (h : candidates.testBit n = true) : n.Prime := by
  obtain ⟨h₀,h₁⟩ := clean hn h
  have hmin : 2 ≤ n := by
    change (2^2-1:ℕ).testBit n = false at h₀
    rw [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at h₀
    omega
  by_contra h'
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hl := Nat.minFac_sq_le_self (by omega : 0 < n) h'
  have hp' := hp.two_le
  have hm : n.minFac ≤ 1100 := by
    unfold bound at hn
    by_contra! he
    nlinarith
  have hd : n.minFac < n := by nlinarith
  have he := excluded hp.pos (Nat.minFac_dvd n) hd hn
  have hx := (found strike moduli (n:=n)).mpr ⟨n.minFac,captures hp hm,he⟩
  rw [h₁] at hx
  contradiction

theorem hit {a N : ℕ} (b : Block) (hb : blockOK a b = true)
    (ha : a ≤ N) (hm : N ≤ bound) (he : Even N) (hea : a % 2=0) :
    ∃ p, b.lo ≤ p ∧ p ≤ b.hi ∧ p < N ∧ p.Prime ∧ (N-p).Prime := by
  have he' : N % 2=0 := by obtain ⟨k,hk⟩ := he; omega
  obtain ⟨p,h₁,h₂,h₃,h₄,h₅⟩ := witness b a hb ha hm he' hea
  have hp := prime (h₃.trans hm) h₄
  have hq := prime ((Nat.sub_le _ _).trans hm) h₅
  exact ⟨p,h₁,h₂,by have := hq.two_le; omega,hp,hq⟩

end SignedReflection.FiniteBits
end

/- Chen.Finite.BinaryQuant -/
section
namespace SignedReflection.FiniteBits
open Packets.Quantitative Finset Real
variable {a u N : ℕ} {bs : List Block}

set_option maxHeartbeats 1200000 in
theorem one_witness (hm : N ≤ bound) (he : Even N) (ha : a ≤ N) (ha' : a % 2 = 0)
    (hlen : 0 < bs.length) (hc : test a u bs = true) : 1 ≤ Rstar N := by
  classical
  cases bs with
  | nil => simp at hlen
  | cons b bs =>
    rw [test,Bool.and_eq_true,Bool.and_eq_true] at hc
    obtain ⟨p,_,_,hp,hp',hq⟩ := hit b hc.1.2 ha hm he ha'
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr hp,hp',Or.inl hq⟩⟩

set_option maxHeartbeats 1200000 in
theorem distinct (hm : N ≤ bound) (he : Even N) (hN : 100000 ≤ N) (ha : a ≤ N)
    (ha' : a % 2=0) (hc : test a u bs = true) :
    bs.length ≤ ((representations N).filter (fun p => u < p)).card := by
  classical
  induction bs generalizing a u with
  | nil => simp
  | cons b bs ih =>
    rw [test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨p,hlo,hhi,hp,hp',hq⟩ := hit b hc.1.2 ha hm he ha'
    let s := (representations N).filter fun t => b.hi < t
    have h₁ : bs.length ≤ s.card := ih hN (by decide) hc.2
    have h₂ : p ∉ s := fun h => hhi.not_gt (mem_filter.mp h).2
    have h₃ : insert p s ⊆ (representations N).filter (fun t => u < t) := by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hp,hp',Or.inl hq⟩,hc.1.1.trans_le hlo⟩
      · obtain ⟨ht,ht'⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨ht,(hc.1.1.trans_le (hlo.trans hhi)).trans ht'⟩
    apply le_trans _ (card_le_card h₃)
    rw [List.length_cons,card_insert_of_notMem h₂]
    exact Nat.succ_le_succ h₁

set_option maxHeartbeats 1200000 in
theorem eight (hm : N ≤ bound) (he : Even N) (hN : 100000 ≤ N) : 8 ≤ Rstar N := by
  have hh := distinct hm he hN (by omega : 4 ≤ N) (by decide) checked
  rw [length_ok] at hh
  exact hh.trans (card_filter_le _ _)

set_option maxHeartbeats 1200000 in
theorem single (hm : N ≤ bound) (he : Even N) (hN : 4 ≤ N) : 1 ≤ Rstar N :=
  one_witness hm he hN (by decide) (by rw [length_ok];decide) checked

set_option maxHeartbeats 1200000 in
theorem exp_bound (k : ℕ) : exp (k:ℝ) ≤ (2719/1000:ℝ)^k := by
  have h₁ := pow_le_pow_left₀ (exp_pos 1).le
    (show exp 1 ≤ 2719/1000 by linarith only [exp_one_lt_d9.le]) k
  rwa [←exp_nat_mul,mul_one] at h₁

set_option maxHeartbeats 1200000 in
theorem below14 (h : log N < 14) : N ≤ bound := by
  by_cases hn : N=0
  · omega
  have hl := exp_bound 14
  norm_num at hl
  have hh := (log_lt_iff_lt_exp (by positivity : 0 < (N:ℝ))).mp h
  unfold bound
  exact_mod_cast (by linarith only [hl,hh] : (N:ℝ) ≤ 1210000)

set_option maxHeartbeats 1200000 in
theorem card_to_lower {c k : ℕ} (hk : 0 < k) (hc : c ≤ Rstar N) (hu : N < 1000*k^2*c)
    (hl : exp (k:ℝ) ≤ N) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have hn : (0:ℝ) < N := (exp_pos _).trans_le hl
  have hL := (le_log_iff_exp_le hn).mpr hl
  have hL' : 0 < log N := (Nat.cast_pos.mpr hk).trans_le hL
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < 1000*(log N)^2)).mpr
  calc
    _ < 1000*(k:ℝ)^2*c := by exact_mod_cast hu
    _ ≤ (1000*(log N)^2)*Rstar N := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL 2) (by norm_num))
      (Nat.cast_le.mpr hc) (by positivity) (by positivity)
    _ = _ := mul_comm _ _

set_option maxHeartbeats 1200000 in
theorem below_count (hN : 4 ≤ N) (he : Even N) (hm : N ≤ bound) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  have h1 := single hm he hN
  rcases lt_or_ge N 1000 with h|h
  · apply card_to_lower (k:=1) (by decide) h1 (by norm_num; exact h)
    exact (exp_bound 1).trans (le_trans (b:=(4:ℝ)) (by norm_num) (by exact_mod_cast hN))
  rcases lt_or_ge N 30000 with h'|h'
  · apply card_to_lower (k:=6) (by decide) h1 (by norm_num;omega)
    exact (exp_bound _).trans (le_trans (b:=(1000:ℝ)) (by norm_num) (by exact_mod_cast h))
  rcases lt_or_ge N 100000 with h|h
  · apply card_to_lower (k:=10) (by decide) h1 (by norm_num; exact h)
    exact (exp_bound _).trans (le_trans (b:=(30000:ℝ)) (by norm_num) (by exact_mod_cast h'))
  have h8 := eight hm he h
  rcases lt_or_ge N 900000 with h'|h'
  · apply card_to_lower (k:=11) (by decide) h8 (by norm_num;omega)
    exact (exp_bound _).trans (le_trans (b:=(100000:ℝ)) (by norm_num) (by exact_mod_cast h))
  apply card_to_lower (k:=13) (by decide) h8 (by unfold bound at hm; norm_num; omega)
  exact (exp_bound _).trans (le_trans (b:=(900000:ℝ)) (by norm_num) (by exact_mod_cast h'))

set_option maxHeartbeats 1200000 in
theorem finite_count (hN : 4 ≤ N) (he : Even N) (hu : log N < 14) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N :=
  below_count hN he (below14 hu)

end SignedReflection.FiniteBits
end

/- Chen.Count.IntervalAssembly -/
section
namespace SignedReflection.Targets
open SignedReflection.Packets

def RangeBound (a b : ℝ) : Prop := GRH → ∀ N : ℕ, 4 ≤ N → Even N →
  a ≤ Real.log N → Real.log N < b →
  (N:ℝ)/(1000 * (Real.log N)^2) < Quantitative.Rstar N

theorem quantitative_of_intervals (s2 : RangeBound 14 21) (s3 : RangeBound 21 42.28)
    (s4 : RangeBound 42.28 50) (s5 : RangeBound 50 56) (s6 : RangeBound 56 62)
    (s7 : RangeBound 62 67) (s8 : RangeBound 67 106) (s9 : RangeBound 106 4600)
    (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) :
    (N : ℝ) / (1000 * (Real.log N)^2) < Quantitative.Rstar N := by
  rcases lt_or_ge (Real.log N) 14 with h | hlo
  · exact FiniteBits.finite_count hn he h
  rcases lt_or_ge (Real.log N) 21 with h | h
  · exact s2 G N hn he hlo h
  rcases lt_or_ge (Real.log N) 42.28 with h' | h'
  · exact s3 G N hn he h h'
  rcases lt_or_ge (Real.log N) 50 with h | h
  · exact s4 G N hn he h' h
  rcases lt_or_ge (Real.log N) 56 with h' | h'
  · exact s5 G N hn he h h'
  rcases lt_or_ge (Real.log N) 62 with h | h
  · exact s6 G N hn he h' h
  rcases lt_or_ge (Real.log N) 67 with h' | h'
  · exact s7 G N hn he h h'
  rcases lt_or_ge (Real.log N) 106 with h | h
  · exact s8 G N hn he h' h
  rcases lt_or_ge (Real.log N) 4600 with h' | h'
  · exact s9 G N hn he h h'
  exact HalfLine.common_bound G N he h'

end SignedReflection.Targets
end

/- SpectralChen.Prime.GlobalMicroStar -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Real Finset ArithmeticFunction
open scoped Classical
variable {N : ℕ} {z : ℝ}

theorem marked_short (N q : ℕ) (hz : z ≤ 53) :
    S .first N z q ≤ starred N z q := by
  let F : ℕ → ℝ := fun n => if q ∣ N-n ∧ rough z (N-n)
    then starWeight N (starPrimes N z q) n else 0
  have hne (n : ℕ) (hn : n < N) : 0 ≤ F n := by
    unfold F
    split
    · exact star_nonneg _ hn
    · exact le_rfl
  have hsub : rows .first N z ⊆ range N := fun _ ht => (mem_filter.mp ht).1
  have he : ∑ t ∈ rows .first N z, F t ≤ starred N z q :=
    sum_le_sum_of_subset_of_nonneg hsub fun t ht _ => hne _ (mem_range.mp ht)
  apply le_trans _ he
  apply sum_le_sum
  intro t ht
  obtain ⟨h,hp,hc,hl,_,hr⟩ := mem_rows.mp ht
  have hh : z < (t:ℝ) := hz.trans_lt (by exact_mod_cast hl rfl)
  split
  · rename_i hq
    unfold F
    rw [ite_eq_left ⟨hq,hr⟩, star_at_prime hp h hc hh hq]
  · exact hne t h

def shortPrimes (m : ℕ) := ((range (m+1)).filter Nat.Prime).card

theorem omitted_by_primes (hN : 0 < N) :
    (∑ t ∈ range N, if ¬t.Prime then vonWeight N t else 0)
       ≤ (shortPrimes ⌊√N⌋₊:ℝ) * (Real.log N / 4) := by
  let r := (range (⌊√N⌋₊+1)).filter Nat.Prime
  have hcard : r.card ≤ shortPrimes ⌊√N⌋₊ := le_rfl
  calc
    _ ≤ ∑ p ∈ r, chainMass N p := by
      unfold chainMass
      rw [sum_comm (s:=r)]
      refine sum_le_sum fun t ht => ?_
      have hn := mem_range.mp ht
      have hne (p : ℕ) (_ : p ∈ r) : 0 ≤ if t.minFac = p then vonWeight N t else 0 :=
        ite_nonneg (von_nonneg hn) le_rfl
      split
      · rename_i hp
        by_cases ht' : IsPrimePow t
        · have hm : t.minFac ∈ r := mem_filter.mpr
            ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (proper_power_base hn ht' hp)),
              Nat.minFac_prime ht'.ne_one⟩
          exact (show vonWeight N t = (if t.minFac = t.minFac then vonWeight N t else 0)
            by simp).le.trans (single_le_sum hne hm)
        · simp [vonWeight,vonMangoldt_eq_zero_iff.mpr ht']
      · exact sum_nonneg hne
    _ ≤ ∑ _p ∈ r, Real.log N / 4 :=
      sum_le_sum fun p hp => chainMass_log hN (mem_filter.mp hp).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (div_nonneg (log_natCast_nonneg _) (by norm_num))

theorem unmarked_short (hN : 0 < N) :
    starred N z 1 ≤ S .first N z 1 + ((shortPrimes ⌊√N⌋₊:ℝ)+55) * (Real.log N / 4) := by
  let E := starPrimes N z 1
  let F (n : ℕ) := if n ∈ rows .first N z then weight .first N n else 0
  let G (n : ℕ) := if n = N-1 ∨ n ≤ 53 then Real.log N / 4 else 0
  have hf : ∑ n ∈ range N, F n = S .first N z 1 := by
    have hsub : rows .first N z ⊆ range N := fun _ ht => (mem_filter.mp ht).1
    simp only [F,S,one_dvd,ite_true,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
  have hg : ∑ n ∈ range N, G n ≤ 55 * (Real.log N / 4) := by
    have hsub : (range N).filter (fun n => n=N-1 ∨ n ≤ 53) ⊆ insert (N-1) (range 54) := by
      intro n hn
      simp only [mem_filter,mem_insert,mem_range] at *
      omega
    have hcard := (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_range] at hcard
    unfold G
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (div_nonneg (log_natCast_nonneg _) (by norm_num))
  have hf0 (n : ℕ) : 0 ≤ F n := by
    unfold F
    split
    · exact weight_nonneg ‹_›
    · exact le_rfl
  have hg0 (n : ℕ) : 0 ≤ G n := ite_nonneg
    (div_nonneg (log_natCast_nonneg _) (by norm_num)) le_rfl
  calc
    _ ≤ ∑ n ∈ range N, (F n + (if ¬n.Prime then vonWeight N n else 0) + G n) := by
      refine sum_le_sum fun n hn => ?_
      have hn' := mem_range.mp hn
      have hne := von_nonneg hn'
      by_cases hp : n.Prime
      · simp only [hp,not_true_eq_false,ite_false,add_zero]
        split
        · rename_i hr
          by_cases hb : n ∈ E
          · rw [starWeight,hp.minFac_eq,ite_eq_left hb]
            exact add_nonneg (hf0 _) (hg0 _)
          by_cases h1 : n = N-1 ∨ n ≤ 53
          · apply (star_le_von _ hn').trans
            refine le_trans ?_ (le_add_of_nonneg_left (hf0 n))
            unfold G
            rw [ite_eq_left h1, vonWeight,vonMangoldt_apply_prime hp]
            have hlog := log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < n)
              (by exact_mod_cast hn'.le : (n:ℝ) ≤ N)
            linarith only [hlog,mul_le_mul_of_nonneg_left (kernel_bounds hn').2
              (log_natCast_nonneg n)]
          have hc : n.Coprime N := hp.coprime_iff_not_dvd.mpr fun hd =>
            hb (mem_union_left _ (mem_union_right _ (hp.mem_primeFactors hd hN.ne')))
          have h53 : 53 < n := by omega
          have hrow : n ∈ rows .first N z := mem_rows.mpr
            ⟨hn',hp,hc,fun _ => h53,fun _ => by omega,hr.2⟩
          exact (star_le_von _ hn').trans ((show vonWeight N n = F n by
            unfold F
            rw [ite_eq_left hrow,von_prime hp]
            rfl).le.trans (le_add_of_nonneg_right (hg0 n)))
        · exact add_nonneg (hf0 _) (hg0 _)
      · rw [ite_eq_left hp]
        refine le_trans ?_ ((le_add_of_nonneg_left (hf0 n)).trans
          (le_add_of_nonneg_right (hg0 n)))
        split
        · exact star_le_von _ hn'
        · exact hne
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,hf]
      have hv := omitted_by_primes hN
      push_cast at hv
      linarith only [hv,hg]

theorem unmarked_all (hN : 0 < N) :
    starred N z 1 ≤ S .first N z 1 + (√N + 56) * (Real.log N / 4) := by
  have h : (shortPrimes ⌊√N⌋₊:ℝ) ≤ √N+1 := by
    have hu : shortPrimes ⌊√N⌋₊ ≤ ⌊√N⌋₊+1 := (card_filter_le _ _).trans (by rw [card_range])
    have hv := (Nat.cast_le (α:=ℝ)).mpr hu
    push_cast at hv
    linarith only [hv,Nat.floor_le (sqrt_nonneg (N:ℝ))]
  exact (unmarked_short hN).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith only [h])
      (div_nonneg (log_natCast_nonneg _) (by norm_num))))

end SpectralChen.Intervals.Rows.Quadratic
end
end

/- SpectralChen.Reflection.GlobalOrderedEarlyRoot -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Early
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SignedReflection.Targets Real Finset
open SpectralChen.Resolvent.Finite.Micro (Uniform weights)
open scoped Classical
variable {N q b : ℕ} {z c : ℝ} {J I : List ℕ}

set_option maxHeartbeats 1800000 in
def P : List ℕ := [7,5,3]
set_option maxHeartbeats 1800000 in
def Z := exp (38/16)

set_option maxHeartbeats 1800000 in
theorem Z_bounds : 10 ≤ Z ∧ Z < 11 := by
  unfold Z
  have hl := log_bound (a:=38) (b:=16) (x:=10) (by decide) (by decide) (by decide +kernel)
  have hu := Mark.log_lower (by norm_num : (0:ℝ)<11) 111
  norm_num at hl hu
  exact ⟨(log_le_iff_le_exp (by norm_num)).mp (by linarith only [hl]),
    (lt_log_iff_exp_lt (by norm_num)).mp (by linarith only [hu])⟩

set_option maxHeartbeats 1800000 in
theorem cover (p : ℕ) : p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ Z := by
  have hp : p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ p ≤ 10 := by
    by_cases h : p ≤ 10
    · exact (show ∀ x : Fin 11, x.val ∈ P ↔ x.val.Prime ∧ 3 ≤ x.val ∧ x.val ≤ 10 by decide) ⟨p,by omega⟩
    simp [P,h]; omega
  rw [hp]
  have hz := Z_bounds
  constructor
  · exact fun h => ⟨h.1,h.2.1,(show (p:ℝ) ≤ 10 by exact_mod_cast h.2.2).trans hz.1⟩
  intro h
  have : p < 11 := by exact_mod_cast h.2.2.trans_lt hz.2
  exact ⟨h.1,h.2.1,by omega⟩

set_option maxHeartbeats 1800000 in
theorem vP : v P = 5/16 := by norm_num [P,v,g]
set_option maxHeartbeats 1800000 in
theorem nodup : P.Nodup := by decide
set_option maxHeartbeats 1800000 in
theorem odd (p : ℕ) (hp : p ∈ P) : 3 ≤ p := ((cover p).mp hp).2.1

set_option maxHeartbeats 1800000 in
theorem probP (N : ℕ) : prob N P = V N Z := by
  simpa [Micro.primeReference,prob] using Micro.reference_value (N:=N) (q:=1) nodup cover

set_option maxHeartbeats 1800000 in
theorem density (N : ℕ) : 5/16 ≤ V N Z := by
  rw [← vP,← probP]
  exact (prob_range nodup odd).1

set_option maxHeartbeats 1800000 in
def measure (N q b : ℕ) (I : List ℕ) :=
  ap N 1 (masked N I (weights N q b Z))

set_option maxHeartbeats 1800000 in
theorem equal (he : Even N) (hN : N.Coprime q) (hb : b ∣ q) :
    starred N Z q = measure N q b P := by
  unfold starred measure ap
  refine sum_congr rfl fun n hn => ?_
  have ht := mem_range.mp hn
  simp only [one_dvd,ite_true,masked,weights,mask_value P ht]
  by_cases hd : q ∣ N-n
  · rw [ite_eq_left hd,star_delete ht hN hb hd]
    by_cases hw : starWeight N (starPrimes N Z b) n = 0
    · simp [hw]
    simp [mask_rough he ht cover hw,hd]
  simp [hd]

set_option maxHeartbeats 1800000 in
theorem mono (hs : I ⊆ P) : measure N q b P ≤ measure N q b I := by
  unfold measure ap
  refine sum_le_sum fun n hn => ?_
  have ht := mem_range.mp hn
  simp only [one_dvd,ite_true,masked,mask_value P ht,mask_value I ht]
  apply mul_le_mul_of_nonneg_left
  · split
    · rename_i h
      rw [ite_eq_left (show ∀ p ∈ I, p ∣ N ∨ ¬ p ∣ N-n from fun p hp => h p (hs hp))]
    exact ite_nonneg zero_le_one le_rfl
  exact ite_nonneg (star_nonneg _ ht) le_rfl

set_option maxHeartbeats 1800000 in
def rate (q : ℕ) (I : List ℕ) (c R : ℝ) :=
  2^I.length * (6/R * (eta*(log q+log I.prod/2)+c))

set_option maxHeartbeats 1800000 in
theorem rate_pos (h : Uniform N q b Z c) : 0 ≤ rate q I c (√N) := by
  have he := mul_nonneg (show 0 ≤ eta by norm_num [eta]) (log_natCast_nonneg I.prod)
  have ht : 0 ≤ eta*(log q+log I.prod/2)+c := by linarith only [he,h.1]
  unfold rate
  positivity

set_option maxHeartbeats 1800000 in
theorem reading (hn : 0 < N) (hq : 0 < q) (hs : I ⊆ P)
    (hcop : ∀ p ∈ P, q.Coprime p)
    (hid : I.Nodup) (h : ((q*I.prod:ℕ):ℝ) ≤ √N)
    (G : Uniform N q b Z c) :
    |measure N q b I - prob N I * ((N:ℝ)/6/q.totient)| ≤
      ((N:ℝ)/6) * v I * rate q I c (√N) := by
  have hip : ∀ p ∈ I, Nat.Prime p := fun p hp => ((cover p).mp (hs hp)).1
  have hi := list_primes_pos hip
  have he : ∀ p, Nat.Prime p → p ∣ I.prod → p ∈ starPrimes N Z b := by
    intro p hp hd
    exact (mem_starPrimes hn).mpr ⟨hp,Or.inl
      ((cover p).mp (hs (prime_of_list_dvd hp hip hd))).2.2⟩
  have hw : Support N (I.prod*1) (weights N q b Z) := by
    rw [mul_one]
    intro n h' hw
    exact star_support he n h' (fun e => hw (by simp [weights,e]))
  let a := √N * (eta*log q+c)
  let f := √N * eta
  have ha : 0 ≤ a := mul_nonneg (sqrt_nonneg _) G.1
  have hf : 0 ≤ f := mul_nonneg (sqrt_nonneg _) (by norm_num [eta])
  have hl (m : ℕ) (hm : m ∣ I.prod) :
      Band N (m*1) (weights N q b Z) ((N:ℝ)/6/q.totient) (a+f*log m) := by
    rw [mul_one]
    have hmp := Nat.pos_of_dvd_of_pos hm hi
    have : NeZero m := ⟨hmp.ne'⟩
    have hc := (list_coprime hcop).of_dvd_right (hm.trans (show I.prod ∣ P.prod by
      obtain ⟨L,hperm,hsub⟩ := List.subperm_iff.mp (List.subperm_of_subset hid hs)
      rw [← hperm.prod_eq]
      exact hsub.prod_dvd_prod))
    apply (G.2 m hc ((Nat.cast_le.mpr (Nat.mul_le_mul_left q
      (Nat.le_of_dvd hi hm))).trans h) (fun p hp hd => he p hp (hd.trans hm))).widen
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    exact le_of_eq (by unfold a f; ring)
  have ht := (Band.ladder hid (fun p hp => ⟨hip p hp,odd _ (hs hp),Nat.coprime_one_right _⟩)
    ha hf hl hw).ap_bound (Nat.coprime_one_right _)
  simp only [Nat.totient_one,Nat.cast_one,div_one] at ht
  apply ht.trans
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  unfold a f rate
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hn'.le]
  ring

end SpectralChen.Resolvent.Finite.Early
end
end

/- Chen.Estimates.Upper.ReciprocalReflectOpen -/
section
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Clock (P)
open Real Targets
variable {r : Row} {z : OpeningGroup} {N : ℕ}

set_option maxHeartbeats 1300000 in
lemma quote (G : GRH) (hr : r ∈ rows) (e : Entry r z)
    (hn : 0 < N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    PriceInput (r.cell hr) N (P (r.ξ z)) (r.ξ z) r.time z.H (val z.W) (z.G/z.d) (val z.m)
      (val r.m) := by
  obtain ⟨hx,_,hw⟩ := ξ_mem hr e.hk
  have hm := (row_bound G hr (r.fits hr) hn hu).2
  rw [←Row.val_eq] at hm
  have h₀ := r.shape hr
  have hv := (row_sound hr).1
  have hlo : 35.8 ≤ (r.cell hr).lo := (hv.r_low (r.fits hr)).trans_eq (hv.r_eq (r.fits hr))
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  exact PriceInput.of_grh G.complete (by linarith only [hl,h₀.small]) e.hi hu ht
    (cut_big hx) hw (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2)
    (hm.trans e.upper) rfl hlo h₀.order h₀.span e.gap e.hm e.lower

set_option maxHeartbeats 1300000 in
lemma initial_cap (G : GRH) (hr : r ∈ rows) (e : Entry r z)
    (hv : z.valid = true) (hi : z.certificate = true)
    (hn : 0 < N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    let D := reflectedSample (r.cell hr) N (P (r.ξ z)) 1 (scale N (r.cell hr))
    let s := val r.m / 0.2814
    0 < s ∧ Covers D s r.time (1/z.K) (outerList (r.ξ z)) opening
      (view z.n 1.007 (z.initial true)) ∧ Cap D s 1.007 (P (r.ξ z) ++ seven) := by
  have h := input G hr e.hk hn hl hu
  have p := quote G hr e hn hl hu
  have hξ := (ξ_mem hr e.hk).1
  exact ⟨div_pos (e.hm.trans_le e.lower) (by norm_num),
    OpeningGroup.reflected_initial hv hi h p (SpectralChen.Lanes.split hξ),
    h.finite_product_cap.cap_bound⟩

end SignedReflection.Reciprocal.S09
end
end
