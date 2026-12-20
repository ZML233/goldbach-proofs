import Conjectures.TriangleLogSaving.SI16V2.Mean
import Conjectures.TriangleLogSaving.SI16V2.Inverse

/- Use the inverse mean theorem only on a fixed relative interval.
The remaining primes cost a bounded amount since P ≤ K ≤ P². -/

namespace Sixteen
open Real Finset
noncomputable section

def pd (P : ℕ) (a : ℕ → ℂ) (t : ℝ) :=
  ∑ p ∈ (Icc 2 P).filter Nat.Prime, (1-(twist a t p).re)/(p:ℝ)

lemma fixed_inverse :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 16 ≤ N ∧ ∀ P ≥ N, ∀ a, UnitCM a → Big P a →
    ∃ t : ℝ, |t| ≤ log P ∧ pd P a t ≤ C := by
  obtain ⟨C,_,hi⟩ := SixteenInverse.inverse
  obtain ⟨Y,_,hmean⟩ := hi 1 (1/2) (1/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let R := log (1/((1/2:ℝ)*1*(1/4))) + C*log (2+log (1/((1/2:ℝ)*1*(1/4))))
  refine ⟨|R|+1,by positivity,max 16 ⌈Y⌉₊,le_max_left _ _,?_⟩
  intro P hP a ha hb
  have hy : Y ≤ P := (Nat.le_ceil _).trans (Nat.cast_le.mpr (max_le_iff.mp hP).2)
  have hbox : Icc ⌈(P:ℝ)⌉₊ ⌊(1+(1/4:ℝ))*P⌋₊ = box P := by
    unfold box
    rw [Nat.ceil_natCast,show (1+(1/4:ℝ))*P = (((5*P:ℕ):ℝ)/((4:ℕ):ℝ)) by push_cast; ring,
      Nat.floor_div_natCast,Nat.floor_natCast]
  have h := hmean P hy a ha.unit ha.mul (fun _ => 1)
  dsimp only at h
  rw [hbox,Nat.floor_natCast] at h
  obtain ⟨t,ht,hbnd⟩ := h (by simp) (by simp)
    (by simpa using box_len P) (by simpa [Big] using hb)
  refine ⟨t,ht,?_⟩
  change pd P a t + log (1+|t|) ≤ R at hbnd
  linarith only [hbnd,log_nonneg (show 1 ≤ 1+|t| by simp),le_abs_self R]

lemma prime_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ P K : ℕ, 16 ≤ P → P ≤ K → (K:ℝ) ≤ (P:ℝ)^2 →
    ∀ a, UnitCM a → ∀ t, pd K a t ≤ pd P a t+B := by
  obtain ⟨M,C,hc,H⟩ := OAI.JointDickman.primeReciprocalMertensInput
  let S (n : ℕ) := (Icc 2 n).filter Nat.Prime
  have hm (n : ℕ) (hn : 16 ≤ n) :
      |(∑ p ∈ S n, 1/(p:ℝ)) - log (log n) - M| ≤ C := by
    have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 1 ≤ log n := (le_log_iff_exp_le (by linarith)).mpr
      (exp_one_lt_three.le.trans (by linarith))
    have h := H n (by linarith)
    rw [Nat.floor_natCast] at h
    exact h.trans (div_le_self hc hl)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2*(2*C+log 2)+1,by positivity,?_⟩
  intro P K hp hpk hk a ha t
  have hp' : (16:ℝ) ≤ P := by exact_mod_cast hp
  have hpk' : (P:ℝ) ≤ K := by exact_mod_cast hpk
  have hl : log (log K) ≤ log 2 + log (log P) := by
    have h := log_le_log (by linarith) hk
    rw [log_pow,Nat.cast_ofNat] at h
    rw [← log_mul (by norm_num) (log_pos (show (1:ℝ) < P by linarith)).ne']
    exact log_le_log (log_pos (by linarith)) h
  have hsub : S P ⊆ S K := fun _ h => by
    obtain ⟨hp₁,hp₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp₁).1,(mem_Icc.mp hp₁).2.trans hpk⟩,hp₂⟩
  have hinc (p) (h : p ∈ S K \ S P) :
      (1-(twist a t p).re)/(p:ℝ) ≤ 2*(1/(p:ℝ)) := by
    have hp₁ := (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp h).1).1).1
    have hr := (Complex.abs_re_le_norm (twist a t p)).trans_eq ((ha.tw t).unit p (by omega))
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hr).1]) (by positivity)
  have hsum := sum_le_sum hinc
  rw [← Finset.mul_sum,sum_sdiff_eq_sub hsub,sum_sdiff_eq_sub hsub] at hsum
  unfold pd
  unfold S at hsum
  have h₁ := (abs_le.mp (hm P hp)).1
  have h₂' := (abs_le.mp (hm K (hp.trans hpk))).2
  unfold S at h₁ h₂'
  linarith only [h₁,h₂',hl,hsum]

end
end Sixteen
