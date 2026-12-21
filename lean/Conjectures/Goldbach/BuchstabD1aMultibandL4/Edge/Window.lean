import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Rows
import Mathlib.Data.Nat.Log

/- Only the first dyadic variable needs a finer partition. The
   second variable can be restricted by a single upper endpoint. -/
noncomputable section
namespace L4Edge
open Finset
open scoped Classical

structure Window (H N : ℕ) (m : ℝ) : Prop where
  level : Level N m
  lo : H ≤ 2*N
  hi : N ≤ H
  log : 1 ≤ Real.log H
  tiny : expo H 2 ≤ delta

variable {H N n d f M D U P i j k t : ℕ} {m : ℝ}

theorem Window.big (h : Window H N m) : 1 < H := h.level.size.trans_le h.hi

theorem expo_nn (H d : ℕ) : 0 ≤ expo H d :=
  div_nonneg (Real.log_natCast_nonneg d) (Real.log_natCast_nonneg H)

theorem Window.link (h : Window H N m) (d : ℕ) :
    expo H d = expo N d * expo H N := by
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast h.level.size)
  unfold expo
  field_simp

theorem Window.near (h : Window H N m) : 1-delta ≤ expo H N ∧ expo H N ≤ 1 := by
  have hn := zero_lt_one.trans h.level.size
  have hh := zero_lt_one.trans h.big
  have he := expo_mono H hh h.lo
  rw [expo_mul H (by decide : 0 < 2) hn,expo_N h.big] at he
  exact ⟨by linarith [h.tiny],(expo_mono H hn h.hi).trans_eq (expo_N h.big)⟩

theorem Window.dense (h : Window H N m) (hn : 1-delta ≤ expo H n) :
    1-delta ≤ expo N n := by
  rw [h.link] at hn
  exact hn.trans (mul_le_of_le_one_right (expo_nn _ _) h.near.2)

theorem Window.lower (h : Window H N m) (ht : m ≤ expo N n)
    (hn : n ∈ Ioc M (2*M)) : 4 ≤ M ∧ m-0.0001 ≤ expo H M := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  have hm : 0 < M := by omega
  have hx := expo_mono H (by omega : 0 < n) h₂
  rw [expo_mul H (by decide : 0 < 2) hm,h.link n] at hx
  have hy := mul_le_mul ht h.near.1 (by unfold delta;norm_num)
    ((show 0 ≤ m by linarith [h.level.low]).trans ht)
  have hb : m - 0.0001 ≤ expo H M := by
    have hv := h.tiny
    unfold delta at hv hy
    linarith [h.level.high]
  refine ⟨?_,hb⟩
  by_contra ht
  have hc := expo_mono H hm (show M ≤ 2*2 by omega)
  rw [expo_mul H (by decide : 0 < 2) (by decide : 0 < 2)] at hc
  have hv := h.tiny
  unfold delta at hv
  linarith [h.level.low]

theorem Window.half (h : Window H N m) (hd : 0 < D) (hs : D*D ≤ H) :
    expo H D ≤ 1/2 ∧ (D:ℝ) ≤ (H:ℝ)^(1/2:ℝ) := by
  have ht := expo_mono H (Nat.mul_pos hd hd) hs
  rw [expo_mul H hd hd,expo_N h.big] at ht
  refine ⟨by linarith,?_⟩
  rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by positivity) (by positivity),sq]
  exact_mod_cast hs

theorem Window.short (h : Window H N m) (hd : 0 < D) (hs : D*D ≤ H)
    (hn : n ∈ Ioc D (2*D)) : expo N n ≤ 0.55 := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  have hx := expo_mono H (hd.trans h₁) h₂
  rw [expo_mul H (by decide : 0 < 2) hd,h.link n] at hx
  have hy := mul_le_mul_of_nonneg_left h.near.1 (expo_nn N n)
  have hv := h.tiny
  unfold delta at hv hy
  linarith [(h.half hd hs).1]

theorem Window.long (h : Window H N m) (hd : 0 < d) (hf : 0 < f)
    (ht : expo N d < m) (hx : expo H f ≤ 1/1000000)
    (hn : 1-delta ≤ expo H (d*f*n)) (hn' : 0 < n) :
    (H:ℝ)^(58405/100000:ℝ) < n := by
  have hd' := (h.link d).trans_le (mul_le_of_le_one_right (expo_nn _ _) h.near.2)
  rw [expo_mul H (Nat.mul_pos hd hf) hn',expo_mul H hd hf] at hn
  have hh : (1:ℝ) < H := by exact_mod_cast h.big
  have hu : (58405/100000:ℝ) < expo H n := by
    unfold delta at hn
    linarith [h.level.high]
  rw [expo,lt_div_iff₀ (Real.log_pos hh)] at hu
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_rpow (by positivity)]
  exact hu

theorem dyad_exists (hd : 1 < d) (ht : d ≤ 2^k) :
    ∃ i ∈ range k, d ∈ Ioc (2^i) (2*2^i) := by
  let i := Nat.clog 2 d - 1
  have he : i+1 = Nat.clog 2 d := Nat.sub_add_cancel (Nat.clog_pos (by decide) hd)
  refine ⟨i,mem_range.mpr (by have := Nat.clog_le_of_le_pow ht;omega),
    mem_Ioc.mpr ⟨Nat.pow_pred_clog_lt_self 2 hd,?_⟩⟩
  rw [Nat.mul_comm,← pow_succ,he]
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl

theorem dyad_unique (h₁ : d ∈ Ioc (2^i) (2*2^i)) (h₂ : d ∈ Ioc (2^j) (2*2^j)) :
    i = j := by
  have he {a b : ℕ} (h : d ∈ Ioc (2^a) (2*2^a))
      (h' : d ∈ Ioc (2^b) (2*2^b)) : b ≤ a := by
    by_contra ht
    have hu := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show a+1 ≤ b by omega)
    rw [pow_succ,Nat.mul_comm] at hu
    exact (mem_Ioc.mp h').1.not_ge ((mem_Ioc.mp h).2.trans hu)
  exact le_antisymm (he h₂ h₁) (he h₁ h₂)

def firstCut (M U t d : ℕ) : Prop :=
  d ∈ Ioc M (2*M) ∧ M*t < d*U ∧ d*U ≤ M*(t+1)

def nextCut (N M D U t f : ℕ) : Prop :=
  f ∈ Ioc D (2*D) ∧ M*(t+1)*f < N*U

theorem first_segment (M U t : ℕ) : Segment (firstCut M U t) := by
  intro a b c hab hbc ha hc
  exact ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp ha.1).1.trans_le hab,hbc.trans (mem_Ioc.mp hc.1).2⟩,
    ha.2.1.trans_le (Nat.mul_le_mul_right _ hab),(Nat.mul_le_mul_right _ hbc).trans hc.2.2⟩

theorem next_segment (N M D U t : ℕ) : Segment (nextCut N M D U t) := by
  intro a b c hab hbc ha hc
  exact ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp ha.1).1.trans_le hab,hbc.trans (mem_Ioc.mp hc.1).2⟩,
    (Nat.mul_le_mul_left _ hbc).trans_lt hc.2⟩

theorem first_unique (h : firstCut M U i d) (h' : firstCut M U j d) : i = j := by
  have h₁ := h.2.1.trans_le h'.2.2
  have h₂ := h'.2.1.trans_le h.2.2
  have := Nat.lt_of_mul_lt_mul_left h₁
  have := Nat.lt_of_mul_lt_mul_left h₂
  omega

theorem first_exists (hu : 0 < U) (hd : d ∈ Ioc M (2*M)) :
    ∃ t ∈ Ico U (2*U), firstCut M U t d := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hd
  have hm : 0 < M := by omega
  let t := (d*U-1)/M
  have h₃ := Nat.mul_lt_mul_of_pos_right h₁ hu
  have h₄ := Nat.mul_le_mul_right U h₂
  rw [Nat.mul_comm 2 M,Nat.mul_assoc] at h₄
  have ht : M*t ≤ d*U-1 := Nat.mul_div_le _ _
  have hv : d*U-1 < M*(t+1) := by
    rw [Nat.mul_comm M,← Nat.div_lt_iff_lt_mul hm]
    exact Nat.lt_succ_self _
  refine ⟨t,mem_Ico.mpr ⟨?_,?_⟩,hd,by omega,by omega⟩
  · rw [show t = (d*U-1)/M from rfl,Nat.le_div_iff_mul_le hm,Nat.mul_comm]
    omega
  exact Nat.lt_of_mul_lt_mul_left (by omega : M*t < M*(2*U))

theorem cuts_inside (hd : firstCut M U t d) (hf : nextCut N M D U t f) : d*f < N := by
  have ht := (Nat.mul_le_mul_right f hd.2.2).trans_lt hf.2
  rw [Nat.mul_right_comm] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

theorem cuts_complete (hd : firstCut M U t d) (hf : f ∈ Ioc D (2*D))
    (hn : d*f ≤ H) (hu : H < (N - d*f)*U) : nextCut N M D U t f := by
  have hx : M*(t+1) ≤ d*U + d := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add hd.2.1.le (mem_Ioc.mp hd.1).1.le
  have ht := Nat.mul_le_mul_right f hx
  rw [Nat.add_mul,Nat.mul_right_comm d] at ht
  rw [Nat.sub_mul] at hu
  exact ⟨hf,by omega⟩

end L4Edge
end
