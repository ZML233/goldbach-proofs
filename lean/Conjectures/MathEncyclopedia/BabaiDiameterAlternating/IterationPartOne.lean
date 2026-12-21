import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.FirstRange
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.OrderAndGeneration
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.SmallBalls
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Rotation
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Observations

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/Iteration.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

section

namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxRecDepth 24576 in
def tau : ℝ := 1 / 10^160

set_option maxRecDepth 24576 in
def radius (n W : ℕ) (C : ℝ) : ℕ := ⌊(W : ℝ) * exp (C * log n)⌋₊

set_option maxRecDepth 24576 in
def fixed (g : Perm V) : ℕ := (Finset.univ.filter fun x => g x = x).card

set_option maxRecDepth 24576 in
def Many (S : Finset (Perm V)) (R : ℕ) : Prop :=
  ∃ g ∈ ball S R, g ≠ 1 ∧ (Fintype.card V : ℝ) ^ (1 - tau) ≤ (fixed g : ℝ)

set_option maxRecDepth 24576 in
def Precise (p : Prob V) (k : ℕ) : Prop :=
  ∀ j ≤ k, Five.Close p j ((Fintype.card V : ℝ) ^ (-100 * (k : ℝ)))

set_option maxRecDepth 24576 in
def ExactAt (S : Finset (Perm V)) (W k : ℕ) : Prop :=
  ∃ p : Prob V, p.Supported S W ∧ Precise p k

structure Start (S : Finset (Perm V)) (U : ℕ) : Prop where
  frame : Frame S
  pos : 1 ≤ U
  volume : 4 * (mark (Fintype.card V) : ℝ) ≤ exponent S U
  law : Sixteen.Ready S U (mark (Fintype.card V))

set_option maxRecDepth 24576 in
def LastRange (C : ℝ) (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U : ℕ),
    n₀ ≤ Fintype.card X → Start S U → Covers S (radius (Fintype.card X) U C)

set_option maxRecDepth 24576 in
def ManyFinish (C : ℝ) (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U R : ℕ),
    n₀ ≤ Fintype.card X → Start S U → U ≤ R → Many S R →
    Covers S (radius (Fintype.card X) R C)

structure Sparse (S : Finset (Perm V)) (U W k b : ℕ) (ρ : ℝ) : Prop extends Start S U where
  budget : U * (Fintype.card V)^b ≤ W
  lower : mark (Fintype.card V) ≤ k
  upper : (k : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ)/10000)
  smallT : exponent S W ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ)/10000)
  precision : ExactAt S W k
  growth : ((ball S (30*W)).card : ℝ) ≤ ((ball S W).card : ℝ) ^ (1 + ρ)
  few : ¬ Many S (30 * W)

set_option maxRecDepth 24576 in
def SparseStep (b M n₀ : ℕ) (ρ : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U W k : ℕ),
    n₀ ≤ Fintype.card X → Sparse S U W k b ρ →
    ExactAt S (M * W) (k + k / 100000)

end
end PolyDiam

end

section

namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

set_option maxRecDepth 24576 in
lemma ExactAt.mono (h : ExactAt S U k) (hw : U ≤ W) : ExactAt S W k := by
  obtain ⟨q,hq,he⟩ := h
  exact ⟨q,fun g hg => ball_mono hw (hq g hg),he⟩

set_option maxRecDepth 24576 in
lemma precise_of_err (he : p.Err k δ) (hd : 0 ≤ δ)
    (hk : k ≤ Fintype.card V)
    (hb : δ * (Fintype.card V:ℝ)^k ≤ (Fintype.card V:ℝ)^(-100*(k:ℝ))) :
    Precise p k := by
  intro j hj
  apply Eleven.relative_mono hj hk
  intro x y
  let N := (Fintype.card (Tuple V k):ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hh := he.event x {y}
  simp only [Finset.mem_singleton,Finset.card_singleton,Nat.cast_one,one_div] at hh
  change |p.imageMass x y - N⁻¹| ≤ δ/2 at hh
  have eq : N * p.imageMass x y - 1 = (p.imageMass x y - N⁻¹)*N := by
    rw [sub_mul,inv_mul_cancel₀ hn.ne',mul_comm]
  rw [eq,abs_mul,abs_of_pos hn]
  exact (mul_le_mul (hh.trans (by linarith only [hd]))
    (show N ≤ (Fintype.card V:ℝ)^k by unfold N; exact_mod_cast Five.tuple_bound V k)
    hn.le hd).trans hb

set_option maxRecDepth 24576 in
lemma accurate_power (hn : 0 < (n:ℝ)) (hL : 1 ≤ log n) (hk : 1 ≤ k) :
    (2 * exp (-10 * (k:ℝ)))^⌈20 * log n⌉₊ * (n:ℝ)^k ≤ (n:ℝ)^(-100*(k:ℝ)) := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : 2 * exp (-10 * (k:ℝ)) ≤ exp (-9*k) := by
    rw [show -9*(k:ℝ) = k + -10*k by ring,exp_add]
    exact mul_le_mul_of_nonneg_right ((by linarith only [hkr] : (2:ℝ) ≤ k+1).trans
      (add_one_le_exp k)) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _)
    (by positivity : 0 ≤ (n:ℝ)^k)).trans ?_
  rw [← exp_nat_mul, ← Real.rpow_natCast, rpow_def_of_pos hn, rpow_def_of_pos hn,
    ← exp_add, exp_le_exp]
  have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (20*log n)) (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [hc, mul_nonneg (show 0 ≤ log n by linarith only [hL]) (Nat.cast_nonneg (α:=ℝ) k)]

set_option maxRecDepth 24576 in
theorem amplify (h : Frame S) (ha : Sixteen.Ready S U k)
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    ExactAt S (⌈20*log (Fintype.card V)⌉₊ * U) k := by
  let n := Fintype.card V
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans hkn)
  have hL : 1 ≤ log n := by linarith only [show 100000000 ≤ log n from h.large]
  let l := ⌈20 * log n⌉₊
  have hl : 1 ≤ l := Nat.ceil_pos.mpr (by linarith only [hL])
  obtain ⟨q,hq,_,ha⟩ := ha
  have hh := Prob.copies ((Prob.accurate_iff q k).mp ha) (by positivity) hq (l-1)
  rw [Nat.sub_add_cancel hl] at hh
  obtain ⟨r,he,hr⟩ := hh
  exact ⟨r,hr,precise_of_err he (by positivity) hkn (accurate_power hn hL hk)⟩

set_option maxRecDepth 24576 in
theorem amplify_start (h : Start S U) :
    ExactAt S (⌈20*log (Fintype.card V)⌉₊ * U) (mark (Fintype.card V)) := by
  have h' := h.frame
  obtain ⟨ha,hb,hm,_⟩ := mark_bounds h'
  have hk : 1 ≤ mark (Fintype.card V) := by
    have hh := ha.trans (Nat.cast_le.mpr hb)
    exact_mod_cast (show (1:ℝ) ≤ mark (Fintype.card V) by linarith only [h'.large,hh])
  exact amplify h' h.law hk hm

end
end PolyDiam

end

section

namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree Seventeen
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

set_option maxRecDepth 24576 in
def stop (n : ℕ) := (n:ℝ)^((1:ℝ)/20000)
set_option maxRecDepth 24576 in
def gate (n : ℕ) := (n:ℝ)^((1:ℝ)/10000)

set_option maxRecDepth 24576 in
lemma gate_eq (hn : 0 < n) : gate n = stop n * stop n := by
  rw [gate,stop,← rpow_add (Nat.cast_pos.mpr hn)]
  norm_num

set_option maxRecDepth 24576 in
lemma stop_large (hL : 100000000 ≤ log n) (hn : 0 < n) : 1000 ≤ stop n := by
  rw [stop,rpow_def_of_pos (Nat.cast_pos.mpr hn)]
  exact le_trans (by linarith only [hL]) (add_one_le_exp _)

set_option maxRecDepth 24576 in
lemma room_gate (hn : 9 ≤ n) (hL : 100000000 ≤ log n) : 2 * gate n ≤ n := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [gate,rpow_def_of_pos hp]
  apply (log_le_log_iff (by positivity) hp).mp
  rw [log_mul (by norm_num) (by positivity),log_exp]
  linarith only [hL,log_two_lt_d9]

set_option maxRecDepth 24576 in
lemma mark_large (h : Frame S) : 100000000 ≤ mark (Fintype.card V) := by
  obtain ⟨ha,hb,_⟩ := mark_bounds h
  exact_mod_cast (h.large.trans (ha.trans (Nat.cast_le.mpr hb)))

set_option maxRecDepth 24576 in
lemma ExactAt.routes (he : ExactAt S W k) (hk : 1 ≤ k) (hn : 1 < Fintype.card V)
    {j : ℕ} (hj : j ≤ k) : Routes S j W := by
  obtain ⟨p,hp,hc⟩ := he
  have he' : (Fintype.card V:ℝ)^(-100 * (k:ℝ)) < 1 := by
    have hn' : 1 < (Fintype.card V:ℝ) := by exact_mod_cast hn
    exact rpow_lt_one_of_one_lt_of_neg hn' (mul_neg_of_neg_of_pos (by norm_num)
      (Nat.cast_pos.mpr hk))
  intro x y
  by_contra! h
  have hz : p.imageMass x y = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    split
    · rename_i hg
      exact by_contra fun hne => h g (hp g hne) hg
    · rfl
  have hh := (hc j hj x y).trans_lt he'
  rw [hz,mul_zero,zero_sub,abs_neg,abs_one] at hh
  exact lt_irrefl _ hh

set_option maxRecDepth 24576 in
theorem ExactAt.volume (he : ExactAt S W k) (h : Frame S) (hk : 1 ≤ k)
    {j : ℕ} (hj : j ≤ k) (hcap : 2*j ≤ Fintype.card V) :
    (1-1/100000000)*(j:ℝ) ≤ exponent S W := by
  let n := Fintype.card V
  have hn : 9 ≤ n := h.nine_le
  have hl : 100000000 ≤ log n := h.large
  have hx := he.routes hk (by omega) hj
  have h₀ : 0 < (n-j)^j := Nat.pow_pos (by omega)
  have h₁ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ : 0 < ((n-j:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (n:ℝ) ≤ 2*((n-j:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-j) by omega)
  have hlog := log_le_log h₁ hsub
  rw [log_mul (by norm_num) h₂.ne'] at hlog
  apply (le_div_iff₀ h.pos).mpr
  refine le_trans ?_ (log_le_log (Nat.cast_pos.mpr h₀) (Nat.cast_le.mpr (hx.card_lower (by omega))))
  rw [Nat.cast_pow,log_pow,mul_right_comm]
  have hh : (1-1/100000000)*log n ≤ log (n-j:ℕ) := by linarith only [hl,hlog,log_two_lt_d9]
  rw [mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)

set_option maxRecDepth 24576 in
theorem ExactAt.small (he : ExactAt S W k) (h : Frame S) (hk : 1 ≤ k)
    (ht : exponent S W < stop (Fintype.card V)) :
    (k:ℝ) ≤ gate (Fintype.card V) := by
  let n := Fintype.card V
  have hn : 9 ≤ n := h.nine_le
  have hl : 100000000 ≤ log n := h.large
  have hp : 0 < n := by omega
  have hstop := stop_large hl hp
  let j := ⌈2*stop n⌉₊
  have hj : (j:ℝ) ≤ gate n := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 2*stop n by linarith only [hstop])
    rw [gate_eq hp]
    change (⌈2*stop n⌉₊:ℝ) ≤ _
    nlinarith only [hstop,hh]
  by_contra! hbig
  have hjk : j ≤ k := by exact_mod_cast (hj.trans hbig.le)
  have hcap : 2*j ≤ n := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2)).trans (room_gate hn hl)
  have hh := (he.volume h hk hjk hcap).trans_lt ht
  have hh' : 2*stop n ≤ (j:ℝ) := Nat.le_ceil _
  change (1-1/100000000)*(j:ℝ) < stop n at hh
  linarith only [hh,hh',hstop]

set_option maxRecDepth 24576 in
def exitCost : ℝ := Last.cost (Last.coefficient HexPrefix.growth) * log (1/((1:ℝ)/20000))

set_option maxRecDepth 24576 in
theorem finish_mark (h : Start S U) (hw : U ≤ W) (ht : stop (Fintype.card V) ≤ exponent S W) :
    Covers S (radius (Fintype.card V) W exitCost) := by
  have hf := h.frame
  have hl := hf.logs
  have hd : 1/log (log (Fintype.card V)) ≤ 1/20000 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hl])
  have hm := (mark_bounds hf).2.2.1
  have hh := HexPrefix.proposition_five hf (h.pos.trans hw)
    (h.law.mono hw le_rfl hm) hd (by norm_num) ht
  unfold radius exitCost
  rwa [mul_right_comm]

end
end PolyDiam

end

section

namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

set_option maxRecDepth 24576 in
lemma radius_cost {A B C : ℝ} (h : Frame S) (hw : 1 ≤ W) (hr : 1 ≤ R)
    (hl : log R ≤ log W + A*log (Fintype.card V)) (hc : A+B ≤ C) :
    radius (Fintype.card V) R B ≤ radius (Fintype.card V) W C := by
  apply Nat.floor_mono
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hq : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hp.ne' (exp_pos _).ne',log_mul hq.ne' (exp_pos _).ne',log_exp,log_exp]
  linarith only [hl,mul_le_mul_of_nonneg_right hc h.pos.le]

set_option maxRecDepth 24576 in
def score (S : Finset (Perm V)) (W k : ℕ) := log (exponent S W) + log k

structure Phase (S : Finset (Perm V)) (R W k : ℕ) : Prop where
  reach : R ≤ W
  lower : mark (Fintype.card V) ≤ k
  upper : k ≤ Fintype.card V
  law : ExactAt S W k

variable {C D d : ℝ}

set_option maxRecDepth 24576 in
lemma Start.mass (h : Start S U) (hu : U ≤ W) : 1 ≤ exponent S W := by
  have hm : (100000000:ℝ) ≤ mark (Fintype.card V) := by exact_mod_cast mark_large h.frame
  exact (le_trans (by linarith only [hm]) h.volume).trans (exp_mono S h.frame.large hu)

set_option maxRecDepth 24576 in
lemma Phase.k_large (hw : Phase S R W k) (h : Frame S) : 100000000 ≤ k :=
  (mark_large h).trans hw.lower

set_option maxRecDepth 24576 in
lemma Phase.bounds (hw : Phase S R W k) (h : Start S U) (hu : U ≤ R) :
    0 ≤ score S W k ∧ score S W k ≤ 2*log (Fintype.card V) := by
  have ht := h.mass (hu.trans hw.reach)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (le_trans (by decide : 1 ≤ 100000000) (hw.k_large h.frame))
  unfold score
  rw [two_mul]
  exact ⟨add_nonneg (log_nonneg ht) (log_nonneg hk), add_le_add (log_le_log (zero_lt_one.trans_le ht) (exp_upper S W h.frame.nine_le))
      (log_le_log (zero_lt_one.trans_le hk) (Nat.cast_le.mpr hw.upper))⟩

set_option maxRecDepth 24576 in
def Advance (S : Finset (Perm V)) (R W k : ℕ) (d C : ℝ) : Prop :=
  ∃ W' k', Phase S R W' k' ∧ score S W k + d ≤ score S W' k' ∧
    log W' ≤ log W + C*(score S W' k' - score S W k)

set_option maxRecDepth 24576 in
theorem iteration (h : Start S U) (hu : U ≤ R) (he : ExactAt S R (mark (Fintype.card V)))
    (hd : 0 < d) (hc : 0 ≤ C)
    (step : ∀ W k : ℕ, Phase S R W k → exponent S W < stop (Fintype.card V) →
      Covers S (radius (Fintype.card V) W D) ∨ Advance S R W k d C) :
    Covers S (radius (Fintype.card V) R (2*C+max D exitCost)) := by
  let n := Fintype.card V
  let L := log n
  have hr := h.pos.trans hu
  have h₀ : Phase S R R (mark n) := ⟨le_rfl,le_rfl,(mark_bounds h.frame).2.2.1,he⟩
  by_contra hn
  have loop (m : ℕ) : ∃ W k : ℕ, Phase S R W k ∧ m*d ≤ score S W k ∧
      log W ≤ log R + C*score S W k := by
    induction m with
    | zero =>
      have hp := (h₀.bounds h hu).1
      exact ⟨R,mark n,h₀,by simpa using hp,le_add_of_nonneg_right (mul_nonneg hc hp)⟩
    | succ m ih =>
      obtain ⟨W,k,hw,hm,hl⟩ := ih
      have hh : log W ≤ log R + 2*C*L := hl.trans (by
        rw [show 2*C*L = C*(2*L) by ring]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hw.bounds h hu).2 hc) _)
      have hno {B : ℝ} (hb : B ≤ max D exitCost) (hp : Covers S (radius n W B)) : False :=
        hn (hp.mono (radius_cost h.frame hr (hr.trans hw.reach) hh (add_le_add_right hb _)))
      rcases le_or_gt (stop n) (exponent S W) with ht|ht
      · exact (hno (le_max_right _ _) (finish_mark h (hu.trans hw.reach) ht)).elim
      rcases step W k hw ht with hcov|⟨W',k',hw',hs,hc'⟩
      · exact (hno (le_max_left _ _) hcov).elim
      refine ⟨W',k',hw',?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact (add_le_add_left hm d).trans hs
      · linarith only [hl,hc']
  obtain ⟨m,hm⟩ := exists_nat_gt (2*L/d)
  obtain ⟨W,k,hw,hm',_⟩ := loop m
  exact ((div_lt_iff₀ hd).mp hm).not_ge (hm'.trans (hw.bounds h hu).2)

end
end PolyDiam

end

section

namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {m j : ℕ} {d a C ρ : ℝ}

set_option maxRecDepth 24576 in
lemma volume_gain (h : Frame S) (hg : ((ball S W).card:ℝ) ^ (1+ρ) ≤ (ball S R).card) :
    (1+ρ)*exponent S W ≤ exponent S R := by
  have hp : 0 < ((ball S W).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,one_mem S W⟩)
  rw [rpow_def_of_pos hp] at hg
  have hl := log_le_log (exp_pos _) hg
  rw [log_exp] at hl
  unfold exponent
  rw [← mul_div_assoc,mul_comm (1+ρ)]
  exact div_le_div_of_nonneg_right hl h.pos.le

set_option maxRecDepth 24576 in
lemma advance_cost (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hm : 1 ≤ m) (hc : 0 ≤ C) (he : log m ≤ C*a) (ha : d ≤ a)
    (hj : k ≤ j) (hjn : j ≤ Fintype.card V) (hp : ExactAt S (m*W) j)
    (hs : score S W k+a ≤ score S (m*W) j) :
    Advance S R W k d C := by
  refine ⟨m*W,j,⟨hw.reach.trans (Nat.le_mul_of_pos_left _ hm),hw.lower.trans hj,hjn,hp⟩,
    (add_le_add_right ha _).trans hs,?_⟩
  have hW : 0 < (W:ℝ) := Nat.cast_pos.mpr ((h.pos.trans hu).trans hw.reach)
  have hd : a ≤ score S (m*W) j - score S W k := by linarith only [hs]
  rw [Nat.cast_mul,log_mul (by positivity) hW.ne',add_comm]
  exact add_le_add_right (he.trans (mul_le_mul_of_nonneg_left hd hc)) _

set_option maxRecDepth 24576 in
lemma advance_mass (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hm : 1 ≤ m) (hc : 0 ≤ C) (he : log m ≤ C*a) (ha : d ≤ a)
    (hg : exp a * exponent S W ≤ exponent S (m*W)) :
    Advance S R W k d C := by
  have ht := zero_lt_one.trans_le (h.mass (hu.trans hw.reach))
  have hl := log_le_log (mul_pos (exp_pos a) ht) hg
  rw [log_mul (exp_pos _).ne' ht.ne',log_exp] at hl
  apply advance_cost h hu hw hm hc he ha le_rfl hw.upper (hw.law.mono (Nat.le_mul_of_pos_left _ hm))
  unfold score
  linarith only [hl]

set_option maxRecDepth 24576 in
lemma advance_law (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hm : 1 ≤ m) (hc : 0 ≤ C) (he : log m ≤ C*a) (ha : d ≤ a)
    (hj : k ≤ j) (hjn : j ≤ Fintype.card V) (hp : ExactAt S (m*W) j)
    (hbound : exp a * k ≤ (j:ℝ)) : Advance S R W k d C := by
  have hk := hw.k_large h.frame
  have hkr : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := log_le_log (mul_pos (exp_pos a) hkr) hbound
  rw [log_mul (exp_pos _).ne' hkr.ne',log_exp] at hl
  have ht := zero_lt_one.trans_le (h.mass (hu.trans hw.reach))
  have hg := log_le_log ht (exp_mono S h.frame.large (Nat.le_mul_of_pos_left W hm))
  apply advance_cost h hu hw hm hc he ha hj hjn hp
  unfold score
  linarith only [hg,hl]

set_option maxRecDepth 24576 in
theorem rad_small (h : Frame S) (hw : 1 ≤ W) (hs : Small S W) :
    Covers S (radius (Fintype.card V) W 400) := by
  obtain ⟨g,hg,he,hf⟩ := hs
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.nine_le)
  apply Covers.mono (proposition_three h.symm h.nine h.degree W hw g hg he hf)
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_pow]
  have heq := Real.exp_nat_mul (log (Fintype.card V)) 400
  rw [exp_log hp] at heq
  norm_num at heq
  rw [heq]

end
end PolyDiam

end

section

namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {b M : ℕ} {ρ : ℝ} {D : ℝ}

set_option maxRecDepth 24576 in
def fee (ρ : ℝ) := min (log (1+ρ)) (log (1+1/200000))
set_option maxRecDepth 24576 in
def price (ρ : ℝ) (M : ℕ) := (log 30 + log M)/fee ρ + 200

set_option maxRecDepth 24576 in
lemma fee_pos (hp : 0 < ρ) : 0 < fee ρ :=
  lt_min (log_pos (by linarith)) (log_pos (by norm_num))

set_option maxRecDepth 24576 in
lemma price_bound (hp : 0 < ρ) (hm : 1 ≤ M) :
    200 ≤ price ρ M ∧ log 30 ≤ price ρ M * fee ρ ∧ log M ≤ price ρ M * fee ρ := by
  have h := fee_pos hp
  have h₁ : 0 ≤ log 30 := log_nonneg (by norm_num)
  have h₂ := log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast hm)
  unfold price
  rw [add_mul,div_mul_cancel₀ _ h.ne']
  exact ⟨le_add_of_nonneg_left (by positivity),by linarith,by linarith⟩

set_option maxRecDepth 24576 in
lemma price_nn (hp : 0 < ρ) (hm : 1 ≤ M) : 0 ≤ price ρ M :=
  le_trans (by norm_num) (price_bound hp hm).1

set_option maxRecDepth 24576 in
lemma fast (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hp : 0 < ρ) (hm : 1 ≤ M)
    (hg : ((ball S W).card:ℝ) ^ (1+ρ) ≤ (ball S (30*W)).card) :
    Advance S R W k (fee ρ) (price ρ M) := by
  have hc := (price_bound hp hm).2.1
  have hc' : log (↑(30:ℕ):ℝ) ≤ price ρ M * fee ρ := by simpa using hc
  apply advance_mass h hu hw (by decide) (price_nn hp hm) hc' le_rfl
  refine le_trans ?_ (volume_gain h.frame hg)
  have hf : exp (fee ρ) ≤ 1+ρ := (exp_le_exp.mpr (min_le_left _ _)).trans_eq
    (exp_log (by positivity))
  exact mul_le_mul_of_nonneg_right hf (zero_le_one.trans (h.mass (hu.trans hw.reach)))

set_option maxRecDepth 24576 in
lemma slow_small (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (ht : exponent S W < stop (Fintype.card V)) :
    (k:ℝ) ≤ gate (Fintype.card V) ∧ exponent S W ≤ gate (Fintype.card V) := by
  have hh : 0 < Fintype.card V := le_trans (by decide) h.frame.nine_le
  have hk := hw.k_large h.frame
  refine ⟨hw.law.small h.frame (by omega) ht,?_⟩
  rw [gate_eq hh]
  have hp := (h.mass (hu.trans hw.reach)).trans ht.le
  exact ht.le.trans (le_mul_of_one_le_left (zero_le_one.trans hp) hp)

set_option maxRecDepth 24576 in
lemma factor_thirty (h : Frame S) (hw : 1 ≤ W) :
    radius (Fintype.card V) (30*W) D ≤ radius (Fintype.card V) W (1+D) := by
  apply radius_cost h hw (by omega) _ le_rfl
  have hn := h.degree
  have hp : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) hp.ne',one_mul,add_comm]
  exact add_le_add_right (log_le_log (by norm_num) (by exact_mod_cast
    (by omega : 30 ≤ Fintype.card V))) _

set_option maxRecDepth 24576 in
theorem prepare_phase (h : Start S U) (hu : U ≤ R) (b : ℕ) :
    let n := Fintype.card V
    let Y := R * n^(b+2)
    R ≤ Y ∧ log Y ≤ log R + ((b:ℝ)+2)*log n ∧ ExactAt S Y (mark n) := by
  intro n Y
  have hn : 10^16 ≤ n := h.frame.degree
  have hn' : 1 ≤ n := by omega
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (h.pos.trans hu)
  refine ⟨Nat.le_mul_of_pos_right _ (one_le_pow₀ hn'),?_,(amplify_start h).mono ?_⟩
  · unfold Y
    rw [Nat.cast_mul,Nat.cast_pow,log_mul hr.ne' (by positivity),log_pow]
    push_cast
    exact le_rfl
  · have hc : ⌈20*log n⌉₊ ≤ n^(b+2) := by
      refine le_trans (b := n^2) (Nat.ceil_le.mpr ?_) (Nat.pow_le_pow_right hn' (by omega))
      rw [Nat.cast_pow]
      have hm : (20:ℝ) ≤ n := by exact_mod_cast (by omega : 20 ≤ n)
      nlinarith only [log_le_sub_one_of_pos hp, mul_le_mul_of_nonneg_right hm hp.le]
    rw [mul_comm]
    exact Nat.mul_le_mul hu hc

end
end PolyDiam

end

section

namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {b M n₀ n₁ : ℕ} {ρ D : ℝ}

set_option maxRecDepth 24576 in
theorem slow_law (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hp : 0 < ρ) (hm : 1 ≤ M) (hk : (k:ℝ) ≤ gate (Fintype.card V))
    (he : ExactAt S (M*W) (k+k/100000)) :
    Advance S R W k (fee ρ) (price ρ M) := by
  have hcap := (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)).trans
    (room_gate h.frame.nine_le h.frame.large)
  have h₁ : 2*k ≤ Fintype.card V := by exact_mod_cast hcap
  have h₂ := hw.k_large h.frame
  refine advance_law h hu hw hm (price_nn hp hm) (price_bound hp hm).2.2 le_rfl
    (by omega) (by omega) he ?_
  have hf : exp (fee ρ) ≤ 1+1/200000 := (exp_le_exp.mpr (min_le_right _ _)).trans_eq
    (exp_log (by norm_num))
  have hj : 200001 * (k:ℝ) ≤ 200000*((k+k/100000:ℕ):ℝ) := by
    exact_mod_cast (show 200001*k ≤ 200000*(k+k/100000) by omega)
  exact (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans (by linarith only [hj])

set_option maxRecDepth 24576 in
theorem last_range (hp : 0 < ρ) (hm : 1 ≤ M) (hs : SparseStep b M n₀ ρ)
    (hf : ManyFinish D n₁) :
    LastRange ((b:ℝ)+2+(2*price ρ M+max (1+D) exitCost)) (max n₀ n₁) := by
  intro X _ _ S U hn h
  let n := Fintype.card X
  obtain ⟨hu,hlog,he⟩ := prepare_phase h le_rfl b
  have hr := h.pos.trans hu
  apply Covers.mono _ (radius_cost h.frame h.pos hr hlog le_rfl)
  apply iteration h hu he (fee_pos hp) (price_nn hp hm)
  intro W k hw ht
  have hW := hr.trans hw.reach
  have hW' := hu.trans hw.reach
  by_cases hg : ((ball S (30*W)).card : ℝ) ≤ ((ball S W).card : ℝ)^(1+ρ)
  · by_cases many : Many S (30*W)
    · exact Or.inl ((hf S U (30*W) (max_le_iff.mp hn).2 h (by omega) many).mono
        (factor_thirty h.frame hW))
    obtain ⟨hk,ht'⟩ := slow_small h hu hw ht
    have hb : U*n^b ≤ W := by
      have h₁ : 1 ≤ n := le_trans (by decide) h.frame.nine_le
      exact (Nat.mul_le_mul_left U (Nat.pow_le_pow_right h₁ (by omega : b ≤ b+2))).trans hw.reach
    exact Or.inr (slow_law h hu hw hp hm hk (hs S U W k (max_le_iff.mp hn).1
      ⟨h,hb,hw.lower,hk,ht',hw.law,hg,many⟩))
  exact Or.inr (fast h hu hw hp hm (le_of_not_ge hg))

end
end PolyDiam

end

section

namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {A H B C D : ℝ} {n₀ : ℕ}

set_option maxRecDepth 24576 in
def Recur (V : Type) [Fintype V] [DecidableEq V] (H C : ℝ) : Prop :=
  ∀ (Y : Finset V) (P : Finset (Perm ↥Y)), 9 ≤ Y.card → Y.card < Fintype.card V →
    (∀ g ∈ P, g⁻¹ ∈ P) → Nine P → H*log Y.card ≤ exponent P 1 →
    Covers P ⌊exp (C*log Y.card)⌋₊

set_option maxRecDepth 24576 in
theorem child (h : Frame S) (hw : 1 ≤ W) (hC : 0 ≤ C)
    (hc : Child S W H (19*log (log (Fintype.card V)))) (ih : Recur V H C) :
    let n := Fintype.card V
    ∃ U : ℕ, W ≤ U ∧ 4*(mark n:ℝ) ≤ exponent S U ∧
      log U ≤ log W + (1 + (999/1000)*C)*log n := by
  intro n
  obtain ⟨Y,P,hY,hsm,hlo,hcap,hs,hn,he,hcount⟩ := hc
  let N := Y.card
  let R := ⌊exp (C*log N)⌋₊
  have hcov : Covers P R := ih Y P hY hsm hs hn he
  have ha : 100000 ≤ log (log n) := h.logs
  change 19*log (log n) ≤ log N at hlo
  have hN : 1 < log N := by linarith only [hlo,ha]
  have hR : 1 ≤ R := by
    apply Nat.le_floor
    rw [Nat.cast_one,one_le_exp_iff]
    exact mul_nonneg hC (zero_lt_one.trans hN).le
  have hRp : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hj := jump n N _ h.large hY hlo (hcount R hcov)
  refine ⟨2*W*R,(by omega : W ≤ 2*W).trans (Nat.le_mul_of_pos_right _ hR),hj.1,?_⟩
  have hh : log R ≤ C*log N := (log_le_iff_le_exp hRp).mpr (Nat.floor_le (exp_pos _).le)
  have hw' : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) hRp.ne',
    log_mul (by norm_num) hw'.ne']
  have h₂ : log 2 ≤ log n := by
    linarith only [show 100000000 ≤ log n from h.large,log_two_lt_d9]
  change log N ≤ 999/1000*log n at hcap
  linarith only [hh,h₂,mul_le_mul_of_nonneg_left hcap hC]

set_option maxRecDepth 24576 in
theorem induction_step (hb : 0 ≤ B)
    (init : Initial H A) (first : First H B) (last : LastRange D n₀)
    (hC : 0 ≤ C) (hcost : A+B+10^27+max 400 D ≤ C/1000)
    (h : Frame S) (hn : n₀ ≤ Fintype.card V)
    (ih : Recur V H C) (hr : 1 ≤ R) (ht : H*log (Fintype.card V) ≤ exponent S R) :
    Covers S (radius (Fintype.card V) R C) := by
  let n := Fintype.card V
  have hl : 0 < log n := h.pos
  have hd : 400 ≤ max 400 D := le_max_left _ _
  obtain ⟨W,hw,h₁,hs⟩ := init S h R hr ht
  have hW := hr.trans hw
  rcases hs with hs|hs
  · exact (rad_small h hW hs).mono (radius_cost h hr hW h₁ (by linarith only [hcost,hd,hC,hb]))
  obtain ⟨U,hU,h₂,hstop⟩ := first S h W hW (ht.trans (exp_mono S h.large hw)) hs
  have hu := hW.trans hU
  have h₃ : log U ≤ log R + (A+B)*log n := by linarith only [h₁,h₂]
  rcases hstop with hstop|hstop
  · exact (rad_small h hu hstop).mono (radius_cost h hr hu h₃ (by linarith only [hcost,hd,hC]))
  have ht' : ∃ Y : ℕ, U ≤ Y ∧ 4*(mark n:ℝ) ≤ exponent S Y ∧
      log Y ≤ log U + (1+999/1000*C)*log n := by
    rcases hstop with hstop|hstop
    · exact ⟨U,le_rfl,hstop,le_add_of_nonneg_right (by positivity)⟩
    exact child h hu hC hstop ih
  obtain ⟨Y,hy,hT,h₄⟩ := ht'
  have hY := hu.trans hy
  have hbase := (start_degree n h.large h.logs).2.1
  obtain ⟨Z,hz,h₅,he⟩ := up_to_mark h hY hT (hs.mono (hU.trans hy) le_rfl hbase)
  have hZ := hY.trans hz
  have hc : log Z ≤ log R + (A+B+1+999/1000*C+10^26)*log n := by
    linarith only [h₃,h₄,h₅]
  rcases he with small|mix
  · exact (rad_small h hZ small).mono (radius_cost h hr hZ hc (by linarith only [hcost,hd]))
  exact (last S Z hn ⟨h,hZ,hT.trans (exp_mono S h.large hz),mix⟩).mono
    (radius_cost h hr hZ hc (by linarith only [hcost,le_max_right (400:ℝ) D]))

end
end PolyDiam

end

section

namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {H C D : ℝ} {n₀ : ℕ}

set_option maxRecDepth 24576 in
def Volume (H C : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    Hexagon.Ready S → ∀ R : ℕ, 1 ≤ R → H*log n ≤ exponent S R →
      Covers S (radius n R C)

set_option maxRecDepth 24576 in
theorem all_degrees (last : LastRange D n₀)
    (hH : exp (exp 100000) ≤ H) (hH' : 10^66+(n₀:ℝ) < H)
    (hC : 0 ≤ C)
    (hcost : Hexagon.Start.cost Hexagon.Start.constant+10^28+10^27+max 400 D ≤ C/1000) :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
      Fintype.card V = n → (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ n → ∀ R : ℕ, 1 ≤ R →
        H*log n ≤ exponent S R → Covers S (radius n R C) := by
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro V _ _ S he hs h9 hn R hr ht
  subst n
  have hu := exp_upper S R hn
  obtain ⟨hL,ha',hb,_,_⟩ := start_size _ H _ hn hH ht hu
  have hge : H ≤ (Fintype.card V:ℝ) :=
    (le_mul_of_one_le_right (by linarith only [hb]) (by linarith only [hL])).trans (ht.trans hu)
  have hbig : 10^16 ≤ Fintype.card V := by
    exact_mod_cast (show (10:ℝ)^16 ≤ Fintype.card V by linarith only [hb,hge])
  have h₀ : n₀ ≤ Fintype.card V :=
    Nat.cast_le (α:=ℝ) |>.mp (by linarith only [hH',hge])
  have hA : (10:ℝ)^66 < H := by linarith only [hH',Nat.cast_nonneg (α:=ℝ) n₀]
  have init : Initial H (Hexagon.Start.cost Hexagon.Start.constant) := Hexagon.Start.initial Hexagon.lemma_two hA Hexagon.Start.constant_ge
  refine induction_step (by norm_num) init (first_range hb) last hC hcost
    ⟨hs,h9,hbig,hL,ha'⟩ h₀ ?_ hr ht
  intro Y P hy hlt hP hy' ht'
  have hh := ih Y.card hlt P (Fintype.card_coe Y) hP hy' hy 1 le_rfl ht'
  simpa only [radius,Nat.cast_one,one_mul] using hh

set_option maxRecDepth 24576 in
theorem volume (last : LastRange D n₀) :
    ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧ Volume H C := by
  let H := max (exp (exp 100000)) (10^66 + (n₀:ℝ) + 1)
  let K := Hexagon.Start.cost Hexagon.Start.constant+10^28+10^27+max 400 D
  have hA := Hexagon.Start.cost_ge Hexagon.Start.constant_ge
  have hK : 0 ≤ K := by unfold K; linarith only [hA,le_max_left (400:ℝ) D]
  have hH : exp (exp 100000) ≤ H := le_max_left _ _
  have hH' : 10^66+(n₀:ℝ) < H := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hC : 0 ≤ 1000*K := by positivity
  refine ⟨H,1000*K,(exp_pos _).trans_le hH,hC,?_⟩
  intro X _ _ S n h R hr ht
  exact all_degrees last hH hH' hC (by unfold K; linarith) n S rfl h.symm h.nine
    (le_trans (by decide) h.degree) R hr ht

end
end PolyDiam

end

section

namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree Seventeen
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

open scoped Pointwise

variable {b N : ℕ} {C A : ℝ}

set_option maxRecDepth 24576 in
theorem finite_cost (hn : 3 ≤ n) (h : n ≤ N) (hc : 2 * (N.factorial:ℝ) ≤ C) :
    n.factorial ≤ ⌊(n:ℝ)^C⌋₊ := by
  have hl := (positive_logs hn).1
  have hp : 0 ≤ C := by linarith only [hc,Nat.cast_nonneg (α:=ℝ) N.factorial]
  have h₃ : (n.factorial:ℝ) ≤ N.factorial := Nat.cast_le.mpr (Nat.factorial_le h)
  apply Nat.le_floor
  rw [rpow_def_of_pos (show (0:ℝ) < n from Nat.cast_pos.mpr (by omega))]
  linarith only [hc,h₃,hp,le_mul_of_one_le_left hp hl.le,add_one_le_exp (log n*C)]

set_option maxRecDepth 24576 in
theorem power_cost (hn : 1 ≤ n) (hc : (b:ℝ) ≤ C) : n^b ≤ ⌊(n:ℝ)^C⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_pow,← Real.rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hc

set_option maxRecDepth 24576 in
theorem mixed_cost (hn : 1 ≤ n) (hc : (b:ℝ)+A ≤ C) :
    radius n (n^b) A ≤ ⌊(n:ℝ)^C⌋₊ := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply Nat.floor_mono
  rw [Nat.cast_pow, ← Real.rpow_natCast, mul_comm A, ← rpow_def_of_pos hp, ← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hc

set_option maxRecDepth 24576 in
theorem one_scale {H A C : ℝ} {b j d : ℕ}
    (hshort : ∀ {X : Type} [Fintype X] [DecidableEq X] {T : Finset (Perm X)},
      Hexagon.Ready T → ∀ {R : ℕ}, 1 ≤ R → Hexagon.Small T R →
        Diameter.Covers T (R*(Fintype.card X)^400))
    (hp : 0 < H) (hv : Volume H A) (ho : LargeOrder (2*H+2) j d)
    (hb : BoundedOrder H b d)
    (c₁ : ((b*40:ℕ):ℝ) ≤ C) (c₂ : (b:ℝ)+A ≤ C)
    (c₃ : ((b+j+400:ℕ):ℝ) ≤ C) (c₄ : ((b+j:ℕ):ℝ)+A ≤ C)
    {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    (h : Hexagon.Ready S) (hd : d ≤ Fintype.card V)
    (hx : 2*H+3 ≤ log (Fintype.card V)) :
    Covers S ⌊(Fintype.card V:ℝ)^C⌋₊ := by
  let n := Fintype.card V
  have hn : 1 ≤ n := (by decide : 1 ≤ 10^16).trans h.degree
  have hr : 1 ≤ n^b := one_le_pow₀ hn
  by_cases cover : Covers S ((n^b)^40)
  · rw [← pow_mul] at cover
    exact cover.mono (power_cost hn c₁)
  by_cases bound : ∀ g ∈ ball S (n^b), orderOf g ≤ n^2
  · have hm : H * log n ≤ exponent S (n^b) := by
      apply (le_div_iff₀ (show 0 < log n by linarith only [show 100000000 ≤ log n from h.large])).mpr
      rw [mul_assoc,← sq]
      exact hb S hd h cover bound
    exact (hv S h _ hr hm).mono (mixed_cost hn c₂)
  push Not at bound
  obtain ⟨g,hg,hl⟩ := bound
  have result : Small S (n^b*n^j) ∨ Routes S ⌈(2*H+2)*log n⌉₊ (n^b*n^j) :=
    ho S hd h _ hr g hg hl
  rw [← pow_add] at result
  have hR : 1 ≤ n^(b+j) := one_le_pow₀ hn
  rcases result with small|routes
  · have hh : Covers S (n^(b+j)*n^400) := hshort h hR small
    rw [← pow_add] at hh
    exact hh.mono (power_cost hn c₃)
  · have hm := routes_give_volume rfl h hp hx routes
    exact (hv S h _ hR hm).mono (mixed_cost hn c₄)

set_option maxRecDepth 24576 in
def AltBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
    ∀ S : Finset (Perm V), Subgroup.closure (S : Set (Perm V)) = alternatingGroup V →
      Covers (S ∪ S⁻¹) ⌊(Fintype.card V:ℝ)^C⌋₊

set_option maxRecDepth 24576 in
theorem diameter_of_inputs {H A : ℝ} {b j d₂ d₃ : ℕ}
    (hshort : ∀ {X : Type} [Fintype X] [DecidableEq X] {T : Finset (Perm X)},
      Hexagon.Ready T → ∀ {R : ℕ}, 1 ≤ R → Hexagon.Small T R →
        Diameter.Covers T (R*(Fintype.card X)^400))
    (hp : 0 < H) (hv : Volume H A) (ho : LargeOrder (2*H+2) j d₂)
    (hb : BoundedOrder H b d₃) : AltBound := by
  let d := max d₂ d₃
  let N := max (max d (10^16)) ⌈exp (max 100000000 (2*H+3))⌉₊
  let C := max (2*(N.factorial:ℝ))
    (max ((b*40:ℕ):ℝ) (max ((b:ℝ)+A) (max ((b+j+400:ℕ):ℝ) (((b+j:ℕ):ℝ)+A))))
  have hC : 2*(N.factorial:ℝ) ≤ C := le_max_left _ _
  have hC' : 0 < C :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos N))) hC
  refine ⟨C,hC',?_⟩
  intro V _ _ hn S hS
  by_cases hn' : N ≤ Fintype.card V
  · obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn'
    obtain ⟨hd,hbig⟩ := max_le_iff.mp h₁
    have hr := (le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < Fintype.card V) :
      (0:ℝ) < Fintype.card V)).mpr (Nat.ceil_le.mp h₂)
    obtain ⟨hL,hx⟩ := max_le_iff.mp hr
    obtain ⟨T,hT,hs,hfew,hgen,h9⟩ := generate (by omega) hS
    have h : Hexagon.Ready T := ⟨hs,hgen,hfew,h9,hbig,hL⟩
    have hcost : max ((b*40:ℕ):ℝ) (max ((b:ℝ)+A)
        (max ((b+j+400:ℕ):ℝ) (((b+j:ℕ):ℝ)+A))) ≤ C := le_max_right _ _
    obtain ⟨c₁,c₂,c₃,c₄⟩ : ((b*40:ℕ):ℝ) ≤ C ∧ (b:ℝ)+A ≤ C ∧
        ((b+j+400:ℕ):ℝ) ≤ C ∧ ((b+j:ℕ):ℝ)+A ≤ C := by
      simpa only [max_le_iff] using hcost
    apply Covers.subset (S := T) _ hT
    refine one_scale (d:=d) hshort hp hv ?_ ?_ c₁ c₂ c₃ c₄ h hd hx
    · intro X _ _ P n hdn
      exact ho P ((le_max_left _ _).trans hdn)
    · intro X _ _ P n hdn
      exact hb P ((le_max_right _ _).trans hdn)
  · intro g hg
    exact ball_mono (finite_cost hn (le_of_not_ge hn') hC) (factorial_bound hS hg)

set_option maxRecDepth 24576 in
def InitialBalls : Prop :=
  ∀ H : ℝ, 0 < H → ∃ b d : ℕ, 1 ≤ b ∧ BoundedOrder H b d

set_option maxRecDepth 24576 in
theorem alternating {n₀ : ℕ} {D : ℝ} (hb : InitialBalls) (hl : LastRange D n₀) : AltBound := by
  obtain ⟨H,A,hH,_,hv⟩ := volume hl
  obtain ⟨b,d,_,hb⟩ := hb H hH
  obtain ⟨j,d',ho⟩ := HexOrder.large_order (by linarith only [hH] : 0 < 2*H+2)
  exact diameter_of_inputs (by
    intro X _ _ T h R hr hs
    exact Hexagon.small_covers h hr hs) hH hv ho hb

end
end PolyDiam

end

section

namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {r a : ℝ}

set_option maxRecDepth 24576 in
lemma ball_increment (h : Frame S)
    (hg : ((ball S R).card:ℝ) * (Fintype.card V:ℝ)^a ≤ ((ball S W).card:ℝ)) :
    exponent S R + a ≤ exponent S W := by
  have h₁ : 0 < ((ball S R).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,one_mem S R⟩)
  have h₂ : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.nine_le)
  have hh := log_le_log (mul_pos h₁ (rpow_pos_of_pos h₂ a)) hg
  rw [log_mul h₁.ne' (by positivity),log_rpow h₂] at hh
  unfold exponent
  rw [le_div_iff₀ h.pos,add_mul,div_mul_cancel₀ _ h.pos.ne']
  exact hh

set_option maxRecDepth 24576 in
lemma radii_aux (hr : (10:ℝ)^20 ≤ r) :
    1 + ⌈r^10⌉₊*11 ≤ ⌊r^20⌋₊ ∧ r*(4*r^8) ≤ (⌈r^10⌉₊:ℝ) ∧
    ⌊r^20⌋₊ ≤ ⌈r^40⌉₊ := by
  have hr' : 1 ≤ r := by linarith only [hr]
  have h₁ : r ≤ r^10 := by simpa using pow_le_pow_right₀ hr' (by decide : 1 ≤ 10)
  refine ⟨Nat.le_floor ?_,le_trans ?_ (Nat.le_ceil (r^10)),?_⟩
  · push_cast
    rw [show r^20 = (r^10)^2 by ring]
    nlinarith only [hr,h₁,Nat.ceil_lt_add_one (by positivity : 0 ≤ r^10)]
  · rw [show r*(4*r^8) = 4*r^9 by ring, pow_succ r 9]
    rw [mul_comm (r^9)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) (by positivity)
  · exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le (by positivity : 0 ≤ r^20)).trans
      ((pow_le_pow_right₀ hr' (by decide : 20 ≤ 40)).trans (Nat.le_ceil _)))

set_option maxRecDepth 24576 in
theorem select_radius (h : Frame S) (hp : 0 ≤ exponent S W) (hr : (10:ℝ)^20 ≤ r) :
    r * exponent S W ≤ exponent S (⌈r^40⌉₊ * W) ∨
    ∃ R, W ≤ R ∧ (R:ℝ) ≤ r^20*W ∧
      ((ball S (R+11*W)).card:ℝ) ≤
        ((ball S R).card:ℝ) * (Fintype.card V:ℝ)^(exponent S W / (4*r^8)) := by
  apply or_iff_not_imp_right.mpr
  intro he
  push Not at he
  have hr' : 0 < r := by linarith only [hr]
  obtain ⟨h₁,h₂,h₃⟩ := radii_aux hr
  let a := exponent S W / (4*r^8)
  let B (l : ℕ) := (1+l*11)*W
  have hl (l : ℕ) (hm : l ≤ ⌈r^10⌉₊) : B l ≤ ⌊r^20⌋₊ * W :=
    Nat.mul_le_mul_right _ (le_trans (by omega) h₁)
  have hh (l : ℕ) (hm : l ≤ ⌈r^10⌉₊) :
      exponent S W + l*a ≤ exponent S (B l) := by
    induction l with
    | zero => simp [B]
    | succ l ih =>
      have hm' := Nat.le_of_succ_le hm
      have hR : (B l:ℝ) ≤ r^20*W := by
        have hh := Nat.cast_le (α:=ℝ) |>.mpr (hl l hm')
        rw [Nat.cast_mul ⌊r^20⌋₊ W] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ r^20)) (Nat.cast_nonneg (α:=ℝ) W))
      have hW : W ≤ B l := Nat.le_mul_of_pos_left _ (by omega)
      have hl' := ball_increment h (he _ hW hR).le
      change exponent S (B l) + a ≤ exponent S (B l + 11*W) at hl'
      rw [show B (l+1) = B l + 11*W by unfold B; ring,Nat.cast_succ]
      linarith only [ih hm',hl']
  have hz := (hh _ le_rfl).trans (exp_mono S h.large
    ((hl _ le_rfl).trans (Nat.mul_le_mul_right W h₃)))
  refine le_trans ?_ hz
  have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ a by unfold a; positivity)
  rw [show r*(4*r^8)*a = r * exponent S W by unfold a; field_simp] at h₄
  exact h₄.trans (le_add_of_nonneg_left hp)

end
end PolyDiam

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace PolyWalk
open RotationWord Hexagon Module Real Finset HexRotation
noncomputable section

structure Phase {J E : Type} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Action J E) (w : J → ℝ) (n P d : ℕ) (u h : ℝ) : Prop where
  rank : finrank ℝ E ≤ d
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jump : ∀ a, ‖A.step a‖ ≤ u
  mean : ‖∑ a, w a • A.step a‖ ≤ room P 20 (finrank ℝ E)
  variance : 2/5*((d:ℝ)*(h/2)) + (finrank ℝ E:ℝ)*h/10 ≤ ∑ a, w a * ‖A.step a‖^2
  bounded : ∀ a, ‖A.step a‖ ≤ 5
  powers : ∀ v : List J, v.length ≤ (P^10)^10 →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n^2 ∧
      gap (A.rot v ^ m) 1 ≤ room P 1850 (finrank ℝ E) ∧
      ‖A.shift (repeatWord v m)‖ ≤ room P 800 (finrank ℝ E)

variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : J → ℝ}
    {U : Submodule ℝ E} {B : Action J U} {n P d : ℕ} {u h : ℝ}

set_option maxRecDepth 24576 in
theorem Phase.affine_periods (s : Phase A w n P d u h) (hp : 100 ≤ P) :
    A.PowerBound ((P^4)^10) n (error (P^4)) := by
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have hlen : (P^4)^10 ≤ (P^10)^10 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by decide)) _
  have he : error (P^4) = 1/(P:ℝ)^800 := by rw [error,Nat.cast_pow,← pow_mul]
  intro v hv
  obtain ⟨m,hm,hm',hg,ht⟩ := s.powers v (hv.trans hlen)
  rw [he]
  exact ⟨m,hm,hm',hg.trans (room_le hp' (by decide)),ht.trans (room_le hp' (by decide))⟩

set_option maxRecDepth 24576 in
theorem Phase.linear_periods (s : Phase A w n P d u h) (hp : 100 ≤ P) :
    (rotations A).PowerBound ((P^9)^10) n (error (P^9)) := by
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have hlen : (P^9)^10 ≤ (P^10)^10 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by decide)) _
  intro v hv
  obtain ⟨m,hm,hm',hg,_⟩ := s.powers v (hv.trans hlen)
  refine ⟨m,hm,hm',?_,by rw [rotations_zero,norm_zero]; exact error_nonneg _⟩
  rw [error,Nat.cast_pow,← pow_mul]
  exact hg.trans (room_le hp' (by decide))

set_option maxRecDepth 24576 in
theorem Phase.commuting (s : Phase A w n P d u h) (hp : 100 ≤ P)
    (hn : 2 ≤ n) (hnp : n ≤ P) (v z : List J) (hv : v.length ≤ 4*P) (hz : z.length ≤ 4*P)
    (hx : gap (A.rot v) 1 ≤ 1/10) (hy : gap (A.rot z) 1 ≤ 1/10) :
    gap (A.rot v*A.rot z) (A.rot z*A.rot v) ≤ 1/(P:ℝ)^1700 := by
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have h₁ : (1:ℝ) ≤ P := by linarith only [hp']
  have hp₁ : 1 ≤ P := by omega
  have hb : n ≤ P^9 := hnp.trans (le_self_pow₀ hp₁ (by decide))
  have hlen : 4*P ≤ 2*(P^9)^3 := by
    have h₂ := Nat.mul_le_mul_right P (show 4 ≤ P by omega)
    rw [← pow_mul]
    exact h₂.trans ((sq P).symm.le.trans ((Nat.pow_le_pow_right hp₁ (by decide)).trans
      (Nat.le_mul_of_pos_left _ (by decide))))
  have hc := (rotations A).approximate_commute hn hb (s.linear_periods hp) v z
    (hv.trans hlen) (hz.trans hlen) hx hy
  rw [comm_gap,Nat.cast_pow,← pow_mul] at hc
  refine hc.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ (P:ℝ)^1700)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h₁ (by decide)

set_option maxRecDepth 24576 in
theorem Phase.space (s : Phase A w n P d u h) (geo : Geometry) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h) (hm : Middle A n P) :
    ∃ (Q : Submodule ℝ E) (c : E), finrank ℝ Q < finrank ℝ E ∧ ‖c‖ ≤ (P:ℝ)^10 ∧
      (∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
        1/(P:ℝ)^1202 * ‖x‖) ∧
      ∀ a, ‖(A.step a + A.letter a c - c) -
        Q.starProjection (A.step a + A.letter a c - c)‖ ≤ 1/(P:ℝ)^16 := by
  have hp := b.degree.trans b.hD
  have hn := (by decide : 2 ≤ 100).trans b.degree
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast hn.trans b.hD
  have hd' : d ≤ P := by
    have hh' := (one_div_pos.mpr hl).trans_le hh
    apply Nat.cast_le (α:=ℝ) |>.mp
    have ht : 2 ≤ h*u := by
      have hf := trace_floor (d:=1) b hl hh le_rfl
      rw [Nat.cast_one,one_mul] at hf
      linarith only [hf]
    exact hd.trans ((div_le_iff₀ hh').mpr (by
      linarith only [ht,mul_le_mul_of_nonneg_left b.to_time hh'.le]))
  obtain ⟨v,hv,hlo,hhi⟩ := hm
  have hl' : 2*P ≤ (P^10)^10 := by
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ (hn.trans b.hD)).trans
      ((sq P).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  obtain ⟨m,hm,hm',hg,_⟩ := s.powers v (hv.trans hl')
  exact geo A hp hn b.hD (s.rank.trans hd') (fun a => (s.jump a).trans b.to_time)
    (s.affine_periods hp) (s.commuting hp hn b.hD) v hv hlo hhi hm hm'
    (hg.trans (room_le hp' (by decide)))

set_option maxRecDepth 24576 in
theorem Phase.reduce (s : Phase A w n P d u h) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h)
    (ht : finrank ℝ U < finrank ℝ E) (c : Cut A U B (1/(P:ℝ)^1200))
    (hv : (∑ a, w a * ‖A.step a‖^2) ≤ (∑ a, w a * ‖B.step a‖^2) + h/10) :
    Phase B w n P d u h := by
  have hp : (2:ℝ) ≤ P := by linarith only [b.time_large]
  have h₀ := (one_div_pos.mpr hl).trans_le hh
  have hr : (2:ℝ)^(finrank ℝ E) ≤ (P:ℝ)^2 := by
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 100).trans_le b.degree)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) s.rank).trans
      ((rank_factor hn hh hl hd).trans (pow_le_pow_left₀ hn.le (Nat.cast_le.mpr b.hD) _))
  refine ⟨ht.le.trans s.rank,s.nn,s.total,?_,?_,?_,?_,?_⟩
  · intro a
    rw [c.step]
    exact (U.norm_orthogonalProjectionOnto_apply_le _).trans (s.jump _)
  · have hm := (U.norm_orthogonalProjectionOnto_apply_le
        (∑ a, w a • A.step a)).trans s.mean
    simp only [c.step,← map_smul,← map_sum]
    exact hm.trans ((le_add_of_nonneg_right (by unfold room; positivity)).trans
      (double_room hp ht))
  · have ha : (finrank ℝ U:ℝ)+1 ≤ (finrank ℝ E:ℝ) := by exact_mod_cast ht
    linarith only [mul_le_mul_of_nonneg_right ha h₀.le,s.variance,hv]
  · intro a
    rw [c.step]
    exact (U.norm_orthogonalProjectionOnto_apply_le _).trans (s.bounded _)
  · intro v hlen
    obtain ⟨m,hm,hm',hg,hy⟩ := s.powers v hlen
    have hlen' : (repeatWord v m).length ≤ P^102 := by
      rw [repeat_length]
      exact repeat_cost b.hD hm' hlen
    obtain ⟨hg',hy'⟩ := word_errors hp hr b.to_time hlen'
    have he (C : Action J E) : C.rot (repeatWord v m) = C.rot v ^ m := repeat_eval C.letter v m
    rw [← he] at hg
    refine ⟨m,hm,hm',?_,?_⟩
    · rw [show B.rot v ^ m = B.rot (repeatWord v m) from (repeat_eval B.letter v m).symm]
      exact (c.rotation_bound _ hg).trans
        ((add_le_add hg' le_rfl).trans (double_room hp ht))
    · have hh' := (c.shifted_word b.pos.le s.jump (repeatWord v m)).trans hy'
      have hh'' := (U.norm_orthogonalProjectionOnto_apply_le _).trans hy
      exact (norm_le_norm_sub_add _ _).trans ((add_le_add hh' hh'').trans (double_room hp ht))

set_option maxRecDepth 24576 in
theorem Phase.relations (s : Phase A w n P d u h)
    (hp : (2:ℝ) ≤ P) (hno : ¬ Middle A n P) : Relations A P (error P) := by
  have h₁ : 1 ≤ P := by exact_mod_cast (le_trans (by norm_num : (1:ℝ) ≤ 2) hp)
  have h₂ : 2 ≤ P := by exact_mod_cast hp
  have hlen : 2*P ≤ (P^10)^10 := by
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ h₂).trans
      ((sq P).symm.le.trans (Nat.pow_le_pow_right h₁ (by decide)))
  have hb : A.PowerBound ((P^10)^10) n (1/(P:ℝ)^800) := by
    intro v hv
    obtain ⟨m,hm,hm',hg,ht⟩ := s.powers v hv
    exact ⟨m,hm,hm',hg.trans (room_le hp (by decide)),ht.trans (room_le hp (by decide))⟩
  intro v hv hg
  have hc : gap (A.rot v) 1 < cutoff n := lt_of_not_ge fun hx => hno ⟨v,hv,hx,hg⟩
  obtain ⟨ha,ht⟩ := A.equation_twenty_eight hb (hv.trans hlen) hc
  refine (add_le_add ha ht).trans ?_
  rw [← add_mul,error,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have h4 : 2+2 ≤ (P:ℝ)^2 := (by norm_num : (2:ℝ)+2 ≤ 2^2).trans
    (pow_le_pow_left₀ (by norm_num) hp _)
  refine (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (P:ℝ)^200)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hp]) (by decide)

set_option maxRecDepth 24576 in
theorem Phase.lower (s : Phase A w n P d u h) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h) (hm : Middle A n P) :
    ∃ U : Submodule ℝ E, finrank ℝ U < finrank ℝ E ∧
      ∃ B : Action J U, Phase B w n P d u h := by
  have geo : Geometry := HexRotation.verified_geometry
  obtain ⟨Q,c,hr,hc,hp,hc'⟩ := s.space geo b hl hh hd hm
  have hp' := b.time_large
  have hP := b.time_pos
  obtain ⟨hε,hδ,hγ⟩ := polar_prices hp'
  obtain ⟨B,C⟩ := Polar.make_cut A Q (by positivity) hε hδ hp
  refine ⟨Q,hr,B,s.reduce b hl hh hd hr C ?_⟩
  have h₀ : 1/(P:ℝ) ≤ h := by
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) b.degree)
    refine (one_div_le_one_div_of_le hl ?_).trans hh
    exact (log_le_sub_one_of_pos hn).trans ((sub_le_self _ zero_le_one).trans
      (Nat.cast_le.mpr b.hD))
  have hβ := s.mean.trans (room_le (by linarith only [hp']) (by decide : 16 ≤ 20))
  have ha (a : J) : ‖remainder Q (A.step a) - remainder Q c‖ ≤
      ‖remainder Q c‖ + (1/(P:ℝ)^16+1/(P:ℝ)^16) := by
    have hv := (hp a c).trans ((mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ 1/(P:ℝ)^1202)).trans hγ)
    exact affine_remainder Q c (A.step a) (A.letter a) hv (hc' a)
  have hvar := mean_energy Q c A.step w (by positivity) hc s.nn s.total hβ ha
  simp only [C.step]
  exact hvar.trans (add_le_add le_rfl (energy_price hp' h₀))

set_option maxRecDepth 24576 in
theorem Phase.terminal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} (s : Phase A w n P d u h) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1/log n ≤ h) (hd : (d:ℝ) ≤ 2/h)
    (Z : Prop)
    (finish : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] (B : Action J F), Phase B w n P d u h →
      Relations B P (error P) → Z) : Z := by
  by_cases hm : Middle A n P
  · obtain ⟨U,hr,B,s'⟩ := s.lower b hl hh hd hm
    exact Phase.terminal s' b hl hh hd Z finish
  exact finish A s (s.relations (by linarith only [b.time_large]) hm)
termination_by finrank ℝ E
decreasing_by exact hr

end
end PolyWalk

end

section

namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Action J E) (N : ℕ)

set_option maxRecDepth 24576 in
def advance (u : List J) (a : J) : List J :=
  if ‖A.shift u‖ < N then u ++ [a] else u

set_option maxRecDepth 24576 in
def stop : ∀ j : ℕ, (Fin j → J) → List J
  | 0, _ => []
  | j+1, q => advance A N (stop j (fun i => q i.castSucc)) (q (Fin.last j))

set_option maxRecDepth 24576 in
lemma stop_extend {j : ℕ} (q : Fin j → J) (a : J) :
    stop A N (j+1) (extend q a) = advance A N (stop A N j q) a := by
  rw [stop]
  simp only [extend,Fin.snoc_castSucc,Fin.snoc_last]

set_option maxRecDepth 24576 in
lemma advance_shift (u : List J) (a : J) :
    A.shift (advance A N u a) =
      A.shift u + if ‖A.shift u‖ < N then A.rot u (A.step a) else 0 := by
  unfold advance
  split
  · rw [Action.shift_append,Action.shift,Action.shift,map_zero,add_zero]
  · rw [add_zero]

set_option maxRecDepth 24576 in
lemma stop_size (hb : ∀ a, ‖A.step a‖ ≤ N) (j : ℕ) (q : Fin j → J) :
    (stop A N j q).length ≤ j ∧ ‖A.shift (stop A N j q)‖ ≤ 2*N := by
  induction j with
  | zero => simp [stop,Action.shift]
  | succ j ih =>
    obtain ⟨⟨a,q⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j+1) => J)).surjective q
    change (stop A N (j+1) (extend q a)).length ≤ _ ∧
      ‖A.shift (stop A N (j+1) (extend q a))‖ ≤ _
    rw [stop_extend,advance_shift]
    obtain ⟨hl,hu⟩ := ih q
    unfold advance
    split
    · rename_i h
      refine ⟨by simp [hl],(norm_add_le _ _).trans ?_⟩
      rw [LinearIsometryEquiv.norm_map]
      linarith only [hb a,h]
    · exact ⟨by omega,by rwa [add_zero]⟩

variable [Fintype J] (w : J → ℝ) {ε : ℝ}

set_option maxRecDepth 24576 in
theorem average_extend {j : ℕ} (f : (Fin (j+1) → J) → E) :
    (∑ q, trials w q • f q) =
      ∑ q : Fin j → J, trials w q • ∑ a, w a • f (extend q a) := by
  let e := Fin.snocEquiv (fun _ : Fin (j+1) => J)
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun q _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun a _ => ?_
  change trials w (extend q a) • f (extend q a) = _
  rw [weight_extend,smul_smul]

set_option maxRecDepth 24576 in
theorem stop_mean (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ ε) (j : ℕ) :
    ‖∑ q, trials w q • A.shift (stop A N j q)‖ ≤ j*ε := by
  induction j with
  | zero => simp [stop,Action.shift]
  | succ j ih =>
    rw [average_extend w (fun q => A.shift (stop A N (j+1) q)),Nat.cast_succ,add_mul,one_mul]
    simp_rw [stop_extend,advance_shift,smul_add,sum_add_distrib]
    simp only [← sum_smul,ht,one_smul,smul_add,sum_add_distrib]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    refine Walk.Model.mean_bound_aux _ _ (trials_nn w hw) (trials_total w ht) ?_
    intro q
    by_cases h : ‖A.shift (stop A N j q)‖ < N
    · simp only [h,↓reduceIte,← map_smul,← map_sum,LinearIsometryEquiv.norm_map]
      exact hm
    · simp only [h,↓reduceIte,smul_zero,sum_const_zero,norm_zero]
      exact (norm_nonneg _).trans hm

set_option maxRecDepth 24576 in
theorem advance_second (hn : 1 ≤ N) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ ε) (he : 2*(N:ℝ)*ε ≤ 1)
    (hv : (∑ a, w a * ‖A.step a‖^2) = 2) (u : List J) :
    ‖A.shift u‖^2 + 1 - ‖A.shift u‖^2 / (N:ℝ)^2 ≤
      ∑ a, w a * ‖A.shift (advance A N u a)‖^2 := by
  by_cases h : ‖A.shift u‖ < N
  · let x := (A.rot u).symm (A.shift u)
    have hx : ‖x‖ ≤ N := (LinearIsometryEquiv.norm_map _ _).le.trans h.le
    have hi : -((N:ℝ)*ε) ≤ ⟪x,∑ a, w a • A.step a⟫ :=
      (neg_le_neg (mul_le_mul hx hm (norm_nonneg _) (Nat.cast_nonneg _))).trans
        (abs_le.mp (abs_real_inner_le_norm _ _)).1
    have ha (a : J) : w a * ‖A.shift (advance A N u a)‖^2 =
        w a * ‖A.shift u‖^2 + 2*⟪x,w a • A.step a⟫ + w a * ‖A.step a‖^2 := by
      have hj : ⟪x,A.step a⟫ = ⟪A.shift u,A.rot u (A.step a)⟫ := by
        rw [← (A.rot u).inner_map_map]
        simp only [x,LinearIsometryEquiv.apply_symm_apply]
      rw [advance_shift,ite_eq_left h,norm_add_sq_real,LinearIsometryEquiv.norm_map,
        real_inner_smul_right,hj]
      ring
    simp only [ha,sum_add_distrib,← sum_mul,← mul_sum,← inner_sum,ht,hv]
    linarith only [he,hi,show 0 ≤ ‖A.shift u‖^2 / (N:ℝ)^2 by positivity]
  · simp only [advance,h,↓reduceIte,← sum_mul,ht,one_mul]
    have hl := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N) (le_of_not_gt h) 2
    have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from hn)
    have hd := (one_le_div (by positivity : 0 < (N:ℝ)^2)).mpr hl
    linarith only [hd]

set_option maxRecDepth 24576 in
theorem stop_second (hn : 1 ≤ N) (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ ε) (he : 2*(N:ℝ)*ε ≤ 1)
    (hv : (∑ a, w a * ‖A.step a‖^2) = 2) (j : ℕ) (hj : j ≤ N^2) :
    (j:ℝ)/2 ≤ ∑ q, trials w q * ‖A.shift (stop A N j q)‖^2 := by
  induction j with
  | zero => simp [stop,Action.shift]
  | succ j ih =>
    let f := fun q => ‖A.shift (stop A N j q)‖^2
    rw [condition_last w (fun q => ‖A.shift (stop A N (j+1) q)‖^2)]
    simp only [stop_extend]
    refine le_trans ?_ (sum_le_sum (s:=univ) fun q _ =>
      mul_le_mul_of_nonneg_left (advance_second A N w hn ht hm he hv (stop A N j q))
        (trials_nn w hw q))
    let e := ∑ q, trials w q * f q
    simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,← mul_div_assoc,
      ← sum_div,trials_total w ht,Nat.cast_succ]
    change ((j:ℝ)+1)/2 ≤ e+1-e/(N:ℝ)^2
    have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hn
    have h₂ : (j:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast (show j ≤ N^2 by omega)
    have hi : (j:ℝ)/2 ≤ e := ih (by omega)
    apply le_sub_iff_add_le.mpr
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)]
    linarith only [mul_nonneg (sub_nonneg.mpr hi)
      (sub_nonneg.mpr (one_le_pow₀ h₁ (n:=2))),h₂]

end
end PolyWalk

end

section

namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

set_option maxRecDepth 24576 in
def size (r : ℕ) : ℕ := 2^(100*r)
set_option maxRecDepth 24576 in
def child (r : ℕ) := 2*r/1000000000000
set_option maxRecDepth 24576 in
def power (r : ℕ) := r/1000000000000000
set_option maxRecDepth 24576 in
def horizon (n : ℕ) := n^1000000000000000000
set_option maxRecDepth 24576 in
def spanTime (n : ℕ) := n^10000000000000000
set_option maxRecDepth 24576 in
def observation (n : ℕ) := n^100000000000
set_option maxRecDepth 24576 in
def defectScale (n : ℕ) := n^1000000000000

structure Scale (r n : ℕ) : Prop where
  high : 2000000000000000 ≤ r
  eq : n = size r

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r n : ℕ}

set_option maxRecDepth 24576 in
def Labelled (A : Action J E) (r n : ℕ) : Prop :=
  ∃ c : {v : List J // v.length ≤ horizon n} → Fin (128^(r^2)), ∀ u v,
    c u = c v → ‖A.shift u.val - A.shift v.val‖ ≤ 1

structure Packet [Fintype J] (A : Action J E) (w : J → ℝ) (r n : ℕ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jumps : ∀ a, ‖A.step a‖ ≤ n
  drift : ‖∑ a, w a • A.step a‖ ≤ 1/(horizon n:ℝ)
  second : (∑ a, w a * ‖A.step a‖^2) = 2
  periods : A.PowerBound (horizon n) n (1/(horizon n:ℝ))
  labels : Labelled A r n

set_option maxRecDepth 24576 in
def blockStep (A : Action J E) (f : I → List J) (c : ℝ) (a : I) := c • A.shift (f a)
set_option maxRecDepth 24576 in
def blockRot (A : Action J E) (f : I → List J) (a : I) := A.rot (f a)

structure Brief [Fintype I] (A : Action J E) (n : ℕ) (w : I → ℝ) (f : I → List J)
    (c : ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  pos : 0 ≤ c
  unit : c ≤ 1
  short : ∀ i, (f i).length ≤ n^2
  jumps : ∀ i, ‖blockStep A f c i‖ ≤ 4
  drift : ‖∑ i, w i • blockStep A f c i‖ ≤ 1/(spanTime n:ℝ)^30
  second : (∑ i, w i * ‖blockStep A f c i‖^2) = 2

set_option maxRecDepth 24576 in
lemma renormalize {b z : ℝ} (hb : 0 ≤ b) (hz : 0 < z) (h : 2 ≤ b^2*z) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ b ∧ c^2*z = 2 := by
  refine ⟨√(2/z),by positivity,?_,?_⟩
  · exact (sqrt_le_iff.mpr ⟨hb,(div_le_iff₀ hz).mpr h⟩)
  · rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hz.ne']

set_option maxRecDepth 24576 in
lemma scaled_second [Fintype I] (w : I → ℝ) (b : I → E) (c : ℝ) :
    (∑ i, w i * ‖c • b i‖^2) = c^2*(∑ i, w i * ‖b i‖^2) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

set_option maxRecDepth 24576 in
lemma scaled_mean [Fintype I] (w : I → ℝ) (b : I → E) {c : ℝ} (hc : 0 ≤ c) :
    ‖∑ i, w i • c • b i‖ = c*‖∑ i, w i • b i‖ := by
  rw [show (∑ i, w i • c • b i) = c • (∑ i, w i • b i) from by
    rw [smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]

set_option maxRecDepth 24576 in
lemma span_pos (hn : 1 ≤ n) : 0 < (spanTime n:ℝ) := by
  unfold spanTime
  positivity

set_option maxRecDepth 24576 in
lemma horizon_pos (hn : 1 ≤ n) : 0 < (horizon n:ℝ) := by
  unfold horizon
  positivity

set_option maxRecDepth 24576 in
lemma stop_prices (hn : 2 ≤ n) :
    2*(n:ℝ)*(1/(horizon n:ℝ)) ≤ 1 ∧
    ((n:ℝ)^2)*(1/(horizon n:ℝ)) ≤ 1/(spanTime n:ℝ)^30 := by
  have hn₀ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by linarith
  have hh := horizon_pos (by omega : 1 ≤ n)
  have ht := span_pos (by omega : 1 ≤ n)
  constructor
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ hh,one_mul,horizon,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right hn₀ (Nat.cast_nonneg _)).trans
      ((sq _).symm.le.trans (pow_le_pow_right₀ hn₁ (by decide)))
  · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hh (pow_pos ht 30),one_mul]
    rw [horizon,spanTime,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hn₁ (by decide)

variable [Fintype J] {A : Action J E} {w : J → ℝ}

set_option maxRecDepth 24576 in
theorem Packet.brief (l : Packet A w r n) (hn : 2 ≤ n) :
    ∃ c, Brief A n (trials w) (stop A n (n^2)) c := by
  have hn₀ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 1 ≤ n := by omega
  let z := ∑ q, trials w q * ‖A.shift (stop A n (n^2) q)‖^2
  obtain ⟨h₁,h₂⟩ := stop_prices hn
  have hl : (n:ℝ)^2/2 ≤ z := by
    simpa only [Nat.cast_pow] using
      (stop_second A n w hn' l.nn l.total l.drift h₁ l.second (n^2) le_rfl)
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hl
  have hm : 2 ≤ (2/(n:ℝ))^2*z := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hl]
  obtain ⟨c,hc,hc',he⟩ := renormalize (by positivity) hz hm
  have hu := hc'.trans ((div_le_one (by positivity : 0 < (n:ℝ))).mpr hn₀)
  have hb := stop_size A n l.jumps (n^2)
  refine ⟨c,trials_nn _ l.nn,trials_total _ l.total,hc,hu,fun i => (hb i).1,?_,?_,?_⟩
  · intro i
    rw [blockStep,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
    refine (mul_le_mul hc' (hb i).2 (norm_nonneg _) (by positivity)).trans ?_
    field_simp
    linarith
  · unfold blockStep
    rw [scaled_mean _ _ hc]
    refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans
      ((stop_mean A n w l.nn l.total l.drift (n^2)).trans ?_)
    rw [Nat.cast_pow]
    exact h₂
  · unfold blockStep
    rw [scaled_second]
    exact he

end
end PolyWalk

end

section

namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxRecDepth 24576 in
def draw (U : I → Rot E) (Y : I → E) : ∀ j : ℕ, (Fin j → I) → E
  := Nat.rec (motive := fun j => (Fin j → I) → E) (fun _ => 0) fun j prev q =>
    Y (q (Fin.last j)) + U (q (Fin.last j)) (prev (fun i => q i.castSucc))

variable (U : I → Rot E) (Y : I → E)

set_option maxRecDepth 24576 in
lemma draw_extend {j : ℕ} (q : Fin j → I) (a : I) :
    draw U Y (j+1) (extend q a) = Y a + U a (draw U Y j q) := by
  change Y ((extend q a) (Fin.last j)) + U ((extend q a) (Fin.last j))
    (draw U Y j (fun i => extend q a i.castSucc)) = _
  simp only [extend,Fin.snoc_castSucc,Fin.snoc_last]

set_option maxRecDepth 24576 in
lemma draw_bound {B : ℝ} (hb : ∀ i, ‖Y i‖ ≤ B) (j : ℕ) (q : Fin j → I) :
    ‖draw U Y j q‖ ≤ j*B := by
  induction j with
  | zero => simp [draw]
  | succ j ih =>
    obtain ⟨⟨a,q⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j+1) => I)).surjective q
    change ‖draw U Y (j+1) (extend q a)‖ ≤ _
    rw [draw_extend,Nat.cast_succ,add_mul,one_mul,add_comm ((j:ℝ)*B)]
    refine (norm_add_le _ _).trans (add_le_add (hb _) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact ih _

variable [Fintype I] (w : I → ℝ)

set_option maxRecDepth 24576 in
def centered (w : I → ℝ) (f : I → E) (a : I) := f a - ∑ b, w b • f b

set_option maxRecDepth 24576 in
lemma centered_zero (ht : ∑ i, w i = 1) (f : I → E) :
    ∑ i, w i • centered w f i = 0 := by
  simp only [centered,smul_sub,sum_sub_distrib,← sum_smul,ht,one_smul,sub_self]

set_option maxRecDepth 24576 in
lemma centered_energy (ht : ∑ i, w i = 1) (f : I → E) (Q : E →ₗ[ℝ] E) :
    (∑ i, w i * ‖Q (centered w f i)‖^2) =
      (∑ i, w i * ‖Q (f i)‖^2) - ‖Q (∑ i, w i • f i)‖^2 := by
  let b := ∑ i, w i • f i
  have he (i : I) : w i * ‖Q (centered w f i)‖^2 =
      w i * ‖Q (f i)‖^2 + w i * ‖Q b‖^2 - 2*⟪Q (w i • f i),Q b⟫ := by
    unfold centered
    rw [map_sub,norm_sub_sq_real,map_smul,real_inner_smul_left]
    unfold b
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← sum_mul,ht,one_mul,
    ← mul_sum,← sum_inner,← map_sum]
  unfold b
  rw [real_inner_self_eq_norm_sq]
  ring

set_option maxRecDepth 24576 in
lemma draw_mean (_ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (j : ℕ) :
    (∑ q, trials w q • draw U Y j q) = 0 := by
  induction j with
  | zero => simp [draw]
  | succ j ih =>
    rw [average_extend w (draw U Y (j+1))]
    simp only [draw_extend,smul_add,sum_add_distrib,hm,
      zero_add,smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    simp_rw [smul_comm _ (w a),← map_smul]
    rw [← map_sum,← smul_sum,ih,smul_zero,map_zero]

set_option maxRecDepth 24576 in
def V (j : ℕ) (Q : E →ₗ[ℝ] E) := ∑ q, trials w q * ‖Q (draw U Y j q)‖^2

set_option maxRecDepth 24576 in
def K (Q : E →ₗ[ℝ] E) := ∑ a, w a * ‖Q (Y a)‖^2
set_option maxRecDepth 24576 in
def after (Q : E →ₗ[ℝ] E) (a : I) := Q.comp (U a).toLinearEquiv.toLinearMap

set_option maxRecDepth 24576 in
lemma V_zero (Q : E →ₗ[ℝ] E) : V U Y w 0 Q = 0 := by simp [V,draw]

set_option maxRecDepth 24576 in
lemma V_succ (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0)
    (j : ℕ) (Q : E →ₗ[ℝ] E) :
    V U Y w (j+1) Q = K Y w Q + ∑ a, w a * V U Y w j (after U Q a) := by
  have he (q : Fin j → I) (a : I) :
      trials w q * ‖Q (draw U Y (j+1) (extend q a))‖^2 =
        trials w q * ‖Q (Y a)‖^2 + trials w q * ‖after U Q a (draw U Y j q)‖^2 +
        2*⟪Q (Y a),after U Q a (trials w q • draw U Y j q)⟫ := by
    rw [draw_extend,map_add,norm_add_sq_real,map_smul,real_inner_smul_right]
    change _ = trials w q * ‖Q (Y a)‖^2 + trials w q * ‖Q (U a (draw U Y j q))‖^2 +
        2*(trials w q * ⟪Q (Y a),Q (U a (draw U Y j q))⟫)
    ring
  rw [V,condition_last w (fun q => ‖Q (draw U Y (j+1) q)‖^2)]
  simp_rw [mul_sum]
  rw [sum_comm,K,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [mul_left_comm _ (w a),he]
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← inner_sum,← map_sum,
    draw_mean U Y w ht hm,map_zero,inner_zero_right,mul_zero,add_zero,← sum_mul,
    trials_total _ ht,one_mul,mul_add]
  rfl

set_option maxRecDepth 24576 in
lemma V_mono (hw : ∀ a, 0 ≤ w a) (ht : ∑ i, w i = 1)
    (hm : ∑ i, w i • Y i = 0) (Q : E →ₗ[ℝ] E) : Monotone (fun j => V U Y w j Q) := by
  apply monotone_nat_of_le_succ
  intro j
  induction j generalizing Q with
  | zero =>
    rw [V_zero]
    exact sum_nonneg fun q _ => mul_nonneg (trials_nn w hw q) (sq_nonneg _)
  | succ j ih =>
    rw [V_succ U Y w ht hm (j+1),V_succ U Y w ht hm j Q]
    exact add_le_add le_rfl (sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (ih _) (hw a))

set_option maxRecDepth 24576 in
lemma V_norm (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (j : ℕ) :
    V U Y w j LinearMap.id = j * ∑ i, w i * ‖Y i‖^2 := by
  induction j with
  | zero => simp [V_zero]
  | succ j ih =>
    have he (a : I) : V U Y w j (after U LinearMap.id a) =
        V U Y w j LinearMap.id := by
      simp [V,after]
    rw [V_succ U Y w ht hm]
    simp only [he,← sum_mul,ht,one_mul,ih,K,LinearMap.id_apply,Nat.cast_succ]
    ring

end
end PolyWalk

end

section

namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (U : I → Rot E) (Y : I → E) (w : I → ℝ)
  {t : ℕ} {h : ℝ}

set_option maxRecDepth 24576 in
def momentSum (t : ℕ) (Q : E →ₗ[ℝ] E) :=
  ∑ i ∈ range t, V U Y w (i+1) Q

set_option maxRecDepth 24576 in
def moment (t : ℕ) (Q : E →ₗ[ℝ] E) :=
  momentSum U Y w t Q / (2*(t:ℝ)^2)

set_option maxRecDepth 24576 in
lemma momentSum_trace (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (t : ℕ) :
    momentSum U Y w t LinearMap.id = (t:ℝ)*(t+1)/2 * ∑ i, w i * ‖Y i‖^2 := by
  unfold momentSum
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih,V_norm U Y w ht hm,Nat.cast_succ]
    ring

set_option maxRecDepth 24576 in
lemma momentSum_shift (Q : E →ₗ[ℝ] E) (t : ℕ) :
    ∑ j ∈ range t, V U Y w j Q = momentSum U Y w t Q - V U Y w t Q := by
  apply eq_sub_iff_add_eq.mpr
  rw [← sum_range_succ,sum_range_succ',V_zero,add_zero]
  rfl

set_option maxRecDepth 24576 in
lemma momentSum_eq (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0)
    (Q : E →ₗ[ℝ] E) (t : ℕ) :
    momentSum U Y w t Q = (t:ℝ) * K Y w Q +
      (∑ a, w a * momentSum U Y w t (after U Q a)) -
      ∑ a, w a * V U Y w t (after U Q a) := by
  unfold momentSum
  simp_rw [V_succ U Y w ht hm]
  conv_lhs =>
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    arg 2
    rw [sum_comm]
  rw [add_sub_assoc]
  congr 1
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum,momentSum_shift,mul_sub]
  simp only [momentSum,V_succ U Y w ht hm]

set_option maxRecDepth 24576 in
lemma momentSum_end (hw : ∀ a, 0 ≤ w a) (ht : ∑ i, w i = 1)
    (hm : ∑ i, w i • Y i = 0) (Q : E →ₗ[ℝ] E) (t : ℕ) :
    momentSum U Y w t Q ≤ (t:ℝ) * V U Y w t Q := by
  refine (sum_le_sum (s:=range t) (fun i hi =>
    V_mono U Y w hw ht hm Q (show i+1 ≤ t from mem_range.mp hi))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

set_option maxRecDepth 24576 in
lemma weighted_after (t : ℕ) (Q : E →ₗ[ℝ] E) :
    (∑ a, w a * moment U Y w t (after U Q a)) =
    (∑ a, w a * momentSum U Y w t (after U Q a)) / (2*(t:ℝ)^2) := by
  simp only [moment,← mul_div_assoc,← sum_div]

set_option maxRecDepth 24576 in
lemma moment_test (hw : ∀ a, 0 ≤ w a) (ht : ∑ i, w i = 1)
    (hm : ∑ i, w i • Y i = 0) (hp : 1 ≤ t)
    (Q : E →ₗ[ℝ] E)
    (hx : (∑ a, w a * moment U Y w t (after U Q a)) ≤ moment U Y w t Q) :
    2*moment U Y w t Q ≤ K Y w Q ∧
    2*t*(moment U Y w t Q - ∑ a, w a * moment U Y w t (after U Q a)) ≤ K Y w Q := by
  have hp₀ : (1:ℝ) ≤ t := by exact_mod_cast hp
  have hp' := zero_lt_one.trans_le hp₀
  let s := momentSum U Y w t Q
  let a := ∑ i, w i * momentSum U Y w t (after U Q i)
  let b := ∑ i, w i * V U Y w t (after U Q i)
  have h₁ : a ≤ s := by
    rw [weighted_after,moment,div_le_div_iff_of_pos_right (by positivity)] at hx
    exact hx
  have h₂ : s = t*K Y w Q + a - b := momentSum_eq U Y w ht hm Q t
  have h₃ : a ≤ t*b := by
    unfold b
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (momentSum_end U Y w hw ht hm _ t) (hw i)
  have hb : 0 ≤ b := sum_nonneg fun i _ =>
    mul_nonneg (hw i) (sum_nonneg fun q _ => mul_nonneg (trials_nn w hw q) (sq_nonneg _))
  rw [weighted_after,moment]
  change 2*(s/(2*(t:ℝ)^2)) ≤ _ ∧
    2*t*(s/(2*(t:ℝ)^2)-a/(2*(t:ℝ)^2)) ≤ _
  constructor
  · field_simp
    linarith only [h₃,mul_nonneg (sub_nonneg.mpr hp₀) (sub_nonneg.mpr h₁),
      congrArg (fun z => (t:ℝ)*z) h₂]
  · field_simp
    linarith only [h₂,hb]

end
end PolyWalk

end

section

namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

abbrev Mixed (I : Type) (t : ℕ) := Σ j : Fin t, Fin (j.val+1) → I

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (U : I → Rot E) (Y : I → E) (w : I → ℝ) {t : ℕ}

set_option maxRecDepth 24576 in
def law (w : I → ℝ) (t : ℕ) (i : Mixed I t) := trials w i.2 / t
set_option maxRecDepth 24576 in
def sample (t : ℕ) (i : Mixed I t) := ((2:ℝ)/√t) • draw U Y (i.1.val+1) i.2

omit [Fintype I] in
set_option maxRecDepth 24576 in
lemma law_nn (hw : ∀ a, 0 ≤ w a) (t : ℕ) (i : Mixed I t) :
    0 ≤ law w t i := div_nonneg (trials_nn _ hw _) (Nat.cast_nonneg _)

set_option maxRecDepth 24576 in
lemma law_total (ht : ∑ i, w i = 1) (hp : 1 ≤ t) :
    ∑ i, law w t i = 1 := by
  simp only [law,Fintype.sum_sigma,← sum_div,trials_total w ht,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact div_self (by positivity)

omit [Fintype I] in
set_option maxRecDepth 24576 in
lemma sample_bound (hy : ∀ i, ‖Y i‖ ≤ 5) (hp : 1 ≤ t) (i : Mixed I t) :
    ‖sample U Y t i‖ ≤ 10*√t := by
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr hp
  rw [sample,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := (draw_bound U Y hy (i.1.val+1) i.2).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show i.1.val+1 ≤ t from i.1.isLt))
      (by norm_num))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)/√t)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,← sq,sq_sqrt ht.le]
  linarith

set_option maxRecDepth 24576 in
lemma sample_mean (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (t : ℕ) :
    (∑ i, law w t i • sample U Y t i) = 0 := by
  rw [Fintype.sum_sigma]
  refine sum_eq_zero fun j _ => ?_
  have h (q : Fin (j.val+1) → I) :
      law w t ⟨j,q⟩ • sample U Y t ⟨j,q⟩ =
      ((2:ℝ)/√t/t) • (trials w q • draw U Y (j.val+1) q) := by
    rw [sample,law,smul_smul,smul_smul]
    congr 1
    ring
  simp only [h,← smul_sum,draw_mean U Y w ht hm,smul_zero]

set_option maxRecDepth 24576 in
lemma sample_test (hp : 1 ≤ t) (Q : E →ₗ[ℝ] E) :
    (∑ i, (law w t i / 8) * ‖Q (sample U Y t i)‖^2) = moment U Y w t Q := by
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr hp
  have he (j : Fin t) (q : Fin (j.val+1) → I) :
      (law w t ⟨j,q⟩ / 8) * ‖Q (sample U Y t ⟨j,q⟩)‖^2 =
      trials w q * ‖Q (draw U Y (j.val+1) q)‖^2 / (2*(t:ℝ)^2) := by
    rw [sample,law,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,sq_sqrt ht.le]
    ring
  rw [Fintype.sum_sigma,moment,momentSum,← Fin.sum_univ_eq_sum_range]
  simp only [he,V,← sum_div]

set_option maxRecDepth 24576 in
lemma sample_energy (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (hp : 1 ≤ t)
    (he : 3/2 ≤ ∑ i, w i * ‖Y i‖^2) (hu : (∑ i, w i * ‖Y i‖^2) ≤ 2) :
    3 ≤ (∑ i, law w t i * ‖sample U Y t i‖^2) ∧
    (∑ i, law w t i * ‖sample U Y t i‖^2) ≤ 8 := by
  have hx := sample_test U Y w hp LinearMap.id
  simp only [LinearMap.id_apply,div_mul_eq_mul_div,← sum_div,moment,
    momentSum_trace U Y w ht hm] at hx
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast hp
  have h₀ := zero_lt_one.trans_le h₁
  field_simp at hx
  constructor
  · apply le_of_mul_le_mul_left _ h₀
    linarith only [hx,he,mul_le_mul_of_nonneg_left he h₀.le]
  · apply le_of_mul_le_mul_left _ h₀
    linarith only [hx,h₁,hu,mul_le_mul_of_nonneg_left hu h₀.le]

end
end PolyWalk

end

end BabaiDiameter
