import Conjectures.Goldbach.FctBalanced.Pay

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}

def multiplicityGP (_k : Cover) (x : ℝ) : ℕ :=
  if x < 1 then 0 else if x < 2 then 2 else if x < 3 then 1 else 0

def LooksGP (p : Nat.Primes) (k : Cover) (a : Cadence) (r : ℝ) :=
  ∀ n, multiplicityGP k ((p.val:ℝ)^n*r) = a.list n

structure PlanGP (C : Fontaine p) (s : ℂ_[p]) (k : Cover) (w u v g : ℝ) where
  cuts : Finset ℝ
  meter : ℝ → ℝ
  value : g ≤ meter v - meter u
  offer (D : Band) : u ≤ D.lo → D.hi ≤ v → clear cuts D →
    ∃ (a : Cadence) (b : ℝ → ℝ), LooksGP p k a D.lo ∧ Segment (a.test C s) w D.lo D.hi b ∧
      cash D b = meter D.hi - meter D.lo

def PlanGP.restrict (h : PlanGP C s k w u v g) (he : x ≤ g) : PlanGP C s k w u v x :=
  { h with value := he.trans h.value }

def PlanGP.single (ha : 0 < u) (hs : ∀ r, u ≤ r → r < v → LooksGP p k a r)
    {b : ℝ → ℝ} (hb : Segment (a.test C s) w u v b) :
    PlanGP C s k w u v (amount u v b) where
  cuts := ∅
  meter r := amount u r b
  value := by simp [amount]
  offer D hd he _ := by
    refine ⟨a,b,hs _ hd (D.lt.trans_le he),⟨hb.1,?_⟩,?_⟩
    · intro r hr
      exact hb.2 _ ⟨(log_le_log ha hd).trans hr.1,
        hr.2.trans (log_le_log (D.pos.trans D.lt) he)⟩
    unfold cash amount
    rw [eq_sub_iff_add_eq',intervalIntegral.integral_add_adjacent_intervals
      (hb.1.intervalIntegrable ..) (hb.1.intervalIntegrable ..)]

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Joining two adjacent plans and evaluating the constant and empty cases.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}

def PlanGP.join (h : PlanGP C s k w u v g) (h' : PlanGP C s k w v y z)
    (hv : u ≤ v) (hy : v ≤ y) : PlanGP C s k w u y (g+z) where
  cuts := insert v (h.cuts ∪ h'.cuts)
  meter r := h.meter (min r v) + h'.meter (max r v)
  value := by
    rw [min_eq_right hy,max_eq_left hy,min_eq_left hv,max_eq_right hv]
    linarith only [h.value,h'.value]
  offer D h₁ h₂ hd := by
    rcases le_or_gt v D.lo with he|he
    · obtain ⟨a,b,hs,hb,hr⟩ := h'.offer D he h₂
        (fun t ht => hd t (by simp [ht]))
      have hu := he.trans D.lt.le
      refine ⟨a,b,hs,hb,?_⟩
      rw [hr,min_eq_right hu,min_eq_right he,max_eq_left he,max_eq_left hu]; ring
    have hu := hd v (by simp) he
    obtain ⟨a,b,hs,hb,hr⟩ := h.offer D h₁ hu
      (fun t ht => hd t (by simp [ht]))
    refine ⟨a,b,hs,hb,?_⟩
    rw [hr,min_eq_left hu,min_eq_left he.le,max_eq_right hu,max_eq_right he.le]; ring

def PlanGP.skip (hs : ∀ r, u ≤ r → r < v → LooksGP p k .blank r) :
    PlanGP C s k w u v 0 where
  cuts := ∅
  meter _ := 0
  value := by simp
  offer D h₁ h₂ _ := by
    refine ⟨.blank,fun _ => 0,hs _ h₁ (D.lt.trans_le h₂),⟨continuous_const,?_⟩,?_⟩
    · intro r _; exact zero_mul _
    simp [cash,amount]

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Only three evaluations are needed to classify each orbit for both profiles.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}

lemma blank_atGP (k : Cover) (hy : 3 ≤ y) : multiplicityGP k y = 0 := by
  cases k <;> simp only [multiplicityGP] <;> split_ifs <;> linarith

lemma readingsGP (h : 1 ≤ y)
    (h₀ : multiplicityGP k y = a.list 0)
    (h₁ : multiplicityGP k (p.val*y) = a.list 1)
    (h₂ : multiplicityGP k ((p.val:ℝ)^2*y) = a.list 2) : LooksGP p k a y := by
  intro n
  rcases n with _|(_|(_|n))
  · simpa using h₀
  · simpa using h₁
  · exact h₂
  rw [a.after (by omega)]
  apply blank_atGP
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  calc
    (3:ℝ) ≤ 2^3*1 := by norm_num
    _ ≤ (p.val:ℝ)^((n+1+1)+1)*y := by
      have h₃ : (2:ℝ)^3 ≤ (p.val:ℝ)^((n+1+1)+1) :=
        (pow_le_pow_left₀ (by norm_num) hp 3).trans (pow_le_pow_right₀ (prime_gt p).le (by omega))
      exact mul_le_mul h₃ h zero_le_one (by positivity)
lemma idleGP (p : Nat.Primes) (hy : 3 ≤ y) : LooksGP p k .blank y := by
  intro n
  exact blank_atGP _ (hy.trans (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (prime_gt p).le)))

lemma lookTwoLow (hp : p.val = 2) (y : ℝ) (hl : 1 ≤ y) (hh : y < 3/2) :
    LooksGP p k .three y := by
  apply readingsGP (by linarith) <;> simp only [multiplicityGP,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lookTwoHigh (hp : p.val = 2) (y : ℝ) (hl : 3/2 ≤ y) (hh : y < 2) :
    LooksGP p k .two y := by
  apply readingsGP (by linarith) <;> simp only [multiplicityGP,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lookLargeGP (hp : 3 ≤ p.val) (hl : 1 ≤ y) (he : multiplicityGP k y = a.list 0)
    (h₁ : a.list 1 = 0) (h₂ : a.list 2 = 0) : LooksGP p k a y := by
  have hp' : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  have hh := above hp' (by norm_num) hl
  exact readingsGP hl he ((blank_atGP _ hh.1).trans h₁.symm) ((blank_atGP _ hh.2).trans h₂.symm)

lemma lookOddLow (hp : 3 ≤ p.val) (y : ℝ) (hl : 1 ≤ y) (hh : y < 2) :
    LooksGP p k .two y :=
  lookLargeGP hp hl (by simp [multiplicityGP,Cadence.list,not_lt.mpr hl,hh]) rfl rfl

lemma lookOddHigh (hp : 3 ≤ p.val) (y : ℝ) (hl : 2 ≤ y) (hh : y < 3) :
    LooksGP p k .one y := by
  have he : 1 ≤ y := by linarith
  exact lookLargeGP hp he
    (by simp [multiplicityGP,Cadence.list,not_lt.mpr he,not_lt.mpr hl,hh]) rfl rfl

variable {f h : ℝ → ℝ} {b c : ℝ} {τ : ℝ → ℝ → Prop}
lemma triple_foldGP (hf : Segment (Two C s) w y z f) (hh : Segment (One C s) w 2 3 h)
    (hy : 0 < y) (hz : 0 < z) (h₁ : 2 ≤ p.val*y) (h₂ : p.val*z ≤ 3) :
    Segment (Three C s) w y z (fun r => f r + moved p.val h r) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨hf.1.add (moved_cont _ hh.1),fun t ht => ?_⟩
  have hs := three_isolated (hf.2 _ ht) (hh.move hp h₁ h₂ hy hz _ ht (by norm_num))
  rwa [mul_div_cancel_left₀ _ hp.ne',← add_mul] at hs

def planTwo (hp : p.val = 2) (hf : Segment (Three C s) w 1 (3/2) f)
    (hh : Segment (Two C s) w (3/2) 2 h)
    (hg : g ≤ amount 1 (3/2) f + amount (3/2) 2 h) :
    PlanGP C s k w 1 p.val g := by
  rw [hp,Nat.cast_ofNat]
  exact ((PlanGP.single zero_lt_one (lookTwoLow hp) hf).join
    (PlanGP.single (by norm_num) (lookTwoHigh hp) hh) (by norm_num) (by norm_num)).restrict hg

def planOdd (hp : 3 ≤ p.val) (hf : Segment (Two C s) w 1 2 f)
    (hh : Segment (One C s) w 2 3 h) (hg : g ≤ amount 1 2 f + amount 2 3 h) :
    PlanGP C s k w 1 p.val g := by
  have he : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  exact (((PlanGP.single zero_lt_one (lookOddLow hp) hf).join
    (PlanGP.single (by norm_num) (lookOddHigh hp) hh) (by norm_num) (by norm_num)).join
      (PlanGP.skip (fun y h _ => idleGP p h)) (by norm_num) he).restrict (by simpa using hg)

def foldTwo (hp : p.val = 2) (hf : Segment (Two C s) w 1 2 f)
    (hh : Segment (One C s) w 2 3 h) (hg : g ≤ amount 1 2 f + amount 2 3 h) :
    PlanGP C s k w 1 p.val g := by
  have hw : Segment (Two C s) w 1 (3/2) f :=
    hf.inside zero_lt_one le_rfl (by norm_num) (by norm_num)
  refine planTwo hp (triple_foldGP hw hh zero_lt_one (by norm_num)
    (by norm_num [hp]) (by norm_num [hp]))
    (hf.inside zero_lt_one (by norm_num) le_rfl (by norm_num))
    (hg.trans_eq ?_)
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [amount_add hf.1 (moved_cont _ hh.1),amount_move hp' zero_lt_one (by norm_num)]
  norm_num [hp]
  linear_combination -amount_sum (u:=1) (y:=3/2) (v:=2) hf.1

theorem PayGP.plan (h : PayGP C s k w g) : Nonempty (PlanGP C s k w 1 p.val g) := by
  cases h with
  | iso hf hh hg =>
    rcases prime_cases p with hp|hp|hp
    · exact ⟨foldTwo hp hf hh hg⟩
    · exact ⟨planOdd (by omega) hf hh hg⟩
    exact ⟨planOdd (by omega) hf hh hg⟩
  | dyad hp hf hh hg => exact ⟨planTwo hp hf hh hg⟩

lemma LooksGP.correct (h : LooksGP p k a (Atlas.factor p l*y)) (hs : 0 < y) (hh : Atlas.factor p l*y < p.val)
    (n : ℕ) : multiplicityGP k (Atlas.factor p n*y) = a.pattern l n := by
  rcases lt_or_ge n l with hl|hl
  · rw [a.before_start hl]
    have hp : (p.val:ℝ) > 0 := lt_trans zero_lt_one (prime_gt p)
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le
      (show n+1 ≤ l from hl)) hs.le
    have hd : Atlas.factor p n*y < 1 := by
      rw [Atlas.factor] at hh ⊢
      rw [pow_succ] at hb
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith
    cases k <;> simp [multiplicityGP,hd]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Cadence.after_start,← h]
  congr 1
  rw [Atlas.factor,Atlas.factor,pow_add]; ring

end OrderTriple.Column
end
