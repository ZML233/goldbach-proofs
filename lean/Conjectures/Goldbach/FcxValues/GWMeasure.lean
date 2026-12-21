import Conjectures.Goldbach.FcxValues.GWMass
import Conjectures.Goldbach.FcxValues.XAProfile

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.GWMeasure.
-/

/-
SPDX-License-Identifier: Apache-2.0
A single orbit covers the three intervals, with simultaneous readings at two.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : CadenceGW} {u v y z : ℝ} {D : Band}

def multiplicityGW (_k : Cover) (x : ℝ) : ℕ :=
  if x < 8 then 0 else if x < 9 then 1 else if x < 16 then 2 else if x < 23 then 1 else 0

def LooksGW (p : Nat.Primes) (k : Cover) (a : CadenceGW) (r : ℝ) :=
  ∀ n, multiplicityGW k ((p.val:ℝ)^n*r) = a.list n

structure PlanGW (C : Fontaine p) (s : ℂ_[p]) (k : Cover) (w u v g : ℝ) where
  cuts : Finset ℝ
  meter : ℝ → ℝ
  value : g ≤ meter v - meter u
  offer (D : Band) : u ≤ D.lo → D.hi ≤ v → clear cuts D →
    ∃ (a : CadenceGW) (b : ℝ → ℝ), LooksGW p k a D.lo ∧ Segment (a.test C s) w D.lo D.hi b ∧
      cash D b = meter D.hi - meter D.lo

def PlanGW.restrict (h : PlanGW C s k w u v g) (he : x ≤ g) : PlanGW C s k w u v x :=
  { h with value := he.trans h.value }

def PlanGW.single (ha : 0 < u) (hs : ∀ r, u ≤ r → r < v → LooksGW p k a r)
    {b : ℝ → ℝ} (hb : Segment (a.test C s) w u v b) :
    PlanGW C s k w u v (amount u v b) where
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
variable {k : Cover} {a : CadenceGW} {u v y z : ℝ} {D : Band}

def PlanGW.join (h : PlanGW C s k w u v g) (h' : PlanGW C s k w v y z)
    (hv : u ≤ v) (hy : v ≤ y) : PlanGW C s k w u y (g+z) where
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

def PlanGW.skip (hs : ∀ r, u ≤ r → r < v → LooksGW p k .blank r) :
    PlanGW C s k w u v 0 where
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
variable {k : Cover} {a : CadenceGW} {u v y z : ℝ} {D : Band}

lemma blank_atGW (k : Cover) (hy : 23 ≤ y) : multiplicityGW k y = 0 := by
  simp only [multiplicityGW]
  split_ifs <;> linarith

lemma readingsGW (h : 8 ≤ y)
    (h₀ : multiplicityGW k y = a.list 0)
    (h₁ : multiplicityGW k (p.val*y) = a.list 1)
    (h₂ : multiplicityGW k ((p.val:ℝ)^2*y) = a.list 2) : LooksGW p k a y := by
  intro n
  rcases n with _|(_|(_|n))
  · simpa using h₀
  · simpa using h₁
  · exact h₂
  rw [a.after (by omega)]
  apply blank_atGW
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  calc
    (23:ℝ) ≤ 2^3*8 := by norm_num
    _ ≤ (p.val:ℝ)^((n+1+1)+1)*y := by
      have h₃ : (2:ℝ)^3 ≤ (p.val:ℝ)^((n+1+1)+1) :=
        (pow_le_pow_left₀ (by norm_num) hp 3).trans (pow_le_pow_right₀ (prime_gt p).le (by omega))
      exact mul_le_mul h₃ h (by norm_num) (by positivity)
lemma idleGW (p : Nat.Primes) (hy : 23 ≤ y) : LooksGW p k .blank y := by
  intro n
  exact blank_atGW _ (hy.trans (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (prime_gt p).le)))

def PlanGW.flat (hu : 0 < u) (hv : 0 < v) (hs : ∀ r, u ≤ r → r < v → LooksGW p k a r)
    (ht : a.test C s 0 g) : PlanGW C s k 0 u v ((u⁻¹-v⁻¹)*g) := by
  let b := fun r => g * exp (-r)
  have hb : Segment (a.test C s) 0 u v b := by
    refine ⟨by unfold b; fun_prop, fun r _ => ?_⟩
    simp only [b,zero_mul,mul_assoc,exp_neg,inv_mul_cancel₀ (exp_pos _).ne',mul_one]
    exact ht
  refine (PlanGW.single hu hs hb).restrict ?_
  rw [amount,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg,
    integral_exp,exp_neg,exp_neg,exp_log hu,exp_log hv]
  exact le_of_eq (by ring)



lemma lower0GW (hp : p.val = 2) (y : ℝ) (hl : 8 ≤ y) (hh : y < 9) :
    LooksGW p k .duo y := by
  apply readingsGW (by linarith) <;> simp only [multiplicityGW,CadenceGW.list] <;>
    norm_num [hp] <;> grind

lemma lower1GW (hp : p.val = 2) (y : ℝ) (hl : 9 ≤ y) (hh : y < 23/2) :
    LooksGW p k .three y := by
  apply readingsGW (by linarith) <;> simp only [multiplicityGW,CadenceGW.list] <;>
    norm_num [hp] <;> grind

lemma lower2GW (hp : p.val = 2) (y : ℝ) (hl : 23/2 ≤ y) (hh : y < 16) :
    LooksGW p k .two y := by
  apply readingsGW (by linarith) <;> simp only [multiplicityGW,CadenceGW.list] <;>
    norm_num [hp] <;> grind

lemma beforeGW (hp : 3 ≤ p.val) (hl : 8 ≤ y) (he : multiplicityGW k y = a.list 0)
    (h₁ : a.list 1 = 0) (h₂ : a.list 2 = 0) : LooksGW p k a y := by
  have hp' : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  have ha : 23 ≤ p.val*y := by nlinarith
  have hb : 23 ≤ (p.val:ℝ)^2*y := ha.trans (by
    rw [sq]; gcongr; nlinarith)
  exact readingsGW hl he ((blank_atGW _ ha).trans h₁.symm)
    ((blank_atGW _ hb).trans h₂.symm)

lemma upper0GW (hp : 3 ≤ p.val) (y : ℝ) (hl : 8 ≤ y) (hh : y < 9) :
    LooksGW p k .one y :=
  beforeGW hp (by linarith) (by simp only [multiplicityGW,CadenceGW.list]; split_ifs <;> grind) rfl rfl

lemma upper1GW (hp : 3 ≤ p.val) (y : ℝ) (hl : 9 ≤ y) (hh : y < 16) :
    LooksGW p k .two y :=
  beforeGW hp (by linarith) (by simp only [multiplicityGW,CadenceGW.list]; split_ifs <;> grind) rfl rfl

lemma upper2GW (hp : 3 ≤ p.val) (y : ℝ) (hl : 16 ≤ y) (hh : y < 23) :
    LooksGW p k .one y :=
  beforeGW hp (by linarith) (by simp only [multiplicityGW,CadenceGW.list]; split_ifs <;> grind) rfl rfl

variable {f h j : ℝ → ℝ}

lemma duo_foldGW (hf : Segment (One C s) w 8 9 f) (hh : Segment (One C s) w 16 23 h)
    (hp : p.val=2) :
    Segment (Duo C s) w 8 9 (fun r => f r + moved p.val h r) := by
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨hf.1.add (moved_cont _ hh.1),fun t ht => ?_⟩
  have hs := Duo.isolated (hf.2 _ ht) (hh.move hp' (by norm_num [hp]) (by norm_num [hp])
    (by norm_num) (by norm_num) _ ht (by norm_num))
  rwa [mul_div_cancel_left₀ _ hp'.ne',← add_mul] at hs

lemma triple_foldGW (hf : Segment (Two C s) w 9 (23/2) f) (hh : Segment (One C s) w 16 23 h)
    (hp : p.val=2) :
    Segment (Three C s) w 9 (23/2) (fun r => f r + moved p.val h r) := by
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨hf.1.add (moved_cont _ hh.1),fun t ht => ?_⟩
  have hs := three_isolated (hf.2 _ ht) (hh.move hp' (by norm_num [hp]) (by norm_num [hp])
    (by norm_num) (by norm_num) _ ht (by norm_num))
  rwa [mul_div_cancel_left₀ _ hp'.ne',← add_mul] at hs

def fold2GW (hp : p.val = 2) (hf : Segment (One C s) w 8 9 f)
    (hh : Segment (Two C s) w 9 16 h) (hj : Segment (One C s) w 16 23 j)
    (hg : g ≤ amount 8 9 f + amount 9 16 h + amount 16 23 j) :
    PlanGW C s k w 8 (p.val*8) g := by
  rw [hp,Nat.cast_ofNat,show (2:ℝ)*8=16 by norm_num]
  have h₂ : Segment (Two C s) w 9 (23/2) h :=
    hh.inside (by norm_num) le_rfl (by norm_num) (by norm_num)
  have h₃ : Segment (Two C s) w (23/2) 16 h :=
    hh.inside (by norm_num) (by norm_num) le_rfl (by norm_num)
  refine (((PlanGW.single (by norm_num) (lower0GW hp) (duo_foldGW hf hj hp)).join
    (PlanGW.single (by norm_num) (lower1GW hp) (triple_foldGW h₂ hj hp))
    (by norm_num) (by norm_num)).join
    (PlanGW.single (by norm_num) (lower2GW hp) h₃) (by norm_num) (by norm_num)).restrict
    (hg.trans_eq ?_)
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [amount_add hf.1 (moved_cont _ hj.1),amount_move hp' (by norm_num) (by norm_num),
      amount_add hh.1 (moved_cont _ hj.1),amount_move hp' (by norm_num) (by norm_num)]
  norm_num [hp]
  linear_combination -amount_sum (u:=9) (y:=23/2) (v:=16) hh.1 -
    amount_sum (u:=16) (y:=18) (v:=23) hj.1

def fold3GW (hp : 3 ≤ p.val) (hf : Segment (One C s) w 8 9 f)
    (hh : Segment (Two C s) w 9 16 h) (hj : Segment (One C s) w 16 23 j)
    (hg : g ≤ amount 8 9 f + amount 9 16 h + amount 16 23 j) :
    PlanGW C s k w 8 (p.val*8) g := by
  have he : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  exact ((((PlanGW.single (by norm_num) (upper0GW hp) hf).join
    (PlanGW.single (by norm_num) (upper1GW hp) hh) (by norm_num) (by norm_num)).join
    (PlanGW.single (by norm_num) (upper2GW hp) hj) (by norm_num) (by norm_num)).join
      (PlanGW.skip (fun y h _ => idleGW p h)) (by norm_num)
      (show (23:ℝ) ≤ p.val*8 by linarith)).restrict (by simpa using hg)

theorem PayGW.plan (h : PayGW C s k w g) : Nonempty (PlanGW C s k w 8 (p.val*8) g) := by
  cases h with
  | iso hf hh hj hg =>
    by_cases hp : p.val=2
    · exact ⟨fold2GW hp hf hh hj hg⟩
    exact ⟨fold3GW (by have := p.prop.two_le; omega) hf hh hj hg⟩
  | @dyad u v z g hp hu hv hz _ hg =>
    rw [hp,Nat.cast_ofNat,show (2:ℝ)*8=16 by norm_num]
    refine ⟨(((PlanGW.flat (by norm_num) (by norm_num) (lower0GW hp)
      (C:=C) (s:=s) (g:=u) hu).join
      (PlanGW.flat (by norm_num) (by norm_num) (lower1GW hp) (g:=v) hv)
      (by norm_num) (by norm_num)).join
      (PlanGW.flat (by norm_num) (by norm_num) (lower2GW hp) (g:=z) hz)
      (by norm_num) (by norm_num)).restrict ?_⟩
    norm_num
    linarith

lemma LooksGW.correct (h : LooksGW p k a (Atlas.factor p l*y)) (hs : 0 < y) (hh : Atlas.factor p l*y < p.val*8)
    (n : ℕ) : multiplicityGW k (Atlas.factor p n*y) = a.pattern l n := by
  rcases lt_or_ge n l with hl|hl
  · rw [a.before_start hl]
    have hp : (p.val:ℝ) > 0 := lt_trans zero_lt_one (prime_gt p)
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le
      (show n+1 ≤ l from hl)) hs.le
    have hd : Atlas.factor p n*y < 8 := by
      rw [Atlas.factor] at hh ⊢
      rw [pow_succ] at hb
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith
    simp [multiplicityGW,hd]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [CadenceGW.after_start,← h]
  congr 1
  rw [Atlas.factor,Atlas.factor,pow_add]; ring

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Aligning the first frequency at eight.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
def AnchoredGW (M : Mosaic v.resPrime f) (l : ℕ) (S : Finset ℝ) :=
  factor v.resPrime l * M.base.lo = 8 ∧
    ∀ A : ↥M.pieces, clear S (Atlas.lift v.resPrime l A)

omit [Fintype ι] in
lemma AnchoredGW.hi {S : Finset ℝ} (h : AnchoredGW M l S) :
    factor v.resPrime l * M.base.hi = v.resPrime.val*8 := by
  rw [M.period,mul_left_comm,h.1]

omit [Fintype ι] in
lemma AnchoredGW.total {S : Finset ℝ} (h : AnchoredGW M l S) (φ : ℝ → ℝ) :
    ∑ A : ↥M.pieces, (φ (Atlas.lift v.resPrime l A).hi -
      φ (Atlas.lift v.resPrime l A).lo) = φ (v.resPrime.val*8) - φ 8 := by
  have e := M.telescope fun x => φ (factor v.resPrime l*x)
  rw [h.1,h.hi] at e
  exact e

end OrderTriple.Atlas
end

noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame OrderTriple.Sweep OrderTriple.Scale
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
theorem anchoredGW (v : FinPlace K) (f : α → Band) (R : Finset ℝ)
    (hd : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j) :
    ∃ l, ∃ M : Mosaic v.resPrime f, AnchoredGW M l R := by
  let p := v.resPrime
  have ht : Tendsto (factor p) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (prime_gt p)
  have hh : ∀ᶠ m in atTop, ∀ i, 8 / factor p m ≤ (f i).lo := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (8/(f i).lo))] with m hm
    rw [div_le_iff₀ (positive _ _),mul_comm]
    exact (div_le_iff₀ (f i).pos).mp hm
  obtain ⟨l,hs⟩ := hh.exists
  let t := 8 / factor p l
  have h := div_pos (by norm_num : (0:ℝ)<8) (positive p l)
  let B : Band := ⟨t,p.val*t,h,lt_mul_of_one_lt_left h (prime_gt p)⟩
  obtain ⟨n,hn,he⟩ := enough_shifts p B f
  let S₀ := insert B.lo (insert B.hi ((univ : Finset (Fin n × α)).biUnion fun x =>
    {(fold p x.1 (f x.2)).lo,(fold p x.1 (f x.2)).hi}))
  have hl (m : Fin n) (i : α) : (fold p m (f i)).lo ∈ S₀ ∧ (fold p m (f i)).hi ∈ S₀ := by
    constructor <;> exact mem_insert_of_mem (mem_insert_of_mem
      (mem_biUnion.mpr ⟨(m,i),mem_univ _,by simp⟩))
  let S := S₀ ∪ R.image (fun x => x / factor p l)
  let M : Mosaic p f := ⟨n,hn,B,rfl,hs,he,hd,partition S B,
    fun _ h => (mem_partition.mp h).1, fun _ _ h h' _ => partition_apart h h',
    fun _ => partition_cover (by simp [S,S₀]) (by simp [S,S₀]),fun E h m i r hr hf =>
      lift_le.mpr (refine_band (mem_partition.mp h).2.2.2
        (mem_union_left _ (hl m i).1) (mem_union_left _ (hl m i).2)
        (mem_lift.mp hr) (mem_fold.mpr (by rwa [mul_div_cancel₀ _ (positive _ _).ne'])))⟩
  refine ⟨l,M,by rw [mul_div_cancel₀ _ (positive p l).ne'],?_⟩
  intro A x hx hA
  have he : clear S A.val := (mem_partition.mp A.property).2.2.2
  exact (le_div_iff₀' (positive p l)).mp (he (x / factor p l)
    (mem_union_right _ (mem_image_of_mem _ hx)) ((lt_div_iff₀' (positive p l)).mpr hA))

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
Summing the prime orbits on a common partition.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
variable [IsGalois ℚ K]
open OrderTriple.Column Jets.Fontaine
variable {C : Fontaine v.resPrime} {R : C.A} {t : M.Hits A → ℕ} {d g r : ℝ}
    (hp : F.pivot (position x) ≠ 0)
variable {w : ℝ} {l : ℕ} {D E : Band} {b : ℝ → ℝ} {a : CadenceGW}

lemma marker_yieldGW (ht : TraceGW (shiftAt A) l a t) (hw : 0 ≤ w) (he : F.w = w*lp v)
    (hA : Atlas.lift v.resPrime l A ≤ E)
    (h : Segment (a.test (rebase C l) (emb v 1 (F.slope (position x)))) w E.lo E.hi b) :
    RegularIncome (C.prism K) M A x F (Prism.across (Gal(K/ℚ)) t) A (proceeds C hp t l b) := by
  constructor
  · intro D hd ε hε
    have h₀ := div_pos hε (mul_pos (degreeR_pos v) (lp_pos v))
    obtain ⟨z,hz,y,hy,hy',hg⟩ := realize_mark C hw h.1 h₀ (Atlas.lift v.resPrime l D)
    have hs : Atlas.lift v.resPrime l D ≤ E := by
      intro r hr
      exact hA (mem_lift.mpr (hd (mem_lift.mp hr)))
    have hu := Band.le_iff.mp hs
    have hz' : z ∈ Set.Icc (log E.lo) (log E.hi) :=
      ⟨(log_le_log E.pos hu.1).trans hz.1,hz.2.trans
        (log_le_log (lt_trans (Band.pos _) (Band.lt _)) hu.2)⟩
    obtain ⟨R,hR,hv,hp'⟩ := ht.play (h.2 _ hz') hy hy'
    obtain ⟨hpure,hr⟩ := at_weight (K:=K) C hR hv
    exact ⟨_,_,play_quote hp hpure hr hp',lifted_point hz hw he,marker_value D l ε _ _ _ hg⟩
  intro B _ D D' hs
  have hm : Halves (Atlas.lift v.resPrime l B) (Atlas.lift v.resPrime l D)
      (Atlas.lift v.resPrime l D') := by
    constructor
    · simp [Atlas.lift,hs.left]
    · simp [Atlas.lift,hs.right]
    · simp [Atlas.lift,hs.mid]
  unfold proceeds
  rw [cash_add h.1 hm,hs.width]; ring

end OrderTriple.Graph
end

noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
open OrderTriple.Column
variable {k : Cover} {a : CadenceGW} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}

structure DepictsGW (f : α → Band) (q : α → ℕ) (k : Cover) : Prop where
  val : ∀ i y, y ∈ f i → multiplicityGW k y = q i
  cover : ∀ y, 0 < multiplicityGW k y → ∃ i, y ∈ f i

lemma has_shiftGW (A : ↥M.pieces) (h : DepictsGW f q k) (n)
    (hn : 0 < multiplicityGW k (Atlas.factor v.resPrime n*A.val.lo)) :
    ∃ i : M.Hits A, shiftAt A i = n := by
  let x := Atlas.factor v.resPrime n*A.val.lo
  obtain ⟨i,hi⟩ := h.cover x hn
  obtain ⟨j,hj⟩ := level_cover M.period ((M.starts i).trans hi.1) (hi.2.trans_le (M.stops i))
  have hu : x ∈ Atlas.lift v.resPrime n A :=
    (Band.mul_mem_scale ..).mpr A.val.lo_mem
  have he := level_unique M.period hj
    (show x ∈ Atlas.lift v.resPrime n M.base from
      mem_lift.mpr (M.inner _ A.property (mem_lift.mp hu)))
  refine ⟨⟨(j,i),Finset.mem_filter.mpr ⟨mem_univ _,?_⟩⟩,he⟩
  exact M.stable _ A.property j i x (by rw [he]; exact hu) hi

lemma matches_patternGW (h : DepictsGW f q k)
    (hp : LooksGW v.resPrime k a (Atlas.lift v.resPrime l A).lo)
    (hb : (Atlas.lift v.resPrime l A).lo < v.resPrime.val*8) :
    TraceGW (shiftAt A) l a (patternAt A q) := by
  have he := LooksGW.correct (y:=A.val.lo) (l:=l) hp A.val.pos hb
  have hq : patternAt A q = a.pattern l ∘ shiftAt A := by
    funext i
    have hh := M.lies i ((Atlas.lift v.resPrime i.val.1 A).lo_mem)
    exact (h.val _ _ hh).symm.trans (he _)
  rw [hq]
  apply trace_of_positionsGW _ _ (fun _ _ h => M.distinct A (Fin.ext h))
  intro n hn
  exact has_shiftGW A h _ (by rw [he,CadenceGW.after_start]; exact hn)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A single portfolio over all base cells supplying at least the accepted payoff.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame Matrix
variable {v : FinPlace K} {x : Fin 2 → 𝓞 K} {F : Spectral.Flag}
    {α : Type} [Fintype α] {f : α → Band} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
open OrderTriple.Column
variable {k : Cover} {a : CadenceGW} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}
variable [IsGalois ℚ K] {C : Fontaine v.resPrime} {w g : ℝ}
    (hp : F.pivot (position x) ≠ 0)

lemma portfolioGW (hs : DepictsGW f q k) (hc : Coherent C) (hw : 0 ≤ w) (hf : F.w = w * lp v)
    (h : PayGW C (emb v 1 (F.slope (position x))) k w g)
    (hd : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j) :
    ∃ M : Mosaic v.resPrime f, Nonempty (Portfolio C M q hp g) := by
  obtain ⟨P⟩ := h.plan
  obtain ⟨m,M,hm⟩ := anchoredGW v f P.cuts hd
  let D (A : ↥M.pieces) := Atlas.lift v.resPrime m A
  have hl (A) : 8 ≤ (D A).lo :=
    hm.1.ge.trans (mul_le_mul_of_nonneg_left (M.inner' A).1 (Atlas.positive _ _).le)
  have hu (A) : (D A).hi ≤ v.resPrime.val*8 :=
    (mul_le_mul_of_nonneg_left (M.inner' A).2 (Atlas.positive _ _).le).trans hm.hi.le
  choose a b ha hb he using fun A => P.offer (D A) (hl A) (hu A) (hm.2 A)
  refine ⟨M,⟨fun A => proceeds C hp (patternAt A q) m (b A),?_,?_⟩⟩
  · intro A
    have ht := matches_patternGW (A:=A) (l:=m) hs (ha A) ((D A).lt.trans_le (hu A))
    apply marker_yieldGW hp ht hw hf (E:=D A) le_rfl
    rw [hc]
    exact hb A
  unfold intake proceeds
  rw [sum_add_distrib,← mul_sum]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_pos (degreeR_pos v) (lp_pos v)).le
  exact P.value.trans_eq ((hm.total P.meter).symm.trans
    (sum_congr rfl fun A _ => (he A).symm))

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Mass and autocorrelations of the three bands.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
def baseFnGW (k : Cover) (t : ℝ) := (Column.multiplicityGW k t : ℝ)

lemma low_coreGW : inCoreWide LGW := by norm_num [inCoreWide,LGW]

lemma mid_coreGW : inCoreWide MGW := by norm_num [inCoreWide,MGW]

lemma high_coreGW : inCoreWide HGW := by norm_num [inCoreWide,HGW]

lemma base_cellGW (k : Cover) (ht : 0 < t) : baseFnGW k t = cell LGW t + cell MGW t + cell HGW t := by
  rw [cell_val _ (by norm_num [LGW]) (by norm_num [LGW]) ht,
    cell_val _ (by norm_num [MGW]) (by norm_num [MGW]) ht,
    cell_val _ (by norm_num [HGW]) (by norm_num [HGW]) ht]
  norm_num [baseFnGW,Column.multiplicityGW,LGW,MGW,HGW]
  split_ifs <;> norm_num <;> grind

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
lemma base_pairGW (k : Cover) (hc : 0 < c) (h₁ : c ≤ 1) (hd : 32 ≤ d) (hr : 0 < r) :
    Scored c d (fun t => baseFnGW k t * (baseFnGW k (t/r) + baseFnGW k (r*t) / r))
      (2*overlapGW k r) := by
  have h := ((((((((paired_cellWide hc h₁ hd low_coreGW LGW hr).add
      (paired_cellWide hc h₁ hd low_coreGW MGW hr)).add
      (paired_cellWide hc h₁ hd low_coreGW HGW hr)).add
      (paired_cellWide hc h₁ hd mid_coreGW LGW hr)).add
      (paired_cellWide hc h₁ hd mid_coreGW MGW hr)).add
      (paired_cellWide hc h₁ hd mid_coreGW HGW hr)).add
      (paired_cellWide hc h₁ hd high_coreGW LGW hr)).add
      (paired_cellWide hc h₁ hd high_coreGW MGW hr)).add
      (paired_cellWide hc h₁ hd high_coreGW HGW hr)
  refine (h.val ?_).congr (by linarith) ?_
  · rw [overlapGW]; ring
  intro t ht
  have hp := hc.trans_le ht.1
  rw [base_cellGW k hp,base_cellGW k (div_pos hp hr),base_cellGW k (mul_pos hr hp)]
  ring

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
lemma jump_contactGW (p : Nat.Primes) (k : Cover) (hN : 4 ≤ N) :
    log p.val * ∑ j ∈ jumps p N, Energy.overlapGW k (p.val^j:ℕ) = Energy.contactGW k p := by
  let S := (jumps p N).image Nat.pred
  have hh : Function.support (fun i : ℕ => Energy.overlapGW k (p.val^(i+1):ℕ)) ⊆ ↑S := by
    intro i hi
    have hle : p.val^(i+1) ≤ 4 := by
      by_contra! h
      exact hi (Energy.largeGW k (by exact_mod_cast (show 3 ≤ p.val^(i+1) by omega)))
    exact mem_image.mpr ⟨i+1,jumps_mem.mpr ⟨by omega,hle.trans hN⟩,rfl⟩
  rw [Energy.contactGW,finsum_eq_sum_of_support_subset _ hh]
  unfold S
  rw [sum_image]
  · exact congrArg (log p.val * ·) (sum_congr rfl fun j hj => by
      rw [show j.pred + 1 = j from Nat.succ_pred_eq_of_pos (jumps_mem.mp hj).1])
  intro i hi j hj he
  exact (Nat.succ_pred_eq_of_pos (jumps_mem.mp hi).1).symm.trans
    ((congrArg Nat.succ he).trans (Nat.succ_pred_eq_of_pos (jumps_mem.mp hj).1))

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
def baseSignalGW (k : Cover) (t : ℝ) : UnitsM M → ℝ := fun _ => baseFnGW k t

lemma base_readGW (k : Cover) (p : Nat.Primes) (j : UnitsM M) (hc : 0 < c)
    (h₁ : c ≤ 1) (hd : 32 ≤ d) (hN : 4 ≤ N) :
    Scored c d (fun t => baseFnGW k t * readPrime p N (baseSignalGW k) t j)
      (-(2*Energy.contactGW k p)) := by
  have hr (i : ℕ) : 0 < ((p.val^i:ℕ):ℝ) := by exact_mod_cast pow_pos p.prop.pos i
  have h := (Scored.sum (jumps p N) (fun i _ => base_pairGW k hc h₁ hd (hr i))).scale (-log p.val)
  refine (h.val ?_).congr (by linarith) ?_
  · rw [← mul_sum,← jump_contactGW p k hN]; ring
  intro t _
  unfold readPrime down up baseSignalGW
  simp only [extend_flat,sub_self,mul_zero,zero_sub,← mul_sum]
  ring

omit [Fintype α] [IsGalois ℚ K] in
lemma base_encGW {q : α → ℕ} {k : Cover} (hζ : IsPrimitiveRoot ζ M)
    (he : Graph.DepictsGW f q k) :
    Encoded f hζ (fun i _ => (q i:ℝ)) (baseSignalGW k) where
  atBand i t ht := by funext σ; simp [baseSignalGW,baseFnGW,he.val i t ht]
  away t _ ho := by
    have he' : Column.multiplicityGW k t = 0 := by
      by_contra! h
      exact (not_exists.mpr ho) (he.cover t (Nat.pos_of_ne_zero h))
    funext j; simp [baseSignalGW,baseFnGW,he']

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
lemma base_totalGW (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
    {q : α → ℕ} {k : Cover} (he : Graph.DepictsGW f q k) :
    localForm A F hζ (fun i _ => q i) (fun i _ => q i) =
      Module.finrank ℚ K * (-(2 * Energy.contactGW k v.resPrime)) := by
  obtain ⟨c,d,hf,hc,hd⟩ := any_spanWide f
  obtain ⟨N,hN⟩ := exists_nat_ge (max (d/c) 4)
  have hn' := (div_le_iff₀ hf.start).mp ((le_max_left _ _).trans hN)
  have h4 : 4 ≤ N := by exact_mod_cast ((le_max_right _ _).trans hN)
  have hb := base_encGW hζ he
  have h := score_prime A F hf hn' hb hb.records
  have hl (σ : Gal(K/ℚ)) (_ : σ ∈ univ) := base_readGW k v.resPrime (shade hζ σ) hf.start hc hd h4
  apply h.unique
  have hh := Scored.sum univ hl
  rw [sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank] at hh
  exact hh

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open OrderTriple.Graph Module
include hζ in
lemma base_debitGW (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime)
    {q : α → ℕ} {k : Cover} (he : Graph.DepictsGW f q k) :
    finrank ℚ K * (Energy.contactGW k v.resPrime/2) + residualBase A F q =
      levy v F * (finrank ℚ K * squareR f q)/2 := by
  let a : Profile K α := fun i _ => q i
  have ht := base_totalGW A F hζ he
  change localForm A F hζ a a = _ at ht
  have hi : inner f a a = finrank ℚ K * squareR f q := by
    simpa only [inner,mass,a,sq] using flat_square K f q
  have hl := local_uniform A F hζ (fun i => (q i:ℝ))
  change localForm A F hζ a a = 2 * levy v F * inner f a a - raw A F a a at hl
  rw [hl,hi,raw_match] at ht
  change 2 * levy v F * _ - 2 * A.contact (F.prism K) (allBranches K q) = _ at ht
  have hd : (F.prism K).diag 0 = levy v F * finrank ℚ K := by
    rw [levy,div_mul_cancel₀ _ (by exact_mod_cast finrank_pos.ne')]
  rw [residualBase,hd]
  linear_combination ht/4

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Energy

lemma base_measureGW (k : Cover) (hc : 0 < c) (h₁ : c ≤ 1) (hd : 32 ≤ d) :
    Scored c d (baseFnGW k) (RGW k) := by
  exact (((cell_measureWide hc h₁ hd low_coreGW (by norm_num [LGW])).add
      (cell_measureWide hc h₁ hd mid_coreGW (by norm_num [MGW]))).add
      (cell_measureWide hc h₁ hd high_coreGW (by norm_num [HGW]))).congr (by linarith)
        fun _ ht => (base_cellGW k (hc.trans_le ht.1)).symm

lemma depicts_massGW {q : α → ℕ} {k : Cover} (he : Graph.DepictsGW f q k) (hs : Apart f) :
    Graph.weightR f q = RGW k := by
  obtain ⟨c,d,hf,hc,hd⟩ := any_spanWide f
  have h := score_partition hf (y:=fun i => (q i:ℝ)) (Y:=baseFnGW k) hs
    (fun i t ht => by rw [baseFnGW,he.val i t ht]) (by
      intro t _ hh
      have he' : Column.multiplicityGW k t = 0 := Nat.eq_zero_of_not_pos
        fun h => (not_exists.mpr hh) (he.cover t h)
      simp [baseFnGW,he'])
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans
    (h.unique (base_measureGW k hf.start hc hd))

end OrderTriple.Torus
end
