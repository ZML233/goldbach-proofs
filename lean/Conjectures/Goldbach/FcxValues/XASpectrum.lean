import Conjectures.Goldbach.FcxValues.XAProfile

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.XASpectrum.
-/

/-
SPDX-License-Identifier: Apache-2.0
Aligning the first frequency at two.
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
def AnchoredXA (M : Mosaic v.resPrime f) (l : ℕ) (S : Finset ℝ) :=
  factor v.resPrime l * M.base.lo = 2 ∧
    ∀ A : ↥M.pieces, clear S (Atlas.lift v.resPrime l A)

omit [Fintype ι] in
lemma AnchoredXA.hi {S : Finset ℝ} (h : AnchoredXA M l S) :
    factor v.resPrime l * M.base.hi = v.resPrime.val*2 := by
  rw [M.period,mul_left_comm,h.1]

omit [Fintype ι] in
lemma AnchoredXA.total {S : Finset ℝ} (h : AnchoredXA M l S) (φ : ℝ → ℝ) :
    ∑ A : ↥M.pieces, (φ (Atlas.lift v.resPrime l A).hi -
      φ (Atlas.lift v.resPrime l A).lo) = φ (v.resPrime.val*2) - φ 2 := by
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
theorem anchoredXA (v : FinPlace K) (f : α → Band) (R : Finset ℝ)
    (hd : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j) :
    ∃ l, ∃ M : Mosaic v.resPrime f, AnchoredXA M l R := by
  let p := v.resPrime
  have ht : Tendsto (factor p) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (prime_gt p)
  have hh : ∀ᶠ m in atTop, ∀ i, 2 / factor p m ≤ (f i).lo := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (2/(f i).lo))] with m hm
    rw [div_le_iff₀ (positive _ _),mul_comm]
    exact (div_le_iff₀ (f i).pos).mp hm
  obtain ⟨l,hs⟩ := hh.exists
  let t := 2 / factor p l
  have h := div_pos (by norm_num : (0:ℝ)<2) (positive p l)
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
Folding readings into one prime orbit at a time.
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
variable {k : CoverXA} {a : Cadence} {u v y z : ℝ} {D : Band}

def multiplicityXA (_k : CoverXA) (x : ℝ) : ℕ :=
  if x < 2 then 0 else if x < 5 then 2 else if x < 8 then 1 else 0

def LooksXA (p : Nat.Primes) (k : CoverXA) (a : Cadence) (r : ℝ) :=
  ∀ n, multiplicityXA k ((p.val:ℝ)^n*r) = a.list n

structure PlanXA (C : Fontaine p) (s : ℂ_[p]) (k : CoverXA) (w u v g : ℝ) where
  cuts : Finset ℝ
  meter : ℝ → ℝ
  value : g ≤ meter v - meter u
  offer (D : Band) : u ≤ D.lo → D.hi ≤ v → clear cuts D →
    ∃ (a : Cadence) (b : ℝ → ℝ), LooksXA p k a D.lo ∧ Segment (a.test C s) w D.lo D.hi b ∧
      cash D b = meter D.hi - meter D.lo

def PlanXA.restrict (h : PlanXA C s k w u v g) (he : x ≤ g) : PlanXA C s k w u v x :=
  { h with value := he.trans h.value }

def PlanXA.single (ha : 0 < u) (hs : ∀ r, u ≤ r → r < v → LooksXA p k a r)
    {b : ℝ → ℝ} (hb : Segment (a.test C s) w u v b) :
    PlanXA C s k w u v (amount u v b) where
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
variable {k : CoverXA} {a : Cadence} {u v y z : ℝ} {D : Band}

def PlanXA.join (h : PlanXA C s k w u v g) (h' : PlanXA C s k w v y z)
    (hv : u ≤ v) (hy : v ≤ y) : PlanXA C s k w u y (g+z) where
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

def PlanXA.skip (hs : ∀ r, u ≤ r → r < v → LooksXA p k .blank r) :
    PlanXA C s k w u v 0 where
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
variable {k : CoverXA} {a : Cadence} {u v y z : ℝ} {D : Band}

lemma blank_atXA (k : CoverXA) (hy : 8 ≤ y) : multiplicityXA k y = 0 := by
  simp only [multiplicityXA]
  split_ifs <;> linarith

lemma readingsXA (h : 1 ≤ y)
    (h₀ : multiplicityXA k y = a.list 0)
    (h₁ : multiplicityXA k (p.val*y) = a.list 1)
    (h₂ : multiplicityXA k ((p.val:ℝ)^2*y) = a.list 2) : LooksXA p k a y := by
  intro n
  rcases n with _|(_|(_|n))
  · simpa using h₀
  · simpa using h₁
  · exact h₂
  rw [a.after (by omega)]
  apply blank_atXA
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  calc
    (8:ℝ) ≤ 2^3*1 := by norm_num
    _ ≤ (p.val:ℝ)^((n+1+1)+1)*y := by
      have h₃ : (2:ℝ)^3 ≤ (p.val:ℝ)^((n+1+1)+1) :=
        (pow_le_pow_left₀ (by norm_num) hp 3).trans (pow_le_pow_right₀ (prime_gt p).le (by omega))
      exact mul_le_mul h₃ h zero_le_one (by positivity)
lemma idleXA (p : Nat.Primes) (hy : 8 ≤ y) : LooksXA p k .blank y := by
  intro n
  exact blank_atXA _ (hy.trans (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (prime_gt p).le)))

def PlanXA.flat (hu : 0 < u) (hv : 0 < v) (hs : ∀ r, u ≤ r → r < v → LooksXA p k a r)
    (ht : a.test C s 0 g) : PlanXA C s k 0 u v ((u⁻¹-v⁻¹)*g) := by
  let b := fun r => g * exp (-r)
  have hb : Segment (a.test C s) 0 u v b := by
    refine ⟨by unfold b; fun_prop, fun r _ => ?_⟩
    simp only [b,zero_mul,mul_assoc,exp_neg,inv_mul_cancel₀ (exp_pos _).ne',mul_one]
    exact ht
  refine (PlanXA.single hu hs hb).restrict ?_
  rw [amount,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg,
    integral_exp,exp_neg,exp_neg,exp_log hu,exp_log hv]
  exact le_of_eq (by ring)


lemma lower0XA (hp : p.val = 2) (y : ℝ) (hl : 2 ≤ y) (hh : y < 5/2) :
    LooksXA p k .four y := by
  apply readingsXA (by linarith) <;> simp only [multiplicityXA,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lower1XA (hp : p.val = 2) (y : ℝ) (hl : 5/2 ≤ y) (hh : y < 4) :
    LooksXA p k .three y := by
  apply readingsXA (by linarith) <;> simp only [multiplicityXA,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lower2XA (hp : p.val = 3) (y : ℝ) (hl : 2 ≤ y) (hh : y < 8/3) :
    LooksXA p k .three y := by
  apply readingsXA (by linarith) <;> simp only [multiplicityXA,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lower3XA (hp : p.val = 3) (y : ℝ) (hl : 8/3 ≤ y) (hh : y < 5) :
    LooksXA p k .two y := by
  apply readingsXA (by linarith) <;> simp only [multiplicityXA,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lower4XA (hp : p.val = 3) (y : ℝ) (hl : 5 ≤ y) (hh : y < 6) :
    LooksXA p k .one y := by
  apply readingsXA (by linarith) <;> simp only [multiplicityXA,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma beforeXA (hp : 5 ≤ p.val) (hl : 2 ≤ y) (he : multiplicityXA k y = a.list 0)
    (h₁ : a.list 1 = 0) (h₂ : a.list 2 = 0) : LooksXA p k a y := by
  have hp' : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  have ha : 8 ≤ p.val*y := by nlinarith
  have hb : 8 ≤ (p.val:ℝ)^2*y := ha.trans (by
    rw [sq]; gcongr; nlinarith)
  exact readingsXA (by linarith) he ((blank_atXA _ ha).trans h₁.symm)
    ((blank_atXA _ hb).trans h₂.symm)

lemma leadingXA (hp : 5 ≤ p.val) (y : ℝ) (hl : 2 ≤ y) (hh : y < 5) :
    LooksXA p k .two y :=
  beforeXA hp hl (by simp [multiplicityXA,Cadence.list,not_lt.mpr hl,hh]) rfl rfl

lemma trailingXA (hp : 5 ≤ p.val) (y : ℝ) (hl : 5 ≤ y) (hh : y < 8) :
    LooksXA p k .one y :=
  beforeXA hp (by linarith) (by
    simp [multiplicityXA,Cadence.list,not_lt.mpr (show 2 ≤ y by linarith),not_lt.mpr hl,hh]) rfl rfl

variable {f h : ℝ → ℝ}
lemma pair_foldXA (hf : Segment (Two C s) w y z f) (hh : Segment (Two C s) w 2 5 f)
    (hy : 0 < y) (hz : 0 < z) (h₁ : 2 ≤ p.val*y) (h₂ : p.val*z ≤ 5) :
    Segment (Cadence.four.test C s) w y z (fun r => f r + moved p.val f r) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨hf.1.add (moved_cont _ hf.1),fun t ht => Or.inr
    ⟨_,_,hf.2 _ ht,hh.move hp h₁ h₂ hy hz _ ht (by norm_num),?_⟩⟩
  rw [mul_div_cancel_left₀ _ hp.ne',add_mul]

lemma triple_foldXA (hf : Segment (Two C s) w y z f) (hh : Segment (One C s) w 5 8 h)
    (hy : 0 < y) (hz : 0 < z) (h₁ : 5 ≤ p.val*y) (h₂ : p.val*z ≤ 8) :
    Segment (Three C s) w y z (fun r => f r + moved p.val h r) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨hf.1.add (moved_cont _ hh.1),fun t ht => ?_⟩
  have hs := three_isolated (hf.2 _ ht) (hh.move hp h₁ h₂ hy hz _ ht (by norm_num))
  rwa [mul_div_cancel_left₀ _ hp.ne',← add_mul] at hs


def plan2XA (hp : p.val = 2) (hf : Segment (Cadence.four.test C s) w 2 (5/2) f)
    (hh : Segment (Three C s) w (5/2) 4 h) (hg : g ≤ amount 2 (5/2) f + amount (5/2) 4 h) :
    PlanXA C s k w 2 (p.val*2) g := by
  rw [hp,Nat.cast_ofNat,show (2:ℝ)*2=4 by norm_num]
  exact ((PlanXA.single (by norm_num) (lower0XA hp) hf).join
    (PlanXA.single (by norm_num) (lower1XA hp) hh) (by norm_num) (by norm_num)).restrict hg

def fold2XA (hp : p.val = 2) (hf : Segment (Two C s) w 2 5 f)
    (hh : Segment (One C s) w 5 8 h) (hg : g ≤ amount 2 5 f + amount 5 8 h) :
    PlanXA C s k w 2 (p.val*2) g := by
  have h₁ : Segment (Two C s) w 2 (5/2) f :=
    hf.inside (by norm_num) le_rfl (by norm_num) (by norm_num)
  have h₂ : Segment (Two C s) w (5/2) 4 f :=
    hf.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine plan2XA hp (pair_foldXA h₁ hf (by norm_num) (by norm_num)
    (by norm_num [hp]) (by norm_num [hp])) (triple_foldXA h₂ hh (by norm_num) (by norm_num)
    (by norm_num [hp]) (by norm_num [hp])) (hg.trans_eq ?_)
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [amount_add hf.1 (moved_cont _ hf.1),amount_move hp' (by norm_num) (by norm_num),
      amount_add hf.1 (moved_cont _ hh.1),amount_move hp' (by norm_num) (by norm_num)]
  norm_num [hp]
  linear_combination -amount_sum (u:=2) (y:=5/2) (v:=4) hf.1 - amount_sum (u:=2) (y:=4) (v:=5) hf.1

def fold3XA (hp : p.val = 3) (hf : Segment (Two C s) w 2 5 f)
    (hh : Segment (One C s) w 5 8 h) (hg : g ≤ amount 2 5 f + amount 5 8 h) :
    PlanXA C s k w 2 (p.val*2) g := by
  rw [hp,Nat.cast_ofNat,show (3:ℝ)*2=6 by norm_num]
  have h₁ : Segment (Two C s) w 2 (8/3) f :=
    hf.inside (by norm_num) le_rfl (by norm_num) (by norm_num)
  have h₂ : Segment (Two C s) w (8/3) 5 f :=
    hf.inside (by norm_num) (by norm_num) le_rfl (by norm_num)
  have h₃ : Segment (One C s) w 5 6 h :=
    hh.inside (by norm_num) le_rfl (by norm_num) (by norm_num)
  refine (((PlanXA.single (by norm_num) (lower2XA hp)
    (triple_foldXA h₁ hh (by norm_num) (by norm_num) (by norm_num [hp]) (by norm_num [hp]))).join
    (PlanXA.single (by norm_num) (lower3XA hp) h₂) (by norm_num) (by norm_num)).join
    (PlanXA.single (by norm_num) (lower4XA hp) h₃) (by norm_num) (by norm_num)).restrict
    (hg.trans_eq ?_)
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [amount_add hf.1 (moved_cont _ hh.1),amount_move hp' (by norm_num) (by norm_num)]
  norm_num [hp]
  linear_combination -amount_sum (u:=2) (y:=8/3) (v:=5) hf.1 - amount_sum (u:=5) (y:=6) (v:=8) hh.1

def fold5XA (hp : 5 ≤ p.val) (hf : Segment (Two C s) w 2 5 f)
    (hh : Segment (One C s) w 5 8 h) (hg : g ≤ amount 2 5 f + amount 5 8 h) :
    PlanXA C s k w 2 (p.val*2) g := by
  have he : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  exact (((PlanXA.single (by norm_num) (leadingXA hp) hf).join
    (PlanXA.single (by norm_num) (trailingXA hp) hh) (by norm_num) (by norm_num)).join
      (PlanXA.skip (fun y h _ => idleXA p h)) (by norm_num)
      (show (8:ℝ) ≤ p.val*2 by linarith)).restrict (by simpa using hg)

theorem PayXA.plan (h : PayXA C s k w g) : Nonempty (PlanXA C s k w 2 (p.val*2) g) := by
  cases h with
  | iso hf hh hg =>
    rcases prime_cases p with hp|hp|hp
    · exact ⟨fold2XA hp hf hh hg⟩
    · exact ⟨fold3XA hp hf hh hg⟩
    exact ⟨fold5XA hp hf hh hg⟩
  | @dyad u v g hp hu hv _ hg =>
    rw [hp,Nat.cast_ofNat,show (2:ℝ)*2=4 by norm_num]
    refine ⟨((PlanXA.flat (by norm_num) (by norm_num) (lower0XA hp)
      (C:=C) (s:=s) (g:=u) (Or.inl ⟨rfl,hu⟩)).join
      (PlanXA.flat (by norm_num) (by norm_num) (lower1XA hp) (g:=v) hv)
      (by norm_num) (by norm_num)).restrict ?_⟩
    norm_num
    linarith
  | @triad u v g hp hu hv hr _ hg =>
    rw [hp,Nat.cast_ofNat,show (3:ℝ)*2=6 by norm_num]
    refine ⟨(((PlanXA.flat (by norm_num) (by norm_num) (lower2XA hp)
      (C:=C) (s:=s) (g:=u) hu).join
      (PlanXA.flat (by norm_num) (by norm_num) (lower3XA hp) (g:=v) hv)
      (by norm_num) (by norm_num)).join
      (PlanXA.flat (by norm_num) (by norm_num) (lower4XA hp) (g:=0) hr)
      (by norm_num) (by norm_num)).restrict ?_⟩
    norm_num
    linarith

lemma LooksXA.correct (h : LooksXA p k a (Atlas.factor p l*y)) (hs : 0 < y) (hh : Atlas.factor p l*y < p.val*2)
    (n : ℕ) : multiplicityXA k (Atlas.factor p n*y) = a.pattern l n := by
  rcases lt_or_ge n l with hl|hl
  · rw [a.before_start hl]
    have hp : (p.val:ℝ) > 0 := lt_trans zero_lt_one (prime_gt p)
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le
      (show n+1 ≤ l from hl)) hs.le
    have hd : Atlas.factor p n*y < 2 := by
      rw [Atlas.factor] at hh ⊢
      rw [pow_succ] at hb
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith
    simp [multiplicityXA,hd]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Cadence.after_start,← h]
  congr 1
  rw [Atlas.factor,Atlas.factor,pow_add]; ring

end OrderTriple.Column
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
open OrderTriple.Column
variable {k : CoverXA} {a : Cadence} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}

structure DepictsXA (f : α → Band) (q : α → ℕ) (k : CoverXA) : Prop where
  val : ∀ i y, y ∈ f i → multiplicityXA k y = q i
  cover : ∀ y, 0 < multiplicityXA k y → ∃ i, y ∈ f i

lemma has_shiftXA (A : ↥M.pieces) (h : DepictsXA f q k) (n)
    (hn : 0 < multiplicityXA k (Atlas.factor v.resPrime n*A.val.lo)) :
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

lemma matches_patternXA (h : DepictsXA f q k)
    (hp : LooksXA v.resPrime k a (Atlas.lift v.resPrime l A).lo)
    (hb : (Atlas.lift v.resPrime l A).lo < v.resPrime.val*2) :
    Trace (shiftAt A) l a (patternAt A q) := by
  have he := LooksXA.correct (y:=A.val.lo) (l:=l) hp A.val.pos hb
  have hq : patternAt A q = a.pattern l ∘ shiftAt A := by
    funext i
    have hh := M.lies i ((Atlas.lift v.resPrime i.val.1 A).lo_mem)
    exact (h.val _ _ hh).symm.trans (he _)
  rw [hq]
  apply trace_of_positions _ _ (fun _ _ h => M.distinct A (Fin.ext h))
  intro n hn
  exact has_shiftXA A h _ (by rw [he,Cadence.after_start]; exact hn)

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
variable {k : CoverXA} {a : Cadence} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}
variable [IsGalois ℚ K] {C : Fontaine v.resPrime} {w g : ℝ}
    (hp : F.pivot (position x) ≠ 0)

lemma portfolioXA (hs : DepictsXA f q k) (hc : Coherent C) (hw : 0 ≤ w) (hf : F.w = w * lp v)
    (h : PayXA C (emb v 1 (F.slope (position x))) k w g)
    (hd : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j) :
    ∃ M : Mosaic v.resPrime f, Nonempty (Portfolio C M q hp g) := by
  obtain ⟨P⟩ := h.plan
  obtain ⟨m,M,hm⟩ := anchoredXA v f P.cuts hd
  let D (A : ↥M.pieces) := Atlas.lift v.resPrime m A
  have hl (A) : 2 ≤ (D A).lo :=
    hm.1.ge.trans (mul_le_mul_of_nonneg_left (M.inner' A).1 (Atlas.positive _ _).le)
  have hu (A) : (D A).hi ≤ v.resPrime.val*2 :=
    (mul_le_mul_of_nonneg_left (M.inner' A).2 (Atlas.positive _ _).le).trans hm.hi.le
  choose a b ha hb he using fun A => P.offer (D A) (hl A) (hu A) (hm.2 A)
  refine ⟨M,⟨fun A => proceeds C hp (patternAt A q) m (b A),?_,?_⟩⟩
  · intro A
    have ht := matches_patternXA (A:=A) (l:=m) hs (ha A) ((D A).lt.trans_le (hu A))
    apply marker_yield hp ht hw hf (E:=D A) le_rfl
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
The target orders fit the three available binary digits.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : CoverXA)
def shapeXA (_ : CoverXA) (i : ℕ) : ℕ :=
  if i < 1 then 0 else if i < 4 then 2 else if i < 7 then 1 else 0

lemma shape_shortXA (h : 7 ≤ i) : shapeXA c i = 0 := by
  simp only [shapeXA]; split_ifs <;> omega

lemma shape_leXA (i : ℕ) : shapeXA c i ≤ 2 := by
  simp only [shapeXA]; split_ifs <;> omega

lemma depicts_shapeXA (hN : 7 ≤ N) : DepictsXA (units N) (fun i => shapeXA c i.val) c where
  val i y hy := by
    obtain ⟨he,ht⟩ := (units_mem i).mp hy
    have h₁ := edge_iff he ht 1
    have h₂ := edge_iff he ht 4
    have h₃ := edge_iff he ht 7
    norm_num at h₁ h₂ h₃
    simp [shapeXA,Column.multiplicityXA,h₁,h₂,h₃]
  cover y hy := by
    have h : 1 ≤ y ∧ y < 8 := by
      simp only [Column.multiplicityXA] at hy
      split_ifs at hy <;> first | contradiction | exact ⟨by linarith,by linarith⟩
    apply units_cover h.1
    exact lt_of_lt_of_le h.2 ((show (8:ℝ) ≤ edge 7 by norm_num [edge]).trans
      (edge_mono.monotone hN))

lemma brightness_posXA (r : ℕ) (h : r < 7) : 1 ≤ brightness r := by
  rw [brightness,Fin.sum_univ_three]
  interval_cases r <;>
    norm_num [Pulse.count,signal_lamp,litBit,
      Carry.digit,stair,freq,edge]

lemma beam_domXA (hB : 7 ≤ B) (r : ℕ) : shapeXA c r ≤ 2 * beam B r := by
  by_cases hr : r < 7
  · rw [beam,ite_eq_left (hr.trans_le hB)]
    exact (shape_leXA c r).trans (by have := brightness_posXA r hr; omega)
  rw [shape_shortXA c (le_of_not_gt hr)]
  exact Nat.zero_le _

def targetRecipeXA (hB : 7 ≤ B) (hZ : 8*l ≤ Z) : Recipe B l Z where
  base := shapeXA c
  shift r := 2*l*beam B r - l*shapeXA c r
  away r hr := by simp [shape_shortXA c (hB.trans hr),beam,hr.not_gt]
  size r := by
    have he : l * shapeXA c r ≤ 2*l*beam B r :=
      (Nat.mul_le_mul_left l (beam_domXA c hB r)).trans_eq (by ring)
    have hv := Nat.mul_le_mul_left (2*l) (beam_le B r)
    have hw := Nat.mul_le_mul_left l (shape_leXA c r)
    rw [show shapeXA c r * (2*l) = 2*(l*shapeXA c r) by ring]
    omega

lemma target_midXA (hB : 7 ≤ B) (hZ : 8*l ≤ Z) (r : ℕ) :
    (targetRecipeXA c hB hZ).atLevel l r = 2*l*beam B r := by
  change 2*l*beam B r - l*shapeXA c r + shapeXA c r*l = _
  rw [mul_comm (shapeXA c r),Nat.sub_add_cancel]
  exact (Nat.mul_le_mul_left l (beam_domXA c hB r)).trans_eq (by ring)


end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The sums in the spectral comparison telescope to the three endpoints.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : CoverXA)

lemma sumEdge {m : ℕ} (hm : m ≤ N) (G : ℕ → ℝ) :
    ∑ i : Fin N, (if i.val < m then G i.val - G (i.val+1) else 0) = G 0-G m := by
  rw [sum_first hm (fun t => G t - G (t+1))]
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last] at *
    rw [ih]
    ring

def kernelXA (k : Bool) (i j : ℕ) :=
  if k then -hook (anchor i - anchor j) else hook (anchor i + anchor j)

lemma kernel_splitXA (k : Bool) (i j : ℕ) :
    rateEnd k i (anchor j) = kernelXA k i j-kernelXA k (i+1) j := by
  cases k <;> simp [rateEnd,endValue,kernelXA]
  ring

def diffXA (G : ℕ → ℝ) := 2*G 1-G 4-G 7

lemma lineXA (hN : 7 ≤ N) (G : ℕ → ℝ) :
    ∑ i : Fin N, bandVec (shapeXA c) N i * (G i.val - G (i.val+1)) = diffXA G := by
  let H : ℕ → Fin N → ℝ := fun m i => if i.val < m then G i.val - G (i.val+1) else 0
  have hh (m) (hm : m ≤ N) : ∑ i, H m i = G 0-G m := sumEdge hm G
  trans ∑ i : Fin N, (H 7 i+H 4 i-2*H 1 i)
  · refine sum_congr rfl (fun i _ => ?_)
    simp only [H,bandVec,shapeXA]
    split_ifs <;> first | omega | norm_num
    all_goals ring
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,hh 1 (by omega),hh 4 (by omega),hh 7 hN]
  unfold diffXA
  ring

def directXA := 4*Torus.start (anchor 1)-3*Torus.start (anchor 4)-Torus.start (anchor 7)

lemma straightXA (hN : 7 ≤ N) : straight (bandVec (shapeXA c) N) = directXA := by
  let G : ℕ → ℝ := fun i => Torus.start (anchor i)
  let H : ℕ → Fin N → ℝ := fun m i => if i.val < m then G i.val - G (i.val+1) else 0
  have hh (m) (hm : m ≤ N) : ∑ i, H m i = G 0-G m := sumEdge hm G
  trans ∑ i : Fin N, (H 7 i+3*H 4 i-4*H 1 i)
  · refine sum_congr rfl (fun i _ => ?_)
    simp only [H,G,bandVec,shapeXA]
    split_ifs <;> first | omega | norm_num
    all_goals ring
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,hh 1 (by omega),hh 4 (by omega),hh 7 hN]
  unfold directXA G
  ring

def turnXA (k : Bool) := diffXA (fun i => diffXA (kernelXA k i))

lemma bentXA (hN : 7 ≤ N) (k : Bool) : bend (bandVec (shapeXA c) N) k = turnXA k := by
  rw [bend,turnXA,← lineXA c hN (fun i => diffXA (kernelXA k i))]
  refine sum_congr rfl (fun i _ => ?_)
  have he (j : ℕ) : inc k i.val j = rateEnd k i.val (anchor j) -
      rateEnd k i.val (anchor (j+1)) := rfl
  simp_rw [mul_assoc,he]
  rw [← mul_sum,lineXA c hN (fun t => rateEnd k i.val (anchor t))]
  simp only [diffXA,kernel_splitXA]
  ring

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Computing the spectrum and the contribution of the central orders.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : CoverXA)
def diagonalXA (_ : CoverXA) := directXA - turnXA true / 2
def reflectedXA (_ : CoverXA) := -(turnXA false / 2)

lemma diagonal_subXA : diagonalXA c - reflectedXA c = 2*archXA c := by
  norm_num [diagonalXA,reflectedXA,directXA,turnXA,diffXA,kernelXA,anchor,edge,hook,
    Torus.start,Kummer.offset,Energy.archXA,Energy.same,Energy.cross,Energy.reflection,Energy.F,
    HXA,LXA,Γ]
  ring

lemma solo_valueXA (hN : 7 ≤ N) : solo (bandVec (shapeXA c) N) = diagonalXA c := by
  rw [solo,straightXA c hN,bentXA c hN,diagonalXA]

lemma duet_valueXA (hN : 7 ≤ N) : duet (bandVec (shapeXA c) N) = reflectedXA c := by
  rw [duet,bentXA c hN,reflectedXA]

end OrderTriple.Realization
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : CoverXA)
    (hB : 7 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma center_targetXA : centerOrder K (targetRecipeXA c hB hZ) N =
    cut N (((2*l : ℕ):ℝ) • beamStream K B) := by
  rw [centerOrder,mid_plate]
  funext i σ
  simp only [plate,mem_univ,ite_true,Recipe.central,target_midXA,Nat.cast_mul,cut,
    Pi.smul_apply,smul_eq_mul,beamStream]

include hn in
lemma center_costXA (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop,
      blockCost (units N) (augmented V ground hζ Q) (centerOrder K (targetRecipeXA c hB hZ) N) =
        Fintype.card Gal(K/ℚ) * (((2*l:ℕ):ℝ)^2 * traceLimit B -
          (solo ((targetRecipeXA c hB hZ).central N) + duet ((targetRecipeXA c hB hZ).central N))) := by
  filter_upwards [beam_value hζ (show 0 < B by omega) hn V] with Q hQ
  rw [blockCost,centerOrder,mid_real]
  rw [← centerOrder]
  rw [center_targetXA]
  change energy hζ _ _ ⟨N,V,Q⟩ - _ = _
  rw [energy_square,hQ]
  ring

end OrderTriple.Realization
end
