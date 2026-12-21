import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.ShortPort.
-/

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Base with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace OrderTriple.Energy
open Real OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

def DLGLG : Cell := ⟨1/3,1/2,1⟩

def RGLG (_k : Cover) : ℝ := DLGLG.mass + DH.mass

lemma R_valGLG (k : Cover) : RGLG k = 7/6 := by norm_num [RGLG,Cell.mass,DLGLG,DH]

lemma mass_posGLG (k : Cover) : 0 < RGLG k := by norm_num [R_valGLG]

def archGLG (_k : Cover) := same DLGLG + same DH + cross DLGLG DH + reflection DLGLG DLGLG +
    reflection DLGLG DH + reflection DH DLGLG + reflection DH DH

lemma arch_valGLG (k : Cover) : archGLG k = (13*log 2 + 5*log 5 - 13*Γ)/12 := by
  norm_num [archGLG,same,cross,reflection,DLGLG,DH,F]
  have h4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num),two_mul]
  have h6 : log 6 = log 2 + log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  simp (disch := norm_num) only [log_div,log_one,h4,h6]
  ring

def overlapGLG (_k : Cover) (q : ℝ) := intersection DLGLG DLGLG q + intersection DH DLGLG q +
    intersection DLGLG DH q + intersection DH DH q

lemma largeGLG {q : ℝ} (k : Cover) (hq : 3 ≤ q) : overlapGLG k q = 0 := by
  have hz (a b : Cell) (ha : a.hi ≤ 1) (hb : 1/3 ≤ b.lo) : intersection a b q = 0 := by
    have hh : a.hi/q ≤ 1/3 := by
      rw [div_le_iff₀ (by linarith : 0 < q)]; linarith
    rw [intersection,max_eq_left (sub_nonpos.mpr
      ((min_le_left ..).trans (hh.trans (hb.trans (le_max_right ..))))),mul_zero]
  rw [overlapGLG,hz DLGLG DLGLG,hz DH DLGLG,hz DLGLG DH,hz DH DH] <;> norm_num [DLGLG,DH]

def contactGLG (k : Cover) (p : Nat.Primes) :=
  log p.val * (∑ᶠ i : ℕ, overlapGLG k (p.val^(i+1) : ℕ))

lemma contact_eqGLG (k : Cover) (p : Nat.Primes) :
    contactGLG k p = log p.val * (overlapGLG k p.val + overlapGLG k (p.val^2 : ℕ)) := by
  have h : Function.support (fun i : ℕ => overlapGLG k (p.val^(i+1) : ℕ)) ⊆
      (↑({0,1} : Finset ℕ) : Set ℕ) := by
    intro i hi
    by_contra hi'
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi'
    have hl : 5 ≤ p.val ^ (i+1) := calc
      5 ≤ (2:ℕ)^3 := by decide
      _ ≤ p.val ^ 3 := Nat.pow_le_pow_left p.prop.two_le _
      _ ≤ p.val ^ (i+1) := Nat.pow_le_pow_right p.prop.pos (by omega)
    have h : 3 ≤ p.val ^ (i+1) := by omega
    exact hi (largeGLG k (by exact_mod_cast h))
  rw [contactGLG,finsum_eq_sum_of_support_subset _ h]; simp


lemma supportGLG (k : Cover) : Function.support (contactGLG k) ⊆
    (↑({p₂} : Finset Nat.Primes) : Set Nat.Primes) := by
  intro p hp
  by_contra hn
  have hp₂ : p.val ≠ 2 := fun h => hn (by
    have : p = p₂ := Subtype.ext h
    simp [this])
  have hl : 3 ≤ p.val := by have := p.prop.two_le; omega
  have hl' : 3 ≤ p.val^2 := hl.trans (Nat.le_self_pow (by decide) p.val)
  apply hp
  rw [contact_eqGLG,largeGLG k (by exact_mod_cast hl),largeGLG k (by exact_mod_cast hl'),
    zero_add,mul_zero]

def CGLG (k : Cover) := ∑ᶠ p, contactGLG k p

lemma C_valGLG (k : Cover) : CGLG k = 1/3 * log 2 := by
  rw [CGLG,finsum_eq_sum_of_support_subset _ (supportGLG k),Finset.sum_singleton,contact_eqGLG]
  norm_num [p₂,overlapGLG,intersection,DLGLG,DH]
  ring

lemma total_contactGLG (K : Type) [Field K] [NumberField K] (k : Cover) :
    Total (fun v : FinPlace K => contactGLG k v.resPrime) (CGLG k) :=
  total_resPrime K (Finset.finite_toSet _ |>.subset (supportGLG k))

end OrderTriple.Energy

namespace OrderTriple
open Real Energy

def Cover.feeGLG (_k : Cover) : ℝ := (17*log 2+5*log 5-13*Γ)/28

lemma fee_eqGLG (k : Cover) : (archGLG k + CGLG k)/(2*RGLG k) = k.feeGLG := by
  rw [C_valGLG,R_valGLG,arch_valGLG,Cover.feeGLG]
  ring

lemma fee_upperGLG (k : Cover) : k.feeGLG < -0.413 := by
  unfold Cover.feeGLG
  linarith only [gamma_lower,log_two_lt_d9,log_five_lt_d9]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Pay with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Real Energy

variable {p : Nat.Primes} (F : Fontaine p) (s : ℂ_[p])

inductive PayGLG (k : Cover) : ℝ → ℝ → Prop
  | iso {w g : ℝ} {f h : ℝ → ℝ}
      (hf : Segment (Two F s) w 1 2 f) (hh : Segment (One F s) w 2 3 h)
      (hg : g ≤ amount 1 2 f + amount 2 3 h) : PayGLG k w g
  | dyad {w g : ℝ} {f h : ℝ → ℝ} (hp : p.val = 2)
      (hf : Segment (Three F s) w 1 (3/2) f)
      (hh : Segment (Two F s) w (3/2) 2 h)
      (hg : g ≤ amount 1 (3/2) f + amount (3/2) 2 h) : PayGLG k w g

def BGLG (_k : Cover) := log 2 + log 3

def scalarGLG (k : Cover) (p : Nat.Primes) := overlapGLG k p.val + overlapGLG k (p.val^2 : ℕ)

lemma scalar_nonnegGLG (k : Cover) (p : Nat.Primes) : 0 ≤ scalarGLG k p := by
  have h (a b : Cell) (q : ℝ) (ha : 0 ≤ a.order) (hb : 0 ≤ b.order) :
      0 ≤ intersection a b q :=
    mul_nonneg (mul_nonneg ha hb) (le_max_left ..)
  unfold scalarGLG overlapGLG; repeat' first | apply add_nonneg | apply h
  all_goals norm_num [DLGLG,DH]

variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]} {g w c : ℝ} {k : Cover}

lemma envelopeGLG (hs : VExact p s c) (_hc : 0 ≤ c) (hw : 0 ≤ w) (h : PayGLG F s k w g) :
    g ≤ scalarGLG k p+BGLG k/2*w ∧ g ≤ scalarGLG k p+RGLG k*c-BGLG k/2*w := by
  have hh := scalar_nonnegGLG k p
  cases h with
  | iso hf hh' hg =>
    obtain ⟨h₁,h₂⟩ := caps_two hs (by norm_num) (by norm_num) hw hf
    obtain ⟨h₃,h₄⟩ := caps_one hs (by norm_num) (by norm_num) hw hh'
    rw [BGLG,R_valGLG]
    norm_num at h₁ h₂ h₃ h₄
    constructor <;> linarith
  | dyad hp hf hh' hg =>
    obtain ⟨h₁,h₂⟩ := caps_three hs (by norm_num) (by norm_num) hw hf
    obtain ⟨h₃,h₄⟩ := caps_two hs (by norm_num) (by norm_num) hw hh'
    rw [BGLG,R_valGLG]
    norm_num [hp,scalarGLG,overlapGLG,intersection,DLGLG,DH] at h₁ h₂ h₃ h₄ ⊢
    rw [log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)] at h₁ h₂ h₃ h₄
    constructor <;> linarith

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Mass with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace OrderTriple.Quadratic
open NumberField OAI.NumberTheory.Beal.Cyclic
variable {K : Type} [Field K] [NumberField K]

structure ReadyGLG (y : Fin 2 → K) : Prop where
  cube : ∃ w : K, Shape.hex.Root w
  two : ∃ a : K, a^2 = 2
  split : ∀ [IsGalois ℚ K], Nonempty (Split (y 1 / y 0))

end OrderTriple.Quadratic

namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
variable {K : Type} [Field K] [NumberField K]

lemma penalty_nonnegGLG (A : Flag) : 0 ≤ Shape.square.penalty A := by
  rw [Shape.penalty_eq,Shape.Q_alpha]
  apply div_nonneg _ (by norm_num)
  apply log_nonneg
  rw [one_le_div Shape.square.D_pos]
  have hq : (0:ℤ) < (A.α 0)^2 + (A.α 1)^2 := by
    by_cases h : A.α 0 = 0
    · have h₁ : A.α 1 ≠ 0 := by
        intro hh
        exact A.α_ne_zero (R:=ℤ) (by ext i; fin_cases i <;> simp [h,hh])
      rw [h]; simpa using sq_pos_of_ne_zero h₁
    nlinarith [sq_pos_of_ne_zero h,sq_nonneg (A.α 1)]
  have h₁ : (1:ℝ) ≤ (A.α 0:ℝ)^2 + (A.α 1:ℝ)^2 := by
    exact_mod_cast (show 1 ≤ (A.α 0)^2 + (A.α 1)^2 by omega)
  have h₂ := Shape.square.D_sq
  norm_num [Shape.e] at h₂ ⊢
  nlinarith

end OrderTriple.Mass
end
noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Column Energy
variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : Cover} {v : FinPlace K} {w r : ℝ} {A : Flag}

lemma aligned_eqGLG {A A' : Flag} (h : Aligned A A') (y : Fin 2 → K) (v : FinPlace K) :
    depth A y v = depth A' y v ∧ Shape.square.penalty A = Shape.square.penalty A' := by
  rcases h with h|h
  · simp only [depth,Flag.cross,Shape.penalty,h,and_self]
  have he : A.cross y = -(A'.cross y) := by
    simp only [Flag.cross,h,Pi.neg_apply,Int.cast_neg]
    ring
  rw [depth,depth,he,v.abv.map_neg]
  exact ⟨rfl,by simp [Shape.penalty,h]⟩

def AcceptGLG (k : Cover) (y : Fin 2 → K) (v : FinPlace K) (w r : ℝ) (A : Flag) : Prop :=
  0 ≤ w ∧ A.pivot y ≠ 0 ∧ VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, PayGLG F (v.embedding (A.slope y)) k w
      ((r + contactGLG k v.resPrime/2)/lp v + Shape.square.penalty A*w)

lemma val_slopeGLG (hn : A.cross y ≠ 0) (hh : AcceptGLG k y v w r A) :
    VExact v.resPrime.val (v.embedding (A.slope y)) (depth A y v/lp v) := by
  obtain ⟨_,hp,hv,_⟩ := hh
  have he : ‖v.embedding (A.slope y)‖ ≤ 1 := by simpa [VBound] using hv
  rw [v.norm_embedding,Flag.slope,map_div₀,
    div_le_iff₀ (v.abv.pos hp),one_mul] at he
  have hn' : v.embedding (A.slope y) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hn hp)
  have hl : -log ‖v.embedding (A.slope y)‖ = depth A y v := by
    rw [depth,delta,v.norm_embedding,Flag.slope,map_div₀,log_div (v.abv.pos hn).ne'
      (v.abv.pos hp).ne',A.max_abv_eq,max_eq_left he]
    ring
  rw [← hl]
  exact VExact.of_log hn'

lemma local_capsGLG (hn : A.cross y ≠ 0) (h : AcceptGLG k y v w r A) :
    r ≤ contactGLG k v.resPrime/2 + Column.BGLG k/2*(w*lp v) - Shape.square.penalty A*(w*lp v) ∧
    r ≤ contactGLG k v.resPrime/2 + RGLG k*depth A y v - Column.BGLG k/2*(w*lp v) -
      Shape.square.penalty A*(w*lp v) := by
  obtain ⟨F⟩ := Jets.nonempty_fontaine v.resPrime
  have hs := (val_slopeGLG hn h).coe
  have hp := lp_pos v
  obtain ⟨hu,hv⟩ := envelopeGLG hs (hs.bound_iff.mp h.2.2.1.coe) h.1 (h.2.2.2 F)
  have he : contactGLG k v.resPrime = lp v*scalarGLG k v.resPrime := contact_eqGLG k _
  have hu' := mul_le_mul_of_nonneg_right hu hp.le
  have hv' := mul_le_mul_of_nonneg_right hv hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hu' hv'
  rw [sub_mul,add_mul,mul_assoc (RGLG k),div_mul_cancel₀ _ hp.ne'] at hv'
  rw [he] at hu' hv' ⊢
  constructor <;> linarith only [hu',hv']

end OrderTriple.Mass
end

noncomputable section
namespace OrderTriple.Mass
open Real Energy Column

lemma base_nonnegGLG (k : Cover) : 0 ≤ BGLG k := by
  rw [BGLG]
  exact add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))

lemma scalar_boundGLG (k : Cover) : CGLG k - BGLG k*RGLG k ≤ archGLG k := by
  have hΓ : Γ ≤ 2.8 := by
    have h := log_le_log (by positivity : 0 < 2*π) (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow,Nat.cast_ofNat] at h
    unfold Γ
    linarith only [h,log_two_lt_d9,eulerMascheroniConstant_lt_two_thirds]
  rw [C_valGLG,R_valGLG,BGLG,arch_valGLG]
  linarith only [hΓ,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]

end OrderTriple.Mass
end
noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Energy Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : Cover} {v : FinPlace K}

def BalancedGLG (k : Cover) (f : FinPlace K → Flag) (w : FinPlace K → ℝ) : Prop :=
  ∀ A : Flag, wsum (excess A f w) < RGLG k

lemma column_boundGLG (A : Flag) (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w : FinPlace K → ℝ} {r : ℝ}
    (h : AcceptGLG k y v (w v) r (f v)) :
    r ≤ contactGLG k v.resPrime/2 + RGLG k*depth A y v -
      (Column.BGLG k/2+Shape.square.penalty A)*excess A f w v := by
  obtain ⟨h₁,h₂⟩ := local_capsGLG (nonzero _ h₀ hi) h
  rw [excess]
  split
  next h =>
    rw [(aligned_eqGLG h y v).1,(aligned_eqGLG h y v).2]
    linarith only [h₂]
  have hw := mul_nonneg h.1 (lp_pos v).le
  linarith only [h₁,mul_nonneg (mass_posGLG k).le (depth_nonneg A (nonzero A h₀ hi) v),
    mul_nonneg (penalty_nonnegGLG A) hw, mul_nonneg (penalty_nonnegGLG (f v)) hw]

lemma unbalancedGLG (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w r : FinPlace K → ℝ} {T : ℝ}
    (hw : w.HasFiniteSupport) (hr : Total r T) (h : ∀ v, AcceptGLG k y v (w v) (r v) (f v))
    (hu : ¬BalancedGLG k f w) : T ≤ RGLG k * (ht .square y/2) + archGLG k/2 := by
  unfold BalancedGLG at hu
  push Not at hu
  obtain ⟨A,hA⟩ := hu
  have hx := total_wsum' (f:=excess A f w) (by
    filter_upwards [(total_wsum hw).eventually] with v hv
    simp [excess,hv])
  have hy : y ≠ 0 := fun e => h₀ (by rw [e]; rfl)
  obtain ⟨D,hD,hd⟩ := total_depth .square A (nonzero A h₀ hi) hy
  have hs := hr.le ((((total_contactGLG K k).div 2).add (hD.mul (RGLG k))).sub
    (hx.mul (Column.BGLG k/2 + Shape.square.penalty A))) (fun v => column_boundGLG A h₀ hi (h v))
  have hm := mul_le_mul_of_nonneg_left hd (mass_posGLG k).le
  have hp := mul_le_mul_of_nonneg_left hA
    (add_nonneg (div_nonneg (base_nonnegGLG k) (by norm_num : (0:ℝ) ≤ 2)) (penalty_nonnegGLG A))
  linarith only [scalar_boundGLG k,hs,hm,hp]

end OrderTriple.Mass
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Plan with distinct profile names.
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

def multiplicityGLG (_k : Cover) (x : ℝ) : ℕ :=
  if x < 1 then 0 else if x < 2 then 2 else if x < 3 then 1 else 0

def LooksGLG (p : Nat.Primes) (k : Cover) (a : Cadence) (r : ℝ) :=
  ∀ n, multiplicityGLG k ((p.val:ℝ)^n*r) = a.list n

structure PlanGLG (C : Fontaine p) (s : ℂ_[p]) (k : Cover) (w u v g : ℝ) where
  cuts : Finset ℝ
  meter : ℝ → ℝ
  value : g ≤ meter v - meter u
  offer (D : Band) : u ≤ D.lo → D.hi ≤ v → clear cuts D →
    ∃ (a : Cadence) (b : ℝ → ℝ), LooksGLG p k a D.lo ∧ Segment (a.test C s) w D.lo D.hi b ∧
      cash D b = meter D.hi - meter D.lo

def PlanGLG.restrict (h : PlanGLG C s k w u v g) (he : x ≤ g) : PlanGLG C s k w u v x :=
  { h with value := he.trans h.value }

def PlanGLG.single (ha : 0 < u) (hs : ∀ r, u ≤ r → r < v → LooksGLG p k a r)
    {b : ℝ → ℝ} (hb : Segment (a.test C s) w u v b) :
    PlanGLG C s k w u v (amount u v b) where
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

def PlanGLG.join (h : PlanGLG C s k w u v g) (h' : PlanGLG C s k w v y z)
    (hv : u ≤ v) (hy : v ≤ y) : PlanGLG C s k w u y (g+z) where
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

def PlanGLG.skip (hs : ∀ r, u ≤ r → r < v → LooksGLG p k .blank r) :
    PlanGLG C s k w u v 0 where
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

lemma blank_atGLG (k : Cover) (hy : 3 ≤ y) : multiplicityGLG k y = 0 := by
  cases k <;> simp only [multiplicityGLG] <;> split_ifs <;> linarith

lemma readingsGLG (h : 1 ≤ y)
    (h₀ : multiplicityGLG k y = a.list 0)
    (h₁ : multiplicityGLG k (p.val*y) = a.list 1)
    (h₂ : multiplicityGLG k ((p.val:ℝ)^2*y) = a.list 2) : LooksGLG p k a y := by
  intro n
  rcases n with _|(_|(_|n))
  · simpa using h₀
  · simpa using h₁
  · exact h₂
  rw [a.after (by omega)]
  apply blank_atGLG
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  calc
    (3:ℝ) ≤ 2^3*1 := by norm_num
    _ ≤ (p.val:ℝ)^((n+1+1)+1)*y := by
      have h₃ : (2:ℝ)^3 ≤ (p.val:ℝ)^((n+1+1)+1) :=
        (pow_le_pow_left₀ (by norm_num) hp 3).trans (pow_le_pow_right₀ (prime_gt p).le (by omega))
      exact mul_le_mul h₃ h zero_le_one (by positivity)
lemma idleGLG (p : Nat.Primes) (hy : 3 ≤ y) : LooksGLG p k .blank y := by
  intro n
  exact blank_atGLG _ (hy.trans (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (prime_gt p).le)))

lemma lookTwoLowGLG (hp : p.val = 2) (y : ℝ) (hl : 1 ≤ y) (hh : y < 3/2) :
    LooksGLG p k .three y := by
  apply readingsGLG (by linarith) <;> simp only [multiplicityGLG,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lookTwoHighGLG (hp : p.val = 2) (y : ℝ) (hl : 3/2 ≤ y) (hh : y < 2) :
    LooksGLG p k .two y := by
  apply readingsGLG (by linarith) <;> simp only [multiplicityGLG,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lookLargeGLG (hp : 3 ≤ p.val) (hl : 1 ≤ y) (he : multiplicityGLG k y = a.list 0)
    (h₁ : a.list 1 = 0) (h₂ : a.list 2 = 0) : LooksGLG p k a y := by
  have hp' : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  have hh := above hp' (by norm_num) hl
  exact readingsGLG hl he ((blank_atGLG _ hh.1).trans h₁.symm) ((blank_atGLG _ hh.2).trans h₂.symm)

lemma lookOddLowGLG (hp : 3 ≤ p.val) (y : ℝ) (hl : 1 ≤ y) (hh : y < 2) :
    LooksGLG p k .two y :=
  lookLargeGLG hp hl (by simp [multiplicityGLG,Cadence.list,not_lt.mpr hl,hh]) rfl rfl

lemma lookOddHighGLG (hp : 3 ≤ p.val) (y : ℝ) (hl : 2 ≤ y) (hh : y < 3) :
    LooksGLG p k .one y := by
  have he : 1 ≤ y := by linarith
  exact lookLargeGLG hp he
    (by simp [multiplicityGLG,Cadence.list,not_lt.mpr he,not_lt.mpr hl,hh]) rfl rfl

variable {f h : ℝ → ℝ} {b c : ℝ} {τ : ℝ → ℝ → Prop}
lemma triple_foldGLG (hf : Segment (Two C s) w y z f) (hh : Segment (One C s) w 2 3 h)
    (hy : 0 < y) (hz : 0 < z) (h₁ : 2 ≤ p.val*y) (h₂ : p.val*z ≤ 3) :
    Segment (Three C s) w y z (fun r => f r + moved p.val h r) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨hf.1.add (moved_cont _ hh.1),fun t ht => ?_⟩
  have hs := three_isolated (hf.2 _ ht) (hh.move hp h₁ h₂ hy hz _ ht (by norm_num))
  rwa [mul_div_cancel_left₀ _ hp.ne',← add_mul] at hs

def planTwoGLG (hp : p.val = 2) (hf : Segment (Three C s) w 1 (3/2) f)
    (hh : Segment (Two C s) w (3/2) 2 h)
    (hg : g ≤ amount 1 (3/2) f + amount (3/2) 2 h) :
    PlanGLG C s k w 1 p.val g := by
  rw [hp,Nat.cast_ofNat]
  exact ((PlanGLG.single zero_lt_one (lookTwoLowGLG hp) hf).join
    (PlanGLG.single (by norm_num) (lookTwoHighGLG hp) hh) (by norm_num) (by norm_num)).restrict hg

def planOddGLG (hp : 3 ≤ p.val) (hf : Segment (Two C s) w 1 2 f)
    (hh : Segment (One C s) w 2 3 h) (hg : g ≤ amount 1 2 f + amount 2 3 h) :
    PlanGLG C s k w 1 p.val g := by
  have he : (3:ℝ) ≤ p.val := by exact_mod_cast hp
  exact (((PlanGLG.single zero_lt_one (lookOddLowGLG hp) hf).join
    (PlanGLG.single (by norm_num) (lookOddHighGLG hp) hh) (by norm_num) (by norm_num)).join
      (PlanGLG.skip (fun y h _ => idleGLG p h)) (by norm_num) he).restrict (by simpa using hg)

def foldTwoGLG (hp : p.val = 2) (hf : Segment (Two C s) w 1 2 f)
    (hh : Segment (One C s) w 2 3 h) (hg : g ≤ amount 1 2 f + amount 2 3 h) :
    PlanGLG C s k w 1 p.val g := by
  have hw : Segment (Two C s) w 1 (3/2) f :=
    hf.inside zero_lt_one le_rfl (by norm_num) (by norm_num)
  refine planTwoGLG hp (triple_foldGLG hw hh zero_lt_one (by norm_num)
    (by norm_num [hp]) (by norm_num [hp]))
    (hf.inside zero_lt_one (by norm_num) le_rfl (by norm_num))
    (hg.trans_eq ?_)
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [amount_add hf.1 (moved_cont _ hh.1),amount_move hp' zero_lt_one (by norm_num)]
  norm_num [hp]
  linear_combination -amount_sum (u:=1) (y:=3/2) (v:=2) hf.1

theorem PayGLG.plan (h : PayGLG C s k w g) : Nonempty (PlanGLG C s k w 1 p.val g) := by
  cases h with
  | iso hf hh hg =>
    rcases prime_cases p with hp|hp|hp
    · exact ⟨foldTwoGLG hp hf hh hg⟩
    · exact ⟨planOddGLG (by omega) hf hh hg⟩
    exact ⟨planOddGLG (by omega) hf hh hg⟩
  | dyad hp hf hh hg => exact ⟨planTwoGLG hp hf hh hg⟩

lemma LooksGLG.correct (h : LooksGLG p k a (Atlas.factor p l*y)) (hs : 0 < y) (hh : Atlas.factor p l*y < p.val)
    (n : ℕ) : multiplicityGLG k (Atlas.factor p n*y) = a.pattern l n := by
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
    cases k <;> simp [multiplicityGLG,hd]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Cadence.after_start,← h]
  congr 1
  rw [Atlas.factor,Atlas.factor,pow_add]; ring

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Port with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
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
variable {k : Cover} {a : Cadence} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}

structure DepictsGLG (f : α → Band) (q : α → ℕ) (k : Cover) : Prop where
  val : ∀ i y, y ∈ f i → multiplicityGLG k y = q i
  cover : ∀ y, 0 < multiplicityGLG k y → ∃ i, y ∈ f i

lemma has_shiftGLG (A : ↥M.pieces) (h : DepictsGLG f q k) (n)
    (hn : 0 < multiplicityGLG k (Atlas.factor v.resPrime n*A.val.lo)) :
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

lemma matches_patternGLG (h : DepictsGLG f q k)
    (hp : LooksGLG v.resPrime k a (Atlas.lift v.resPrime l A).lo)
    (hb : (Atlas.lift v.resPrime l A).lo < v.resPrime.val) :
    Trace (shiftAt A) l a (patternAt A q) := by
  have he := LooksGLG.correct (y:=A.val.lo) (l:=l) hp A.val.pos hb
  have hq : patternAt A q = a.pattern l ∘ shiftAt A := by
    funext i
    have hh := M.lies i ((Atlas.lift v.resPrime i.val.1 A).lo_mem)
    exact (h.val _ _ hh).symm.trans (he _)
  rw [hq]
  apply trace_of_positions _ _ (fun _ _ h => M.distinct A (Fin.ext h))
  intro n hn
  exact has_shiftGLG A h _ (by rw [he,Cadence.after_start]; exact hn)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A single portfolioGLG over all base cells supplying at least the accepted payoff.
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
variable {k : Cover} {a : Cadence} {q : α → ℕ} {S : Finset ℝ} {l : ℕ}
variable [IsGalois ℚ K] {C : Fontaine v.resPrime} {w g : ℝ}
    (hp : F.pivot (position x) ≠ 0)

lemma portfolioGLG (hs : DepictsGLG f q k) (hc : Coherent C) (hw : 0 ≤ w) (hf : F.w = w * lp v)
    (h : PayGLG C (emb v 1 (F.slope (position x))) k w g)
    (hd : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j) :
    ∃ M : Mosaic v.resPrime f, Nonempty (Portfolio C M q hp g) := by
  obtain ⟨P⟩ := h.plan
  obtain ⟨m,M,hm⟩ := anchored v f P.cuts hd
  let D (A : ↥M.pieces) := Atlas.lift v.resPrime m A
  have hl (A) : 1 ≤ (D A).lo :=
    hm.1.ge.trans (mul_le_mul_of_nonneg_left (M.inner' A).1 (Atlas.positive _ _).le)
  have hu (A) : (D A).hi ≤ v.resPrime.val :=
    (mul_le_mul_of_nonneg_left (M.inner' A).2 (Atlas.positive _ _).le).trans hm.hi.le
  choose a b ha hb he using fun A => P.offer (D A) (hl A) (hu A) (hm.2 A)
  refine ⟨M,⟨fun A => proceeds C hp (patternAt A q) m (b A),?_,?_⟩⟩
  · intro A
    have ht := matches_patternGLG (A:=A) (l:=m) hs (ha A) ((D A).lt.trans_le (hu A))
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
