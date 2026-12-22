import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A004Basic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A013Vertical

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.MarkedArithmetic.Basic
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.MarkedArithmetic

open ArrayChowla.Levels
variable {ι κ : Type}

/-- Each slot has its own finite set of primes. Choices are fully independent,
including two slots from the same band. -/
abbrev Tuple (A : ι → Finset ℕ) := (i : ι) → ↥(A i)

def modulus [Fintype ι] {A : ι → Finset ℕ} (v : Tuple A) :=
  ∏ i, (v i:ℕ)

def primes [Fintype ι] {A : ι → Finset ℕ} (v : Tuple A) :=
  univ.image (fun i => (v i:ℕ))

def combined [Fintype ι] (A : ι → Finset ℕ) : ℝ :=
  ∏ i, Band.mass (A i)

def ρ [Fintype ι] [DecidableEq ι] (A : ι → Finset ℕ) (n : ℤ) : ℝ :=
  (combined A)⁻¹ * ∑ v : Tuple A, if (modulus v:ℤ) ∣ n then (1:ℝ) else 0

/-- Uniform slot bounds. P is a lower bound for prime sizes, U bounds
the reciprocal sums from above, H bounds their inverses and N bounds
the number of labels in one slot. -/
structure Data (A : ι → Finset ℕ) (P U H N : ℝ) : Prop where
  prime : ∀ i p, p ∈ A i → p.Prime
  minimum : ∀ i p, p ∈ A i → P ≤ p
  massPos : ∀ i, 0 < Band.mass (A i)
  massLe : ∀ i, Band.mass (A i) ≤ U
  invLe : ∀ i, (Band.mass (A i))⁻¹ ≤ H
  count : ∀ i, ((A i).card:ℝ) ≤ N
  ppos : 1 ≤ P
  upos : 0 ≤ U
  hpos : 1 ≤ H
  npos : 1 ≤ N

variable [Fintype ι] {A : ι → Finset ℕ} {P U H N : ℝ}

lemma Data.mod_pos (h : Data A P U H N) (v : Tuple A) : 0 < modulus v :=
  prod_pos fun i _ => (h.prime i _ (v i).property).pos

lemma Data.mem (h : Data A P U H N) (v : Tuple A) {p : ℕ} (hp : p ∈ primes v) :
    p.Prime ∧ P ≤ p := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact ⟨h.prime _ _ (v i).property,h.minimum _ _ (v i).property⟩

lemma Data.combined_pos (h : Data A P U H N) : 0 < combined A :=
  prod_pos fun i _ => h.massPos i

lemma Data.combined_inv_le (h : Data A P U H N) :
    (combined A)⁻¹ ≤ H ^ Fintype.card ι := by
  unfold combined
  rw [← prod_inv_distrib]
  simpa using prod_le_prod₀ (s:=univ) (f:=fun i => (Band.mass (A i))⁻¹) (g:=fun _ => H)
    (fun i _ => inv_nonneg.mpr (h.massPos i).le) (fun i _ => h.invLe i)

variable [DecidableEq ι]

lemma ρ_nonneg (A : ι → Finset ℕ) (n : ℤ) : 0 ≤ ρ A n := by
  have h : 0 ≤ combined A := prod_nonneg (fun i _ => sum_nonneg fun p _ => by positivity)
  exact mul_nonneg (inv_nonneg.mpr h) (sum_nonneg fun _ _ => by split <;> simp)

lemma sum_reciprocal (A : ι → Finset ℕ) :
    (∑ v : Tuple A, (modulus v:ℝ)⁻¹) = combined A := by
  have he (i : ι) : Band.mass (A i) = ∑ p : ↥(A i), ((p:ℕ):ℝ)⁻¹ := by
    rw [Band.mass,← sum_attach,attach_eq_univ]
    simp only [one_div]
  simp only [combined,he,modulus,Nat.cast_prod,← prod_inv_distrib]
  rw [Fintype.prod_sum]

lemma Data.tuple_count (h : Data A P U H N) :
    (Fintype.card (Tuple A):ℝ) ≤ N ^ Fintype.card ι := by
  rw [Fintype.card_pi, Nat.cast_prod]
  simpa using prod_le_prod₀ (s:=univ) (f:=fun i => ((A i).card:ℝ)) (g:=fun _ => N)
    (fun i _ => by positivity) (fun i _ => h.count i)

/-- The matrix of prime choices, flattened row by row. -/
def flatten (κ : Type) (A : ι → Finset ℕ) :
    (κ → Tuple A) ≃ Tuple (fun i : κ × ι => A i.2) where
  toFun v i := v i.1 i.2
  invFun w k i := w (k,i)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma Data.matrix (h : Data A P U H N) (κ : Type) :
    Data (fun i : κ × ι => A i.2) P U H N where
  prime i := h.prime i.2
  minimum i := h.minimum i.2
  massPos i := h.massPos i.2
  massLe i := h.massLe i.2
  invLe i := h.invLe i.2
  count i := h.count i.2
  ppos := h.ppos
  upos := h.upos
  hpos := h.hpos
  npos := h.npos

omit [DecidableEq ι] in
lemma modulus_flatten [Fintype κ] (v : κ → Tuple A) :
    modulus (flatten κ A v) = ∏ k, modulus (v k) := by
  rw [modulus,Fintype.prod_prod_type]
  rfl

end ArrayChowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Patterns
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.MarkedArithmetic

open ArrayChowla.Levels
variable {ι : Type} {P U H N : ℝ}

def exceptionalCost (R : Finset ℕ) (p : ℕ) : ℝ := if p ∈ R then 1 else (p:ℝ)⁻¹

def cost (R S : Finset ℕ) : ℝ := ∏ p ∈ S, exceptionalCost R p

lemma cost_nonneg (R S : Finset ℕ) : 0 ≤ cost R S := by
  apply prod_nonneg
  intro p _
  unfold exceptionalCost
  split <;> positivity

lemma sum_indicator_le (A S : Finset ℕ) :
    (∑ p ∈ A, if p ∈ S then (1:ℝ) else 0) ≤ S.card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_le_card (show A.filter (· ∈ S) ⊆ S from fun p hp => (mem_filter.mp hp).2)

lemma cost_insert_le (R S : Finset ℕ) (p : ℕ) :
    cost R (insert p S) ≤ (1 / (p:ℝ) + (if p ∈ S then 1 else 0) +
      (if p ∈ R then 1 else 0)) * cost R S := by
  have h0 := cost_nonneg R S
  by_cases h : p ∈ S
  · rw [insert_eq_of_mem h,ite_eq_left h]
    apply le_mul_of_one_le_left h0
    split <;> linarith only [one_div_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  · unfold cost
    rw [prod_insert h,ite_eq_right h,add_zero]
    apply mul_le_mul_of_nonneg_right _ h0
    unfold exceptionalCost
    split <;> simp [one_div,inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p)]

lemma cost_step (R S A : Finset ℕ) :
    (∑ p : ↥A, cost R (insert (p:ℕ) S)) ≤
      (Band.mass A + S.card + R.card) * cost R S := by
  calc
    _ = ∑ p ∈ A, cost R (insert p S) := by rw [← sum_attach A,attach_eq_univ]
    _ ≤ _ := by
      apply (sum_le_sum (fun p _ => cost_insert_le R S p)).trans
      rw [← sum_mul,sum_add_distrib,sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl
        (sum_indicator_le A S)) (sum_indicator_le A R)) (cost_nonneg R S)

private lemma fin_cost (R : Finset ℕ) (hU : 0 ≤ U) (k : ℕ) (A : Fin k → Finset ℕ)
    (hA : ∀ i, Band.mass (A i) ≤ U) :
    (∑ v : Tuple A, cost R (primes v)) ≤ (U+k+R.card)^k := by
  induction k with
  | zero => simp [primes,cost]
  | succ k ih =>
    let B (i : Fin k) := A i.succ
    have he (p : ↥(A 0)) (v : Tuple B) :
        primes (Fin.consEquiv (fun i => ↥(A i)) (p,v)) = insert (p:ℕ) (primes v) := by
      ext q
      simp only [primes,mem_image,mem_univ,true_and,mem_insert,Fin.consEquiv_apply]
      rw [Fin.exists_fin_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,eq_comm]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun i => ↥(A i))),Fintype.sum_prod_type,
      sum_comm]
    simp only [he]
    let C : ℝ := U+(↑(k+1:ℕ):ℝ)+R.card
    have hC : 0 ≤ C := by unfold C; positivity
    calc
      _ ≤ ∑ v : Tuple B, C * cost R (primes v) := by
        apply sum_le_sum
        intro v _
        apply (cost_step R (primes v) (A 0)).trans
        apply mul_le_mul_of_nonneg_right _ (cost_nonneg _ _)
        have hs : #(primes v) ≤ k := by
          simpa [primes] using (card_image_le (s:=univ) (f:=fun i => (v i:ℕ)))
        exact add_le_add (add_le_add (hA 0) (by exact_mod_cast Nat.le_succ_of_le hs)) le_rfl
      _ ≤ _ := by
        rw [← mul_sum,pow_succ']
        apply mul_le_mul_of_nonneg_left _ hC
        exact (ih B (fun i => hA _)).trans (pow_le_pow_left₀ (by positivity)
          (by push_cast; linarith) _)

lemma sum_cost [Fintype ι] [DecidableEq ι] (R : Finset ℕ) (A : ι → Finset ℕ)
    (hU : 0 ≤ U) (hA : ∀ i, Band.mass (A i) ≤ U) :
    (∑ v : Tuple A, cost R (primes v)) ≤ (U+Fintype.card ι+R.card)^Fintype.card ι := by
  let e := Fintype.equivFin ι
  let B (i : Fin (Fintype.card ι)) := A (e.symm i)
  let t : Tuple A ≃ Tuple B := Equiv.piCongrLeft' (fun i => ↥(A i)) e
  apply le_trans _ (fin_cost R hU _ B (fun i => hA _))
  apply le_of_eq
  apply Fintype.sum_equiv t
  intro v
  apply congrArg (cost R)
  ext p
  simp only [primes,mem_image,mem_univ,true_and]
  exact ⟨fun ⟨i,hi⟩ => ⟨e i,(congrArg (fun j => (v j:ℕ)) (e.symm_apply_apply i)).trans hi⟩,
    fun ⟨i,hi⟩ => ⟨e.symm i,hi⟩⟩

end ArrayChowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Bands
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.MarkedArithmetic

open ArrayChowla.Levels

def repeatBand (S : Finset ℕ) (k : ℕ) (_i : Fin k) := S
def bands (S T : Finset ℕ) (j l : ℕ) : Fin j ⊕ Fin l → Finset ℕ :=
  Sum.elim (fun _ => S) (fun _ => T)

lemma ρ_repeat (S : Finset ℕ) (k n : ℕ) :
    ρ (repeatBand S k) n = Band.ν S k n := by
  simp only [ρ,repeatBand,combined,modulus,prod_const,card_univ,Fintype.card_fin,
    inv_pow,Int.natCast_dvd_natCast,Band.ν,Band.count]
  rfl

variable {S T : Finset ℕ}

lemma ρ_bands (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hd : Disjoint S T)
    (j l n : ℕ) : ρ (bands S T j l) n = Band.ν S j n * Band.ν T l n := by
  let A := bands S T j l
  let e : Tuple A ≃ (Fin j → ↥S) × (Fin l → ↥T) :=
    Equiv.sumPiEquivProdPi (fun i => ↥(A i))
  have he (u : Fin j → ↥S) (v : Fin l → ↥T) :
      modulus (e.symm (u,v)) = (∏ i, (u i:ℕ)) * (∏ i, (v i:ℕ)) := by
    rw [modulus,Fintype.prod_sum_type]
    rfl
  have hc (u : Fin j → ↥S) (v : Fin l → ↥T) :
      (∏ i, (u i:ℕ)).Coprime (∏ i, (v i:ℕ)) := by
    refine Nat.Coprime.prod_left (fun i _ => Nat.Coprime.prod_right (fun k _ => ?_))
    apply (Nat.coprime_primes (hS _ (u i).property) (hT _ (v k).property)).mpr
    intro h
    exact disjoint_left.mp hd (u i).property (h.symm ▸ (v k).property)
  have hsum : (∑ v : Tuple A, if (modulus v:ℤ) ∣ n then (1:ℝ) else 0) =
      Band.count S j n * Band.count T l n := by
    rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type,Band.count,Band.count,sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [he]
    have hf : (∏ i, (u i:ℕ)) * (∏ i, (v i:ℕ)) ∣ n ↔
        (∏ i, (u i:ℕ)) ∣ n ∧ (∏ i, (v i:ℕ)) ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
        fun h => (hc u v).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [Int.natCast_dvd_natCast,hf]
    split_ifs <;> grind
  have hmass : combined A = (Band.mass S)^j * (Band.mass T)^l := by
    rw [combined,Fintype.prod_sum_type]
    simp [A,bands]
  rw [ρ,hsum,hmass,Band.ν,Band.ν,mul_inv,inv_pow,inv_pow]
  ring

lemma ρ_mark (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    ρ (repeatBand S 1) n = Band.mark S n := by rw [ρ_repeat,Band.nu_one hS]

lemma ρ_joint (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hd : Disjoint S T)
    (j n : ℕ) : ρ (bands S T j 1) n = Band.ν S j n * Band.mark T n := by
  rw [ρ_bands hS hT hd, Band.nu_one hT]

/-- Dyadic prime band with reciprocal mass at least 1/H. -/
structure BandBounds (S : Finset ℕ) (P Y H : ℝ) : Prop where
  prime : ∀ p ∈ S, p.Prime
  span : ∀ p ∈ S, Y ≤ p ∧ (p:ℝ) < 2*Y
  mass : 1 / H ≤ Band.mass S
  ppos : 1 ≤ P
  ple : P ≤ Y
  hpos : 1 ≤ H

variable {P Y Z H : ℝ}

lemma BandBounds.card (h : BandBounds S P Y H) : (S.card:ℝ) ≤ 2*Y := by
  have hsub : S ⊆ Ioc 0 ⌊2*Y⌋₊ := fun p hp => mem_Ioc.mpr
    ⟨(h.prime _ hp).pos,Nat.le_floor (h.span _ hp).2.le⟩
  have he := card_le_card hsub
  rw [Nat.card_Ioc,Nat.sub_zero] at he
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by linarith only [h.ppos,h.ple]))

lemma BandBounds.mass_le (h : BandBounds S P Y H) : Band.mass S ≤ 2 := by
  have hY : 0 < Y := by linarith only [h.ppos,h.ple]
  calc
    _ ≤ ∑ _p ∈ S, 1/Y := sum_le_sum fun p hp => one_div_le_one_div_of_le hY (h.span _ hp).1
    _ = (S.card:ℝ)/Y := by rw [sum_const,nsmul_eq_mul,one_div,div_eq_mul_inv]
    _ ≤ 2 := (div_le_iff₀ hY).mpr h.card

lemma BandBounds.mass_pos (h : BandBounds S P Y H) : 0 < Band.mass S :=
  lt_of_lt_of_le (one_div_pos.mpr (zero_lt_one.trans_le h.hpos)) h.mass

lemma BandBounds.inv_le (h : BandBounds S P Y H) : (Band.mass S)⁻¹ ≤ H := by
  have hh := inv_anti₀ (one_div_pos.mpr (zero_lt_one.trans_le h.hpos)) h.mass
  simpa using hh

lemma BandBounds.repeat (h : BandBounds S P Y H) (j : ℕ) :
    Data (repeatBand S j) P 2 H (2*Y) where
  prime _ := h.prime
  minimum _ p hp := h.ple.trans (h.span p hp).1
  massPos _ := h.mass_pos
  massLe _ := h.mass_le
  invLe _ := h.inv_le
  count _ := h.card
  ppos := h.ppos
  upos := by norm_num
  hpos := h.hpos
  npos := by linarith only [h.ppos,h.ple]

lemma BandBounds.pair (hs : BandBounds S P Y H) (ht : BandBounds T P Z H)
    (hyz : Y ≤ Z) (j l : ℕ) :
    Data (bands S T j l) P 2 H (2*Z) where
  prime i := by cases i; exact hs.prime; exact ht.prime
  minimum i p hp := by
    cases i
    · exact hs.ple.trans (hs.span p hp).1
    · exact ht.ple.trans (ht.span p hp).1
  massPos i := by cases i; exact hs.mass_pos; exact ht.mass_pos
  massLe i := by cases i; exact hs.mass_le; exact ht.mass_le
  invLe i := by cases i; exact hs.inv_le; exact ht.inv_le
  count i := by
    cases i
    · exact hs.card.trans (by linarith only [hyz])
    · exact ht.card
  ppos := hs.ppos
  upos := by norm_num
  hpos := hs.hpos
  npos := by linarith only [ht.ppos,ht.ple]

end ArrayChowla.MarkedArithmetic
end
end

-- Chowla.MarkedGraph.Basic
/-! # Finite scales and separated intervals for the marked graph -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
open ArrayChowla.Levels.Band


/-- Coordinates for the labelled graph. -/
def position (h x : ℕ) : ℝ := (x:ℝ)/(100*h)
def height (X h : ℕ) : ℝ := position h X
def width (h : ℕ) (Q : ℝ) : ℝ := h / Q
def length (X : ℕ) (Q : ℝ) : ℕ := ⌈3*X/Q⌉₊
def step (h : ℕ) (Q : ℝ) : ℕ := ⌊(h:ℝ)/(8*Q)⌋₊

structure Scale (X h : ℕ) (Q : ℝ) : Prop where
  pos : 0 < h
  one : 1 ≤ Q
  long : 8 * Q ≤ h
  small : Q ≤ height X h

structure Primes (P U : Finset ℕ) (Q : ℝ) : Prop where
  inner : ∀ p ∈ P, p.Prime
  outer : ∀ q ∈ U, q.Prime
  disjoint : Disjoint P U
  band : ∀ q ∈ U, Q ≤ q ∧ (q:ℝ) ≤ 2*Q
  nonempty : U.Nonempty

def Supported (x h : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ n, a n ≠ 0 → x ≤ n ∧ n < x+h

def UnitTest (a : ℕ → ℂ) : Prop := ∀ n, ‖a n‖ ≤ 1

structure Blocks {ι : Type*} (X h : ℕ) (z : ι → ℕ) : Prop where
  extent : ∀ i, X ≤ z i ∧ z i < 2*X
  sep : ∀ i j, i ≠ j → z i + 100*h ≤ z j ∨ z j + 100*h ≤ z i

def score {rowTag : ℕ} [σ₀ : Signal rowTag] (P U : Finset ℕ) (j h x : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico x (x+h), (F P (mark U) j n : ℂ) * f n

def weight (P U : Finset ℕ) (j n : ℕ) : ℝ := ν P j n * mark U n

def blockMass (P U : Finset ℕ) (j h x : ℕ) : ℝ :=
  ∑ n ∈ Ico x (x+h), weight P U j n

variable {ι : Type*} {X h : ℕ} {Q : ℝ} {P U : Finset ℕ}

namespace Scale
variable (a : Scale X h Q)
include a

theorem hpos : 0 < (h:ℝ) := by exact_mod_cast a.pos
theorem qpos : 0 < Q := zero_lt_one.trans_le a.one
theorem wide : 1 ≤ width h Q := (one_le_div a.qpos).mpr (by linarith only [a.long,a.one])
theorem ypos : 0 < height X h := a.qpos.trans_le a.small

theorem qh : Q * (100*h) ≤ X := (le_div_iff₀ (by have := a.hpos; positivity)).mp a.small
theorem hx : 100*h ≤ X := by
  have h₁ : (100:ℝ)*h ≤ X := (le_mul_of_one_le_left (by positivity) a.one).trans a.qh
  exact_mod_cast h₁
theorem xpos : 0 < X := (Nat.mul_pos (by decide) a.pos).trans_le a.hx
theorem qx : Q ≤ X := (le_mul_of_one_le_right a.qpos.le (by
  have h₁ : 1 ≤ (h:ℝ) := by exact_mod_cast a.pos
  linarith only [h₁])).trans a.qh

theorem step_pos : 0 < step h Q := Nat.floor_pos.mpr
  ((one_le_div (by have := a.qpos; positivity)).mpr a.long)
theorem step_le : (step h Q:ℝ)*(8*Q) ≤ h := by
  have := a.qpos
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem length_lo : 3*X ≤ Q * length X Q := by
  rw [mul_comm Q]
  exact (div_le_iff₀ a.qpos).mp (Nat.le_ceil _)
theorem length_hi : Q * length X Q ≤ 4*X := by
  have hp := a.qpos
  have h₁ := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 3*X/Q by positivity)
  have h₂ := mul_lt_mul_of_pos_right h₁ hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at h₂
  unfold length
  linarith only [h₂,a.qx]
theorem length_pos : 0 < length X Q := by
  have h₁ := a.qpos
  have h₂ := a.xpos
  exact Nat.ceil_pos.mpr (by positivity)

theorem y_width : 100 * height X h * width h Q = X / Q := by
  have := a.hpos
  unfold height position width
  field_simp

end Scale

theorem Primes.mass_pos (a : Primes P U Q) : 0 < mass U := Levels.Band.mass_pos a.outer a.nonempty
theorem Primes.mass_lo (a : Primes P U Q) (hQ : 0 < Q) :
    (U.card:ℝ) ≤ 2*Q * mass U := by
  rw [mass,mul_sum]
  apply le_trans (b := ∑ _ ∈ U, (1:ℝ)) (by simp)
  apply sum_le_sum
  intro q hq
  have h₁ := a.band _ hq
  have h₂ := hQ.trans_le h₁.1
  rw [← mul_div_assoc,mul_one]
  exact (one_le_div h₂).mpr h₁.2

end ArrayChowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Divisor
/-! # Divisor identities and a first moment without boundary error -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
open ArrayChowla.Levels.Band

variable {P U : Finset ℕ} {Q : ℝ}

theorem mass_nonneg (P : Finset ℕ) : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity

theorem nu_nonneg (P : Finset ℕ) (j n : ℕ) : 0 ≤ ν P j n :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr (mass_nonneg _)) _)
    (sum_nonneg fun _ _ => by split <;> norm_num)

theorem weight_nonneg (P U : Finset ℕ) (j n : ℕ) : 0 ≤ weight P U j n :=
  mul_nonneg (nu_nonneg ..) (mul_nonneg (inv_nonneg.mpr (mass_nonneg _))
    (sum_nonneg fun _ _ => by split <;> norm_num))

theorem Primes.nu_mul (g : Primes P U Q) {q : ℕ} (hq : q ∈ U) (j n : ℕ) :
    ν P j (q*n) = ν P j n := by
  unfold ν count
  congr 1
  apply sum_congr rfl
  intro v hv
  have hc : (∏ i, (v i:ℕ)).Coprime q := by
    apply Nat.Coprime.prod_left
    intro i _
    apply (Nat.coprime_primes (g.inner _ (v i).property) (g.outer _ hq)).mpr
    exact fun h => disjoint_left.mp g.disjoint (v i).property (h.symm ▸ hq)
  simp only [hc.dvd_mul_left]

theorem reciprocal_tuples (P : Finset ℕ) (j : ℕ) :
    (∑ v : Fin j → ↥P, (1:ℝ) / ((∏ i, (v i:ℕ):ℕ):ℝ)) = (mass P)^j := by
  simp only [Nat.cast_prod,one_div,← prod_inv_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin j => fun p : ↥P => ((p:ℕ):ℝ)⁻¹)]
  simp only [prod_const,card_univ,Fintype.card_fin,mass,one_div]
  rw [sum_coe_sort P (fun p => (p:ℝ)⁻¹)]

/-- On positive arguments the number of multiples never exceeds the
unrounded upper endpoint divided by the divisor. -/
theorem multiples_le (M : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ Ico 1 M, if d ∣ n then (1:ℝ) else 0) ≤ (M:ℝ)/d := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,le_div_iff₀ (Nat.cast_pos.mpr hd)]
  have hc : ((Ico 1 M).filter fun n => d ∣ n).card ≤ M/d := by
    apply le_trans (b := (Ioc 0 (M/d)).card) _ (by simp)
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨hn,hnd⟩ := mem_filter.mp hn
      obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₁ hnd) hd,
        Nat.div_le_div_right hn₂.le⟩
    · intro x hx y hy hxy
      exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
        ((congrArg (· * d) hxy).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  exact_mod_cast (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self _ _)

theorem nu_sum_le (hp : ∀ p ∈ P, Nat.Prime p) (j M : ℕ) :
    ∑ n ∈ Ico 1 M, ν P j n ≤ M := by
  unfold ν count
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ (mass P)⁻¹ ^ j * ∑ v : Fin j → ↥P,
          M * ((1:ℝ) / ((∏ i, (v i:ℕ):ℕ):ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr (mass_nonneg _)) _)
      apply sum_le_sum
      intro v _
      rw [← mul_div_assoc,mul_one]
      exact multiples_le _ (prod_pos fun i _ => (hp _ (v i).property).pos)
    _ ≤ M := by
      rw [← mul_sum,reciprocal_tuples,mul_left_comm,← mul_pow]
      have hm : (mass P)⁻¹ * mass P ≤ 1 := by
        by_cases hz : mass P = 0
        · simp [hz]
        rw [inv_mul_cancel₀ hz]
      have hu := mass_nonneg P
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hm)

end ArrayChowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Cofactor
/-! # Extracting one prime and applying Cauchy–Schwarz on the cofactor -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open ArrayChowla.Levels.Band


variable {P U : Finset ℕ} {Q η : ℝ} {X h j : ℕ} {A : ℕ → ℂ}

def total (P U : Finset ℕ) (j X : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico 1 (3*X), (F P (mark U) j n : ℂ) * A n

def comb (U : Finset ℕ) (A : ℕ → ℂ) (m : ℕ) : ℂ := ∑ q ∈ U, rot q * A (q*m)

def energy (M : ℕ) (w : ℕ → ℝ) (U : Finset ℕ) (A : ℕ → ℂ) : ℝ :=
  ∑ m ∈ Ico 1 M, w m * ‖comb U A m‖^2

theorem dilate_sum {B M q : ℕ} (hq : 0 < q) (hb : B ≤ q*M)
    (f : ℕ → ℂ) (hf : ∀ n, B ≤ n → f n = 0) :
    (∑ n ∈ Ico 1 B, if q ∣ n then f n else 0) = ∑ m ∈ Ico 1 M, f (q*m) := by
  calc
    _ = ∑ n ∈ Ico 1 (q*M), if q ∣ n then f n else 0 := by
      apply sum_subset (Ico_subset_Ico le_rfl hb)
      intro n hn hn'
      have h₁ := (mem_Ico.mp hn).1
      have h₂ : B ≤ n := le_of_not_gt (fun h => hn' (mem_Ico.mpr ⟨h₁,h⟩))
      simp [hf n h₂]
    _ = _ := by
      rw [← sum_filter]
      refine sum_bij' (fun n _ => n/q) (fun m _ => q*m) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn,hd⟩ := mem_filter.mp hn
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
        exact mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) hq,
          (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [mul_comm])⟩
      · intro m hm
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hq h₁,
          Nat.mul_lt_mul_of_pos_left h₂ hq⟩,dvd_mul_right _ _⟩
      · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
      · exact fun m _ => Nat.mul_div_cancel_left _ hq
      · intro n hn
        rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem marked_eq (g : Primes P U Q) (n j : ℕ) :
    (mass U:ℂ) * F P (mark U) j n =
      ∑ q ∈ U, if q ∣ n then signalAt n * (ν P j n:ℂ) else 0 := by
  have hm : mass U * mark U n = ∑ q ∈ U, if q ∣ n then (1:ℝ) else 0 := by
    rw [mark,← mul_assoc,mul_inv_cancel₀ g.mass_pos.ne',one_mul]
  rw [F, show (mass U:ℂ) * (signalAt n * mark U n * ν P j n) =
    ((mass U * mark U n:ℝ):ℂ) * (signalAt n * ν P j n) by push_cast; ring,hm]
  simp only [sum_mul,ite_mul,one_mul,zero_mul,Complex.ofReal_sum,
    apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one]

theorem cofactor (act : Acts U) (a : Scale X h Q) (g : Primes P U Q)
    (hs : ∀ n, 3*X ≤ n → A n = 0) :
    (mass U:ℂ) * total P U j X A =
      ∑ m ∈ Ico 1 (length X Q), signalAt m * ν P j m * comb U A m := by
  have hq (q : ℕ) (hq : q ∈ U) : 3*X ≤ q*length X Q := by
    exact_mod_cast a.length_lo.trans
      (mul_le_mul_of_nonneg_right (g.band q hq).1 (by positivity))
  unfold total
  simp only [mul_sum, ← mul_assoc, marked_eq g, sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  unfold comb
  simp only [mul_sum]
  rw [sum_comm (s := Ico 1 (length X Q))]
  apply sum_congr rfl
  intro q hmem
  rw [dilate_sum (g.outer q hmem).pos (hq q hmem) _
    (fun n hn => by simp [hs n hn])]
  exact sum_congr rfl fun m _ => by
    rw [act q hmem,g.nu_mul hmem]
    ring

theorem cofactor_cs (hp : ∀ p ∈ P, Nat.Prime p) (U : Finset ℕ) (j M : ℕ) (A : ℕ → ℂ) :
    ‖∑ m ∈ Ico 1 M, signalAt m * ν P j m * comb U A m‖^2 ≤
      (M:ℝ) * energy M (ν P j) U A := by
  let f (m : ℕ) := signalAt m * ν P j m * comb U A m
  have he (m : ℕ) (hm : m ∈ Ico 1 M) :
      ‖f m‖^2 ≤ ν P j m * (ν P j m * ‖comb U A m‖^2) := by
    unfold f
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg (nu_nonneg ..)]
    have h₁ := mul_le_of_le_one_left (nu_nonneg P j m) (signalAt_bound m)
    exact (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (nu_nonneg ..)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) 2).trans_eq (by ring)
  have hn (m : ℕ) (_hm : m ∈ Ico 1 M) : 0 ≤ ν P j m * ‖comb U A m‖^2 :=
    mul_nonneg (nu_nonneg ..) (sq_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    ((sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun m _ => nu_nonneg P j m) hn he).trans
      (mul_le_mul_of_nonneg_right (nu_sum_le hp j M) (sum_nonneg hn)))


/-- Normalization with no implicit constants. -/
theorem energy_lower (act : Acts U) (a : Scale X h Q) (g : Primes P U Q)
    (hs : ∀ n, 3*X ≤ n → A n = 0) (hη : 0 < η)
    (hb : η*X ≤ ‖total P U j X A‖) :
    η^2 * X * (U.card:ℝ)^2 ≤ 16*Q * energy (length X Q) (ν P j) U A := by
  let E := energy (length X Q) (ν P j) U A
  have he : 0 ≤ E :=
    sum_nonneg fun _ _ => mul_nonneg (nu_nonneg ..) (sq_nonneg _)
  have hQ := a.qpos
  have hX : 0 < (X:ℝ) := Nat.cast_pos.mpr a.xpos
  have h₁ : η*X*U.card ≤ 2*Q * (mass U * ‖total P U j X A‖) := by
    linarith only [mul_le_mul hb (g.mass_lo hQ) (by positivity) (norm_nonneg _)]
  have h₂ : (mass U * ‖total P U j X A‖)^2 ≤ length X Q * E := by
    rw [← Complex.norm_of_nonneg g.mass_pos.le, ← norm_mul, cofactor act a g hs]
    exact cofactor_cs g.inner U j _ A
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (2*Q)^2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right a.length_hi (mul_nonneg hQ.le he)
  change _ ≤ 16*Q * E
  apply le_of_mul_le_mul_left _ hX
  linarith only [h₃,h₄,h₅]

end ArrayChowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Phases
/-! # Phase alignment on a separated set of intervals -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
open ArrayChowla.Levels.Band


variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q η δ σ : ℝ}
  {X h j : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ}

def bundle (c : ι → ℂ) (f : ι → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i, c i * f i n

def phase (w : ℂ) := conj w / ‖w‖

theorem phase_unit (w : ℂ) : ‖phase w‖ ≤ 1 := by
  by_cases hw : w = 0
  · simp [phase,hw]
  rw [phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    RCLike.norm_conj,div_self (norm_ne_zero_iff.mpr hw)]

theorem phase_eq (w : ℂ) : phase w * w = ‖w‖ := by
  rw [phase,div_mul_eq_mul_div,mul_comm (conj w),Complex.mul_conj']
  by_cases hw : w = 0
  · simp [hw]
  rw [sq,mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hw)]

omit [Fintype ι] in theorem Blocks.contained (a : Scale X h Q) (b : Blocks X h z) (i : ι) :
    Ico (z i) (z i+h) ⊆ Ico 1 (3*X) := by
  have h₁ := a.hx
  have h₂ := b.extent i
  have h₃ := a.xpos
  exact Ico_subset_Ico (by omega) (by omega)

theorem Blocks.global (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ)
    {n : ℕ} (hn : bundle c f n ≠ 0) :
    X ≤ n ∧ n < 3*X := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h₁ := hf i n (right_ne_zero_of_mul hi)
  have h₂ := b.extent i
  have h₃ := a.hx
  omega

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

theorem Blocks.total_eq (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) :
    total P U j X (bundle c f) = ∑ i, c i * score P U j h (z i) (f i) := by
  unfold total bundle score
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm _ (c i)]
  apply Eq.symm
  apply sum_subset (b.contained a i)
  intro n _ hn
  have he : f i n = 0 := by
    by_contra hf'
    exact hn (mem_Ico.mpr (hf i n hf'))
  simp [he]

theorem Blocks.aligned (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      ‖total P U j X (bundle c f)‖ = ∑ i, ‖score P U j h (z i) (f i)‖ := by
  refine ⟨fun i => phase (score P U j h (z i) (f i)), fun _ => phase_unit _,?_⟩
  rw [b.total_eq a hf]
  simp only [phase_eq,← Complex.ofReal_sum]
  exact Complex.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)

theorem score_lower (a : Scale X h Q) (hδ : 0 < δ) (hσ : 0 < σ)
    (hv : δ * height X h ≤ Fintype.card ι)
    (hb : ∀ i, σ*h ≤ ‖score P U j h (z i) (f i)‖) :
    (δ*σ/100) * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖ := by
  have hh := a.hpos
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => hb i))
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (by positivity))
  unfold height position
  exact le_of_eq (by field_simp)


theorem Blocks.weighted (act : Acts U) (a : Scale X h Q) (b : Blocks X h z) (g : Primes P U Q)
    (hf : ∀ i, Supported (z i) h (f i)) (hη : 0 < η)
    (hb : η * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      η^2 * X * (U.card:ℝ)^2 ≤ 16*Q * energy (length X Q) (ν P j) U (bundle c f) := by
  obtain ⟨c,hc,he⟩ := b.aligned (P := P) (U := U) (j := j) a hf
  have hs (n : ℕ) (hn : 3*X ≤ n) : bundle c f n = 0 := by
    by_contra hz
    exact (b.global a hf c hz).2.not_ge hn
  exact ⟨c,hc,energy_lower act a g hs hη (hb.trans_eq he.symm)⟩

end ArrayChowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Window
/-! # Short cofactor windows meet at most one interval for each prime -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
open ArrayChowla.Levels.Band

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q : ℝ}
  {X h j : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ} {x q t : ℕ}

theorem Scale.step_width (a : Scale X h Q) {q : ℕ} (hq : (q:ℝ) ≤ 2*Q) :
    q * step h Q ≤ h := by
  have h₁ := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (step h Q))
  exact_mod_cast (by linarith only [h₁,a.step_le,a.hpos] :
    (q:ℝ)*step h Q ≤ h)

omit [Fintype ι] in theorem Blocks.unique (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) {d u v : ℕ} (hq : q*d ≤ h)
    {i l : ι} (hu : u < d) (hv : v < d)
    (hi : f i (q*(x+u)) ≠ 0) (hl : f l (q*(x+v)) ≠ 0) : i = l := by
  by_contra hne
  have h₁ := hf i _ hi
  have h₂ := hf l _ hl
  rw [Nat.mul_add] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left q hu.le
  have h₄ := Nat.mul_le_mul_left q hv.le
  rcases b.sep _ _ hne with h | h <;> omega

theorem Blocks.window [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) (hq : (q:ℝ) ≤ 2*Q) (x : ℕ) :
    ∃ i, ∀ u ∈ range (step h Q), bundle c f (q*(x+u)) = c i * f i (q*(x+u)) := by
  classical
  by_cases h : ∃ i, ∃ u ∈ range (step h Q), f i (q*(x+u)) ≠ 0
  · obtain ⟨i,u,hu,hi⟩ := h
    refine ⟨i,fun v hv => sum_eq_single_of_mem i (mem_univ _) ?_⟩
    intro l _ hne
    have ht : f l (q*(x+v)) = 0 := by
      by_contra hl
      exact hne (b.unique hf (a.step_width hq)
        (mem_range.mp hv) (mem_range.mp hu) hl hi)
    rw [ht,mul_zero]
  push Not at h
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact ⟨i, fun u hu => by simp [bundle, h _ u hu]⟩

theorem Blocks.early_zero (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) (hq : (q:ℝ) ≤ 2*Q)
    (ht : t < step h Q) : bundle c f (q*t) = 0 := by
  by_contra hn
  have h₁ := (b.global a hf c hn).1
  have h₂ := Nat.mul_le_mul_left q ht.le
  have h₃ := a.hx
  have h₄ := a.pos
  have h₅ := a.step_width hq
  omega

theorem Blocks.late_zero (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) (hq : Q ≤ q)
    (ht : length X Q ≤ t) : bundle c f (q*t) = 0 := by
  by_contra hn
  have h₁ := (b.global a hf c hn).2
  have h₂ := a.length_lo.trans
    (mul_le_mul hq (Nat.cast_le (α := ℝ) |>.mpr ht) (by positivity) (by positivity))
  exact h₁.not_ge (by exact_mod_cast h₂)

/-- Summing an initial segment over all offsets of a window. The zero
margins allow this exact identity even at the ends of the segment. -/
theorem sliding_eq {M d : ℕ} (F : ℕ → ℂ)
    (h₁ : ∀ t < d, F t = 0) (h₂ : ∀ t, M ≤ t → F t = 0) :
    (∑ x ∈ range M, ∑ u ∈ range d, F (x+u)) = d * ∑ t ∈ range M, F t := by
  rw [sum_comm]
  apply Eq.trans _ (show (∑ _ ∈ range d, ∑ t ∈ range M, F t) = _ by
    rw [sum_const,card_range,nsmul_eq_mul])
  refine sum_congr rfl fun u hu => ?_
  have hs := sum_Ico_eq_sum_range F u (u+M)
  rw [Nat.add_sub_cancel_left] at hs
  simp_rw [add_comm _ u]
  rw [← hs]
  have e₁ : (∑ t ∈ range u, F t) = 0 :=
    sum_eq_zero fun t ht => h₁ t ((mem_range.mp ht).trans (mem_range.mp hu))
  have e₂ : (∑ t ∈ Ico M (u+M), F t) = 0 :=
    sum_eq_zero fun t ht => h₂ t (mem_Ico.mp ht).1
  have e₃ := sum_range_add_sum_Ico F (show M ≤ u+M by omega)
  rw [e₂,add_zero] at e₃
  have e₄ := sum_range_add_sum_Ico F (show u ≤ u+M by omega)
  rw [e₁,zero_add] at e₄
  exact e₄.trans e₃.symm

def pair (A B : ℕ → ℂ) (p q t : ℕ) : ℂ := A (q*t) * conj (B (p*t))

def overlap (M : ℕ) (A B : ℕ → ℂ) (p q : ℕ) : ℂ :=
  ∑ t ∈ range M, pair A B p q t

def fluctuation (P : Finset ℕ) (j : ℕ) (A B : ℕ → ℂ) (p q t : ℕ) : ℂ :=
  ((ν P j t - 1:ℝ):ℂ) * pair A B p q t

/-- The arithmetic replacement input, requiring only products of two
individual tests on each short window. -/
def Discrepancy (P U : Finset ℕ) (j M d : ℕ) (f : ι → ℕ → ℂ) (κ : ℝ) : Prop :=
  ∀ p ∈ U, ∀ q ∈ U, ∀ i l : ℕ → ι, (∑ x ∈ range M,
    ‖∑ u ∈ range d, fluctuation P j (f (i x)) (f (l x)) p q (x+u)‖) ≤ κ * M * d

theorem Blocks.fluctuation_sum [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) {κ : ℝ}
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) {p : ℕ} (hp : p ∈ U) (hq : q ∈ U) :
    ‖∑ t ∈ range (length X Q), fluctuation P j (bundle c f) (bundle c f) p q t‖ ≤
      κ * length X Q := by
  let F := fluctuation P j (bundle c f) (bundle c f) p q
  have h₁ (t : ℕ) (ht : t < step h Q) : F t = 0 := by
    simp [F,fluctuation,pair,b.early_zero a hf c (g.band q hq).2 ht]
  have h₂ (t : ℕ) (ht : length X Q ≤ t) : F t = 0 := by
    simp [F,fluctuation,pair,b.late_zero a hf c (g.band q hq).1 ht]
  choose i hi using b.window a hf c (g.band q hq).2
  choose l hl using b.window a hf c (g.band p hp).2
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr a.step_pos)
  rw [mul_comm _ (step h Q:ℝ), ← Complex.norm_natCast (step h Q),← norm_mul,
    ← sliding_eq F h₁ h₂,Complex.norm_natCast]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (ha p hp q hq i l)
  refine sum_le_sum fun x _ => ?_
  have he : ∑ u ∈ range (step h Q), F (x+u) = c (i x) * conj (c (l x)) *
      ∑ u ∈ range (step h Q), fluctuation P j (f (i x)) (f (l x)) p q (x+u) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    unfold F fluctuation pair
    rw [hi x u hu,hl x u hu,map_mul]
    ring
  rw [he,norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (hc _))

end ArrayChowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Expansion
/-! # Expanding the cofactor square into unweighted overlap sums -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open ArrayChowla.Levels.Band


variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q : ℝ}
  {X h j M : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ} {A : ℕ → ℂ}

theorem energy_nonneg (P U : Finset ℕ) (j M : ℕ) (A : ℕ → ℂ) :
    0 ≤ energy M (ν P j) U A :=
  sum_nonneg fun _ _ => mul_nonneg (nu_nonneg ..) (sq_nonneg _)

theorem comb_pair (U : Finset ℕ) (A : ℕ → ℂ) (t : ℕ) :
    ((‖comb U A t‖^2:ℝ):ℂ) = ∑ p ∈ U, ∑ q ∈ U, rot q * conj (rot p) * pair A A p q t := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',comb,map_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun q _ => by rw [map_mul,pair]; ring

theorem energy_expand (hA : A 0 = 0) :
    (energy M (ν P j) U A:ℂ) =
      ∑ p ∈ U, ∑ q ∈ U, rot q * conj (rot p) * ((∑ t ∈ range M, fluctuation P j A A p q t) +
        overlap M A A p q) := by
  have he (m : ℕ) : ((ν P j m * ‖comb U A m‖^2:ℝ):ℂ) =
      ∑ p ∈ U, ∑ q ∈ U, rot q * conj (rot p) * (fluctuation P j A A p q m + pair A A p q m) := by
    rw [Complex.ofReal_mul,comb_pair,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by
      rw [fluctuation,Complex.ofReal_sub,Complex.ofReal_one]
      ring
  rw [energy,Complex.ofReal_sum]
  calc
    _ = ∑ m ∈ range M, ((ν P j m * ‖comb U A m‖^2:ℝ):ℂ) := by
      apply sum_subset (fun n hn => mem_range.mpr (mem_Ico.mp hn).2)
      intro n hn hn'
      have h : n = 0 := by
        by_contra hh
        exact hn' (mem_Ico.mpr ⟨Nat.pos_of_ne_zero hh,mem_range.mp hn⟩)
      simp [h,comb,hA]
    _ = _ := by
      simp only [he,overlap, ← sum_add_distrib, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm


theorem overlap_bundle (M p q : ℕ) (f : ι → ℕ → ℂ) (c : ι → ℂ)
    (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖overlap M (bundle c f) (bundle c f) p q‖ ≤
      ∑ i, ∑ l, ‖overlap M (f i) (f l) p q‖ := by
  have he : overlap M (bundle c f) (bundle c f) p q =
      ∑ i, ∑ l, c i * conj (c l) * overlap M (f i) (f l) p q := by
    simp only [overlap,pair,bundle,map_sum,sum_mul,mul_sum,map_mul]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun t _ => by ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l _
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (hc _))

def overlapSum (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) : ℝ :=
  ∑ p ∈ U, ∑ q ∈ U, ∑ i, ∑ l, ‖overlap M (f i) (f l) p q‖

theorem Blocks.erase [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) {κ : ℝ}
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    energy (length X Q) (ν P j) U (bundle c f) ≤
      κ * length X Q * (U.card:ℝ)^2 + overlapSum (length X Q) U f := by
  let M := length X Q
  let A := bundle c f
  have hz : A 0 = 0 := b.early_zero a hf c (q := 1) (by
    have h := a.one
    push_cast
    linarith) (t := 0) a.step_pos
  rw [← Complex.norm_of_nonneg (energy_nonneg ..), energy_expand hz]
  apply le_trans (b := ∑ p ∈ U, ∑ q ∈ U, (κ * M + ∑ i, ∑ l, ‖overlap M (f i) (f l) p q‖))
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro p hp
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro q hq
    rw [norm_mul,norm_mul,Complex.norm_conj,norm_rot,norm_rot,one_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add (b.fluctuation_sum a g hf ha c hc hp hq)
      (overlap_bundle _ _ _ f c hc))
  · simp only [sum_add_distrib,sum_const,nsmul_eq_mul,M,overlapSum]
    exact le_of_eq (by ring)


theorem Blocks.overlaps [Nonempty ι] (act : Acts U) (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) {κ η : ℝ} (hη : 0 < η)
    (hb : η * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖)
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (hk : 128 * κ ≤ η^2) :
    3 * η^2 * height X h * width h Q * (U.card:ℝ)^2 ≤ overlapSum (length X Q) U f := by
  obtain ⟨c,hc,he⟩ := b.weighted act a g hf hη hb
  have hQ := a.qpos
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (b.erase a g hf ha c hc) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ Q * length X Q * (U.card:ℝ)^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right a.length_hi
    (show 0 ≤ η^2 * (U.card:ℝ)^2 by positivity)
  have h₄ := (eq_div_iff hQ.ne').mp a.y_width
  apply le_of_mul_le_mul_left _ hQ
  linarith only [h₁,h₂,h₃,mul_nonneg (sq_nonneg η)
    (show 0 ≤ (X:ℝ)*(U.card:ℝ)^2 by positivity),
    congrArg (fun x : ℝ => x * η^2 * (U.card:ℝ)^2) h₄]

end ArrayChowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Selection
/-! # From a large sliding average to separated high-correlation blocks -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open ArrayChowla.Levels.Band


variable {P U : Finset ℕ} {Q ε : ℝ} {X h j : ℕ} {f : ℕ → ℕ → ℂ}

theorem norm_score {x : ℕ} (hf : UnitTest (f x)) :
    ‖score P U j h x (f x)‖ ≤ blockMass P U j h x := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  rw [norm_mul,F,mul_assoc,← Complex.ofReal_mul,mul_comm (mark U n),
    ← weight, norm_mul, Complex.norm_of_nonneg (weight_nonneg P U j n)]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (weight_nonneg ..)) (hf n)).trans
    (mul_le_of_le_one_left (weight_nonneg P U j n) (signalAt_bound n))

def Good (P U : Finset ℕ) (j h : ℕ) (f : ℕ → ℕ → ℂ) (ε : ℝ) (x : ℕ) : Prop :=
  (ε/4)*h ≤ ‖score P U j h x (f x)‖ ∧ blockMass P U j h x ≤ 2*h

open scoped Classical in
theorem score_dom {x : ℕ} (hf : UnitTest (f x)) (he : 0 < ε) :
    ‖score P U j h x (f x)‖ ≤
      (ε/4)*h + (if Good P U j h f ε x then 2*(h:ℝ) else 0) +
        2 * |blockMass P U j h x - h| := by
  have h₁ : 0 ≤ (ε/4)*h := by positivity
  have h₂ := abs_nonneg (blockMass P U j h x - h)
  split
  · next hy => linarith only [norm_score (P := P) (U := U) (j := j) (h := h) hf,hy.2,h₁,h₂]
  · next hy =>
    unfold Good at hy
    push Not at hy
    by_cases hsmall : (ε/4)*h ≤ ‖score P U j h x (f x)‖
    · linarith only [hy hsmall,norm_score (P := P) (U := U) (j := j) (h := h) hf,h₁,
        le_abs_self (blockMass P U j h x - h)]
    · linarith only [le_of_not_ge hsmall,h₂]

open scoped Classical in
theorem good_many (hh : 0 < h) (he : 0 < ε)
    (hf : ∀ x ∈ Ico X (2*X), UnitTest (f x))
    (hc : ε * X * h ≤ ∑ x ∈ Ico X (2*X), ‖score P U j h x (f x)‖)
    (hm : (∑ x ∈ Ico X (2*X), |blockMass P U j h x - h|) ≤ ε * X * h / 8) :
    (ε/4)*X ≤ (((Ico X (2*X)).filter (Good P U j h f ε)).card:ℝ) := by
  have hu := hc.trans (sum_le_sum (fun x hx => score_dom (P := P) (U := U) (j := j)
    (h := h) (hf x hx) he))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum, ← sum_filter,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.card_Ico,show 2*X-X=X by omega] at hu
  rw [← mul_sum] at hu
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hh)
  linarith only [hu,hm]

theorem residue_sep {x y k : ℕ} (hne : x ≠ y) (he : x % k = y % k) :
    x + k ≤ y ∨ y + k ≤ x := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp he)
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp he.symm)
    omega

theorem separate (hh : 0 < h) {S : Finset ℕ} (hs : S ⊆ Ico X (2*X))
    (hc : ε*X ≤ S.card) :
    ∃ V ⊆ S, ε * height X h ≤ V.card ∧ Blocks X h (fun x : V => x.val) := by
  have hh' : 0 < 100*h := Nat.mul_pos (by decide) hh
  have hm : ∀ x ∈ S, x % (100*h) ∈ range (100*h) := fun _ _ =>
    mem_range.mpr (Nat.mod_lt _ hh')
  have h₁ : (range (100*h)).card • (ε*height X h) ≤ (S.card:ℝ) := by
    rw [card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,height,position]
    apply le_trans _ hc
    exact le_of_eq (by field_simp)
  obtain ⟨r, _, hr⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm
    (nonempty_range_iff.mpr hh'.ne') h₁
  refine ⟨S.filter (fun x => x % (100*h) = r),filter_subset _ _, hr,?_,?_⟩
  · exact fun x => mem_Ico.mp (hs (mem_filter.mp x.property).1)
  · intro x y hne
    exact residue_sep (Subtype.val_injective.ne hne)
      ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm)

theorem select_blocks (hh : 0 < h) (he : 0 < ε)
    (hf : ∀ x ∈ Ico X (2*X), UnitTest (f x))
    (hc : ε * X * h ≤ ∑ x ∈ Ico X (2*X), ‖score P U j h x (f x)‖)
    (hm : (∑ x ∈ Ico X (2*X), |blockMass P U j h x - h|) ≤ ε * X * h / 8) :
    ∃ V ⊆ Ico X (2*X), (ε/4) * height X h ≤ V.card ∧
      Blocks X h (fun x : V => x.val) ∧ ∀ x ∈ V, Good P U j h f ε x := by
  classical
  obtain ⟨V,hV,hb,hz⟩ := separate hh (filter_subset _ _) (good_many hh he hf hc hm)
  exact ⟨V,hV.trans (filter_subset _ _),hb,hz,fun _ hx => (mem_filter.mp (hV hx)).2⟩

end ArrayChowla.MarkedGraph
end
end

-- Chowla.Pair.Cofactor
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Pair

open scoped ComplexConjugate BigOperators
open MarkedGraph Real

/-- A cutoff test with one periodic multiplier.  This part of the
comparison does not need information about nilmanifolds. -/
def Cutoff (h : ℕ) (r : ℝ) (u : ℕ) (f A : ℕ → ℂ) : Prop :=
  ∃ l t m : ℕ, u ≤ l ∧ l ≤ t ∧ t ≤ u+h ∧ 0 < m ∧ (m:ℝ) ≤ exp r ∧
    ∃ ψ : ℕ → ℂ, Function.Periodic ψ m ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l t then ψ n * A n else 0

/-- Dilate the two endpoints, pass to their intersection, and strip
the two multipliers at once. Both physical origins stay in their blocks. -/
theorem cofactor {h u v p q N : ℕ} {Q r w : ℝ}
    {f g A D : ℕ → ℂ} (hf : Cutoff h r u f A) (hg : Cutoff h r v g D)
    (hQ : 0 < Q) (hq : Q ≤ q) (hH : 1 ≤ width h Q)
    (hw : 0 < w) (he : w ≤ ‖overlap N f g p q‖) :
    ∃ b m n : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
      0 < m ∧ (m:ℝ) ≤ exp (2*r) ∧ 0 < n ∧ (n:ℝ) ≤ 2 * width h Q ∧
      w ≤ m * ‖∑ i ∈ range n, pair A D p q (b+m*i)‖ := by
  obtain ⟨l,t,k,hl,_,ht,hk,hk',ψ,hψ,hψ',hψf⟩ := hf
  obtain ⟨l',t',k',hl',_,ht',hK,hK',φ,hφ,hφ',hφg⟩ := hg
  let keep := fun a : ℕ => q*a ∈ Ico l t ∧ p*a ∈ Ico l' t'
  let S := (range N).filter keep
  let m := k*k'
  let χ := fun a : ℕ => ψ (q*a) * conj (φ (p*a))
  have hχ : Function.Periodic χ m := by
    intro a
    have h₁ := hψ.nat_mul (q*k') (q*a)
    have h₂ := hφ.nat_mul (p*k) (p*a)
    rw [Nat.cast_id, show q*k'*k = q*m by unfold m; ring] at h₁
    rw [Nat.cast_id, show p*k*k' = p*m by unfold m; ring] at h₂
    unfold χ
    rw [Nat.mul_add,Nat.mul_add,h₁,h₂]
  have hχ' (a : ℕ) : ‖χ a‖ ≤ 1 := by
    unfold χ
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' _)).trans (hφ' _)
  have hS (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (c : ℕ)
      (hac : a ≤ c) (hcb : c ≤ b) : c ∈ S := by
    obtain ⟨_,ha₁,ha₂⟩ := mem_filter.mp ha
    obtain ⟨hb,hb₁,hb₂⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (hcb.trans_lt (mem_range.mp hb)),
      mem_Ico.mpr ⟨(mem_Ico.mp ha₁).1.trans (Nat.mul_le_mul_left _ hac),
        (Nat.mul_le_mul_left _ hcb).trans_lt (mem_Ico.mp hb₁).2⟩,
      mem_Ico.mpr ⟨(mem_Ico.mp ha₂).1.trans (Nat.mul_le_mul_left _ hac),
        (Nat.mul_le_mul_left _ hcb).trans_lt (mem_Ico.mp hb₂).2⟩⟩
  have hsum : overlap N f g p q = ∑ i ∈ S, χ i * pair A D p q i := by
    unfold S overlap
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases h₁ : q*a ∈ Ico l t <;> by_cases h₂ : p*a ∈ Ico l' t' <;>
      simp [pair,hψf,hφg,h₁,h₂,χ]
    ring
  rw [hsum] at he
  have hm : 0 < m := Nat.mul_pos hk hK
  obtain ⟨b,n,hb,hn,hc,hs⟩ := strip hm hS hχ hχ' hw he
  have hbq := mem_Ico.mp (mem_filter.mp hb).2.1
  have hbp := mem_Ico.mp (mem_filter.mp hb).2.2
  refine ⟨b,m,n,hl.trans hbq.1,hbq.2.trans_le ht,hl'.trans hbp.1,hbp.2.trans_le ht',
    hm,?_,hn,?_,hs⟩
  · rw [show m = k*k' from rfl,Nat.cast_mul,two_mul,exp_add]
    exact mul_le_mul hk' hK' (Nat.cast_nonneg _) (exp_pos _).le
  · have hcq := (mem_Ico.mp (mem_filter.mp hc).2.1).2.trans_le ht
    have hi : q * (n-1) ≤ h := by
      have h₁ := hl.trans hbq.1
      have h₂ := Nat.mul_le_mul_left q (Nat.le_mul_of_pos_left (n-1) hm)
      rw [Nat.mul_add] at hcq
      omega
    have hz : ((n-1:ℕ):ℝ) ≤ width h Q := by
      apply (le_div_iff₀ hQ).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans (by exact_mod_cast hi)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hz
    linarith

/-- Conversion from raw edge weight to a bias on a sufficiently long
progression. The logarithmic losses include both periods. -/
theorem density {n m : ℕ} {r R H δ : ℝ} (hr : 1 ≤ r) (hR : 4*r ≤ R)
    (hδ : exp (-r) ≤ δ) (hH : 0 < H) (hm : (m:ℝ) ≤ exp (2*r))
    (hn : 0 < n) (hu : (n:ℝ) ≤ 2*H) {F : ℕ → ℂ} (hF : ∀ i, ‖F i‖ ≤ 1)
    (hh : δ * H ≤ m * ‖∑ i ∈ range n, F i‖) :
    (m:ℝ) ≤ exp R ∧ exp (-R)*H ≤ n ∧ (n:ℝ) ≤ exp R*H ∧
    exp (-R) ≤ ‖𝔼 i ∈ range n, F i‖ := by
  have h₂ : 2 ≤ exp r := by linarith [add_one_le_exp r]
  have h₃ : exp (-3*r)*H ≤ ‖∑ i ∈ range n, F i‖ := by
    apply le_of_mul_le_mul_left _ (exp_pos (2*r))
    rw [← mul_assoc,← exp_add,show 2*r + -3*r = -r by ring]
    exact (mul_le_mul_of_nonneg_right hδ hH.le).trans
      (hh.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
  refine ⟨hm.trans (exp_le_exp.mpr (by linarith)), ?_,
    hu.trans (mul_le_mul_of_nonneg_right (h₂.trans (exp_le_exp.mpr (by linarith))) hH.le),?_⟩
  · calc
      _ ≤ exp (-3*r)*H := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hH.le
      _ ≤ ‖∑ i ∈ range n, F i‖ := h₃
      _ ≤ ∑ i ∈ range n, ‖F i‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ range n, (1:ℝ) := sum_le_sum (fun i _ => hF i)
      _ = _ := by simp
  · rw [expect_eq_sum_div_card,norm_div,card_range,Complex.norm_natCast]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ exp (-R)*(exp r*H) := mul_le_mul_of_nonneg_left
        (hu.trans (mul_le_mul_of_nonneg_right h₂ hH.le)) (exp_pos _).le
      _ = exp (-R+r)*H := by rw [← mul_assoc,← exp_add]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hH.le).trans h₃

end ArrayChowla.Pair
end
end

-- Chowla.Mellin.Basic
/-! # Tests of the marked sequence on disjoint integer intervals -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace ArrayChowla.Mellin

variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
/-- The marked array at this stage. -/
def tagged (S T : Finset ℕ) (j n : ℕ) : ℂ :=
  signalAt n * (Levels.Band.ν S j n : ℂ) * (Levels.Band.mark T n : ℂ)

/-- Any family of disjoint subintervals in the observation window. -/
structure Windows {ι : Type*} (A : Finset ι) (B : ι → Finset ℕ) (X : ℝ) : Prop where
  disjoint : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j)
  convex : ∀ i ∈ A, (B i : Set ℕ).OrdConnected
  bounds : ∀ i ∈ A, ∀ n ∈ B i, X ≤ (n:ℝ) ∧ (n:ℝ) ≤ 3*X

/-- Estimate on all intervals and all characters at a given ambient scale. -/
def CharBound (ι : Type*) (S T : Finset ℕ) (j : ℕ) (X Q K τ E : ℝ) : Prop :=
  ∀ (A : Finset ι) (B : ι → Finset ℕ), Windows A B X → A.card * Q^5 ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ K → ∀ χ : DirichletCharacter ℂ q,
      (∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * χ n *
        (n:ℂ)^((τ:ℂ)*Complex.I)‖) ≤ X*E

end ArrayChowla.Mellin
end

-- Chowla.PeriodicTwists.Classes
/-! # Dividing a family of intervals by the common divisor of a residue
and its modulus

Every class, including residue zero, is reduced to a unit class. Scaling
the windows preserves their order connectivity and pairwise disjointness.
-/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators Classical

namespace ArrayChowla.PeriodicTwists
open Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {X : ℝ} {g q : ℕ}

/-- Keep just the multiples of g and then divide them by g. -/
def scaled (g : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (D.filter (g ∣ ·)).image (· / g)

theorem mem_scaled (hg : 0 < g) (D : Finset ℕ) (n : ℕ) :
    n ∈ scaled g D ↔ g*n ∈ D := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hd,hdv⟩ := mem_filter.mp hm
    rwa [Nat.mul_div_cancel' hdv]
  · intro h
    exact mem_image.mpr ⟨g*n,mem_filter.mpr ⟨h,dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ hg⟩

theorem scaled_windows (hg : 0 < g) (h : Windows A B X) :
    Windows A (fun i => scaled g (B i)) (X/g) where
  disjoint := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun n hn hm => disjoint_left.mp (h.disjoint i hi j hj hij)
      ((mem_scaled hg _ n).mp hn) ((mem_scaled hg _ n).mp hm)
  convex := by
    intro i hi
    constructor
    intro a ha b hb n hn
    apply (mem_scaled hg _ n).mpr
    exact (h.convex i hi).out ((mem_scaled hg _ a).mp ha) ((mem_scaled hg _ b).mp hb)
      ⟨Nat.mul_le_mul_left _ hn.1,Nat.mul_le_mul_left _ hn.2⟩
  bounds := by
    intro i hi n hn
    obtain ⟨hl,hu⟩ := h.bounds i hi (g*n) ((mem_scaled hg _ n).mp hn)
    rw [Nat.cast_mul] at hl hu
    have hp : (0:ℝ) < g := Nat.cast_pos.mpr hg
    rw [div_le_iff₀' hp, ← mul_div_assoc, le_div_iff₀' hp]
    exact ⟨hl,hu⟩

def residueSum (D : Finset ℕ) (q a : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ D, if a ≡ n [MOD q] then f n else 0

theorem residue_scale (D : Finset ℕ) (hg : 0 < g) (m r : ℕ) (f : ℕ → ℂ) :
    residueSum D (g*m) (g*r) f =
      residueSum (scaled g D) m r (fun n => f (g*n)) := by
  rw [residueSum,residueSum,← sum_filter,← sum_filter]
  symm
  refine sum_bij (fun n _ => g*n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hd,he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_scaled hg _ n).mp hd,he.mul_left' _⟩
  · intro n _ k _ h
    exact Nat.eq_of_mul_eq_mul_left hg h
  · intro n hn
    obtain ⟨hd,he⟩ := mem_filter.mp hn
    have hv := (he.dvd_iff (dvd_mul_right g m)).mp (dvd_mul_right g r)
    obtain ⟨k,rfl⟩ := hv
    exact ⟨k,mem_filter.mpr ⟨(mem_scaled hg _ k).mpr hd,he.mul_left_cancel' hg.ne'⟩,rfl⟩

theorem reduced_class (hq : 0 < q) (a : ℕ) :
    ∃ g m r : ℕ, 0 < g ∧ g ≤ q ∧ 0 < m ∧ m ≤ q ∧ Nat.Coprime r m ∧
      q = g*m ∧ a = g*r := by
  let g := a.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have he : g * (q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨g,q/g,a/g,hg,Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _),?_,
    Nat.div_le_self _ _,Nat.coprime_div_gcd_div_gcd hg,he.symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,mul_zero] at he
  omega

end ArrayChowla.PeriodicTwists
end
end

-- Chowla.PeriodicTwists.Characters
/-! # Uniform bounds for a fixed reduced residue

Multiply by the number of characters before taking absolute values.
After summing over all blocks, orthogonality costs no factor of the
modulus or of the number of characters. -/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators Classical

namespace ArrayChowla.PeriodicTwists

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {m r : ℕ} [NeZero m] {f : ℕ → ℂ} {R : ℝ}

theorem character_expansion (D : Finset ℕ) (hr : Nat.Coprime r m) (f : ℕ → ℂ) :
    (m.totient:ℂ) * residueSum D m r f =
      ∑ χ : DirichletCharacter ℂ m, χ (r:ZMod m)⁻¹ * ∑ n ∈ D, f n * χ n := by
  have hu := (ZMod.isUnit_iff_coprime r m).mpr hr
  unfold residueSum
  simp only [mul_sum]
  rw [sum_comm (t := D)]
  refine sum_congr rfl fun n _ => ?_
  calc
    _ = (if (r:ZMod m) = (n:ZMod m) then (m.totient:ℂ) else 0) * f n := by
      simp only [ZMod.natCast_eq_natCast_iff]
      split <;> simp
    _ = _ := by
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, sum_mul]
      exact sum_congr rfl fun χ _ => by ring

theorem residue_norm_sum_le (hr : Nat.Coprime r m)
    (hχ : ∀ χ : DirichletCharacter ℂ m,
      ∑ i ∈ A, ‖∑ n ∈ B i, f n * χ n‖ ≤ R) :
    ∑ i ∈ A, ‖residueSum (B i) m r f‖ ≤ R := by
  have hφ : (0:ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))
  have hc : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
  apply (mul_le_mul_iff_right₀ hφ).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ A, ∑ χ : DirichletCharacter ℂ m, ‖∑ n ∈ B i, f n * χ n‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [← Complex.norm_natCast, ← norm_mul, character_expansion _ hr]
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ ∑ _χ : DirichletCharacter ℂ m, R := by
      rw [sum_comm]
      exact sum_le_sum fun χ _ => hχ χ
    _ = _ := by rw [sum_const,card_univ,hc,nsmul_eq_mul]

end ArrayChowla.PeriodicTwists
end
end

-- Chowla.PeriodicTwists.Periods
/-! # Summing over the possible periods and residues

The selected period and even the multiplier may depend arbitrarily on
the individual interval. All choices are dominated by a single finite
sum of absolute values of residue class sums. -/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators Classical

namespace ArrayChowla.PeriodicTwists

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {K R : ℝ} {q : ℕ} {ψ : ℕ → ℂ} {f : ℕ → ℂ}

theorem periodic_sum (D : Finset ℕ) (f : ℕ → ℂ) (hq : 0 < q)
    (hψ : Function.Periodic ψ q) :
    (∑ n ∈ D, f n * ψ n) = ∑ a ∈ range q, residueSum D q a f * ψ a := by
  simp only [residueSum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := range q)]
  refine sum_congr rfl fun n _ => ?_
  have ha (a : ℕ) (h : a ∈ range q) : a ≡ n [MOD q] ↔ n % q = a := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp h),eq_comm]
  symm
  calc
    _ = ∑ a ∈ range q, if n % q = a then f n * ψ a else 0 := by
      refine sum_congr rfl fun a h => ?_
      simp only [ha _ h]
    _ = _ := by rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt n hq)), hψ.map_mod_nat]

theorem periodic_sum_le (D : Finset ℕ) (f : ℕ → ℂ) (hq : 0 < q)
    (hψ : Function.Periodic ψ q) (hb : ∀ n, ‖ψ n‖ ≤ 1) :
    ‖∑ n ∈ D, f n * ψ n‖ ≤ ∑ a ∈ range q, ‖residueSum D q a f‖ := by
  rw [periodic_sum D f hq hψ]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb a)

theorem aggregate_periods (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hclass : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ K → ∀ a : ℕ,
      ∑ i ∈ A, ‖residueSum (B i) q a f‖ ≤ R)
    (q : ι → ℕ) (ψ : ι → ℕ → ℂ)
    (hq : ∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K)
    (hψ : ∀ i ∈ A, Function.Periodic (ψ i) (q i))
    (hb : ∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) :
    ∑ i ∈ A, ‖∑ n ∈ B i, f n * ψ i n‖ ≤ R*K^2 := by
  let M := ⌊K⌋₊
  let J := Icc 1 M
  let F (i : ι) (q a : ℕ) := ‖residueSum (B i) q a f‖
  have hj (i : ι) (hi : i ∈ A) : q i ∈ J :=
    mem_Icc.mpr ⟨(hq i hi).1, Nat.le_floor (hq i hi).2⟩
  calc
    _ ≤ ∑ i ∈ A, ∑ r ∈ J, ∑ a ∈ range M, F i r a := by
      refine sum_le_sum fun i hi => ?_
      refine (periodic_sum_le _ _ (hq i hi).1 (hψ i hi) (hb i hi)).trans ?_
      have hn (r a : ℕ) : 0 ≤ F i r a := norm_nonneg _
      exact (sum_le_sum_of_subset_of_nonneg (range_mono (mem_Icc.mp (hj i hi)).2)
        (fun a _ _ => hn (q i) a)).trans (single_le_sum
          (fun r _ => sum_nonneg fun a _ => hn r a) (hj i hi))
    _ ≤ ∑ _r ∈ J, ∑ _a ∈ range M, R := by
      rw [sum_comm]
      refine sum_le_sum fun r hr => ?_
      rw [sum_comm]
      exact sum_le_sum fun a _ => hclass r (mem_Icc.mp hr).1
        ((Nat.cast_le.mpr (mem_Icc.mp hr).2).trans (Nat.floor_le hK)) a
    _ = R * (M:ℝ)^2 := by
      have hc : J.card = M := by rw [show J = Icc 1 M from rfl,Nat.card_Icc]; omega
      rw [sum_const,sum_const,hc,card_range,nsmul_eq_mul,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hK) _) hR

end ArrayChowla.PeriodicTwists
end
end
