import Mathlib
import Conjectures.Erdos.P436.C01Levels
import Conjectures.Erdos.P436.Lattice

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.MarkedArithmetic.Collisions
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators

variable {s D : ℕ} [NeZero D]

abbrev Vertex (s : ℕ) := Fin s → Bool

@[simp] lemma card_vertex (s : ℕ) : Fintype.card (Vertex s) = 2^s := by
  simp [Vertex]

lemma cube_add {G : Type} [AddCommGroup G] (h k : Fin s → G) (ω : Vertex s) :
    cubeShift (h+k) ω = cubeShift h ω + cubeShift k ω := by
  unfold cubeShift
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  split <;> simp

lemma cube_one {G : Type} [AddCommGroup G] (i : Fin s) (t : G) (ω : Vertex s) :
    cubeShift (Pi.single i t) ω = if ω i then t else 0 := by
  unfold cubeShift
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

def clash (ω η : Vertex s) (h : Fin s → ZMod D) : ℝ :=
  if ω ≠ η ∧ cubeShift h ω = cubeShift h η then 1 else 0

lemma shift_clash {ω η : Vertex s} {i : Fin s} (hi : ω i ≠ η i) (h : Fin s → ZMod D) :
    (𝔼 t : ZMod D, clash ω η (h + Pi.single i t)) = (D:ℝ)⁻¹ := by
  have hn : ω ≠ η := fun he => hi (congrFun he i)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp only [clash,hn,ne_eq,not_false_eq_true,true_and,cube_add,cube_one]
  cases hω : ω i <;> cases hη : η i
  · exact (hi (hω.trans hη.symm)).elim
  · simp only [Bool.false_eq_true,↓reduceIte,add_zero,← sub_eq_iff_eq_add']
    simp [one_div]
  · simp only [Bool.false_eq_true,↓reduceIte,add_zero,← eq_sub_iff_add_eq']
    simp [one_div]
  · exact (hi (hω.trans hη.symm)).elim

lemma mean_translate {G B : Type} [AddCommGroup G] [Fintype G] [Fintype B] [Nonempty B]
    (f : G → ℝ) (v : B → G) (c : ℝ) (h : ∀ x, (𝔼 b, f (x + v b)) = c) :
    (𝔼 x, f x) = c := by
  have he (b : B) : (𝔼 x, f (x+v b)) = 𝔼 x, f x :=
    Fintype.expect_equiv (Equiv.addRight (v b)) (fun x => f (x+v b)) f (fun _ => rfl)
  have he' : (𝔼 b, 𝔼 x, f (x+v b)) = c := by
    rw [expect_comm]
    simp only [h,Fintype.expect_const]
  simpa only [he,Fintype.expect_const] using he'

lemma expect_clash (ω η : Vertex s) :
    (𝔼 h : Fin s → ZMod D, clash ω η h) ≤ (D:ℝ)⁻¹ := by
  by_cases he : ω = η
  · subst η
    simp [clash]
  · obtain ⟨i,hi⟩ : ∃ i, ω i ≠ η i := by
      by_contra! h
      exact he (funext h)
    exact (mean_translate (fun h : Fin s → ZMod D => clash ω η h)
      (fun t : ZMod D => Pi.single i t) _ (shift_clash hi)).le

def collisions (h : Fin s → ZMod D) : ℝ :=
  ∑ ω : Vertex s, ∑ η : Vertex s, clash ω η h

omit [NeZero D] in
lemma collisions_nonneg (h : Fin s → ZMod D) : 0 ≤ collisions h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold clash; split <;> simp

omit [NeZero D] in
lemma collision_one {h : Fin s → ZMod D} (hbad : ¬ Function.Injective (cubeShift h)) :
    1 ≤ collisions h := by
  unfold Function.Injective at hbad
  push Not at hbad
  obtain ⟨ω,η,he,hn⟩ := hbad
  have hc (ω η : Vertex s) : 0 ≤ clash ω η h := by unfold clash; split <;> simp
  exact (show 1 ≤ clash ω η h by simp [clash,hn,he]).trans
    ((single_le_sum (fun η _ => hc ω η) (mem_univ η)).trans
      (single_le_sum (fun ω _ => sum_nonneg fun η _ => hc ω η) (mem_univ ω)))

lemma expect_collisions (s D : ℕ) [NeZero D] :
    (𝔼 h : Fin s → ZMod D, collisions h) ≤ (2:ℝ)^s * (2^s * (D:ℝ)⁻¹) := by
  unfold collisions
  simp only [expect_sum_comm]
  apply (sum_le_sum (fun ω _ => sum_le_sum (fun η _ => expect_clash (D:=D) ω η))).trans
  simp

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Basic
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Chowla.Levels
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

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Patterns
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Chowla.Levels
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

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Bands
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Chowla.Levels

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

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.CRT
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

/-- Any integer translate of a complete-period count loses at most one
at either endpoint. -/
lemma abs_sum_dvd (z : ℤ) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    |(∑ i ∈ range n, if (d:ℤ) ∣ z+i then (1:ℝ) else 0) - n * (d:ℝ)⁻¹| ≤ 1 := by
  refine abs_le.mpr ⟨?_,by linarith only [Divisors.sum_shift_dvd_le z n hd]⟩
  let a := ((z - 1) % (d : ℤ)).toNat
  have h0 : 0 ≤ (z-1) % (d : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : (z-1) % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
  have ha : a < d := by unfold a; omega
  have he (i : ℕ) : (d : ℤ) ∣ z+i ↔ d ∣ a+i+1 := by
    rw [← Int.natCast_dvd_natCast, Int.natCast_add, Int.natCast_add, Int.natCast_one,
      show (a:ℤ) = (z-1) % (d:ℤ) from Int.toNat_of_nonneg h0, add_assoc]
    conv_lhs => rw [show z+(i:ℤ) = z-1+(i+1) by omega]
    rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
    conv_lhs => rw [Int.add_emod]
    conv_rhs => rw [Int.add_emod, Int.emod_emod]
  let f (j : ℕ) := if d ∣ j+1 then (1:ℝ) else 0
  have hv : ∑ i ∈ range n, f (a+i) = ∑ i ∈ range (a+n), f i := by
    rw [sum_range_add,show ∑ i ∈ range a, f i = 0 by
      simp only [f, Swap.sum_dvd, Nat.div_eq_of_lt ha,Nat.cast_zero],zero_add]
  simp only [he]
  rw [hv]
  have h := (abs_le.mp (Swap.abs_sum_dvd_sub (a+n) hd)).1
  simp only [Nat.cast_add,div_eq_mul_inv,add_mul] at h
  exact h.trans (sub_le_sub_left (le_add_of_nonneg_left (by positivity)) _)

variable {κ : Type} [Fintype κ]

def event (d : κ → ℕ) (z : κ → ℤ) (x : ℤ) : ℝ :=
  ∏ i, if (d i:ℤ) ∣ x+z i then (1:ℝ) else 0

lemma event_yes {d : κ → ℕ} {z : κ → ℤ} {x : ℤ}
    (h : ∀ i, (d i:ℤ) ∣ x+z i) : event d z x = 1 := prod_eq_one fun i _ => ite_eq_left (h i)

lemma event_no {d : κ → ℕ} {z : κ → ℤ} {x : ℤ}
    (h : ¬ ∀ i, (d i:ℤ) ∣ x+z i) : event d z x = 0 := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma event_nonneg (d : κ → ℕ) (z : κ → ℤ) (x : ℤ) :
    0 ≤ event d z x := prod_nonneg fun i _ => by split <;> simp

lemma exists_solution {d : κ → ℕ} (hd : ∀ i, 0 < d i)
    (hco : Pairwise (Function.onFun Nat.Coprime d)) (z : κ → ℤ) :
    ∃ x : ℤ, ∀ i, (d i:ℤ) ∣ x+z i := by
  let a (i : κ) := ((-z i) % (d i:ℤ)).toNat
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset a d univ
    (fun i _ => (hd i).ne') (fun _ _ _ _ h => hco h)
  refine ⟨x,?_⟩
  intro i
  have he := Int.natCast_modEq_iff.mpr (hx i (mem_univ _))
  unfold a at he
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (hd i).ne'))] at he
  simpa only [sub_neg_eq_add] using
    Int.modEq_iff_dvd.mp (he.trans (Int.mod_modEq _ _)).symm

lemma event_crt {d : κ → ℕ} (hd : ∀ i, 0 < d i)
    (hco : Pairwise (Function.onFun Nat.Coprime d)) (z : κ → ℤ) :
    ∃ r : ℤ, ∀ x, event d z x =
      if ((↑(∏ i,d i):ℤ) ∣ x-r) then (1:ℝ) else 0 := by
  obtain ⟨r,hr⟩ := exists_solution hd hco z
  refine ⟨r,?_⟩
  intro x
  by_cases h : ∀ i, (d i:ℤ) ∣ x+z i
  · rw [event_yes h,eq_comm]
    apply ite_eq_left
    rw [Nat.cast_prod]
    apply prod_dvd_of_coprime (fun i _ j _ hij => (hco hij).isCoprime)
    intro i _
    simpa only [add_sub_add_right_eq_sub] using dvd_sub (h i) (hr i)
  · rw [event_no h,eq_comm]
    apply ite_eq_right
    intro hx
    apply h
    intro i
    have hdx := (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem d (mem_univ i))).trans hx
    rw [show x+z i = x-r+(r+z i) by abel]
    exact dvd_add hdx (hr i)

lemma abs_sum_event_crt {d : κ → ℕ} (hd : ∀ i, 0 < d i)
    (hco : Pairwise (Function.onFun Nat.Coprime d)) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    |(∑ t ∈ range n, event d z (a+t)) - n * ((↑(∏ i,d i):ℝ)⁻¹)| ≤ 1 := by
  obtain ⟨r,hr⟩ := event_crt hd hco z
  simp only [hr,add_sub_right_comm a _ r]
  exact abs_sum_dvd (a-r) n (prod_pos fun i _ => hd i)

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Radical
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

variable {ι κ : Type} {P U H N : ℝ}

def rad (S : Finset ℕ) := ∏ p ∈ S,p

lemma rad_pos {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) : 0 < rad S :=
  prod_pos fun _p hp => (hs _ hp).pos

lemma rad_dvd {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) {x : ℤ}
    (h : ∀ p ∈ S, (p:ℤ) ∣ x) : (rad S:ℤ) ∣ x := by
  rw [rad,Nat.cast_prod]
  exact prod_dvd_of_coprime (s := fun p : ℕ => (p:ℤ))
    (fun p hp q hq hn => ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hn).isCoprime) h

lemma cost_bound (R S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    (rad S:ℝ)⁻¹ ≤ cost R S := by
  rw [rad,Nat.cast_prod,← prod_inv_distrib]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp
  unfold exceptionalCost
  split
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast (hs p hp).pos)
  · exact le_rfl

lemma cost_saving (R S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    {p : ℕ} (hpr : p ∈ R) (hp : p ∈ S) (hl : P ≤ p) (hp0 : 0 < P) :
    (rad S:ℝ)⁻¹ ≤ P⁻¹ * cost R S := by
  have he : rad S = p*rad (S.erase p) := (mul_prod_erase _ _ hp).symm
  have hc : cost R S = cost R (S.erase p) := by
    unfold cost
    rw [← mul_prod_erase S _ hp,show exceptionalCost R p = 1 from ite_eq_left hpr,one_mul]
  rw [he,hc,Nat.cast_mul,mul_inv]
  exact mul_le_mul (inv_anti₀ hp0 hl)
    (cost_bound _ _ (fun q hq => hs _ (mem_of_mem_erase hq))) (by positivity) (by positivity)

variable [Fintype ι] {A : ι → Finset ℕ}

lemma Data.rad_mod (h : Data A P U H N) (v : Tuple A) :
    rad (primes v) ∣ modulus v := by
  apply Int.natCast_dvd_natCast.mp
  apply rad_dvd (fun p hp => (h.mem v hp).1)
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun i => (v i:ℕ)) hi)

lemma Data.repeated (h : Data A P U H N) (v : Tuple A) {i j : ι} (hne : i ≠ j)
    (he : (v i:ℕ) = v j) :
    (v i:ℕ) * rad (primes v) ∣ modulus v := by
  classical
  have ha : rad (primes v) ∣ ∏ k ∈ univ.erase i, (v k:ℕ) := by
    apply Int.natCast_dvd_natCast.mp
    apply rad_dvd (fun p hp => (h.mem v hp).1)
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    apply Int.natCast_dvd_natCast.mpr
    by_cases hki : k = i
    · rw [hki,he]
      exact dvd_prod_of_mem (fun k => (v k:ℕ)) (mem_erase.mpr ⟨hne.symm,mem_univ _⟩)
    · exact dvd_prod_of_mem (fun k => (v k:ℕ)) (mem_erase.mpr ⟨hki,hk⟩)
  rw [modulus,← mul_prod_erase _ _ (mem_univ i)]
  exact mul_dvd_mul_left _ ha

lemma Data.repeated_saving (h : Data A P U H N) (R : Finset ℕ) (v : Tuple A)
    {i j : ι} (hne : i ≠ j) (he : (v i:ℕ) = v j) :
    (modulus v:ℝ)⁻¹ ≤ P⁻¹ * cost R (primes v) := by
  have hp : 0 < P := zero_lt_one.trans_le h.ppos
  have hv : 0 < (v i:ℕ) * rad (primes v) :=
    Nat.mul_pos (h.prime i _ (v i).property).pos (rad_pos (fun p hp => (h.mem v hp).1))
  have hle := Nat.le_of_dvd (h.mod_pos v) (h.repeated v hne he)
  apply (inv_anti₀ (Nat.cast_pos.mpr hv) (Nat.cast_le.mpr hle)).trans
  rw [Nat.cast_mul,mul_inv]
  exact mul_le_mul (inv_anti₀ hp (h.minimum i _ (v i).property))
    (cost_bound _ _ (fun p hp => (h.mem v hp).1)) (by positivity) (by positivity)

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Scales
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- A high moment can absorb the detector loss before taking any limit.
Here r is the number of cube vertices and q bounds the log detector cost. -/
structure Scales (M D r k : ℕ) (p q : ℝ) : Prop where
  pbig : 8 ≤ p
  qbig : p ≤ q
  vertex : 1 ≤ r
  moment : 4*(r:ℝ)*q ≤ p*k
  group : 0 < D
  ratio : (D:ℝ) ≤ M * exp q

variable {M D r k : ℕ} {p q : ℝ}

lemma Scales.p_pos (h : Scales M D r k p q) : 0 < p := by linarith only [h.pbig]
lemma Scales.q_pos (h : Scales M D r k p q) : 0 < q := h.p_pos.trans_le h.qbig
lemma Scales.pq (h : Scales M D r k p q) : p ≤ (r:ℝ)*q :=
  h.qbig.trans (le_mul_of_one_le_left h.q_pos.le (by exact_mod_cast h.vertex))

lemma Scales.low (h : Scales M D r k p q) :
    exp (p/2)*exp (-p) + (exp (-q))^r ≤ 2*exp (-p/16) := by
  rw [← exp_add,← exp_nat_mul,two_mul]
  exact add_le_add (exp_le_exp.mpr (by linarith only [h.p_pos]))
    (exp_le_exp.mpr (by linarith only [h.pq,h.p_pos]))

lemma Scales.tail (h : Scales M D r k p q) :
    exp (p*k/4) ≤ (exp (-q))^r * (exp (p/2))^k := by
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [h.moment]

lemma Scales.detector (h : Scales M D r k p q) :
    exp (-2*q) ≤ ((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)) := by
  have hD := h.group
  have hA : 3 ≤ exp (p/2) := by linarith only [h.pbig,add_one_le_exp (p/2)]
  have hM : exp (-q) ≤ (M:ℝ)/D := by
    rw [exp_neg,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
    exact h.ratio
  rw [show -2*q = -q + -q by ring,exp_add]
  apply mul_le_mul hM _ (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hA (exp_pos (-q)).le]

lemma Scales.rpos (h : Scales M D r k p q) :
    0 < ((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)) := (exp_pos _).trans_le h.detector

lemma Scales.recombine (h : Scales M D r k p q) {n W Y G : ℝ} (hn : 0 ≤ n)
    (hw : W ≤ n * exp (p/16)) (hy : Y ≤ n * exp (p*k/8))
    (hg : G ≤ n * exp (-4*r*q)) :
    n*(exp (p/2)*exp (-p) + (exp (-q))^r) + exp (-p/8)*W +
      (exp (-p/8))⁻¹ * (((exp (-q))^r * (exp (p/2))^k)⁻¹*Y +
      ((((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)))^r)⁻¹*G) ≤
      5*n*exp (-p/16) := by
  have h₁ := mul_le_mul_of_nonneg_left h.low hn
  have h₂ : exp (-p/8)*W ≤ n * exp (-p/16) := by
    apply (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans
    rw [mul_left_comm,← exp_add,show -p/8+p/16 = -p/16 by ring]
  have h₃ : (exp (-p/8))⁻¹ * (((exp (-q))^r * (exp (p/2))^k)⁻¹*Y) ≤ n * exp (-p/16) := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy
      (show 0 ≤ ((exp (-q))^r * (exp (p/2))^k)⁻¹ by positivity))
      (show 0 ≤ (exp (-p/8))⁻¹ by positivity)).trans
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ (exp_pos _) h.tail)
        (show 0 ≤ n * exp (p*k/8) by positivity)) (by positivity)).trans
    rw [mul_left_comm _ n, mul_left_comm _ n,← exp_neg,← exp_neg,← exp_add,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [h.moment,h.pq,h.p_pos])) hn
  have h₄ : (exp (-p/8))⁻¹ *
      (((((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)))^r)⁻¹*G) ≤ n*exp (-p/16) := by
    have hp := h.rpos
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
      (show 0 ≤ ((((M:ℝ)/D) * (exp (p/2)*exp (-q)-2*exp (-q)))^r)⁻¹ by positivity))
      (show 0 ≤ (exp (-p/8))⁻¹ by positivity)).trans
    have hstep := pow_le_pow_left₀ (exp_pos _).le h.detector r
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hstep)
        (show 0 ≤ n * exp (-4*r*q) by positivity)) (by positivity)).trans
    rw [mul_left_comm _ n,mul_left_comm _ n,← exp_nat_mul,← exp_neg,← exp_neg,
      ← exp_add,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [h.pq,h.p_pos])) hn
  rw [mul_add (exp (-p/8))⁻¹]
  linarith only [h₁,h₂,h₃,h₄]

end Chowla.MarkedArithmetic
end
end

-- Chowla.Subdirect.Lower
/-! # Horizontal obstructions for proper projections of nilpotent Lie algebras -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

/-- The m-th lower central term, indexed from zero. -/
abbrev layer (L : Type*) [LieRing L] [LieAlgebra ℚ L] (m : ℕ) : LieIdeal ℚ L :=
  lowerCentralSeries ℚ L L m

/-- The commutator subspace. -/
abbrev comm (L : Type*) [LieRing L] [LieAlgebra ℚ L] : Submodule ℚ L :=
  (layer L 1).toSubmodule

/-- The horizontal functionals are exactly the annihilator of the
    commutator subspace. -/
def Horizontal (χ : L →ₗ[ℚ] ℚ) : Prop := ∀ x y : L, χ ⁅x,y⁆ = 0

theorem bracket_mem {n : ℕ} (x : L) {y : L} (hy : y ∈ layer L n) :
    ⁅x,y⁆ ∈ layer L (n+1) := by
  rw [layer, lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hy

theorem mem_comm (x y : L) : ⁅x,y⁆ ∈ comm L :=
  bracket_mem x (show y ∈ layer L 0 from LieSubmodule.mem_top _)

theorem layer_le {U : Submodule ℚ L} {n : ℕ}
    (h : ∀ x y : L, y ∈ layer L n → ⁅x,y⁆ ∈ U) :
    (layer L (n+1)).toSubmodule ≤ U := by
  rw [layer, lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
    Submodule.span_le]
  rintro _ ⟨x,_,y,hy,rfl⟩
  exact h x y hy

theorem comm_le {U : Submodule ℚ L} (h : ∀ x y : L, ⁅x,y⁆ ∈ U) :
    comm L ≤ U := layer_le (n := 0) (fun x y _ => h x y)

theorem horizontal_iff (χ : L →ₗ[ℚ] ℚ) :
    Horizontal χ ↔ comm L ≤ LinearMap.ker χ :=
  ⟨fun h => comm_le (fun x y => h x y), fun h x y => h (mem_comm x y)⟩

theorem subalgebra_supplement (A : LieSubalgebra ℚ L)
    (h : A.toSubmodule ⊔ comm L = ⊤) (n : ℕ) :
    A.toSubmodule ⊔ (layer L n).toSubmodule = ⊤ := by
  induction n with
  | zero => simp [layer, LieSubmodule.top_toSubmodule]
  | succ n ih =>
    apply top_unique
    rw [← h]
    refine sup_le le_sup_left (comm_le ?_)
    intro x y
    have hx : x ∈ A.toSubmodule ⊔ (layer L n).toSubmodule := by rw [ih]; trivial
    have hy : y ∈ A.toSubmodule ⊔ (layer L n).toSubmodule := by rw [ih]; trivial
    obtain ⟨a,ha,u,hu,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b,hb,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    refine Submodule.mem_sup.mpr ⟨⁅a,b⁆, A.lie_mem ha hb, ⁅u,b⁆ + ⁅a+u,v⁆, ?_, ?_⟩
    · apply Submodule.add_mem
      · have hbr := bracket_mem b (show u ∈ layer L n from hu)
        rw [← lie_skew u b]
        exact Submodule.neg_mem _ hbr
      · exact bracket_mem (n := n) _ hv
    · simp only [lie_add, add_lie, add_assoc]

theorem subalgebra_eq_top (hnil : layer L s = ⊥) (A : LieSubalgebra ℚ L)
    (h : A.toSubmodule ⊔ comm L = ⊤) : A = ⊤ := by
  have hu := subalgebra_supplement A h s
  rw [hnil, LieSubmodule.bot_toSubmodule, sup_bot_eq] at hu
  exact top_unique fun x _ => show x ∈ A.toSubmodule by rw [hu]; trivial

theorem separating_form (U : Submodule ℚ L) (hU : U ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ U ≤ LinearMap.ker χ := by
  have h : U.dualAnnihilator ≠ ⊥ := mt Submodule.dualAnnihilator_eq_bot_iff.mp hU
  obtain ⟨χ,hχ,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨χ,hne,fun x hx => (Submodule.mem_dualAnnihilator _).mp hχ x hx⟩

theorem proper_obstruction (hnil : layer L s = ⊥) (A : LieSubalgebra ℚ L) (ha : A ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Horizontal χ ∧ ∀ x ∈ A, χ x = 0 := by
  obtain ⟨χ,hχ,hker⟩ := separating_form (A.toSubmodule ⊔ comm L)
    (fun h => ha (subalgebra_eq_top hnil A h))
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
  exact ⟨χ,hχ,(horizontal_iff χ).mpr h₂,fun _ hx => h₁ hx⟩

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Kernel
/-! # Detecting the one-sided center from a nonzero kernel -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule LieAlgebra

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

/-- A subspace stable under bracketing and missing the full one-dimensional
    center must vanish. This induction starts at the last central layer
    and does not require a choice of a flag of ideals. -/
theorem zero_of_missing_center (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (P : L → Prop) (hsmul : ∀ c : ℚ, ∀ x, P x → P (c • x))
    (hbr : ∀ x y : L, P x → P ⁅y,x⁆)
    (h : ¬ ∀ z ∈ center ℚ L, P z) :
    ∀ x, P x → x = 0 := by
  suffices h₀ : ∀ x ∈ layer L 0, P x → x = 0 from
    fun x hx => h₀ x (LieSubmodule.mem_top _) hx
  refine Nat.decreasingInduction (motive := fun n _ => ∀ x ∈ layer L n, P x → x = 0)
    ?_ ?_ (Nat.zero_le s)
  · intro n _ ih x hx hp
    have hc : x ∈ center ℚ L := fun y => ih _ (bracket_mem y hx) (hbr x y hp)
    by_contra hne
    apply h
    intro z hz
    have hx' : (⟨x,hc⟩ : center ℚ L) ≠ 0 := fun he => hne (congrArg Subtype.val he)
    obtain ⟨c,he⟩ := exists_smul_eq_of_finrank_eq_one hd hx' ⟨z,hz⟩
    have he' : c • x = z := congrArg Subtype.val he
    exact he' ▸ hsmul c x hp
  · rw [hnil]
    exact fun x hx _ => (LieSubmodule.mem_bot x).mp hx

variable (K : LieSubalgebra ℚ (L × L))

/-- Projection of the given Lie subalgebra to the first factor. -/
def left : K →ₗ⁅ℚ⁆ L := (LieHom.fst ℚ L L).comp K.incl

/-- Projection to the second factor. -/
def right : K →ₗ⁅ℚ⁆ L := (LieHom.snd ℚ L L).comp K.incl

@[simp] theorem left_apply (u : K) : left K u = u.val.1 := rfl

@[simp] theorem right_apply (u : K) : right K u = u.val.2 := rfl

def LeftCenter : Prop := ∀ z ∈ center ℚ L, (z,0) ∈ K

def RightCenter : Prop := ∀ z ∈ center ℚ L, (0,z) ∈ K

theorem right_injective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : Function.Surjective (left K)) (h : ¬ LeftCenter K) :
    Function.Injective (right K) := by
  have h₀ : ∀ x, (x,0) ∈ K → x = 0 := by
    refine zero_of_missing_center hnil hd (fun x => (x,0) ∈ K) ?_ ?_ h
    · intro c x hx
      simpa only [Prod.smul_mk, smul_zero] using K.smul_mem c hx
    · intro x y hx
      obtain ⟨u,rfl⟩ := hL y
      simpa only [left_apply, LieAlgebra.Prod.bracket_apply, lie_zero] using K.lie_mem u.property hx
  intro a b he
  have he' : a.val.2 = b.val.2 := he
  refine Subtype.ext (Prod.ext (sub_eq_zero.mp (h₀ _ ?_)) he')
  simpa only [Prod.mk_sub_mk, he', sub_self] using
    K.sub_mem (show (a.val.1,a.val.2) ∈ K from a.property)
      (show (b.val.1,b.val.2) ∈ K from b.property)

theorem left_injective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hR : Function.Surjective (right K)) (h : ¬ RightCenter K) :
    Function.Injective (left K) := by
  have h₀ : ∀ x, (0,x) ∈ K → x = 0 := by
    refine zero_of_missing_center hnil hd (fun x => (0,x) ∈ K) ?_ ?_ h
    · intro c x hx
      simpa only [Prod.smul_mk, smul_zero] using K.smul_mem c hx
    · intro x y hx
      obtain ⟨u,rfl⟩ := hR y
      simpa only [right_apply, LieAlgebra.Prod.bracket_apply, lie_zero] using K.lie_mem u.property hx
  intro a b he
  have he' : a.val.1 = b.val.1 := he
  refine Subtype.ext (Prod.ext he' (sub_eq_zero.mp (h₀ _ ?_)))
  simpa only [Prod.mk_sub_mk, he', sub_self] using
    K.sub_mem (show (a.val.1,a.val.2) ∈ K from a.property)
      (show (b.val.1,b.val.2) ∈ K from b.property)

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Graph
/-! # The obstruction trichotomy and the rational graph -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule LieAlgebra

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

variable {K : LieSubalgebra ℚ (L × L)}

/-- The automorphism sends the second projection to the first. -/
def Graph (K : LieSubalgebra ℚ (L × L)) (φ : L ≃ₗ⁅ℚ⁆ L) : Prop :=
  ∀ x y, (x,y) ∈ K ↔ x = φ y

theorem graph_of_surjective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : Function.Surjective (left K)) (hR : Function.Surjective (right K))
    (hl : ¬ LeftCenter K) (hr : ¬ RightCenter K) :
    ∃ φ : L ≃ₗ⁅ℚ⁆ L, Graph K φ := by
  let e := LieEquiv.ofBijective (left K) ⟨left_injective K hnil hd hR hr,hL⟩
  let d := LieEquiv.ofBijective (right K) ⟨right_injective K hnil hd hL hl,hR⟩
  refine ⟨d.symm.trans e,?_⟩
  intro x y
  constructor
  · intro hxy
    let u : K := ⟨(x,y),hxy⟩
    change e u = e (d.symm (d u))
    rw [d.symm_apply_apply]
  · intro he
    have h1 : (d.symm y).val.1 = x := he.symm
    have h2 : (d.symm y).val.2 = y := d.apply_symm_apply y
    rw [← show (d.symm y).val = (x,y) from Prod.ext h1 h2]
    exact (d.symm y).property

theorem Graph.unique {φ ψ : L ≃ₗ⁅ℚ⁆ L} (hφ : Graph K φ) (hψ : Graph K ψ) : φ = ψ := by
  apply LieEquiv.ext
  intro y
  exact (hψ _ _).mp ((hφ _ _).mpr rfl)

theorem surjective_of_abelianization {M : Type*} [LieRing M] [LieAlgebra ℚ M]
    (hnil : layer L s = ⊥) (g : M →ₗ⁅ℚ⁆ L) (h : g.range.toSubmodule ⊔ comm L = ⊤) :
    Function.Surjective g := by
  intro x
  exact (g.mem_range x).mp (by rw [subalgebra_eq_top hnil g.range h]; trivial)

theorem graph_of_abelianization (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : (left K).range.toSubmodule ⊔ comm L = ⊤)
    (hR : (right K).range.toSubmodule ⊔ comm L = ⊤)
    (hl : ¬ LeftCenter K) (hr : ¬ RightCenter K) :
    ∃ φ : L ≃ₗ⁅ℚ⁆ L, Graph K φ :=
  graph_of_surjective hnil hd (surjective_of_abelianization hnil _ hL)
    (surjective_of_abelianization hnil _ hR) hl hr

/-- A horizontal form killing one of the two projected subalgebras. -/
def Obstruction (K : LieSubalgebra ℚ (L × L)) (χ : L →ₗ[ℚ] ℚ) : Prop :=
  χ ≠ 0 ∧ Horizontal χ ∧
    ((∀ x y, (x,y) ∈ K → χ x = 0) ∨ (∀ x y, (x,y) ∈ K → χ y = 0))

theorem choices (hnil : layer L s = ⊥) (hd : Module.finrank ℚ (center ℚ L) = 1)
    (K : LieSubalgebra ℚ (L × L)) :
    (∃ χ, Obstruction K χ) ∨ LeftCenter K ∨ RightCenter K ∨ ∃ φ, Graph K φ := by
  by_cases hL : (left K).range.toSubmodule ⊔ comm L = ⊤
  · by_cases hR : (right K).range.toSubmodule ⊔ comm L = ⊤
    · right
      by_cases hl : LeftCenter K
      · exact Or.inl hl
      right
      by_cases hr : RightCenter K
      · exact Or.inl hr
      exact Or.inr (graph_of_abelianization hnil hd hL hR hl hr)
    obtain ⟨χ,hχ,hker⟩ := separating_form _ hR
    obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
    exact Or.inl ⟨χ,hχ,(horizontal_iff χ).mpr h₂,Or.inr
      (fun x y hxy => h₁ ((right K).mem_range_self ⟨(x,y),hxy⟩))⟩
  obtain ⟨χ,hχ,hker⟩ := separating_form _ hL
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
  exact Or.inl ⟨χ,hχ,(horizontal_iff χ).mpr h₂,Or.inl
    (fun x y hxy => h₁ ((left K).mem_range_self ⟨(x,y),hxy⟩))⟩

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.RealForm
/-! # Real extension of horizontal functionals -/

noncomputable section

noncomputable section

open scoped TensorProduct
namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- Real-linear extension of a rational functional. -/
def realForm (χ : L →ₗ[ℚ] ℚ) : (ℝ ⊗[ℚ] L) →ₗ[ℝ] ℝ :=
  (TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ).toLinearMap.comp (χ.baseChange ℝ)

@[simp] theorem realForm_tmul (χ : L →ₗ[ℚ] ℚ) (r : ℝ) (x : L) :
    realForm χ (r ⊗ₜ[ℚ] x) = r * χ x := by
  change χ x • r = _
  rw [Rat.smul_def, mul_comm]

theorem realForm_lie {χ : L →ₗ[ℚ] ℚ} (h : Horizontal χ) (x y : ℝ ⊗[ℚ] L) :
    realForm χ ⁅x,y⁆ = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | tmul t y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, realForm_tmul, h, Rat.cast_zero, mul_zero]
    | add y z hy hz => rw [lie_add, map_add, hy, hz, add_zero]
  | add x y hx hy => rw [add_lie, map_add, hx, hy, add_zero]

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.RealGraph
/-! # Rational choices after extending scalars to the real numbers -/

noncomputable section

noncomputable section

open scoped TensorProduct
open OAI.Erdos3
namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {K : LieSubalgebra ℚ (L × L)}
  {χ : L →ₗ[ℚ] ℚ} {φ : L ≃ₗ⁅ℚ⁆ L}

theorem LeftCenter.real_mem (h : LeftCenter K) (r : ℝ) {z : L}
    (hz : z ∈ LieAlgebra.center ℚ L) :
    r • rationalLieInclusion (z,(0:L)) ∈ realificationLieSubalgebra K :=
  (realificationLieSubalgebra K).smul_mem r
    ((rational_inclusion_mem_realificationLieSubalgebra_iff K _).mpr (h z hz))

theorem RightCenter.real_mem (h : RightCenter K) (r : ℝ) {z : L}
    (hz : z ∈ LieAlgebra.center ℚ L) :
    r • rationalLieInclusion ((0:L),z) ∈ realificationLieSubalgebra K :=
  (realificationLieSubalgebra K).smul_mem r
    ((rational_inclusion_mem_realificationLieSubalgebra_iff K _).mpr (h z hz))

theorem realForm_zero_of_zero (π : L × L →ₗ⁅ℚ⁆ L) (h : ∀ x ∈ K, χ (π x) = 0)
    (x : ℝ ⊗[ℚ] (L × L)) (hx : x ∈ realificationLieSubalgebra K) :
    realForm χ (realificationLieHom π x) = 0 := by
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    change realForm χ (r ⊗ₜ[ℚ] π x.val) = 0
    rw [realForm_tmul, h _ x.property, Rat.cast_zero, mul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]

theorem Obstruction.real_zero (h : Obstruction K χ) :
    (∀ x ∈ realificationLieSubalgebra K,
      realForm χ (realificationLieHom (LieHom.fst ℚ L L) x) = 0) ∨
    (∀ x ∈ realificationLieSubalgebra K,
      realForm χ (realificationLieHom (LieHom.snd ℚ L L) x) = 0) := by
  rcases h.2.2 with hl | hr
  · exact Or.inl (realForm_zero_of_zero _ (fun x hx => hl _ _ hx))
  · exact Or.inr (realForm_zero_of_zero _ (fun x hx => hr _ _ hx))

theorem Graph.real_eq (h : Graph K φ) {x : ℝ ⊗[ℚ] (L × L)}
    (hx : x ∈ realificationLieSubalgebra K) :
    realificationLieHom (LieHom.fst ℚ L L) x =
      realificationLieHom φ.toLieHom (realificationLieHom (LieHom.snd ℚ L L) x) := by
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    exact congrArg (fun z => r ⊗ₜ[ℚ] z) ((h x.val.1 x.val.2).mp x.property)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable {s t : ℕ} {hnil : layer L s = ⊥} {hnil₂ : layer (L × L) t = ⊥}

open NilpotentLieBCHGroup

theorem Graph.group_eq (h : Graph K φ)
    {x : NilpotentLieBCHGroup (ℝ ⊗[ℚ] (L × L)) t (realification_lowerCentralSeries_eq_bot hnil₂)}
    (hx : x ∈ realificationSubgroup (hnil := hnil₂) K) :
    realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.fst ℚ L L) x =
      realificationMap (hnil := hnil) (hM := hnil) φ.toLieHom
        (realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.snd ℚ L L) x) :=
  NilpotentLieBCHGroup.ext (h.real_eq (x := x.coord) hx)

/-- After comparison on the subgroup, all dependence on the original
    factors can be absorbed into a single left and right error. -/
theorem graph_factorization {G : Type*} [Group G] (ψ : G →* G) (u v : G) (h : G)
    (u' v' : G) :
    u * ψ h * v = (u * ψ u'⁻¹) * ψ (u' * h * v') * (ψ v'⁻¹ * v) := by
  simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

theorem Graph.factor (h : Graph K φ)
    (u x v : NilpotentLieBCHGroup (ℝ ⊗[ℚ] (L × L)) t (realification_lowerCentralSeries_eq_bot hnil₂))
    (hx : x ∈ realificationSubgroup (hnil := hnil₂) K) :
    let l := realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.fst ℚ L L)
    let r := realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.snd ℚ L L)
    let ψ := realificationMap (hnil := hnil) (hM := hnil) φ.toLieHom
    l (u*x*v) = (l u * ψ (r u)⁻¹) * ψ (r (u*x*v)) * (ψ (r v)⁻¹ * l v) := by
  intro l r ψ
  have he : l x = ψ (r x) := h.group_eq hx
  rw [map_mul l, map_mul l, he, map_mul r, map_mul r]
  exact graph_factorization ψ _ _ _ _ _

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Height
/-! # Bounded spanning sets and adapted rational bases -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- Vectors whose coordinates have bounded numerator and denominator. -/
def small (e : Basis (Fin m) ℚ L) (H : ℕ) : Set L :=
  {x | ∀ i, RationalHeightLE (e.repr x i) H}

/-- A bounded family of generators suffices, with no bound on its cardinality. -/
def Generated (e : Basis (Fin m) ℚ L) (U : Submodule ℚ L) (H : ℕ) : Prop :=
  Submodule.span ℚ (small e H ∩ (U : Set L)) = U

theorem Generated.of_span {ι : Type*} (v : ι → L)
    (h : Submodule.span ℚ (Set.range v) = U) (hv : ∀ i, v i ∈ small e H) :
    Generated e U H := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) ?_
  conv_lhs => rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨hv i, by rw [← h]; exact Submodule.subset_span (Set.mem_range_self i)⟩

theorem Generated.mono {F : ℕ} (h : Generated e U H) (hle : H ≤ F) :
    Generated e U F := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) ?_
  conv_lhs => rw [← h]
  exact Submodule.span_mono fun x hx => ⟨fun i => (hx.1 i).mono hle, hx.2⟩

theorem Generated.subset (h : Generated e U H) (hle : U ≤ V) :
    U ≤ Submodule.span ℚ (small e H ∩ (V : Set L)) := by
  conv_lhs => rw [← h]
  exact Submodule.span_mono fun _ hx => ⟨hx.1, hle hx.2⟩

theorem Generated.sup (h : Generated e U H) (g : Generated e V H) :
    Generated e (U ⊔ V) H :=
  le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2)
    (sup_le (h.subset le_sup_left) (g.subset le_sup_right))

theorem span_small (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H) :
    Submodule.span ℚ (small e H) = ⊤ := by
  apply top_unique
  rw [← e.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact fun j => (basis_repr_height_one e i j).mono hH

theorem layer_generated (e : Basis (Fin m) ℚ L)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) (n : ℕ) :
    Generated e (layer L n).toSubmodule (lieCoordinateHeight m H n) := by
  obtain ⟨r,_,v,hv,hb⟩ := exists_bounded_layer_spanning e hc n
  rw [Fintype.card_fin] at hb
  exact Generated.of_span v hv hb

theorem bounded_flag {n : ℕ} (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (P : Fin n → Submodule ℚ L) (hP : Antitone P) (h : ∀ i, Generated e (P i) H) :
    ∃ (b : Basis (Fin m) ℚ L) (k : Fin n → ℕ),
      (∀ j, b j ∈ small e H) ∧ (∀ i, k i ≤ m) ∧ ∀ i, P i = basisTail b (k i) := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hf := exists_sorted_flag_basis_from_spanning_set P hP (small e H) (span_small e hH) h
  rw [finrank_eq_card_basis e, Fintype.card_fin] at hf
  obtain ⟨b,w,hw,_,hb,he⟩ := hf
  exact ⟨b, fun i => weightCut w i.val,hb,fun _ => weightCut_le _ _,
    fun i => (he i).trans (span_weight_gt_eq_basisTail b w hw i.val)⟩

/-- Any spanning family contains a basis. -/
theorem basis_from_span (e : Basis (Fin m) ℚ L) (S : Set L)
    (hS : Submodule.span ℚ S = ⊤) :
    ∃ b : Basis (Fin m) ℚ L, ∀ j, b j ∈ S := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hf := exists_sorted_flag_basis_from_spanning_set (fun _ : Fin 0 => (⊤ : Submodule ℚ L))
    (fun _ _ _ => le_rfl) S hS (fun i => Fin.elim0 i)
  rw [finrank_eq_card_basis e, Fintype.card_fin] at hf
  obtain ⟨b,_,_,_,hb,_⟩ := hf
  exact ⟨b,hb⟩

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Bounded
/-! # Bounded annihilators and bounded maps from bounded generators -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- Matrix-entry bound for a linear map in a specified basis. -/
def MapHeight (e : Basis (Fin m) ℚ L) (φ : L →ₗ[ℚ] L) (H : ℕ) : Prop :=
  ∀ i, φ (e i) ∈ small e H

def FormHeight (e : Basis (Fin m) ℚ L) (χ : L →ₗ[ℚ] ℚ) (H : ℕ) : Prop :=
  ∀ i, RationalHeightLE (χ (e i)) H

theorem bounded_annihilator (hH : 1 ≤ H) (h : Generated e U H) (hu : U ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ U ≤ LinearMap.ker χ ∧ FormHeight e χ (rationalSolveHeight m H) := by
  obtain ⟨b,k,hb,hk,he⟩ := bounded_flag e hH (fun _ : Fin 1 => U)
    (fun _ _ _ => le_rfl) (fun _ => h)
  have h₀ : 0 < k 0 := by
    by_contra! hn
    exact hu ((he 0).trans (by rw [Nat.eq_zero_of_le_zero hn, basisTail_zero]))
  let i : Fin m := ⟨0,h₀.trans_le (hk 0)⟩
  refine ⟨b.coord i,?_,?_,?_⟩
  · intro hzero
    have ht := DFunLike.congr_fun hzero (b i)
    simp [Basis.coord_apply] at ht
  · intro x hx
    rw [he 0] at hx
    exact hx i h₀
  · have hinv := inverse_basis_entries_height e b hH hb
    rw [Fintype.card_fin] at hinv
    exact fun j => hinv j i

def mapCost (m H : ℕ) : ℕ := (m+1) * (rationalSolveHeight m H * H)^m

theorem map_height_of_basis (e b : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (hb : ∀ i, b i ∈ small e H) (φ : L →ₗ[ℚ] L) (hφ : ∀ i, φ (b i) ∈ small e H) :
    MapHeight e φ (mapCost m H) := by
  have hinv := inverse_basis_entries_height e b hH hb
  rw [Fintype.card_fin] at hinv
  intro i j
  have hsum := rationalHeightLE_sum (fun t => b.repr (e i) t * e.repr (φ (b t)) j)
    (fun t => (hinv i t).mul (hφ t j))
  rw [Fintype.card_fin] at hsum
  change RationalHeightLE (e.coord j (φ (e i))) _
  rw [← b.sum_repr (e i)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact hsum

theorem map_height_of_span {ι : Type*} (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (v : ι → L) (h : Submodule.span ℚ (Set.range v) = ⊤) (hv : ∀ i, v i ∈ small e H)
    (φ : L →ₗ[ℚ] L) (hφ : ∀ i, φ (v i) ∈ small e H) :
    MapHeight e φ (mapCost m H) := by
  obtain ⟨b,hb⟩ := basis_from_span e _ h
  refine map_height_of_basis e b hH ?_ φ ?_
  · intro i
    obtain ⟨a,ha⟩ := hb i
    rw [← ha]
    exact hv a
  · intro i
    obtain ⟨a,ha⟩ := hb i
    rw [← ha]
    exact hφ a

theorem span_projection {ι : Type*} {K : LieSubalgebra ℚ (L × L)}
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (π : L × L →ₗ⁅ℚ⁆ L) :
    Submodule.span ℚ (Set.range (fun i => π (v i))) = (π.comp K.incl).range.toSubmodule := by
  change Submodule.span ℚ (Set.range (π.toLinearMap ∘ v)) = _
  rw [Set.range_comp, ← Submodule.map_span, h]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,rfl⟩

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Choices
/-! # Height-controlled subdirect product choices -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

variable {ι : Type*} {K : LieSubalgebra ℚ (L × L)} {φ : L ≃ₗ⁅ℚ⁆ L}

theorem Graph.left_top (h : Graph K φ) : (left K).range.toSubmodule = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨⟨(x,φ.symm x),(h _ _).mpr (φ.apply_symm_apply x).symm⟩,rfl⟩

theorem Graph.right_top (h : Graph K φ) : (right K).range.toSubmodule = ⊤ := by
  apply top_unique
  intro y _
  exact ⟨⟨(φ y,y),(h _ _).mpr rfl⟩,rfl⟩

theorem Graph.bounded (hg : Graph K φ) (hH : 1 ≤ H)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i, (v i).1 ∈ small e H) (hr : ∀ i, (v i).2 ∈ small e H) :
    MapHeight e φ.toLinearEquiv.toLinearMap (mapCost m H) ∧
      MapHeight e φ.symm.toLinearEquiv.toLinearMap (mapCost m H) := by
  have he (i : ι) : (v i).1 = φ (v i).2 := by
    apply (hg _ _).mp
    change v i ∈ K.toSubmodule
    rw [← h]
    exact Submodule.subset_span (Set.mem_range_self _)
  have hL : Submodule.span ℚ (Set.range (fun i => (v i).1)) = ⊤ :=
    (span_projection v h (LieHom.fst ℚ L L)).trans hg.left_top
  have hR : Submodule.span ℚ (Set.range (fun i => (v i).2)) = ⊤ :=
    (span_projection v h (LieHom.snd ℚ L L)).trans hg.right_top
  constructor
  · apply map_height_of_span e hH _ hR hr
    intro i
    change φ (v i).2 ∈ small e H
    rw [← he i]
    exact hl i
  · apply map_height_of_span e hH _ hL hl
    intro i
    change φ.symm (v i).1 ∈ small e H
    rw [he i, φ.symm_apply_apply]
    exact hr i

theorem input_le_layer_cost (m H n : ℕ) : H ≤ lieCoordinateHeight m H n := by
  refine le_trans ?_ (lieCoordinateHeight_mono_length m H (Nat.zero_le n))
  simp only [lieCoordinateHeight, pow_zero, pow_one]
  omega

def formCost (m H : ℕ) : ℕ := rationalSolveHeight m (lieCoordinateHeight m H 1)

theorem bounded_horizontal (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (h : Generated e U H) (hu : U ⊔ comm L ≠ ⊤) :
    ∃ χ, χ ≠ 0 ∧ Horizontal χ ∧ U ≤ LinearMap.ker χ ∧ FormHeight e χ (formCost m H) := by
  have hg := (h.mono (input_le_layer_cost m H 1)).sup (layer_generated e hc 1)
  obtain ⟨χ,hχ,hker,hh⟩ := bounded_annihilator (lieCoordinateHeight_pos _ _ _) hg hu
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
  exact ⟨χ,hχ,(horizontal_iff χ).mpr h₂,h₁,hh⟩

/-- The horizontal obstructions and both directions of the graph have
    bounds independent of the size of the supplied spanning family. -/
theorem bounded_choices (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (LieAlgebra.center ℚ L) = 1)
    (hH : 1 ≤ H) (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i, (v i).1 ∈ small e H) (hr : ∀ i, (v i).2 ∈ small e H) :
    (∃ χ, Obstruction K χ ∧ FormHeight e χ (formCost m H)) ∨
      LeftCenter K ∨ RightCenter K ∨
      ∃ φ, Graph K φ ∧ MapHeight e φ.toLinearEquiv.toLinearMap (mapCost m H) ∧
        MapHeight e φ.symm.toLinearEquiv.toLinearMap (mapCost m H) := by
  by_cases hL : (left K).range.toSubmodule ⊔ comm L = ⊤
  · by_cases hR : (right K).range.toSubmodule ⊔ comm L = ⊤
    · right
      by_cases h₁ : LeftCenter K
      · exact Or.inl h₁
      right
      by_cases h₂ : RightCenter K
      · exact Or.inl h₂
      obtain ⟨φ,hg⟩ := graph_of_abelianization hnil hd hL hR h₁ h₂
      exact Or.inr ⟨φ,hg,hg.bounded hH v h hl hr⟩
    have hgen : Generated e (right K).range.toSubmodule H :=
      Generated.of_span _ (span_projection v h (LieHom.snd ℚ L L)) hr
    obtain ⟨χ,hχ,hh,hker,hb⟩ := bounded_horizontal hc hgen hR
    exact Or.inl ⟨χ,⟨hχ,hh,Or.inr
      (fun x y hxy => hker ((right K).mem_range_self ⟨(x,y),hxy⟩))⟩,hb⟩
  have hgen : Generated e (left K).range.toSubmodule H :=
    Generated.of_span _ (span_projection v h (LieHom.fst ℚ L L)) hl
  obtain ⟨χ,hχ,hh,hker,hb⟩ := bounded_horizontal hc hgen hL
  exact Or.inl ⟨χ,⟨hχ,hh,Or.inl
    (fun x y hxy => hker ((left K).mem_range_self ⟨(x,y),hxy⟩))⟩,hb⟩

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Frame
/-! # Bounded splitting at the first two commutator layers -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- In a nonabelian nilpotent Lie algebra the first two commutator
    layers are distinct. -/
theorem comm_not_le_next (hnil : layer L s = ⊥)
    (hna : ∃ x y : L, ⁅x,y⁆ ≠ 0) :
    ¬ comm L ≤ (layer L 2).toSubmodule := by
  intro he
  have hstep : layer L 1 ≤ layer L 2 := he
  have hle (n : ℕ) : layer L 1 ≤ layer L n := by
    induction n with
    | zero => exact le_top
    | succ n ih =>
      refine hstep.trans ?_
      change layer L (1+1) ≤ layer L (n+1)
      rw [layer, layer, lowerCentralSeries_succ, lowerCentralSeries_succ _ _ _ n]
      exact LieSubmodule.mono_lie_right _ ih
  obtain ⟨x,y,hxy⟩ := hna
  have h := hle s (show ⁅x,y⁆ ∈ layer L 1 from mem_comm _ _)
  rw [hnil, LieSubmodule.mem_bot] at h
  exact hxy h

/-- In the basis b the first k coordinates describe the abelianization,
    and coordinate k vanishes on the third term of the lower central series. -/
structure Frame (L : Type*) [LieRing L] [LieAlgebra ℚ L] (m : ℕ) where
  b : Basis (Fin m) ℚ L
  k : ℕ
  hk : k < m
  first : comm L = basisTail b k
  second : (layer L 2).toSubmodule ≤ basisTail b (k+1)

theorem frame_exists (hnil : layer L s = ⊥) (hna : ∃ x y : L, ⁅x,y⁆ ≠ 0)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    ∃ F : Frame L m, ∀ i, F.b i ∈ small e (lieCoordinateHeight m H 2) := by
  let P := fun i : Fin 2 => (layer L (i.val+1)).toSubmodule
  have hP : Antitone P := by
    intro i j hij
    exact antitone_lowerCentralSeries ℚ L L (Nat.succ_le_succ hij)
  have hgen (i : Fin 2) : Generated e (P i) (lieCoordinateHeight m H 2) :=
    (layer_generated e hc (i.val+1)).mono (lieCoordinateHeight_mono_length _ _ (by omega))
  obtain ⟨b,k,hb,hk,he⟩ := bounded_flag e (lieCoordinateHeight_pos _ _ _) P hP hgen
  have h₀ : comm L = basisTail b (k 0) := he 0
  have h₁ : (layer L 2).toSubmodule = basisTail b (k 1) := he 1
  have hlt : k 0 < k 1 := by
    by_contra! hn
    apply comm_not_le_next hnil hna
    rw [h₀,h₁]
    exact basisTail_antitone b hn
  refine ⟨⟨b,k 0,hlt.trans_le (hk 1),h₀,?_⟩,hb⟩
  rw [h₁]
  exact basisTail_antitone b hlt

namespace Frame

variable (F : Frame L m)

/-- Index of the chosen commutator coordinate. -/
def central : Fin m := ⟨F.k,F.hk⟩

/-- Initial coordinates in the adapted basis. -/
def index (i : Fin F.k) : Fin m := i.castLE F.hk.le

def horizontal : L →ₗ[ℚ] (Fin F.k → ℚ) :=
  LinearMap.pi fun i => F.b.coord (F.index i)

def vertical : L →ₗ[ℚ] ℚ := F.b.coord F.central

theorem horizontal_kernel : LinearMap.ker F.horizontal = comm L := by
  rw [F.first]
  ext x
  constructor
  · intro h i hi
    exact congrFun (show F.horizontal x = 0 from h) ⟨i.val,hi⟩
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    exact h _ i.isLt

theorem horizontal_bracket (x y : L) : F.horizontal ⁅x,y⁆ = 0 := by
  rw [← LinearMap.mem_ker, F.horizontal_kernel]
  exact mem_comm _ _

theorem vertical_on_layer {x : L} (hx : x ∈ layer L 2) : F.vertical x = 0 :=
  F.second hx F.central (Nat.lt_succ_self _)

theorem vertical_mem : F.b F.central ∈ comm L := by
  rw [F.first]
  exact basis_mem_tail _ _ le_rfl

theorem vertical_self : F.vertical (F.b F.central) = 1 := by simp [vertical]

end Frame
end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Budget
/-! # Polynomial log-height bounds for the rational graph and obstructions -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3 Real

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

variable {ι : Type*} {K : LieSubalgebra ℚ (L × L)} {φ : L ≃ₗ⁅ℚ⁆ L}

variable {p : ℝ}

lemma height_floor_exp (q : ℚ) (p : ℝ) :
    RationalHeightLE q ⌊exp p⌋₊ ↔ rationalLogHeight q ≤ p := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [RationalHeightLE, rationalLogHeight, log_le_iff_le_exp (hd.trans_le (le_max_right _ _)),
    max_le_iff, Nat.le_floor_iff (exp_pos p).le, Nat.le_floor_iff (exp_pos p).le]

lemma logHeight_le {q : ℚ} (hq : RationalHeightLE q H) (hH : (H : ℝ) ≤ exp p) :
    rationalLogHeight q ≤ p :=
  (height_floor_exp _ _).mp (hq.mono (Nat.le_floor hH))

lemma poly_ge (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) : p + 2 ≤ (p + 2)^a :=
  le_self_pow₀ (by linarith) (by omega)

lemma poly_step (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) :
    (p+2)^a + 2 ≤ (p+2)^(a+1) := by
  have ht := poly_ge hp ha
  rw [pow_succ]
  nlinarith

lemma poly_iterate (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ((p+2)^a + 2)^b ≤ (p+2)^((a+1)*b) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (poly_step hp ha) b

lemma cost_product (hp : 0 ≤ p) {a : ℕ} {U V : ℕ}
    (hu : (U : ℝ) ≤ exp ((p+2)^a)) (hv : (V : ℝ) ≤ exp ((p+2)^a)) :
    ((U*V : ℕ) : ℝ) ≤ exp ((p+2)^(a+1)) := by
  rw [Nat.cast_mul]
  apply (mul_le_mul hu hv (by positivity) (by positivity)).trans
  rw [← exp_add, exp_le_exp, pow_succ]
  nlinarith [mul_nonneg (pow_nonneg (by positivity : 0 ≤ p+2) a) hp]

lemma mapCost_bound (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hH : (H : ℝ) ≤ exp p) :
    (mapCost m H : ℝ) ≤ exp ((p+2)^8) := by
  have h₁ := rationalSolveHeight_le_budget m H hp hm hH
  have h₂ : (H : ℝ) ≤ exp ((p+2)^5) :=
    hH.trans (exp_le_exp.mpr (by linarith [poly_ge hp (show 1 ≤ 5 by decide)]))
  exact rational_sum_cost_le_exp _ _ hp 6 1 (cost_product hp h₁ h₂)
    (by rw [pow_one]; linarith)

lemma formCost_bound (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hH : (H : ℝ) ≤ exp p) :
    (formCost m H : ℝ) ≤ exp ((p+2)^30) := by
  have h₀ : (m : ℝ) ≤ (p+2)^5 := by linarith [poly_ge hp (show 1 ≤ 5 by decide)]
  have h₁ : (lieCoordinateHeight m H 1 : ℝ) ≤ exp ((p+2)^5) :=
    lieCoordinateHeight_le_exp _ _ _ hp hm hH
  exact (rationalSolveHeight_le_budget _ _ (by positivity) h₀ h₁).trans
    (exp_le_exp.mpr (poly_iterate hp (by decide : 1 ≤ 5) 5))

/-- Uniform bounds in the logarithmic normalization of the nilmanifold
    model. The cardinality of the spanning family plays no role. -/
theorem log_choices (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (LieAlgebra.center ℚ L) = 1)
    (hp : 0 ≤ p) (hm : (m:ℝ) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i j, rationalLogHeight (e.repr (v i).1 j) ≤ p)
    (hr : ∀ i j, rationalLogHeight (e.repr (v i).2 j) ≤ p) :
    (∃ χ, Obstruction K χ ∧ ∀ i, rationalLogHeight (χ (e i)) ≤ (p+2)^30) ∨
      LeftCenter K ∨ RightCenter K ∨
      ∃ φ, Graph K φ ∧ (∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p+2)^8) ∧
        (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ (p+2)^8) := by
  let H := ⌊exp p⌋₊
  have hH : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr hp)
  have hU : (H : ℝ) ≤ exp p := Nat.floor_le (exp_pos p).le
  have hc' := fun i j k => (height_floor_exp _ _).mpr (hc i j k)
  rcases bounded_choices hnil hd hH hc' v h
      (fun i j => (height_floor_exp _ _).mpr (hl i j))
      (fun i j => (height_floor_exp _ _).mpr (hr i j)) with
      ⟨χ,hχ,hb⟩ | hl' | hr' | ⟨φ,hφ,h₁,h₂⟩
  · exact Or.inl ⟨χ,hχ,fun i => logHeight_le (hb i) (formCost_bound hp hm hU)⟩
  · exact Or.inr (Or.inl hl')
  · exact Or.inr (Or.inr (Or.inl hr'))
  · exact Or.inr (Or.inr (Or.inr ⟨φ,hφ,fun i j => logHeight_le (h₁ i j) (mapCost_bound hp hm hU),
      fun i j => logHeight_le (h₂ i j) (mapCost_bound hp hm hU)⟩))

end Chowla.Subdirect
end
end
