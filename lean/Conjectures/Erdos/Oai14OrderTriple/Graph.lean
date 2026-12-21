import Conjectures.Erdos.Oai14OrderTriple.GramRows
import Conjectures.Erdos.Oai14OrderTriple.Neutral

/-
SPDX-License-Identifier: Apache-2.0
Packet rows, graded block coordinates, and the two graph matrices.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
abbrev BlockIndex {H : Type} (rank : H → ℕ) := Σ h, N (rank h)
abbrev Channel (P : Type) {H : Type} (rank : H → ℕ) := P ⊕ BlockIndex rank

abbrev Forms (K P : Type) [Field K] [NumberField K] {H : Type} (rank : H → ℕ) :=
  Matrix P (BlockIndex rank) (𝓞 K)

def diff (L : Forms K P rank) [DecidableEq P] [DecidableEq H] :
    Matrix (Channel P rank) (Channel P rank) (𝓞 K) :=
  Matrix.fromBlocks 1 (-L) 0 1

def flags (K : Type) [Field K] [NumberField K] [DecidableEq H]
    (rank : H → ℕ) (F : Spectral.Flag) : Matrix (BlockIndex rank) (BlockIndex rank) (𝓞 K) :=
  Matrix.blockDiagonal' (fun h => (rep (rank h) F.mat).map (Int.castRingHom (𝓞 K)))

def flagged (L : Forms K P rank) [DecidableEq P] [DecidableEq H] (F : Spectral.Flag) :
    Matrix (Channel P rank) (Channel P rank) (𝓞 K) :=
  Matrix.fromBlocks 1 (-L) 0 (flags K rank F)

def slot (B : P → ℕ) : Channel P rank → ℕ := Sum.elim B (fun _ => 0)

def heat (U : ℝ) (t : H → ℝ) : Channel P rank → ℝ := Sum.elim (fun _ => U) (fun j => t j.1)

def tilted (U : ℝ) (t : H → ℝ) (F : Spectral.Flag) : Channel P rank → ℝ :=
  Sum.elim (fun _ => U) (fun j => t j.1 + flagWeight F j.2)

omit [NumberField K] in
lemma power_unit (n : ℕ) (F : Spectral.Flag) :
    IsUnit ((rep n F.mat).map (Int.castRingHom (𝓞 K))) := by
  have hu := (Matrix.isUnit_iff_isUnit_det F.mat).mpr (F.det.symm ▸ isUnit_one)
  refine ⟨⟨(rep n F.mat).map (Int.castRingHom (𝓞 K)), (rep n F.mat⁻¹).map (Int.castRingHom (𝓞 K)),?_,?_⟩,rfl⟩
  · rw [← Matrix.map_mul,← rep_mul,Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu),
      rep_one,Matrix.map_one _ (map_zero _) (map_one _)]
  rw [← Matrix.map_mul,← rep_mul,Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu),
    rep_one,Matrix.map_one _ (map_zero _) (map_one _)]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Unimodularity of the graph tests and their coefficient maps.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [DecidableEq P] [DecidableEq H] (L : Forms K P rank) (F : Spectral.Flag)
open Matrix

lemma diff_unit : IsUnit (diff L) := by
  rw [isUnit_iff_isUnit_det,diff,det_fromBlocks_zero₂₁,det_one,det_one,mul_one]
  exact isUnit_one

lemma flags_unit : IsUnit (flags K rank F) := by
  let A (h : H) := (rep (rank h) F.mat).map (Int.castRingHom (𝓞 K))
  have hA : IsUnit A := Pi.isUnit_iff.mpr fun h => power_unit _ _
  exact hA.map (blockDiagonal'RingHom (fun h => N (rank h)) (𝓞 K))

lemma flagged_unit : IsUnit (flagged L F) := by
  rw [isUnit_iff_isUnit_det,flagged,det_fromBlocks_zero₂₁,det_one,one_mul]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (flags_unit _)

lemma diff_left (c : Channel P rank → 𝓞 K) (p : P) :
    (c ᵥ* diff L) (.inl p) = c (.inl p) := by
  simp [vecMul,dotProduct,Fintype.sum_sum_type,diff,Matrix.one_apply]

lemma diff_right (c : Channel P rank → 𝓞 K) (i : BlockIndex rank) :
    (c ᵥ* diff L) (.inr i) = c (.inr i) - ∑ p, c (.inl p)*L p i := by
  simp [vecMul,dotProduct,Fintype.sum_sum_type,diff,Matrix.one_apply,sub_eq_add_neg,add_comm]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Row order for the two tests. Both put all differences before any graded coordinate.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H]
def pos (h : H) := (univ.filter (fun h' => h' < h)).card

lemma pos_strict : StrictMono (pos (H:=H)) := by
  exact fun x y h => card_lt_card ⟨fun _ hx => mem_filter.mpr ⟨mem_univ _,
    ((mem_filter.mp hx).2).trans h⟩,fun he => by
      have := (mem_filter.mp (he (show x ∈ _ from mem_filter.mpr ⟨mem_univ _,h⟩))).2
      exact lt_irrefl _ this⟩

def pitch (rank : H → ℕ) := ∑ h, (rank h+1)

def order (rank : H → ℕ) (rev : Bool) : Channel P rank → ℕ :=
  Sum.elim (fun p => (Fintype.equivFin P p).val)
    (fun j => Fintype.card P + pos j.1*pitch rank +
      (if rev then (j.2.rev).val else j.2.val))

variable (P rank) (rev : Bool)
lemma before (p : P) (i : BlockIndex rank) :
    order rank rev (.inl p) < order (P:=P) rank rev (.inr i) := by
  exact lt_of_lt_of_le (Fintype.equivFin P p).isLt
    (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

lemma across (i j : BlockIndex rank) (h : i.1 < j.1) :
    order (P:=P) rank rev (.inr i) < order (P:=P) rank rev (.inr j) := by
  have hs : pos i.1 + 1 ≤ pos j.1 := pos_strict h
  have hi : rank i.1+1 ≤ pitch rank :=
    single_le_sum (f:=fun l => rank l+1) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hc := Nat.mul_le_mul_right (pitch rank) hs
  rw [Nat.add_mul,one_mul] at hc
  simp only [order,Sum.elim_inr]
  split <;> omega

lemma strict (h : H) {i j : N (rank h)} (hij : i < j) :
    order (P:=P) rank false (.inr ⟨h,i⟩) < order (P:=P) rank false (.inr ⟨h,j⟩) := by
  simp [order]; exact hij

lemma flip_strict (h : H) {i j : N (rank h)} (hij : i < j) :
    order (P:=P) rank true (.inr ⟨h,j⟩) < order (P:=P) rank true (.inr ⟨h,i⟩) := by
  change i.val < j.val at hij
  simp [order,Fin.val_rev]; omega

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The monomial basis determined by a projective slope is lower triangular with unit diagonal.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable {R : Type} [CommRing R] {M : Two R} {i j : N n}

lemma sub_entry {u v : Word n} (h : M 1 0 = 0) (hn : entry M u v ≠ 0) :
    zeros v ⊆ zeros u := by
  intro k hk
  have he := (mem_filter.mp hk).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra e
  exact hn (prod_eq_zero (mem_univ k) (by rw [he,show u k = 1 by omega,h]))

lemma rep_lower (h : M 1 0 = 0) (hij : i < j) : rep n M i j = 0 := by
  apply sum_eq_zero
  intro w hw
  by_contra hn
  have he : wt w ≤ wt (headWord i) := card_le_card (sub_entry h hn)
  rw [wt_head,(mem_filter.mp hw).2] at he
  exact hij.not_ge he

lemma lower_diag (h : M 1 0 = 0) (i : N n) :
    rep n M i i = M 0 0 ^ i.val * M 1 1 ^ (n-i.val) := by
  rw [rep,Matrix.of_apply,sum_eq_single_of_mem (headWord i) (by simp [words]),entry_diag,wt_head]
  intro w hw he
  by_contra hn
  refine he (zeros_inj (eq_of_subset_of_card_le (sub_entry h hn) ?_))
  exact (show wt (headWord i) ≤ wt w by rw [wt_head,(mem_filter.mp hw).2])

lemma route_lower (z : K) (τ : Gal(K/ℚ)) (h : i < j) : route n z τ i j = 0 :=
  rep_lower (by simp [poleMatrix]) h

@[simp] lemma route_diag (z : K) (τ : Gal(K/ℚ)) (i : N n) : route n z τ i i = 1 := by
  rw [route,lower_diag (by simp [poleMatrix])]
  simp [poleMatrix]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Comparison rules for the row order and its restriction to each block.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] (P rank)

lemma distinct (rev : Bool) : Function.Injective (order (P:=P) rank rev) := by
  rintro (p|⟨a,i⟩) (q|⟨b,j⟩) he
  · exact congrArg _ ((Fintype.equivFin P).injective (Fin.ext he))
  · exact ((before P rank rev p ⟨b,j⟩).ne he).elim
  · exact ((before P rank rev q ⟨a,i⟩).ne' he).elim
  rcases lt_trichotomy a b with h|rfl|h
  · exact ((across P rank rev ⟨a,i⟩ ⟨b,j⟩ h).ne he).elim
  · rcases lt_trichotomy i j with h|rfl|h
    · cases rev
      · exact ((strict P rank _ h).ne he).elim
      exact ((flip_strict P rank _ h).ne' he).elim
    · rfl
    cases rev
    · exact ((strict P rank _ h).ne' he).elim
    exact ((flip_strict P rank _ h).ne he).elim
  exact ((across P rank rev ⟨b,j⟩ ⟨a,i⟩ h).ne' he).elim

lemma block_le (rev : Bool) {i j : BlockIndex rank}
    (h : order (P:=P) rank rev (.inr i) ≤ order (P:=P) rank rev (.inr j)) :
    i.1 ≤ j.1 := le_of_not_gt fun e => (across P rank rev j i e).not_ge h

lemma within_lt (h : H) {i j : N (rank h)}
    (e : order (P:=P) rank false (.inr ⟨h,i⟩) < order (P:=P) rank false (.inr ⟨h,j⟩)) :
    i < j := by
  exact Nat.add_lt_add_iff_left.mp e

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted bases for a packet filtration, completed on the unused rows.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H]

structure Adapted (L : Forms K P rank) (z : K) (τ : Gal(K/ℚ)) (q : P → ℕ)
    (b : BlockIndex rank → ℕ) where
  M : Matrix (BlockIndex rank) (BlockIndex rank) K
  block : ∀ i j, i.1 < j.1 → M i j = 0
  diag : ∀ h i j, M ⟨h,i⟩ ⟨h,j⟩ = route (rank h) z τ i j
  forward : ∀ i, 0 < b i → ∃ a : P → K, (∀ p, a p ≠ 0 → b i ≤ q p) ∧
    ∀ j, M i j = ∑ p, a p * (L p j : K)
  back : ∀ k (c : P → K), (∀ p, c p ≠ 0 → k < q p) →
    ∃ a : BlockIndex rank → K, (∀ i, a i ≠ 0 → k < b i) ∧
      (∀ j, ∑ i, a i * M i j = ∑ p, c p * (L p j : K)) ∧
      (a = 0 → c = 0)

variable {L : Forms K P rank} {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ}
    {b : BlockIndex rank → ℕ} (A : Adapted L z τ q b)

include A in
lemma Adapted.lower (i j : BlockIndex rank)
    (hh : order (P:=P) rank false (.inr i) < order (P:=P) rank false (.inr j)) :
    A.M i j = 0 := by
  rcases lt_or_eq_of_le (block_le P rank _ hh.le) with e|e
  · exact A.block i j e
  rcases i with ⟨h,i⟩
  rcases j with ⟨g,j⟩
  change h = g at e
  subst g
  rw [A.diag]
  exact route_lower _ _ (within_lt P rank h hh)

@[simp] lemma Adapted.one (i : BlockIndex rank) : A.M i i = 1 := by
  rw [A.diag, route_diag]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The last nonzero coordinate of a combination survives triangular multiplication.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ}
    {b : BlockIndex rank → ℕ} (A : Adapted L z τ q b)

lemma Adapted.last (a : BlockIndex rank → K) (ha : a ≠ 0) :
    ∃ i, a i ≠ 0 ∧ ∑ l, a l * A.M l i ≠ 0 ∧
      ∀ j, (∑ l, a l * A.M l j) ≠ 0 →
        order (P:=P) rank false (.inr j) ≤ order (P:=P) rank false (.inr i) := by
  let r (i : BlockIndex rank) := order (P:=P) rank false (.inr i)
  let s := univ.filter (fun l => a l ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨l,hl⟩ := Function.ne_iff.mp ha
    exact ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image s r hs
  have hp (l) (hl : a l ≠ 0) : r l ≤ r i := hm l (mem_filter.mpr ⟨mem_univ _,hl⟩)
  refine ⟨i,(mem_filter.mp hi).2,?_,?_⟩
  · rw [sum_eq_single_of_mem i (mem_univ _),A.one,mul_one]
    · exact (mem_filter.mp hi).2
    intro l _ hl
    by_cases he : a l = 0
    · rw [he,zero_mul]
    have hn : r l ≠ r i := fun e => hl (Sum.inr.inj (distinct P rank false e))
    rw [A.lower l i (lt_of_le_of_ne (hp l he) hn),mul_zero]
  intro j hj
  by_contra! e
  apply hj
  refine sum_eq_zero fun l _ => ?_
  by_cases he : a l = 0
  · rw [he,zero_mul]
  rw [A.lower l j ((hp l he).trans_lt e),mul_zero]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Variational characterization for one ordered row of a normal system.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {z : K}
    {X X' : Tensor.RowData K (Channel P rank)} {a a' : Bool}

section
variable {J : Type} [Fintype J] [DecidableEq J] {Y : Tensor.RowData K J}
def square (u : J → ℝ) (c : J → ℂ) : ℝ := ∑ j, ‖c j‖^2 * exp (2*u j)

lemma actual (h : Normal Y) (σ) (i) :
    square Y.size (Y.lo σ i ᵥ* atPlace σ Y.mat) = exp (2*Y.len σ i) := h.exact_length σ i

lemma variational (h : Normal Y) (σ) (i : J) (c : J → ℂ)
    (hc : c i = 1) (ht : ∀ j, Y.rank i < Y.rank j → c j = 0) :
    exp (2*Y.len σ i) ≤ square Y.size (c ᵥ* atPlace σ Y.mat) := by
  let D : Matrix J J ℂ := of fun k j => if i = k then c j else 0
  have hD : ∀ k j, Y.rank k < Y.rank j → D k j = 0 := by
    intro k j he
    by_cases hk : i = k
    · subst k; simp [D,ht j he]
    simp [D,hk]
  have hr : D i = c := by ext; simp [D]
  rw [← hr]
  exact h.least σ D hD i (by rw [hr,hc])

lemma vanishes (h : Normal Y) (σ) (i j : J) (e : Y.rank i < Y.rank j) : Y.lo σ i j = 0 := by
  by_contra he
  rcases h.tri σ i j he with rfl|h
  · exact (lt_irrefl _ e)
  exact h.1.not_ge e.le

end

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Separation of successive block temperatures survives all bounded signed changes.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {u w : H → ℝ} {U w₀ : ℝ} {F : Spectral.Flag}
structure Tiers (w₀ U : ℝ) (u : H → ℝ) : Prop where
  pos : 0 < w₀
  top : w₀ ≤ U
  bot : ∀ i, w₀ ≤ u i
  gap : ∀ i j, i < j → u j + w₀ ≤ u i
  bound : ∀ i, u i + w₀ ≤ U

lemma tiers (H : Type) [LinearOrder H] [Fintype H] (hw : 0 < w₀) :
    ∃ (U : ℝ) (u : H → ℝ), Tiers w₀ U u := by
  let U := (Fintype.card H+1 : ℝ)*w₀
  refine ⟨U,fun h => ((Fintype.card H:ℝ)-pos h)*w₀,hw,?_,?_,?_,?_⟩
  · unfold U
    nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card H)]
  · intro i
    have hi : pos i < Fintype.card H := by
      rw [← card_univ]
      exact card_lt_card ⟨filter_subset _ _,fun e =>
        (lt_irrefl i) ((mem_filter.mp (e (mem_univ i))).2)⟩
    have h : (pos i:ℝ)+1 ≤ Fintype.card H := by exact_mod_cast hi
    nlinarith
  · intro i j hij
    have h : (pos i:ℝ)+1 ≤ pos j := by exact_mod_cast pos_strict hij
    nlinarith
  · intro i
    unfold U
    nlinarith [Nat.cast_nonneg (α:=ℝ) (pos i)]

omit [Fintype P] [Fintype H] in
lemma Tiers.range (h : Tiers w₀ U u) (x : BlockIndex rank → ℝ)
    (hx : ∀ i, |x i| ≤ w₀) (j : Channel P rank) :
    Sum.elim (fun _ => U) (fun i : BlockIndex rank => u i.1 + x i) j ∈ Set.Icc 0 U := by
  cases j with
  | inl => exact ⟨h.pos.le.trans h.top,le_rfl⟩
  | inr i =>
    have hi := abs_le.mp (hx i)
    change 0 ≤ u i.1 + x i ∧ u i.1 + x i ≤ U
    constructor <;> linarith [h.bot i.1,h.bound i.1]

end OrderTriple.Graph
end
