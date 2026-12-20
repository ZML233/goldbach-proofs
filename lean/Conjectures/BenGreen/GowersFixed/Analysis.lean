import Mathlib
import Conjectures.BenGreen.U4Lower.PolyDeg
import Conjectures.BenGreen.U4Quadratic

-- SPDX-License-Identifier: Apache-2.0

/-!
Tensor slots over an additive group, and normalized averages.
We use separate additivity. Over a prime field this gives multilinearity.
-/

noncomputable section
namespace BGFixed
open Finset Function
open scoped ComplexConjugate BigOperators

abbrev Vec (p n : ℕ) := Fin n → ZMod p
abbrev Tup (d : ℕ) (V : Type) := Fin d → V

section
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] {d : ℕ}

/-- Additivity separately in every variable. -/
def Multi (T : Tup d V → W) : Prop :=
  ∀ (z : Tup d V) (i : Fin d) (a b : V),
    T (update z i (a + b)) = T (update z i a) + T (update z i b)

variable {T S : Tup d V → W}

lemma Multi.zero : Multi (fun _ : Tup d V => (0 : W)) := by
  intro _ _ _ _
  simp

lemma Multi.add (hT : Multi T) (hS : Multi S) : Multi (fun z => T z + S z) := by
  intro z i a b
  dsimp only
  rw [hT, hS]
  abel

lemma Multi.neg (hT : Multi T) : Multi (fun z => -T z) := by
  intro z i a b
  dsimp only
  rw [hT, neg_add]

lemma Multi.sub (hT : Multi T) (hS : Multi S) : Multi (fun z => T z - S z) := by
  intro z i a b
  dsimp only
  rw [hT, hS]
  abel

lemma Multi.perm (hT : Multi T) (σ : Equiv.Perm (Fin d)) :
    Multi (fun z => T (z ∘ σ)) := by
  intro z i a b
  simp only [Function.update_comp_equiv]
  exact hT _ _ _ _

lemma Multi.map {U : Type} [AddCommGroup U] (hT : Multi T) (L : W →+ U) :
    Multi (fun z => L (T z)) := by
  intro z i a b
  dsimp only
  rw [hT, map_add]

lemma Multi.zero_slot (hT : Multi T) (z : Tup d V) (i : Fin d) (hi : z i = 0) :
    T z = 0 := by
  have h := hT z i 0 0
  rw [zero_add, ← hi, update_eq_self] at h
  exact (add_left_cancel (show T z + T z = T z + 0 by rw [add_zero, ← h]))

lemma Multi.head {F : Tup (d+1) V → W} (hF : Multi F) (z : Tup d V) (a b : V) :
    F (Fin.cons (a+b) z) = F (Fin.cons a z) + F (Fin.cons b z) := by
  simpa only [Fin.update_cons_zero] using hF (Fin.cons a z) 0 a b

lemma Multi.slice {F : Tup (d+1) V → W} (hF : Multi F) (a : V) :
    Multi (fun z : Tup d V => F (Fin.cons a z)) := by
  intro z i x y
  simp only [Fin.cons_update]
  exact hF _ _ _ _

lemma multi_cons {F : Tup (d+1) V → W}
    (h₀ : ∀ (z : Tup d V) (a b : V),
      F (Fin.cons (a+b) z) = F (Fin.cons a z) + F (Fin.cons b z))
    (h₁ : ∀ a : V, Multi (fun z : Tup d V => F (Fin.cons a z))) : Multi F := by
  intro z i a b
  obtain ⟨⟨x,y⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => V)).surjective z
  change F (update (Fin.cons x y) i (a+b)) =
    F (update (Fin.cons x y) i a) + F (update (Fin.cons x y) i b)
  cases i using Fin.cases with
  | zero => simp only [Fin.update_cons_zero, h₀]
  | succ i => simpa only [Fin.cons_update] using h₁ x y i a b

lemma Multi.sum {ι : Type} {f : ι → Tup d V → W} (s : Finset ι)
    (hf : ∀ i ∈ s, Multi (f i)) : Multi (fun z => ∑ i ∈ s, f i z) := by
  intro z i a b
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun t ht => hf t ht z i a b)

end

section
variable {X Y U : Type} [Fintype X] [Fintype Y] [AddCommMonoid U] [Module ℚ≥0 U]

lemma avg_prod (f : X × Y → U) : 𝔼 z, f z = 𝔼 x, 𝔼 y, f (x, y) := by
  rw [← expect_product', univ_product_univ]

lemma avg_cons {d : ℕ} (f : Tup (d+1) X → U) :
    𝔼 z, f z = 𝔼 h : X, 𝔼 z : Tup d X, f (Fin.cons h z) := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => X)
  exact (Fintype.expect_equiv e (fun v => f (e v)) f (fun _ => rfl)).symm.trans
    (avg_prod (fun v => f (e v)))

lemma avg_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (f : Tup d X → U) :
    𝔼 z, f (z ∘ σ) = 𝔼 z, f z :=
  Fintype.expect_equiv (Equiv.arrowCongr σ.symm (Equiv.refl X)) _ _ (fun _ => rfl)

lemma avg_ext {f g : X → U} (h : ∀ x, f x = g x) :
    𝔼 x, f x = 𝔼 x, g x := congrArg (expect univ) (funext h)

lemma avg_le {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    𝔼 x, f x ≤ 𝔼 x, g x := expect_le_expect (fun i _ => h i)

lemma avg_sq_le [Nonempty X] (f : X → ℝ) : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) f

lemma avg_pow_le [Nonempty X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (d : ℕ) :
    (𝔼 x, f x) ^ (2 ^ d) ≤ 𝔼 x, f x ^ (2 ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [pow_succ 2 d, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (expect_nonneg (fun i _ => hf i)) _) ih 2).trans
      (avg_sq_le _)

lemma norm_avg_pow_le [Nonempty X] (f : X → ℂ) (d : ℕ) :
    ‖𝔼 x, f x‖ ^ (2 ^ d) ≤ 𝔼 x, ‖f x‖ ^ (2 ^ d) :=
  (pow_le_pow_left₀ (norm_nonneg _) (PFRLogM.Inverse.norm_avg f) _).trans
    (avg_pow_le _ (fun _ => norm_nonneg _) d)

lemma avg_bound {f : X → ℂ} [Nonempty X] {a : ℝ} (hf : ∀ x, ‖f x‖ ≤ a) :
    ‖𝔼 x, f x‖ ≤ a :=
  (PFRLogM.Inverse.norm_avg f).trans (expect_le univ_nonempty (fun i _ => hf i))

end
end BGFixed

end

/-!
Partially supported multilinear maps. All restrictions live on the same
ambient product. The coordinates outside the stated support are ignored.
-/
noncomputable section
namespace BGFixed
open Finset Function
open scoped Classical BigOperators

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

structure Slots (K : Type) [Field K] [Module K V] [Module K W]
    (s : Finset ι) (f : (ι → V) → W) : Prop where
  same : ∀ x y : ι → V, (∀ i ∈ s, x i = y i) → f x = f y
  add : ∀ x i, i ∈ s → ∀ a b, f (update x i (a+b)) = f (update x i a) + f (update x i b)
  smul : ∀ x i, i ∈ s → ∀ (c : K) a, f (update x i (c • a)) = c • f (update x i a)

variable {s t : Finset ι} {f g : (ι → V) → W} {i : ι}

lemma Slots.off (h : Slots K s f) (hi : i ∉ s) (x : ι → V) (a : V) :
    f (update x i a) = f x := by
  apply h.same
  exact fun j hj => update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _ _

lemma Slots.zero_at (h : Slots K s f) (hi : i ∈ s) (x : ι → V) :
    f (update x i 0) = 0 := by
  simpa using h.smul x i hi 0 0

def Slots.lin (h : Slots K s f) (hi : i ∈ s) (x : ι → V) : V →ₗ[K] W :=
  { toFun := fun a => f (update x i a)
    map_add' := h.add x i hi
    map_smul' := h.smul x i hi }

lemma Slots.cut (h : Slots K s f) (i : ι) (v : V) :
    Slots K (s.erase i) (fun x => f (update x i v)) := by
  constructor
  · intro x y he
    apply h.same
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simp only [update_of_ne hji]
      exact he j (mem_erase.mpr ⟨hji,hj⟩)
  · intro x j hj a b
    obtain ⟨hne,hmem⟩ := mem_erase.mp hj
    simp only [update_comm hne]
    exact h.add _ _ hmem a b
  · intro x j hj c a
    obtain ⟨hne,hmem⟩ := mem_erase.mp hj
    simp only [update_comm hne]
    exact h.smul _ _ hmem c a

lemma Slots.post (h : Slots K s f) (L : W →ₗ[K] U) :
    Slots K s (fun x => L (f x)) where
  same _ _ he := congrArg L (h.same _ _ he)
  add x i hi a b := by rw [h.add _ i hi,map_add]
  smul x i hi c a := by rw [h.smul _ i hi,map_smul]

lemma Slots.plus (h : Slots K s f) (h' : Slots K s g) : Slots K s (f+g) where
  same _ _ he := congrArg₂ (·+·) (h.same _ _ he) (h'.same _ _ he)
  add x i hi a b := by simp only [Pi.add_apply,h.add _ i hi,h'.add _ i hi]; abel
  smul x i hi c a := by simp only [Pi.add_apply,h.smul _ i hi,h'.smul _ i hi,smul_add]

lemma Slots.const_zero (s : Finset ι) : Slots K s (fun _ : ι → V => (0 : W)) := by
  constructor <;> intros <;> simp

lemma Slots.times {a : (ι → V) → K} (ha : Slots K s a) (h : Slots K t f)
    (hd : Disjoint s t) : Slots K (s ∪ t) (fun x => a x • f x) := by
  constructor
  · intro x y he
    rw [ha.same x y (fun i hi => he i (mem_union_left _ hi)),
      h.same x y (fun i hi => he i (mem_union_right _ hi))]
  · intro x j hj u v
    rcases mem_union.mp hj with hs|ht
    · simp only [h.off (disjoint_left.mp hd hs),ha.add _ j hs,add_smul]
    · simp only [ha.off (disjoint_left.mp hd.symm ht),h.add _ j ht,smul_add]
  · intro x j hj c u
    rcases mem_union.mp hj with hs|ht
    · simp only [h.off (disjoint_left.mp hd hs),ha.smul _ j hs,smul_eq_mul,mul_smul]
    · simp only [ha.off (disjoint_left.mp hd.symm ht),h.smul _ j ht]
      exact smul_comm _ _ _

lemma Slots.multi {d : ℕ} {T : Tup d V → W} (h : Slots K univ T) : Multi T :=
  fun z i => h.add z i (mem_univ _)

lemma Multi.slots {p d : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    {T : Tup d V → W} (h : Multi T) : Slots (ZMod p) univ T := by
  constructor
  · intro x y he
    exact congrArg _ (funext fun i => he i (mem_univ _))
  · exact fun x i _ => h x i
  · intro x i _ c u
    let L : V →+ W :=
      { toFun := fun v => T (update x i v)
        map_zero' := h.zero_slot _ i (update_self _ _ _)
        map_add' := h x i }
    exact ZMod.map_smul L c u

end BGFixed

end

/-! Normalized multiplicative cubes with a phase on the increments. -/
noncomputable section
namespace BGFixed
open Finset PFRLogM.Inverse
open scoped BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {d p : ℕ} [Fact p.Prime]

def bd (f : G → ℂ) : Prop := ∀ x, ‖f x‖ ≤ 1

def step (h : G) (f : G → ℂ) (x : G) := f x * conj (f (x+h))

def box (f : G → ℂ) (z : Tup d G) := (List.ofFn z).foldr step f

lemma step_comm (a b : G) (f : G → ℂ) : step a (step b f) = step b (step a f) := by
  funext x
  simp only [step, map_mul, starRingEnd_self_apply, add_assoc, add_comm a b]
  ring

lemma bd.step {f : G → ℂ} (hf : bd f) (h : G) : bd (BGFixed.step h f) := by
  intro x
  rw [BGFixed.step, norm_mul, Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)).trans ((one_mul _).le.trans (hf _))

lemma box_nil (f : G → ℂ) (z : Tup 0 G) : box f z = f := by
  simp [box]

lemma box_cons (f : G → ℂ) (h : G) (z : Tup d G) :
    box f (Fin.cons h z) = step h (box f z) := by
  simp only [box, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.foldr_cons]

lemma box_step (f : G → ℂ) (z : Tup d G) (h : G) :
    box (step h f) z = step h (box f z) := by
  unfold box
  induction List.ofFn z with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, step_comm a h]; rfl

lemma box_perm (f : G → ℂ) (z : Tup d G) (σ : Equiv.Perm (Fin d)) :
    box f (z ∘ σ) = box f z := by
  let _ : LeftCommutative (step (G := G)) := ⟨step_comm⟩
  exact (σ.ofFn_comp_perm z).foldr_eq f

lemma bd.box {f : G → ℂ} (hf : bd f) (z : Tup d G) : bd (BGFixed.box f z) := by
  unfold BGFixed.box
  induction List.ofFn z with
  | nil => exact hf
  | cons a l ih => exact ih.step a

variable [Fintype G]

def test (f : G → ℂ) (T : Tup d G → ZMod p) : ℂ :=
  𝔼 z, (𝔼 x, box f z x) * expc (T z)

def mass (f : G → ℂ) (T : Tup d G → ZMod p) : ℝ := ‖test f T‖

def biasF (T : Tup d G → ZMod p) : ℝ := ‖𝔼 z, expc (T z)‖

def energy (d : ℕ) (f : G → ℂ) : ℝ := (𝔼 z : Tup d G, 𝔼 x, box f z x).re

lemma mass_le_one {f : G → ℂ} (hf : bd f) (T : Tup d G → ZMod p) : mass f T ≤ 1 := by
  refine avg_bound fun z => ?_
  rw [norm_mul, norm_expc, mul_one]
  exact avg_bound (hf.box z)

lemma biasF_le_one (T : Tup d G → ZMod p) : biasF T ≤ 1 :=
  avg_bound (fun _ => (norm_expc _).le)

lemma test_cons (f : G → ℂ) (T : Tup (d+1) G → ZMod p) :
    test f T = 𝔼 h, test (step h f) (fun z : Tup d G => T (Fin.cons h z)) := by
  unfold test
  rw [avg_cons]
  simp only [box_cons, box_step]

lemma energy_step (f : G → ℂ) :
    energy (d+1) f = 𝔼 h, energy d (step h f) := by
  unfold energy
  rw [avg_cons, Complex.re_expect]
  simp only [box_cons, box_step]

lemma mean_step (f : G → ℂ) :
    (𝔼 h, 𝔼 x, step h f x) = ((‖𝔼 x, f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [cast_norm_sq, conj_avg, Fintype.expect_mul_expect, expect_comm]
  refine avg_ext fun x => ?_
  rw [← Fintype.expect_equiv (Equiv.addLeft x) (fun h => f x * conj (f (x+h)))
    (fun y => f x * conj (f y)) (fun _ => rfl)]
  rfl

lemma twist_step (f : G → ℂ) (L : G → ZMod p) (hL : ∀ a b, L (a + b) = L a + L b) :
    (𝔼 h, (𝔼 x, step h f x) * expc (L h)) =
      ((‖𝔼 x, f x * expc (-L x)‖ ^ 2 : ℝ) : ℂ) := by
  rw [← mean_step]
  refine avg_ext fun h => ?_
  rw [expect_mul]
  refine avg_ext fun x => ?_
  simp only [step, map_mul, expc_conj, neg_neg, hL, expc_add]
  rw [← expc_conj]
  have he : conj (expc (L x)) * expc (L x) = 1 := by
    rw [expc_conj, ← expc_add, neg_add_cancel, expc_zero]
  linear_combination -f x * conj (f (x+h)) * expc (L h) * he

lemma test_sq (f : G → ℂ) {T : Tup (d+1) G → ZMod p} (hT : Multi T) :
    test f T =
      ((𝔼 z : Tup d G, ‖𝔼 x, box f z x * expc (-T (Fin.cons x z))‖ ^ 2 : ℝ) : ℂ) := by
  rw [test, avg_cons, expect_comm, cast_avg]
  exact avg_ext fun z => by
    simp only [box_cons]
    exact twist_step (box f z) _ (hT.head z)

lemma test_real (f : G → ℂ) {T : Tup d G → ZMod p} (hd : 0 < d) (hT : Multi T) :
    test f T = (mass f T : ℂ) := by
  cases d with
  | zero => omega
  | succ d =>
    rw [mass, test_sq f hT, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact expect_nonneg fun _ _ => sq_nonneg _

lemma mass_cons (f : G → ℂ) {T : Tup (d+1) G → ZMod p} (hd : 0 < d) (hT : Multi T) :
    mass f T = 𝔼 h, mass (step h f) (fun z : Tup d G => T (Fin.cons h z)) := by
  apply Complex.ofReal_injective
  rw [← test_real f (Nat.succ_pos _) hT, test_cons, cast_avg]
  exact avg_ext fun h => test_real _ hd (hT.slice h)

lemma mass_zero (f : G → ℂ) (hd : 0 < d) :
    mass f (fun _ : Tup d G => (0 : ZMod p)) = energy d f := by
  have ht := test_real (p := p) f hd Multi.zero
  simpa only [test, expc_zero, mul_one, Complex.ofReal_re, energy] using
    (congrArg Complex.re ht).symm

lemma energy_sq (f : G → ℂ) :
    energy (d+1) f = 𝔼 z : Tup d G, ‖𝔼 x, box f z x‖ ^ 2 := by
  unfold energy
  rw [avg_cons, expect_comm]
  simp only [box_cons, mean_step, ← cast_avg, Complex.ofReal_re]

lemma energy_nonneg {d : ℕ} (hd : 0 < d) (f : G → ℂ) : 0 ≤ energy d f := by
  cases d with
  | zero => omega
  | succ d => rw [energy_sq]; exact expect_nonneg fun _ _ => sq_nonneg _

lemma energy_le_one (d : ℕ) {f : G → ℂ} (hf : bd f) : energy d f ≤ 1 :=
  (Complex.re_le_norm _).trans (avg_bound fun z => avg_bound (hf.box z))

lemma mean_le_energy (hd : 0 < d) (f : G → ℂ) :
    ‖𝔼 x, f x‖ ^ (2 ^ d) ≤ energy d f := by
  induction d, hd using Nat.le_induction generalizing f with
  | base => simp [energy_sq, box_nil]
  | succ d hd ih =>
    rw [pow_succ', pow_mul, energy_step]
    have he : ‖𝔼 x, f x‖ ^ 2 = ‖𝔼 h, 𝔼 x, step h f x‖ := by
      rw [mean_step, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [he]
    exact (norm_avg_pow_le _ d).trans (avg_le fun h => ih (step h f))

lemma mass_perm (f : G → ℂ) (T : Tup d G → ZMod p) (σ : Equiv.Perm (Fin d)) :
    mass f (fun z => T (z ∘ σ)) = mass f T := by
  unfold mass test
  rw [← avg_perm σ (fun z => (𝔼 x, box f z x) * expc (T z))]
  simp only [box_perm]

lemma energy_eq {n : ℕ} (f : Vec p n → ℂ) :
    energy d f = ((((p : ℂ)^n)^(d+1))⁻¹ * ∑ x, ∑ h : Tup d (Vec p n), box f h x).re := by
  unfold energy
  rw [sum_comm]
  simp only [Fintype.expect_eq_sum_div_card, ← sum_mul, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Nat.cast_pow, div_eq_mul_inv, pow_succ, mul_inv]
  ring_nf

end BGFixed

end

/-! Positivity and supermultiplicativity of the bias of separately additive forms. -/
noncomputable section
namespace BGFixed
open Finset PFRLogM.Inverse
open scoped BigOperators ComplexConjugate Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {d p : ℕ} [Fact p.Prime]

lemma orthogonal {L : G → ZMod p} (hL : ∀ a b, L (a+b) = L a + L b) :
    (𝔼 h, expc (L h)) = if ∀ h, L h = 0 then 1 else 0 := by
  split
  next h => simp [h]
  next h =>
    obtain ⟨a, ha⟩ := not_forall.mp h
    refine cancel_avg _ (fun a b => by rw [hL, expc_add]) (y := a) ?_
    rw [expc, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
    exact fun he => ha (neg_eq_zero.mp (ZMod.injective_stdAddChar he))

lemma orthogonal_pair {L K : G → ZMod p} (hl : ∀ a b, L (a+b) = L a + L b)
    (hk : ∀ a b, K (a+b) = K a + K b) :
    ((𝔼 h, expc (L h)) * 𝔼 h, expc (K h)).re ≤
      (𝔼 h, expc (L h) * expc (K h)).re := by
  have hh : ∀ a b, L (a+b) + K (a+b) = (L a + K a) + (L b + K b) := by
    intro a b
    rw [hl, hk]
    abel
  simp only [← expc_add, orthogonal (L := fun h => L h + K h) hh, orthogonal hl, orthogonal hk]
  split_ifs with h₁ h₂ h₃ <;> simp_all

omit [AddCommGroup G] in
lemma biasF_nn (T : Tup d G → ZMod p) : 0 ≤ biasF T := norm_nonneg _

lemma biasF_count {T : Tup (d+1) G → ZMod p} (hT : Multi T) :
    biasF T = 𝔼 z : Tup d G, if ∀ h : G, T (Fin.cons h z) = 0 then (1:ℝ) else 0 := by
  have he : (𝔼 z, expc (T z)) =
      ((𝔼 z : Tup d G, if ∀ h : G, T (Fin.cons h z) = 0 then (1:ℝ) else 0 : ℝ) : ℂ) := by
    rw [avg_cons, expect_comm, cast_avg]
    refine avg_ext fun z => ?_
    rw [orthogonal (L := fun h => T (Fin.cons h z)) (hT.head z)]
    split <;> simp
  rw [biasF, he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact expect_nonneg fun _ _ => by split <;> norm_num

lemma biasF_complex {T : Tup d G → ZMod p} (hd : 0 < d) (hT : Multi T) :
    (𝔼 z, expc (T z)) = (biasF T : ℂ) := by
  cases d with
  | zero => omega
  | succ d =>
    rw [avg_cons, expect_comm, biasF_count hT, cast_avg]
    refine avg_ext fun z => ?_
    rw [orthogonal (L := fun h => T (Fin.cons h z)) (hT.head z)]
    split <;> simp

lemma biasF_cons {T : Tup (d+1) G → ZMod p} (hd : 0 < d) (hT : Multi T) :
    biasF T = 𝔼 h, biasF (fun z : Tup d G => T (Fin.cons h z)) := by
  apply Complex.ofReal_injective
  rw [← biasF_complex (Nat.succ_pos _) hT, avg_cons, cast_avg]
  exact avg_ext fun h => biasF_complex hd (hT.slice h)

lemma biasF_mul (c : ZMod p) {T : Tup d G → ZMod p} (hT : Multi T) :
    biasF T ≤ biasF (fun z => c * T z) := by
  cases d with
  | zero =>
    have hev (F : Tup 0 G → ZMod p) : biasF F = 1 := by
      simp [biasF]
    rw [hev, hev]
  | succ d =>
    have hc : Multi (fun z => c * T z) := by
      intro z i a b
      simp only [hT z i a b, mul_add]
    rw [biasF_count hT, biasF_count hc]
    refine avg_le fun z => ?_
    split
    next h => simp [h]
    next => split <;> norm_num

omit [AddCommGroup G] in
lemma biasF_neg (T : Tup d G → ZMod p) : biasF (fun z => -T z) = biasF T := by
  simp only [biasF, ← expc_conj, ← conj_avg, Complex.norm_conj]

omit [AddCommGroup G] in
lemma biasF_perm (T : Tup d G → ZMod p) (σ : Equiv.Perm (Fin d)) :
    biasF (fun z => T (z ∘ σ)) = biasF T := by
  unfold biasF
  rw [avg_perm σ (fun z => expc (T z))]

lemma biasF_pair {T S : Tup (d+1) G → ZMod p} (hd : 0 < d) (hT : Multi T) (hS : Multi S) :
    biasF T * biasF S ≤
      𝔼 h, biasF (fun z : Tup d G => T (Fin.cons h z)) *
        biasF (fun z : Tup d G => S (Fin.cons h z)) := by
  let H (a : G) (z : Tup d G) := expc (T (Fin.cons a z))
  let K (a : G) (z : Tup d G) := expc (S (Fin.cons a z))
  have ha : biasF T * biasF S = (𝔼 z, 𝔼 w, (𝔼 h, H h z) * 𝔼 h, K h w).re := by
    rw [← Fintype.expect_mul_expect, expect_comm, expect_comm univ univ (fun w h => K h w)]
    dsimp only [H, K]
    rw [← avg_cons (fun z => expc (T z)), ← avg_cons (fun z => expc (S z)),
      biasF_complex (Nat.succ_pos _) hT, biasF_complex (Nat.succ_pos _) hS,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [ha]
  have hb : (𝔼 z, 𝔼 w, 𝔼 h, H h z * K h w).re =
      𝔼 h, biasF (fun z : Tup d G => T (Fin.cons h z)) *
        biasF (fun z : Tup d G => S (Fin.cons h z)) := by
    have hcomm : (𝔼 z, 𝔼 w, 𝔼 h, H h z * K h w) = 𝔼 h, 𝔼 z, 𝔼 w, H h z * K h w := by
      rw [expect_comm univ univ (fun h z => 𝔼 w, H h z * K h w)]
      exact avg_ext fun _ => expect_comm _ _ _
    rw [hcomm, Complex.re_expect]
    refine avg_ext fun h => ?_
    rw [← Fintype.expect_mul_expect (H h) (K h)]
    dsimp only [H, K]
    rw [biasF_complex hd (hT.slice h), biasF_complex hd (hS.slice h),
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hb]
  simp only [Complex.re_expect univ (fun z => 𝔼 w, (𝔼 h, H h z) * 𝔼 h, K h w),
    Complex.re_expect univ (fun z => 𝔼 w, 𝔼 h, H h z * K h w)]
  refine avg_le fun z => ?_
  rw [Complex.re_expect, Complex.re_expect]
  exact avg_le fun w => orthogonal_pair (L := fun h => T (Fin.cons h z))
    (K := fun h => S (Fin.cons h w)) (hT.head z) (hS.head w)

lemma biasF_add {T S : Tup d G → ZMod p} (hT : Multi T) (hS : Multi S) :
    biasF T * biasF S ≤ biasF (fun z => T z + S z) := by
  induction d with
  | zero => simp [biasF]
  | succ d ih =>
    by_cases hd : 0 < d
    · refine (biasF_pair hd hT hS).trans ?_
      rw [biasF_cons hd (hT.add hS)]
      exact avg_le fun h => ih (hT.slice h) (hS.slice h)
    · have : d = 0 := by omega
      subst d
      rw [biasF_count hT, biasF_count hS, biasF_count (hT.add hS)]
      simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_unique,
        Fintype.card_unique, Nat.cast_one, div_one]
      split_ifs <;> simp_all

lemma biasF_sub {T S : Tup d G → ZMod p} (hT : Multi T) (hS : Multi S) :
    biasF T * biasF S ≤ biasF (fun z => T z - S z) := by
  simpa only [biasF_neg, sub_eq_add_neg] using biasF_add hT hS.neg

end BGFixed

end

/-!
Transfer between two multilinear twists using only the bias of their
difference. The repeated Cauchy–Schwarz argument is carried out on the
increment variables. It does not require a decomposition of the difference.
-/
noncomputable section
namespace BGFixed
open Finset PFRLogM.Inverse
open scoped BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {d p : ℕ} [Fact p.Prime]

lemma expc_sub (a b : ZMod p) : expc (a - b) = expc a * conj (expc b) := by
  rw [sub_eq_add_neg, expc_add, expc_conj]

lemma sq_avg_diff (b : G → ℂ) :
    ((‖𝔼 t, b t‖ ^ 2 : ℝ) : ℂ) = 𝔼 h, 𝔼 t, b (t+h) * conj (b t) := by
  rw [cast_norm_sq, conj_avg, Fintype.expect_mul_expect, expect_comm,
    expect_comm univ univ (fun h t => b (t+h) * conj (b t))]
  exact avg_ext fun t => (Fintype.expect_equiv (Equiv.addLeft t)
    (fun h => b (t+h) * conj (b t)) (fun u => b u * conj (b t)) (fun _ => rfl)).symm

lemma cs_row {g : G → ℂ} (hg : bd g) (Q : G → ZMod p) :
    ‖𝔼 t, (𝔼 x, step t g x) * expc (Q t)‖ ^ 2 ≤
      (𝔼 h, 𝔼 t, (𝔼 x, step h g x) * expc (Q (t+h) - Q t)).re := by
  let b (x t : G) := conj (g (x+t)) * expc (Q t)
  have hleft : (𝔼 t, (𝔼 x, step t g x) * expc (Q t)) =
      𝔼 x, g x * 𝔼 t, b x t := by
    simp only [expect_mul, mul_expect, step, b, mul_assoc]
    rw [expect_comm]
  have hright : ((𝔼 x, ‖𝔼 t, b x t‖ ^ 2 : ℝ) : ℂ) =
      𝔼 h, 𝔼 t, (𝔼 x, step h g x) * expc (Q (t+h) - Q t) := by
    simp only [cast_avg, sq_avg_diff]
    rw [expect_comm]
    refine avg_ext fun h => ?_
    rw [expect_comm]
    refine avg_ext fun t => ?_
    rw [expect_mul]
    refine Fintype.expect_equiv (Equiv.addRight t) _ _ fun x => ?_
    simp only [b, step, Equiv.coe_addRight, map_mul, starRingEnd_self_apply,
      expc_sub, add_assoc]
    ring
  rw [hleft, ← hright, Complex.ofReal_re]
  refine (avg_sq _).trans (avg_le fun x => pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg x)

lemma cs_head {f : G → ℂ} (hf : bd f) (Q : Tup (d+1) G → ZMod p) :
    mass f Q ^ 2 ≤
      (𝔼 h, 𝔼 t, test (step h f)
        (fun z : Tup d G => Q (Fin.cons (t+h) z) - Q (Fin.cons t z))).re := by
  unfold mass test
  rw [avg_cons, expect_comm]
  have hcomm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (u : α → β → γ → ℂ) :
      (𝔼 a, 𝔼 b, 𝔼 c, u a b c) = 𝔼 c, 𝔼 a, 𝔼 b, u a b c := by
    rw [expect_comm univ univ (fun c a => 𝔼 b, u a b c)]
    exact avg_ext fun _ => expect_comm _ _ _
  rw [hcomm, Complex.re_expect]
  simp only [box_cons, box_step]
  exact (avg_sq _).trans (avg_le fun z => cs_row (hf.box z) (fun t => Q (Fin.cons t z)))

omit [Fintype G] in
lemma cons_add_cons (a b : G) (x y : Tup d G) :
    (Fin.cons a x : Tup (d+1) G) + Fin.cons b y = Fin.cons (a+b) (x+y) := by
  funext i
  cases i using Fin.cases <;> simp

def shifted (M S : Tup d G → ZMod p) (u : Tup d G) (z : Tup d G) :=
  M z + S z - S (z+u)

lemma shifted_cs {f : G → ℂ} (hf : bd f) {M S : Tup (d+1) G → ZMod p}
    (hM : Multi M) (hS : Multi S) (u : Tup (d+1) G) :
    mass f (shifted M S u) ^ 2 ≤
      (𝔼 h, test (step h f) (shifted
        (fun z : Tup d G => M (Fin.cons h z))
        (fun z : Tup d G => S (Fin.cons h z)) (Fin.tail u))).re := by
  refine (cs_head hf _).trans (le_of_eq (congrArg Complex.re (avg_ext fun h => ?_)))
  refine Eq.trans ?_ (Fintype.expect_const (ι := G) _)
  refine avg_ext fun t => congrArg (test (step h f)) ?_
  funext z
  obtain ⟨⟨a,w⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => G)).surjective u
  change shifted M S (Fin.cons a w) (Fin.cons (t+h) z) -
      shifted M S (Fin.cons a w) (Fin.cons t z) = M (Fin.cons h z) +
        S (Fin.cons h z) - S (Fin.cons h (z+w))
  simp only [shifted, cons_add_cons, hM.head, hS.head]
  abel

lemma shifted_bound {f : G → ℂ} (hf : bd f) {M S : Tup d G → ZMod p}
    (hM : Multi M) (hS : Multi S) (u : Tup d G) (hd : 0 < d) :
    mass f (shifted M S u) ^ (2^d) ≤ mass f M := by
  induction d, hd using Nat.le_induction generalizing f with
  | base =>
    have h := shifted_cs hf hM hS u
    have htriv (A B : Tup 0 G → ZMod p) (v : Tup 0 G) :
        shifted A B v = A := by
      funext z
      rw [shifted, Subsingleton.elim (z+v) z, add_sub_cancel_right]
    simp only [htriv, ← test_cons] at h
    rw [pow_one]
    exact h.trans (Complex.re_le_norm _)
  | succ d hd ih =>
    rw [pow_succ', pow_mul, mass_cons f hd hM]
    refine (pow_le_pow_left₀ (sq_nonneg _)
      ((shifted_cs hf hM hS u).trans (Complex.re_le_norm _)) _).trans ?_
    refine (norm_avg_pow_le _ d).trans (avg_le fun h => ?_)
    exact ih (hf.step h) (hM.slice h) (hS.slice h) (Fin.tail u)

/-- The difference of phases can be paid for using its analytic bias. -/
lemma transfer {f : G → ℂ} (hf : bd f) {T M : Tup d G → ZMod p}
    (hT : Multi T) (hM : Multi M) (hd : 0 < d) :
    (mass f T * biasF (fun z => T z - M z)) ^ (2^d) ≤ mass f M := by
  let S := fun z => T z - M z
  have hs : Multi S := hT.sub hM
  have hid : test f T * conj (𝔼 z, expc (S z)) =
      𝔼 u, test f (shifted M S u) := by
    unfold test
    rw [conj_avg, Fintype.expect_mul_expect,
      expect_comm univ univ (fun u z => (𝔼 x, box f z x) * expc (shifted M S u z))]
    refine avg_ext fun z => ?_
    refine (Fintype.expect_equiv (Equiv.addLeft z) _ _ (fun u => ?_)).symm
    rw [shifted, show M z + S z = T z by unfold S; abel, expc_sub, mul_assoc]
    rfl
  change (‖test f T‖ * ‖𝔼 z, expc (S z)‖) ^ (2^d) ≤ _
  rw [← Complex.norm_conj (𝔼 z, expc (S z)), ← norm_mul, hid]
  exact (norm_avg_pow_le _ d).trans
    (expect_le univ_nonempty fun u _ => shifted_bound hf hM hs u hd)

end BGFixed

end

/-! A dense family of correlated rows has many biased additive quadruples. -/
noncomputable section
namespace BGFixed
open Finset PFRLogM.Inverse
open scoped BigOperators ComplexConjugate Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {d p : ℕ} [Fact p.Prime]

lemma row_corr {g : G → ℂ} (hg : bd g) (w : G → ℂ) :
    ‖𝔼 h, (𝔼 x, step h g x) * w h‖ ^ 4 ≤ 𝔼 k, ‖𝔼 h, step k w h‖ ^ 2 := by
  let b (x t : G) := conj (g (x+t)) * w t
  have hleft : (𝔼 t, (𝔼 x, step t g x) * w t) = 𝔼 x, g x * 𝔼 t, b x t := by
    simp only [expect_mul, mul_expect, step, b, mul_assoc]
    rw [expect_comm]
  have hright : ((𝔼 x, ‖𝔼 t, b x t‖ ^ 2 : ℝ) : ℂ) =
      𝔼 k, (𝔼 x, step k g x) * conj (𝔼 h, step k w h) := by
    simp only [cast_avg, sq_avg_diff]
    rw [expect_comm]
    refine avg_ext fun k => ?_
    rw [expect_comm, conj_avg, Fintype.expect_mul_expect,
      expect_comm univ univ (fun x h => step k g x * conj (step k w h))]
    refine avg_ext fun h => ?_
    refine Fintype.expect_equiv (Equiv.addRight h) _ _ fun x => ?_
    simp only [b, step, Equiv.coe_addRight, map_mul, starRingEnd_self_apply, add_assoc]
    ring
  have h1 : ‖𝔼 t, (𝔼 x, step t g x) * w t‖ ^ 2 ≤ 𝔼 x, ‖𝔼 t, b x t‖ ^ 2 := by
    rw [hleft]
    refine (avg_sq _).trans (avg_le fun x => pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg x)
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans ?_
  rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, hright]
  refine (avg_sq _).trans (avg_le fun k => pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (avg_bound (hg.step k))

lemma quad_identity (w : G → ℂ) :
    ((𝔼 k, ‖𝔼 h, step k w h‖ ^ 2 : ℝ) : ℂ) =
      𝔼 x, 𝔼 a, 𝔼 b, step a (step b w) x := by
  simp only [cast_avg, cast_norm_sq, conj_avg, Fintype.expect_mul_expect]
  rw [expect_comm]
  refine avg_ext fun x => avg_ext fun a => ?_
  refine (Fintype.expect_equiv (Equiv.addLeft x) _ _ fun b => ?_).symm
  simp only [step, Equiv.coe_addLeft, map_mul, starRingEnd_self_apply, add_assoc, add_comm a b]
  ring

omit [Fintype G] in
def inside (H : Finset G) (x a b : G) : Prop :=
  x ∈ H ∧ x+a ∈ H ∧ x+b ∈ H ∧ x+a+b ∈ H

omit [Fintype G] in
def defect {W : Type} [AddCommGroup W] (T : G → W) (x a b : G) :=
  T x + T (x+a+b) - T (x+a) - T (x+b)

def quad (H : Finset G) (T : G → Tup d G → ZMod p) : ℝ :=
  𝔼 x, 𝔼 a, 𝔼 b, if inside H x a b then biasF (defect T x a b) else 0

def rows (f : G → ℂ) (H : Finset G) (T : G → Tup d G → ZMod p) : ℝ :=
  𝔼 h, if h ∈ H then mass (step h f) (T h) else 0

def weights (H : Finset G) (T : G → Tup d G → ZMod p) (z : Tup d G) (x : G) :=
  if x ∈ H then expc (T x z) else 0

lemma rows_expand (hd : 0 < d) (f : G → ℂ) (H : Finset G)
    {T : G → Tup d G → ZMod p} (hT : ∀ h, Multi (T h)) :
    (rows f H T : ℂ) = 𝔼 z, 𝔼 h, (𝔼 x, step h (box f z) x) * weights H T z h := by
  rw [rows, cast_avg, expect_comm]
  refine avg_ext fun h => ?_
  by_cases hh : h ∈ H
  · simp only [weights, ite_eq_left hh, ← test_real _ hd (hT h), test, box_step]
  · simp [weights, hh]

lemma weights_box (H : Finset G) (T : G → Tup d G → ZMod p) (x a b : G) :
    (𝔼 z, step a (step b (weights H T z)) x).re ≤
      if inside H x a b then biasF (defect T x a b) else 0 := by
  by_cases ht : inside H x a b
  · rw [ite_eq_left ht, biasF]
    refine le_trans (Complex.re_le_norm _) (le_of_eq (congrArg norm (avg_ext fun z => ?_)))
    obtain ⟨hx,ha,hb,hab⟩ := ht
    simp only [weights, step, ite_eq_left hx, ite_eq_left hb, ite_eq_left ha, ite_eq_left hab, map_mul,
      starRingEnd_self_apply, defect, Pi.sub_apply, Pi.add_apply, expc_sub, expc_add]
    ring
  · rw [ite_eq_right ht]
    unfold inside at ht
    push Not at ht
    by_cases hx : x ∈ H
    · by_cases ha : x+a ∈ H
      · by_cases hb : x+b ∈ H
        · simp [step, weights, ht hx ha hb]
        · simp [step, weights, hb]
      · simp [step, weights, ha]
    · simp [step, weights, hx]

theorem rows_to_quad (hd : 0 < d) {f : G → ℂ} (hf : bd f) (H : Finset G)
    {T : G → Tup d G → ZMod p} (hT : ∀ h, Multi (T h)) :
    rows f H T ^ 4 ≤ quad H T := by
  have hr : 0 ≤ rows f H T := expect_nonneg fun h _ => by
    split
    · exact norm_nonneg _
    · exact le_rfl
  rw [← Real.norm_of_nonneg hr, ← Complex.norm_real, rows_expand hd f H hT]
  refine (norm_avg_pow_le _ 2).trans (le_trans (avg_le fun z =>
    row_corr (hf.box z) (weights H T z)) ?_)
  have he (z : Tup d G) := congrArg Complex.re (quad_identity (weights H T z))
  simp only [Complex.ofReal_re, Complex.re_expect] at he
  unfold quad
  simp_rw [he]
  rw [expect_comm]
  refine avg_le fun x => ?_
  rw [expect_comm]
  refine avg_le fun a => ?_
  rw [expect_comm]
  refine avg_le fun b => ?_
  rw [← Complex.re_expect]
  exact weights_box H T x a b

end BGFixed

end

/-!
Affine fitting in analytic bias. The fitting input below is the conclusion
needed from Section 6.1 of Hexagon 2612.01742v1. Both the hypothesis and the
conclusion are averaged, so threshold losses are absorbed in a single power.
-/
noncomputable section
namespace BGFixed
open Finset PFRLogM.Inverse
open scoped BigOperators ComplexConjugate Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {d p : ℕ} [Fact p.Prime]

def fitted (A : Tup d G → ZMod p) (M : Tup (d+1) G → ZMod p) (h : G) (z : Tup d G) :=
  A z + M (Fin.cons h z)

def score (H : Finset G) (T : G → Tup d G → ZMod p)
    (A : Tup d G → ZMod p) (M : Tup (d+1) G → ZMod p) : ℝ :=
  𝔼 h, if h ∈ H then biasF (fun z => T h z - fitted A M h z) else 0

def Fits (d p : ℕ) [Fact p.Prime] : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ (n : ℕ) (H : Finset (Vec p n)) (T : Vec p n → Tup d (Vec p n) → ZMod p),
    (∀ h, Multi (T h)) → ∀ t : ℝ, 0 < t → t ≤ 1/2 → t ≤ quad H T →
    ∃ (A : Tup d (Vec p n) → ZMod p) (M : Tup (d+1) (Vec p n) → ZMod p),
      Multi A ∧ Multi M ∧ t ^ k ≤ score H T A M

lemma drop_const (hd : 0 < d) (f : G → ℂ)
    {A : Tup d G → ZMod p} {M : Tup (d+1) G → ZMod p} (hA : Multi A) (hM : Multi M) :
    (𝔼 h, mass (step h f) (fitted A M h)) ≤ mass f M := by
  let R (z : Tup d G) := ‖𝔼 x, box f z x * expc (-M (Fin.cons x z))‖ ^ 2
  have hR (z) : 0 ≤ R z := sq_nonneg _
  have hm : mass f M = 𝔼 z, R z := by
    rw [mass, test_sq f hM, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact expect_nonneg fun z _ => hR z
  have he : ((𝔼 h, mass (step h f) (fitted A M h) : ℝ) : ℂ) =
      𝔼 z, (R z : ℂ) * expc (A z) := by
    rw [cast_avg]
    have ht (h : G) : (mass (step h f) (fitted A M h) : ℂ) =
        test (step h f) (fitted A M h) := (test_real _ hd (hA.add (hM.slice h))).symm
    simp only [ht, test, box_step]
    rw [expect_comm]
    refine avg_ext fun z => ?_
    unfold R
    rw [← twist_step _ (fun x => M (Fin.cons x z)) (hM.head z), expect_mul]
    refine avg_ext fun h => ?_
    rw [fitted, expc_add]
    ring
  have hn : 0 ≤ 𝔼 h, mass (step h f) (fitted A M h) := expect_nonneg fun _ _ => norm_nonneg _
  rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, he, hm]
  refine (norm_avg _).trans (avg_le fun z => ?_)
  rw [norm_mul, norm_expc, mul_one, Complex.norm_real, Real.norm_of_nonneg (hR _)]

lemma score_to_mass (hd : 0 < d) {f : G → ℂ} (hf : bd f) (H : Finset G)
    {T : G → Tup d G → ZMod p} (hT : ∀ h, Multi (T h))
    {r : ℝ} (hr : 0 ≤ r) (hrow : ∀ h ∈ H, r ≤ mass (step h f) (T h))
    {A : Tup d G → ZMod p} {M : Tup (d+1) G → ZMod p} (hA : Multi A) (hM : Multi M) :
    (r * score H T A M) ^ (2^d) ≤ mass f M := by
  rw [score, mul_expect]
  refine le_trans ?_ (drop_const hd f hA hM)
  refine (avg_pow_le _ (fun h => mul_nonneg hr ?_) d).trans (avg_le fun h => ?_)
  · split
    · exact biasF_nn _
    · exact le_rfl
  · by_cases hh : h ∈ H
    · rw [ite_eq_left hh]
      exact (pow_le_pow_left₀ (mul_nonneg hr (biasF_nn _))
        (mul_le_mul_of_nonneg_right (hrow h hh) (biasF_nn _)) _).trans
          (transfer (hf.step h) (hT h) (show Multi (fitted A M h) from hA.add (hM.slice h)) hd)
    · rw [ite_eq_right hh, mul_zero, zero_pow (by positivity : (2:ℕ)^d ≠ 0)]
      exact norm_nonneg _

end BGFixed

end

/-!
The frozen cube uses the conjugate at the translated point. Consequently
the discrete polar in the phase test has the sign (-1)^d.
-/
noncomputable section
namespace BGFixed
open Conjectures.BenGreen.U4Lower
open Finset PFRLogM.Inverse MvPolynomial
open scoped BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {d p n : ℕ} [Fact p.Prime]

def rotate (f : G → ℂ) (Q : G → ZMod p) (x : G) := f x * expc (Q x)

omit [AddCommGroup G] in
lemma bd.rotate {f : G → ℂ} (hf : bd f) (Q : G → ZMod p) : bd (BGFixed.rotate f Q) := by
  intro x
  rw [BGFixed.rotate, norm_mul, norm_expc, mul_one]
  exact hf x

lemma box_rotate (f : G → ℂ) (Q : G → ZMod p) (z : Tup d G) (x : G) :
    box (rotate f Q) z x = box f z x * expc ((-1)^d * diffFin d z Q x) := by
  induction d generalizing x with
  | zero => simp [box_nil, rotate, diffFin]
  | succ d ih =>
    obtain ⟨⟨a,y⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => G)).surjective z
    change box (rotate f Q) (Fin.cons a y) x =
      box f (Fin.cons a y) x * expc ((-1)^(d+1) * diffFin (d+1) (Fin.cons a y) Q x)
    simp only [box_cons, step, ih, map_mul, expc_conj, diffFin, diff1, Fin.cons_zero, Fin.cons_succ]
    rw [mul_mul_mul_comm, ← expc_add]
    congr 2
    ring

lemma mass_eq_energy [Fintype G] {Q : G → ZMod p} {T : Tup d G → ZMod p}
    (hd : 0 < d) (f : G → ℂ) (hT : Multi T)
    (h : ∀ z x, (-1)^d * diffFin d z Q x = T z) :
    mass f T = energy d (rotate f Q) := by
  rw [energy]
  simp only [box_rotate, h, ← expect_mul]
  exact (congrArg Complex.re (test_real f hd hT)).symm

lemma extract_polar [Fintype G] {Q : G → ZMod p} (hd : 0 < d) (f : G → ℂ)
    (hQ : IsPolyDeg d Q) :
    ∃ T : Tup d G → ZMod p, Multi T ∧
      ‖𝔼 x, rotate f Q x‖ ^ (2^d) ≤ mass f T := by
  let T := fun z => (-1 : ZMod p)^d * polyPolar d Q z
  have ht : Multi T := by
    intro z i a b
    simp only [T, polyPolar_add_coord hQ, mul_add]
  refine ⟨T, ht, ?_⟩
  rw [mass_eq_energy (Q := Q) hd f ht (fun z x => by rw [diffFin_eq_polyPolar hQ])]
  exact mean_le_energy hd _

lemma head_linear {F : Tup (d+1) (Vec p n) → ZMod p} (hF : Multi F)
    (z : Tup d (Vec p n)) :
    ∃ L : Vec p n →ₗ[ZMod p] ZMod p, ∀ a, L a = F (Fin.cons a z) := by
  let L : Vec p n →+ ZMod p :=
    { toFun := fun a => F (Fin.cons a z)
      map_zero' := hF.zero_slot _ 0 (Fin.cons_zero _ _)
      map_add' := hF.head z }
  exact ⟨L.toZModLinearMap p, fun _ => rfl⟩

lemma diagonal_poly {T : Tup d (Vec p n) → ZMod p} (hT : Multi T) :
    ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ d ∧
      ∀ x, eval x q = T (fun _ => x) := by
  induction d with
  | zero =>
    refine ⟨C (T 0), (totalDegree_C _).le, fun x => ?_⟩
    rw [eval_C, Subsingleton.elim (fun _ : Fin 0 => x) 0]
  | succ d ih =>
    let B := Pi.basisFun (ZMod p) (Fin n)
    choose Q hQ hval using fun i => ih (hT.slice (B i))
    refine ⟨∑ i, X i * Q i, (totalDegree_finsetSum _ _).trans ?_, fun x => ?_⟩
    · refine Finset.sup_le (fun i _ => (totalDegree_mul _ _).trans ?_)
      rw [totalDegree_X, Nat.add_comm]
      exact Nat.add_le_add_right (hQ i) 1
    · obtain ⟨L, hL⟩ := head_linear hT (fun _ => x)
      have he : (Fin.cons x (fun _ : Fin d => x) : Tup (d+1) (Vec p n)) = fun _ => x := by
        funext i
        cases i using Fin.cases <;> simp
      have hsum := congrArg L (B.sum_repr x)
      rw [map_sum] at hsum
      simp only [map_smul, smul_eq_mul] at hsum
      simp only [hL, he] at hsum
      simp only [map_sum, map_mul, eval_X, hval]
      exact hsum

def Symmetric (T : Tup d G → ZMod p) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)) (z : Tup d G), T (z ∘ σ) = T z

lemma fact_unit (h : d < p) : (d.factorial : ZMod p) ≠ 0 :=
  fun he => (not_le.mpr h) ((Fact.out : p.Prime).dvd_factorial.mp
    ((ZMod.natCast_eq_zero_iff _ _).mp he))

lemma integrate {T : Tup d (Vec p n) → ZMod p} (hd : 0 < d) (hp : d < p)
    (hT : Multi T) (hsym : Symmetric T) (f : Vec p n → ℂ) :
    ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ d ∧
      mass f T = energy d (rotate f (fun x => eval x q)) := by
  obtain ⟨q, hq, hval⟩ := diagonal_poly hT
  let a := ((-1 : ZMod p)^d * (d.factorial : ZMod p))⁻¹
  refine ⟨C a * q, (totalDegree_mul _ _).trans ?_, mass_eq_energy hd f hT ?_⟩
  · rw [totalDegree_C, zero_add]
    exact hq
  · intro z x
    simp only [map_mul, eval_C, hval]
    simp only [diffFin_smul, polyPolar_diag_diffFin T hT hT.zero_slot hsym]
    have hu := fact_unit hp
    dsimp only [a]
    rw [mul_left_comm, ← mul_assoc _ _ (T z), ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hu), one_mul]

end BGFixed

end
