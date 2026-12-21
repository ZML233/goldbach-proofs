import Conjectures.Erdos.Oai14Beal.CalibrationPart03

/-
SPDX-License-Identifier: Apache-2.0
Unique independent digits for every order of a local prime ideal.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
lemma clip_mono {x y : 𝓞 K} (h : R.clip i b x = R.clip i b y) (hm : m ≤ b) :
    R.clip i m x = R.clip i m y := by
  rw [← sub_eq_zero,← map_sub,R.clip_zero] at h ⊢
  exact Ideal.pow_le_pow_right (Nat.succ_le_succ hm) h

lemma clip_high (x : 𝓞 K) (hm : b < m) : R.clip i b (R.δ^m*x) = 0 :=
  R.clip_zero.mpr (Ideal.pow_le_pow_right hm (Ideal.mul_mem_right x _ (R.delta_pow_mem i m)))

def composeD (n : ℕ) (a : ℕ → R.k i) := ∑ j ∈ range n, R.δ^j * R.rep i (a j)

lemma compose_clip (a : ℕ → R.k i) (hm : b < m) :
    R.clip i b (composeD R i m a) =
      R.clip i b (composeD R i b a) + R.insertLast i b (a b) := by
  induction m,hm using Nat.le_induction with
  | base =>
    rw [composeD,sum_range_succ,map_add,← R.insertLast_red,R.red_rep]
    rfl
  | succ m hm ih =>
    rw [composeD,sum_range_succ,map_add,clip_high R i _ hm,add_zero]
    exact ih

lemma compose_inj {a a' : ℕ → R.k i}
    (he : R.clip i b (composeD R i (b+1) a) = R.clip i b (composeD R i (b+1) a')) :
    ∀ j, j ≤ b → a j = a' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hc := clip_mono R i he hj
    have hk : composeD R i j a = composeD R i j a' := by
      refine sum_congr rfl fun k hk => ?_
      rw [ih k (mem_range.mp hk) ((mem_range.mp hk).le.trans hj)]
    rw [compose_clip R i a (by omega),compose_clip R i a' (by omega),hk] at hc
    exact R.insertLast_inj i j (add_left_cancel hc)

lemma digit_surj (b : ℕ) (x : 𝓞 K) : ∃ a : ℕ → R.k i,
    R.clip i b (composeD R i (b+1) a) = R.clip i b x := by
  let extend (a : Fin (b+1) → R.k i) (j : ℕ) := if h : j < b+1 then a ⟨j,h⟩ else 0
  let f (a : Fin (b+1) → R.k i) := R.clip i b (composeD R i (b+1) (extend a))
  have hi : Function.Injective f := by
    intro a a' h
    funext j
    have hk := compose_inj R i (a:=extend a) (a':=extend a') (b:=b) h j (by omega)
    simpa only [extend,dite_eq_left j.isLt,Fin.eta] using hk
  have hh : Nat.card (Fin (b+1) → R.k i) = Nat.card (R.Prefix i b) := by
    rw [Nat.card_fun,Nat.card_fin, Nat.card_eq_fintype_card (α:=R.k i)]
    change Fintype.card (Res (R.v i)) ^ (b+1) =
      Nat.card (𝓞 K ⧸ R.prime i ^ (b+1))
    rw [Res.card,← Ideal.absNorm_eq_natCard,map_pow]
  let := Fintype.ofFinite (R.Prefix i b)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hh
  obtain ⟨a,ha⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hh⟩).2 (R.clip i b x)
  exact ⟨extend a,ha⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Compatible digits and the initial segment immediately before a given digit.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
def digit (x : 𝓞 K) (j : ℕ) := (digit_surj R i j x).choose j

lemma digit_of_clip {a : ℕ → R.k i} {x : 𝓞 K}
    (hx : R.clip i b (composeD R i (b+1) a) = R.clip i b x)
    (hj : m ≤ b) : a m = digit R i x m := by
  have hs := clip_mono R i hx hj
  have hr : R.clip i m (composeD R i (m+1) a) = R.clip i m x := by
    rw [← hs,compose_clip R i a (Nat.lt_succ_self m),compose_clip R i a (Nat.lt_succ_of_le hj)]
  exact compose_inj R i (hr.trans (digit_surj R i m x).choose_spec.symm) m le_rfl

lemma digit_expansion (x : 𝓞 K) (b : ℕ) :
    R.clip i b (composeD R i (b+1) (digit R i x)) = R.clip i b x := by
  obtain ⟨a,ha⟩ := digit_surj R i b x
  refine Eq.trans (congrArg _ ?_) ha
  refine sum_congr rfl fun j hj => ?_
  rw [digit_of_clip R i ha (Nat.le_of_lt_succ (mem_range.mp hj))]

lemma digit_congr {x y : 𝓞 K} (hx : R.clip i b x = R.clip i b y) (hj : m ≤ b) :
    digit R i x m = digit R i y m :=
  digit_of_clip R i ((digit_expansion R i x b).trans hx) hj

lemma digit_last (x : 𝓞 K) (b : ℕ) :
    R.clip i b x = R.clip i b (composeD R i b (digit R i x)) +
      R.insertLast i b (digit R i x b) :=
  (digit_expansion R i x b).symm.trans (compose_clip R i _ (Nat.lt_succ_self _))

lemma digit_rebuild (x : 𝓞 K) (hb : b < m) :
    R.clip i b x = ∑ j : Fin m, R.clip i b (R.δ^j.val * R.rep i (digit R i x j)) := by
  rw [digit_last R i x b,← compose_clip R i _ hb,composeD,map_sum]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

lemma prefix_equal {x y : 𝓞 K}
    (h : ∀ j, j ≤ b → digit R i x j = digit R i y j) : R.clip i b x = R.clip i b y := by
  refine (digit_expansion R i x b).symm.trans (Eq.trans (congrArg _ ?_)
    (digit_expansion R i y b))
  refine sum_congr rfl fun j hj => ?_
  rw [h j (Nat.le_of_lt_succ (mem_range.mp hj))]

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Local digits and wraparound for multiplication modulo T^q minus the uniformizer. The twist calculation adapts Width/Algebra.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open Width ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable (R : Low K D) (i : R.ι) {m b q : ℕ}
variable [NeZero q]
def idx (q : ℕ) [NeZero q] (j : ℕ) : Fin q := ⟨j % q,Nat.mod_lt _ (NeZero.pos _)⟩

def block (q : ℕ) : Stage K q := ⟨R.δ,1⟩

def splice (x : Fin q → 𝓞 K) (j : ℕ) := digit R i (x (idx q j)) (j/q)

def prefixD (x : Fin q → 𝓞 K) (j : ℕ) := R.clip i (j/q) (x (idx q j))

def mon (x : Fin q → 𝓞 K) (j : ℕ) :=
  R.δ^(j/q) * R.rep i (splice R i x j)

lemma twist_index (q : ℕ) [NeZero q] (r a b : ℕ) :
    ∃ c : ℕ, (a+b)/q = a/q+b/q+c ∧
      twist (block R q) (idx q r) (idx q a) (idx q b) =
        if (a+b) % q = r % q then R.δ^c else 0 := by
  have hp := NeZero.pos q
  refine ⟨_, Nat.add_div hp, ?_⟩
  have hr := Nat.mod_lt r hp
  simp only [twist, idx, block, Nat.add_mod_eq_sub]
  by_cases hc : a % q + b % q < q
  · simp [hc, not_le.mpr hc, show a % q + b % q ≠ r % q + q by omega]
  · have he : a % q + b % q - q = r % q ↔ a % q + b % q = r % q + q := by omega
    simp [hc, le_of_not_gt hc, he, show a % q + b % q ≠ r % q by omega]
    split <;> simp_all

def part (q : ℕ) [NeZero q] (k a b : ℕ) (x y : R.k i) :=
  R.clip i (k/q) (twist (block R q) (idx q k) (idx q a) (idx q b) *
    ((R.δ^(a/q)*R.rep i x)*(R.δ^(b/q)*R.rep i y)))

lemma part_high {k a b : ℕ} (h : k < a+b) (x y : R.k i) : part R i q k a b x y = 0 := by
  obtain ⟨c,hc,ht⟩ := twist_index R q k a b
  rw [part,ht]
  split
  · rename_i he
    have hs : k/q < (a+b)/q := by
      apply lt_of_not_ge
      intro hf
      have e := Nat.mul_le_mul_left q hf
      apply h.not_ge
      simpa only [Nat.mod_add_div] using Nat.add_le_add he.le e
    rw [Low.clip_zero]
    apply Ideal.pow_le_pow_right hs
    rw [hc,pow_add,pow_add,mul_comm _ (_ ^ c)]
    exact Ideal.mul_mem_mul (R.delta_pow_mem ..) (Ideal.mul_mem_mul
      (Ideal.mul_mem_right _ _ (R.delta_pow_mem ..)) (Ideal.mul_mem_right _ _ (R.delta_pow_mem ..)))
  · rw [zero_mul,map_zero]

lemma part_equal {k a b : ℕ} (h : a+b=k) (x y : R.k i) :
    part R i q k a b x y = R.insertLast i (k/q) (x*y) := by
  obtain ⟨c,hc,ht⟩ := twist_index R q k a b
  rw [part,ht,ite_eq_left (by rw [h])]
  conv_rhs =>
    rw [← R.red_rep i x,← R.red_rep i y,← map_mul,Low.insertLast_red]
  rw [h] at hc
  congr 1
  rw [hc,pow_add,pow_add]
  ac_rfl

end OrderTriple.Tree
end
