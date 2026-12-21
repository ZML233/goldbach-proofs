import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Support
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/InitialSteps.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

namespace Sixteen
open WordBall LowDegree Law Law.Prob Finset

def Mix {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W k : ℕ) : Prop :=
  ∃ p : Prob V, p.Supported S W ∧ ∀ x y : Tuple V k,
    1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W k : ℕ}

theorem half_test (p : Prob V) (hn : k ≤ Fintype.card V)
    (hp : ∀ x y : Tuple V k,
      1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y)
    (x : Tuple V k) (f : Tuple V k → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x)) / 2| ≤
      1/2 := by
  let M : ℝ := Fintype.card (Tuple V k)
  let c := 1 / (2*M)
  have hM : 0 < M := by
    unfold M
    rw [label_card]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
  have hc : (∑ _y : Tuple V k, c) = 1/2 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    change M * (1 / (2*M)) = 1/2
    field_simp
  have htot : ∑ y, p.imageMass x y = 1 := by
    have h := p.E_image x (fun _ => 1)
    simp only [E_const, mul_one] at h
    exact h.symm
  have hu : (unif V).E (fun g => f (onTuple k g x)) / 2 = ∑ y, c * f y := by
    rw [E_unif, sum_div]
    refine sum_congr rfl fun y _ => ?_
    change M⁻¹ * f y / 2 = (1 / (2*M)) * f y
    ring
  rw [E_image, hu, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, (p.imageMass x y - c) := by
      refine sum_le_sum fun y _ => ?_
      have hnn : 0 ≤ p.imageMass x y - c := sub_nonneg.mpr (hp x y)
      rw [← sub_mul, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (hf y)
    _ = _ := by rw [sum_sub_distrib, htot, hc]; norm_num

theorem two_steps (p : Prob V) (hn : k ≤ Fintype.card V)
    (hp : ∀ x y : Tuple V k, 1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y) :
    (p.thenP p).Err k (1/2) := by
  have he : p.Err k 1 := by
    intro x f hf
    have hr := abs_le.mp (half_test p hn hp x f hf)
    have hu := abs_le.mp ((unif V).abs_E_le (fun g => f (onTuple k g x)) (fun _ => hf _))
    exact abs_le.mpr ⟨by linarith only [hr.1,hu.2], by linarith only [hr.2,hu.1]⟩
  intro x f hf
  let c := (∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y) / 2
  let F (y : Tuple V k) := p.E (fun g => f (onTuple k g y))
  have hF (y) : |F y - c| ≤ 1/2 := by
    have h := half_test p hn hp y f hf
    rw [E_unif] at h
    exact h
  have hh := he.scaled (by norm_num : (0 : ℝ) ≤ 1/2) x (fun y => F y - c) hF
  rw [E_sub, E_sub, E_const, E_const, sub_sub_sub_cancel_right, one_mul] at hh
  rw [← unif_thenP p, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact hh

theorem bootstrap_mix (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hk : 6 ≤ k)
    (hn : k ≤ Fintype.card V) (h : Mix S W k) : Ready S (100*k*W) k := by
  have _ := hL
  obtain ⟨p,hp,hentry⟩ := h
  obtain ⟨σ,herr,hσ,hinv⟩ := Law.Prob.amplify hs (two_steps p hn hentry)
    (by norm_num) (hp.thenP hp) (25*k) (by omega)
  rw [show 2*(25*k)*(W+W) = 100*k*W by ring] at hσ
  refine ⟨σ,hσ,hinv,(accurate_iff σ k).mpr ?_⟩
  intro x f hf
  calc
    _ ≤ (1/2 : ℝ)^(25*k) := herr x f hf
    _ ≤ Real.exp (-1/2)^(25*k) :=
      pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp (-1/2))) _
    _ ≤ Real.exp (-10 * k) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ 2 * Real.exp (-10 * k) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)

end Sixteen

end BabaiDiameter

namespace BabaiDiameter

section

namespace Sixteen
open WordBall Finset
universe u

def SmallSupportBound (n₀ M : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V)),
    (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → n₀ ≤ Fintype.card V →
    ∀ W : ℕ, 1 ≤ W → ∀ a ∈ ball S W, a ≠ 1 →
      100 * (univ.filter (fun v => a v ≠ v)).card ≤ 51 * Fintype.card V →
      ∀ g ∈ alternatingGroup V, g ∈ ball S (W*(Fintype.card V)^M)

variable {n₀ M : ℕ} {H : ℝ}

end Sixteen

end

section

namespace Sixteen
open WordBall Law LowDegree
universe u

def OneMorePoint (n₀ M : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V)),
    (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ Fintype.card V → n₀ ≤ Fintype.card V →
    ∀ W k : ℕ, 1 ≤ W → 6 ≤ k → (k:ℝ) ≤ Real.log (Fintype.card V)^3 →
      (k:ℝ) + M*Real.log (Fintype.card V) ≤ exponent S W →
      Mix S W k → NoSmall S (2*W) →
      Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ (k+1)

variable {n₀ M : ℕ} {H : ℝ}
    {V : Type u} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {R : ℕ}

end Sixteen

end

end BabaiDiameter

namespace BabaiDiameter

namespace Sixteen
open WordBall LowDegree Law Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {k : ℕ}

theorem short_path (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V k) (g : Equiv.Perm V)
    (hg : g ∈ Subgroup.closure (S : Set (Equiv.Perm V))) :
    ∃ b ∈ ball S (Fintype.card (Tuple V k)), onTuple k b x = onTuple k g x := by
  let N := Fintype.card (Tuple V k)
  let C (r : ℕ) := (ball S r).image fun b => onTuple k b x
  have hx (r : ℕ) : x ∈ C r := mem_image.mpr ⟨1,one_mem S r,onTuple_one k x⟩
  have hfix : ∃ r < N, C (r+1) ⊆ C r := by
    by_contra! h
    have hcard (r : ℕ) (hr : r ≤ N) : r < (C r).card := by
      induction r with
      | zero => exact card_pos.mpr ⟨x,hx 0⟩
      | succ r ih =>
        have hlt : (C r).card < (C (r+1)).card :=
          card_lt_card ⟨image_mono _ (ball_mono (Nat.le_succ _)),h r hr⟩
        exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hr)) hlt
    exact (hcard N le_rfl).not_ge (card_le_univ _)
  obtain ⟨r,hr,hstable⟩ := hfix
  have hstep (a : Equiv.Perm V) (ha : a ∈ S) (z : Tuple V k) (hz : z ∈ C r) :
      onTuple k a z ∈ C r := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have ha' : a ∈ ball S 1 := mem_ball.mpr ⟨[a],by simp [ha]⟩
    apply hstable
    refine mem_image.mpr ⟨a*b,?_,onTuple_mul _ _ _ _⟩
    rw [Nat.add_comm]
    exact WordBall.mul_mem ha' hb
  have hreach : ∀ z, z ∈ C r ↔ onTuple k g z ∈ C r := by
    refine Subgroup.closure_induction
      (p := fun a _ => ∀ z, z ∈ C r ↔ onTuple k a z ∈ C r) ?_ ?_ ?_ ?_ hg
    · intro a ha z
      refine ⟨hstep a ha z,fun hz => ?_⟩
      simpa only [← onTuple_mul, inv_mul_cancel, onTuple_one] using hstep a⁻¹ (hs a ha) _ hz
    · intro z
      rw [onTuple_one]
    · intro a b _ _ h₁ h₂ z
      rw [onTuple_mul]
      exact (h₂ z).trans (h₁ _)
    · intro a _ h₁ z
      simpa only [← onTuple_mul,mul_inv_cancel,onTuple_one] using (h₁ (onTuple k a⁻¹ z)).symm
  obtain ⟨b,hb,he⟩ := mem_image.mp ((hreach x).mp (hx r))
  exact ⟨b,ball_mono hr.le hb,he⟩

theorem nine_reach (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 9 ≤ Fintype.card V) (h : Nine S)
    (hk : k ≤ 9) (x y : Tuple V k) :
    ∃ b ∈ ball S (Fintype.card (Tuple V k)), onTuple k b x = y := by
  obtain ⟨z⟩ : Nonempty (Tuple V 9) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hn)
  let i : Fin k ↪ Fin 9 := Fin.castLEEmb hk
  obtain ⟨a,ha⟩ := ExtendTuples.extend (i.trans z) x
  obtain ⟨b,hb⟩ := ExtendTuples.extend (i.trans z) y
  obtain ⟨g,hg,he⟩ := h (onTuple 9 a z) (onTuple 9 b z)
  obtain ⟨c,hc,he'⟩ := short_path hs x g hg
  refine ⟨c,hc,he'.trans (Function.Embedding.ext fun j => ?_)⟩
  change g (x j) = y j
  rw [← ha j,← hb j]
  exact he (i j)

theorem pair_law (R : ℕ) [Nonempty (Tuple V k)]
    (ht : ∀ x y : Tuple V k, ∃ b ∈ ball S R, onTuple k b x = y) :
    ∃ q : Prob V, q.Supported S R ∧ ∀ x y : Tuple V k,
      1 / (Fintype.card (Tuple V k) : ℝ)^2 ≤ q.imageMass x y := by
  choose f hmem hact using ht
  let B := (univ : Finset (Tuple V k × Tuple V k)).image fun z => f z.1 z.2
  have hf (x y : Tuple V k) : f x y ∈ B := mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩
  have hc : 0 < B.card := by
    obtain ⟨x⟩ : Nonempty (Tuple V k) := inferInstance
    exact card_pos.mpr ⟨_,hf x x⟩
  have hu : B.card ≤ Fintype.card (Tuple V k)^2 := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,pow_two]
  let q : Prob V :=
    { w := fun g => if g ∈ B then (B.card : ℝ)⁻¹ else 0
      nonneg := fun g => by split <;> positivity
      total := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
          mul_inv_cancel₀ (by positivity)] }
  refine ⟨q,?_,?_⟩
  · intro g hg
    have hg' : g ∈ B := by by_contra h; simp [q,h] at hg
    obtain ⟨z,_,rfl⟩ := mem_image.mp hg'
    exact hmem _ _
  · intro x y
    unfold Prob.imageMass
    refine le_trans ?_ (single_le_sum (f := fun g => if onTuple k g x = y then q.w g else 0)
      (fun g _ => ite_nonneg (q.nonneg g) le_rfl) (mem_univ (f x y)))
    rw [ite_eq_left (hact x y)]
    change _ ≤ if f x y ∈ B then (B.card : ℝ)⁻¹ else 0
    rw [ite_eq_left (hf x y),← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu)

lemma row_sum (p : Prob V) (x : Tuple V k) :
    ∑ y, p.imageMass x y = 1 := by
  simpa only [Prob.E_const,mul_one] using (p.E_image x (fun _ => 1)).symm

lemma row_product (p q : Prob V) (x y : Tuple V k) :
    (p.thenP q.reverse).imageMass x y = ∑ z, p.imageMass x z * q.imageMass y z := by
  have h (z : Tuple V k) :
      q.reverse.E (fun g => if onTuple k g z = y then (1 : ℝ) else 0) = q.imageMass y z :=
    (Ten.image_indicator q.reverse z y).symm.trans (Ten.reverse_image q z y)
  rw [Ten.image_indicator,Prob.E_thenP]
  simp only [onTuple_mul,h]
  exact p.E_image x (q.imageMass y)

theorem increase {X : Type*} [Fintype X] [Nonempty X]
    (p q : X → ℝ) (hp : ∑ z, p z = 1) (hq : ∑ z, q z = 1)
    (j : ℕ) (hj : j ≤ Fintype.card X)
    (hp' : ∀ z, (j : ℝ)/(2*(Fintype.card X : ℝ)^2) ≤ p z)
    (hq' : ∀ z, 1/(Fintype.card X : ℝ)^2 ≤ q z) :
    ((j : ℝ)+1)/(2*(Fintype.card X : ℝ)^2) ≤ ∑ z, p z * q z := by
  let N := (Fintype.card X : ℝ)
  let a := (j : ℝ)/(2*N^2)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (j : ℝ) ≤ N := Nat.cast_le.mpr hj
  have hhalf : 1/2 ≤ 1 - N*a := by
    unfold a
    field_simp
    linarith only [hle]
  calc
    _ = (1/2)*(1/N^2) + a := by unfold a N; ring
    _ ≤ (1 - N*a)*(1/N^2) + a := add_le_add (mul_le_mul_of_nonneg_right hhalf (by positivity)) le_rfl
    _ = ∑ z, ((p z - a)*(1/N^2) + a*q z) := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,hp,hq,
        sum_const,card_univ,nsmul_eq_mul,mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun z _ => ?_
      have h := mul_le_mul_of_nonneg_left (hq' z) (sub_nonneg.mpr (hp' z))
      exact (add_le_add h (le_refl (a*q z))).trans_eq (by unfold a N; ring)

theorem repeat_law [Nonempty (Tuple V k)] (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    {R : ℕ} (q : Prob V) (hsupp : q.Supported S R)
    (hq : ∀ x y : Tuple V k, 1 / (Fintype.card (Tuple V k) : ℝ)^2 ≤ q.imageMass x y)
    (j : ℕ) (hj : j ≤ Fintype.card (Tuple V k)) :
    ∃ p : Prob V, p.Supported S (j*R) ∧ ∀ x y : Tuple V k,
      (j : ℝ) / (2 * (Fintype.card (Tuple V k) : ℝ)^2) ≤ p.imageMass x y := by
  induction j with
  | zero =>
    refine ⟨StepBridge.ident V,?_,?_⟩
    · intro g hg
      have h : g = 1 := by by_contra h; simp [StepBridge.ident,h] at hg
      rw [h]
      exact one_mem _ _
    · intro x y
      rw [Nat.cast_zero,zero_div]
      exact Ten.image_nonneg _ x y
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    obtain ⟨p,hp,hp'⟩ := ih hj'
    rw [Nat.succ_mul]
    refine ⟨p.thenP q.reverse,hp.thenP (hsupp.reverse hs),fun x y => ?_⟩
    rw [row_product,Nat.cast_succ]
    exact increase _ _ (row_sum p x) (row_sum q y) j hj' (hp' x) (hq y)

theorem six_mix (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 9 ≤ Fintype.card V) :
    Nine S → ∃ p : Prob V, p.Supported S ((Fintype.card V)^30) ∧ ∀ x y : Tuple V 6,
      1 / (2 * (Fintype.card (Tuple V 6) : ℝ)) ≤ p.imageMass x y := by
  intro h
  let N := Fintype.card (Tuple V 6)
  let : Nonempty (Tuple V 6) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  have hN : N ≤ (Fintype.card V)^6 := by
    have hu := Fintype.card_le_of_injective (fun x : Tuple V 6 => (x : Fin 6 → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rwa [Fintype.card_fun,Fintype.card_fin] at hu
  obtain ⟨q,hq,hq'⟩ := pair_law N (nine_reach hs hn h (by decide : 6 ≤ 9))
  obtain ⟨p,hp,hp'⟩ := repeat_law hs q hq hq' N le_rfl
  have hr : N*N ≤ (Fintype.card V)^30 := by
    refine (Nat.mul_le_mul hN hN).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨p,fun g hg => ball_mono hr (hp g hg),fun x y => ?_⟩
  refine le_of_eq_of_le ?_ (hp' x y)
  have hn' : 0 < (Fintype.card (Tuple V 6) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold N
  field_simp

end Sixteen

end BabaiDiameter

namespace BabaiDiameter

section

namespace Three
open Finset Equiv
variable {V : Type*} [Fintype V] [DecidableEq V]

def comm (a b : Perm V) := a*b*a⁻¹*b⁻¹

def near (a : Perm V) (x : V) : Finset V := {a x, a⁻¹ x}

def iso (a b : Perm V) : Finset V :=
  (a.support ∩ b.support).filter fun x =>
    Disjoint (near a x) b.support ∧ Disjoint (near b x) a.support

def hits (a : Perm V) (N : Finset V) := a.support.filter fun x => x ∈ N ∧ a x ∈ N

end Three

end

section

namespace Three
open Finset Equiv
variable {V : Type*} {a b : Perm V} {x : V}

lemma ainv (a : Perm V) (x : V) : a (a⁻¹ x) = x := a.apply_symm_apply x

lemma inva (a : Perm V) (x : V) : a⁻¹ (a x) = x := a.symm_apply_apply x

variable [Fintype V] [DecidableEq V]

lemma inv_fix (h : x ∉ a.support) : a⁻¹ x = x := by
  apply a.injective
  rw [ainv,Perm.notMem_support.mp h]

lemma inv_mem (h : x ∈ a.support) : a⁻¹ x ∈ a.support := by
  rw [← Perm.apply_mem_support (f:=a),ainv]
  exact h

theorem support_cover (a b : Perm V) :
    let I := a.support ∩ b.support
    (comm a b).support ⊆ I ∪ I.image a ∪ I.image b := by
  intro I x hx
  have hm := Perm.mem_support.mp hx
  change a (b (a⁻¹ (b⁻¹ x))) ≠ x at hm
  by_cases ha : x ∈ a.support
  · by_cases hb : x ∈ b.support
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_inter.mpr ⟨ha,hb⟩))))
    · have h' : a⁻¹ x ∈ b.support := by
        by_contra hn
        exact hm (by rw [inv_fix hb,Perm.notMem_support.mp hn,ainv])
      exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_image.mpr ⟨_,mem_inter.mpr ⟨inv_mem ha,h'⟩,ainv _ _⟩))))
  · have h' : b⁻¹ x ∈ a.support := by
      by_contra hn
      exact hm (by rw [inv_fix hn,ainv,Perm.notMem_support.mp ha])
    have hb : x ∈ b.support := by
      by_contra hn
      rw [inv_fix hn] at h'
      exact ha h'
    exact mem_union.mpr (.inr
      (mem_image.mpr ⟨_,mem_inter.mpr ⟨h',inv_mem hb⟩,ainv _ _⟩))

lemma hits_le (a b : Perm V) :
    let I := a.support ∩ b.support
    (hits a b.support).card ≤ (I ∩ I.image a).card := by
  intro I
  rw [← card_image_of_injective (hits a b.support) a.injective]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,hb,hb'⟩ := mem_filter.mp hx
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨Perm.apply_mem_support.mpr ha,hb'⟩,
    mem_image.mpr ⟨x,mem_inter.mpr ⟨ha,hb⟩,rfl⟩⟩

lemma cover_bound (a b : Perm V) :
    let I := a.support ∩ b.support
    (comm a b).support.card + (hits a b.support).card + (hits b a.support).card ≤
      3*I.card := by
  intro I
  have ha := hits_le a b
  have hb := hits_le b a
  dsimp only at ha hb
  rw [inter_comm b.support a.support] at hb
  have h₁ := card_union_add_card_inter I (I.image a)
  have h₂ := card_union_add_card_inter (I ∪ I.image a) (I.image b)
  rw [card_image_of_injective I a.injective] at h₁
  rw [card_image_of_injective I b.injective] at h₂
  have hb' : (hits b a.support).card ≤ ((I ∪ I.image a) ∩ I.image b).card :=
    hb.trans (card_le_card (inter_subset_inter (subset_union_left) (Subset.refl _)))
  have hs := card_le_card (support_cover a b)
  change (hits a b.support).card ≤ (I ∩ I.image a).card at ha
  change (comm a b).support.card ≤ (I ∪ I.image a ∪ I.image b).card at hs
  omega

lemma iso_conditions (h : x ∈ iso a b) :
    x ∈ a.support ∧ x ∈ b.support ∧ a x ∉ b.support ∧ a⁻¹ x ∉ b.support ∧
      b x ∉ a.support ∧ b⁻¹ x ∉ a.support := by
  obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_inter.mp hi
  exact ⟨ha,hb,disjoint_left.mp h₁ (by simp [near]),disjoint_left.mp h₁ (by simp [near]),
    disjoint_left.mp h₂ (by simp [near]),disjoint_left.mp h₂ (by simp [near])⟩

theorem isolated_cycle (h : x ∈ iso a b) :
    comm a b x = a x ∧ comm a b (a x) = b x ∧ comm a b (b x) = x := by
  obtain ⟨_,_,ha,ha',hb,hb'⟩ := iso_conditions h
  simp only [comm,Perm.mul_apply]
  refine ⟨?_,?_,?_⟩
  · rw [inv_fix hb',ainv]
  · rw [inv_fix ha,inva,Perm.notMem_support.mp hb]
  · rw [inva,Perm.notMem_support.mp ha',ainv]

def triples (a b : Perm V) :=
  iso a b ∪ (iso a b).image a ∪ (iso a b).image b

lemma triples_card (a b : Perm V) : (triples a b).card = 3*(iso a b).card := by
  have h₁ : Disjoint (iso a b) ((iso a b).image a) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    exact (iso_conditions hx).2.2.1 (iso_conditions hy).2.1
  have h₂ : Disjoint (iso a b ∪ (iso a b).image a) ((iso a b).image b) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    apply (iso_conditions hx).2.2.2.2.1
    rcases mem_union.mp hy with h | h
    · exact (iso_conditions h).1
    · obtain ⟨z,hz,he⟩ := mem_image.mp h
      rw [← he]
      exact Perm.apply_mem_support.mpr (iso_conditions hz).1
  rw [triples,card_union_of_disjoint h₂,card_union_of_disjoint h₁,
    card_image_of_injective _ a.injective,card_image_of_injective _ b.injective]
  omega

lemma triples_move (a b : Perm V) : triples a b ⊆ (comm a b).support := by
  intro y hy
  rw [Perm.mem_support]
  rcases mem_union.mp hy with h | h
  · rcases mem_union.mp h with h | h
    · rw [(isolated_cycle h).1]
      exact Perm.mem_support.mp (iso_conditions h).1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [(isolated_cycle hx).2.1]
      intro he
      apply (iso_conditions hx).2.2.1
      rw [← he]
      exact Perm.apply_mem_support.mpr (iso_conditions hx).2.1
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [(isolated_cycle hx).2.2]
    exact (Perm.mem_support.mp (iso_conditions hx).2.1).symm

lemma triples_fixed (a b : Perm V) :
    Disjoint ((comm a b)^3).support (triples a b) := by
  refine disjoint_right.mpr fun y hy => Perm.notMem_support.mpr ?_
  rw [pow_succ,pow_two,Perm.mul_apply,Perm.mul_apply]
  rcases mem_union.mp hy with h | h
  · rcases mem_union.mp h with h | h
    · obtain ⟨h₁,h₂,h₃⟩ := isolated_cycle h
      rw [h₁,h₂,h₃]
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂,h₃⟩ := isolated_cycle hx
      rw [h₂,h₃,h₁]
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂,h₃⟩ := isolated_cycle hx
    rw [h₃,h₁,h₂]

theorem cube_bound (a b : Perm V) :
    ((comm a b)^3).support.card + (hits a b.support).card + (hits b a.support).card +
      3*(iso a b).card ≤ 3*(a.support ∩ b.support).card := by
  have h := card_le_card (union_subset (Perm.support_pow_le (comm a b) 3) (triples_move a b))
  rw [card_union_of_disjoint (triples_fixed a b),triples_card] at h
  have hb := cover_bound a b
  dsimp only at hb
  omega

theorem single_cycle (a b : Perm V) (h : (a.support ∩ b.support).card = 1) :
    (comm a b).IsThreeCycle := by
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  have hi : x ∈ a.support ∩ b.support := by rw [hx]; simp
  obtain ⟨ha,hb⟩ := mem_inter.mp hi
  have only (y : V) (hya : y ∈ a.support) (hyb : y ∈ b.support) : y = x :=
    mem_singleton.mp (hx ▸ (show y ∈ a.support ∩ b.support from mem_inter.mpr ⟨hya,hyb⟩))
  have hix : x ∈ iso a b := by
    refine mem_filter.mpr ⟨hi,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
    · intro y hy h'
      rcases mem_insert.mp hy with rfl | hy'
      · exact Perm.mem_support.mp ha (only _ (Perm.apply_mem_support.mpr ha) h')
      · obtain rfl := mem_singleton.mp hy'
        have h₀ : x ∈ a⁻¹.support := by rwa [Perm.support_inv]
        exact Perm.mem_support.mp h₀ (only _ (inv_mem ha) h')
    · intro y hy h'
      rcases mem_insert.mp hy with rfl | hy'
      · exact Perm.mem_support.mp hb (only _ h' (Perm.apply_mem_support.mpr hb))
      · obtain rfl := mem_singleton.mp hy'
        have h₀ : x ∈ b⁻¹.support := by rwa [Perm.support_inv]
        exact Perm.mem_support.mp h₀ (only _ h' (inv_mem hb))
  apply card_support_eq_three_iff.mp
  have ht := card_le_card (triples_move a b)
  rw [triples_card] at ht
  have hp := card_pos.mpr (show (iso a b).Nonempty from ⟨x,hix⟩)
  have hc := cover_bound a b
  dsimp only at hc
  omega

end Three

end

section

namespace Three
open Finset Equiv
variable {V : Type*} {a b : Perm V} {x y : V}

lemma flip_cube (hne : x ≠ y) (h : a x = y) (h' : a y = x) : a^3 ≠ 1 := by
  intro he
  have hh := congrArg (fun c : Perm V => c x) he
  change (a^3) x = x at hh
  rw [pow_succ,pow_two,Perm.mul_apply,Perm.mul_apply,h,h',h] at hh
  exact hne hh.symm

lemma inv_image {p : Perm V} {u v : V} (hp : p u = v) : p⁻¹ v = u := by
  rw [← hp]
  exact p.symm_apply_apply u

lemma conj_image {p : Perm V} {u v : V} (hx : p u = x)
    (ha : a u = v) (hy : p v = y) : (p*a*p⁻¹) x = y := by
  change p (a (p⁻¹ x)) = y
  rw [inv_image hx,ha,hy]

lemma comm_image {p q r : V}
    (hb : b p = x) (ha : a q = p) (hb' : b q = r) (ha' : a r = y) :
    comm a b x = y := by
  change a (b (a⁻¹ (b⁻¹ x))) = y
  rw [inv_image hb,inv_image ha,hb',ha']

variable [DecidableEq V]

lemma four_le (u v s t : V) : ({u,v,s,t} : Finset V).card ≤ 4 := by
  have h₁ := card_insert_le u ({v,s,t} : Finset V)
  have h₂ := card_insert_le v ({s,t} : Finset V)
  have h₃ := card_insert_le s ({t} : Finset V)
  rw [card_singleton] at h₃
  omega

lemma pin_long {p u : V} (hap : a p = x) (hax : a x = y)
    (hau : a u = u) (hxp : x ≠ p) (hyp : y ≠ p) (hxy : x ≠ y)
    (hxu : x ≠ u) (hyu : y ≠ u) :
    ∃ (A : Finset V) (g : Perm V), A.card ≤ 4 ∧
      ∀ h : Perm V, (∀ z ∈ A, h z = g z) → (comm a (h*a*h⁻¹))^3 ≠ 1 := by
  refine ⟨{p,x,y,u},swap p u,four_le _ _ _ _,?_⟩
  intro h hh
  have hp : h p = u := (hh p (by simp)).trans (swap_apply_left _ _)
  have hu : h u = p := (hh u (by simp)).trans (swap_apply_right _ _)
  have hx : h x = x := (hh x (by simp)).trans (swap_apply_of_ne_of_ne hxp hxu)
  have hy : h y = y := (hh y (by simp)).trans (swap_apply_of_ne_of_ne hyp hyu)
  have hbu := conj_image hp hap hx
  have hbx := conj_image hx hax hy
  have hbp := conj_image hu hau hu
  exact flip_cube hxy (comm_image hbu hau hbu hax) (comm_image hbx hap hbp hap)

lemma pin_pairs {u v p q : V} (hau : a u = x) (hax : a x = u)
    (hay : a y = v) (hap : a p = p) (haq : a q = q)
    (hux : u ≠ x) (huy : u ≠ y) (huv : u ≠ v) (hxy : x ≠ y)
    (hxv : x ≠ v) (hyv : y ≠ v) (hpu : p ≠ u) (hpx : p ≠ x) (hpy : p ≠ y)
    (hqu : q ≠ u) (hqx : q ≠ x) (hqy : q ≠ y) (hqp : q ≠ p) :
    ∃ (A : Finset V) (g : Perm V), A.card ≤ 4 ∧
      ∀ h : Perm V, (∀ z ∈ A, h z = g z) → (comm a (h*a*h⁻¹))^3 ≠ 1 := by
  let g : Perm V := swap q v * swap p u * swap u x * swap x y
  refine ⟨{u,x,p,q},g,four_le _ _ _ _,?_⟩
  intro h hh
  have hu : h u = x := by
    rw [hh u (by simp)]
    simp only [g,Perm.mul_apply,swap_apply_of_ne_of_ne hux huy,swap_apply_left,
      swap_apply_of_ne_of_ne hpx.symm hux.symm,swap_apply_of_ne_of_ne hqx.symm hxv]
  have hx : h x = y := by
    rw [hh x (by simp)]
    simp only [g,Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne huy.symm hxy.symm,
      swap_apply_of_ne_of_ne hpy.symm huy.symm,swap_apply_of_ne_of_ne hqy.symm hyv]
  have hp : h p = u := by
    rw [hh p (by simp)]
    simp only [g,Perm.mul_apply,swap_apply_of_ne_of_ne hpx hpy,swap_apply_of_ne_of_ne hpu hpx,
      swap_apply_left,swap_apply_of_ne_of_ne hqu.symm huv]
  have hq : h q = v := by
    rw [hh q (by simp)]
    simp only [g,Perm.mul_apply,swap_apply_of_ne_of_ne hqx hqy,swap_apply_of_ne_of_ne hqu hqx,
      swap_apply_of_ne_of_ne hqp hqu,swap_apply_left]
  have hbu := conj_image hp hap hp
  have hbv := conj_image hq haq hq
  have hbx := conj_image hu hau hx
  have hby := conj_image hx hax hu
  exact flip_cube huv (comm_image hbu hax hbx hay) (comm_image hbv hay hby hax)

lemma outside_ne [Fintype V] {u x : V} (hu : u ∉ a.support)
    (hx : x ∈ a.support) : u ≠ x := by
  intro he
  exact hu (he.symm ▸ hx)

theorem pin_nontrivial [Fintype V] (a : Perm V) (hm : 4 < a.support.card)
    (hn : 100*a.support.card ≤ 51*Fintype.card V) :
    ∃ (A : Finset V) (g : Perm V), A.card ≤ 4 ∧
      ∀ h : Perm V, (∀ x ∈ A, h x = g x) → (comm a (h*a*h⁻¹))^3 ≠ 1 := by
  have hc : 1 < (univ \ a.support).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hc
  have hp' := (mem_sdiff.mp hp).2
  have hq' := (mem_sdiff.mp hq).2
  have hap := Perm.notMem_support.mp hp'
  have haq := Perm.notMem_support.mp hq'
  by_cases hinv : ∀ z, a (a z) = z
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < a.support.card by omega)
    have hx := Perm.apply_mem_support.mpr hu
    have hex : 0 < (a.support \ {u,a u}).card := by
      rw [card_sdiff]
      have ht : (({u,a u} : Finset V) ∩ a.support).card ≤ ({u,a u} : Finset V).card :=
        card_le_card inter_subset_left
      have hz := card_insert_le u ({a u} : Finset V)
      rw [card_singleton] at hz
      omega
    obtain ⟨y,hy⟩ := card_pos.mp hex
    obtain ⟨hy',hd⟩ := mem_sdiff.mp hy
    have huy : u ≠ y := fun h => hd (by simp [h])
    have hxy : a u ≠ y := fun h => hd (by simp [h])
    have huv : u ≠ a y := by
      intro h
      exact hxy ((congrArg a h).trans (hinv y))
    exact pin_pairs (a:=a) (x:=a u) (v:=a y) rfl (hinv u) rfl hap haq
      (Perm.mem_support.mp hu).symm huy huv hxy
      (fun h => huy (a.injective h)) (Perm.mem_support.mp hy').symm
      (outside_ne hp' hu) (outside_ne hp' hx) (outside_ne hp' hy')
      (outside_ne hq' hu) (outside_ne hq' hx) (outside_ne hq' hy') hpq.symm
  · push Not at hinv
    obtain ⟨z,hz⟩ := hinv
    have hxz : a z ≠ z := fun e => hz (by rw [e,e])
    have hxy : a z ≠ a (a z) := fun e => hxz (a.injective e).symm
    have hx := Perm.mem_support.mpr hxy.symm
    exact pin_long (a:=a) (p:=z) (y:=a (a z)) rfl rfl hap hxz hz hxy (outside_ne hp' hx).symm
      (outside_ne hp' (Perm.apply_mem_support.mpr hx)).symm

end Three

end

section

namespace Three
open Finset Equiv WordBall
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mem_conj (a h : Perm V) (x : V) :
    x ∈ (h*a*h⁻¹).support ↔ h⁻¹ x ∈ a.support := by
  rw [Perm.mem_support,Perm.mem_support,Perm.mul_apply,Perm.mul_apply]
  have he : h (a (h⁻¹ x)) = x ↔ a (h⁻¹ x) = h⁻¹ x := by
    constructor
    · intro e
      exact h.injective (e.trans (h.apply_symm_apply x).symm)
    · intro e
      rw [e]
      exact h.apply_symm_apply x
  exact not_congr he

theorem hits_conj (a h : Perm V) :
    (hits (h*a*h⁻¹) a.support).card =
      (a.support.filter (fun x => h x ∈ a.support ∧ h (a x) ∈ a.support)).card := by
  let U := a.support.filter (fun x => h x ∈ a.support ∧ h (a x) ∈ a.support)
  have he : hits (h*a*h⁻¹) a.support = U.image h := by
    ext x
    obtain ⟨z,rfl⟩ := h.surjective x
    rw [h.injective.mem_finset_image]
    have hh : h⁻¹ (h z) = z := h.symm_apply_apply z
    unfold hits U
    rw [mem_filter,mem_filter,mem_conj,Perm.mul_apply,Perm.mul_apply,hh]
  rw [he,card_image_of_injective _ h.injective]

theorem iso_of (a h : Perm V) (x z : V)
    (hx : x ∈ a.support) (hz : z ∈ a.support) (he : h⁻¹ x = z)
    (h₁ : ∀ y ∈ near a x, h⁻¹ y ∉ a.support)
    (h₂ : ∀ y ∈ near a z, h y ∉ a.support) : x ∈ iso a (h*a*h⁻¹) := by
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨hx,(mem_conj a h x).mpr (he.symm ▸ hz)⟩,
    disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · intro y hy hy'
    exact h₁ y hy ((mem_conj a h y).mp hy')
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · rw [Perm.mul_apply,Perm.mul_apply,he]
      exact h₂ (a z) (by simp [near])
    · obtain rfl := mem_singleton.mp hy'
      rw [mul_inv_rev,mul_inv_rev,inv_inv,Perm.mul_apply,Perm.mul_apply,he]
      exact h₂ (a⁻¹ z) (by simp [near])

theorem word_cost {S : Finset (Perm V)} {W R : ℕ} {a h : Perm V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W) (hh : h ∈ ball S R) :
    comm a (h*a*h⁻¹) ∈ ball S (12*(W+R)) ∧ (comm a (h*a*h⁻¹))^3 ∈ ball S (12*(W+R)) := by
  have hb := WordBall.mul_mem (WordBall.mul_mem hh ha) (WordBall.inv_mem hs hh)
  have hc : comm a (h*a*h⁻¹) ∈ ball S (4*(W+R)) := by
    have hw := WordBall.mul_mem (WordBall.mul_mem (WordBall.mul_mem ha hb)
      (WordBall.inv_mem hs ha)) (WordBall.inv_mem hs hb)
    exact ball_mono (by omega : W+(R+W+R)+W+(R+W+R) ≤ 4*(W+R)) hw
  refine ⟨ball_mono (by omega : 4*(W+R) ≤ 12*(W+R)) hc,?_⟩
  rw [pow_succ,pow_two]
  exact ball_mono (by omega : 4*(W+R)+4*(W+R)+4*(W+R) ≤ 12*(W+R))
    (WordBall.mul_mem (WordBall.mul_mem hc hc) hc)

end Three

end

section

namespace Three
open Finset Equiv Law WordBall LowDegree
noncomputable section
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def Good (p : Prob V) : Prop :=
  ∀ k ≤ 9, ∀ x y : Tuple V k, (99999/100000:ℝ) ≤ p.imageMass x y * Fintype.card (Tuple V k) ∧
    p.imageMass x y * Fintype.card (Tuple V k) ≤ (100001/100000:ℝ)

def turn (d : Bool) (h : Perm V) : Perm V := if d then h⁻¹ else h

def cell (d : Bool) (A : Finset V) (g : Perm V) :=
  univ.filter fun h : Perm V => ∀ x ∈ A, turn d h x = g x

@[simp] theorem mem_cell {d : Bool} {A : Finset V} {g h : Perm V} :
    h ∈ cell d A g ↔ ∀ x ∈ A, turn d h x = g x := by simp [cell]

def mass (p : Prob V) (U : Finset (Perm V)) := ∑ h ∈ U, p.w h

def prob (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop) :=
  ∑ h ∈ U, if Q h then p.w h else 0

variable {p : Prob V} {U : Finset (Perm V)} {Q : Perm V → Prop}
  {A : Finset V} {g : Perm V} {d : Bool}

theorem mass_nn (p : Prob V) (U : Finset (Perm V)) : 0 ≤ mass p U :=
  sum_nonneg fun h _ => p.nonneg h

theorem prob_nn (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop) : 0 ≤ prob p U Q := by
  refine sum_nonneg fun h _ => ?_
  split
  · exact p.nonneg h
  · exact le_rfl

theorem prob_le (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop) :
    prob p U Q ≤ mass p U := by
  refine sum_le_sum fun h _ => ?_
  split
  · exact le_rfl
  · exact p.nonneg h

theorem prob_all (p : Prob V) (h : ∀ t ∈ U, Q t) : prob p U Q = mass p U := by
  exact sum_congr rfl fun t ht => by simp only [h t ht,↓reduceIte]

theorem cell_flip (A : Finset V) (g : Perm V) :
    cell false A g = cell true (A.image g) g⁻¹ := by
  ext h
  simp only [mem_cell,turn,Bool.false_eq_true,↓reduceIte,mem_image]
  constructor
  · rintro hh _ ⟨x,hx,rfl⟩
    have hg : g⁻¹ (g x) = x := g.symm_apply_apply x
    rw [hg,← hh x hx]
    exact h.symm_apply_apply x
  · intro hh x hx
    have he := hh (g x) ⟨x,hx,rfl⟩
    rw [show g⁻¹ (g x) = x from g.symm_apply_apply x] at he
    exact (congrArg h he).symm.trans (h.apply_symm_apply _)

theorem cell_bounds (hp : Good p) (hk : A.card ≤ 9) (d : Bool) (g : Perm V) :
    (99999/100000:ℝ) ≤ mass p (cell d A g) * (Fintype.card V).descFactorial A.card ∧
    mass p (cell d A g) * (Fintype.card V).descFactorial A.card ≤ (100001/100000:ℝ) := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let x : Tuple V A.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  let y := onTuple A.card g x
  have eqn (h : Perm V) : (∀ t ∈ A, turn d h t = g t) ↔
      onTuple A.card (turn d h) x = y := by
    constructor
    · intro hh
      exact Function.Embedding.ext fun i => hh _ (e i).property
    · intro hh t ht
      obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
      have he : turn d h (e i).val = g (e i).val := congrArg (fun z : Tuple V A.card => z i) hh
      rwa [hi] at he
  rw [← label_card]
  unfold mass cell
  rw [sum_filter]
  cases d
  · have he : (∑ h : Perm V, if ∀ t ∈ A, turn false h t = g t then p.w h else 0) =
        p.imageMass x y := by
      unfold Prob.imageMass
      simp only [eqn]
      rfl
    rw [he]
    exact hp _ hk x y
  · have he : (∑ h : Perm V, if ∀ t ∈ A, turn true h t = g t then p.w h else 0) =
        p.imageMass y x := by
      refine sum_congr rfl fun h _ => ?_
      have ht : onTuple A.card h⁻¹ x = y ↔ onTuple A.card h y = x := by
        constructor
        · intro hy
          rw [← hy,← onTuple_mul,mul_inv_cancel,onTuple_one]
        · intro hy
          rw [← hy,← onTuple_mul,inv_mul_cancel,onTuple_one]
      simp only [eqn]
      simp only [turn,↓reduceIte,ht]
    rw [he]
    exact hp _ hk y x

end
end Three

end

section

namespace Three
open WordBall Finset Law Equiv
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def avg (p : Prob V) (U : Finset (Perm V)) (f : Perm V → ℕ) : ℝ :=
  ∑ h ∈ U, p.w h * (f h:ℝ)

theorem avg_card (p : Prob V) (U : Finset (Perm V)) (F : Perm V → Finset V)
    (M : Finset V) (hsub : ∀ h, F h ⊆ M) :
    avg p U (fun h => (F h).card) = ∑ x ∈ M, prob p U (fun h => x ∈ F h) := by
  unfold avg prob
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  symm
  refine Eq.trans (b := ∑ x ∈ M, if x ∈ F h then p.w h else 0) ?_ ?_
  · refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ F h <;> simp [hx]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hf : M.filter (fun x => x ∈ F h) = F h := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun hx => hsub h hx))
  rw [hf,mul_comm]

theorem avg_low (p : Prob V) (U : Finset (Perm V)) (F : Perm V → Finset V)
    (M : Finset V) (k : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hex : ∃ E : Finset V, E.card ≤ k ∧ ∀ x ∈ M, x ∉ E →
      r * mass p U ≤ prob p U (fun h => x ∈ F h)) :
    ((M.card:ℝ)-k)*r*mass p U ≤ avg p U (fun h => (F h).card) := by
  obtain ⟨E,hk,hE⟩ := hex
  have hcount : (M.card:ℝ)-k ≤ (M \ E).card := by
    apply sub_le_iff_le_add.mpr
    have he : (M ∩ E).card ≤ k := (card_le_card inter_subset_right).trans hk
    exact_mod_cast (show M.card ≤ (M \ E).card + k by
      have := card_sdiff_add_card_inter M E
      omega)
  rw [avg_card p U F univ (fun _ => subset_univ _)]
  calc
    _ ≤ ((M \ E).card:ℝ)*r*mass p U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount hr) (mass_nn p U)
    _ = ∑ _x ∈ M \ E, r * mass p U := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ ∑ x ∈ M \ E, prob p U (fun h => x ∈ F h) :=
      sum_le_sum fun x hx => hE x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prob_nn _ _ _)

theorem avg_high (p : Prob V) (U : Finset (Perm V)) (F : Perm V → Finset V)
    (M : Finset V) (hsub : ∀ h, F h ⊆ M) (k : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hex : ∃ E : Finset V, E.card ≤ k ∧ ∀ x ∈ M, x ∉ E →
      prob p U (fun h => x ∈ F h) ≤ r * mass p U) :
    avg p U (fun h => (F h).card) ≤ ((k:ℝ)+M.card*r)*mass p U := by
  obtain ⟨E,hk,hE⟩ := hex
  have hk' : ((M.filter fun x => x ∈ E).card:ℝ) ≤ k := by
    exact Nat.cast_le.mpr ((card_le_card (show M.filter (fun x => x ∈ E) ⊆ E from
      fun _ hx => (mem_filter.mp hx).2)).trans hk)
  rw [avg_card p U F M hsub]
  calc
    _ ≤ ∑ x ∈ M, ((if x ∈ E then mass p U else 0) + r * mass p U) := by
      refine sum_le_sum fun x hx => ?_
      split
      · exact (prob_le _ _ _).trans (le_add_of_nonneg_right (mul_nonneg hr (mass_nn p U)))
      · rename_i he
        rw [zero_add]
        exact hE x hx he
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul, add_mul,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hk' (mass_nn p U)) le_rfl

theorem avg_witness (p : Prob V) (U : Finset (Perm V)) (f : Perm V → ℕ)
    (r : ℝ) (hu : 0 < mass p U) (ha : avg p U f ≤ r * mass p U) :
    ∃ h ∈ U, p.w h ≠ 0 ∧ (f h:ℝ) ≤ r := by
  have hw : ∃ h ∈ U, 0 < p.w h := by
    by_contra! h
    exact hu.not_ge (sum_nonpos h)
  obtain ⟨a,ha',hpos⟩ := hw
  by_contra! h
  apply ha.not_gt
  unfold avg mass
  rw [mul_comm,sum_mul]
  refine sum_lt_sum (fun b hb => ?_) ⟨a,ha',?_⟩
  · by_cases hz : p.w b = 0
    · simp only [hz,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left (h b hb hz).le (p.nonneg b)
  · exact mul_lt_mul_of_pos_left (h a ha' hpos.ne') hpos

end
end Three

end

end BabaiDiameter

namespace BabaiDiameter

namespace Three
open WordBall LowDegree Law Finset Sixteen

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}

lemma card_bound (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (Tuple V k) ≤ (Fintype.card V)^k := by
  have hu := Fintype.card_le_of_injective (fun x : Tuple V k => (x : Fin k → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
  rwa [Fintype.card_fun,Fintype.card_fin] at hu

lemma radius_bound (n N : ℕ) (hn : 100000000 ≤ n) (hN : N ≤ n^9) :
    2*(n*10)*(N*N + N*N) ≤ n^60 := by
  calc
    _ = 40*n*N*N := by ring
    _ ≤ n*n*n^9*n^9 := by
      have h : 40 ≤ n := by omega
      gcongr
    _ = n^20 := by ring
    _ ≤ n^60 := Nat.pow_le_pow_right (by omega) (by decide)

lemma error_bound (n K : ℕ) (hn : 100000000 ≤ n) (hK : K ≤ n^9) :
    ((1/2:ℝ)^(n*10)/2) * K ≤ 1/100000 := by
  have hnat : 100000*K ≤ 2^(n*10) := by
    calc
      _ ≤ n*n^9 := Nat.mul_le_mul (by omega) hK
      _ = n^10 := by ring
      _ ≤ (2^n)^10 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le _
      _ = _ := (pow_mul 2 n 10).symm
  have hcast : 100000*(K:ℝ) ≤ 2^(n*10) := by exact_mod_cast hnat
  rw [one_div_pow]
  field_simp
  linarith only [hcast,Nat.cast_nonneg (α:=ℝ) K]

theorem mix_nine (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S)
    (hn : 100000000 ≤ Fintype.card V) :
    ∃ p : Prob V, p.Supported S ((Fintype.card V)^60) ∧
      ∀ k ≤ 9, ∀ x y : Tuple V k,
        (99999/100000:ℝ) ≤ p.imageMass x y * Fintype.card (Tuple V k) ∧
        p.imageMass x y * Fintype.card (Tuple V k) ≤ (100001/100000:ℝ) := by
  let n := Fintype.card V
  have h9n : 9 ≤ Fintype.card V := by omega
  let N := Fintype.card (Tuple V 9)
  let : Nonempty (Tuple V 9) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  obtain ⟨q,hq,hq'⟩ := pair_law N (nine_reach hs h9n h9 le_rfl)
  obtain ⟨p,hp,hp'⟩ := repeat_law hs q hq hq' N le_rfl
  have hm (x y : Tuple V 9) : 1 / (2 * (N:ℝ)) ≤ p.imageMass x y := by
    refine le_of_eq_of_le ?_ (hp' x y)
    have hn' : 0 < (Fintype.card (Tuple V 9) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    unfold N
    field_simp
  obtain ⟨u,hu,hsupp,_⟩ := Prob.amplify hs (two_steps p h9n hm)
    (by norm_num) (hp.thenP hp) (n*10) (by unfold n; omega)
  refine ⟨u,fun g hg => ball_mono (radius_bound n N hn (card_bound V 9)) (hsupp g hg),
    fun k hk x y => ?_⟩
  let K := Fintype.card (Tuple V k)
  have hk' : K ≤ n^9 :=
    (card_bound V k).trans (Nat.pow_le_pow_right (by omega) hk)
  have hkpos : 0 < (K:ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have herr := (hu.mono hk h9n).event x {y}
  simp only [mem_singleton,card_singleton,Nat.cast_one] at herr
  change |u.imageMass x y - 1/(K:ℝ)| ≤ _ at herr
  have hb := (mul_le_mul_of_nonneg_right herr hkpos.le).trans (error_bound n K hn hk')
  have hab (r : ℝ) : |r| * (K:ℝ) = |r*K| := by rw [abs_mul,abs_of_pos hkpos]
  rw [hab,sub_mul] at hb
  have hK : (1/(K:ℝ))*K = 1 := by field_simp
  rw [hK] at hb
  have hh := abs_le.mp hb
  change (99999/100000:ℝ) ≤ u.imageMass x y * (K:ℝ) ∧
      u.imageMass x y * (K:ℝ) ≤ (100001/100000:ℝ)
  constructor <;> linarith only [hh.1,hh.2]

end Three

end BabaiDiameter

namespace BabaiDiameter

section

namespace Three
open Finset Equiv Law
noncomputable section
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
  {p : Prob V} {A : Finset V} {g : Perm V} {x y : V} {d : Bool}

theorem cell_pos (hp : Good p) (hk : A.card ≤ 9) (d : Bool) (g : Perm V) :
    0 < mass p (cell d A g) := by
  by_contra! h
  have hu := mul_nonpos_of_nonpos_of_nonneg h
    (Nat.cast_nonneg (α:=ℝ) ((Fintype.card V).descFactorial A.card))
  linarith only [hu,(cell_bounds hp hk d g).1]

theorem next_bounds (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card < 9) (hx : x ∉ A) (d : Bool) (g t : Perm V) :
    (999/1000:ℝ)/Fintype.card V * mass p (cell d A g) ≤ mass p (cell d (insert x A) t) ∧
    mass p (cell d (insert x A) t) ≤ (101/100:ℝ)/Fintype.card V * mass p (cell d A g) := by
  let n := Fintype.card V
  let B := mass p (cell d A g)
  let C := mass p (cell d (insert x A) t)
  let r : ℝ := n.descFactorial A.card
  have hr : 0 < r := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by unfold n; omega))
  have hN : 100000000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith only [hN]
  have hak : (A.card:ℝ) ≤ 9 := by exact_mod_cast hk.le
  have hle : A.card ≤ Fintype.card V := by omega
  obtain ⟨h₁,h₂⟩ := cell_bounds hp hk.le d g
  have h := cell_bounds hp (A:=insert x A) (by rw [card_insert_of_notMem hx]; omega) d t
  rw [card_insert_of_notMem hx,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hle] at h
  change (99999/100000:ℝ) ≤ B*r at h₁
  change B*r ≤ (100001/100000:ℝ) at h₂
  change (99999/100000:ℝ) ≤ C*((n-A.card)*r) ∧ C*((n-A.card)*r) ≤ (100001/100000:ℝ) at h
  have hp' : 0 ≤ C*r := mul_nonneg (mass_nn _ _) hr.le
  have hl := mul_nonneg hp' (Nat.cast_nonneg (α:=ℝ) A.card)
  have hu := mul_le_mul_of_nonneg_left (show (A.card:ℝ) ≤ (n:ℝ)/1000 by linarith only [hak,hN]) hp'
  change (999/1000:ℝ)/n * B ≤ C ∧ C ≤ (101/100:ℝ)/n * B
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn').mpr
    apply (mul_le_mul_iff_left₀ hr).mp
    linarith only [hl,h.1,h₂]
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hn').mpr
    apply (mul_le_mul_iff_left₀ hr).mp
    linarith only [hu,h.2,h₁]

theorem subcell (hx : x ∉ A) (hy : y ∉ A.image g) (d : Bool) :
    ∃ t : Perm V, t x = y ∧ (∀ z ∈ A, t z = g z) ∧
      (cell d A g).filter (fun h => turn d h x = y) = cell d (insert x A) t := by
  let t := swap (g x) y * g
  have ht : t x = y := by simp [t]
  have he (z : V) (hz : z ∈ A) : t z = g z := by
    have hn : g z ≠ y := fun h => hy (mem_image.mpr ⟨z,hz,h⟩)
    exact swap_apply_of_ne_of_ne (g.injective.ne (by rintro rfl; contradiction)) hn
  refine ⟨t,ht,he,?_⟩
  ext h
  simp only [mem_filter,mem_cell,forall_mem_insert]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂.trans ht.symm,fun z hz => (h₁ z hz).trans (he z hz).symm⟩,
    fun ⟨h₁,h₂⟩ => ⟨fun z hz => (h₂ z hz).trans (he z hz),h₁.trans ht⟩⟩

lemma partition (p : Prob V) (U : Finset (Perm V)) (Q : Perm V → Prop)
    (F : Finset V) (d : Bool) (x : V) :
    (∑ y ∈ F, prob p (U.filter (fun h => turn d h x = y)) Q) =
      prob p U (fun h => turn d h x ∈ F ∧ Q h) := by
  unfold prob
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  by_cases he : turn d h x ∈ F <;> simp [he]

theorem upper_event (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card < 9) (hx : x ∉ A) (d : Bool) (g : Perm V)
    (F : Finset V) (Q : Perm V → Prop)
    (hq : ∀ h ∈ cell d A g, Q h → turn d h x ∈ F) :
    prob p (cell d A g) Q ≤
      ((F.card:ℝ)*((101/100:ℝ)/Fintype.card V))*mass p (cell d A g) := by
  have he : prob p (cell d A g) Q =
      prob p (cell d A g) (fun h => turn d h x ∈ F ∧ Q h) := by
    refine sum_congr rfl fun h hh => ?_
    by_cases hq' : Q h
    · simp [hq',hq h hh hq']
    · simp [hq']
  rw [he,← partition,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => (prob_le _ _ _).trans ?_
  by_cases hy : y ∈ A.image g
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hz' : (cell d A g).filter (fun h => turn d h x = g z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro h hh
      obtain ⟨hm,he'⟩ := mem_filter.mp hh
      have hxz := (turn d h).injective (he'.trans ((mem_cell.mp hm) z hz).symm)
      exact hx (hxz.symm ▸ hz)
    rw [hz']
    simpa only [mass,sum_empty] using mul_nonneg
      (show (0:ℝ) ≤ (101/100:ℝ)/Fintype.card V by positivity) (mass_nn p (cell d A g))
  · obtain ⟨t,_,_,ht⟩ := subcell hx hy d
    rw [ht]
    exact (next_bounds hp hn hk hx d g t).2

theorem expose (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card < 9) (hx : x ∉ A) (d : Bool) (g : Perm V)
    (F : Finset V) (Q : Perm V → Prop)
    {q r : ℝ} (hq : q ≤ ((F \ A.image g).card:ℝ)*((999/1000:ℝ)/Fintype.card V))
    (hr : 0 ≤ r)
    (step : ∀ y ∈ F, y ∉ A.image g → ∀ t : Perm V, t x = y → (∀ z ∈ A, t z = g z) →
      r * mass p (cell d (insert x A) t) ≤ prob p (cell d (insert x A) t) Q) :
    q*r * mass p (cell d A g) ≤ prob p (cell d A g) Q := by
  let B := F \ A.image g
  let l := (999/1000:ℝ)/Fintype.card V
  have he : prob p (cell d A g) (fun h => turn d h x ∈ B ∧ Q h) ≤ prob p (cell d A g) Q := by
    refine sum_le_sum fun h _ => ?_
    by_cases hq' : Q h
    · by_cases ht : turn d h x ∈ B <;> simp [ht,hq',p.nonneg h]
    · simp [hq']
  refine le_trans ?_ he
  rw [← partition]
  let m := mass p (cell d A g)
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hr)
    (mass_nn p (cell d A g))
  refine hle.trans ?_
  rw [show B.card*l*r*m = B.card*(r*(l*m)) by ring,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
  obtain ⟨t,ht,ht',he'⟩ := subcell hx hy₂ d
  rw [he']
  exact (mul_le_mul_of_nonneg_left (next_bounds hp hn hk hx d g t).1 hr).trans
    (step y hy₁ hy₂ t ht ht')

end
end Three

end

section

namespace Three
open Finset Equiv Law
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V} {q r : ℝ}

omit [Fintype V] in
lemma left_after (F A : Finset V) (g : Perm V) :
    F.card ≤ (F \ A.image g).card + A.card := by
  have h := card_sdiff_add_card_inter F (A.image g)
  have hu := card_le_card (show F ∩ A.image g ⊆ A.image g from inter_subset_right)
  rw [card_image_of_injective _ g.injective] at hu
  omega

theorem expose_many (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (d : Bool) (Q : Perm V → Prop) (F : Finset V)
    (hq₀ : 0 ≤ q) (hq : q ≤ ((F.card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
    (hr : 0 ≤ r) (A D : Finset V) (g : Perm V)
    (hk : A.card+D.card ≤ 9) (hd : Disjoint D A)
    (step : ∀ t : Perm V, (∀ z ∈ A, t z = g z) → (∀ z ∈ D, t z ∈ F) →
      r * mass p (cell d (A ∪ D) t) ≤ prob p (cell d (A ∪ D) t) Q) :
    q^D.card*r * mass p (cell d A g) ≤ prob p (cell d A g) Q := by
  induction D using Finset.induction_on generalizing A g with
  | empty =>
    simpa using step g (fun _ _ => rfl) (by simp)
  | @insert x D hx ih =>
    have hx' : x ∉ A := fun he => disjoint_left.mp hd (mem_insert_self _ _) he
    rw [card_insert_of_notMem hx] at hk ⊢
    rw [pow_succ',mul_assoc q]
    have hav := left_after F A g
    have hq' : q ≤ ((F \ A.image g).card:ℝ)*((999/1000:ℝ)/Fintype.card V) := by
      refine hq.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hu : (F.card:ℝ) ≤ (F \ A.image g).card+9 := by
        exact_mod_cast (show F.card ≤ (F \ A.image g).card+9 by omega)
      linarith only [hu]
    apply expose hp hn (by omega) hx' d g F Q hq' (by positivity)
    intro y hy _ t ht he
    have hd' : Disjoint D (insert x A) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      rcases mem_insert.mp hz' with rfl | hh
      · contradiction
      · exact disjoint_left.mp hd (mem_insert_of_mem hz) hh
    apply ih (insert x A) t (by rw [card_insert_of_notMem hx']; omega) hd'
    intro u hu hv
    rw [show insert x A ∪ D = A ∪ insert x D by ext; simp]
    apply step u (fun z hz => (hu z (mem_insert_of_mem hz)).trans (he z hz))
    intro z hz
    rcases mem_insert.mp hz with rfl | hh
    · rwa [hu _ (mem_insert_self _ _),ht]
    · exact hv z hh

theorem expose_two (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (d : Bool) (Q : Perm V → Prop) (F : Finset V)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hq : q ≤ ((F.card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
    (hr : 0 ≤ r) (A D : Finset V) (g : Perm V)
    (hk : A.card ≤ 7) (hD : D.card ≤ 2) (hd : Disjoint D A)
    (step : ∀ t : Perm V, (∀ z ∈ A, t z = g z) → (∀ z ∈ D, t z ∈ F) →
      r * mass p (cell d (A ∪ D) t) ≤ prob p (cell d (A ∪ D) t) Q) :
    q^2*r * mass p (cell d A g) ≤ prob p (cell d A g) Q := by
  refine le_trans ?_ (expose_many hp hn d Q F hq₀ hq hr A D g (by omega) hd step)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq₀ hq₁ hD) hr) (mass_nn _ _)

end
end Three

end

section

namespace Three
open Finset Equiv Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V}
    {A : Finset V} {q : ℝ}

omit [Fintype V] in
lemma pair_size (x y : V) : ({x,y} : Finset V).card ≤ 2 :=
  (card_insert_le x {y}).trans (by simp)

theorem avg_inter (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V) :
    avg p (cell true A g) (fun h => (a.support ∩ (h*a*h⁻¹).support).card) ≤
      (4 + (a.support.card:ℝ)*((a.support.card:ℝ)*((101/100:ℝ)/Fintype.card V))) *
      mass p (cell true A g) := by
  have he := avg_high p (cell true A g) (fun h => a.support ∩ (h*a*h⁻¹).support)
    a.support (fun _ => inter_subset_left) 4
    ((a.support.card:ℝ)*((101/100:ℝ)/Fintype.card V)) (by positivity)
  push_cast at he
  apply he
  refine ⟨A,hk,?_⟩
  intro x _ hx
  exact upper_event hp hn (by omega) hx true g a.support _
    (fun h _ he' => (mem_conj a h x).mp (mem_inter.mp he').2)

theorem avg_pair (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (d : Bool) (g a : Perm V) (F : Perm V → Finset V)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq : q ≤ ((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fintype.card V))
    (hF : ∀ h x, x ∈ a.support → turn d h x ∈ a.support →
      turn d h (a x) ∈ a.support → x ∈ F h) :
    ((a.support.card:ℝ)-8)*q^2*mass p (cell d A g) ≤
      avg p (cell d A g) (fun h => (F h).card) := by
  have he := avg_low p (cell d A g) F a.support 8 (q^2) (by positivity)
  push_cast at he
  apply he
  refine ⟨A ∪ A.image ⇑(a⁻¹),(card_union_le _ _).trans ?_,?_⟩
  · rw [card_image_of_injective _ (a⁻¹).injective]
    omega
  intro x hx he'
  have hd : Disjoint ({x,a x} : Finset V) A := by
    refine disjoint_left.mpr fun z hz hz' => he' ?_
    rcases mem_insert.mp hz with rfl | heq
    · exact mem_union_left _ hz'
    · rw [mem_singleton.mp heq] at hz'
      exact mem_union_right _ (mem_image.mpr ⟨_,hz',a.symm_apply_apply x⟩)
  have hq' : q ≤ ((a.support.card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V) :=
    hq.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [← mul_one (q^2)]
  refine expose_two hp hn d _ _ hq₀ hq₁ hq' zero_le_one A _ g
    (by omega) (pair_size _ _) hd ?_
  intro t _ ht
  rw [one_mul]
  apply le_of_eq
  refine (prob_all p ?_).symm
  intro h hh
  have hh' (z : V) (hz : z ∈ ({x,a x} : Finset V)) : turn d h z ∈ a.support := by
    rw [mem_cell.mp hh z (mem_union_right _ hz)]
    exact ht z hz
  exact hF h x hx (hh' _ (by simp)) (hh' _ (by simp))

theorem avg_hits (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hk : A.card ≤ 4) (g a : Perm V) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq : q ≤ ((a.support.card:ℝ)-20)*((999/1000:ℝ)/Fintype.card V)) :
    let U := cell false A g
    let B := ((a.support.card:ℝ)-8)*q^2*mass p U
    B ≤ avg p U (fun h => (hits a (h*a*h⁻¹).support).card) ∧
    B ≤ avg p U (fun h => (hits (h*a*h⁻¹) a.support).card) := by
  dsimp only
  constructor
  · rw [cell_flip]
    have hh : (A.image g).card ≤ 4 := card_image_le.trans hk
    exact avg_pair hp hn hh true g⁻¹ a (fun h => hits a (h*a*h⁻¹).support) hq₀ hq₁ hq
      (fun h x hx h₁ h₂ => mem_filter.mpr ⟨hx,(mem_conj a h x).mpr h₁,
        (mem_conj a h (a x)).mpr h₂⟩)
  · simp only [hits_conj]
    exact avg_pair hp hn hk false g a
      (fun h => a.support.filter fun x => h x ∈ a.support ∧ h (a x) ∈ a.support)
      hq₀ hq₁ hq (fun _ _ hx h₁ h₂ => mem_filter.mpr ⟨hx,h₁,h₂⟩)

end
end Three

end

section

namespace Three
open Finset Equiv Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p : Prob V}
  {A B : Finset V} {a t : Perm V} {x z : V} {q f : ℝ}

def fringe (a : Perm V) (A : Finset V) := A ∪ A.image a ∪ A.image ⇑(a⁻¹)

omit [Fintype V] in
theorem fringe_size (a : Perm V) (ha : A.card ≤ 4) : (fringe a A).card ≤ 12 := by
  unfold fringe
  refine (card_union_le _ _).trans ?_
  have hh := card_union_le A (A.image a)
  rw [card_image_of_injective _ a.injective] at hh
  rw [card_image_of_injective _ (a⁻¹).injective]
  omega

omit [Fintype V] in
theorem away (h : x ∉ fringe a A) : x ∉ A ∧ Disjoint (near a x) A := by
  refine ⟨fun hx => h (mem_union_left _ (mem_union_left _ hx)),?_⟩
  refine disjoint_left.mpr fun y hy hy' => h ?_
  rcases mem_insert.mp hy with rfl | hy
  · exact mem_union_right _ (mem_image.mpr ⟨_,hy',a.symm_apply_apply x⟩)
  · rw [mem_singleton.mp hy] at hy'
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hy',a.apply_symm_apply x⟩))

lemma neighbours (hx : x ∈ a.support) :
    x ∉ near a x ∧ near a x ⊆ a.support := by
  have h := Perm.mem_support.mp hx
  constructor
  · intro hx'
    rcases mem_insert.mp hx' with he | he
    · exact h he.symm
    · exact h ((congrArg a (mem_singleton.mp he)).trans (a.apply_symm_apply _))
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact Perm.apply_mem_support.mpr hx
    · rw [mem_singleton.mp hz,← Perm.apply_mem_support (f:=a),
        show a (a⁻¹ x) = x from a.apply_symm_apply x]
      exact hx

lemma cell_back (B : Finset V) (t : Perm V) :
    cell true B t = cell false (B.image t) t⁻¹ := by
  rw [cell_flip,inv_inv]
  have hh : (B.image t).image ⇑(t⁻¹) = B := by
    rw [image_image]
    rw [show (⇑(t⁻¹) ∘ ⇑t) = id from funext t.symm_apply_apply,image_id]
  rw [hh]

lemma last_exposure (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hx : x ∈ a.support) (hz : z ∈ a.support)
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hf : f ≤ (((univ \ a.support).card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
    (hk : B.card ≤ 7) (hxb : x ∈ B) (ht : t x = z)
    (hb : near a x ⊆ B) (hfix : ∀ y ∈ near a x, t y ∉ a.support)
    (hd : Disjoint (near a z) (B.image t)) :
    f^2*mass p (cell true B t) ≤
      prob p (cell true B t) (fun h => x ∈ iso a (h*a*h⁻¹)) := by
  rw [cell_back,← mul_one (f^2)]
  refine expose_two hp hn false _ _ hf₀ hf₁ hf zero_le_one _ (near a z) _
    (card_image_le.trans hk) (pair_size _ _) hd ?_
  intro u hu he
  rw [one_mul]
  apply le_of_eq
  refine (prob_all p ?_).symm
  intro h hh
  have hh' : h ∈ cell true B t := by
    rw [cell_back]
    refine mem_cell.mpr fun y hy => ?_
    exact (mem_cell.mp hh y (mem_union_left _ hy)).trans (hu y hy)
  refine iso_of a h x z hx hz ((mem_cell.mp hh' x hxb).trans ht) ?_ ?_
  · intro y hy
    change turn true h y ∉ a.support
    rw [mem_cell.mp hh' y (hb hy)]
    exact hfix y hy
  · intro y hy
    change turn false h y ∉ a.support
    rw [mem_cell.mp hh y (mem_union_right _ hy)]
    exact (mem_sdiff.mp (he y hy)).2

lemma middle_exposure (hp : Good p) (hn : 100000000 ≤ Fintype.card V)
    (hx : x ∈ a.support) (hz : z ∈ a.support)
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hf : f ≤ (((univ \ a.support).card:ℝ)-9)*((999/1000:ℝ)/Fintype.card V))
    (hk : A.card ≤ 4) (ht : t x = z)
    (hd : Disjoint (near a x) A) (hd' : Disjoint (near a z) (A.image t)) :
    f^2*f^2*mass p (cell true (insert x A) t) ≤
      prob p (cell true (insert x A) t) (fun h => x ∈ iso a (h*a*h⁻¹)) := by
  have ha : (insert x A).card ≤ 5 := (card_insert_le x A).trans (by omega)
  have he : Disjoint (near a x) (insert x A) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    rcases mem_insert.mp hy' with rfl | h
    · exact (neighbours hx).1 hy
    · exact disjoint_left.mp hd hy h
  refine expose_two hp hn true _ _ hf₀ hf₁ hf (sq_nonneg f) _ (near a x) _
    (by omega) (pair_size _ _) he ?_
  intro u hu hfix
  have hu' : u x = z := (hu x (mem_insert_self _ _)).trans ht
  have hcard : (insert x A ∪ near a x).card ≤ 7 :=
    (card_union_le _ _).trans (Nat.add_le_add ha (pair_size _ _))
  refine last_exposure hp hn hx hz hf₀ hf₁ hf hcard (mem_union_left _ (mem_insert_self _ _))
    hu' (fun _ hy => mem_union_right _ hy)
    (fun y hy => (mem_sdiff.mp (hfix y hy)).2) ?_
  refine disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy'
  rcases mem_union.mp hw with hw | hw
  · rcases mem_insert.mp hw with rfl | hw
    · exact (neighbours hz).1 (hu' ▸ hy)
    · exact disjoint_left.mp hd' hy (mem_image.mpr ⟨w,hw,(hu w (mem_insert_of_mem hw)).symm⟩)
  · exact (mem_sdiff.mp (hfix w hw)).2 ((neighbours hz).2 hy)

end
end Three

end

end BabaiDiameter
