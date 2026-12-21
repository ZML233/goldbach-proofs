import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Blocks
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Observations
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Cycles
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.OrderAndGeneration
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Rotation
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/FirstRange.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

section

namespace HexRotation.Source
open RotationWord Module Scale
noncomputable section
variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : List J} {n P m : ℕ}
    {L : List (Index J P)} {Q : Submodule ℝ E}
    (s : Source A w n P m) (q : Selected A w m L Q)
include q

set_option maxRecDepth 24576 in
lemma length_bound : (L.length:ℝ)*(P:ℝ)^5 ≤ (P:ℝ)^6 := by
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q.size)
    (by positivity : 0 ≤ (P:ℝ)^5)).trans_eq (pow_succ' (P:ℝ) 5).symm

include s

set_option maxRecDepth 24576 in
theorem origin_bound :
    ‖origin (average A w m) (translate A w m) L‖ ≤ (P:ℝ)^6 :=
  (origin_norm s.contracts s.centers L).trans (length_bound q)

set_option maxRecDepth 24576 in
theorem fixes_center (i : Index J P) (hi : i.val.length ≤ L.length) :
    let c := origin (average A w m) (translate A w m) L
    ‖translate A w m i + average A w m i c - c‖ ≤ cost P := by
  exact (fixes_origin s.contracts s.centers (by positivity) (Scale.positive s.large 1600).le
    i (s.stable i) (s.averaged_translation i) (s.swaps i) (s.centers_swap i)
    L (length_bound q) q.close (q.fixed i hi)).trans (center_cost s.large q.size)

set_option maxRecDepth 24576 in
theorem fixes_image (a : J) (i : Index J P) (hi : i ∈ L) :
    let c := origin (average A w m) (translate A w m) L
    let y := A.step a + A.letter a c
    ‖translate A w m i + average A w m i y - y‖ ≤ tau P 700 + cost P := by
  let c := origin (average A w m) (translate A w m) L
  have hd : (A.rev a :: i.val).length ≤ L.length := q.shallow i hi
  let j : Index J P := ⟨A.rev a :: i.val,hd.trans q.size⟩
  have hn : 0 < n := (by decide : 0 < 2).trans_le s.degree
  have h := affine_transport A hn s.powers (spun A w i) (spun A w j) a
    (conjugated_swap A w i.val a) s.pos (s.valid i).1 (s.valid j).1 c
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (A.step a + A.letter a (translate A w m j + average A w m j c)) _).trans
    (add_le_add (h.trans (drift s.large)) ?_)
  rw [add_sub_add_left_eq_sub,norm_difference]
  exact s.fixes_center q j hd

set_option maxRecDepth 24576 in
theorem residual (a : J) :
    let c := origin (average A w m) (translate A w m) L
    ‖(A.step a + A.letter a c - c) - Q.starProjection (A.step a + A.letter a c - c)‖ ≤
      tau P 16 := by
  let c := origin (average A w m) (translate A w m) L
  let y := A.step a + A.letter a c
  have hb : ‖y‖ ≤ (P:ℝ)^7 := by
    refine (norm_add_le _ _).trans (le_trans ?_ (image_bound s.large))
    rw [LinearIsometryEquiv.norm_map]
    exact add_le_add (s.jump a) (s.origin_bound q)
  have hx := affine_fixes s.contracts L y (fun i hi => s.fixes_image q a i hi)
  have hc := (q.close y).trans (mul_le_mul_of_nonneg_left hb (Scale.positive s.large _).le)
  exact (from_fixed_point _ y c hx hc).trans (final_center s.large q.size)

end
end HexRotation.Source

end

section

namespace HexRotation
open RotationWord Module

set_option maxRecDepth 24576 in
theorem geometry {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P : ℕ}
    (A : Action J E) (hp : 100 ≤ P) (hn : 2 ≤ n) (hnp : n ≤ P)
    (hr : finrank ℝ E ≤ P) (hj : ∀ a, ‖A.step a‖ ≤ (P:ℝ))
    (hP : A.PowerBound ((P^4)^10) n (error (P^4)))
    (hR : ∀ u v : List J, u.length ≤ 4*P → v.length ≤ 4*P →
      gap (A.rot u) 1 ≤ 1/10 → gap (A.rot v) 1 ≤ 1/10 →
      gap (A.rot u*A.rot v) (A.rot v*A.rot u) ≤ 1/(P:ℝ)^1700)
    (w : List J) (hw : w.length ≤ 2*P) (hlo : cutoff n ≤ gap (A.rot w) 1)
    (hhi : gap (A.rot w) 1 ≤ 1/10) {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ n^2)
    (hpw : gap (A.rot w ^ m) 1 ≤ 1/(P:ℝ)^1700) :
    ∃ (Q : Submodule ℝ E) (c : E), finrank ℝ Q < finrank ℝ E ∧ ‖c‖ ≤ (P:ℝ)^10 ∧
      (∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
          1/(P:ℝ)^1202 * ‖x‖) ∧
      ∀ a, ‖(A.step a + A.letter a c - c) -
        Q.starProjection (A.step a + A.letter a c - c)‖ ≤ 1/(P:ℝ)^16 := by
  have s : Source A w n P m := ⟨hp,hn,hnp,hj,hP,hR,hw,hlo,hhi,hm,hm',hpw⟩
  obtain ⟨L,Q,q⟩ := s.select hr
  exact ⟨Q,origin (average A w m) (translate A w m) L,q.rank,
    (s.origin_bound q).trans (pow_le_pow_right₀ (Scale.one hp) (by decide)),
    s.almost_commutes q,s.residual q⟩

set_option maxRecDepth 24576 in
theorem verified_geometry : Hexagon.Geometry := @geometry

end HexRotation

end

section

namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {G : Kernel V} {H : PairOp V} {f : Tuple V r → PairOp V} {a b : ℝ}

set_option maxRecDepth 24576 in
theorem per_prefix (hi : invariant f)
    (hd : ∀ (X : Tuple V r) i j, i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b) (X : Tuple V r)
    (hn : 100 ≤ Fintype.card V) (hu : (r:ℝ)+3 ≤ Fintype.card V/10^60)
    (h : Represents G H) (hz : ∀ x p, ∑ z, G x p z = 0) :
    defect H a b ≤ 200*dist H (f X) + 100/(Fintype.card V:ℝ)*lines G +
       kernelMass G/10^55 + 4*bad X G := by
  have hn' : (100:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hru : 2*(r+3) ≤ Fintype.card V := by
    exact_mod_cast (show 2*((r:ℝ)+3) ≤ Fintype.card V by linarith only [hu,hn'])
  have hx := defect_aux hi hd X hru h hz
  have hy := Sparse.bad_model X a b
  have hm := (mass_compare G H a b h).2
  rw [model_mass] at hm
  refine Sparse.absorb hn' (Nat.cast_nonneg _) hu ?_ ?_ ?_ ?_ hm ?_
  · unfold kernelMass
    positivity
  · unfold dist
    positivity
  · unfold bad
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    split <;> positivity
  · unfold lines
    positivity
  · rw [← invalid_eq] at hy
    linarith only [hx,hy]

end
end Hexagon.Variance

end

section

namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

open Start Real
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

variable {ξ ν : Prob V}

set_option maxRecDepth 24576 in
def err (i : ℕ) (a t : ℝ) := 1000*i*a^9*t
set_option maxRecDepth 24576 in
def loss (n : ℝ) (i : ℕ) (a t : ℝ) := 20*a*i*t + 22*t^2/n

set_option maxRecDepth 24576 in
lemma err_small {m : ℝ} {i : ℕ} (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m)
    (ht : 0 ≤ t) : err i (tolerance m) t ≤ 5*tolerance m*t := by
  let b := tolerance m
  have h : 0 < b := tolerance_pos hm
  have h' : b ≤ 1 := (tiny hm).trans (by norm_num)
  have he : b*m ≤ 1/10^200 := by
    rw [← tolerance_upper hm]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 4)) h.le
  have h₁ : (i:ℝ)*b ≤ 1/1000 := by
    linarith only [he,mul_le_mul_of_nonneg_right hi h.le]
  unfold err
  apply mul_le_mul_of_nonneg_right _ ht
  have hu : b^8 ≤ b := pow_le_of_le_one h.le h' (by decide)
  have hv := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) i)
  change 1000*i*b^9 ≤ 5*b
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right (hv.trans h₁) h.le,h]

set_option maxRecDepth 24576 in
lemma loss_step {i : ℕ} {n y z e : ℝ} (hn : 0 < n) (hd : 2 ≤ d)
    (hy : t-loss n i a t ≤ y) (he : e ≤ 5*a*t)
    (hz : y*d-bill n d t a ≤ z+2*d*e) :
    t*d-loss n (i+1) a (t*d) ≤ z := by
  have hd₀ : 0 ≤ d := by linarith
  have h₀ : 0 ≤ t^2/n := by positivity
  have hx : 2*d*(t^2/n) ≤ d^2*(t^2/n) := mul_le_mul_of_nonneg_right (by nlinarith) h₀
  unfold loss at hy ⊢
  unfold bill at hz
  simp only [div_eq_mul_inv] at hx hy hz ⊢
  push_cast
  linarith only [hz,mul_le_mul_of_nonneg_right hy hd₀,
    mul_le_mul_of_nonneg_left he hd₀,hx]

set_option maxRecDepth 24576 in
lemma err_step {i : ℕ} {n y z e : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hy : y ≤ err i a t) (he : e ≤ 1000*a^9*n*d)
    (hz : z ≤ t/n*e+d*y) : z ≤ err (i+1) a (t*d) := by
  have h₁ := mul_le_mul_of_nonneg_left he (div_nonneg ht hn.le)
  rw [show t/n*(1000*a^9*n*d) = 1000*a^9*t*d by field_simp] at h₁
  unfold err at hy ⊢
  push_cast
  linarith only [hz,h₁,mul_le_mul_of_nonneg_left hy hd]

structure Built (S : Scheme V) (ξ ν : Prob V) (ℓ i : ℕ) (a t : ℝ) : Prop where
  labels : Fintype.card S.K = 1+i*(ℓ*16)
  size : ∀ j, ((S.U j).card:ℝ) ≤ t
  point : ∀ x, S.marginal x ≤ t/(Fintype.card V:ℝ)
  low : S.transport ξ ≤ err i a t
  high : S.transport ν ≤ err i a t
  mean : t-loss (Fintype.card V) i a t ≤ amount S

set_option maxRecDepth 24576 in
lemma start (ℓ : ℕ) (hn : 0 < Fintype.card V) : Built (Scheme.first hn) ξ ν ℓ 0 a 1 := by
  have am : amount (Scheme.first hn) = 1 := by
    have h (i : (Scheme.first hn).I) : (((Scheme.first hn).U i).card:ℝ) = 1 := by
      exact (congrArg (Nat.cast : ℕ → ℝ) (Finset.card_singleton (α:=V) i)).trans Nat.cast_one
    simp only [amount,h,mul_one,Scheme.total]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change Fintype.card Unit = _
    simp
  · intro j
    exact ((congrArg (Nat.cast : ℕ → ℝ) (Finset.card_singleton (α:=V) j)).trans Nat.cast_one).le
  · intro x
    rw [Scheme.first_marginal,one_div]
  · simp [Scheme.first_transport,err]
  · simp [Scheme.first_transport,err]
  · rw [am]
    simp [loss]
    positivity

end
end Hexagon.Block

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section

open Four
variable {V : Type} [Fintype V] [DecidableEq V] {k j : ℕ} {σ : Prob V}

set_option maxRecDepth 24576 in
def lists (E : Finset (Tuple V k)) : Finset (Fin k → V) :=
  E.image (fun z : Tuple V k => (z : Fin k → V))

omit [Fintype V] in
set_option maxRecDepth 24576 in
lemma lists_card (E : Finset (Tuple V k)) : (lists E).card = E.card :=
  card_image_of_injective E (f:=fun z : Tuple V k => (z : Fin k → V)) (fun _ _ h => Function.Embedding.ext (congrFun h))

omit [Fintype V] in
set_option maxRecDepth 24576 in
lemma lists_mem {E : Finset (Tuple V k)} {z : Tuple V k} :
    (z : Fin k → V) ∈ lists E ↔ z ∈ E := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := mem_image.mp h
    exact (show u = z from Function.Embedding.ext (congrFun he)) ▸ hu
  · exact fun h => mem_image_of_mem _ h

omit [Fintype V] in
set_option maxRecDepth 24576 in
lemma bit_lists (E : Finset (Tuple V k)) (z : Tuple V k) :
    bit (lists E) z = bit E z := by simp only [bit,lists_mem]

set_option maxRecDepth 24576 in
lemma sum_lists (E : Finset (Tuple V k)) : ∑ z, bit (lists E) z = E.card := by
  rw [bit_sum,lists_card]

set_option maxRecDepth 24576 in
theorem change_lists (E : Finset (Tuple V k)) (g : Equiv.Perm V) :
    ∑ z, |bit (lists E) z - bit (lists E) (g ∘ z)| = changeSum E g := by
  let e : Tuple V k ↪ (Fin k → V) := ⟨fun z => z,fun _ _ h =>
    Function.Embedding.ext (congrFun h)⟩
  let f (z : Fin k → V) := |bit (lists E) z - bit (lists E) (g ∘ z)|
  have hh : ∑ z, f z = ∑ z ∈ univ.map e, f z := by
    symm
    refine sum_subset (subset_univ _) fun z _ hz => ?_
    have h : ¬ Function.Injective z := fun h => hz (mem_map.mpr ⟨⟨z,h⟩,mem_univ _,rfl⟩)
    have h₁ : z ∉ lists E := by
      intro h'
      obtain ⟨x,_,rfl⟩ := mem_image.mp h'
      exact h x.injective
    have h₂ : (g ∘ z) ∉ lists E := by
      intro h'
      obtain ⟨x,_,he⟩ := mem_image.mp h'
      exact h fun i j hij => x.injective (by rw [congrFun he,congrFun he]; exact congrArg g hij)
    simp [f,bit,h₁,h₂]
  rw [sum_map] at hh
  refine hh.trans (sum_congr rfl fun z _ => ?_)
  change |bit (lists E) z - bit (lists E) (onTuple k g z)| = _
  rw [bit_lists,bit_lists]

set_option maxRecDepth 24576 in
def line (i : Fin (k+1)) : Fin k ↪ Fin (k+1) := i.succAboveEmb

set_option maxRecDepth 24576 in
lemma replace_le (F : Finset (Tuple V (k+1))) (i : Fin (k+1)) (D : ℝ) (hd : 0 ≤ D)
    (h : ∀ x, completions F (line i) x ≤ D) (w : Fin (k+1) → V) :
    ∑ v : V, bit (lists F) (Function.update w i v) ≤ D := by
  let T := univ.filter fun v => Function.update w i v ∈ lists F
  have he : (∑ v, bit (lists F) (Function.update w i v)) = (T.card:ℝ) := by
    simp [T,bit]
  rw [he]
  by_cases ht : T.Nonempty
  · obtain ⟨u,hu⟩ := ht
    obtain ⟨x,_,hx⟩ := mem_image.mp (mem_filter.mp hu).2
    let B := F.filter (fun y => (line i).trans y = (line i).trans x)
    have hh : T ⊆ B.image (fun z => z i) := by
      intro v hv
      obtain ⟨y,hy,hy'⟩ := mem_image.mp (mem_filter.mp hv).2
      refine mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,?_⟩,?_⟩
      · apply Function.Embedding.ext
        intro j
        change y (i.succAbove j) = x (i.succAbove j)
        rw [congrFun hy',congrFun hx]
        simp only [Function.update_of_ne (i.succAbove_ne j)]
      · rw [congrFun hy',Function.update_self]
    exact le_trans (Nat.cast_le.mpr ((card_le_card hh).trans card_image_le)) (h ((line i).trans x))
  · simpa [not_nonempty_iff_eq_empty.mp ht] using hd

set_option maxRecDepth 24576 in
def marked (E F : Finset (Tuple V (k+1))) (a : ℝ) (i : Fin (k+1)) :=
  F \ discard E a (line i)

set_option maxRecDepth 24576 in
theorem marked_cap {E F : Finset (Tuple V (k+1))} (h : F ⊆ E) {a : ℝ} (ha : 0 ≤ a)
    (i : Fin (k+1)) (w : Fin (k+1) → V) :
    ∑ v, bit (lists (marked E F a i)) (Function.update w i v) ≤ (1+a)*meanDegree E k := by
  refine replace_le _ _ _ (by unfold meanDegree; positivity) ?_ _
  exact degree_cap ha (sdiff_subset.trans h) fun _ hz => (mem_sdiff.mp hz).2

end
end Hexagon.Start

end

section

namespace Hexagon.Early
open Real

set_option maxRecDepth 24576 in
theorem half_log {a : ℝ} (ha : 100000 ≤ a) :
    2*a^2 ≤ exp (a/2) := by
  have hp : 0 < a := by linarith only [ha]
  calc
    _ ≤ (a/8)^4 := by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha 2) (sq_nonneg a)
      linarith only [h,sq_nonneg a]
    _ ≤ exp (a/8)^4 := pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (a/8)]) _
    _ = _ := by rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(a/8) = a/2 by push_cast; ring]

variable {L T : ℝ} {m D i : ℕ}

set_option maxRecDepth 24576 in
theorem retained_lower (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (hT : 10^30*L ≤ T) (hd : (T-D)*L ≤ T*(log L)^2) :
    2 ≤ D ∧ L ≤ (D:ℝ) := by
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < T := by linarith only [hT,hl]
  have hx : (log L)^2 ≤ L/2 := by
    linarith only [logs_small hl ha,hl]
  have hh := hd.trans (mul_le_mul_of_nonneg_left hx hp.le)
  have hh' : T/2 ≤ (D:ℝ) :=
    (mul_le_mul_iff_left₀ hl).mp (by linarith only [hh])
  exact ⟨by exact_mod_cast (show (2:ℝ) ≤ D by linarith only [hT,hL,hh']),
    by linarith only [hT,hL,hh']⟩

set_option maxRecDepth 24576 in
theorem layer (hL : 100000000 ≤ L) (ha : 100000 ≤ log L)
    (hT : 10^30*L ≤ T) (hd : (T-D)*L ≤ T*(log L)^2)
    (hm : m = ⌊T-1⌋₊) (hi : i < cutoff T L) :
    (max (2*exp (-10*D)) (LayerNorm.beta m i (D-2)))^2 ≤ 1/(cap L)^13 := by
  have hl : 0 < L := by linarith only [hL]
  have ha' : 0 ≤ log L := by linarith only [ha]
  obtain ⟨hd',hdL⟩ := retained_lower hL ha hT hd
  have hm' : (m:ℝ) ≤ T-1 := by rw [hm]; exact Nat.floor_le (by linarith only [hL,hT])
  have hmu : T-1 < (m:ℝ)+1 := by rw [hm]; exact Nat.lt_floor_add_one _
  have hmp : 0 < (m:ℝ) := by linarith only [hmu,hT,hL]
  have hgap : 200000 * log L ≤ ((m-i:ℕ):ℝ) := by
    unfold cutoff at hi
    rw [← hm,log_pow,Nat.cast_ofNat] at hi
    rw [show (200000:ℝ)*log L = 10000*(20*log L) by ring]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have heq : 1/(cap L)^13 = exp (-(13*(log L)^2)) := by
    unfold cap
    rw [exp_neg,one_div,← exp_nat_mul,Nat.cast_ofNat]
  rw [heq]
  rcases max_choice (2*exp (-10*D)) (LayerNorm.beta m i (D-2)) with he|he
  · rw [he]
    calc
      _ ≤ (exp 1 * exp (-10*D))^2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (by positivity)) _
      _ ≤ _ := by
        rw [← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
        linarith only [hdL,hL,logs_small hl ha]
  rw [he,LayerNorm.beta_sq]
  have hstep : max (1-(((D-2+1:ℕ):ℝ))/m) 0 ≤ exp (-(log L/2)) := by
    refine max_le ?_ (exp_pos _).le
    have hd1 : ((D-2+1:ℕ):ℝ) = (D:ℝ)-1 := by
      rw [Nat.cast_add,Nat.cast_sub hd']
      push_cast
      ring
    rw [hd1]
    calc
      _ ≤ 2*(log L)^2/L := by
        apply (le_div_iff₀ hl).mpr
        apply (mul_le_mul_iff_right₀ hmp).mp
        rw [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hmp.ne']
        have hu : T ≤ 2*(m:ℝ) := by linarith only [hmu,hT,hL]
        have hx := mul_le_mul_of_nonneg_right hm' hl.le
        linarith only [hx,hd,mul_le_mul_of_nonneg_right hu (sq_nonneg (log L))]
      _ ≤ exp (log L/2)/L := div_le_div_of_nonneg_right (half_log ha) hl.le
      _ = _ := by rw [show -(log L/2) = log L/2 - log L by ring,exp_sub,exp_log hl]
  refine (pow_le_pow_left₀ (le_max_right _ _) hstep _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hgap ha',sq_nonneg (log L)]

end Hexagon.Early

end

section

namespace Hexagon.Early
open Induct Real Equiv WordBall Sixteen

set_option maxRecDepth 24576 in
theorem first {H : ℝ} (hH : 10^30 ≤ H) (fast : Fast) : First H (10^28) := by
  intro V _ _ S n h W hw hT hr
  let L := log n
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  obtain ⟨hd,hb,_,_⟩ := mark_bounds h
  obtain ⟨hm,_,_⟩ := threshold n hL
  have hbu : (base n:ℝ) ≤ 5*L^4 := by
    refine le_trans (Nat.cast_le.mpr hb) ?_
    change 4*(mark n:ℝ) ≤ 5*L^4 at hm
    linarith only [hm,Nat.cast_nonneg (α:=ℝ) (mark n)]
  have hinit : Good S W (base n) := ⟨le_rfl,hbu,hr⟩
  have hT' (R : ℕ) (hw' : W ≤ R) := hT.trans (exp_mono S hL hw')
  have bound (R d : ℕ) (hw' : W ≤ R) (hg : Good S R d) (hn : ¬ Done S H R) :
      1 ≤ exponent S R ∧ 1 ≤ d ∧ log (exponent S R)+log d ≤ 10*log L := by
    have ht : exponent S R ≤ 5*L^4 :=
      (le_of_not_ge (fun hh => hn (Or.inr (Or.inl hh)))).trans hm
    have h₁ : 1 ≤ exponent S R :=
      ((show (1:ℝ) ≤ 10^30*L by linarith only [hL]).trans (mul_le_mul_of_nonneg_right hH hl.le)).trans
        (hT' R hw')
    have h₂ : (1:ℝ) ≤ d := (show (1:ℝ) ≤ L by linarith only [hL]).trans
      (hd.trans (Nat.cast_le.mpr hg.1))
    have hs := poly_log hL (zero_lt_one.trans_le h₁) ht
    have hs' := poly_log hL (zero_lt_one.trans_le h₂) hg.2.1
    exact ⟨h₁,by exact_mod_cast h₂,by linarith only [hs,hs']⟩
  obtain ⟨R,hR,hcost,hend⟩ := loop (exponent S) (Good S) (Done S H) hL hw hinit bound
    (fun R _ hwr => improve fast h (hw.trans hwr) hH (hT' R hwr))
  rcases hend with hs | ht
  · have hp := hw.trans hR
    have hc := log_le_log (Nat.cast_pos.mpr (show 0 < 2*R by omega) : 0 < ((2*R:ℕ):ℝ))
        (Nat.cast_le.mpr (show 2*R ≤ 4000000*R by omega))
    refine ⟨2*R,by omega,?_,Or.inl hs⟩
    change log _ ≤ log W + 10^28*L
    linarith only [hc,hcost,constant_cost R hp,hL]
  refine ⟨R,hR,?_,Or.inr ht⟩
  change log R ≤ log W + 10^28*L
  linarith only [hcost,hL]

end Hexagon.Early

end

section

namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}
    {A B : Path V} {c : Costs (Fintype.card V) (N P)} {j : ℕ}

set_option maxRecDepth 24576 in
def Room (c : Costs (Fintype.card V) (N P)) (B : Path V) (j : ℕ) :=
  B.Ok (outside P) (2*c.L-j)

set_option maxRecDepth 24576 in
theorem room_start {x : V} (hx : x ∈ outside P) (c : Costs (Fintype.card V) (N P)) :
    Room c (start x) c.r := initial hx (by linarith only [c.len])

set_option maxRecDepth 24576 in
theorem Room.active (h : Room c B j) : Path.active c B :=
  ⟨h.mem,h.sub,h.len.trans (sub_le_self _ (Nat.cast_nonneg _)),h.small,h.fresh,h.uniq⟩

set_option maxRecDepth 24576 in
theorem Room.step (h : Room c B (j+1)) (k : Shade) {y : V}
    (hy : y ∈ outside P \ B.used) : Room c (B.next k y) j := by
  have hh := h.next k hy
  rwa [Nat.cast_succ,show 2*c.L-((j:ℝ)+1)+1=2*c.L-j by ring] at hh

set_option maxRecDepth 24576 in
def game (w : Witness S R P) (A B : Path V)
    (j : ℕ) (f : Board V → V → ℝ) :=
  run w.κ (outside P) (factor w) A B j f

set_option maxRecDepth 24576 in
def reward (c : Costs (Fintype.card V) (N P)) (x z : V) : ℝ :=
  1 + if z = x then c.bonus else 0

set_option maxRecDepth 24576 in
theorem second (w : Witness S R P) (ha : active c A) {y : V} (hy : y ∈ A.used)
    (hb : Room c B j) (hj : j ≤ c.r) :
    game w A B j (fun _ => reward c y) ≤
      (c.a j + (if B.x ∈ A.used then c.b j else 0))*(mass w.κ A B + c.toll j) := by
  induction j generalizing B with
  | zero =>
    rw [game,run_zero]
    have hm := mass_nn w.κ A B
    have hv : reward c y B.x ≤ c.a 0 + (if B.x ∈ A.used then c.b 0 else 0) := by
      by_cases he : B.x = y
      · rw [reward,ite_eq_left he,ite_eq_left (show B.x ∈ A.used from he.symm ▸ hy),
          Costs.b,pow_zero]
        linarith only [(c.pos 0).1]
      rw [reward,ite_eq_right he,add_zero]
      split
      · linarith only [(c.pos 0).1,(c.pos 0).2.1]
      · linarith only [(c.pos 0).1]
    have hp : 0 ≤ reward c y B.x := by unfold reward; split <;> linarith only [c.start]
    rw [mul_comm (mass _ _ _)]
    exact mul_le_mul hv (le_add_of_nonneg_right (c.toll_nn _)) hm (hp.trans hv)
  | succ j ih =>
    rw [game,run_succ]
    refine le_trans ?_ (branches w c A B ha hb.active j (by omega))
    apply mul_le_mul_of_nonneg_left _ (factor_nn w)
    refine sum_le_sum fun k _ => sum_le_sum fun z hz => ?_
    exact ih (hb.step k hz) (by omega)

set_option maxRecDepth 24576 in
theorem first_upper (w : Witness S R P) {x : V} (hx : x ∈ outside P)
    (hb : Room c B j) (hj : j ≤ c.r) (f : Board V → V → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hbase : ∀ B : Path V, active c B → game w (start x) B 0 f ≤
      K * (mass w.κ (start x) B + c.toll c.r)) :
    game w (start x) B j f ≤ K*c.up j*(mass w.κ (start x) B + c.toll (c.r+j)) := by
  induction j generalizing B with
  | zero => simpa [Costs.up] using hbase B hb.active
  | succ j ih =>
    let M := mass w.κ (start x) B + c.toll (c.r+j.succ)
    have hm : 0 ≤ M := add_nonneg (mass_nn _ _ _) (c.toll_nn _)
    have ha := (room_start hx c).active
    have hstep := aggregate w c (start x) B ha hb.active ∅
      (by intro k; simp [start,Trace.nil]) (c.r+j) (outside P \ B.used) sdiff_subset
      (fun h => (mem_sdiff.mp h).2 hb.mem) 1 (Or.inr ⟨rfl,rfl⟩)
    rw [penalty,ite_eq_right (notMem_empty _),add_zero] at hstep
    let F k z := mass w.κ (start x) (B.next k z) + c.toll (c.r+j)
    change factor w * (∑ k, ∑ z ∈ outside P \ B.used, F k z) ≤ (1+c.u)*M at hstep
    rw [game,run_succ]
    calc
      _ ≤ factor w * ∑ k, ∑ z ∈ outside P \ B.used, K*c.up j * F k z := by
        apply mul_le_mul_of_nonneg_left _ (factor_nn w)
        exact sum_le_sum fun k _ => sum_le_sum fun z hz => ih (hb.step k hz) (by omega)
      _ = K*c.up j*(factor w * ∑ k, ∑ z ∈ outside P \ B.used, F k z) := by
        simp only [← mul_sum]
        ring
      _ ≤ K*c.up j*((1+c.u)*M) := mul_le_mul_of_nonneg_left hstep
        (mul_nonneg hk (c.pos j).2.2)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (c.recurrence j (by omega)).2.2.1 hk) hm
        change _ ≤ K*c.up (j+1)*M
        linarith only [h]

set_option maxRecDepth 24576 in
theorem first_lower (w : Witness S R P) {x : V} (hx : x ∈ outside P)
    (hb : Room c B j) (hj : j ≤ c.r) :
    c.down j * (mass w.κ (start x) B - c.toll (c.r+j)) ≤
      game w (start x) B j (fun _ _ => 1) := by
  induction j generalizing B with
  | zero =>
    rw [game,run_zero,mul_one,Costs.down,Nat.cast_zero,zero_mul,sub_zero,one_mul]
    exact sub_le_self _ (c.toll_nn _)
  | succ j ih =>
    let M := mass w.κ (start x) B - c.toll (c.r+j.succ)
    have hstep := lesser w c x hx B hb.active (c.r+j)
    let F k z := mass w.κ (start x) (B.next k z) - c.toll (c.r+j)
    change (1-c.u)*M ≤ factor w * ∑ k, ∑ z ∈ outside P \ B.used, F k z at hstep
    have hpos : 0 ≤ c.down j := by linarith only [(c.limits j (by omega)).2.2]
    rw [game,run_succ]
    by_cases hm : 0 ≤ M
    · calc
        _ ≤ (1-c.u)*c.down j*M := mul_le_mul_of_nonneg_right
          (c.recurrence j (by omega)).2.2.2 hm
        _ ≤ c.down j * (factor w * ∑ k, ∑ z ∈ outside P \ B.used, F k z) := by
          linarith only [mul_le_mul_of_nonneg_left hstep hpos]
        _ = factor w * ∑ k, ∑ z ∈ outside P \ B.used, c.down j * F k z := by
          simp only [← mul_sum]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (factor_nn w)
          exact sum_le_sum fun k _ => sum_le_sum fun z hz => ih (hb.step k hz) (by omega)
    have ht (l : ℕ) (C : Path V) (b : Board V) :
        0 ≤ travel (outside P) (factor w) b (fun _ => 1) l C := by
      induction l generalizing C with
      | zero => exact zero_le_one
      | succ l h =>
        rw [travel]
        refine mul_nonneg (factor_nn w) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_)
        split
        · exact h _
        exact le_rfl
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (by linarith only [(c.limits (j+1) hj).2.2]) (le_of_not_ge hm))
      (mul_nonneg (factor_nn w) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun b _ => mul_nonneg (dens_nn _ _ _ b) (ht _ _ _)))

end
end Hexagon.Route.Path

end

section

namespace Hexagon.Early
open Real

set_option maxRecDepth 24576 in
theorem cap_size (n : ℕ) (hn : 0 < (n:ℝ)) (hL : 100000000 ≤ log n)
    (ha : 100000 ≤ log (log n)) :
    let L := log n
    100 ≤ cap L ∧ cap L ^ 8 ≤ (n:ℝ) ∧ 5*L^4*(6/cap L) ≤ 1/16 := by
  intro L
  change 100000000 ≤ L at hL
  have hl : 0 < L := by linarith only [hL]
  have hu : L^20 ≤ cap L := (cap_bounds n hn hl ha).1
  have hp : 0 < cap L := exp_pos _
  have h1 : 1 ≤ L := by linarith only [hL]
  have h5 : L^5 ≤ cap L := (pow_le_pow_right₀ h1 (by decide : 5 ≤ 20)).trans hu
  have h' : L^1 ≤ cap L := (pow_le_pow_right₀ h1 (by decide : 1 ≤ 5)).trans h5
  rw [pow_one] at h'
  refine ⟨by linarith only [h',hL],?_,?_⟩
  · rw [← log_le_log_iff (by positivity) hn,log_pow,Nat.cast_ofNat,cap,log_exp]
    change 8*(log L)^2 ≤ L
    linarith only [logs_small hl ha,sq_nonneg (log L)]
  · rw [← mul_div_assoc,div_le_iff₀ hp]
    rw [pow_succ L 4] at h5
    linarith only [h5,mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ L^4),
      show 0 ≤ L^4 by positivity]

variable {n i m : ℕ} {F T X : ℝ}

set_option maxRecDepth 24576 in
theorem fee {a B N : ℝ} (hn : 0 < N) (hF : 100 ≤ F) (ha : N/2 ≤ a)
    (hb : B ≤ 2*F) :
    1/F + ((N/F^2)*B/a + (1/F^2*sqrt N)^2/(N/F^2)) ≤ 6/F := by
  have hf : 0 < F := by linarith only [hF]
  have ha' : 0 < a := by linarith only [ha,hn]
  have h1 : N/F^2*B/a ≤ 4/F := calc
    _ ≤ N/F^2*(2*F)/a := by gcongr
    _ ≤ N/F^2*(2*F)/(N/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ha
    _ = _ := by field_simp; ring
  have h2 : (1/F^2*sqrt N)^2/(N/F^2) ≤ 1/F := calc
    _ = 1/F^2 := by rw [mul_pow,sq_sqrt hn.le]; field_simp
    _ ≤ _ := one_div_le_one_div_of_le hf (by nlinarith only [hF])
  calc
    _ ≤ 1/F+(4/F+1/F) := add_le_add le_rfl (add_le_add h1 h2)
    _ = _ := by ring

set_option maxRecDepth 24576 in
theorem rate {a b N : ℝ} (hn : 0 < N) (hF : 100 ≤ F) (hg : F^8 ≤ N)
    (ha : N/3 ≤ a) (hb : b ≤ 2*F) :
    b/a + 1/N + 1/F^5 ≤ (1/F^2)^2 := by
  have hf : 0 < F := by linarith only [hF]
  have h1 : b/a ≤ 6*F/N := calc
    _ ≤ 2*F/a := div_le_div_of_nonneg_right hb (by linarith only [ha,hn])
    _ ≤ 2*F/(N/3) := div_le_div_of_nonneg_left (by positivity) (by positivity) ha
    _ = _ := by ring
  have h2 : 6*F/N + 1/N ≤ 1/F^5 := by
    rw [← add_div,div_le_div_iff₀ hn (by positivity),one_mul]
    refine le_trans ?_ hg
    have hh : 6*F + 1 ≤ F^3 := by
      have h := pow_le_pow_right₀ (show 1 ≤ F by linarith only [hF]) (by decide : 2 ≤ 3)
      nlinarith only [h,hF]
    rw [show F^8 = F^3*F^5 by ring]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have h3 : 1/F^5 + 1/F^5 ≤ (1/F^2)^2 := by
    rw [← add_div,div_pow,one_pow,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show 2*2 = 4 by rfl]
    linarith only [mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ F^4),
      show 0 ≤ F^4 by positivity]
  exact (add_le_add (le_trans (add_le_add h1 le_rfl) h2) le_rfl).trans h3

set_option maxRecDepth 24576 in
theorem numeric (hn : (1000:ℝ) ≤ n) (hF : 100 ≤ F) (hg : F^8 ≤ (n:ℝ))
    (hi : i ≤ m) (hmn : (m:ℝ) ≤ 49/100*(n:ℝ)) (hmt : (m:ℝ) ≤ T-1)
    (hX : X^2 ≤ 1/F^13) :
    let B := (⌊F⌋₊:ℝ)+(n:ℝ)^((1:ℝ)+m-T)
    ((((⌊F⌋₊-i:ℕ):ℝ)+1)/(((n-i:ℕ):ℝ)-1)+(n:ℝ)^((m:ℝ)-T)+1/F^5 ≤ (1/F^2)^2) ∧
    X^2*B ≤ 1/F*(1/F^5)^2 ∧
    1/F + ((n:ℝ)/F^2*B/((n-i:ℕ):ℝ) + (1/F^2*sqrt n)^2/((n:ℝ)/F^2)) ≤ 6/F := by
  intro B
  have hn0 : 0 < (n:ℝ) := by linarith only [hn]
  have hn1 : 1 ≤ (n:ℝ) := by linarith only [hn]
  have hf : 0 < F := by linarith only [hF]
  have hmn' := (Nat.cast_le.mpr hi).trans hmn
  have hin : i ≤ n := Nat.cast_le.mp (show (i:ℝ) ≤ n by linarith only [hmn',hn])
  have hB : B ≤ 2*F := by
    have h := rpow_le_rpow_of_exponent_le hn1
      (show (1:ℝ)+m-T ≤ 0 by linarith only [hmt])
    rw [rpow_zero] at h
    unfold B
    linarith only [Nat.floor_le hf.le,h,hF]
  refine ⟨?_,?_,fee hn0 hF (by rw [Nat.cast_sub hin]; linarith only [hmn',hn]) hB⟩
  · have hp := rpow_le_rpow_of_exponent_le hn1 (show (m:ℝ)-T ≤ -1 by linarith only [hmt])
    rw [rpow_neg_one,← one_div] at hp
    refine le_trans (add_le_add (add_le_add le_rfl hp) le_rfl) (rate hn0 hF hg ?_ ?_)
    · rw [Nat.cast_sub hin]
      linarith only [hmn',hn]
    have hl : ((⌊F⌋₊-i:ℕ):ℝ) ≤ F :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hf.le)
    linarith only [hl,hF]
  · calc
      _ ≤ 1/F^13 * F^2 := mul_le_mul hX (hB.trans (by nlinarith only [hF]))
        (by unfold B; positivity) (by positivity)
      _ = _ := by field_simp

end Hexagon.Early

end

section

namespace HexPrefix
open Real Finset Equiv Law LowDegree WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (μ σ : Prob V) (j : Fin k)

omit [Fintype V] in
set_option maxRecDepth 24576 in
lemma pre_perm (X : Tuple V k) (b : Perm V) :
    pre (onTuple k b X) j = (pre X j).image b := by
  rw [pre,pre,image_image]
  rfl

set_option maxRecDepth 24576 in
lemma sum_perm (f : Finset V → ℝ) :
    (∑ X : Tuple V k, μ.E (fun b => f ((pre X j).image b))) =
      ∑ X : Tuple V k, f (pre X j) := by
  unfold Prob.E
  rw [sum_comm]
  have he (b : Perm V) :
      (∑ X, f ((pre X j).image b)) = ∑ X, f (pre X j) := by
    simp_rw [← pre_perm]
    exact Equiv.sum_comp (onTuple k b) (fun X => f (pre X j))
  simp only [← mul_sum,he,← sum_mul,μ.total,one_mul]

set_option maxRecDepth 24576 in
def Input (a : ℝ) :=
  (∑ X, μ.E (fun b => loss (Fintype.card V) (row μ (pre X j) b (X j)))) ≤
    size V k * (a * log (Fintype.card V))

structure Estimate (a : ℝ) where
  D : Extend V
  e : Finset V → ℝ
  nn : ∀ Y, 0 ≤ e Y
  small : ∑ X, e (pre X j)*(log (Fintype.card V)+1) ≤ size V k
  rows : ∀ X x, x ∉ pre X j →
    ∑ t, draw μ σ D (pre X j) t * loss (Fintype.card V) (trans μ t x)
      ≤ (a + e (pre X j)) * log (Fintype.card V)
  pair : ∀ X x z, x ≠ z → x ∉ pre X j → z ∉ pre X j →
    ∑ t, draw μ σ D (pre X j) t * collision (Fintype.card V) (trans μ t x) (trans μ t z)
      ≤ 4 + e (pre X j)

set_option maxRecDepth 24576 in
def actual {a : ℝ} (hin : Input μ j a) (E : Estimate μ σ j a) :
    View ((μ.thenP σ).thenP μ) j a (Tuple V k × Perm V) (Trial V) where
  X := Prod.fst
  w i := μ.w i.2
  p i := row μ (pre i.1 j) i.2 (i.1 j)
  h i := draw μ σ E.D ((pre i.1 j).image i.2)
  B _ := trans μ
  g i := output i.2
  e i := E.e ((pre i.1 j).image i.2)
  wn _ := μ.nonneg _
  wt := by simp only [Fintype.sum_prod_type,μ.total,sum_const,card_univ,nsmul_eq_mul,mul_one,size]
  pn _ _ := row_nn _ _ _ _ _
  pt _ := row_one _ _ _ _
  hn _ t := mul_nonneg (σ.nonneg _) (mul_nonneg (E.D.nn _ _) (μ.nonneg _))
  ht _ := draw_one _ _ _ _
  bn _ _ _ _ := row_nn _ _ _ _ _
  bu _ _ _ _ := row_le _ _ _ _ _
  en _ := E.nn _
  et := by
    rw [Fintype.sum_prod_type]
    exact (sum_perm μ j (fun y => E.e y * (log (Fintype.card V)+1))).trans_le E.small
  input := by rw [Fintype.sum_prod_type]; exact hin
  rows i x hx := by
    rw [← pre_perm]
    exact E.rows _ x (by rw [pre_perm]; exact row_outside _ _ _ (pre_next _ _) hx)
  pair i x z hne hx hz := by
    rw [← pre_perm]
    exact E.pair _ x z hne (by rw [pre_perm]; exact row_outside _ _ _ (pre_next _ _) hx)
      (by rw [pre_perm]; exact row_outside _ _ _ (pre_next _ _) hz)
  split f hf := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun X _ => split_product μ σ E.D X j (f X) (hf X)

set_option maxRecDepth 24576 in
theorem of_estimates {S : Finset (Perm V)} {R : ℕ} {η T : ℝ}
    (hμ : μ.Supported S R) (hσ : σ.Supported S R)
    (h : ∀ i : Fin k, Input μ i (rate η T i.val) ∧
      Nonempty (Estimate μ σ i (rate η T i.val))) :
    ∃ ν : Prob V, ν.Supported S (3*R) ∧ Product ν k η T := by
  refine ⟨(μ.thenP σ).thenP μ,?_,?_⟩
  · rw [show 3*R = R+R+R by omega]
    exact (hμ.thenP hσ).thenP hμ
  · intro i
    obtain ⟨hi,⟨E⟩⟩ := h i
    exact ⟨Tuple V k × Perm V,Trial V,inferInstance,inferInstance,⟨actual μ σ i hi E⟩⟩

end
end HexPrefix

end

section

namespace HexPrefix
open Real Equiv LowDegree Finset Law WordBall MatrixTransfer
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i : ℕ}

set_option maxRecDepth 24576 in
def fill (V : Type) [Fintype V] [DecidableEq V] {i m : ℕ}
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) : Extend V where
  d Y q := if Y.card = i then
       (if q.card = m ∧ Y ⊆ q then 1 / ((Fintype.card V-i).choose (m-i):ℝ) else 0)
    else if Y = q then 1 else 0
  nn _ _ := by split_ifs <;> positivity
  one Y := by
    by_cases hy : Y.card = i
    · have he : (univ.filter fun q : Finset V => q.card = m ∧ Y ⊆ q) =
          ((univ : Finset V).powersetCard m).filter (fun q => Y ⊆ q) := by
        ext q
        simp only [mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
      have hp : 0 < ((Fintype.card V-i).choose (m-i):ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      simp only [hy,↓reduceIte]
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,SupersetMap.count_supersets hi
        (⟨Y,hy⟩ : Layer V i),mul_div_cancel₀ _ hp.ne']
    · simp [hy]
  sub Y q h := by
    by_cases e : Y ⊆ q
    · exact e
    have he : Y ≠ q := fun h => e h.subset
    simp [e,he] at h

variable (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (D : Extend V) (σ : Prob V) (F : Finset V → V → V → ℝ)

set_option maxRecDepth 24576 in
lemma fill_card {Y q : Finset V} (hy : Y.card = i) (h : (fill V hi hm).d Y q ≠ 0) : q.card = m := by
  by_contra he
  simp [fill,hy,he] at h

set_option maxRecDepth 24576 in
lemma sum_fill {Y : Finset V} (hy : Y.card = i) (f : Finset V → ℝ) :
    (∑ q, (fill V hi hm).d Y q * f q) =
      1 / ((Fintype.card V-i).choose (m-i):ℝ) *
      ∑ Q : Layer V m, if Y ⊆ Q.val then f Q.val else 0 := by
  rw [mul_sum]
  let U := univ.filter fun q : Finset V => q.card = m
  refine Eq.trans (b := ∑ q ∈ U, (fill V hi hm).d Y q * f q) ?_ ?_
  · symm
    apply sum_subset (subset_univ _)
    intro q _ hq
    have he : q.card ≠ m := fun e => hq (mem_filter.mpr ⟨mem_univ _,e⟩)
    simp [fill,hy,he]
  symm
  refine sum_bij (fun Q _ => Q.val) (fun Q _ => mem_filter.mpr ⟨mem_univ _,Q.property⟩)
    (fun _ _ _ _ he => Subtype.ext he)
    (fun q h => ⟨⟨q,(mem_filter.mp h).2⟩,mem_univ _,rfl⟩) ?_
  intro Q _
  simp only [fill,hy,Q.property,↓reduceIte,true_and]
  split <;> simp

set_option maxRecDepth 24576 in
lemma fill_move (h : Perm V) (Y q : Finset V) :
    (fill V hi hm).d (Y.image h) (q.image h) = (fill V hi hm).d Y q := by
  have he : Y.image h ⊆ q.image h ↔ Y ⊆ q := by
    refine ⟨fun h₀ y hy => ?_,fun h₀ z hz => ?_⟩
    · obtain ⟨u,hu,hu'⟩ := mem_image.mp (h₀ (mem_image_of_mem h hy))
      exact h.injective hu' ▸ hu
    · obtain ⟨u,hu,hu'⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨u,h₀ hu,hu'⟩
  have hq : Y.image h = q.image h ↔ Y = q := by
    refine ⟨fun e => Subset.antisymm (he.mp e.le) ?_,fun e => by rw [e]⟩
    intro y hy
    obtain ⟨u,hu,hu'⟩ := mem_image.mp (e.ge (mem_image_of_mem h hy))
    exact h.injective hu' ▸ hu
  simp only [fill,card_image_of_injective _ h.injective,he,hq]

set_option maxRecDepth 24576 in
def avgRel (Y : Finset V) (x z : V) :=
  σ.E (fun h => ∑ q, D.d (Y.image h) q * F q (h x) (h z))

set_option maxRecDepth 24576 in
def fields (F : Finset V → V → V → ℝ) (m : ℕ) : Rows (Entry V m 1) :=
  WithLp.toLp 2 fun e => F e.1.val (e.2.1 0) (e.2.2 0)

set_option maxRecDepth 24576 in
theorem avg_entry (P : Tuple V i) (x z : V) :
    avgRel (fill V hi hm) σ F (univ.image P) x z =
      relabel i σ.w (fields F m) (index P, single x, single z) := by
  rw [avgRel,Prob.E,relabel,walk_apply]
  refine sum_congr rfl fun h _ => congrArg (σ.w h * ·) ?_
  change _ = 1 / ((Fintype.card V-i).choose (m-i):ℝ) *
    ∑ Q : Layer V m, if (onLayer i h (index P)).val ⊆ Q.val then F Q.val (h x) (h z) else 0
  have hh : (onLayer i h (index P)).val = (univ.image P).image h := by
    change h.finsetCongr (index P).val = _
    rw [index_val,Equiv.finsetCongr_apply,map_eq_image]
    rfl
  rw [hh]
  exact sum_fill hi hm (by rw [card_image_of_injective _ h.injective,
    card_image_of_injective _ P.injective,card_univ,Fintype.card_fin]) _

set_option maxRecDepth 24576 in
lemma fill_samples (Y : Finset V) (h : Perm V) (f : Finset V → ℝ) :
    (∑ q, (fill V hi hm).d (Y.image h) q * f q) =
    ∑ q, (fill V hi hm).d Y q * f (q.image h) := by
  refine (Equiv.sum_comp h.finsetCongr
    (fun q => (fill V hi hm).d (Y.image h) q * f q)).symm.trans ?_
  refine sum_congr rfl fun q _ => ?_
  rw [Equiv.finsetCongr_apply,map_eq_image]
  exact congrArg (· * f (q.image h)) (fill_move hi hm h Y q)

set_option maxRecDepth 24576 in
lemma avg_swap {Y : Finset V} {x z : V} (b : Perm V) (hb : Y.image b = Y) :
    avgRel D (Prob.unif V) F Y (b x) (b z) = avgRel D (Prob.unif V) F Y x z := by
  unfold avgRel
  let f (h : Perm V) := ∑ q, D.d (Y.image h) q * F q (h x) (h z)
  refine Eq.trans (b := (Prob.unif V).E (fun h => f (h*b))) ?_ ?_
  · apply congr_E
    intro h _
    have he : Y.image (h*b) = Y.image h := by
      rw [show Y.image (h*b) = (Y.image b).image h by rw [image_image]; rfl,hb]
    unfold f
    rw [he]
    rfl
  · simp only [Prob.E,Prob.unif,uniformWeight,← mul_sum]
    exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulRight b) f)

variable (μ : Prob V)

set_option maxRecDepth 24576 in
lemma col_one (q : Finset V) (g : Perm V) (y : V) : ∑ x, row μ q g x y = 1 := by
  unfold row
  rw [sum_comm]
  have he (a : Perm V) : (∑ x, if a x = y then (fresh μ q g).w a else 0) = (fresh μ q g).w a := by
    rw [Equiv.sum_comp a (fun z => if z = y then (fresh μ q g).w a else 0)]
    simp
  simp only [he,Prob.total]

set_option maxRecDepth 24576 in
def overlap (q : Finset V) (g : Perm V) (x z : V) :=
  ∑ y, row μ q g x y * row μ q g z y

set_option maxRecDepth 24576 in
lemma overlap_nn (q : Finset V) (g : Perm V) (x z : V) : 0 ≤ overlap μ q g x z :=
  sum_nonneg fun _ _ => mul_nonneg (row_nn _ _ _ _ _) (row_nn _ _ _ _ _)

set_option maxRecDepth 24576 in
lemma overlap_one (q : Finset V) (g : Perm V) (x : V) : ∑ z, overlap μ q g x z = 1 := by
  unfold overlap
  rw [sum_comm]
  simp only [← mul_sum,col_one,mul_one,row_one]

set_option maxRecDepth 24576 in
def G (q : Finset V) (x z : V) := μ.E (fun g => overlap μ q g x z)
set_option maxRecDepth 24576 in
def J (q : Finset V) (x _z : V) :=
  μ.E (fun g => loss (Fintype.card V) (row μ q g x) / log (Fintype.card V))

set_option maxRecDepth 24576 in
lemma G_nn (q : Finset V) (x z : V) : 0 ≤ G μ q x z :=
  sum_nonneg fun g _ => mul_nonneg (μ.nonneg g) (overlap_nn _ _ _ _ _)

set_option maxRecDepth 24576 in
lemma G_one (q : Finset V) (x : V) : ∑ z, G μ q x z = 1 := by
  unfold G Prob.E
  rw [sum_comm]
  simp only [← mul_sum,overlap_one,mul_one,μ.total]

set_option maxRecDepth 24576 in
lemma G_le (q : Finset V) (x z : V) : G μ q x z ≤ 1 :=
  (single_le_sum (fun y _ => G_nn μ q x y) (mem_univ z)).trans_eq (G_one μ q x)

set_option maxRecDepth 24576 in
lemma J_nn (hn : 1 < (Fintype.card V:ℝ)) (q : Finset V) (x z : V) : 0 ≤ J μ q x z :=
  sum_nonneg fun g _ => mul_nonneg (μ.nonneg g)
    (div_nonneg (sum_nonneg fun _ _ => mul_nonneg (row_nn _ _ _ _ _) (excess_nonneg _ _))
      (log_pos hn).le)

set_option maxRecDepth 24576 in
lemma J_le (hn : 1 < (Fintype.card V:ℝ)) (q : Finset V) (x z : V) : J μ q x z ≤ 1 := by
  refine le_trans ?_ (μ.E_const 1).le
  exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ((div_le_one (log_pos hn)).mpr
    (loss_le hn (row_nn μ q g x) (row_one μ q g x))) (μ.nonneg g)

set_option maxRecDepth 24576 in
lemma G_draw (Y : Finset V) (x z : V) :
    (∑ t, draw μ σ D Y t * collision (Fintype.card V) (trans μ t x) (trans μ t z)) =
    Fintype.card V * avgRel D σ (G μ) Y x z := by
  rw [draw_sum]
  simp only [avgRel,G,collision,overlap,trans,Prob.E,mul_sum]
  exact sum_congr rfl fun h _ => sum_congr rfl fun q _ => sum_congr rfl fun g _ =>
    sum_congr rfl fun y _ => by ring

set_option maxRecDepth 24576 in
lemma J_draw (hn : 1 < (Fintype.card V:ℝ)) (Y : Finset V) (x : V) :
    (∑ t, draw μ σ D Y t * loss (Fintype.card V) (trans μ t x)) =
    avgRel D σ (J μ) Y x x * log (Fintype.card V) := by
  rw [draw_sum]
  simp only [avgRel,J,Prob.E,← mul_div_assoc,← sum_div,div_mul_cancel₀ _ (log_pos hn).ne']
  rfl

end
end HexPrefix

end

section

namespace HexPrefix
open Real Finset Equiv Law LowDegree BabaiDiameter.Complement WordBall Eleven Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : Prob V} {S : Finset (Perm V)}
    {R i : ℕ} {P : Tuple V i} {α : ℝ}

set_option maxRecDepth 24576 in
lemma fresh_eq {q : Finset V} {g b : Perm V} (hg : p.w g ≠ 0)
    (hb : same q g b) : fresh p q g = fresh p q b := by
  have he (u : Perm V) : same q g u ↔ same q b u :=
    ⟨fun h x hx => (hb x hx).symm.trans (h x hx),fun h x hx => (hb x hx).trans (h x hx)⟩
  have ht : part p q g = part p q b := by simp only [part,he]
  have hp : 0 < part p q g := part_pos p q g (lt_of_le_of_ne (p.nonneg g) hg.symm)
  apply Prob.ext
  intro u
  simp only [fresh,← ht,hp,he,↓reduceIte]

set_option maxRecDepth 24576 in
def points (P : Tuple V i) := univ.image P

set_option maxRecDepth 24576 in
def logWeight (p : Prob V) (P : Tuple V i) (g : Perm V) (x y : V) :=
  excess (Fintype.card V) (row p (points P) g x y) / log (Fintype.card V)

set_option maxRecDepth 24576 in
def grade (p : Prob V) (P : Tuple V i) (g : Perm V) :=
  ∑ x ∈ outside P, logWeight p P g x (g x)

set_option maxRecDepth 24576 in
def meanLoss (p : Prob V) (P : Tuple V i) :=
  ∑ x ∈ outside P, p.E (fun g => loss (Fintype.card V) (row p (points P) g x))

variable (hn : 1 < (Fintype.card V:ℝ))

include hn in
set_option maxRecDepth 24576 in
lemma weight_range (p : Prob V) (P : Tuple V i) (g : Perm V) (x y : V) :
    0 ≤ logWeight p P g x y ∧ logWeight p P g x y ≤ 1 := by
  have hl := log_pos hn
  exact ⟨div_nonneg (excess_nonneg _ _) hl.le,
    (div_le_one hl).mpr (excess_le hn (row_nn _ _ _ _ _) (row_le _ _ _ _ _))⟩

include hn in
set_option maxRecDepth 24576 in
lemma weight_sum (p : Prob V) (P : Tuple V i) (g : Perm V) (x : V) :
    ∑ y, exp (log (Fintype.card V) * logWeight p P g x y) ≤ 2*(Fintype.card V:ℝ) := by
  let n := (Fintype.card V:ℝ)
  have he (y : V) : exp (log (Fintype.card V) * logWeight p P g x y) ≤
      1 + n*row p (points P) g x y := by
    let a := n*row p (points P) g x y
    have ha := mul_nonneg (zero_lt_one.trans hn).le (row_nn p (points P) g x y)
    unfold logWeight
    rw [mul_div_cancel₀ _ (log_pos hn).ne']
    change exp (max 0 (log a)) ≤ 1+a
    rcases le_total (log a) 0 with h|h
    · rw [max_eq_left h,exp_zero]; exact le_add_of_nonneg_right ha
    · rw [max_eq_right h]
      rcases ha.eq_or_lt with e|e
      · change 0 = a at e
        rw [← e,log_zero,exp_zero,add_zero]
      · rw [exp_log e]; exact le_add_of_nonneg_left zero_le_one
  refine (sum_le_sum (s := univ) fun y _ => he y).trans_eq ?_
  unfold n
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,row_one,mul_one,two_mul]

set_option maxRecDepth 24576 in
lemma weight_identity (p : Prob V) (P : Tuple V i) (x : V) :
    p.E (fun g => logWeight p P g x (g x)) =
      p.E (fun g => loss (Fintype.card V) (row p (points P) g x)) / log (Fintype.card V) := by
  let L := log (Fintype.card V)
  have he (g : Perm V) (hg : p.w g ≠ 0) :
      (fresh p (points P) g).E (fun b => logWeight p P b x (b x)) =
      loss (Fintype.card V) (row p (points P) g x) / L := by
    calc
      _ = (fresh p (points P) g).E (fun b => logWeight p P g x (b x)) := by
        apply congr_E
        intro b hb
        unfold logWeight row
        rw [fresh_eq hg (fresh_same p (points P) g b hb)]
      _ = _ := by
        rw [← row_sum p (points P) g x (logWeight p P g x)]
        simp only [loss,phi,logWeight,L,← mul_div_assoc,← sum_div]
  rw [resample p (points P)]
  refine (congr_E p _ _ he).trans ?_
  simp only [Prob.E,← mul_div_assoc,← sum_div,L]

set_option maxRecDepth 24576 in
lemma mean_identity (p : Prob V) (P : Tuple V i) :
    p.E (grade p P) = meanLoss p P / log (Fintype.card V) := by
  unfold grade Prob.E
  simp only [mul_sum]
  rw [sum_comm]
  unfold meanLoss
  rw [sum_div]
  exact sum_congr rfl fun x _ => weight_identity p P x

set_option maxRecDepth 24576 in
lemma average_ball (S : Finset (Perm V)) (R : ℕ) (f : Perm V → ℝ) :
    (ballLaw S R).E f = ((ball S R).card:ℝ)⁻¹ * ∑ g ∈ ball S R, f g := by
  simp only [Prob.E,ballLaw,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]

include hn in
set_option maxRecDepth 24576 in
lemma large_grade (hα : 0 ≤ α) (hN : 0 < ((outside P).card:ℝ)) (H : 2*α*log (Fintype.card V)*(outside P).card <
      meanLoss (ballLaw S R) P) :
    α*(ball S R).card ≤
      (((ball S R).filter fun g => α*(outside P).card ≤ grade (ballLaw S R) P g).card:ℝ) := by
  let A := ball S R
  let f := grade (ballLaw S R) P
  let N := ((outside P).card:ℝ)
  have h₁ : 2*α*N < (ballLaw S R).E f := by
    unfold f
    rw [mean_identity,lt_div_iff₀ (log_pos hn)]
    unfold N
    linarith only [H]
  rw [average_ball] at h₁
  have hp : 0 < ((ball S R).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem _ _⟩)
  have h₂ := (lt_inv_mul_iff₀ hp).mp h₁
  have hh (g : Perm V) : f g ≤ α*N + (if α*N ≤ f g then N else 0) := by
    split
    · have hu : f g ≤ N :=
        (sum_le_sum (s := outside P) fun x _ =>
          (weight_range hn (ballLaw S R) P g x (g x)).2).trans_eq
            (by rw [sum_const,nsmul_eq_mul,mul_one])
      exact hu.trans (le_add_of_nonneg_left (by positivity))
    · rename_i h
      rw [add_zero]
      exact le_of_not_ge h
  have ht := sum_le_sum (s := A) fun g _ => hh g
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
  change α*A.card ≤ ((A.filter (fun g => α*N ≤ f g)).card:ℝ)
  apply le_of_mul_le_mul_right _ (show 0 < N from hN)
  unfold A at *
  linarith only [ht,h₂]

set_option maxRecDepth 24576 in
theorem class_pick (H : Finset (Perm V)) (hs : H ⊆ ball S R) (hh : α*(ball S R).card ≤ H.card)
    (P : Tuple V i) (hα : 0 < α) :
    ∃ b ∈ H, ∃ F : Finset (Perm V), F ⊆ H ∧
      (∀ g ∈ F, onTuple i g P = onTuple i b P) ∧
      α*(ball S R).card ≤ (imagesOf S R P).card * (F.card:ℝ) := by
  let Y := imagesOf S R P
  let f (g : Perm V) := onTuple i g P
  let G (y : Tuple V i) := H.filter (fun g => f g = y)
  have hY : Y.Nonempty := ⟨_,mem_image.mpr ⟨_,WordBall.one_mem S R,rfl⟩⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_image Y (fun y => (G y).card) hY
  have he : ∑ y ∈ Y, (G y).card = H.card := by
    unfold G
    rw [sum_card_fiberwise_eq_card_filter H Y f,filter_eq_self.mpr]
    exact fun g hg => mem_image.mpr ⟨g,hs hg,rfl⟩
  have hb : H.card ≤ Y.card * (G z).card := by
    rw [← he,← smul_eq_mul,← sum_const]
    exact sum_le_sum hmax
  have ht : α*(ball S R).card ≤ (Y.card:ℝ)*(G z).card := hh.trans (by exact_mod_cast hb)
  have hp : 0 < (ball S R).card := card_pos.mpr ⟨_,WordBall.one_mem _ _⟩
  have hn : 0 < (G z).card := by
    have h := lt_of_lt_of_le (mul_pos hα (Nat.cast_pos.mpr hp)) ht
    exact Nat.cast_pos.mp (pos_of_mul_pos_right h (Nat.cast_nonneg _))
  obtain ⟨b,hb'⟩ := card_pos.mp hn
  exact ⟨b,(mem_filter.mp hb').1,G z,filter_subset _ _,fun g hg =>
    (mem_filter.mp hg).2.trans (mem_filter.mp hb').2.symm,ht⟩

end
end HexPrefix

namespace HexPrefix
open Real Finset Equiv Law LowDegree BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k i m : ℕ}

set_option maxRecDepth 24576 in
def first (X : Tuple V k) (j : Fin k) : Tuple V j.val :=
  (Fin.castLEEmb j.isLt.le).trans X

omit [Fintype V] in
set_option maxRecDepth 24576 in
lemma first_set (X : Tuple V k) (j : Fin k) :
    univ.image (first X j) = pre X j := by
  ext x
  simp only [pre,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨Fin.castLE j.isLt.le i,i.isLt,rfl⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i.val,h⟩,rfl⟩

set_option maxRecDepth 24576 in
lemma size_pos (hk : k ≤ Fintype.card V) : 0 < size V k := by
  have h : Nonempty (Tuple V k) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hk)
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h)

set_option maxRecDepth 24576 in
def av (f : Tuple V k → ℝ) := (size V k)⁻¹ * ∑ X, f X

set_option maxRecDepth 24576 in
lemma av_unif (X : Tuple V k) (f : Tuple V k → ℝ) :
    (Prob.unif V).E (fun g => f (onTuple k g X)) = av f := by
  rw [Prob.E_unif,← mul_sum]
  rfl

set_option maxRecDepth 24576 in
lemma av_prefix (hk : k ≤ Fintype.card V) (j : Fin k) (f : Tuple V j.val → ℝ) :
    av (fun X => f (first X j)) = av f := by
  obtain ⟨X⟩ : Nonempty (Tuple V k) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hk)
  rw [← av_unif X,← av_unif (first X j)]
  rfl

set_option maxRecDepth 24576 in
lemma unif_right (b : Perm V) (f : Perm V → ℝ) :
    (Prob.unif V).E (fun g => f (g*b)) = (Prob.unif V).E f := by
  simp only [Prob.E,Prob.unif,uniformWeight,← mul_sum]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulRight b) f)

set_option maxRecDepth 24576 in
lemma av_swap (X : Tuple V k) (j : Fin k) (x : V) (hx : x ∈ outside (first X j))
    (f : Tuple V j.val → V → ℝ) :
    (Prob.unif V).E (fun g => f (onTuple _ g (first X j)) (g x)) =
      av (fun Y => f (first Y j) (Y j)) := by
  have hnext : X j ∈ outside (first X j) := by
    rw [outside,first_set,mem_compl]
    exact pre_next _ _
  let b := swap (X j) x
  rw [← av_unif X,← unif_right b (fun g => f (first (onTuple k g X) j) (onTuple k g X j))]
  apply congr_E
  intro g _
  have He : onTuple j.val (g*b) (first X j) = onTuple j.val g (first X j) := by
    refine Function.Embedding.ext fun i => ?_
    change g (b (first X j i)) = g _
    rw [show b (first X j i) = first X j i from swap_apply_of_ne_of_ne
      (mem_outside.mp hnext i).symm (mem_outside.mp hx i).symm]
    rfl
  change _ = f (onTuple j.val (g*b) (first X j)) (g (b (X j)))
  rw [He,show b (X j) = x from swap_apply_left _ _]

set_option maxRecDepth 24576 in
lemma outside_perm (P : Tuple V i) (g : Perm V) :
    outside (onTuple _ g P) = (outside P).image g := by
  ext x
  rw [mem_image,mem_outside]
  constructor
  · intro hx
    refine ⟨g.symm x,mem_outside.mpr ?_,g.apply_symm_apply _⟩
    intro j he
    exact hx j (show x = g (P j) from g.symm_apply_eq.mp he)
  · rintro ⟨y,hy,rfl⟩ j he
    exact mem_outside.mp hy j (g.injective he)

set_option maxRecDepth 24576 in
theorem av_next (hk : k ≤ Fintype.card V) (j : Fin k) (f : Tuple V j.val → V → ℝ) :
    ((Fintype.card V-j.val:ℕ):ℝ) * av (fun X => f (first X j) (X j)) =
      av (fun P => ∑ x ∈ outside P, f P x) := by
  obtain ⟨X⟩ : Nonempty (Tuple V k) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hk)
  let P := first X j
  have he : (outside P).card = Fintype.card V - j.val := by
    rw [← Fintype.card_coe,Complement.card]
  rw [← he,← nsmul_eq_mul,← sum_const,← av_unif P]
  refine Eq.trans (sum_congr rfl fun x hx => (av_swap X j x hx f).symm) ?_
  have hm (g : Perm V) :
      (∑ x ∈ outside (onTuple j.val g P), f (onTuple j.val g P) x) =
      ∑ x ∈ outside P, f (onTuple j.val g P) (g x) := by
    rw [outside_perm,sum_image]
    exact fun _ _ _ _ h => g.injective h
  simp only [hm,Prob.E,mul_sum]
  rw [sum_comm]

end
end HexPrefix

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

open Start Real
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

variable {ξ ν : Prob V} {i ℓ : ℕ} {m D : ℝ}

set_option maxRecDepth 24576 in
theorem Built.step [Nonempty V] {S : Scheme V}
    (b : Built S ξ ν ℓ i (tolerance m) t)
    (h : Quality A (tolerance m) d ξ ν) (hj : Fintype.card J = ℓ*16)
    (hn : 100 ≤ Fintype.card V) (hξ : Close ξ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m) (ht : 1 ≤ t) (hd : 2 ≤ d) :
    Built (advance S A) ξ ν ℓ (i+1) (tolerance m) (t*d) := by
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht' : 0 ≤ t := by linarith
  have hd' : 0 ≤ d := by linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change Fintype.card (S.K ⊕ J) = _
    rw [Fintype.card_sum,b.labels,hj]
    ring
  · intro j
    change ((nb (S.U j.1) (A j.2)).card:ℝ) ≤ _
    exact (nb_size _ (h.row j.2)).trans (mul_le_mul_of_nonneg_right (b.size j.1) hd')
  · intro x
    exact (Block.point S (by positivity : 0 ≤ t/(Fintype.card V:ℝ)) b.point h.col x).trans_eq (by ring)
  · exact err_step hp hd' ht' b.low h.low (transfer S b.point h.row ξ)
  · exact err_step hp hd' ht' b.high h.high (transfer S b.point h.row ν)
  · exact loss_step hp hd b.mean (b.low.trans (err_small hm hi ht'))
      (gain h hn (by linarith) ht (tolerance_pos hm).le hξ S b.size)

set_option maxRecDepth 24576 in
theorem run (hn : 10^16 ≤ Fintype.card V) (hl : 1 ≤ ℓ) (hd : 1 ≤ D)
    (hξ : Strong ξ 6) (he : m = scale (log (Fintype.card V)) (ℓ+1))
    (hA : ∀ q : ℕ, 2 ≤ q → q ≤ 2^ℓ →
      ∃ A : (J → V) → Finset (V × V), Quality A (tolerance m) (q*D) ξ ν)
    (hj : Fintype.card J = ℓ*16) :
    ∃ (S : Scheme V) (i : ℕ) (t : ℝ), (i:ℝ) ≤ 5*m ∧ 1 ≤ t ∧
      t ≤ (Fintype.card V:ℝ)/10^9 ∧ (Fintype.card V:ℝ)/10^10 ≤ t*D ∧
      Built S ξ ν ℓ i (tolerance m) t := by
  have h₀ : 0 < Fintype.card V := by omega
  have hp : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card V from h₀)
  have : Nonempty V := Fintype.card_pos_iff.mp h₀
  have hh : Close ξ 6 ((Fintype.card V:ℝ)^(-50:ℝ)) := fun x y =>
    (hξ 6 le_rfl x y).trans (rpow_le_rpow_of_exponent_le hp (by norm_num))
  have hm : 1 ≤ m := by
    rw [he]
    exact le_add_of_nonneg_right (div_nonneg (log_nonneg hp) (Nat.cast_nonneg _))
  let P (j : ℕ) (r : ℝ) := ∃ S : Scheme V, Built S ξ ν ℓ j (tolerance m) r
  have hP : P 0 1 := ⟨_,start ℓ h₀⟩
  have hs (i : ℕ) (t : ℝ) (hi : (i:ℝ)+1 ≤ 5*scale (log (Fintype.card V)) (ℓ+1))
      (ht : 1 ≤ t) (h : P i t) (q : ℕ) (hq : 2 ≤ q) (hq' : q ≤ 2^ℓ)
      (_ : t*(q*D) ≤ (Fintype.card V:ℝ)/10^9) : P (i+1) (t*(q*D)) := by
    obtain ⟨S,b⟩ := h
    obtain ⟨A,ha⟩ := hA q hq hq'
    have hq₀ : 2 ≤ (q:ℝ) := by exact_mod_cast hq
    rw [← he] at hi
    exact ⟨_,b.step ha hj (by omega) hh hm (by linarith only [hi]) ht
      (hq₀.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hd))⟩
  obtain ⟨i,t,hi,ht,hu,hd',S,hS⟩ := schedule hn hl hd P hP hs
  rw [← he] at hi
  exact ⟨S,i,t,hi,ht,hu,hd',hS⟩

end
end Hexagon.Block

end

section

namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

open Start Real
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

structure Target (S : Scheme V) (ξ ν : Prob V) (t θ : ℝ) : Prop where
  labels : (Fintype.card S.K:ℝ) ≤ 10^25*log (Fintype.card V)
  size : ∀ j, ((S.U j).card:ℝ) ≤ t
  mean : t-amount S ≤ t/10^6
  low : S.transport ξ ≤ t/10^1500
  high : S.transport ν ≤ t/10^1500
  h₁ : 1 ≤ t
  h₂ : t ≤ (Fintype.card V:ℝ)/10^9
  θ₀ : 0 < θ
  θ₁ : θ ≤ 1/2
  scale : 1/10^12 ≤ t*θ

variable {m L : ℝ} {ℓ i : ℕ}

set_option maxRecDepth 24576 in
lemma times_small (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m) :
    tolerance m*i ≤ 5/10^200 := by
  have h₀ : tolerance m*m ≤ 1/10^200 := by
    rw [← tolerance_upper hm]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 4))
      (tolerance_pos hm).le
  linarith only [h₀,mul_le_mul_of_nonneg_left hi (tolerance_pos hm).le]

set_option maxRecDepth 24576 in
lemma transport_price (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m) (ht : 1 ≤ t) :
    err i (tolerance m) t ≤ t/10^1500 := by
  have h₁ := times_small hm hi
  have hp := tolerance_pos hm
  have h₂ : tolerance m^8 ≤ (1/10^200:ℝ)^8 := pow_le_pow_left₀ hp.le (tiny hm) _
  have h₃ : 1000*(tolerance m*i)*tolerance m^8 ≤ (1:ℝ)/10^1500 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 1000))
      h₂ (by positivity) (by norm_num)).trans ?_
    refine (mul_le_of_le_one_left (by positivity) (by norm_num : (1000:ℝ)*(5/10^200) ≤ 1)).trans ?_
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  unfold err
  calc
    _ = (1000*(tolerance m*i)*tolerance m^8)*t := by ring
    _ ≤ ((1:ℝ)/10^1500)*t := mul_le_mul_of_nonneg_right h₃ (by linarith)
    _ = _ := by rw [div_mul_eq_mul_div,one_mul]

set_option maxRecDepth 24576 in
lemma mean_price {n : ℝ} (hn : 0 < n) (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m)
    (ht : 1 ≤ t) (hu : t ≤ n/10^9) :
    loss n i (tolerance m) t ≤ t/10^6 := by
  have h₀ : 0 ≤ t := by linarith
  have h₁ : t^2/n ≤ t/10^9 := by
    rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_right hu h₀]
  unfold loss
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right (times_small hm hi) h₀,h₁,h₀]

set_option maxRecDepth 24576 in
lemma labels_price (_hl : 1 ≤ L) (hk : (ℓ:ℝ)+1 ≤ 10^21*L)
    (hi : (i:ℝ) ≤ 5*scale L (ℓ+1)) :
    1+(i:ℝ)*(ℓ*16) ≤ 10^25*L := by
  unfold scale at hi
  push_cast at hi
  have h₀ := mul_le_mul_of_nonneg_right hi (show 0 ≤ (ℓ:ℝ)+1 by positivity)
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity)] at h₀
  linarith only [h₀,hk,_hl,Nat.cast_nonneg (α:=ℝ) i]

set_option maxRecDepth 24576 in
theorem finish {S : Scheme V} {ξ ν : Prob V}
    (hn : 0 < Fintype.card V) (hL : 1 ≤ log (Fintype.card V))
    (hk : (ℓ:ℝ)+1 ≤ 10^21*log (Fintype.card V))
    (hm : 1 ≤ m) (he : m = scale (log (Fintype.card V)) (ℓ+1))
    (b : Built S ξ ν ℓ i (tolerance m) t) (hi : (i:ℝ) ≤ 5*m)
    (ht : 1 ≤ t) (hu : t ≤ (Fintype.card V:ℝ)/10^9)
    (hd : 0 ≤ d) (hd' : 2*d ≤ Fintype.card V)
    (hh : (Fintype.card V:ℝ)/10^10 ≤ t*((1+tolerance m)*d)) :
    Target S ξ ν t (d/Fintype.card V) := by
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr hn
  have ht' : 0 < t := by linarith
  have h₁ : (Fintype.card V:ℝ)/10^10 ≤ t*(2*d) :=
    hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith only [tiny hm]) hd) ht'.le)
  have h₂ : 0 < d := by
    by_contra! hl
    linarith only [hp,h₁,mul_nonpos_of_nonneg_of_nonpos ht'.le hl]
  refine ⟨?_,b.size,?_,b.low.trans (transport_price hm hi ht),
    b.high.trans (transport_price hm hi ht),ht,hu,by positivity,?_,?_⟩
  · rw [b.labels]
    push_cast
    exact labels_price hL hk (by rwa [← he])
  · linarith only [b.mean,mean_price hp hm hi ht hu]
  · rw [div_le_iff₀ hp]
    linarith only [hd']
  · rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith only [h₁,hp]

end
end Hexagon.Block

end

section

namespace Hexagon.Start
open Finset LowDegree WordBall Law Five Four Function
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

set_option maxRecDepth 24576 in
def pack (u : Fin ℓ → V) (z x : V) : Fin (ℓ+2) → V := Fin.cons z (Fin.cons x u)

set_option maxRecDepth 24576 in
def graph (F : Finset (Tuple V (ℓ+2))) (u : Fin ℓ → V) (z x : V) :=
  bit (lists F) (pack u z x)

set_option maxRecDepth 24576 in
def sites (ℓ : ℕ) (i : Fin ℓ) : Fin (ℓ+1) ↪ Fin (ℓ+2) := line i.succ.succ

set_option maxRecDepth 24576 in
def edges (E : Finset (Tuple V (ℓ+2))) (a : ℝ) : Finset (Tuple V (ℓ+2)) :=
  cleaned E a (line 0) (line (Fin.succ 0)) (sites ℓ)

set_option maxRecDepth 24576 in
def goodEdge (E : Finset (Tuple V (ℓ+2))) (a : ℝ) (i : Fin ℓ) :=
  graph (marked E (edges E a) a i.succ.succ)

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 24576 in
lemma pack_zero (u : Fin ℓ → V) (z x v : V) :
    update (pack u z x) 0 v = pack u v x := by
  unfold pack
  rw [Fin.update_cons_zero]

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 24576 in
lemma pack_one (u : Fin ℓ → V) (z x v : V) :
    update (pack u z x) (Fin.succ 0) v = pack u z v := by
  unfold pack
  rw [← Fin.cons_update,Fin.update_cons_zero]

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 24576 in
lemma pack_site (u : Fin ℓ → V) (z x v : V) (i : Fin ℓ) :
    update (pack u z x) i.succ.succ v = pack (update u i v) z x := by
  unfold pack
  rw [Fin.cons_update,Fin.cons_update]

variable {E : Finset (Tuple V (ℓ+2))} {a : ℝ}

set_option maxRecDepth 24576 in
theorem graph_degrees (ha : 0 ≤ a) (u : Fin ℓ → V) (y : V) :
    (∑ z, graph (edges E a) u z y) ≤ (1+a)*meanDegree E (ℓ+1) ∧
    (∑ x, graph (edges E a) u y x) ≤ (1+a)*meanDegree E (ℓ+1) := by
  have hp : ∀ z ∈ edges E a, z ∈ E ∧ z ∉ discard E a (line 0) ∧
      z ∉ discard E a (line (Fin.succ 0)) :=
    fun _ hz => ⟨(cleaned_structure _ _ _ _ _ hz).1,(cleaned_structure _ _ _ _ _ hz).2.1,
      (cleaned_structure _ _ _ _ _ hz).2.2.1⟩
  have hs : edges E a ⊆ E := fun z hz => (hp z hz).1
  have hd : 0 ≤ (1+a)*meanDegree E (ℓ+1) := by unfold meanDegree; positivity
  constructor
  · simpa only [pack_zero,graph] using replace_le (edges E a) 0 _ hd
      (degree_cap ha hs (fun z hz => (hp z hz).2.1)) (pack u y y)
  · simpa only [pack_one,graph] using replace_le (edges E a) (Fin.succ 0) _ hd
      (degree_cap ha hs (fun z hz => (hp z hz).2.2)) (pack u y y)

set_option maxRecDepth 24576 in
theorem label_cap (ha : 0 ≤ a) (i : Fin ℓ) (u : Fin ℓ → V) (z x : V) :
    (∑ v, goodEdge E a i (update u i v) z x) ≤ (1+a)*meanDegree E (ℓ+1) := by
  have hs : edges E a ⊆ E := sdiff_subset
  simpa only [pack_site,goodEdge,graph] using marked_cap hs ha i.succ.succ (pack u z x)

omit [Fintype V] in
set_option maxRecDepth 24576 in
lemma graph_pos (F : Finset (Tuple V (ℓ+2))) (u : Fin ℓ → V) (z x : V) :
    0 ≤ graph F u z x := by unfold graph bit; split <;> norm_num

set_option maxRecDepth 24576 in
theorem many_sites (u : Fin ℓ → V) (z x : V) (J : Finset (Fin ℓ))
    (hJ : ℓ < 2*J.card) :
    (ℓ:ℝ)*graph (edges E a) u z x ≤ 4*∑ i ∈ J, goodEdge E a i u z x := by
  by_cases he : pack u z x ∈ lists (edges E a)
  · obtain ⟨y,hy,hw⟩ := mem_image.mp he
    let B := exceptional (fun i => discard E a (sites ℓ i)) y
    have hB : 10*B.card ≤ ℓ := by
      simpa only [Fintype.card_fin] using (cleaned_structure _ _ _ _ _ hy).2.2.2
    have hc : ℓ ≤ 4*(J \ B).card := by
      have h : J.card ≤ (J \ B).card+B.card := by
        exact
          (card_le_card (show J ⊆ (J \ B) ∪ B by
            intro i hi
            by_cases h : i ∈ B
            · exact mem_union_right _ h
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))).trans (card_union_le _ _)
      omega
    have hm : (∑ i ∈ J, goodEdge E a i u z x) = ((J \ B).card:ℝ) := by
      have h₁ (i : Fin ℓ) : goodEdge E a i u z x = if i ∉ B then 1 else 0 := by
        have hi : i ∈ B ↔ y ∈ discard E a (line i.succ.succ) :=
          (mem_filter.trans (and_iff_right (mem_univ _)))
        by_cases h : i ∈ B
        · simp [goodEdge,graph,bit,← hw,lists_mem,marked,hi.mp h,h]
        · simp [goodEdge,graph,bit,← hw,lists_mem,marked,hy,mt hi.mpr h,h]
      simp only [h₁,← sum_filter,sum_const,nsmul_eq_mul,mul_one,sdiff_eq_filter]
    rw [hm,show graph (edges E a) u z x = 1 by simp [graph,bit,he],mul_one]
    exact_mod_cast hc
  · rw [show graph (edges E a) u z x = 0 by simp [graph,bit,he],mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => graph_pos _ _ _ _)

end
end Hexagon.Start

end

section

namespace Hexagon.Start
open Finset LowDegree WordBall Law Five Four Function
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

open Real

set_option maxRecDepth 24576 in
def cap (E : Finset (Tuple V (ℓ+2))) (a : ℝ) := (1+a)*meanDegree E (ℓ+1)

structure Regular (E : Finset (Tuple V (ℓ+2))) (a : ℝ) (σ ξ ν : Prob V) : Prop where
  enough : 1 ≤ cap E a
  frac : 2*meanDegree E (ℓ+1) ≤ Fintype.card V
  loss : (E.card:ℝ)-(edges E a).card ≤ 192*a^9*E.card
  full : (1-10*a)*Fintype.card V*cap E a ≤
    ((edges E a).card:ℝ)/(Fintype.card V:ℝ)^ℓ
  bound : ∀ ρ, ρ = σ ∨ ρ = ξ ∨ ρ = ν →
    boundary ρ (edges E a)/(Fintype.card V:ℝ)^ℓ ≤
      1000*a^9*Fintype.card V*cap E a

variable {E : Finset (Tuple V (ℓ+2))} {a : ℝ} {σ ξ ν : Prob V}

set_option maxRecDepth 24576 in
lemma trim_cost [Nonempty (Fin ℓ)] (ha : 0 < a) (ha' : a ≤ 1)
    (h : Cut σ ξ ν E (a^10)) :
    (E.card:ℝ)-(edges E a).card ≤ 192*a^9*E.card := by
  have hb (i : Fin (ℓ+1) ↪ Fin (ℓ+2)) : ((discard E a i).card:ℝ) ≤ 16*a^9*E.card := by
    apply (mul_le_mul_iff_right₀ ha).mp
    refine (omitted_bound E i h.expands ha.le).trans ?_
    calc
      _ ≤ 2*(8*(a^10*E.card)) := mul_le_mul (by linarith)
        (mul_le_mul_of_nonneg_left h.drift (by norm_num))
        (mul_nonneg (by norm_num) (boundary_nonneg _ _)) (by norm_num)
      _ = _ := by ring
  refine le_trans (cleaned_loss E a (line 0) (line (Fin.succ 0)) (sites ℓ) hb) ?_
  exact le_of_eq (by ring)

set_option maxRecDepth 24576 in
lemma degree_budget (hk : ℓ+1 ≤ Fintype.card V) (h : Cut σ ξ ν E (a^10)) :
    2*meanDegree E (ℓ+1) ≤ Fintype.card V := by
  let n := Fintype.card V
  have h₀ : 0 < n.descFactorial (ℓ+1) := Nat.descFactorial_pos.mpr hk
  have hb : 2*E.card ≤ n*n.descFactorial (ℓ+1) := by
    have hh := h.half
    rw [label_card,Nat.descFactorial_succ] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  rw [meanDegree,label_card,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr h₀)]
  exact_mod_cast hb

set_option maxRecDepth 24576 in
lemma cap_ge (hp : 0 < (edges E a).card) : 1 ≤ cap E a := by
  obtain ⟨x,hx⟩ := card_pos.mp hp
  let i := line (0 : Fin (ℓ+2))
  have h := cleaned_structure _ _ _ _ _ hx
  have hb : completions E i (i.trans x) ≤ cap E a := by
    rw [cap,meanDegree,← mul_div_assoc]
    exact le_of_not_gt fun he => h.2.1
      (mem_filter.mpr ⟨h.1,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  refine le_trans ?_ hb
  unfold completions
  exact_mod_cast (card_pos.mpr ⟨x,mem_filter.mpr ⟨h.1,rfl⟩⟩ :
    1 ≤ (E.filter fun z => i.trans z = i.trans x).card)

set_option maxRecDepth 24576 in
lemma regular_mass {d n u v : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (ha' : a ≤ 1/1000) (hu : (1-a)*n*d ≤ u)
    (hv : u-v ≤ 192*a^9*u) (hp : 0 ≤ u) :
    (1-10*a)*n*((1+a)*d) ≤ v := by
  have h₁ : 192*a^9 ≤ a := by
    have h₂ : a^8 ≤ (1/1000:ℝ)^8 := by gcongr
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left h₂ ha,ha]
  have h₂ : (1-10*a)*(1+a) ≤ (1-a)^2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-a by linarith)
  linarith only [h₃,hv,mul_le_mul_of_nonneg_right h₁ hp,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hn hd)]

set_option maxRecDepth 24576 in
theorem regular [Nonempty (Fin ℓ)] (hn : 0 < Fintype.card V)
    (hk : ℓ+1 ≤ Fintype.card V) (hk' : ((ℓ:ℝ)+1)^2 ≤ a*Fintype.card V)
    (ha : 0 < a) (ha' : a ≤ 1/1000) (h : Cut σ ξ ν E (a^10)) :
    Regular E a σ ξ ν := by
  let n : ℝ := Fintype.card V
  let d := meanDegree E (ℓ+1)
  let F := edges E a
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hd : 0 < d := by
    unfold d meanDegree
    rw [label_card]
    exact div_pos (Nat.cast_pos.mpr h.pos) (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk))
  have he : (E.card:ℝ) = (Fintype.card (Tuple V (ℓ+1)):ℝ)*d := by
    have hpos : 0 < (Fintype.card (Tuple V (ℓ+1)):ℝ) := by
      rw [label_card]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)
    unfold d meanDegree
    field_simp
  have hl : (1-a)*n^(ℓ+1)*d ≤ (E.card:ℝ) := by
    rw [he,label_card]
    exact mul_le_mul_of_nonneg_right (tuple_mass hn hk (by push_cast; exact hk')) hd.le
  have hu : (E.card:ℝ) ≤ n^(ℓ+1)*d := by
    rw [he,label_card]
    exact mul_le_mul_of_nonneg_right (by unfold n; exact_mod_cast Nat.descFactorial_le_pow _ _) hd.le
  have hcost := trim_cost ha (by linarith) h
  have hh := regular_mass (by positivity : 0 ≤ n^(ℓ+1)) hd.le ha.le ha' hl hcost (Nat.cast_nonneg _)
  have hf : 0 < (F.card:ℝ) := lt_of_lt_of_le (by
    have : 0 < 1-10*a := by linarith
    positivity) hh
  refine ⟨cap_ge (Nat.cast_pos.mp hf),degree_budget hk h,hcost,?_,?_⟩
  · change (1-10*a)*n*((1+a)*d) ≤ F.card/n^ℓ
    rw [le_div_iff₀ (by positivity)]
    rw [pow_succ] at hh
    linarith only [hh]
  · intro ρ hρ
    have hi : boundary ρ E ≤ a^10*E.card := by
      rcases hρ with rfl|rfl|rfl
      · exact h.drift
      · exact h.low
      · exact h.high
    have ht := trim_boundary (show F ⊆ E from sdiff_subset) ρ
    have h₁ : a^10 ≤ a^9 := pow_le_pow_of_le_one ha.le (by linarith) (by decide)
    have h₂ : boundary ρ F ≤ 385*a^9*E.card := by
      change (E.card:ℝ)-F.card ≤ _ at hcost
      linarith only [ht,hcost,hi,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) E.card)]
    change boundary ρ F/n^ℓ ≤ 1000*a^9*n*((1+a)*d)
    rw [div_le_iff₀ (by positivity)]
    exact h₂.trans (calc
      _ ≤ 1000*a^9*(n^(ℓ+1)*((1+a)*d)) := by
        have h₃ : d ≤ (1+a)*d := le_mul_of_one_le_left hd.le (by linarith)
        have h₄ := hu.trans (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ n^(ℓ+1)))
        exact mul_le_mul (by gcongr; norm_num) h₄ (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring)

end
end Hexagon.Start

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Hexagon.Early
open Real Induct Equiv WordBall Sixteen BoundaryDecay Law StepBridge

set_option maxRecDepth 24576 in
theorem fast : Fast := by
  intro V _ _ S W D L T h _ hb ht hdn hd hr hno hf
  let n := Fintype.card V
  let F := cap L
  let j := cutoff T L
  let m := ⌊T-1⌋₊
  have hL : 100000000 ≤ L := h.large
  have ha : 100000 ≤ log L := h.logs
  have hn : (1000:ℝ) ≤ n := by exact_mod_cast (le_trans (by decide : 1000 ≤ 10^16) h.degree)
  have hnp : 0 < (n:ℝ) := by linarith only [hn]
  obtain ⟨hF,hg,hfee⟩ := cap_size n hnp hL ha
  have hfp : 0 < F := exp_pos _
  have hd' := (retained_lower hL ha hb hd).1
  have hjm : j ≤ m := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hmt : (m:ℝ) ≤ T-1 := Nat.floor_le (by linarith only [hb,hL])
  obtain ⟨hm,hhalf,_,_⟩ := Ten.sizes h.symm hno (Sixteen.two_le n hL)
    (show 2 ≤ T by linarith only [hb,hL]) m rfl
  have h2 : 2*m ≤ n := by
    change (m:ℝ) ≤ 49/100*(n:ℝ) at hhalf
    exact_mod_cast (show 2*(m:ℝ) ≤ n by linarith only [hhalf,hn])
  have hfix : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ ⌊F⌋₊ :=
    fun g hmem he => Nat.le_floor (hf g (ball_mono (two_rad W hL (by decide : 0 < 32)) hmem) he)
  obtain ⟨σ,hσ,hi,hmix⟩ := hr
  let u := chunk S W σ 2
  have hstep (i : ℕ) (hij : i < j) :
      Ten.meanTV u (i+1) ≤ Ten.meanTV u i + 6/F := by
    have him := hij.le.trans hjm
    have h₀ := layer hL ha hb hd (rfl : m = ⌊T-1⌋₊) hij
    obtain ⟨h₁,h₂,h₃⟩ := numeric hn hF hg him hhalf hmt h₀
    have hni : 2 ≤ Fintype.card V - i := by change 2 ≤ n-i; omega
    exact (Pairing.one_point h.symm hfix him hm hni hd' hdn σ hi hmix (1/F) (1/F^5)
      (1/F^2) (by positivity) h₁ h₂ (n/F^2) (by positivity)).trans (add_le_add le_rfl h₃)
  have hu : u.Supported S (4*W) := by
    rw [show 4*W = 2*(W+W) by omega]
    exact Ten.length_bound hσ W 2
  refine growth h hb ht hf u hu ?_
  have hprefix (k : ℕ) (hk : k ≤ j) : Ten.meanTV u k ≤ k*(6/F) := by
    induction k with
    | zero =>
      simp only [Ten.meanTV,Ten.av,Ten.dist_zero,Finset.sum_const_zero,mul_zero,
        Nat.cast_zero,zero_mul,le_refl]
    | succ i ih =>
      refine (hstep i hk).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (ih (by omega)) le_rfl
  have hj : (j:ℝ) ≤ 5*L^4 :=
    (Nat.cast_le.mpr hjm).trans (hmt.trans ((sub_le_self T zero_le_one).trans ht))
  exact ((hprefix j le_rfl).trans (mul_le_mul_of_nonneg_right hj (by positivity))).trans hfee

end Hexagon.Early

namespace Hexagon.Induct
open Real

set_option maxRecDepth 24576 in
theorem first_range {H : ℝ} (hH : 10^30 ≤ H) : First H (10^28) :=
  Early.first hH Early.fast

end Hexagon.Induct

end

section

namespace Hexagon.Route.Path
open Anchor Equiv Finset Law LowDegree BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

set_option maxRecDepth 24576 in
theorem expectation (w : Witness S R P) (c : Costs (Fintype.card V) (N P))
    (x : V) (hx : x ∈ outside P) :
    ∑ b : Board V, wt w.κ b *
      score c.bonus (row (outside P) (factor w) b c.r (start x)) ≤ 1/200 := by
  let F (b : Board V) (y : V) := travel (outside P) (factor w) b (reward c y) c.r (start x)
  have hp := room_start hx c
  let K := c.a c.r + c.b c.r
  have hk : 0 ≤ K := add_nonneg (zero_le_one.trans (c.pos _).1) (c.pos _).2.1
  have hbase (A : Path V) (ha : active c A) :
      game w (start x) A 0 F ≤ K*(mass w.κ (start x) A + c.toll c.r) := by
    have ht := second w ha ha.mem hp le_rfl
    have he : mass w.κ A (start x) = mass w.κ (start x) A :=
      sum_congr rfl fun b _ => dens_swap _ _ _ _
    rw [he] at ht
    rw [game]
    unfold F reward
    rw [both]
    refine ht.trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (mass_nn _ _ _) (c.toll_nn _)))
    split
    · exact le_rfl
    exact add_le_add le_rfl (c.pos _).2.1
  have h₂ := first_upper w hx hp le_rfl F hk hbase
  have h₁ := first_lower w hx hp le_rfl
  rw [mass_start,←two_mul] at h₁ h₂
  have hu := h₂.trans c.combined.1
  have hl := c.combined.2.trans h₁
  have he :
      (∑ b : Board V, wt w.κ b *
        score c.bonus (row (outside P) (factor w) b c.r (start x))) =
      game w (start x) (start x) c.r F -
        2 * game w (start x) (start x) c.r (fun _ _ => 1) + 1 := by
    unfold game F reward
    rw [paired,run,mul_sum,← sum_sub_distrib]
    conv_rhs => arg 2; rw [← weight_one w.κ]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [score,row_sum,wt_start,total]
    ring
  rw [he]
  linarith only [hu,hl]

set_option maxRecDepth 24576 in
theorem orbit_cover (h : Induct.Frame S) (w : Witness S R P) :
    Last.ShortOrbits S R P := by
  have hbig := long_log h.pos h.logs
  have hn : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.nine_le)
  have hh := w.many
  have hd : (Fintype.card V:ℝ) ≤ 2*w.d := by
    exact_mod_cast (show Fintype.card V ≤ 2*w.d by omega)
  have hn' : (Fintype.card V:ℝ) ≤ 2*N P := by linarith only [hd,(speed w).2.1]
  obtain ⟨c⟩ := Route.costs hn hbig hn' (Nat.cast_le.mpr (card_le_univ (outside P)))
  exact choose w (factor w) c.bonus c.r c.start c.count (expectation w c)

set_option maxRecDepth 24576 in
theorem orbits :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
      Induct.Frame S → ∀ R : ℕ, 1 ≤ R → ∀ k : ℕ, Fintype.card V ≤ 2*(Fintype.card V-k) →
        ∀ P : Tuple V k, Witness S R P → Last.ShortOrbits S R P := by
  intro V _ _ S h R _ k _ P w
  exact orbit_cover h w

end
end Hexagon.Route.Path

end

section

namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start Four Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}

set_option maxRecDepth 24576 in
def density (E : Finset (Tuple V (r+3+2))) :=
  meanDegree E (r+3+1)/(Fintype.card V:ℝ)

set_option maxRecDepth 24576 in
def array (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) : Kernel V :=
  fun x p z => graph F (Fin.append Y p) z x

set_option maxRecDepth 24576 in
def raw (E : Finset (Tuple V (r+3+2))) (a : ℝ) (Y : Fin r → V) : Kernel V :=
  center (array (edges E a) Y)

structure RawInput (E : Finset (Tuple V (r+3+2))) (a : ℝ) (σ ξ ν : Prob V) : Prop where
  regular : Regular E a σ ξ ν
  positive : 0 < a
  small : a ≤ 1/10^100
  degree : 100 ≤ Fintype.card V
  room : r+3+1 ≤ Fintype.card V
  square : ((r+3+1:ℕ):ℝ)^2 ≤ a*Fintype.card V

set_option maxRecDepth 24576 in
theorem raw_input (hn : 10^16 ≤ Fintype.card V) (hl : 100000000 ≤ log (Fintype.card V))
    (hll : 100000 ≤ log (log (Fintype.card V))) (hk : 6 ≤ r+3+1)
    (hk' : r+3+1 < Induct.base (Fintype.card V))
    (ha : a = tolerance (scale (log (Fintype.card V)) (r+3+1)))
    (h : Regular E a σ ξ ν) : RawInput E a σ ξ ν := by
  subst a
  obtain ⟨h₁,h₂,h₃,_⟩ := allowance hn hl hll hk hk'
  exact ⟨h,tolerance_pos h₁,(tiny h₁).trans (by norm_num),by omega,h₂,h₃⟩

omit [Fintype V] in
set_option maxRecDepth 24576 in
lemma binary (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) (x z : V) (p : Test V) :
    array F Y x p z = 0 ∨ array F Y x p z = 1 := by
  unfold array graph Five.bit
  split <;> simp

set_option maxRecDepth 24576 in
lemma entries (E : Finset (Tuple V (r+3+2))) (a : ℝ)
    (Y : Fin r → V) (x : V) (p : Test V) (z : V) : |raw E a Y x p z| ≤ 1 := by
  let f := array (edges E a) Y x p
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have h (v : V) : 0 ≤ f v ∧ f v ≤ 1 := by
    unfold f
    rcases binary (edges E a) Y x v p with he|he <;> rw [he] <;> norm_num
  have hl : 0 ≤ mean f := mul_nonneg (by positivity) (sum_nonneg fun v _ => (h v).1)
  have hu : mean f ≤ 1 := by
    unfold mean
    rw [inv_mul_le_iff₀ hn,mul_one]
    exact (sum_le_sum fun v _ => (h v).2).trans_eq (by simp)
  change |f z - mean f| ≤ 1
  exact abs_le.mpr (by constructor <;> linarith only [hl,hu,(h z).1,(h z).2])

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

set_option maxRecDepth 24576 in
lemma npos : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) D.degree)

set_option maxRecDepth 24576 in
lemma cap_eq : cap E a = (1+a)*Fintype.card V*density E := by
  unfold cap density
  have h := D.npos
  field_simp

set_option maxRecDepth 24576 in
lemma cap_upper : cap E a ≤ 51/100*Fintype.card V := by
  have h : 0 ≤ meanDegree E (r+3+1) := by unfold meanDegree; positivity
  unfold cap
  linarith only [D.regular.frac,mul_le_mul_of_nonneg_right D.small h,h]

set_option maxRecDepth 24576 in
lemma density_pos : 0 < density E := by
  by_contra! hh
  have h := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (1+a)*Fintype.card V by have := D.positive; positivity) hh
  rw [← D.cap_eq] at h
  exact (not_le_of_gt (zero_lt_one.trans_le D.regular.enough)) h

set_option maxRecDepth 24576 in
lemma cap_le : cap E a ≤ 2*Fintype.card V*density E := by
  rw [D.cap_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [D.small]) (Nat.cast_nonneg _))
    D.density_pos.le

set_option maxRecDepth 24576 in
lemma squares (Y : Fin r → V) (x : V) (p : Test V) :
    ∑ z, raw E a Y x p z ^ 2 ≤ 10*(Fintype.card V:ℝ)*density E := by
  refine (center_squares (array (edges E a) Y) x p).trans ?_
  have he (z : V) : array (edges E a) Y x p z ^ 2 = array (edges E a) Y x p z := by
    rcases binary (edges E a) Y x z p with h|h <;> rw [h] <;> norm_num
  simp_rw [he]
  refine ((graph_degrees (E := E) D.positive.le (Fin.append Y p) x).1).trans ?_
  change cap E a ≤ _
  linarith only [D.cap_le,mul_pos D.npos D.density_pos]

end RawInput
end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv LowDegree Start Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

set_option maxRecDepth 24576 in
def packed (Y : Fin r → V) (p : Test V) (x z : V) :=
  Start.pack (Fin.append Y p) z x

set_option maxRecDepth 24576 in
def consLast (V : Type) (k : ℕ) : ((Fin k → V) × V) ≃ (Fin (k+1) → V) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => V))

omit [DecidableEq V] in
set_option maxRecDepth 24576 in
lemma sum_packed (f : (Fin (r+3+2) → V) → ℝ) :
    (∑ Y : Fin r → V, ∑ p : Test V, ∑ x, ∑ z, f (packed Y p x z)) = ∑ L, f L := by
  let e := ((Fin.appendEquiv (α := V) r 3).prodCongr (Equiv.refl V)).trans
    (consLast V (r+3))
  let d := (e.prodCongr (Equiv.refl V)).trans (consLast V (r+3+1))
  have h := Equiv.sum_comp d f
  simp only [Fintype.sum_prod_type] at h
  exact h

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 24576 in
lemma packed_image (Y : Fin r → V) (p : Test V) (x z : V) (g : Perm V) :
    packed (g ∘ Y) (g ∘ p) (g x) (g z) = g ∘ packed Y p x z := by
  have h : g ∘ Fin.append Y p = Fin.append (g ∘ Y) (g ∘ p) := by
    funext i
    cases i using Fin.addCases <;> simp
  unfold packed Start.pack
  rw [Fin.comp_cons,Fin.comp_cons,h]

omit [Fintype V] in
set_option maxRecDepth 24576 in
lemma packed_valid {F : Finset (Tuple V (r+3+2))} {Y : Fin r → V}
    {p : Test V} {x z : V} (h : packed Y p x z ∈ lists F) :
    Function.Injective Y ∧ x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y := by
  obtain ⟨t,_,he⟩ := mem_image.mp h
  have hi : Function.Injective (packed Y p x z) := by rw [← he]; exact t.injective
  unfold packed Start.pack at hi
  obtain ⟨hz,hh⟩ := Fin.cons_injective_iff.mp hi
  obtain ⟨hx,ht⟩ := Fin.cons_injective_iff.mp hh
  refine ⟨(Fin.append_injective_iff.mp ht).1,fun e => hz ⟨0,by simp [e]⟩,?_,?_⟩
  · rintro ⟨i,rfl⟩
    exact hx ⟨Fin.castAdd 3 i,by simp⟩
  · rintro ⟨i,rfl⟩
    exact hz ⟨(Fin.castAdd 3 i).succ,by simp⟩

omit [DecidableEq V] in
set_option maxRecDepth 24576 in
lemma sum_restricted (f : (Fin r → V) → ℝ) (hf : ∀ Y, ¬ Function.Injective Y → f Y = 0) :
    (∑ X : Tuple V r, f X) = ∑ Y, f Y := by
  let e : Tuple V r ↪ (Fin r → V) := ⟨fun x => x,fun _ _ h =>
    Function.Embedding.ext (congrFun h)⟩
  have h : ∑ Y ∈ univ.map e, f Y = ∑ Y, f Y := by
    refine sum_subset (subset_univ _) fun Y _ hY => hf Y ?_
    exact fun h => hY (mem_map.mpr ⟨⟨Y,h⟩,mem_univ _,rfl⟩)
  rw [sum_map] at h
  exact h

set_option maxRecDepth 24576 in
lemma count_graph (F : Finset (Tuple V (r+3+2))) :
    (∑ X : Tuple V r, ∑ p, ∑ x, ∑ z, array F X x p z) = F.card := by
  have hh (Y : Fin r → V) (hy : ¬ Function.Injective Y) :
      ∑ p, ∑ x, ∑ z, array F Y x p z = 0 := by
    refine sum_eq_zero fun p _ => sum_eq_zero fun x _ => sum_eq_zero fun z _ => ?_
    have hh : packed Y p x z ∉ lists F := fun h => hy (packed_valid h).1
    exact ite_eq_right hh
  rw [sum_restricted _ hh]
  exact (sum_packed (bit (lists F))).trans (sum_lists F)

set_option maxRecDepth 24576 in
lemma count_changed (F : Finset (Tuple V (r+3+2))) (g : Perm V) :
    (∑ X : Tuple V r, ∑ p, ∑ x, ∑ z,
      |array F X x p z - array F (g ∘ X) (g x) (g ∘ p) (g z)|) = changeSum F g := by
  let f (L : Fin (r+3+2) → V) := |bit (lists F) L - bit (lists F) (g ∘ L)|
  let d (Y : Fin r → V) := ∑ p, ∑ x, ∑ z, f (packed Y p x z)
  have h (Y : Fin r → V) (hy : ¬ Function.Injective Y) : d Y = 0 := by
    refine sum_eq_zero fun p _ => sum_eq_zero fun x _ => sum_eq_zero fun z _ => ?_
    have h₁ : packed Y p x z ∉ lists F := fun h' => hy (packed_valid h').1
    have h₂ : packed (g ∘ Y) (g ∘ p) (g x) (g z) ∉ lists F :=
      fun h' => hy (fun _ _ he => (packed_valid h').1 (congrArg g he))
    rw [packed_image] at h₂
    simp only [f,bit,h₁,h₂,↓reduceIte,sub_self,abs_zero]
  have he : (∑ X : Tuple V r, d X) = changeSum F g :=
    (sum_restricted _ h).trans ((sum_packed f).trans (change_lists F g))
  refine Eq.trans ?_ he
  refine sum_congr rfl fun X _ => sum_congr rfl fun p _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  change |bit (lists F) (packed X p x z) -
    bit (lists F) (packed (g ∘ X) (g ∘ p) (g x) (g z))| = _
  rw [packed_image]

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start Five WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}

namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D

set_option maxRecDepth 24576 in
lemma fits : r ≤ Fintype.card V := le_trans (by omega) D.room

set_option maxRecDepth 24576 in
lemma tuple_pos : 0 < (Fintype.card (Tuple V r):ℝ) := by
  rw [label_card]
  exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr D.fits)

set_option maxRecDepth 24576 in
lemma tuple_lower : (Fintype.card V:ℝ)^r/2 ≤ Fintype.card (Tuple V r) := by
  have h : (r:ℝ)^2 ≤ a*Fintype.card V :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (by omega : r ≤ r+3+1)) 2).trans D.square
  rw [label_card]
  have h' := tuple_mass (Nat.cast_pos.mp D.npos) D.fits h
  linarith only [h',mul_le_mul_of_nonneg_right D.small
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) r),
    pow_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) r]

set_option maxRecDepth 24576 in
lemma affine : (1-10*a)*(Fintype.card V:ℝ)^4*cap E a ≤
    (Fintype.card (Tuple V r):ℝ)⁻¹ * (edges E a).card := by
  let n := (Fintype.card V:ℝ)
  have hn : 0 < n := D.npos
  have hu : (Fintype.card (Tuple V r):ℝ) ≤ n^r := by
    rw [label_card]
    unfold n
    exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) r
  rw [le_inv_mul_iff₀ D.tuple_pos]
  have hpos : 0 ≤ (1-10*a)*n^4*cap E a :=
    mul_nonneg (mul_nonneg (by linarith only [D.small]) (by positivity))
      (zero_le_one.trans D.regular.enough)
  refine (mul_le_mul_of_nonneg_right hu hpos).trans ?_
  have hf := (le_div_iff₀ (pow_pos hn (r+3))).mp D.regular.full
  rw [pow_add] at hf
  exact le_trans (le_of_eq (by unfold n; ring)) hf

set_option maxRecDepth 24576 in
lemma many : 9/10*(Fintype.card V:ℝ)^5*density E ≤
    (Fintype.card (Tuple V r):ℝ)⁻¹ * (edges E a).card := by
  refine le_trans ?_ D.affine
  rw [D.cap_eq]
  have h : 9/10 ≤ (1-10*a)*(1+a) :=
    (show (9:ℝ)/10 ≤ 1-10*a by linarith only [D.small]).trans
      (le_mul_of_one_le_right (by linarith only [D.small]) (by linarith only [D.positive]))
  linarith only [mul_le_mul_of_nonneg_right h
    (mul_nonneg (pow_nonneg D.npos.le 5) D.density_pos.le)]

set_option maxRecDepth 24576 in
lemma little_move (ρ : Prob V) (hρ : ρ = σ ∨ ρ = ξ ∨ ρ = ν) :
    (Fintype.card (Tuple V r):ℝ)⁻¹ * boundary ρ (edges E a) ≤
      (Fintype.card V:ℝ)^5*density E/10^60 := by
  let n := (Fintype.card V:ℝ)
  have hn : 0 < n := D.npos
  have hd := D.density_pos
  have ha := D.positive
  have h₁ : a^9 ≤ 1/10^100 :=
    (pow_le_pow_of_le_one ha.le (by linarith only [D.small]) (by decide : 1 ≤ 9) |>.trans
      (by linarith only [D.small] : a^1 ≤ 1/10^100))
  have h := (div_le_iff₀ (pow_pos hn (r+3))).mp (D.regular.bound ρ hρ)
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr D.tuple_pos.le)).trans ?_
  rw [inv_mul_le_iff₀ D.tuple_pos]
  have h₂ : 1000*a^9*n*cap E a ≤ 1000*(1/10^100)*n*(2*n*density E) := by
    have hc := D.cap_le
    have hd' : 0 ≤ cap E a := zero_le_one.trans D.regular.enough
    change cap E a ≤ 2*n*density E at hc
    gcongr
  refine (mul_le_mul_of_nonneg_right h₂ (pow_pos hn _).le).trans ?_
  change _ ≤ (Fintype.card (Tuple V r):ℝ)*(n^5*density E/10^60)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right D.tuple_lower (by positivity))
  rw [pow_add]
  unfold n
  linarith only [mul_nonneg
    (mul_nonneg (pow_nonneg D.npos.le r) (pow_nonneg D.npos.le 5)) hd.le]

end RawInput
end
end Hexagon.Observe

end

end BabaiDiameter
