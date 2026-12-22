import Mathlib
import Conjectures.Erdos.P436.C51Raising
import Conjectures.Erdos.P436.C53Direct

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

-- Chowla.Forbidden.Dichotomy
/-! # The horizontal dichotomy on a labelled graph -/

noncomputable section
noncomputable section
open Finset Module Chowla.Lift Chowla.MarkedGraph
open scoped Classical
namespace Chowla.Forbidden

variable {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ K : ℝ}
  {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m d : ℕ}

/-- Either some test holds on many vertices or a small exceptional set
contains every occurrence. The number of tests is bounded by N. -/
private lemma split_tests {α : Type*} (A : Finset α) {N : ℕ} (hN : 0 < N) (hA : A.card ≤ N)
    (g : α → ι → Prop) {Y : ℝ} (hY : 0 ≤ Y) :
    (∃ a ∈ A, ∃ V : Finset ι, Y < 16 * (N:ℝ) * V.card ∧ ∀ i ∈ V, g a i) ∨
    (∃ V : Finset ι, 16 * (V.card:ℝ) ≤ Y ∧ ∀ i ∉ V, ∀ a ∈ A, ¬g a i) := by
  let S (a : α) := univ.filter fun i => g a i
  by_cases hs : ∃ a ∈ A, Y < 16 * (N:ℝ) * (S a).card
  · obtain ⟨a,ha,hy⟩ := hs
    exact .inl ⟨a,ha,S a,hy,fun i hi => (mem_filter.mp hi).2⟩
  push Not at hs
  right
  refine ⟨A.biUnion S,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : 0 < (N:ℝ))
    calc
      _ ≤ (N:ℝ) * (16 * (∑ a ∈ A, ((S a).card:ℝ))) := by
        rw [← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) (by norm_num)) (by positivity)
      _ = ∑ a ∈ A, 16 * (N:ℝ) * (S a).card := by rw [← mul_sum]; ring
      _ ≤ ∑ _a ∈ A, Y := sum_le_sum hs
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) hY
  exact fun i hi a ha hg => hi (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ i,hg⟩⟩)

/-- Both orientations are available on the retained graph and both
labels avoid the exceptional set at each endpoint. -/
def Clear (E : Edges ι) (z : ι → ℕ) (e : Basis (Fin m) ℚ L)
    (F : (L →ₗ[ℚ] ℚ) → ι → ℝ → ℝ) (d h : ℕ) (K Q : ℝ) : Prop :=
  ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∀ χ ∈ forms e ⌊K⌋₊,
    ¬Approx d (F χ i) (z i) h K ∧
    ¬Cofactor d (F χ i) (z i) h K Q p ∧
    ¬Cofactor d (F χ i) (z i) h K Q q

/-- Either a common original obstruction occurs on many vertices, or
all cofactor obstructions disappear after a bounded loss of density. -/
theorem dichotomy (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ)
    (e : Basis (Fin m) ℚ L) (F : (L →ₗ[ℚ] ℚ) → ι → ℝ → ℝ)
    (hK : 0 ≤ K)
    (hr : (2*Q)^4 * max 1 (Poly.interpolation d * (2*K)) < h)
    (hc : 32 * (labelBound m ⌊K⌋₊ : ℝ) ≤ δ * U.card) :
    (∃ χ ∈ forms e ⌊K⌋₊, ∃ V : Finset ι,
      δ * height X h < 16 * (formBound m ⌊K⌋₊ : ℝ) * V.card ∧
      ∀ i ∈ V, Approx d (F χ i) (z i) h K) ∨
    (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      Clear E' z e F d h K Q) := by
  let H := ⌊K⌋₊
  have hN : 0 < formBound m H := by unfold formBound; positivity
  rcases split_tests (forms e H) hN (card_forms e H)
      (fun χ i => Approx d (F χ i) (z i) h K)
      (mul_nonneg hδ a.positions.ypos.le) with h | ⟨V,hv,hx⟩
  · exact .inl h
  right
  choose! B hsize hav using fun i hi =>
    cofactor_exclusion a.positions.primes a.positions.band a.positions.hQ hK hr
      (forms e H) (f := fun χ => F χ i) (hx i hi)
  have hsize' : ∀ i ∉ V, ((B i).card:ℝ) ≤ labelBound m H := by
    intro i hi
    exact Nat.cast_le.mpr ((hsize i hi).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right H (card_forms e H))))
  obtain ⟨E',hs,hg,he⟩ := prune_outside a hδ V B (by positivity) hv hc hsize'
  refine ⟨E',hs,hg,?_⟩
  intro i l p q hm χ hχ
  obtain ⟨hi,_,hp,hq,_⟩ := he hm
  obtain ⟨hp',hq'⟩ := hg.positions.labels hm
  exact ⟨hx i hi χ hχ,hav i hi χ hχ p hp' hp,hav i hi χ hχ q hq' hq⟩

end Chowla.Forbidden
end
end

-- Chowla.CentralLift.Concrete
/-! # From a comparison on one physical window to the initial relation -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype ι]

/-- A uniform radius for the input comparisons. -/
def startCost (d : ℕ) (K : ℝ) :=
  max ((3:ℝ)^(d+1)) (windowCost d * K * (((d:ℝ)+1)*3)^d)

lemma startCost_ge (d : ℕ) (K : ℝ) : 1 ≤ startCost d K :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)).trans (le_max_left _ _)

lemma relative_location {p q X Y t Q : ℝ} (hQ : 0 < Q) (hp : Q ≤ p) (hq : q ≤ 2*Q)
    (hq' : 0 ≤ q) (h : |p*X-q*Y| ≤ Q/10) :
    1 + |q*t-X| ≤ 3 * (1+|p*t-Y|) := by
  have hp' := hQ.trans_le hp
  have hq'' : q/p ≤ 2 := (div_le_iff₀ hp').mpr (by linarith)
  have he : q*t-X = (q/p)*(p*t-Y) - (p*X-q*Y)/p := by field_simp; ring
  rw [he]
  have h₁ : |q/p * (p*t-Y)| ≤ 2 * |p*t-Y| := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hq' hp'.le)]
    exact mul_le_mul_of_nonneg_right hq'' (abs_nonneg _)
  have h₂ : |(p*X-q*Y)/p| ≤ 1 := by
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
    linarith
  linarith [abs_sub (q/p * (p*t-Y)) ((p*X-q*Y)/p),abs_nonneg (p*t-Y)]

lemma window_radius {h t x Q : ℝ} {q : ℕ} (hh : 0 < h) (hQ : 0 < Q) (hq : Q ≤ q) :
    |t - h*x/q| ≤ (1+|q*t/h-x|)*(h/Q) := by
  have hp := hQ.trans_le hq
  rw [show t-h*x/q = (q*t/h-x)*(h/q) by field_simp,abs_mul,abs_of_pos (by positivity : 0 < h/q)]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (div_le_div_of_nonneg_left hh.le hQ hq) (by positivity) (by positivity)

lemma start_bound {d : ℕ} {A K : ℝ} (_hk : 0 ≤ K) (ha : 1 ≤ A) :
    windowCost d * K * (((d:ℝ)+1)*(3*A))^d ≤ startCost d K * A^(d+1) := by
  rw [← mul_assoc ((d:ℝ)+1),mul_pow,← mul_assoc]
  exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha (Nat.le_succ _))
    (pow_nonneg (zero_le_one.trans ha) _) (zero_le_one.trans (startCost_ge d K))

omit [Fintype ι] in
lemma as_local {K T R : ℝ} {e : ι → ℝ} {g : ℝ} (hk : 0 ≤ K)
    (hr : 1 ≤ R) (hle : T ≤ R)
    (he : ∀ i, |e i| ≤ K*T) (hg : |g| ≤ K*T) : Local K R e g := by
  have hR : R ≤ R^2 := by simpa using pow_le_pow_right₀ hr (show 1 ≤ 2 by decide)
  exact ⟨fun i => (he i).trans (mul_le_mul_of_nonneg_left hle hk),
    hg.trans (mul_le_mul_of_nonneg_left (hle.trans hR) hk)⟩

namespace Charts
variable {G : Charts α ι} {x y : α} {p q : ℕ} {K : ℝ} {A : Coeff} {c : Hor ι}

abbrev Original (G : Charts α ι) (x y : α) (p q : ℕ) (K : ℝ) (c : Hor ι) (A : Coeff) :=
  PolynomialEdge G.B G.d (G.v x) (G.v y) (G.z x) (G.z y) p q c A K
    (G.h * G.X x / q) (G.h / G.Q)

def Input (G : Charts α ι) (K : ℝ) (E : Edges α) : Prop :=
  ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c A, Nonempty (G.Original x y p q K c A)

lemma compare_input (hK : 0 ≤ K) (hp : p ∈ G.P) (hq : q ∈ G.P)
    (hloc : |p*G.X x - q*G.X y| ≤ G.Q/10) (h : G.Original x y p q K c A) :
    G.Comp (startCost G.d K) (x,p) (y,q) c (truncate G.d A) := by
  have h0 := G.hpos
  have hQ := G.pos.Qpos
  have hC := startCost_ge G.d K
  have hC' := zero_le_one.trans hC
  have hp' := G.pos.band _ hp
  have hq' := G.pos.band _ hq
  refine ⟨hloc.trans ?_,degree_truncate _ _,0,?_⟩
  · apply le_trans _ (le_mul_of_one_le_left hQ.le hC)
    linarith
  intro t
  let a := 1+|q*t/G.h-G.X x|
  let b := 1+|p*t/G.h-G.X y|
  have ha : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have hb : 1 ≤ b := le_add_of_nonneg_right (abs_nonneg _)
  have hab : a ≤ 3*b := by
    simpa only [a,b,mul_div_assoc] using
      relative_location (t := t/G.h) hQ hp'.1 hq'.2 (Nat.cast_nonneg _) hloc
  have hba : b ≤ 3*a := by
    simpa only [a,b,mul_div_assoc] using
      relative_location (t := t/G.h) hQ hq'.1 hp'.2 (Nat.cast_nonneg _)
        ((abs_sub_comm _ _).le.trans hloc)
  let r := min a b
  have hr : 1 ≤ r := le_min ha hb
  have har : a ≤ 3*r := by
    rcases le_total a b with hl | hl
    · rw [show r = a from min_eq_left hl]
      linarith
    rwa [show r = b from min_eq_right hl]
  have ht := (window_radius (x := G.X x) (t := t) h0 hQ hq'.1).trans
    (mul_le_mul_of_nonneg_right har (by positivity : 0 ≤ G.h/G.Q))
  obtain ⟨e,g,he,hg,hx,hy⟩ := PolynomialEdge.enlarge h hK (by positivity) ht (by linarith) (start_bound hK hr)
  rw [eval_truncate,Int.cast_zero,add_zero]
  refine ⟨hC,G.weight_ge _ _,G.weight_ge _ _,?_,?_,e,g,⟨hx,hy⟩,?_,?_⟩
  · have hi := pow_le_pow_left₀ (zero_le_one.trans hb) hba G.n
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans ha) _))
  · have hi := pow_le_pow_left₀ (zero_le_one.trans ha) hab G.n
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans hb) _))
  · exact as_local hC' (G.weight_ge _ _) (pow_le_pow_left₀ (zero_le_one.trans hr)
      (min_le_left _ _) G.n) he hg
  exact as_local hC' (G.weight_ge _ _) (pow_le_pow_left₀ (zero_le_one.trans hr)
    (min_le_right _ _) G.n) he hg

end Charts
end Chowla.CentralLift

/-! # Marked path uniqueness from horizontal exclusion -/

namespace Chowla.CentralLift.Charts

variable {α ι : Type*} [Fintype ι] {G : Charts α ι} {C L : ℝ}
  {x y : α} {a b p q : ℕ} {c f : Hor ι} {A B : Coeff}

lemma Compare.anchor (h : G.Compare C x y a b c A) (ha : 0 < a) :
    ∃ k : ℤ, ∀ t : ℝ, Controlled G.B C (G.weight x t) (G.weight y (b*(t/a)))
      (vectorEval G.d (G.v x) t) (vectorEval G.d (G.v y) (b*(t/a)))
      (coeffEval G.d (G.z x) t) (coeffEval G.d (G.z y) (b*(t/a)))
      c (rightEval G.d A (t/a) + k) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun t => ?_⟩
  simpa only [mul_div_cancel₀ _ (show (a:ℝ) ≠ 0 by positivity)] using hk (t/a)

lemma Compare.discrepancy (ha : 0 < a)
    (h : G.Compare (G.ceiling L) x y a b c A)
    (k : G.Compare (G.ceiling L) x y a b f B) :
    (∀ i, |(form G.B (c-f) i:ℝ)| ≤ G.height L) ∧
    ∃ j : ℤ, ∀ t : ℝ, |t - G.h * G.X x| ≤ G.h →
      |G.test x (form G.B (c-f)) t +
        ((rightEval G.d A (t/a) + j) - rightEval G.d B (t/a))| ≤ G.accuracy L := by
  obtain ⟨m,hm⟩ := h.anchor ha
  obtain ⟨n,hn⟩ := k.anchor ha
  constructor
  · have hw : G.weight x (G.h*G.X x) ≤ 2^G.n := by
      rw [G.weight_center]
      exact one_le_pow₀ (by norm_num)
    exact form_bound G.hB ((hm _).difference G.hB (hn _) hw).1
  refine ⟨m-n+lattice G.B c f,?_⟩
  intro t ht
  have hw : G.weight x t ≤ 2^G.n := by
    simpa using G.weight_small (x := x) (q := 1) (t := t) one_pos (by simpa)
  have hh := ((hm t).difference G.hB (hn t) hw).2
  rw [test,linear_form,Int.cast_add,Int.cast_sub,accuracy,K]
  convert hh using 2
  ring

def Clean (G : Charts α ι) (L : ℝ) (bad : α → Finset ℕ) :=
  ∀ (x : α) (u : Hor ι), u ≠ 0 → (∀ i, |(u i:ℝ)| ≤ G.height L) →
    ∀ p ∈ G.P, ∀ q ∈ G.P, p ∉ bad x → q ∉ bad x →
      ∀ D : Coeff, ¬∀ t : ℝ, |t-G.h*G.X x| ≤ G.h →
        |G.test x u t - rightEval G.d D (t/(p*q:ℕ))| ≤ G.accuracy L

lemma Clean.unique {bad : α → Finset ℕ} (hc : G.Clean L bad) (hl : G.Long L)
    (hp : p ∈ G.P) (hq : q ∈ G.P) (hxp : p ∉ bad x) (hxq : q ∉ bad x)
    (h : G.Compare (G.ceiling L) x y (p*q) b c A)
    (k : G.Compare (G.ceiling L) x y (p*q) b f B) :
    ∀ i : ℕ, 0 < i → i ≤ G.d → A i = B i := by
  have ha : 0 < p*q := Nat.mul_pos (G.pos.prime _ hp).pos (G.pos.prime _ hq).pos
  obtain ⟨hform,j,hj⟩ := Compare.discrepancy ha h k
  have hf : form G.B (c-f) = 0 := by
    by_contra hne
    apply hc x _ hne hform p hp q hq hxp hxq (plusConst (B-A) (-j))
    intro t ht
    rw [plusConst_eval,sub_eq_add_neg B A,eval_add,eval_neg,Int.cast_neg]
    convert hj t ht using 2
    ring
  intro i hi hid
  have he (t : ℝ) (ht : |t-G.h*G.X x| ≤ G.h) :
      |(rightEval G.d A (t/(p*q:ℕ))+j) - (rightEval G.d B (t/(p*q:ℕ))+(0:ℤ))| ≤
        G.accuracy L := by
    simpa only [hf,test,linear_zero,zero_add,Int.cast_zero,add_zero] using hj t ht
  have heq := compare_scaled ha ha he (G.long_pair hl hp hq) i hi hid
  exact mul_right_cancel₀ (show ((p*q:ℕ):ℤ)^i ≠ 0 by positivity) heq

def levels (G : Charts α ι) (L : ℝ) : ℕ → ℝ
  | 0 => L
  | n+1 => G.jump (levels G L n)

lemma levels_mono (G : Charts α ι) (L : ℝ) : Monotone (G.levels L) :=
  monotone_nat_of_le_succ fun _ => G.jump_large _

def Path (G : Charts α ι) (L : ℝ) (n : ℕ) (x y : α) (a b : ℕ) (A : Coeff) : Prop :=
  1 ≤ n ∧ ∃ c, G.Compare (G.levels L n) x y a b c A

def separation {bad : α → Finset ℕ} (hC : 1/10 ≤ C) (hw : G.Wide L)
    (hc : G.Clean L bad) (hl : G.Long L) :
    Separation (G.geometry C L hC hw) where
  bad := bad
  Path := G.Path L
  one := by
    intro x y p q r c A hp hq hr h
    change G.Comp L (x,p) (y,q) c A at h
    exact ⟨le_rfl,c,(h.2.2.dilate r).mono (G.jump_large L)⟩
  append := by
    rintro n x y z a b d A B hn ⟨h₁,c,hc⟩ ⟨_,f,hf⟩
    exact ⟨Nat.succ_pos _,c+f,hc.chain (hf.mono (G.levels_mono L h₁))⟩
  unique := by
    rintro n x y p q b A B hn hp hq hxp hxq ⟨_,c,hc'⟩ ⟨_,f,hf⟩
    exact hc.unique hl hp hq hxp hxq
      (hc'.mono (G.levels_mono L (by decide : 1 ≤ 3))) (hf.mono (G.levels_mono L hn))

end Chowla.CentralLift.Charts
end
end

-- Chowla.CentralLift.Budget
/-! # One quantitative budget for the concrete lifting geometry -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift.Charts
variable {α ι : Type*} [Fintype ι] (G : Charts α ι)

/-- The maximal radius used in eleven moves, followed by covering and
regularity. The recursion has fixed length, independent of the number of lifts. -/
def moves (K : ℝ) : ℕ → ℝ
  | 0 => G.grow (startCost G.d K)
  | i+1 => G.grow (G.grow (G.grow (G.grow (moves K i))))

def last (K : ℝ) := G.grow (G.grow (G.moves K 11))

/-- The ceiling after the last covering move. Keep its specification separate
so later polynomial bounds can use it without expanding the eleven rounds. -/
private theorem limit_exists (K : ℝ) : ∃ L : ℝ, L = G.grow (G.last K) :=
  ⟨_, rfl⟩

def limit (K : ℝ) : ℝ := Classical.choose (G.limit_exists K)

lemma limit_eq (K : ℝ) : G.limit K = G.grow (G.last K) :=
  Classical.choose_spec (G.limit_exists K)

def colors (K : ℝ) := paletteSize ι (G.radius (startCost G.d K))
def colorCap (K : ℝ) := paletteSize ι (G.radius (G.limit K))

def load (K : ℝ) : ℕ :=
  let L := G.limit K
  let R := G.last K
  let J := G.colorCap K
  let pack := 4 * (J * Chowla.Clusters.width L) * Chowla.Clusters.width (2 * R)
  let move := J * Chowla.Clusters.width (6*R) * ((Chowla.Clusters.width R)^2 + (Chowla.Clusters.width R)^4)
  max (Chowla.Clusters.width L) (max J (max pack (max (2*move) (4*paletteSize ι (G.height L)))))

/-- Original-coordinate exclusion, before any exceptional labels are chosen. -/
def Excludes (K : ℝ) :=
  ∀ (x : α) (u : Hor ι), u ≠ 0 → (∀ i, |(u i:ℝ)| ≤ G.height (G.limit K)) →
    ∀ D : Coeff, ¬∀ t : ℝ, |t-G.h*G.X x| ≤ G.h →
      |G.test x u t - rightEval G.d D t| ≤ G.accuracy (G.limit K)

lemma long_wide {L : ℝ} (h : G.Long L) : G.Wide L := by
  have hq : 1 ≤ 2*G.Q := by linarith [show 1 ≤ G.Q from G.pos.hQ]
  have hq' := zero_lt_one.trans_le hq
  have hc : 0 ≤ G.ceiling L := zero_le_one.trans ((le_max_left _ _).trans (G.jump_ge _))
  have he : 2*G.radius L * (2^G.n)^2 ≤ 2*G.accuracy L := by
    have hle : 2*G.radius L ≤ blend G.K (G.ceiling L) :=
      (mul_le_mul_of_nonneg_left (G.jump_large (G.radius L)) (by norm_num)).trans
        (blend_ge G.kpos hc)
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (by change G.accuracy L ≤ 2*G.accuracy L; linarith [G.acc_nonneg L])
  unfold Wide
  rw [lt_div_iff₀ hq',mul_right_comm,← pow_succ]
  apply lt_of_le_of_lt _ h
  exact mul_le_mul (pow_le_pow_right₀ hq (by decide : 2+1 ≤ 4))
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left he (zero_le_one.trans (Poly.interpolation_ge _))))
    (zero_le_one.trans (le_max_left _ _)) (by positivity)

variable {G} {K : ℝ}

theorem Excludes.clean (h : G.Excludes K) (hl : G.Long (G.limit K)) :
    ∃ bad : α → Finset ℕ, G.Clean (G.limit K) bad ∧
      ∀ x, (bad x).card ≤ 2*paletteSize ι (G.height (G.limit K)) := by
  classical
  let L := G.limit K
  let A := (box (G.height L) (0 : ι → ℝ)).filter
    (fun u => u ≠ 0 ∧ ∀ i, |(u i:ℝ)| ≤ G.height L)
  have hU : 1 ≤ 2*G.Q := by linarith [show 1 ≤ G.Q from G.pos.hQ]
  have hx (x : α) := Forbidden.finite (c := G.h*G.X x) (f := G.test x) G.pos.prime
    (fun p hp => (G.pos.band p hp).2) hU hl A
    (fun u hu => h x u (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2)
  choose bad hbad hsep using hx
  refine ⟨bad,?_,fun x => (hbad x).trans (Nat.mul_le_mul_left _ ?_)⟩
  · intro x u hne hu
    exact hsep x u (mem_filter.mpr ⟨mem_box (fun i => by simpa using hu i),hne,hu⟩)
  exact (card_filter_le _ _).trans (box_card _ _).le

def setup (G : Charts α ι) (K : ℝ) (hl : G.Long (G.limit K)) : Geometry α ι :=
  G.geometry (startCost G.d K) (G.limit K)
    ((by norm_num : (1:ℝ)/10 ≤ 1).trans (startCost_ge _ _)) (G.long_wide (L := G.limit K) hl)

def marking (G : Charts α ι) (K : ℝ) (hl : G.Long (G.limit K)) (bad : α → Finset ℕ)
    (hc : G.Clean (G.limit K) bad) : Separation (G.setup K hl) :=
  separation ((by norm_num : (1:ℝ)/10 ≤ 1).trans (startCost_ge _ _)) (G.long_wide (L := G.limit K) hl) hc hl

lemma moves_eq (hl : G.Long (G.limit K)) (i : ℕ) :
    (G.setup K hl).start.radii (G.setup K hl).start.initial i = G.moves K i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Scheme.radii_succ,ih]
    rfl

theorem fits (hl : G.Long (G.limit K)) (hN : 1 ≤ G.pos.N)
    (hbig : 2 ≤ G.pos.N^((3:ℝ)/10000)) (hc : (G.load K:ℝ) ≤ G.pos.N^((4:ℝ)/100))
    (he : G.Excludes K) : ∃ S : Separation (G.setup K hl), Fits S := by
  obtain ⟨bad,hclean,hbad⟩ := he.clean hl
  have hsmall := hc.trans (Real.rpow_le_rpow_of_exponent_le hN (show (4:ℝ)/100 ≤ 9/10 by norm_num))
  unfold load at hsmall hc
  simp only [Nat.cast_max,max_le_iff] at hsmall hc
  refine ⟨G.marking K hl bad hclean,hN,hbig,?_,hc.1,?_,?_,?_,?_⟩
  · rw [moves_eq]
    exact (G.limit_eq K).symm.le
  · exact hsmall.2.1
  · rw [moves_eq]
    exact hsmall.2.2.1
  · rw [moves_eq]
    have hm := hsmall.2.2.2.1
    rw [Nat.cast_mul,Nat.cast_ofNat] at hm
    exact hm
  intro x
  change ((bad x).card:ℝ) ≤ G.pos.N^((9:ℝ)/10)/2
  have hm := hsmall.2.2.2.2
  have hb : ((bad x).card:ℝ) ≤ ((2*paletteSize ι (G.height (G.limit K)):ℕ):ℝ) := Nat.cast_le.mpr (hbad x)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm hb
  linarith

variable {E : Edges α} {Y : ℝ}

lemma frame_respects (hp : Positions E G.X G.P Y G.Q) (hz : G.pos.φ = 0) :
    G.pos.Respects E := by
  intro x y p q h
  refine ⟨(hp.labels h).1,(hp.labels h).2,(hp.loc h).trans (le_of_eq (by ring)),?_⟩
  have hH := G.pos.hH
  apply Near.of_abs
  rw [hz]
  simp only [Pi.zero_apply,mul_zero,sub_zero,abs_zero]
  positivity

lemma Input.respects (hi : G.Input K E) (hl : G.Long (G.limit K)) (hK : 0 ≤ K)
    (hp : Positions E G.X G.P Y G.Q) (hz : G.pos.φ = 0) : (G.setup K hl).Respects E := by
  refine ⟨frame_respects hp hz,?_⟩
  intro x y p q h
  obtain ⟨c,A,⟨he⟩⟩ := hi h
  exact ⟨c,_,compare_input hK (hp.labels h).1 (hp.labels h).2 (hp.loc h) he⟩

end Chowla.CentralLift.Charts
end
end

-- Chowla.CentralLift.Polynomial
/-! # Polynomial dependence of central lifting on the original data

A bound uniform in the position set, the graph and the polynomial
coefficients. The exponent depends only on dimension and degree.
-/

noncomputable section
noncomputable section
open Finset Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

universe u v
structure Sample (r k : ℕ) where
  A : Type u
  I : Type v
  [inst : Fintype I]
  G : Charts A I
  rank : Fintype.card I = r
  degree : G.d = k
  K : ℝ
  T : ℝ
  hK : 0 ≤ K
  bound : K ≤ T
  coeff : G.D ≤ T

instance instSampleIndex {r k : ℕ} (S : Sample r k) : Fintype S.I := S.inst

namespace Sample
variable {r k : ℕ}

abbrev Paid (f : Sample.{u,v} r k → ℝ) := PowerControl Sample.T f
variable {f g : Sample.{u,v} r k → ℝ}

lemma constant {a : ℝ} (ha : 0 ≤ a) : Paid (r := r) (k := k) (fun _ => a) :=
  PowerControl.const _ ha

lemma scale : Paid (r := r) (k := k) (fun s => s.K) :=
  (PowerControl.input Sample.T).down (fun s _ => ⟨s.hK,s.bound⟩)

lemma coefficient : Paid (r := r) (k := k) (fun s => s.G.D) :=
  (PowerControl.input Sample.T).down (fun s _ => ⟨s.G.hB.nonneg,s.coeff⟩)

lemma dimension : Paid (r := r) (k := k) (fun s => (Fintype.card s.I:ℝ)) := by
  simp only [rank]
  exact constant (Nat.cast_nonneg _)

lemma matrix : Paid (r := r) (k := k) (fun s => s.G.K) :=
  (dimension.pow 2).mul coefficient

lemma combined (hf : Paid f) : Paid (fun s => blend s.G.K (f s)) :=
  ((constant (by norm_num : (0:ℝ) ≤ 2)).mul hf).add (matrix.mul (hf.pow 2))

lemma jump (hf : Paid f) : Paid (fun s => s.G.jump (f s)) :=
  combined (((constant zero_le_one).sup hf).pow 3)

lemma grow (hf : Paid f) : Paid (fun s => s.G.grow (f s)) :=
  (constant (by norm_num : (0:ℝ) ≤ 2)).mul (jump (jump hf))

lemma start : Paid (r := r) (k := k) (fun s => startCost s.G.d s.K) := by
  simp only [degree,startCost]
  exact (constant (by positivity)).sup
    (((constant (windowCost_pos _).le).mul scale).mul (constant (by positivity)))

lemma moves (i : ℕ) : Paid (r := r) (k := k) (fun s => s.G.moves s.K i) := by
  induction i with
  | zero => exact grow start
  | succ i ih => exact grow (grow (grow (grow ih)))

lemma last : Paid (r := r) (k := k) (fun s => s.G.last s.K) :=
  grow (grow (moves 11))

lemma limit : Paid (r := r) (k := k) (fun s => s.G.limit s.K) := by
  simp only [Charts.limit_eq]
  exact grow last

lemma ceil : Paid (r := r) (k := k) (fun s => s.G.ceiling (s.G.limit s.K)) :=
  jump (jump (jump limit))

lemma two : Paid (r := r) (k := k) (fun _ => 2) := constant (by norm_num)

lemma scale_degree : Paid (r := r) (k := k) (fun s => (2:ℝ)^s.G.n) := by
  simp only [Charts.n,degree]
  exact constant (by positivity)

lemma height : Paid (r := r) (k := k) (fun s => s.G.height (s.G.limit s.K)) :=
  (two.mul dimension).mul (coefficient.mul ((two.mul ceil).mul scale_degree))

lemma accuracy : Paid (r := r) (k := k) (fun s => s.G.accuracy (s.G.limit s.K)) :=
  (combined ceil).mul (scale_degree.pow 2)

lemma palette (hf : Paid f) : Paid (fun s => (paletteSize s.I (f s):ℝ)) := by
  simp only [paletteSize,rank,digits,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat]
  exact ((two.mul (hf.add (constant zero_le_one)).ceil).add (constant zero_le_one)).pow r

lemma width (hf : Paid f) : Paid (fun s => (Clusters.width (f s):ℝ)) := by
  apply ((two.mul hf).add (constant zero_le_one)).down
  intro s hs
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [Clusters.width,Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le (mul_nonneg (by norm_num) (hf.nonneg hs))) le_rfl

lemma colors : Paid (r := r) (k := k) (fun s => (s.G.colors s.K:ℝ)) :=
  palette (jump (jump start))

lemma colorCap : Paid (r := r) (k := k) (fun s => (s.G.colorCap s.K:ℝ)) :=
  palette (jump (jump limit))

lemma load : Paid (r := r) (k := k) (fun s => (s.G.load s.K:ℝ)) := by
  have hL := width (limit (r := r) (k := k))
  have hR := width (last (r := r) (k := k))
  have hJ := colorCap (r := r) (k := k)
  have hp := ((constant (by norm_num : (0:ℝ) ≤ 4)).mul (hJ.mul hL)).mul (width (two.mul last))
  have hm := (hJ.mul (width ((constant (by norm_num : (0:ℝ) ≤ 6)).mul last))).mul
    ((hR.pow 2).add (hR.pow 4))
  have hh := (constant (by norm_num : (0:ℝ) ≤ 4)).mul
    (palette (height (r := r) (k := k)))
  simp only [Charts.load,Nat.cast_max,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  exact hL.sup (hJ.sup (hp.sup ((two.mul hm).sup hh)))

lemma margin : Paid (r := r) (k := k)
    (fun s => max 1 (Poly.interpolation s.G.d * (2*s.G.accuracy (s.G.limit s.K)))) := by
  simp only [degree]
  exact (constant zero_le_one).sup
    ((constant (zero_le_one.trans (Poly.interpolation_ge _))).mul (two.mul accuracy))

end Sample

namespace Charts

theorem polynomial (r k : ℕ) :
    ∃ C : ℕ, 5 ≤ C ∧ ∀ {α : Type u} {ι : Type v} [Fintype ι] (G : Charts α ι) (K T : ℝ),
    Fintype.card ι = r → G.d = k → 2 ≤ T → 0 ≤ K → K ≤ T → G.D ≤ T →
      1 + (G.colors K:ℝ) ≤ T^C ∧ (G.load K:ℝ) ≤ T^C ∧
      G.height (G.limit K) ≤ T^C ∧ G.accuracy (G.limit K) ≤ T^C ∧
      ((2*G.Q)^4*T^C < G.h → G.Long (G.limit K)) := by
  have h : Sample.Paid (r := r) (k := k) (fun s : Sample.{u,v} r k =>
      max (1 + (s.G.colors s.K:ℝ)) (max (s.G.load s.K:ℝ)
      (max (s.G.height (s.G.limit s.K)) (max (s.G.accuracy (s.G.limit s.K))
        (max 1 (Poly.interpolation s.G.d * (2*s.G.accuracy (s.G.limit s.K)))))))) :=
    ((Sample.constant zero_le_one).add Sample.colors).sup
      (Sample.load.sup (Sample.height.sup (Sample.accuracy.sup Sample.margin)))
  obtain ⟨n,hn⟩ := h
  refine ⟨max 5 n,le_max_left _ _,?_⟩
  intro α ι fin G K T hr hd hT hK hk hD
  let s : Sample r k := ⟨α,ι,G,hr,hd,K,T,hK,hk,hD⟩
  have ha := (hn s hT).2.trans (pow_le_pow_right₀
    (show 1 ≤ T by linarith) (le_max_right 5 n))
  simp only [max_le_iff] at ha
  refine ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,?_⟩
  intro hl
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (max_le ha.2.2.2.2.1 ha.2.2.2.2.2)
      (pow_nonneg (mul_nonneg (by norm_num) G.pos.Qpos.le) 4)) hl

lemma window_long {Y Q t : ℝ} {N : ℕ} (hs : Scale Y Q N)
    (ht : t ≤ (N:ℝ)^densityGap) : (2*Q)^4*t < Q^20 := by
  have hQ := hs.q16
  have hn : 1 ≤ (N:ℝ) := by linarith [hs.n16]
  have h₁ : t ≤ 3*Q := ht.trans
    ((Real.rpow_le_rpow_of_exponent_le hn
      (show densityGap ≤ 1 by unfold densityGap; norm_num)).trans
        (by rw [Real.rpow_one]; exact hs.count))
  have h₂ : 48 < Q^15 := by
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by linarith : 1 ≤ Q) (show 2 ≤ 15 by decide))
    nlinarith
  have hq := hs.qpos
  calc
    _ ≤ (2*Q)^4*(3*Q) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = Q^5 * 48 := by ring
    _ < Q^5 * Q^15 := mul_lt_mul_of_pos_left h₂ (by positivity)
    _ = _ := by rw [← pow_add]

lemma density_bound {α ι : Type*} [Fintype α] [Fintype ι] {G : Charts α ι}
    {E : Edges α} {T Y : ℝ} {C : ℕ} (hT : 2 ≤ T) (hC : 5 ≤ C)
    (hp : Positions E G.X G.P Y G.Q)
    (hd : Y * G.pos.N^2 ≤ T * countEdges E univ univ) :
    8*(T^C)⁻¹*(Fintype.card α : ℝ)*G.pos.N^2 ≤ countEdges E univ univ := by
  have ht : 0 < T := by linarith
  have hM : 16*T ≤ T^C := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ T) hC)
    rw [show (5:ℕ) = 4+1 by rfl,pow_succ]
    have hv := pow_le_pow_left₀ (by norm_num) hT 4
    norm_num at hv
    exact mul_le_mul_of_nonneg_right hv ht.le
  have hY : (Fintype.card α : ℝ) ≤ 2*Y := by simpa using hp.card_bound univ
  have he : 0 ≤ countEdges E univ univ := by unfold countEdges; positivity
  rw [show 8*(T^C)⁻¹*(Fintype.card α : ℝ)*G.pos.N^2 =
      8*(Fintype.card α : ℝ)*G.pos.N^2 / T^C by rw [div_eq_mul_inv]; ring,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 8*(2*Y)*G.pos.N^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by norm_num)) (sq_nonneg _)
    _ = 16*(Y * G.pos.N^2) := by ring
    _ ≤ 16*(T * countEdges E univ univ) := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = countEdges E univ univ * (16*T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM he

/-- Supply every graph and scale inequality for the geometric theorem
from one power of T. The density is measured against Y, and need only
be at least the reciprocal of T. -/
theorem polynomial_inputs (r k : ℕ) :
    ∃ C : ℕ, 5 ≤ C ∧
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq α]
      (G : Charts α ι) (E : Edges α) (K T Y : ℝ),
    Fintype.card ι = r → G.d = k → 2 ≤ T → 0 ≤ K → K ≤ T → G.D ≤ T →
    Scale Y G.Q G.P.card → T^C ≤ G.pos.N^densityGap → G.Q^20 ≤ G.h →
    Positions E G.X G.P Y G.Q → Y * G.pos.N^2 ≤ T * countEdges E univ univ →
    let d := (T^C)⁻¹
    0 < d ∧ d ≤ 1 ∧ (1+G.colors K : ℝ)*d ≤ 1 ∧ G.pos.N ^ (-densityGap) ≤ 8*d ∧
    8*d*(Fintype.card α : ℝ)*G.pos.N^2 ≤ countEdges E univ univ ∧ G.Long (G.limit K) ∧
    (G.load K:ℝ) ≤ G.pos.N^((4:ℝ)/100) ∧ G.height (G.limit K) ≤ T^C ∧
    G.accuracy (G.limit K) ≤ T^C := by
  obtain ⟨C,hC,h⟩ := polynomial.{u,v} r k
  refine ⟨C,hC,?_⟩
  intro α ι inst fin dec G E K T Y hr hk hT hK hb hD hs ht hh hp hd
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h G K T hr hk hT hK hb hD
  have hT' : 1 ≤ T := by linarith
  have hN : 1 ≤ G.pos.N := by
    change 1 ≤ (G.P.card:ℝ)
    linarith [hs.n16]
  have hT₀ := zero_lt_one.trans_le hT'
  have hn := zero_le_one.trans hN
  refine ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hT'),?_,?_,
    density_bound hT hC hp hd,h₅ ((window_long hs ht).trans_le hh),?_,h₃,h₄⟩
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact h₁
  · rw [Real.rpow_neg hn]
    have hle := one_div_le_one_div_of_le (pow_pos hT₀ C) ht
    rw [one_div,one_div] at hle
    exact hle.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact h₂.trans (ht.trans (Real.rpow_le_rpow_of_exponent_le hN (by unfold densityGap; norm_num)))

lemma excludes_of_height {α ι : Type*} [Fintype ι] {G : Charts α ι} {K R : ℝ}
    (hh : G.height (G.limit K) ≤ R) (ha : G.accuracy (G.limit K) ≤ R)
    (he : ∀ (x : α) (a : Hor ι), a ≠ 0 → (∀ i, |(a i:ℝ)| ≤ R) →
      ∀ D : Coeff, ¬∀ t : ℝ, |t-G.h*G.X x| ≤ G.h →
        |G.test x a t - rightEval G.d D t| ≤ R) : G.Excludes K := by
  intro x a hne h D hx
  exact he x a hne (fun i => (h i).trans hh) D (fun t ht => (hx t ht).trans ha)

end Charts
end Chowla.CentralLift
end
end

-- Chowla.PrimeTwist.GraphTransfer
/-!
# Transferring the actual iterated lift

The support condition keeps the mass unchanged upon restriction to
the retained vertices. The comparison correction supplies exactly
the coefficient divisibility consumed by rational clearance.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  {F : CentralLift.Geometry ι α} {V : Finset ι} {E G : Edges ι}
  {τ : ι → CentralLift.Coeff} {d Y : ℝ} {M : ℕ}

omit [Fintype α] [DecidableEq ι] in
theorem support_count {E : Edges ι} {V : Finset ι}
    (h : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ∈ V ∧ y ∈ V) :
    countEdges E univ univ = countEdges E V V := by
  have he : ∀ x y, x ∉ V ∨ y ∉ V → (E x y).card = 0 := by
    intro x y hx
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨⟨p,q⟩, hpq⟩
    exact hx.elim (fun h' => h' (h hpq).1) (fun h' => h' (h hpq).2)
  unfold countEdges
  congr 1
  symm
  calc
    _ = ∑ x ∈ V, ∑ y : ι, (E x y).card :=
      sum_congr rfl fun x _ => sum_subset (subset_univ _) fun y _ hy => he x y (.inr hy)
    _ = _ := sum_subset (subset_univ _) fun x _ hx => sum_eq_zero fun y _ => he x y (.inl hx)

omit [Fintype α] in
theorem terminal_mass (g : CentralLift.Terminal F Y d E G V M τ)
    (hP : F.pos.P = dyadicPrimes F.pos.Q) (hp : 0 < ((dyadicPrimes F.pos.Q).card : ℝ)) :
    CentralLift.sideSize d ^ 2 * Y ≤ edgeMass F.pos.Q G V := by
  have h := g.mass
  rw [support_count g.support] at h
  change CentralLift.sideSize d ^ 2 * (Y * (F.pos.P.card : ℝ)^2) ≤ countEdges G V V at h
  rw [hP] at h
  rw [edgeMass, le_div_iff₀ (by positivity), mul_assoc]
  exact h

def OriginalEdges (F : CentralLift.Geometry ι α) (B : Bracket α)
    (K h : ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (E : Edges ι) : Prop :=
  ∀ ⦃i j p q⦄, (p,q) ∈ E i j →
    ∃ (c : α → ℤ) (D : ℕ → ℤ),
      Nonempty (PolynomialEdge B F.pos.d (v i) (v j) (z i) (z j) p q c D K
        (h * F.pos.X i / q) (h / F.pos.Q)) ∧ F.Comp F.base (i,p) (j,q) c D

theorem terminal_raw (g : CentralLift.Terminal F Y d E G V M τ)
    {B : Bracket α} {W : α → ℝ} {A : ℕ} {K h : ℝ}
    {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
    (he : OriginalEdges F B K h v z E)
    (hv : ∀ i ∈ V, HorizontalControl W F.pos.d A K h Y (F.pos.X i) (v i)) :
    RawGraph B W F.pos.d A M K h Y F.pos.Q F.pos.X v z τ G V := by
  refine ⟨g.support, hv, ?_⟩
  intro i j p q hpq
  obtain ⟨c, D, hh, hc⟩ := he (g.sub i j hpq)
  have hl := g.correction.2 hpq hc
  exact ⟨c, D, hh, fun s hs hs' => hl s hs hs'⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.GeometryBudget
/-!
# Fitting the strip estimates to the density left by the lifts

The surviving density beats a fixed negative power of the prime
count. The height needed for the strip tests is bounded by a fixed
constant times the square root of the ambient scale.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla.Paths Chowla

variable {r N A : ℕ} {d K Y ρ : ℝ}

/-- Maximal small-loss exponent used for the chart error. -/
def smallLoss (r : ℕ) : ℝ := 1 / (4 * ((r : ℝ) + 1))

theorem smallLoss_pos (r : ℕ) : 0 < smallLoss r := by unfold smallLoss; positivity

theorem smallLoss_le (r : ℕ) : smallLoss r ≤ 1 := by
  rw [smallLoss, div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) r]

theorem smallLoss_mul (r : ℕ) : smallLoss r * (r : ℝ) ≤ 1/4 := by
  rw [smallLoss, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

def sampleLoss (N A : ℕ) := enlargedError N A 1

theorem sampleLoss_one (N A : ℕ) : 1 ≤ sampleLoss N A := enlargedError_ge _ _ zero_le_one

theorem enlargedError_eq (N A : ℕ) (hK : 0 ≤ K) :
    enlargedError N A K = sampleLoss N A * K := by
  rw [sampleLoss, enlargedError, enlargedError, max_mul_of_nonneg _ _ hK]
  congr 1 <;> ring

def testConst (r N A : ℕ) :=
  (32 * ((r : ℝ) + 1) * sampleLoss N A + 1) ^ r *
    (48 * ((A : ℝ) + 1) * detectionMain + 2)

theorem testHeight_power (hY : 1 ≤ Y) (hK : 1 ≤ K) (hk : K ≤ Y ^ smallLoss r)
    (hρ : Y ^ (-(1 : ℝ)/4) ≤ ρ) (N A : ℕ) :
    testHeight r A (enlargedError N A K) ρ ≤ testConst r N A * Y ^ ((1 : ℝ)/2) := by
  have hy := zero_lt_one.trans_le hY
  have hρ' : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hs := sampleLoss_one N A
  have hs₀ := zero_lt_one.trans_le hs
  have hk₀ := zero_le_one.trans hK
  have hh := detectionMain_pos
  let M := 32 * ((r : ℝ) + 1) * sampleLoss N A + 1
  let L := 48 * ((A : ℝ) + 1) * detectionMain + 2
  have hm : 32 * ((r : ℝ) + 1) * enlargedError N A K + 1 ≤ M * Y ^ smallLoss r := by
    rw [enlargedError_eq _ _ hk₀]
    unfold M
    rw [add_mul, one_mul, mul_assoc (32 * _)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk hs₀.le) (by positivity)) (hK.trans hk)
  have hl : 48 * ((A : ℝ) + 1) * detectionMain / ρ + 2 ≤ L * Y ^ ((1 : ℝ)/4) := by
    have hρ₁ : 1 / ρ ≤ Y ^ ((1 : ℝ) / 4) := by
      have h := one_div_le_one_div_of_le (by positivity) hρ
      rw [neg_div, Real.rpow_neg hy.le, one_div (Y ^ ((1 : ℝ)/4))⁻¹, inv_inv] at h
      exact h
    unfold L
    rw [add_mul, div_eq_mul_one_div]
    exact add_le_add (mul_le_mul_of_nonneg_left hρ₁ (by positivity))
      (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hY (by norm_num)))

  have he := hK.trans (enlargedError_ge N A hk₀)
  have hm₀ : 0 ≤ M := by unfold M; positivity
  have hl₀ : 0 ≤ L := by unfold L; positivity
  have he₀ := zero_le_one.trans he
  refine (testHeight_le r A hρ' he).trans ?_
  calc
    _ ≤ (M * Y ^ smallLoss r) ^ r * (L * Y ^ ((1 : ℝ)/4)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hm _) hl (by positivity) (by positivity)
    _ = testConst r N A * Y ^ (smallLoss r * r + (1 : ℝ)/4) := by
      rw [mul_pow, Real.rpow_add hy, Real.rpow_mul_natCast hy.le]
      change _ = M^r * L * _
      ring
    _ ≤ _ := by
      have hc : 0 ≤ testConst r N A := mul_nonneg (pow_nonneg hm₀ _) hl₀
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY (by linarith [smallLoss_mul r])) hc

theorem eventually_geometry_budget (r N A : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ K ρ : ℝ, 1 ≤ K → K ≤ Y ^ smallLoss r → Y ^ (-(1 : ℝ)/4) ≤ ρ →
      testHeight r A (enlargedError N A K) ρ ≤ Y := by
  have he := Paths.absorb (show (1 : ℝ)/2 < 1 by norm_num) (testConst r N A)
  filter_upwards [eventually_ge_atTop 1, he] with Y hY he
  intro K ρ hK hk hρ
  exact (testHeight_power hY hK hk hρ N A).trans (by simpa using he)

theorem eventually_side_budget (A : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ d : ℝ, 0 < d → d ≤ 1 → N ^ (-densityGap) ≤ 8*d →
      48 * ((A : ℝ) + 1) * detectionError * N ^ (-(2 : ℝ)/3) ≤ CentralLift.sideSize d ^ 2 ∧
      N ^ (-(1 : ℝ)/4) ≤ CentralLift.sideSize d ^ 2 := by
  have h := ((bound_side 1 1 arithmeticConst_pos).div (by norm_num : (0:ℝ) < 2)).pow 2
  have he := h.absorb (show densityGap * ((7 * 2 : ℕ) : ℝ) < 1/4 by unfold densityGap; norm_num)
  have hg := Paths.absorb (show -(2:ℝ)/3 < -(1:ℝ)/4 by norm_num)
    (48 * ((A : ℝ) + 1) * detectionError)
  filter_upwards [he, hg] with N he hg
  intro d hd hd' hN
  have hh : N ^ (-(1 : ℝ)/4) ≤ CentralLift.sideSize d ^ 2 := by
    simpa only [neg_div, CentralLift.sideSize] using he d d ⟨hd, hd', by simp⟩ hN
  exact ⟨hg.trans hh, hh⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.GeometryFromLift
/-!
# A simultaneous horizontal obstruction on the retained vertices

The conclusion transfers directly from the iterated central graph.
No realization or choice of rational coefficients is required as input.
The degree, dimension and a common polynomial growth exponent are fixed.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla ErdosGRH

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  {F : CentralLift.Geometry ι α} {V : Finset ι} {E G : Edges ι}
  {τ : ι → CentralLift.Coeff} {d Y : ℝ} {M : ℕ}
  {B : Bracket α} {W : α → ℝ} {b : ℕ} {D K h : ℝ}
  {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}

/-- Transport the conclusion of the graph iteration into the complete
terminal geometry theorem. -/
theorem transfer_terminal (g : CentralLift.Terminal F Y d E G V M τ)
    (hP : F.pos.P = dyadicPrimes F.pos.Q)
    (hs : Scale Y F.pos.Q (dyadicPrimes F.pos.Q).card)
    (hg : GeometricScale (Fintype.card α) F.pos.d b Y)
    (he : OriginalEdges F B K h v z E)
    (hv : ∀ i ∈ V, HorizontalControl W F.pos.d (sampleDegree F.pos.d b)
      K h Y (F.pos.X i) (v i))
    (hh : F.pos.Q ≤ h) (hh' : h ≤ Y) (hK : 1 ≤ K) (hk : K ≤ Y^b)
    (hB : B.Bounded D) (hD : D ≤ Y^b) (hW : ∀ t, |W t| ≤ Y^b)
    (h₁ : primeThreshold (sampleDegree F.pos.d b) F.pos.Q ≤ CentralLift.sideSize d ^ 2)
    (h₂ : testHeight (Fintype.card α) (sampleDegree F.pos.d b)
      (enlargedError F.pos.d (sampleDegree F.pos.d b) K) (CentralLift.sideSize d ^ 2) ≤ Y)
    (hρ : 0 < CentralLift.sideSize d ^ 2) :
    let N := F.pos.d
    let A := sampleDegree N b
    Terminal B W N (physicalPower N b) M (length Y (dyadicPrimes F.pos.Q).card)
      D (enlargedError N A K) ((2*F.pos.Q)^N)
      (physicalError (Fintype.card α) N D K (Y^b) Y)
      h Y F.pos.Q (CentralLift.sideSize d ^ 2) F.pos.X v z τ G V := by
  have hp := g.labels
  have hl := g.walks
  rw [hP] at hp hl
  exact RawGraph.toTerminal (terminal_raw g he hv) hp hs hg hl g.large hh hh' hK hk hB hD hW
    hρ (terminal_mass g hP hs.npos) h₁ h₂

def geometryConclusion (r N b : ℕ) (D K h d Y : ℝ) (X : ι → ℝ)
    (v : ι → ℕ → α → ℝ) (V : Finset ι) : Prop :=
  let a := physicalPower N b
  let L := enlargedError N (sampleDegree N b) K
  let ρ := CentralLift.sideSize d ^ 2
  let M := formHeight r N a D L ρ
  ρ * Y ≤ V.card ∧ SmallForm N h X v V M (formSize r M (formMargin r N a D L ρ) L)

theorem eventually_geometry_from_lift (hGRH : DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (F : CentralLift.Geometry ι α)
      (B : Bracket α) (W : α → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (d D K h : ℝ) (E G : Edges ι) (V : Finset ι) (M : ℕ) (τ : ι → CentralLift.Coeff),
      Fintype.card α = r → F.pos.d = N → F.pos.P = dyadicPrimes F.pos.Q →
      Real.log Y ^ 1000000 ≤ F.pos.Q → F.pos.Q ^ 3 ≤ Y →
      0 < d → d ≤ 1 → F.pos.N ^ (-densityGap) ≤ 8*d →
      F.pos.Q ≤ h → h ≤ Y → 1 ≤ K → K ≤ Y ^ smallLoss r →
      B.Bounded D → D ≤ Y ^ b → (∀ t, |W t| ≤ Y ^ b) →
      CentralLift.Terminal F Y d E G V M τ →
      OriginalEdges F B K h v z E →
      (∀ i ∈ V, HorizontalControl W N (sampleDegree N b) K h Y (F.pos.X i) (v i)) →
      geometryConclusion r N b D K h d Y F.pos.X v V := by
  filter_upwards [eventually_terminal_geometry hGRH (physicalPower N b),
    eventually_geometricScale r N b, eventually_scale hGRH,
    eventually_geometry_budget r N (sampleDegree N b),
    eventually_counts hGRH (eventually_side_budget (sampleDegree N b))]
    with Y ht hg hs htest hside
  intro α ι _ _ _ F B W v z d D K h E G V M τ hr hN hP hQ₁ hQ₂ hd hd' hn
    hh hh' hK hk hB hD hW g he hv
  subst r N
  have hs := hs F.pos.Q hQ₁ hQ₂
  unfold Clusters.Frame.N at hn
  rw [hP] at hn
  obtain ⟨h₁, hρ⟩ := hside F.pos.Q hQ₁ hQ₂ d hd hd' hn
  have hρ' : Y ^ (-(1 : ℝ)/4) ≤ CentralLift.sideSize d ^ 2 :=
    (Real.rpow_le_rpow_of_nonpos hs.npos hs.size (by norm_num)).trans hρ
  have h₂ := htest K _ hK hk hρ'
  have hY := hs.ypos
  have hkb : K ≤ Y ^ b := by
    rw [← Real.rpow_natCast]
    exact hk.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [hs.y16])
      ((smallLoss_le _).trans (by exact_mod_cast hb)))
  have h₀ : 0 < CentralLift.sideSize d ^ 2 := lt_of_lt_of_le (by positivity) hρ'
  have hw := transfer_terminal g hP hs hg he hv hh hh' hK hkb hB hD hW h₁ h₂ h₀
  exact ⟨hw.vertex_count, ht F.pos.Q hs.lower hs.upper B W F.pos.d M _ D _ _ _ h _ F.pos.X v z τ G V hw⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Geometry
/-!
# From a balanced graph to a simultaneous integral form

The thresholds are uniform over all choices of the underlying finite
types, the polynomial coefficients and all geometric data.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla ErdosGRH

universe u v

theorem eventually_geometry (hGRH : DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (F : CentralLift.Geometry ι α) (S : CentralLift.Separation F)
      (B : Bracket α) (W : α → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (d D K h : ℝ) (E : Edges ι),
      Fintype.card α = r → F.pos.d = N → F.pos.P = dyadicPrimes F.pos.Q →
      Real.log Y ^ 1000000 ≤ F.pos.Q → F.pos.Q ^ 3 ≤ Y →
      CentralLift.Fits S → 0 < d → d ≤ 1 → (1+F.J₀)*d ≤ 1 →
      F.pos.N ^ (-densityGap) ≤ 8*d →
      F.Respects E → Positions E F.pos.X F.pos.P Y F.pos.Q → Balanced E →
      8*d*(Fintype.card ι : ℝ)*F.pos.N^2 ≤ countEdges E univ univ →
      F.pos.Q ≤ h → h ≤ Y → 1 ≤ K → K ≤ Y ^ smallLoss r →
      B.Bounded D → D ≤ Y ^ b → (∀ t, |W t| ≤ Y ^ b) →
      OriginalEdges F B K h v z E →
      (∀ i, HorizontalControl W N (sampleDegree N b) K h Y (F.pos.X i) (v i)) →
      ∃ V : Finset ι, geometryConclusion r N b D K h d Y F.pos.X v V := by
  filter_upwards [CentralLift.eventually_terminal.{v,u} hGRH,
    eventually_geometry_from_lift.{u,v} hGRH r N b hb] with Y ht hg
  intro α ι _ _ _ _ F S B W v z d D K h E hr hN hP hQ₁ hQ₂ hS hd hd' hj hn
    hE hp hsym hm hh hh' hK hk hB hD hW he hv
  obtain ⟨G, V, M, τ, ht'⟩ := ht ι α F S E d hP hQ₁ hQ₂ hS hd hd' hj hn hE hp hsym hm
  exact ⟨V, hg F B W v z d D K h E G V M τ hr hN hP hQ₁ hQ₂ hd hd' hn
    hh hh' hK hk hB hD hW ht' he (fun i _ => hv i)⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ConcreteGeometry
/-!
# The obstruction for the original polynomial comparisons

The comparison used by the central lift truncates an integer polynomial
above the fixed degree. The same polynomial can then be used at the
terminal stage, since truncation does not change its evaluation.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla ErdosGRH

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  {G : CentralLift.Charts ι α} {E : Edges ι} {Y K : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem polynomial_truncate {x y : ι} {p q : ℕ} {c : α → ℤ} {A : ℕ → ℤ}
    (e : G.Original x y p q K c A) :
    Nonempty (G.Original x y p q K c (CentralLift.truncate G.d A)) := by
  refine ⟨⟨e.e, e.g, e.edeg, e.gdeg, e.esmall, e.gsmall, e.horizontal, ?_⟩⟩
  intro t
  rw [CentralLift.eval_truncate]
  exact e.central t

omit [Fintype ι] [DecidableEq ι] in
theorem input_original (e : G.Input K E) (hl : G.Long (G.limit K)) (hK : 0 ≤ K)
    (hp : Positions E G.X G.P Y G.Q) :
    OriginalEdges (G.setup K hl) G.B K G.h G.v G.z E := by
  intro i j p q hpq
  obtain ⟨c, A, ⟨he⟩⟩ := e hpq
  exact ⟨c, _, polynomial_truncate he,
    CentralLift.Charts.compare_input hK (hp.labels hpq).1 (hp.labels hpq).2 (hp.loc hpq) he⟩

universe u v

/-- The simultaneous integral form on an inverse-polynomial fraction
of vertices after excluding small local obstructions. -/
theorem eventually_concrete_geometry (hGRH : DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (G : CentralLift.Charts ι α) (W : α → ℝ) (d K : ℝ) (E : Edges ι),
      Fintype.card α = r → G.d = N → G.P = dyadicPrimes G.Q → G.pos.φ = 0 →
      Real.log Y ^ 1000000 ≤ G.Q → G.Q ^ 3 ≤ Y →
      0 < d → d ≤ 1 → (1+G.colors K : ℝ)*d ≤ 1 →
      G.pos.N ^ (-densityGap) ≤ 8*d →
      Positions E G.X G.P Y G.Q → Balanced E →
      8*d*(Fintype.card ι : ℝ)*G.pos.N^2 ≤ countEdges E univ univ →
      G.Q ≤ G.h → G.h ≤ Y → 1 ≤ K → K ≤ Y ^ smallLoss r →
      G.D ≤ Y ^ b → (∀ t, |W t| ≤ Y ^ b) →
      G.Input K E → G.Long (G.limit K) → (G.load K:ℝ) ≤ G.pos.N^((4:ℝ)/100) →
      G.Excludes K → (∀ i, HorizontalControl W N (sampleDegree N b) K G.h Y (G.X i) (G.v i)) →
      ∃ V : Finset ι, geometryConclusion r N b G.D K G.h d Y G.X G.v V := by
  have he : ∀ᶠ n : ℝ in atTop, 2 ≤ n^((3:ℝ)/10000) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/10000)).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_geometry.{u,v} hGRH r N b hb,
    eventually_scale hGRH, eventually_counts hGRH he] with Y hg hs hn
  intro α ι _ _ _ _ G W d K E hr hN hP hz hQ₁ hQ₂ hd hd' hj hl hp hsym hm
    hh hh' hK hk hD hW hi hlong hload hex hv
  have h₁ := hs G.Q hQ₁ hQ₂
  have h₂ := hn G.Q hQ₁ hQ₂
  rw [← hP] at h₁ h₂
  obtain ⟨S,hS⟩ := CentralLift.Charts.fits hlong
    (by change (1:ℝ) ≤ G.P.card; linarith [h₁.n16]) h₂ hload hex
  have hK₀ := zero_le_one.trans hK
  exact hg (G.setup K hlong) S G.B W G.v G.z d G.D K G.h E hr hN hP hQ₁ hQ₂ hS
    hd hd' hj hl (hi.respects hlong hK₀ hp hz) hp hsym hm hh hh' hK hk G.hB hD hW
    (input_original hi hlong hK₀ hp) hv

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.PolynomialHeight
/-!
# Polynomial cost of the simultaneous form

The denominator and analytic accuracy of the output form are bounded by
a fixed power of a common input bound for the bracket coefficients, the
horizontal error and the reciprocal edge density.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Paths Chowla

namespace PowerControl

variable {β : Type*} {T D K R d ρ : β → ℝ}

theorem side (hd : PowerControl T (fun x => (d x)⁻¹))
    (h : ∀ x, 2 ≤ T x → 0 < d x ∧ d x ≤ 1) :
    PowerControl T (fun x => (CentralLift.sideSize (d x) ^ 2)⁻¹) := by
  obtain ⟨a, ha, he⟩ := ((bound_side 1 1 arithmeticConst_pos).div
    (by norm_num : (0:ℝ) < 2)).pow 2
  refine ((const T (inv_nonneg.mpr ha.le)).mul (hd.pow (7*2))).down ?_
  intro x hx
  obtain ⟨h₁, h₂⟩ := h x hx
  have hb := he (d x) (d x) ⟨h₁,h₂,by simp⟩
  have hh := one_div_le_one_div_of_le (by positivity) hb
  rw [one_div, one_div, mul_inv] at hh
  refine ⟨by positivity, ?_⟩
  rw [inv_pow]
  exact hh

theorem enlarged (hK : PowerControl T K) (N A : ℕ) :
    PowerControl T (fun x => enlargedError N A (K x)) := by
  refine ((const T (zero_le_one.trans (sampleLoss_one N A))).mul hK).down fun x hx => ?_
  rw [enlargedError_eq N A (hK.nonneg hx)]
  exact ⟨mul_nonneg (zero_le_one.trans (sampleLoss_one _ _)) (hK.nonneg hx), le_rfl⟩

theorem height (hD : PowerControl T D) (hK : PowerControl T K)
    (hρ : PowerControl T (fun x => (ρ x)⁻¹)) (r N a : ℕ) :
    PowerControl T (fun x => formHeight r N a (D x) (K x) (ρ x)) := by
  have h₂ := const T (by norm_num : (0:ℝ) ≤ 2)
  exact (h₂.mul hD).sup ((h₂.mul (hK.tests hρ r (geometryHeight N a))).add h₂)

theorem loss (hD : PowerControl T D) (hK : PowerControl T K) (r N A : ℕ) :
    PowerControl T (fun x => centralLoss r N A (D x) (K x)) := by
  have hr := const T (sq_nonneg (r:ℝ))
  have h₃ := const T (by norm_num : (0:ℝ) ≤ 3)
  have hc := const T (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (chartApproxError_nonneg N A))
  exact (hK.add (h₃.mul ((hr.mul hD).mul (hK.pow 2)))).add hc

theorem central (hD : PowerControl T D) (hK : PowerControl T K)
    (hR : PowerControl T R) (r N A : ℕ) :
    PowerControl T (fun x => centralMargin r N A (D x) (K x) (R x)) := by
  have h₁ := const T zero_le_one
  have h₂ := const T (by norm_num : (0:ℝ) ≤ 2)
  have hc := const T (chartConstant_pos A).le
  exact ((hc.mul ((hR.add h₁).pow (A+1))).mul (hD.loss hK r N A)).sup ((h₂.mul hR).add h₁)

theorem margin (hD : PowerControl T D) (hK : PowerControl T K)
    (hρ : PowerControl T (fun x => (ρ x)⁻¹)) (r N a : ℕ) :
    PowerControl T (fun x => formMargin r N a (D x) (K x) (ρ x)) :=
  hD.central hK (hK.tests hρ r (geometryHeight N a)) r N (geometryHeight N a)

theorem size (hD : PowerControl T D) (hK : PowerControl T K)
    (hρ : PowerControl T (fun x => (ρ x)⁻¹)) (r N a : ℕ) :
    PowerControl T (fun x =>
      formSize r (formHeight r N a (D x) (K x) (ρ x))
        (formMargin r N a (D x) (K x) (ρ x)) (K x)) := by
  have hr := const T (Nat.cast_nonneg (α := ℝ) r)
  have h₂ := const T (by norm_num : (0:ℝ) ≤ 2)
  exact ((hr.mul (hD.height hK hρ r N a)).mul hK).add (h₂.mul (hD.margin hK hρ r N a))

end PowerControl

structure GeometricCost where
  T : ℝ
  D : ℝ
  K : ℝ
  d : ℝ
  bracket : 0 ≤ D ∧ D ≤ T
  error : 0 ≤ K ∧ K ≤ T
  density : 0 < d ∧ d ≤ 1
  bound : d⁻¹ ≤ T

theorem polynomial_height (r N b : ℕ) :
    ∃ C : ℕ, ∀ D K d T : ℝ, 2 ≤ T → 0 ≤ D → D ≤ T → 0 ≤ K → K ≤ T →
      0 < d → d ≤ 1 → d⁻¹ ≤ T →
      let a := physicalPower N b
      let L := enlargedError N (sampleDegree N b) K
      let ρ := CentralLift.sideSize d ^ 2
      let M := formHeight r N a D L ρ
      ρ⁻¹ ≤ T^C ∧ M ≤ T^C ∧ formSize r M (formMargin r N a D L ρ) L ≤ T^C := by
  have h := PowerControl.input GeometricCost.T
  have hD : PowerControl GeometricCost.T GeometricCost.D :=
    h.down (fun x _ => x.bracket)
  have hK : PowerControl GeometricCost.T GeometricCost.K :=
    h.down (fun x _ => x.error)
  have hd : PowerControl GeometricCost.T (fun x => x.d⁻¹) :=
    h.down (fun x _ => ⟨inv_nonneg.mpr x.density.1.le, x.bound⟩)
  have hρ := hd.side (fun x _ => x.density)
  have hL := hK.enlarged N (sampleDegree N b)
  have hm := hD.height hL hρ r N (physicalPower N b)
  have hs := hD.size hL hρ r N (physicalPower N b)
  obtain ⟨C,hC⟩ := hρ.sup (hm.sup hs)
  refine ⟨C, ?_⟩
  intro D K d T hT hD₀ hD hK₀ hK hd₀ hd hd'
  exact max_le_iff.mp (hC ⟨T,D,K,d,⟨hD₀,hD⟩,⟨hK₀,hK⟩,⟨hd₀,hd⟩,hd'⟩ hT).2
    |>.imp_right max_le_iff.mp

end Chowla.PrimeTwist.Spectrum
end
