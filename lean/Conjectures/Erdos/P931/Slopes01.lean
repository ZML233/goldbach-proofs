import Conjectures.Erdos.P931.Krylov02

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- DCount -/
section
noncomputable section

open scoped Classical

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def Hc (K u : ℕ) : ℕ := (K + 2 - u % 2) / 2

lemma lt_Hc_le {K u t : ℕ} (h : t < Hc K u) : t ≤ K := by
  unfold Hc at h; omega

def dRows (w x y i j : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Ico 1 w) ×ˢ (Ico 1 w) ×ˢ (range w)).filter
    fun z => Nat.Coprime z.1 z.2.1 ∧ z.2.2 < w - ((x + i) * z.1 + (y + j) * z.2.1)

lemma mem_dRows {w x y i j e d hh : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d) (hew : e < w) (hdw : d < w)
    (hc : Nat.Coprime e d) (hh' : hh < w - ((x + i) * e + (y + j) * d)) :
    (e, d, hh) ∈ dRows w x y i j := by
  have hhw : hh < w := by omega
  simp only [dRows, mem_filter, mem_product, mem_Ico, mem_range]
  exact ⟨⟨⟨he, hew⟩, ⟨hd, hdw⟩, hhw⟩, hc, hh'⟩

def kinds (w x y i j : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if w + 1 ≤ (dRows w x y i j).card then (range (w + 1)).image (fun r => (0, 0, r))
  else dRows w x y i j

def ijSet (w x y : ℕ) : Finset (ℕ × ℕ) :=
  ((range w) ×ˢ (range w)).filter fun z => z.1 + z.2 < w - x - y

lemma mem_ijSet {w x y i j : ℕ} (h : i + j < w - x - y) : (i, j) ∈ ijSet w x y := by
  simp only [ijSet, mem_filter, mem_product, mem_range]
  exact ⟨⟨by omega, by omega⟩, h⟩

def rowSet (K L u v w x y : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (ijSet w x y).biUnion fun z =>
    ((range (Hc K (u + z.1))) ×ˢ (range (Hc L (v + z.2))) ×ˢ (kinds w x y z.1 z.2)).image
      fun q => (z.1, z.2, q.1, q.2.1, q.2.2)

lemma mem_rowSet {K L u v w x y i j t s : ℕ} {κ : ℕ × ℕ × ℕ}
    (hij : i + j < w - x - y) (ht : t < Hc K (u + i)) (hs : s < Hc L (v + j))
    (hκ : κ ∈ kinds w x y i j) : (i, j, t, s, κ) ∈ rowSet K L u v w x y := by
  simp only [rowSet, mem_biUnion]
  refine ⟨(i, j), mem_ijSet hij, ?_⟩
  simp only [mem_image, mem_product, mem_range]
  exact ⟨(t, s, κ), ⟨ht, hs, hκ⟩, rfl⟩

def rowEnt (K L w : ℕ) (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) : 𝕜 :=
  entryG (Wg K q.2.2.1) (pg K q.2.2.1) (Wg L q.2.2.2.1) (pg L q.2.2.2.1) w q.1 q.2.1
    (if q.2.2.2.2.1 = 0 then capK q.2.2.2.2.2.2
      else consK w q.2.2.2.2.2.2 (q.2.2.2.2.1 : 𝕜) (q.2.2.2.2.2.1 : 𝕜)) p

section

variable (K L u v w x y : ℕ) (Cols : Finset (ℕ × ℕ × ℕ))

def sysMap : ({p // p ∈ Cols} → 𝕜) →ₗ[𝕜] ({q // q ∈ rowSet K L u v w x y} → 𝕜) where
  toFun c := fun q => ∑ p ∈ Cols.attach, c p * rowEnt (𝕜 := 𝕜) K L w q.1 p.1
  map_add' a b := by
    funext q; simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  map_smul' a b := by
    funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun p _ => by ring

end

theorem exists_relation {K L u v w x y : ℕ} {Cols : Finset (ℕ × ℕ × ℕ)}
    (hcard : (rowSet K L u v w x y).card < Cols.card) :
    ∃ c : ℕ × ℕ × ℕ → 𝕜, (∃ p ∈ Cols, c p ≠ 0) ∧ (∀ p ∉ Cols, c p = 0) ∧
      ∀ i j, i + j < w - x - y → ∀ t ≤ K, t < Hc K (u + i) → ∀ s ≤ L, s < Hc L (v + j) →
        rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j := by
  classical
  set φ := sysMap (𝕜 := 𝕜) K L u v w x y Cols with hφ
  have hinj : ¬ Function.Injective φ := by
    intro h
    have hle := φ.finrank_le_finrank_of_injective h
    simp only [Module.finrank_pi, Fintype.card_coe] at hle
    omega
  have hker : LinearMap.ker φ ≠ ⊥ := fun h => hinj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨c0, hc0mem, hc0ne⟩ := Submodule.ne_bot_iff _ |>.mp hker
  refine ⟨fun p => if h : p ∈ Cols then c0 ⟨p, h⟩ else 0, ?_, ?_, ?_⟩
  · by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    apply hc0ne
    funext p
    have := hall p.1 p.2
    simpa [p.2] using this
  · intro p hp; simp [hp]
  · intro i j hij t _ ht s _ hs
    have hrow : ∀ κ ∈ kinds w x y i j,
        ∑ p ∈ Cols, (if h : p ∈ Cols then c0 ⟨p, h⟩ else 0) *
          rowEnt (𝕜 := 𝕜) K L w (i, j, t, s, κ) p = 0 := by
      intro κ hκ
      have hmem := mem_rowSet (K := K) (L := L) (u := u) (v := v) hij ht hs hκ
      have h0 : φ c0 ⟨(i, j, t, s, κ), hmem⟩ = 0 :=
        congrFun (LinearMap.mem_ker.mp hc0mem) _
      refine Eq.trans ?_ h0
      show _ = ∑ p ∈ Cols.attach, c0 p * rowEnt (𝕜 := 𝕜) K L w (i, j, t, s, κ) p.1
      rw [← Finset.sum_attach Cols fun p => (if h : p ∈ Cols then c0 ⟨p, h⟩ else 0) *
        rowEnt (𝕜 := 𝕜) K L w (i, j, t, s, κ) p]
      exact sum_congr rfl fun p _ => by simp [p.2]
    unfold kinds at hrow
    split_ifs at hrow with hbig
    · refine Or.inr fun r hr => ?_
      have := hrow (0, 0, r) (by simp only [mem_image, mem_range]; exact ⟨r, hr, rfl⟩)
      simpa [rowEnt] using this
    · refine Or.inl fun e d he hd hew hdw hc hh hh' => ?_
      have hne : e ≠ 0 := by omega
      have := hrow (e, d, hh) (mem_dRows he hd hew hdw hc hh')
      simpa [rowEnt, hne] using this

section card

def Nraw (w x y i j : ℕ) : ℕ :=
  ∑ e ∈ Ico 1 w, ∑ d ∈ Ico 1 w, if Nat.Coprime e d then w - ((x + i) * e + (y + j) * d) else 0

def Erows (K L u v w x y : ℕ) : ℕ :=
  ∑ z ∈ ijSet w x y, Hc K (u + z.1) * Hc L (v + z.2) * min (w + 1) (Nraw w x y z.1 z.2)

lemma range_filter_lt (w M : ℕ) (h : M ≤ w) : ((range w).filter fun t => t < M) = range M := by
  ext t; simp only [mem_filter, mem_range]; omega

lemma sum_ind_lt (w M : ℕ) (h : M ≤ w) : (∑ hh ∈ range w, if hh < M then 1 else 0) = M := by
  classical
  have e : (∑ hh ∈ range w, if hh < M then 1 else 0)
      = ((range w).filter fun hh => hh < M).card := by rw [card_filter]
  rw [e, range_filter_lt _ _ h, card_range]

lemma sum_and_lt (w M : ℕ) (h : M ≤ w) (p : Prop) [Decidable p] (hp : p) :
    (∑ hh ∈ range w, if p ∧ hh < M then 1 else 0) = M := by
  have e1 : (∑ hh ∈ range w, if p ∧ hh < M then 1 else 0)
      = ∑ hh ∈ range w, if hh < M then 1 else 0 := by
    refine sum_congr rfl fun hh _ => ?_
    by_cases h2 : hh < M
    · rw [if_pos ⟨hp, h2⟩, if_pos h2]
    · rw [if_neg fun hx => h2 hx.2, if_neg h2]
  rw [e1, sum_ind_lt w M h]

lemma card_dRows (w x y i j : ℕ) : (dRows w x y i j).card = Nraw w x y i j := by
  classical
  rw [dRows, card_filter, sum_product]
  simp only [sum_product]
  rw [Nraw]
  refine sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  by_cases hc : Nat.Coprime e d
  · rw [if_pos hc]
    exact sum_and_lt w _ (Nat.sub_le _ _) _ hc
  · rw [if_neg hc]
    exact sum_eq_zero fun hh _ => if_neg fun h => hc h.1

lemma card_kinds_le (w x y i j : ℕ) :
    (kinds w x y i j).card ≤ min (w + 1) (Nraw w x y i j) := by
  classical
  rw [kinds]
  split_ifs with hbig
  · rw [card_dRows] at hbig
    have h1 : ((range (w + 1)).image fun r => ((0 : ℕ), (0 : ℕ), r)).card ≤ w + 1 :=
      le_trans card_image_le (by simp)
    exact le_min h1 (le_trans h1 hbig)
  · rw [card_dRows] at hbig ⊢
    exact le_min (by omega) le_rfl

theorem card_rowSet_le (K L u v w x y : ℕ) :
    (rowSet K L u v w x y).card ≤ Erows K L u v w x y := by
  classical
  refine le_trans card_biUnion_le ?_
  refine sum_le_sum fun z _ => ?_
  refine le_trans card_image_le ?_
  rw [card_product, card_product, card_range, card_range, mul_assoc]
  gcongr
  exact card_kinds_le _ _ _ _ _

end card

end JSP773.DSec1
end
end

/- SymBase -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

abbrev Col := ℕ × ℕ × ℕ

structure Setting where
  K : ℕ
  L : ℕ
  m : ℕ
  n : ℕ

structure Weight (𝕜 : Type*) [Field 𝕜] where
  x : 𝕜
  y : 𝕜
  u : 𝕜
  v : 𝕜
  hx : x ≠ 0
  hy : y ≠ 0
  hu : u ≠ 0
  hv : v ≠ 0

def lc (w : Weight 𝕜) (p : Col) : 𝕜 := w.x ^ p.2.1 * w.y ^ p.2.2 *
      (w.u ^ p.1 * w.v ^ (3-p.1))

lemma lc_ne (w : Weight 𝕜) (p : Col) : lc w p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ w.hx) (pow_ne_zero _ w.hy))
    (mul_ne_zero (pow_ne_zero _ w.hu) (pow_ne_zero _ w.hv))

def cost (A : Setting) (p : Col) : ℤ := slackT A.K A.L A.m A.n 3 1 1 p
def alpha (A : Setting) (p : Col) : 𝕜 := (p.2.1 : 𝕜) - ((A.K : 𝕜)+1) * p.1
def beta (A : Setting) (p : Col) : 𝕜 := (p.2.2 : 𝕜) - ((A.L : 𝕜)+1) * (↑(3-p.1))

abbrev Box (𝕜 : Type*) (A : Setting) := Fin (A.K+1) → Fin (A.L+1) → 𝕜

def side (K r a t : ℕ) : 𝕜 := Wg K t ^ r * pg K t ^ a

def basis (A : Setting) (p : Col) : Box 𝕜 A :=
  fun i j => side A.K p.1 p.2.1 i * side A.L (3-p.1) p.2.2 j

def Detect (A : Setting) (w : Weight 𝕜) (δ : ℤ) (f : Col → 𝕜) :=
  ∃ φ : Box 𝕜 A →ₗ[𝕜] 𝕜, ∀ p, p.1 ≤ 3 → δ ≤ cost A p →
    φ (basis A p) = if cost A p = δ then lc w p * f p else 0

def Works (A : Setting) (w : Weight 𝕜) : Prop :=
  ∀ δ : ℤ, 0<δ → Detect A w δ (fun _ => 1)

def Law (A : Setting) (w : Weight 𝕜) : Prop :=
  ∀ (δ : ℤ), 0<δ → ∀ (S : Finset Col) (c : Col → 𝕜),
    (∀ p∈S, p.1 ≤ 3 ∧ δ ≤ cost A p) →
    (∑ p∈S, c p • basis A p) = (0 : Box 𝕜 A) →
    ∑ p ∈ S.filter (fun p => cost A p = δ), c p * lc w p = 0

lemma factorLinear {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module 𝕜 U] [Module 𝕜 V]
    (F : U →ₗ[𝕜] V) (G : U →ₗ[𝕜] 𝕜) (h : ∀ x, F x = 0 → G x = 0) :
    ∃ φ : V →ₗ[𝕜] 𝕜, ∀ x, φ (F x) = G x := by
  obtain ⟨s,hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective
    F.range_rangeRestrict
  obtain ⟨φ,hφ⟩ := LinearMap.exists_extend (G.comp s)
  refine ⟨φ,fun x => ?_⟩
  have hx : F (s (F.rangeRestrict x)) = F x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (F.rangeRestrict x))
  have eq := h (s (F.rangeRestrict x)-x) (by rw [map_sub,hx,sub_self])
  rw [map_sub,sub_eq_zero] at eq
  exact (LinearMap.congr_fun hφ (F.rangeRestrict x)).trans eq

lemma works_of_law {A : Setting} {w : Weight 𝕜} (H : Law A w) : Works A w := by
  intro δ hδ
  let v := fun p : Col => if p.1 ≤ 3 ∧ δ ≤ cost A p then (basis A p : Box 𝕜 A) else 0
  let z := fun p : Col => if p.1 ≤ 3 ∧ δ ≤ cost A p then
    (if cost A p = δ then lc w p else 0) else 0
  have hk : ∀ x : Col →₀ 𝕜, (Finsupp.linearCombination 𝕜 v) x = 0 →
      (Finsupp.linearCombination 𝕜 z) x = 0 := by
    intro x hx
    let S := x.support.filter fun p => p.1 ≤ 3 ∧ δ ≤ cost A p
    have ht : ∀ p∈S, p.1 ≤ 3 ∧ δ ≤ cost A p := fun p hp => (mem_filter.mp hp).2
    have he : ∑ p ∈ S, x p • basis A p = (0 : Box 𝕜 A) := by
      simpa only [S,sum_filter,Finsupp.linearCombination_apply,Finsupp.sum,v,smul_ite,smul_zero] using hx
    simpa only [S,sum_filter,Finsupp.linearCombination_apply,Finsupp.sum,z,smul_eq_mul,mul_ite,mul_zero]
      using H δ hδ S x ht he
  obtain ⟨φ,hφ⟩ := factorLinear _ _ hk
  refine ⟨φ,fun p hr hp => ?_⟩
  simpa [Finsupp.linearCombination_single,z,v,hr,hp] using hφ (Finsupp.single p 1)

lemma detect_rel {A : Setting} {w : Weight 𝕜} {δ : ℤ} {f : Col → 𝕜}
    (hd : Detect A w δ f) {S : Finset Col} {c : Col → 𝕜}
    (hs : ∀ p∈S, p.1 ≤ 3 ∧ δ ≤ cost A p)
    (hr : ∑ p∈S, c p • basis A p = (0 : Box 𝕜 A)) :
    ∑ p ∈ S.filter (fun p => cost A p = δ), c p * lc w p * f p = 0 := by
  obtain ⟨φ,hφ⟩ := hd
  have he := congrArg φ hr
  rw [map_zero,map_sum] at he
  rw [←he,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  rw [map_smul,hφ p (hs p hp).1 (hs p hp).2,smul_eq_mul,mul_ite,mul_zero,mul_assoc]

end JSP773.Sym
end
end

/- SymFront -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

structure Front (P : 𝕜[X]) (n : ℕ) (u v : 𝕜) : Prop where
  deg : P.natDegree ≤ n+2
  zero : P.coeff (n+2) = 1
  first : P.coeff (n+1) = u
  second : P.coeff n = v

variable {P : 𝕜[X]} {u v : 𝕜} {n : ℕ}

lemma front_pair (a b : 𝕜) : Front ((X+C a)*(X+C b)) 0 (a+b) (a*b) := by
  constructor
  · exact natDegree_mul_le.trans (by rw [natDegree_X_add_C,natDegree_X_add_C])
  · rw [mul_add,coeff_add,coeff_mul_X,coeff_mul_C]
    simp [coeff_X]
  · rw [mul_add,coeff_add,coeff_mul_X,coeff_mul_C]
    simp
  · simp

lemma Front.push (hf : Front P n u v) (c : 𝕜) :
    Front (P*(X+C c)) (n+1) (u+c) (v+u*c) := by
  have ht := hf.deg
  constructor
  · exact natDegree_mul_le.trans (by rw [natDegree_X_add_C];omega)
  · rw [mul_add,coeff_add,coeff_mul_X,coeff_mul_C,coeff_eq_zero_of_natDegree_lt (show P.natDegree < n+1+2 by omega),
      zero_mul,add_zero];exact hf.zero
  · rw [mul_add,coeff_add,coeff_mul_X,coeff_mul_C,hf.first,hf.zero,one_mul]
  · rw [mul_add,coeff_add,coeff_mul_X,coeff_mul_C,hf.second,hf.first]

lemma Front.change (hf : Front P n u v) {u' v' : 𝕜} (hu : u=u') (hv : v=v') :
    Front P n u' v' := hu ▸ hv ▸ hf

def factors (K r a : ℕ) (t : 𝕜) : 𝕜[X] :=
   (X+C (-t*K))^(r+1) * (X+C (t*(K+2)))^(3-r) * (X+C (2*t))^a

def c1 (K : ℕ) (z : 𝕜) := 2*z + 2*K + 6
def c2 (K : ℕ) (z : 𝕜) := 2*z^2 + (4*K+10)*z + 6*K + 12
def level (K r a : ℕ) : 𝕜 := (a:𝕜)-(K+1:𝕜)*r

lemma start_factors (K r : ℕ) (t : 𝕜) (hr : r ≤ 3) :
    Front (factors K r 0 t) 2 (t*c1 K (level K r 0)) (t^2*c2 K (level K r 0)) := by
  let a := -t*K
  let b := t*(K+2)
  unfold factors
  interval_cases r
  · rw [pow_zero,mul_one,show 3-0=3 by rfl,pow_one,pow_succ,pow_succ,pow_one,←mul_assoc,←mul_assoc]
    refine (((front_pair a b).push b).push b).change ?_ ?_ <;>
      simp only [c1,c2,a,b,level,Nat.cast_zero] <;> ring
  · rw [pow_zero,mul_one,show 3-1=2 by rfl,pow_two,pow_two,←mul_assoc]
    refine (((front_pair a a).push b).push b).change ?_ ?_ <;>
      simp only [c1,c2,a,b,level,Nat.cast_zero,Nat.cast_one] <;> ring
  · rw [pow_zero,mul_one,show 3-2=1 by rfl,pow_one,pow_succ,pow_two]
    refine (((front_pair a a).push a).push b).change ?_ ?_ <;>
      simp [c1,c2,a,b,level] <;> ring
  · rw [pow_zero,mul_one,pow_zero,mul_one,pow_succ,pow_succ,pow_two]
    refine (((front_pair a a).push a).push a).change ?_ ?_ <;>
      simp [c1,c2,a,b,level] <;> ring

lemma front_factors (K r a : ℕ) (t : 𝕜) (hr : r ≤ 3) :
    Front (factors K r a t) (a+2) (t*c1 K (level K r a)) (t^2*c2 K (level K r a)) := by
  induction a with
  | zero => exact start_factors K r t hr
  | succ a ih =>
    rw [show factors K r (a+1) t = factors K r a t * (X+C (2*t)) by
        rw [factors,factors,pow_succ _ a,←mul_assoc]]
    refine (ih.push (2*t)).change ?_ ?_ <;> simp [c1,c2,level] <;> ring

end JSP773.Sym
end
end

/- SymPoly -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def diff1 (K r a : ℕ) : 𝕜[X] := factors K r a 1 - X^(a+4)
def diff2 (K r a : ℕ) : 𝕜[X] :=
  (factors K r a 1 - X^(a+4)) + (factors K r a (-1) - X^(a+4))

variable {K r a t : ℕ}

lemma diff1_bound (K a : ℕ) (hr : r≤3) : (diff1 (𝕜:=𝕜) K r a).natDegree ≤ a+3 := by
  have h := front_factors K r a (1:𝕜) hr
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [diff1,coeff_sub,coeff_X_pow]
  by_cases he : a+4=n
  · subst n
    rw [h.zero];simp
  · have hf := coeff_eq_zero_of_natDegree_lt (show (factors K r a (1:𝕜)).natDegree<n by
      have := h.deg;omega)
    rw [hf];simp [he,Ne.symm he]

lemma diff1_coeff (K a : ℕ) (hr : r≤3) :
    (diff1 (𝕜:=𝕜) K r a).coeff (a+3) = c1 K (level K r a) := by
  have h := front_factors K r a (1:𝕜) hr
  rw [diff1,coeff_sub,coeff_X_pow,h.first]
  simp

lemma diff2_bound (K a : ℕ) (hr : r≤3) : (diff2 (𝕜:=𝕜) K r a).natDegree ≤ a+2 := by
  have h := front_factors K r a (1:𝕜) hr
  have h' := front_factors K r a (-1:𝕜) hr
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [diff2,coeff_add,coeff_sub,coeff_sub,coeff_X_pow]
  by_cases he : a+4=n
  · subst n
    rw [h.zero,h'.zero];simp
  by_cases he' : a+3=n
  · subst n
    rw [h.first,h'.first];simp
  have hf := coeff_eq_zero_of_natDegree_lt (show (factors K r a (1:𝕜)).natDegree<n by
    have := h.deg;omega)
  have hg := coeff_eq_zero_of_natDegree_lt (show (factors K r a (-1:𝕜)).natDegree<n by
    have := h'.deg;omega)
  rw [hf,hg];simp [he,Ne.symm he]

lemma diff2_coeff (K a : ℕ) (hr : r≤3) :
    (diff2 (𝕜:=𝕜) K r a).coeff (a+2) = 2*c2 K (level K r a) := by
  have h := front_factors K r a (1:𝕜) hr
  have h' := front_factors K r a (-1:𝕜) hr
  rw [diff2,coeff_add,coeff_sub,coeff_sub,coeff_X_pow,h.second,h'.second]
  simp;ring

lemma W_step (hi : t<K) :
    ((pg K t : 𝕜) + (K:𝕜) + 2)*Wg K (t+1) = (pg K t - (K:𝕜))*Wg K t := by
  have hh : ((K.choose (t+1):ℕ):𝕜) * ((t:𝕜)+1) = (K.choose t:𝕜) * ((K:𝕜)-t) := by
    have he := congrArg (Nat.cast : ℕ → 𝕜) (Nat.choose_succ_right_eq K t)
    push_cast [Nat.cast_sub hi.le] at he
    exact he
  rw [Wg,Wg,W_pg hi,W_pg hi.le,pg]
  push_cast
  rw [pow_succ]
  linear_combination -2*(-1:𝕜)^t * hh

lemma W_back (hi : t≤K) (ht : 0<t) :
    ((pg K t : 𝕜) - (K:𝕜) - 2)*Wg K (t-1) = (pg K t + (K:𝕜))*Wg K t := by
  have hh := W_step (𝕜:=𝕜) (K:=K) (t:=t-1) (by omega)
  rw [Nat.sub_add_cancel ht] at hh
  unfold pg at *
  rw [Nat.cast_sub ht] at hh
  push_cast at hh
  linear_combination -hh

lemma step_factor (x y W Z : 𝕜) (he : y * Z = x * W) (hr : r≤3) :
    x * y^3 * Z^r = x^(r+1) * y^(3-r) * W^r := by
  have hh := congrArg (· ^ r) he
  rw [mul_pow,mul_pow] at hh
  conv_lhs => rw [←Nat.sub_add_cancel hr,pow_add]
  rw [pow_succ];linear_combination x*y^(3-r) * hh

end JSP773.Sym
end
end

/- SymGrid -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

variable {T : Setting} {p : Col}

def forward (T : Setting) : Box 𝕜 T →ₗ[𝕜] Box 𝕜 T where
  toFun v i j :=
    if h : i.val<T.K then
      ((pg T.K i : 𝕜)-T.K)*((pg T.K i : 𝕜)+T.K+2)^3 * v ⟨i.val+1,by omega⟩ j
    else 0
  map_add' v v' := by
    funext i j;dsimp only [Pi.add_apply];split <;> ring
  map_smul' a v := by
    funext i j;simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul];split <;> ring

def back (T : Setting) : Box 𝕜 T →ₗ[𝕜] Box 𝕜 T where
  toFun v i j :=
    if h : 0 < i.val then
      ((pg T.K i : 𝕜)+T.K)*((pg T.K i : 𝕜)-T.K-2)^3 * v ⟨i.val-1,by omega⟩ j
    else 0
  map_add' v v' := by
    funext i j;dsimp only [Pi.add_apply];split <;> ring
  map_smul' a v := by
    funext i j;simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul];split <;> ring

def diag4 (T : Setting) : Box 𝕜 T →ₗ[𝕜] Box 𝕜 T where
  toFun v i j := (pg T.K i:𝕜)^4 * v i j
  map_add' v v' := by funext i j;simp [mul_add]
  map_smul' a v := by funext i j;simp;ring

def plane (T : Setting) (p : Col) (P : 𝕜[X]) : Box 𝕜 T :=
  fun i j => (Wg T.K i : 𝕜)^p.1 * P.eval (pg T.K i) * side T.L (3-p.1) p.2.2 j

lemma forward_eval (T : Setting) (hp : p.1≤3) :
    forward T (basis T p : Box 𝕜 T) = plane T p (factors T.K p.1 p.2.1 1) := by
  funext i j
  simp only [forward,LinearMap.coe_mk,AddHom.coe_mk,basis,plane,factors,side,eval_mul,eval_pow,
    eval_add,eval_X,eval_C,neg_mul,one_mul,mul_one]
  split
  · next hi =>
    have he := step_factor _ _ _ _ (W_step (𝕜:=𝕜) hi) hp
    have hx : (pg T.K (i.val+1) : 𝕜) = pg T.K i + 2 := by
      simp only [pg,Nat.cast_add,Nat.cast_one];ring
    rw [hx,←sub_eq_add_neg,←add_assoc (pg T.K i : 𝕜) (T.K : 𝕜) 2]
    linear_combination
      (pg T.K i + 2 : 𝕜)^p.2.1 * (Wg T.L j ^ (3-p.1) * pg T.L j ^ p.2.2) * he
  · next hi =>
    have he : i.val=T.K := by omega
    have hx : (pg T.K i:𝕜)=T.K := by rw [pg,he];ring
    simp [hx]

lemma back_eval (T : Setting) (hp : p.1≤3) :
    back T (basis T p : Box 𝕜 T) = plane T p (factors T.K p.1 p.2.1 (-1)) := by
  funext i j
  simp only [back,LinearMap.coe_mk,AddHom.coe_mk,basis,plane,factors,side,eval_mul,eval_pow,
    eval_add,eval_X,eval_C,neg_mul,one_mul,mul_one,mul_neg,neg_neg]
  split
  · next hi =>
    have he := step_factor _ _ _ _ (W_back (𝕜:=𝕜) (by omega : i.val≤T.K) hi) hp
    have hx : (pg T.K (i.val-1) : 𝕜) = pg T.K i - 2 := by
      rw [pg,pg,Nat.cast_sub hi];push_cast;ring
    rw [hx,←sub_eq_add_neg,sub_add_eq_sub_sub,←sub_eq_add_neg]
    linear_combination
      (pg T.K i - 2 : 𝕜)^p.2.1 * (Wg T.L j ^ (3-p.1) * pg T.L j ^ p.2.2) * he
  · next hi =>
    have he : i.val=0 := by omega
    have hx : (pg T.K i:𝕜)=-(T.K:𝕜) := by simp [pg,he]
    simp [hx]

def step₁ (T : Setting) : Box 𝕜 T →ₗ[𝕜] Box 𝕜 T := forward T - diag4 T
def step₂ (T : Setting) : Box 𝕜 T →ₗ[𝕜] Box 𝕜 T := (forward T-diag4 T)+(back T-diag4 T)

lemma step₁_eval (T : Setting) (hp : p.1≤3) :
    step₁ T (basis T p : Box 𝕜 T) = plane T p (diff1 T.K p.1 p.2.1) := by
  rw [step₁,LinearMap.sub_apply,forward_eval T hp]
  funext i j
  simp only [plane,diag4,LinearMap.coe_mk,AddHom.coe_mk,basis,side,Pi.sub_apply,diff1,eval_sub,
    eval_mul,eval_pow,eval_X,pow_add];ring

lemma step₂_eval (T : Setting) (hp : p.1≤3) :
    step₂ T (basis T p : Box 𝕜 T) = plane T p (diff2 T.K p.1 p.2.1) := by
  rw [step₂,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sub_apply,forward_eval T hp,back_eval T hp]
  funext i j
  simp only [plane,diag4,LinearMap.coe_mk,AddHom.coe_mk,basis,side,Pi.sub_apply,Pi.add_apply,diff2,
    eval_add,eval_sub,eval_mul,eval_pow,eval_X,pow_add];ring

end JSP773.Sym
end
end

/- SymDetect -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

variable {T : Setting} {w : Weight 𝕜} {δ : ℤ} {p : Col} {e : ℕ}
variable {f g : Col → 𝕜}

def bump (p : Col) (a : ℕ) : Col := (p.1,a,p.2.2)

lemma plane_sum (T : Setting) (p : Col) {P : 𝕜[X]} {d : ℕ} (hd : P.natDegree ≤ d) :
    plane T p P = ∑ a ∈ range (d+1), P.coeff a • basis T (bump p a) := by
  funext i j
  simp only [Box,plane,eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,basis,bump,side,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma rise (T : Setting) (p : Col) (i : ℕ) :
    cost T (bump p (p.2.1+i)) = cost T p - (i:ℤ)*T.m := by
  simp only [cost,bump,slackT];push_cast;ring

lemma rise_gt (hm : 0 < T.m) (p : Col) {a b : ℕ} (hab : a<b) :
    cost T (bump p b) < cost T (bump p a) := by
  have hm' : (0:ℤ)<T.m := by exact_mod_cast hm
  have h : (a:ℤ)<b := by exact_mod_cast hab
  simp only [cost,bump,slackT]
  exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_left h _) hm') _

lemma Detect.congr (hf : Detect T w δ f) (he : ∀ p, p.1≤3 → f p = g p) : Detect T w δ g := by
  obtain ⟨φ,hφ⟩ := hf
  exact ⟨φ,fun p hp hd => by rw [hφ p hp hd,he _ hp]⟩

lemma Detect.scale (hf : Detect T w δ f) (a : 𝕜) :
    Detect T w δ (fun p => a * f p) := by
  obtain ⟨φ,hφ⟩ := hf
  refine ⟨a • φ,fun p hp hd => ?_⟩
  rw [LinearMap.smul_apply,smul_eq_mul,hφ p hp hd];split <;> ring

lemma Detect.sub (hf : Detect T w δ f) (hg : Detect T w δ g) :
    Detect T w δ (fun p => f p - g p) := by
  obtain ⟨φ,hφ⟩ := hf
  obtain ⟨ψ,hψ⟩ := hg
  refine ⟨φ-ψ,fun p hp hd => ?_⟩
  rw [LinearMap.sub_apply,hφ p hp hd,hψ p hp hd];split <;> ring

lemma Detect.sum (S : Finset ℕ) (u : ℕ → Col → 𝕜) (hs : ∀ i∈S, Detect T w δ (u i)) :
    Detect T w δ (fun p => ∑ i∈S, u i p) := by
  classical
  unfold Detect at hs
  choose! f hf using hs
  refine ⟨∑ i∈S, f i,fun p hp hd => ?_⟩
  rw [LinearMap.sum_apply]
  by_cases he : cost T p=δ
  · rw [if_pos he,mul_sum]
    exact sum_congr rfl fun i hi => by rw [hf i hi p hp hd,if_pos he]
  · rw [if_neg he]
    exact sum_eq_zero fun i hi => by rw [hf i hi p hp hd,if_neg he]

lemma detect_next (hm : 0 < T.m)
    (M : Box 𝕜 T →ₗ[𝕜] Box 𝕜 T) (P : ℕ → ℕ → 𝕜[X])
    (he : ∀ p : Col, p.1≤3 → M (basis T p) = plane T p (P p.1 p.2.1))
    (hd : ∀ r a, r≤3 → (P r a).natDegree ≤ a+e)
    (hc : ∀ p : Col, p.1≤3 → (P p.1 p.2.1).coeff (p.2.1+e) = g p)
    (hf : Detect T w (δ-(e:ℤ)*T.m) f) :
    Detect T w δ (fun p => g p * f (bump p (p.2.1+e))) := by
  obtain ⟨φ,hφ⟩ := hf
  refine ⟨(w.x^e)⁻¹ • (φ.comp M),fun p hp hδ => ?_⟩
  rw [LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,he p hp,plane_sum T p (hd _ _ hp),
    map_sum,sum_range_succ]
  have ht : ∑ a ∈ range (p.2.1+e), φ ((P p.1 p.2.1).coeff a • basis T (bump p a)) = 0 := by
    apply sum_eq_zero
    intro a ha
    have hh := rise_gt hm p (mem_range.mp ha)
    rw [rise] at hh
    have hu : δ - (e:ℤ)*T.m < cost T (bump p a) := by omega
    rw [map_smul,hφ (bump p a) hp hu.le,if_neg hu.ne',smul_zero]
  have hb : δ - (e:ℤ)*T.m ≤ cost T (bump p (p.2.1+e)) := by rw [rise];omega
  rw [ht,zero_add,map_smul,smul_eq_mul,hφ (bump p (p.2.1+e)) hp hb,hc p hp,rise]
  simp only [sub_left_inj]
  split
  · have hx := w.hx
    simp only [lc,bump,pow_add];field_simp
  · ring

end JSP773.Sym
end
end

/- DShift -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def xfac (A w h a r : ℕ) : 𝕜[X] :=
  (X - C (A : 𝕜)) ^ (h + r) * (X + C (1 : 𝕜)) ^ (w - r + a)

lemma xfac_monic (A w h a r : ℕ) : (xfac (𝕜 := 𝕜) A w h a r).Monic :=
  (((monic_X_sub_C _).pow _).mul ((monic_X_add_C _).pow _))

lemma xfac_natDegree {A w h a r : ℕ} (hr : r ≤ w) :
    (xfac (𝕜 := 𝕜) A w h a r).natDegree = w + h + a := by
  have h1 : ((X - C (A : 𝕜)) ^ (h + r)).natDegree = h + r := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have h2 : ((X + C (1 : 𝕜)) ^ (w - r + a)).natDegree = w - r + a := by
    rw [natDegree_pow, natDegree_X_add_C, mul_one]
  rw [xfac, ((monic_X_sub_C _).pow _).natDegree_mul ((monic_X_add_C _).pow _), h1, h2]
  omega

lemma xfac_nextCoeff (A w h a r : ℕ) :
    (xfac (𝕜 := 𝕜) A w h a r).nextCoeff =
      (h + r) • (-(A : 𝕜)) + (w - r + a) • (1 : 𝕜) := by
  rw [xfac, ((monic_X_sub_C _).pow _).nextCoeff_mul ((monic_X_add_C _).pow _),
    (monic_X_sub_C _).nextCoeff_pow, (monic_X_add_C _).nextCoeff_pow,
    nextCoeff_X_sub_C, nextCoeff_X_add_C]

def kX (A w h a r a' : ℕ) : 𝕜 := (xfac A w h a r - X ^ (w + h + a)).coeff a'

lemma kX_eq_zero_of_gt {A w h a r a' : ℕ} (hr : r ≤ w) (ha' : w + h + a < a') :
    kX (𝕜 := 𝕜) A w h a r a' = 0 := by
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ ha')
  refine (natDegree_sub_le _ _).trans ?_
  rw [xfac_natDegree hr, natDegree_X_pow]
  simp

lemma kX_top {A w h a r : ℕ} (hr : r ≤ w) : kX (𝕜 := 𝕜) A w h a r (w + h + a) = 0 := by
  have h1 : (xfac (𝕜 := 𝕜) A w h a r).coeff (w + h + a) = 1 := by
    have := xfac_monic (𝕜 := 𝕜) A w h a r
    rw [← xfac_natDegree (𝕜 := 𝕜) (A := A) (h := h) (a := a) hr]
    exact this
  rw [kX, coeff_sub, h1, coeff_X_pow, if_pos rfl, sub_self]

theorem kX_next {A w h a r : ℕ} (hr : r ≤ w) (hpos : 1 ≤ w + h + a) :
    kX (𝕜 := 𝕜) A w h a r (w + h + a - 1) =
      ((a : 𝕜) - ((A : 𝕜) + 1) * r) + ((w : 𝕜) - h * A) := by
  have hm := xfac_monic (𝕜 := 𝕜) A w h a r
  have hd := xfac_natDegree (𝕜 := 𝕜) (A := A) (w := w) (h := h) (a := a) (r := r) hr
  have h1 : (xfac (𝕜 := 𝕜) A w h a r).coeff (w + h + a - 1) =
      (xfac (𝕜 := 𝕜) A w h a r).nextCoeff := by
    rw [nextCoeff_of_natDegree_pos (by omega), hd]
  have h2 : ((X : 𝕜[X]) ^ (w + h + a)).coeff (w + h + a - 1) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  rw [kX, coeff_sub, h1, h2, xfac_nextCoeff, sub_zero]
  rw [nsmul_eq_mul, nsmul_eq_mul, show w - r + a = (w + a) - r by omega,
    Nat.cast_sub (by omega : r ≤ w + a)]
  push_cast
  ring

def yfac (B w h b r : ℕ) : 𝕜[X] :=
  (X - C (B : 𝕜)) ^ (w + h - r) * (X + C (1 : 𝕜)) ^ (r + b)

lemma yfac_monic (B w h b r : ℕ) : (yfac (𝕜 := 𝕜) B w h b r).Monic :=
  (((monic_X_sub_C _).pow _).mul ((monic_X_add_C _).pow _))

lemma yfac_natDegree {B w h b r : ℕ} (hr : r ≤ w + h) :
    (yfac (𝕜 := 𝕜) B w h b r).natDegree = w + h + b := by
  have h1 : ((X - C (B : 𝕜)) ^ (w + h - r)).natDegree = w + h - r := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have h2 : ((X + C (1 : 𝕜)) ^ (r + b)).natDegree = r + b := by
    rw [natDegree_pow, natDegree_X_add_C, mul_one]
  rw [yfac, ((monic_X_sub_C _).pow _).natDegree_mul ((monic_X_add_C _).pow _), h1, h2]
  omega

lemma yfac_nextCoeff (B w h b r : ℕ) :
    (yfac (𝕜 := 𝕜) B w h b r).nextCoeff =
      (w + h - r) • (-(B : 𝕜)) + (r + b) • (1 : 𝕜) := by
  rw [yfac, ((monic_X_sub_C _).pow _).nextCoeff_mul ((monic_X_add_C _).pow _),
    (monic_X_sub_C _).nextCoeff_pow, (monic_X_add_C _).nextCoeff_pow,
    nextCoeff_X_sub_C, nextCoeff_X_add_C]

def kY (B w h b r b' : ℕ) : 𝕜 := (yfac B w h b r - X ^ (w + h + b)).coeff b'

lemma kY_eq_zero_of_gt {B w h b r b' : ℕ} (hr : r ≤ w + h) (hb' : w + h + b < b') :
    kY (𝕜 := 𝕜) B w h b r b' = 0 := by
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hb')
  refine (natDegree_sub_le _ _).trans ?_
  rw [yfac_natDegree hr, natDegree_X_pow]
  simp

lemma kY_top {B w h b r : ℕ} (hr : r ≤ w + h) : kY (𝕜 := 𝕜) B w h b r (w + h + b) = 0 := by
  have h1 : (yfac (𝕜 := 𝕜) B w h b r).coeff (w + h + b) = 1 := by
    have := yfac_monic (𝕜 := 𝕜) B w h b r
    rw [← yfac_natDegree (𝕜 := 𝕜) (B := B) (h := h) (b := b) hr]
    exact this
  rw [kY, coeff_sub, h1, coeff_X_pow, if_pos rfl, sub_self]

theorem kY_next {B w h b r : ℕ} (hr : r ≤ w + h) (hpos : 1 ≤ w + h + b) :
    kY (𝕜 := 𝕜) B w h b r (w + h + b - 1) =
      ((b : 𝕜) + ((B : 𝕜) + 1) * r) - ((w : 𝕜) + h) * B := by
  have hm := yfac_monic (𝕜 := 𝕜) B w h b r
  have hd := yfac_natDegree (𝕜 := 𝕜) (B := B) (w := w) (h := h) (b := b) (r := r) hr
  have h1 : (yfac (𝕜 := 𝕜) B w h b r).coeff (w + h + b - 1) =
      (yfac (𝕜 := 𝕜) B w h b r).nextCoeff := by
    rw [nextCoeff_of_natDegree_pos (by omega), hd]
  have h2 : ((X : 𝕜[X]) ^ (w + h + b)).coeff (w + h + b - 1) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  rw [kY, coeff_sub, h1, h2, yfac_nextCoeff, sub_zero]
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hr]
  push_cast
  ring

end JSP773.DSec1
end
end

/- DVander -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

theorem eq_zero_of_moments {ι : Type*} [DecidableEq ι] {S : Finset ι} {α d : ι → 𝕜} {s : ℕ}
    (hcard : S.card ≤ s) (hinj : ∀ j ∈ S, ∀ j' ∈ S, α j = α j' → j = j')
    (h : ∀ i < s, ∑ j ∈ S, d j * α j ^ i = 0) :
    ∀ j ∈ S, d j = 0 := by
  classical
  intro j₀ hj₀
  set Q : 𝕜[X] := ∏ j ∈ S.erase j₀, (X - C (α j)) with hQ
  have hQdeg : Q.natDegree = (S.erase j₀).card := by
    rw [hQ, natDegree_prod _ _ fun j _ => X_sub_C_ne_zero (α j)]
    simp [natDegree_X_sub_C]

  have hpair : ∀ P : 𝕜[X], P.natDegree < s → ∑ j ∈ S, d j * P.eval (α j) = 0 := by
    intro P hP
    have : ∀ j ∈ S, d j * P.eval (α j)
        = ∑ i ∈ range (P.natDegree + 1), P.coeff i * (d j * α j ^ i) := by
      intro j _
      rw [eval_eq_sum_range, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl this, sum_comm]
    refine sum_eq_zero fun i hi => ?_
    rw [← mul_sum, h i (by rw [mem_range] at hi; omega), mul_zero]
  have hcard' : Q.natDegree < s := by
    have := card_erase_lt_of_mem hj₀
    omega
  have := hpair Q hcard'

  rw [sum_eq_single j₀] at this
  · have hne : Q.eval (α j₀) ≠ 0 := by
      rw [hQ, eval_prod]
      refine prod_ne_zero_iff.mpr fun j hj => ?_
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      intro he
      exact (mem_erase.mp hj).1 (hinj j (mem_of_mem_erase hj) j₀ hj₀ he.symm)
    exact (mul_eq_zero.mp this).resolve_right hne
  · intro j hj hne
    have hQj : Q.eval (α j) = 0 := by
      rw [hQ, eval_prod]
      refine prod_eq_zero (i := j) (mem_erase.mpr ⟨hne, hj⟩) ?_
      simp
    rw [hQj, mul_zero]
  · intro hj; exact absurd hj₀ hj

theorem mem_span_triangular {P : ℕ → 𝕜[X]} (hdeg : ∀ i, (P i).natDegree ≤ i)
    (hlc : ∀ i, (P i).coeff i ≠ 0) :
    ∀ (n : ℕ) (Q : 𝕜[X]), Q.natDegree ≤ n →
      ∃ c : ℕ → 𝕜, Q = ∑ i ∈ range (n + 1), C (c i) * P i := by
  intro n
  induction n with
  | zero =>
    intro Q hQ
    refine ⟨fun _ => Q.coeff 0 / (P 0).coeff 0, ?_⟩
    rw [sum_range_one]
    have h0 : P 0 = C ((P 0).coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (hdeg 0))
    have hQ0 : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ)
    calc Q = C (Q.coeff 0) := hQ0
      _ = C (Q.coeff 0 / (P 0).coeff 0) * C ((P 0).coeff 0) := by
          rw [← C_mul, div_mul_cancel₀ _ (hlc 0)]
      _ = C (Q.coeff 0 / (P 0).coeff 0) * P 0 := by rw [← h0]
  | succ n ih =>
    intro Q hQ
    set lam : 𝕜 := Q.coeff (n + 1) / (P (n + 1)).coeff (n + 1) with hlam
    set Q' : 𝕜[X] := Q - C lam * P (n + 1) with hQ'
    have hdeg' : Q'.natDegree ≤ n := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
      rw [hQ', coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with he | hlt
      · rw [← he, hlam, div_mul_cancel₀ _ (hlc (n + 1)), sub_self]
      · have h1 : Q.coeff N = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have h2 : (P (n + 1)).coeff N = 0 :=
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg (n + 1)) (by omega))
        rw [h1, h2, mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih Q' hdeg'
    refine ⟨Function.update c (n + 1) lam, ?_⟩
    rw [sum_range_succ, Function.update_self]
    have hrest : ∑ i ∈ range (n + 1), C (Function.update c (n + 1) lam i) * P i
        = ∑ i ∈ range (n + 1), C (c i) * P i := by
      refine sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (by rw [mem_range] at hi; omega)]
    rw [hrest, ← hc, hQ']
    ring

theorem eq_zero_of_triangular_moments {ι : Type*} [DecidableEq ι] {S : Finset ι} {α d : ι → 𝕜}
    {s : ℕ} {P : ℕ → 𝕜[X]} (hdeg : ∀ i, (P i).natDegree ≤ i) (hlc : ∀ i, (P i).coeff i ≠ 0)
    (hcard : S.card ≤ s) (hinj : ∀ j ∈ S, ∀ j' ∈ S, α j = α j' → j = j')
    (h : ∀ i < s, ∑ j ∈ S, d j * (P i).eval (α j) = 0) :
    ∀ j ∈ S, d j = 0 := by
  classical
  refine eq_zero_of_moments hcard hinj ?_
  intro i hi
  obtain ⟨c, hc⟩ := mem_span_triangular hdeg hlc i (X ^ i) (by simp)
  have hev : ∀ j, (α j : 𝕜) ^ i = ∑ t ∈ range (i + 1), c t * (P t).eval (α j) := by
    intro j
    have h1 : ((α j : 𝕜)) ^ i = (X ^ i : 𝕜[X]).eval (α j) := by simp
    rw [h1, hc, eval_finsetSum]
    exact sum_congr rfl fun t _ => by simp
  calc ∑ j ∈ S, d j * α j ^ i
      = ∑ j ∈ S, ∑ t ∈ range (i + 1), c t * (d j * (P t).eval (α j)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [hev j, mul_sum]
        exact sum_congr rfl fun t _ => by ring
    _ = ∑ t ∈ range (i + 1), c t * ∑ j ∈ S, d j * (P t).eval (α j) := by
        rw [sum_comm]
        exact sum_congr rfl fun t _ => (mul_sum _ _ _).symm
    _ = 0 := by
        refine sum_eq_zero fun t ht => ?_
        rw [mem_range] at ht
        rw [h t (by omega), mul_zero]

def shiftPoly (m c K : 𝕜) (i : ℕ) : 𝕜[X] :=
  ∏ t ∈ range i, (C m * X + C (c * t + K))

lemma shiftPoly_natDegree {m : 𝕜} (hm : m ≠ 0) (c K : 𝕜) (i : ℕ) :
    (shiftPoly m c K i).natDegree = i := by
  have hne : ∀ t ∈ range i, (C m * X + C (c * t + K) : 𝕜[X]) ≠ 0 := by
    intro t _ ht
    have hd := congrArg natDegree ht
    rw [natDegree_linear hm] at hd
    simp at hd
  rw [shiftPoly, natDegree_prod _ _ hne]
  simp only [natDegree_linear hm, sum_const, card_range, smul_eq_mul, mul_one]

lemma shiftPoly_leadingCoeff {m : 𝕜} (hm : m ≠ 0) (c K : 𝕜) (i : ℕ) :
    (shiftPoly m c K i).leadingCoeff = m ^ i := by
  rw [shiftPoly, leadingCoeff_prod]
  simp only [leadingCoeff_linear hm, prod_const, card_range]

lemma shiftPoly_coeff {m : 𝕜} (hm : m ≠ 0) (c K : 𝕜) (i : ℕ) :
    (shiftPoly m c K i).coeff i ≠ 0 := by
  have h := shiftPoly_leadingCoeff hm c K i
  rw [leadingCoeff, shiftPoly_natDegree hm] at h
  rw [h]
  exact pow_ne_zero _ hm

lemma shiftPoly_eval (m c K : 𝕜) (i : ℕ) (x : 𝕜) :
    (shiftPoly m c K i).eval x = ∏ t ∈ range i, (m * x + (c * t + K)) := by
  rw [shiftPoly, eval_prod]
  exact prod_congr rfl fun t _ => by simp

theorem eq_zero_of_shift_relations {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {α d : ι → 𝕜} {s : ℕ} {m c K : 𝕜} (hm : m ≠ 0) (hcard : S.card ≤ s)
    (hinj : ∀ j ∈ S, ∀ j' ∈ S, α j = α j' → j = j')
    (h : ∀ i < s, ∑ j ∈ S, d j * ∏ t ∈ range i, (m * α j + (c * t + K)) = 0) :
    ∀ j ∈ S, d j = 0 := by
  refine eq_zero_of_triangular_moments (P := fun i => shiftPoly m c K i)
    (fun i => (shiftPoly_natDegree hm c K i).le) (fun i => shiftPoly_coeff hm c K i) hcard hinj ?_
  intro i hi
  simpa [shiftPoly_eval] using h i hi

theorem eq_zero_of_shift_relations_one {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {α d : ι → 𝕜} {s : ℕ} {c K : 𝕜} (hcard : S.card ≤ s)
    (hinj : ∀ j ∈ S, ∀ j' ∈ S, α j = α j' → j = j')
    (h : ∀ i < s, ∑ j ∈ S, d j * ∏ t ∈ range i, (α j + (c * t + K)) = 0) :
    ∀ j ∈ S, d j = 0 := by
  refine eq_zero_of_shift_relations (m := 1) (c := c) (K := K) one_ne_zero hcard hinj fun i hi => ?_
  simpa using h i hi

end JSP773.DSec1
end
end

/- DCons2 -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

theorem eq_zero_of_biv_triangular_moments {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {α β d : ι → 𝕜} {P Q : ℕ → 𝕜[X]}
    (hPdeg : ∀ i, (P i).natDegree ≤ i) (hPlc : ∀ i, (P i).coeff i ≠ 0)
    (hQdeg : ∀ j, (Q j).natDegree ≤ j) (hQlc : ∀ j, (Q j).coeff j ≠ 0)
    {Allowed : ℕ → ℕ → Prop}
    (hmono : ∀ i j i' j', i' ≤ i → j' ≤ j → Allowed i j → Allowed i' j')
    (h : ∀ i j, Allowed i j → ∑ t ∈ S, d t * ((P i).eval (α t) * (Q j).eval (β t)) = 0) :
    ∀ i j, Allowed i j → ∑ t ∈ S, d t * (α t ^ i * β t ^ j) = 0 := by
  intro i j hij
  obtain ⟨c, hc⟩ := mem_span_triangular hPdeg hPlc i (X ^ i) (by simp)
  obtain ⟨e, he⟩ := mem_span_triangular hQdeg hQlc j (X ^ j) (by simp)
  have hA : ∀ t, (α t) ^ i = ∑ a ∈ range (i + 1), c a * (P a).eval (α t) := by
    intro t
    have hcc := congrArg (fun p : 𝕜[X] => p.eval (α t)) hc
    simpa [eval_finsetSum] using hcc
  have hB : ∀ t, (β t) ^ j = ∑ b ∈ range (j + 1), e b * (Q b).eval (β t) := by
    intro t
    have hee := congrArg (fun p : 𝕜[X] => p.eval (β t)) he
    simpa [eval_finsetSum] using hee
  have hz : ∀ a ∈ range (i + 1), ∀ b ∈ range (j + 1),
      ∑ t ∈ S, d t * ((P a).eval (α t) * (Q b).eval (β t)) = 0 := by
    intro a ha b hb
    rw [mem_range] at ha hb
    exact h a b (hmono i j a b (by omega) (by omega) hij)
  calc ∑ t ∈ S, d t * (α t ^ i * β t ^ j)
      = ∑ t ∈ S, ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1),
          (c a * e b) * (d t * ((P a).eval (α t) * (Q b).eval (β t))) := by
        refine sum_congr rfl fun t _ => ?_
        rw [hA t, hB t, Finset.sum_mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact sum_congr rfl fun b _ => by ring
    _ = ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1),
          (c a * e b) * ∑ t ∈ S, d t * ((P a).eval (α t) * (Q b).eval (β t)) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
    _ = 0 := by
        refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
        rw [hz a ha b hb, mul_zero]

theorem consequence_two {ι : Type*} [DecidableEq ι] {S : Finset ι} {α β d : ι → 𝕜} {rv : ι → ℕ}
    {κ ρ : 𝕜} (hρ : ρ - 1 ≠ 0)
    (hlin : ∀ t ∈ S, α t + ρ * β t = κ + (ρ - 1) * rv t)
    {r₀ s₀ : ℕ} (hr₀ : ∀ t ∈ S, rv t ≤ r₀)
    (hcard₀ : (S.filter (fun t => rv t = r₀)).card ≤ s₀)
    (hinj : ∀ t ∈ S.filter (fun t => rv t = r₀), ∀ t' ∈ S.filter (fun t => rv t = r₀),
      α t = α t' → t = t')
    (hmom : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∑ t ∈ S, d t * (α t ^ i * β t ^ j) = 0) :
    ∀ t ∈ S, rv t = r₀ → d t = 0 := by
  classical
  set V : 𝕜[X] := ∏ v ∈ range r₀, (X - C (κ + (ρ - 1) * v)) with hV
  have hVdeg : V.natDegree = r₀ := by
    rw [hV, natDegree_prod _ _ fun v _ => X_sub_C_ne_zero _]
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  have hVev : ∀ t ∈ S, V.eval (α t + ρ * β t)
      = ∏ v ∈ range r₀, ((ρ - 1) * ((rv t : 𝕜) - v)) := by
    intro t ht
    rw [hV, eval_prod, hlin t ht]
    refine prod_congr rfl fun v _ => ?_
    rw [eval_sub, eval_X, eval_C]
    ring
  set Vc : 𝕜 := ∏ v ∈ range r₀, ((ρ - 1) * ((r₀ : 𝕜) - v)) with hVc
  have hVcne : Vc ≠ 0 := by
    rw [hVc]
    refine prod_ne_zero_iff.mpr fun v hv => ?_
    rw [mem_range] at hv
    refine mul_ne_zero hρ (sub_ne_zero.mpr ?_)
    exact fun hcast => absurd (Nat.cast_injective hcast) (by omega)

  have hkey : ∀ m, m + 1 ≤ s₀ → ∑ t ∈ S.filter (fun t => rv t = r₀), d t * α t ^ m = 0 := by
    intro m hm
    have hsum : ∑ t ∈ S, d t * (V.eval (α t + ρ * β t) * α t ^ m) = 0 := by
      have hexp : ∀ t ∈ S, d t * (V.eval (α t + ρ * β t) * α t ^ m)
          = ∑ n ∈ range (r₀ + 1), ∑ i ∈ range (n + 1),
              (V.coeff n * (ρ ^ (n - i) * (n.choose i : 𝕜))) *
                (d t * (α t ^ (i + m) * β t ^ (n - i))) := by
        intro t _
        rw [eval_eq_sum_range, hVdeg, Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [add_pow, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_pow]
        ring
      rw [sum_congr rfl hexp, Finset.sum_comm]
      refine sum_eq_zero fun n hn => ?_
      rw [Finset.sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [mem_range] at hn hi
      rw [← mul_sum, hmom (i + m) (n - i) (by omega) (by omega), mul_zero]
    rw [← sum_filter_add_sum_filter_not S (fun t => rv t = r₀)] at hsum
    have hrest : ∑ t ∈ S.filter (fun t => ¬ rv t = r₀),
        d t * (V.eval (α t + ρ * β t) * α t ^ m) = 0 := by
      refine sum_eq_zero fun t ht => ?_
      rw [mem_filter] at ht
      rw [hVev t ht.1]
      have : ∏ v ∈ range r₀, ((ρ - 1) * ((rv t : 𝕜) - v)) = 0 := by
        refine prod_eq_zero (i := rv t) (mem_range.mpr (lt_of_le_of_ne (hr₀ t ht.1) ht.2)) ?_
        simp
      rw [this, zero_mul, mul_zero]
    rw [hrest, add_zero] at hsum
    have hgrp : ∑ t ∈ S.filter (fun t => rv t = r₀),
        d t * (V.eval (α t + ρ * β t) * α t ^ m)
        = Vc * ∑ t ∈ S.filter (fun t => rv t = r₀), d t * α t ^ m := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [mem_filter] at ht
      rw [hVev t ht.1, ht.2, hVc]
      ring
    rw [hgrp] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hVcne
  intro t ht hrt
  refine eq_zero_of_moments hcard₀ hinj (fun m hm => hkey m (by omega)) t ?_
  exact mem_filter.mpr ⟨ht, hrt⟩

end JSP773.DSec1
end
end

/- SymTri -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def price (i : ℕ) : ℕ := if i=0 then 0 else 2*((i+1)/2)+1

lemma price_mono {i j : ℕ} (h : i ≤ j) : price i ≤ price j := by
  unfold price;split_ifs <;> omega

lemma price_add (i : ℕ) : price i+2 ≤ price (i+2) := by
  have hh : (i+2+1)/2=(i+1)/2+1 := by omega
  unfold price;rw [if_neg (by omega : i+2≠0),hh];split <;> omega

lemma price_le (i : ℕ) : price i ≤ 3*i := by unfold price;split <;> omega

lemma price_extra (i j : ℕ) : price (i+j) ≤ price i+3*j := by
  unfold price;split_ifs <;> omega

def linearP (K : ℕ) : 𝕜[X] := C 2*X + C (2*(K:𝕜)+6)
def quadP (K : ℕ) : 𝕜[X] :=
  C 4*X^2 + C (8*(K:𝕜)+20)*X + C (12*(K:𝕜)+24)

def triP (K : ℕ) : ℕ → 𝕜[X]
  | 0 => 1
  | 1 => linearP K
  | i+2 => quadP K * (triP K i).comp (X+C 2)

lemma linear_deg (K : ℕ) : (linearP (𝕜:=𝕜) K).natDegree = 1 := by
  rw [linearP,natDegree_add_C,natDegree_C_mul (by norm_num),natDegree_X]

lemma quad_deg (K : ℕ) : (quadP (𝕜:=𝕜) K).natDegree = 2 := by
  have ht := natDegree_C_mul_X_pow 2 (4:𝕜) (by norm_num)
  have hu : (C (8*(K:𝕜)+20) * X).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X])
  rw [quadP,natDegree_add_C,natDegree_add_eq_left_of_natDegree_lt (by rw [ht];omega),ht]

lemma tri_deg (K i : ℕ) : (triP (𝕜:=𝕜) K i).natDegree = i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => rw [triP,natDegree_one]
    | 1 => rw [triP,linear_deg]
    | j+2 =>
      have h1 : quadP (𝕜:=𝕜) K ≠ 0 := ne_zero_of_natDegree_gt (by rw [quad_deg];decide : 0 < _)
      have h2 : (triP (𝕜:=𝕜) K j).comp (X+C 2) ≠ 0 := by
        by_cases hz : j=0
        · simp [hz,triP]
        · apply ne_zero_of_natDegree_gt (n:=0)
          rw [natDegree_comp,natDegree_X_add_C,ih j (by omega)];omega
      rw [triP,natDegree_mul h1 h2,quad_deg,natDegree_comp,natDegree_X_add_C,ih j (by omega)];omega

lemma tri_lc (K i : ℕ) : (triP (𝕜:=𝕜) K i).coeff i ≠ 0 := by
  have hne : triP (𝕜:=𝕜) K i ≠ 0 := by
    by_cases hz : i=0
    · simp [hz,triP]
    · apply ne_zero_of_natDegree_gt (n:=0);rw [tri_deg];omega
  have he := leadingCoeff_ne_zero.mpr hne
  rwa [leadingCoeff,tri_deg] at he

lemma tri_one (K : ℕ) (a : 𝕜) : (triP K 1).eval a = c1 K a := by
  simp [triP,linearP,c1];ring

lemma tri_step (K i : ℕ) (a : 𝕜) :
    (triP K (i+2)).eval a = (2*c2 K a) * (triP K i).eval (a+2) := by
  rw [triP,eval_mul,eval_comp]
  simp only [quadP,c2,eval_add,eval_pow,eval_C,eval_X,eval_mul];ring

variable {T : Setting} {w : Weight 𝕜} {δ z : ℤ} {f : Col → 𝕜}

lemma detect_tri (hm : 0<T.m) (ha : ∀ p a, f (bump p a) = f p)
    (hf : ∀ δ : ℤ, z<δ → Detect T w δ f)
    (i : ℕ) (hδ : (price i:ℤ)*T.m+z < δ) :
    Detect T w δ (fun p => (triP T.K i).eval (alpha T p) * f p) := by
  induction i using Nat.strong_induction_on generalizing δ with
  | ind i ih =>
    match i with
    | 0 =>
      simp only [price,if_true,Nat.cast_zero,zero_mul,zero_add] at hδ
      simpa only [triP,eval_one,one_mul] using hf δ hδ
    | 1 =>
      rw [show price 1=3 from rfl] at hδ
      have h := detect_next (w:=w) (δ:=δ) (e:=3) (g:=fun p => c1 T.K (alpha T p)) hm
        (step₁ T) (diff1 T.K) (fun p h => step₁_eval T h) (fun _ a h => diff1_bound T.K a h)
        (fun p hp => diff1_coeff T.K _ hp)
        (hf _ (by push_cast at *;omega))
      exact h.congr fun p _ => by rw [tri_one,ha]
    | j+2 =>
      have hd : (price j:ℤ)*T.m+z < δ - (↑(2:ℕ):ℤ)*T.m := by
        have hl := Nat.mul_le_mul_right T.m (price_add j)
        rw [Nat.add_mul] at hl
        omega
      have h := detect_next (w:=w) (δ:=δ) (e:=2) (g:=fun p => 2*c2 T.K (alpha T p)) hm
        (step₂ T) (diff2 T.K) (fun p h => step₂_eval T h) (fun _ a h => diff2_bound T.K a h)
        (fun p hp => diff2_coeff T.K _ hp)
        (ih j (by omega) hd)
      refine h.congr fun p _ => ?_
      have he : alpha (𝕜:=𝕜) T (bump p (p.2.1+2)) = alpha T p + 2 := by
        simp only [alpha,bump];push_cast;ring
      rw [ha,he,tri_step];ring

lemma detect_pow (hm : 0<T.m) (ha : ∀ p a, f (bump p a) = f p)
    (hf : ∀ δ : ℤ, z<δ → Detect T w δ f)
    (i : ℕ) (hδ : (price i:ℤ)*T.m+z < δ) :
    Detect T w δ (fun p => (alpha T p)^i * f p) := by
  obtain ⟨c,hc⟩ := mem_span_triangular (P:=triP T.K)
    (fun j => (tri_deg T.K j).le) (tri_lc (𝕜:=𝕜) T.K) i (X^i) (by rw [natDegree_X_pow])
  have hb (j) (hj : j∈range (i+1)) : (price j:ℤ)*T.m+z < δ := by
    have hm' : (price j:ℤ)*T.m ≤ (price i:ℤ)*T.m := by
      exact_mod_cast Nat.mul_le_mul_right T.m (price_mono (Nat.le_of_lt_succ (mem_range.mp hj)))
    omega
  have hu := Detect.sum (range (i+1)) (fun j p => c j * ((triP T.K j).eval (alpha T p) * f p))
    (fun j hj => (detect_tri hm ha hf j (hb j hj)).scale _)
  refine hu.congr fun p _ => ?_
  have h := congrArg (Polynomial.eval (alpha (𝕜:=𝕜) T p)) hc
  simp only [eval_pow,eval_X,eval_finsetSum,eval_mul,eval_C] at h
  rw [h,sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end JSP773.Sym
end
end

/- SymXY -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

def flip (T : Setting) : Setting := ⟨T.L,T.K,T.n,T.m⟩
def other (w : Weight 𝕜) : Weight 𝕜 := ⟨w.y,w.x,w.v,w.u,w.hy,w.hx,w.hv,w.hu⟩
def turn (p : Col) : Col := (3-p.1,p.2.2,p.2.1)

def transpose (T : Setting) : Box 𝕜 T →ₗ[𝕜] Box 𝕜 (flip T) where
  toFun v i j := v j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {T : Setting} {p : Col} {w : Weight 𝕜} {δ : ℤ}

lemma turn_basis (T : Setting) (hp : p.1≤3) :
    transpose T (basis T p : Box 𝕜 T) = basis (flip T) (turn p) := by
  funext i j
  simp only [transpose,basis,turn,flip,LinearMap.coe_mk,AddHom.coe_mk,Nat.sub_sub_self hp]
  exact mul_comm _ _

lemma turn_cost (T : Setting) (hp : p.1≤3) :
    cost (flip T) (turn p) = cost T p := by
  simp only [cost,flip,turn,slackT,Nat.cast_sub hp];push_cast;ring

lemma turn_lc (w : Weight 𝕜) (hp : p.1≤3) :
    lc (other w) (turn p) = lc w p := by
  simp only [lc,turn,other,Nat.sub_sub_self hp];ring

lemma Detect.reflect {f : Col → 𝕜} (h : Detect (flip T) (other w) δ f) :
    Detect T w δ (fun p => f (turn p)) := by
  obtain ⟨φ,hφ⟩ := h
  refine ⟨φ.comp (transpose T),fun p hp hd => ?_⟩
  rw [LinearMap.comp_apply,turn_basis T hp,hφ _ (Nat.sub_le 3 _) (by rwa [turn_cost T hp]),
    turn_cost T hp,turn_lc w hp]

lemma Works.reflect (h : Works T w) : Works (flip T) (other w) := by
  intro δ hδ
  have he : Detect (flip (flip T)) (other (other w)) δ (fun _ => 1) := h δ hδ
  exact Detect.reflect he

lemma detect_beta (hn : 0<T.n) (h : Works T w)
    (j : ℕ) (hδ : (price j:ℤ)*T.n < δ) :
    Detect T w δ (fun p => (beta T p)^j) := by
  have he := detect_pow (T:=flip T) (w:=other w) (z:=0) (f:=fun _ => 1)
    hn (fun _ _ => rfl) h.reflect j (δ:=δ) (by rw [add_zero];exact hδ)
  refine he.reflect.congr (fun p hp => ?_)
  rw [mul_one];rfl

theorem detect_xy (hm : 0<T.m) (hn : 0<T.n) (h : Works T w)
    (i j : ℕ) (hδ : (price i:ℤ)*T.m+(price j:ℤ)*T.n < δ) :
    Detect T w δ (fun p => (alpha T p)^i * (beta T p)^j) :=
  detect_pow (z:=(price j:ℤ)*T.n) hm (fun _ _ => rfl) (fun _ hb => detect_beta hn h j hb) i hδ

theorem detect_x (hm : 0<T.m) (h : Works T w)
    (i : ℕ) (hδ : (price i:ℤ)*T.m < δ) :
    Detect T w δ (fun p => (alpha T p)^i) := by
  have he := detect_pow (T:=T) (w:=w) (z:=0) (f:=fun _ => 1)
    hm (fun _ _ => rfl) h i (δ:=δ) (by rwa [add_zero])
  exact he.congr (fun _ _ => mul_one _)

end JSP773.Sym
end
end

/- DGeneric -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem generic_no_relation {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {Cols : Finset (ℕ × ℕ × ℕ)} {K L u v w x y A B : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K + 1) ∧ τ ∉ marksP (pg L) g (L + 1)) ∨
      (τ ∈ marksP (pg L) g (L + 1) ∧ τ ∉ marksP (pg K) f (K + 1)) → τ = tstar)
    (hw : ∀ p ∈ Cols, p.1 ≤ w) (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B)
    (hparX : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (hparY : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    (hpos : ∀ p ∈ Cols, 0 < slackT K L f.natDegree g.natDegree w x y p)
    (hinj : ∀ p ∈ Cols, ∀ q ∈ Cols, p ≠ q →
      slackT K L f.natDegree g.natDegree w x y p ≠ slackT K L f.natDegree g.natDegree w x y q)
    (hcard : (rowSet K L u v w x y).card < Cols.card) : False := by
  classical
  obtain ⟨c, ⟨p₁, hp₁, hc₁⟩, hzero, hrows⟩ := exists_relation (𝕜 := 𝕜) hcard
  set S := Cols.filter fun p => c p ≠ 0 with hS
  have hSne : S.Nonempty := ⟨p₁, by simp only [hS, mem_filter]; exact ⟨hp₁, hc₁⟩⟩
  obtain ⟨p₀, hp₀S, hmin⟩ :=
    S.exists_min_image (fun p => slackT K L f.natDegree g.natDegree w x y p) hSne
  simp only [hS, mem_filter] at hp₀S
  refine no_relation_peilin hf hg hx hy hxw hyw hlone hw hA hB hparX hparY ?_ ?_
    hp₀S.1 hp₀S.2 ?_
  · intro i j hij t ht hht s hs hhs
    exact hrows i j hij t ht hht s hs hhs
  · exact fun p hp _ => hpos p hp
  · intro p hp hne hc
    have hmem : p ∈ S := by simp only [hS, mem_filter]; exact ⟨hp, hc⟩
    exact lt_of_le_of_ne (hmin p hmem) (hinj p₀ hp₀S.1 p hp (Ne.symm hne))

end JSP773.DSec1
end
end

/- DTies -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

def Iof (K x : ℕ) (c : ℕ × ℕ × ℕ) : ℤ := ((c.1 : ℤ) - x) * K - x - c.2.1

def Jof (L w y : ℕ) (c : ℕ × ℕ × ℕ) : ℤ := ((w : ℤ) - c.1 - y) * L - y - c.2.2

lemma slackT_eq_IJ (K L m n w x y : ℕ) (c : ℕ × ℕ × ℕ) :
    slackT K L m n w x y c = m * Iof K x c + n * Jof L w y c := by
  simp only [slackT, Iof, Jof]

lemma even_Iof {K x u a a' r r' b b' : ℕ} (h : (a + K * r) % 2 = u % 2) (h' : (a' + K * r') % 2 = u % 2) :
    ∃ α : ℤ, Iof K x (r, a, b) - Iof K x (r', a', b') = 2 * α := by
  have hd : (2 : ℤ) ∣ ((a : ℤ) + (K : ℤ) * r) - ((a' : ℤ) + (K : ℤ) * r') := by
    have e : ((a + K * r : ℕ) : ℤ) = (a : ℤ) + (K : ℤ) * r := by push_cast; ring
    have e' : ((a' + K * r' : ℕ) : ℤ) = (a' : ℤ) + (K : ℤ) * r' := by push_cast; ring
    have h2 : ((a + K * r : ℕ) : ℤ) % 2 = ((a' + K * r' : ℕ) : ℤ) % 2 := by
      have : (a + K * r) % 2 = (a' + K * r') % 2 := by omega
      omega
    rw [e, e'] at h2
    omega
  obtain ⟨α, hα⟩ := hd
  refine ⟨α - ((a : ℤ) - a'), ?_⟩
  simp only [Iof]
  linarith [hα]

lemma even_Jof {L w y v b b' r r' a a' : ℕ} (hr : r ≤ w) (hr' : r' ≤ w)
    (h : (b + L * (w - r)) % 2 = v % 2) (h' : (b' + L * (w - r')) % 2 = v % 2) :
    ∃ β : ℤ, Jof L w y (r, a, b) - Jof L w y (r', a', b') = 2 * β := by
  have hd : (2 : ℤ) ∣ ((b : ℤ) + (L : ℤ) * ((w : ℤ) - r)) - ((b' : ℤ) + (L : ℤ) * ((w : ℤ) - r')) := by
    have e : ((b + L * (w - r) : ℕ) : ℤ) = (b : ℤ) + (L : ℤ) * ((w : ℤ) - r) := by
      push_cast [Nat.cast_sub hr]; ring
    have e' : ((b' + L * (w - r') : ℕ) : ℤ) = (b' : ℤ) + (L : ℤ) * ((w : ℤ) - r') := by
      push_cast [Nat.cast_sub hr']; ring
    have h2 : ((b + L * (w - r) : ℕ) : ℤ) % 2 = ((b' + L * (w - r') : ℕ) : ℤ) % 2 := by
      have : (b + L * (w - r)) % 2 = (b' + L * (w - r')) % 2 := by omega
      omega
    rw [e, e'] at h2
    omega
  obtain ⟨β, hβ⟩ := hd
  refine ⟨β - ((b : ℤ) - b'), ?_⟩
  simp only [Jof]
  linarith [hβ]

theorem Jof_eq_of_slackT_eq {K L m n w x y u v q pp : ℕ} (hq : 0 < q) (hpq : Nat.Coprime pp q)
    (hmn : n * q = m * pp) (hm : 0 < m)
    {c c' : ℕ × ℕ × ℕ} (hw : c.1 ≤ w) (hw' : c'.1 ≤ w)
    (hX : (c.2.1 + K * c.1) % 2 = u % 2) (hX' : (c'.2.1 + K * c'.1) % 2 = u % 2)
    (hY : (c.2.2 + L * (w - c.1)) % 2 = v % 2) (hY' : (c'.2.2 + L * (w - c'.1)) % 2 = v % 2)
    (hspread : |Jof L w y c - Jof L w y c'| < 2 * q)
    (heq : slackT K L m n w x y c = slackT K L m n w x y c') :
    Jof L w y c = Jof L w y c' := by
  obtain ⟨r, a, b⟩ := c
  obtain ⟨r', a', b'⟩ := c'
  obtain ⟨α, hα⟩ := even_Iof (x := x) (b := b) (b' := b') hX hX'
  obtain ⟨β, hβ⟩ := even_Jof (y := y) (a := a) (a' := a') hw hw' hY hY'
  rw [slackT_eq_IJ, slackT_eq_IJ] at heq

  have h1 : (m : ℤ) * (Iof K x (r, a, b) - Iof K x (r', a', b'))
      = (n : ℤ) * (Jof L w y (r', a', b') - Jof L w y (r, a, b)) := by linarith
  have hcast : (n : ℤ) * q = (m : ℤ) * pp := by exact_mod_cast hmn
  have key : (q : ℤ) * (2 * α) = (pp : ℤ) * (-(2 * β)) := by
    have h2 : (m : ℤ) * ((q : ℤ) * (2 * α)) = (m : ℤ) * ((pp : ℤ) * (-(2 * β))) :=
      calc (m : ℤ) * ((q : ℤ) * (2 * α)) = (q : ℤ) * ((m : ℤ) * (2 * α)) := by ring
        _ = (q : ℤ) * ((m : ℤ) * (Iof K x (r, a, b) - Iof K x (r', a', b'))) := by rw [← hα]
        _ = (q : ℤ) * ((n : ℤ) * (Jof L w y (r', a', b') - Jof L w y (r, a, b))) := by rw [h1]
        _ = ((n : ℤ) * q) * (Jof L w y (r', a', b') - Jof L w y (r, a, b)) := by ring
        _ = ((m : ℤ) * pp) * (Jof L w y (r', a', b') - Jof L w y (r, a, b)) := by rw [hcast]
        _ = (m : ℤ) * ((pp : ℤ) * (-(2 * β))) := by rw [← hβ]; ring
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    exact mul_left_cancel₀ hm0 h2

  have hdvd : (q : ℤ) ∣ β := by
    have h3 : (q : ℤ) ∣ (pp : ℤ) * β := ⟨-α, by linarith [key]⟩
    have hcop : IsCoprime (q : ℤ) (pp : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa using hpq.symm
    exact hcop.dvd_of_dvd_mul_left h3
  obtain ⟨γ, hγ⟩ := hdvd
  have hJJ : Jof L w y (r, a, b) - Jof L w y (r', a', b') = 2 * (q : ℤ) * γ := by
    rw [hβ, hγ]; ring
  rw [hJJ] at hspread
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  have hγ0 : γ = 0 := by
    by_contra h
    have h1 : (1 : ℤ) ≤ |γ| := Int.one_le_abs h
    have h2 : (2 : ℤ) * q ≤ |2 * (q : ℤ) * γ| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * (q : ℤ))]
      nlinarith
    linarith
  rw [hγ0, mul_zero] at hJJ
  linarith [hJJ]

theorem eq_of_slackT_eq {K L m n w x y u v q pp : ℕ} (hq : 0 < q) (hpq : Nat.Coprime pp q)
    (hmn : n * q = m * pp) (hm : 0 < m)
    {c c' : ℕ × ℕ × ℕ} (hw : c.1 ≤ w) (hw' : c'.1 ≤ w)
    (hX : (c.2.1 + K * c.1) % 2 = u % 2) (hX' : (c'.2.1 + K * c'.1) % 2 = u % 2)
    (hY : (c.2.2 + L * (w - c.1)) % 2 = v % 2) (hY' : (c'.2.2 + L * (w - c'.1)) % 2 = v % 2)
    (hspread : |Jof L w y c - Jof L w y c'| < 2 * q)
    (hJdet : Jof L w y c = Jof L w y c' → c.1 = c'.1 ∧ c.2.2 = c'.2.2)
    (heq : slackT K L m n w x y c = slackT K L m n w x y c') : c = c' := by
  have hJ := Jof_eq_of_slackT_eq (u := u) (v := v) (x := x) hq hpq hmn hm hw hw' hX hX' hY hY'
    hspread heq
  obtain ⟨hr, hb⟩ := hJdet hJ
  rw [slackT_eq_IJ, slackT_eq_IJ, hJ] at heq
  have hm0 : ((m : ℤ)) ≠ 0 := by exact_mod_cast hm.ne'
  have hI : Iof K x c = Iof K x c' := by
    refine mul_left_cancel₀ hm0 ?_
    linarith
  obtain ⟨r, a, b⟩ := c
  obtain ⟨r', a', b'⟩ := c'
  simp only at hr hb
  subst hr; subst hb
  simp only [Iof] at hI
  have ha : (a : ℤ) = a' := by linarith
  have ha' : a = a' := by exact_mod_cast ha
  subst ha'
  rfl

section test

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem generic_test {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {Cols : Finset (ℕ × ℕ × ℕ)} {K L u v w x y A B q pp : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K + 1) ∧ τ ∉ marksP (pg L) g (L + 1)) ∨
      (τ ∈ marksP (pg L) g (L + 1) ∧ τ ∉ marksP (pg K) f (K + 1)) → τ = tstar)
    (hw : ∀ c ∈ Cols, c.1 ≤ w) (hA : ∀ c ∈ Cols, c.2.1 < A) (hB : ∀ c ∈ Cols, c.2.2 < B)
    (hparX : ∀ c ∈ Cols, (c.2.1 + K * c.1) % 2 = u % 2)
    (hparY : ∀ c ∈ Cols, (c.2.2 + L * (w - c.1)) % 2 = v % 2)
    (hL0 : 0 < L)
    (hρL : (K : ℤ) * f.natDegree ≤ g.natDegree * ((L : ℤ) + 1))
    (hρH : (g.natDegree : ℤ) * L < ((K : ℤ) + 1) * f.natDegree)
    (hlf : ∀ c ∈ Cols, 0 < Iof K x c * ((L : ℤ) + 1) + Jof L w y c * K)
    (hrt : ∀ c ∈ Cols, 0 ≤ Iof K x c * L + Jof L w y c * ((K : ℤ) + 1))
    (hq : 0 < q) (hpq : Nat.Coprime pp q) (hmn : g.natDegree * q = f.natDegree * pp)
    (hspread : ∀ c ∈ Cols, ∀ c' ∈ Cols, |Jof L w y c - Jof L w y c'| < 2 * q)
    (hJdet : ∀ c ∈ Cols, ∀ c' ∈ Cols, Jof L w y c = Jof L w y c' → c.1 = c'.1 ∧ c.2.2 = c'.2.2)
    (hcard : Erows K L u v w x y < Cols.card) : False := by
  have hm : (0 : ℤ) < f.natDegree := by exact_mod_cast hf
  have hpos : ∀ c ∈ Cols, 0 < slackT K L f.natDegree g.natDegree w x y c := by
    intro c hc
    rw [slackT_eq_IJ]
    refine JSP773.DCheck.endpoint_pos (Ld := (L : ℤ) + 1) (Ln := (K : ℤ)) (Hd := (L : ℤ)) (Hn := (K : ℤ) + 1)
      (by positivity) (by exact_mod_cast hL0) hm hρH hρL (le_of_lt (hlf c hc)) (hrt c hc) ?_ ?_
    · have h1 := hlf c hc
      have h2 := hrt c hc
      have hL' : (0 : ℤ) < L := by exact_mod_cast hL0
      nlinarith
    · intro _; exact hlf c hc
  refine generic_no_relation hf hg hx hy hxw hyw hlone hw hA hB hparX hparY hpos ?_
    (lt_of_le_of_lt (card_rowSet_le K L u v w x y) hcard)
  intro c hc c' hc' hne heq
  exact hne (eq_of_slackT_eq (u := u) (v := v) (y := y) hq hpq hmn hf (hw c hc) (hw c' hc')
    (hparX c hc) (hparX c' hc') (hparY c hc) (hparY c' hc') (hspread c hc c' hc')
    (hJdet c hc c' hc') heq)

end test

end JSP773.DSec1
end
end

/- DGenData -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

def parCount (M p : ℕ) : ℕ := if M < p then 0 else (M - p) / 2 + 1

lemma card_filter_parity (M p : ℕ) (hp : p < 2) :
    ((range (M + 1)).filter fun a => a % 2 = p).card = parCount M p := by
  classical
  induction M with
  | zero => interval_cases p <;> decide
  | succ M ih =>
      rw [range_add_one, filter_insert]
      by_cases h : (M + 1) % 2 = p
      · rw [if_pos h, card_insert_of_notMem (by simp), ih]
        unfold parCount
        split_ifs <;> omega
      · rw [if_neg h, ih]
        unfold parCount
        split_ifs <;> omega

def A1n (K L r b' : ℕ) : ℕ := K * (b' + r) - K - (L + 1)

def A2n (K L r b' : ℕ) : ℕ := (K + 1) * b' - L * r

def abnd (K L r b' : ℕ) : ℕ := min ((A1n K L r b' - 1) / (L + 1)) (A2n K L r b' / L)

def okCol (K L v r b' : ℕ) : Bool :=
  decide (K + L + 1 < K * (b' + r) ∧ L * r ≤ (K + 1) * b' ∧
    (L - 1 - b' + L * (3 - r)) % 2 = v % 2)

def colRow (K L u v r b' : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if okCol K L v r b' then
    ((range (abnd K L r b' + 1)).filter fun a => a % 2 = (u + K * r) % 2).image
      fun a => (r, a, L - 1 - b')
  else ∅

def genCols (K L u v : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range 4).biUnion fun r => (range L).biUnion fun b' => colRow K L u v r b'

def ccount (K L u v : ℕ) : ℕ :=
  ∑ r ∈ range 4, ∑ b' ∈ range L,
    if okCol K L v r b' then parCount (abnd K L r b') ((u + K * r) % 2) else 0

lemma mem_colRow {K L u v r b' : ℕ} {c : ℕ × ℕ × ℕ} :
    c ∈ colRow K L u v r b' ↔ okCol K L v r b' = true ∧ c.1 = r ∧ c.2.2 = L - 1 - b' ∧
      c.2.1 ≤ abnd K L r b' ∧ c.2.1 % 2 = (u + K * r) % 2 := by
  classical
  obtain ⟨r₁, a, b⟩ := c
  by_cases h : okCol K L v r b' = true
  · rw [colRow, if_pos h, mem_image]
    constructor
    · rintro ⟨a', hmem, heq⟩
      rw [mem_filter, mem_range] at hmem
      cases heq
      exact ⟨h, rfl, rfl, Nat.lt_succ_iff.mp hmem.1, hmem.2⟩
    · rintro ⟨-, h1, h3, ha, hp⟩
      simp only at h1 h3 ha hp
      subst h1; subst h3
      exact ⟨a, by rw [mem_filter, mem_range]; exact ⟨Nat.lt_succ_of_le ha, hp⟩, rfl⟩
  · rw [colRow, if_neg h]
    simp only [notMem_empty, false_iff, not_and]
    intro hc; exact absurd hc h

lemma card_colRow (K L u v r b' : ℕ) :
    (colRow K L u v r b').card =
      if okCol K L v r b' then parCount (abnd K L r b') ((u + K * r) % 2) else 0 := by
  classical
  by_cases h : okCol K L v r b' = true
  · rw [colRow, if_pos h, if_pos h, card_image_of_injective _ (by intro a₁ a₂ ha; simpa using ha),
      card_filter_parity _ _ (Nat.mod_lt _ (by norm_num))]
  · rw [colRow, if_neg h, if_neg h, card_empty]

lemma card_genCols (K L u v : ℕ) : (genCols K L u v).card = ccount K L u v := by
  classical
  rw [genCols, ccount, card_biUnion]
  · refine sum_congr rfl fun r _ => ?_
    rw [card_biUnion]
    · exact sum_congr rfl fun b' _ => card_colRow K L u v r b'
    · intro b₁ h₁ b₂ h₂ hne
      simp only [mem_coe, mem_range] at h₁ h₂
      refine disjoint_left.2 fun c hc₁ hc₂ => ?_
      rw [mem_colRow] at hc₁ hc₂
      exact hne (by omega)
  · intro r₁ h₁ r₂ h₂ hne
    refine disjoint_left.2 fun c hc₁ hc₂ => ?_
    simp only [mem_biUnion] at hc₁ hc₂
    obtain ⟨b₁, hb₁, hc₁⟩ := hc₁
    obtain ⟨b₂, hb₂, hc₂⟩ := hc₂
    rw [mem_colRow] at hc₁ hc₂
    exact hne (by omega)

lemma mem_genCols {K L u v : ℕ} {c : ℕ × ℕ × ℕ} :
    c ∈ genCols K L u v ↔ ∃ b' < L, c.1 < 4 ∧ okCol K L v c.1 b' = true ∧
      c.2.1 ≤ abnd K L c.1 b' ∧ c.2.1 % 2 = (u + K * c.1) % 2 ∧ c.2.2 = L - 1 - b' := by
  classical
  constructor
  · intro h
    rw [genCols, mem_biUnion] at h
    obtain ⟨r, hr, h⟩ := h
    rw [mem_biUnion] at h
    obtain ⟨b', hb', h⟩ := h
    rw [mem_colRow] at h
    obtain ⟨hk, h1, h3, ha, hp⟩ := h
    subst h1
    exact ⟨b', mem_range.1 hb', mem_range.1 hr, hk, ha, hp, h3⟩
  · rintro ⟨b', hb', hr, hk, ha, hp, h3⟩
    rw [genCols, mem_biUnion]
    refine ⟨c.1, mem_range.2 hr, ?_⟩
    rw [mem_biUnion]
    exact ⟨b', mem_range.2 hb', mem_colRow.2 ⟨hk, rfl, h3, ha, hp⟩⟩

lemma okCol_iff {K L v r b' : ℕ} : okCol K L v r b' = true ↔
    K + L + 1 < K * (b' + r) ∧ L * r ≤ (K + 1) * b' ∧
      (L - 1 - b' + L * (3 - r)) % 2 = v % 2 := by
  rw [okCol, decide_eq_true_iff]

lemma A1n_cast {K L r b' : ℕ} (h : K + L + 1 < K * (b' + r)) :
    (A1n K L r b' : ℤ) = (K : ℤ) * ((b' : ℤ) + r) - K - ((L : ℤ) + 1) := by
  have : ((K * (b' + r) : ℕ) : ℤ) = (K : ℤ) * ((b' : ℤ) + r) := by push_cast; ring
  rw [A1n]
  omega

lemma A2n_cast {K L r b' : ℕ} (h : L * r ≤ (K + 1) * b') :
    (A2n K L r b' : ℤ) = ((K : ℤ) + 1) * b' - (L : ℤ) * r := by
  have h1 : (((K + 1) * b' : ℕ) : ℤ) = ((K : ℤ) + 1) * b' := by push_cast; ring
  have h2 : ((L * r : ℕ) : ℤ) = (L : ℤ) * r := by push_cast; ring
  rw [A2n]
  omega

lemma lf_eq (K L r a b' : ℕ) (hb' : b' < L) (hk : okCol K L 0 r b' = true ∨ True) :
    Iof K 1 (r, a, L - 1 - b') * ((L : ℤ) + 1) + Jof L 3 1 (r, a, L - 1 - b') * K
      = (K : ℤ) * ((b' : ℤ) + r - 1) - ((L : ℤ) + 1) - a * ((L : ℤ) + 1) := by
  have hb : ((L - 1 - b' : ℕ) : ℤ) = (L : ℤ) - 1 - b' := by omega
  simp only [Iof, Jof, hb]
  push_cast
  ring

lemma rt_eq (K L r a b' : ℕ) (hb' : b' < L) :
    Iof K 1 (r, a, L - 1 - b') * (L : ℤ) + Jof L 3 1 (r, a, L - 1 - b') * ((K : ℤ) + 1)
      = ((K : ℤ) + 1) * b' - (L : ℤ) * r - a * (L : ℤ) := by
  have hb : ((L - 1 - b' : ℕ) : ℤ) = (L : ℤ) - 1 - b' := by omega
  simp only [Iof, Jof, hb]
  push_cast
  ring

lemma genCols_lf {K L u v : ℕ} (hL : 0 < L) {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) :
    0 < Iof K 1 c * ((L : ℤ) + 1) + Jof L 3 1 c * K := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  obtain ⟨g1, g2, g3⟩ := okCol_iff.1 hk
  have hmul : c.2.1 * (L + 1) ≤ A1n K L c.1 b' - 1 :=
    (Nat.le_div_iff_mul_le (by omega)).1 (le_trans ha (min_le_left _ _))
  have hA1 := A1n_cast (K := K) (L := L) (r := c.1) (b' := b') g1
  have hcast : ((c.2.1 * (L + 1) : ℕ) : ℤ) = (c.2.1 : ℤ) * ((L : ℤ) + 1) := by push_cast; ring
  have hA1pos : 1 ≤ A1n K L c.1 b' := by rw [A1n]; omega
  have hkey : (c.2.1 : ℤ) * ((L : ℤ) + 1) < (A1n K L c.1 b' : ℤ) := by omega
  obtain ⟨r, a, b⟩ := c
  simp only at h3 hA1 hkey ⊢
  subst h3
  rw [lf_eq K L r a b' hb' (Or.inr trivial)]
  have : ((K : ℤ) * ((b' : ℤ) + r - 1) - ((L : ℤ) + 1)) = (A1n K L r b' : ℤ) := by
    rw [hA1]; ring
  omega

lemma genCols_rt {K L u v : ℕ} (hL : 0 < L) {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) :
    0 ≤ Iof K 1 c * (L : ℤ) + Jof L 3 1 c * ((K : ℤ) + 1) := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  obtain ⟨g1, g2, g3⟩ := okCol_iff.1 hk
  have hmul : c.2.1 * L ≤ A2n K L c.1 b' :=
    (Nat.le_div_iff_mul_le hL).1 (le_trans ha (min_le_right _ _))
  have hA2 := A2n_cast (K := K) (L := L) (r := c.1) (b' := b') g2
  have hcast : ((c.2.1 * L : ℕ) : ℤ) = (c.2.1 : ℤ) * (L : ℤ) := by push_cast; ring
  have hkey : (c.2.1 : ℤ) * (L : ℤ) ≤ (A2n K L c.1 b' : ℤ) := by omega
  obtain ⟨r, a, b⟩ := c
  simp only at h3 hA2 hkey ⊢
  subst h3
  rw [rt_eq K L r a b' hb']
  omega

lemma genCols_a_lt {K L u v : ℕ} (hL : 0 < L) {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) :
    c.2.1 < K := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  obtain ⟨g1, g2, g3⟩ := okCol_iff.1 hk
  have hmul : c.2.1 * (L + 1) ≤ A1n K L c.1 b' - 1 :=
    (Nat.le_div_iff_mul_le (by omega)).1 (le_trans ha (min_le_left _ _))
  have hle : K * (b' + c.1) ≤ K * (L + 2) := Nat.mul_le_mul_left K (by omega)
  have hring : K * (L + 2) = K * (L + 1) + K := by ring
  have : c.2.1 * (L + 1) < K * (L + 1) := by rw [A1n] at hmul; omega
  exact Nat.lt_of_mul_lt_mul_right this

lemma genCols_b_lt {K L u v : ℕ} {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) : c.2.2 < L := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  omega

lemma genCols_r_le {K L u v : ℕ} {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) : c.1 ≤ 3 := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  omega

lemma genCols_parX {K L u v : ℕ} {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) :
    (c.2.1 + K * c.1) % 2 = u % 2 := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  omega

lemma genCols_parY {K L u v : ℕ} {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) :
    (c.2.2 + L * (3 - c.1)) % 2 = v % 2 := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  obtain ⟨-, -, g3⟩ := okCol_iff.1 hk
  rw [h3]; exact g3

lemma genCols_Jof {K L u v : ℕ} {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) :
    -2 * (L : ℤ) ≤ Jof L 3 1 c ∧ Jof L 3 1 c ≤ 2 * (L : ℤ) - 1 := by
  have hr := genCols_r_le hc
  have hb := genCols_b_lt hc
  simp only [Jof]
  obtain ⟨r, a, b⟩ := c
  simp only at hr hb ⊢
  interval_cases r <;> push_cast <;> omega

lemma genCols_Jdet {K L u v : ℕ} {c c' : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v)
    (hc' : c' ∈ genCols K L u v) (h : Jof L 3 1 c = Jof L 3 1 c') :
    c.1 = c'.1 ∧ c.2.2 = c'.2.2 := by
  have hr := genCols_r_le hc
  have hr' := genCols_r_le hc'
  have hb := genCols_b_lt hc
  have hb' := genCols_b_lt hc'
  simp only [Jof] at h
  obtain ⟨r, a, b⟩ := c
  obtain ⟨r', a', b'⟩ := c'
  simp only at h hr hr' hb hb' ⊢
  interval_cases r <;> interval_cases r' <;> push_cast at h <;> omega

section test

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem cubic_test {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {K L u v q pp : ℕ} {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K + 1) ∧ τ ∉ marksP (pg L) g (L + 1)) ∨
      (τ ∈ marksP (pg L) g (L + 1) ∧ τ ∉ marksP (pg K) f (K + 1)) → τ = tstar)
    (hL0 : 0 < L)
    (hρL : (K : ℤ) * f.natDegree ≤ g.natDegree * ((L : ℤ) + 1))
    (hρH : (g.natDegree : ℤ) * L < ((K : ℤ) + 1) * f.natDegree)
    (hq : 0 < q) (hpq : Nat.Coprime pp q) (hmn : g.natDegree * q = f.natDegree * pp)
    (hq2 : 2 * L ≤ q)
    (hcard : Erows K L u v 3 1 1 < ccount K L u v) : False := by
  classical
  refine generic_test (𝕜 := 𝕜) (Cols := genCols K L u v) (A := K) (B := L) (q := q) (pp := pp)
    hf hg (le_refl 1) (le_refl 1) (by norm_num) (by norm_num) hlone
    (fun c hc => genCols_r_le hc) (fun c hc => genCols_a_lt hL0 hc)
    (fun c hc => genCols_b_lt hc) (fun c hc => genCols_parX hc) (fun c hc => genCols_parY hc)
    hL0 hρL hρH (fun c hc => genCols_lf hL0 hc) (fun c hc => genCols_rt hL0 hc)
    hq hpq hmn ?_ (fun c hc c' hc' h => genCols_Jdet hc hc' h) ?_
  · intro c hc c' hc'
    obtain ⟨p1, p2⟩ := genCols_Jof (K := K) (u := u) hc
    obtain ⟨p3, p4⟩ := genCols_Jof (K := K) (u := u) hc'
    have hq2' : 2 * (L : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
    rw [abs_lt]
    omega
  · rw [card_genCols]
    exact hcard

end test

end JSP773.DSec1
end
end

/- DShiftData -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

def shJ (L w y r b : ℕ) : ℤ := ((w : ℤ) - r - y) * L - y - b

def shV (K L m n w x y r b : ℕ) : ℤ := m * (((r : ℤ) - x) * K - x) + n * shJ L w y r b

def shC (w x y : ℕ) : ℕ := 2 * w - x - y - 1

def shMod (q : ℕ) : ℕ := 2 * q

def shLay (L v w : ℕ) : Finset (ℕ × ℕ) :=
  ((range (w + 1)) ×ˢ range L).filter fun z => (z.2 + L * (w - z.1)) % 2 = v % 2

def shW (K L m n w x y : ℕ) (z : ℕ × ℕ) : ℤ :=
  shV K L m n w x y z.1 z.2 * ((w + 1) * L + 1) - (z.1 * L + z.2)

def shBin (L w y q : ℕ) (z : ℕ × ℕ) : ℤ := shJ L w y z.1 z.2 % (shMod q : ℤ)

def shIdx (K L m n w x y v q : ℕ) (z : ℕ × ℕ) : ℕ :=
  ((shLay L v w).filter fun z' =>
    shBin L w y q z' = shBin L w y q z ∧
      shW K L m n w x y z < shW K L m n w x y z').card

def shTz (K L m n w x y v q : ℕ) (z : ℕ × ℕ) : ℤ :=
  shV K L m n w x y z.1 z.2 - (shC w x y : ℤ) * (shIdx K L m n w x y v q z) * m

def shAmax (m : ℕ) (T : ℤ) : ℕ := ((T - 1) / m).toNat

def shRow (K L m n w x y u v q : ℕ) (z : ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if 0 < shTz K L m n w x y v q z then
    ((range (shAmax m (shTz K L m n w x y v q z) + 1)).filter
      fun a => a % 2 = (u + K * z.1) % 2).image fun a => (z.1, a, z.2)
  else ∅

def shCols (K L m n w x y u v q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (shLay L v w).biUnion fun z => shRow K L m n w x y u v q z

def scount (K L m n w x y u v q : ℕ) : ℕ :=
  ∑ z ∈ shLay L v w, if 0 < shTz K L m n w x y v q z then
    parCount (shAmax m (shTz K L m n w x y v q z)) ((u + K * z.1) % 2) else 0

lemma mem_shRow {K L m n w x y u v q : ℕ} {z : ℕ × ℕ} {c : ℕ × ℕ × ℕ} :
    c ∈ shRow K L m n w x y u v q z ↔ 0 < shTz K L m n w x y v q z ∧ c.1 = z.1 ∧ c.2.2 = z.2 ∧
      c.2.1 ≤ shAmax m (shTz K L m n w x y v q z) ∧ c.2.1 % 2 = (u + K * z.1) % 2 := by
  classical
  obtain ⟨r, a, b⟩ := c
  by_cases h : 0 < shTz K L m n w x y v q z
  · rw [shRow, if_pos h, mem_image]
    constructor
    · rintro ⟨a', hmem, heq⟩
      rw [mem_filter, mem_range] at hmem
      cases heq
      exact ⟨h, rfl, rfl, Nat.lt_succ_iff.mp hmem.1, hmem.2⟩
    · rintro ⟨-, h1, h3, ha, hp⟩
      simp only at h1 h3 ha hp
      subst h1; subst h3
      exact ⟨a, by rw [mem_filter, mem_range]; exact ⟨Nat.lt_succ_of_le ha, hp⟩, rfl⟩
  · rw [shRow, if_neg h]
    simp only [notMem_empty, false_iff, not_and]
    intro hc; exact absurd hc h

lemma card_shRow (K L m n w x y u v q : ℕ) (z : ℕ × ℕ) :
    (shRow K L m n w x y u v q z).card = if 0 < shTz K L m n w x y v q z then
      parCount (shAmax m (shTz K L m n w x y v q z)) ((u + K * z.1) % 2) else 0 := by
  classical
  by_cases h : 0 < shTz K L m n w x y v q z
  · rw [shRow, if_pos h, if_pos h, card_image_of_injective _ (by intro a₁ a₂ ha; simpa using ha),
      card_filter_parity _ _ (Nat.mod_lt _ (by norm_num))]
  · rw [shRow, if_neg h, if_neg h, card_empty]

lemma card_shCols (K L m n w x y u v q : ℕ) :
    (shCols K L m n w x y u v q).card = scount K L m n w x y u v q := by
  classical
  rw [shCols, scount, card_biUnion]
  · exact sum_congr rfl fun z _ => card_shRow K L m n w x y u v q z
  · intro z₁ h₁ z₂ h₂ hne
    refine disjoint_left.2 fun c hc₁ hc₂ => ?_
    rw [mem_shRow] at hc₁ hc₂
    exact hne (Prod.ext (hc₁.2.1 ▸ hc₂.2.1) (hc₁.2.2.1 ▸ hc₂.2.2.1))

lemma shAmax_spec {m : ℕ} (hm : 0 < m) {T : ℤ} (hT : 0 < T) : (m : ℤ) * (shAmax m T) < T := by
  have h1 : (0:ℤ) < m := by exact_mod_cast hm
  have h2 : (0:ℤ) ≤ T - 1 := by omega
  have h3 : ((shAmax m T : ℕ) : ℤ) = (T - 1) / m := by
    rw [shAmax]; exact Int.toNat_of_nonneg (Int.ediv_nonneg h2 h1.le)
  rw [h3]
  have h4 := Int.emod_def (T - 1) (m : ℤ)
  have h5 := Int.emod_nonneg (T - 1) (ne_of_gt h1)
  omega

lemma mem_shCols {K L m n w x y u v q : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) :
    (c.1, c.2.2) ∈ shLay L v w ∧ 0 < shTz K L m n w x y v q (c.1, c.2.2) ∧
      c.2.1 ≤ shAmax m (shTz K L m n w x y v q (c.1, c.2.2)) ∧
      c.2.1 % 2 = (u + K * c.1) % 2 := by
  classical
  rw [shCols, mem_biUnion] at hc
  obtain ⟨z, hz, hcz⟩ := hc
  rw [mem_shRow] at hcz
  obtain ⟨hT, h1, h2, ha, hp⟩ := hcz
  have hzz : z = (c.1, c.2.2) := Prod.ext h1.symm h2.symm
  subst hzz
  exact ⟨hz, hT, ha, hp⟩

lemma shCols_r_le {K L m n w x y u v q : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) : c.1 ≤ w := by
  have h := (mem_shCols hc).1
  rw [shLay, mem_filter, mem_product, mem_range] at h
  exact Nat.lt_succ_iff.mp h.1.1

lemma shCols_b_lt {K L m n w x y u v q : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) : c.2.2 < L := by
  have h := (mem_shCols hc).1
  rw [shLay, mem_filter, mem_product, mem_range] at h
  exact mem_range.mp h.1.2

lemma shCols_parX {K L m n w x y u v q : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) : (c.2.1 + K * c.1) % 2 = u % 2 := by
  have h := (mem_shCols hc).2.2.2
  omega

lemma shCols_parY {K L m n w x y u v q : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) : (c.2.2 + L * (w - c.1)) % 2 = v % 2 := by
  have h := (mem_shCols hc).1
  rw [shLay, mem_filter] at h
  exact h.2

lemma slackT_eq_shV (K L m n w x y : ℕ) (c : ℕ × ℕ × ℕ) :
    slackT K L m n w x y c = shV K L m n w x y c.1 c.2.2 - m * c.2.1 := by
  simp only [slackT, shV, shJ]; ring

lemma shCols_margin {K L m n w x y u v q : ℕ} (hm : 0 < m) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) :
    ((shC w x y : ℤ) * (shIdx K L m n w x y v q (c.1, c.2.2)) * m)
      < slackT K L m n w x y c := by
  obtain ⟨-, hT, ha, -⟩ := mem_shCols hc
  have h1 : (m : ℤ) * c.2.1 ≤ (m : ℤ) * (shAmax m (shTz K L m n w x y v q (c.1, c.2.2))) := by
    have : (c.2.1 : ℤ) ≤ (shAmax m (shTz K L m n w x y v q (c.1, c.2.2)) : ℕ) := by
      exact_mod_cast ha
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h2 := shAmax_spec (m := m) hm hT
  rw [slackT_eq_shV]
  have h3 : shTz K L m n w x y v q (c.1, c.2.2)
      = shV K L m n w x y c.1 c.2.2 - (shC w x y : ℤ) * (shIdx K L m n w x y v q (c.1, c.2.2)) * m :=
    rfl
  omega

lemma shCols_pos {K L m n w x y u v q : ℕ} (hm : 0 < m) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) : 0 < slackT K L m n w x y c := by
  have h := shCols_margin (u := u) (q := q) hm hc
  have : (0:ℤ) ≤ (shC w x y : ℤ) * (shIdx K L m n w x y v q (c.1, c.2.2)) * m := by positivity
  omega

lemma shLay_r_le {L v w : ℕ} {z : ℕ × ℕ} (hz : z ∈ shLay L v w) : z.1 ≤ w := by
  rw [shLay, mem_filter, mem_product, mem_range] at hz
  exact Nat.lt_succ_iff.mp hz.1.1

lemma shLay_b_lt {L v w : ℕ} {z : ℕ × ℕ} (hz : z ∈ shLay L v w) : z.2 < L := by
  rw [shLay, mem_filter, mem_product] at hz
  exact mem_range.mp hz.1.2

lemma shLay_key_lt {L v w : ℕ} {z : ℕ × ℕ} (hz : z ∈ shLay L v w) :
    z.1 * L + z.2 < (w + 1) * L + 1 := by
  have h1 : z.1 * L ≤ w * L := Nat.mul_le_mul_right L (shLay_r_le hz)
  have h2 := shLay_b_lt hz
  have h3 : (w + 1) * L = w * L + L := by ring
  omega

lemma shW_inj {K L m n w x y v : ℕ} {z z' : ℕ × ℕ} (hz : z ∈ shLay L v w)
    (hz' : z' ∈ shLay L v w) (h : shW K L m n w x y z = shW K L m n w x y z') : z = z' := by
  have hM : (0:ℤ) < ((w + 1) * L + 1 : ℕ) := by positivity
  have hk : ((z.1 * L + z.2 : ℕ) : ℤ) < ((w + 1) * L + 1 : ℕ) := by exact_mod_cast shLay_key_lt hz
  have hk' : ((z'.1 * L + z'.2 : ℕ) : ℤ) < ((w + 1) * L + 1 : ℕ) := by
    exact_mod_cast shLay_key_lt hz'
  have hk0 : (0:ℤ) ≤ ((z.1 * L + z.2 : ℕ) : ℤ) := by positivity
  have hk0' : (0:ℤ) ≤ ((z'.1 * L + z'.2 : ℕ) : ℤ) := by positivity
  simp only [shW] at h
  push_cast at h hk hk' hk0 hk0'
  have hV : shV K L m n w x y z.1 z.2 = shV K L m n w x y z'.1 z'.2 := by
    rcases lt_trichotomy (shV K L m n w x y z.1 z.2) (shV K L m n w x y z'.1 z'.2) with h1 | h1 | h1
    · exfalso
      have h2 : shV K L m n w x y z.1 z.2 + 1 ≤ shV K L m n w x y z'.1 z'.2 := h1
      nlinarith [mul_le_mul_of_nonneg_right h2 hM.le]
    · exact h1
    · exfalso
      have h2 : shV K L m n w x y z'.1 z'.2 + 1 ≤ shV K L m n w x y z.1 z.2 := h1
      nlinarith [mul_le_mul_of_nonneg_right h2 hM.le]
  rw [hV] at h
  have hkey : (z.1 : ℤ) * L + z.2 = (z'.1 : ℤ) * L + z'.2 := by linarith
  have hb := shLay_b_lt hz
  have hb' := shLay_b_lt hz'
  have hkeyN : z.1 * L + z.2 = z'.1 * L + z'.2 := by exact_mod_cast hkey
  have hr : z.1 = z'.1 := by
    rcases Nat.lt_trichotomy z.1 z'.1 with h1 | h1 | h1
    · exfalso
      have : (z.1 + 1) * L ≤ z'.1 * L := Nat.mul_le_mul_right L h1
      have h3 : (z.1 + 1) * L = z.1 * L + L := by ring
      omega
    · exact h1
    · exfalso
      have : (z'.1 + 1) * L ≤ z.1 * L := Nat.mul_le_mul_right L h1
      have h3 : (z'.1 + 1) * L = z'.1 * L + L := by ring
      omega
  refine Prod.ext hr ?_
  rw [hr] at hkeyN
  omega

lemma shIdx_lt {K L m n w x y v q : ℕ} {z z' : ℕ × ℕ} (hz : z ∈ shLay L v w)
    (hz' : z' ∈ shLay L v w) (hbin : shBin L w y q z' = shBin L w y q z)
    (hW : shW K L m n w x y z < shW K L m n w x y z') :
    shIdx K L m n w x y v q z' < shIdx K L m n w x y v q z := by
  classical
  refine card_lt_card ⟨fun z'' hz'' => ?_, fun hsub => ?_⟩
  · rw [mem_filter] at hz'' ⊢
    exact ⟨hz''.1, by rw [hz''.2.1, hbin], lt_trans hW hz''.2.2⟩
  · have hmem : z' ∈ (shLay L v w).filter fun z'' =>
        shBin L w y q z'' = shBin L w y q z ∧ shW K L m n w x y z < shW K L m n w x y z'' := by
      rw [mem_filter]; exact ⟨hz', hbin, hW⟩
    have := hsub hmem
    rw [mem_filter] at this
    exact absurd this.2.2 (lt_irrefl _)

lemma shIdx_inj {K L m n w x y v q : ℕ} {z z' : ℕ × ℕ} (hz : z ∈ shLay L v w)
    (hz' : z' ∈ shLay L v w) (hbin : shBin L w y q z' = shBin L w y q z)
    (h : shIdx K L m n w x y v q z = shIdx K L m n w x y v q z') : z = z' := by
  rcases lt_trichotomy (shW K L m n w x y z) (shW K L m n w x y z') with h1 | h1 | h1
  · exact absurd (shIdx_lt (y := y) (q := q) hz hz' hbin h1) (by omega)
  · exact shW_inj hz hz' h1
  · exact absurd (shIdx_lt (y := y) (q := q) hz' hz hbin.symm h1) (by omega)

lemma col_eq_of_slackT_eq {K L m n w x y : ℕ} (hm : 0 < m) {c c' : ℕ × ℕ × ℕ}
    (hr : c.1 = c'.1) (hb : c.2.2 = c'.2.2)
    (h : slackT K L m n w x y c = slackT K L m n w x y c') : c = c' := by
  rw [slackT_eq_shV, slackT_eq_shV, hr, hb] at h
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have ha : (c.2.1 : ℤ) = c'.2.1 := by
    have : (m : ℤ) * c.2.1 = (m : ℤ) * c'.2.1 := by linarith
    exact mul_left_cancel₀ (ne_of_gt hm') this
  have haN : c.2.1 = c'.2.1 := by exact_mod_cast ha
  obtain ⟨r, a, b⟩ := c
  obtain ⟨r', a', b'⟩ := c'
  simp only at hr hb haN
  rw [hr, hb, haN]

lemma shJ_expand (L w y r b : ℕ) :
    shJ L w y r b = (w : ℤ) * L - (r : ℤ) * L - (y : ℤ) * L - y - b := by
  simp only [shJ]; ring

lemma parY_int {K L m n w x y u v q : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) :
    ((c.2.2 : ℤ) + ((w : ℤ) * L - (c.1 : ℤ) * L)) % 2 = (v : ℤ) % 2 := by
  have h0 := shCols_parY hc
  have hr := shCols_r_le hc
  have h : (((c.2.2 + L * (w - c.1) : ℕ)) : ℤ) % 2 = ((v : ℕ) : ℤ) % 2 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) h0
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr] at h
  have he : ((c.2.2 : ℤ) + ((w : ℤ) * L - (c.1 : ℤ) * L))
      = ((c.2.2 : ℤ) + (L : ℤ) * ((w : ℤ) - c.1)) := by ring
  rw [he]; exact h

theorem shBin_eq_of_slackT_eq {K L m n w x y u v q p : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hmn : n * q = m * p) {c c' : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) (hc' : c' ∈ shCols K L m n w x y u v q)
    (h : slackT K L m n w x y c = slackT K L m n w x y c') :
    shBin L w y q (c.1, c.2.2) = shBin L w y q (c'.1, c'.2.2) := by
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  set d : ℤ := shJ L w y c.1 c.2.2 - shJ L w y c'.1 c'.2.2 with hd
  set e : ℤ := ((c'.1 : ℤ) - c.1) * K + c.2.1 - c'.2.1 with he
  have key : (n : ℤ) * d = (m : ℤ) * e := by
    rw [slackT_eq_shV, slackT_eq_shV] at h
    simp only [shV] at h
    rw [hd, he]
    linear_combination h
  have hmnZ : (n : ℤ) * q = (m : ℤ) * p := by exact_mod_cast hmn
  have h2 : (m : ℤ) * ((p : ℤ) * d) = (m : ℤ) * (e * q) := by
    calc (m : ℤ) * ((p : ℤ) * d) = ((m : ℤ) * p) * d := by ring
      _ = ((n : ℤ) * q) * d := by rw [hmnZ]
      _ = ((n : ℤ) * d) * q := by ring
      _ = ((m : ℤ) * e) * q := by rw [key]
      _ = (m : ℤ) * (e * q) := by ring
  have h3 : (p : ℤ) * d = e * q := mul_left_cancel₀ (ne_of_gt hm') h2
  have hcop : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hpq.symm
  have h4 : (q : ℤ) ∣ d := hcop.dvd_of_dvd_mul_right ⟨e, by linear_combination h3⟩
  have hd2 : (2 : ℤ) ∣ d := by
    have hp1 := parY_int hc
    have hp2 := parY_int hc'
    rw [hd, shJ_expand, shJ_expand]
    omega

  have he2 : (2 : ℤ) ∣ e := by
    have h1 : (c.2.1 + K * c.1) % 2 = (c'.2.1 + K * c'.1) % 2 := by
      rw [shCols_parX hc, shCols_parX hc']
    have h2 : Int.ModEq 2 ((c.2.1 : ℤ) + (K : ℤ) * c.1) ((c'.2.1 : ℤ) + (K : ℤ) * c'.1) := by
      have := congrArg (Nat.cast : ℕ → ℤ) h1
      simpa only [Int.ModEq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_mod]
        using this
    obtain ⟨t, ht⟩ := Int.ModEq.dvd h2
    exact ⟨t - ((c'.2.1 : ℤ) - c.2.1), by rw [he]; linarith⟩
  obtain ⟨d', hd'⟩ := hd2
  obtain ⟨e', he'⟩ := he2
  have h5 : (p : ℤ) * d' = e' * q := by
    have : (2 : ℤ) * ((p : ℤ) * d') = 2 * (e' * q) := by
      rw [hd', he'] at h3; linarith
    linarith
  have h6 : (q : ℤ) ∣ d' := hcop.dvd_of_dvd_mul_right ⟨e', by linear_combination h5⟩
  obtain ⟨t, ht⟩ := h6
  have hdvd : ((shMod q : ℕ) : ℤ) ∣ d := by
    refine ⟨t, ?_⟩
    rw [shMod, hd', ht]
    push_cast
    ring
  have hneg : shJ L w y c'.1 c'.2.2 - shJ L w y c.1 c.2.2 = -d := by rw [hd]; ring
  have hmod : Int.ModEq ((shMod q : ℕ) : ℤ) (shJ L w y c.1 c.2.2) (shJ L w y c'.1 c'.2.2) :=
    Int.modEq_iff_dvd.mpr (by rw [hneg]; exact dvd_neg.mpr hdvd)
  simp only [Int.ModEq] at hmod
  simpa only [shBin] using hmod

theorem shifted_margin {K L m n w x y u v q p : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hmn : n * q = m * p) {G : Finset (ℕ × ℕ × ℕ)}
    (hG : G ⊆ shCols K L m n w x y u v q)
    (htie : ∀ c ∈ G, ∀ c' ∈ G, slackT K L m n w x y c = slackT K L m n w x y c')
    {c₀ : ℕ × ℕ × ℕ} (hc₀ : c₀ ∈ G) :
    (shC w x y : ℤ) * ((G.card : ℤ) - 1) * m < slackT K L m n w x y c₀ := by
  classical
  have hGne : 0 < G.card := card_pos.mpr ⟨c₀, hc₀⟩
  set f : ℕ × ℕ × ℕ → ℕ := fun c => shIdx K L m n w x y v q (c.1, c.2.2) with hf
  have hinj : Set.InjOn f G := by
    intro c hc c' hc' hfe
    have hcS := hG hc
    have hc'S := hG hc'
    have hsl := htie c hc c' hc'
    have hbin := shBin_eq_of_slackT_eq (p := p) hm hq hpq hmn hcS hc'S hsl
    have hz : ((c.1, c.2.2) : ℕ × ℕ) = (c'.1, c'.2.2) :=
      shIdx_inj (mem_shCols hcS).1 (mem_shCols hc'S).1 hbin.symm hfe
    have hz1 : c.1 = c'.1 := by simpa using congrArg Prod.fst hz
    have hz2 : c.2.2 = c'.2.2 := by simpa using congrArg Prod.snd hz
    exact col_eq_of_slackT_eq hm hz1 hz2 hsl
  have hcard : (G.image f).card = G.card := card_image_of_injOn hinj
  have hex : ∃ c ∈ G, G.card - 1 ≤ f c := by
    by_contra hcon
    push_neg at hcon
    have hsub : G.image f ⊆ range (G.card - 1) := by
      intro t ht
      rw [mem_image] at ht
      obtain ⟨c, hc, rfl⟩ := ht
      exact mem_range.mpr (hcon c hc)
    have hle := card_le_card hsub
    rw [hcard, card_range] at hle
    omega
  obtain ⟨c₁, hc₁, hge⟩ := hex
  have hmar := shCols_margin (u := u) hm (hG hc₁)
  have hsl := htie c₁ hc₁ c₀ hc₀
  have hge' : ((G.card : ℤ) - 1) ≤ (f c₁ : ℤ) := by
    have h1 : (G.card - 1 : ℕ) ≤ f c₁ := hge
    omega
  have h0 : (0:ℤ) ≤ (shC w x y : ℤ) := by positivity
  have h1 : (0:ℤ) ≤ (m : ℤ) := by positivity
  have hmono : (shC w x y : ℤ) * ((G.card : ℤ) - 1) * m
      ≤ (shC w x y : ℤ) * (f c₁ : ℤ) * m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge' h0) h1
  rw [← hsl]
  exact lt_of_le_of_lt hmono hmar

lemma slackT_key {K L m n w x y : ℕ} {c c' : ℕ × ℕ × ℕ}
    (h : slackT K L m n w x y c = slackT K L m n w x y c') :
    (n : ℤ) * (shJ L w y c.1 c.2.2 - shJ L w y c'.1 c'.2.2)
      = (m : ℤ) * (((c'.1 : ℤ) - c.1) * K + c.2.1 - c'.2.1) := by
  rw [slackT_eq_shV, slackT_eq_shV] at h
  simp only [shV] at h
  linear_combination h

theorem shifted_alpha_inj {K L m n w x y u v q p : ℕ} (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (hp : 0 < p) (hpq : Nat.Coprime p q) (hmn : n * q = m * p) {c c' : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) (hc' : c' ∈ shCols K L m n w x y u v q)
    (hak : c.2.1 < (K + 1) * p) (hak' : c'.2.1 < (K + 1) * p)
    (hsl : slackT K L m n w x y c = slackT K L m n w x y c')
    (halpha : (c.2.1 : ℤ) - ((K : ℤ) + 1) * c.1 = (c'.2.1 : ℤ) - ((K : ℤ) + 1) * c'.1) :
    c = c' := by
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  have hp' : (0:ℤ) < p := by exact_mod_cast hp
  have hK1 : (0:ℤ) < (K : ℤ) + 1 := by positivity
  have hmnZ : (n : ℤ) * q = (m : ℤ) * p := by exact_mod_cast hmn
  have hakZ : (c.2.1 : ℤ) < ((K : ℤ) + 1) * p := by exact_mod_cast hak
  have hakZ' : (c'.2.1 : ℤ) < ((K : ℤ) + 1) * p := by exact_mod_cast hak'
  have key := slackT_key hsl
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = shJ L w y c.1 c.2.2 - shJ L w y c'.1 c'.2.2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, δ = (c.1 : ℤ) - c'.1 := ⟨_, rfl⟩
  rw [← hd] at key

  have hkey2 : (n : ℤ) * d = (m : ℤ) * δ := by
    rw [key, hδ]; linear_combination (m : ℤ) * halpha
  have h2 : (m : ℤ) * ((p : ℤ) * d) = (m : ℤ) * (δ * q) := by
    calc (m : ℤ) * ((p : ℤ) * d) = ((m : ℤ) * p) * d := by ring
      _ = ((n : ℤ) * q) * d := by rw [hmnZ]
      _ = ((n : ℤ) * d) * q := by ring
      _ = ((m : ℤ) * δ) * q := by rw [hkey2]
      _ = (m : ℤ) * (δ * q) := by ring
  have h3 : (p : ℤ) * d = δ * q := mul_left_cancel₀ (ne_of_gt hm') h2
  have hcop : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hpq
  have hdvd : (p : ℤ) ∣ δ := hcop.dvd_of_dvd_mul_right ⟨d, by linear_combination -h3⟩
  have hbound : ((K : ℤ) + 1) * δ = (c.2.1 : ℤ) - c'.2.1 := by
    rw [hδ]; linear_combination -halpha
  have ha0 : (0:ℤ) ≤ (c.2.1 : ℤ) := Int.natCast_nonneg _
  have ha0' : (0:ℤ) ≤ (c'.2.1 : ℤ) := Int.natCast_nonneg _
  have h5 : ((K : ℤ) + 1) * δ < ((K : ℤ) + 1) * p := by linarith
  have h6 : ((K : ℤ) + 1) * (-δ) < ((K : ℤ) + 1) * p := by linarith
  have hδlt : δ < (p : ℤ) := lt_of_mul_lt_mul_left h5 hK1.le
  have hδgt : -(p : ℤ) < δ := by
    have := lt_of_mul_lt_mul_left h6 hK1.le
    linarith
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : t = 0 := by
    rcases lt_trichotomy t 0 with h1 | h1 | h1
    · exfalso
      have h7 : t ≤ -1 := by omega
      have h8 : (p : ℤ) * t ≤ (p : ℤ) * (-1) := mul_le_mul_of_nonneg_left h7 hp'.le
      rw [← ht] at h8
      linarith
    · exact h1
    · exfalso
      have h7 : (1:ℤ) ≤ t := by omega
      have h8 : (p : ℤ) * 1 ≤ (p : ℤ) * t := mul_le_mul_of_nonneg_left h7 hp'.le
      rw [← ht] at h8
      linarith
  have hδ0 : δ = 0 := by rw [ht, ht0, mul_zero]
  have hr : c.1 = c'.1 := by
    have : (c.1 : ℤ) = c'.1 := by rw [hδ] at hδ0; linarith
    exact_mod_cast this
  have ha : c.2.1 = c'.2.1 := by
    have : (c.2.1 : ℤ) = c'.2.1 := by rw [hδ0, mul_zero] at hbound; linarith
    exact_mod_cast this

  have hb : c.2.2 = c'.2.2 := by
    have hJ : (n : ℤ) * d = 0 := by rw [hkey2, hδ, hr]; ring
    have hd0 : d = 0 := by
      rcases mul_eq_zero.mp hJ with h1 | h1
      · exact absurd h1 (ne_of_gt hn')
      · exact h1
    rw [hd, shJ_expand, shJ_expand, hr] at hd0
    have : (c.2.2 : ℤ) = c'.2.2 := by linarith
    exact_mod_cast this
  obtain ⟨r, a, b⟩ := c
  obtain ⟨r', a', b'⟩ := c'
  simp only at hr ha hb
  rw [hr, ha, hb]

end JSP773.DSec1
end
end

/- DShiftFast -/
section
namespace JSP773.DSec1

open Finset

def modCountN (N c d : ℕ) : ℕ := if N ≤ c then 0 else (N - 1 - c) / d + 1

lemma filter_mod_eq_image (N c d : ℕ) (hd : 0 < d) (hc : c < d) :
    ((range N).filter fun a => a % d = c)
      = (range (modCountN N c d)).image (fun t => c + d * t) := by
  classical
  ext a
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨haN, hac⟩
    have hca : c ≤ a := hac ▸ Nat.mod_le a d
    have hdvd : d ∣ a - c := by
      have hmod : Nat.ModEq d c a := by
        show c % d = a % d
        rw [hac, Nat.mod_eq_of_lt hc]
      exact (Nat.modEq_iff_dvd' hca).mp hmod
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨t, ?_, by omega⟩
    have h1 : d * t ≤ N - 1 - c := by omega
    have h1' : t * d ≤ N - 1 - c := by rw [Nat.mul_comm]; exact h1
    unfold modCountN
    have h2 : t ≤ (N - 1 - c) / d := (Nat.le_div_iff_mul_le hd).mpr h1'
    split_ifs with h
    · omega
    · omega
  · rintro ⟨t, ht, rfl⟩
    unfold modCountN at ht
    split_ifs at ht with h
    · omega
    · have h1 : t ≤ (N - 1 - c) / d := by omega
      have h2' : t * d ≤ N - 1 - c := (Nat.le_div_iff_mul_le hd).mp h1
      have h2 : d * t ≤ N - 1 - c := by rw [Nat.mul_comm] at h2'; exact h2'
      refine ⟨by omega, ?_⟩
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hc

lemma card_filter_mod (N c d : ℕ) (hd : 0 < d) (hc : c < d) :
    ((range N).filter fun a => a % d = c).card = modCountN N c d := by
  classical
  rw [filter_mod_eq_image N c d hd hc,     card_image_of_injective _ (fun s t h => Nat.eq_of_mul_eq_mul_left hd (by omega)),
    card_range]

def shJ0 (L w y s : ℕ) : ℤ := shJ L w y s 0

def shV0 (K L m n w x y s : ℕ) : ℤ := shV K L m n w x y s 0

def shKey (L w : ℕ) : ℤ := ((w : ℤ) + 1) * L + 1

lemma shJ_eq_sub (L w y s b : ℕ) : shJ L w y s b = shJ0 L w y s - b := by
  simp only [shJ, shJ0]; push_cast; ring

lemma shV_eq_sub (K L m n w x y s b : ℕ) :
    shV K L m n w x y s b = shV0 K L m n w x y s - n * b := by
  simp only [shV, shV0, shJ_eq_sub]; ring

lemma shW_eq (K L m n w x y s b : ℕ) :
    shW K L m n w x y (s, b)
      = shV0 K L m n w x y s * shKey L w - s * L - b * ((n : ℤ) * shKey L w + 1) := by
  simp only [shW, shV_eq_sub, shKey]; push_cast; ring

lemma shKey_pos (L w : ℕ) : 0 < shKey L w := by
  simp only [shKey]; positivity

def shB0 (L w y q : ℕ) (s : ℕ) (z : ℕ × ℕ) : ℕ :=
  ((shJ0 L w y s - shBin L w y q z) % ((2 * q : ℕ) : ℤ)).toNat

def shBcap (K L m n w x y : ℕ) (s : ℕ) (z : ℕ × ℕ) : ℕ :=
  ((shV0 K L m n w x y s * shKey L w - s * L - shW K L m n w x y z - 1)
      / ((n : ℤ) * shKey L w + 1) + 1).toNat

def shIdxF (K L m n w x y v q : ℕ) (z : ℕ × ℕ) : ℕ :=
  ∑ s ∈ range (w + 1),
    modCountN (min (shBcap K L m n w x y s z) L) (shB0 L w y q s z) (2 * q)

lemma order_iff {K L m n w x y s b : ℕ} {z : ℕ × ℕ} (hn : 0 < n) :
    shW K L m n w x y z < shW K L m n w x y (s, b) ↔ b < shBcap K L m n w x y s z := by
  have hk := shKey_pos L w
  have hd : (0 : ℤ) < (n : ℤ) * shKey L w + 1 := by
    have : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    nlinarith
  rw [shW_eq K L m n w x y s b]
  rw [shBcap, Int.lt_toNat]
  constructor
  · intro h
    have h0 := Int.add_one_le_of_lt h
    have h1 : (b : ℤ) * ((n : ℤ) * shKey L w + 1)
        ≤ shV0 K L m n w x y s * shKey L w - s * L - shW K L m n w x y z - 1 := by linarith
    have := (Int.le_ediv_iff_mul_le hd).mpr h1
    linarith
  · intro h
    have h1 : (b : ℤ)
        ≤ (shV0 K L m n w x y s * shKey L w - s * L - shW K L m n w x y z - 1)
            / ((n : ℤ) * shKey L w + 1) := by linarith
    have := (Int.le_ediv_iff_mul_le hd).mp h1
    linarith

lemma emod_sub_iff (M a b c : ℤ) : (a - b) % M = c % M ↔ b % M = (a - c) % M := by
  constructor <;> intro h
  · have h1 : M ∣ c - (a - b) := Int.modEq_iff_dvd.mp h
    refine Int.modEq_iff_dvd.mpr ?_
    have : (a - c) - b = -(c - (a - b)) := by ring
    rw [this]
    exact dvd_neg.mpr h1
  · have h1 : M ∣ (a - c) - b := Int.modEq_iff_dvd.mp h
    refine Int.modEq_iff_dvd.mpr ?_
    have : c - (a - b) = -((a - c) - b) := by ring
    rw [this]
    exact dvd_neg.mpr h1

lemma shB0_lt {L w y q : ℕ} (hq : 0 < q) (s : ℕ) (z : ℕ × ℕ) : shB0 L w y q s z < 2 * q := by
  have hM : (0 : ℤ) < ((2 * q : ℕ) : ℤ) := by positivity
  have := Int.emod_lt_of_pos (shJ0 L w y s - shBin L w y q z) hM
  rw [shB0]
  omega

lemma shBin_row (L w y q s b : ℕ) :
    shBin L w y q (s, b) = (shJ0 L w y s - (b : ℤ)) % ((2 * q : ℕ) : ℤ) := by
  simp only [shBin, shMod, shJ_eq_sub]

lemma bin_iff {L w y q s b : ℕ} {z : ℕ × ℕ} (hq : 0 < q) :
    shBin L w y q (s, b) = shBin L w y q z ↔ b % (2 * q) = shB0 L w y q s z := by
  have hMpos : (0 : ℤ) < ((2 * q : ℕ) : ℤ) := by
    have : 0 < 2 * q := by omega
    exact_mod_cast this
  have hbin : shBin L w y q z % ((2 * q : ℕ) : ℤ) = shBin L w y q z := by
    simp only [shBin, shMod]
    exact Int.emod_emod_of_dvd _ dvd_rfl
  have hB0 : ((shB0 L w y q s z : ℕ) : ℤ)
      = (shJ0 L w y s - shBin L w y q z) % ((2 * q : ℕ) : ℤ) := by
    rw [shB0, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hMpos))]
  rw [shBin_row]
  constructor
  · intro h
    have h1 : (shJ0 L w y s - (b : ℤ)) % ((2 * q : ℕ) : ℤ)
        = shBin L w y q z % ((2 * q : ℕ) : ℤ) := by rw [hbin, h]
    have h2 := (emod_sub_iff _ _ _ _).mp h1
    have h3 : ((b % (2 * q) : ℕ) : ℤ) = ((shB0 L w y q s z : ℕ) : ℤ) := by
      rw [Int.natCast_mod, h2, hB0]
    exact_mod_cast h3
  · intro h
    have h3 : (b : ℤ) % ((2 * q : ℕ) : ℤ)
        = (shJ0 L w y s - shBin L w y q z) % ((2 * q : ℕ) : ℤ) := by
      have hc : ((b % (2 * q) : ℕ) : ℤ) = ((shB0 L w y q s z : ℕ) : ℤ) := by exact_mod_cast h
      rw [Int.natCast_mod] at hc
      rw [hc, hB0]
    have h1 := (emod_sub_iff ((2 * q : ℕ) : ℤ) (shJ0 L w y s) (b : ℤ)
      (shBin L w y q z)).mpr h3
    rw [h1, hbin]

lemma parity_of_bin {L v w y q s b : ℕ} {z : ℕ × ℕ} (hq : 0 < q) (hz : z ∈ shLay L v w)
    (hs : s ≤ w) (h : shBin L w y q (s, b) = shBin L w y q z) :
    (b + L * (w - s)) % 2 = v % 2 := by
  have hzr : z.1 ≤ w := shLay_r_le hz
  have hzp : (z.2 + L * (w - z.1)) % 2 = v % 2 := by
    have h' := hz
    rw [shLay, mem_filter] at h'
    exact h'.2
  have hdvd : (2 : ℤ) ∣ ((2 * q : ℕ) : ℤ) := ⟨(q : ℤ), by push_cast; ring⟩
  have h1 : shJ L w y s b % ((2 * q : ℕ) : ℤ) = shJ L w y z.1 z.2 % ((2 * q : ℕ) : ℤ) := by
    simpa only [shBin, shMod] using h
  have h2 : shJ L w y s b % 2 = shJ L w y z.1 z.2 % 2 := by
    calc shJ L w y s b % 2 = shJ L w y s b % ((2 * q : ℕ) : ℤ) % 2 :=
          (Int.emod_emod_of_dvd _ hdvd).symm
      _ = shJ L w y z.1 z.2 % ((2 * q : ℕ) : ℤ) % 2 := by rw [h1]
      _ = shJ L w y z.1 z.2 % 2 := Int.emod_emod_of_dvd _ hdvd
  rw [shJ_expand, shJ_expand] at h2
  have hc1 : ((L * (w - s) : ℕ) : ℤ) = (w : ℤ) * (L : ℤ) - (s : ℤ) * (L : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hs]; ring
  have hc2 : ((L * (w - z.1) : ℕ) : ℤ) = (w : ℤ) * (L : ℤ) - (z.1 : ℤ) * (L : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hzr]; ring
  omega

lemma card_filter_product {α β : Type*} (A : Finset α) (B : Finset β)
    (Q : α × β → Prop) [DecidablePred Q] :
    ((A ×ˢ B).filter Q).card = ∑ a ∈ A, (B.filter fun b => Q (a, b)).card := by
  classical
  rw [card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => (card_filter _ _).symm

theorem shIdx_eq_shIdxF {K L m n w x y v q : ℕ} {z : ℕ × ℕ} (hn : 0 < n) (hq : 0 < q)
    (hz : z ∈ shLay L v w) :
    shIdx K L m n w x y v q z = shIdxF K L m n w x y v q z := by
  classical
  rw [shIdx, shLay, Finset.filter_filter, card_filter_product, shIdxF]
  refine Finset.sum_congr rfl ?_
  intro s hs
  rw [mem_range] at hs
  have hsw : s ≤ w := by omega
  have hset : ((range L).filter fun b => (((s, b) : ℕ × ℕ).2 + L * (w - ((s, b) : ℕ × ℕ).1)) % 2
        = v % 2 ∧ (shBin L w y q (s, b) = shBin L w y q z ∧
          shW K L m n w x y z < shW K L m n w x y (s, b)))
      = (range (min (shBcap K L m n w x y s z) L)).filter
          (fun b => b % (2 * q) = shB0 L w y q s z) := by
    ext b
    simp only [mem_filter, mem_range, lt_min_iff]
    constructor
    · rintro ⟨hbL, -, hbin, hord⟩
      exact ⟨⟨(order_iff hn).mp hord, hbL⟩, (bin_iff hq).mp hbin⟩
    · rintro ⟨⟨hcap, hbL⟩, hmod⟩
      have hbin := (bin_iff (L := L) (w := w) (y := y) (q := q) (s := s) (b := b) (z := z) hq).mpr
        hmod
      exact ⟨hbL, parity_of_bin (v := v) hq hz hsw hbin, hbin, (order_iff hn).mpr hcap⟩
  rw [hset, card_filter_mod _ _ _ (by omega) (shB0_lt hq s z)]

def shTzF (K L m n w x y v q : ℕ) (z : ℕ × ℕ) : ℤ :=
  shV K L m n w x y z.1 z.2 - (shC w x y : ℤ) * (shIdxF K L m n w x y v q z) * m

def scountF (K L m n w x y u v q : ℕ) : ℕ :=
  ∑ z ∈ shLay L v w,
    if 0 < shTzF K L m n w x y v q z then
      parCount (shAmax m (shTzF K L m n w x y v q z)) ((u + K * z.1) % 2) else 0

lemma shTz_eq_shTzF {K L m n w x y v q : ℕ} {z : ℕ × ℕ} (hn : 0 < n) (hq : 0 < q)
    (hz : z ∈ shLay L v w) :
    shTz K L m n w x y v q z = shTzF K L m n w x y v q z := by
  simp only [shTz, shTzF, shIdx_eq_shIdxF hn hq hz]

lemma scount_eq_scountF {K L m n w x y u v q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    scount K L m n w x y u v q = scountF K L m n w x y u v q := by
  classical
  rw [scount, scountF]
  refine Finset.sum_congr rfl ?_
  intro z hz
  rw [shTz_eq_shTzF hn hq hz]

theorem card_shCols_fast (K L m n w x y u v q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    (shCols K L m n w x y u v q).card = scountF K L m n w x y u v q := by
  rw [card_shCols, scount_eq_scountF hn hq]

end JSP773.DSec1
end
