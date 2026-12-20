import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- AxWeight.lean
section
namespace TarskiAx
noncomputable section

variable {C K Γ τ : Type} [Field K] [Field C] [CharZero C] [Algebra C K]
  [LinearOrderedCommGroupWithZero Γ] [Fintype τ] {v : Valuation K Γ}

structure Scale (C : Type) [Field C] [Algebra C K] (v : Valuation K Γ) : Prop where
  unit : ∀ a : C, a ≠ 0 → v (algebraMap C K a) = 1
  residue : ∀ z : K, v z ≤ 1 → ∃ a : C, v (z - algebraMap C K a) < 1
  small : ∀ γ δ : Γ, γ < 1 → 0 < δ → ∃ n : ℕ, γ ^ n < δ

omit [CharZero C] in
theorem scale_of_surj (hsurj : Function.Surjective v)
    (hunit : ∀ a : C, a ≠ 0 → v (algebraMap C K a) = 1)
    (hres : ∀ z : K, v z ≤ 1 → ∃ a : C, v (z - algebraMap C K a) < 1)
    (harch : ∀ z w : K, 1 < v z → ∃ n : ℕ, v w < v z ^ n) : Scale C v := by
  refine ⟨hunit,hres,?_⟩
  intro γ δ hγ hδ
  by_cases h : γ = 0
  · exact ⟨1, by simpa [h]⟩
  obtain ⟨z, hz⟩ := hsurj γ⁻¹
  obtain ⟨w, hw⟩ := hsurj δ⁻¹
  obtain ⟨n,hn⟩ := harch z w (by rw [hz]; exact one_lt_inv₀ (pos_of_ne_zero h) |>.mpr hγ)
  rw [hw, hz, inv_pow] at hn
  exact ⟨n, (inv_lt_inv₀ hδ (pow_pos (pos_of_ne_zero h) _)).mp hn⟩

structure Weight (v : Valuation K Γ) where
  w : K → K
  mul : ∀ {a b}, a ≠ 0 → b ≠ 0 → w (a*b) = w a + w b
  same : ∀ {a b}, v a = v b → w a = w b
  unit : ∀ {a}, w a ≠ 0 → v (w a) = 1

variable (H : Scale C v)
include H

private theorem extendWeight (t : τ → K) (ht : ∀ j, t j ≠ 0)
    (hind : ∀ m : τ → ℤ, (∏ j, v (t j) ^ m j) = 1 → m = 0)
    (b : τ → C) : ∃ χ : Weight v, ∀ j, χ.w (t j) = algebraMap C K (b j) := by
  classical
  let a (x : K) := Additive.ofMul (if h : v x ≠ 0 then Units.mk0 (v x) h else 1)
  have av (x : K) (hx : x ≠ 0) : ↑((a x).toMul) = v x := by
    simp [a, hx]
  have hl : LinearIndependent ℤ (a ∘ t) := by
    apply Fintype.linearIndependent_iff.mpr
    intro m hm i
    have h : (∏ j, (a (t j)).toMul ^ m j) = 1 := by
      apply Additive.ofMul.injective
      simpa only [ofMul_prod, ofMul_zpow, Function.comp_apply,
        ofMul_toMul, ofMul_one] using hm
    have h' := congrArg (Units.coeHom Γ) h
    simp only [map_prod, Units.coeHom_apply, Units.val_zpow_eq_zpow_val, av _ (ht _),
      Units.val_one] at h'
    exact congrFun (hind _ h') i
  let B := Module.Basis.span hl
  let : Module.Injective ℤ C := (Module.Baer.of_divisible C).injective
  obtain ⟨f,hf⟩ := Module.Injective.out
    (Submodule.subtype _) (Submodule.injective_subtype _) (B.constr ℤ b)
  refine ⟨⟨fun x => algebraMap C K (f (a x)), ?_, ?_, ?_⟩, ?_⟩
  · intro x y hx hy
    have ha : a (x*y) = a x + a y := by
      apply Additive.toMul.injective
      apply Units.ext
      simp only [toMul_add, Units.val_mul, av _ hx, av _ hy, av _ (mul_ne_zero hx hy),
        map_mul]
    rw [ha, map_add, map_add]
  · intro x y h
    simp only [a, h]
  · intro x hx
    exact H.unit _ (fun h => hx (by rw [h,map_zero]))
  · intro j
    have h := hf (B j)
    rw [Module.Basis.constr_basis] at h
    simp only [B, Submodule.subtype_apply, Module.Basis.coe_span_apply, Function.comp_apply] at h
    exact congrArg _ h

theorem coordinate_weight (t : τ → K) (ht : ∀ j, t j ≠ 0)
    (hind : ∀ m : τ → ℤ, (∏ j, v (t j) ^ m j) = 1 → m = 0)
    (i : τ) : ∃ χ : Weight v, χ.w (t i) = 1 ∧ ∀ j, j ≠ i → χ.w (t j) = 0 := by
  classical
  obtain ⟨χ,h⟩ := extendWeight H t ht hind (fun j => if j = i then 1 else 0)
  exact ⟨χ, by simp [h], fun j hj => by simp [h,hj]⟩

theorem detecting_weight (z : K) (hz : z ≠ 0) (hn : v z ≠ 1) :
    ∃ χ : Weight v, χ.w z = 1 := by
  have hi : ∀ m : Unit → ℤ, (∏ j, v z ^ m j) = 1 → m = 0 := by
    intro m hm
    funext j
    cases j
    simp only [Fintype.prod_unique] at hm
    exact (zpow_eq_one_iff_right₀ zero_le hn).mp hm
  obtain ⟨χ,h,_⟩ := coordinate_weight H (fun _ : Unit => z) (fun _ => hz) hi ()
  exact ⟨χ,h⟩

end
end TarskiAx
end

-- AxControl.lean
section
namespace TarskiAx
noncomputable section
variable {C K Γ : Type} [Field C] [Field K] [Algebra C K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

lemma vpos {x : K} (v : Valuation K Γ) (hx : x ≠ 0) : 0 < v x :=
  pos_of_ne_zero ((map_ne_zero v).mpr hx)

lemma vne {x : K} (v : Valuation K Γ) (hx : v x ≠ 0) : x ≠ 0 :=
  (map_ne_zero v).mp hx

lemma Scale.nat [CharZero C] (H : Scale C v) (n : ℕ) (hn : n ≠ 0) :
    v (n : K) = 1 := by
  simpa using H.unit (n : C) (Nat.cast_ne_zero.mpr hn)

lemma Scale.int_le (H : Scale C v) (n : ℤ) : v (n : K) ≤ 1 := by
  by_cases h : (n : C) = 0
  · have ht : (n : K) = 0 := by simpa using congrArg (algebraMap C K) h
    rw [ht, map_zero]; exact zero_le
  simpa using (H.unit (n : C) h).le

lemma Weight.le (χ : Weight v) (x : K) : v (χ.w x) ≤ 1 := by
  rcases eq_or_ne (χ.w x) 0 with h|h
  · rw [h,map_zero]; exact zero_le
  exact (χ.unit h).le

lemma Weight.one (χ : Weight v) : χ.w 1 = 0 := by
  simpa using χ.mul one_ne_zero one_ne_zero

lemma Weight.of_unit (χ : Weight v) {x : K} (h : v x = 1) : χ.w x = 0 :=
  (χ.same (h.trans v.map_one.symm)).trans χ.one

lemma Weight.pow (χ : Weight v) {x : K} (hx : x ≠ 0) (n : ℕ) :
    χ.w (x^n) = n * χ.w x := by
  induction n with
  | zero => simp [χ.one]
  | succ n ih => rw [pow_succ, χ.mul (pow_ne_zero n hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

def Good (χ : Weight v) (d : Derivation C K K) (x : K) : Prop :=
  x ≠ 0 → v (d x - χ.w x * x) < v x

def Approx (C : Type) [Field C] [Algebra C K] (χ : Weight v) : Prop :=
  ∀ S : Finset K, ∃ d : Derivation C K K, ∀ x ∈ S, Good χ d x

variable {χ : Weight v} {d : Derivation C K K} {x y : K}

lemma Good.zero : Good χ d 0 := fun h => (h rfl).elim

lemma Good.one : Good χ d 1 := by
  intro _
  simp [χ.one]

lemma Good.constant (H : Scale C v) (a : C) : Good χ d (algebraMap C K a) := by
  intro h
  have hv := H.unit a (fun ha => h (by rw [ha,map_zero]))
  rw [d.map_algebraMap, χ.of_unit hv, zero_mul, sub_zero, map_zero, hv]
  exact zero_lt_one

lemma Good.bound (h : Good χ d x) : v (d x) ≤ v x := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  have b : v (χ.w x * x) ≤ v x := by
    rw [map_mul]; simpa using mul_le_mul_of_nonneg_right (χ.le x) (show 0 ≤ v x from zero_le)
  rw [← sub_add_cancel (d x) (χ.w x * x)]
  exact v.map_add_le (h hx).le b

lemma Good.err_le (h : Good χ d x) (a : K) : v (d x - χ.w a * x) ≤ v x := by
  apply v.map_sub_le h.bound
  rw [map_mul]
  simpa using mul_le_mul_of_nonneg_right (χ.le a) (show 0 ≤ v x from zero_le)

lemma Good.err_lt (h : Good χ d x) (hy : y ≠ 0) (hxy : v x ≤ v y) :
    v (d x - χ.w y * x) < v y := by
  rcases hxy.eq_or_lt with hxy|hxy
  · rw [← χ.same hxy, ← hxy]
    exact h (vne v (hxy.trans_ne (vpos v hy).ne'))
  exact (h.err_le y).trans_lt hxy

lemma Good.add (h : Good χ d x) (h' : Good χ d y)
    (hn : v (x+y) = max (v x) (v y)) : Good χ d (x+y) := by
  intro hne
  rw [map_add,mul_add, add_sub_add_comm]
  exact v.map_add_lt (h.err_lt hne (by rw [hn]; exact le_max_left ..))
    (h'.err_lt hne (by rw [hn]; exact le_max_right ..))

lemma Good.mul (h : Good χ d x) (h' : Good χ d y) : Good χ d (x*y) := by
  intro hne
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hne
  rw [d.leibniz, smul_eq_mul, smul_eq_mul, χ.mul hx hy, map_mul]
  rw [show x * d y + y * d x - (χ.w x + χ.w y) * (x*y) =
    x * (d y - χ.w y * y) + y * (d x - χ.w x * x) by ring]
  apply v.map_add_lt
  · rw [map_mul]; exact mul_lt_mul_of_pos_left (h' hy) (vpos v hx)
  · rw [map_mul, mul_comm (v x)]; exact mul_lt_mul_of_pos_left (h hx) (vpos v hy)

lemma Good.pow (h : Good χ d x) (n : ℕ) : Good χ d (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Good.cancel (hxy : Good χ d (x*y)) (h : Good χ d x) (hx : x ≠ 0) :
    Good χ d y := by
  intro hy
  have hs := hxy (mul_ne_zero hx hy)
  rw [d.leibniz, smul_eq_mul, smul_eq_mul, χ.mul hx hy, map_mul] at hs
  apply lt_of_mul_lt_mul_left _ (a := v x) zero_le
  rw [← map_mul]
  rw [show x * (d y - χ.w y * y) =
    (x * d y + y * d x - (χ.w x + χ.w y) * (x*y)) - y * (d x - χ.w x * x) by ring]
  apply v.map_sub_lt hs
  rw [map_mul,mul_comm (v x)]; exact mul_lt_mul_of_pos_left (h hx) (vpos v hy)

lemma Good.inv (h : Good χ d x) : Good χ d x⁻¹ := by
  rcases eq_or_ne x 0 with rfl|hx
  · rw [inv_zero]; exact .zero
  exact Good.cancel (by rw [mul_inv_cancel₀ hx]; exact .one) h hx

lemma Good.div (h : Good χ d x) (h' : Good χ d y) : Good χ d (x/y) := by
  rw [div_eq_mul_inv]; exact h.mul h'.inv

lemma Good.neg (h : Good χ d x) : Good χ d (-x) := by
  intro hne
  rw [map_neg, χ.same (v.map_neg x), mul_neg, neg_sub_neg, v.map_sub_swap, v.map_neg]
  exact h (neg_ne_zero.mp hne)

end
end TarskiAx
end

-- AxRequest.lean
section
namespace TarskiAx
open IntermediateField Polynomial

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

def Feasible (C : Type) [Field C] [Algebra C K] (χ : Weight v) (S : Set K) : Prop :=
  ∀ T : Finset K, (T : Set K) ⊆ S → ∃ d : Derivation C K K, ∀ z ∈ T, Good χ d z

def Request (χ : Weight v) (S : Set K) (P : Derivation C K K → Prop) : Prop :=
  ∃ T : Finset K, (T : Set K) ⊆ S ∧ ∀ d, (∀ z ∈ T, Good χ d z) → P d

def Gets (C : Type) [Field C] [Algebra C K] (χ : Weight v) (S : Set K) (x : K) : Prop :=
  Request χ S (fun d : Derivation C K K => Good χ d x)

variable {χ : Weight v} {S U : Set K} {P Q : Derivation C K K → Prop} {x y : K}

lemma Request.pure (h : ∀ d, P d) : Request χ S P :=
  ⟨∅, by simp, fun d _ => h d⟩

lemma Request.imp (h : Request χ S P) (h' : ∀ d, P d → Q d) : Request χ S Q := by
  obtain ⟨T,hT,hh⟩ := h
  exact ⟨T,hT,fun d hd => h' d (hh d hd)⟩

lemma Request.and (h : Request χ S P) (h' : Request χ S Q) :
    Request χ S (fun d => P d ∧ Q d) := by
  classical
  obtain ⟨T,hT,hh⟩ := h
  obtain ⟨U,hU,hh'⟩ := h'
  exact ⟨T ∪ U, by simpa using Set.union_subset hT hU, fun d hd =>
    ⟨hh d (fun _ hz => hd _ (Finset.mem_union_left _ hz)),
      hh' d (fun _ hz => hd _ (Finset.mem_union_right _ hz))⟩⟩

lemma Request.all {ι : Type*} (t : Finset ι) (P : ι → Derivation C K K → Prop)
    (h : ∀ i ∈ t, Request χ S (P i)) : Request χ S (fun d => ∀ i ∈ t, P i d) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact .pure (by simp)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    exact h.1.and (ih h.2)

lemma Gets.mem (hx : x ∈ S) : Gets C χ S x :=
  ⟨{x}, by simpa, fun _ hd => hd _ (by simp)⟩

lemma Gets.mul (h : Gets C χ S x) (h' : Gets C χ S y) : Gets C χ S (x*y) :=
  (Request.and h h').imp fun _ hh => hh.1.mul hh.2

lemma Gets.div (h : Gets C χ S x) (h' : Gets C χ S y) : Gets C χ S (x/y) :=
  (Request.and h h').imp fun _ hh => hh.1.div hh.2

lemma Gets.pow (h : Gets C χ S x) (n : ℕ) : Gets C χ S (x^n) :=
  Request.imp h fun _ hh => hh.pow n

lemma Gets.neg (h : Gets C χ S x) : Gets C χ S (-x) :=
  Request.imp h fun _ hh => hh.neg

lemma Feasible.transfer (h : Feasible C χ S) (g : ∀ z ∈ U, Gets C χ S z) :
    Feasible C χ U := by
  intro T hT
  obtain ⟨V,hV,hh⟩ := Request.all T (fun z (d : Derivation C K K) => Good χ d z)
    (fun z hz => g z (hT hz))
  obtain ⟨d,hd⟩ := h V hV
  exact ⟨d, hh d hd⟩

def SaturatedEuler (χ : Weight v) (A : IntermediateField C K) : Prop :=
  Maximal (fun L : IntermediateField C K => Feasible C χ (L : Set K)) A

theorem exists_saturated (H : Scale C v) (χ : Weight v) :
    ∃ A : IntermediateField C K, SaturatedEuler χ A := by
  let F := {L : IntermediateField C K | Feasible C χ (L : Set K)}
  have hb : ⊥ ∈ F := by
    intro T hT
    refine ⟨0, ?_⟩
    intro z hz
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp (hT hz)
    exact Good.constant H _
  suffices ∃ A : IntermediateField C K, ⊥ ≤ A ∧ Maximal (· ∈ F) A by
    exact this.imp fun _ h => h.2
  apply zorn_le_nonempty₀ F _ ⊥ hb
  intro c hF hC B hB
  let f (L : c) := L.val
  have hdir : Directed (· ≤ ·) f := hC.directedOn.directed_val
  have : Nonempty c := ⟨⟨B,hB⟩⟩
  refine ⟨iSup f, ?_, fun A hA => le_iSup f (⟨A,hA⟩ : c)⟩
  intro T hT
  rw [coe_iSup_of_directed hdir] at hT
  have hd : Directed (· ⊆ ·) (fun L => (f L : Set K)) := hdir
  obtain ⟨L,hL⟩ := hd.exists_mem_subset_of_finset_subset_biUnion hT
  exact hF L.property T hL

variable {A : IntermediateField C K}

lemma SaturatedEuler.base (h : SaturatedEuler χ A) : Feasible C χ (A : Set K) := h.1

lemma SaturatedEuler.by_adjoin (h : SaturatedEuler χ A) (hS : Feasible C χ S)
    (hg : ∀ z ∈ A⟮x⟯, Gets C χ S z) : x ∈ A := by
  let L := (A⟮x⟯).restrictScalars C
  have hL : Feasible C χ (L : Set K) := hS.transfer hg
  have hAL : A ≤ L := fun z hz => (A⟮x⟯).algebraMap_mem (⟨z,hz⟩ : A)
  exact h.2 hL hAL (mem_adjoin_simple_self A x)

lemma SaturatedEuler.by_poly (h : SaturatedEuler χ A) (hS : Feasible C χ S)
    (hg : ∀ p : A[X], Gets C χ S (aeval x p)) : x ∈ A := by
  apply h.by_adjoin hS
  intro z hz
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff A z).mp hz
  exact (hg p).div (hg q)

end TarskiAx
end

-- AxValuePoly.lean
section
namespace TarskiAx
open IntermediateField Polynomial

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {χ : Weight v} {S : Set K} {A : IntermediateField C K} {x : K}

private lemma distinct_sum {ι : Type*} {f : ι → K} {s : Finset ι}
    (hs : s.Nonempty) (h : ∀ i ∈ s, f i ≠ 0) (hd : Set.InjOn (fun i => v (f i)) s) :
    (∑ i ∈ s, f i) ≠ 0 ∧ ∀ i ∈ s, v (f i) ≤ v (∑ i ∈ s, f i) := by
  classical
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image s (fun i => v (f i)) hs
  have hv : v (∑ i ∈ s, f i) = v (f j) := by
    apply v.map_sum_eq_of_lt hj
    intro i hi
    obtain ⟨hi,hij⟩ := Finset.mem_sdiff.mp hi
    exact (hm i hi).lt_of_ne fun h => hij (Finset.mem_singleton.mpr (hd hi hj h))
  rw [hv]
  exact ⟨vne v (hv.trans_ne (vpos v (h j hj)).ne'), hm⟩

lemma Gets.sum {ι : Type*} {f : ι → K} {s : Finset ι}
    (g : ∀ i ∈ s, Gets C χ S (f i)) (h : ∀ i ∈ s, v (f i) ≤ v (∑ i ∈ s, f i)) :
    Gets C χ S (∑ i ∈ s, f i) := by
  have hg := Request.all s (fun i (d : Derivation C K K) => Good χ d (f i)) g
  refine hg.imp fun d hd hn => ?_
  rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact v.map_sum_lt' (vpos v hn) fun i hi => (hd i hi).err_lt hn (h i hi)

private lemma diff_terms {i j : ℕ} (hij : i < j)
    (hn : ∀ m, 0 < m → m ≤ j → ∀ a : A, v x ^ m ≠ v (a : K)) (hx : x ≠ 0)
    {a b : A} (hb : b ≠ 0) :
    v ((a : K) * x^i) ≠ v ((b : K) * x^j) := by
  intro h
  rw [map_mul, map_mul, map_pow, map_pow] at h
  apply hn (j-i) (Nat.sub_pos_of_lt hij) (Nat.sub_le ..) (a/b)
  rw [IntermediateField.coe_div, v.map_div]
  have hb' : v (b : K) ≠ 0 := (vpos v (by simpa using hb : (b : K) ≠ 0)).ne'
  apply (eq_div_iff hb').mpr
  apply mul_right_cancel₀ (pow_ne_zero i (vpos v hx).ne')
  rw [h, mul_comm _ (v (b : K)), mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]

lemma new_value_poly (hx : x ≠ 0) {p : A[X]} (hp : p ≠ 0)
    (hn : ∀ m, 0 < m → m ≤ p.natDegree → ∀ a : A, v x ^ m ≠ v (a : K)) :
    aeval x p ≠ 0 ∧ ((A : Set K) ⊆ S → Gets C χ S x → Gets C χ S (aeval x p)) := by
  let f (i : ℕ) := (p.coeff i : K) * x ^ i
  have hs : p.support.Nonempty := ⟨p.natDegree, natDegree_mem_support_of_ne_zero hp⟩
  have hm (i) (hi : i ∈ p.support) : f i ≠ 0 :=
    mul_ne_zero (by simpa using mem_support_iff.mp hi : (p.coeff i : K) ≠ 0)
      (pow_ne_zero i hx)
  have hd : Set.InjOn (fun i => v (f i)) p.support := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hl|hl|hl
    · exact False.elim (diff_terms hl
        (fun m hm hm' => hn m hm (hm'.trans (le_natDegree_of_mem_supp _ hj)))
        hx (mem_support_iff.mp hj) he)
    · exact hl
    exact False.elim (diff_terms hl
      (fun m hm hm' => hn m hm (hm'.trans (le_natDegree_of_mem_supp _ hi)))
      hx (mem_support_iff.mp hi) he.symm)
  obtain ⟨hsum,hle⟩ := distinct_sum hs hm hd
  rw [aeval_def, eval₂_eq_sum, sum_def]
  refine ⟨hsum, fun hS hg => Gets.sum (f := f) ?_ hle⟩
  exact fun i _ => (Gets.mem (hS (p.coeff i).property)).mul (hg.pow i)

lemma SaturatedEuler.torsion (h : SaturatedEuler χ A)
    {n : ℕ} (hn : 0 < n) (hx : x ≠ 0)
    (ha : x^n ∈ A) (hg : Gets C χ (A : Set K) x)
    (hmin : ∀ m, 0 < m → m < n → ∀ a : A, v x ^ m ≠ v (a : K)) :
    x ∈ A := by
  let a : A := ⟨x^n,ha⟩
  let q : A[X] := X^n - Polynomial.C a
  have hq : q.natDegree = n := natDegree_X_pow_sub_C ..
  have h1 : q ≠ 1 := by
    intro e
    rw [e, natDegree_one] at hq
    exact hn.ne hq
  have hr : aeval x q = 0 := by
    rw [show q = _ from rfl, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  apply h.by_poly h.base
  intro p
  rw [← aeval_modByMonic_eq_self_of_root hr]
  have hd := natDegree_modByMonic_lt p (monic_X_pow_sub_C a hn.ne') h1
  rcases eq_or_ne (p %ₘ q) 0 with e|e
  · rw [e, map_zero]
    exact Request.pure (fun _ => Good.zero)
  apply (new_value_poly hx e ?_).2 (Set.Subset.refl _) hg
  intro m hm hm'
  exact hmin _ hm (hm'.trans_lt (hd.trans_eq hq))

end TarskiAx
end

-- AxTaylor.lean
section
namespace TarskiAx
noncomputable section

variable {ι C K Γ : Type} [Fintype ι] [Field C] [Field K] [CharZero K]
  [Algebra C K] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

def tay (x : K) (n : ℕ) := ∑ k ∈ Finset.range (n+1), x ^ k / (k.factorial : K)

lemma tay_deriv (d : Derivation C K K) (x : K) (n : ℕ) :
    d (tay x (n+1)) = tay x n * d x := by
  unfold tay
  rw [map_sum, Finset.sum_range_succ', Finset.sum_mul]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, d.map_one_eq_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [d.leibniz_div_const _ _ (d.map_natCast _), d.leibniz_pow,
    smul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
  have h : (↑(k + 1) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  simp only [Nat.add_sub_cancel]
  field_simp

omit [CharZero K] in
lemma Scale.shrink (H : Scale C v) {γ δ : Γ} (hγ : γ < 1) (hδ : 0 < δ) (b : Γ) :
    ∃ n : ℕ, b * γ^n < δ := by
  rcases eq_or_ne b 0 with rfl|hb
  · exact ⟨0, by simpa⟩
  obtain ⟨n,hn⟩ := H.small γ (δ/b) hγ (div_pos hδ (pos_of_ne_zero hb))
  exact ⟨n, by rw [mul_comm]; exact (lt_div_iff₀ (pos_of_ne_zero hb)).mp hn⟩

lemma tay_bound {χ : Weight v} {d : Derivation C K K}
    {x y : K} (hy : v y = 1)
    (ht : ∀ n, v (y - tay x n) ≤ v x ^ (n+1))
    (n : ℕ) (ha : Good χ d x) (hb : Good χ d (y - tay x (n+1))) :
    v (y⁻¹ * d y - d x) ≤ v x ^ (n+2) := by
  have hne := vne v (hy.trans_ne one_ne_zero)
  have he : y⁻¹ * d y - d x = y⁻¹ * (d (y - tay x (n+1)) - (y - tay x n) * d x) := by
    rw [map_sub,tay_deriv]
    field_simp
    ring
  rw [he, map_mul, v.map_inv, hy, inv_one, one_mul]
  apply v.map_sub_le (hb.bound.trans (ht (n+1)))
  rw [map_mul, pow_succ]
  exact mul_le_mul (ht n) ha.bound zero_le zero_le

theorem small_disc (H : Scale C v) {χ : Weight v} (h : Approx C χ)
    (x y : ι → K) (hx : ∀ i, v (x i) < 1) (hy : ∀ i, v (y i) = 1)
    (ht : ∀ i n, v (y i - tay (x i) n) ≤ v (x i) ^ (n+1))
    (c : ι → K) {δ : Γ} (hδ : 0 < δ) (S : Finset K) :
    ∃ d : Derivation C K K, (∀ z ∈ S, Good χ d z) ∧
      v (∑ i, c i * ((y i)⁻¹ * d (y i) - d (x i))) < δ := by
  classical
  choose n hn using fun i => H.shrink (hx i) hδ (v (c i))
  let f i := y i - tay (x i) (n i+1)
  obtain ⟨d,hd⟩ := h (S ∪ Finset.univ.image x ∪ Finset.univ.image f)
  refine ⟨d, fun z hz => hd _ (by simp [hz]), v.map_sum_lt' hδ ?_⟩
  intro i _
  have ha := hd (x i) (by simp)
  have hb := hd (f i) (by simp)
  rw [map_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ zero_le) (hn i)
  exact (tay_bound (hy i) (ht i) (n i) ha hb).trans
    (pow_le_pow_of_le_one zero_le (hx i).le (Nat.le_add_right ..))

end
end TarskiAx
end
