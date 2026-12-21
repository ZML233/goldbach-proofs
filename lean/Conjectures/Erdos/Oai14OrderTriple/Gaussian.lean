import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.CyclicPart01
import Conjectures.Erdos.Oai14Beal.GaussPart02
import Conjectures.Erdos.Oai14Beal.PowerPricePart01
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithGauge2
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Modular
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith

/-
SPDX-License-Identifier: Apache-2.0
Bounds on tensors of small geometric value, with a common site set for every power.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

def value (a : Arena A B) (p : PriceAt B) (L : Layout Plane X) (T : X → A) :=
  p.price.real L (a.emb ∘ T)

def Low (a : Arena A B) (p : PriceAt B) (L : Layout Plane X) (T : X → A) (M : ℝ) :=
  T ≠ 0 → value a p L T ≤ M

variable {T U : X → A} {M M' : ℝ}
lemma Low.mono (h : Low a p L T M) (h' : M ≤ M') : Low a p L T M' :=
  fun hn => (h hn).trans h'

omit [Finite X] in
lemma comp_ne (a : Arena A B) (ht : T ≠ 0) : a.emb ∘ T ≠ 0 := by
  intro he
  apply ht
  ext x
  exact a.emb.injective ((congrFun he x).trans (map_zero _).symm)

lemma value_smul (a : Arena A B) (p : PriceAt B) (L : Layout Plane X)
    {c : A} (hc : c ≠ 0) (ht : T ≠ 0) :
    value a p L (c • T) = log (p.av (a.emb c)) + value a p L T := by
  have he : a.emb ∘ (c • T) = a.emb c • (a.emb ∘ T) := by
    ext x; simp
  rw [value,he,value,real_smul _ _ ((map_ne_zero _).mpr hc) (comp_ne _ ht)]

lemma cold_smul (S : PriceSystem i) (L : Layout Plane X) {c : A}
    (hc : c ≠ 0) (ht : T ≠ 0) :
    value S.arena S.cold L (c • T) = value S.arena S.cold L T := by
  simp [value_smul _ _ _ hc ht,S.cold_emb,trivAV_apply,hc]

lemma Low.cold_smul (h : Low S.arena S.cold L T M) (c : A) :
    Low S.arena S.cold L (c • T) M := by
  intro hn
  have ht : T ≠ 0 := fun he => hn (by rw [he,smul_zero])
  rw [Newton.cold_smul S _ (fun he => hn (by rw [he,zero_smul])) ht]
  exact h ht

lemma low_sum {κ : Type} [Fintype κ] (hj : J.Nonempty) (hL : L.supp ⊆ ↑J)
    {f : κ → X → A} (h : ∀ j, Low a p L (f j) M) :
    Low a p L (∑ j, f j) (M + Flat.width J * log (Fintype.card κ)) := by
  intro hn
  have he : a.emb ∘ (∑ j, f j) = ∑ j, a.emb ∘ f j := by
    funext x; simp [Finset.sum_apply]
  have hn' := comp_ne a hn
  rw [he] at hn'
  obtain ⟨j,hj',h'⟩ := p.price.exists_term_real hj hL hn'
  rw [value,he]
  exact h'.trans (add_le_add_left (h j (fun e => hj' (by rw [e]; ext x; exact map_zero _))) _)

lemma low_add (hj : J.Nonempty) (hL : L.supp ⊆ ↑J)
    (h : Low a p L T M) (h' : Low a p L U M) :
    Low a p L (T + U) (M + Flat.width J * log 2) := by
  have hh : ∀ j : Fin 2, Low a p L (![T,U] j) M := by
    intro j; fin_cases j
    · exact h
    exact h'
  simpa [Fin.sum_univ_two] using low_sum hj hL hh

lemma low_finset {κ : Type} (hj : J.Nonempty) (hL : L.supp ⊆ ↑J)
    {f : κ → X → A} {s : Finset κ} (h : ∀ j ∈ s, Low a p L (f j) M) :
    Low a p L (∑ j ∈ s, f j) (M + Flat.width J * log s.card) := by
  rw [← Finset.sum_attach,Finset.attach_eq_univ]
  simpa only [Fintype.card_coe] using low_sum hj hL (f:=fun j : s => f j.val) fun j => h j j.property

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
A correction of lower geometric value preserves the main coefficient. The two scalar multipliers control all local prices.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

variable {T U : X → A} {M d : ℝ}

lemma cold_repair (hj : J.Nonempty) (hL : L.supp ⊆ ↑J) (hT : T ≠ 0)
    (hU : Low S.arena S.cold L U (value S.arena S.cold L T - d))
    (hd : Flat.width J * log 2 < d) {m : A} (hm : m ≠ 0) (n : A) :
    let Z := m • T + n • U
    Z ≠ 0 ∧ value S.arena S.cold L T ≤ value S.arena S.cold L Z + Flat.width J * log 2 := by
  intro Z
  have hh (u : ℝ) (hu : Low S.arena S.cold L Z u)
      (he : value S.arena S.cold L T - d ≤ u) :
      value S.arena S.cold L T ≤ u + Flat.width J * log 2 := by
    have h := low_add hj hL hu ((hU.cold_smul (-n)).mono he)
    have eq : Z + (-n) • U = m • T := by simp [Z]
    rw [eq] at h
    have ht := h (smul_ne_zero hm hT)
    rwa [cold_smul S L hm hT] at ht
  have hne : Z ≠ 0 := by
    intro hz
    have h := hh _ (fun hn => (hn hz).elim) le_rfl
    linarith only [h,hd]
  refine ⟨hne,?_⟩
  have h := hh _ (fun _ => le_max_left _ (value S.arena S.cold L T-d)) (le_max_right _ _)
  rcases max_choice (value S.arena S.cold L Z) (value S.arena S.cold L T - d) with he|he
  · rwa [he] at h
  rw [he] at h
  linarith only [h,hd]

lemma hot_smul {v : FinPlace K} {t : ℝ} (ht : 0 < t) (s : S.Ω v t) (L : Layout Plane X)
    {c : K} (hc : c ≠ 0) (ht' : T ≠ 0) :
    value S.arena (S.lab s) L (i c • T) = t * log (v.abv c) + value S.arena (S.lab s) L T := by
  rw [value_smul _ _ _ ((map_ne_zero _).mpr hc) ht',S.av_base ht s,log_rpow (v.abv.pos hc)]

lemma local_repair (core : Core S) (hj : J.Nonempty) (hL : L.supp ⊆ ↑J)
    (hU : Low S.arena S.cold L U (value S.arena S.cold L T - d))
    (hi : ∀ x, IsIntegral ℤ (U x)) {v : FinPlace K} {t : ℝ} (ht : 0 < t) (s : S.Ω v t)
    (hT : Low S.arena (S.lab s) L T (value S.arena S.cold L T - M))
    {m n : K} (hc : t*log (v.abv n) + M ≤ t*log (v.abv m) + d) :
    Low S.arena (S.lab s) L (i m • T + i n • U)
      (value S.arena S.cold L T - M + t*log (v.abv m) + Flat.width J * log 2) := by
  apply low_add hj hL
  · intro h
    have hn : T ≠ 0 := fun e => h (by rw [e,smul_zero])
    rw [hot_smul ht s L (fun e => h (by rw [e,map_zero,zero_smul])) hn,add_comm]
    exact add_le_add_left (hT hn) _
  intro h
  have hn : U ≠ 0 := fun e => h (by rw [e,smul_zero])
  rw [hot_smul ht s L (fun e => h (by rw [e,map_zero,zero_smul])) hn]
  have h' : value S.arena (S.lab s) L U ≤ value S.arena S.cold L T - d :=
    (core.dom s L hi).trans (hU hn)
  linarith only [hc,h']

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Integral simultaneous approximation on conjugate pairs. The finite-place multiplier may be chosen before the tensor power.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

open scoped ComplexConjugate
variable {V : Finset (FinPlace K)} {t : ℝ}

lemma concentrated (V : Finset (FinPlace K)) (ht : 0 < t) (R : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∀ v ∈ V, t * log (v.abv (n:K)) ≤ -R := by
  let b := ∏ v ∈ V, v.resPrime.val
  have hb : 0 < b := Finset.prod_pos fun v _ => v.resPrime.prop.pos
  have hlt (v) (hv : v ∈ V) : v.abv (b:K) < 1 := by
    obtain ⟨c,hc⟩ : v.resPrime.val ∣ b :=
      Finset.dvd_prod_of_mem (fun w => w.resPrime.val) hv
    rw [hc,Nat.cast_mul,map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_nat_le_one' _)).trans_lt v.abv_resPrime_lt_one
  have he (v) (hv : v ∈ V) : ∀ᶠ j : ℕ in atTop, t * log (v.abv ((b^j:ℕ):K)) ≤ -R := by
    have hl : 0 < -(t*log (v.abv (b:K))) := neg_pos.mpr (mul_neg_of_pos_of_neg ht
      (log_neg (v.abv.pos (by exact_mod_cast hb.ne')) (hlt v hv)))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (R/(-(t*log (v.abv (b:K))))))] with j hj
    rw [Nat.cast_pow,map_pow,Real.log_pow]
    linarith only [(div_le_iff₀ hl).mp hj]
  obtain ⟨j,hj⟩ := (eventually_all_finset V |>.mpr he).exists
  exact ⟨b^j,pow_pos hb _,hj⟩

abbrev PlaceC (K : Type) [Field K] := K →+* ℂ

def selector (σ τ : PlaceC K) : ℂ :=
  (if σ = τ then 1/2 else 0) + (if star σ = τ then 1/2 else 0)

omit [NumberField K] in
lemma selector_star (σ τ : PlaceC K) : selector (star σ) τ = conj (selector σ τ) := by
  have h : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  unfold selector; rw [star_star,map_add,add_comm]; split_ifs <;> simp [h]

omit [NumberField K] in
lemma selector_nonzero {σ τ : PlaceC K} (h : selector σ τ ≠ 0) : σ = τ ∨ star σ = τ := by
  by_contra! hn
  exact h (by simp [selector,hn.1,hn.2])

lemma selector_sum (σ : PlaceC K) : ∑ τ, selector σ τ = 1 := by
  simp [selector,Finset.sum_add_distrib]
  norm_num

lemma selector_norm (σ : PlaceC K) : ∑ τ, ‖selector σ τ‖ = 1 := by
  have hh (τ : PlaceC K) : ‖selector σ τ‖ =
      (if σ = τ then (1:ℝ)/2 else 0) + (if star σ = τ then 1/2 else 0) := by
    unfold selector
    split_ifs <;> norm_num [← Complex.ofReal_div,← Complex.ofReal_add]
  simp_rw [hh]
  simp [Finset.sum_add_distrib]
  norm_num

lemma round_selectors (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 0 < n → ∃ z : PlaceC K → 𝓞 K, ∀ σ τ : PlaceC K,
      ‖(m:ℂ)*selector σ τ - n * σ (z τ)‖ ≤ n*C := by
  obtain ⟨C,h⟩ := ArchApprox.rounding (K:=K)
  refine ⟨max C 1,lt_max_of_lt_right one_pos,fun m n hn => ?_⟩
  choose z hz using fun τ => h (fun σ => (m:ℂ)/n*selector σ τ) (by simp [selector_star])
  refine ⟨z,fun σ τ => ?_⟩
  have he : (m:ℂ)*selector σ τ - n*σ (z τ) =
      n * ((m:ℂ)/n*selector σ τ - σ (z τ : K)) := by
    rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  rw [he,norm_mul,Complex.norm_natCast,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left ((hz τ σ).trans (le_max_left _ _)) (by positivity)

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Recombining polynomial corrections with integral coefficients selected simultaneously at the embeddings.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

def fixup (i : K →+* A) (b : ℕ) (z : PlaceC K → 𝓞 K) (U : PlaceC K → X → A) :=
  ∑ τ : PlaceC K, (-i (z τ)) • ((b:A) • U τ)

variable {U : PlaceC K → X → A} {b m n : ℕ} {z : PlaceC K → 𝓞 K}

omit [Finite X] in
lemma fixup_int (i : K →+* A) (z : PlaceC K → 𝓞 K)
    (hi : ∀ τ x, IsIntegral ℤ ((b:A) * U τ x)) :
    ∀ x, IsIntegral ℤ (fixup i b z U x) := by
  intro x
  rw [fixup,Finset.sum_apply]
  apply IsIntegral.sum
  intro τ _
  have hz : IsIntegral ℤ (i (z τ)) := (z τ).property.map (i.toIntAlgHom)
  exact hz.neg.mul (hi τ x)

lemma fixup_low (hj : J.Nonempty) (hL : L.supp ⊆ ↑J)
    (b : ℕ) (z : PlaceC K → 𝓞 K) {d : ℝ}
    (h : ∀ τ, Low S.arena S.cold L (U τ) d) :
    Low S.arena S.cold L (fixup i b z U) (d + Flat.width J * log (Fintype.card (PlaceC K))) :=
  low_sum hj hL fun τ => ((h τ).cold_smul _).cold_smul _

variable [Fintype X] {T : X → A}
omit [Finite X] in
lemma fixup_norm (σ : A →+* ℂ) (m n b : ℕ) (z : PlaceC K → 𝓞 K) (T : X → A)
    (U : PlaceC K → X → A) (i : K →+* A) :
    let ρ := σ.comp i
    (∑ x, ‖σ ((i (m:K) • T + i (n:K) • fixup i b z U) x)‖) ≤
      ∑ τ, ((m:ℝ) * ‖selector ρ τ‖ * ∑ x, ‖σ ((T-U τ) x)‖) +
      ∑ τ, (‖(m:ℂ) * selector ρ τ - (↑(n*b:ℕ):ℂ) * ρ (z τ)‖ * ∑ x, ‖σ (U τ x)‖) := by
  intro ρ
  let w τ := (m:ℂ)*selector ρ τ
  let w' τ := w τ - (↑(n*b:ℕ):ℂ)*ρ (z τ)
  have eq (x) : σ ((i (m:K) • T + i (n:K) • fixup i b z U) x) =
      ∑ τ, (w τ * σ ((T-U τ) x) + w' τ * σ (U τ x)) := by
    simp only [Pi.add_apply,fixup,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_add,
      map_mul,map_natCast,map_sum,map_neg,Finset.mul_sum]
    rw [show (m:ℂ) * σ (T x) = ∑ τ, w τ * σ (T x) from by
      simp only [w,← Finset.sum_mul,← Finset.mul_sum,selector_sum,mul_one]]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => by
      simp only [w',w,ρ,RingHom.comp_apply,Pi.sub_apply,map_sub,Nat.cast_mul]
      ring
  simp_rw [eq]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ (α:=PlaceC K))]
  refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  exact (norm_add_le ..).trans_eq (by simp only [norm_mul,w,Complex.norm_natCast]; rfl)

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Portions adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/Gauss/Arch.lean. We work at a single embedding.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}


private theorem pow_opp (m n : ℕ) (h : m ≠ n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ m = -(z ^ n) := by
  wlog h' : n < m generalizing m n
  · obtain ⟨z,hz,e⟩ := this n m h.symm ((le_of_not_gt h').lt_of_ne h)
    exact ⟨_,hz,by rw [e, neg_neg]⟩
  have hn : 0 < m - n := by omega
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hn
  refine ⟨z, ?_, ?_⟩
  · apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp
    rw [← norm_pow, e]; simp
  · rw [← Nat.sub_add_cancel h'.le, pow_add, e, neg_one_mul]

private theorem mon_opp (d e : ν →₀ ℕ) (h : d ≠ e) :
    ∃ g : ν → ℂ, (∀ j, ‖g j‖ = 1) ∧ mon d g = -mon e g := by
  classical
  have : ∃ j, d j ≠ e j := by
    by_contra! hg
    exact h (Finsupp.ext hg)
  obtain ⟨j,hj⟩ := this
  obtain ⟨z,hz,p⟩ := pow_opp _ _ hj
  let g (x : ν) := if x = j then z else 1
  refine ⟨g, fun x => by unfold g; split <;> simp [hz], ?_⟩
  have val (m : ν →₀ ℕ) : mon m g = z ^ m j := by
    rw [mon, Finsupp.prod, Finset.prod_eq_single j]
    · simp [g]
    · intro x _ hx; simp [g, hx]
    · intro h; simp only [Finsupp.mem_support_iff, not_not] at h; simp [h]
  rw [val, val, p]

private theorem cauchy_aux [Fintype X]
    (r : ν → ℝ) (d : ν →₀ ℕ) (s : Finset (ν →₀ ℕ)) (hd : d ∈ s)
    (C : ℝ) (a : (ν →₀ ℕ) → X → ℂ)
    (h : ∀ z : ν → ℂ, (∀ j, ‖z j‖ = Real.exp (r j)) →
      ∑ x, ‖∑ e ∈ s, mon e z * a e x‖ ≤ C) :
    Real.exp (wt d r) * ∑ x, ‖a d x‖ ≤ C := by
  classical
  induction s using Finset.strongInductionOn generalizing a C with
  | _ s ih =>
  by_cases hs : ∃ e ∈ s, e ≠ d
  · obtain ⟨e,he,hed⟩ := hs
    obtain ⟨g,hg,hge⟩ := mon_opp _ _ hed
    let b (m : ν →₀ ℕ) (x : X) := (mon d g + mon m g) * a m x
    have ng : ‖mon d g‖ = 1 := by simp [mon, Finsupp.prod, norm_prod, hg]
    have nb (x) : ‖b d x‖ = 2 * ‖a d x‖ := by
      unfold b; rw [← two_mul, norm_mul, norm_mul, ng]; norm_num
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    rw [mul_left_comm 2, Finset.mul_sum]
    simp_rw [← nb]
    refine ih _ (Finset.erase_ssubset he) (Finset.mem_erase.mpr ⟨hed.symm,hd⟩) _ _ ?_
    intro z hz
    have hz' (j) : ‖(g*z) j‖ = Real.exp (r j) := by simp [hg, hz]
    rw [two_mul]
    apply le_trans _ (add_le_add (h z hz) (h _ hz'))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have calc1 :
        ∑ m ∈ s.erase e, mon m z * b m x =
          mon d g * ∑ m ∈ s, mon m z * a m x + ∑ m ∈ s, mon m (g*z) * a m x := by
      rw [Finset.sum_erase_eq_sub he, show b e x = 0 by simp [b, hge], mul_zero, sub_zero,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [mon_mul]; dsimp only [b]; ring
    rw [calc1]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul, ng, one_mul])
  · push Not at hs
    have : s = {d} := by ext; simp; exact ⟨hs _, by rintro rfl; exact hd⟩
    subst s
    let z : ν → ℂ := fun j => Real.exp (r j)
    have hz (j) : ‖z j‖ = Real.exp (r j) := by simp [z]
    have nz : ‖mon d z‖ = Real.exp (wt d r) := mon_radius (f := normHom) (x := z) hz d
    simpa [norm_mul, nz, Finset.mul_sum] using h z hz

variable [Fintype X]
def Controlled (σ : A →+* ℂ) (P : X → MvPolynomial ν A) (r : ν → ℝ) (M : ℝ) :=
  ∀ z, (∀ j, ‖z j‖ = exp (r j)) → anorm σ z P ≤ exp M

variable {σ : A →+* ℂ} {P : X → MvPolynomial ν A} {r : ν → ℝ} {M : ℝ}

lemma Controlled.pow (h : Controlled σ P r M) (n : ℕ) :
    Controlled σ (tpow P n) r (n*M) := by
  intro z hz
  rw [anorm_tpow,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (anorm_nonneg ..) (h z hz) n

lemma Controlled.cauchy (h : Controlled σ P r M) (d : ν →₀ ℕ) :
    ∑ x, ‖σ (coeff P d x)‖ ≤ exp (M - wt d r) := by
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
  let s := insert d (Finset.univ.biUnion fun x => (P x).support)
  have hs (x) : (P x).support ⊆ s := fun _ hx => Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hx⟩)
  apply cauchy_aux _ d s (Finset.mem_insert_self ..) _ (fun e x => σ (coeff P e x))
  intro z hz
  apply le_trans _ (h z hz)
  refine Finset.sum_le_sum fun x _ => le_of_eq ?_
  rw [expand (hs x), ← Finset.sum_attach s]
  rfl

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Portions adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/Gauss. Extraction at every sufficiently large power.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}


variable [Finite ν] {P : X → MvPolynomial ν A}

omit [Finite ν] [Finite X] in
private theorem eval_pow (f : MvPolynomial ν A →+* B) (n : ℕ) :
    f ∘ tpow P n = tpow (f ∘ P) n := by
  funext x; simp [tpow, tpi]

theorem overhead (P : X → MvPolynomial ν A) {c ε : ℝ}
    (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ D : Finset (ν →₀ ℕ),
      (∀ x, (tpow P n x).support ⊆ D) ∧ c * Real.log D.card ≤ n * ε := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite ν
  let m := Finset.univ.sup fun x => (P x).totalDegree
  let k : ℝ := Fintype.card ν
  have hl := (tendsto_log_linear m (by positivity)).const_mul (c*k)
  rw [mul_zero] at hl
  filter_upwards [eventually_gt_atTop (0:ℕ),hl.eventually_le_const hε] with n hn hl
  let D := Finset.univ.biUnion fun x => (tpow P n x).support
  refine ⟨D,fun x d hd => Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hd⟩, ?_⟩
  rcases D.eq_empty_or_nonempty with hd | hd
  · rw [hd, Finset.card_empty, Nat.cast_zero, Real.log_zero, mul_zero]; positivity
  have hcard : D.card ≤ (n*m+1)^Fintype.card ν := by
    apply MvPolynomial.Finsupp.card_le_of_degree_le
    intro d hd
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hd
    calc
      _ ≤ (tpow P n x).totalDegree := MvPolynomial.degree_le_totalDegree hx
      _ ≤ ∑ j, (P (x j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _j : Fin n, m := Finset.sum_le_sum fun j _ =>
        Finset.le_sup (f := fun y => (P y).totalDegree) (Finset.mem_univ (x j))
      _ = _ := by simp
  rw [← mul_div_assoc, mul_assoc, div_le_iff₀' (by positivity)] at hl
  apply le_trans _ hl
  apply mul_le_mul_of_nonneg_left _ hc
  unfold k
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hd.card_pos) (by exact_mod_cast hcard)

omit [Finite ν] in
private theorem expand_price (p : PriceAt B) (e : A →+* B) (z : ν → B)
    (w : ν → ℝ) (hz : ∀ j, p.av (z j) = Real.exp (-w j))
    (hn : MvPolynomial.eval₂Hom e z ∘ P ≠ 0)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {D : Finset (ν →₀ ℕ)} (hD : ∀ x, (P x).support ⊆ D) :
    ∃ d, coeff P d ≠ 0 ∧
      p.price.real L (MvPolynomial.eval₂Hom e z ∘ P) ≤
      p.price.real L (e ∘ coeff P d) - wt d w + Flat.width s * Real.log D.card := by
  have dec : MvPolynomial.eval₂Hom e z ∘ P =
      ∑ d : D, mon d.val z • (e ∘ coeff P d.val) := by
    funext x
    rw [Finset.sum_apply]
    exact expand (hD x) _ _
  rw [dec] at hn
  obtain ⟨d,hne,h⟩ := p.price.exists_term_real hs hL hn
  have hd : e ∘ coeff P d.val ≠ 0 := fun h => hne (by rw [h, smul_zero])
  have hz' : mon d.val z ≠ 0 := fun h => hne (by rw [h, zero_smul])
  rw [← dec, real_smul _ _ hz' hd, Fintype.card_coe,
    mon_radius (f := p.av) (w := -w) hz, Real.log_exp, map_neg] at h
  refine ⟨_, fun hh => hd (by rw [hh]; funext; exact map_zero _), ?_⟩
  rwa [sub_eq_neg_add]

variable {D : Finset (ν →₀ ℕ)} {n : ℕ}

lemma poly_pow (hp : Good a p) (L : Layout Plane X) (hn : P ≠ 0)
    (n : ℕ) (w : ν → ℝ) :
    poly a p (L.pow n) (tpow P n) w = n * poly a p L P w := by
  rw [poly,eval_pow,real_tpow _ _ (eval_ne (hp.inj w) hn)]
  rfl

lemma select (hp : Good a p) (hj : J.Nonempty) (hL : L.supp ⊆ ↑J)
    (hn : P ≠ 0) (w : ν → ℝ) (hD : ∀ x, (tpow P n x).support ⊆ D) :
    ∃ d, coeff (tpow P n) d ≠ 0 ∧
      n*poly a p L P w ≤ value a p (L.pow n) (coeff (tpow P n) d) - wt d w +
        Flat.width J * log D.card := by
  have hne : a.eval w ∘ tpow P n ≠ 0 := by rw [eval_pow]; exact tpow_ne_zero (eval_ne (hp.inj w) hn) n
  rw [← poly_pow hp L hn n w]
  exact expand_price (P:=tpow P n) (L:=L.pow n) p a.emb (a.x w) w (hp.generic.av_x w) hne hj ((L.supp_pow n).trans hL) hD

lemma coeff_bound (hp : Good a p) (hj : J.Nonempty) (hL : L.supp ⊆ ↑J)
    (hn : P ≠ 0) (w : ν → ℝ) (hD : ∀ x, (tpow P n x).support ⊆ D)
    (d : ν →₀ ℕ) : Low a p (L.pow n) (coeff (tpow P n) d)
      (n*poly a p L P w + wt d w + Flat.width J * log D.card) := by
  intro h
  rw [← poly_pow hp L hn n w,add_right_comm, value,← sub_le_iff_le_add]
  exact hp.lower w hj ((L.supp_pow n).trans hL) hD h

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
The coefficients of the undeformed tensor split by powers of the auxiliary indeterminate.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

def freeze : MvPolynomial (Option ν) A →+* MvPolynomial ν A :=
  (Polynomial.evalRingHom 1).comp (MvPolynomial.optionEquivLeft A ν).toRingHom

@[simp] lemma freeze_one (c : A) : freeze (ν:=ν) (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [freeze]

@[simp] lemma freeze_ind : freeze (A:=A) (ν:=ν) (MvPolynomial.X none) = 1 := by
  simp [freeze]

@[simp] lemma freeze_var (j : ν) :
    freeze (A:=A) (MvPolynomial.X (some j)) = MvPolynomial.X j := by simp [freeze]

lemma freeze_monomial (m : Option ν →₀ ℕ) (c : A) :
    freeze (MvPolynomial.monomial m c) = MvPolynomial.monomial m.some c := by
  simp [freeze,MvPolynomial.optionEquivLeft_monomial]

lemma freeze_coeff (Q : MvPolynomial (Option ν) A)
    {D : Finset (Option ν →₀ ℕ)} (hD : Q.support ⊆ D) (d : ν →₀ ℕ) :
    (freeze Q).coeff d = ∑ m ∈ D.filter (fun m => m.some = d), Q.coeff m := by
  have eq : Q = ∑ m ∈ D, MvPolynomial.monomial m (Q.coeff m) := by
    refine Q.as_sum.trans (Finset.sum_subset hD ?_)
    intro m _ hm
    rw [not_iff_not.mpr MvPolynomial.mem_support_iff,not_not] at hm
    rw [hm,map_zero]
  conv => lhs; rw [eq]
  simp only [map_sum,freeze_monomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,
    Finset.sum_filter]

omit [Finite X] in
lemma freeze_power {P : X → MvPolynomial ν A} {Q : X → MvPolynomial (Option ν) A}
    (h : ∀ x, freeze (Q x) = P x) (n : ℕ) (x : Fin n → X) :
    freeze (tpow Q n x) = tpow P n x := by
  simp [tpow,tpi,h]

omit [Finite X] in
lemma coeff_eq {P : X → MvPolynomial ν A} {Q : X → MvPolynomial (Option ν) A}
    (h : ∀ x, freeze (Q x) = P x) {n : ℕ} {D : Finset (Option ν →₀ ℕ)}
    (hD : ∀ x, (tpow Q n x).support ⊆ D) (d : ν →₀ ℕ) :
    coeff (tpow P n) d =
      ∑ m ∈ D.filter (fun m => m.some = d), coeff (tpow Q n) m := by
  funext x
  rw [Finset.sum_apply,coeff,← freeze_power h]
  exact freeze_coeff _ (hD x) d

def pad (w : ν → ℝ) (j : Option ν) := j.elim 0 w

lemma wt_pad (m : Option ν →₀ ℕ) (w : ν → ℝ) : wt m (pad w) = wt m.some w := by
  change m.sum (fun j k => (k:ℝ)*pad w j) = _
  rw [Finsupp.sum_option_index _ _ (by simp) (by simp [add_mul])]
  simp [pad,wt]

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
One denominator for all deformations and every tensor power.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Finite X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

lemma clear_family [CharZero A] [Algebra.IsAlgebraic ℚ A] (P : X → MvPolynomial ν A) :
    ∃ b : ℕ, 0 < b ∧ ∀ x, MvPolynomial.C (b:A) * P x ∈ intPoly ν A := by
  let _ : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  let _ : Algebra.IsAlgebraic ℤ A := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) x).restrictScalars ℤ⟩
  let _ := Fintype.ofFinite X
  let D := Finset.univ.biUnion (fun x => (P x).support.image (P x).coeff)
  obtain ⟨z,hz,hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ D
  refine ⟨z.natAbs,Int.natAbs_pos.mpr hz,fun x => ?_⟩
  rw [(P x).as_sum,Finset.mul_sum]
  refine (intPoly ν A).sum_mem fun d hd => ?_
  have h := hi _ (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_image_of_mem _ hd⟩)
  rw [zsmul_eq_mul] at h
  rw [MvPolynomial.C_mul_monomial,MvPolynomial.monomial_eq]
  refine (intPoly ν A).mul_mem (intPoly_C ?_)
    ((intPoly ν A).prod_mem fun j _ => (intPoly ν A).pow_mem (intPoly_X j) _)
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 z with h'|h'
  · rwa [abs_of_nonneg h']
  rw [abs_of_nonpos h',Int.cast_neg,neg_mul]
  exact h.neg

omit [Finite X] in
lemma clear_power {P : X → MvPolynomial ν A} {b : ℕ}
    (h : ∀ x, MvPolynomial.C (b:A) * P x ∈ intPoly ν A) (n : ℕ) (d : ν →₀ ℕ)
    (x : Fin n → X) : IsIntegral ℤ (((b^n:ℕ):A) * coeff (tpow P n) d x) := by
  rw [Nat.cast_pow,coeff,← MvPolynomial.coeff_C_mul]
  refine intPoly_coeff ?_ _
  have hx : MvPolynomial.C ((b:A)^n) * tpow P n x =
      ∏ j, (MvPolynomial.C (b:A) * P (x j)) := by
    simp [Finset.prod_mul_distrib,tpow,tpi]
  rw [hx]
  exact (intPoly ν A).prod_mem fun _ _ => h _

lemma clear_deformation [CharZero A] [Algebra.IsAlgebraic ℚ A]
    (Q : PlaceC K → X → MvPolynomial ν A) :
    ∃ b : ℕ, 0 < b ∧ ∀ τ x, MvPolynomial.C (b:A) * Q τ x ∈ intPoly ν A := by
  obtain ⟨b,hb,h⟩ := clear_family fun i : PlaceC K × X => Q i.1 i.2
  exact ⟨b,hb,fun τ x => h (τ,x)⟩

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Exponential bounds on sums of monomial coefficients and uniform control over all embeddings.
-/
noncomputable section
namespace OrderTriple.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith Filter Topology Real NumberField
open scoped Classical BigOperators
variable {A B K X ν : Type} [Field A] [Field B] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : PriceSystem i} {p : PriceAt B} {a : Arena A B}
  {L : Layout Plane X} {J : Finset Plane}

lemma uniform_control [CharZero A] [Algebra.IsAlgebraic ℚ A] (Q : X → MvPolynomial ν A) :
    ∃ c, ∀ σ : A →+* ℂ, Controlled σ Q 0 c := by
  obtain ⟨M,h⟩ := exists_arch (algebraMap ℚ A)
    (fun d : Σ x, (Q x).support => (Q d.1).coeff d.2)
  obtain ⟨c,hc⟩ := (Set.finite_range M).bddAbove
  refine ⟨c,fun σ z hz => ?_⟩
  refine le_trans ?_ ((h σ).trans (Real.exp_le_exp.mpr (hc ⟨_,rfl⟩)))
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [expand (P:=Q x) le_rfl]
  refine (norm_sum_le _ _).trans ?_
  simp [mon,Finsupp.prod,norm_prod,hz]

lemma family_control [CharZero A] [Algebra.IsAlgebraic ℚ A]
    (Q : PlaceC K → X → MvPolynomial ν A) :
    ∃ c, ∀ τ, ∀ σ : A →+* ℂ, Controlled σ (Q τ) 0 c := by
  choose M h using fun τ => uniform_control (Q τ)
  obtain ⟨c,hc⟩ := (Set.finite_range M).bddAbove
  exact ⟨c, fun τ σ z hz => (h τ σ z hz).trans (Real.exp_le_exp.mpr (hc ⟨_,rfl⟩))⟩

variable {n : ℕ} {D : Finset (ν →₀ ℕ)} {ε : ℝ}
structure Small (J : Finset Plane) (P : X → MvPolynomial ν A) (n : ℕ)
    (D : Finset (ν →₀ ℕ)) (ε : ℝ) : Prop where
  support : ∀ x, (tpow P n x).support ⊆ D
  log : Real.log D.card ≤ n*ε
  loss : Flat.width J * Real.log D.card ≤ n*ε

variable {P : X → MvPolynomial ν A}

lemma small_often [Finite ν] (J : Finset Plane) (P : X → MvPolynomial ν A) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ D, Small J P n D ε := by
  filter_upwards [overhead P (c:=max 1 (Flat.width J)) (le_max_of_le_left zero_le_one) he] with n h
  obtain ⟨D,hs,hl⟩ := h
  have hn : 0 ≤ Real.log D.card := by
    by_cases h : D.card = 0
    · simp [h]
    exact log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)
  exact ⟨D,hs,(le_mul_of_one_le_left hn (le_max_left ..)).trans hl,
    (mul_le_mul_of_nonneg_right (le_max_right ..) hn).trans hl⟩

lemma Small.exp_sum (h : Small J P n D ε) (σ : A →+* ℂ) {B : Finset (ν →₀ ℕ)}
    (hb : B ⊆ D) {α : ℝ} (hh : ∀ d ∈ B, (∑ x, ‖σ (coeff (tpow P n) d x)‖) ≤ exp (n*α)) :
    (∑ x, ‖σ ((∑ d ∈ B, coeff (tpow P n) d) x)‖) ≤ exp (n*(α+ε)) := by
  simp only [Finset.sum_apply,map_sum]
  refine le_trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _) ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_add,Real.exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (Finset.card_le_card hb)).trans
    ((le_exp_log _).trans (exp_le_exp.mpr h.log))) (by positivity)

end OrderTriple.Newton
end

/-
SPDX-License-Identifier: Apache-2.0
Finite Taylor polynomials recover every fixed exponential coefficient exactly.
-/
noncomputable section
namespace OrderTriple.Hermite
open Filter Topology MvPolynomial Real
open scoped Classical BigOperators
variable {ι R S : Type} [CommRing R] [CommRing S] [Fintype ι]
def taylor (a : ℚ →+* R) (p : MvPolynomial ι R) (m : ℕ) :=
  ∑ j ∈ Finset.range (m+1), C (a ((j.factorial : ℚ)⁻¹)) * p^j

omit [Fintype ι] in
lemma high_power {p : MvPolynomial ι R} (hp : constantCoeff p = 0) {m : ℕ} (k : ι →₀ ℕ)
    (h : k.degree < m) : AddMonoidAlgebra.coeff (p^m) k = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [pow_succ,MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun d hd => ?_
    rcases eq_or_ne d.2 0 with hz|hz
    · rw [hz,← constantCoeff_eq,hp,mul_zero]
    have h' := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hd)
    rw [map_add] at h'
    have hn := mt (Finsupp.degree_eq_zero_iff d.2).mp hz
    rw [ih d.1 (by omega),zero_mul]

omit [Fintype ι] in
lemma stabilized (a : ℚ →+* R) {p : MvPolynomial ι R} (hp : constantCoeff p = 0) (k : ι →₀ ℕ)
    {m : ℕ} (h : k.degree ≤ m) : AddMonoidAlgebra.coeff (taylor a p m) k = AddMonoidAlgebra.coeff (taylor a p k.degree) k := by
  unfold taylor
  rw [MvPolynomial.coeff_sum,MvPolynomial.coeff_sum]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun j hj hn => ?_).symm
  rw [coeff_C_mul,high_power hp k (by simp at hn; omega),mul_zero]

lemma inv_fact (a : ℚ →+* R) (j : ℕ) :
    a ((↑(j+1).factorial:ℚ)⁻¹) * ↑(j+1:ℕ) = a ((↑j.factorial:ℚ)⁻¹) := by
  rw [← map_natCast a (j+1),← map_mul, Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

omit [Fintype ι] in
lemma derivative (a : ℚ →+* R) (p : MvPolynomial ι R) (i : ι) (m : ℕ) :
    pderiv i (taylor a p (m+1)) = taylor a p m * pderiv i p := by
  rw [taylor,Finset.sum_range_succ',pow_zero,mul_one,map_add,pderiv_C,add_zero,map_sum,
    taylor,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_C_mul,pderiv_pow,Nat.succ_sub_one,← mul_assoc,← mul_assoc,
    ← map_natCast (C (σ:=ι) (R:=R)) (j+1),← map_mul,inv_fact]

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
The Gaussian generating polynomial specializes to the power array.
-/
noncomputable section
namespace OrderTriple.Hermite
open Filter Topology MvPolynomial Real
open scoped Classical BigOperators
variable {ι R S : Type} [CommRing R] [CommRing S] [Fintype ι]
def gen (y : ι → R) (Z : Matrix ι ι R) :=
  (∑ i, C (y i) * X i) + ∑ i, ∑ j, C (Z i j) * (X i * X j)

def entry (a : ℚ →+* R) (k : ι →₀ ℕ) (y : ι → R) (Z : Matrix ι ι R) :=
  (∏ i, ((k i).factorial:R)) * AddMonoidAlgebra.coeff (taylor a (gen y Z) k.degree) k

lemma constant_gen (y : ι → R) (Z : Matrix ι ι R) : constantCoeff (gen y Z) = 0 := by
  simp [gen]

lemma linear_deriv (y : ι → R) (i : ι) : pderiv i (gen y 0) = C (y i) := by
  simp [gen,pderiv_X,Pi.single_apply,mul_ite]

lemma step (a : ℚ →+* R) (k : ι →₀ ℕ) (y : ι → R) (i : ι) :
    entry a (k + Finsupp.single i 1) y 0 = entry a k y 0 * y i := by
  have hh : ∏ j, ((k + Finsupp.single i 1 : ι →₀ ℕ) j).factorial =
      (∏ j, (k j).factorial) * (k i + 1) := by
    rw [← Finset.prod_ite_eq' Finset.univ i (fun j => k j + 1) |>.trans (ite_eq_left (Finset.mem_univ i)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp [Nat.factorial_succ,mul_comm]
    simp [Ne.symm h]
  have hd := coeff_pderiv (i:=i) (taylor a (gen y 0) (k.degree+1)) k
  rw [derivative,linear_deriv,mul_comm,coeff_C_mul] at hd
  unfold entry
  rw [map_add Finsupp.degree,Finsupp.degree_single,← Nat.cast_prod,hh,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    mul_assoc,mul_comm (_+1:R),← hd,Nat.cast_prod]
  ring

lemma linear (a : ℚ →+* R) (k : ι →₀ ℕ) (y : ι → R) :
    entry a k y 0 = ∏ i, (y i)^(k i) := by
  induction k using Finsupp.induction₂ with
  | zero => simp [entry,taylor]
  | add_single i n k _ hnz ih =>
    clear hnz
    induction n with
    | zero => simpa
    | succ n hn =>
      rw [Finsupp.single_add,← add_assoc,step,hn]
      simp only [Finsupp.add_apply,pow_add,Finset.prod_mul_distrib,Finsupp.single_apply]
      simp [pow_ite]

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Base change and evaluation of the polynomial Hermite coefficient.
-/
noncomputable section
namespace OrderTriple.Hermite
open Filter Topology MvPolynomial Real
open scoped Classical BigOperators
variable {ι R S : Type} [CommRing R] [CommRing S] [Fintype ι]
lemma map_entry (f : R →+* S) (a : ℚ →+* R) (d : ℚ →+* S) (k : ι →₀ ℕ)
    (y : ι → R) (Z : Matrix ι ι R) :
    f (entry a k y Z) = entry d k (f ∘ y) (Z.map f) := by
  have he : f.comp a = d := Subsingleton.elim .. 
  have hc (x) : f (a x) = d x := DFunLike.congr_fun he x
  unfold entry
  rw [map_mul,← MvPolynomial.coeff_map]
  simp only [taylor,gen,map_prod,map_natCast,map_sum,map_add,map_mul,map_pow,map_C,map_X,hc,
    Function.comp_apply,Matrix.map_apply]

lemma eval_gen (y : ι → ℂ) (Z : Matrix ι ι ℂ) (z : ι → ℂ) :
    eval z (gen y Z) = (∑ i, y i * z i) + ∑ i, ∑ j, Z i j * (z i * z j) := by
  simp [gen]

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Cauchy's estimate for the formal exponential of a polynomial with zero constant term.
-/
noncomputable section
namespace OrderTriple.Hermite
open Filter Topology MvPolynomial Real
open scoped Classical BigOperators
variable {ι R S : Type} [CommRing R] [CommRing S] [Fintype ι]
open OAI.NumberTheory.Beal.Gauss
lemma uniform_exp (B δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ B →
      ‖∑ j ∈ Finset.range (m+1), z^j / j.factorial‖ ≤ exp z.re + δ := by
  have h := tendstoUniformlyOn_tsum_nat (f:=fun n (x : ℂ) => x^n / n.factorial)
    (s:={x : ℂ | ‖x‖ ≤ B}) (NormedSpace.expSeries_div_hasSum_exp B).summable
    (fun n x hx => by
      simp only [norm_div,norm_pow,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx n) (Nat.cast_nonneg _))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (Metric.tendstoUniformlyOn_iff.mp h δ hδ)] with m hm
  intro z hz
  have h' := hm z hz
  rw [(NormedSpace.expSeries_div_hasSum_exp z).tsum_eq,← Complex.exp_eq_exp_ℂ,dist_comm,
    dist_eq_norm] at h'
  exact le_trans (norm_le_norm_sub_add _ (Complex.exp z)) (by rw [Complex.norm_exp,add_comm]; gcongr)

omit [Fintype ι] in
lemma cauchy_exp (p : MvPolynomial ι ℂ) (hp : constantCoeff p = 0)
    (k : ι →₀ ℕ) (r : ι → ℝ) (M : ℝ) (h : ∀ z : ι → ℂ, (∀ j, ‖z j‖ = exp (r j)) →
        (eval z p).re ≤ M) :
    ‖AddMonoidAlgebra.coeff (taylor (algebraMap ℚ ℂ) p k.degree) k‖ ≤
      exp (M + log 2 - wt k r) := by
  let D := Set.pi Set.univ (fun i => Metric.closedBall (0:ℂ) (exp (r i)))
  have hc : IsCompact D := isCompact_univ_pi (fun i => isCompact_closedBall ..)
  obtain ⟨B,hB⟩ := (hc.image p.continuous_eval.norm).bddAbove
  obtain ⟨m,hm,hd⟩ := ((uniform_exp B (exp M) (exp_pos M)).and (eventually_ge_atTop k.degree)).exists
  have h' : Newton.Controlled (RingHom.id ℂ) (fun _ : Unit => taylor (algebraMap ℚ ℂ) p m)
      r (M + log 2) := by
    intro z hz
    have hb := hB (Set.mem_image_of_mem (fun z => ‖eval z p‖)
      (show z ∈ D from fun i _ => by simp [hz]))
    rw [anorm,Fintype.sum_unique,exp_add,exp_log (by norm_num),mul_two]
    change ‖eval z (taylor (algebraMap ℚ ℂ) p m)‖ ≤ _
    have e : eval z (taylor (algebraMap ℚ ℂ) p m) =
        ∑ j ∈ Finset.range (m+1), (eval z p)^j / j.factorial := by
      simp [taylor,div_eq_inv_mul]
    rw [e]
    exact (hm _ hb).trans (add_le_add_left (exp_le_exp.mpr (h z hz)) _)
  rw [← stabilized _ hp k hd]
  have hc' := h'.cauchy k
  rw [Fintype.sum_unique,RingHom.id_apply] at hc'
  exact hc'

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
An elementary logarithmic bound and the exact suppression charge for each index.
-/
noncomputable section
namespace OrderTriple.Hermite
open Filter Topology MvPolynomial Real
open scoped Classical BigOperators
variable {ι R S : Type} [CommRing R] [CommRing S] [Fintype ι]
open OAI.NumberTheory.Beal.PowerPrice

lemma fact_bound (k : ℕ) : log k.factorial ≤ k*(log k-1) + log k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_add,Nat.cast_one]
    by_cases h0 : k = 0
    · simp [h0]
    have h : 0 < (k:ℝ) := by positivity
    have hh := Real.log_le_sub_one_of_pos (show 0 < (k:ℝ)/(k+1) by positivity)
    rw [log_div h.ne' (by positivity)] at hh
    have hh' := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (k:ℝ)+1)
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at hh'
    linarith only [ih,hh']

def radius (r b : ℝ) (k : ℕ) := (log (b*r)+log k)/2

lemma radius_eq {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (k : ℕ) :
    exp (radius r b k)^2 / (b*r) ≤ (k:ℝ)+1 := by
  rw [radius,← Real.exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    exp_add,exp_log (mul_pos hb hr),mul_div_cancel_left₀ _ (mul_pos hb hr).ne']
  rcases Nat.eq_zero_or_pos k with h|h
  · simp [h]
  rw [exp_log (by positivity)]
  linarith

lemma factorial_debit {b : ℝ} (hb : 0 < b) (r : ℝ) {k N : ℕ} (hk : k < N) :
    log k.factorial + ((k:ℝ)+1)/2 - k*radius r b k - b*pen r b k ≤ 2 + log N := by
  have lh : log k ≤ log N := by
    rcases Nat.eq_zero_or_pos k with h|h
    · rw [h,Nat.cast_zero,log_zero]
      exact log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    exact log_le_log (by positivity) (by exact_mod_cast hk.le)
  have hp : (k:ℝ)*(log k - log (b*r) - 1) ≤ 2*b*pen r b k := by
    rw [pen,mul_div_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg k)
  unfold radius
  linarith only [fact_bound k,lh,hp]

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Penalized Hermite coefficients have logarithmic overhead in the power range.
-/
noncomputable section
namespace OrderTriple.Hermite
open Filter Topology MvPolynomial Real
open scoped Classical BigOperators
variable {ι R S : Type} [CommRing R] [CommRing S] [Fintype ι]
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
variable {b M : ℝ} {y : ι → ℂ} {Z : Matrix ι ι ℂ} {k : ι →₀ ℕ} {N : ℕ} {r : ι → ℝ}

def Major (y : ι → ℂ) (Z : Matrix ι ι ℂ) (r : ι → ℝ) (b M : ℝ) :=
  ∀ z : ι → ℂ, (eval z (gen y Z)).re ≤ b*M/2 + ∑ i, ‖z i‖^2 / (b*r i) / 2

lemma fact_sum (hb : 0 < b) (r : ι → ℝ) (hk : ∀ i, k i < N) :
    (∑ i, log (k i).factorial) + (∑ i, ((k i:ℝ)+1)/2) -
      Gauss.wt k (fun i => radius (r i) b (k i)) - b*(∑ i, pen (r i) b (k i))
      ≤ Fintype.card ι * (2 + log N) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => factorial_debit hb (r i) (hk i)
  have hw : Gauss.wt k (fun i => radius (r i) b (k i)) =
      ∑ i, (k i:ℝ) * radius (r i) b (k i) :=
    Finsupp.sum_fintype k (fun i n => (n:ℝ) * radius (r i) b (k i)) (by simp)
  rw [hw]
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,mul_add] using h

lemma scalar_fact (k : ι →₀ ℕ) :
    ‖∏ i, ((k i).factorial:ℂ)‖ = exp (∑ i, log (k i).factorial) := by
  rw [norm_prod,exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [exp_log (by positivity),Complex.norm_natCast]

lemma Major.bound (h : Major y Z r b M) (hb : 0 < b) (hr : ∀ i, 0 < r i)
    (hk : ∀ i, k i < N) :
    exp (-b*(∑ i, pen (r i) b (k i))) * ‖entry (algebraMap ℚ ℂ) k y Z‖ ≤
      exp (b*M/2 + Fintype.card ι * (2 + log N) + log 2) := by
  have hh : ∀ z : ι → ℂ, (∀ j, ‖z j‖ = exp (radius (r j) b (k j))) →
      (eval z (gen y Z)).re ≤ b*M/2 + ∑ i, ((k i:ℝ)+1)/2 := by
    intro z hz
    refine (h z).trans (add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _)
    rw [hz]
    exact div_le_div_of_nonneg_right (radius_eq (hr i) hb _) (by norm_num)
  rw [entry,norm_mul,scalar_fact]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (cauchy_exp _ (constant_gen y Z) k _ _ hh) (exp_pos _).le) (exp_pos _).le) ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [fact_sum hb r hk]

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Quadratic estimates in the complex symmetric matrix ball.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Complex Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {F G : Matrix ι ι ℂ}
    {x y w z : ι → ℂ}
def sq (x : ι → ℂ) : ℝ := (star x ⬝ᵥ x).re

lemma sq_sum (x : ι → ℂ) : sq x = ∑ i, ‖x i‖^2 := by
  unfold sq dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,star_def,mul_comm,mul_conj,ofReal_re,normSq_eq_norm_sq]

@[simp] lemma sq_zero : sq (0 : ι → ℂ) = 0 := by simp [sq]
@[simp] lemma sq_star (x : ι → ℂ) : sq (star x) = sq x := by simp [sq,dotProduct_comm x]
@[simp] lemma sq_neg (x : ι → ℂ) : sq (-x) = sq x := by simp [sq_sum]

lemma sq_nonneg (x : ι → ℂ) : 0 ≤ sq x := by rw [sq_sum]; positivity

lemma sq_eq (x : ι → ℂ) : sq x = 0 ↔ x = 0 := by
  rw [sq_sum,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg' (x i))]
  simp [funext_iff]
where
  sq_nonneg' (z : ℂ) : 0 ≤ ‖z‖^2 := by positivity

lemma cross_sym (x y : ι → ℂ) : (star x ⬝ᵥ y).re = (star y ⬝ᵥ x).re := by
  rw [Matrix.star_dotProduct,star_def,Complex.conj_re]

lemma sq_add (x y : ι → ℂ) : sq (x+y) = sq x + sq y + 2*(star x ⬝ᵥ y).re := by
  simp only [sq,star_add,add_dotProduct,dotProduct_add,add_re,cross_sym y x]
  ring

lemma sq_sub (x y : ι → ℂ) : sq (x-y) = sq x + sq y - 2*(star x ⬝ᵥ y).re := by
  rw [sub_eq_add_neg,sq_add,sq_neg,dotProduct_neg,neg_re]
  ring

lemma cs (x y : ι → ℂ) : 2*(x ⬝ᵥ y).re ≤ sq x + sq y := by
  have h := sq_nonneg (star x - y)
  rw [sq_sub,sq_star,star_star] at h
  linarith

lemma transp (M : Matrix ι ι ℂ) (x y : ι → ℂ) :
    x ⬝ᵥ M *ᵥ y = (Mᵀ *ᵥ x) ⬝ᵥ y := by rw [dotProduct_mulVec,mulVec_transpose]

structure Disk (F : Matrix ι ι ℂ) : Prop where
  symm (x y : ι → ℂ) : x ⬝ᵥ F *ᵥ y = y ⬝ᵥ F *ᵥ x
  strict (x : ι → ℂ) : x ≠ 0 → sq (F *ᵥ x) < sq x

lemma Disk.le (hf : Disk F) (x : ι → ℂ) : sq (F *ᵥ x) ≤ sq x := by
  by_cases h : x = 0
  · simp [h]
  exact (hf.strict _ h).le

lemma zero_disk : Disk (0 : Matrix ι ι ℂ) where
  symm x y := by simp
  strict x h := by simpa using lt_of_le_of_ne (sq_nonneg x) (Ne.symm (mt (sq_eq x).mp h))

def Generates (F : Matrix ι ι ℂ) (w x : ι → ℂ) := w = star x + F *ᵥ x

lemma Generates.max (hw : Generates F w x) (hf : Disk F) (z : ι → ℂ) :
    2*(z ⬝ᵥ w).re - (z ⬝ᵥ F *ᵥ z).re ≤ (x ⬝ᵥ w).re + sq z := by
  have h := cs (z-x) (-(F *ᵥ (z-x)))
  rw [sq_neg] at h
  have hh := h.trans (add_le_add_right (hf.le _) _)
  rw [sq_sub,mulVec_sub,dotProduct_neg,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    hf.symm z x,neg_re,sub_re,sub_re,sub_re,cross_sym z x] at hh
  rw [hw,dotProduct_add,dotProduct_add,add_re,add_re,dotProduct_comm z (star x),
    dotProduct_comm x (star x),hf.symm z x]
  change _ ≤ sq x + _ + _
  linarith only [hh]

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
A real symmetric orthogonal block matrix implements the Gaussian change of variables.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Complex Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {F G : Matrix ι ι ℂ}
    {x y w z : ι → ℂ}
variable [DecidableEq ι]

def RealEntries (M : Matrix ι ι ℂ) := ∀ i j, star (M i j) = M i j

omit [Fintype ι] [DecidableEq ι] in
lemma RealEntries.transp (h : RealEntries F) : RealEntries Fᵀ := fun i j => h j i

omit [DecidableEq ι] in
lemma RealEntries.mv (h : RealEntries F) (x : ι → ℂ) : star (F *ᵥ x) = F *ᵥ star x := by
  funext i
  simp only [Pi.star_apply,mulVec,dotProduct,star_sum,star_mul',h i]

structure Node (ι : Type) [Fintype ι] [DecidableEq ι] where
  C : Matrix ι ι ℂ
  T : Matrix ι ι ℂ
  D : Matrix ι ι ℂ
  rc : RealEntries C
  rt : RealEntries T
  rd : RealEntries D
  sc : Cᵀ = C
  sd : Dᵀ = D
  inv : IsUnit T
  iso : C*C + Tᵀ*T = 1
  matchD : C*Tᵀ = Tᵀ*D

namespace Node
variable (P : Node ι)

def left (y z : ι → ℂ) := P.C *ᵥ y + P.Tᵀ *ᵥ z
def right (y z : ι → ℂ) := P.T *ᵥ y - P.D *ᵥ z

lemma t_inj : Function.Injective P.Tᵀ.mulVec :=
  mulVec_injective_iff_isUnit.mpr (by rw [isUnit_iff_isUnit_det,det_transpose,← isUnit_iff_isUnit_det]; exact P.inv)

lemma swap (y z : ι → ℂ) : P.left (P.left y z) (P.right y z) = y := by
  simp only [left,right,mulVec_add,mulVec_sub,mulVec_mulVec,P.matchD]
  rw [add_add_sub_cancel,← add_mulVec,P.iso,one_mulVec]

lemma swap' (y z : ι → ℂ) : P.right (P.left y z) (P.right y z) = z := by
  have h := P.swap (P.left y z) (P.right y z)
  rw [P.swap y z] at h
  unfold left at h
  exact P.t_inj (add_left_cancel h)

lemma conj_left (y z : ι → ℂ) : star (P.left y z) = P.left (star y) (star z) := by
  rw [left,star_add,P.rc.mv,P.rt.transp.mv]; rfl

lemma conj_right (y z : ι → ℂ) : star (P.right y z) = P.right (star y) (star z) := by
  rw [right,star_sub,P.rt.mv,P.rd.mv]; rfl

lemma pair (y z a b : ι → ℂ) :
    a ⬝ᵥ P.left y z + b ⬝ᵥ P.right y z = y ⬝ᵥ P.left a b + z ⬝ᵥ P.right a b := by
  simp only [left,right,dotProduct_add,dotProduct_sub]
  rw [transp _ a y,P.sc,transp _ a z,transpose_transpose,transp _ b y,transp _ b z,P.sd,
    dotProduct_comm _ y,dotProduct_comm _ z,dotProduct_comm _ y,dotProduct_comm _ z]
  ring

lemma preserve (y z : ι → ℂ) :
    sq (P.left y z) + sq (P.right y z) = sq y + sq z := by
  unfold sq
  rw [← add_re,P.pair,← P.conj_left,← P.conj_right,P.swap,P.swap',dotProduct_comm y,dotProduct_comm z,add_re]

lemma c_le (y : ι → ℂ) : sq (P.C *ᵥ y) ≤ sq y := by
  have h := P.preserve y 0
  simp only [left,right,mulVec_zero,add_zero,sub_zero,sq_zero] at h
  exact le_of_le_of_eq (le_add_of_nonneg_right (sq_nonneg _)) h

end Node

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Strict contraction and symmetry of the new Gaussian covariance.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Complex Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {F G : Matrix ι ι ℂ}
    {x y w z : ι → ℂ}
variable [DecidableEq ι]
namespace Node
variable (P : Node ι)

def feedback (F : Matrix ι ι ℂ) := (1 + F * P.C)⁻¹
def output (F : Matrix ι ι ℂ) := P.D + P.T * P.feedback F * F * P.Tᵀ
def transmit (F : Matrix ι ι ℂ) (w : ι → ℂ) := P.T *ᵥ P.feedback F *ᵥ w

lemma invertible (h : Disk F) : IsUnit (1+F*P.C).det := by
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro u v huv
  have he : (1+F*P.C) *ᵥ (u-v) = 0 := by rw [mulVec_sub,huv,sub_self]
  rw [add_mulVec,one_mulVec,← mulVec_mulVec,add_comm,add_eq_zero_iff_eq_neg] at he
  by_cases h0 : P.C *ᵥ (u-v) = 0
  · rw [h0,mulVec_zero,eq_comm,neg_eq_zero,sub_eq_zero] at he
    exact he
  have hh := (h.strict _ h0).trans_le (P.c_le (u-v))
  rw [he,sq_neg] at hh
  exact (lt_irrefl _ hh).elim

lemma feedback_eq (h : Disk F) (w : ι → ℂ) :
    P.feedback F *ᵥ w + F *ᵥ P.C *ᵥ P.feedback F *ᵥ w = w := by
  have he := congrArg (fun A : Matrix ι ι ℂ => A *ᵥ w) (mul_nonsing_inv _ (P.invertible h))
  simpa only [← mulVec_mulVec,add_mulVec,one_mulVec,feedback] using he

lemma transmit_eq (h : Disk F) {y z : ι → ℂ} (hy : y + F *ᵥ P.left y z = w) :
    P.right y z + P.output F *ᵥ z = P.transmit F w := by
  have he : P.feedback F *ᵥ w = y + P.feedback F *ᵥ F *ᵥ P.Tᵀ *ᵥ z := by
    rw [← hy,left,mulVec_add F,← add_assoc] 
    have hl : P.feedback F *ᵥ (y + F *ᵥ P.C *ᵥ y) = y := by
      have hd := congrArg (fun A : Matrix ι ι ℂ => A *ᵥ y) (nonsing_inv_mul _ (P.invertible h))
      simpa only [← mulVec_mulVec,add_mulVec,one_mulVec,feedback] using hd
    rw [mulVec_add,hl]
  rw [transmit,he,right,output,add_mulVec,mulVec_add]
  simp only [← mulVec_mulVec]
  abel

lemma relation (h : Disk F) (z : ι → ℂ) :
    ∃ y, y = -(F *ᵥ P.left y z) ∧ P.right y z = -(P.output F *ᵥ z) := by
  let y := P.feedback F *ᵥ (-(F *ᵥ P.Tᵀ *ᵥ z))
  have he : y + F *ᵥ P.left y z = 0 := by
    rw [left,mulVec_add,← add_assoc,feedback_eq P h,neg_add_cancel]
  have hr := P.transmit_eq h he
  rw [transmit,mulVec_zero,mulVec_zero] at hr
  exact ⟨y,add_eq_zero_iff_eq_neg.mp he,add_eq_zero_iff_eq_neg.mp hr⟩

lemma disk (h : Disk F) : Disk (P.output F) where
  symm z b := by
    obtain ⟨y,hy,hr⟩ := P.relation h z
    obtain ⟨a,ha,ht⟩ := P.relation h b
    have hp := P.pair y z a b
    rw [hr,ht,show a ⬝ᵥ P.left y z = P.left y z ⬝ᵥ (-(F *ᵥ P.left a b)) by
           rw [dotProduct_comm,← ha],
         show y ⬝ᵥ P.left a b = P.left a b ⬝ᵥ (-(F *ᵥ P.left y z)) by rw [dotProduct_comm,← hy],
         dotProduct_neg,dotProduct_neg,dotProduct_neg,dotProduct_neg,h.symm] at hp
    exact (neg_inj.mp (add_left_cancel hp)).symm
  strict z hz := by
    obtain ⟨y,hy,hr⟩ := P.relation h z
    have hx : P.left y z ≠ 0 := by
      intro hx
      rw [hx,mulVec_zero,neg_zero] at hy
      rw [hy,left,mulVec_zero,zero_add] at hx
      exact hz (P.t_inj (hx.trans (mulVec_zero _).symm))
    have hp := P.preserve y z
    rw [hr,sq_neg,show sq y = sq (F *ᵥ P.left y z) from (congrArg sq hy).trans (sq_neg _)] at hp
    linarith only [hp,h.strict _ hx]

end Node

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Transport the maximizing vector and its quadratic value through one node.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Complex Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {F G : Matrix ι ι ℂ}
    {x y w z : ι → ℂ}
variable [DecidableEq ι]
namespace Node
variable (P : Node ι)

def shift (F : Matrix ι ι ℂ) (w : ι → ℂ) := w ⬝ᵥ P.C *ᵥ P.feedback F *ᵥ w

lemma solve (x : ι → ℂ) :
    ∃ z, P.left (star x) z = x ∧ P.right (star x) z = star z := by
  let z := (P.Tᵀ)⁻¹ *ᵥ (x - P.C *ᵥ star x)
  have hl : P.left (star x) z = x := by
    have hu := (isUnit_iff_isUnit_det _).mp P.inv
    rw [left,show P.Tᵀ *ᵥ z = x - P.C *ᵥ star x by
      unfold z; rw [mulVec_mulVec,mul_nonsing_inv _ (by rw [det_transpose]; exact hu),one_mulVec]]
    abel
  have h := P.swap (star x) z
  rw [hl] at h
  have hs := congrArg star hl
  rw [P.conj_left,star_star] at hs
  have hh := h.trans hs.symm
  unfold left at hh
  exact ⟨z,hl,P.t_inj (add_left_cancel hh)⟩

lemma balance (hf : Disk F) (hw : Generates F w x) (hl : P.left (star x) z = x) :
    z ⬝ᵥ P.transmit F w = x ⬝ᵥ w - P.shift F w := by
  let y := P.feedback F *ᵥ w
  have hy : y + F *ᵥ P.C *ᵥ y = w := P.feedback_eq hf w
  have hu : P.Tᵀ *ᵥ z = x - P.C *ᵥ star x := eq_sub_of_add_eq' hl
  have he : x ⬝ᵥ w = x ⬝ᵥ y + (P.C *ᵥ y) ⬝ᵥ F *ᵥ x := by
    rw [← hf.symm x (P.C *ᵥ y),← dotProduct_add,hy]
  have hs : P.shift F w = (P.C *ᵥ star x) ⬝ᵥ y + (P.C *ᵥ y) ⬝ᵥ F *ᵥ x := by
    change w ⬝ᵥ P.C *ᵥ y = _
    rw [hw,add_dotProduct,transp P.C,P.sc,dotProduct_comm (F *ᵥ x)]
  rw [transmit,transp,hu,sub_dotProduct,hs,he]
  unfold y
  ring

lemma squeeze (hf : Disk F) (hw : Generates F w x) :
    ∃ z, Generates (P.output F) (P.transmit F w) z ∧
      z ⬝ᵥ P.transmit F w = x ⬝ᵥ w - P.shift F w := by
  obtain ⟨z,hl,hr⟩ := P.solve x
  refine ⟨z,?_,P.balance hf hw hl⟩
  exact (P.transmit_eq (z:=z) (y:=star x) hf (by rw [hl]; exact hw.symm)).symm.trans
    (congrArg (· + P.output F *ᵥ z) hr)

end Node

def translated (F : Matrix ι ι ℂ) (w h : ι → ℂ) := w + h + F *ᵥ star h

def changeAt (F : Matrix ι ι ℂ) (w h : ι → ℂ) :=
  (star h ⬝ᵥ (w + translated F w h)).re

omit [DecidableEq ι] in
lemma move (hf : Disk F) (hw : Generates F w x) (h : ι → ℂ) :
    Generates F (translated F w h) (x + star h) ∧
    ((x + star h) ⬝ᵥ translated F w h).re = (x ⬝ᵥ w).re + changeAt F w h := by
  constructor
  · unfold Generates translated
    rw [hw,star_add,star_star,mulVec_add]
    abel
  rw [changeAt,add_dotProduct,dotProduct_add (star h),add_re,add_re,← add_assoc]
  congr 1
  rw [translated,dotProduct_add,dotProduct_add,add_re,add_re]
  have hs : (star h ⬝ᵥ w).re = (x ⬝ᵥ h).re + (x ⬝ᵥ F *ᵥ star h).re := by
    rw [hw,dotProduct_add,hf.symm (star h),add_re,star_dotProduct_star,star_def,conj_re]
  rw [hs]
  ring

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
The rotation, translation and symmetric contraction steps at a single cascade node.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Complex Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {F G : Matrix ι ι ℂ}
    {x y w z : ι → ℂ}
def Phase (z : ι → ℂ) := ∀ i, ‖z i‖ = 1

lemma Phase.sq_mul (h : Phase z) (x : ι → ℂ) : sq (z*x) = sq x := by
  simp [sq_sum,h _]

omit [Fintype ι] in
lemma Phase.inv (h : Phase z) (x : ι → ℂ) : z * (star z * x) = x := by
  funext i
  simp [← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,h _]

lemma swap_mul (z x y : ι → ℂ) : x ⬝ᵥ (z * y) = (z * x) ⬝ᵥ y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply]
  ring

variable [DecidableEq ι]
def spin (z : ι → ℂ) (F : Matrix ι ι ℂ) := diagonal z * F * diagonal z

lemma spin_apply (z : ι → ℂ) (F : Matrix ι ι ℂ) (x : ι → ℂ) :
    spin z F *ᵥ x = z * F.mulVec (z * x) := by
  rw [spin,← mulVec_mulVec,← mulVec_mulVec,show diagonal z *ᵥ x = z * x from
    funext (mulVec_diagonal z x)]
  exact funext (mulVec_diagonal z _)

lemma Disk.spin (hf : Disk F) (hz : Phase z) : Disk (Hermite.spin z F) where
  symm a b := by
    rw [spin_apply,spin_apply,swap_mul,swap_mul z b,hf.symm]
  strict a ha := by
    have h : z * a ≠ 0 := by
      intro h
      apply ha
      exact (sq_eq _).mp (by rw [← hz.sq_mul a,h,sq_zero])
    rw [spin_apply,hz.sq_mul]
    exact (hf.strict _ h).trans_eq (hz.sq_mul a)

lemma Generates.spin (hw : Generates F w x) (hz : Phase z) :
    Generates (Hermite.spin z F) (z * w) (star z * x) ∧
      (star z * x) ⬝ᵥ (z * w) = x ⬝ᵥ w := by
  constructor
  · unfold Generates
    rw [hw,mul_add,spin_apply,hz.inv,star_mul',star_star]
  rw [swap_mul,hz.inv]

namespace Node
variable (P : Node ι)
def delta (F : Matrix ι ι ℂ) (w h : ι → ℂ) :=
  star h ⬝ᵥ (w + translated F w h) - P.shift F (translated F w h)

lemma propagate (hf : Disk F) (hw : Generates F w x) (hz : Phase z) (h : ι → ℂ) :
    ∃ a, Generates (P.output (spin z F)) (P.transmit (spin z F) (translated (spin z F) (z*w) h)) a ∧
      (a ⬝ᵥ P.transmit (spin z F) (translated (spin z F) (z*w) h)).re =
        (x ⬝ᵥ w).re + (P.delta (spin z F) (z*w) h).re := by
  obtain ⟨hg,he⟩ := hw.spin hz
  obtain ⟨hg',he'⟩ := move (hf.spin hz) hg h
  obtain ⟨a,ha,hq⟩ := P.squeeze (hf.spin hz) hg'
  refine ⟨a,ha,?_⟩
  rw [hq,sub_re,he',he,delta,sub_re,changeAt]
  ring

lemma delta_zero (h : ι → ℂ) :
    (P.delta 0 0 h).re = sq h - (h ⬝ᵥ P.C *ᵥ h).re := by
  simp [delta,translated,shift,feedback,sq]

end Node

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Compact parameter estimates and simultaneous approximation of the matrix recursions.
-/
noncomputable section
namespace OrderTriple.Hermite
open Filter Topology Matrix
open scoped Classical BigOperators
variable {Ω ι ν A : Type} [CommRing A] [TopologicalSpace Ω] [CompactSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {f g : Ω → ℂ}
variable {Y : Type} [TopologicalSpace Y]
def Along (F : ℕ → Ω → Y) (f : Ω → Y) :=
  ∀ x : Ω, Tendsto (fun p : ℕ × Ω => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))

lemma uniform_of_local {J : Type} {l : Filter J} {P : J → Ω → Prop}
    (h : ∀ x, ∀ᶠ p : J × Ω in l ×ˢ 𝓝 x, P p.1 p.2) :
    ∀ᶠ j in l, ∀ x, P j x := by
  have hh : ∀ᶠ p : J × Ω in l ×ˢ 𝓝ˢ (Set.univ : Set Ω), P p.1 p.2 := by
    rw [isCompact_univ.prod_nhdsSet_eq_biSup]
    exact eventually_iSup.mpr (fun x => eventually_iSup.mpr fun _ => h x)
  rw [nhdsSet_univ,eventually_prod_iff] at hh
  obtain ⟨a,ha,b,hb,h'⟩ := hh
  exact ha.mono fun i hi x => h' hi (eventually_top.mp hb x)

lemma Along.uniform {F : ℕ → Ω → ℂ} (h : Along F f) (hc : Continuous f) :
    TendstoUniformly F f atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => uniform_of_local fun x => ?_
  exact (((hc.tendsto x).comp tendsto_snd).dist (h x)).eventually
    (gt_mem_nhds (by simpa using hε))

omit [CompactSpace Ω] in
lemma along_uniform {F : ℕ → Ω → ℂ} (h : TendstoUniformly F f atTop) (hc : Continuous f) :
    Along F f := by
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [tendsto_fst.eventually (Metric.tendstoUniformly_iff.mp h _ (half_pos hε)),
    tendsto_snd.eventually (Metric.tendsto_nhds.mp (hc.tendsto x) _ (half_pos hε))] with p hp hp'
  exact lt_of_le_of_lt (dist_triangle _ (f p.2) _) (by
    simpa [dist_comm,add_halves] using add_lt_add (hp p.2) hp')

def Approx (σ : A →+* ℂ) (v : Ω → ν → ℂ) (f : Ω → ℂ) :=
  Continuous f ∧ ∃ P : ℕ → MvPolynomial ν A,
    Along (fun n x => MvPolynomial.eval₂Hom σ (v x) (P n)) f

omit [CompactSpace Ω] in
lemma Approx.cont (h : Approx σ v f) : Continuous f := h.1

lemma Approx.close (h : Approx σ v f) {δ : ℝ} (hd : 0 < δ) :
    ∃ p : MvPolynomial ν A, ∀ x, dist (f x) (MvPolynomial.eval₂Hom σ (v x) p) < δ := by
  obtain ⟨hh,P,hP⟩ := h
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformly_iff.mp (hP.uniform hh) _ hd).exists
  exact ⟨P n,hn⟩

lemma approx_limit {F : ℕ → Ω → ℂ} (h : ∀ n, Approx σ v (F n))
    (hc : Continuous f) (hl : Along F f) : Approx σ v f := by
  let e (n : ℕ) := 1 / ((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P hP using fun n => (h n).close (show 0 < e n by unfold e; positivity)
  refine ⟨hc,P,fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [tendsto_fst.eventually (he.eventually (gt_mem_nhds (half_pos hε))),
    Metric.tendsto_nhds.mp (hl x) _ (half_pos hε)] with p hp hp'
  refine lt_of_le_of_lt (dist_triangle _ (F p.1 p.2) _) ?_
  rw [dist_comm _ (F p.1 p.2)]
  exact (add_lt_add ((hP _ _).trans hp) hp').trans_eq (add_halves ε)

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Closure of polynomial approximation under ring operations and the exponential.
-/
noncomputable section
namespace OrderTriple.Hermite
open Filter Topology Matrix
open scoped Classical BigOperators
variable {Ω ι ν A : Type} [CommRing A] [TopologicalSpace Ω] [CompactSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {f g : Ω → ℂ}
section
omit [CompactSpace Ω]

lemma approx_zero : Approx σ v (fun _ => 0) := by
  refine ⟨continuous_const,fun _ => 0,fun _ => ?_⟩
  simp only [map_zero]
  exact tendsto_const_nhds

lemma approx_one : Approx σ v (fun _ => 1) := by
  refine ⟨continuous_const,fun _ => 1,fun _ => ?_⟩
  simp only [map_one]
  exact tendsto_const_nhds

lemma approx_const (hd : DenseRange σ) (c : ℂ) : Approx σ v (fun _ => c) := by
  obtain ⟨u,hu,ha'⟩ := mem_closure_iff_seq_limit.mp (hd c)
  choose a ha using hu
  refine ⟨continuous_const,fun n => MvPolynomial.C (a n),fun _ => ?_⟩
  simp only [MvPolynomial.eval₂Hom_C]
  exact (ha'.congr' (Eventually.of_forall fun n => (ha n).symm)).comp tendsto_fst

lemma approx_var (hv : Continuous v) (i : ν) : Approx σ v (fun x => v x i) := by
  have hh := (continuous_apply i).comp hv
  refine ⟨hh,fun _ => MvPolynomial.X i,fun x => ?_⟩
  simp only [MvPolynomial.eval₂Hom_X']
  exact (hh.tendsto x).comp tendsto_snd

lemma Approx.add (h : Approx σ v f) (k : Approx σ v g) :
    Approx σ v (fun x => f x + g x) := by
  obtain ⟨hf,P,hP⟩ := h
  obtain ⟨hg,Q,hQ⟩ := k
  exact ⟨hf.add hg,fun n => P n + Q n,fun x => by simp only [map_add]; exact (hP x).add (hQ x)⟩

lemma Approx.neg (h : Approx σ v f) : Approx σ v (fun x => -f x) := by
  obtain ⟨hf,P,hP⟩ := h
  exact ⟨hf.neg,fun n => -P n,fun x => by simp only [map_neg]; exact (hP x).neg⟩

lemma Approx.sub (h : Approx σ v f) (k : Approx σ v g) :
    Approx σ v (fun x => f x - g x) := by simpa only [sub_eq_add_neg] using h.add k.neg

lemma Approx.mul (h : Approx σ v f) (k : Approx σ v g) :
    Approx σ v (fun x => f x * g x) := by
  obtain ⟨hf,P,hP⟩ := h
  obtain ⟨hg,Q,hQ⟩ := k
  exact ⟨hf.mul hg,fun n => P n * Q n,fun x => by simp only [map_mul]; exact (hP x).mul (hQ x)⟩

lemma Approx.pow (h : Approx σ v f) (k : ℕ) : Approx σ v (fun x => (f x)^k) := by
  obtain ⟨hf,P,hP⟩ := h
  exact ⟨hf.pow k,fun n => P n ^ k,fun x => by simp only [map_pow]; exact (hP x).pow k⟩

lemma approx_finset {a : ι → Ω → ℂ} (s : Finset ι) (h : ∀ i, Approx σ v (a i)) :
    Approx σ v (fun x => ∑ i ∈ s, a i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (approx_zero (σ:=σ) (v:=v))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma approx_sum [Fintype ι] {a : ι → Ω → ℂ} (h : ∀ i, Approx σ v (a i)) :
    Approx σ v (fun x => ∑ i, a i x) := approx_finset _ h

end
lemma Approx.exp (h : Approx σ v f) (hd : DenseRange σ) :
    Approx σ v (fun x => Complex.exp (f x)) := by
  let F (n : ℕ) (x : Ω) := ∑ i ∈ Finset.range n, (f x)^i / i.factorial
  refine approx_limit (F:=F) (fun n => ?_) (Complex.continuous_exp.comp h.cont)
    (along_uniform ?_ (Complex.continuous_exp.comp h.cont))
  · simp only [F,div_eq_mul_inv]
    exact approx_finset _ (fun i => (h.pow i).mul (approx_const hd _))
  rw [← tendstoUniformlyOn_univ,Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn h.cont.continuousOn
  refine tendstoUniformlyOn_tsum_nat (NormedSpace.expSeries_div_hasSum_exp B).summable ?_
  intro n x hx
  rw [norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x hx) n) (Nat.cast_nonneg _)

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform contraction on the Euclidean unit sphere, including an empty coordinate set.
-/
noncomputable section
namespace OrderTriple.Hermite
open Filter Topology Matrix
open scoped Classical BigOperators
variable {Ω ι ν A : Type} [CommRing A] [TopologicalSpace Ω] [CompactSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {f g : Ω → ℂ}
variable [Fintype ι]
lemma sq_cont : Continuous (sq : (ι → ℂ) → ℝ) := by
  simp_rw [show sq = (fun x : ι → ℂ => ∑ i, ‖x i‖^2) from funext sq_sum]
  fun_prop

lemma sq_smul (a : ℂ) (x : ι → ℂ) : sq (a • x) = ‖a‖^2 * sq x := by
  simp [sq_sum,mul_pow,Finset.mul_sum]

lemma component_le (x : ι → ℂ) (i : ι) : ‖x i‖^2 ≤ sq x := by
  rw [sq_sum]
  exact Finset.single_le_sum (f:=fun j => ‖x j‖^2) (fun _ _ => by positivity) (Finset.mem_univ i)

lemma compact_unit : IsCompact {x : ι → ℂ | sq x = 1} := by
  refine (isCompact_closedBall (0 : ι → ℂ) 1).of_isClosed_subset
    (isClosed_eq sq_cont continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h := (component_le x i).trans_eq (show sq x = 1 from hx)
  nlinarith

lemma unit_normed {x : ι → ℂ} (hx : x ≠ 0) :
    ∃ a : ℂ, 0 < ‖a‖^2 ∧ sq (a • x) = 1 := by
  have hs := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (mt (sq_eq x).mp hx))
  refine ⟨(↑(√(sq x)) : ℂ)⁻¹,by rw [norm_inv,Complex.norm_real,Real.norm_eq_abs]; positivity,?_⟩
  rw [sq_smul,norm_inv,inv_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr hs),Real.sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']

lemma decay {F : Ω → Matrix ι ι ℂ} (hc : Continuous F)
    (h : ∀ x, ∀ y : ι → ℂ, y ≠ 0 → sq (F x *ᵥ y) < sq y) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x y, sq (F x *ᵥ y) ≤ r*sq y := by
  let D := (Set.univ : Set Ω) ×ˢ {y : ι → ℂ | sq y = 1}
  have he : ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ p ∈ D, sq (F p.1 *ᵥ p.2) ≤ r := by
    rcases D.eq_empty_or_nonempty with hD | hD
    · exact ⟨0,le_rfl,zero_lt_one,by simp [hD]⟩
    obtain ⟨⟨x,y⟩,hy,ha⟩ := (isCompact_univ.prod compact_unit).exists_isMaxOn hD
      (sq_cont.comp ((hc.comp continuous_fst).matrix_mulVec continuous_snd)).continuousOn
    have hh : sq y = 1 := hy.2
    exact ⟨_,sq_nonneg _,(h x y (by intro ht; simp [ht] at hh)).trans_eq hh,
      fun _ hp => ha hp⟩
  obtain ⟨r,hr,hr',hs⟩ := he
  refine ⟨r,hr,hr',fun x y => ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨a,ha,hh⟩ := unit_normed hy
  have hu := hs (x,a • y) ⟨trivial,hh⟩
  change sq (F x *ᵥ (a • y)) ≤ r at hu
  rw [mulVec_smul,sq_smul] at hu
  rw [sq_smul] at hh
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_left_comm _ r,hh,mul_one]
  exact hu

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Polynomial approximation of vector and matrix functions on a compact set.
-/
noncomputable section
namespace OrderTriple.Hermite
open Filter Topology Matrix
open scoped Classical BigOperators
variable {Ω ι ν A : Type} [CommRing A] [TopologicalSpace Ω] [CompactSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {f g : Ω → ℂ}
variable [Fintype ι] {F G : Ω → Matrix ι ι ℂ} {u w : Ω → ι → ℂ}

def ApproxVec (σ : A →+* ℂ) (v : Ω → ν → ℂ) (w : Ω → ι → ℂ) :=
  ∀ i, Approx σ v (fun x => w x i)

def ApproxMat (σ : A →+* ℂ) (v : Ω → ν → ℂ) (F : Ω → Matrix ι ι ℂ) :=
  ∀ i j, Approx σ v (fun x => F x i j)

section
omit [CompactSpace Ω] [Fintype ι]

lemma approx_mat_const (hd : DenseRange σ) (M : Matrix ι ι ℂ) :
    ApproxMat σ v (fun _ => M) := fun _ _ => approx_const hd _

lemma approx_vec_const (hd : DenseRange σ) (y : ι → ℂ) :
    ApproxVec σ v (fun _ => y) := fun _ => approx_const hd _

lemma ApproxVec.cont (h : ApproxVec σ v w) : Continuous w := continuous_pi fun i => (h i).cont

lemma ApproxMat.cont (h : ApproxMat σ v F) : Continuous F := continuous_matrix fun i j => (h i j).cont

lemma ApproxMat.col (h : ApproxMat σ v F) (j : ι) : ApproxVec σ v (fun x i => F x i j) :=
  fun i => h i j

lemma ApproxMat.add (h : ApproxMat σ v F) (k : ApproxMat σ v G) :
    ApproxMat σ v (fun x => F x + G x) := fun i j => (h i j).add (k i j)

lemma ApproxMat.neg (h : ApproxMat σ v F) :
    ApproxMat σ v (fun x => -F x) := fun i j => (h i j).neg

lemma ApproxVec.add (h : ApproxVec σ v u) (k : ApproxVec σ v w) :
    ApproxVec σ v (fun x => u x + w x) := fun i => (h i).add (k i)

lemma ApproxVec.sub (h : ApproxVec σ v u) (k : ApproxVec σ v w) :
    ApproxVec σ v (fun x => u x - w x) := fun i => (h i).sub (k i)

lemma ApproxVec.mul (h : ApproxVec σ v u) (k : ApproxVec σ v w) :
    ApproxVec σ v (fun x => u x * w x) := fun i => (h i).mul (k i)

lemma ApproxVec.diag [DecidableEq ι] (h : ApproxVec σ v u) :
    ApproxMat σ v (fun x => diagonal (u x)) := by
  intro i j
  by_cases he : i = j
  · subst j; simp; exact h _
  simpa [he] using (approx_zero (σ:=σ) (v:=v))
end
omit [CompactSpace Ω] in
lemma ApproxVec.dot (h : ApproxVec σ v u) (k : ApproxVec σ v w) :
    Approx σ v (fun x => u x ⬝ᵥ w x) := approx_sum (fun i => (h i).mul (k i))

omit [CompactSpace Ω] in
lemma ApproxMat.mv (h : ApproxMat σ v F) (k : ApproxVec σ v w) :
    ApproxVec σ v (fun x => F x *ᵥ w x) :=
  fun i => approx_sum (fun j => (h i j).mul (k j))

omit [CompactSpace Ω] in
lemma ApproxMat.mul (h : ApproxMat σ v F) (k : ApproxMat σ v G) :
    ApproxMat σ v (fun x => F x * G x) :=
  fun i j => approx_sum (fun l => (h i l).mul (k l j))

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform polynomial approximation of a strict linear fixed point.
-/
noncomputable section
namespace OrderTriple.Hermite
open Filter Topology Matrix
open scoped Classical BigOperators
variable {Ω ι ν A : Type} [CommRing A] [TopologicalSpace Ω] [CompactSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {f g : Ω → ℂ}
variable [Fintype ι] {F G : Ω → Matrix ι ι ℂ} {u w : Ω → ι → ℂ}

def iterate (F : Ω → Matrix ι ι ℂ) (w : Ω → ι → ℂ) : ℕ → Ω → ι → ℂ
  | 0 => fun _ => 0
  | n+1 => fun x => w x - F x *ᵥ iterate F w n x

lemma approx_iterate (hF : ApproxMat σ v F) (hw : ApproxVec σ v w)
    (h : ∀ x, ∀ y : ι → ℂ, y ≠ 0 → sq (F x *ᵥ y) < sq y)
    (hc : Continuous u) (hu : ∀ x, u x + F x *ᵥ u x = w x) :
    ApproxVec σ v u := by
  have ha (n : ℕ) : ApproxVec σ v (iterate F w n) := by
    induction n with
    | zero => exact fun _ => approx_zero
    | succ n ih => exact hw.sub (hF.mv ih)
  obtain ⟨r,hr,hr',hd⟩ := decay hF.cont h
  obtain ⟨B,hB⟩ := (isCompact_univ.image (sq_cont.comp hc)).bddAbove
  have err (n : ℕ) (x : Ω) : sq (u x - iterate F w n x) ≤ r^n * B := by
    induction n with
    | zero =>
      simp only [iterate,sub_zero,pow_zero,one_mul]
      exact hB ⟨x,Set.mem_univ _,rfl⟩
    | succ n ih =>
      have e : u x - iterate F w (n+1) x = -(F x *ᵥ (u x - iterate F w n x)) := by
        simp only [iterate]
        rw [← hu,mulVec_sub]
        abel
      rw [e,sq_neg,pow_succ',mul_assoc]
      exact (hd x _).trans (mul_le_mul_of_nonneg_left ih hr)
  intro i
  have huc := (continuous_apply i).comp hc
  refine approx_limit (F:=fun n x => iterate F w n x i) (fun n => ha n i) huc
    (along_uniform (Metric.tendstoUniformly_iff.mpr ?_) huc)
  intro ε he
  have ht : Tendsto (fun n : ℕ => r^n*B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const B
  filter_upwards [ht.eventually (gt_mem_nhds (pow_pos he 2))] with n hn
  intro x
  have h' := (component_le _ i).trans_lt ((err n x).trans_lt hn)
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 he.le h'

variable [DecidableEq ι]
lemma ApproxMat.feedback (hF : ApproxMat σ v F) (hd : DenseRange σ) (h : ∀ x, Disk (F x))
    (P : Node ι) : ApproxMat σ v (fun x => P.feedback (F x)) := by
  have hc : Continuous (fun x => P.feedback (F x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hh : Continuous (fun x => 1 + F x * P.C) :=
      continuous_const.add (hF.cont.matrix_mul continuous_const)
    refine (continuousAt_matrix_inv _ ?_).comp (hh.continuousAt (x:=x))
    simp only [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (P.invertible (h x)).ne_zero
  intro i j
  let e : ι → ℂ := Pi.single j 1
  have hg := hF.mul (approx_mat_const hd P.C)
  have hs : ApproxVec σ v (fun x => P.feedback (F x) *ᵥ e) := by
    refine approx_iterate hg (approx_vec_const hd e) (fun x a ha => ?_)
      (hc.matrix_mulVec continuous_const) (fun x => ?_)
    · rw [← mulVec_mulVec]
      by_cases he : P.C *ᵥ a = 0
      · rw [he,mulVec_zero,sq_zero]
        exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (mt (sq_eq _).mp ha))
      exact ((h x).strict _ he).trans_le (P.c_le a)
    · rw [← mulVec_mulVec]
      exact P.feedback_eq (h x) e
  simpa [e,mulVec,dotProduct,Pi.single_apply] using hs i

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Stability of the quadratic bound under small perturbations of the Gaussian parameters.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Complex Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {F G : Matrix ι ι ℂ}
    {x y w z : ι → ℂ}
lemma ofReal_mul_re (t : ℝ) (z : ℂ) : ((t:ℂ) * z).re = t*z.re := by simp [Complex.mul_re]

def QBound (F : Matrix ι ι ℂ) (w : ι → ℂ) (M : ℝ) :=
  ∀ z, 2*(z ⬝ᵥ w).re - (z ⬝ᵥ F *ᵥ z).re ≤ M + sq z

lemma Generates.smul (h : Generates F w x) (t : ℝ) :
    Generates F ((t:ℂ) • w) ((t:ℂ) • x) := by
  rw [Generates,h,smul_add,star_smul,mulVec_smul]
  simp

def sphere (ι : Type) [Fintype ι] :=
  {p : ℝ × (ι → ℂ) | p.1^2 + sq p.2 = 1}

lemma sphere_compact : IsCompact (sphere ι) := by
  refine ((isCompact_closedBall (0:ℝ) 1).prod (isCompact_closedBall (0 : ι → ℂ) 1)).of_isClosed_subset
    (isClosed_eq ((continuous_fst.pow 2).add (sq_cont.comp continuous_snd)) continuous_const) ?_
  rintro ⟨t,z⟩ (h : t^2 + sq z = 1)
  simp only [Set.mem_prod,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,
    abs_le,pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨by constructor <;> nlinarith [sq_nonneg z],fun i => by nlinarith [component_le z i]⟩

def gap (F : Matrix ι ι ℂ) (w : ι → ℂ) (M t : ℝ) (z : ι → ℂ) :=
  t^2*M + sq z - (2*t*(z ⬝ᵥ w).re - (z ⬝ᵥ F *ᵥ z).re)

lemma gap_pos (hf : Disk F) (hw : Generates F w x) {M t : ℝ} (h : (x ⬝ᵥ w).re < M)
    (hs : t^2 + sq z = 1) : 0 < gap F w M t z := by
  unfold gap
  by_cases ht : t = 0
  · have hz : z ≠ 0 := by intro e; simp [e,ht] at hs
    have h' := cs z (-(F *ᵥ z))
    rw [sq_neg,dotProduct_neg,neg_re] at h'
    subst t
    linarith only [h',hf.strict z hz]
  have h' := (hw.smul t).max hf z
  rw [dotProduct_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    ofReal_mul_re,ofReal_mul_re,ofReal_mul_re] at h'
  linarith only [h',mul_lt_mul_of_pos_left h (sq_pos_of_ne_zero ht)]

lemma of_gap {M : ℝ} (h : ∀ p ∈ sphere ι, 0 < gap F w M p.1 p.2) :
    QBound F w M := by
  intro z
  have hs : 0 < 1+sq z := by linarith [sq_nonneg z]
  let t : ℝ := (√(1+sq z))⁻¹
  have ht : t^2 * (1+sq z) = 1 := by
    unfold t
    rw [inv_pow,Real.sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']
  have he := sq_smul (t:ℂ) z
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  have h' := h (t,(t:ℂ) • z) (show t^2 + sq ((t:ℂ) • z) = 1 by rw [he]; linarith only [ht])
  change 0 < gap F w M t ((t:ℂ) • z) at h'
  rw [gap,he,mulVec_smul,smul_dotProduct,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,ofReal_mul_re,ofReal_mul_re,ofReal_mul_re] at h'
  apply (mul_le_mul_iff_right₀ (show 0 < t^2 by unfold t; positivity)).mp
  linarith only [h']

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
A strict allowance on the quadratic energy gives an open neighborhood of usable parameters.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Complex Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {F G : Matrix ι ι ℂ}
    {x y w z : ι → ℂ}
lemma nearby (hf : Disk F) (hw : Generates F w x) {M : ℝ} (h : (x ⬝ᵥ w).re < M) :
    ∀ᶠ p : (Matrix ι ι ℂ × (ι → ℂ)) × ℝ in 𝓝 ((F,w),M), QBound p.1.1 p.1.2 p.2 := by
  refine (sphere_compact.eventually_forall_of_forall_eventually
    (P:=fun (u : (Matrix ι ι ℂ × (ι → ℂ)) × ℝ) (p : ℝ × (ι → ℂ)) =>
      0 < gap u.1.1 u.1.2 u.2 p.1 p.2) ?_).mono (fun _ hh => of_gap hh)
  intro p hp
  let f (q : ((Matrix ι ι ℂ × (ι → ℂ)) × ℝ) × ℝ × (ι → ℂ)) :=
    gap q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2
  have hc : Continuous f := by
    unfold f gap
    have ht : Continuous (fun q : ((Matrix ι ι ℂ × (ι → ℂ)) × ℝ) × ℝ × (ι → ℂ) => q.2.1) := by fun_prop
    have hz : Continuous (fun q : ((Matrix ι ι ℂ × (ι → ℂ)) × ℝ) × ℝ × (ι → ℂ) => q.2.2) := by fun_prop
    refine (((ht.pow 2).mul (continuous_snd.comp continuous_fst)).add (sq_cont.comp hz)).sub ?_
    exact ((continuous_const.mul ht).mul (continuous_re.comp (hz.dotProduct (continuous_snd.comp (continuous_fst.comp continuous_fst))))).sub
      (continuous_re.comp (hz.dotProduct ((continuous_fst.comp (continuous_fst.comp continuous_fst)).matrix_mulVec hz)))
  exact (hc.tendsto (((F,w),M),p)).eventually
    (lt_mem_nhds (gap_pos hf hw h (z:=p.2) (t:=p.1) hp))

lemma nearby_bound {J : Type} {l : Filter J} {A : J → Matrix ι ι ℂ} {B : J → ι → ℂ}
    {m : J → ℝ} {M : ℝ} (hf : Disk F) (hw : Generates F w x) (h : (x ⬝ᵥ w).re < M)
    (hA : Tendsto A l (𝓝 F)) (hB : Tendsto B l (𝓝 w)) (hm : Tendsto m l (𝓝 M)) :
    ∀ᶠ i in l, QBound (A i) (B i) (m i) :=
  ((hA.prodMk_nhds hB).prodMk_nhds hm).eventually (nearby hf hw h)

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Rescale the quadratic estimate at arbitrary positive penalty weights.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Complex Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {F G : Matrix ι ι ℂ}
    {x y w z : ι → ℂ}
def scaledVec (s : ι → ℝ) (w : ι → ℂ) := fun i => (s i:ℂ) * w i
def scaledMat (s : ι → ℝ) (F : Matrix ι ι ℂ) (b : ℝ) : Matrix ι ι ℂ :=
  .of fun i j => -(s i:ℂ) * s j * F i j / (2*b)

lemma scale_identity {b : ℝ} (hb : 0 < b) (s : ι → ℝ) (F : Matrix ι ι ℂ)
    (w z : ι → ℂ) :
    let u := scaledVec (s / fun _ => b) z
    MvPolynomial.eval z (gen (scaledVec s w) (scaledMat s F b)) =
      (↑b:ℂ) * (u ⬝ᵥ w) - (↑(b/2):ℂ) * (u ⬝ᵥ F *ᵥ u) := by
  dsimp only
  rw [eval_gen,sub_eq_add_neg,← neg_mul]
  simp only [dotProduct,mulVec,scaledVec,scaledMat,of_apply,Pi.div_apply,Complex.ofReal_div,
    Complex.ofReal_ofNat,Finset.mul_sum]
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  refine congrArg₂ (·+·) ?_ ?_
  · exact Finset.sum_congr rfl fun i _ => by field_simp [hb']
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field_simp [hb']

lemma QBound.major {s r : ι → ℝ} {M b : ℝ} (h : QBound F w M)
    (hb : 0 < b) (hr : ∀ i, r i * s i ^ 2 = 1) :
    Major (scaledVec s w) (scaledMat s F b) r b M := by
  intro z
  let u := scaledVec (s / fun _ => b) z
  have hs : ∑ i, ‖z i‖^2 / (b*r i) / 2 = b/2 * sq u := by
    rw [sq_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : r i ≠ 0 := fun e => by simpa [e] using hr i
    simp only [u,scaledVec,Pi.div_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      mul_pow,div_pow]
    field_simp
    linear_combination -(‖z i‖ ^ 2) * hr i
  rw [scale_identity hb,sub_re,ofReal_mul_re,ofReal_mul_re,hs]
  linarith only [mul_le_mul_of_nonneg_left (h u) hb.le]

end OrderTriple.Hermite
end
