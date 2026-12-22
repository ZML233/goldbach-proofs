import Mathlib
import Conjectures.Erdos.P436.C41Rows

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

-- Chowla.Transport.Affine
/-! # The induced affine action in one homogeneous quotient

The leading coefficient scales by pᵏ and all translated higher terms
already lie in the next subgroup. This eliminates the need to bound
off-diagonal maps between different quotient bases. -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.Transport

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L s}

def affineSub (p b : ℕ) (i : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C (b:ℚ) + MvPolynomial.C (p:ℚ) * MvPolynomial.X i

lemma affine_degree (p b : ℕ) (i : Unit) :
    affineSub p b i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ _ _
  · simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (fun _ : Unit => 1) 0 (p:ℚ)) (weightedSupportLE_X _ i)

def progression (F : NilpotentLieFiltration L s) : Action (Orbit F) :=
  fun p b => F.polynomialOrbitSubstitute (affineSub p b) (affine_degree p b)

lemma progression_eval (p : ℕ) (b : Fin p) (g : Orbit F) (n : ℤ) :
    F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) (progression F p b g) =
      F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => b.val+p*n) g := by
  apply F.polynomialOrbitSubstitute_eval
  intro i
  simp [affineSub]

lemma progression_log (p : ℕ) (b : Fin p) (g : Orbit F) :
    (progression F p b g).log =
      weightedDilation (fun _ : Unit => 1) (p:ℚ)
        (translate (fun _ => (b.val:ℚ)) g.log) := by
  rw [progression, F.polynomialOrbitSubstitute_log]
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro x
  rw [map_sub, eval_substitute, eval_weightedDilation, eval_translate]
  simp [affineSub, add_comm]

theorem translated_lower (a : Unit →₀ ℕ) (b : ℚ) (g : Poly L)
    (W : Submodule ℚ L) (h : ∀ β, deg a < deg β → coefficients g β ∈ W) :
    coefficients (translate (fun _ => b) g - g) a ∈ W := by
  rw [coefficients_translate_sub]
  apply Submodule.sum_mem
  intro β _
  by_cases hz : (polynomialTranslate (fun _ : Unit => b) (MvPolynomial.monomial β 1)
      - MvPolynomial.monomial β 1).coeff a = 0
  · rw [hz, zero_smul]
    exact W.zero_mem
  apply W.smul_mem
  exact h _ ((polynomialTranslate_monomial_bounds (fun _ => b) (fun _ : Unit => 1)
    (fun _ => by decide) β).2 (MvPolynomial.mem_support_iff.mpr hz))

namespace Target
variable (A : Target F)

theorem progression_mem (t k p : ℕ) (b : Fin p) (g : Orbit F)
    (hg : g ∈ A.flag t k) : progression F p b g ∈ A.flag t k := by
  apply A.mem_flag.mpr
  intro a
  rw [progression_log, coefficients_weightedDilation]
  apply Submodule.smul_mem
  have h := translated_lower a b.val g.log (A.cut t k (deg a))
    (fun β hb => A.nested _ _ hb.le (A.mem_flag.mp hg β))
  rw [map_sub, Finsupp.sub_apply] at h
  simpa only [sub_add_cancel] using (A.cut t k (deg a)).add_mem h (A.mem_flag.mp hg a)

theorem homogeneous (t k p : ℕ) (b : Fin p) (g : Orbit F)
    (hg : g ∈ A.flag t (k+1)) :
    coefficients (progression F p b g).log (monoIndex k) -
      (p:ℚ)^k • coefficients g.log (monoIndex k) ∈ A.cut t k k := by
  have h := translated_lower (monoIndex k) b.val g.log (A.cut t k k)
    (fun β hb => A.higher (by simpa only [deg_monoIndex] using hb) t (A.mem_flag.mp hg β))
  rw [map_sub, Finsupp.sub_apply] at h
  rw [progression_log, coefficients_weightedDilation,
    show Finsupp.weight (fun _ : Unit => (1:ℕ)) (monoIndex k) = k from deg_monoIndex k,
    ← smul_sub]
  exact (A.cut t k k).smul_mem _ h

end Target
end Chowla.Transport
end
end

-- Chowla.Transport.Quotient
/-! # A homogeneous Lie quotient as an exact transport layer -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s t k : ℕ}
  {F : NilpotentLieFiltration L s} {A : Target F}

structure QuotientChart (A : Target F) (t k : ℕ) (ι : Type*) where
  read : L →ₗ[ℚ] (ι → ℝ)
  write : (ι → ℝ) →ₗ[ℚ] L
  ker : ∀ x ∈ A.cut t (k+1) k, read x = 0 ↔ x ∈ A.cut t k k
  mem : ∀ x, write x ∈ A.cut t (k+1) k
  split : ∀ x, read (write x) = x

namespace QuotientChart

variable (C : QuotientChart A t k ι)

def project (g : Orbit F) : ι → ℝ := C.read (coefficients g.log (monoIndex k))

def embed (x : ι → ℝ) : Orbit F :=
  NilpotentLieFiltration.polynomialOrbitOfLog
    (monomial (R := ℚ) (monoIndex k) (C.write x))
    ((F.mem_adaptedSubmodule _ _).mp (F.monomial_mem_adaptedSubmodule _ _
      (by
        rw [show Finsupp.weight (fun _ : Unit => (1:ℕ)) (monoIndex k) = k from deg_monoIndex k]
        exact A.ambient _ _ _ (C.mem x))))

lemma log_embed (x : ι → ℝ) :
    (C.embed x).log = monomial (R := ℚ) (monoIndex k) (C.write x) := rfl

lemma embed_mem (x : ι → ℝ) : C.embed x ∈ A.flag t (k+1) := by
  change (C.embed x).log ∈ polySpace (A.cut t (k+1))
  rw [C.log_embed]
  exact mono_mem _ (by rw [deg_monoIndex]; exact C.mem _)

lemma split_orbit (x : ι → ℝ) : C.project (C.embed x) = x := by
  rw [project, C.log_embed, coefficients_monomial, Finsupp.single_eq_same, C.split]

lemma vanish {x : L} (hx : x ∈ A.cut t k k) : C.read x = 0 :=
  (C.ker x (A.down _ _ _ hx)).mpr hx

lemma mul {g h : Orbit F} (hs : 1 ≤ s) (hg : g ∈ A.flag t (k+1))
    (hh : h ∈ A.flag t (k+1)) :
    C.project (g*h) = C.project g + C.project h := by
  have hz := A.flag_bch hs hg hh (monoIndex k)
  rw [deg_monoIndex] at hz
  have he := C.vanish hz
  simp only [map_sub, Finsupp.sub_apply, map_add, Finsupp.add_apply, sub_eq_zero] at he
  exact he

lemma kernel {g : Orbit F} (hg : g ∈ A.flag t (k+1)) :
    C.project g = 0 ↔ g ∈ A.flag t k := by
  rw [project, A.flag_kernel hg]
  exact C.ker _ (by simpa only [deg_monoIndex] using A.mem_flag.mp hg (monoIndex k))

def layer (hs : 1 ≤ s) : Layer (A.flag t (k+1)) (A.flag t k) ι where
  proj := C.project
  lift := C.embed
  mul _ hg _ hh := C.mul hs hg hh
  kernel _ hg := C.kernel hg
  mem := C.embed_mem
  split := C.split_orbit

lemma affine {g : Orbit F} (hg : g ∈ A.flag t (k+1)) (p : ℕ) (b : Fin p) :
    C.project (progression F p b g) = (p:ℝ)^k • C.project g := by
  have hz := C.vanish (A.homogeneous t k p b g hg)
  rw [map_sub, map_smul, sub_eq_zero] at hz
  unfold project
  rw [hz]
  ext i
  simp only [Pi.smul_apply, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, smul_eq_mul]

variable [Fintype ι]

theorem grade_action (hs : 1 ≤ s) (p : ℕ) (b : Fin p) :
    ∃ f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), Triangle (fun _ => k) p 1 0 f ∧
      ∀ g ∈ A.flag t (k+1), (C.layer hs).proj (progression F p b g) =
        f ((C.layer hs).proj g) := by
  refine ⟨(p:ℝ)^k • (LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)), ⟨fun i => ?_⟩, ?_⟩
  swap
  · intro g hg
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    exact C.affine hg p b
  refine ⟨fun _ => 0, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i
    rw [mul_zero]
    exact Whole.zero
  · intro i
    simp
  · intro x
    simp

end QuotientChart
end Chowla.Transport
end
end

-- Chowla.Transport.Chain
/-! # Transport down the full filtered trajectory group

The chain uses s(s+1) homogeneous quotients, including trivial ones.
Their number is independent of dimension. The exceptional budget is the
number of internal nodes times the single-step loss. -/

noncomputable section
noncomputable section
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport

variable {G : Type*} [Group G] {L : Action G} {B U V : Subgroup G}
    {loc loc' out : Bound G} {P T c c' m m' : ℕ}

theorem Step.mono (h : Step L B U V loc loc' out P T c m)
    (hc : c ≤ c') (hm : m ≤ m') : Step L B U V loc loc' out P T c' m' := by
  intro g hg
  obtain ⟨E, he, ht, S, hs, hS, hh⟩ := h g hg
  exact ⟨E, he, ht.trans (Nat.mul_le_mul_right _ hc), S, hs.trans hm, hS, hh⟩

def nodes (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + m * nodes m n

lemma nodes_le (m n : ℕ) : nodes m n ≤ (m+1)^n := by
  induction n with
  | zero => simp [nodes]
  | succ n ih =>
    rw [nodes, pow_succ]
    have h1 : 0 < (m+1)^n := by positivity
    nlinarith only [Nat.mul_le_mul_left m ih, show 1 ≤ (m+1)^n from h1]

variable {M : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    {F : NilpotentLieFiltration M s}

def remaining (s t k : ℕ) := (s-t)*(s+1)+k
def length (s : ℕ) := s*(s+1)

namespace Target

variable (A : Target F)

lemma flag_pad {t : ℕ} (ht : t ≤ s) : A.flag t (t+1) = A.flag t (s+1) := by
  ext g
  rw [A.mem_flag, A.mem_flag]
  have h (j : ℕ) : index t (t+1) j = index t (s+1) j := by
    unfold index
    split_ifs <;> omega
  simp only [cut, h]

variable {locs piece outer : ℕ → Bound (Orbit F)}

theorem chain (hs : 1 ≤ s)
    (hstep : ∀ t k, 1 ≤ t → t ≤ s → k ≤ s →
      Step (progression F) A.group (A.flag t (k+1)) (A.flag t k)
        (locs (remaining s t k + 1)) (locs (remaining s t k))
        (piece (remaining s t k)) P T c m)
    (hbase : outer 0 1 1)
    (hprod : ∀ n, n < length s → ∀ a r a' r', piece n a r → outer n a' r' →
      outer (n+1) (a*a') (r'*r)) :
    Factor (progression F) A.group ⊤ (locs (length s)) (outer (length s))
      P T (c * nodes m (length s)) (m^(length s)) := by
  let goal (n : ℕ) (W : Subgroup (Orbit F)) := Factor (progression F) A.group W
    (locs n) (outer n) P T (c * nodes m n) (m^n)
  have aux (n t k : ℕ) (ht : 1 ≤ t) (ht' : t ≤ s) (hk : k ≤ s+1)
      (hn : n = remaining s t k) : goal n (A.flag t k) := by
    induction n generalizing t k with
    | zero =>
      have hz : k = 0 := by unfold remaining at hn; omega
      have ht0 : t = s := by
        by_contra hne
        have : 0 < (s-t) * (s+1) := Nat.mul_pos (by omega) (by omega)
        unfold remaining at hn
        omega
      subst t
      subst k
      unfold goal
      rw [nodes, mul_zero, pow_zero]
      exact Factor.terminal _ _ _ _ _ hbase
    | succ n ih =>
      have inner (t k : ℕ) (ht : 1 ≤ t) (ht' : t ≤ s) (hk : k ≤ s)
          (hn : n = remaining s t k) : goal (n+1) (A.flag t (k+1)) := by
        have hsmall : n < length s := by
          have h : (s-t)*(s+1) + (s+1) ≤ s*(s+1) := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ (by omega)
          unfold remaining at hn
          unfold length
          omega
        have htail := ih t k ht ht' (by omega) hn
        have h := hstep t k ht ht' hk
        rw [← hn] at h
        unfold goal at htail ⊢
        rw [nodes, pow_succ', show c*(1 + m * nodes m n) =
            c + m * (c * nodes m n) by ring]
        exact h.compose htail (hprod n hsmall)
      cases k with
      | succ k => exact inner t k ht ht' (by omega) (Nat.succ.inj hn)
      | zero =>
        have hlt : t < s := by
          by_contra! he
          rw [remaining, Nat.sub_eq_zero_of_le he, zero_mul] at hn
          omega
        rw [A.flag_transition, A.flag_pad hlt]
        apply inner (t+1) s (by omega) hlt le_rfl
        unfold remaining at hn ⊢
        rw [show s-t = (s-(t+1))+1 by omega, Nat.succ_mul] at hn
        omega
  have hz : length s = remaining s 1 (s+1) := by
    unfold length remaining
    rw [← Nat.succ_mul, ← Nat.add_one, Nat.sub_add_cancel hs]
  have hf := aux (length s) 1 (s+1) le_rfl hs le_rfl hz
  rw [← A.flag_pad hs, A.flag_start] at hf
  exact hf

end Target
end Chowla.Transport
end
end

-- Chowla.Transport.Coordinates
/-! # Homogeneous coordinates on one realified quotient -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Transport

section

variable {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis κ ℝ V) (w : κ → ℕ)

abbrev Active (w : κ → ℕ) := {i : κ // w i = 1}

def extract : V →ₗ[ℝ] (Active w → ℝ) := LinearMap.pi (fun i => b.coord i.val)

lemma extract_apply (x : V) (i : Active w) :
    extract b w x i = b.repr x i.val := rfl

lemma extract_ker {x : V} (hx : x ∈ Submodule.span ℝ (b '' {i | 0 < w i})) :
    extract b w x = 0 ↔ x ∈ Submodule.span ℝ (b '' {i | 1 < w i}) := by
  classical
  rw [b.mem_span_image] at hx ⊢
  constructor
  · intro h i hi
    have hpos : 0 < w i := hx hi
    change 1 < w i
    by_contra! hn
    exact (Finsupp.mem_support_iff.mp hi) (congrFun h ⟨i, by omega⟩)
  · intro h
    funext i
    change b.repr x i.val = 0
    by_contra hi
    have hlt : 1 < w i.val := h (Finsupp.mem_support_iff.mpr hi)
    exact (ne_of_gt hlt) i.property

variable [Fintype κ]

def insertCoord : (Active w → ℝ) →ₗ[ℝ] V where
  toFun z := ∑ i, z i • b i.val
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

lemma insertCoord_mem (z : Active w → ℝ) :
    insertCoord b w z ∈ Submodule.span ℝ (b '' {i | 0 < w i}) := by
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨i.val, show 0 < w i.val by rw [i.property]; decide, rfl⟩)

lemma extract_insertCoord (z : Active w → ℝ) : extract b w (insertCoord b w z) = z := by
  classical
  funext j
  change b.repr (∑ i, z i • b i.val) j.val = z j
  simp [map_sum, Finsupp.finsetSum_apply, Basis.repr_self,
    Finsupp.single_apply, Subtype.val_inj]

end

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {A : Target F} {e : Basis ι ℚ L} {H : ℕ}

/-- Rational data from which we construct a bounded chart. -/
structure Frame (A : Target F) (t k : ℕ) (e : Basis ι ℚ L) (H : ℕ) (κ : Type*) where
  basis : Basis κ ℚ L
  weight : κ → ℕ
  height : ∀ i j, RationalHeightLE (e.repr (basis i) j) H
  upper : A.cut t (k+1) k = Submodule.span ℚ (basis '' {i | 0 < weight i})
  lower : A.cut t k k = Submodule.span ℚ (basis '' {i | 1 < weight i})

lemma frame_exists [Fintype ι] (A : Target F) (t k : ℕ)
    (hH : 1 ≤ H) (hF : ∀ j, Spanned e H (F.layer j))
    (hA : ∀ j, Spanned e H (A.space j)) :
    Nonempty (Frame A t k e H (Fin (finrank ℚ L))) := by
  obtain ⟨b, w, hb, hu, hv⟩ := Spanned.flag ((hA k).sup (hF (index t (k+1) k)))
    ((hA k).sup (hF (index t k k))) hH (A.down t k k)
  exact ⟨b, w, hb, hu, hv⟩

variable [Fintype κ] (B : Frame A t k e H κ)

def Frame.chart : QuotientChart A.real t k (Active B.weight) where
  read := (extract (B.basis.baseChange ℝ) B.weight).restrictScalars ℚ
  write := (insertCoord (B.basis.baseChange ℝ) B.weight).restrictScalars ℚ
  ker x hx := by
    rw [A.real_cut, real_flag _ _ B.upper] at hx
    rw [A.real_cut, real_flag _ _ B.lower]
    exact extract_ker _ _ hx
  mem z := by
    rw [A.real_cut, real_flag _ _ B.upper]
    exact insertCoord_mem _ _ _
  split z := extract_insertCoord (B.basis.baseChange ℝ) B.weight z

lemma Frame.card [Fintype ι] : Fintype.card (Active B.weight) ≤ Fintype.card ι := by
  rw [← finrank_eq_card_basis e, finrank_eq_card_basis B.basis]
  exact Fintype.card_subtype_le _

end Chowla.Transport
end
end

-- Chowla.Transport.FrameBounds
/-! # Effective homogeneous chart bounds in the original basis -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Transport

def chartHeight (d H : ℕ) := max H (rationalSolveHeight d H)

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {A : Target F}
    {e : Basis ι ℚ L} {H q : ℕ} {N E : ℝ}

def realCoords (e : Basis ι ℚ L) (x : ℝ ⊗[ℚ] L) : ι → ℝ :=
  fun j => (e.baseChange ℝ).repr x j

namespace Frame

variable [Fintype ι] [Fintype κ] (B : Frame A t k e H κ)

lemma read_formula (x : ℝ ⊗[ℚ] L) (i : Active B.weight) :
    B.chart.read x i = ∑ j, realCoords e x j * (B.basis.repr (e j) i.val : ℝ) := by
  change (B.basis.baseChange ℝ).repr x i.val = _
  rw [← (B.basis.baseChange ℝ).sum_repr_mul_repr (e.baseChange ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul, Rat.smul_def, mul_one, mul_comm]
  rfl

omit [Fintype ι] in
lemma write_formula (z : Active B.weight → ℝ) (j : ι) :
    realCoords e (B.chart.write z) j = ∑ i, z i * (e.repr (B.basis i.val) j : ℝ) := by
  change (e.baseChange ℝ).repr (∑ i, z i • B.basis.baseChange ℝ i.val) j = _
  rw [map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.baseChange_apply,
    Basis.baseChange_repr_tmul, Rat.smul_def, mul_one]

lemma read_height (hH : 1 ≤ H) (j : ι) (i : Active B.weight) :
    RationalHeightLE (B.basis.repr (e j) i.val) (chartHeight (Fintype.card ι) H) := by
  have h := inverse_basis_entries_height e B.basis hH B.height j i.val
  rw [← finrank_eq_card_basis B.basis, finrank_eq_card_basis e] at h
  exact h.mono (le_max_right _ _)

lemma read_smooth (hH : 1 ≤ H) (hN : 0 ≤ N) (hE : 0 ≤ E)
    {x : ℝ ⊗[ℚ] L} (hx : Smooth (fun _ => k) N E (realCoords e x)) :
    Smooth (fun _ => k) N
      (coordSmooth (Fintype.card ι) (chartHeight (Fintype.card ι) H) E) (B.chart.read x) :=
  matrix_smooth (fun j (i : Active B.weight) => B.basis.repr (e j) i.val) (B.read_height hH)
    (B.read_formula x) le_rfl hN hE hx

lemma read_grid (hH : 1 ≤ H) (hq : 0 < q)
    {x : ℝ ⊗[ℚ] L} (hx : OnGrid q (realCoords e x)) :
    ∃ r, 0 < r ∧ r ≤ coordGrid (Fintype.card ι) (chartHeight (Fintype.card ι) H) q ∧
      OnGrid r (B.chart.read x) :=
  matrix_grid (fun j (i : Active B.weight) => B.basis.repr (e j) i.val) (B.read_height hH)
    (B.read_formula x) le_rfl B.card (hH.trans (le_max_left _ _)) hq hx

lemma write_smooth (hN : 0 ≤ N) (hE : 0 ≤ E)
    {z : Active B.weight → ℝ} (hz : Smooth (fun _ => k) N E z) :
    Smooth (fun _ => k) N (coordSmooth (Fintype.card ι) H E)
      (realCoords e (B.chart.write z)) :=
  matrix_smooth (fun (i : Active B.weight) j => e.repr (B.basis i.val) j) (fun i => B.height i.val)
    (B.write_formula z) B.card hN hE hz

lemma write_grid (hH : 1 ≤ H) (hq : 0 < q) {z : Active B.weight → ℝ}
    (hz : OnGrid q z) :
    ∃ r, 0 < r ∧ r ≤ coordGrid (Fintype.card ι) H q ∧
      OnGrid r (realCoords e (B.chart.write z)) :=
  matrix_grid (fun (i : Active B.weight) j => e.repr (B.basis i.val) j) (fun i => B.height i.val)
    (B.write_formula z) B.card le_rfl hH hq hz

end Frame
end Chowla.Transport
end
end

-- Chowla.Transport.Quality
/-! # Pair bounds on realified polynomial trajectories

One integer bounds the scaled smooth coefficients and the (single)
rational denominator. Rational numerators may be arbitrarily large. -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.Transport

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {A : Target F}
    {e : Basis ι ℚ L} {H q D D' : ℕ} {N : ℝ}

def Slow (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (N : ℝ) (D : ℕ)
    (a : Orbit F.realification) : Prop :=
  ∀ α, Smooth (fun _ => deg α) N D (realCoords e (coefficients a.log α))

def Gridded (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (q : ℕ)
    (r : Orbit F.realification) : Prop :=
  ∀ α, OnGrid q (realCoords e (coefficients r.log α))

def Quality (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (N : ℝ) (D : ℕ) :
    Bound (Orbit F.realification) :=
  fun a r => Slow F e N D a ∧ ∃ q, 0 < q ∧ q ≤ D ∧ Gridded F e q r

variable {a r : Orbit F.realification}

lemma Slow.mono (h : Slow F e N D a) (hle : D ≤ D') : Slow F e N D' a :=
  fun α i => (h α i).trans (Nat.cast_le.mpr hle)

lemma Quality.mono (h : Quality F e N D a r) (hle : D ≤ D') :
    Quality F e N D' a r := by
  obtain ⟨hs, q, hq, hd, hg⟩ := h
  exact ⟨hs.mono hle, q, hq, hd.trans hle, hg⟩

lemma quality_one (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (N : ℝ)
    (h : 1 ≤ D) : Quality F e N D 1 1 := by
  have hx : (1 : Orbit F.realification).log = 0 := rfl
  refine ⟨?_, 1, Nat.zero_lt_one, h, ?_⟩
  · intro α i
    simp [hx, realCoords]
  · intro α i
    simp [hx, realCoords, Whole.zero]

lemma Slow.inv (h : Slow F e N D a) : Slow F e N D a⁻¹ := by
  have he : (a⁻¹).log = -a.log := rfl
  intro α i
  simpa only [he, realCoords, map_neg, Finsupp.neg_apply, abs_neg] using h α i

lemma Gridded.inv (h : Gridded F e q r) : Gridded F e q r⁻¹ := by
  have he : (r⁻¹).log = -r.log := rfl
  intro α i
  obtain ⟨z, hz⟩ := h α i
  refine ⟨-z, ?_⟩
  simp only [he, Int.cast_neg, hz, realCoords, map_neg, Finsupp.neg_apply, mul_neg]

def coordCap (d H D : ℕ) := max (d*H*D) (coordGrid d H D)
def projectionCap (d H D : ℕ) := coordCap d (chartHeight d H) D
def pieceCap (d H D : ℕ) := coordCap d H (projectionCap d H D)

lemma smooth_le_cap (d H D : ℕ) : coordSmooth d H D ≤ (coordCap d H D : ℝ) := by
  unfold coordSmooth
  exact_mod_cast (le_max_left (d*H*D) (coordGrid d H D))

lemma grid_le_cap (d H : ℕ) (hd : q ≤ D) : coordGrid d H q ≤ coordCap d H D :=
  (Nat.mul_le_mul_left _ hd).trans (le_max_right _ _)

namespace Frame
variable [Fintype ι] [Fintype κ] (B : Frame A t k e H κ)

theorem project (hH : 1 ≤ H) (hN : 0 ≤ N) (h : Quality F e N D a r) :
    Smooth (fun _ => k) N (projectionCap (Fintype.card ι) H D) (B.chart.project a) ∧
    ∃ q, 0 < q ∧ q ≤ projectionCap (Fintype.card ι) H D ∧ OnGrid q (B.chart.project r) := by
  obtain ⟨ha, q, hq, hd, hr⟩ := h
  have hx := ha (monoIndex k)
  rw [deg_monoIndex] at hx
  have hs := B.read_smooth hH hN (Nat.cast_nonneg _) hx
  obtain ⟨m, hm, hmd, hg⟩ := B.read_grid hH hq (hr (monoIndex k))
  exact ⟨fun i => (hs i).trans (smooth_le_cap _ _ _), m, hm, hmd.trans (grid_le_cap _ _ hd), hg⟩

theorem embed (hH : 1 ≤ H) (hN : 0 ≤ N)
    {x y : Active B.weight → ℝ} (hx : Smooth (fun _ => k) N D x)
    (hq : 0 < q) (hd : q ≤ D) (hy : OnGrid q y) :
    Quality F e N (coordCap (Fintype.card ι) H D) (B.chart.embed x) (B.chart.embed y) := by
  obtain ⟨m, hm, hmd, hg⟩ := B.write_grid hH hq hy
  refine ⟨?_, m, hm, hmd.trans (grid_le_cap _ _ hd), ?_⟩
  · intro α i
    rw [B.chart.log_embed, coefficients_monomial]
    by_cases he : α = monoIndex k
    · rw [he, Finsupp.single_eq_same, deg_monoIndex]
      exact (B.write_smooth hN (Nat.cast_nonneg _) hx i).trans (smooth_le_cap _ _ _)
    · simp [Finsupp.single_eq_of_ne he, realCoords]
  · intro α i
    rw [B.chart.log_embed, coefficients_monomial]
    by_cases he : α = monoIndex k
    · rw [he, Finsupp.single_eq_same]
      exact hg i
    · simp [Finsupp.single_eq_of_ne he, realCoords, Whole.zero]

end Frame
end Chowla.Transport
end
end

-- Chowla.Transport.UniformStep
/-! # A dimension-uniform factorization step -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {H M D D' P T W : ℕ} {N : ℝ}

def stepCost (d M : ℕ) := choicesCost d M M

variable [Fintype ι]

theorem Target.step (A : Target F) (hs : 1 ≤ s) (t k : ℕ) (hk : k ≤ s)
    (hH : 1 ≤ H) (hF : ∀ j, Spanned e H (F.layer j))
    (hA : ∀ j, Spanned e H (A.space j))
    (hr : ∀ j : ℕ, 0 < j → j ≤ s → Recurs j P T W)
    (hN : 1 ≤ N) (hw : W < P) (hsmall : ((2:ℝ)^s + 1)*W*(M:ℝ)^2 < N)
    (hM : projectionCap (Fintype.card ι) H D ≤ M)
    (hres : ∀ p ∈ primes P, ∀ b : Fin p, ∀ a r x y : Orbit F.realification,
      Quality F e N D a r → Quality F e (P*N) (coordCap (Fintype.card ι) H M) x y →
      Quality F e N D' ((progression F.realification p b x)⁻¹ * a)
        (r * (progression F.realification p b y)⁻¹)) :
    Step (progression F.realification) A.real.group (A.real.flag t (k+1)) (A.real.flag t k)
      (Quality F e N D) (Quality F e N D') (Quality F e (P*N) (coordCap (Fintype.card ι) H M))
      P T (Fintype.card ι * M) (stepCost (Fintype.card ι) M) := by
  obtain ⟨B⟩ := frame_exists A t k hH hF hA
  have hN' : 0 ≤ N := zero_le_one.trans hN
  have hn : 0 ≤ (P:ℝ)*N := mul_nonneg (Nat.cast_nonneg _) hN'
  refine Step.mono ((B.chart.layer hs).step (d := fun _ => k)
    (A.real.group_le t k) (fun _ => hk) (l := 1) Nat.zero_lt_one (K := 0) le_rfl
    (E := M) (Nat.cast_nonneg _) hr hN (sq_nonneg (M:ℝ)) hw hsmall (D := M) ?_
    (fun p _ => A.real.progression_mem t (k+1) p)
    (fun p _ => B.chart.grade_action hs p) ?_ ?_ hres) ?_ ?_
  · simp only [expanded, one_pow, mul_one, mul_zero, add_zero, sq, le_refl]
  · intro a _ r _ h
    obtain ⟨hx,q,hq,hqm,hy⟩ := B.project hH hN' h
    exact ⟨fun i => (hx i).trans (Nat.cast_le.mpr hM), q, hq, hqm.trans hM, hy⟩
  · intro x y hx q hq hqm hy
    simp only [expanded, one_pow, mul_one, mul_zero, add_zero] at hx hqm
    exact B.embed hH hn hx hq hqm hy
  · rw [one_pow, mul_one]
    exact Nat.mul_le_mul_right _ B.card
  · simp only [expanded, one_pow, mul_one, mul_zero, add_zero, stepCost, choicesCost]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) B.card)

end Chowla.Transport
end
end

-- Chowla.Transport.IntegralAffine
/-! # Integral progressions do not enlarge the rational denominator -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.Transport

lemma affine_integral (p b : ℕ) (α β : Unit →₀ ℕ) :
    Whole (((MvPolynomial.aeval (R := ℚ) (affineSub p b)
      (MvPolynomial.monomial β 1)).coeff α : ℚ) : ℝ) := by
  have hm : MvPolynomial.monomial β (1:ℚ) = MvPolynomial.X () ^ deg β := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun a => MvPolynomial.monomial a (1:ℚ)) (monoIndex_deg β).symm
  let f : MvPolynomial Unit ℤ := MvPolynomial.C (b:ℤ) + MvPolynomial.C (p:ℤ) * MvPolynomial.X ()
  have hf : MvPolynomial.map (Int.castRingHom ℚ) f = affineSub p b () := by
    simp [f, affineSub]
  rw [hm, map_pow, MvPolynomial.aeval_X, ← hf, ← map_pow, MvPolynomial.coeff_map]
  exact ⟨(f ^ deg β).coeff α, by simp⟩

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r : Orbit F.realification}

lemma Gridded.progression (h : Gridded F e q r) (b : Fin p) :
    Gridded F e q (Transport.progression F.realification p b r) := by
  intro α i
  rw [Transport.progression, F.realification.polynomialOrbitSubstitute_log, coefficients_substitute]
  simp only [realCoords, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  apply Whole.sum
  intro β _
  rw [map_rat_smul, Finsupp.smul_apply, Rat.smul_def, mul_left_comm]
  exact (affine_integral p b.val α β).mul (h β i)

end Chowla.Transport
end
end

-- Chowla.Transport.IntegerAffine
/-! # Rational grids under arbitrary integral affine changes -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace Chowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r : Orbit F.realification}

def intSub (a c : ℤ) (i : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C (c:ℚ) + MvPolynomial.C (a:ℚ) * MvPolynomial.X i

lemma int_degree (a c : ℤ) (i : Unit) :
    intSub a c i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ _ _
  · simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (fun _ : Unit => 1) 0 (a:ℚ)) (weightedSupportLE_X _ i)

def intAffine (F : NilpotentLieFiltration L s) (a c : ℤ) : Orbit F →* Orbit F :=
  F.polynomialOrbitSubstitute (intSub a c) (int_degree a c)

lemma intAffine_eval (a c : ℤ) (g : Orbit F) (n : ℤ) :
    F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) (intAffine F a c g) =
      F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => c+a*n) g := by
  apply F.polynomialOrbitSubstitute_eval
  intro i
  simp [intSub]

lemma intAffine_log (a c : ℤ) (g : Orbit F) :
    (intAffine F a c g).log = substitute (intSub a c) g.log :=
  F.polynomialOrbitSubstitute_log _ _ _

lemma intSub_whole (a c : ℤ) (α β : Unit →₀ ℕ) :
    Whole (((MvPolynomial.aeval (R := ℚ) (intSub a c)
      (MvPolynomial.monomial β 1)).coeff α : ℚ) : ℝ) := by
  have hm : MvPolynomial.monomial β (1:ℚ) = MvPolynomial.X () ^ deg β := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun a => MvPolynomial.monomial a (1:ℚ)) (monoIndex_deg β).symm
  let f : MvPolynomial Unit ℤ := MvPolynomial.C c + MvPolynomial.C a * MvPolynomial.X ()
  have hf : MvPolynomial.map (Int.castRingHom ℚ) f = intSub a c () := by
    simp [f, intSub]
  rw [hm, map_pow, MvPolynomial.aeval_X, ← hf, ← map_pow, MvPolynomial.coeff_map]
  exact ⟨(f ^ deg β).coeff α, by simp⟩

lemma Gridded.intAffine (h : Gridded F e q r) (a c : ℤ) :
    Gridded F e q (Transport.intAffine F.realification a c r) := by
  intro α i
  rw [intAffine_log, coefficients_substitute]
  simp only [realCoords, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  apply Whole.sum
  intro β _
  rw [map_rat_smul, Finsupp.smul_apply, Rat.smul_def, mul_left_comm]
  exact (intSub_whole a c α β).mul (h β i)

end Chowla.Transport
end
end

-- Chowla.Transport.Budget
/-! # Uniform costs for the bounded number of quotient steps -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport

variable {d H s D E : ℕ}

lemma coordCap_mono (d H : ℕ) (h : D ≤ E) : coordCap d H D ≤ coordCap d H E :=
  max_le_max (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ h)

lemma projectionCap_mono (d H : ℕ) (h : D ≤ E) :
    projectionCap d H D ≤ projectionCap d H E :=
  coordCap_mono _ _ h

lemma pieceCap_mono (d H : ℕ) (h : D ≤ E) : pieceCap d H D ≤ pieceCap d H E :=
  coordCap_mono _ _ (projectionCap_mono _ _ h)

lemma stepCost_mono (d : ℕ) (h : D ≤ E) : stepCost d D ≤ stepCost d E := by
  have h' : width D D ≤ width E E := by
    apply Nat.ceil_mono
    exact add_le_add (mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.cast_le.mpr h)) le_rfl
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h') 1) d)

def affineCost (s D : ℕ) := (s+1)*2^s*D*4^s

lemma affineCost_ge (s D : ℕ) : D ≤ affineCost s D :=
  (Nat.le_mul_of_pos_left D (show 0 < (s+1)*2^s by positivity)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

def advance (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  mul (max D (affineCost s (pieceCap d H D)))

def localCost (s d H : ℕ) (mul : ℕ → ℕ) (D n : ℕ) :=
  (advance s d H mul)^[length s - n] D

def commonCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  projectionCap d H (localCost s d H mul D 0)

def combine (d H M : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  mul (max (coordCap d H M) D)

def globalCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  (combine d H (commonCost s d H mul D) mul)^[length s] 1

def residualCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  mul (max D (affineCost s (globalCost s d H mul D)))

def testCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  let M := commonCost s d H mul D
  d * M * nodes (stepCost d M) (length s)

def listCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  (stepCost d (commonCost s d H mul D))^(length s)

variable {mul : ℕ → ℕ}

lemma localCost_mono (hm : ∀ X, X ≤ mul X) (n : ℕ) :
    localCost s d H mul D n ≤ localCost s d H mul D 0 := by
  have h : Monotone (fun i => (advance s d H mul)^[i] D) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Function.iterate_succ_apply']
    exact (le_max_left _ _).trans (hm _)
  exact h (Nat.sub_le_sub_left (Nat.zero_le n) _)

lemma localCost_succ (mul : ℕ → ℕ) {n : ℕ} (hn : n < length s) :
    localCost s d H mul D n =
      advance s d H mul (localCost s d H mul D (n+1)) := by
  unfold localCost
  nth_rw 1 [show length s - n = (length s - (n+1)) + 1 by omega]
  rw [Function.iterate_succ_apply']

lemma remaining_lt {t k : ℕ} (ht : 1 ≤ t) (hk : k ≤ s) :
    remaining s t k < length s ∨ s = 0 := by
  by_cases hs : s = 0
  · exact Or.inr hs
  have h : (s-t)*(s+1) + (s+1) ≤ s*(s+1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  left
  unfold remaining length
  omega

end Chowla.Transport
end
end

-- Chowla.Transport.SmoothAffine
/-! # Quantitative smoothness on each progression -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.Transport
open Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p P D : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {a r : Orbit F.realification} {N : ℝ}

lemma mono_scale (N : ℝ) (α : Unit →₀ ℕ) :
    monomialScale (fun _ : Unit => N) α = N ^ deg α := by
  conv_lhs => rw [← monoIndex_deg α]
  simp only [monomialScale, monoIndex, Finsupp.prod_single_index, pow_zero]

lemma slow_iff (hN : 0 < N) :
    Slow F e N D a ↔ ∀ α i, |realCoords e (coefficients a.log α) i| ≤
      (D:ℝ) / monomialScale (fun _ : Unit => N) α := by
  unfold Slow Smooth
  simp only [mono_scale, le_div_iff₀ (pow_pos hN _)]

private lemma eval_affine (p b : ℕ) (z : Unit → ℝ) (f : Poly (ℝ ⊗[ℚ] L)) :
    eval₂ z (substitute (affineSub p b) f) =
      eval₂ (fun i => (b:ℝ) + (p:ℝ) * z i) f := by
  induction f using TensorProduct.inductionOn with
  | tmul q v =>
      simp only [substitute_tmul, eval₂_tmul]
      rw [MvPolynomial.comp_aeval_apply]
      simp [affineSub]
  | add f g hf hg => simp only [map_add, hf, hg]

lemma coordinate_progression (b : Fin p) (a : Orbit F.realification) (j : ι) :
    coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom
      (progression F.realification p b a).log =
      realAxisAffinePullback (fun _ => b.val) (fun _ => p)
        (coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log) := by
  apply MvPolynomial.funext
  intro x
  rw [progression, F.realification.polynomialOrbitSubstitute_log,
    ← coordinate_eval₂, eval_affine, coordinate_eval₂, realAxisAffinePullback_eval]

lemma Slow.progression (h : Slow F e (P*N) D a) (hN : 1 ≤ N)
    (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) :
    Slow F e N (affineCost s D) (Transport.progression F.realification p b a) := by
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hPN : 0 < (P:ℝ)*N := mul_pos (Nat.cast_pos.mpr hP) hN'
  have hs := (slow_iff hPN).mp h
  apply (slow_iff hN').mpr
  intro α j
  let Q := coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log
  have hdeg : Q.totalDegree ≤ s :=
    (degreeLE_one_iff_basis_totalDegree (e.baseChange ℝ) s a.log).mp a.degreeLE j
  have hcoeff (β) : |Q.coeff β| ≤ D / monomialScale (fun _ : Unit => P*N) β := by
    unfold Q
    rw [coeff_coordinate]
    exact hs β j
  have hcard : (Q.support.card:ℝ) ≤ ((s:ℝ)+1)*2^s := by
    have hx := polynomial_support_card_le Q hdeg
    rw [Fintype.card_unit] at hx
    exact_mod_cast hx
  have hp' : (p:ℝ) ≤ 2*P := by exact_mod_cast (mem_primes.mp hp).1.2.le
  have hb : (b.val:ℝ) ≤ p := by exact_mod_cast b.isLt.le
  have hphys (_ : Unit) : |(b.val:ℝ)| + |(p:ℝ)| * N ≤ 4*(P*N) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith only [hb, hp', mul_le_mul_of_nonneg_right hp' hN'.le,
      mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α := ℝ) P)]
  have hl := realAxisAffinePullback_coeff_bound (fun _ => P*N) (fun _ => N)
    (fun _ => b.val) (fun _ => p) (fun _ => hPN) (fun _ => hN') Q
    (by norm_num : (1:ℝ) ≤ 4) hcoeff hphys hdeg α
  have he := congrArg (fun v : MvPolynomial Unit ℝ => v.coeff α)
    (coordinate_progression (e := e) b a j)
  rw [coeff_coordinate] at he
  change |((e.baseChange ℝ).coord j).toAddMonoidHom (coefficients _ α)| ≤ _
  rw [he]
  apply hl.trans
  apply div_le_div_of_nonneg_right _ (monomialScale_pos _ (fun _ => hN') α).le
  unfold affineCost
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
    (Nat.cast_nonneg _)) (by positivity)

lemma Quality.progression (h : Quality F e (P*N) D a r)
    (hN : 1 ≤ N) (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) :
    Quality F e N (affineCost s D) (Transport.progression F.realification p b a)
      (Transport.progression F.realification p b r) := by
  obtain ⟨ha, q, hq, hd, hr⟩ := h
  exact ⟨ha.progression hN hP hp b, q, hq, hd.trans (affineCost_ge s D), hr.progression b⟩

end Chowla.Transport
end
end

-- Chowla.Transport.Costs
/-! # Quantitative admissibility of the full factorization list -/

noncomputable section
noncomputable section
open OAI.Erdos3

namespace Chowla.Transport

namespace Cost

variable {f g : Data → ℕ}

lemma coord (hg : Cost g) (hf : Cost f) :
    Cost (fun u => coordCap u.d (g u) (f u)) := by
  unfold coordCap coordGrid
  simp only [pow_mul]
  exact ((dim.mul hg).mul hf).sup (hg.dim_pow.dim_pow.mul hf)

lemma chart : Cost (fun u => chartHeight u.d u.H) := by
  unfold chartHeight rationalSolveHeight
  simp only [pow_add, pow_mul]
  exact height.sup ((dim.dim_pow.down (fun u => Nat.factorial_le_pow u.d)).mul
    ((height.dim_pow.dim_pow.mul height.dim_pow).dim_pow))

lemma project (hf : Cost f) :
    Cost (fun u => projectionCap u.d u.H (f u)) := chart.coord hf

lemma piece (hf : Cost f) : Cost (fun u => pieceCap u.d u.H (f u)) :=
  height.coord hf.project

lemma step (hf : Cost f) : Cost (fun u => stepCost u.d (f u)) := by
  have h : Cost (fun u => width (f u) (f u)) := by
    apply ((hf.mul hf).add (const 1)).down
    intro u
    apply Nat.ceil_le.mpr
    simp
  exact hf.mul (((const 2).mul h).add (const 1)).dim_pow

lemma affine (hf : Cost f) (s : ℕ) : Cost (fun u => affineCost s (f u)) :=
  ((const ((s+1)*2^s)).mul hf).mul (const (4^s))

lemma iterate (T : Data → ℕ → ℕ)
    (ht : ∀ {f : Data → ℕ}, Cost f → Cost (fun u => T u (f u)))
    (hf : Cost f) (n : ℕ) : Cost (fun u => (T u)^[n] (f u)) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ht ih

variable (s C K : ℕ)

lemma common : Cost (fun u => commonCost s u.d u.H (productCap C K u.d u.H) u.D) := by
  apply Cost.project
  exact iterate (fun u => advance s u.d u.H (productCap C K u.d u.H))
    (fun hf => (hf.sup (hf.piece.affine s)).product C K) input _

lemma output : Cost (fun u => globalCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  iterate (fun u => combine u.d u.H (commonCost s u.d u.H (productCap C K u.d u.H) u.D)
    (productCap C K u.d u.H))
    (fun hf => ((height.coord (common s C K)).sup hf).product C K) (const 1) _

lemma residual : Cost (fun u => residualCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  (input.sup ((output s C K).affine s)).product C K

lemma tests : Cost (fun u => testCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  (dim.mul (common s C K)).mul ((((common s C K).step.add (const 1)).pow (length s)).down
    (fun _ => nodes_le _ _))

lemma list : Cost (fun u => listCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  (common s C K).step.pow (length s)

end Cost

def envelope (s C K d H D : ℕ) :=
  let m := productCap C K d H
  max (max (commonCost s d H m D) (globalCost s d H m D))
    (max (residualCost s d H m D) (max (testCost s d H m D) (listCost s d H m D)))

theorem envelope_bound (s C K : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p : ℝ, 0 ≤ p → ∀ d H D : ℕ, (d:ℝ) ≤ p →
      (H:ℝ) ≤ Real.exp p → (D:ℝ) ≤ Real.exp p →
      (envelope s C K d H D : ℝ) ≤ Real.exp ((p+B)^B) := by
  have h : Cost (fun u => envelope s C K u.d u.H u.D) :=
    ((Cost.common s C K).sup (Cost.output s C K)).sup ((Cost.residual s C K).sup
      ((Cost.tests s C K).sup (Cost.list s C K)))
  obtain ⟨B,hB,h⟩ := h.bound
  exact ⟨B,hB,fun p hp d H D hd hh hb => h ⟨d,H,D,p,hp,hd,hh,hb⟩⟩

end Chowla.Transport
end
end

-- Chowla.Transport.Descent
/-! # The complete quotient descent with explicit budgets

The only operations used after projecting and lifting are multiplication
of two trajectories, inversion and integral affine reparametrization. -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {H D E P T W p : ℕ} {N : ℝ} {mul : ℕ → ℕ}

/-- Quantitative closure at one fixed degree. -/
structure Operations (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
    (mul : ℕ → ℕ) : Prop where
  extensive : ∀ X, X ≤ mul X
  prod : ∀ {N : ℝ} {D : ℕ} {a r x y : Orbit F.realification}, 0 < N →
    Quality F e N D a r → Quality F e N D x y → Quality F e N (mul D) (a*x) (y*r)
  affine : ∀ {N : ℝ} {D P p : ℕ} {x y : Orbit F.realification},
    1 ≤ N → 0 < P → p ∈ primes P → ∀ b : Fin p, Quality F e (P*N) D x y →
    Quality F e N (affineCost s D) (progression F.realification p b x)
      (progression F.realification p b y)

variable {a r x y : Orbit F.realification}

lemma Quality.inv (h : Quality F e N D a r) : Quality F e N D a⁻¹ r⁻¹ := by
  obtain ⟨ha, q, hq, hd, hr⟩ := h
  exact ⟨ha.inv, q, hq, hd, hr.inv⟩

lemma Operations.undo (h : Operations F e mul) (hN : 1 ≤ N) (hP : 0 < P)
    (hp : p ∈ primes P) (b : Fin p)
    (ha : Quality F e N D a r) (hx : Quality F e (P*N) E x y) :
    Quality F e N (mul (max D (affineCost s E))) ((progression F.realification p b x)⁻¹ * a)
      (r * (progression F.realification p b y)⁻¹) :=
  h.prod (zero_lt_one.trans_le hN)
    ((h.affine hN hP hp b hx).inv.mono (le_max_right _ _)) (ha.mono (le_max_left _ _))

variable [Fintype ι]

theorem Target.descent (A : Target F) (hs : 1 ≤ s) (hH : 1 ≤ H)
    (hF : ∀ j, Spanned e H (F.layer j)) (hA : ∀ j, Spanned e H (A.space j))
    (h : Operations F e mul) (hr : ∀ j : ℕ, 0 < j → j ≤ s → Recurs j P T W)
    (hN : 1 ≤ N) (hw : W < P)
    (hsmall : ((2:ℝ)^s + 1)*W*(commonCost s (Fintype.card ι) H mul D : ℝ)^2 < N) :
    Controlled (progression F.realification) A.real.group
      (Quality F e N D)
      (Quality F e (P*N) (globalCost s (Fintype.card ι) H mul D))
      (Quality F e N (residualCost s (Fintype.card ι) H mul D)) P T
      (testCost s (Fintype.card ι) H mul D) (listCost s (Fintype.card ι) H mul D) := by
  let d := Fintype.card ι
  let M := commonCost s d H mul D
  let C := localCost s d H mul D
  let locs n := Quality F e N (C n)
  let piece n := Quality F e (P*N) (pieceCap d H (C (n+1)))
  let outer n := Quality F e (P*N) ((combine d H M mul)^[n] 1)
  have hP := Nat.zero_lt_of_lt hw
  have hPN : 0 < (P:ℝ)*N := mul_pos (Nat.cast_pos.mpr hP) (zero_lt_one.trans_le hN)
  have hM (n) : projectionCap d H (C n) ≤ M := projectionCap_mono d H
    (localCost_mono h.extensive n)
  have hstep (t k : ℕ) (ht : 1 ≤ t) (_ : t ≤ s) (hk : k ≤ s) :
      Step (progression F.realification) A.real.group (A.real.flag t (k+1)) (A.real.flag t k)
        (locs (remaining s t k + 1)) (locs (remaining s t k))
        (piece (remaining s t k)) P T (d*M) (stepCost d M) := by
    let n := remaining s t k
    have hn : n < length s := (remaining_lt ht hk).resolve_right (by omega)
    have hf : ((2:ℝ)^s + 1)*W*(projectionCap d H (C (n+1)) : ℝ)^2 < N :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (hM (n+1))) _) (by positivity)) hsmall
    refine Step.mono (A.step hs t k hk hH hF hA hr hN hw hf le_rfl ?_)
      (Nat.mul_le_mul_left _ (hM (n+1))) (stepCost_mono d (hM (n+1)))
    intro p hp b a r x y ha hx
    have he : C n = advance s d H mul (C (n+1)) := localCost_succ mul hn
    change Quality F e N (C n) _ _
    rw [he]
    exact h.undo hN hP hp b ha hx
  have hbase : outer 0 1 1 := quality_one F e _ le_rfl
  have hprod (n : ℕ) (_ : n < length s) (a r a' r' : Orbit F.realification)
      (ha : piece n a r) (ha' : outer n a' r') : outer (n+1) (a*a') (r'*r) := by
    unfold outer
    rw [Function.iterate_succ_apply']
    exact h.prod hPN (ha.mono ((coordCap_mono _ _ (hM (n+1))).trans (le_max_left _ _)))
      (ha'.mono (le_max_right _ _))
  have hf := A.real.chain hs hstep hbase hprod
  have he : locs (length s) = Quality F e N D := by
    simp [locs, C, localCost]
  rw [he] at hf
  apply hf.controlled
  intro p hp b a r x y ha hx
  obtain ⟨hl, ht⟩ := h.undo hN hP hp b ha hx
  exact ⟨by simpa only [residualCost, globalCost, M, d, mul_inv_rev, inv_inv] using hl.inv, ht⟩

end Chowla.Transport
end
end

-- Chowla.Direct.Projection
/-! # Orbit homomorphism induced by a filtered Lie homomorphism -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

open Transport (Orbit progression)
open NilpotentLieBCHGroup (realificationMap)

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} (F : NilpotentLieFiltration L s) (B : NilpotentLieFiltration M t)
  (π : L →ₗ⁅ℚ⁆ M) (hπ : ∀ j, ∀ x ∈ F.layer j, π x ∈ B.layer j)

include hπ in
theorem project_layer (j : ℕ) (x : ℝ ⊗[ℚ] L) (hx : x ∈ F.realification.layer j) :
    realificationLieHom π x ∈ B.realification.layer j := by
  have h : (F.layer j).baseChange ℝ ≤
      ((B.layer j).baseChange ℝ).comap (realificationLieHom π).toLinearMap := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 (hπ j y hy)
  exact h hx

/-- Project every coefficient of the polynomial logarithm. -/
def projectOrbit : Orbit F.realification →* Orbit B.realification where
  toFun g :=
    NilpotentLieFiltration.polynomialOrbitOfLog
      (VectorPolynomial.map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log)
      (F.realification.adapted_map B.realification _
        (project_layer F B π hπ) _ g.adapted)
  map_one' := by
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact map_zero (VectorPolynomial.map (σ := Unit)
      ((realificationLieHom π).toLinearMap.restrictScalars ℚ))
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul (NilpotentLieBCHGroup.mapOfSteps
      (hL := VectorPolynomial.lowerCentralSeries_eq_bot F.realification.lowerCentralSeries_eq_bot)
      (hM := VectorPolynomial.lowerCentralSeries_eq_bot B.realification.lowerCentralSeries_eq_bot)
      (VectorPolynomial.mapLie (σ := Unit) (realLieHomToRat (realificationLieHom π)))) g.val h.val

theorem projectOrbit_log (g : Orbit F.realification) :
    (projectOrbit F B π hπ g).log =
      VectorPolynomial.map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log := rfl

theorem projectOrbit_eval (g : Orbit F.realification) (x : Unit → ℤ) :
    B.realification.polynomialOrbitEval (fun _ => 1) x (projectOrbit F B π hπ g) =
      realificationMap (hnil := F.lowerCentralSeries_eq_bot) (hM := B.lowerCentralSeries_eq_bot)
        π (F.realification.polynomialOrbitEval (fun _ => 1) x g) := by
  apply NilpotentLieBCHGroup.ext
  exact VectorPolynomial.eval_map (fun i => (x i : ℚ))
    ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log

theorem projectOrbit_progression (p : ℕ) (b : Fin p) (g : Orbit F.realification) :
    projectOrbit F B π hπ (progression F.realification p b g) =
      progression B.realification p b (projectOrbit F B π hπ g) := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (projectOrbit F B π hπ (progression F.realification p b g)).log =
    (progression B.realification p b (projectOrbit F B π hπ g)).log
  rw [projectOrbit_log,progression,F.realification.polynomialOrbitSubstitute_log,
    progression,B.realification.polynomialOrbitSubstitute_log,projectOrbit_log]
  exact VectorPolynomial.map_substitute _ _ _

end Chowla.Direct
end
end

-- Chowla.Direct.Tuple
/-! # The filtered product manifold and its projections -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct

namespace Chowla.Direct

namespace Joint

open NilpotentLieFiltration (piRealOrbit piRealOrbit_project_log)

variable {ι : Type} [Fintype ι] {s : ℕ} {d : ι → ℕ} (D : ∀ i, Geometry s (d i))

abbrev factors (i : ι) := (D i).model

def space : Geometry s (Fintype.card (Σ i, Fin (d i))) := by
  let : FiniteDimensional ℚ (∀ i, (D i).L) :=
    (productFinBasis (factors D)).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) :=
    realification_moduleTopology_t2 (productFinBasis (factors D))
  exact { L := ∀ i, (D i).L, model := pi (factors D) }

def projection (i : ι) : (space D).L →ₗ⁅ℚ⁆ (D i).L :=
  liePiEval (M := fun j => (D j).L) i

theorem layers (i : ι) (j : ℕ) (x : (space D).L)
    (hx : x ∈ (space D).model.filtration.layer j) :
    projection D i x ∈ (D i).model.filtration.layer j :=
  (NilpotentLieFiltration.mem_pi_layer (fun a => (D a).model.filtration) j x).mp hx i

def project (i : ι) : (space D).Orbit →* (D i).Orbit :=
  projectOrbit (space D).model.filtration (D i).model.filtration (projection D i) (layers D i)

def combine (g : ∀ i, (D i).Orbit) : (space D).Orbit :=
  piRealOrbit (fun i => (D i).model.filtration) g

theorem project_combine (i : ι) (g : ∀ i, (D i).Orbit) :
    project D i (combine D g) = g i := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  exact piRealOrbit_project_log (fun a => (D a).model.filtration) g i

end Joint
end Chowla.Direct
end
end

-- Chowla.Freeze.Distortion
/-! # Time-dependent maps between intrinsic orbit problems -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.Freeze

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e q t N M : ℕ} {U V : ℝ}
  (E : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
  (ι : K →ₗ⁅ℚ⁆ L) (hι : ∀ j x, x ∈ E.filtration.layer j → ι x ∈ D.filtration.layer j)

abbrev orbitCoord (a : Transport.Orbit D.filtration.realification) : Poly D :=
  D.filtration.realification.polynomialOrbitCoordinates wt a

def Pullback (N t M : ℕ) (a r : Transport.Orbit D.filtration.realification) : Prop :=
  ∃ φ : ℕ → E.Space → D.Space,
    (letI := D.metricSpace
     letI := E.metricSpace
     LocalLift.Distortion N t M dist dist φ) ∧
    ∀ u : Transport.Orbit E.filtration.realification, ∀ n < N,
      φ n (OrbitNet.point E.filtration.realification E.realLattice u n) =
        OrbitNet.point D.filtration.realification D.realLattice
          (a * Direct.projectOrbit E.filtration D.filtration ι hι u * r) n

theorem pullback_of_maps (a r : Transport.Orbit D.filtration.realification)
    (hN : 0 < N) (hu : U ≤ M) (hv : V ≤ M)
    (hm : Maps E D ι q U V)
    (hs : ∀ n < N, Bounded D (valAt D n (orbitCoord D a)) U)
    (hd : ∀ x < N, ∀ y < N, ∀ δ : ℝ, 0 ≤ δ → |(x:ℝ)-y| ≤ N*δ →
      letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ)
      dist (valAt D x (orbitCoord D a)) (valAt D y (orbitCoord D a)) ≤ U*δ)
    (hr : D.filtration.PolynomialRationalGrid D.basis wt q (orbitCoord D r))
    (ht : ∀ n m : ℕ, n % t = m % t → (QuotientGroup.mk (valAt D n (orbitCoord D r)) : D.Space) =
      QuotientGroup.mk (valAt D m (orbitCoord D r))) :
    Pullback E D ι hι N t M a r := by
  classical
  let A := fun n => valAt D n (orbitCoord D a)
  let R := fun n => valAt D n (orbitCoord D r)
  let := D.metricSpace
  let := E.metricSpace
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hf (n : ℕ) : ∃ f : E.Space → D.Space,
      (∀ x y, dist (f x) (f y) ≤ V * dist x y) ∧
      ∀ z : E.RealGroup, f (QuotientGroup.mk z) =
        QuotientGroup.mk (A (n % N) * incl E D ι z * R (n % N)) :=
    hm _ _ (hs _ (Nat.mod_lt n hN)) (grid_value hr _)
  choose φ hφ hread using hf
  have he (n : ℕ) (hn : n < N) (z : E.RealGroup) :
      φ n (QuotientGroup.mk z) = QuotientGroup.mk (A n * incl E D ι z * R n) := by
    simpa only [Nat.mod_eq_of_lt hn] using hread n z
  refine ⟨φ,?_,?_⟩
  · intro n hn m hmn hnm x y
    let δ := |(n:ℝ)/N - (m:ℝ)/N|
    have hδ : 0 ≤ δ := abs_nonneg _
    have heq : |(n:ℝ)-m| ≤ N*δ := by
      have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
      unfold δ
      rw [← sub_div,abs_div,abs_of_pos hN',mul_div_cancel₀ _ hN'.ne']
    have htime : dist (φ n x) (φ m x) ≤ U*δ := by
      obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective x
      rw [he n hn,he m hmn]
      exact (dist_change D _ _ _ _ _ (ht n m hnm)).trans (hd _ hn _ hmn δ hδ heq)
    refine (dist_triangle _ (φ m x) _).trans ?_
    rw [mul_add]
    exact add_le_add (htime.trans (mul_le_mul_of_nonneg_right hu hδ))
      ((hφ _ x y).trans (mul_le_mul_of_nonneg_right hv dist_nonneg))
  · intro u n hn
    unfold OrbitNet.point
    rw [he n hn,map_mul,map_mul,Direct.projectOrbit_eval]
    rfl

end Chowla.Freeze
end
end

-- Chowla.Freeze.Pullbacks
/-! # One child model per denominator, selected before the trajectories -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Freeze

private theorem pullback_limits (a b c d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p+a)^a ≤ (p+C)^C ∧ Real.exp ((p+b)^b) ≤ Real.exp ((p+C)^C) ∧
        ∃ M : ℕ, (M:ℝ) ≤ Real.exp ((p+C)^C) ∧
          Real.exp ((p+c)^c) ≤ M ∧ Real.exp ((p+d)^d) ≤ M := by
  let X : Polynomial ℕ := Polynomial.X
  let U := (X+Polynomial.C a)^a + (X+Polynomial.C b)^b +
    (X+Polynomial.C c)^c + (X+Polynomial.C d)^d
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (U+1)
  refine ⟨C,hC,fun p hp => ?_⟩
  let u := (p+a)^a + (p+b)^b + (p+c)^c + (p+d)^d
  have hu : 0 ≤ u := by unfold u; positivity
  have ha : 0 ≤ (p+a)^a := by positivity
  have hb : 0 ≤ (p+b)^b := by positivity
  have hc : 0 ≤ (p+c)^c := by positivity
  have hd : 0 ≤ (p+d)^d := by positivity
  have ht : u+1 ≤ (p+C)^C := by simpa [U,X,u,Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨?_,Real.exp_le_exp.mpr ?_,⌈Real.exp u⌉₊,
    (ceil_exp_le_exp_add_one hu).trans (Real.exp_le_exp.mpr ht),
    (Real.exp_le_exp.mpr ?_).trans (Nat.le_ceil _),
    (Real.exp_le_exp.mpr ?_).trans (Nat.le_ceil _)⟩
  all_goals unfold u at *; linarith

theorem exists_pullbacks (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} (B : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
      (ι : K →ₗ⁅ℚ⁆ L) (p : ℝ),
      1 ≤ p → B.GeometryComplexityLE p → D.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (ι (B.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Real.exp p →
        ∃ E : RationalFilteredNilmanifold K s e,
          E.filtration = B.filtration ∧ E.basis = B.basis ∧
          E.GeometryComplexityLE ((p+C)^C) ∧
          ∃ t M : ℕ, 0 < t ∧ (t:ℝ) ≤ Real.exp ((p+C)^C) ∧ (M:ℝ) ≤ Real.exp ((p+C)^C) ∧
          ∀ hι : ∀ j x, x ∈ E.filtration.layer j → ι x ∈ D.filtration.layer j,
          ∀ N : ℕ, 0 < N → ∀ a r : Transport.Orbit D.filtration.realification,
            D.filtration.PolynomialSlowBound D.basis wt (fun _ => (N:ℝ)) (Real.exp p)
              (orbitCoord D a) →
            D.filtration.PolynomialRationalGrid D.basis wt q (orbitCoord D r) →
            Pullback E D ι hι N t M a r := by
  obtain ⟨A,_,hmodel⟩ := exists_cover s
  obtain ⟨B',_,hperiod⟩ := exists_period s
  obtain ⟨a,_,hslow⟩ := exists_slow s
  obtain ⟨b,_,hmaps⟩ := exists_maps s a
  obtain ⟨C,hC,hlimit⟩ := pullback_limits A B' a b
  refine ⟨C,hC,?_⟩
  intro K L _ _ _ _ _ _ _ _ _ _ _ _ d e B D ι p hp hB hD hι q hq hqp
  have hp0 := zero_le_one.trans hp
  obtain ⟨hA,hB',M,hM,ha,hb⟩ := hlimit p hp0
  obtain ⟨E,hEF,hEb,hE,hcompat⟩ := hmodel B D ι p hp0 hB hD hι q hq hqp
  obtain ⟨t,ht,htb,hper⟩ := hperiod D p hp hD q hq hqp
  have hm := hmaps E D ι p hp0 hB.1 hD (by rw [hEb]; exact hι) q hcompat
  refine ⟨E,hEF,hEb,hE.mono E hA,t,M,ht,htb.trans hB',hM,?_⟩
  intro hπ N hN A₀ R₀ hslowA hrat
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hs,hd⟩ := hslow D p N N hp0 hD hN' hN'
    (le_mul_of_one_le_left hN'.le (Real.one_le_exp hp0)) (orbitCoord D A₀) hslowA
  exact pullback_of_maps E D ι hπ A₀ R₀ hN ha hb hm
    (fun _ h => hs _ (Nat.cast_le.mpr h.le))
    (fun _ h _ k => hd _ _ (Nat.cast_le.mpr h.le) (Nat.cast_le.mpr k.le))
    hrat (hper _ hrat)

end Chowla.Freeze
end
end

-- Chowla.LocalLift.Target
/-! # The actual projected filtration as a transport target

The range of the projected orbit homomorphism is characterized by
the images of the individual layers. We never replace one of these
images by the intersection with an ambient layer.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace Chowla.LocalLift

open Transport (deg)
open Direct (projectOrbit)

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ}
  (F : NilpotentLieFiltration L s) (B : NilpotentLieFiltration M t)
  (π : L →ₗ⁅ℚ⁆ M) (hf : ∀ j, ∀ x ∈ F.layer j, π x ∈ B.layer j)

def target : Transport.Target B where
  space j := (F.layer j).map π.toLinearMap
  le := by
    rintro j _ ⟨x,hx,rfl⟩
    exact hf j x hx
  mono _ _ h := Submodule.map_mono (F.antitone h)
  bracket := by
    rintro i j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨⁅x,y⁆,F.lie_mem hx hy,π.map_lie ..⟩

/-- Build a polynomial trajectory with a given coefficient at each
index, provided zero is used off the given finite support. -/
theorem build {V : Type*} [LieRing V] [LieAlgebra ℚ V] {f : NilpotentLieFiltration V s}
    (S : Finset (Unit →₀ ℕ)) (v : (Unit →₀ ℕ) → V)
    (h : ∀ a, v a ∈ f.layer (deg a)) (hs : ∀ a, v a ≠ 0 → a ∈ S) :
    ∃ u : Transport.Orbit f, ∀ a, coefficients u.log a = v a := by
  let x : VectorPolynomial Unit ℚ V := coefficients.symm (Finsupp.onFinset S v hs)
  have he : ∀ a, coefficients x a = v a := by
    intro a
    rw [show coefficients x = _ from coefficients.apply_symm_apply _,Finsupp.onFinset_apply]
  have hx : f.Adapted (fun _ : Unit => 1) x :=
    (f.adapted_iff_coefficients _ _).mpr fun a => by rw [he]; exact h a
  exact ⟨NilpotentLieFiltration.polynomialOrbitOfLog x hx,he⟩

theorem lift_coefficients
    (y : Transport.Orbit B.realification)
    (P : (Unit →₀ ℕ) → (ℝ ⊗[ℚ] L) → Prop) (hP : ∀ a, P a 0)
    (h : ∀ a, ∃ v ∈ F.realification.layer (deg a),
      realificationLieHom π v = coefficients y.log a ∧ P a v) :
    ∃ x, projectOrbit F B π hf x = y ∧ ∀ a, P a (coefficients x.log a) := by
  classical
  have hi (a : Unit →₀ ℕ) : ∃ v ∈ F.realification.layer (deg a),
      realificationLieHom π v = coefficients y.log a ∧ P a v ∧
      (v ≠ 0 → a ∈ (coefficients y.log).support) := by
    by_cases ha : coefficients y.log a = 0
    · exact ⟨0,Submodule.zero_mem _,(map_zero _).trans ha.symm,hP a,
        fun hn => (hn rfl).elim⟩
    obtain ⟨v,hv,hv',hh⟩ := h a
    exact ⟨v,hv,hv',hh,fun _ => Finsupp.mem_support_iff.mpr ha⟩
  choose v hv he hp hs using hi
  obtain ⟨x,hx⟩ := build _ v hv hs
  refine ⟨x,?_,fun a => (hx a).symm ▸ hp a⟩
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (projectOrbit F B π hf x).log = y.log
  apply coefficients.injective
  ext a
  rw [Direct.projectOrbit_log,coefficients_map,hx]
  exact he a

theorem mem_target (y : Transport.Orbit B.realification) :
    y ∈ (target F B π hf).real.group ↔
      ∀ a, ∃ v ∈ F.realification.layer (deg a),
        realificationLieHom π v = coefficients y.log a := by
  rw [Transport.Target.mem_group]
  apply forall_congr'
  intro a
  change coefficients y.log a ∈ ((F.layer (deg a)).map π.toLinearMap).baseChange ℝ ↔ _
  rw [realification_map]
  rfl

theorem projection_range :
    (projectOrbit F B π hf).range = (target F B π hf).real.group := by
  ext y
  rw [mem_target]
  constructor
  · rintro ⟨x,rfl⟩ a
    refine ⟨coefficients x.log a,
      (F.realification.adapted_iff_coefficients _ _).mp x.adapted a,?_⟩
    rw [Direct.projectOrbit_log,coefficients_map]
    rfl
  · intro h
    obtain ⟨x,hx,_⟩ := lift_coefficients F B π hf y (fun _ _ => True) (fun _ => trivial)
      (fun a => by obtain ⟨u,hu,he⟩ := h a; exact ⟨u,hu,he,trivial⟩)
    exact ⟨x,hx⟩

theorem projection_surjective
    (hs : ∀ j, (F.layer j).map π.toLinearMap = B.layer j) :
    Function.Surjective (projectOrbit F B π hf) := by
  intro y
  change y ∈ (projectOrbit F B π hf).range
  rw [projection_range,Transport.Target.mem_group]
  intro a
  change coefficients y.log a ∈ ((F.layer (deg a)).map π.toLinearMap).baseChange ℝ
  rw [hs]
  exact (B.realification.adapted_iff_coefficients _ _).mp y.adapted a

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Changes
/-! # Geometry of the two smaller projections

Both children keep the same ambient target. Their projections need only
preserve the layers. For the quotient we also use surjectivity of the
map from the original source onto the quotient source.
-/

noncomputable section
noncomputable section

open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace Chowla.LocalLift
open Direct (projectOrbit)

variable {L M V : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing V] [LieAlgebra ℚ V]
  {s d e n k : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

theorem intrinsic_t2 (E : RationalFilteredNilmanifold V s n) :
    let := moduleTopology ℝ (ℝ ⊗[ℚ] V)
    T2Space (ℝ ⊗[ℚ] V) := by
  intro _
  let f := (E.basis.baseChange ℝ).equivFun
  exact T2Space.of_injective_continuous f.injective
    (IsModuleTopology.continuous_of_linearMap f.toLinearMap)

theorem projection_comp (F : NilpotentLieFiltration L s)
    (A : NilpotentLieFiltration V s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ V) (ψ : V →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ A.layer j)
    (hψ : ∀ j, ∀ x ∈ A.layer j, ψ x ∈ G.layer j)
    (hπ : ∀ j, ∀ x ∈ F.layer j, π x ∈ G.layer j)
    (he : ∀ x, ψ (φ x) = π x) :
    (projectOrbit A G ψ hψ).comp (projectOrbit F A φ hφ) = projectOrbit F G π hπ := by
  have h : ψ.toLinearMap.comp φ.toLinearMap = π.toLinearMap := LinearMap.ext he
  ext g : 1
  rw [MonoidHom.comp_apply]
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (projectOrbit A G ψ hψ (projectOrbit F A φ hφ g)).log = (projectOrbit F G π hπ g).log
  apply coefficients.injective
  ext i
  rw [Direct.projectOrbit_log,Direct.projectOrbit_log,Direct.projectOrbit_log,
    coefficients_map,coefficients_map,coefficients_map]
  change (ψ.toLinearMap.baseChange ℝ).comp (φ.toLinearMap.baseChange ℝ) (coefficients g.log i) =
    π.toLinearMap.baseChange ℝ (coefficients g.log i)
  rw [← LinearMap.baseChange_comp,h]

theorem restrict_layers (K : LieSubalgebra ℚ L) {E : RationalFilteredNilmanifold K s n}
    (hf : E.filtration = D.filtration.restrictLieSubalgebra K) :
    ∀ j, ∀ x ∈ E.filtration.layer j, K.incl x ∈ D.filtration.layer j := by
  rw [hf]
  exact fun _ _ hx => hx

def changeHeight (p : ℝ) : ℝ := ((p+3)^5+2)^4

theorem changeHeight_ge (hp : 0 ≤ p) : p ≤ changeHeight p := by
  have ha := le_power_budget (by positivity : 0 ≤ p+1) (by decide : 1 ≤ 5)
  rw [show p+1+2=p+3 by ring] at ha
  exact ((le_add_of_nonneg_right zero_le_one).trans ha).trans
    (le_power_budget (by positivity) (by decide : 1 ≤ 4))

theorem Data.restrict (h : Data D B π (k+1) p)
    (hp : 0 ≤ p) (K : LieSubalgebra ℚ L) {v : L} (hv : v ∉ K) (hπ : π v = 0)
    (E : RationalFilteredNilmanifold K s n)
    (hf : E.filtration = D.filtration.restrictLieSubalgebra K)
    (hE : E.GeometryComplexityLE p)
    (he : ∀ i j, rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ p) :
    Data E B (π.comp K.incl) k ((p+2)^4) := by
  have hp' := le_power_budget hp (by decide : 1 ≤ 4)
  refine ⟨hE.mono _ hp',h.target.mono _ hp',?_,?_,h.restrict_drop K hv hπ⟩
  · intro i j
    exact linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap hp
      (by rw [Fintype.card_fin]; exact h.source.1) (fun l t => h.height t l)
      (K.incl (E.basis j)) (he j) i
  · exact fun j x hx => h.layers j _ (restrict_layers K hf j x hx)

theorem quotient_layers (I : LieIdeal ℚ L) {E : RationalFilteredNilmanifold (L ⧸ I) s n}
    (hf : E.filtration = quotientFiltration D.filtration I) :
    ∀ j, ∀ x ∈ D.filtration.layer j, lieQuotientMap I x ∈ E.filtration.layer j := by
  rw [hf]
  exact fun _ x hx => ⟨x,hx,rfl⟩

theorem quotient_surjective (I : LieIdeal ℚ L) {E : RationalFilteredNilmanifold (L ⧸ I) s n}
    (hf : E.filtration = quotientFiltration D.filtration I) :
    Function.Surjective (projectOrbit D.filtration E.filtration (lieQuotientMap I)
      (quotient_layers I hf)) := by
  apply projection_surjective
  intro j
  rw [hf]
  rfl

theorem Data.quotient (h : Data D B π (k+1) p)
    (hp : 0 ≤ p) (I : LieIdeal ℚ L) (hI : ∀ x ∈ I, π x = 0)
    {v : L} (hv : v ∈ I) (hne : v ≠ 0)
    (E : RationalFilteredNilmanifold (L ⧸ I) s n)
    (hf : E.filtration = quotientFiltration D.filtration I)
    (hE : E.GeometryComplexityLE p)
    (he : ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤ p) :
    Data E B (lieQuotientDescend I π hI) k (changeHeight p) := by
  have hp' := changeHeight_ge hp
  refine ⟨hE.mono _ hp',h.target.mono _ hp',?_,?_,h.quotient_drop I hI hv hne⟩
  · obtain ⟨σ,hσ,hvals⟩ := exists_bounded_linear_section D.basis E.basis
      (lieQuotientMap I).toLinearMap (lieQuotientMap_surjective I) (one_le_ceil_exp p)
      (fun i j => rationalHeightLE_ceil_exp (he j i))
    have hb : (rationalSolveHeight (Fintype.card (Fin n)) ⌈Real.exp p⌉₊ : ℝ) ≤
        Real.exp ((p+3)^5) := by
      rw [show p+3=p+1+2 by ring]
      exact rationalSolveHeight_le_budget _ _ (by positivity)
        (by rw [Fintype.card_fin]; exact hE.1.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
    have hq : p ≤ (p+3)^5 := by
      rw [show p+3=p+1+2 by ring]
      exact (le_add_of_nonneg_right zero_le_one).trans
        (le_power_budget (by positivity) (by decide : 1 ≤ 5))
    intro i j
    have eq : lieQuotientDescend I π hI (E.basis j) = π (σ (E.basis j)) :=
      congrArg (lieQuotientDescend I π hI) (hσ _).symm
    rw [eq]
    exact linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap (hp.trans hq)
      (by rw [Fintype.card_fin]; exact h.source.1.trans hq)
      (fun l t => (h.height t l).trans hq) (σ (E.basis j))
      (fun l => rationalLogHeight_le_of_height (hvals l j) hb) i
  · intro j x hx
    rw [hf] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact h.layers j y hy

end Chowla.LocalLift
end
end
