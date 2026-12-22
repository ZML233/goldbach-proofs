import Mathlib
import Conjectures.Erdos.P436.Lattice
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C005Clusters
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C018PrimeTwist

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

-- Chowla.Transport.Flag
/-! # An abelian flag for a filtered subgroup of the trajectory group

At stage t the degree-j coefficient lies in the sum of the target
space and ambient filtration level max(t,j). Move the ambient level
to t+1 in descending order of j. Each step has a quotient of a single
homogeneous degree, even when the target filtration is smaller than the
one induced from the ambient group. -/

noncomputable section
noncomputable section
open OAI.Erdos3

namespace Chowla.Transport

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L s}

abbrev Orbit (F : NilpotentLieFiltration L s) :=
  F.PolynomialOrbit (fun _ : Unit => 1)

/-- Only inclusion, nesting, and the bracket condition are needed.
The target need not equal the induced filtration. -/
structure Target (F : NilpotentLieFiltration L s) where
  space : ℕ → Submodule ℚ L
  le : ∀ j, space j ≤ F.layer j
  mono : Antitone space
  bracket : ∀ {i j : ℕ} {x y : L}, x ∈ space i → y ∈ space j → ⁅x,y⁆ ∈ space (i+j)

def index (t k j : ℕ) := max j (if j < k then t else t+1)

namespace Target

variable (A : Target F) {t k i j : ℕ}

def cut (t k j : ℕ) : Submodule ℚ L :=
  A.space j ⊔ F.layer (index t k j)

theorem sub (t k j : ℕ) : A.space j ≤ A.cut t k j := le_sup_left

theorem ambient (t k j : ℕ) : A.cut t k j ≤ F.layer j :=
  sup_le (A.le j) (F.antitone (le_max_left _ _))

theorem nested (t k : ℕ) : Antitone (A.cut t k) := by
  intro i j hij
  apply sup_le_sup (A.mono hij)
  apply F.antitone
  unfold index
  split_ifs <;> omega

theorem down (t k j : ℕ) : A.cut t k j ≤ A.cut t (k+1) j := by
  apply sup_le_sup le_rfl
  apply F.antitone
  unfold index
  split_ifs <;> omega

theorem same (hjk : j ≠ k) (t : ℕ) : A.cut t k j = A.cut t (k+1) j := by
  unfold cut index
  split_ifs <;> first | rfl | omega

theorem higher (hkj : k < j) (t : ℕ) : A.cut t (k+1) j ≤ A.cut t k k := by
  rw [← A.same hkj.ne' t]
  exact A.nested _ _ hkj.le

theorem start : A.cut 1 2 = F.layer := by
  funext j
  have hj : index 1 2 j = max j 1 := by unfold index; split <;> omega
  rw [cut, hj]
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · simp [F.one_eq_top, show F.layer 0 = ⊤ from top_unique
      (F.one_eq_top ▸ F.antitone (by decide : 0 ≤ 1))]
  · rw [max_eq_left hj', sup_eq_right.mpr (A.le _)]

theorem transition (t : ℕ) : A.cut t 0 = A.cut (t+1) (t+2) := by
  funext j
  have h : index t 0 j = index (t+1) (t+2) j := by unfold index; split_ifs <;> omega
  rw [cut, cut, h]

theorem finish : A.cut s 0 = A.space := by
  funext j
  have hz : F.layer (index s 0 j) = ⊥ := by
    refine bot_unique ((F.antitone ?_).trans F.terminal.le)
    unfold index
    split_ifs <;> omega
  rw [cut, hz, sup_bot_eq]

private lemma bracket_bound {x y : L} (hx : x ∈ F.layer i) (hy : y ∈ F.layer j)
    (hxy : t ≤ i ∨ t ≤ j) {i' j' : ℕ} (hi : i' ≤ i) (hj : j' ≤ j) :
    ⁅x,y⁆ ∈ F.layer (index t k (i'+j')) := by
  have hx' : x ∈ F.layer (max i 1) := by
    rcases le_total i 1 with hh | hh
    · rw [max_eq_right hh, F.one_eq_top]; trivial
    rwa [max_eq_left hh]
  have hy' : y ∈ F.layer (max j 1) := by
    rcases le_total j 1 with hh | hh
    · rw [max_eq_right hh, F.one_eq_top]; trivial
    rwa [max_eq_left hh]
  exact F.antitone (by unfold index; split_ifs <;> omega) (F.lie_mem hx' hy')

theorem lie_next {x y : L} (hx : x ∈ A.cut t k i) (hy : y ∈ A.cut t k j)
    (r : ℕ) : ⁅x,y⁆ ∈ A.cut t r (i+j) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,hc,e,he,rfl⟩ := Submodule.mem_sup.mp hy
  have ht (d) : t ≤ index t k d := by unfold index; split <;> omega
  have hi (d) : d ≤ index t k d := le_max_left _ _
  rw [add_lie, lie_add, lie_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ (A.sub _ _ _ (A.bracket ha hc)) ?_)
    (Submodule.add_mem _ ?_ ?_)
  · exact (le_sup_right : F.layer (index t r _) ≤ A.cut t r _)
      (bracket_bound (A.le _ ha) he (Or.inr (ht _)) le_rfl (hi _))
  · exact (le_sup_right : F.layer (index t r _) ≤ A.cut t r _)
      (bracket_bound hb (A.le _ hc) (Or.inl (ht _)) (hi _) le_rfl)
  · exact (le_sup_right : F.layer (index t r _) ≤ A.cut t r _)
      (bracket_bound hb he (Or.inl (ht _)) (hi _) (hi _))

end Target
end Chowla.Transport
end
end

-- Chowla.Transport.Rational
/-! # Bounded rational coordinates for a two-level flag -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ} {F : NilpotentLieFiltration L s}

def boundedSet (e : Basis ι ℚ L) (H : ℕ) := {x : L | ∀ i, RationalHeightLE (e.repr x i) H}

def Spanned (e : Basis ι ℚ L) (H : ℕ) (U : Submodule ℚ L) : Prop :=
  Submodule.span ℚ (boundedSet e H ∩ (U : Set L)) = U

variable {e : Basis ι ℚ L} {H : ℕ} {U V : Submodule ℚ L}

lemma Spanned.of_family {κ : Type*} (v : κ → L) (hv : Submodule.span ℚ (Set.range v) = U)
    (hb : ∀ i j, RationalHeightLE (e.repr (v i) j) H) : Spanned e H U := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) ?_
  apply le_trans hv.ge
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨hb i, hv ▸ Submodule.subset_span (Set.mem_range_self i)⟩

lemma Spanned.sup (hu : Spanned e H U) (hv : Spanned e H V) :
    Spanned e H (U ⊔ V) := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) (sup_le ?_ ?_)
  · exact hu.ge.trans (Submodule.span_mono (Set.inter_subset_inter_right _
      (show (U:Set L) ⊆ ((U ⊔ V : Submodule ℚ L) : Set L) from (le_sup_left : U ≤ U ⊔ V))))
  · exact hv.ge.trans (Submodule.span_mono (Set.inter_subset_inter_right _
      (show (V:Set L) ⊆ ((U ⊔ V : Submodule ℚ L) : Set L) from (le_sup_right : V ≤ U ⊔ V))))

lemma span_boundedSet (e : Basis ι ℚ L) (hH : 1 ≤ H) :
    Submodule.span ℚ (boundedSet e H) = ⊤ := by
  classical
  apply top_unique
  rw [← e.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i,rfl⟩ j
  rw [Basis.repr_self, Finsupp.single_apply]
  split
  · exact rationalHeightLE_one hH
  exact rationalHeightLE_zero hH

lemma Spanned.flag [Fintype ι] (hu : Spanned e H U) (hv : Spanned e H V)
    (hH : 1 ≤ H) (h : V ≤ U) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ),
      (∀ j i, RationalHeightLE (e.repr (b j) i) H) ∧
      U = Submodule.span ℚ (b '' {i | 0 < w i}) ∧
      V = Submodule.span ℚ (b '' {i | 1 < w i}) := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  let W (i : Fin 2) := if i.val = 0 then U else V
  have hw : Antitone W := by
    intro i j hij
    unfold W
    split_ifs <;> first | exact le_rfl | exact h | omega
  have hs (i) : Spanned e H (W i) := by
    unfold W
    split <;> assumption
  obtain ⟨b, w, _, _, hb, hf⟩ := exists_sorted_flag_basis_from_spanning_set
    W hw (boundedSet e H) (span_boundedSet e hH) hs
  exact ⟨b, w, hb, hf 0, hf 1⟩

lemma baseChange_sup (U V : Submodule ℚ L) :
    (U ⊔ V).baseChange ℝ = U.baseChange ℝ ⊔ V.baseChange ℝ := by
  have h : Submodule.span ℚ ((U:Set L) ∪ (V:Set L)) = U ⊔ V := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  conv_lhs => rw [← h, Submodule.baseChange_span, Set.image_union, Submodule.span_union]
  simp only [← Submodule.baseChange_span, Submodule.span_eq]

def Target.real (A : Target F) : Target F.realification where
  space j := ((A.space j).baseChange ℝ).restrictScalars ℚ
  le j := Submodule.baseChange_mono ℝ (A.le j)
  mono _ _ h := Submodule.baseChange_mono ℝ (A.mono h)
  bracket {i j} _ _ ha hb := lie_mem_real_baseChange (A.space i) (A.space j)
    (A.space (i+j)) (fun _ hx _ hy => A.bracket hx hy) ha hb

theorem Target.real_cut (A : Target F) (t k j : ℕ) :
    A.real.cut t k j = ((A.cut t k j).baseChange ℝ).restrictScalars ℚ := by
  rw [cut, cut, baseChange_sup, Submodule.restrictScalars_sup]
  rfl

theorem real_flag {κ : Type*} (b : Basis κ ℚ L) (S : Set κ)
    (h : U = Submodule.span ℚ (b '' S)) :
    U.baseChange ℝ = Submodule.span ℝ ((b.baseChange ℝ) '' S) := by
  rw [h, Submodule.baseChange_span, Set.image_image]
  congr 2
  funext i
  exact (Basis.baseChange_apply ℝ b i).symm

end Chowla.Transport
end
end

-- Chowla.Transport.Orbit
/-! # Graded subgroups of one-variable polynomial trajectories -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.Transport

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L s}

abbrev Poly (L : Type*) [LieRing L] [LieAlgebra ℚ L] := VectorPolynomial Unit ℚ L
def monoIndex (n : ℕ) : Unit →₀ ℕ := Finsupp.single () n
def deg (a : Unit →₀ ℕ) : ℕ := Finsupp.weight (fun _ : Unit => (1:ℕ)) a

@[simp] theorem deg_monoIndex (n : ℕ) : deg (monoIndex n) = n := by
  simp [deg, monoIndex, Finsupp.weight_single]

@[simp] theorem monoIndex_deg (a : Unit →₀ ℕ) : monoIndex (deg a) = a := by
  apply Finsupp.ext
  intro i
  cases i
  simp [monoIndex, deg, Finsupp.weight_eq_sum]

def polySpace (W : ℕ → Submodule ℚ L) : Submodule ℚ (Poly L) := by
  refine { carrier := {p | ∀ α, coefficients p α ∈ W (deg α)},
           zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · intro p q hp hq α
    simpa only [map_add, Finsupp.add_apply] using (W _).add_mem (hp α) (hq α)
  · intro α
    simp
  · intro c p hp α
    simpa only [map_smul, Finsupp.smul_apply] using (W _).smul_mem c (hp α)

theorem polySpace_mono {U V : ℕ → Submodule ℚ L} (h : ∀ j, U j ≤ V j) :
    polySpace U ≤ polySpace V := fun _ hp a => h _ (hp a)

theorem mono_mem {W : ℕ → Submodule ℚ L} (a : Unit →₀ ℕ) {x : L}
    (hx : x ∈ W (deg a)) : monomial (R := ℚ) a x ∈ polySpace W := by
  intro b
  by_cases he : a = b
  · subst b
    simpa using hx
  · simp [he]

theorem poly_bracket {U V : ℕ → Submodule ℚ L}
    (h : ∀ i j : ℕ, ∀ x ∈ U i, ∀ y ∈ U j, ⁅x,y⁆ ∈ V (i+j))
    {p q : Poly L} (hp : p ∈ polySpace U) (hq : q ∈ polySpace U) :
    ⁅p,q⁆ ∈ polySpace V := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients p).support (coefficients q).support
    (fun α => monomial (R := ℚ) α (coefficients p α))
    (fun β => monomial (R := ℚ) β (coefficients q β))]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  rw [lie_monomial]
  apply mono_mem
  rw [show deg (a+b) = deg a + deg b from map_add _ _ _]
  exact h _ _ _ (hp a) _ (hq b)

namespace Target

variable (A : Target F)

def flag (t k : ℕ) : Subgroup (Orbit F) where
  carrier := {g | g.log ∈ polySpace (A.cut t k)}
  one_mem' := (polySpace _).zero_mem
  inv_mem' := fun hg => (polySpace _).neg_mem hg
  mul_mem' := by
    intro a b ha hb
    let K : LieSubalgebra ℚ (Poly L) :=
      { polySpace (A.cut t k) with
          lie_mem' := fun hx hy => poly_bracket (U := A.cut t k) (V := A.cut t k)
            (fun _ _ _ hx _ hy => A.lie_next hx hy k) hx hy }
    exact lieBCH_mem K s (a := a.log) (b := b.log) ha hb

theorem mem_flag {g : Orbit F} {t k : ℕ} :
    g ∈ A.flag t k ↔ ∀ a, coefficients g.log a ∈ A.cut t k (deg a) := Iff.rfl

theorem flag_start : A.flag 1 2 = ⊤ := by
  refine top_unique fun g _ => ?_
  rw [A.mem_flag, A.start]
  exact (F.adapted_iff_coefficients _ _).mp g.adapted

theorem flag_transition (t : ℕ) : A.flag t 0 = A.flag (t+1) (t+2) := by
  ext g
  rw [A.mem_flag, A.mem_flag, A.transition]

def group : Subgroup (Orbit F) := A.flag s 0

theorem mem_group {g : Orbit F} : g ∈ A.group ↔ ∀ a, coefficients g.log a ∈ A.space (deg a) := by
  rw [group, A.mem_flag, A.finish]

theorem group_le (t k : ℕ) : A.group ≤ A.flag t k :=
  fun _ h => A.mem_flag.mpr fun a => A.sub _ _ _ (A.mem_group.mp h a)

theorem flag_down (t k : ℕ) : A.flag t k ≤ A.flag t (k+1) :=
  fun _ h => A.mem_flag.mpr fun a => A.down _ _ _ (A.mem_flag.mp h a)

theorem flag_bch (hs : 1 ≤ s) {t k : ℕ} {g h : Orbit F}
    (hg : g ∈ A.flag t (k+1)) (hh : h ∈ A.flag t (k+1)) :
    (g*h).log - (g.log+h.log) ∈ polySpace (A.cut t k) :=
  lieBCH_sub_add_mem_submodule hs (polySpace (A.cut t (k+1))) _
    (polySpace_mono (A.down t k))
    (fun _ hp _ hq => poly_bracket (fun _ _ _ hx _ hy => A.lie_next hx hy k) hp hq)
    g.log h.log hg hh

theorem flag_kernel {t k : ℕ} {g : Orbit F} (hg : g ∈ A.flag t (k+1)) :
    g ∈ A.flag t k ↔ coefficients g.log (monoIndex k) ∈ A.cut t k k := by
  constructor
  · exact fun h => by simpa using A.mem_flag.mp h (monoIndex k)
  intro h
  apply A.mem_flag.mpr
  intro a
  by_cases he : deg a = k
  · have haa : monoIndex k = a := by rw [← he, monoIndex_deg]
    rw [haa] at h
    rw [he]
    exact h
  rw [A.same he t]
  exact A.mem_flag.mp hg a

end Target
end Chowla.Transport
end
end

-- Chowla.Transport.Images
/-! # Spanning families for nonadapted intrinsic group data -/

noncomputable section
noncomputable section
open Module OAI.Erdos3

namespace Chowla.Transport

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {e : Basis ι ℚ L} {f : Basis κ ℚ M}
    {s d H K : ℕ} {u : ℝ} {U : Submodule ℚ L}

lemma Spanned.mono (h : Spanned e H U) (hk : H ≤ K) : Spanned e K U := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) (h.ge.trans (Submodule.span_mono ?_))
  exact fun x hx => ⟨fun i => (hx.1 i).mono hk,hx.2⟩

lemma Spanned.image (h : Spanned e H U) (T : L →ₗ[ℚ] M)
    (hb : ∀ x ∈ boundedSet e H, T x ∈ boundedSet f K) : Spanned f K (U.map T) := by
  have he := congrArg (Submodule.map T) h
  rw [Submodule.map_span] at he
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) (he.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨hb x hx.1,x,hx.2,rfl⟩

lemma Spanned.linear [Fintype ι] (h : Spanned e H U) (T : L →ₗ[ℚ] M)
    (hu : 0 ≤ u) (hd : (Fintype.card ι : ℝ) ≤ u) (hh : (H:ℝ) ≤ Real.exp u)
    (hT : ∀ i k, rationalLogHeight (f.repr (T (e i)) k) ≤ u) :
    Spanned f ⌈Real.exp ((u+2)^4)⌉₊ (U.map T) :=
  h.image T (fun x hx k => rationalHeightLE_ceil_exp (linearMap_coordinate_logHeight
    e f T hu hd hT x (fun i => rationalLogHeight_le_of_height (hx i) hh) k))

lemma Spanned.rebase [Fintype ι] (h : Spanned e H U) (b : Basis κ ℚ L)
    (hu : 0 ≤ u) (hd : (Fintype.card ι : ℝ) ≤ u) (hh : (H:ℝ) ≤ Real.exp u)
    (hb : ∀ i k, rationalLogHeight (b.repr (e i) k) ≤ u) :
    Spanned b ⌈Real.exp ((u+2)^4)⌉₊ U := by
  simpa using h.linear (f := b) LinearMap.id hu hd hh hb

lemma Spanned.adapted (S : Set ι) (hH : 1 ≤ H) :
    Spanned e H (Submodule.span ℚ (e '' S)) := by
  classical
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) (Submodule.span_mono ?_)
  intro x hx
  refine ⟨?_,Submodule.subset_span hx⟩
  obtain ⟨i,_,rfl⟩ := hx
  intro j
  rw [Basis.repr_self, Finsupp.single_apply]
  split
  · exact rationalHeightLE_one hH
  exact rationalHeightLE_zero hH

lemma Spanned.adapted_image (S : Set ι) (T : L →ₗ[ℚ] M)
    (hT : ∀ i k, RationalHeightLE (f.repr (T (e i)) k) H) :
    Spanned f H ((Submodule.span ℚ (e '' S)).map T) := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) ?_
  conv_lhs => rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
  exact ⟨hT i,e i,Submodule.subset_span (Set.mem_image_of_mem e hi),rfl⟩

variable (D : RationalFilteredNilmanifold L s d)

private lemma zero_eq_one : D.filtration.layer 0 = D.filtration.layer 1 := by
  rw [D.filtration.one_eq_top]
  exact top_unique (D.filtration.one_eq_top ▸ D.filtration.antitone (by decide : 0 ≤ 1))

theorem intrinsic_spanned (hD : D.GeometryComplexityLE u) (j : ℕ) :
    Spanned D.basis ⌈Real.exp u⌉₊ (D.filtration.layer j) := by
  have h (j : ℕ) (hj : 1 ≤ j) : Spanned D.basis ⌈Real.exp u⌉₊ (D.filtration.layer j) := by
    obtain ⟨b,hb⟩ := D.exists_positive_layer_basis j hj hD
    exact span_inter_eq_of_spanning_family _ b b.span_eq _
      (fun i k => rationalHeightLE_ceil_exp (hb i k))
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_eq_one]
    exact h _ le_rfl
  exact h _ hj

theorem intrinsic_image_spanned (hD : D.GeometryComplexityLE u) (T : L →ₗ[ℚ] M)
    (hT : ∀ i k, rationalLogHeight (f.repr (T (D.basis i)) k) ≤ u) (j : ℕ) :
    Spanned f ⌈Real.exp ((u+2)^4)⌉₊ ((D.filtration.layer j).map T) := by
  have hu := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have hd : (Fintype.card (Fin d) : ℝ) ≤ u := by simpa using hD.1
  have h (j : ℕ) (hj : 1 ≤ j) :
      Spanned f ⌈Real.exp ((u+2)^4)⌉₊ ((D.filtration.layer j).map T) := by
    obtain ⟨b,hb⟩ := D.exists_positive_layer_basis j hj hD
    have hs := congrArg (Submodule.map (D.filtration.layer j).subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hs
    refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) ?_
    conv_lhs => rw [← hs, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
    exact ⟨fun k => rationalHeightLE_ceil_exp (linearMap_coordinate_logHeight
      D.basis f T hu hd hT (b i : L) (hb i) k), b i, (b i).property, rfl⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_eq_one]
    exact h _ le_rfl
  exact h _ hj

end Chowla.Transport
end
end

-- Chowla.Transport.Growth
/-! # The cost class used in the finite descent

The input dimension is at most p. The input heights and coefficient
bounds are at most exp p. Every cost below is at most exp of a fixed
polynomial in p, uniformly over all these inputs. -/

noncomputable section
noncomputable section
open OAI.Erdos3 Polynomial

namespace Chowla.Transport

def parameter (d H D : ℕ) : ℝ :=
  (d:ℝ)+1 + Real.log ((H:ℝ)+1) + (Real.log ((D:ℝ)+1) + Real.log ((D:ℝ)+1))

def productCap (C K d H D : ℕ) :=
  max D (max ⌈Real.exp ((parameter d H D + C)^C)⌉₊
    ⌈Real.exp ((parameter d H D + K)^K)⌉₊)

lemma parameter_bounds (d H D : ℕ) :
    1 ≤ parameter d H D ∧ (d:ℝ) ≤ parameter d H D ∧
    (H:ℝ) ≤ Real.exp (parameter d H D) ∧
    (D:ℝ)^2 ≤ Real.exp (parameter d H D) ∧
    (D:ℝ) ≤ Real.exp (parameter d H D) := by
  have hh := Real.log_nonneg (show 1 ≤ (H:ℝ)+1 by simp)
  have hd := Real.log_nonneg (show 1 ≤ (D:ℝ)+1 by simp)
  have h₁ : Real.log ((H:ℝ)+1) ≤ parameter d H D := by
    unfold parameter; linarith [Nat.cast_nonneg (α := ℝ) d]
  have h₂ : Real.log ((D:ℝ)+1) + Real.log ((D:ℝ)+1) ≤ parameter d H D := by
    unfold parameter; linarith [Nat.cast_nonneg (α := ℝ) d]
  have h₃ := Real.exp_le_exp.mpr h₁
  have h₄ := Real.exp_le_exp.mpr h₂
  rw [Real.exp_log (by positivity)] at h₃
  rw [Real.exp_add, Real.exp_log (by positivity)] at h₄
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold parameter; linarith [Nat.cast_nonneg (α := ℝ) d]
  · unfold parameter; linarith
  · linarith
  · nlinarith [Nat.cast_nonneg (α := ℝ) D]
  · nlinarith [Nat.cast_nonneg (α := ℝ) D]

structure Data where
  d : ℕ
  H : ℕ
  D : ℕ
  p : ℝ
  hp : 0 ≤ p
  hd : (d:ℝ) ≤ p
  hh : (H:ℝ) ≤ Real.exp p
  hb : (D:ℝ) ≤ Real.exp p

def Cost (f : Data → ℕ) :=
  ∃ R : Polynomial ℕ, ∀ u : Data, (f u:ℝ) ≤ Real.exp (R.eval₂ (Nat.castRingHom ℝ) u.p)

namespace Cost
variable {f g : Data → ℕ}

theorem bound (h : Cost f) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : Data, (f u:ℝ) ≤ Real.exp ((u.p + C)^C) := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget R
  exact ⟨C,hC,fun u => (hR u).trans (Real.exp_le_exp.mpr (h u.p u.hp))⟩

lemma down (hg : Cost g) (h : ∀ u, f u ≤ g u) : Cost f := by
  obtain ⟨R,hR⟩ := hg
  exact ⟨R, fun u => (Nat.cast_le.mpr (h u)).trans (hR u)⟩

private lemma le_exp (x : ℝ) : x ≤ Real.exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

lemma const (a : ℕ) : Cost (fun _ => a) := by
  refine ⟨C a, fun u => ?_⟩
  simpa using (le_exp (a:ℝ))

lemma dim : Cost Data.d := by
  refine ⟨X, fun u => ?_⟩
  simpa using u.hd.trans (le_exp u.p)

lemma height : Cost Data.H := ⟨X, fun u => by simpa using u.hh⟩
lemma input : Cost Data.D := ⟨X, fun u => by simpa using u.hb⟩

lemma mul (hf : Cost f) (hg : Cost g) : Cost (fun u => f u * g u) := by
  obtain ⟨R,hR⟩ := hf
  obtain ⟨S,hS⟩ := hg
  refine ⟨R+S, fun u => ?_⟩
  rw [Nat.cast_mul, eval₂_add, Real.exp_add]
  exact mul_le_mul (hR u) (hS u) (Nat.cast_nonneg _) (Real.exp_pos _).le

private lemma add_exp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.exp x + Real.exp y ≤ Real.exp (x+y+1) := by
  have h₁ := Real.exp_le_exp.mpr (show x ≤ x+y by linarith)
  have h₂ := Real.exp_le_exp.mpr (show y ≤ x+y by linarith)
  rw [Real.exp_add (x+y)]
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos (x+y)]

lemma add (hf : Cost f) (hg : Cost g) : Cost (fun u => f u + g u) := by
  obtain ⟨R,hR⟩ := hf
  obtain ⟨S,hS⟩ := hg
  refine ⟨R+S+1, fun u => ?_⟩
  rw [Nat.cast_add, eval₂_add, eval₂_add, eval₂_one]
  exact (add_le_add (hR u) (hS u)).trans
    (add_exp (natPolynomial_eval_nonneg R u.hp) (natPolynomial_eval_nonneg S u.hp))

lemma sup (hf : Cost f) (hg : Cost g) : Cost (fun u => max (f u) (g u)) :=
  (hf.add hg).down (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

lemma pow (hf : Cost f) (n : ℕ) : Cost (fun u => f u ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma dim_pow (hf : Cost f) : Cost (fun u => f u ^ u.d) := by
  obtain ⟨R,hR⟩ := hf
  refine ⟨X*R, fun u => ?_⟩
  rw [Nat.cast_pow, eval₂_mul, eval₂_X]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (hR u) _).trans
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right u.hd
    (natPolynomial_eval_nonneg R u.hp))

private lemma rounded (a : ℕ) (hf : Cost f) :
    Cost (fun u => ⌈Real.exp ((parameter u.d u.H (f u) + a)^a)⌉₊) := by
  obtain ⟨R,hR⟩ := height.add (const 1)
  obtain ⟨S,hS⟩ := hf.add (const 1)
  let Q : Polynomial ℕ := (X+1+R+(S+S)+C a)^a
  refine ⟨Q+0+1, fun u => ?_⟩
  have hh := Real.log_le_log (by positivity) (hR u)
  have hd := Real.log_le_log (by positivity) (hS u)
  rw [Real.log_exp, Nat.cast_add, Nat.cast_one] at hh hd
  have hq : (parameter u.d u.H (f u) + a)^a ≤ Q.eval₂ (Nat.castRingHom ℝ) u.p := by
    simp only [Q, eval₂_pow, eval₂_add, eval₂_C, eval₂_X, eval₂_one, Nat.coe_castRingHom]
    apply pow_le_pow_left₀ (add_nonneg (zero_le_one.trans (parameter_bounds _ _ _).1)
      (Nat.cast_nonneg _))
    unfold parameter
    exact add_le_add (add_le_add (add_le_add (add_le_add u.hd le_rfl) hh)
      (add_le_add hd hd)) le_rfl
  rw [eval₂_add, eval₂_add, eval₂_zero, eval₂_one]
  apply (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans
  exact (add_le_add (Real.exp_le_exp.mpr hq) (Real.exp_zero.ge)).trans
    (add_exp (natPolynomial_eval_nonneg Q u.hp) le_rfl)

lemma product (C K : ℕ) (hf : Cost f) :
    Cost (fun u => productCap C K u.d u.H (f u)) :=
  hf.sup ((rounded C hf).sup (rounded K hf))

end Cost
end Chowla.Transport
end
end

-- Chowla.Vertical.Scalar
/-! # Scalar projection of a one-variable vector polynomial -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators
namespace Chowla.Vertical
open Transport

theorem scalar_orbit {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : V →ₗ[ℚ] ℝ) (P : VectorPolynomial Unit ℚ V) {s : ℕ}
    (hd : DegreeLE (fun _ => 1) s P) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ s ∧ ∀ n : ℤ,
      L (eval (fun _ => (n:ℚ)) P) = Q.eval (n:ℝ) := by
  classical
  let f (a : Unit →₀ ℕ) := Polynomial.monomial (deg a) (L (coefficients P a))
  refine ⟨∑ a ∈ (coefficients P).support, f a,
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun a ha =>
      (Polynomial.natDegree_monomial_le _).trans ((degreeLE_iff _ _ _).mp hd a ha)),?_⟩
  intro n
  have ha (a : Unit →₀ ℕ) : (a.prod fun _ i => (n:ℚ)^i) = (n:ℚ)^deg a := by
    conv_lhs => rw [← monoIndex_deg a]
    simp only [monoIndex,Finsupp.prod_single_index,pow_zero]
  conv_lhs => rw [← sum_monomial_coefficients P]
  simp only [Finsupp.sum,map_sum,eval_monomial,ha,map_smul,Polynomial.eval_finsetSum,
    f,Polynomial.eval_monomial]
  exact sum_congr rfl fun a _ => by simp [Rat.smul_def,mul_comm]

end Chowla.Vertical
end
end

-- Chowla.PrimeTwist.ExpPoly
/-!
# Polynomial approximation in the logarithmic variable

An affine multiple of exp(i u/Y) with coefficients of size Y^A admits
a degree A+2 approximation on the required fixed interval. For i=0 the
formula is exact with arbitrary coefficients.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N A i : ℕ} {Y u a b : ℝ}

/-- The degree A+1 truncation of exp(y u) as a polynomial in u. -/
def expPoly (A : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ j ∈ range (A + 2), C (y ^ j / j.factorial) * X ^ j

theorem expPoly_degree (A : ℕ) (y : ℝ) : (expPoly A y).natDegree ≤ A+1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

theorem expPoly_eval (A : ℕ) (y u : ℝ) :
    (expPoly A y).eval u = ∑ j ∈ range (A+2), (y * u) ^ j / j.factorial := by
  rw [expPoly, eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow, div_mul_eq_mul_div]

theorem expPoly_zero (A : ℕ) (u : ℝ) : (expPoly A 0).eval u = 1 := by
  rw [expPoly_eval, zero_mul, sum_eq_single 0]
  · simp
  · exact fun j _ hj => by simp [zero_pow hj]
  · simp

def affineExpPoly (A : ℕ) (a b y : ℝ) : ℝ[X] := (C a + C b * X) * expPoly A y

theorem affineExpPoly_degree (A : ℕ) (a b y : ℝ) :
    (affineExpPoly A a b y).natDegree ≤ A+2 := by
  have h : (C a + C b * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  refine natDegree_mul_le.trans ((Nat.add_le_add h (expPoly_degree _ _)).trans ?_)
  omega

theorem affineExpPoly_eval (A : ℕ) (a b y u : ℝ) :
    (affineExpPoly A a b y).eval u = (a + b * u) * (expPoly A y).eval u := by
  simp only [affineExpPoly, eval_mul, eval_add, eval_C, eval_X]

/-- A fixed bound for the Taylor error on one chart term. -/
def expPolyCost (N A : ℕ) : ℝ :=
  (1 + ((A + 3 : ℕ) : ℝ)) * ((N : ℝ) * ((A + 3 : ℕ) : ℝ)) ^ (A+2) *
    (((A + 2).succ : ℕ) / (((A + 2).factorial : ℝ) * (A + 2 : ℕ)))

theorem expPolyCost_nonneg (N A : ℕ) : 0 ≤ expPolyCost N A := by
  unfold expPolyCost
  positivity

theorem affineExp_error (hY : 1 ≤ Y) (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y)
    (hi : i ≤ N) (ha : i ≠ 0 → |a| ≤ Y ^ A) (hb : i ≠ 0 → |b| ≤ Y ^ A)
    (hu : |u| ≤ ((A + 3 : ℕ) : ℝ)) :
    |(a + b * u) * Real.exp ((i : ℝ) / Y * u) -
      (affineExpPoly A a b ((i : ℝ) / Y)).eval u| ≤ expPolyCost N A := by
  rw [affineExpPoly_eval]
  by_cases hz : i = 0
  · subst i
    simpa only [Nat.cast_zero, zero_div, zero_mul, Real.exp_zero, expPoly_zero,
      sub_self, abs_zero] using expPolyCost_nonneg N A
  have hY₀ : 0 < Y := by linarith
  let M : ℝ := ((A + 3 : ℕ) : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hv : |(i : ℝ) / Y * u| ≤ (N : ℝ) * M / Y := by
    rw [div_mul_eq_mul_div, abs_div, abs_of_pos hY₀, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr hi) hu
      (abs_nonneg _) (Nat.cast_nonneg _)) hY₀.le
  have h₁ : |(i : ℝ) / Y * u| ≤ 1 := hv.trans ((div_le_one hY₀).mpr hN)
  have hcoef : |a + b * u| ≤ (1 + M) * Y ^ A := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul, one_mul, mul_comm M]
    exact add_le_add (ha hz) (mul_le_mul (hb hz) hu (abs_nonneg _) (by positivity))
  have hpow : Y ^ A * |(i : ℝ) / Y * u| ^ (A+2) ≤ ((N : ℝ) * M) ^ (A+2) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv (A+2))
      (by positivity)).trans ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by omega)) (by positivity)
  rw [← mul_sub, abs_mul, expPoly_eval]
  refine (mul_le_mul hcoef (Real.exp_bound h₁ (show 0 < A+2 by omega))
    (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc (1 + M)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
    (by positivity)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ExpChart
/-!
# Replacing exponential charts by polynomial charts

Taylor truncation at the coefficient growth exponent gives an error
depending only on that exponent and the number of frequencies.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N A : ℕ} {Y u : ℝ} {f : ℝ → ℝ}

/-- A finite sum of affine multiples of real exponentials with
polynomially bounded coefficients away from the zero frequency. -/
def ExpChart (N A : ℕ) (Y : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ,
    (∀ i ∈ range (N+1), i ≠ 0 → |a i| ≤ Y ^ A ∧ |b i| ≤ Y ^ A) ∧
    ∀ u, f u = ∑ i ∈ range (N+1), (a i + b i * u) * Real.exp ((i : ℝ) / Y * u)

def chartApproxError (N A : ℕ) : ℝ := ((N+1 : ℕ) : ℝ) * expPolyCost N A

theorem chartApproxError_nonneg (N A : ℕ) : 0 ≤ chartApproxError N A :=
  mul_nonneg (Nat.cast_nonneg _) (expPolyCost_nonneg _ _)

theorem ExpChart.approximate (h : ExpChart N A Y f) (hY : 1 ≤ Y)
    (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) :
    ∃ p : ℝ[X], p.natDegree ≤ A+2 ∧ ∀ u, |u| ≤ ((A + 3 : ℕ) : ℝ) →
      |f u - p.eval u| ≤ chartApproxError N A := by
  obtain ⟨a, b, hab, he⟩ := h
  let g := fun i : ℕ => affineExpPoly A (a i) (b i) ((i : ℝ) / Y)
  refine ⟨∑ i ∈ range (N+1), g i, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun _ _ => affineExpPoly_degree _ _ _ _
  · intro u hu
    rw [he, eval_finsetSum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (N+1), expPolyCost N A := by
        refine sum_le_sum fun i hi => affineExp_error hY hN
          (Nat.le_of_lt_succ (mem_range.mp hi)) ?_ ?_ hu
        · exact fun h => (hab i hi h).1
        · exact fun h => (hab i hi h).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, chartApproxError]

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ExpGraph
/-!
# Horizontal obstruction for exponential charts

The displacement is precisely the logarithm of the ratio of
the labelled positions. The approximation step uses the A+3 samples
required to descend in the polynomial degree.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J N A : ℕ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {Z : ι → ℝ → ℝ}
  {W L : α → ℝ} {D K F R Y Q : ℝ}

/-- Exponential charts together with their prescribed affine edge drifts.
Only the A+3 consecutive integer samples 0 through A+2 are used. -/
structure ExpGraph (N A : ℕ) (W L : α → ℝ) (K F Y : ℝ) (X : ι → ℝ)
    (Z : ι → ℝ → ℝ) (E : Edges ι) (V : Finset ι) : Prop where
  chart : ∀ i ∈ V, ExpChart N A Y (Z i)
  edge : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E i j →
    ∃ (v : α → ℝ) (b : ℝ), EdgeLift W K (delta Y X i j p q) v ∧
      ∀ t ∈ range (A+2+1), |Z i t - Z j ((t : ℝ) - delta Y X i j p q) - b -
        (∑ r, L r * v r) * t| ≤ F

theorem ExpGraph.approximate (h : ExpGraph N A W L K F Y X Z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) :
    ∃ P : ι → Polynomial ℝ, ChartGraph (A+2) W L K (F + 2 * chartApproxError N A) Y X P E V := by
  have hv : ∀ i, ∃ p : Polynomial ℝ, p.natDegree ≤ A+2 ∧
      ∀ u, i ∈ V → |u| ≤ ((A+3 : ℕ) : ℝ) → |Z i u - p.eval u| ≤ chartApproxError N A := by
    intro i
    by_cases hi : i ∈ V
    · obtain ⟨p, hdeg, hu⟩ := (h.chart i hi).approximate hp.hY hN
      exact ⟨p, hdeg, fun u _ => hu u⟩
    · exact ⟨0, by simp, fun u h => (hi h).elim⟩
  choose P hdeg hu using hv
  refine ⟨P, fun i _ => hdeg i, ?_⟩
  intro i hi j hj p q hpq
  obtain ⟨v, b, hv, he⟩ := h.edge i hi j hj hpq
  refine ⟨v, b, hv, ?_⟩
  intro t ht
  have ht' : (t : ℝ) + 1 ≤ ((A+3 : ℕ) : ℝ) := by
    exact_mod_cast (mem_range.mp ht)
  have h₁ : |(t : ℝ)| ≤ ((A+3 : ℕ) : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    linarith
  have h₂ : |(t : ℝ) - delta Y X i j p q| ≤ ((A+3 : ℕ) : ℝ) :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [delta_small hp hpq])
  have hx := hu i _ hi h₁
  have hy := hu j _ hj h₂
  have hh := he t ht
  rw [abs_le] at hx hy hh ⊢
  constructor <;> linarith

theorem ExpGraph.obstruction (h : ExpGraph N A W L K F Y X Z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hF : 0 < F) (hc : HasColumn W L D)
    (hd : ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max D (2 * R + 2))
      (max (chartMargin A R (F + 2 * chartApproxError N A)) (2 * R + 1)) := by
  obtain ⟨P, hg⟩ := h.approximate hp hN
  have hf := chartApproxError_nonneg N A
  exact hg.obstruction hp hs (by positivity) hc hd

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartCoordinates
/-!
# Polynomial coordinates and the logarithmic chart

At positive indices only, bound the coefficients after rescaling by
the local center. The change of coordinates turns the edge dilation
into a translation by the exact logarithmic displacement.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]
  {B : Bracket α} {W : α → ℝ} {Y h x : ℝ} {N A : ℕ}

/-- A coordinate polynomial expressed through degree N. -/
def coeffEval (N : ℕ) (a : ℕ → ℝ) (t : ℝ) := ∑ i ∈ range (N+1), a i * t ^ i

def vectorEval (N : ℕ) (a : ℕ → α → ℝ) (t : ℝ) :=
  fun j => coeffEval N (fun i => a i j) t

def chartPoint (h x Y u : ℝ) : ℝ := h * x * Real.exp (u / Y)

def chartValue (B : Bracket α) (W : α → ℝ) (N : ℕ)
    (v : ℕ → α → ℝ) (z : ℕ → ℝ) (h x Y u : ℝ) : ℝ :=
  corrected B W u (vectorEval N v (chartPoint h x Y u)) (coeffEval N z (chartPoint h x Y u))

theorem Bracket.eval_vector (B : Bracket α) (W : α → ℝ) (N : ℕ) (v : ℕ → α → ℝ) (t : ℝ) :
    B.apply W (vectorEval N v t) = ∑ i ∈ range (N+1), B.apply W (v i) * t ^ i := by
  simp only [apply, vectorEval, coeffEval]
  conv_lhs =>
    arg 2
    ext j
    rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- A coefficient restriction only at positive indices. -/
def ChartHeight (B : Bracket α) (W : α → ℝ) (N A : ℕ) (h x Y : ℝ)
    (v : ℕ → α → ℝ) (z : ℕ → ℝ) : Prop :=
  ∀ i ∈ range (N+1), i ≠ 0 →
    |z i * (h*x)^i| ≤ Y ^ A ∧ |B.apply W (v i) * (h*x)^i| ≤ Y ^ A

theorem ChartHeight.chart {v : ℕ → α → ℝ} {z : ℕ → ℝ}
    (hh : ChartHeight B W N A h x Y v z) :
    ExpChart N A Y (chartValue B W N v z h x Y) := by
  refine ⟨fun i => z i * (h*x)^i, fun i => B.apply W (v i) * (h*x)^i, hh, ?_⟩
  intro u
  rw [chartValue, corrected, B.eval_vector, coeffEval, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [chartPoint, mul_pow, ← Real.exp_nat_mul, show (i : ℝ) / Y * u = i * (u/Y) by ring]
  ring

theorem chartPoint_shift (h : ℝ) {p q : ℕ} {x y u : ℝ}
    (hY : 0 < Y) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    chartPoint h y Y (u - Y * Real.log ((q * y) / (p * x))) =
      p * (chartPoint h x Y u / q) := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [chartPoint, chartPoint, sub_div, mul_div_cancel_left₀ _ hY.ne', Real.exp_sub,
    Real.exp_log (by positivity)]
  field_simp

theorem chartPoint_right (h x Y u : ℝ) {q : ℕ} (hq : 0 < q) :
    (q : ℝ) * (chartPoint h x Y u / q) = chartPoint h x Y u :=
  mul_div_cancel₀ _ (by positivity)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.HorizontalForm
/-!
# Returning to the original time interval

A small integer combination of the logarithmic horizontal direction
controls the same combination of the original polynomial coordinates
on the entire local interval.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]
  {W : α → ℝ} {D L h x Y t K : ℝ} {N : ℕ}

def localTime (h x Y t : ℝ) : ℝ := Y * Real.log (t / (h*x))

theorem localTime_bound (hY : 2 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (ht : |t - h*x| ≤ h) : |localTime h x Y t| ≤ 2 := by
  have hY₀ : 0 < Y := by linarith
  have hx₀ := hY₀.trans_le hx
  have htx : h * (Y/2) ≤ t := by
    rw [abs_le] at ht
    nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
  have hxx : h * (Y/2) ≤ h*x := mul_le_mul_of_nonneg_left (by linarith) hh.le
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) htx
  rw [localTime, abs_mul, abs_of_pos hY₀, Real.log_div ht₀.ne' (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_log_sub_le (by positivity) htx hxx).trans
    (div_le_div_of_nonneg_right ht (by positivity))) hY₀.le).trans ?_
  exact le_of_eq (by field_simp)

theorem localTime_point (hY : 2 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (ht : |t - h*x| ≤ h) : chartPoint h x Y (localTime h x Y t) = t := by
  have hY₀ : 0 < Y := by linarith
  have hx₀ := hY₀.trans_le hx
  have ht₀ : 0 < t := by
    rw [abs_le] at ht
    nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
  rw [chartPoint, localTime, mul_div_cancel_left₀ _ hY₀.ne', Real.exp_log (by positivity),
    mul_div_cancel₀ _ (by positivity)]

def formSize (r : ℕ) (D L K : ℝ) : ℝ := (r : ℝ) * D * K + 2 * L

theorem form_bound (hY : 2 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    {m : α → ℤ} (hm : ∀ r, |(m r : ℝ)| ≤ D) (hD : 0 ≤ D)
    (hL : |∑ r, (m r : ℝ) * W r| ≤ L)
    {v : ℕ → α → ℝ} (hv : ∀ u, |u| ≤ 2 →
      ∀ r, |chartResidual W u (vectorEval N v (chartPoint h x Y u)) r| ≤ K)
    (ht : |t - h*x| ≤ h) :
    |∑ r, (m r : ℝ) * vectorEval N v t r| ≤ formSize (Fintype.card α) D L K := by
  let u := localTime h x Y t
  have hu := localTime_bound hY hx hh ht
  have hf := hv u hu
  rw [show chartPoint h x Y u = t from localTime_point hY hx hh ht] at hf
  let e := chartResidual W u (vectorEval N v t)
  have he : ∀ r, vectorEval N v t r = e r + u * W r :=
    fun r => (sub_add_cancel _ _).symm
  have hid : (∑ r, (m r : ℝ) * vectorEval N v t r) =
      (∑ r, (m r : ℝ) * e r) + u * ∑ r, (m r : ℝ) * W r := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [he r]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : α, D * K := by
        exact sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hm i) (hf i) (abs_nonneg _) hD
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  · rw [abs_mul]
    exact mul_le_mul hu hL (abs_nonneg _) (by norm_num)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.CentralGraph
/-!
# From central comparisons to corrected exponential charts

A constant integral right horizontal factor and a constant real central
factor suffice. Only finitely many bounded-error comparisons are needed.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {J N A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {D K R h Y Q : ℝ}

/-- Comparison with a constant right factor and a bounded left factor
at common parameter t. -/
def CentralComparison (B : Bracket α) (N : ℕ)
    (vx vy : ℕ → α → ℝ) (zx zy : ℕ → ℝ) (p q : ℕ) (c : α → ℝ) (b K t : ℝ) : Prop :=
  ∃ (e : α → ℝ) (g : ℝ), (∀ r, |e r| ≤ K) ∧ |g| ≤ K ∧
    vectorEval N vx (q * t) = e + vectorEval N vy (p * t) + c ∧
    coeffEval N zx (q * t) - coeffEval N zy (p * t) = b + g +
      B.apply e (vectorEval N vy (p * t)) + B.apply (e + vectorEval N vy (p * t)) c

structure CentralGraph (B : Bracket α) (W : α → ℝ) (N A : ℕ) (K h Y : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (E : Edges ι) (V : Finset ι) : Prop where
  height : ∀ i ∈ V, ChartHeight B W N A h (X i) Y (v i) (z i)
  horizontal : ∀ i ∈ V, ∀ u : ℝ, |u| ≤ ((A+3 : ℕ) : ℝ) →
    ∀ r, |chartResidual W u (vectorEval N (v i) (chartPoint h (X i) Y u)) r| ≤ K
  edge : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E i j →
    ∃ (c : α → ℤ) (b : ℝ),
      (∀ r, |(c r : ℝ) - delta Y X i j p q * W r| ≤ K) ∧
      ∀ t ∈ range (A+2+1),
        CentralComparison B N (v i) (v j) (z i) (z j) p q (fun r => c r) b K
          (chartPoint h (X i) Y t / q)

theorem CentralGraph.expGraph (g : CentralGraph B W N A K h Y X v z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D) (hK : 0 ≤ K) :
    ExpGraph N A W (B.row W) K (driftError (Fintype.card α) D K) Y X
      (fun i => chartValue B W N (v i) (z i) h (X i) Y) E V := by
  refine ⟨fun i hi => (g.height i hi).chart, ?_⟩
  intro i hi j hj p q hpq
  obtain ⟨c, b, hc, he⟩ := g.edge i hi j hj hpq
  let C := fun r => (c r : ℝ)
  let Δ := delta Y X i j p q
  refine ⟨chartResidual W Δ C, b - Δ * B.apply W (chartResidual W Δ C),
    ⟨hc, fun r => ⟨c r, ?_⟩⟩, ?_⟩
  · change (c r : ℝ) - Δ * W r + W r * Δ = c r
    ring
  intro t ht
  obtain ⟨hp', hq'⟩ := hp.labels hpq
  have hp₀ := (hp.primes p hp').pos
  have hq₀ := (hp.primes q hq').pos
  have hs : chartPoint h (X j) Y ((t : ℝ) - Δ) =
      p * (chartPoint h (X i) Y t / q) :=
    chartPoint_shift h hp.ypos hp₀ hq₀ (hp.xpos i) (hp.xpos j)
  obtain ⟨e, a, he', ha, hxy, hz⟩ := he t ht
  rw [chartPoint_right _ _ _ _ hq₀, ← hs] at hxy hz
  have ht' : (t : ℝ) + 1 ≤ ((A+3 : ℕ) : ℝ) := by exact_mod_cast mem_range.mp ht
  have ht'' : |(t : ℝ) - Δ| ≤ ((A+3 : ℕ) : ℝ) :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      unfold Δ
      linarith [delta_small hp hpq])
  exact corrected_bound hB hK hxy hz he' ha (g.horizontal j hj _ ht'') hc

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.CentralObstruction
/-!
# Terminal obstruction after the central lift

The size of the obstruction is explicit, as are the graph density,
height and inverse-polynomial loss required for this step.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] {J N A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {D K R h Y Q : ℝ}

/-- The size of a central comparison error after correction and truncation. -/
def centralLoss (r N A : ℕ) (D K : ℝ) :=
  driftError r D K + 2 * chartApproxError N A

def centralMargin (r N A : ℕ) (D K R : ℝ) :=
  max (chartMargin A R (centralLoss r N A D K)) (2 * R + 1)

theorem CentralGraph.obstruction (g : CentralGraph B W N A K h Y X v z E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D)
    (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) (hK : 1 ≤ K)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hd : ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max (2 * D) (2 * R + 2))
      (centralMargin (Fintype.card α) N A D K R) := by
  have hK' := zero_lt_one.trans_le hK
  have hD := hB.nonneg
  exact (g.expGraph hp hB hK'.le).obstruction hp hN hs
    (by unfold driftError; positivity) (hB.column W) hd

/-- Uniform terminal geometry for bounded degree and polynomial height,
including the actual sharp prime interval and its logarithmic cutoff. -/
theorem eventually_central_obstruction (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q K R : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → 1 ≤ K → R ≤ Y →
    ∀ {α ι : Type*} [Fintype α] (B : Bracket α) (W : α → ℝ) (J N A : ℕ) (D h : ℝ)
      (E : Edges ι) (V : Finset ι) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ),
      (Fintype.card α : ℝ) ≤ Y → (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y → 0 < J →
      (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
      (∀ t, |W t| ≤ Y ^ C) → B.Bounded D →
      Positions E X (dyadicPrimes Q) Y Q → CentralGraph B W N A K h Y X v z E V →
      ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V →
      HorizontalObstruction W (max (2 * D) (2 * R + 2))
        (centralMargin (Fintype.card α) N A D K R) := by
  filter_upwards [eventually_stripBudget hGRH C hC] with Y hs
  intro Q K R hQ₁ hQ₂ hK hRY α ι _ B W J N A D h E V X v z hα hN hJ hR hW hB hp g hd
  exact g.obstruction hp hB hN hK (fun hg => hs Q K R hQ₁ hQ₂ hK hRY W J hα hJ hR hg hW) hd

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ChartWindow
/-!
# The comparison window and logarithmic time

The opposite vertex stays in a fixed logarithmic window on the
original comparison interval. Required samples at larger bounded times
lie within a fixed enlargement.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} {X : ι → ℝ} {E : Edges ι} {P : Finset ℕ} {h Y Q u t x Z : ℝ}
  {i j : ι} {p q : ℕ}

theorem chartPoint_window (hy : 0 < Y) (hx : 0 < x) (hx' : x ≤ 2 * Y)
    (hh : 0 < h) (hu : |u| ≤ Z) (hZ : Z ≤ Y) :
    |chartPoint h x Y u - h*x| ≤ 4 * Z * h := by
  have hZ₀ := (abs_nonneg _).trans hu
  have hu' : |u / Y| ≤ Z / Y := by
    rw [abs_div, abs_of_pos hy]
    exact div_le_div_of_nonneg_right hu hy.le
  have h₁ := hu'.trans ((div_le_one hy).mpr hZ)
  have he := (Real.abs_exp_sub_one_le h₁).trans
    (mul_le_mul_of_nonneg_left hu' (by norm_num))
  have hid : chartPoint h x Y u - h*x = h * x * (Real.exp (u/Y) - 1) := by
    unfold chartPoint; ring
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < h * x)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hx' hh.le) he (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

theorem chartPoint_div_window (hp : Positions E X P Y Q) (hh : 0 < h)
    (hq : q ∈ P) (i : ι) (hu : |u| ≤ Z) (hZ : Z ≤ Y) :
    |chartPoint h (X i) Y u / q - h * X i / q| ≤ 4 * Z * (h / Q) := by
  have hQ := hp.qpos
  have hq' := (hp.band q hq).1
  have hZ₀ := (abs_nonneg _).trans hu
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q), ← mul_div_assoc]
  exact div_le_div₀ (by positivity)
    (chartPoint_window hp.ypos (hp.xpos i) (hp.scale i).2 hh hu hZ) hQ hq'

theorem opposite_window (hp : Positions E X P Y Q) (hh : 0 < h) (he : (p,q) ∈ E i j)
    (ht : |t - h * X i / q| ≤ h / Q) : |p * t - h * X j| ≤ 3 * h := by
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hQ := hp.qpos
  have hq₀ := hQ.trans_le (hp.band q hq').1
  have ha : |(p : ℝ) * (t - h * X i / q)| ≤ 2 * h := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul (hp.band p hp').2 ht (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by field_simp))
  have hb : |h * ((p : ℝ) * X i - q * X j) / q| ≤ h := by
    rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos hq₀, div_le_iff₀ hq₀]
    exact mul_le_mul_of_nonneg_left ((hp.loc he).trans (by linarith [(hp.band q hq').1])) hh.le
  have hid : p * t - h * X j =
      (p : ℝ) * (t - h * X i / q) + h * ((p : ℝ) * X i - q * X j) / q := by
    field_simp
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith)

theorem localTime_extended (hY : 12 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (ht : |t - h*x| ≤ 3*h) :
    |localTime h x Y t| ≤ 4 ∧ chartPoint h x Y (localTime h x Y t) = t := by
  have hY₀ : 0 < Y := by linarith
  have hx₀ := hY₀.trans_le hx
  have htx : h * (3 * Y / 4) ≤ t := by
    rw [abs_le] at ht
    nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
  have hxx : h * (3 * Y / 4) ≤ h*x := mul_le_mul_of_nonneg_left (by linarith) hh.le
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) htx
  constructor
  · rw [localTime, abs_mul, abs_of_pos hY₀, Real.log_div ht₀.ne' (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((abs_log_sub_le (by positivity) htx hxx).trans
      (div_le_div_of_nonneg_right ht (by positivity))) hY₀.le).trans ?_
    exact le_of_eq (by field_simp)
  · rw [chartPoint, localTime, mul_div_cancel_left₀ _ hY₀.ne', Real.exp_log (by positivity),
      mul_div_cancel₀ _ (by positivity)]

theorem edge_center_le (hp : Positions E X P Y Q) (hh : 0 < h) (hh' : h ≤ Y)
    (hq : q ∈ P) (i : ι) :
    |h * X i / q| ≤ 2 * Y ^ 2 := by
  have hq' : 1 ≤ (q : ℝ) := hp.hQ.trans (hp.band q hq).1
  have hx := hp.xpos i
  rw [abs_of_nonneg (by positivity : 0 ≤ h * X i / q)]
  refine (div_le_self (by positivity) hq').trans ?_
  exact (mul_le_mul hh' (hp.scale i).2 hx.le hp.ypos.le).trans (le_of_eq (by ring))

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ClearOne
/-!
# Removing one lifted central coefficient

After dividing by the full lift power, unequal products give a rational
approximation at every vertex. The denominator separation estimate then
identifies every prescribed integer, preserving the original real error.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {d N M l : ℕ} {H U : ℝ} {z : ι → ℝ} {τ : ι → ℤ}

def normalizedCoeff (M d : ℕ) (z : ι → ℝ) (τ : ι → ℤ) (x : ι) : ℝ :=
  (z x + τ x) / (M : ℝ)^d

def congruenceError (d : ℕ) (z : ι → ℝ) (x y : ι) (p q : ℕ) (c : ℤ) : ℝ :=
  (q : ℝ)^d * z x - (p : ℝ)^d * z y - c

def CorrectedFactor (M d : ℕ) (τ : ι → ℤ) (x y : ι) (p q : ℕ) (c : ℤ) : Prop :=
  (M : ℤ)^d ∣ c + (q : ℤ)^d * τ x - (p : ℤ)^d * τ y

omit [DecidableEq ι] in
theorem corrected_factor_eq {x y : ι} {p q : ℕ} {c : ℤ}
    (hc : CorrectedFactor M d τ x y p q c) (hM : 0 < (M : ℝ) ^ d) (z : ι → ℝ) :
    ∃ m : ℤ,
      (q : ℝ)^d * normalizedCoeff M d z τ x - (p : ℝ)^d * normalizedCoeff M d z τ y - m =
      congruenceError d z x y p q c / (M : ℝ)^d := by
  obtain ⟨m, hm⟩ := hc
  refine ⟨m, ?_⟩
  have hmr : (c : ℝ) + (q : ℝ)^d * τ x - (p : ℝ)^d * τ y = (M : ℝ)^d * m := by
    exact_mod_cast hm
  rw [normalizedCoeff, normalizedCoeff, congruenceError, ← mul_div_assoc, ← mul_div_assoc,
    ← sub_div, sub_eq_iff_eq_add, div_eq_iff hM.ne', add_mul, div_mul_cancel₀ _ hM.ne']
  linear_combination hmr

/-- All prescribed integers for this coefficient lift exactly. A single
rational choice per vertex works even when an edge has several labels. -/
theorem LoopBudget.clear_one (h : LoopBudget E P V N M l U H)
    (hd₀ : 0 < d) (hd : d ≤ N)
    (he : ∀ ⦃x y p q⦄, (p,q) ∈ E x y →
      ∃ c : ℤ, CorrectedFactor M d τ x y p q c ∧ |congruenceError d z x y p q c| ≤ H) :
    ∃ β : ι → ℝ, (∀ x ∈ V, |β x| ≤ residueBound l U H) ∧
      ∀ x ∈ V, ∀ y ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E x y →
        ∀ c : ℤ, CorrectedFactor M d τ x y p q c → |congruenceError d z x y p q c| ≤ H →
        (q : ℝ)^d * β x - (p : ℝ)^d * β y = congruenceError d z x y p q c := by
  obtain ⟨hM, huniq, hs⟩ := h.small hd₀
  let φ := normalizedCoeff M d z τ
  let ε := H / (M : ℝ)^d
  have hε : 0 ≤ ε := div_nonneg h.scale hM.le
  have hφ : Phase E φ d ε := by
    intro x y p q hpq
    obtain ⟨c, hc, hbound⟩ := he hpq
    obtain ⟨m, hm⟩ := corrected_factor_eq hc hM z
    refine ⟨m, ?_⟩
    unfold φ
    rw [hm, abs_div, abs_of_pos hM]
    exact div_le_div_of_nonneg_right hbound hM.le
  have hwalk : ∀ x, ∃ a : ℚ, x ∈ V → (a.den : ℝ) ≤ loopBound l U ∧
      |φ x - (a : ℝ)| ≤ 2 * l * loopBound l U * ε := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨a, ha⟩ := rational_of_walks h.labels hφ hd₀ hε h.first (h.label_power hd)
        h.degree h.size hx
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hh => (hx hh).elim⟩
  choose a ha using hwalk
  obtain ⟨hExact, hReal⟩ := split_edges h.labels hφ hε (zero_le_one.trans h.first)
    (h.label_power hd) (fun x hx => ha x hx) hs
  refine ⟨fun x => (φ x - a x) * (M : ℝ)^d, ?_, ?_⟩
  · intro x hx
    rw [abs_mul, abs_of_pos hM]
    refine (mul_le_mul_of_nonneg_right (ha x hx).2 hM.le).trans (le_of_eq ?_)
    rw [mul_assoc, show ε * (M : ℝ)^d = H from div_mul_cancel₀ _ hM.ne']
    rfl
  · intro x hx y hy p q hpq c hc hbound
    obtain ⟨m, hm⟩ := corrected_factor_eq hc hM z
    have hm' : (q : ℝ)^d * φ x - (p : ℝ)^d * φ y - m =
        congruenceError d z x y p q c / (M : ℝ)^d := hm
    have ha' : |(q : ℝ)^d * φ x - (p : ℝ)^d * φ y - m| ≤ ε := by
      rw [hm', abs_div, abs_of_pos hM]
      exact div_le_div_of_nonneg_right hbound hM.le
    have hb := prescribed_integer ha' (hExact hx hy hpq)
      (by convert hReal hx hy hpq using 2; ring) huniq
    rw [← mul_assoc, ← mul_assoc ((p : ℝ)^d), ← sub_mul,
      show (q : ℝ)^d * (φ x - a x) - (p : ℝ)^d * (φ y - a y) =
        (q : ℝ)^d * φ x - (p : ℝ)^d * φ y - m by rw [← hb]; ring,
      hm', div_mul_cancel₀ _ hM.ne']

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ClearAll
/-!
# Simultaneous clearance of all positive central coefficients

All degrees and all edges share one assignment to the vertices.
The constant coefficient is kept exactly as supplied.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {N M l : ℕ} {H U : ℝ} {z : ι → ℕ → ℝ} {τ : ι → ℕ → ℤ}

/-- Conditions on a prescribed right factor in physical coordinates. -/
def LiftedFactor (N M : ℕ) (H : ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (x y : ι) (p q : ℕ) (D : ℕ → ℤ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ N →
    (M : ℤ)^i ∣ D i + (q : ℤ)^i * τ x i - (p : ℤ)^i * τ y i ∧
    |(q : ℝ)^i * z x i - (p : ℝ)^i * z y i - D i| ≤ H

/-- A choice of corrected real coefficients, independent of the edge. -/
structure Cleared (N M l : ℕ) (U H : ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) (β : ι → ℕ → ℝ) : Prop where
  constant : ∀ x, β x 0 = z x 0
  bound : ∀ x ∈ V, ∀ i, 0 < i → i ≤ N → |β x i| ≤ residueBound l U H
  preserved : ∀ x ∈ V, ∀ y ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E x y →
    ∀ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D →
    ∀ i, 0 < i → i ≤ N →
      (q : ℝ)^i * β x i - (p : ℝ)^i * β y i =
        (q : ℝ)^i * z x i - (p : ℝ)^i * z y i - D i

theorem LoopBudget.clear (h : LoopBudget E P V N M l U H)
    (he : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D) :
    ∃ β : ι → ℕ → ℝ, Cleared N M l U H z τ E V β := by
  have each : ∀ i : ℕ, ∃ b : ι → ℝ, (i = 0 → ∀ x, b x = z x 0) ∧
      (0 < i → i ≤ N → ∀ x ∈ V, |b x| ≤ residueBound l U H) ∧
      (0 < i → i ≤ N → ∀ x ∈ V, ∀ y ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E x y →
        ∀ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D →
        (q : ℝ)^i * b x - (p : ℝ)^i * b y =
          (q : ℝ)^i * z x i - (p : ℝ)^i * z y i - D i) := by
    intro i
    by_cases hi : 0 < i ∧ i ≤ N
    · have hh : ∀ ⦃x y p q⦄, (p,q) ∈ E x y →
          ∃ c : ℤ, CorrectedFactor M i (fun x => τ x i) x y p q c ∧
            |congruenceError i (fun x => z x i) x y p q c| ≤ H := by
        intro x y p q hpq
        obtain ⟨D, hD⟩ := he hpq
        exact ⟨D i, hD i hi.1 hi.2⟩
      obtain ⟨b, hb, h'⟩ := h.clear_one hi.1 hi.2 hh
      refine ⟨b, fun h => (hi.1.ne' h).elim, fun _ _ => hb, ?_⟩
      intro _ _ x hx y hy p q hpq D hD
      exact h' x hx y hy hpq (D i) (hD i hi.1 hi.2).1 (hD i hi.1 hi.2).2
    · exact ⟨fun x => z x 0, fun _ _ => rfl, fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim,
        fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim⟩
  choose b hb using each
  refine ⟨fun x i => b i x, (hb 0).1 rfl, fun x hx i h₁ h₂ => (hb i).2.1 h₁ h₂ x hx, ?_⟩
  intro x hx y hy p q hpq D hD i hi hiN
  exact (hb i).2.2 hi hiN x hx y hy hpq D hD

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ClearEval
/-!
# Central identities after rational clearance

After removing the lifted positive coefficients the right factor keeps
its original constant. Evaluation commutes with this replacement exactly.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} {V : Finset ι} {E : Edges ι}
  {N M l : ℕ} {H U : ℝ} {z β : ι → ℕ → ℝ} {τ : ι → ℕ → ℤ}

def rightEval (N : ℕ) (D : ℕ → ℤ) (t : ℝ) := coeffEval N (fun i => (D i : ℝ)) t

theorem Cleared.eval (h : Cleared N M l U H z τ E V β)
    {x y : ι} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (hpq : (p,q) ∈ E x y)
    {D : ℕ → ℤ} (hD : LiftedFactor N M H z τ x y p q D) (t : ℝ) :
    coeffEval N (β x) (q * t) - coeffEval N (β y) (p * t) =
      coeffEval N (z x) (q * t) - coeffEval N (z y) (p * t) - rightEval N D t + D 0 := by
  have h₀ : (D 0 : ℝ) = ∑ i ∈ range (N+1), if i = 0 then (D 0 : ℝ) else 0 := by simp
  unfold rightEval coeffEval
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, h₀, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases hi₀ : i = 0
  · subst i
    simp [h.constant]
  · rw [ite_eq_right hi₀, add_zero, mul_pow, mul_pow]
    have he := h.preserved x hx y hy hpq D hD i (Nat.pos_of_ne_zero hi₀)
      (Nat.le_of_lt_succ (mem_range.mp hi))
    linear_combination t ^ i * he

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.LiftedGraph
/-!
# Terminal geometry from lifted central comparisons

The integer coefficient adjustment appears only in divisibility.
The graph and every prescribed comparison survive clearance with exactly
the same horizontal and left factors.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] [DecidableEq ι]
  {J N A M l : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K R h U H Y Q : ℝ}

/-- The output conditions at the last central lift. The original
polynomials and prescribed integer right factors are unchanged.
Only positive right coefficients enter the precision assumptions. -/
structure LiftedGraph (B : Bracket α) (W : α → ℝ) (N A M : ℕ) (K H h Y : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) : Prop where
  horizontal : ∀ i ∈ V, ∀ u : ℝ, |u| ≤ ((A+3 : ℕ) : ℝ) →
    ∀ r, |chartResidual W u (vectorEval N (v i) (chartPoint h (X i) Y u)) r| ≤ K
  edge : ∀ ⦃i j p q⦄, (p,q) ∈ E i j →
    ∃ (c : α → ℤ) (D : ℕ → ℤ), LiftedFactor N M H z τ i j p q D ∧
      (∀ r, |(c r : ℝ) - delta Y X i j p q * W r| ≤ K) ∧
      ∀ t ∈ range (A+2+1),
        let s := chartPoint h (X i) Y t / q
        CentralComparison B N (v i) (v j) (z i) (z j) p q (fun r => c r) (rightEval N D s) K s

def ClearanceHeight (B : Bracket α) (W : α → ℝ) (N A l : ℕ) (h Y U H : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (V : Finset ι) : Prop :=
  ∀ i ∈ V, ∀ j ∈ range (N+1), j ≠ 0 →
    residueBound l U H * |(h * X i)^j| ≤ Y ^ A ∧
      |B.apply W (v i j) * (h * X i)^j| ≤ Y ^ A

theorem LiftedGraph.clear (g : LiftedGraph B W N A M K H h Y X v z τ E V)
    (hb : LoopBudget E (dyadicPrimes Q) V N M l U H)
    (hheight : ClearanceHeight B W N A l h Y U H X v V) :
    ∃ β, CentralGraph B W N A K h Y X v β E V := by
  have he : ∀ ⦃x y p q⦄, (p,q) ∈ E x y →
      ∃ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D := by
    intro x y p q hpq
    obtain ⟨_, D, hD, _⟩ := g.edge hpq
    exact ⟨D, hD⟩
  obtain ⟨β, hβ⟩ := hb.clear he
  refine ⟨β, ?_, g.horizontal, ?_⟩
  · intro i hi j hj hj₀
    obtain ⟨hb', hv⟩ := hheight i hi j hj hj₀
    refine ⟨?_, hv⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right
      (hβ.bound i hi j (Nat.pos_of_ne_zero hj₀) (Nat.le_of_lt_succ (mem_range.mp hj)))
      (abs_nonneg _)).trans hb'
  · intro i hi j hj p q hpq
    obtain ⟨c, D, hD, hc, hcomp⟩ := g.edge hpq
    refine ⟨c, (D 0 : ℝ), hc, ?_⟩
    intro t ht
    obtain ⟨e, a, he, ha, hv, hz⟩ := hcomp t ht
    refine ⟨e, a, he, ha, hv, ?_⟩
    rw [hβ.eval hi hj hpq hD, hz]
    ring

theorem LiftedGraph.obstruction (g : LiftedGraph B W N A M K H h Y X v z τ E V)
    (hb : LoopBudget E (dyadicPrimes Q) V N M l U H)
    (hheight : ClearanceHeight B W N A l h Y U H X v V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hB : B.Bounded D)
    (hN : (N : ℝ) * ((A + 3 : ℕ) : ℝ) ≤ Y) (hK : 1 ≤ K)
    (hs : HorizontalGap W R → StripBudget W Y Q K R J)
    (hd : ((A : ℝ) + 1) * 12 * stripCost Q J * Y < edgeMass Q E V) :
    HorizontalObstruction W (max (2 * D) (2 * R + 2))
      (centralMargin (Fintype.card α) N A D K R) := by
  obtain ⟨β, hg⟩ := g.clear hb hheight
  exact hg.obstruction hp hB hN hK hs hd

end Chowla.PrimeTwist.Spectrum
end
