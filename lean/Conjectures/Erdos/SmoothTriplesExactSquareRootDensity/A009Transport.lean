import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C076OAI

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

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

namespace ArrayChowla.Transport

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
end ArrayChowla.Transport
end
end

-- Chowla.Transport.Orbit
/-! # Graded subgroups of one-variable polynomial trajectories -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace ArrayChowla.Transport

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
end ArrayChowla.Transport
end
end

-- Chowla.Transport.Rational
/-! # Bounded rational coordinates for a two-level flag -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct BigOperators

namespace ArrayChowla.Transport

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

end ArrayChowla.Transport
end
end

-- Chowla.Transport.Images
/-! # Spanning families for nonadapted intrinsic group data -/

noncomputable section
noncomputable section
open Module OAI.Erdos3

namespace ArrayChowla.Transport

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

end ArrayChowla.Transport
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

namespace ArrayChowla.Transport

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
end ArrayChowla.Transport
end
end

-- Chowla.Vertical.Scalar
/-! # Scalar projection of a one-variable vector polynomial -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators
namespace ArrayChowla.Vertical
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

end ArrayChowla.Vertical
end
end

-- Chowla.LocalSieve.Allowed
/-! # Piecewise Lipschitz test families on an interval

An interval partition on the real parameter induces a labelling of
the integers by order-connected fibres. Empty fibres are permitted.
The distance function may be a pseudometric on lifted coordinates.
-/

noncomputable section

namespace ArrayChowla.LocalSieve

/-- An admissible test with at most Q intervals, period at most Q, and
joint Lipschitz bound Q on each interval and residue class. -/
def Allowed {X : Type*} (N Q : ℕ) (d : X → X → ℝ) (F : ℕ → X → ℂ) : Prop :=
  (∀ n < N, ∀ x, ‖F n x‖ ≤ 1) ∧
  ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ c : ℕ → Fin Q,
    (∀ i, (c ⁻¹' {i}).OrdConnected) ∧
    ∀ n < N, ∀ m < N, c n = c m → n % q = m % q → ∀ x y,
      ‖F n x - F m y‖ ≤ (Q : ℝ) * (|(n : ℝ) / N - (m : ℝ) / N| + d x y)

end ArrayChowla.LocalSieve
end

-- Chowla.LocalSieve.Intervals
/-! # Uniform control of interval endpoints

A real mesh on [0,1] is evaluated at the integers divided by N.
In a partition with order-connected fibres, every mesh cell meeting
more than one interval contains the first integer of some interval.
This controls all choices of endpoints after the good lines are fixed.
-/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators
namespace ArrayChowla.LocalSieve

variable {N J Q : ℕ}

/-- Mesh index of n/N, evaluated by integer arithmetic. -/
def grid (N : ℕ) (hJ : 0 < J) (n : ℕ) : Fin J :=
  ⟨(n*J/N) % J, Nat.mod_lt _ hJ⟩

theorem grid_val (hJ : 0 < J) {n : ℕ} (hn : n < N) :
    (grid N hJ n).val = n*J/N := by
  have hN := Nat.zero_lt_of_lt hn
  exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hN).mpr
    ((Nat.mul_lt_mul_of_pos_right hn hJ).trans_eq (mul_comm _ _)))

private theorem grid_diff (hJ : 0 < J) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) : n*J < m*J+N := by
  have e := congrArg Fin.val he
  rw [grid_val hJ hn, grid_val hJ hm] at e
  have hn' := Nat.mod_add_div (n*J) N
  have hm' := Nat.mod_add_div (m*J) N
  have ht := Nat.mod_lt (n*J) (Nat.zero_lt_of_lt hn)
  rw [e] at hn'
  omega

theorem grid_width (hJ : 0 < J) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) :
    |(n : ℝ)/N - (m : ℝ)/N| ≤ 1/(J : ℝ) := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hJ' : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have h₁ : (n : ℝ)*J < m*J+N := by exact_mod_cast grid_diff hJ hn hm he
  have h₂ : (m : ℝ)*J < n*J+N := by exact_mod_cast grid_diff hJ hm hn he.symm
  rw [← sub_div, abs_div, abs_of_pos hN', div_le_div_iff₀ hN' hJ',
    show |(n : ℝ)-m| * J = |((n : ℝ)-m)*J| by rw [abs_mul, abs_of_pos hJ'], abs_le]
  constructor <;> linarith only [h₁,h₂]

private theorem grid_count (N : ℕ) (hJ : 0 < J) (j : Fin J) :
    ((range N).filter fun n => grid N hJ n = j).card ≤ N/J + 1 := by
  let S := (range N).filter fun n => grid N hJ n = j
  rcases S.eq_empty_or_nonempty with h | h
  · change S.card ≤ _
    rw [h, card_empty]
    exact Nat.zero_le _
  let k := S.min' h
  obtain ⟨hk, he⟩ := mem_filter.mp (show k ∈ S from S.min'_mem h)
  have hmap : Set.MapsTo (fun n => n-k) (↑S) (↑(range (N/J+1))) := by
    intro n hn
    have hkn : k ≤ n := S.min'_le _ hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    have hd := grid_diff hJ (mem_range.mp hn) (mem_range.mp hk) (hn'.trans he.symm)
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hJ).mpr
    rw [Nat.sub_mul]
    omega
  have hi : Set.InjOn (fun n => n-k) (↑S) := by
    intro x hx y hy hxy
    have hx' : k ≤ x := S.min'_le _ hx
    have hy' : k ≤ y := S.min'_le _ hy
    change x-k = y-k at hxy
    omega
  exact (card_le_card_of_injOn _ hmap hi).trans_eq (card_range _)

def first (c : ℕ → Fin Q) (i : Fin Q) : ℕ :=
  open Classical in if h : ∃ n, c n = i then Nat.find h else 0

private theorem first_spec (c : ℕ → Fin Q) (n : ℕ) :
    c (first c (c n)) = c n ∧ first c (c n) ≤ n := by
  classical
  have h : ∃ m, c m = c n := ⟨n,rfl⟩
  rw [first, dite_eq_left h]
  exact ⟨Nat.find_spec h, Nat.find_min' h rfl⟩

/-- At most one possible exceptional mesh cell per interval label. -/
def boundaries (N : ℕ) (hJ : 0 < J) (c : ℕ → Fin Q) : Finset (Fin J) :=
  univ.image (fun i => grid N hJ (first c i))

private theorem ordered_agree (hJ : 0 < J) (c : ℕ → Fin Q)
    (hc : ∀ i, (c ⁻¹' {i}).OrdConnected) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) (hgood : grid N hJ n ∉ boundaries N hJ c)
    (hnm : n ≤ m) : c n = c m := by
  let k := first c (c m)
  obtain ⟨hk,hkm⟩ := first_spec c m
  by_cases hkn : k ≤ n
  · exact (hc (c m)).out (show k ∈ c ⁻¹' {c m} from hk)
      (show m ∈ c ⁻¹' {c m} from rfl) (show n ∈ Set.Icc k m from ⟨hkn,hnm⟩)
  have hk' : k < N := hkm.trans_lt hm
  have he' : grid N hJ k = grid N hJ n := by
    apply Fin.ext
    have hv := congrArg Fin.val he
    rw [grid_val hJ hn,grid_val hJ hm] at hv
    rw [grid_val hJ hk',grid_val hJ hn]
    exact le_antisymm
      ((Nat.div_le_div_right (Nat.mul_le_mul_right J hkm)).trans_eq hv.symm)
      (Nat.div_le_div_right (Nat.mul_le_mul_right J (not_le.mp hkn).le))
  exact (hgood (mem_image.mpr ⟨c m, mem_univ _, he'⟩)).elim

theorem agree_off_boundaries (hJ : 0 < J) (c : ℕ → Fin Q)
    (hc : ∀ i, (c ⁻¹' {i}).OrdConnected) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) (hgood : grid N hJ n ∉ boundaries N hJ c) :
    c n = c m := by
  rcases le_total n m with h | h
  · exact ordered_agree hJ c hc hn hm he hgood h
  · exact (ordered_agree hJ c hc hm hn he.symm (he ▸ hgood) h).symm

theorem boundary_mass (hN : 0 < N) (hJ : 0 < J) (c : ℕ → Fin Q) :
    (𝔼 n ∈ range N, if grid N hJ n ∈ boundaries N hJ c then (1 : ℝ) else 0) ≤
      (Q : ℝ)*(1/(J : ℝ) + 1/(N : ℝ)) := by
  let E := boundaries N hJ c
  let S (j : Fin J) := (range N).filter (fun n => grid N hJ n = j)
  have he : E.card ≤ Q := card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
  have hs : (range N).filter (fun n => grid N hJ n ∈ E) ⊆ E.biUnion S := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨_, hn', mem_filter.mpr ⟨hn,rfl⟩⟩
  have hcard : ((range N).filter (fun n => grid N hJ n ∈ E)).card ≤ Q*(N/J + 1) := by
    apply ((card_le_card hs).trans card_biUnion_le).trans
    exact (sum_le_sum (fun j _ => grid_count N hJ j)).trans
      (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ he)
  rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_range]
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard)
    (Nat.cast_nonneg _)).trans
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (Q : ℝ) * ((N : ℝ)/J + 1) / N :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le le_rfl)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by field_simp

end ArrayChowla.LocalSieve
end
end

-- Chowla.LocalLift.Families
/-! # Changing an allowed family

The two constructions are a time-dependent pullback (periodic right
factor and smooth left factor) and descent of a fibre-constant family
to a quotient. Neither construction adds any break points.
-/

noncomputable section
noncomputable section

namespace ArrayChowla.LocalLift

open LocalSieve

variable {X Y : Type*} {N Q Q' r K : ℕ} {d : X → X → ℝ} {e : Y → Y → ℝ}
  {F : ℕ → X → ℂ}

private lemma recode (h : Q ≤ Q') (c : ℕ → Fin Q)
    (hc : ∀ i, (c ⁻¹' {i}).OrdConnected) :
    ∃ c' : ℕ → Fin Q', (∀ i, (c' ⁻¹' {i}).OrdConnected) ∧
      ∀ n m, c' n = c' m → c n = c m := by
  let c' (n : ℕ) := (c n).castLE h
  have hinj : ∀ n m, c' n = c' m → c n = c m :=
    fun _ _ he => Fin.ext (congrArg (fun z : Fin Q' => z.val) he)
  refine ⟨c',fun i => ⟨?_⟩,hinj⟩
  intro n hn m hm k hk
  have eq : c n = c m := hinj n m (Eq.trans hn (Eq.symm hm))
  have hh : c k = c m := (hc (c m)).out (show c n = c m from eq) rfl hk
  change (c k).castLE h = i
  rw [hh]
  exact hm

/-- Uniform distortion on any fixed residue, measured on the original
real-parameter scale. No continuity is needed across different residues. -/
def Distortion (N r K : ℕ) (d : X → X → ℝ) (e : Y → Y → ℝ)
    (φ : ℕ → Y → X) : Prop :=
  ∀ n < N, ∀ m < N, n % r = m % r → ∀ x y,
    d (φ n x) (φ m y) ≤ K * (|(n : ℝ) / N - (m : ℝ) / N| + e x y)

theorem pullback (hF : Allowed N Q d F) (φ : ℕ → Y → X)
    (hr : 0 < r) (he : ∀ x y, 0 ≤ e x y) (hφ : Distortion N r K d e φ)
    (hsize : Q * r ≤ Q') (hLip : Q * (K+1) ≤ Q') :
    Allowed N Q' e (fun n x => F n (φ n x)) := by
  obtain ⟨hu,q,hq,hqQ,c,hc,h⟩ := hF
  have hQQ : Q ≤ Q' := (Nat.le_mul_of_pos_right Q hr).trans hsize
  obtain ⟨c',hc',hEq⟩ := recode hQQ c hc
  refine ⟨fun n hn x => hu n hn _, q*r, Nat.mul_pos hq hr,
    (Nat.mul_le_mul_right r hqQ).trans hsize,c',hc',?_⟩
  intro n hn m hm hnm hres x y
  have hqr : n % q = m % q := Nat.ModEq.of_dvd (dvd_mul_right _ _) hres
  have hrr : n % r = m % r := Nat.ModEq.of_dvd (dvd_mul_left _ _) hres
  refine (h n hn m hm (hEq n m hnm) hqr (φ n x) (φ m y)).trans ?_
  let u := |(n : ℝ) / N - (m : ℝ) / N|
  have ht : (Q:ℝ) * (K+1) ≤ Q' := by exact_mod_cast hLip
  calc
    _ ≤ (Q:ℝ) * ((K+1) * (u + e x y)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hd : d (φ n x) (φ m y) ≤ K * (u + e x y) := hφ n hn m hm hrr x y
      change u + _ ≤ _
      linarith only [hd, he x y]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (add_nonneg (abs_nonneg _) (he x y))

theorem enlarge (hF : Allowed N Q d F) (he : ∀ x y, 0 ≤ d x y)
    (hQ : Q ≤ Q') : Allowed N Q' d F := by
  obtain ⟨hu,q,hq,hqQ,c,hc,h⟩ := hF
  obtain ⟨c',hc',hEq⟩ := recode hQ c hc
  refine ⟨hu,q,hq,hqQ.trans hQ,c',hc',?_⟩
  intro n hn m hm hnm hres x y
  exact (h n hn m hm (hEq n m hnm) hres x y).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQ) (add_nonneg (abs_nonneg _) (he x y)))

/-- Quantitative lifting of two nearby points. The representatives
may depend on both points and an arbitrary positive slack. -/
def QuotientMetric (K : ℕ) (d : X → X → ℝ) (e : Y → Y → ℝ) (π : X → Y) : Prop :=
  ∀ x y, ∀ δ : ℝ, 0 < δ → ∃ a b, π a = x ∧ π b = y ∧ d a b ≤ K * e x y + δ

theorem quotient (π : X → Y) (G : ℕ → Y → ℂ)
    (hF : Allowed N Q d F) (hag : ∀ n < N, ∀ x, G n (π x) = F n x)
    (hd : QuotientMetric K d e π) (he : ∀ x y, 0 ≤ e x y)
    (hLip : Q * (K+1) ≤ Q') :
    Allowed N Q' e G := by
  obtain ⟨hu,q,hq,hqQ,c,hc,h⟩ := hF
  have hQQ : Q ≤ Q' := (Nat.le_mul_of_pos_right Q (Nat.succ_pos K)).trans hLip
  obtain ⟨c',hc',hEq⟩ := recode hQQ c hc
  refine ⟨?_,q,hq,hqQ.trans hQQ,c',hc',?_⟩
  · intro n hn x
    obtain ⟨a,_,rfl,_,_⟩ := hd x x 1 zero_lt_one
    rw [hag _ hn]
    exact hu _ hn _
  intro n hn m hm hnm hres x y
  have hQ : 0 < (Q:ℝ) := Nat.cast_pos.mpr (hq.trans_le hqQ)
  have ht : (Q:ℝ) * (K+1) ≤ Q' := by exact_mod_cast hLip
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨a,b,rfl,rfl,hab⟩ := hd x y (δ / Q) (div_pos hδ hQ)
  rw [hag _ hn, hag _ hm]
  refine (h n hn m hm (hEq n m hnm) hres a b).trans ?_
  let u := |(n : ℝ) / N - (m : ℝ) / N|
  have hu₀ : 0 ≤ u := abs_nonneg _
  calc
    _ ≤ (Q:ℝ) * ((K+1) * (u + e (π a) (π b)) + δ / Q) := by
      refine mul_le_mul_of_nonneg_left ?_ hQ.le
      change u + _ ≤ _
      linarith only [hab, he (π a) (π b), mul_nonneg (Nat.cast_nonneg K) hu₀]
    _ ≤ _ := by
      rw [mul_add, mul_div_cancel₀ _ hQ.ne', ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right ht (add_nonneg hu₀ (he _ _))) le_rfl

end ArrayChowla.LocalLift
end
end

-- Chowla.Vertical.Fibre
/-! # A long subprogression with a large mean -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace ArrayChowla.Vertical

/-- Retaining half of a bounded mean costs at most the reciprocal
of the number of cells times one quarter of that mean. -/
theorem dense_fibre {Ω K : Type*} [Fintype K] [DecidableEq K] {S : Finset Ω}
    (hs : S.Nonempty) (c : Ω → K) (g : Ω → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ i ∈ S, g i ≤ 2) (havg : δ ≤ 𝔼 i ∈ S, g i) :
    ∃ k : K, let U := S.filter (fun i => c i = k)
      U.Nonempty ∧ δ * S.card ≤ 4 * (Fintype.card K:ℝ) * U.card ∧
      δ/2 ≤ 𝔼 i ∈ U, g i := by
  have hS : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hK : Nonempty K := ⟨c hs.choose⟩
  have hk : (0:ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  rw [expect_eq_sum_div_card, le_div_iff₀ hS] at havg
  let t := (δ * S.card / 2) / Fintype.card K
  have ht : 0 < t := by unfold t; positivity
  have hmap : ∀ i ∈ S, c i ∈ univ := fun _ _ => mem_univ _
  have hsum : (∑ _k : K, t) ≤
      ∑ k : K, ∑ i ∈ S.filter (fun i => c i = k), (g i - δ/2) := by
    rw [sum_fiberwise_of_maps_to hmap, sum_const, card_univ, nsmul_eq_mul,
      show (Fintype.card K:ℝ)*t = δ*S.card/2 from mul_div_cancel₀ _ hk.ne',
      sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  obtain ⟨k,_,h⟩ := exists_le_of_sum_le univ_nonempty hsum
  let U := S.filter (fun i => c i = k)
  change t ≤ ∑ i ∈ U, (g i - δ/2) at h
  have hu : t ≤ (U.card:ℝ)*2 := calc
    t ≤ _ := h
    _ ≤ ∑ _i ∈ U, (2:ℝ) := sum_le_sum fun i hi =>
      (sub_le_self _ (by positivity)).trans (hg i (mem_filter.mp hi).1)
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hp : (0:ℝ) < U.card := by linarith
  refine ⟨k,card_pos.mp (Nat.cast_pos.mp hp),?_,?_⟩
  · unfold t at hu
    linarith only [(div_le_iff₀ hk).mp hu]
  · rw [expect_eq_sum_div_card, le_div_iff₀ hp]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
    linarith only [h,ht]

/-- An interval inside a fixed residue class has no holes on that class. -/
theorem progression_of_mid {S : Finset ℕ} {q : ℕ} (hs : S.Nonempty) (hq : 0 < q)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i % q = j % q)
    (hm : ∀ i ∈ S, ∀ j ∈ S, ∀ t, i ≤ t → t ≤ j → t % q = i % q → t ∈ S) :
    ∃ a M : ℕ, 0 < M ∧ S = (range M).image (fun t => a + q*t) := by
  let a := S.min' hs
  let b := S.max' hs
  have ha : a ∈ S := S.min'_mem hs
  have hb : b ∈ S := S.max'_mem hs
  have hab : a ≤ b := S.min'_le _ hb
  refine ⟨a,(b-a)/q+1, Nat.succ_pos _, ?_⟩
  ext i
  constructor
  · intro hi
    have hai : a ≤ i := S.min'_le _ hi
    have hib : i ≤ b := S.le_max' _ hi
    have hd : q ∣ i - a := (Nat.modEq_iff_dvd' hai).mp (hc a ha i hi)
    refine mem_image.mpr ⟨(i-a)/q, mem_range.mpr ?_,?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hib a))
    · exact (congrArg (a+·) (Nat.mul_div_cancel' hd)).trans (Nat.add_sub_of_le hai)
  · intro hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    have htb : q*t ≤ b-a := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hq).mp (Nat.le_of_lt_succ (mem_range.mp ht))
    exact hm a ha b hb _ (Nat.le_add_right _ _) (by omega) (Nat.add_mul_mod_self_left ..)

theorem ap_injective {q : ℕ} (hq : 0 < q) (a : ℕ) :
    Function.Injective (fun i : ℕ => a + q*i) :=
  fun _ _ e => Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel e)

end ArrayChowla.Vertical
end
end

-- Chowla.Lift.Log
/-! # A Taylor estimate for log on symmetric real intervals -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

def partialLog : ℕ → ℝ → ℝ
  | 0, _ => 0
  | d+1, u => partialLog d u + (-1:ℝ)^d * u^(d+1) / (d+1:ℝ)

def remainder (d : ℕ) (u : ℝ) := Real.log (1+u) - partialLog d u

@[simp] theorem partial_zero (d : ℕ) : partialLog d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [partialLog,ih]

@[simp] theorem remainder_zero (d : ℕ) : remainder d 0 = 0 := by simp [remainder]

theorem remainder_deriv (d : ℕ) {u : ℝ} (hu : 0 < 1+u) :
    HasDerivAt (remainder d) ((-u)^d / (1+u)) u := by
  induction d with
  | zero =>
    have h := ((hasDerivAt_id' u).const_add (1:ℝ)).log hu.ne'
    show HasDerivAt (fun x => Real.log (1+x) - partialLog 0 x) _ _
    simpa [partialLog] using h
  | succ d ih =>
    have hdiff : remainder (d+1) = fun x =>
        remainder d x - (-1:ℝ)^d * x^(d+1) / (d+1:ℝ) := by
      funext x; unfold remainder; rw [partialLog,sub_add_eq_sub_sub]
    have h := (((hasDerivAt_id' u).pow (d+1)).const_mul ((-1:ℝ)^d)).div_const (d+1:ℝ)
    rw [hdiff]
    convert ih.sub h using 1
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    rw [pow_succ (-u),neg_pow]
    field_simp
    ring

theorem remainder_bound (d : ℕ) {u : ℝ} (hu : |u| ≤ 1/2) :
    |remainder d u| ≤ 2 * |u|^(d+1) := by
  let S := Set.Icc (-|u|) |u|
  have h1 (x) (hx : x ∈ S) : 0 < 1+x := by linarith [hx.1]
  have hd (x) (hx : x ∈ S) := (remainder_deriv d (h1 x hx)).hasDerivWithinAt (s := S)
  have hn (x) (hx : x ∈ S) : ‖(-x)^d / (1+x)‖ ≤ 2 * |u|^d := by
    rw [Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_of_pos (h1 x hx),
      div_le_iff₀ (h1 x hx)]
    have hxu : |x| ≤ |u| := abs_le.mpr hx
    have hpow := pow_le_pow_left₀ (abs_nonneg x) hxu d
    have hhalf : 1/2 ≤ 1+x := by linarith [hx.1]
    linarith [mul_le_mul_of_nonneg_left hhalf (pow_nonneg (abs_nonneg u) d)]
  have h0 : 0 ∈ S := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have hu' : u ∈ S := abs_le.mp le_rfl
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hn (convex_Icc _ _) h0 hu'
  simpa only [remainder_zero,sub_zero,Real.norm_eq_abs,pow_succ,mul_assoc] using h

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.Lift.Jet
/-! # The polynomial logarithmic correction -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

def jet (z : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | d+1 => jet z d + C ((-1:ℝ)^d / ((d+1:ℝ)*z^(d+1))) * (X - C z)^(d+1)

theorem jet_degree (z : ℝ) (d : ℕ) : (jet z d).natDegree ≤ d := by
  induction d with
  | zero => simp [jet]
  | succ d ih =>
    rw [jet]
    apply (natDegree_add_le _ _).trans
    exact max_le (ih.trans (Nat.le_succ d))
      ((natDegree_C_mul_le _ _).trans (by simp [natDegree_pow]))

theorem jet_top (z : ℝ) (d : ℕ) :
    (jet z (d+1)).coeff (d+1) = (-1:ℝ)^d / ((d+1:ℝ)*z^(d+1)) := by
  rw [jet,coeff_add,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (jet_degree z d)),
    zero_add,coeff_C_mul]
  have hm := ((monic_X_sub_C z).pow (d+1)).coeff_natDegree
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hm
  rw [hm,mul_one]

theorem jet_eval (z t : ℝ) (d : ℕ) : (jet z d).eval t = partialLog d ((t-z)/z) := by
  induction d with
  | zero => simp [jet,partialLog]
  | succ d ih =>
    rw [jet,partialLog,eval_add,ih,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,div_pow,div_mul_eq_div_div]
    ring

theorem jet_error {z t : ℝ} (hz : 0 < z) (d : ℕ) (h : |(t-z)/z| ≤ 1/2) :
    |(jet z d).eval t - Real.log (t/z)| ≤ 2 * |(t-z)/z|^(d+1) := by
  rw [abs_sub_comm,jet_eval]
  have hcos : t/z = 1 + (t-z)/z := by field_simp; ring
  rw [hcos]
  exact remainder_bound d h

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.Lift.Correction
/-! # Logarithmic and monomial corrections for the leading coefficient -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {d : ℕ} {h x Y B L τ T e z t : ℝ}

def drift (d : ℕ) (τ h : ℝ) := (-1:ℝ)^d * (d+1:ℝ) * τ * h^(d+1)

def correction (k : ℕ) (z T e : ℝ) : ℝ[X] :=
  C T * jet z k + C e * (X - C z)^k

theorem correction_degree (k : ℕ) (z T e : ℝ) :
    (correction k z T e).natDegree ≤ k := by
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans (jet_degree _ _))
    ((natDegree_C_mul_le _ _).trans (by simp [natDegree_pow]))

theorem correction_top (d : ℕ) (τ e : ℝ) (hh : 0 < h) (hx : 0 < x) :
    (correction (d+1) (h*x) (drift d τ h) e).coeff (d+1) = τ / x^(d+1) + e := by
  have hm := ((monic_X_sub_C (h*x)).pow (d+1)).coeff_natDegree
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hm
  rw [correction,coeff_add,coeff_C_mul,jet_top,coeff_C_mul,hm,mul_one]
  congr 1
  unfold drift
  rw [mul_pow]
  have hsign : ((-1:ℝ)^d)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  field_simp
  linear_combination τ * hsign

theorem drift_bound (hh : 0 < h)
    (ht : |τ| ≤ B * Y^((d+1)+1) * (L/h^(d+1))) :
    |drift d τ h| ≤ (d+1:ℝ) * B * L * Y^((d+1)+1) := by
  unfold drift
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)+1),abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (d:ℝ)+1)) (pow_pos hh _).le).trans (le_of_eq (by field_simp))

theorem relative_shift {s : ℝ} (hh : 0 < h) (hy : 0 < Y)
    (hx : Y ≤ x) (hs : 0 ≤ s) (ht : |t-h*x| ≤ s*h) :
    |(t-h*x)/(h*x)| ≤ s/Y := by
  have hx0 := hy.trans_le hx
  rw [abs_div,abs_of_pos (mul_pos hh hx0)]
  calc
    _ ≤ s*h / (h*Y) := by gcongr
    _ = _ := by field_simp

theorem scaled_log_error {s : ℝ} (d : ℕ) (hh : 0 < h) (hy : 0 < Y)
    (hx : Y ≤ x) (hs : 0 ≤ s) (hs' : 2*s ≤ Y)
    (hB : 0 ≤ B) (hT : |T| ≤ B * Y^(d+1)) (ht : |t-h*x| ≤ s*h) :
    |T * (jet (h*x) d).eval t - T * Real.log (t/(h*x))| ≤ 2 * B * s^(d+1) := by
  have hz := mul_pos hh (hy.trans_le hx)
  have hr := relative_shift hh hy hx hs ht
  have hr' : s/Y ≤ 1/2 := (div_le_iff₀ hy).mpr (by linarith)
  rw [← mul_sub,abs_mul]
  calc
    _ ≤ (B * Y^(d+1)) * (2 * |(t-h*x)/(h*x)|^(d+1)) :=
      mul_le_mul hT (jet_error hz d (hr.trans hr')) (abs_nonneg _) (by positivity)
    _ ≤ (B * Y^(d+1)) * (2 * (s/Y)^(d+1)) := by gcongr
    _ = _ := by rw [div_pow]; field_simp

def localCost (d : ℕ) : ℝ := 2 * (d:ℝ) * 6^(d+1) + 6^d

theorem localCost_pos (d : ℕ) : 0 < localCost d := by unfold localCost; positivity

theorem correction_bound (hh : 0 < h) (hy : 12 ≤ Y) (hx : Y ≤ x)
    (hB : 0 < B) (hL : 0 < L)
    (hT : |T| ≤ (d:ℝ) * B * L * Y^(d+1)) (he : |e| ≤ B * (L/h^d))
    (ht : |t-h*x| ≤ 6*h) :
    |(correction d (h*x) T e).eval t - T * Real.log (t/(h*x))| ≤ localCost d * B * L := by
  rw [correction,eval_add,eval_mul,eval_C,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,
    (add_sub_right_comm)]
  apply (abs_add_le _ _).trans
  have h1 := scaled_log_error d hh (by linarith : 0 < Y) hx (by norm_num : (0:ℝ) ≤ 6)
    (by linarith) (by positivity) hT ht
  rw [abs_mul e,abs_pow]
  apply (add_le_add h1 (mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) ht d)
    (by positivity) (by positivity))).trans
  unfold localCost
  exact le_of_eq (by rw [mul_pow]; field_simp)

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.Subdirect.Lower
/-! # Horizontal obstructions for proper projections of nilpotent Lie algebras -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule

namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

/-- The m-th lower central term, indexed from zero. -/
abbrev layer (L : Type*) [LieRing L] [LieAlgebra ℚ L] (m : ℕ) : LieIdeal ℚ L :=
  lowerCentralSeries ℚ L L m

/-- The commutator subspace. -/
abbrev comm (L : Type*) [LieRing L] [LieAlgebra ℚ L] : Submodule ℚ L :=
  (layer L 1).toSubmodule

/-- The horizontal functionals are exactly the annihilator of the
    commutator subspace. -/
def Horizontal (χ : L →ₗ[ℚ] ℚ) : Prop := ∀ x y : L, χ ⁅x,y⁆ = 0

theorem bracket_mem {n : ℕ} (x : L) {y : L} (hy : y ∈ layer L n) :
    ⁅x,y⁆ ∈ layer L (n+1) := by
  rw [layer, lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hy

theorem mem_comm (x y : L) : ⁅x,y⁆ ∈ comm L :=
  bracket_mem x (show y ∈ layer L 0 from LieSubmodule.mem_top _)

theorem layer_le {U : Submodule ℚ L} {n : ℕ}
    (h : ∀ x y : L, y ∈ layer L n → ⁅x,y⁆ ∈ U) :
    (layer L (n+1)).toSubmodule ≤ U := by
  rw [layer, lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
    Submodule.span_le]
  rintro _ ⟨x,_,y,hy,rfl⟩
  exact h x y hy

theorem comm_le {U : Submodule ℚ L} (h : ∀ x y : L, ⁅x,y⁆ ∈ U) :
    comm L ≤ U := layer_le (n := 0) (fun x y _ => h x y)

theorem horizontal_iff (χ : L →ₗ[ℚ] ℚ) :
    Horizontal χ ↔ comm L ≤ LinearMap.ker χ :=
  ⟨fun h => comm_le (fun x y => h x y), fun h x y => h (mem_comm x y)⟩

theorem subalgebra_supplement (A : LieSubalgebra ℚ L)
    (h : A.toSubmodule ⊔ comm L = ⊤) (n : ℕ) :
    A.toSubmodule ⊔ (layer L n).toSubmodule = ⊤ := by
  induction n with
  | zero => simp [layer, LieSubmodule.top_toSubmodule]
  | succ n ih =>
    apply top_unique
    rw [← h]
    refine sup_le le_sup_left (comm_le ?_)
    intro x y
    have hx : x ∈ A.toSubmodule ⊔ (layer L n).toSubmodule := by rw [ih]; trivial
    have hy : y ∈ A.toSubmodule ⊔ (layer L n).toSubmodule := by rw [ih]; trivial
    obtain ⟨a,ha,u,hu,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b,hb,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    refine Submodule.mem_sup.mpr ⟨⁅a,b⁆, A.lie_mem ha hb, ⁅u,b⁆ + ⁅a+u,v⁆, ?_, ?_⟩
    · apply Submodule.add_mem
      · have hbr := bracket_mem b (show u ∈ layer L n from hu)
        rw [← lie_skew u b]
        exact Submodule.neg_mem _ hbr
      · exact bracket_mem (n := n) _ hv
    · simp only [lie_add, add_lie, add_assoc]

theorem subalgebra_eq_top (hnil : layer L s = ⊥) (A : LieSubalgebra ℚ L)
    (h : A.toSubmodule ⊔ comm L = ⊤) : A = ⊤ := by
  have hu := subalgebra_supplement A h s
  rw [hnil, LieSubmodule.bot_toSubmodule, sup_bot_eq] at hu
  exact top_unique fun x _ => show x ∈ A.toSubmodule by rw [hu]; trivial

theorem separating_form (U : Submodule ℚ L) (hU : U ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ U ≤ LinearMap.ker χ := by
  have h : U.dualAnnihilator ≠ ⊥ := mt Submodule.dualAnnihilator_eq_bot_iff.mp hU
  obtain ⟨χ,hχ,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨χ,hne,fun x hx => (Submodule.mem_dualAnnihilator _).mp hχ x hx⟩

theorem proper_obstruction (hnil : layer L s = ⊥) (A : LieSubalgebra ℚ L) (ha : A ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Horizontal χ ∧ ∀ x ∈ A, χ x = 0 := by
  obtain ⟨χ,hχ,hker⟩ := separating_form (A.toSubmodule ⊔ comm L)
    (fun h => ha (subalgebra_eq_top hnil A h))
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
  exact ⟨χ,hχ,(horizontal_iff χ).mpr h₂,fun _ hx => h₁ hx⟩

end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.Kernel
/-! # Detecting the one-sided center from a nonzero kernel -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule LieAlgebra

namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

/-- A subspace stable under bracketing and missing the full one-dimensional
    center must vanish. This induction starts at the last central layer
    and does not require a choice of a flag of ideals. -/
theorem zero_of_missing_center (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (P : L → Prop) (hsmul : ∀ c : ℚ, ∀ x, P x → P (c • x))
    (hbr : ∀ x y : L, P x → P ⁅y,x⁆)
    (h : ¬ ∀ z ∈ center ℚ L, P z) :
    ∀ x, P x → x = 0 := by
  suffices h₀ : ∀ x ∈ layer L 0, P x → x = 0 from
    fun x hx => h₀ x (LieSubmodule.mem_top _) hx
  refine Nat.decreasingInduction (motive := fun n _ => ∀ x ∈ layer L n, P x → x = 0)
    ?_ ?_ (Nat.zero_le s)
  · intro n _ ih x hx hp
    have hc : x ∈ center ℚ L := fun y => ih _ (bracket_mem y hx) (hbr x y hp)
    by_contra hne
    apply h
    intro z hz
    have hx' : (⟨x,hc⟩ : center ℚ L) ≠ 0 := fun he => hne (congrArg Subtype.val he)
    obtain ⟨c,he⟩ := exists_smul_eq_of_finrank_eq_one hd hx' ⟨z,hz⟩
    have he' : c • x = z := congrArg Subtype.val he
    exact he' ▸ hsmul c x hp
  · rw [hnil]
    exact fun x hx _ => (LieSubmodule.mem_bot x).mp hx

variable (K : LieSubalgebra ℚ (L × L))

/-- Projection of the given Lie subalgebra to the first factor. -/
def left : K →ₗ⁅ℚ⁆ L := (LieHom.fst ℚ L L).comp K.incl

/-- Projection to the second factor. -/
def right : K →ₗ⁅ℚ⁆ L := (LieHom.snd ℚ L L).comp K.incl

@[simp] theorem left_apply (u : K) : left K u = u.val.1 := rfl

@[simp] theorem right_apply (u : K) : right K u = u.val.2 := rfl

def LeftCenter : Prop := ∀ z ∈ center ℚ L, (z,0) ∈ K

def RightCenter : Prop := ∀ z ∈ center ℚ L, (0,z) ∈ K

theorem right_injective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : Function.Surjective (left K)) (h : ¬ LeftCenter K) :
    Function.Injective (right K) := by
  have h₀ : ∀ x, (x,0) ∈ K → x = 0 := by
    refine zero_of_missing_center hnil hd (fun x => (x,0) ∈ K) ?_ ?_ h
    · intro c x hx
      simpa only [Prod.smul_mk, smul_zero] using K.smul_mem c hx
    · intro x y hx
      obtain ⟨u,rfl⟩ := hL y
      simpa only [left_apply, LieAlgebra.Prod.bracket_apply, lie_zero] using K.lie_mem u.property hx
  intro a b he
  have he' : a.val.2 = b.val.2 := he
  refine Subtype.ext (Prod.ext (sub_eq_zero.mp (h₀ _ ?_)) he')
  simpa only [Prod.mk_sub_mk, he', sub_self] using
    K.sub_mem (show (a.val.1,a.val.2) ∈ K from a.property)
      (show (b.val.1,b.val.2) ∈ K from b.property)

theorem left_injective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hR : Function.Surjective (right K)) (h : ¬ RightCenter K) :
    Function.Injective (left K) := by
  have h₀ : ∀ x, (0,x) ∈ K → x = 0 := by
    refine zero_of_missing_center hnil hd (fun x => (0,x) ∈ K) ?_ ?_ h
    · intro c x hx
      simpa only [Prod.smul_mk, smul_zero] using K.smul_mem c hx
    · intro x y hx
      obtain ⟨u,rfl⟩ := hR y
      simpa only [right_apply, LieAlgebra.Prod.bracket_apply, lie_zero] using K.lie_mem u.property hx
  intro a b he
  have he' : a.val.1 = b.val.1 := he
  refine Subtype.ext (Prod.ext he' (sub_eq_zero.mp (h₀ _ ?_)))
  simpa only [Prod.mk_sub_mk, he', sub_self] using
    K.sub_mem (show (a.val.1,a.val.2) ∈ K from a.property)
      (show (b.val.1,b.val.2) ∈ K from b.property)

end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.Graph
/-! # The obstruction trichotomy and the rational graph -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule LieAlgebra

namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

variable {K : LieSubalgebra ℚ (L × L)}

/-- The automorphism sends the second projection to the first. -/
def Graph (K : LieSubalgebra ℚ (L × L)) (φ : L ≃ₗ⁅ℚ⁆ L) : Prop :=
  ∀ x y, (x,y) ∈ K ↔ x = φ y

theorem graph_of_surjective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : Function.Surjective (left K)) (hR : Function.Surjective (right K))
    (hl : ¬ LeftCenter K) (hr : ¬ RightCenter K) :
    ∃ φ : L ≃ₗ⁅ℚ⁆ L, Graph K φ := by
  let e := LieEquiv.ofBijective (left K) ⟨left_injective K hnil hd hR hr,hL⟩
  let d := LieEquiv.ofBijective (right K) ⟨right_injective K hnil hd hL hl,hR⟩
  refine ⟨d.symm.trans e,?_⟩
  intro x y
  constructor
  · intro hxy
    let u : K := ⟨(x,y),hxy⟩
    change e u = e (d.symm (d u))
    rw [d.symm_apply_apply]
  · intro he
    have h1 : (d.symm y).val.1 = x := he.symm
    have h2 : (d.symm y).val.2 = y := d.apply_symm_apply y
    rw [← show (d.symm y).val = (x,y) from Prod.ext h1 h2]
    exact (d.symm y).property

theorem Graph.unique {φ ψ : L ≃ₗ⁅ℚ⁆ L} (hφ : Graph K φ) (hψ : Graph K ψ) : φ = ψ := by
  apply LieEquiv.ext
  intro y
  exact (hψ _ _).mp ((hφ _ _).mpr rfl)

theorem surjective_of_abelianization {M : Type*} [LieRing M] [LieAlgebra ℚ M]
    (hnil : layer L s = ⊥) (g : M →ₗ⁅ℚ⁆ L) (h : g.range.toSubmodule ⊔ comm L = ⊤) :
    Function.Surjective g := by
  intro x
  exact (g.mem_range x).mp (by rw [subalgebra_eq_top hnil g.range h]; trivial)

theorem graph_of_abelianization (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : (left K).range.toSubmodule ⊔ comm L = ⊤)
    (hR : (right K).range.toSubmodule ⊔ comm L = ⊤)
    (hl : ¬ LeftCenter K) (hr : ¬ RightCenter K) :
    ∃ φ : L ≃ₗ⁅ℚ⁆ L, Graph K φ :=
  graph_of_surjective hnil hd (surjective_of_abelianization hnil _ hL)
    (surjective_of_abelianization hnil _ hR) hl hr

/-- A horizontal form killing one of the two projected subalgebras. -/
def Obstruction (K : LieSubalgebra ℚ (L × L)) (χ : L →ₗ[ℚ] ℚ) : Prop :=
  χ ≠ 0 ∧ Horizontal χ ∧
    ((∀ x y, (x,y) ∈ K → χ x = 0) ∨ (∀ x y, (x,y) ∈ K → χ y = 0))

theorem choices (hnil : layer L s = ⊥) (hd : Module.finrank ℚ (center ℚ L) = 1)
    (K : LieSubalgebra ℚ (L × L)) :
    (∃ χ, Obstruction K χ) ∨ LeftCenter K ∨ RightCenter K ∨ ∃ φ, Graph K φ := by
  by_cases hL : (left K).range.toSubmodule ⊔ comm L = ⊤
  · by_cases hR : (right K).range.toSubmodule ⊔ comm L = ⊤
    · right
      by_cases hl : LeftCenter K
      · exact Or.inl hl
      right
      by_cases hr : RightCenter K
      · exact Or.inl hr
      exact Or.inr (graph_of_abelianization hnil hd hL hR hl hr)
    obtain ⟨χ,hχ,hker⟩ := separating_form _ hR
    obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
    exact Or.inl ⟨χ,hχ,(horizontal_iff χ).mpr h₂,Or.inr
      (fun x y hxy => h₁ ((right K).mem_range_self ⟨(x,y),hxy⟩))⟩
  obtain ⟨χ,hχ,hker⟩ := separating_form _ hL
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
  exact Or.inl ⟨χ,hχ,(horizontal_iff χ).mpr h₂,Or.inl
    (fun x y hxy => h₁ ((left K).mem_range_self ⟨(x,y),hxy⟩))⟩

end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.Height
/-! # Bounded spanning sets and adapted rational bases -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- Vectors whose coordinates have bounded numerator and denominator. -/
def small (e : Basis (Fin m) ℚ L) (H : ℕ) : Set L :=
  {x | ∀ i, RationalHeightLE (e.repr x i) H}

/-- A bounded family of generators suffices, with no bound on its cardinality. -/
def Generated (e : Basis (Fin m) ℚ L) (U : Submodule ℚ L) (H : ℕ) : Prop :=
  Submodule.span ℚ (small e H ∩ (U : Set L)) = U

theorem Generated.of_span {ι : Type*} (v : ι → L)
    (h : Submodule.span ℚ (Set.range v) = U) (hv : ∀ i, v i ∈ small e H) :
    Generated e U H := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) ?_
  conv_lhs => rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨hv i, by rw [← h]; exact Submodule.subset_span (Set.mem_range_self i)⟩

theorem Generated.mono {F : ℕ} (h : Generated e U H) (hle : H ≤ F) :
    Generated e U F := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) ?_
  conv_lhs => rw [← h]
  exact Submodule.span_mono fun x hx => ⟨fun i => (hx.1 i).mono hle, hx.2⟩

theorem Generated.subset (h : Generated e U H) (hle : U ≤ V) :
    U ≤ Submodule.span ℚ (small e H ∩ (V : Set L)) := by
  conv_lhs => rw [← h]
  exact Submodule.span_mono fun _ hx => ⟨hx.1, hle hx.2⟩

theorem Generated.sup (h : Generated e U H) (g : Generated e V H) :
    Generated e (U ⊔ V) H :=
  le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2)
    (sup_le (h.subset le_sup_left) (g.subset le_sup_right))

theorem span_small (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H) :
    Submodule.span ℚ (small e H) = ⊤ := by
  apply top_unique
  rw [← e.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact fun j => (basis_repr_height_one e i j).mono hH

theorem layer_generated (e : Basis (Fin m) ℚ L)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) (n : ℕ) :
    Generated e (layer L n).toSubmodule (lieCoordinateHeight m H n) := by
  obtain ⟨r,_,v,hv,hb⟩ := exists_bounded_layer_spanning e hc n
  rw [Fintype.card_fin] at hb
  exact Generated.of_span v hv hb

theorem bounded_flag {n : ℕ} (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (P : Fin n → Submodule ℚ L) (hP : Antitone P) (h : ∀ i, Generated e (P i) H) :
    ∃ (b : Basis (Fin m) ℚ L) (k : Fin n → ℕ),
      (∀ j, b j ∈ small e H) ∧ (∀ i, k i ≤ m) ∧ ∀ i, P i = basisTail b (k i) := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hf := exists_sorted_flag_basis_from_spanning_set P hP (small e H) (span_small e hH) h
  rw [finrank_eq_card_basis e, Fintype.card_fin] at hf
  obtain ⟨b,w,hw,_,hb,he⟩ := hf
  exact ⟨b, fun i => weightCut w i.val,hb,fun _ => weightCut_le _ _,
    fun i => (he i).trans (span_weight_gt_eq_basisTail b w hw i.val)⟩

/-- Any spanning family contains a basis. -/
theorem basis_from_span (e : Basis (Fin m) ℚ L) (S : Set L)
    (hS : Submodule.span ℚ S = ⊤) :
    ∃ b : Basis (Fin m) ℚ L, ∀ j, b j ∈ S := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hf := exists_sorted_flag_basis_from_spanning_set (fun _ : Fin 0 => (⊤ : Submodule ℚ L))
    (fun _ _ _ => le_rfl) S hS (fun i => Fin.elim0 i)
  rw [finrank_eq_card_basis e, Fintype.card_fin] at hf
  obtain ⟨b,_,_,_,hb,_⟩ := hf
  exact ⟨b,hb⟩

end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.Bounded
/-! # Bounded annihilators and bounded maps from bounded generators -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace ArrayChowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- Matrix-entry bound for a linear map in a specified basis. -/
def MapHeight (e : Basis (Fin m) ℚ L) (φ : L →ₗ[ℚ] L) (H : ℕ) : Prop :=
  ∀ i, φ (e i) ∈ small e H

def FormHeight (e : Basis (Fin m) ℚ L) (χ : L →ₗ[ℚ] ℚ) (H : ℕ) : Prop :=
  ∀ i, RationalHeightLE (χ (e i)) H

theorem bounded_annihilator (hH : 1 ≤ H) (h : Generated e U H) (hu : U ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ U ≤ LinearMap.ker χ ∧ FormHeight e χ (rationalSolveHeight m H) := by
  obtain ⟨b,k,hb,hk,he⟩ := bounded_flag e hH (fun _ : Fin 1 => U)
    (fun _ _ _ => le_rfl) (fun _ => h)
  have h₀ : 0 < k 0 := by
    by_contra! hn
    exact hu ((he 0).trans (by rw [Nat.eq_zero_of_le_zero hn, basisTail_zero]))
  let i : Fin m := ⟨0,h₀.trans_le (hk 0)⟩
  refine ⟨b.coord i,?_,?_,?_⟩
  · intro hzero
    have ht := DFunLike.congr_fun hzero (b i)
    simp [Basis.coord_apply] at ht
  · intro x hx
    rw [he 0] at hx
    exact hx i h₀
  · have hinv := inverse_basis_entries_height e b hH hb
    rw [Fintype.card_fin] at hinv
    exact fun j => hinv j i

def mapCost (m H : ℕ) : ℕ := (m+1) * (rationalSolveHeight m H * H)^m

theorem map_height_of_basis (e b : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (hb : ∀ i, b i ∈ small e H) (φ : L →ₗ[ℚ] L) (hφ : ∀ i, φ (b i) ∈ small e H) :
    MapHeight e φ (mapCost m H) := by
  have hinv := inverse_basis_entries_height e b hH hb
  rw [Fintype.card_fin] at hinv
  intro i j
  have hsum := rationalHeightLE_sum (fun t => b.repr (e i) t * e.repr (φ (b t)) j)
    (fun t => (hinv i t).mul (hφ t j))
  rw [Fintype.card_fin] at hsum
  change RationalHeightLE (e.coord j (φ (e i))) _
  rw [← b.sum_repr (e i)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact hsum

theorem map_height_of_span {ι : Type*} (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (v : ι → L) (h : Submodule.span ℚ (Set.range v) = ⊤) (hv : ∀ i, v i ∈ small e H)
    (φ : L →ₗ[ℚ] L) (hφ : ∀ i, φ (v i) ∈ small e H) :
    MapHeight e φ (mapCost m H) := by
  obtain ⟨b,hb⟩ := basis_from_span e _ h
  refine map_height_of_basis e b hH ?_ φ ?_
  · intro i
    obtain ⟨a,ha⟩ := hb i
    rw [← ha]
    exact hv a
  · intro i
    obtain ⟨a,ha⟩ := hb i
    rw [← ha]
    exact hφ a

theorem span_projection {ι : Type*} {K : LieSubalgebra ℚ (L × L)}
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (π : L × L →ₗ⁅ℚ⁆ L) :
    Submodule.span ℚ (Set.range (fun i => π (v i))) = (π.comp K.incl).range.toSubmodule := by
  change Submodule.span ℚ (Set.range (π.toLinearMap ∘ v)) = _
  rw [Set.range_comp, ← Submodule.map_span, h]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,rfl⟩

end ArrayChowla.Subdirect
end
end
