import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Cycles
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.SmallBalls
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.OrderAndGeneration
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.Chebyshev

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/Rotation.lean.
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

namespace HexRotation
open Module Finset RotationWord
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxRecDepth 8192 in
lemma gap_sub (U : Rot E) {i j : ℕ} (hi : i ≤ j) :
    gap (U^j) (U^i) = gap (U^(j-i)) 1 := by
  rw [← gap_right (U^(j-i)) 1 (U^i),one_mul,← pow_add,Nat.sub_add_cancel hi]

variable [FiniteDimensional ℝ E]

set_option maxRecDepth 8192 in
theorem short_power (U : Rot E) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 41 ^ finrank ℝ E ∧ gap (U^m) 1 < 1/20 := by
  obtain ⟨L,hd,hp⟩ := rotation_subspace U
  let N := 41 ^ finrank ℝ E
  let f (i : ℕ) : L := ⟨op (U^i),hp i⟩
  have hb (i : ℕ) : ‖f i‖ ≤ 1 := by
    change ‖op (U^i)‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(U^i) x‖ ≤ 1 * ‖x‖
    rw [LinearIsometryEquiv.norm_map,one_mul]
  by_contra! h
  have sep (i j : ℕ) (hj : j ∈ range (N+1)) (hij : i < j) :
      1/20 ≤ ‖f j - f i‖ := by
    change 1/20 ≤ gap (U^j) (U^i)
    rw [gap_sub U hij.le]
    have hj' := mem_range.mp hj
    exact h (j-i) (by omega) (show j-i ≤ N by omega)
  have hs (i : ℕ) (hi : i ∈ range (N+1)) (j : ℕ) (hj : j ∈ range (N+1))
      (hij : i ≠ j) : 1/20 ≤ ‖f i - f j‖ := by
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · change 1/20 ≤ gap (U^i) (U^j)
      rw [gap_symm]
      exact sep i j hj hlt
    · exact sep j i hi hlt
  have hc := Rotation.pack_centers (range (N+1)) f (fun i _ => hb i) hs
  rw [card_range] at hc
  exact (Nat.not_succ_le_self N) (hc.trans (Nat.pow_le_pow_right (by decide) hd))

end HexRotation

end

section

namespace HexSym
open SimpleGraph Equiv
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

set_option maxRecDepth 8192 in
theorem symm_graph {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    mulCayley (↑(S ∪ S⁻¹) : Set G) = mulCayley (S : Set G) := by
  rw [Finset.coe_union,Finset.coe_inv,mulCayley_union,mulCayley_inv,sup_idem]

set_option maxRecDepth 8192 in
theorem connected {G : Type*} [Group G] [Finite G] (A : Set G)
    (hA : Subgroup.closure A = ⊤) : (mulCayley A).Connected := by
  classical
  let _ := Fintype.ofFinite G
  have hg := (Diameter.closure_symmetric A.toFinset).trans
    (show Subgroup.closure (↑A.toFinset : Set G) = ⊤ by rwa [Set.coe_toFinset])
  have hc := GroupGrowth.cayley_connected (Diameter.symmetric A.toFinset) hg
  rwa [symm_graph,Set.coe_toFinset] at hc

set_option maxRecDepth 8192 in
def evenSet (S : Finset (Perm V)) : Set (alternatingGroup V) :=
  {a | a.val ∈ evenLetters S}

set_option maxRecDepth 8192 in
theorem evenSet_closure (hS : Subgroup.closure (S : Set (Perm V)) = ⊤) :
    Subgroup.closure (evenSet S) = ⊤ := by
  have he : (alternatingGroup V).subtype '' evenSet S = (evenLetters S : Set (Perm V)) := by
    ext g
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hg
      exact ⟨⟨g,(mem_evenLetters.mp hg).2⟩,hg,rfl⟩
  apply top_unique
  rw [← Subgroup.map_subtype_le_map_subtype (G' := alternatingGroup V),
    ← MonoidHom.range_eq_map,Subgroup.range_subtype,MonoidHom.map_closure,he,generate hS]

set_option maxRecDepth 8192 in
theorem diameter_reduction (hS : Subgroup.closure (S : Set (Perm V)) = ⊤) :
    (mulCayley (S : Set (Perm V))).diam ≤ 3*(mulCayley (evenSet S)).diam + 1 := by
  have ha : (WordBall.cayleyGraph (evenLetters S)).Connected :=
    connected _ (evenSet_closure hS)
  have hw := (WordBall.cayleyGraph_coverage_iff (generate hS)).mpr ⟨ha,le_rfl⟩
  have hc := reduce_words hS hw
  have hg := (Diameter.closure_symmetric S).trans hS
  rw [← symm_graph S,← GroupGrowth.diameter_eq_cayley_diam (Diameter.symmetric S) hg,
    GroupGrowth.diameter_le_iff (Diameter.symmetric S) hg]
  exact fun x => GroupGrowth.mem_words.mpr (WordBall.mem_ball.mp (hc x))

end HexSym

end

section

namespace Hexagon.Factor
open Finset LowDegree
open scoped RealInnerProductSpace
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

abbrev unitVec (I : Type) [Fintype I] := EuclideanSpace.basisFun I ℝ
set_option maxRecDepth 8192 in
def asMap (A : I → J → ℝ) : Rows I →ₗ[ℝ] Rows J where
  toFun u := WithLp.toLp 2 (fun j => ∑ i, u i * A i j)
  map_add' u v := by
    ext j
    change (∑ i, (u i+v i)*A i j) = (∑ i, u i*A i j) + ∑ i, v i*A i j
    simp only [add_mul,sum_add_distrib]
  map_smul' c u := by
    ext j
    change (∑ i, c*u i*A i j) = c*∑ i, u i*A i j
    simp only [mul_assoc,mul_sum]

omit [Fintype J] in
set_option maxRecDepth 8192 in
lemma as_apply (A : I → J → ℝ) (u : Rows I) (j : J) :
    asMap A u j = ∑ i, u i*A i j := rfl

set_option maxRecDepth 8192 in
def entries (T : Rows I →ₗ[ℝ] Rows J) (i : I) (j : J) : ℝ := T (unitVec I i) j

omit [Fintype J] in
set_option maxRecDepth 8192 in
lemma entries_map (A : I → J → ℝ) : entries (asMap A) = A := by
  classical
  funext i j
  simp only [entries,as_apply,unitVec,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  simp [ite_mul]

omit [Fintype J] in
set_option maxRecDepth 8192 in
lemma map_entries (T : Rows I →ₗ[ℝ] Rows J) : asMap (entries T) = T := by
  apply (unitVec I).toBasis.ext
  intro i
  ext j
  exact congrFun (congrFun (entries_map (entries T)) i) j

set_option maxRecDepth 8192 in
lemma rows_sq (x : Rows I) : ‖x‖^2 = ∑ i, x i^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

set_option maxRecDepth 8192 in
lemma mass_eq (T : Rows I →ₗ[ℝ] Rows J) : mass (unitVec I) T =
    ∑ i, ∑ j, entries T i j^2 := by
  simp only [mass,rows_sq,entries]

set_option maxRecDepth 8192 in
lemma distance (T S : Rows I →ₗ[ℝ] Rows J) : mass (unitVec I) (T-S) =
    ∑ i, ∑ j, (entries T i j-entries S i j)^2 := by
  rw [mass_eq]
  rfl

end
end Hexagon.Factor

end

section

namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {I : Type} [Fintype I] {T S : E →ₗ[ℝ] F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
set_option maxRecDepth 8192 in
lemma cross (A : Data T) (B : Data S) (i j : Idx E) :
    ⟪A.e i,(A.H-B.H) (B.e j)⟫^2 ≤
      ⟪A.lift (A.e i),(T-S) (B.e j)⟫^2 + ⟪B.lift (B.e j),(T-S) (A.e i)⟫^2 := by
  have h₁ : ⟪A.e i,(A.H-B.H) (B.e j)⟫ =
      A.s i * ⟪A.e i,B.e j⟫ - B.s j * ⟪A.e i,B.e j⟫ := by
    rw [LinearMap.sub_apply,inner_sub_right,B.eigen,real_inner_smul_right,Data.H,diag_entry]
  have h₂ : ⟪A.lift (A.e i),(T-S) (B.e j)⟫ =
      A.s i * ⟪A.e i,B.e j⟫ - B.s j * ⟪A.lift (A.e i),B.lift (B.e j)⟫ := by
    rw [LinearMap.sub_apply,inner_sub_right,A.entry,B.factor,real_inner_smul_right]
  have h₃ : ⟪B.lift (B.e j),(T-S) (A.e i)⟫ =
      A.s i * ⟪A.lift (A.e i),B.lift (B.e j)⟫ - B.s j * ⟪A.e i,B.e j⟫ := by
    rw [LinearMap.sub_apply,inner_sub_right,B.entry,A.factor,real_inner_smul_right,
      real_inner_comm (A.lift (A.e i)),real_inner_comm (A.e i)]
  rw [h₁,h₂,h₃]
  exact scalar _ _ _ _ (A.pos _) (B.pos _)

set_option maxRecDepth 8192 in
theorem lipschitz (e : OrthonormalBasis I ℝ E) (A : Data T) (B : Data S) :
    mass e (A.H-B.H) ≤ 2*mass e (T-S) := by
  have h := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun i _ => cross A B i j
  simp only [A.e.sum_sq_inner_right,sum_add_distrib] at h
  have h₁ := sum_le_sum (s:=univ) fun j _ =>
    frame_bound A.e A.contract ((T-S) (B.e j))
  have h₂ := sum_le_sum (s:=univ) fun i _ =>
    frame_bound B.e B.contract ((T-S) (A.e i))
  rw [sum_comm] at h₂
  rw [same_mass e B.e,two_mul]
  exact h.trans (add_le_add (h₁.trans_eq (same_mass B.e e _))
    (h₂.trans_eq (same_mass A.e e _)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
set_option maxRecDepth 8192 in
theorem approximation (e : OrthonormalBasis I ℝ E) (A : Data T) (M : E →ₗ[ℝ] E) :
    mass e (T-A.lift.comp M) ≤ mass e (A.H-M) := by
  refine sum_le_sum fun i _ => ?_
  rw [LinearMap.sub_apply,LinearMap.comp_apply,← A.preimage,← map_sub,LinearMap.sub_apply]
  exact A.contract _

end
end Hexagon.Factor

end

section

namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable {T S : E →ₗ[ℝ] F}

set_option maxRecDepth 8192 in
def Data.shift (A : Data T) (e : E ≃ₗᵢ[ℝ] E) (f : F ≃ₗᵢ[ℝ] F)
    (he : ∀ x, T (e x) = f (S x)) : Data S where
  e := A.e.map e.symm
  s := A.s
  pos := A.pos
  gram i x := by
    rw [← f.inner_map_map,← he,← he,OrthonormalBasis.map_apply,e.apply_symm_apply,A.gram,
      ← e.inner_map_map (e.symm (A.e i)) x,e.apply_symm_apply]

set_option maxRecDepth 8192 in
lemma Data.shift_H (A : Data T) (e : E ≃ₗᵢ[ℝ] E) (f : F ≃ₗᵢ[ℝ] F)
    (he : ∀ x, T (e x) = f (S x)) (x : E) :
    e ((A.shift e f he).H x) = A.H (e x) := by
  apply Polar.coordinates A.e
  intro i
  have hh (y : E) : ⟪A.e i,e y⟫ = ⟪(A.shift e f he).e i,y⟫ := by
    change _ = ⟪e.symm (A.e i),y⟫
    rw [← e.inner_map_map (e.symm (A.e i)) y,e.apply_symm_apply]
  rw [hh,Data.H,diag_entry,Data.H,diag_entry,hh]
  rfl

variable {I J : Type} [Fintype I] [Fintype J]

set_option maxRecDepth 8192 in
def rename (e : Equiv.Perm I) := (unitVec I).equiv (unitVec I) e

set_option maxRecDepth 8192 in
lemma rename_one (e : Equiv.Perm I) (i : I) : rename e (unitVec I i) = unitVec I (e i) :=
  (unitVec I).equiv_apply_basis (unitVec I) e i

set_option maxRecDepth 8192 in
lemma rename_get (e : Equiv.Perm I) (i : I) (x : LowDegree.Rows I) :
    rename e x (e i) = x i := by
  have h := (rename e).inner_map_map (unitVec I i) x
  rw [rename_one] at h
  simpa only [unitVec,EuclideanSpace.basisFun_inner] using h

set_option maxRecDepth 8192 in
lemma reindex (A : I → J → ℝ) (e : Equiv.Perm I) (f : Equiv.Perm J) (x : LowDegree.Rows I) :
    asMap A (rename e x) =
      rename f (asMap (fun i j => A (e i) (f j)) x) := by
  ext j
  obtain ⟨b,rfl⟩ := f.surjective j
  rw [rename_get,as_apply,as_apply,← Equiv.sum_comp e (fun i => rename e x i*A i (f b))]
  exact sum_congr rfl fun i _ => by rw [rename_get]

set_option maxRecDepth 8192 in
theorem after_rename (A B : I → J → ℝ) (e : Equiv.Perm I) (f : Equiv.Perm J) :
    ∑ i, ∑ j, (entries (make (asMap A)).H i j-entries (make (asMap B)).H (e i) (e j))^2 ≤
      2*∑ i, ∑ j, (A i j-B (e i) (f j))^2 := by
  let C := make (asMap B)
  let D := C.shift (rename e) (rename f) (reindex B e f)
  have he (i j : I) : entries D.H i j = entries C.H (e i) (e j) := by
    rw [entries,← rename_get e j]
    unfold D
    rw [Data.shift_H,rename_one]
    rfl
  have h := lipschitz (unitVec I) (make (asMap A)) D
  rw [distance,distance,entries_map,entries_map] at h
  simp only [he] at h
  exact h

end
end Hexagon.Factor

end

section

namespace Hexagon.Last
open Real WordBall Equiv Diameter

variable {V : Type} [Fintype V] [DecidableEq V]
  {S : Finset (Perm V)} {W : ℕ} {δ c : ℝ}

set_option maxRecDepth 8192 in
theorem of_gain_exp (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Sixteen.Nine S)
    (hn : 10^16 ≤ Fintype.card V) (hw : 1 ≤ W) (hc : 0 < c)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hT : (Fintype.card V:ℝ)^δ ≤ exponent S W) (hg : GainExp S W δ c) :
    Covers S ⌊(W:ℝ)*exp (cost c*log (Fintype.card V)*log (1/δ))⌋₊ := by
  have hn' : (9:ℝ) ≤ Fintype.card V := by
    exact_mod_cast (by omega : 9 ≤ Fintype.card V)
  have hL : 1 ≤ log (Fintype.card V) :=
    (le_log_iff_exp_le (by linarith only [hn'])).mpr
      (by linarith only [hn',exp_one_lt_three])
  obtain ⟨j,hj,a,ha,hne,hsize⟩ :=
    find_small (by omega) hc hd (by linarith only [hd']) hT hg
  exact Covers.mono
    (proposition_three hs h9 hn (12*(19^j*W)) (show 0 < 12*(19^j*W) by positivity) a ha hne hsize)
    (radius W hL hd hd' hj)

end Hexagon.Last

end

section

namespace Hexagon.Last
open Real WordBall Equiv Diameter

variable {V : Type} [Fintype V] [DecidableEq V]
  {S : Finset (Perm V)} {W : ℕ} {δ c₀ : ℝ}

set_option maxRecDepth 8192 in
def Counts (S : Finset (Perm V)) (W : ℕ) (δ c₀ : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ R, W ≤ R → (n:ℝ)^δ ≤ exponent S R → ¬ Small S (12*R) →
    let T := exponent S R
    let η := (log T/log n)/100000000
    let k := ⌊(1-η)*T⌋₊
    ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+c₀*η) →
      ∃ (M : ℕ) (b : ℝ), b ≤ (log n)^2 ∧ (n:ℝ)^((1-η)*k) ≤ M ∧
        (M:ℝ)*(M/(n.choose k:ℝ)/(n:ℝ)^b)^((1:ℝ)/100000) ≤ (ball S (19*R)).card

set_option maxRecDepth 8192 in
noncomputable def coefficient (c₀ : ℝ) : ℝ := min (c₀/100000000) (1/400000)

set_option maxRecDepth 8192 in
theorem coefficient_pos (hc : 0 < c₀) : 0 < coefficient c₀ := by
  unfold coefficient
  positivity

end Hexagon.Last

end

section

namespace Hexagon.Observe
open Finset Equiv Law Real Four.Dist

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {ξ ν : Prob V} {t θ : ℝ} {m : ℕ} {w : I → ℝ}
    {U : I → Finset V} {c : I → V → Test V → V → ℝ}
    {P : I → Perm V → Fin m → V} {A : Predictor V m}

set_option maxRecDepth 8192 in
theorem Input.moments (D : Input ξ ν t θ w U c P A) (i : I)
    (hu : ((U i).card:ℝ) ≤ 2*t) :
    ξ.E (fun h => ∑ x, moment (signal (U i) (c i) h) x) ≤
      10^36*Fintype.card V*(t*θ)^2 := by
  have h (x : V) : ξ.E (fun g => moment (signal (U i) (c i) g) x) ≤
      10^36*(t*θ)^2 := by
    unfold moment
    rw [e_sum ξ univ (fun b g => uniform V b * signal (U i) (c i) g x b ^ 4)]
    have hh := sum_le_sum (s := univ) fun b _ => mul_le_mul_of_nonneg_left
      (fourth D.degree D.strong D.scale D.lower _ hu _ (D.zero i x b)
        (D.bound i x b) (D.squares i x b)) (uniform_nn b)
    rw [← sum_mul,uniform_total (lt_of_lt_of_le (by decide) D.degree),one_mul] at hh
    simp_rw [Prob.E_mul]
    exact hh
  rw [e_sum ξ univ (fun x g => moment (signal (U i) (c i) g) x)]
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
theorem Input.atom (D : Input ξ ν t θ w U c P A) :
    ∃ g, exp (-(10:ℝ)^66*(log (Fintype.card V))^2) ≤ ν.w g := by
  obtain ⟨i,h,hs,hfour,hprice⟩ := D.choose D.moments
  exact recover_atom (le_trans (by decide) D.degree) D.large D.separated
    (lt_of_lt_of_le (by norm_num) D.lower) (P i h) A _ D.length hs hfour hprice

end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxRecDepth 8192 in
def Operator (K : Kernel V) (θ : ℝ) : Prop :=
  ∀ u : V → V → ℝ,
    (∑ b, (∑ x, ∑ z, u x z * K x b z)^2) ≤
      16*(Fintype.card V:ℝ)^3*θ*(∑ x, ∑ z, u x z ^ 2)

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma uniform_cube (b : Test V) : uniform V b = ((Fintype.card V:ℝ)^3)⁻¹ := by
  simp [uniform,Test]

set_option maxRecDepth 8192 in
theorem Operator.control {K : Kernel V} {θ : ℝ} (hk : Operator K θ)
    (hn : 0 < Fintype.card V) : Control K θ := by
  intro d
  let n := (Fintype.card V:ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have h (x : V) :
      (∑ b, (∑ z, d z * K x b z)^2) ≤ 16*n^3*θ*(∑ z, d z ^ 2) := by
    let u (y z : V) := if y = x then d z else 0
    have he (b : Test V) : (∑ y, ∑ z, u y z * K y b z) = ∑ z, d z * K x b z := by
      rw [sum_eq_single x]
      · simp [u]
      · intro y _ hy
        simp [u,hy]
      · simp
    have hf : (∑ y, ∑ z, u y z ^ 2) = ∑ z, d z ^ 2 := by
      rw [sum_eq_single x]
      · simp [u]
      · intro y _ hy
        simp [u,hy]
      · simp
    simpa only [he,hf] using hk u
  simp_rw [uniform_cube]
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun x _ => h x)
    (inv_nonneg.mpr (pow_nonneg hn'.le 3))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  change (n^3)⁻¹ * (n * (16*n^3*θ*∑ z, d z^2)) = 16*n*θ*∑ z, d z^2
  field_simp

set_option maxRecDepth 8192 in
def mean (f : V → ℝ) := (Fintype.card V:ℝ)⁻¹ * ∑ z, f z

set_option maxRecDepth 8192 in
def center (G : Kernel V) : Kernel V :=
  fun x b z => G x b z - mean (G x b)

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma sum_center (G : Kernel V) (x : V) (b : Test V) : ∑ z, center G x b z = 0 := by
  have hp : (Fintype.card V:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)).ne'
  unfold center mean
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_inv_cancel_left₀ hp,sub_self]

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma center_bound {G : Kernel V} (hg : ∀ x b z, |G x b z| ≤ 1)
    (x : V) (b : Test V) (z : V) : |center G x b z| ≤ 2 := by
  have hp : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hm : |mean (G x b)| ≤ 1 := by
    unfold mean
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum (s := univ) fun t _ => hg x b t).trans_eq (by simp)
  exact (abs_sub _ _).trans (by linarith only [hg x b z,hm])

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma center_contraction (G : Kernel V) (x : V) (b : Test V)
    (f : V → ℝ) (hf : ∑ z, f z = 0) :
    (∑ z, (center G x b z - f z)^2) ≤ ∑ z, (G x b z - f z)^2 := by
  let a := mean (G x b)
  let d z := center G x b z - f z
  have hz : ∑ z, d z = 0 := by unfold d; rw [sum_sub_distrib,sum_center,hf,sub_zero]
  have he (z : V) : (G x b z - f z)^2 = d z^2 + 2*a*d z + a^2 := by
    unfold d center a
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,hz,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma center_squares (G : Kernel V) (x : V) (b : Test V) :
    (∑ z, center G x b z ^ 2) ≤ ∑ z, G x b z ^ 2 := by
  simpa only [sub_zero] using center_contraction G x b (fun _ => 0) (by simp)

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv Four Law Four.Dist
noncomputable section
variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] {θ : ℝ}
    {ξ ν : Prob V}

set_option maxRecDepth 8192 in
def discrepancy (c K : Kernel V) (g : Perm V) :=
  ∑ b, uniform V b * ∑ x, ∑ z, (c x b z - K (g x) (g ∘ b) (g z))^2

set_option maxRecDepth 8192 in
def sampled (c K : Kernel V) (g : Perm V) (U : Finset V) (h : Perm V) :=
  ∑ b, uniform V b * ∑ x, (∑ z ∈ U, (c x b (h z) - K (g x) (g ∘ b) (g (h z))))^2

set_option maxRecDepth 8192 in
def Centered (c : Kernel V) : Prop := ∀ x b, ∑ z, c x b z = 0

set_option maxRecDepth 8192 in
theorem sampled_bound (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    {c K : Kernel V} (hc : Centered c) (hk : Centered K) (g : Perm V) (U : Finset V) :
    ξ.E (sampled c K g U) ≤ (2*U.card/(Fintype.card V:ℝ))*discrepancy c K g := by
  let d (b : Test V) (x z : V) := c x b z - K (g x) (g ∘ b) (g z)
  have hd (b : Test V) (x : V) : ∑ z, d b x z = 0 := by
    unfold d
    rw [sum_sub_distrib,Equiv.sum_comp g (K (g x) (g ∘ b)),hc,hk,sub_self]
  let a := 2*U.card/(Fintype.card V:ℝ)
  let f (b : Test V) (x : V) (h : Perm V) := (∑ z ∈ U, d b x (h z))^2
  change ξ.E (fun h => ∑ b, uniform V b * ∑ x, f b x h) ≤
    a * ∑ b, uniform V b * ∑ x, ∑ z, d b x z ^ 2
  rw [avg_weights _ _ (fun b h => ∑ x, f b x h),mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_left_comm a,e_sum ξ univ (f b)]
  apply mul_le_mul_of_nonneg_left _ (uniform_nn b)
  rw [mul_sum]
  exact sum_le_sum fun x _ => second hn hξ U (d b x) (hd b x)

set_option maxRecDepth 8192 in
lemma price_fixed (S : Scheme V) (K : (R → V) → Kernel V)
    (c : Kernel V) (X : R → V) (i : S.I) (h : Perm V)
    (hk : ∀ Y, Control (K Y) θ) :
    price ν (pack S X i h) (predict S K) (signal (S.U i) c h) ≤
      2*ν.E (fun g => sampled c (K (g ∘ X)) g (S.U i) h) +
        32*Fintype.card V*θ*ν.E (fun g => setChange (S.U i) (S.W (move S h i) g) (g*h)) := by
  let U := S.U i
  let W (g : Perm V) := S.W (move S h i) g
  let err (g : Perm V) (x : V) (b : Test V) :=
    (signal U c h x b - predict S K (g ∘ pack S X i h) (g x) (g ∘ b))^2
  unfold price error
  rw [← avg_weights ν (uniform V) (fun b g => ∑ x, err g x b),
    ← ν.E_mul,← ν.E_mul,← avg_add]
  refine e_mono ν fun g => ?_
  let M := K (g ∘ X)
  let D (x : V) (b : Test V) :=
    ∑ z ∈ U, (c x b (h z) - M (g x) (g ∘ b) (g (h z)))
  let T (x : V) (b : Test V) :=
    (∑ z ∈ U, M (g x) (g ∘ b) ((g*h) z)) - ∑ z ∈ W g, M (g x) (g ∘ b) z
  have h₁ (x : V) (b : Test V) : err g x b ≤ 2*D x b ^ 2 + 2*T x b ^ 2 := by
    have he : err g x b = (D x b + T x b)^2 := by
      unfold err D T M U W signal
      rw [predict_image,sum_sub_distrib]
      simp only [Perm.mul_apply]
      ring
    rw [he]
    linarith only [sq_nonneg (D x b - T x b)]
  have h₂ : (∑ b, uniform V b * ∑ x, T x b ^ 2) ≤
      16*Fintype.card V*θ*setChange U (W g) (g*h) :=
    (hk (g ∘ X)).change g (g*h) U (W g)
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun x _ => h₁ x b) (uniform_nn b)).trans ?_
  simp_rw [sum_add_distrib,← mul_sum,mul_add]
  change _ ≤ 2 * (∑ b, uniform V b * ∑ x, D x b ^ 2) +
    32*Fintype.card V*θ*setChange U (W g) (g*h)
  have h₃ (f : V → Test V → ℝ) :
      ∑ b, uniform V b * (2 * ∑ x, f x b^2) = 2 * ∑ b, uniform V b * ∑ x, f x b^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [sum_add_distrib,h₃ D,h₃ T]
  linarith only [h₂]

set_option maxRecDepth 8192 in
theorem price_average (S : Scheme V) (K : (R → V) → Kernel V)
    (c : Kernel V) (X : R → V) (i : S.I)
    (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (hc : Centered c) (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ) :
    ξ.E (fun h => price ν (pack S X i h) (predict S K) (signal (S.U i) c h)) ≤
      (4*(S.U i).card/(Fintype.card V:ℝ)) *
          ν.E (fun g => discrepancy c (K (g ∘ X)) g) +
        32*Fintype.card V*θ*combined S ξ ν i := by
  refine (e_mono ξ (fun h => price_fixed (ν := ν) S K c X i h hK)).trans ?_
  rw [avg_add,ξ.E_mul,ξ.E_mul,
    avg_swap ξ ν (fun h g => sampled c (K (g ∘ X)) g (S.U i) h)]
  refine add_le_add ?_ le_rfl
  have hx := e_mono ν (fun g => sampled_bound hn hξ hc (hk (g ∘ X)) g (S.U i))
  rw [ν.E_mul] at hx
  exact (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end Hexagon.Observe

end

section

namespace HexOrder
open Finset Equiv
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {U Y : Finset X}
  {ε : ℝ} {w : Perm X → ℝ} {u v : X} {a : Perm X} {k m : ℕ}

omit [Fintype X] [DecidableEq X] in
set_option maxRecDepth 8192 in
lemma pow_at (h : a u = u) (j : ℕ) : (a^j) u = u := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,Perm.mul_apply,h,ih]

set_option maxRecDepth 8192 in
lemma pow_rest (hu : a u = u) (hv : a v = v) (j : ℕ) {z : X}
    (hz : z ∈ rest u v) : (a^j) z ∈ rest u v := by
  rw [in_rest] at hz ⊢
  exact ⟨fun h => hz.1 ((a^j).injective (h.trans (pow_at hu j).symm)),
    fun h => hz.2 ((a^j).injective (h.trans (pow_at hv j).symm))⟩

set_option maxRecDepth 8192 in
lemma agreements (a : Perm X) (U : Finset X)
    (hb : ∀ j : ℕ, 1 ≤ j → ((a^j).supportᶜ).card ≤ j*m)
    (r s : Fin (k+1)) (h : r ≠ s) :
    (U.filter fun x => (a^r.val) x = (a^s.val) x).card ≤ k*m := by
  have lower (i j : ℕ) (hi : i < j) (hj : j ≤ k) :
      (U.filter fun x => (a^i) x = (a^j) x).card ≤ k*m := by
    refine le_trans (card_le_card ?_) ((hb (j-i) (by omega)).trans
      (Nat.mul_le_mul_right _ (by omega)))
    intro x hx
    obtain ⟨_,he⟩ := mem_filter.mp hx
    refine mem_compl.mpr (Perm.notMem_support.mpr ((a^i).injective ?_))
    rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le hi.le,he]
  rcases lt_or_gt_of_ne h with hh|hh
  · exact lower _ _ hh (by omega)
  · have he : (U.filter fun x => (a^r.val) x = (a^s.val) x) =
        (U.filter fun x => (a^s.val) x = (a^r.val) x) := by
      ext x
      rw [mem_filter,mem_filter]
      exact and_congr_right fun _ => eq_comm
    rw [he]
    exact lower _ _ hh (by omega)

set_option maxRecDepth 8192 in
theorem Sample.corr (s : Sample U Y ε w) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hn : 1 < (Y.card:ℝ)) (hcard : U.card = Y.card)
    (ha : ∀ j : ℕ, ∀ z ∈ U, (a^j) z ∈ U)
    (hb : ∀ j : ℕ, 1 ≤ j → ((a^j).supportᶜ).card ≤ j*m)
    (f : X → ℝ) (hf : ∑ z ∈ Y, f z = 0) (r t : Fin (k+1)) :
    avg w (fun g => ∑ z ∈ U, f (g ((a^r.val) z))*f (g ((a^t.val) z))) ≤
      ((if r = t then 1 else (k:ℝ)*m/Y.card) + 2*ε) * energy Y f := by
  let D := U.filter fun z => (a^r.val) z = (a^t.val) z
  have hp := zero_lt_one.trans hn
  have hd : (D.card:ℝ) ≤ Y.card*(if r = t then 1 else (k:ℝ)*m/Y.card) := by
    by_cases h : r = t
    · rw [ite_eq_left h,mul_one]
      exact Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq hcard)
    rw [ite_eq_right h,mul_div_cancel₀ _ hp.ne']
    exact_mod_cast agreements a U hb r t h
  have hc := sum_le_sum (s:=U) fun z hz =>
    s.cov hn he he' hf (ha r.val z hz) (ha t.val z hz)
  rw [← mul_sum,← sum_mul,sum_add_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,hcard] at hc
  apply le_of_mul_le_mul_left _ hp
  rw [avg_sum]
  refine hc.trans ?_
  rw [← mul_assoc (Y.card:ℝ) _ (energy Y f),mul_add]
  exact mul_le_mul_of_nonneg_right (add_le_add hd le_rfl) (energy_nn _ _)

end
end HexOrder

end

section

namespace HexOrder
open Finset Equiv WordBall Seventeen Sixteen

variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {a h : Perm X} {C B : Finset X}
    {R K W d m Q E : ℕ} {x y : X}

set_option maxRecDepth 8192 in
def Escapes (A : Finset (Perm X)) (a : Perm X) (m : ℕ) (x : X)
    (C B : Finset X) (W : ℕ) : Prop :=
  ∀ Z : Finset X, Z.card ≤ 3 → Disjoint Z B → Disjoint Z C →
    ∃ v ∈ ball A W, v x = x ∧ v ((a^m) x) = (a^m) x ∧
      (∀ z ∈ C, v z = z) ∧ ∀ z ∈ Z, v z ∉ (a^m).support

set_option maxRecDepth 8192 in
theorem adjust (hs : ∀ g ∈ A, g⁻¹ ∈ A) (ha : a ∈ ball A W)
    (hc : C.Nonempty) (hC : ∀ z ∈ C, a z = z)
    (he : Escapes A a m x C B W)
    (T : Finset X) (ht : Disjoint T B) (hu : (T \ C).card ≤ 3) :
    ∃ b ∈ ball A (W + W*(Fintype.card X)^5 + W), b x = (a^m) x ∧ ∀ z ∈ T, b z = z := by
  obtain ⟨v,hv,vx,vy,vf,ve⟩ :=
    he (T \ C) hu (ht.mono_left sdiff_subset) sdiff_disjoint
  have hp (z : X) (hz : z ∈ C) : orderOf (a.cycleOf z) = 1 := by
    rw [(a.cycleOf_eq_one_iff).mpr (hC z hz),orderOf_one]
  have hdis : Disjoint (T.map v.toEmbedding) (a^m).support := by
    refine disjoint_left.mpr fun z hz => ?_
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    change v u ∉ (a^m).support
    by_cases hc' : u ∈ C
    · rw [vf u hc',Perm.notMem_support,power_fixes,hp u hc']
      exact one_dvd _
    exact ve u (mem_sdiff.mpr ⟨hu,hc'⟩)
  have ht' : (T.map v.toEmbedding \ C).card ≤ 3 := by
    have sub : T.map v.toEmbedding \ C ⊆ (T \ C).map v.toEmbedding := by
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
      exact mem_map.mpr ⟨u,mem_sdiff.mpr ⟨hu,fun h => hz' ((vf u h).symm ▸ h)⟩,rfl⟩
    exact (card_le_card sub).trans (by rwa [card_map])
  obtain ⟨b,hb,bx,bf⟩ := short_move ha m x hc hp hdis ht'
  refine ⟨v⁻¹*b*v,mul_mem (mul_mem (inv_mem hs hv) hb) hv,?_,?_⟩
  · change v.symm (b (v x)) = _
    rw [vx,bx]
    exact v.symm_apply_eq.mpr vy.symm
  · intro z hz
    change v.symm (b (v z)) = _
    rw [bf (v z) (mem_map.mpr ⟨z,hz,rfl⟩),v.symm_apply_apply]

set_option maxRecDepth 8192 in
def Prepared (A : Finset (Perm X)) (a : Perm X) (K d W : ℕ) : Prop :=
  ∀ m : ℕ, a^m ≠ 1 → 100*(a^m).support.card < Fintype.card X →
    ∃ (x : X) (C B : Finset X), (a^m) x ≠ x ∧ K ≤ C.card ∧
      (∀ z ∈ C, a z = z) ∧ Disjoint C B ∧ x ∈ B ∧ (a^m) x ∈ B ∧
      (3*B.card)^d * (Fintype.card X)^3 < (Fintype.card X - K)^d ∧
      Escapes A a m x C B W

omit [DecidableEq X] in
set_option maxRecDepth 8192 in
theorem order_after_power (hq : 0 < Q) (hu : Q ≤ (Fintype.card X)^E)
    (ho : (Fintype.card X)^(E+100) < orderOf h) :
    (Fintype.card X)^100 < orderOf (h^Q) := by
  have hh : orderOf h ∣ Q * orderOf (h^Q) :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul,pow_orderOf_eq_one])
  by_contra! he
  apply ho.not_ge
  rw [pow_add]
  exact (Nat.le_of_dvd (Nat.mul_pos hq (orderOf_pos _)) hh).trans (Nat.mul_le_mul hu he)

set_option maxRecDepth 8192 in
theorem routes (hs : ∀ g ∈ A, g⁻¹ ∈ A) (h9 : Nine A)
    (hn : 9 ≤ Fintype.card X) (hr : 1 ≤ W) (hk : 1 ≤ K)
    (ha : a ∈ ball A W) (ho : (Fintype.card X)^100 < orderOf a)
    (hp : Prepared A a K d W) :
    Routes A K (W*(Fintype.card X)^100*(4+2*d)^K) := by
  obtain ⟨m,_,hm,hm'⟩ := small_support_power a 100 (by omega) ho
  obtain ⟨x,C,B,hx,hc,hC,hd,hb,hb',hsize,he⟩ := hp m hm hm'
  have hw : (Fintype.card X)^3 ≤ W*(Fintype.card X)^100 :=
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ (100:ℕ))).trans
      (le_mul_of_one_le_left (Nat.zero_le _) hr)
  refine HexOrder.iterate_moves hs h9 hn hw hsize hc hd hb hb' hx.symm ?_
  intro T _ ht hu
  obtain ⟨b,hb₀,h₁,h₂⟩ := adjust hs ha (card_pos.mp (hk.trans hc)) hC he T ht hu
  refine ⟨b,ball_mono ?_ hb₀,h₁,h₂⟩
  have hpow : 1 ≤ (Fintype.card X)^5 := one_le_pow₀ (by omega)
  have ht₀ := Nat.mul_le_mul_left ((Fintype.card X)^5) hn
  have hh : 1 + (Fintype.card X)^5 + 1 ≤ (Fintype.card X)^100 := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ (100:ℕ)))
    rw [pow_succ _ 5]
    omega
  simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left W hh

end HexOrder

end

section

namespace HexOrder
open Finset WordBall Seventeen Equiv Real Sixteen

set_option maxRecDepth 8192 in
theorem ratio_of_sparsity {n K b r e : ℕ} (hn : 2 ≤ n) (hk : 2*K ≤ n)
    (hr : n ≤ r^e) (hb : 6*r*b < n) :
    (3*b)^(e*4)*n^3 < (n-K)^(e*4) := by
  have he : e ≠ 0 := by intro he; rw [he,pow_zero] at hr; omega
  have h₁ : n^3 ≤ r^(e*4) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ (4:ℕ))).trans
      (Nat.pow_le_pow_left hr 4)
  have h₂ : (3*b)*r < n-K := by
    rw [show 6*r*b = 2*(3*b*r) by ring] at hb
    omega
  calc
    _ ≤ (3*b)^(e*4)*r^(e*4) := Nat.mul_le_mul_left _ h₁
    _ = (3*b*r)^(e*4) := (mul_pow _ _ _).symm
    _ < _ := Nat.pow_lt_pow_left h₂ (by omega)

set_option maxRecDepth 8192 in
theorem extreme_order {X : Type*} [Fintype X] [DecidableEq X]
    {S : Finset (Perm X)} {g : Perm X} {R r e : ℕ} {C : ℝ}
    (hs : ∀ a ∈ S, a⁻¹ ∈ S) (h9 : Nine S)
    (hL : 100000000 ≤ log (Fintype.card X)) (hc : 0 < C)
    (hu : C+1 ≤ log (Fintype.card X)) (hR : 1 ≤ R) (hg : g ∈ ball S R)
    (hr : Fintype.card X ≤ r^e) (ho : (Fintype.card X)^(6*r) < orderOf g) :
    Routes S ⌈C*log (Fintype.card X)⌉₊
      (R*(Fintype.card X)^(5+(4+2*(e*4))*⌈C+1⌉₊)) := by
  let n := Fintype.card X
  let K := ⌈C*log n⌉₊
  have hn : 9 ≤ n := le_trans (by decide : 9 ≤ 100000000) (Five.n_of_log _ hL)
  have h₁ : 2*K^2 ≤ n := tuple_room hL hc hu
  have h₂ : K ≤ K^2 := by nlinarith
  have h₃ : r ≠ 0 := by
    intro hh
    cases e with
    | zero => rw [pow_zero] at hr; exact (by omega : n ≤ 1 → False) hr
    | succ e => rw [hh,zero_pow (by omega : e+1 ≠ 0)] at hr; exact (by omega : n ≤ 0 → False) hr
  obtain ⟨m,_,hm,hv⟩ := small_support_power g (6*r) (show 2 ≤ n by omega) ho
  have hsup : (g^m).support.card ≤ r*(g^m).support.card :=
    le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  have ht : K^2 < n - (g^m).support.card := by
    change 6*r*(g^m).support.card < n at hv
    rw [Nat.mul_assoc] at hv
    omega
  obtain ⟨c,_,_,_,U,hk,hU⟩ := equal_periods g m K ht
  obtain ⟨x,hx⟩ : ∃ x, (g^m) x ≠ x := by
    by_contra! he
    exact hm (Equiv.ext he)
  have hx' := Perm.mem_support.mpr hx
  have hy : (g^m) x ∈ (g^m).support :=
    Perm.mem_support.mpr (fun he => hx ((g^m).injective he))
  have hd : Disjoint U (g^m).support :=
    disjoint_left.mpr fun z hz => (hU z hz).1
  have hsize := ratio_of_sparsity (show 2 ≤ n by omega) (show 2*K ≤ n by omega) hr hv
  have hw : n^3 ≤ R*n^5 := (Nat.pow_le_pow_right (by omega)
    (by decide : 3 ≤ (5:ℕ))).trans (le_mul_of_one_le_left (Nat.zero_le _) hR)
  have hmove (T : Finset X) (_ : T.card < K) (hdis : Disjoint T (g^m).support)
      (hT : (T \ U).card ≤ 3) :=
    short_move hg m x (card_pos.mp (by omega : 0 < U.card)) (c := c)
      (fun z hz => (hU z hz).2) hdis hT
  refine (HexOrder.iterate_moves hs h9 hn hw hsize hk.le hd hx' hy hx.symm hmove).mono ?_
  rw [pow_add,← Nat.mul_assoc R]
  exact Nat.mul_le_mul_left _ (polynomial (by linarith only [hL] : 1 ≤ log (Fintype.card X))
    hc (e*4))

end HexOrder

end

section

namespace HexOrder
open Finset Equiv WordBall
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X]

structure Frame (a : Perm X) (K k : ℕ) (T : ℝ) : Prop where
  degree : 100000000 ≤ Fintype.card X
  positive : 1 ≤ K
  threshold : 10000 ≤ T
  enough : 10000*(K:ℝ)*Fintype.card X ≤ T^2
  upper : T^4 ≤ (Fintype.card X:ℝ)^3
  lower : T ≤ ((a.supportᶜ).card:ℝ)
  half : 2*(a.supportᶜ).card ≤ Fintype.card X
  multiples : ∀ j : ℕ, 1 ≤ j → ((a^j).supportᶜ).card ≤ j*(a.supportᶜ).card
  index : 1 ≤ k
  window : k^2*(a.supportᶜ).card ≤ Fintype.card X
  maximal : Fintype.card X < (k+1)^2*(a.supportᶜ).card

variable {a : Perm X} {K k : ℕ} {T : ℝ} {x y u v : X} {C : Finset X}

set_option maxRecDepth 8192 in
def pool (a : Perm X) (u v : X) := ((a.supportᶜ).erase u).erase v

set_option maxRecDepth 8192 in
lemma pool_sub (a : Perm X) (u v : X) : pool a u v ⊆ rest u v := by
  intro i hi
  obtain ⟨hv,ht⟩ := mem_erase.mp hi
  exact in_rest.mpr ⟨(mem_erase.mp ht).1,hv⟩

set_option maxRecDepth 8192 in
lemma pool_fix (a : Perm X) (u v : X) : pool a u v ⊆ a.supportᶜ :=
  (erase_subset _ _).trans (erase_subset _ _)

namespace Frame
variable (H : Frame a K k T)
include H

set_option maxRecDepth 8192 in
lemma fixed_pos : 2 ≤ (a.supportᶜ).card := by
  have h : (2:ℝ) ≤ (a.supportᶜ).card := by linarith only [H.threshold,H.lower]
  exact_mod_cast h

set_option maxRecDepth 8192 in
lemma endpoints (hx : x ≠ y) :
    (↑(rest x y).card:ℝ) = (Fintype.card X:ℝ)-2 ∧ 100000 ≤ (↑(rest x y).card:ℝ) := by
  have hn := H.degree
  rw [rest_card hx,Nat.cast_sub (by omega),Nat.cast_ofNat]
  have hn' : (100000000:ℝ) ≤ Fintype.card X := by exact_mod_cast hn
  exact ⟨rfl,by linarith only [hn']⟩

set_option maxRecDepth 8192 in
lemma pool_lower (u v : X) : ((a.supportᶜ).card:ℝ) ≤ 2*(pool a u v).card := by
  have hc : 4 ≤ (a.supportᶜ).card := by
    have h : (4:ℝ) ≤ (a.supportᶜ).card := by linarith only [H.threshold,H.lower]
    exact_mod_cast h
  have hh : (a.supportᶜ).card-1 ≤ ((a.supportᶜ).erase u).card := pred_card_le_card_erase
  have hi : ((a.supportᶜ).erase u).card-1 ≤ (pool a u v).card := pred_card_le_card_erase
  exact_mod_cast (show (a.supportᶜ).card ≤ 2*(pool a u v).card by omega)

set_option maxRecDepth 8192 in
theorem choose (hx : x ≠ y) (s : Perm X → ℝ)
    (hs : Sample (rest u v) (rest x y) (1/(Fintype.card X:ℝ)) s)
    (hc : C ⊆ rest x y) (hsize : T ≤ (C.card:ℝ))
    (G : Perm X → ℝ) (B : ℝ) (hg : ∀ g, 0 ≤ G g) (hb : 0 ≤ B)
    (hG : avg s G ≤ 9/10*B) :
    ∃ g : Perm X, s g ≠ 0 ∧ G g ≤ B ∧
      ∃ D ⊆ kept (pool a u v) C g, D.card < C.card ∧ K ≤ D.card ∧
        ((a.supportᶜ).card:ℝ)*C.card ≤ 4*Fintype.card X*D.card := by
  let U := pool a u v
  let Y := rest x y
  let n := Fintype.card X
  let μ := (U.card:ℝ)*C.card/Y.card
  have hn : (100000000:ℝ) ≤ n := by exact_mod_cast H.degree
  have hn₀ : 0 < (n:ℝ) := by linarith only [hn]
  have hy : 100000 ≤ (Y.card:ℝ) := (H.endpoints hx).2
  have hy₀ : 0 < (Y.card:ℝ) := by linarith only [hy]
  have hyt : 1 < (Y.card:ℝ) := by linarith only [hy]
  have hmu : (Y.card:ℝ)*μ = U.card*(C.card:ℝ) := mul_div_cancel₀ _ hy₀.ne'
  have hp : 0 ≤ μ := by unfold μ; positivity
  have he : 1/(n:ℝ) ≤ 1/100000 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hn])
  have ht : 0 < T := by linarith only [H.threshold]
  have hm : ((a.supportᶜ).card:ℝ)*C.card ≤ 2*n*μ := by
    have h₁ := mul_le_mul_of_nonneg_right (H.pool_lower u v) (Nat.cast_nonneg (α:=ℝ) C.card)
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ Y)) hp
    change ((a.supportᶜ).card:ℝ)*C.card ≤ 2*(U.card:ℝ)*C.card at h₁
    change (Y.card:ℝ)*μ ≤ n*μ at h₂
    linarith only [h₁,hmu,h₂]
  have hk : 5000*(K:ℝ) ≤ μ := by
    apply le_of_mul_le_mul_left _ hn₀
    have hh : 10000*(K:ℝ)*n ≤ T^2 := H.enough
    have h := mul_le_mul H.lower hsize ht.le (Nat.cast_nonneg _)
    linarith only [h,hm,hh]
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast H.positive
  have ht' := pool_sub a u v
  obtain ⟨g,hw,hg',hg''⟩ := hs.select he hy (by linarith only [hk,hk'] : 1000 ≤ μ)
    (hits U C) G hg hb (hs.first ht' hc hy₀ hmu)
      (hs.second (by positivity) hyt ht' hc hmu) hG
  rw [← kept_card] at hg'
  have hle : μ ≤ C.card := by
    apply le_of_mul_le_mul_left _ hy₀
    rw [hmu]
    have hu : U.card ≤ Y.card := by
      rw [show Y = rest x y by rfl,rest_card hx]
      have ha := H.half
      unfold U
      have h₁ := card_le_card (pool_fix a u v)
      have h₂ := H.degree
      omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)
  obtain ⟨D,hd,hcard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hg')
  have h₁ : μ/2 ≤ (D.card:ℝ) := by rw [hcard]; exact Nat.le_ceil _
  have h₂ : (D.card:ℝ) < μ/2 + 1 := by rw [hcard]; exact Nat.ceil_lt_add_one (by positivity)
  refine ⟨g,hw,hg'',D,hd,?_,?_,?_⟩
  · exact Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [h₂,hle,hk,hk'])
  · exact Nat.cast_le (α:=ℝ) |>.mp (by linarith only [h₁,hk,hk'])
  · change ((a.supportᶜ).card:ℝ)*C.card ≤ 4*(n:ℝ)*D.card
    linarith only [hm,mul_le_mul_of_nonneg_left h₁ hn₀.le]

end Frame
end
end HexOrder

end

section

namespace HexOrder
open Real
variable {n k b : ℕ} {C D E F m : ℝ}

set_option maxRecDepth 8192 in
theorem first_energy (hn : 0 < (n:ℝ))
    (hr : rate k ^ 130 * n ≤ m/8)
    (hd : m*m ≤ 4*n*D) (he : E ≤ n) (hf : 0 ≤ F) (hu : F ≤ rate k * E) :
    (F/n)^260*n ≤ D := by
  have hr' := rate_pos k
  have ha : F/n ≤ rate k :=
    (div_le_iff₀ hn).mpr (hu.trans (mul_le_mul_of_nonneg_left he hr'.le))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 260) hn.le).trans ?_
  apply le_of_mul_le_mul_right _ hn
  have hh := pow_le_pow_left₀ (by positivity) hr 2
  rw [mul_pow,← pow_mul] at hh
  change (rate k)^260*(n:ℝ)^2 ≤ (m/8)^2 at hh
  linarith only [hh,hd,sq_nonneg m]

set_option maxRecDepth 8192 in
theorem next_energy (hn : 0 < (n:ℝ)) (hc : 0 ≤ C) (hm : 0 ≤ m)
    (hr : rate k ^ 130 * n ≤ m/8)
    (hd : m*C ≤ 4*n*D) (he : (E/n)^260*n ≤ C) (hf : 0 ≤ F)
    (hu : F ≤ rate k * E) : (F/n)^260*n ≤ D := by
  have hr' := rate_pos k
  have ha : F/n ≤ rate k * (E/n) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu hn.le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 260) hn.le).trans ?_
  rw [mul_pow,mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  have hb : rate k ^ 260 ≤ rate k ^ 130 :=
    pow_le_pow_of_le_one hr'.le ((rate_le _).trans (by norm_num)) (by decide)
  refine (mul_le_mul_of_nonneg_right hb hc).trans ?_
  apply le_of_mul_le_mul_right _ hn
  linarith only [hd,mul_le_mul_of_nonneg_right hr hc,mul_nonneg hm hc]

set_option maxRecDepth 8192 in
theorem finish_energy (hn : 0 < (n:ℝ))
    (he : (E/n)^260*n ≤ C) (ht : C^4 ≤ (n:ℝ)^3) :
    E^1040*n ≤ (n:ℝ)^1040 := by
  have hx := (pow_le_pow_left₀ (by positivity) he 4).trans ht
  rw [mul_pow,← pow_mul] at hx
  have hs : (E/n)^1040*n ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pow_pos hn 3)
    rw [mul_assoc,← pow_succ',one_mul]
    exact hx
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul] at hs
  exact hs

set_option maxRecDepth 8192 in
theorem round_energy (hn : 0 < n) (hl : 210^2080 ≤ n) (hp : 0 ≤ E)
    (he : E^1040*n ≤ (n:ℝ)^1040) :
    ∃ b : ℕ, E ≤ (b:ℝ)/32 ∧ (6*(b+2))^2080*n ≤ n^2080 := by
  let b := ⌈32*E⌉₊
  have h₁ : 32*E ≤ (b:ℝ) := Nat.le_ceil _
  have h₂ : (b:ℝ) < 32*E+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨b,by linarith only [h₁],?_⟩
  have hN : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hL : (210:ℝ)^2080 ≤ n := by exact_mod_cast hl
  have h' : (1:ℝ)^1040*n ≤ (n:ℝ)^1040 := by
    rw [one_pow,one_mul]
    exact le_self_pow₀ (by exact_mod_cast (show 1 ≤ n from hn)) (by decide)
  have ht : (max E 1)^1040*n ≤ (n:ℝ)^1040 := by
    rcases le_total E 1 with h|h
    · rw [max_eq_right h]; exact h'
    · rw [max_eq_left h]; exact he
  have h3 : 6*((b:ℝ)+2) ≤ 210*max E 1 := by
    linarith only [h₂,le_max_left E 1,le_max_right E 1]
  suffices hh : (6*((b:ℝ)+2))^2080*n ≤ (n:ℝ)^2080 by exact_mod_cast hh
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2080) hN.le).trans ?_
  rw [mul_pow]
  have hs := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,← pow_mul,← pow_mul] at hs
  calc
    _ ≤ (n:ℝ) * (max E 1)^2080*n := by gcongr
    _ = (max E 1)^2080*(n:ℝ)^2 := by rw [sq, mul_comm (n:ℝ) ((max E 1)^2080), mul_assoc]
    _ ≤ _ := hs

end HexOrder

end

section

namespace HexOrder
open Hexagon Finset WordBall Seventeen Equiv Real

set_option maxRecDepth 8192 in
def EscapeInput (C : ℝ) (E d n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → ∀ R : ℕ, 1 ≤ R →
      ∀ h ∈ ball S R, n^(E+100) < orderOf h → ¬ Small S (R*n^E) →
        ∃ Q : ℕ, 0 < Q ∧ Q ≤ n^E ∧ Prepared S (h^Q) ⌈C*log n⌉₊ d (R*n^E)

set_option maxRecDepth 8192 in
noncomputable def exponent (C : ℝ) (E d : ℕ) : ℕ :=
  E+100+(4+2*d)*⌈C+1⌉₊

end HexOrder

end

section

namespace HexOrder.Sieve
open Finset Real
noncomputable section
open scoped Classical
variable {x y z : ℝ} {T : Finset ℕ} {r : ℕ}

set_option maxRecDepth 8192 in
theorem top_exists {d : ℕ} (hd : 1 ≤ d) (hx : (d:ℝ) ≤ x) (he : d ∉ free x y z) :
    ∃ a p : ℕ, 1 ≤ a ∧ d = a*p ∧ (d:ℝ) ≤ x ∧ z ≤ p ∧ (p:ℝ) ≤ y ∧
      ∀ q : ℕ, q.Prime → (p:ℝ) < q → (q:ℝ) ≤ y → ¬ q ∣ a := by
  let S := d.primeFactors.filter fun p : ℕ => z ≤ (p:ℝ) ∧ (p:ℝ) ≤ y
  have hs : S.Nonempty := by
    by_contra hn
    apply he
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,Nat.le_floor hx⟩,fun p hp hz hy hpd => ?_⟩
    exact hn ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩,hz,hy⟩⟩
  obtain ⟨p,hp,hm⟩ := exists_max_image S id hs
  obtain ⟨hp,hz,hy⟩ := mem_filter.mp hp
  obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨d/p,p,Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos,(Nat.div_mul_cancel hpd).symm,
    hx,hz,hy,fun q hq hl hu hqa => ?_⟩
  have hqp : q ≤ p := hm q (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hq,hqa.trans (Nat.div_dvd_of_dvd hpd),by omega⟩,hz.trans hl.le,hu⟩)
  exact hl.not_ge (by exact_mod_cast hqp)

set_option maxRecDepth 8192 in
def Cap (T : Finset ℕ) (r : ℕ) (y : ℝ) : Prop :=
  ∀ U ⊆ T, ∀ (a : ℕ) (p : ℕ → ℕ), 1 ≤ a →
    (∀ d ∈ U, d = a * p d ∧ (p d:ℝ) ≤ y) → U.card ≤ r

set_option maxRecDepth 8192 in
theorem sieve_cap (hy : 2 ≤ y) (hz : 2 ≤ z) (hx : y*y ≤ x)
    (ha : ∀ d ∈ T, 1 ≤ d ∧ (d:ℝ) ≤ x)
    (hc : Cap T r y) :
    (T.card:ℝ)*log y ≤ 640*x*log (2*z) + 2560*r*(x/z)*log (4*z) := by
  let S := T \ free x y z
  have ex (d : ℕ) (hd : d ∈ S) := top_exists
    (ha _ (mem_sdiff.mp hd).1).1 (ha _ (mem_sdiff.mp hd).1).2 (mem_sdiff.mp hd).2
  choose! a p hap using ex
  have ht : ∀ d ∈ S, TopFactor x y z a p d := hap
  have hr (b : ℕ) : (S.filter fun d => a d = b).card ≤ r := by
    by_cases hb : 1 ≤ b
    · refine hc _ ((filter_subset _ S).trans sdiff_subset) b p hb ?_
      intro d hd
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      obtain ⟨_,h,_,_,h',_⟩ := ht d hd
      exact ⟨by rw [← he]; exact h,h'⟩
    have he : S.filter (fun d => a d = b) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      exact hb (he ▸ (ht d hd).1)
    rw [he,card_empty]
    omega
  have hf : T.card ≤ (free x y z).card + S.card := by
    have hsub : T ⊆ free x y z ∪ S := by
      intro d hd
      by_cases h : d ∈ free x y z
      · exact mem_union.mpr (Or.inl h)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hd,h⟩))
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hxy := (le_mul_of_one_le_right (by linarith : 0 ≤ y) (by linarith : 1 ≤ y)).trans hx
  refine le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hf : (T.card:ℝ) ≤ (free x y z).card + (S.card:ℝ))
    (log_nonneg (by linarith : 1 ≤ y))) ?_
  rw [add_mul]
  exact add_le_add (free_bound hxy hy hz) (top_bound hy hz hx ht hr)

end
end HexOrder.Sieve

end

section

namespace HexOrder
open Finset Equiv
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {U Y : Finset X}
  {w : Perm X → ℝ} {a : Perm X} {k m n : ℕ}

set_option maxRecDepth 8192 in
def smear (k : ℕ) (a : Perm X) (f : X → ℝ) (g : Perm X) (z : X) : ℝ :=
  (∑ r : Fin (k+1), f (g ((a^r.val) (g⁻¹ z)))) / ((k:ℝ)+1)

omit [Fintype X] [DecidableEq X] in
set_option maxRecDepth 8192 in
lemma smear_square (k : ℕ) (a : Perm X) (f : X → ℝ) (g : Perm X) (z : X) :
    (smear k a f g (g z))^2 * ((k:ℝ)+1)^2 =
      ∑ r : Fin (k+1), ∑ t : Fin (k+1),
        f (g ((a^r.val) z))*f (g ((a^t.val) z)) := by
  rw [← mul_pow]
  unfold smear
  rw [div_mul_cancel₀ _ (by positivity)]
  rw [show g⁻¹ (g z) = z from g.symm_apply_apply z,sq,sum_mul_sum]

omit [Fintype X] in
set_option maxRecDepth 8192 in
lemma smear_energy (k : ℕ) (a : Perm X) (f : X → ℝ) (g : Perm X)
    (hm : ∀ z ∈ U, g z ∈ Y) (hc : U.card = Y.card) :
    energy Y (smear k a f g) * ((k:ℝ)+1)^2 =
      ∑ r : Fin (k+1), ∑ t : Fin (k+1), ∑ z ∈ U,
        f (g ((a^r.val) z))*f (g ((a^t.val) z)) := by
  have h : U.image g = Y := eq_of_subset_of_card_le
    (image_subset_iff.mpr hm) (by rw [card_image_of_injective _ g.injective,hc])
  rw [energy,← h,sum_image g.injective.injOn,sum_mul]
  simp_rw [smear_square]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

set_option maxRecDepth 8192 in
lemma collapse (k : ℕ) (x e E : ℝ) :
    (∑ r : Fin (k+1), ∑ t : Fin (k+1), ((if r = t then 1 else x) + 2*e)*E) =
      ((k:ℝ)+1)*(1+k*x+((k:ℝ)+1)*(2*e))*E := by
  have he (r t : Fin (k+1)) : (if r = t then (1:ℝ) else x) =
      (if r = t then 1-x else 0) + x := by
    split <;> ring
  simp only [he,← sum_mul,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

set_option maxRecDepth 8192 in
theorem Sample.smear_bound (s : Sample U Y (1/(n:ℝ)) w) (hn : 100000000 ≤ n)
    (hN : (Y.card:ℝ) = (n:ℝ)-2) (hcard : U.card = Y.card)
    (ha : ∀ j : ℕ, ∀ z ∈ U, (a^j) z ∈ U)
    (hb : ∀ j : ℕ, 1 ≤ j → ((a^j).supportᶜ).card ≤ j*m)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (h₁ : k^2*m ≤ n) (h₂ : 2*m ≤ n)
    (f : X → ℝ) (hf : ∑ z ∈ Y, f z = 0) :
    avg w (fun g => energy Y (smear k a f g)) ≤ 9/10 * (rate k * energy Y f) := by
  have hn' : (100000000:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 1 < (Y.card:ℝ) := by linarith only [hn',hN]
  have he : 1/(n:ℝ) ≤ 1 := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by linarith only [hn'] : (1:ℝ) ≤ n)).trans (by norm_num)
  have ha' := sum_le_sum (s:=univ) fun (r : Fin (k+1)) _ =>
    sum_le_sum (s:=univ) fun (t : Fin (k+1)) _ => s.corr (by positivity) he hu hcard ha hb f hf r t
  rw [collapse] at ha'
  have hmain : avg w (fun g => energy Y (smear k a f g)) * ((k:ℝ)+1)^2 =
      avg w (fun g => ∑ r : Fin (k+1), ∑ t : Fin (k+1), ∑ z ∈ U,
        f (g ((a^r.val) z))*f (g ((a^t.val) z))) := by
    rw [avg,avg,sum_mul]
    refine sum_congr rfl fun g _ => ?_
    by_cases hw : w g = 0
    · simp [hw]
    rw [mul_assoc,smear_energy k a f g (s.maps g hw) hcard]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((k:ℝ)+1)^2)
  rw [hmain]
  simp_rw [avg_sum w (univ : Finset (Fin (k+1)))]
  refine ha'.trans ?_
  have h := rate_bound hn hN hk hm h₁ h₂
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k:ℝ)+1)
  exact (mul_le_mul_of_nonneg_right h' (energy_nn Y f)).trans_eq (by ring)

end
end HexOrder

end

section

namespace HexOrder
open Finset Equiv WordBall
variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
    {W K k : ℕ} {x y : X} {T : ℝ} {C : Finset X} {a : Perm X}

set_option maxRecDepth 8192 in
def ShortTurns (S : Finset (Perm X)) (W : ℕ) (a : Perm X) : Prop :=
  ∀ g ∈ ball S ((Fintype.card X)^40), g*a*g⁻¹ ∈ ball S W

set_option maxRecDepth 8192 in
theorem Frame.step (H : Frame a K k T) (s : Hexagon.Ready S) (ha : ShortTurns S W a)
    (hx : x ≠ y) (hc : C ⊆ rest x y) (ht : T ≤ (C.card:ℝ))
    (f : X → ℝ) (hf : ∑ z ∈ rest x y, f z = 0) :
    ∃ (g : Perm X) (D : Finset X), D ⊆ C ∧ D.card < C.card ∧ K ≤ D.card ∧
      ((a.supportᶜ).card:ℝ)*C.card ≤ 4*Fintype.card X*D.card ∧
      g*a*g⁻¹ ∈ ball S W ∧ (∀ z ∈ insert x (insert y D), (g*a*g⁻¹) z = z) ∧
      energy (rest x y) (smear k a f g) ≤ rate k * energy (rest x y) f := by
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp H.fixed_pos
  have hu' := Perm.notMem_support.mp (mem_compl.mp hu)
  have hv' := Perm.notMem_support.mp (mem_compl.mp hv)
  obtain ⟨w,hs,hw⟩ := sample s huv hx
  have hcard : (rest u v).card = (rest x y).card := by rw [rest_card huv,rest_card hx]
  have h := hs.smear_bound H.degree (H.endpoints hx).1 hcard
    (fun j z hz => pow_rest hu' hv' j hz) H.multiples H.index
    ((by decide : 1 ≤ 2).trans H.fixed_pos) H.window H.half f hf
  obtain ⟨g,hg,hg',D,hd,h₁,h₂,h₃⟩ := H.choose hx w hs hc ht
    (fun g => energy (rest x y) (smear k a f g)) _ (fun _ => energy_nn _ _)
      (mul_nonneg (rate_pos k).le (energy_nn _ _)) h
  obtain ⟨hm,hx',hy'⟩ := hw g hg
  have hfix (z : X) (hz : a z = z) : (g*a*g⁻¹) (g z) = g z := by
    rw [Perm.mul_apply,Perm.mul_apply,show g⁻¹ (g z) = z from g.symm_apply_apply z,hz]
  refine ⟨g,D,?_,h₁,h₂,h₃,ha g hm,?_,hg'⟩
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (hd hz)
    exact (mem_filter.mp ht).2
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · rw [← hx']
      exact hfix _ hu'
    rcases mem_insert.mp hz with rfl | hz
    · rw [← hy']
      exact hfix _ hv'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (hd hz)
    exact hfix _ (Perm.notMem_support.mp (mem_compl.mp (pool_fix a u v (mem_filter.mp ht).1)))

end HexOrder

end

section

namespace HexOrder
open Finset Equiv WordBall Seventeen Sixteen LowDegree
variable {X : Type*} [Fintype X] [DecidableEq X]
    {A D : Finset (Perm X)} {C Z : Finset X} {W R : ℕ} {g : Perm X}

set_option maxRecDepth 8192 in
theorem replace_letters (hD : ∀ a ∈ D, a ∈ ball A W ∧ ∀ z ∈ C, a z = z)
    (hg : g ∈ ball D R) :
    g ∈ ball A (W*R) ∧ ∀ z ∈ C, g z = z := by
  obtain ⟨l,hl,hw,rfl⟩ := mem_ball.mp hg
  have aux (w : List (Perm X)) (ha : ∀ f ∈ w, f ∈ D) :
      w.prod ∈ ball A (W*w.length) ∧ ∀ z ∈ C, w.prod z = z := by
    induction w with
    | nil => exact ⟨one_mem _ _,fun _ _ => rfl⟩
    | cons f w ih =>
      obtain ⟨hf,he⟩ := hD f (ha _ List.mem_cons_self)
      obtain ⟨hw,hfix⟩ := ih (fun a h => ha a (List.mem_cons_of_mem f h))
      rw [List.prod_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
      refine ⟨mul_mem hf hw,fun z hz => ?_⟩
      rw [Perm.mul_apply,hfix z hz,he z hz]
  obtain ⟨hb,hc⟩ := aux l hl
  exact ⟨ball_mono (Nat.mul_le_mul_left _ hw) hb,hc⟩

set_option maxRecDepth 8192 in
theorem triple (hs : ∀ a ∈ D, a⁻¹ ∈ D)
    (hD : ∀ a ∈ D, a ∈ ball A W ∧ ∀ z ∈ C, a z = z)
    (hn : 1 ≤ Fintype.card X) (hz : Z.card ≤ 3)
    (hg : g ∈ Subgroup.closure (D : Set (Perm X))) :
    ∃ b ∈ ball A (W*(Fintype.card X)^3), (∀ z ∈ C, b z = z) ∧
      ∀ z ∈ Z, b z = g z := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe Z)).symm
  let x : Tuple X Z.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨b,hb,he⟩ := short_path hs x g hg
  have hN := Fintype.card_le_of_injective (fun u : Tuple X Z.card => (u : Fin Z.card → X))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  rw [Fintype.card_fun,Fintype.card_fin] at hN
  obtain ⟨hb',hf⟩ := replace_letters hD
    (ball_mono (hN.trans (Nat.pow_le_pow_right hn hz)) hb)
  refine ⟨b,hb',hf,fun z hz => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
  have hu : b (e i).val = g (e i).val := DFunLike.congr_fun he i
  rwa [hi] at hu

end HexOrder

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace HexOrder
open Finset Equiv WordBall
noncomputable section

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    {A D : Finset (Perm X)} {C Z V : Finset X} {W m b d K : ℕ}
    {a : Perm X} {x : X} {w : I → ℝ} {g : I → Perm X} {p : ℝ}

set_option maxRecDepth 8192 in
def load (w : I → ℝ) (g : I → Perm X) (V : Finset X) (z : X) : ℝ :=
  ∑ i, if g i z ∈ V then w i else 0

omit [Fintype X] in
set_option maxRecDepth 8192 in
theorem three_avoid (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hz : Z.card ≤ 3) (hl : ∀ z ∈ Z, load w g V z ≤ 1/5) :
    ∃ i, ∀ z ∈ Z, g i z ∉ V := by
  by_contra! h
  have lower (i : I) : w i ≤ ∑ z ∈ Z, if g i z ∈ V then w i else 0 := by
    obtain ⟨z,hz,hg⟩ := h i
    have he := single_le_sum (s := Z) (f := fun y => if g i y ∈ V then w i else (0:ℝ))
      (fun y _ => by split <;> first | exact hw i | exact le_rfl) hz
    simpa [hg] using he
  have hu : (1:ℝ) ≤ Z.card * (1/5:ℝ) := by
    calc
      _ = ∑ i, w i := ht.symm
      _ ≤ ∑ i, ∑ z ∈ Z, if g i z ∈ V then w i else 0 := sum_le_sum fun i _ => lower i
      _ = ∑ z ∈ Z, load w g V z := sum_comm
      _ ≤ ∑ _z ∈ Z, (1/5:ℝ) := sum_le_sum hl
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  linarith only [hu, show (Z.card:ℝ) ≤ 3 by exact_mod_cast hz]

set_option maxRecDepth 8192 in
def excess (w : I → ℝ) (g : I → Perm X) (V Y : Finset X) : Finset X :=
  Y.filter fun z => 1/5 < load w g V z

omit [Fintype X] in
set_option maxRecDepth 8192 in
theorem excess_bound {Y : Finset X} (hp : p ≤ 1/50)
    (hv : (∑ z ∈ Y, (load w g V z - p)^2) ≤ (b:ℝ)/32) :
    (excess w g V Y).card ≤ b := by
  have hd : (excess w g V Y).card * (1/32:ℝ) ≤ (b:ℝ)/32 := by
    calc
      _ = ∑ _z ∈ excess w g V Y, (1/32:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ z ∈ excess w g V Y, (load w g V z - p)^2 := by
        refine sum_le_sum fun z hz => ?_
        have hl := (mem_filter.mp hz).2
        have h : 9/50 ≤ load w g V z - p := by linarith only [hp,hl]
        linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/50) h 2]
      _ ≤ ∑ z ∈ Y, (load w g V z - p)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ _ := hv
  exact_mod_cast (show ((excess w g V Y).card:ℝ) ≤ b by linarith only [hd])

set_option maxRecDepth 8192 in
theorem variance_escape {y : X} (hy : (a^m) x = y)
    (hn : 1 ≤ Fintype.card X)
    (hx : x ∉ C) (hy' : y ∉ C)
    (hs : ∀ u ∈ D, u⁻¹ ∈ D)
    (hD : ∀ u ∈ D, u ∈ ball A W ∧ ∀ z ∈ insert x (insert y C), u z = z)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hg : ∀ i, g i ∈ Subgroup.closure (D : Set (Perm X)))
    (hp : p ≤ 1/50)
    (hv : (∑ z ∈ ({x,y} : Finset X)ᶜ, (load w g (a^m).support z - p)^2) ≤ (b:ℝ)/32) :
    ∃ B : Finset X, B.card ≤ b+2 ∧ Disjoint C B ∧ x ∈ B ∧ y ∈ B ∧
      Escapes A a m x C B (W*(Fintype.card X)^3) := by
  let E := excess w g (a^m).support ({x,y} : Finset X)ᶜ
  let B := insert x (insert y (E \ C))
  have he : E.card ≤ b := excess_bound hp hv
  have hb : B.card ≤ b+2 := by
    have h₁ := card_insert_le x (insert y (E \ C))
    have h₂ := card_insert_le y (E \ C)
    have h₃ : (E \ C).card ≤ E.card := card_le_card sdiff_subset
    unfold B
    omega
  have hd : Disjoint C B := by
    refine disjoint_left.mpr fun z hz h => ?_
    simp only [B,mem_insert,mem_sdiff] at h
    rcases h with h|h|h
    · exact hx (h ▸ hz)
    · exact hy' (h ▸ hz)
    · exact h.2 hz
  refine ⟨B,hb,hd,by simp [B],by simp [B],?_⟩
  intro T hT hTB hTC
  have hl (z : X) (hz : z ∈ T) : load w g (a^m).support z ≤ 1/5 := by
    have h := disjoint_left.mp hTB hz
    by_contra! hu
    refine h (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨?_,disjoint_left.mp hTC hz⟩)))
    refine mem_filter.mpr ⟨?_,hu⟩
    have hnx : z ≠ x := fun e => h (e ▸ mem_insert_self _ _)
    have hny : z ≠ y := fun e => h (e ▸ mem_insert_of_mem (mem_insert_self _ _))
    simp [hnx,hny]
  obtain ⟨i,hi⟩ := three_avoid hw ht hT hl
  obtain ⟨v,hh,hf,hr⟩ := triple hs hD hn hT (hg i)
  refine ⟨v,hh,hf _ (mem_insert_self _ _),?_,?_,?_⟩
  · rw [hy]
    exact hf _ (mem_insert_of_mem (mem_insert_self _ _))
  · exact fun z hz => hf _ (mem_insert_of_mem (mem_insert_of_mem hz))
  · exact fun z hz => (hr z hz).symm ▸ hi z hz

end
end HexOrder

end

section

namespace Hexagon
open WordBall Walk Real Equiv Five Module RotationWord Diameter
open scoped RealInnerProductSpace

set_option maxRecDepth 8192 in
def QuadraticExit : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset (Perm V)} {D s t T : ℕ} {h : ℝ}
    (M : Walk.Model S E T) (U : Submodule ℝ E),
    let n := Fintype.card V
    Schedule n D T s t h → (∀ x ∈ S, x⁻¹ ∈ S) →
    1 ≤ finrank ℝ U → (finrank ℝ U:ℝ) ≤ 2/h →
    (∑ q : Fin s → S, trials M.w q * defectNorm U (M.ρ (Walk.value s q))^2) ≤ 1/(D:ℝ)^1999 →
    (finrank ℝ U:ℝ)*h/2 - 3*√(s:ℝ)*M.eps ≤
      ∑ q : Fin s → S, trials M.w q * ‖U.starProjection (M.block s q)‖^2 →
    (∀ x : E, (∑ q : Fin s → S, trials M.w q * ⟪x,M.block s q⟫^2) ≤
      (6*(2*log n*h^2) + 3*√(s:ℝ)*M.eps)*‖x‖^2) →
    ∃ g ∈ ball S T, n^2 < orderOf g

end Hexagon

end

section

namespace HexRotation
open RotationWord
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {n D : ℕ}

set_option maxRecDepth 8192 in
lemma commute_power_left (X Y : Rot E) (i : ℕ) :
    gap (X^i * Y) (Y * X^i) ≤ i * gap (X*Y) (Y*X) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    have h := gap_triangle (X^i * X * Y) (X^i * Y * X) (Y * (X^i * X))
    have h₁ : gap (X^i * X * Y) (X^i * Y * X) = gap (X*Y) (Y*X) := by
      rw [mul_assoc,mul_assoc,gap_left]
    have h₂ : gap (X^i * Y * X) (Y * (X^i * X)) = gap (X^i * Y) (Y * X^i) := by
      rw [← mul_assoc Y,gap_right]
    rw [h₁,h₂] at h
    exact h.trans (by linarith only [ih])

set_option maxRecDepth 8192 in
lemma commute_powers (X Y : Rot E) (i j : ℕ) :
    gap (X^i * Y^j) (Y^j * X^i) ≤ (i:ℝ)*j*gap (X*Y) (Y*X) := by
  have h := commute_power_left Y X j
  rw [gap_symm,gap_symm (Y*X)] at h
  rw [mul_assoc]
  exact (commute_power_left X (Y^j) i).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg i))

set_option maxRecDepth 8192 in
lemma commute_range (hn : 2 ≤ n) (hD : n ≤ D) :
    8*D^5 ≤ D^10 ∧ (n:ℝ)^4*(2/(D:ℝ)^200) < cutoff n := by
  have hd : 2 ≤ D := hn.trans hD
  have h8 := (by decide : 8 ≤ 2^5).trans (Nat.pow_le_pow_left hd 5)
  refine ⟨(Nat.mul_le_mul_right (D^5) h8).trans_eq (by ring),?_⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (n:ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0:ℝ) < n := by linarith only [hn']
  have hp' := hp.trans_le hd'
  rw [cutoff,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ = (n:ℝ)^6*2 := by ring
    _ < (n:ℝ)^6*n^2 := mul_lt_mul_of_pos_left
      (by nlinarith only [hn']) (by positivity)
    _ = (n:ℝ)^8 := by ring
    _ ≤ (D:ℝ)^8 := pow_le_pow_left₀ hp.le hd' _
    _ ≤ _ := pow_le_pow_right₀ (by linarith only [hp',hd',hn']) (by decide)

set_option maxRecDepth 8192 in
theorem affine_powers (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D^10) n (error D))
    (u v : List J) (hu : u.length ≤ 2*D^3) (hv : v.length ≤ 2*D^3)
    (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    {i j : ℕ} (hi : i ≤ n^2) (hj : j ≤ n^2) :
    gap (A.rot (repeatWord u i ++ repeatWord v j))
      (A.rot (repeatWord v j ++ repeatWord u i)) ≤ 2*error D ∧
    ‖A.shift (repeatWord u i ++ repeatWord v j) -
      A.shift (repeatWord v j ++ repeatWord u i)‖ ≤ 4*error D := by
  obtain ⟨hl,hb⟩ := commute_range hn hD
  have hlen {w : List J} (hw : w.length ≤ 2*D^3) {k : ℕ} (hk : k ≤ n^2) :
      (repeatWord w k).length ≤ 2*D^5 := by
    rw [repeat_length]
    exact (Nat.mul_le_mul hw (hk.trans (Nat.pow_le_pow_left hD _))).trans_eq (by ring)
  have ha := hlen hu hi
  have hc := hlen hv hj
  apply A.close_estimates hP (by rw [List.length_append]; omega)
    (by rw [List.length_append,List.length_append]; omega)
  rw [Action.close,A.rot_append,A.rot_append,
    show A.rot (repeatWord u i) = A.rot u ^ i from repeat_eval A.letter u i,
    show A.rot (repeatWord v j) = A.rot v ^ j from repeat_eval A.letter v j]
  have h := A.approximate_commute hn hD hP u v hu hv hx hy
  rw [comm_gap] at h
  have hmul : (i:ℝ)*j ≤ (n:ℝ)^4 := by
    have h₁ : (i:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hi
    have h₂ : (j:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hj
    exact (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  exact (commute_powers _ _ i j).trans_lt
    ((mul_le_mul hmul h (gap_nonneg _ _) (by positivity)).trans_lt hb)

end HexRotation

end

section

namespace HexRotation
open Module Finset RotationWord
variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d k : ℕ}

set_option maxRecDepth 8192 in
theorem operator_dimension :
    finrank ℝ (E →L[ℝ] E) = (finrank ℝ E)^2 := by
  let e : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E) := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq,Module.finrank_linearMap,sq]

set_option maxRecDepth 8192 in
theorem rotation_centers (W : I → Rot E) (hd : finrank ℝ E ≤ d) :
    ∃ C : Finset I, C.card ≤ 41^(d^2) ∧ ∀ i, ∃ j : ↥C, gap (W i) (W j.val) < 1/20 := by
  classical
  let sep (C : Finset I) := ∀ i ∈ C, ∀ j ∈ C, i ≠ j → 1/20 ≤ gap (W i) (W j)
  have bound (C : Finset I) (hc : sep C) : C.card ≤ 41^(d^2) := by
    have hb (i : I) (_ : i ∈ C) : ‖op (W i)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖W i x‖ ≤ 1 * ‖x‖
      rw [LinearIsometryEquiv.norm_map,one_mul]
    have hs := Rotation.pack_centers C (fun i => op (W i)) hb hc
    rw [operator_dimension] at hs
    exact hs.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hd _))
  let P (n : ℕ) := ∃ C : Finset I, C.card = n ∧ sep C
  have h0 : P 0 := ⟨∅,card_empty,by simp [sep]⟩
  obtain ⟨C,hc,hs⟩ := Nat.findGreatest_spec (Nat.zero_le (41^(d^2))) h0
  refine ⟨C,bound C hs,?_⟩
  intro i
  by_contra! h
  have he (j : I) (hj : j ∈ C) : 1/20 ≤ gap (W i) (W j) := h ⟨j,hj⟩
  have hi : i ∉ C := by
    intro hi
    have hh := he i hi
    norm_num at hh
  have hn : sep (insert i C) := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl|hxc
    · exact he y ((mem_insert.mp hy).resolve_left (Ne.symm hxy))
    rcases mem_insert.mp hy with rfl|hyc
    · rw [gap_symm]
      exact he x hxc
    · exact hs x hxc y hyc hxy
  have hle := Nat.le_findGreatest (bound _ hn) (show P (insert i C).card from ⟨_,rfl,hn⟩)
  rw [card_insert_of_notMem hi,← hc] at hle
  exact Nat.not_succ_le_self _ hle

set_option maxRecDepth 8192 in
theorem rotation_codes (W : I → Rot E) (hd : finrank ℝ E ≤ d) (hk : 41^(d^2) ≤ k) :
    ∃ c : I → Fin k, ∀ i j, c i = c j → gap (W i) (W j) < 1/10 := by
  obtain ⟨C,hc,h⟩ := rotation_centers W hd
  choose p hp using h
  obtain ⟨f⟩ : Nonempty (↥C ↪ Fin k) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,Fintype.card_fin]
    exact hc.trans hk
  refine ⟨fun i => f (p i),?_⟩
  intro i j he
  have hi := hp i
  rw [f.injective he] at hi
  have hj := hp j
  rw [gap_symm] at hj
  exact (gap_triangle _ (W (p j).val) _).trans_lt (by linarith only [hi,hj])

end HexRotation

end

section

namespace HexRotation
open Finset Module RotationWord
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {ε : ℝ}

set_option maxRecDepth 8192 in
def avg (m : ℕ) (f : ℕ → E) : E := (m:ℝ)⁻¹ • ∑ i ∈ range m, f i

set_option maxRecDepth 8192 in
lemma avg_constant (hm : 1 ≤ m) (x : E) : avg m (fun _ => x) = x := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [avg,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hp.ne']

set_option maxRecDepth 8192 in
lemma avg_sub (m : ℕ) (f g : ℕ → E) :
    avg m f - avg m g = avg m (fun i => f i - g i) := by
  rw [avg,avg,avg,← smul_sub,sum_sub_distrib]

set_option maxRecDepth 8192 in
lemma avg_add (m : ℕ) (f g : ℕ → E) :
    avg m f + avg m g = avg m (fun i => f i + g i) := by
  rw [avg,avg,avg,← smul_add,sum_add_distrib]

set_option maxRecDepth 8192 in
lemma avg_const_add (hm : 1 ≤ m) (x : E) (f : ℕ → E) :
    x + avg m f = avg m (fun i => x + f i) := by
  exact (congrArg (fun y => y + avg m f) (avg_constant hm x).symm).trans (avg_add _ _ _)

set_option maxRecDepth 8192 in
lemma avg_map (A : E →ₗ[ℝ] F) (m : ℕ) (f : ℕ → E) :
    A (avg m f) = avg m (fun i => A (f i)) := by
  rw [avg,map_smul,map_sum,avg]

set_option maxRecDepth 8192 in
lemma avg_swap (m n : ℕ) (f : ℕ → ℕ → E) :
    avg m (fun i => avg n (f i)) = avg n (fun j => avg m (fun i => f i j)) := by
  simp only [avg,← smul_sum]
  rw [smul_comm,sum_comm]

set_option maxRecDepth 8192 in
lemma norm_avg_le (hm : 1 ≤ m) (f : ℕ → E) (h : ∀ i < m, ‖f i‖ ≤ ε) :
    ‖avg m f‖ ≤ ε := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  exact (norm_sum_le _ _).trans ((sum_le_sum (s := range m)
    (fun i hi => h i (mem_range.mp hi))).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul]))

set_option maxRecDepth 8192 in
lemma norm_orbit_le (U : Rot E) (m : ℕ) (x : E) : ‖orbitSum U m x‖ ≤ m*‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [LinearIsometryEquiv.norm_map,sum_const,card_range,nsmul_eq_mul,le_refl]

set_option maxRecDepth 8192 in
def cycle (U : Rot E) (m : ℕ) : End ℝ E where
  toFun x := avg m (fun i => (U^i) x)
  map_add' x y := by simp only [map_add,avg_add]
  map_smul' r x := by
    simp only [RingHom.id_apply,map_smul,avg,← smul_sum]
    rw [smul_comm]

set_option maxRecDepth 8192 in
lemma cycle_apply (U : Rot E) (m : ℕ) (x : E) :
    cycle U m x = avg m (fun i => (U^i) x) := rfl

set_option maxRecDepth 8192 in
lemma cycle_shrinks (U : Rot E) (hm : 1 ≤ m) (x : E) :
    ‖cycle U m x‖ ≤ ‖x‖ := by
  rw [cycle_apply]
  exact norm_avg_le hm _ fun _ _ => (LinearIsometryEquiv.norm_map _ _).le

set_option maxRecDepth 8192 in
lemma cycle_move (U : Rot E) (m : ℕ) (x : E) :
    U (cycle U m x) - cycle U m x = (m:ℝ)⁻¹ • ((U^m) x - x) := by
  have h (i : ℕ) : U ((U^i) x) = (U^i) (U x) := by
    rw [← rot_mul,← rot_mul,← pow_succ',← pow_succ]
  rw [cycle_apply,avg,map_smul,map_sum,← smul_sub,← telescope]
  simp only [h,orbitSum,map_sub,sum_sub_distrib]

set_option maxRecDepth 8192 in
lemma cycle_invariant (U : Rot E) (hm : 1 ≤ m) (h : gap (U^m) 1 ≤ ε)
    (x : E) {i : ℕ} (hi : i ≤ m) :
    ‖(U^i) (cycle U m x) - cycle U m x‖ ≤ ε*‖x‖ := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [← telescope]
  refine (norm_orbit_le _ _ _).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hi) (norm_nonneg _)).trans ?_)
  rw [cycle_move,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    mul_inv_cancel_left₀ hp.ne']
  exact (apply_gap _ 1 x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

end
end HexRotation

end

section

namespace HexRotation
open Module
open scoped RealInnerProductSpace
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B T : End ℝ E} {ε δ η : ℝ}

set_option maxRecDepth 8192 in
def Shrinks (A : End ℝ E) : Prop := ∀ x, ‖A x‖ ≤ ‖x‖

set_option maxRecDepth 8192 in
def Stable (A : End ℝ E) (ε : ℝ) : Prop :=
  ∀ x y, |⟪A x,A y⟫ - ⟪x,A y⟫| ≤ ε*‖x‖*‖y‖

set_option maxRecDepth 8192 in
def Swaps (A B : End ℝ E) (δ : ℝ) : Prop :=
  ∀ x, ‖A (B x) - B (A x)‖ ≤ δ*‖x‖

set_option maxRecDepth 8192 in
lemma Stable.gram [FiniteDimensional ℝ E] (h : Stable A ε) (he : 0 ≤ ε) (x : E) :
    ‖A.adjoint (A x) - A x‖ ≤ ε*‖x‖ := by
  let y := A.adjoint (A x) - A x
  have hh := h y x
  rw [← A.adjoint_inner_right,← inner_sub_right] at hh
  change |⟪y,y⟫| ≤ ε*‖y‖*‖x‖ at hh
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq,mul_right_comm] at hh
  change ‖y‖ ≤ _
  by_cases hy : 0 < ‖y‖
  · exact le_of_mul_le_mul_right hh hy
  exact (not_lt.mp hy).trans (mul_nonneg he (norm_nonneg x))

set_option maxRecDepth 8192 in
lemma Shrinks.mul (ha : Shrinks A) (hb : Shrinks B) : Shrinks (A*B) :=
  fun x => (ha _).trans (hb x)

set_option maxRecDepth 8192 in
lemma Swaps.mul (ha : Shrinks A) (hb : Shrinks B)
    (hu : Swaps T A ε) (hv : Swaps T B δ) (he : 0 ≤ ε) :
    Swaps T (A*B) (ε+δ) := by
  intro x
  rw [End.mul_apply,End.mul_apply,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A (T (B x))) _).trans (add_le_add ?_ ?_)
  · exact (hu _).trans (mul_le_mul_of_nonneg_left (hb _) he)
  rw [← map_sub]
  exact (ha _).trans (hv _)

set_option maxRecDepth 8192 in
lemma Stable.mul (ha : Shrinks A) (hb : Shrinks B)
    (hu : Stable A ε) (hv : Stable B η) (hc : Swaps A B δ)
    (he : 0 ≤ ε) (hh : 0 ≤ η) :
    Stable (A*B) (ε + η + 2*δ) := by
  intro x y
  have h₁ := (hu (B x) (B y)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hb x) he) (hb y) (norm_nonneg _) (by positivity))
  have h₂ := (hv x (A y)).trans (mul_le_mul_of_nonneg_left (ha y) (by positivity))
  have h₃ := (abs_real_inner_le_norm (B x-x) (A (B y)-B (A y))).trans
    (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hb x) le_rfl)) (hc y)
      (norm_nonneg _) (by positivity))
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at h₃
  rw [End.mul_apply,End.mul_apply]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).1],
    by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2,(abs_le.mp h₃).2]⟩

set_option maxRecDepth 8192 in
noncomputable def chain (F : I → End ℝ E) (L : List I) := (L.map F).prod

variable {F : I → End ℝ E}

set_option maxRecDepth 8192 in
lemma chain_shrinks (h : ∀ i, Shrinks (F i)) (L : List I) : Shrinks (chain F L) := by
  induction L with
  | nil => exact fun _ => le_rfl
  | cons i L ih =>
    rw [chain,List.map_cons,List.prod_cons]
    exact (h i).mul ih

set_option maxRecDepth 8192 in
lemma chain_swaps (h : ∀ i, Shrinks (F i)) (hc : ∀ i, Swaps T (F i) δ)
    (hd : 0 ≤ δ) (L : List I) : Swaps T (chain F L) (L.length*δ) := by
  induction L with
  | nil => intro x; simp [chain]
  | cons i L ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,chain,List.map_cons,List.prod_cons]
    exact (hc i).mul (h i) (chain_shrinks h L) ih hd

set_option maxRecDepth 8192 in
theorem chain_stable (h : ∀ i, Shrinks (F i)) (hs : ∀ i, Stable (F i) ε)
    (hc : ∀ i j, Swaps (F i) (F j) δ) (he : 0 ≤ ε) (hd : 0 ≤ δ) (L : List I) :
    Stable (chain F L) (L.length*ε + (L.length:ℝ)^2*δ) := by
  induction L with
  | nil => intro x y; simp [chain]
  | cons i L ih =>
    have hx := (hs i).mul (h i) (chain_shrinks h L) ih (chain_swaps h (hc i) hd L) he
      (by positivity)
    intro x y
    rw [List.length_cons,Nat.cast_succ,chain,List.map_cons,List.prod_cons]
    refine (hx x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
    linarith only [hd]

end HexRotation

end

end BabaiDiameter
