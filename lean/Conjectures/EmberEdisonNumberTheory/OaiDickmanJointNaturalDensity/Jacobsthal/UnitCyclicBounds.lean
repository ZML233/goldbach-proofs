import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.Jacobsthal.ComplexComponentBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.Jacobsthal.CharacterChord
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.Jacobsthal.MobiusCoprimeExpansion

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Jacobsthal/Estimates/RichLinearFactor.lean
Apache License 2.0.
-/

namespace OAI

namespace Erdos970

section

open UniqueFactorizationMonoid
namespace ErdosComplexCurveFactors
open ErdosCriticalGeometry

noncomputable abbrev complexPolynomialNormalization : NormalizationMonoid (MV ℂ) :=
  (UniqueFactorizationMonoid.strongNormalizationMonoid (α := MV ℂ)).toNormalizationMonoid

noncomputable local instance : NormalizationMonoid (MV ℂ) := complexPolynomialNormalization

theorem associated_constant {F G : MV ℂ} (h : Associated F G) :
    ∃ a : ℂ, a ≠ 0 ∧ G = MvPolynomial.C a * F := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,ha,hua⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨a,ha.ne_zero,by rw [← hu,hua,mul_comm]⟩

theorem associated_totalDegree {F G : MV ℂ} (h : Associated F G) : F.totalDegree = G.totalDegree := by
  obtain ⟨a,ha,rfl⟩ := associated_constant h
  exact (scalar_totalDegree a ha F).symm

theorem associated_squarePoints {F G : MV ℂ} (h : Associated F G) (S : ℝ) :
    complexSquarePoints F S = complexSquarePoints G S := by
  obtain ⟨a,ha,rfl⟩ := associated_constant h
  exact (complexSquare_scalar a ha F S).symm

theorem irreducible_totalDegree_pos {F : MV ℂ} (hF : Irreducible F) : 0 < F.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro hd
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : F.coeff 0 ≠ 0 := by
    intro hc
    apply hF.ne_zero
    rw [he,hc,map_zero]
  apply hF.not_isUnit
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

theorem totalDegree_multiset_prod (s : Multiset (MV ℂ)) (hs : ∀ F ∈ s, F ≠ 0) :
    s.prod.totalDegree = (s.map MvPolynomial.totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons F s ih =>
      have hF := hs F (Multiset.mem_cons_self _ _)
      have hrest : ∀ G ∈ s, G ≠ 0 := fun G hG => hs G (Multiset.mem_cons_of_mem hG)
      have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hrest 0 h rfl)
      rw [Multiset.prod_cons,MvPolynomial.totalDegree_mul_of_isDomain hF hprod,
        Multiset.map_cons,Multiset.sum_cons,ih hrest]

theorem multiset_card_le_degree_sum (s : Multiset (MV ℂ)) (hs : ∀ F ∈ s, Irreducible F) :
    s.card ≤ (s.map MvPolynomial.totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons F s ih =>
      have hF := irreducible_totalDegree_pos (hs F (Multiset.mem_cons_self _ _))
      have hrest := ih (fun G hG => hs G (Multiset.mem_cons_of_mem hG))
      simp only [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons]
      omega

theorem normalizedFactors_card_le_degree (P : MV ℂ) (hP : P ≠ 0) :
    (normalizedFactors P).card ≤ P.totalDegree := by
  have hirr := irreducible_of_normalized_factor (a := P)
  have hsum := totalDegree_multiset_prod (normalizedFactors P) (fun F hF => (hirr F hF).ne_zero)
  have hassoc := associated_totalDegree (prod_normalizedFactors hP)
  rw [hsum] at hassoc
  exact (multiset_card_le_degree_sum (normalizedFactors P) hirr).trans hassoc.le

noncomputable def nonlinearFactors (P : MV ℂ) : Finset (MV ℂ) := by
  classical
  exact (normalizedFactors P).toFinset.filter (fun F => 1 < F.totalDegree)

theorem mem_nonlinearFactors (P F : MV ℂ) :
    F ∈ nonlinearFactors P ↔ F ∈ normalizedFactors P ∧ 1 < F.totalDegree := by
  classical
  simp only [nonlinearFactors,Finset.mem_filter,Multiset.mem_toFinset]

theorem nonlinearFactors_card_le_degree (P : MV ℂ) (hP : P ≠ 0) :
    (nonlinearFactors P).card ≤ P.totalDegree := by
  classical
  exact (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans (normalizedFactors_card_le_degree P hP))

theorem nonlinearFactor_degree_le {P F : MV ℂ} (hP : P ≠ 0) (hF : F ∈ nonlinearFactors P) :
    F.totalDegree ≤ P.totalDegree :=
  MvPolynomial.totalDegree_le_of_dvd_of_isDomain
    (dvd_of_mem_normalizedFactors ((mem_nonlinearFactors P F).mp hF).1) hP

end ErdosComplexCurveFactors

end

section

open Set UniqueFactorizationMonoid
namespace ErdosComplexCurveFactors
open ErdosCriticalGeometry ErdosConvexGraph
noncomputable local instance : NormalizationMonoid (MV ℂ) := complexPolynomialNormalization
open scoped Classical

def OnNonlinearComponent (P : MV ℂ) (p : ℤ × ℤ) : Prop :=
  ∃ F : MV ℂ, Irreducible F ∧ F ∣ P ∧ 1 < F.totalDegree ∧
    MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] F = 0

noncomputable def nonlinearSquarePoints (P : MV ℂ) (S : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (0 : ℤ) ⌊S⌋).product (Finset.Icc (0 : ℤ) ⌊S⌋)).filter (OnNonlinearComponent P)

theorem mem_nonlinearSquarePoints (P : MV ℂ) (S : ℝ) (p : ℤ × ℤ) :
    p ∈ nonlinearSquarePoints P S ↔ InSquare S p ∧ OnNonlinearComponent P p := by
  simp only [nonlinearSquarePoints,InSquare,Finset.mem_filter,Finset.product_eq_sprod,
    Finset.mem_product,Finset.mem_Icc,Int.le_floor,Int.cast_nonneg_iff]

theorem nonlinearSquare_eq_union (P : MV ℂ) (hP : P ≠ 0) (S : ℝ) :
    nonlinearSquarePoints P S = (nonlinearFactors P).biUnion (fun F => complexSquarePoints F S) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hs,F,hF,hdiv,hdeg,hzero⟩ := (mem_nonlinearSquarePoints P S p).mp hp
    obtain ⟨G,hG,hFG⟩ := exists_mem_normalizedFactors_of_dvd hP hF hdiv
    have hGdeg : 1 < G.totalDegree := by rwa [← associated_totalDegree hFG]
    have hpG : p ∈ complexSquarePoints G S := by
      rw [← associated_squarePoints hFG S]
      exact (mem_complexSquarePoints F S p).mpr ⟨hs,hzero⟩
    exact Finset.mem_biUnion.mpr ⟨G,(mem_nonlinearFactors P G).mpr ⟨hG,hGdeg⟩,hpG⟩
  · intro hp
    obtain ⟨F,hF,hpF⟩ := Finset.mem_biUnion.mp hp
    have hnorm := (mem_nonlinearFactors P F).mp hF
    have hpoint := (mem_complexSquarePoints F S p).mp hpF
    exact (mem_nonlinearSquarePoints P S p).mpr
      ⟨hpoint.1,F,irreducible_of_normalized_factor F hnorm.1,
        dvd_of_mem_normalizedFactors hnorm.1,hnorm.2,hpoint.2⟩

end ErdosComplexCurveFactors

end

section

open Set UniqueFactorizationMonoid
namespace ErdosComplexCurveFactors
open ErdosCriticalGeometry
noncomputable local instance : NormalizationMonoid (MV ℂ) := complexPolynomialNormalization

theorem nonlinear_square_degree_four_bound (P : MV ℂ) (hP : P ≠ 0) (S : ℝ) (hS : 0 ≤ S) :
    ((nonlinearSquarePoints P S).card : ℝ) ≤
      182*(P.totalDegree : ℝ)^4*(1+S^((2 : ℝ)/3)) := by
  classical
  have hbound (F : MV ℂ) (hF : F ∈ nonlinearFactors P) :
      ((complexSquarePoints F S).card : ℝ) ≤
        182*(P.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3)) := by
    have hm := (mem_nonlinearFactors P F).mp hF
    calc
      _ ≤ 182*(F.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3)) :=
        irreducible_complex_curve_bound F (irreducible_of_normalized_factor F hm.1) hm.2 S hS
      _ ≤ _ := by
        gcongr
        exact_mod_cast nonlinearFactor_degree_le hP hF
  have hc : (nonlinearSquarePoints P S).card ≤
      ∑ F ∈ nonlinearFactors P, (complexSquarePoints F S).card := by
    rw [nonlinearSquare_eq_union P hP S]
    exact Finset.card_biUnion_le
  calc
    ((nonlinearSquarePoints P S).card : ℝ) ≤
        ∑ F ∈ nonlinearFactors P, ((complexSquarePoints F S).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _F ∈ nonlinearFactors P, 182*(P.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3)) :=
      Finset.sum_le_sum hbound
    _ = ((nonlinearFactors P).card : ℝ)*(182*(P.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3))) := by simp
    _ ≤ (P.totalDegree : ℝ)*(182*(P.totalDegree : ℝ)^3*(1+S^((2 : ℝ)/3))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast nonlinearFactors_card_le_degree P hP) (by positivity)
    _ = 182*(P.totalDegree : ℝ)^4*(1+S^((2 : ℝ)/3)) := by ring

theorem nonlinear_square_bound_of_degree_le (P : MV ℂ) (hP : P ≠ 0) (D : ℕ)
    (hD : P.totalDegree ≤ D) (S : ℝ) (hS : 0 ≤ S) :
    ((nonlinearSquarePoints P S).card : ℝ) ≤ 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3)) := by
  apply (nonlinear_square_degree_four_bound P hP S hS).trans
  gcongr

end ErdosComplexCurveFactors

end

section

open Set
namespace ErdosComplexCurveFactors
open ErdosCriticalGeometry ErdosConvexGraph

noncomputable def realNonlinearSquarePoints (P : MV ℝ) (S : ℝ) : Finset (ℤ × ℤ) :=
  nonlinearSquarePoints (complexify P) S

theorem mem_realNonlinearSquarePoints (P : MV ℝ) (S : ℝ) (p : ℤ × ℤ) :
    p ∈ realNonlinearSquarePoints P S ↔ InSquare S p ∧
      ∃ F : MV ℂ, Irreducible F ∧ F ∣ MvPolynomial.map (algebraMap ℝ ℂ) P ∧
        1 < F.totalDegree ∧ MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] F = 0 := by
  simp only [realNonlinearSquarePoints,mem_nonlinearSquarePoints,OnNonlinearComponent,complexify]

theorem complexify_ne_zero {P : MV ℝ} (hP : P ≠ 0) : complexify P ≠ 0 := by
  intro h
  apply hP
  apply MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  simpa only [complexify,map_zero] using h

theorem degree_uniform_nonlinear_lattice_bound (P : MV ℝ) (hP : P ≠ 0) (D : ℕ)
    (hD : P.totalDegree ≤ D) (S : ℝ) (hS : 0 ≤ S) :
    ((realNonlinearSquarePoints P S).card : ℝ) ≤ 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3)) :=
  nonlinear_square_bound_of_degree_le (complexify P) (complexify_ne_zero hP) D
    (by rwa [complexify_totalDegree]) S hS

theorem exists_absolute_nonlinear_bound : ∃ C : ℝ, 0 < C ∧
    ∀ P : MV ℝ, P ≠ 0 → ∀ D : ℕ, 1 ≤ D → P.totalDegree ≤ D →
      ∀ S : ℝ, 1 ≤ S → ((realNonlinearSquarePoints P S).card : ℝ) ≤
        C*(D : ℝ)^4*(1+S^((2 : ℝ)/3)) := by
  refine ⟨182,by norm_num,?_⟩
  intro P hP D _ hD S hS
  exact degree_uniform_nonlinear_lattice_bound P hP D hD S (le_trans zero_le_one hS)

end ErdosComplexCurveFactors

end

section

open UniqueFactorizationMonoid
namespace ErdosRichLine
open ErdosCriticalGeometry ErdosComplexCurveFactors ErdosConvexGraph
noncomputable local instance : NormalizationMonoid (MV ℂ) := complexPolynomialNormalization

noncomputable def linearFactors (P : MV ℂ) : Finset (MV ℂ) := by
  classical
  exact (normalizedFactors P).toFinset.filter (fun F => F.totalDegree = 1)

theorem mem_linearFactors (P F : MV ℂ) :
    F ∈ linearFactors P ↔ F ∈ normalizedFactors P ∧ F.totalDegree = 1 := by
  classical
  simp only [linearFactors,Finset.mem_filter,Multiset.mem_toFinset]

theorem linearFactors_card_le_degree (P : MV ℂ) (hP : P ≠ 0) :
    (linearFactors P).card ≤ P.totalDegree := by
  classical
  exact (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans (normalizedFactors_card_le_degree P hP))

theorem zero_mem_normalized_factor (P : MV ℂ) (hP : P ≠ 0) (p : ℤ × ℤ)
    (hp : MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] P = 0) :
    ∃ F ∈ normalizedFactors P, MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)] F = 0 := by
  classical
  let ev := MvPolynomial.eval ![(p.1 : ℂ),(p.2 : ℂ)]
  obtain ⟨a,ha,hprod⟩ := associated_constant (prod_normalizedFactors hP)
  have hz : ev (normalizedFactors P).prod = 0 := by
    have h := hp
    rw [hprod,map_mul,MvPolynomial.eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left ha
  rw [map_multiset_prod] at hz
  obtain ⟨F,hF,hzF⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  exact ⟨F,hF,hzF⟩

theorem square_zero_cover (P : MV ℂ) (hP : P ≠ 0) (S : ℝ) :
    complexSquarePoints P S ⊆ nonlinearSquarePoints P S ∪
      (linearFactors P).biUnion (fun F => complexSquarePoints F S) := by
  classical
  intro p hp
  obtain ⟨hs,hzero⟩ := (mem_complexSquarePoints P S p).mp hp
  obtain ⟨F,hF,hzF⟩ := zero_mem_normalized_factor P hP p hzero
  have hirr := irreducible_of_normalized_factor F hF
  have hpos := irreducible_totalDegree_pos hirr
  by_cases hdeg : F.totalDegree = 1
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨F,(mem_linearFactors P F).mpr ⟨hF,hdeg⟩,
        (mem_complexSquarePoints F S p).mpr ⟨hs,hzF⟩⟩)
  · exact Finset.mem_union_left _ ((mem_nonlinearSquarePoints P S p).mpr
      ⟨hs,F,hirr,dvd_of_mem_normalizedFactors hF,by omega,hzF⟩)

end ErdosRichLine

end

section

namespace ErdosRichLine
open ErdosCriticalGeometry ErdosComplexCurveFactors
noncomputable local instance : NormalizationMonoid (MV ℂ) := complexPolynomialNormalization

theorem selected_point_cover (P : MV ℂ) (hP : P ≠ 0) (S : ℝ) (X : Finset (ℤ × ℤ))
    (hX : X ⊆ complexSquarePoints P S) :
    X ⊆ nonlinearSquarePoints P S ∪
      (linearFactors P).biUnion (fun F => X ∩ complexSquarePoints F S) := by
  classical
  intro p hp
  rcases Finset.mem_union.mp (square_zero_cover P hP S (hX hp)) with hn | hl
  · exact Finset.mem_union_left _ hn
  · obtain ⟨F,hF,hpF⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F,hF,Finset.mem_inter.mpr ⟨hp,hpF⟩⟩)

theorem selected_count_bound (P : MV ℂ) (hP : P ≠ 0) (D : ℕ) (hD : P.totalDegree ≤ D)
    (S : ℝ) (hS : 0 ≤ S) (X : Finset (ℤ × ℤ)) (hX : X ⊆ complexSquarePoints P S)
    (M : ℝ) (hM : 0 ≤ M)
    (hsmall : ∀ F ∈ linearFactors P, ((X ∩ complexSquarePoints F S).card : ℝ) ≤ M) :
    (X.card : ℝ) ≤ 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3))+(D : ℝ)*M := by
  classical
  have hc : X.card ≤ (nonlinearSquarePoints P S).card+
      ∑ F ∈ linearFactors P, (X ∩ complexSquarePoints F S).card :=
    (Finset.card_le_card (selected_point_cover P hP S X hX)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hlines : ((linearFactors P).card : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (linearFactors_card_le_degree P hP).trans hD
  calc
    (X.card : ℝ) ≤ ((nonlinearSquarePoints P S).card : ℝ)+
        ∑ F ∈ linearFactors P, ((X ∩ complexSquarePoints F S).card : ℝ) := by exact_mod_cast hc
    _ ≤ 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3))+∑ _F ∈ linearFactors P, M :=
      (add_le_add) (nonlinear_square_bound_of_degree_le P hP D hD S hS) (Finset.sum_le_sum hsmall)
    _ = 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3))+((linearFactors P).card : ℝ)*M := by simp
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hlines hM)

theorem exists_rich_linear_factor (P : MV ℂ) (hP : P ≠ 0) (D : ℕ) (hD : P.totalDegree ≤ D)
    (S : ℝ) (hS : 0 ≤ S) (X : Finset (ℤ × ℤ)) (hX : X ⊆ complexSquarePoints P S)
    (M : ℝ) (hM : 0 ≤ M)
    (hlarge : 182*(D : ℝ)^4*(1+S^((2 : ℝ)/3))+(D : ℝ)*M < (X.card : ℝ)) :
    ∃ F : MV ℂ, Irreducible F ∧ F ∣ P ∧ F.totalDegree = 1 ∧
      M < ((X ∩ complexSquarePoints F S).card : ℝ) := by
  classical
  have hex : ∃ F ∈ linearFactors P, M < ((X ∩ complexSquarePoints F S).card : ℝ) := by
    by_contra h
    push Not at h
    exact (not_le_of_gt hlarge) (selected_count_bound P hP D hD S hS X hX M hM h)
  obtain ⟨F,hF,hcard⟩ := hex
  have hn := (mem_linearFactors P F).mp hF
  exact ⟨F,UniqueFactorizationMonoid.irreducible_of_normalized_factor F hn.1,
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hn.1,hn.2,hcard⟩

end ErdosRichLine

end

end Erdos970

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Jacobsthal/Estimates/UnitCyclicBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace Erdos970

section

namespace ErdosHyperbola

theorem harmonicWeight_eq (N : ℕ) : harmonicWeight N = (harmonic N : ℝ) := by
  simp only [harmonicWeight,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,
    Rat.cast_natCast,one_div]

noncomputable def harmonicConstant : ℝ := 1 + 1/Real.log 2

theorem harmonicConstant_pos : 0 < harmonicConstant := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold harmonicConstant
  positivity

theorem harmonicWeight_log_le (N : ℕ) (hN : 0 < N) :
    harmonicWeight N ≤ harmonicConstant * Real.log (2*(N : ℝ)) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.log 2 ≤ Real.log (2*(N : ℝ)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have h1 : (1 : ℝ) ≤ Real.log (2*(N : ℝ))/Real.log 2 :=
    (le_div_iff₀ htwo).mpr (by simpa using h2)
  have hlog : Real.log (N : ℝ) ≤ Real.log (2*(N : ℝ)) :=
    Real.log_le_log hp (by linarith)
  calc
    _ ≤ 1+Real.log (N : ℝ) := by rw [harmonicWeight_eq]; exact harmonic_le_one_add_log N
    _ ≤ Real.log (2*(N : ℝ))/Real.log 2+Real.log (2*(N : ℝ)) :=
      (add_le_add) h1 hlog
    _ = _ := by unfold harmonicConstant; ring

theorem gcd_harmonic_log_le (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ Finset.Icc 1 N, Real.sqrt (Nat.gcd n N)/(n : ℝ)) ≤
      (N.divisors.card : ℝ)*harmonicConstant*Real.log (2*(N : ℝ)) := by
  calc
    _ ≤ (N.divisors.card : ℝ)*harmonicWeight N := gcd_harmonic_sum_le N hN
    _ ≤ (N.divisors.card : ℝ)*(harmonicConstant*Real.log (2*(N : ℝ))) :=
      mul_le_mul_of_nonneg_left (harmonicWeight_log_le N hN) (Nat.cast_nonneg _)
    _ = _ := by ring

end ErdosHyperbola

end

section

open scoped BigOperators

namespace ErdosHyperbola

open ErdosHyperbolaFourier

open scoped Classical

theorem cyclic_weight_sum_le (N : ℕ) [NeZero N] (w : ZMod N → ℝ)
    (hw : ∀ r, 0 ≤ w r) (heven : ∀ r, w (-r) = w r) :
    (∑ r : ZMod N, w r/(cyclicDistance N r : ℝ)) ≤
      2 * ∑ r : ZMod N, w r/(r.val : ℝ) := by
  have hp (r : ZMod N) :
      w r/(cyclicDistance N r : ℝ) ≤ w r/(r.val : ℝ) + w (-r)/((-r).val : ℝ) := by
    by_cases hr : r = 0
    · simp [hr,cyclicDistance]
    have hneg : (-r).val = N-r.val := by rw [ZMod.neg_val,ite_eq_right hr]
    have hdist : (cyclicDistance N r : ℝ) = min (r.val : ℝ) ((-r).val : ℝ) := by
      simp only [cyclicDistance,Nat.cast_min,hneg]
    rw [hdist,heven r]
    rcases le_total (r.val : ℝ) ((-r).val : ℝ) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (div_nonneg (hw _) (Nat.cast_nonneg _))
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (div_nonneg (hw _) (Nat.cast_nonneg _))
  have hsym : (∑ r : ZMod N,w (-r)/((-r).val : ℝ)) =
      ∑ r : ZMod N,w r/(r.val : ℝ) := by
    have h := Equiv.sum_comp (Equiv.neg (ZMod N)) (fun r => w r/(r.val : ℝ))
    simpa only [Equiv.neg_apply] using h
  calc
    _ ≤ ∑ r : ZMod N,(w r/(r.val : ℝ) + w (-r)/((-r).val : ℝ)) :=
      Finset.sum_le_sum (fun r _ => hp r)
    _ = _ := by rw [Finset.sum_add_distrib,hsym]; ring

theorem sum_representatives_le (N : ℕ) [NeZero N] (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (hf0 : f 0 = 0) :
    (∑ r : ZMod N, f r.val) ≤ ∑ n ∈ Finset.Icc 1 N, f n := by
  let S := (Finset.univ : Finset (ZMod N)).filter (· ≠ 0)
  have hzero : (∑ r ∈ S,f r.val) = ∑ r : ZMod N,f r.val := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r = 0 <;> simp [hr,hf0]
  have hi : Set.InjOn (ZMod.val : ZMod N → ℕ) (S : Set (ZMod N)) :=
    (ZMod.val_injective N).injOn
  have hsub : S.image ZMod.val ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hn
    have hr0 := (Finset.mem_filter.mp hr).2
    have hval : 0 < r.val := Nat.pos_of_ne_zero (fun hz => hr0 ((ZMod.val_eq_zero r).mp hz))
    exact Finset.mem_Icc.mpr ⟨hval,r.val_lt.le⟩
  rw [← hzero]
  calc
    _ = ∑ n ∈ S.image ZMod.val,f n := by
      rw [Finset.sum_image]
      exact fun a ha b hb h => hi ha hb h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)

end ErdosHyperbola

end

section

namespace ErdosHyperbolaWeighted

theorem log_two_mul_le_power {eps x : ℝ} (heps : 0 < eps) (hx : 0 < x) :
    Real.log (2*x) ≤ ((2 : ℝ)^eps/eps)*x^eps := by
  have h := Real.add_one_le_exp (eps*Real.log (2*x))
  have he : Real.exp (eps*Real.log (2*x)) = (2*x)^eps := by
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    ring
  rw [he, Real.mul_rpow (by norm_num) hx.le] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ heps).mpr
  nlinarith

end ErdosHyperbolaWeighted

end

section

open scoped BigOperators

namespace ErdosHyperbola

open ErdosHyperbolaFourier

theorem gcd_val_neg (N : ℕ) [NeZero N] (r : ZMod N) :
    Nat.gcd (-r).val N = Nat.gcd r.val N := by
  by_cases hr : r = 0
  · simp [hr]
  rw [ZMod.neg_val,ite_eq_right hr]
  exact Nat.gcd_self_sub_left r.val_lt.le

theorem cyclic_inverse_sum_le (N : ℕ) [NeZero N] :
    (∑ r : ZMod N, 1/(cyclicDistance N r : ℝ)) ≤
      (2*harmonicConstant)*Real.log (2*(N : ℝ)) := by
  have h := cyclic_weight_sum_le N (fun _ => 1) (fun _ => zero_le_one) (fun _ => rfl)
  have hr : (∑ r : ZMod N,1/(r.val : ℝ)) ≤ harmonicWeight N :=
    sum_representatives_le N (fun n => 1/(n : ℝ)) (fun _ => by positivity) (by simp)
  calc
    _ ≤ 2*harmonicWeight N := h.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
    _ ≤ 2*(harmonicConstant*Real.log (2*(N : ℝ))) :=
      mul_le_mul_of_nonneg_left (harmonicWeight_log_le N (NeZero.pos N)) (by norm_num)
    _ = _ := by ring

theorem sqrt_gcd_cyclic_sum_le (N : ℕ) [NeZero N] :
    (∑ r : ZMod N, Real.sqrt (Nat.gcd r.val N)/(cyclicDistance N r : ℝ)) ≤
      (2*harmonicConstant)*(N.divisors.card : ℝ)*Real.log (2*(N : ℝ)) := by
  have heven (r : ZMod N) : Real.sqrt (Nat.gcd (-r).val N) = Real.sqrt (Nat.gcd r.val N) := by
    rw [gcd_val_neg]
  have h := cyclic_weight_sum_le N (fun r => Real.sqrt (Nat.gcd r.val N))
    (fun _ => Real.sqrt_nonneg _) heven
  have hr : (∑ r : ZMod N, Real.sqrt (Nat.gcd r.val N)/(r.val : ℝ)) ≤
      (N.divisors.card : ℝ)*harmonicWeight N :=
    (sum_representatives_le N (fun n => Real.sqrt (Nat.gcd n N)/(n : ℝ))
      (fun _ => by positivity) (by simp)).trans (gcd_harmonic_sum_le N (NeZero.pos N))
  calc
    _ ≤ 2*((N.divisors.card : ℝ)*harmonicWeight N) :=
      h.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
    _ ≤ 2*((N.divisors.card : ℝ)*(harmonicConstant*Real.log (2*(N : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (harmonicWeight_log_le N (NeZero.pos N)) (Nat.cast_nonneg _))
        (by norm_num)
    _ = _ := by ring

end ErdosHyperbola

end

section

open scoped BigOperators

namespace ErdosHyperbola

open ErdosHyperbolaFourier

def mulUnitEquiv (N : ℕ) (u : (ZMod N)ˣ) : ZMod N ≃ ZMod N where
  toFun r := r*(u : ZMod N)
  invFun r := r*(↑u⁻¹ : ZMod N)
  left_inv r := by simp [mul_assoc]
  right_inv r := by simp [mul_assoc]

@[simp] theorem mulUnitEquiv_apply (N : ℕ) (u : (ZMod N)ˣ) (r : ZMod N) :
    mulUnitEquiv N u r = r*(u : ZMod N) := rfl

theorem gcd_mul_unit (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) (r : ZMod N) :
    Nat.gcd (r*(u : ZMod N)).val N = Nat.gcd r.val N := by
  have hu : u.val.val.Coprime N := (ZMod.isUnit_iff_coprime u.val.val N).mp
    (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
  have he : r*(u : ZMod N) = ((r.val*u.val.val : ℕ) : ZMod N) := by simp
  rw [he,ZMod.val_natCast,← Nat.gcd_rec,Nat.gcd_comm N,hu.gcd_mul_right_cancel]

theorem unit_cyclic_inverse_sum_le (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    (∑ r : ZMod N,1/(cyclicDistance N (r*(u : ZMod N)) : ℝ)) ≤
      (2*harmonicConstant)*Real.log (2*(N : ℝ)) := by
  have he := Equiv.sum_comp (mulUnitEquiv N u)
    (fun r => 1/(cyclicDistance N r : ℝ))
  simp only [mulUnitEquiv_apply] at he
  rw [he]
  exact cyclic_inverse_sum_le N

theorem unit_sqrt_gcd_cyclic_sum_le (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    (∑ r : ZMod N,Real.sqrt (Nat.gcd r.val N)/
      (cyclicDistance N (r*(u : ZMod N)) : ℝ)) ≤
      (2*harmonicConstant)*(N.divisors.card : ℝ)*Real.log (2*(N : ℝ)) := by
  have he := Equiv.sum_comp (mulUnitEquiv N u)
    (fun r => Real.sqrt (Nat.gcd r.val N)/(cyclicDistance N r : ℝ))
  simp only [mulUnitEquiv_apply,gcd_mul_unit] at he
  rw [he]
  exact sqrt_gcd_cyclic_sum_le N

end ErdosHyperbola

end

end Erdos970

end OAI

end
