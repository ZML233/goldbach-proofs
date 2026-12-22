import Mathlib
import Conjectures.Bsd.ClosureX02LocalCftCyclic

/- Use the verified cyclic local norm index theorem ClosureX02LocalCftCyclic,
from the OpenAI math family 386 dependency list for this desk. Here we
supply the analytic bound, passage to small models and identification of
the finite product without assuming the displayed automorphism exhausts
the group in advance. -/
namespace FiniteLocalOrbit
open Module

lemma radius (p : ℕ) [hp : Fact p.Prime] (K L : Type*) [NontriviallyNormedField K]
    [NontriviallyNormedField L] [NormedAlgebra K L] [NormedAlgebra ℚ_[p] K] :
    0 < (NormedSpace.expSeries K L).radius := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  let r : NNReal := (p : NNReal)⁻¹
  have hr : 0 < r := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  refine (show (0:ENNReal) < ↑r by positivity).trans_le
    ((NormedSpace.expSeries K L).le_radius_of_bound 1 fun n => ?_)
  have cast : ‖(n.factorial:K)‖ = ‖(n.factorial:ℚ_[p])‖ := by
    simpa using norm_algebraMap' K (n.factorial:ℚ_[p])
  rw [NormedSpace.expSeries, norm_smul,ContinuousMultilinearMap.norm_mkPiAlgebraFin,
    mul_one,norm_inv,cast,Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast n.factorial_ne_zero),
    Padic.valuation_natCast,zpow_neg,zpow_natCast,inv_inv]
  have e : (r:ℝ) = (p:ℝ)⁻¹ := by simp [r]
  rw [e,inv_pow,← div_eq_mul_inv]
  apply (div_le_one (by positivity)).mpr
  exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le) (multiplicity_factorial_le p n)
end FiniteLocalOrbit

namespace FiniteLocalOrbit
open Module Filter Topology
variable {K L : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L]

variable [NormedAlgebra K L]

lemma base_fixed [CharZero K] [CompleteSpace K] {d : ℕ} (hd : 0 < d)
    {z : L} (hz : ∀ a : K, (1 + a • z)^d ∈ Set.range (algebraMap K L)) :
    z ∈ Set.range (algebraMap K L) := by
  have cl : IsClosed (Set.range (algebraMap K L)) := by
    have g : Isometry (algebraMap K L) :=
      AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' L)
    exact g.isClosedEmbedding.isClosed_range
  have h : HasDerivAt (fun t : K => (1 + t • z)^d) ((d:L)*z) 0 := by
    simpa [Pi.pow_def] using (((hasDerivAt_id' (0:K)).smul_const z).const_add 1).pow d
  have m : (d:L)*z ∈ Set.range (algebraMap K L) := by
    apply cl.mem_of_tendsto h.tendsto_slope_zero
    filter_upwards with t
    obtain ⟨a,ha⟩ := hz t
    exact ⟨t⁻¹ * (a-1),by simp [Algebra.smul_def,ha]⟩
  have nd : (d:L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L),map_ne_zero_iff _ (algebraMap K L).injective]
    exact_mod_cast hd.ne'
  obtain ⟨a,ha⟩ := m
  exact ⟨a / d,by rw [map_div₀,map_natCast,ha,mul_div_cancel_left₀ _ nd]⟩

end FiniteLocalOrbit

namespace FiniteLocalOrbit
open Module
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma periodic (σ : Gal(L/K)) {d : ℕ}
    (hp : ∀ x : L, (∏ j : Fin d, (σ^j.val) x) ∈ Set.range (algebraMap K L)) :
    σ^d = 1 := by
  ext x
  change (σ^d) x = x
  by_cases hx : x = 0
  · simp [hx]
  let F : ℕ → L := fun n => (σ^n) x
  let a := ∏ j : Fin d, F j.val
  have nz : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    (map_ne_zero_iff _ (σ^i.val).injective).mpr hx
  have eq : σ a = a := by
    obtain ⟨y,hy⟩ := hp x
    change algebraMap K L y = a at hy
    rw [←hy,σ.commutes]
  have e : a * F d = x * σ a := by
    have e₀ := Fin.prod_univ_castSucc (fun j : Fin (d+1) => F j.val)
    rw [Fin.prod_univ_succ] at e₀
    have s (j : Fin d) : F j.succ.val = σ (F j.val) := by
      simp only [F,Fin.val_succ,pow_succ',AlgEquiv.mul_apply]
    simp only [Fin.val_castSucc,Fin.val_last,s,← map_prod] at e₀
    exact e₀.symm
  rw [eq,mul_comm x] at e
  exact mul_left_cancel₀ nz e
end FiniteLocalOrbit

namespace FiniteLocalOrbit
open Module
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma algebraic (σ : Gal(L/K)) {d : ℕ} (hd : 0 < d)
    (hp : ∀ x : L, (∏ j : Fin d, (σ^j.val) x) ∈ Set.range (algebraMap K L)) :
    Algebra.IsAlgebraic K L := by
  have fin : IsOfFinOrder σ := isOfFinOrder_iff_pow_eq_one.mpr ⟨d,hd,periodic σ hp⟩
  let H := Subgroup.zpowers σ
  haveI : Finite H := fin.finite_zpowers
  let F : IntermediateField K L := IntermediateField.fixedField H
  haveI : FiniteDimensional F L := by
    change FiniteDimensional (FixedPoints.subfield H L) L
    infer_instance
  haveI : Algebra.IsAlgebraic K F := by
    constructor
    intro z
    have fix : σ z = (z:L) :=
      (IntermediateField.mem_fixedField_iff H z).mp z.property σ (Subgroup.mem_zpowers σ)
    have e (n : ℕ) : (σ^n) z = (z:L) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ',AlgEquiv.mul_apply,ih,fix]
    obtain ⟨a,ha⟩ := hp z
    apply IsAlgebraic.of_pow hd
    have ha' : z^d = algebraMap K F a := by
      apply Subtype.ext
      change (z:L)^d = algebraMap K L a
      simpa only [e,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using ha.symm
    rw [ha']
    exact isAlgebraic_algebraMap _
  exact Algebra.IsAlgebraic.trans K F L
end FiniteLocalOrbit

namespace FiniteLocalOrbit
open Module
variable {K L : Type*} [NontriviallyNormedField K] [Field L] [Algebra K L]
variable [CharZero K] [CompleteSpace K] [IsUltrametricDist K]

lemma rigidity (σ : Gal(L/K)) {d : ℕ} (hd : 0 < d)
    (hp : ∀ x : L, (∏ j : Fin d, (σ^j.val) x) ∈ Set.range (algebraMap K L)) :
    FiniteDimensional K L ∧ Module.finrank K L = orderOf σ ∧ IsGalois K L ∧
      ∀ g, g ∈ Subgroup.zpowers σ := by
  classical
  haveI := algebraic σ hd hp
  letI := spectralNorm.nontriviallyNormedField K L
  letI := spectralNorm.normedAlgebra K L
  have fin : IsOfFinOrder σ := isOfFinOrder_iff_pow_eq_one.mpr ⟨d,hd,periodic σ hp⟩
  let H := Subgroup.zpowers σ
  haveI : Finite H := fin.finite_zpowers
  have bot : IntermediateField.fixedField H = (⊥ : IntermediateField K L) := by
    apply le_bot_iff.mp
    intro z hz
    have fix : σ z = z := IntermediateField.mem_fixedField_iff H z |>.mp hz σ
      (Subgroup.mem_zpowers σ)
    apply IntermediateField.mem_bot.mpr
    apply base_fixed hd
    intro a
    have e (n : ℕ) : (σ^n) (1 + a • z) = 1 + a • z := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ',AlgEquiv.mul_apply,ih,map_add,map_one,map_smul,fix]
    simpa [e] using hp (1 + a • z)
  let F : IntermediateField K L := IntermediateField.fixedField H
  haveI : FiniteDimensional K F := by
    change FiniteDimensional K (IntermediateField.fixedField H)
    rw [bot]
    exact Module.Finite.of_injective (IntermediateField.botEquiv K L).toLinearMap
      (IntermediateField.botEquiv K L).injective
  haveI : FiniteDimensional F L := by
    change FiniteDimensional (FixedPoints.subfield H L) L
    infer_instance
  haveI : FiniteDimensional K L := FiniteDimensional.trans K F L
  have e := Module.finrank_mul_finrank K F L
  have r : Module.finrank K F = 1 := IntermediateField.finrank_eq_one_iff.mpr bot
  rw [r,one_mul] at e
  have rank : Module.finrank K L = Nat.card H :=
    e.symm.trans (IntermediateField.finrank_fixedField_eq_card H)
  have top : H = ⊤ := by
    apply H.eq_top_of_le_card
    rw [←rank,Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  have gal := IsGalois.of_fixedField_eq_bot K L (top ▸ bot)
  refine ⟨inferInstance,rank.trans (Nat.card_zpowers σ),gal,?_⟩
  intro g
  change g ∈ H
  rw [top]
  exact Subgroup.mem_top g
end FiniteLocalOrbit

namespace FiniteLocalOrbit
open Module
variable {K L : Type*} [Field K] [Field L]

lemma underlying [Algebra K L] (σ : Gal(L/K)) (n : ℕ) :
    (σ ^ n).toRingEquiv = σ.toRingEquiv ^ n := by
  let r : Gal(L/K) →* (L ≃+* L) := ⟨⟨AlgEquiv.toRingEquiv,rfl⟩,fun _ _ => rfl⟩
  exact map_pow r σ n

lemma algebra_data (i : K →+* L) (σ : L ≃+* L) (hσ : ∀ x, σ (i x) = i x)
    {d : ℕ} (inj : Function.Injective (fun j : Fin d => σ ^ j.val))
    (N : L →* K) (prod : ∀ x, i (N x) = ∏ j : Fin d, (σ ^ j.val) x) :
    letI := i.toAlgebra
    ∃ τ : Gal(L/K), Function.Injective (fun j : Fin d => τ ^ j.val) ∧
       ∀ x : L, algebraMap K L (N x) = ∏ j : Fin d, (τ ^ j.val) x := by
  letI := i.toAlgebra
  let τ : Gal(L/K) := {σ with commutes' := hσ}
  refine ⟨τ,?_,?_⟩
  · intro j k e
    apply inj
    exact (underlying τ _).symm.trans ((congrArg AlgEquiv.toRingEquiv e).trans (underlying τ _))
  · intro x
    refine (prod x).trans (Finset.prod_congr rfl fun j _ => ?_)
    exact DFunLike.congr_fun (underlying τ _).symm x

lemma finite_ext (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (i : K →+* L) (σ : L ≃+* L) (hσ : ∀ x, σ (i x) = i x)
    {d : ℕ} (hd : 0 < d) (inj : Function.Injective (fun j : Fin d => σ ^ j.val))
    (N : L →* K) (prod : ∀ x, i (N x) = ∏ j : Fin d, (σ ^ j.val) x) :
    letI := i.toAlgebra
    FiniteDimensional K L ∧ Module.finrank K L = d ∧ IsGalois K L ∧
      ∃ τ : Gal(L/K), (∀ g, g ∈ Subgroup.zpowers τ) ∧
      Function.Injective (fun j : Fin d => τ ^ j.val) ∧
      ∀ x : L, algebraMap K L (N x) = ∏ j : Fin d, (τ ^ j.val) x := by
  letI := i.toAlgebra
  obtain ⟨τ,inj',norm⟩ := algebra_data i σ hσ inj N prod
  letI := spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI := spectralNorm.normedAlgebra ℚ_[p] K
  letI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  letI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  haveI : CharZero K := (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
  have hp (x : L) : (∏ j : Fin d, (τ ^ j.val) x) ∈ Set.range (algebraMap K L) := ⟨N x,norm x⟩
  obtain ⟨fd,rank,gal,gen⟩ := rigidity τ hd hp
  have ord : orderOf τ = d := by
    refine (orderOf_eq_iff hd).mpr ⟨periodic τ hp,?_⟩
    intro m hm hm0 eq
    have h : (⟨m,hm⟩:Fin d) = ⟨0,hd⟩ := inj' (eq.trans (pow_zero τ).symm)
    exact hm0.ne' (congrArg Fin.val h)
  exact ⟨fd,rank.trans ord,gal,τ,gen,inj',norm⟩
end FiniteLocalOrbit

namespace FiniteLocalOrbit
open Module
variable {K L : Type} [Field K] [Field L]

lemma index_small (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (i : K →+* L) (σ : L ≃+* L) (hσ : ∀ x, σ (i x) = i x)
    {d : ℕ} (hd : 0 < d) (inj : Function.Injective (fun j : Fin d => σ ^ j.val))
    (N : L →* K) (prod : ∀ x, i (N x) = ∏ j : Fin d, (σ ^ j.val) x) :
    (Units.map N).range.index = d := by
  classical
  letI := i.toAlgebra
  obtain ⟨fd,rank,gal,τ,gen,inj',norm⟩ := finite_ext p i σ hσ hd inj N prod
  letI := spectralNorm.nontriviallyNormedField ℚ_[p] K
  letI := spectralNorm.normedAlgebra ℚ_[p] K
  letI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  letI : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  haveI : CharZero K := (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
  letI := spectralNorm.nontriviallyNormedField K L
  letI := spectralNorm.normedAlgebra K L
  letI : ProperSpace L := FiniteDimensional.proper K L
  letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  have card : Fintype.card (Fin d) = Fintype.card Gal(L/K) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank,rank]
  let e := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj',card⟩)
  have ne : N = Algebra.norm K := by
    ext x
    apply (algebraMap K L).injective
    rw [norm,Algebra.norm_eq_prod_automorphisms]
    exact e.prod_comp (fun g : Gal(L/K) => g x)
  rw [ne,Conjectures.Bsd.ClosureX02LocalCftCyclic (radius p K L) τ gen,rank]
end FiniteLocalOrbit

namespace FiniteLocalOrbit
open Module
variable {K L : Type*} [Field K] [Field L]

lemma transport (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (i : K →+* L) (σ : L ≃+* L) (hσ : ∀ x, σ (i x) = i x)
    {d : ℕ} (hd : 0 < d) (inj : Function.Injective (fun j : Fin d => σ ^ j.val))
    (N : L →* K) (prod : ∀ x, i (N x) = ∏ j : Fin d, (σ ^ j.val) x)
    {S T : Type} [Field S] [Field T] (a : S ≃+* K) (b : T ≃+* L) :
    (Units.map N).range.index = d := by
  letI : Algebra ℚ_[p] S := (a.symm.toRingHom.comp (algebraMap ℚ_[p] K)).toAlgebra
  let a₀ : S ≃ₐ[ℚ_[p]] K := {a with commutes' := fun c => a.apply_symm_apply _}
  haveI : FiniteDimensional ℚ_[p] S := Module.Finite.equiv a₀.symm.toLinearEquiv
  let j : S →+* T := b.symm.toRingHom.comp (i.comp a.toRingHom)
  let τ : T ≃+* T := (b.trans σ).trans b.symm
  let R : T →* S := a.symm.toMonoidHom.comp (N.comp b.toMonoidHom)
  have fix (x : S) : τ (j x) = j x := by
    change b.symm (σ (b (b.symm (i (a x))))) = b.symm (i (a x))
    rw [b.apply_symm_apply,hσ]
  have lift (n : ℕ) (z : T) : b ((τ^n) z) = (σ^n) (b z) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ' σ]
      change b (b.symm (σ (b ((τ^n) z)))) = σ ((σ^n) (b z))
      rw [b.apply_symm_apply,ih]
  have tr : Function.Injective (fun k : Fin d => τ ^ k.val) := by
    intro k l h
    apply inj
    ext x
    obtain ⟨y,rfl⟩ := b.surjective x
    exact (lift _ y).symm.trans ((congrArg b (DFunLike.congr_fun h y)).trans (lift _ y))
  have pr (x : T) : j (R x) = ∏ k : Fin d, (τ ^ k.val) x := by
    apply b.injective
    rw [map_prod]
    change b (b.symm (i (a (a.symm (N (b x)))))) = _
    rw [b.apply_symm_apply,a.apply_symm_apply,prod]
    exact Finset.prod_congr rfl fun k _ => (lift k.val x).symm
  have small := index_small p j τ fix hd tr R pr
  let u := Units.mapEquiv a.toMulEquiv
  let v := Units.mapEquiv b.toMulEquiv
  have cm (x : Tˣ) : u (Units.map R x) = Units.map N (v x) := by
    apply Units.ext
    exact a.apply_symm_apply _
  have eq : (Units.map R).range.map u.toMonoidHom = (Units.map N).range := by
    ext y
    constructor
    · rintro ⟨z,⟨x,rfl⟩,rfl⟩
      exact ⟨v x,(cm x).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨t,rfl⟩ := v.surjective x
      exact ⟨_,⟨t,rfl⟩,cm t⟩
  rw [←eq]
  exact ((Units.map R).range.index_map_equiv u).trans small
end FiniteLocalOrbit

namespace FiniteLocalOrbit
open Module
variable {K L : Type*} [Field K] [Field L]

/-- The dimension and topology of the top field need not be supplied. -/
theorem index (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (i : K →+* L) (σ : L ≃+* L) (hσ : ∀ x, σ (i x) = i x)
    {d : ℕ} (hd : 0 < d) (inj : Function.Injective (fun j : Fin d => σ ^ j.val))
    (N : L →* K) (prod : ∀ x, i (N x) = ∏ j : Fin d, (σ ^ j.val) x) :
    (Units.map N).range.index = d := by
  classical
  letI := i.toAlgebra
  obtain ⟨fd,_⟩ := finite_ext p i σ hσ hd inj N prod
  haveI : Small.{0} K := small_of_injective (Module.finBasis ℚ_[p] K).equivFun.injective
  haveI : Small.{0} L := small_of_injective (Module.finBasis K L).equivFun.injective
  let a : Shrink.{0} K ≃ K := (equivShrink K).symm
  let b : Shrink.{0} L ≃ L := (equivShrink L).symm
  letI := a.field
  letI := b.field
  exact transport p i σ hσ hd inj N prod a.ringEquiv b.ringEquiv
end FiniteLocalOrbit

theorem Conjectures.Bsd.ClosureSupRcIndexOfCycle : (by classical exact ∀ (p : ℕ) [Fact p.Prime] {K L : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L] [CharZero K] [CompleteSpace K] [ProperSpace L] [IsUltrametricDist K] [IsUltrametricDist L] (i : K →+* L) (hi : ∀ x, ‖i x‖ = ‖x‖) (hip : ∀ x, i (algebraMap ℚ_[p] K x) = algebraMap ℚ_[p] L x) (σ : L ≃+* L) (hσ : ∀ x, σ (i x) = i x) (d : ℕ) (inj : Function.Injective (fun j : Fin d => σ ^ j.val)) (dim : Module.finrank ℚ_[p] L = Module.finrank ℚ_[p] K * d) (N : L →* K) (norm : ∀ x, i (N x) = ∏ j : Fin d, (σ ^ j.val) x), (Units.map N).range.index = d) := by
  intro p _ K L _ _ _ _ _ _ _ _ _ _ _ i _ _ σ hσ d inj dim N h
  have hd : 0 < d := by
    by_contra! hn
    have hp := Module.finrank_pos (R := ℚ_[p]) (M := L)
    rw [dim, Nat.eq_zero_of_le_zero hn,mul_zero] at hp
    exact lt_irrefl _ hp
  exact FiniteLocalOrbit.index p i σ hσ hd inj N h
