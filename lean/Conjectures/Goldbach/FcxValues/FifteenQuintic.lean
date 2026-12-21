import Conjectures.Goldbach.FcxValues.FifteenField
import Conjectures.Goldbach.FcxValues.FifteenFifth
import Conjectures.Goldbach.FcxValues.FifteenDescent
import Conjectures.Goldbach.FcxValues.FifteenModular

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.FifteenQuintic.
-/

/-
SPDX-License-Identifier: Apache-2.0
The case of exponent fifteen. Adapted from Conjectures.Goldbach.FctCube15
under a distinct namespace for this proof.
-/

/- QTheta -/
section
open Polynomial Algebra NumberField Module

namespace LargeFifteen.Quintic

noncomputable def theta : K := -5/a^2-5

theorem a_ne : a ≠ 0 := by
  intro h
  have := a_relation
  rw [h] at this
  norm_num at this

theorem a_from_theta : a = 2*(theta+5)^2/25 := by
  unfold theta
  rw [sub_add_cancel]
  field_simp [a_ne]
  linear_combination 25 * a_relation

theorem theta_aeval : aeval theta CD.F = 0 := by
  have h : (theta+5)^5 = -(5^5:K)/4 := by
    rw [theta, sub_add_cancel, div_pow,← pow_mul, mul_comm (2:ℕ),pow_mul,a_relation]
    norm_num
  unfold CD.F CD.A
  simp only [map_add,map_mul,map_pow,map_ofNat,aeval_X]
  linear_combination 4*h

theorem theta_top : adjoin ℚ ({theta} : Set K) = ⊤ := by
  apply top_unique
  have h := pb.adjoin_gen_eq_top
  rw [pb_gen] at h
  rw [← h]
  apply adjoin_singleton_le
  have ht : theta ∈ adjoin ℚ ({theta} : Set K) := subset_adjoin (Set.mem_singleton theta)
  rw [a_from_theta, show 2*(theta+5)^2/25=algebraMap ℚ K (2/25)*(theta+5)^2 by
    simp; ring]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (add_mem ht (by simp)) _)

noncomputable def theta_pb : PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ theta) theta_top

theorem theta_pb_gen : theta_pb.gen = theta := rfl

theorem theta_degree : (minpoly ℚ theta).natDegree = 5 :=
  theta_pb.finrank.symm.trans degree

theorem curve_degree : CD.F.natDegree = 5 := by
  unfold CD.F CD.A
  compute_degree!

theorem curve_lc : CD.F.leadingCoeff = 4 := by
  rw [leadingCoeff,curve_degree,CD.F,coeff_add,coeff_eq_zero_of_natDegree_lt
    (show (CD.A^2).natDegree < 5 by unfold CD.A; compute_degree!)]
  norm_num

theorem irr_curve : Irreducible CD.F :=
  (associated_of_dvd_of_natDegree_le (minpoly.dvd ℚ theta theta_aeval)
    (ne_zero_of_natDegree_gt (show 0 < CD.F.natDegree by rw [curve_degree]; decide))
    (by rw [curve_degree,theta_degree])).irreducible
    (minpoly.irreducible (IsIntegral.of_finite ℚ theta))

theorem theta_min : minpoly ℚ theta = C (1/4 : ℚ)*CD.F := by
  have h := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (IsIntegral.of_finite ℚ theta)) (minpoly.dvd ℚ theta theta_aeval)
    (by rw [curve_degree,theta_degree])
  rw [curve_lc] at h
  rw [h,← mul_assoc,← C_mul]
  norm_num

theorem poly_square (U : ℚ[X]) (hs : IsSquare (aeval theta U)) :
    ∃ B : ℚ[X], CD.F ∣ B^2-U := by
  obtain ⟨b,hb⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨B,hB⟩ := theta_pb.exists_eq_aeval' b
  rw [theta_pb_gen] at hB
  have h : aeval theta (B^2-U)=0 := by rw [map_sub,map_pow,← hB,hb,sub_self]
  have hd := minpoly.dvd ℚ theta h
  rw [theta_min] at hd
  exact ⟨B,dvd_trans (dvd_mul_left CD.F _) hd⟩

end LargeFifteen.Quintic
end

/- QResultant -/
section
open Polynomial Algebra NumberField Module

namespace LargeFifteen.Quintic

theorem norm_resultant {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (B : PowerBasis ℚ L) (U : ℚ[X]) :
    Algebra.norm ℚ (aeval B.gen U) = Polynomial.resultant (minpoly ℚ B.gen) U := by
  classical
  let φ := algebraMap ℚ ℂ
  have hm := minpoly.monic B.isIntegral_gen
  apply φ.injective
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, ← resultant_map_map,← hm.natDegree_map φ,
    resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hm.map φ).leadingCoeff,one_pow,one_mul]
  rw [Fintype.prod_equiv B.liftEquiv' (fun σ : L →ₐ[ℚ] ℂ => σ (aeval B.gen U))
    (fun x => (U.map φ).eval x) ?_]
  · rw [Finset.prod_mem_multiset _ _ (U.map φ).eval (fun _ => rfl),
      Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr]
    exact nodup_roots (.map (Algebra.IsSeparable.isSeparable ℚ B.gen))
  · intro σ
    rw [← aeval_algHom_apply,PowerBasis.liftEquiv'_apply_coe,aeval_def,eval_map]

theorem res_eq_of_dvd_sub {U f g : ℚ[X]} (hu : U.Monic) (h : U ∣ f-g) :
    resultant U f = resultant U g := by
  obtain ⟨p,hp⟩ := h
  let n := f.natDegree + g.natDegree + p.natDegree + U.natDegree
  have hh (W : ℚ[X]) (hw : W.natDegree ≤ n) :
      resultant U W = resultant U W U.natDegree n := by
    have e := resultant_add_right_deg U W U.natDegree W.natDegree (n-W.natDegree) le_rfl
    rw [Nat.add_sub_of_le hw,← leadingCoeff,hu.leadingCoeff,one_pow,one_mul] at e
    exact e.symm
  rw [hh f (by unfold n; omega),hh g (by unfold n; omega)]
  have e : f = g + U*p := by rw [← hp]; ring
  rw [e]
  exact resultant_add_mul_right U g p _ _ (by unfold n; omega) le_rfl

theorem norm_square {U V : ℚ[X]} (hu : U.Monic) (hd : U.natDegree = 2)
    (he : U ∣ V^2+CD.A*V-X^5) :
    aeval theta U ≠ 0 ∧ IsSquare (Algebra.norm ℚ (aeval theta U)) := by
  have hn : aeval theta U ≠ 0 := by
    intro h
    have hh := natDegree_le_of_dvd (minpoly.dvd ℚ theta h) hu.ne_zero
    rw [theta_degree,hd] at hh
    omega
  refine ⟨hn,?_⟩
  let W := 2*V+CD.A
  have hr : U ∣ CD.F-W^2 := by
    obtain ⟨p,hp⟩ := he
    refine ⟨-4*p,?_⟩
    unfold W CD.F
    linear_combination -4*hp
  have hres : resultant U CD.F = (resultant U W)^2 := by
    rw [res_eq_of_dvd_sub hu hr]
    by_cases hw : W = 0
    · rw [hw]
      norm_num [hd,resultant_zero_right]
    exact resultant_pow_right U W _ 2 le_rfl (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hw))
  have hh := norm_resultant theta_pb U
  rw [theta_pb_gen,theta_degree,theta_min,resultant_C_mul_left,resultant_comm,hd] at hh
  have heq : resultant U CD.F 2 5 = (resultant U W)^2 := by
    simpa only [hd,curve_degree] using hres
  rw [hh,heq]
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨1/4 * resultant U W,?_⟩
  ring

end LargeFifteen.Quintic
end

/- QRoots -/
section
open Polynomial

namespace LargeFifteen.Quintic

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra K L]
  [Algebra ℚ L] [IsScalarTower ℚ K L]

private theorem shifted {U V : ℚ[X]} (he : U ∣ V^2 + CD.A*V-X^5) {θ α : L}
    (hθ : aeval θ CD.F=0) (ha : aeval α U=0) :
    let d := α-θ
    (aeval α (2*V+CD.A))^2 = 4*d^5+20*(θ+5)*d^4+40*(θ+5)^2*d^3+
      40*(θ+5)^3*d^2+20*(θ+5)^4*d := by
  have hx := aeval_dvd α he
  rw [ha, zero_dvd_iff] at hx
  dsimp only
  unfold CD.F at hθ
  unfold CD.A at hθ hx ⊢
  simp only [map_pow,map_add,map_mul,map_sub,map_ofNat,aeval_X] at hθ hx ⊢
  linear_combination 4*hx + hθ

private theorem linear_remainder {U : ℚ[X]} (hu : U.Monic) (hdeg : U.natDegree = 2)
    (W : ℚ[X]) :
    ∃ m b : ℚ, ∀ z : L, aeval z U = 0 →
      aeval z W = algebraMap ℚ L m * z + algebraMap ℚ L b := by
  have h := natDegree_modByMonic_lt W hu (by rintro rfl; simp at hdeg)
  have hp := eq_X_add_C_of_natDegree_le_one (show (W %ₘ U).natDegree ≤ 1 by omega)
  refine ⟨(W %ₘ U).coeff 1,(W %ₘ U).coeff 0, fun z hz => ?_⟩
  have hw := congrArg (aeval z) (modByMonic_add_div W U)
  rw [map_add,map_mul,hz,zero_mul,add_zero] at hw
  rw [hp,map_add,map_mul,aeval_C,aeval_X,aeval_C] at hw
  exact hw.symm

private theorem quadratic_pair [IsAlgClosed L] {U : ℚ[X]} (hu : U.Monic) (hdeg : U.natDegree=2) :
    ∃ α β : L, aeval α U = 0 ∧ aeval β U = 0 ∧
      α+β= -algebraMap ℚ L (U.coeff 1) ∧ α*β=algebraMap ℚ L (U.coeff 0) ∧
      ∀ z : L, (α-z)*(β-z)=aeval z U := by
  have hp := eq_quadratic_of_degree_le_two
    (show U.degree ≤ 2 by rw [degree_eq_natDegree hu.ne_zero,hdeg]; norm_num)
  rw [show U.coeff 2=1 by rw [← hdeg,hu.coeff_natDegree], map_one, one_mul] at hp
  have hr (z : L) : aeval z U = z^2 + algebraMap ℚ L (U.coeff 1)*z +
      algebraMap ℚ L (U.coeff 0) := by
    have h := congrArg (aeval z) hp
    rw [map_add,map_add,map_pow,map_mul,aeval_X,aeval_C,aeval_C] at h
    exact h
  have hd : (U.map (algebraMap ℚ L)).degree ≠ 0 := by
    rw [degree_eq_natDegree (hu.map _).ne_zero,hu.natDegree_map,hdeg]
    norm_num
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_root _ hd
  have ha : aeval α U=0 := by
    rw [aeval_def,←eval_map]
    exact hα
  let β := -algebraMap ℚ L (U.coeff 1)-α
  refine ⟨α,β,ha,?_,?_,?_,?_⟩
  all_goals rw [hr] at ha
  · rw [hr]; unfold β; linear_combination ha
  · unfold β; ring
  · unfold β; linear_combination -ha
  · intro z; rw [hr]; unfold β; linear_combination -ha

theorem pair_roots [IsAlgClosed L] (θ : K) (hθ : aeval θ CD.F = 0)
    {U V : ℚ[X]} (hu : U.Monic) (hdeg : U.natDegree = 2) (he : U ∣ V^2 + CD.A*V-X^5) :
    ∃ d e x y : L, d*e = algebraMap K L (aeval θ U) ∧ d+e ∈ (algebraMap K L).range ∧
      x+y ∈ (algebraMap K L).range ∧ x*y ∈ (algebraMap K L).range ∧
      e*x+d*y ∈ (algebraMap K L).range ∧
      x^2 = 4*d^5+20*(algebraMap K L θ+5)*d^4+40*(algebraMap K L θ+5)^2*d^3+
        40*(algebraMap K L θ+5)^3*d^2+20*(algebraMap K L θ+5)^4*d ∧
      y^2 = 4*e^5+20*(algebraMap K L θ+5)*e^4+40*(algebraMap K L θ+5)^2*e^3+
        40*(algebraMap K L θ+5)^3*e^2+20*(algebraMap K L θ+5)^4*e := by
  obtain ⟨α,β,ha,hb,hs,hp,hz⟩ := quadratic_pair (L:=L) hu hdeg
  let t := algebraMap K L θ
  have hθ' : aeval t CD.F=0 := by rw [show t=algebraMap K L θ from rfl,aeval_algebraMap_apply,hθ,map_zero]
  let W := 2*V+CD.A
  obtain ⟨m,b,hm⟩ := linear_remainder (L:=L) hu hdeg W
  have hS : α+β ∈ (algebraMap K L).range :=
    ⟨-algebraMap ℚ K (U.coeff 1), by rw [map_neg,hs,IsScalarTower.algebraMap_apply ℚ K L]⟩
  have hP : α*β ∈ (algebraMap K L).range :=
    ⟨algebraMap ℚ K (U.coeff 0), by rw [hp,IsScalarTower.algebraMap_apply ℚ K L]⟩
  have hM : algebraMap ℚ L m ∈ (algebraMap K L).range :=
    ⟨algebraMap ℚ K m,(IsScalarTower.algebraMap_apply ℚ K L _).symm⟩
  have hB : algebraMap ℚ L b ∈ (algebraMap K L).range :=
    ⟨algebraMap ℚ K b,(IsScalarTower.algebraMap_apply ℚ K L _).symm⟩
  have hT : t ∈ (algebraMap K L).range := ⟨θ,rfl⟩
  refine ⟨α-t,β-t,aeval α W,aeval β W, (hz t).trans (aeval_algebraMap_apply L θ U),
    ?_,?_,?_,?_,shifted he hθ' ha,shifted he hθ' hb⟩
  · convert sub_mem hS (add_mem hT hT) using 1
    ring
  · rw [hm α ha,hm β hb]
    convert add_mem (mul_mem hM hS) (add_mem hB hB) using 1
    ring
  · rw [hm α ha,hm β hb]
    convert add_mem (add_mem (mul_mem (pow_mem hM 2) hP) (mul_mem (mul_mem hM hB) hS))
      (pow_mem hB 2) using 1
    ring
  · rw [hm α ha,hm β hb]
    convert sub_mem (add_mem (mul_mem hM (add_mem hP hP)) (mul_mem hB hS))
      (mul_mem hT (add_mem (mul_mem hM hS) (add_mem hB hB))) using 1
    ring

end LargeFifteen.Quintic
end

/- QGood -/
section
namespace LargeFifteen.Quintic
open NumberField Polynomial Algebra

section
variable {L Γ : Type*} [Field L] [Algebra K L] [Algebra ℚ L]
  [IsScalarTower ℚ K L] [IsAlgClosed L] [LinearOrderedCommGroupWithZero Γ]

omit [Algebra ℚ L] [IsScalarTower ℚ K L] [IsAlgClosed L] in
private theorem good_coeff (v : Valuation L Γ) (h2 : v 2 = 1) (h5 : v 5 = 1) :
    v (algebraMap K L theta + 5) = 1 := by
  have h : v (algebraMap K L a) = 1 := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : (5:ℕ) ≠ 0)).mp
    rw [← map_pow,← map_pow,a_relation,map_ofNat,h2,one_pow]
  rw [theta,map_sub,map_ofNat,sub_add_cancel,map_div₀,map_neg,map_ofNat,map_pow,
    map_div₀,Valuation.map_neg,h5,map_pow,h,one_pow,div_one]

private theorem good_square (v : Valuation L Γ) (h2 : v 2 = 1) (h5 : v 5 = 1)
    {U V : ℚ[X]} (hu : U.Monic) (hd : U.natDegree = 2) (he : U ∣ V^2+CD.A*V-X^5) :
    ∃ r : K, v (algebraMap K L (aeval theta U)) = v (algebraMap K L r)^2 := by
  obtain ⟨d,e,x,y,hde,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨f,hf⟩,hx,hy⟩ :=
    pair_roots (L:=L) theta theta_aeval hu hd he
  have ht := good_coeff v h2 h5
  have h4 : v 4 = 1 := by rw [show (4:L)=2*2 by norm_num,map_mul,h2,one_mul]
  have h20 : v 20 = 1 := by rw [show (20:L)=4*5 by norm_num,map_mul,h4,h5,one_mul]
  have h40 : v 40 = 1 := by rw [show (40:L)=2*20 by norm_num,map_mul,h2,h20,one_mul]
  have h := parity v h4 (by rw [map_mul,h20,ht,one_mul])
    (by rw [map_mul,map_pow,h40,ht,one_pow,one_mul])
    (by rw [map_mul,map_pow,h40,ht,one_pow,one_mul])
    (by rw [map_mul,map_pow,h20,ht,one_pow,one_mul]) hx hy
  rw [← hde]
  rcases h with h|h|h|h|h|h
  · exact ⟨c,by rwa [hc]⟩
  · exact ⟨c/(aeval theta U)^2,by rwa [map_div₀,map_pow,hc,←hde,map_div₀,map_pow]⟩
  · exact ⟨c/a^2,by rwa [map_div₀,map_pow,hc,ha,map_div₀,map_pow]⟩
  · exact ⟨f,by rwa [hf]⟩
  · exact ⟨b/a^2,by rwa [map_div₀,map_pow,hb,ha,map_div₀,map_pow]⟩
  · exact ⟨1,by rw [map_one,map_one,one_pow,h]⟩
end

theorem even_good {U V : ℚ[X]} (hu : U.Monic) (hd : U.natDegree = 2)
    (he : U ∣ V^2+CD.A*V-X^5) {b : K} {y p : 𝓞 K} (hy : y ≠ 0)
    (hy' : (y:K)=b^2*aeval theta U) (hp : Prime p) (h2 : ¬ p ∣ 2) (h5 : ¬ p ∣ 5) :
    Even (multiplicity p y) := by
  let _ := quintic_pid
  let L := AlgebraicClosure K
  let f := (algebraMap K L).comp (algebraMap (𝓞 K) K)
  have hf : Function.Injective f :=
    (algebraMap K L).injective.comp (IsFractionRing.injective (𝓞 K) K)
  obtain ⟨B,hB,hpB⟩ := place f hf hp
  have h2' := val_one hp hB hpB h2
  have h5' := val_one hp hB hpB h5
  rw [map_ofNat] at h2' h5'
  obtain ⟨r,hr⟩ := good_square B.valuation h2' h5' hu hd he
  obtain ⟨m,n,hn,hmn⟩ := IsFractionRing.div_surjective (𝓞 K) (b*r)
  apply val_power_even hp hf hB hpB (a:=m) hy (nonZeroDivisors.ne_zero hn)
  change B.valuation (algebraMap K L (y:K)) = _
  rw [hy',map_mul,map_pow,map_mul,map_pow,hr,← mul_pow,←map_mul,←map_mul,←hmn,map_div₀,map_div₀]
  rfl

end LargeFifteen.Quintic
end

/- QClear -/
section
open Polynomial NumberField
open scoped nonZeroDivisors

namespace LargeFifteen.Quintic

private theorem odd_den {x : ℚ} (h : CD.Div2 0 x) : (x.den : ℤ) % 2 = 1 := by
  rcases h with h|h
  · simp [h]
  have hm : multiplicity 2 x.den = 0 := by
    rw [padicValRat_def] at h
    rcases x.num_or_den_zero_padicVal Nat.prime_two with hh|hh <;> omega
  have hnd : ¬ (2:ℕ) ∣ x.den :=
    fun hd => (dvd_iff_multiplicity_ne_zero x.den_nz).mp hd hm
  omega

private theorem clear_coeff {x z : ℚ} (hx : CD.Div2 0 x) (hz : CD.Div2 0 z) :
    ∃ m i j : ℤ, m % 2 = 1 ∧
        (i:K) = (m:K)^2 * algebraMap ℚ K x ∧ (j:K) = (m:K)^2 * algebraMap ℚ K z := by
  let d := (x.den:ℤ)
  let e := (z.den:ℤ)
  refine ⟨d*e,x.num*d*e^2,z.num*e*d^2,?_,?_,?_⟩
  · rw [Int.mul_emod,odd_den hx,odd_den hz]
    decide
  · have h := congrArg (algebraMap ℚ K) (Rat.den_mul_eq_num x)
    rw [map_mul,map_natCast,map_intCast] at h
    unfold d e
    push_cast
    rw [← h]
    ring
  · have h := congrArg (algebraMap ℚ K) (Rat.den_mul_eq_num z)
    rw [map_mul,map_natCast,map_intCast] at h
    unfold d e
    push_cast
    rw [← h]
    ring

private theorem clear_eval {U : ℚ[X]} (hu : U.Monic) (hdeg : U.natDegree = 2)
    {m i j : ℤ} (hi : (i:K) = (m:K)^2 * algebraMap ℚ K (U.coeff 1))
    (hj : (j:K) = (m:K)^2 * algebraMap ℚ K (U.coeff 0)) :
    (25*(m:K)^2+(50*(m:K)^2-5*i)*a^2+(25*(m:K)^2-5*i+j)*a^4)
      = ((m:K)*a^2)^2*aeval theta U := by
  have hp := eq_quadratic_of_degree_le_two
    (show U.degree ≤ 2 by rw [degree_eq_natDegree hu.ne_zero,hdeg]; norm_num)
  rw [show U.coeff 2=1 by rw [← hdeg,hu.coeff_natDegree], map_one, one_mul] at hp
  have h := congrArg (aeval theta) hp
  rw [map_add,map_add,map_pow,map_mul,aeval_X,aeval_C,aeval_C] at h
  rw [h,hi,hj,theta]
  field_simp [a_ne]
  ring

theorem clear_curve {U V : ℚ[X]} (hg : CD.Good U V) (he : U ∣ V^2+CD.A*V-X^5) :
    ∃ (y : 𝓞 K) (b : K) (p q r : ℤ), y ≠ 0 ∧ IsSquare (Algebra.norm ℤ y) ∧
      2 ∣ y-((p:𝓞 K)+q*A^2+r*A^4) ∧ p % 2 = 1 ∧ (y:K)=b^2*aeval theta U := by
  obtain ⟨hu,hdeg,hpd,_⟩ := hg
  obtain ⟨hn,hs⟩ := norm_square hu hdeg he
  have hpu : CD.PD 0 U := by simpa using hpd.integral.add (CD.PD.xp 2)
  obtain ⟨m,i,j,hm,hi,hj⟩ := clear_coeff (hpu 1) (hpu 0)
  let p := 25*m^2
  let q := 50*m^2-5*i
  let r := 25*m^2-5*i+j
  let y : 𝓞 K := (p:𝓞 K)+q*A^2+r*A^4
  let b : K := (m:K)*a^2
  have hy : (y:K) = b^2*aeval theta U := by
    change algebraMap (𝓞 K) K y = _
    unfold y p q r
    simp only [map_add,map_mul,map_pow,map_intCast]
    push_cast
    exact clear_eval hu hdeg hi hj
  refine ⟨y,b,p,q,r,?_,?_,by rw [sub_self]; exact dvd_zero _,?_,hy⟩
  · have hb : b ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) (pow_ne_zero 2 a_ne)
    intro hz
    rw [hz] at hy
    exact (mul_ne_zero (pow_ne_zero 2 hb) hn) hy.symm
  · rw [← Rat.isSquare_intCast_iff]
    change IsSquare (algebraMap ℤ ℚ (Algebra.norm ℤ y))
    rw [← Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ (nonZeroDivisors ℤ)]
    change IsSquare (Algebra.norm ℚ (y:K))
    rw [hy,map_mul,map_pow]
    exact (IsSquare.sq _).mul hs
  · unfold p
    rw [Int.mul_emod,sq,Int.mul_emod m,hm]
    decide

end LargeFifteen.Quintic
end

/- QFinish -/
section
namespace LargeFifteen.Quintic
open NumberField Polynomial Algebra

/-- Eliminate the unit in the quintic field after testing all finite places.
The square root gives a polynomial representative modulo the curve polynomial. -/
theorem global_square (U V : ℚ[X]) (hg : CD.Good U V)
    (he : U ∣ V^2 + CD.A*V - X^5) : ∃ B : ℚ[X], CD.F ∣ B^2-U := by
  obtain ⟨y,b,p,q,r,hy,hn,hm,hp,hy'⟩ := clear_curve hg he
  have H (d : 𝓞 K) (hd : Prime d) : Even (multiplicity d y) := by
    by_cases h : d ∣ 2 ∨ d ∣ 5
    · exact even_bad hy hn hd h
    exact even_good hg.1 hg.2.1 he hy hy' hd (not_or.mp h).1 (not_or.mp h).2
  obtain ⟨u,z,hu,hz⟩ := associated_square hy H
  have hnonneg : 0 ≤ Algebra.norm ℤ y := by
    obtain ⟨t,ht⟩ := hn
    rw [ht]
    exact mul_self_nonneg _
  obtain ⟨w,hw⟩ := eliminate_unit hu hz hm hp hnonneg
  apply poly_square U
  have hbn : b ≠ 0 := by
    intro hb
    have hny : (y:K) ≠ 0 := by exact_mod_cast hy
    exact hny (by rw [hy',hb]; ring)
  refine ⟨(w:K)/b,?_⟩
  have h : (y:K)=(w:K)*(w:K) := by rw [hw]; rfl
  rw [hy'] at h
  field_simp
  linear_combination h

end LargeFifteen.Quintic
end

/- FctCube15 -/
section
theorem SquareLarge.fifteen : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    cut 3 15) := by
  dsimp only
  intro x y z hx _hy hz _hxy _hxz hyz he
  exfalso
  rcases LargeFifteen.signed hx hz hyz he with ⟨s,t,σ,h,u,ha⟩|⟨s,t,u,hc⟩
  · exact LargeFifteen.excludeAB ha
  · exact LargeFifteen.excludeCDSquare LargeFifteen.Quintic.irr_curve
      LargeFifteen.Quintic.global_square hc
end
