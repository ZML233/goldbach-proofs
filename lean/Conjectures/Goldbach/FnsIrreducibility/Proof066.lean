import Conjectures.Goldbach.FnsIrreducibility.Proof065
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

/- Adapted from Goldbach-Proofs, FctCube9 cubic field arguments for the discriminant −44 model. -/
section
open Polynomial Algebra NumberField Module
namespace FNSBridge.Cubic11
set_option maxHeartbeats 1200000 in

theorem eleven_adjoin {x : K} (hx : IsIntegral ℤ x) :
    (11:ℤ) • x ∈ adjoin ℤ ({a}:Set K) := by
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) (integral_b
    (show pb.gen^3-2*pb.gen^2+2*pb.gen-2=0 from a_relation)) hx
  rw [discr_power,pb_gen] at h1
  have h2 : (2:ℤ)^2 • ((11:ℤ) • x) ∈ adjoin ℤ ({a}:Set K) := by
    rw [show (2:ℤ)^2 • ((11:ℤ) • x) = -((-44:ℚ) • x) by
      rw [← mul_smul,zsmul_eq_mul,Algebra.smul_def]
      norm_num]
    exact neg_mem h1
  refine mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pb)
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2:ℤ).natAbs))
    (integral_b a_relation) (hx.smul (11:ℤ)) h2 ?_
  rw [pb_gen,minpoly_b a_relation]
  exact eisenstein_F
set_option maxHeartbeats 1200000 in

private theorem nil_mod : ∀ u v w : ZMod 11,
    u^2+4*v*w+4*w^2=0 → 2*u*v-4*v*w-2*w^2=0 →
    2*u*w+v^2+4*v*w+2*w^2=0 → u+w=0 ∧ v+4*w=0 := by decide +kernel
set_option maxHeartbeats 1200000 in

theorem exposed (y : 𝓞 K) : ∃ p q r : ℤ, 11*y=(p:𝓞 K)+q*A+r*A^2 := by
  obtain ⟨p,q,r,he⟩ := adjoinCoordinates a_relation (eleven_adjoin y.isIntegral_coe)
  rw [zsmul_eq_mul,Int.cast_ofNat] at he
  refine ⟨p,q,r,RingOfIntegers.coe_injective ?_⟩
  simp only [map_add,map_pow,map_mul,map_intCast,map_ofNat]
  exact he
set_option maxHeartbeats 1200000 in

theorem integralCoordinates (y : 𝓞 K) : ∃ p q r : ℤ, y=(p:𝓞 K)+q*A+r*A^2 := by
  obtain ⟨u,v,w,h⟩ := exposed y
  obtain ⟨x,z,t,g⟩ := exposed (y^2)
  have hc := coordinates_unique A_relation
    (p:=u^2+4*v*w+4*w^2-11*x) (q:=2*u*v-4*v*w-2*w^2-11*z)
    (r:=2*u*w+v^2+4*v*w+2*w^2-11*t) (by
      push_cast
      linear_combination -(11*y+((u:𝓞 K)+v*A+w*A^2))*h + 11*g -
        (2*v*w+(A+2)*w^2)*A_relation)
  have ho := nil_mod u v w
  obtain ⟨h1,h2,h3⟩ := hc
  have cast (m : ℤ) (hm : m=0) : (m:ZMod 11)=0 := by rw [hm,Int.cast_zero]
  have c1 := cast _ h1
  have c2 := cast _ h2
  have c3 := cast _ h3
  push_cast at c1 c2 c3
  simp only [show (11:ZMod 11)=0 by decide,zero_mul,sub_zero] at c1 c2 c3
  obtain ⟨e1,e2⟩ := ho c1 c2 c3
  obtain ⟨i,hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u+w) 11).mp (by push_cast;exact e1)
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v+4*w) 11).mp (by push_cast;exact e2)
  norm_num at hi hj
  have hh : 11*(y-i-j*A) = ((-w:ℤ):𝓞 K)+((-4*w:ℤ):𝓞 K)*A+w*A^2 := by
    rw [show u=11*i-w by omega,show v=11*j-4*w by omega] at h
    push_cast at h ⊢
    linear_combination h
  have hn := congrArg (Algebra.norm ℤ) hh
  rw [map_mul,norm_z,show Algebra.norm ℤ (11:𝓞 K) = 1331 by
    simpa [RingOfIntegers.rank,degree] using (Algebra.norm_natCast (S:=𝓞 K) ℤ 11)] at hn
  unfold N at hn
  have hd : (11:ℤ) ∣ w^3 := by
    refine ⟨-Algebra.norm ℤ (y-i-j*A),?_⟩
    apply mul_left_cancel₀ (by decide : (121:ℤ) ≠ 0)
    linear_combination hn
  obtain ⟨k,hk⟩ := (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (11:ℤ).natAbs)).dvd_of_dvd_pow hd
  refine ⟨i-k,j-4*k,k,mul_left_cancel₀ (by norm_num : (11:𝓞 K) ≠ 0) ?_⟩
  rw [h,show u=11*(i-k) by omega,show v=11*(j-4*k) by omega,hk]
  push_cast
  ring
set_option maxHeartbeats 1200000 in

theorem in_adjoin {x : K} (hx : IsIntegral ℤ x) : x ∈ adjoin ℤ ({a}:Set K) := by
  obtain ⟨u,v,w,h⟩ := integralCoordinates ⟨x,hx⟩
  have e : x=(u:K)+v*a+w*a^2 := by
    have hi := congrArg (algebraMap (𝓞 K) K) h
    simp only [map_add,map_pow,map_mul,map_intCast] at hi
    exact hi
  rw [e]
  have hA : a ∈ adjoin ℤ ({a}:Set K) := subset_adjoin (Set.mem_singleton _)
  exact add_mem (add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) hA))
    (mul_mem (intCast_mem _ _) (pow_mem hA 2))
set_option maxHeartbeats 1200000 in

theorem discr_K : NumberField.discr K = -44 := by
  have hi : IsIntegral ℤ pb.gen := integral_b a_relation
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  apply Int.cast_injective (α:=ℚ)
  rw [NumberField.coe_discr]
  convert (Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K
    (b:=integralBasis K) (b':=pb.basis) ?_ ?_).trans discr_power using 1
  · norm_num
  · intro i j
    rw [Basis.toMatrix_apply,pb.basis_eq_pow]
    let y : 𝓞 K := ⟨pb.gen^j.val,hi.pow j.val⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K y) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  · intro i j
    rw [Basis.toMatrix_apply,NumberField.integralBasis_apply]
    have had := in_adjoin (RingOfIntegers.basis K j).isIntegral_coe
    rw [Algebra.adjoin_singleton_eq_range_aeval] at had
    obtain ⟨P,hP⟩ := had
    change aeval pb.gen P = _ at hP
    rw [← hP,aeval_eq_sum_range,map_sum,Finset.sum_apply']
    refine IsIntegral.sum _ fun n _ => ?_
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply ℤ ℚ K,← Algebra.smul_def,
      map_smul,algebraMap_smul]
    exact (PowerBasis.repr_gen_pow_isIntegral hi hmin _ _).smul _

end FNSBridge.Cubic11
end

/- Adapted from Goldbach-Proofs, FctCube9 cubic field arguments for the discriminant −44 model. -/
section
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
namespace FNSBridge.Cubic11

theorem complex_places : nrComplexPlaces K=1 := by
  have h := NumberField.sign_discr K
  rw [discr_K] at h
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  have hc' : nrComplexPlaces K = 0 ∨ nrComplexPlaces K = 1 := by omega
  rcases hc' with hh|hh
  · rw [hh,show (-44:ℤ).sign = -1 by decide] at h; norm_num at h
  · exact hh

theorem real_places : nrRealPlaces K=1 := by
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  rw [complex_places] at hc; omega

theorem minkowski_bound :
    (4/π)^1 * ((Nat.factorial 3:ℝ) / (3:ℝ)^3 * Real.sqrt |((-44:ℤ):ℝ)|) < 2 := by
  have hs : Real.sqrt 44 < 27/4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  norm_num [Nat.factorial]
  rw [div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
  linarith only [Real.pi_gt_three,hs]

theorem cubic_pid : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hN
  rw [degree,complex_places,discr_K] at hN
  have h : (Ideal.absNorm (I:Ideal (𝓞 K)) : ℝ) < 2 := hN.trans_lt minkowski_bound
  have h' : Ideal.absNorm (I:Ideal (𝓞 K)) < 2 := by exact_mod_cast h
  have h0 : Ideal.absNorm (I:Ideal (𝓞 K)) ≠ 0 := by
    rw [Ne,Ideal.absNorm_eq_zero_iff]; exact nonZeroDivisors.ne_zero I.prop
  have h1 : Ideal.absNorm (I:Ideal (𝓞 K)) ≠ 1 := by
    rw [Ne,Ideal.absNorm_eq_one_iff]; exact hI.ne_top
  omega

noncomputable def e : 𝓞 K := A-1
theorem norm_e : Algebra.norm ℤ e = 1 := by
  rw [show e = ((-1:ℤ):𝓞 K)+(1:ℤ)*A+(0:ℤ)*A^2 by unfold e;push_cast;ring,norm_z]
  decide

theorem e_unit : IsUnit e := by
  refine ⟨⟨e,A^2-A+1,?_,?_⟩,rfl⟩ <;> unfold e <;> linear_combination A_relation

end FNSBridge.Cubic11
end

/- Adapted from Goldbach-Proofs, FctCube9 cubic field arguments for the discriminant −44 model. -/
section
open NumberField NumberField.InfinitePlace Module
namespace FNSBridge.Cubic11
set_option maxHeartbeats 650000 in

theorem no_twist {u v w : ℤ} (h : ¬ 2 ∣ u+v) (t : 𝓞 K) :
    (u:𝓞 K)+v*A+w*A^2 ≠ e*t^2 := by
  obtain ⟨x,y,z,rfl⟩ := integralCoordinates t
  intro ht
  unfold e at ht
  have hc := coordinates_unique A_relation
    (p:=u-(-x^2+4*x*z+2*y^2+4*y*z)) (q:=v-(x^2-2*x*y-4*x*z-2*y^2+2*z^2))
    (r:=w-(2*x*y+2*x*z+y^2)) (by
      push_cast
      linear_combination ht+(A^2*z^2+A*(2*y*z+z^2)+2*x*z+y^2+2*y*z)*A_relation)
  apply h
  refine ⟨2*y*z-x*y+z^2,?_⟩
  linear_combination hc.1 + hc.2.1
set_option maxHeartbeats 650000 in

theorem not_e_inv_sq (x : 𝓞 K) : e*x^2 ≠ 1 := by
  simpa using (no_twist (u:=1) (v:=0) (w:=0) (by decide) x).symm
set_option maxHeartbeats 650000 in

theorem not_e_sq (x : 𝓞 K) : e ≠ x^2 := by
  intro h
  have he := e_unit
  rw [h, sq] at he
  obtain ⟨v,hv⟩ := isUnit_of_mul_isUnit_left he
  apply not_e_inv_sq (↑(v⁻¹) : 𝓞 K)
  rw [h,← hv,← mul_pow,Units.mul_inv,one_pow]
set_option maxHeartbeats 650000 in

theorem unit_rank : NumberField.Units.rank K = 1 := by
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,real_places,complex_places]
set_option maxHeartbeats 650000 in

noncomputable def idx : Fin (NumberField.Units.rank K) := ⟨0,by rw [unit_rank]; decide⟩
set_option maxHeartbeats 650000 in
noncomputable def g := NumberField.Units.fundSystem K idx
set_option maxHeartbeats 650000 in

theorem unit_powers (x : (𝓞 K)ˣ) : ∃ n : ℤ, x = g^n ∨ x = -(g^n) := by
  obtain ⟨⟨z,f⟩,h,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  refine ⟨f idx,?_⟩
  have ho : Odd (finrank ℚ K) := by rw [degree]; exact ⟨1,rfl⟩
  have hp : (∏ i, NumberField.Units.fundSystem K i ^ f i) = g ^ f idx := by
    rw [Finset.prod_eq_single idx]
    · rfl
    · intro i _ hi
      exact (hi (Fin.ext (by have h := i.isLt.trans_eq unit_rank; change i.val=0; omega))).elim
    · simp
  change x = (z : (𝓞 K)ˣ) * ∏ i, NumberField.Units.fundSystem K i ^ f i at h
  rw [hp] at h
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank ho z with hz|hz
  · left; simpa only [hz,one_mul] using h
  · right; simpa only [hz,neg_one_mul] using h
set_option maxHeartbeats 650000 in

theorem norm_neg (x : 𝓞 K) : Algebra.norm ℤ (-x) = -Algebra.norm ℤ x := by
  have h1 : Algebra.norm ℤ (-1:𝓞 K)= -1 := by
    rw [show (-1:𝓞 K)=algebraMap ℤ (𝓞 K) (-1) by simp,Algebra.norm_algebraMap,
      RingOfIntegers.rank,degree]
    norm_num
  rw [← neg_one_mul x,map_mul,h1,neg_one_mul]
set_option maxHeartbeats 650000 in

theorem strip_sign {x y : 𝓞 K} (hx : 0 < Algebra.norm ℤ x) (hy : 0 ≤ Algebra.norm ℤ y)
    (h : x=y ∨ x= -y) : x=y := by
  rcases h with h|h
  · exact h
  · rw [h,norm_neg] at hx; omega
set_option maxHeartbeats 650000 in

theorem unit_pow_even {x : (𝓞 K)ˣ} {n : ℤ} (hx : 0 < Algebra.norm ℤ (x:𝓞 K))
    (h : x=g^n ∨ x= -(g^n)) (hn : n % 2 = 0) :
    (x:𝓞 K) = (↑(g^(n/2)) : 𝓞 K)^2 := by
  refine strip_sign hx (by rw [map_pow]; exact sq_nonneg _) ?_
  have he : g^n = (g^(n/2))^2 := by
    rw [sq,← zpow_add,show n/2+n/2=n by omega]
  rw [he] at h
  rcases h with h|h
  · left; simp [h]
  · right; simp [h]
set_option maxHeartbeats 650000 in

theorem unit_cases (x : 𝓞 K) (hu : IsUnit x) (hx : 0 < Algebra.norm ℤ x) :
    (∃ z : 𝓞 K, x=z^2) ∨ (∃ z : 𝓞 K, x=e*z^2) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨n,h⟩ := unit_powers u
  by_cases hn : n % 2 = 0
  · exact .inl ⟨_,unit_pow_even hx h hn⟩
  right
  obtain ⟨v,hv⟩ := e_unit
  obtain ⟨m,h'⟩ := unit_powers v
  have hm : m % 2 ≠ 0 := by
    intro hm
    apply not_e_sq ((g^(m/2)): (𝓞 K)ˣ)
    exact hv.symm.trans (unit_pow_even (by rw [hv,norm_e]; decide) h' hm)
  let k := (n-m)/2
  have he : g^n=g^m*(g^k)^2 := by
    rw [sq,← zpow_add,← zpow_add,show m+(k+k)=n by unfold k; omega]
  refine ⟨↑(g^k),strip_sign hx (by rw [map_mul,map_pow,norm_e,one_mul]; exact sq_nonneg _) ?_⟩
  rw [← hv]
  rw [he] at h
  rcases h with h|h <;> rcases h' with h'|h' <;> simp [h,h']

end FNSBridge.Cubic11
end
