import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeADual

/- RelDProjBasic -/
section
/-!
# Detecting principal coefficients in a transverse chart

Clear a common denominator, pass to coordinates on a selected face, and
test a normal coefficient. In a free direction, retain the highest degree
of the remaining denominator. Both operations preserve leading coefficients.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

section

variable {I : Type} [Fintype I] (U : Finset I)

theorem remove_coeff (p : Pol 2 I) (m : I →₀ ℕ) :
    (Forms.remove U p).coeff m = if ∀ i ∈ U, m i = 0 then p.coeff m else 0 := by
  have he : p = ∑ u ∈ p.support, p.coeff u • multi X u := by simpa using sub_as_sum X p
  have h (u : I →₀ ℕ) :
      Forms.remove U (multi (X (R:=ℂ_[2])) u) =
        if ∀ i ∈ U, u i = 0 then multi X u else 0 := by
    split
    · next hu => exact remove_multi _ _ hu
    next hu =>
      push Not at hu
      obtain ⟨i,hi,hz⟩ := hu
      rw [remove,multi_subst]
      exact prod_eq_zero (mem_univ i) (by simp [hi,zero_pow hz])
  by_cases hm : m ∈ p.support
  · conv_lhs => rw [he,map_sum,coeff_sum,sum_eq_single_of_mem m hm (by
      intro i _ hi
      rw [map_smul,h,coeff_smul]
      split
      · rw [multi_X,show expn (i : I → ℕ) = i from Finsupp.equivFunOnFinite.symm_apply_apply i,
        coeff_monomial,ite_eq_right hi,smul_zero]
      simp)]
    rw [map_smul,h]
    split <;> simp [multi_X,coeff_monomial,expn]
  conv_lhs => rw [he,map_sum,coeff_sum,sum_eq_zero (by
    intro i hi
    have hne : i ≠ m := fun e => hm (e ▸ hi)
    rw [map_smul,h,coeff_smul]
    split
    · rw [multi_X,show expn (i : I → ℕ) = i from Finsupp.equivFunOnFinite.symm_apply_apply i,
      coeff_monomial,ite_eq_right hne,smul_zero]
    simp)]
  simp [notMem_support_iff.mp hm]

theorem remove_degree {p : Pol 2 I} (hp : Tame p 1 1) {j : I} (hj : j ∉ U) :
    (Forms.remove U p).degreeOf j = p.degreeOf j := by
  apply le_antisymm
  · apply degreeOf_le_iff.mpr
    intro m hm
    rw [mem_support_iff,remove_coeff] at hm
    split at hm
    · exact degreeOf_le_iff.mp le_rfl m (mem_support_iff.mpr hm)
    contradiction
  apply degreeOf_le_iff.mpr
  intro m hm
  by_cases h : m j = 0
  · rw [h];exact Nat.zero_le _
  have hz : ∀ i ∈ U, m i = 0 := by
    intro i hi
    have he := hp.order hm
    rw [Finsupp.degree_eq_sum] at he
    have hne : i ≠ j := fun e => hj (e ▸ hi)
    have hl : m i + m j ≤ ∑ k, m k := by
      simpa only [sum_pair hne] using
        sum_le_sum_of_subset (f:=fun k => m k) (subset_univ ({i,j} : Finset I))
    omega
  exact degreeOf_le_iff.mp le_rfl m
    (mem_support_iff.mpr (by rw [remove_coeff,ite_eq_left hz]; exact mem_support_iff.mp hm))

end

namespace Family
variable (A : Family n K N) (s : A.FaceT)

def normal := s.val.image (A.chart s).place

theorem normal_eq : A.normal s = (A.axes s).image some := by
  rw [normal,axes,image_image]
  exact image_congr (fun j hj => (A.chart s).place_eq j hj)

theorem normal_t : none ∉ A.normal s := by simp [normal_eq]

theorem normal_free {r : Fin n} (hr : s.val.card ≤ r.val) : some r ∉ A.normal s := by
  rw [normal_eq]
  intro h
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  have h' := ((A.chart s).front j).mp hj
  exact not_lt.mpr hr ((Option.some.inj he) ▸ h')

theorem axis_place {j : Fin K} (hj : j ∈ s.val) :
    (A.chart s).place j ∈ A.normal s := mem_image_of_mem _ hj

theorem back_L {j : Fin K} (hj : j ∈ s.val) :
    bind₁ (A.chart s).back (A.L j) = X ((A.chart s).place j) := by
  rw [L,← (A.chart s).corr j hj,(A.chart s).right]

theorem back_ne (g : RingPoly n) (hg : g ≠ 0) : bind₁ (A.chart s).back g ≠ 0 := by
  intro h
  have he := congrArg (bind₁ (A.chart s).L) h
  rw [bind₁_bind₁,map_zero] at he
  have he' : (fun i => bind₁ (A.chart s).L ((A.chart s).back i)) = X :=
    funext (A.chart s).left
  rw [he',bind₁_X_left] at he
  exact hg he

theorem L_ne (j : Fin K) : A.L j ≠ 0 := by
  have hs : admissible n A.β ∅ := ⟨by simp,by simp⟩
  let z : A.FaceT := ⟨∅,hs⟩
  have h := (A.chart z).outer j (notMem_empty _)
  intro he
  change eqn n A.β A.u j = 0 at he
  rw [he,map_zero,map_zero] at h
  exact h rfl

theorem multi_ne (d : Fin K → ℕ) : put (multi A.L d) ≠ 0 :=
  put_ne (multi_nonzero A.L_ne d)

theorem back_tame (j : Fin K) : Tame (bind₁ (A.chart s).back (A.L j)) 1 1 :=
  Tame.subst (A.chart s).rev (A.linear_tame j)

theorem back_base : bind₁ (A.chart s).back (A.base.atVar (none : Var n)) =
    A.base.atVar (none : Var n) := by
  simp only [MonicBase.atVar,Polynomial.aeval_eq_sum_range,map_sum,map_smul,map_pow,
    bind₁_X_right,(A.chart s).tb]

theorem remove_base : Forms.remove (A.normal s) (A.base.atVar (none : Var n)) =
    A.base.atVar (none : Var n) := by
  simp only [MonicBase.atVar,Polynomial.aeval_eq_sum_range,map_sum,map_smul,map_pow,
    Forms.remove,bind₁_X_right,ite_eq_right (A.normal_t s)]

theorem base_degree (r : Fin n) :
    (A.base.atVar (none : Var n)).degreeOf (some r) = 0 := by
  rw [MonicBase.atVar,Polynomial.aeval_eq_sum_range]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [smul_eq_C_mul]
  exact (degreeOf_C_mul_le ..).trans (by rw [degreeOf_X_pow_of_ne _ (by simp)])

def inside (s : A.FaceT) (d : Fin K → ℕ) (i : Var n) : ℕ :=
  if i ∈ A.normal s then d ((A.chart s).orig i) else 0

theorem inside_at (d : Fin K → ℕ) {j : Fin K} (hj : j ∈ s.val) :
    A.inside s d ((A.chart s).place j) = d j := by
  rw [inside,ite_eq_left (A.axis_place s hj),(A.chart s).valid j hj]

def outside (d : Fin K → ℕ) : RingPoly n :=
  ∏ j ∈ s.valᶜ, (bind₁ (A.chart s).back (A.L j)) ^ d j

theorem back_den (d : Fin K → ℕ) :
    bind₁ (A.chart s).back (multi A.L d) = multi X (A.inside s d) * A.outside s d := by
  rw [multi,← prod_mul_prod_compl s.val,map_mul,map_prod,map_prod,outside,multi,
    ← prod_subset (subset_univ (A.normal s)) (f:=fun i => (X i : RingPoly n) ^ A.inside s d i)
      (fun i _ hi => by rw [inside,ite_eq_right hi,pow_zero])]
  rw [normal,prod_image (A.chart s).mono.injOn]
  congr 1
  exact prod_congr rfl fun j hj => by rw [map_pow,back_L _ _ hj,inside_at _ _ _ hj]
  exact prod_congr rfl fun _ _ => map_pow _ _ _

theorem outside_ne (d : Fin K → ℕ) :
    Forms.remove (A.normal s) (A.outside s d) ≠ 0 := by
  rw [outside,map_prod]
  refine prod_ne_zero_iff.mpr fun j hj => ?_
  rw [map_pow]
  exact pow_ne_zero _ ((A.chart s).outer j (mem_compl.mp hj))

theorem back_degree (d : Fin K → ℕ) {r : Fin n} (hr : s.val.card ≤ r.val) :
    (Forms.remove (A.normal s) (A.outside s d)).degreeOf (some r) =
      (bind₁ (A.chart s).back (multi A.L d)).degreeOf (some r) := by
  rw [back_den,degreeOf_mul_eq (multi_nonzero (fun _ => X_ne_zero _) _)
    (fun h => A.outside_ne s d (by rw [h,map_zero]))]
  have hz : (multi X (A.inside s d) : RingPoly n).degreeOf (some r) = 0 := by
    rw [multi]
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_prod_le _ _ _).trans (sum_nonpos fun i _ => ?_)
    by_cases he : some r = i
    · subst i
      simp [inside,A.normal_free s hr]
    rw [degreeOf_X_pow_of_ne _ he]
  rw [hz,zero_add,outside,map_prod,
    degreeOf_prod_eq _ _ (fun j hj => by
      rw [map_pow]; exact pow_ne_zero _ ((A.chart s).outer j (mem_compl.mp hj))),
    degreeOf_prod_eq _ _ (fun j _ => pow_ne_zero _ (A.back_ne s _ (A.L_ne j)))]
  refine sum_congr rfl fun j hj => ?_
  have hn : Forms.remove (A.normal s) (bind₁ (A.chart s).back (A.L j)) ≠ 0 :=
    (A.chart s).outer j (mem_compl.mp hj)
  rw [map_pow,degreeOf_pow_eq _ _ _ hn,
    degreeOf_pow_eq _ _ _ (A.back_ne s _ (A.L_ne j)),
    remove_degree _ (A.back_tame s j) (A.normal_free s hr)]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDProjScan -/
section
/-!
A test of a normal coefficient after clearing denominators. Poles of
insufficient order and terms proper in the first free variable give zero.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)
variable (s : A.FaceT) (e : Index (Var n))

def unwrap (n : ℕ) : Rat n →ₗ[ℂ_[2]] RingPoly n :=
  ((@put 2 _ (Var n)).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr put_inj)).choose

theorem unwrap_put (p : RingPoly n) : unwrap n (put p) = p :=
  DFunLike.congr_fun ((@put 2 _ (Var n)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr put_inj)).choose_spec p

def baseDen (k : ℕ) : RingPoly n := A.base.atVar none ^ k
def den (d : Fin K → ℕ) := multi A.L d

theorem back_den_ne (d : Fin K → ℕ) : bind₁ (A.chart s).back (A.den d) ≠ 0 :=
  A.back_ne s _ (multi_nonzero A.L_ne d)

theorem baseDen_ne (k : ℕ) : A.baseDen k ≠ 0 := pow_ne_zero _ (A.base.atVar_ne _)

theorem baseDen_back (k : ℕ) : bind₁ (A.chart s).back (A.baseDen k) = A.baseDen k := by
  rw [baseDen,map_pow,A.back_base]

theorem baseDen_remove (k : ℕ) : Forms.remove (A.normal s) (A.baseDen k) = A.baseDen k := by
  rw [baseDen,map_pow,A.remove_base]

theorem baseDen_degree (k : ℕ) (r : Fin n) : (A.baseDen k).degreeOf (some r) = 0 := by
  rw [baseDen,degreeOf_pow_eq _ _ _ (A.base.atVar_ne _),A.base_degree,mul_zero]

def fraction (p : RingPoly n) (k : ℕ) (d : Fin K → ℕ) : Rat n :=
  put p / put (A.base.atVar (none : Var n)) ^ k / put (A.den d)

def pad (D : Fin K → ℕ) (m : ℕ) (p : RingPoly n) (k : ℕ) (d : Fin K → ℕ) :=
  A.den (D-d) * (A.baseDen (m-k) * p)

theorem pad_put {D d : Fin K → ℕ} {m k : ℕ} (hd : d ≤ D) (hk : k ≤ m) (p : RingPoly n) :
    put (A.pad D m p k d) =
      (put (A.den D) * put (A.baseDen m)) * A.fraction p k d := by
  have h₁ : A.den D = A.den (D-d) * A.den d := by
    rw [den,den,den,← multi_add,tsub_add_cancel_of_le hd]
  have h₂ : A.baseDen m = A.baseDen (m-k) * A.baseDen k := by
    rw [baseDen,baseDen,baseDen,← pow_add,Nat.sub_add_cancel hk]
  have hE := A.base.put_ne (none : Var n)
  have hD : put (A.den d) ≠ 0 := A.multi_ne d
  rw [pad,h₁,h₂,fraction,map_mul,map_mul,map_mul,map_mul,show A.baseDen k = A.base.atVar none ^ k by rfl,map_pow]
  field_simp

def scan (D : Fin K → ℕ) (m : ℕ) (u : Var n →₀ ℕ) : Rat n →ₗ[ℂ_[2]] ℂ_[2] :=
  (lcoeff ℂ_[2] u).comp ((bind₁ (A.chart s).back).toLinearMap.comp
    ((unwrap n).comp (LinearMap.mulLeft ℂ_[2] (put (A.den D) * put (A.baseDen m)))))

theorem scan_apply {D d : Fin K → ℕ} {m k : ℕ} (hd : d ≤ D) (hk : k ≤ m)
    (p : RingPoly n) (u : Var n →₀ ℕ) :
    A.scan s D m u (A.fraction p k d) =
      (bind₁ (A.chart s).back (A.pad D m p k d)).coeff u := by
  change (bind₁ (A.chart s).back (unwrap n
    ((put (A.den D) * put (A.baseDen m)) * A.fraction p k d))).coeff u = _
  rw [← A.pad_put hd hk,unwrap_put]

def spot (D : Fin K → ℕ) (u : Var n →₀ ℕ) : Prop :=
  (∀ i ∈ s.val, u (some ((A.chart s).pl i)) + (e (some ((A.chart s).pl i)) + 1) = D i) ∧
  (∀ r : Fin n, r.val = s.val.card →
    (bind₁ (A.chart s).back (A.den D)).degreeOf (some r) ≤ u (some r))

theorem pad_miss {D d : Fin K → ℕ} {m k : ℕ} (hd : d ≤ D) (hk : k ≤ m)
    (p : RingPoly n) {u : Var n →₀ ℕ} (hu : A.spot s e D u)
    (hm : ∃ i ∈ s.val, d i ≤ e (some ((A.chart s).pl i))) :
    A.scan s D m u (A.fraction p k d) = 0 := by
  obtain ⟨i,hi,hdi⟩ := hm
  rw [A.scan_apply s hd hk,pad,map_mul,den,A.back_den]
  have hq := hu.1 i hi
  rw [← (A.chart s).place_eq i hi] at hdi hq
  refine coeff_vanish (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (multi_dvd X (A.inside s (D-d)) ((A.chart s).place i)) _) _) ?_
  rw [A.inside_at s _ hi,Pi.sub_apply]
  omega

theorem degree_dom {D d : Fin K → ℕ} (hd : d ≤ D)
    {r : Fin n} (hr : r.val = s.val.card) {j : Fin K} (hj : d j ≠ 0)
    (hf : A.β j ∉ s.val.image A.β) :
    (bind₁ (A.chart s).back (A.den (D-d))).degreeOf (some r) <
      (bind₁ (A.chart s).back (A.den D)).degreeOf (some r) := by
  have h₁ : A.den D = A.den (D-d) * A.den d := by
    rw [den,den,den,← multi_add,tsub_add_cancel_of_le hd]
  rw [h₁,map_mul,degreeOf_mul_eq (A.back_den_ne s _) (A.back_den_ne s _)]
  apply Nat.lt_add_of_pos_right
  simp only [den,multi,map_prod,map_pow]
  rw [degreeOf_prod_eq _ _ (fun i _ => pow_ne_zero _ (A.back_ne s _ (A.L_ne i)))]
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun i =>
    ((bind₁ (A.chart s).back (A.L i)) ^ d i).degreeOf (some r))
    (fun _ _ => Nat.zero_le _) (mem_univ j))
  rw [degreeOf_pow_eq _ _ _ (A.back_ne s _ (A.L_ne j)),A.degree_fresh s r hr j hf,mul_one]
  exact Nat.pos_of_ne_zero hj

theorem pad_proper {D d : Fin K → ℕ} {m k : ℕ} (hd : d ≤ D) (hk : k ≤ m)
    (p : RingPoly n) {u : Var n →₀ ℕ} (hu : A.spot s e D u)
    (hp : ∃ r : Fin n, r.val = s.val.card ∧ ∃ j,
      d j ≠ 0 ∧ A.β j ∉ s.val.image A.β ∧ (bind₁ (A.chart s).back p).degreeOf (some r) = 0) :
    A.scan s D m u (A.fraction p k d) = 0 := by
  obtain ⟨r,hr,j,hj,hf,hp⟩ := hp
  rw [A.scan_apply s hd hk,pad,map_mul,map_mul,A.baseDen_back]
  by_contra hn
  have he := (degreeOf_le_iff.mp (degreeOf_mul_le (some r) _ _) u (mem_support_iff.mpr hn))
  have hb := degreeOf_mul_le (some r) (A.baseDen (m-k)) (bind₁ (A.chart s).back p)
  rw [A.baseDen_degree,hp] at hb
  have hlt := A.degree_dom s hd hr hj hf
  have hh := hu.2 r hr
  omega

theorem scan_invisible {z : Rat n} (hz : z ∈ A.invisible s e) :
    ∃ (d : Fin K → ℕ) (k : ℕ), ∀ D, d ≤ D → ∀ m, k ≤ m →
      ∀ u, A.spot s e D u → A.scan s D m u z = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,k,d,rfl,h⟩ := hx
    refine ⟨d,k,fun _ hd _ hk _ hu => ?_⟩
    exact h.elim (A.pad_miss s e hd hk p hu) (A.pad_proper s e hd hk p hu)
  | zero => exact ⟨0,0,fun _ _ _ _ _ _ => map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨d,k,hx⟩ := hx
    obtain ⟨d',k',hy⟩ := hy
    refine ⟨d ⊔ d',max k k',fun D hD m hm u hu => ?_⟩
    rw [map_add,hx D (le_trans le_sup_left hD) m (le_trans (le_max_left ..) hm) u hu,
      hy D (le_trans le_sup_right hD) m (le_trans (le_max_right ..) hm) u hu,add_zero]
  | smul c x _ hx =>
    obtain ⟨d,k,hx⟩ := hx
    refine ⟨d,k,fun D hD m hm u hu => ?_⟩
    rw [map_smul,hx D hD m hm u hu,smul_zero]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDProjTop -/
section
/-!
After clearing denominators the highest coefficient of the first free
variable detects a nonzero numerator with no normal variables.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)
variable (s : A.FaceT) (e : Index (Var n))

theorem pick_spot {G : RingPoly n} (hG : Forms.remove (A.normal s) G ≠ 0)
    (D : Fin K → ℕ) (hd : A.pole s e ≤ D)
    (hdeg : ∀ i : Fin n, i.val = s.val.card →
      (bind₁ (A.chart s).back (A.den D)).degreeOf (some i) ≤
        (Forms.remove (A.normal s) G).degreeOf (some i)) :
    ∃ u, A.spot s e D u ∧ (multi X (A.inside s (D-A.pole s e)) * G).coeff u ≠ 0 := by
  let f := Forms.remove (A.normal s) G
  let j : Var n := if h : s.val.card < n then some ⟨s.val.card,h⟩ else none
  obtain ⟨m,hm,hmax⟩ := exists_max_image f.support (fun v => v j) (by
    exact nonempty_iff_ne_empty.mpr (fun h => hG (MvPolynomial.support_eq_empty.mp h)))
  have hJ : f.degreeOf j ≤ m j := degreeOf_le_iff.mpr hmax
  have hM : (Forms.remove (A.normal s) G).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [remove_coeff] at hM
  split at hM
  · next hz =>
      let v := A.inside s (D-A.pole s e)
      refine ⟨expn v + m,⟨?_,?_⟩,?_⟩
      · intro i hi
        rw [← (A.chart s).place_eq i hi,Finsupp.add_apply,expn_at,hz _ (A.axis_place s hi),add_zero,
          show v ((A.chart s).place i) = _ from A.inside_at s _ hi,Pi.sub_apply,
          (A.chart s).place_eq i hi]
        rw [← show A.pole s e i = e (some ((A.chart s).pl i)) + 1 from
          ite_eq_left hi,Nat.sub_add_cancel (hd i)]
      · intro r hr
        have hj : j = some r := by
          rw [show j = _ from dite_eq_left (show s.val.card < n from hr ▸ r.isLt)]
          exact congrArg some (Fin.ext hr.symm)
        rw [hj] at hJ
        rw [Finsupp.add_apply]
        exact (hdeg r hr).trans (hJ.trans (Nat.le_add_left ..))
      rw [multi_X,coeff_monomial_mul,one_mul]
      exact hM
  contradiction

theorem visible {p : RingPoly n} (hp : p ≠ 0)
    (hback : bind₁ (A.chart s).back p = p) (hr : Forms.remove (A.normal s) p = p)
    (k : ℕ) : A.fraction p k (A.pole s e) ∉ A.invisible s e := by
  intro h
  obtain ⟨d,m,h⟩ := A.scan_invisible s e h
  let D := A.pole s e ⊔ d
  let K' := max k m
  have hd : A.pole s e ≤ D := le_sup_left
  have hk : k ≤ K' := le_max_left ..
  have hsame : A.outside s (D-A.pole s e) = A.outside s D := by
    exact prod_congr rfl fun i hi => by rw [Pi.sub_apply,pole,ite_eq_right (mem_compl.mp hi),tsub_zero]
  let G := A.outside s D * (A.baseDen (K'-k) * p)
  have hrem : Forms.remove (A.normal s) G =
      Forms.remove (A.normal s) (A.outside s D) * (A.baseDen (K'-k) * p) := by
    dsimp only [G]
    rw [map_mul,map_mul,hr,A.baseDen_remove]
  have hn := mul_ne_zero (A.baseDen_ne (K'-k)) hp
  have hG : Forms.remove (A.normal s) G ≠ 0 := by
    rw [hrem]
    exact mul_ne_zero (A.outside_ne s D) hn
  have hdeg (i : Fin n) (hi : i.val = s.val.card) :
      (bind₁ (A.chart s).back (A.den D)).degreeOf (some i) ≤
        (Forms.remove (A.normal s) G).degreeOf (some i) := by
    rw [hrem,degreeOf_mul_eq (A.outside_ne s D) hn,A.back_degree s _ (le_of_eq hi.symm)]
    exact Nat.le_add_right ..
  obtain ⟨u,hu,hne⟩ := A.pick_spot s e hG D hd hdeg
  have he := h D le_sup_right K' (le_max_right ..) u hu
  rw [A.scan_apply s hd hk,pad,map_mul,map_mul,A.baseDen_back,hback,den,A.back_den,hsame,
    mul_assoc] at he
  exact hne he
end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDFibre -/
section
/-!
Scalar extension of a finite matrix to columns of any coefficient module.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

open Gysin

namespace Fibre

variable {I J L M N : Type} [Fintype I] [Fintype J]
variable [AddCommGroup M] [Module ℂ_[2] M] [AddCommGroup N] [Module ℂ_[2] N]

abbrev Mat (I J : Type) := (I → ℂ_[2]) →ₗ[ℂ_[2]] (J → ℂ_[2])

def act (F : Mat I J) : (I → M) →ₗ[ℂ_[2]] (J → M) where
  toFun x j := ∑ i, F (Pi.single i 1) j • x i
  map_add' x y := by funext j;simp only [Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' c x := by funext j;simp only [RingHom.id_apply,Pi.smul_apply,smul_sum,smul_comm c]

omit [Fintype J] in
theorem act_at (F : Mat I J) (x : I → M) (j : J) :
    act F x j = ∑ i, F (Pi.single i 1) j • x i := rfl

omit [Fintype J] in
theorem natural (F : Mat I J) (f : M →ₗ[ℂ_[2]] N) (x : I → M) (j : J) :
    f (act F x j) = act F (fun i => f (x i)) j := by
  simp only [act_at,map_sum,map_smul]

omit [Fintype J] in
theorem eval (F : Mat I J) (x : I → ℂ_[2]) : act F x = F x := by
  have he : x = ∑ i, x i • Pi.single i (1:ℂ_[2]) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  funext j
  conv_rhs => rw [he,map_sum,Finset.sum_apply]
  simp only [act_at,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

omit [Fintype J] in
theorem pair (F : Mat I J) (f : Module.Dual ℂ_[2] M) (x : I → M) (j : J) :
    f (act F x j) = F (fun i => f (x i)) j := by rw [natural,eval]

theorem test {x y : M} (h : ∀ f : Module.Dual ℂ_[2] M, f x = f y) : x = y := by
  apply sub_eq_zero.mp
  exact (Module.forall_dual_apply_eq_zero_iff ℂ_[2] _).mp (fun f => by rw [map_sub,h,sub_self])

theorem left (F : Mat I J) (G : Mat J I) (h : ∀ x, G (F x) = x) (x : I → M) :
    act G (act F x) = x := by
  funext i
  apply test
  intro f
  rw [pair]
  simp_rw [pair]
  rw [h]

theorem comp (F : Mat I J) (G : Mat J L) (x : I → M) :
    act G (act F x) = act (G.comp F) x := by
  funext i
  apply test
  intro f
  rw [pair,pair]
  simp_rw [pair]
  rfl

omit [Fintype J] in
theorem pure (F : Mat I J) (z : I → ℂ_[2]) (y : M) :
    act F (fun i => z i • y) = fun j => F z j • y := by
  funext j
  conv_rhs => rw [← eval F z]
  simp only [act_at,smul_smul,sum_smul,smul_eq_mul]

theorem pure_form {n : ℕ} (F : Module.End ℂ_[2] (Sheet 2 (Fin n))) (z : Sheet 2 (Fin n)) (y : M) :
    act F (simple z y) = simple (F z) y := pure F z y

theorem bounded (F : Mat I J) : TameMap (act (M:=Pol 2 L) F) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (∑ j, ∑ i, ‖F (Pi.single i 1) j‖)
  refine ⟨1,b,0,fun x n c hc hx j => ?_⟩
  rw [act_at,pow_zero,mul_one,one_mul]
  refine Tame.tsum _ _ (by positivity) (fun i _ => ((hx i).smul _).mono ?_ (Nat.le_add_right ..))
  apply mul_le_mul_of_nonneg_right _ hc
  exact (single_le_sum (f:=fun i => ‖F (Pi.single i 1) j‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans
    ((single_le_sum (f:=fun j => ∑ i, ‖F (Pi.single i 1) j‖)
      (fun _ _ => by positivity) (mem_univ j)).trans hb.le)

omit [Fintype J] in
theorem regular [Fintype L] (F : Mat I J) : Regular (act (M:=Dagger L) F) := by
  intro r
  let U : Stage I L r →L[ℂ_[2]] Stage J L r :=
    ContinuousLinearMap.pi (fun j => ∑ i, F (Pi.single i 1) j • ContinuousLinearMap.proj i)
  refine ⟨r,U,fun x => funext fun j => ?_⟩
  change toDag (U x j) = _
  rw [act_at]
  simp only [U,ContinuousLinearMap.pi_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,map_sum,map_smul]
  rfl

omit [Fintype J] in
theorem act_with (F : Mat I J) (x : I → M) (j : J) [DecidableEq I] :
    act F x j = ∑ i, F (Pi.single i 1) j • x i := by
  rw [act_at]
  refine sum_congr rfl fun i _ => ?_
  apply congrArg (fun v => F v j • x i)
  funext k
  by_cases hi : k = i <;> simp [Pi.single_apply,hi]

end Fibre
end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDProjGroup -/
section
/-!
Terms of equal pole orders on a given face form one coefficient of the
monic expansion, independent of the normal coordinates.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)

theorem sparse_coeff {B : Type} [Fintype B] (f : Poly B (Var n)) (a : B) (u : Index (Var n)) :
    sparse f (a,u) = (f a).coeff (expn u) := by
  suffices (Finsupp.lapply (a,u)).comp (sparse (I:=Var n) (A:=B)) =
      (lcoeff ℂ_[2] (expn u)).comp (LinearMap.proj a) from DFunLike.congr_fun this f
  apply by_columns
  intro b v
  rw [LinearMap.comp_apply,Finsupp.lapply_apply,sparse_atom,Finsupp.single_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,lcoeff_apply,atom_coefficient]
  simp only [Prod.mk.injEq,eq_comm (a:=b)]

variable (s : A.FaceT) (e : Index (Var n))

def numer (a : MonicBase.Tag N) (u : Index (Var n)) : RingPoly n :=
  multi X (MonicBase.idx none a (A.free s u))

theorem free_at (u : Index (Var n)) {i : Var n} (hi : i ∈ A.normal s) :
    A.free s u i = 0 := by rw [free,← A.normal_eq,ite_eq_left hi]

theorem free_away (u : Index (Var n)) {i : Var n} (hi : i ∉ A.normal s) :
    A.free s u i = u i := by rw [free,← A.normal_eq,ite_eq_right hi]

theorem idx_away {I : Type} (a : MonicBase.Tag N) (u : Index I) {i t : I} (hi : i ≠ t) :
    MonicBase.idx t a u i = u i := by cases a <;> simp [MonicBase.idx,hi]

theorem normal_idx (a : MonicBase.Tag N) (u : Index (Var n)) {i : Var n}
    (hi : i ∈ A.normal s) : MonicBase.idx none a (A.free s u) i = 0 := by
  have ht : i ≠ none := by rintro rfl;exact A.normal_t s hi
  exact (idx_away _ _ ht).trans (A.free_at s u hi)

theorem numer_remove (a : MonicBase.Tag N) (u : Index (Var n)) :
    Forms.remove (A.normal s) (A.numer s a u) = A.numer s a u :=
  remove_multi _ _ fun _ hi => A.normal_idx s a u hi

theorem numer_degree (a : MonicBase.Tag N) (u : Index (Var n)) (i : Fin n)
    (hi : i.val < s.val.card) : (A.numer s a u).degreeOf (some i) = 0 := by
  have h : some i ∈ A.normal s := by
    rw [A.normal_eq]
    exact mem_image_of_mem _ ((A.axes_iff s i).mpr hi)
  rw [numer,multi_X,degreeOf_monomial_eq _ _ one_ne_zero,expn_at,A.normal_idx s a u h]

theorem numer_back (a : MonicBase.Tag N) (u : Index (Var n)) :
    bind₁ (A.chart s).back (A.numer s a u) = A.numer s a u :=
  A.unchanged s _ (A.numer_degree s a u)

theorem free_pole_inj {u v : Index (Var n)} (hp : A.pole s u = A.pole s v)
    (hf : A.free s u = A.free s v) : u = v := by
  funext i
  by_cases hi : i ∈ A.normal s
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have he := congrFun hp j
    rw [pole,pole,ite_eq_left hj,ite_eq_left hj] at he
    rw [(A.chart s).place_eq j hj]
    exact Nat.succ.inj he
  simpa only [A.free_away s u hi,A.free_away s v hi] using congrFun hf i

abbrev Point := A.Label × Index (Var n)

def address (x : A.Point) : MonicBase.Addr N (Var n) := (x.1.2,A.free s x.2)

theorem group_zero (G : Finset A.Point) (c : A.Point → ℂ_[2])
    (hg : ∀ x ∈ G, x.1.1 = s ∧ A.pole s x.2 = A.pole s e)
    (h : ∑ x ∈ G, c x • A.scalar x.1.1 x.1.2 x.2 ∈ A.invisible s e) : ∀ x ∈ G, c x = 0 := by
  let m := G.sup (fun x => MonicBase.ht none (A.address s x))
  let p := ∑ x ∈ G, c x • A.base.pad none m (A.address s x)
  have he : A.fraction p m (A.pole s e) = ∑ x ∈ G, c x • A.scalar x.1.1 x.1.2 x.2 := by
    rw [fraction,show p = _ from rfl,map_sum,Finset.sum_div,Finset.sum_div]
    refine sum_congr rfl fun x hx => ?_
    have hm : MonicBase.ht none (A.address s x) ≤ m := Finset.le_sup (f:=fun x => MonicBase.ht none (A.address s x)) hx
    rw [map_smul,A.base.pad_put none m _ hm,smul_div_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (A.base.put_ne _)),smul_div_assoc,
      (hg x hx).1,scalar,(hg x hx).2]
    rfl
  have hz : p = 0 := by
    by_contra hp
    rw [← he] at h
    refine A.visible s e hp ?_ ?_ m h
    · dsimp only [p]
      rw [map_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [map_smul,MonicBase.pad,map_mul]
      change c x • (bind₁ (A.chart s).back (A.numer s x.1.2 x.2) *
        bind₁ (A.chart s).back (A.baseDen (m - MonicBase.ht none (A.address s x)))) = _
      rw [A.numer_back,A.baseDen_back]
      rfl
    dsimp only [p]
    rw [map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_smul,MonicBase.pad,map_mul]
    change c x • (Forms.remove (A.normal s) (A.numer s x.1.2 x.2) *
      Forms.remove (A.normal s) (A.baseDen (m - MonicBase.ht none (A.address s x)))) = _
    rw [A.numer_remove,A.baseDen_remove]
    rfl
  have hinj : Function.Injective (fun x : ↥G => A.address s x.val) := by
    intro x y hxy
    have hx := hg x.val x.property
    have hy := hg y.val y.property
    exact Subtype.ext (Prod.ext (Prod.ext (hx.1.trans hy.1.symm) (congrArg Prod.fst hxy))
      (A.free_pole_inj s (hx.2.trans hy.2.symm) (congrArg Prod.snd hxy)))
  have hli := (A.base.independent (none : Var n)).comp _ hinj
  have hsum : ∑ x ∈ G, c x • Function.uncurry (A.base.entry none) (A.address s x) = 0 := by
    have hz' := congrArg (@put 2 _ (Var n)) hz
    dsimp only [p] at hz'
    rw [map_sum,map_zero] at hz'
    apply (mul_eq_zero.mp (show put (A.base.atVar none) ^ m * _ = 0 from ?_)).resolve_left
      (pow_ne_zero _ (A.base.put_ne _))
    rw [mul_sum,← hz']
    exact sum_congr rfl fun x hx => by
      rw [mul_smul_comm,map_smul,A.base.pad_put none m _ (Finset.le_sup (f:=fun x => MonicBase.ht none (A.address s x)) hx)]
      rfl
  intro x hx
  exact Fintype.linearIndependent_iff.mp hli (fun u => c u.val)
    (by exact (sum_attach G (fun x => c x •
      Function.uncurry (A.base.entry none) (A.address s x))).trans hsum) ⟨x,hx⟩
end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDProjDetect -/
section
/-!
Independence and extraction for the scalar basis. Choose maximal pole
orders on the specified face, and use the coefficient test on that group.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)

theorem invisible_mono (s : A.FaceT) {e e' : Index (Var n)}
    (hle : A.pole s e ≤ A.pole s e') : A.invisible s e ≤ A.invisible s e' := by
  apply Submodule.span_mono
  rintro _ ⟨g,k,d,rfl,h⟩
  refine ⟨g,k,d,rfl,h.imp (fun hm => ?_) id⟩
  obtain ⟨j,hj,hj'⟩ := hm
  have ht := hle j
  rw [pole,pole,ite_eq_left hj,ite_eq_left hj] at ht
  exact ⟨j,hj,hj'.trans (Nat.le_of_succ_le_succ ht)⟩

theorem invisible_of_lt (s t : A.FaceT) (e u : Index (Var n)) (a : MonicBase.Tag N)
    (h : ¬A.pole s e ≤ A.pole t u) : A.scalar t a u ∈ A.invisible s e := by
  apply Submodule.subset_span
  refine ⟨A.numer t a u,MonicBase.den none a (A.free t u),A.pole t u,rfl,Or.inl ?_⟩
  by_contra hm
  apply h
  intro j
  rw [pole]
  split
  · next hj => exact Nat.lt_of_not_ge fun he => hm ⟨j,hj,he⟩
  exact Nat.zero_le _

theorem invisible_of_other (s t : A.FaceT) (e u : Index (Var n)) (a : MonicBase.Tag N)
    (h : s ≠ t) : A.scalar t a u ∈ A.invisible s e := by
  by_cases hd : A.pole s e ≤ A.pole t u
  · have hs : s.val ⊆ t.val := by
      intro i hi
      by_contra ht
      have hq := hd i
      rw [pole,pole,ite_eq_left hi,ite_eq_right ht] at hq
      exact Nat.not_succ_le_zero _ hq
    have hl := card_lt_card (show s.val ⊂ t.val from
      ⟨hs,fun het => h (Subtype.ext (Subset.antisymm hs het))⟩)
    have hcard : (s.val.image A.β).card < (t.val.image A.β).card := by
      rw [card_image_of_injOn t.property.2]
      exact card_image_le.trans_lt hl
    obtain ⟨_,ha,hf⟩ := exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    let r : Fin n := ⟨s.val.card,hl.trans_le t.property.1⟩
    apply Submodule.subset_span
    refine ⟨A.numer t a u,MonicBase.den none a (A.free t u),A.pole t u,rfl,Or.inr
      ⟨r,rfl,j,?_,hf,A.degree_back_zero s _ _ (A.numer_degree t a u) _ rfl hl⟩⟩
    rw [pole,ite_eq_left hj]
    exact Nat.succ_ne_zero _
  exact A.invisible_of_lt s t e u a hd

set_option maxHeartbeats 600000 in
theorem detect : A.Detect := by
  intro s e f hf a
  by_contra hn
  let c := sparse f
  let U := c.support
  let G := U.filter (fun x => x.1.1 = s ∧ A.pole s e ≤ A.pole s x.2)
  have hg : ((s,a),e) ∈ G :=
    mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by rw [show c = sparse f by rfl,sparse_coeff]; exact hn),
      rfl,le_rfl⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image G (fun y => ∑ j, A.pole s y.2 j) ⟨_,hg⟩
  obtain ⟨hxU,hxs,hxe⟩ := mem_filter.mp hx
  let good (y : A.Point) := y.1.1 = s ∧ A.pole s y.2 = A.pole s x.2
  let v (y : A.Point) := c y • A.scalar y.1.1 y.1.2 y.2
  have he : A.unpackScalar f = ∑ y ∈ U, v y := by
    rw [unpackScalar,columns_sparse,Finsupp.linearCombination_apply,Finsupp.sum]
    rfl
  have he' := A.invisible_mono s hxe hf
  rw [he,← sum_filter_add_sum_filter_not U good v] at he'
  have hrem : ∑ y ∈ U with ¬ good y, v y ∈ A.invisible s x.2 := by
    apply Submodule.sum_mem
    intro y hy
    obtain ⟨hyU,hy'⟩ := mem_filter.mp hy
    apply Submodule.smul_mem
    by_cases hys : y.1.1 = s
    · apply A.invisible_of_lt
      rw [hys]
      intro hD
      have hm := hmax y (mem_filter.mpr ⟨hyU,hys,hxe.trans hD⟩)
      apply not_lt.mpr hm
      apply sum_lt_sum (fun j _ => hD j)
      by_contra hh
      apply hy'
      refine ⟨hys,funext fun j => le_antisymm ?_ (hD j)⟩
      exact le_of_not_gt fun hh' => hh ⟨j,mem_univ _,hh'⟩
    exact A.invisible_of_other s _ _ _ _ (Ne.symm hys)
  have hmain := (A.invisible s x.2).sub_mem he' hrem
  rw [add_sub_cancel_right] at hmain
  exact (Finsupp.mem_support_iff.mp hxU)
    (A.group_zero s x.2 (U.filter good) c (fun _ hy => (mem_filter.mp hy).2) hmain x
      (mem_filter.mpr ⟨hxU,hxs,rfl⟩))

theorem unpackScalar_inj : Function.Injective A.unpackScalar := scalar_inj A.detect
end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDRepackBasic -/
section
/-!
Relative pole expansion. The degree and coefficient estimates adapt the
scalar reduction in Goldbach Proofs, TgfqtLong.LogForms (Apache-2.0).
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)

def repack : Rat n →ₗ[ℂ_[2]] A.ScalarP :=
  (A.unpackScalar.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr A.unpackScalar_inj)).choose

theorem repack_unpack (f : A.ScalarP) : A.repack (A.unpackScalar f) = f :=
  DFunLike.congr_fun (A.unpackScalar.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr A.unpackScalar_inj)).choose_spec f

theorem repack_scalar (s : A.FaceT) (a : MonicBase.Tag N) (e : Index (Var n)) :
    A.repack (A.scalar s a e) = atom (s,a) e := by
  rw [← A.unpackScalar_atom,A.repack_unpack]

structure Expanded (x : Rat n) (b : ℝ) (m : ℕ) : Prop where
  exact_eq : A.unpackScalar (A.repack x) = x
  bound : ∀ a, Tame (A.repack x a) b m

namespace Expanded

variable {A} {x y : Rat n} {b c : ℝ} {m m' : ℕ}

theorem mono (h : A.Expanded x b m) (hb : b ≤ c) (hm : m ≤ m') :
    A.Expanded x c m' := ⟨h.exact_eq,fun a => (h.bound a).mono hb hm⟩

theorem add (h : A.Expanded x b m) (h' : A.Expanded y b m) :
    A.Expanded (x+y) b m := by
  constructor
  · rw [map_add,map_add,h.exact_eq,h'.exact_eq]
  intro a
  rw [map_add,Pi.add_apply]
  exact (h.bound a).add (h'.bound a)

theorem smul (h : A.Expanded x b m) (z : ℂ_[2]) :
    A.Expanded (z • x) (‖z‖*b) m := by
  constructor
  · rw [map_smul,map_smul,h.exact_eq]
  intro a
  rw [map_smul,Pi.smul_apply]
  exact (h.bound a).smul z

theorem sum {J : Type} (s : Finset J) (f : J → Rat n) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, A.Expanded (f i) b m) : A.Expanded (∑ i ∈ s, f i) b m := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨by simp,fun _ => by rw [map_zero];exact Tame.zero hb⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem basis (A : Family n K N) (s : A.FaceT) (a : MonicBase.Tag N) (e : Index (Var n)) :
    A.Expanded (A.scalar s a e) 1 (total e) := by
  constructor
  · rw [A.repack_scalar,A.unpackScalar_atom]
  intro b
  rw [A.repack_scalar]
  exact atom_tame _ _ _

end Expanded

def ready (s : A.FaceT) (d : Fin K → ℕ) (u : Index (Var n)) : Index (Var n) :=
  fun i => if i ∈ A.normal s then d ((A.chart s).orig i) - 1 else u i

theorem ready_pole {s : A.FaceT} {d : Fin K → ℕ} (hs : s.val = active d)
    (u : Index (Var n)) : A.pole s (A.ready s d u) = d := by
  funext j
  by_cases hj : j ∈ s.val
  · have h := mem_active.mp (show j ∈ active d from hs ▸ hj)
    rw [pole,ite_eq_left hj,← (A.chart s).place_eq j hj,ready,ite_eq_left (A.axis_place s hj),
      (A.chart s).valid j hj]
    omega
  rw [pole,ite_eq_right hj]
  exact Eq.symm (not_ne_iff.mp (mt mem_active.mpr (hs ▸ hj)))

theorem ready_free (s : A.FaceT) (d : Fin K → ℕ) {u : Index (Var n)}
    (hu : ∀ i ∈ A.normal s, u i = 0) : A.free s (A.ready s d u) = u := by
  funext i
  by_cases hi : i ∈ A.normal s
  · rw [A.free_at s _ hi,hu _ hi]
  rw [A.free_away s _ hi,ready,ite_eq_right hi]

theorem ready_total (s : A.FaceT) (d : Fin K → ℕ) (u : Index (Var n)) :
    total (A.ready s d u) ≤ total u + ∑ j, d j := by
  have h₁ : ∑ i ∈ A.normal s, A.ready s d u i ≤ ∑ j, d j := by
    rw [normal,sum_image (A.chart s).mono.injOn]
    refine (sum_le_sum (g:=fun j => d j) ?_).trans (sum_le_sum_of_subset (subset_univ _))
    intro j hj
    rw [ready,ite_eq_left (A.axis_place s hj),(A.chart s).valid j hj]
    exact Nat.sub_le ..
  have h₂ : ∑ i ∈ (A.normal s)ᶜ, A.ready s d u i ≤ total u := by
    refine (sum_le_sum (g:=u) ?_).trans (sum_le_sum_of_subset (subset_univ _))
    intro i hi
    rw [ready,ite_eq_right (mem_compl.mp hi)]
  rw [total,← sum_add_sum_compl (A.normal s),add_comm]
  exact add_le_add h₂ h₁

theorem multi_chart (s : A.FaceT) (u : Index (Var n)) (hu : ∀ i ∈ A.normal s, u i = 0) :
    multi (A.chart s).L u = multi X u := by
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A.normal s
  · rw [hu _ hi,pow_zero,pow_zero]
  cases i with
  | none => rw [(A.chart s).t]
  | some i =>
    have hn : i ∉ A.axes s := fun h => hi (by rw [A.normal_eq];exact mem_image_of_mem _ h)
    rw [(A.chart s).tail i hn]

theorem expanded_match {s : A.FaceT} {d : Fin K → ℕ} (hs : s.val = active d)
    (u : Index (Var n)) (hu : ∀ i ∈ A.normal s, u i = 0) (k : ℕ) :
    A.Expanded (A.fraction (multi (A.chart s).L u) k d) 1 (total u + k + ∑ j, d j) := by
  rw [A.multi_chart s u hu,fraction]
  let z := put (multi (X (R:=ℂ_[2])) u) / put (A.base.atVar none) ^ k
  let W := A.base.read none z
  have hh := A.base.frac_multi none u k
  have he : z = ∑ a, ∑ m ∈ (W a).support,
      (W a).coeff m • A.base.entry none a m := by
    conv_lhs => rw [show z = A.base.join none W from hh.exact_eq.symm,
      on_columns (A.base.join (none : Var n))]
    simp only [A.base.join_atom]
  rw [show put (multi (X (R:=ℂ_[2])) u) / put (A.base.atVar none) ^ k = z by rfl,
    he,Finset.sum_div]
  refine Expanded.sum _ _ zero_le_one fun a _ => ?_
  rw [Finset.sum_div]
  refine Expanded.sum _ _ zero_le_one fun m hm => ?_
  have hm' : ∀ i ∈ A.normal s, m i = 0 := fun i hi =>
    (hh.off a _ hm i (fun h => A.normal_t s (h ▸ hi))).trans (hu _ hi)
  have hd : total (m : Var n → ℕ) ≤ total u + k := by
    have h := (hh.bound a).order hm
    rwa [Finsupp.degree_eq_sum] at h
  have h := Expanded.basis A s a (A.ready s d m)
  rw [scalar,A.ready_pole hs,A.ready_free s d hm'] at h
  rw [smul_div_assoc]
  exact (h.smul _).mono (by rw [mul_one];exact (hh.bound a).size m)
    ((A.ready_total s d m).trans (Nat.add_le_add_right hd _))
end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDRepack -/
section
/-!
Relative pole expansion with the exceptional polynomial in the base.
We use the denominator descent of Goldbach Proofs, TgfqtLong.LogForms
(Apache-2.0), charging for an extra base denominator at each invalid face.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)

theorem frac_cancel {d : Fin K → ℕ} {j : Fin K} (h : d j ≠ 0) (p : RingPoly n) (k : ℕ) :
    A.fraction (A.L j * p) k d = A.fraction p k (d-bit j) := by
  have he : A.den d = A.L j * A.den (d-bit j) := multi_dec _ h
  rw [fraction,fraction,he,map_mul,map_mul,mul_div_assoc,
    mul_div_mul_left _ _ (put_ne (A.L_ne j))]

theorem frac_sum {J : Type} (s : Finset J) (c : J → ℂ_[2]) (p : J → RingPoly n)
    (k : ℕ) (d : Fin K → ℕ) :
    A.fraction (∑ i ∈ s, c i • p i) k d = ∑ i ∈ s, c i • A.fraction (p i) k d := by
  simp only [fraction,map_sum,Finset.sum_div,map_smul,smul_div_assoc]

theorem frac_reduce {d : Fin K → ℕ} (h : ¬admissible n A.β (active d))
    (p : RingPoly n) (k : ℕ) :
    ∃ c : Fin K → ℂ_[2], ∃ r : RingPoly n, (∀ j, ‖c j‖ ≤ 1) ∧ Tame r 1 N ∧
      A.fraction p k d = ∑ j ∈ active d, c j • A.fraction (r*p) (k+1) (d-bit j) := by
  obtain ⟨c,r,hc,hr,he⟩ := A.reduce _ h
  refine ⟨c,r,hc,hr,?_⟩
  have hmul : A.fraction p k d = A.fraction (A.base.atVar none * p) (k+1) d := by
    rw [fraction,fraction,map_mul,pow_succ]
    field_simp [A.base.put_ne]
  have hsum : A.base.atVar none * p = ∑ j ∈ active d, c j • (A.L j * (r*p)) := by
    rw [← he,mul_assoc,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => smul_mul_assoc _ _ _
  rw [hmul,hsum,A.frac_sum]
  exact sum_congr rfl fun _ hj => by rw [A.frac_cancel (mem_active.mp hj)]

theorem expanded_elementary (d : Fin K → ℕ) (k : ℕ) {p : RingPoly n} {b : ℝ} {m : ℕ}
    (hp : Tame p b m) :
    A.Expanded (A.fraction p k d) b (m+k+(N+1)*(∑ j,d j)) := by
  suffices ∀ l : ℕ, ∀ e : Fin K → ℕ, ∑ j, e j = l → ∀ t : ℕ, ∀ g : RingPoly n,
      ∀ c : ℝ, ∀ q : ℕ, Tame g c q → A.Expanded (A.fraction g t e) c (q+t+(N+1)*l) from
    this _ _ rfl k p b m hp
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro e hl t g c q hg
    have hdec (j : Fin K) (hj : e j ≠ 0) := (dec_sum hj).trans_eq hl
    by_cases ha : admissible n A.β (active e)
    · let s : A.FaceT := ⟨active e,ha⟩
      have ht := Tame.subst (A.chart s).rev hg
      rw [expand (A.chart s).left g,A.frac_sum]
      refine Expanded.sum _ _ hg.pos fun u hu => ?_
      have hd := ht.order hu
      rw [Finsupp.degree_eq_sum] at hd
      suffices A.Expanded (A.fraction (multi (A.chart s).L u) t e) 1 (q+t+(N+1)*l) from
        (this.smul _).mono (by rw [mul_one]; exact ht.size u) le_rfl
      by_cases hm : ∀ i ∈ A.normal s, u i = 0
      · refine (A.expanded_match (s:=s) (d:=e) rfl u hm t).mono le_rfl ?_
        rw [hl]
        exact Nat.add_le_add (Nat.add_le_add_right hd t) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      push Not at hm
      obtain ⟨i,hi,hne⟩ := hm
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have hj' : e j ≠ 0 := mem_active.mp hj
      rw [multi_dec _ hne,(A.chart s).corr j hj,
        show eqn n A.β A.u j = A.L j by rfl,A.frac_cancel hj']
      have h' := (Tame.multi_good (A.chart s).good _).mono le_rfl ((dec_sum hne).le.trans hd)
      exact (ih _ (hdec j hj') _ rfl t _ 1 q h').mono le_rfl
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hdec j hj').le) _)
    obtain ⟨w,r,hw,hr,he⟩ := A.frac_reduce ha g t
    rw [he]
    refine Expanded.sum _ _ hg.pos fun j hj => ?_
    have hh : Tame (r*g) c (N+q) := by simpa only [one_mul] using hr.mul hg
    have hl' := hdec j (mem_active.mp hj)
    refine ((ih _ hl' _ rfl (t+1) _ _ _ hh).smul _).mono ?_ ?_
    · exact mul_le_of_le_one_left hg.pos (hw _)
    have h₁ := Nat.mul_le_mul_left (N+1) hl'
    rw [Nat.mul_succ] at h₁
    omega

theorem unpack_repack (p : RingPoly n) (k : ℕ) (d : Fin K → ℕ) :
    A.unpackScalar (A.repack (A.fraction p k d)) = A.fraction p k d := by
  have ht : Tame p (∑ i ∈ p.support, ‖p.coeff i‖) p.totalDegree := by
    refine ⟨by positivity,fun i => ?_,le_rfl⟩
    by_cases hi : i ∈ p.support
    · exact single_le_sum (fun _ _ => norm_nonneg _) hi
    rw [notMem_support_iff.mp hi,norm_zero]
    positivity
  exact (A.expanded_elementary d k ht).exact_eq

theorem repack_tame (k : ℕ) (d : Fin K → ℕ) {p : RingPoly n} {b : ℝ} {m : ℕ}
    (hp : Tame p b m) (a : A.Label) :
    Tame (A.repack (A.fraction p k d) a) b (m+k+(N+1)*(∑ j,d j)) :=
  (A.expanded_elementary d k hp).bound a

theorem repack_support (p : RingPoly n) (k : ℕ) (d : Fin K → ℕ) (s : A.FaceT)
    (a : MonicBase.Tag N) (u : Index (Var n))
    (hu : (A.repack (A.fraction p k d) (s,a)).coeff (expn u) ≠ 0) : A.pole s u ≤ d := by
  intro j
  rw [pole]
  split
  · next hj =>
      apply Nat.lt_of_not_ge
      intro hh
      apply hu
      apply A.detect s u
      rw [A.unpack_repack]
      exact Submodule.subset_span ⟨p,k,d,rfl,Or.inl ⟨j,hj,hh⟩⟩
  exact Nat.zero_le _
end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDChange -/
section
/-!
The relative chart and global exterior bases are inverse on every
coefficient module. In particular they act on polynomials and on
overconvergent series by the same finite scalar matrices.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)

variable (M : Type) [AddCommGroup M] [Module ℂ_[2] M]

def change : (A.Tag → M) ≃ₗ[ℂ_[2]] Form (Fin n) (A.Label → M) where
  toFun x U a := Fibre.act (assemble (A.chart a.1).a) (fun T => x (a.1,a.2,T)) U
  invFun y t := Fibre.act (resolve (A.chart t.1).b) (fun U => y U (t.1,t.2.1)) t.2.2
  left_inv x := by
    funext ⟨s,a,T⟩
    exact congrFun (Fibre.left (assemble (A.chart s).a) (resolve (A.chart s).b)
      (dual_word _ _ (A.chart s).dual) (fun V => x (s,a,V))) T
  right_inv y := by
    funext U ⟨s,a⟩
    exact congrFun (Fibre.left (resolve (A.chart s).b) (assemble (A.chart s).a)
      (word_dual _ _ (A.chart s).dual rfl) (fun V => y V (s,a))) U
  map_add' x y := by
    funext U ⟨s,a⟩
    exact congrFun (map_add (Fibre.act (assemble (A.chart s).a)) (fun V => x (s,a,V))
      (fun V => y (s,a,V))) U
  map_smul' c x := by
    funext U ⟨s,a⟩
    exact congrFun (map_smul (Fibre.act (assemble (A.chart s).a)) c (fun V => x (s,a,V))) U

variable {M}

theorem change_apply (x : A.Tag → M) (U : Finset (Fin n)) (a : A.Label) :
    A.change M x U a = ∑ T, word (A.chart a.1).a T U • x (a.1,a.2,T) := by
  change Fibre.act (assemble (A.chart a.1).a) (fun T => x (a.1,a.2,T)) U = _
  rw [Fibre.act_with]
  simp only [assemble_single]

theorem change_symm_apply (x : Form (Fin n) (A.Label → M)) (t : A.Tag) :
    (A.change M).symm x t =
      Fibre.act (resolve (A.chart t.1).b) (fun U => x U (t.1,t.2.1)) t.2.2 := rfl

theorem change_simple (z : Sheet 2 (Fin n)) (x : A.Label → M) (s : A.FaceT)
    (a : MonicBase.Tag N) (T : Finset (Fin n)) :
    (A.change M).symm (simple z x) (s,a,T) = resolve (A.chart s).b z T • x (s,a) :=
  congrFun (Fibre.pure (resolve (A.chart s).b) z (x (s,a))) T

theorem toss (s : A.FaceT) (a : MonicBase.Tag N) (T : Finset (Fin n)) (u : Index (Var n)) :
    A.change (RingPoly n) (atom (s,a,T) u) = simple (word (A.chart s).a T) (atom (s,a) u) := by
  funext V ⟨t,b⟩
  rw [A.change_apply,simple_at,Pi.smul_apply]
  simp only [atom,Pi.single_apply,Prod.mk.injEq]
  by_cases ht : t = s
  · subst t
    by_cases hb : b = a
    · subst b
      simp [sum_ite_eq',smul_ite]
    simp [hb]
  simp [ht]

theorem change_embed (x : A.FormsP) (U : Finset (Fin n)) :
    A.change (Dagger (Var n)) (embed _ _ x) U = embed _ _ (A.change (RingPoly n) x U) := by
  ext a u
  change (A.change _ (embed _ _ x) U a).val u =
    (A.change _ x U a).coeff (expn u)
  rw [change_apply,change_apply,coeff_sum]
  have h : (fun y : Dagger (Var n) => y.val u) = ⇑((LinearMap.proj u).comp
      (dagger (Var n)).subtype) := rfl
  change (fun y : Dagger (Var n) => y.val u) _ = _
  rw [h,map_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [map_smul,coeff_smul]
  rfl

theorem toss_embed (s : A.FaceT) (a : MonicBase.Tag N) (T : Finset (Fin n)) (u : Index (Var n)) :
    A.change (Dagger (Var n)) (embed _ _ (atom (s,a,T) u)) =
      simple (word (A.chart s).a T) (embed _ _ (atom (s,a) u)) := by
  funext V
  rw [change_embed,toss,simple_at,simple_at,map_smul]

theorem top_ne (s : A.FaceT) : word (A.chart s).a univ univ ≠ 0 := by
  intro he
  have hz : word (A.chart s).a univ = 0 := by
    funext S
    by_cases h : S = univ
    · exact h ▸ he
    exact word_level _ _ S (ne_of_lt (card_lt_card (ssubset_univ_iff.mpr h)))
  have h := dual_word _ _ (A.chart s).dual (Pi.single univ 1)
  rw [assemble_single,hz,map_zero] at h
  exact zero_ne_one ((congrFun h univ).trans (Pi.single_eq_same ..))

theorem change_top (x : A.Tag → M) :
    A.change M x univ = 0 ↔ ∀ s a, x (s,a,univ) = 0 := by
  have he (s : A.FaceT) (a : MonicBase.Tag N) :
      A.change M x univ (s,a) = word (A.chart s).a univ univ • x (s,a,univ) := by
    rw [A.change_apply,sum_eq_single_of_mem univ (mem_univ _)]
    intro T _ hT
    have hh := word_level (A.chart s).a T univ (ne_of_gt (card_lt_card (ssubset_univ_iff.mpr hT)))
    exact (congrArg (· • x (s,a,T)) hh).trans (zero_smul _ _)
  constructor
  · intro h s a
    exact (smul_eq_zero.mp ((he s a).symm.trans (congrFun h (s,a)))).resolve_left (A.top_ne s)
  intro h
  funext ⟨s,a⟩
  rw [he,h,smul_zero]
  rfl

def component (U : Finset (Fin n)) : A.FormsP →ₗ[ℂ_[2]] A.ScalarP :=
  (LinearMap.proj U).comp (A.change (RingPoly n)).toLinearMap

def dagComponent (U : Finset (Fin n)) : A.FormsD →ₗ[ℂ_[2]] A.ScalarD :=
  (LinearMap.proj U).comp (A.change (Dagger (Var n))).toLinearMap

theorem component_tame (U : Finset (Fin n)) : TameMap (A.component U) := by
  refine ⟨1,1,0,fun x m c hc hx a => ?_⟩
  change Tame (A.change _ x U a) _ _
  rw [A.change_apply,Nat.cast_one,pow_zero,one_mul,one_mul,one_mul]
  refine Tame.tsum _ _ hc fun T _ => ((hx _).smul _).mono ?_ (Nat.le_succ _)
  apply mul_le_of_le_one_left hc
  exact (norm_le_pi_norm _ U).trans (norm_word _ (A.chart a.1).norm_a T)

theorem component_regular (U : Finset (Fin n)) : Regular (A.dagComponent U) := by
  intro r
  let L : Stage A.Tag (Var n) r →L[ℂ_[2]] Stage A.Label (Var n) r :=
    ContinuousLinearMap.pi (fun a => ∑ T, word (A.chart a.1).a T U •
      ContinuousLinearMap.proj (a.1,a.2,T))
  refine ⟨r,L,fun x => funext fun a => ?_⟩
  change toDag (L x a) = A.change _ (Gysin.insert r x) U a
  rw [A.change_apply]
  simp only [L,ContinuousLinearMap.pi_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,map_sum,map_smul]
  rfl

theorem component_unpack (x : A.FormsP) (U : Finset (Fin n)) :
    A.unpackScalar (A.component U x) = A.unpack x U := by
  suffices A.unpackScalar.comp (A.component U) = (LinearMap.proj U).comp A.unpack from
    DFunLike.congr_fun this x
  apply by_columns
  rintro ⟨s,a,T⟩ u
  rw [LinearMap.comp_apply,component,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearEquiv.coe_coe,toss,simple_at,map_smul,A.unpackScalar_atom,LinearMap.comp_apply,
    LinearMap.proj_apply,A.unpack_atom,simple_at]

theorem unpack_inj : Function.Injective A.unpack := by
  intro x y h
  apply (A.change (RingPoly n)).injective
  funext U
  apply A.unpackScalar_inj
  exact (A.component_unpack x U).trans ((congrFun h U).trans (A.component_unpack y U).symm)

def stamp (z : Sheet 2 (Fin n)) : A.ScalarP →ₗ[ℂ_[2]] A.FormsP :=
  (A.change (RingPoly n)).symm.toLinearMap.comp (simple z)

theorem stamp_apply (z : Sheet 2 (Fin n)) (x : A.ScalarP) (s : A.FaceT) (a : MonicBase.Tag N)
    (T : Finset (Fin n)) : A.stamp z x (s,a,T) = resolve (A.chart s).b z T • x (s,a) :=
  A.change_simple z x s a T

theorem stamp_tame (z : Sheet 2 (Fin n)) : TameMap (A.stamp z) := by
  obtain ⟨b,hb⟩ := exists_nat_gt ‖z‖
  refine ⟨1,b,0,fun x n c hc hx t => ?_⟩
  rcases t with ⟨s,a,T⟩
  rw [A.stamp_apply,pow_zero,mul_one,one_mul]
  exact ((hx _).smul _).mono (mul_le_mul_of_nonneg_right (le_trans (norm_le_pi_norm _ T)
    ((resolve_bound _ (A.chart s).norm_b z).trans hb.le)) hc) (Nat.le_add_right ..)

theorem component_stamp (z : Sheet 2 (Fin n)) (x : A.ScalarP) (U : Finset (Fin n)) :
    A.component U (A.stamp z x) = z U • x := by
  rw [component,LinearMap.comp_apply,LinearMap.proj_apply,LinearEquiv.coe_coe,stamp,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,simple_at]

theorem unpack_stamp (z : Sheet 2 (Fin n)) (x : A.ScalarP) :
    A.unpack (A.stamp z x) = simple z (A.unpackScalar x) := by
  funext U
  rw [← A.component_unpack,A.component_stamp,map_smul,simple_at]

theorem stamp_atom (s : A.FaceT) (a : MonicBase.Tag N) (T : Finset (Fin n)) (u : Index (Var n)) :
    A.stamp (word (A.chart s).a T) (atom (s,a) u) = atom (s,a,T) u := by
  apply A.unpack_inj
  rw [A.unpack_stamp,A.unpackScalar_atom,A.unpack_atom]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDAction -/
section
/-!
Commuting exterior and coefficient actions on relative forms.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)

abbrev ScalarEnd := Module.End ℂ_[2] A.ScalarP
abbrev FormEnd := Module.End ℂ_[2] A.FormsP

theorem view_ext {x y : A.FormsP} (h : ∀ U, A.component U x = A.component U y) : x = y :=
  (A.change (RingPoly n)).injective (funext h)

theorem form_ext {F G : A.FormEnd} (h : ∀ z x, F (A.stamp z x) = G (A.stamp z x)) :
    F = G := by
  apply by_columns
  rintro ⟨s,a,T⟩ e
  rw [← A.stamp_atom,h]

theorem stamp_add (z z' : Sheet 2 (Fin n)) (x : A.ScalarP) :
    A.stamp (z+z') x = A.stamp z x + A.stamp z' x := by
  apply A.view_ext
  intro U
  rw [map_add,A.component_stamp,A.component_stamp,A.component_stamp,Pi.add_apply,add_smul]

theorem stamp_sum {J : Type} (s : Finset J) (z : J → Sheet 2 (Fin n)) (x : A.ScalarP) :
    A.stamp (∑ i ∈ s, z i) x = ∑ i ∈ s, A.stamp (z i) x := by
  apply A.view_ext
  intro U
  simp only [A.component_stamp,map_sum,Finset.sum_apply,Finset.sum_smul]

theorem stamp_smul (c : ℂ_[2]) (z : Sheet 2 (Fin n)) (x : A.ScalarP) :
    A.stamp (c • z) x = c • A.stamp z x := by
  apply A.view_ext
  intro U
  rw [map_smul,A.component_stamp,A.component_stamp,Pi.smul_apply,smul_eq_mul,mul_smul]

theorem stamp_zero (x : A.ScalarP) : A.stamp 0 x = 0 := by
  apply A.view_ext
  intro U
  rw [A.component_stamp,Pi.zero_apply,zero_smul,map_zero]

def unitSheet (T : Finset (Fin n)) : Sheet 2 (Fin n) := Pi.single T 1

theorem unitSheet_at (T U : Finset (Fin n)) :
    unitSheet T U = if U = T then 1 else 0 := Pi.single_apply ..

theorem sheet_decompose (z : Sheet 2 (Fin n)) : z = ∑ U, z U • unitSheet U := by
  funext T
  simp [unitSheet_at,Finset.sum_apply]

def sweep (F : A.ScalarEnd) : A.FormEnd :=
  ∑ U, ((A.stamp (unitSheet U)).comp F).comp (A.component U)

theorem sweep_tame {F : A.ScalarEnd} (hF : TameMap F) : TameMap (A.sweep F) :=
  TameMap.sum _ _ (fun _ _ => ((A.stamp_tame _).comp hF).comp (A.component_tame _))

theorem component_sweep (F : A.ScalarEnd) (x : A.FormsP) (U : Finset (Fin n)) :
    A.component U (A.sweep F x) = F (A.component U x) := by
  simp only [sweep,LinearMap.sum_apply,LinearMap.comp_apply,map_sum,A.component_stamp,
    unitSheet_at,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]

theorem sweep_stamp (F : A.ScalarEnd) (z : Sheet 2 (Fin n)) (x : A.ScalarP) :
    A.sweep F (A.stamp z x) = A.stamp z (F x) := by
  apply A.view_ext
  intro U
  rw [A.component_sweep,A.component_stamp,A.component_stamp,map_smul]

theorem sweep_mul (F G : A.ScalarEnd) (x : A.FormsP) :
    A.sweep (F*G) x = A.sweep F (A.sweep G x) := by
  apply A.view_ext
  intro U
  rw [A.component_sweep,A.component_sweep,A.component_sweep,mul_apply_eq_comp]

def rotate (P : Act 2 (Fin n)) : A.FormEnd :=
  ∑ U, (A.stamp (P (unitSheet U))).comp (A.component U)

theorem rotate_tame (P : Act 2 (Fin n)) : TameMap (A.rotate P) :=
  TameMap.sum _ _ fun _ _ => (A.stamp_tame _).comp (A.component_tame _)

theorem rotate_stamp (P : Act 2 (Fin n)) (z : Sheet 2 (Fin n)) (x : A.ScalarP) :
    A.rotate P (A.stamp z x) = A.stamp (P z) x := by
  conv_rhs => rw [sheet_decompose z,map_sum,A.stamp_sum]
  simp only [rotate,LinearMap.sum_apply,LinearMap.comp_apply,A.component_stamp,map_smul,
    A.stamp_smul]

theorem component_rotate (P : Act 2 (Fin n)) (x : A.FormsP) (U : Finset (Fin n)) :
    A.component U (A.rotate P x) = ∑ T, P (unitSheet T) U • A.component T x := by
  simp only [rotate,LinearMap.sum_apply,LinearMap.comp_apply,map_sum,A.component_stamp]

theorem rotate_sweep (P : Act 2 (Fin n)) (F : A.ScalarEnd) (x : A.FormsP) :
    A.rotate P (A.sweep F x) = A.sweep F (A.rotate P x) := by
  apply A.view_ext
  intro U
  simp only [A.component_sweep,A.component_rotate,map_sum,map_smul]

theorem rotate_mul (P Q : Act 2 (Fin n)) (x : A.FormsP) :
    A.rotate (P*Q) x = A.rotate P (A.rotate Q x) := by
  suffices A.rotate (P*Q) = A.rotate P * A.rotate Q from DFunLike.congr_fun this x
  apply A.form_ext
  intro z y
  rw [mul_apply_eq_comp,A.rotate_stamp,A.rotate_stamp,A.rotate_stamp,mul_apply_eq_comp]

theorem rotate_zero (x : A.FormsP) : A.rotate 0 x = 0 := by
  suffices A.rotate 0 = 0 from DFunLike.congr_fun this x
  apply A.form_ext
  intro z y
  rw [A.rotate_stamp,LinearMap.zero_apply,A.stamp_zero]
  rfl

theorem rotate_swap (v w : Fin n → ℂ_[2]) (x : A.FormsP) :
    A.rotate (up v) (A.rotate (dn w) x) + A.rotate (dn w) (A.rotate (up v) x) =
      (v ⬝ᵥ w) • x := by
  suffices A.rotate (up v) * A.rotate (dn w) + A.rotate (dn w) * A.rotate (up v) =
      (v ⬝ᵥ w) • (1 : A.FormEnd) from DFunLike.congr_fun this x
  apply A.form_ext
  intro z y
  simp only [LinearMap.add_apply,mul_apply_eq_comp,A.rotate_stamp,← A.stamp_add,swap,
    A.stamp_smul,LinearMap.smul_apply,Module.End.one_apply]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end
