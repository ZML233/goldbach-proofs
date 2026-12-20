import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinDiv

/- BaseDDefs -/
section
/-!
# Two coordinate descriptions of a localized affine algebra
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.BaseD

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin Dwork Finset MvPolynomial
open scoped Classical

variable {A B I : Type} [Fintype I] [Fintype A] [Fintype B]

/-- Finite input data for localization at a single denominator. -/
structure Local (B : GD.Base I (Space A I)) (E : Pol 2 I) where
  cost : ℕ
  one : Poly A I
  const : ∀ i, B.der i (embed A I one) = 0
  mul_reg : ∀ P, Regular (B.mul P)
  der_reg : ∀ i, Regular (B.der i)
  inj : ∀ f : Poly A I, B.mul E (embed A I f) = 0 → embed A I f = 0
  code : ∀ (a : A) (u : Index I), ∃ (P : Pol 2 I) (m : ℕ),
    Tame P 1 (cost * total u + cost) ∧ m ≤ cost * total u + cost ∧
    B.mul (E ^ m) (embed A I (atom a u)) = B.mul P (embed A I one)
  bounded : ∀ (P : Pol 2 I) (m n : ℕ) (c : ℝ), Tame P c n →
    ∀ (a : A) (u : Index I), ∃ f : Poly A I,
      (∀ tag, Tame (f tag) c (total u + n + cost * m + cost)) ∧
      B.mul (E ^ m) (embed A I f) = B.mul P (embed A I (atom a u))
  faithful : Function.Injective (fun P : Pol 2 I => B.mul P (embed A I one))

/-- The localization at E contains a bounded inverse of D. -/
def Near (E D : Pol 2 I) : Prop :=
  ∃ (k n : ℕ) (S H : Pol 2 I) (ρ : ℝ), ρ < 1 ∧ Tame S 1 n ∧ Tame H ρ n ∧ E ^ k = D * S + H

structure Bridge (U : GD.Base I (Space A I)) (V : GD.Base I (Space B I)) where
  equiv : Space A I ≃ₗ[ℂ_[2]] Space B I
  regular : Regular equiv.toLinearMap
  reverse_regular : Regular equiv.symm.toLinearMap
  mul : ∀ (P : Pol 2 I) x, equiv (U.mul P x) = V.mul P (equiv x)
  der : ∀ (i : I) x, equiv (U.der i x) = V.der i (equiv x)

end ChowlaAndTwinPrimeOverFqT.Pole.BaseD
end
end

/- BaseDStage -/
section
/-!
# Bounded columns and compatible operators on the coefficient spaces
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.BaseD

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin Dwork Finset MvPolynomial
open scoped Classical

variable {A B I : Type} [Fintype I] [Fintype A] [Fintype B]

abbrev EndStage (A I : Type) [Fintype A] [Fintype I] (r : Radius) :=
  Stage A I r →L[ℂ_[2]] Stage A I r

/-- Extending a bounded family of columns preserves its norm bound. -/
theorem columns_stage (r s : Radius) (f : A → Index I → Stage B I s) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x u, ‖f x u‖ ≤ C * (rad 2 r u).val) :
    ∃ L : Stage A I r →L[ℂ_[2]] Stage B I s, ‖L‖ ≤ C ∧
      ∀ x u, L (enter r (atom x u)) = f x u := by
  have hb (x : A) (y : B) (u : Index I) : ‖f x u y‖ ≤ C * (rad 2 r u).val :=
    (norm_le_pi_norm _ _).trans (hf x u)
  let U (x : A) (y : B) := WeightedC0.mkCLM (fun u => f x u y) C hC (hb x y)
  let L : Stage A I r →L[ℂ_[2]] Stage B I s :=
    ContinuousLinearMap.pi fun y => ∑ x : A, (U x y).comp (ContinuousLinearMap.proj x)
  refine ⟨L,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr
    intro y
    simp only [L,ContinuousLinearMap.pi_apply,sum_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC (norm_nonneg _))
    exact fun x _ => ((U x y).le_opNorm _).trans (mul_le_mul
      (WeightedC0.norm_mkCLM_le _ _ _ _) (norm_le_pi_norm _ _) (norm_nonneg _) hC)
  intro x u
  funext y
  rw [enter_atom]
  simp only [L, ContinuousLinearMap.pi_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same]
    exact extend_basis _ _ _ _
  · exact fun z _ hz => by rw [Pi.single_eq_of_ne hz,map_zero]
  · simp

omit [Fintype B] in
theorem eq_on_stage {r s : Radius} {L : Space A I →ₗ[ℂ_[2]] Space B I} (hL : Regular L)
    (U : Stage A I r →L[ℂ_[2]] Stage B I s)
    (h : ∀ x u, Gysin.insert s (U (enter r (atom x u))) = L (embed A I (atom x u))) :
    ∀ x, Gysin.insert s (U x) = L (Gysin.insert r x) := by
  obtain ⟨t,V,hV⟩ := hL r
  have he (x : A) (u : Index I) :
      Gysin.insert s (U (enter r (atom x u))) = Gysin.insert t (V (enter r (atom x u))) :=
    (h x u).trans (hV (enter r (atom x u))).symm
  intro x
  rw [← hV]
  rcases le_total s.r t.r with hs|hs
  · have e : U = (squeezeStage B I hs).comp V :=
      stage_ext fun a u => insert_injective s (he a u)
    rw [e]
    rfl
  · have e : (squeezeStage B I hs).comp U = V :=
      stage_ext fun a u => insert_injective t (he a u)
    rw [← e]
    rfl

omit [Fintype B] in
/-- Glue the continuous realizations on each radius by their values on atoms. -/
theorem from_columns (v : A → Index I → Space B I)
    (h : ∀ r : Radius, ∃ (s : Radius) (U : Stage A I r →L[ℂ_[2]] Stage B I s),
      ∀ a u, Gysin.insert s (U (enter r (atom a u))) = v a u) :
    ∃ L : Space A I →ₗ[ℂ_[2]] Space B I, Regular L ∧
      ∀ a u, L (embed A I (atom a u)) = v a u := by
  choose s U h using h
  let act (r : Radius) (x : Stage A I r) := Gysin.insert (s r) (U r x)
  have compat {r t : Radius} (ht : t.r ≤ r.r) (x : Stage A I r) :
      act t (squeezeStage A I ht x) = act r x := by
    have eq (a : A) (u : Index I) :
        act t (squeezeStage A I ht (enter r (atom a u))) = act r (enter r (atom a u)) :=
      (h t a u).trans (h r a u).symm
    unfold act
    rcases le_total (s t).r (s r).r with hs|hs
    · have he : (U t).comp (squeezeStage A I ht) = (squeezeStage B I hs).comp (U r) :=
        stage_ext fun a u => insert_injective (s t) (eq a u)
      exact congrArg (Gysin.insert (s t)) (DFunLike.congr_fun he x)
    · have he : (squeezeStage B I hs).comp ((U t).comp (squeezeStage A I ht)) = U r :=
        stage_ext fun a u => insert_injective (s r) (eq a u)
      exact congrArg (Gysin.insert (s r)) (DFunLike.congr_fun he x)
  choose r f hf using (fun x : Space A I => stage_exists x)
  let act' (x : Space A I) := act (r x) (f x)
  have act_apply (t : Radius) (y : Stage A I t) : act' (Gysin.insert t y) = act t y := by
    let x := Gysin.insert t y
    have he : Gysin.insert (r x) (f x) = Gysin.insert t y := hf x
    change act (r x) (f x) = _
    rcases le_total (r x).r t.r with ht|ht
    · rw [show f x = squeezeStage A I ht y from insert_injective (r x) he,compat]
    · rw [show y = squeezeStage A I ht (f x) from insert_injective t he.symm,compat]
  have hadd (x y : Space A I) : act' (x+y) = act' x + act' y := by
    obtain ⟨t,u,v,hx,hy⟩ : ∃ t : Radius, ∃ u v : Stage A I t,
        Gysin.insert t u = x ∧ Gysin.insert t v = y := by
      rcases le_total (r x).r (r y).r with ht|ht
      · exact ⟨r x,f x,squeezeStage A I ht (f y),hf x,hf y⟩
      · exact ⟨r y,squeezeStage A I ht (f x),f y,hf x,hf y⟩
    rw [← hx,← hy,← map_add,act_apply,act_apply,act_apply]
    simp only [act,map_add]
  have hsmul (c : ℂ_[2]) (x : Space A I) : act' (c • x) = c • act' x := by
    obtain ⟨t,w,rfl⟩ := stage_exists x
    rw [← map_smul,act_apply,act_apply]
    simp only [act,map_smul]
  refine ⟨⟨⟨act',hadd⟩,hsmul⟩,fun t => ⟨s t,U t,fun x => (act_apply t x).symm⟩,?_⟩
  exact fun a u => (act_apply ⟨2,by norm_num⟩ (enter _ (atom a u))).trans (h _ _ _)

end ChowlaAndTwinPrimeOverFqT.Pole.BaseD
end
end

/- BaseDAction -/
section
/-!
# Bounded operators for fractions with prescribed denominator
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.BaseD

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin Dwork Finset MvPolynomial
open scoped Classical

variable {A B I : Type} [Fintype I] [Fintype A] [Fintype B]

namespace Local

variable {U : GD.Base I (Space A I)} {E : Pol 2 I} (e : Local U E)

include e in
theorem fraction (m : ℕ) {P : Pol 2 I} {c : ℝ} {n : ℕ} (hP : Tame P c n) :
    ∃ L : Module.End ℂ_[2] (Space A I), Regular L ∧
      (∀ f : Poly A I, ∃ g, L (embed A I f) = embed A I g) ∧
      (∀ x, U.mul (E^m) (L x) = U.mul P x) ∧
      ∀ r : Radius, ∃ F : EndStage A I r,
        ‖F‖ ≤ c * r.r ^ (2 * (n + e.cost * m + e.cost)) ∧
          ∀ x, Gysin.insert r (F x) = L (Gysin.insert r x) := by
  choose f hf he using e.bounded P m n c hP
  let F := RelD.columns f
  have hp : TameMap F := by
    obtain ⟨k,hk⟩ := exists_nat_ge c
    refine RelD.columns_tame (r:=1) (s:=n+e.cost*m+e.cost+k) (p:=0) ?_
    intro a u b
    unfold F
    rw [RelD.columns_atom,pow_zero,mul_one,one_mul]
    exact (hf a u b).mono (hk.trans (by exact_mod_cast Nat.le_add_left ..)) (by omega)
  refine ⟨hp.extend,hp.regular,fun f => ⟨_,hp.extend_embed f⟩,?_,?_⟩
  · have ha : (U.mul (E^m)).comp hp.extend = U.mul P := by
      apply ((e.mul_reg _).comp hp.regular).ext (e.mul_reg _)
      intro a u
      rw [LinearMap.comp_apply,hp.extend_embed]
      unfold F
      rw [RelD.columns_atom]
      exact he a u
    exact DFunLike.congr_fun ha
  intro r
  have hc : 0 ≤ c * r.r ^ (2 * (n + e.cost * m + e.cost)) :=
    mul_nonneg hP.pos (pow_nonneg r.pos.le _)
  have hcol (a : A) (u : Index I) : ‖enter r (f a u)‖ ≤
      c * r.r ^ (2 * (n + e.cost * m + e.cost)) * (rad 2 r u).val := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (rad 2 r u).property.le)).mpr
    intro b
    refine (enter_tame r (f a u) b (hf a u b)).trans_eq ?_
    change c * r.r ^ _ = _ * r.r ^ (2 * total u)
    rw [mul_assoc,← pow_add]
    congr 2
    omega
  obtain ⟨L,hL,hL'⟩ := columns_stage r r _ hc hcol
  refine ⟨L,hL,eq_on_stage hp.regular L ?_⟩
  intro a u
  rw [hL',hp.extend_embed,insert_enter]
  unfold F
  rw [RelD.columns_atom]

include e in
theorem mul_finite (P : Pol 2 I) (f : Poly A I) :
    ∃ g, U.mul P (embed A I f) = embed A I g := by
  obtain ⟨_,hP⟩ := Gysin.tame_exists P
  obtain ⟨L,_,h,he,_⟩ := e.fraction 0 hP
  obtain ⟨g,hg⟩ := h f
  exact ⟨g,by rw [← he,pow_zero,U.mul_one,hg]⟩

include e in
theorem injective : Function.Injective (U.mul E) := by
  obtain ⟨L,hL,hf,he,_⟩ := e.fraction 1 (Tame.one (n:=0))
  have eq (x) : U.mul E (L x) = x := by simpa only [pow_one,U.mul_one] using he x
  have hinv : L.comp (U.mul E) = LinearMap.id := by
    apply (hL.comp (e.mul_reg E)).ext Regular.id
    intro a u
    rw [LinearMap.comp_apply,LinearMap.id_apply]
    obtain ⟨g,hg⟩ := e.mul_finite E (atom a u)
    obtain ⟨f,hf'⟩ := hf g
    rw [hg,hf',← sub_eq_zero,← map_sub]
    apply e.inj
    rw [map_sub,map_sub,← hf',eq,← hg,sub_self]
  exact Function.LeftInverse.injective (g:=L) (fun x => DFunLike.congr_fun hinv x)

omit [Fintype A] in
theorem injective_pow {D : Pol 2 I} (h : Function.Injective (U.mul D)) (k : ℕ) :
    Function.Injective (U.mul (D^k)) := by
  induction k with
  | zero => rw [pow_zero,map_one]; exact Function.injective_id
  | succ k ih =>
    rw [pow_succ,map_mul]
    exact ih.comp h

end Local

end ChowlaAndTwinPrimeOverFqT.Pole.BaseD
end
end

/- BaseDNear -/
section
/-!
# Inversion for a nearby denominator
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.BaseD

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin Dwork Finset MvPolynomial
open scoped Classical

variable {A B I : Type} [Fintype I] [Fintype A] [Fintype B]

open Filter Topology

variable {U : GD.Base I (Space A I)} {E D : Pol 2 I}

def Reciprocal (U : GD.Base I (Space A I)) (D : Pol 2 I) : Prop :=
  Function.Injective (U.mul D) ∧ ∃ k : ℕ, ∀ r : Radius, ∃ (s : Radius) (_ : s.r ≤ r.r)
    (F : EndStage A I s), (∀ x, ‖F x‖ ≤ s.r ^ (2*k) * ‖x‖) ∧
      ∀ x, U.mul D (Gysin.insert s (F x)) = Gysin.insert s x

private theorem choose_radius {ρ : ℝ} (hρ : ρ < 1) (r : Radius) (k : ℕ) :
    ∃ s : Radius, s.r ≤ r.r ∧ ρ * s.r ^ k < 1 := by
  have h : Tendsto (fun t : ℝ => ρ * t ^ k) (𝓝[>] 1) (𝓝 (ρ * 1 ^ k)) :=
    (show Continuous (fun t : ℝ => ρ * t ^ k) by fun_prop).continuousWithinAt
  rw [one_pow,mul_one] at h
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 1, t < r.r := (tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id).eventually (gt_mem_nhds r.hi)
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨s,hs,hs',he⟩ := (hl.and (hu.and (h.eventually (gt_mem_nhds hρ)))).exists
  exact ⟨⟨s,hs⟩,hs'.le,he⟩

private theorem near_stage (e : Local U E) {S H : Pol 2 I} {k n : ℕ} {ρ : ℝ}
    (hs : Tame S 1 n) (hh : Tame H ρ n) (he : E^k = D*S+H)
    (r : Radius) (hρ : ρ * r.r ^ (2 * (n+e.cost*k+e.cost)) < 1) :
    (∃ F : EndStage A I r, (∀ x, ‖F x‖ ≤ r.r ^ (2 * (n+e.cost*k+e.cost)) * ‖x‖) ∧
      ∀ x, U.mul D (Gysin.insert r (F x)) = Gysin.insert r x) ∧
    ∀ x : Stage A I r, U.mul D (Gysin.insert r x) = 0 → x = 0 := by
  obtain ⟨L,_,_,hL,hL'⟩ := e.fraction k hs
  obtain ⟨T,_,_,hT,hT'⟩ := e.fraction k hh
  obtain ⟨V,hV,hv⟩ := hL' r
  obtain ⟨W,hW,hw⟩ := hT' r
  have hW' : ‖-W‖ < 1 := by rw [norm_neg]; exact hW.trans_lt hρ
  obtain ⟨R,hR,_,hr,_⟩ := neumann_isUnit_ultra (-W) hW' IsUltrametricDist.norm_add_le_max
  have ht (x) : R x = x - W x := by
    change R.toContinuousLinearMap x = _
    rw [hR]
    exact (sub_eq_add_neg _ _).symm
  have hid (x) : U.mul D (Gysin.insert r (V x)) = Gysin.insert r (R x) := by
    rw [ht,map_sub,hv,hw]
    apply Local.injective_pow e.injective k
    rw [map_sub,U.mul_comm,hL,hT,U.mul_mul,he,map_add,LinearMap.add_apply,add_sub_cancel_right]
  refine ⟨⟨V.comp R.symm.toContinuousLinearMap,?_,?_⟩,?_⟩
  · intro x
    rw [one_mul] at hV
    exact (V.le_opNorm (R.symm x)).trans
      (mul_le_mul hV (hr x) (norm_nonneg _) (pow_nonneg r.pos.le _))
  · intro x
    change U.mul D (Gysin.insert r (V (R.symm x))) = _
    rw [hid,R.apply_symm_apply]
  · intro x hx
    apply R.injective
    apply insert_injective r
    rw [← hid,map_zero,map_zero,hv]
    apply Local.injective_pow e.injective k
    rw [U.mul_comm,hL,U.mul_comm,hx,map_zero,map_zero]

theorem reciprocal (e : Local U E) (hn : Near E D) : Reciprocal U D := by
  obtain ⟨k,n,S,H,ρ,hρ,hs,hh,he⟩ := hn
  constructor
  · have hker (x) (hx : U.mul D x = 0) : x = 0 := by
      obtain ⟨r,v,rfl⟩ := stage_exists x
      obtain ⟨s,hle,hr⟩ := choose_radius hρ r (2 * (n+e.cost*k+e.cost))
      have h := (near_stage e hs hh he s hr).2 (squeezeStage A I hle v) hx
      rw [← squeeze_insert hle v,h,map_zero]
    exact fun x y e => sub_eq_zero.mp (hker _ ((map_sub _ x y).trans (sub_eq_zero.mpr e)))
  refine ⟨n+e.cost*k+e.cost,fun r => ?_⟩
  obtain ⟨s,hle,hr⟩ := choose_radius hρ r (2 * (n+e.cost*k+e.cost))
  exact ⟨s,hle,(near_stage e hs hh he s hr).1⟩

end ChowlaAndTwinPrimeOverFqT.Pole.BaseD
end
end

/- BaseDLift -/
section
/-!
# Transferring all columns by a change of localized coordinates
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.BaseD

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin Dwork Finset MvPolynomial
open scoped Classical

variable {A B I : Type} [Fintype I] [Fintype A] [Fintype B]

variable {U : GD.Base I (Space A I)} {V : GD.Base I (Space B I)}
variable {E D : Pol 2 I}

private theorem stage_power {s : Radius} {F : EndStage B I s} {k : ℕ}
    (hf : ∀ x, ‖F x‖ ≤ s.r ^ (2*k) * ‖x‖)
    (he : ∀ x, V.mul E (Gysin.insert s (F x)) = Gysin.insert s x)
    (m : ℕ) (x : Stage B I s) :
    ‖(F^m) x‖ ≤ s.r ^ (2*(k*m)) * ‖x‖ ∧
      V.mul (E^m) (Gysin.insert s ((F^m) x)) = Gysin.insert s x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' F,mul_apply_eq_comp,pow_succ E,← V.mul_mul,he,ih.2]
    refine ⟨(hf _).trans ((mul_le_mul_of_nonneg_left ih.1 (pow_nonneg s.pos.le _)).trans_eq ?_),rfl⟩
    rw [← mul_assoc,← pow_add,Nat.mul_succ k m,Nat.mul_add,add_comm]

private theorem stage_solution (v : Local V D) {s : Radius} {F : EndStage B I s} {k : ℕ}
    (hf : ∀ x, ‖F x‖ ≤ s.r ^ (2*k) * ‖x‖)
    (he : ∀ x, V.mul E (Gysin.insert s (F x)) = Gysin.insert s x)
    (P : Pol 2 I) (m n : ℕ) (hP : Tame P 1 n) :
    ∃ x : Stage B I s,
      ‖x‖ ≤ s.r ^ (2*(k*m+n+v.cost)) * ‖enter s v.one‖ ∧
      V.mul (E^m) (Gysin.insert s x) = V.mul P (embed B I v.one) := by
  obtain ⟨L,_,_,hL,hL'⟩ := v.fraction 0 hP
  obtain ⟨M,hM,hm⟩ := hL' s
  simp only [pow_zero,V.mul_one] at hL
  rw [one_mul,mul_zero,add_zero] at hM
  obtain ⟨h₁,h₂⟩ := stage_power hf he m (M (enter s v.one))
  refine ⟨_,?_,h₂.trans (by rw [hm,hL,insert_enter])⟩
  refine h₁.trans ((mul_le_mul_of_nonneg_left ((M.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) (pow_nonneg s.pos.le _)).trans_eq ?_)
  rw [← mul_assoc,← pow_add,← Nat.mul_add,add_assoc]

private theorem stage_lift (v : Local V D) (h : Reciprocal V E)
    (C : ℕ) (P : A → Index I → Pol 2 I) (m : A → Index I → ℕ)
    (hP : ∀ a u, Tame (P a u) 1 (C * total u + C))
    (hm : ∀ a u, m a u ≤ C * total u + C)
    (r : Radius) : ∃ (s : Radius) (L : Stage A I r →L[ℂ_[2]] Stage B I s),
      ∀ a u, V.mul (E^m a u) (Gysin.insert s (L (enter r (atom a u)))) =
        V.mul (P a u) (embed B I v.one) := by
  obtain ⟨k,hk⟩ := h.2
  let l := k*C+C+1
  have hl : l ≠ 0 := by unfold l; omega
  let t : Radius := ⟨r.r ^ ((l : ℝ)⁻¹), Real.one_lt_rpow r.hi (by positivity)⟩
  obtain ⟨s,hs,F,hf,he⟩ := hk t
  have hs' : s.r^l ≤ r.r := (pow_le_pow_left₀ s.pos.le hs _).trans_eq
    (Real.rpow_inv_natCast_pow r.pos.le hl)
  choose x hx hx' using fun a u => stage_solution v hf he (P a u) (m a u)
    (C * total u + C) (hP a u)
  let M := s.r ^ (2*(k*C+C+v.cost)) * ‖enter s v.one‖
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg s.pos.le _) (norm_nonneg _)
  have hb (a : A) (u : Index I) : ‖x a u‖ ≤ M * (rad 2 r u).val := by
    refine (hx a u).trans ?_
    change _ ≤ s.r ^ _ * _ * (r.r^(2*total u))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (pow_nonneg s.pos.le _) hs' (2*total u)) hM)
    rw [← pow_mul,mul_right_comm,← pow_add]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.hi.le ?_) (norm_nonneg _)
    have hle := Nat.mul_le_mul_left k (hm a u)
    unfold l
    nlinarith
  obtain ⟨L,_,hL⟩ := columns_stage r s x hM hb
  exact ⟨s,L,fun a u => by rw [hL,hx']⟩

theorem lift_atoms (v : Local V D) (h : Reciprocal V E)
    (C : ℕ) (P : A → Index I → Pol 2 I) (m : A → Index I → ℕ)
    (hP : ∀ a u, Tame (P a u) 1 (C * total u + C))
    (hm : ∀ a u, m a u ≤ C * total u + C) :
    ∃ L : Space A I →ₗ[ℂ_[2]] Space B I, Regular L ∧
      ∀ a u, V.mul (E^m a u) (L (embed A I (atom a u))) = V.mul (P a u) (embed B I v.one) := by
  obtain ⟨s,L,hL⟩ := stage_lift v h C P m hP hm ⟨2,by norm_num⟩
  let y := fun a u => Gysin.insert s (L (enter _ (atom a u)))
  have hp (r : Radius) : ∃ (s : Radius) (F : Stage A I r →L[ℂ_[2]] Stage B I s),
      ∀ a u, Gysin.insert s (F (enter r (atom a u))) = y a u := by
    obtain ⟨t,F,hF⟩ := stage_lift v h C P m hP hm r
    exact ⟨t,F,fun a u => Local.injective_pow h.1 _ ((hF a u).trans (hL a u).symm)⟩
  obtain ⟨G,hG,hG'⟩ := from_columns y hp
  refine ⟨G,hG,fun a u => ?_⟩
  rw [hG']
  exact hL _ _

end ChowlaAndTwinPrimeOverFqT.Pole.BaseD
end
end

/- BaseDTransfer -/
section
/-!
# Compatibility of coefficient transport with multiplication
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.BaseD

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin Dwork Finset MvPolynomial
open scoped Classical

variable {A B I : Type} [Fintype I] [Fintype A] [Fintype B]

variable {U : GD.Base I (Space A I)} {V : GD.Base I (Space B I)}
variable {E D : Pol 2 I}

private def Linked (u : Local U E) (v : Local V D)
    (L : Space A I →ₗ[ℂ_[2]] Space B I) (x : Space A I) : Prop :=
  ∃ (m : ℕ) (P : Pol 2 I), U.mul (E^m) x = U.mul P (embed A I u.one) ∧
      V.mul (E^m) (L x) = V.mul P (embed B I v.one)

variable {u : Local U E} {v : Local V D} {L : Space A I →ₗ[ℂ_[2]] Space B I}
variable {x y : Space A I}

section
omit [Fintype A] [Fintype B]
private theorem Linked.zero : Linked u v L 0 := by
  refine ⟨0,0,?_⟩
  simp

private theorem add_denominators {x y w : Space A I} {m n : ℕ} {P Q : Pol 2 I}
    (h : U.mul (E^m) x = U.mul P w) (k : U.mul (E^n) y = U.mul Q w) :
    U.mul (E^(m+n)) (x+y) = U.mul (E^n*P+E^m*Q) w := by
  rw [map_add,pow_add,map_add,LinearMap.add_apply,← U.mul_mul,← U.mul_mul,
    ← U.mul_mul,← U.mul_mul, U.mul_comm (E^m) (E^n) x,h,k]

private theorem Linked.add (h : Linked u v L x) (k : Linked u v L y) :
    Linked u v L (x+y) := by
  obtain ⟨m,P,hx,hx'⟩ := h
  obtain ⟨n,Q,hy,hy'⟩ := k
  exact ⟨m+n,E^n*P+E^m*Q,add_denominators hx hy,by rw [map_add L]; exact add_denominators hx' hy'⟩

private theorem Linked.smul (h : Linked u v L x) (c : ℂ_[2]) : Linked u v L (c • x) := by
  obtain ⟨m,P,hx,hx'⟩ := h
  refine ⟨m,c • P,?_,?_⟩
  · rw [map_smul,hx,map_smul,LinearMap.smul_apply]
  · rw [map_smul,map_smul,hx',map_smul,LinearMap.smul_apply]

private theorem linked_sum {X : Type} (s : Finset X) (f : X → Space A I)
    (hf : ∀ i, Linked u v L (f i)) : Linked u v L (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Linked.zero
  | @insert i s hi ih => rw [sum_insert hi]; exact (hf i).add ih

private theorem linked_poly [Fintype A] (h : ∀ a k, Linked u v L (embed A I (atom a k))) (f : Poly A I) :
    Linked u v L (embed A I f) := by
  rw [RelD.on_columns]
  exact linked_sum _ _ fun a => linked_sum _ _ fun k => (h a k).smul _

private theorem Linked.eval (h : Linked u v L x) (hinj : Function.Injective (V.mul E))
    {m : ℕ} {P : Pol 2 I} (he : U.mul (E^m) x = U.mul P (embed A I u.one)) :
    V.mul (E^m) (L x) = V.mul P (embed B I v.one) := by
  obtain ⟨n,Q,hx,hx'⟩ := h
  have hp : E^m*Q = E^n*P := by
    apply u.faithful
    change U.mul (E^m*Q) _ = U.mul (E^n*P) _
    rw [← U.mul_mul,← U.mul_mul,← hx,← he,U.mul_comm]
  apply Local.injective_pow hinj n
  rw [V.mul_comm (E^n) (E^m),hx',V.mul_mul,V.mul_mul,hp]

end

theorem transfer (u : Local U E) (v : Local V D) (h : Reciprocal V E) :
    ∃ L : Space A I →ₗ[ℂ_[2]] Space B I, Regular L ∧ L (embed A I u.one) = embed B I v.one ∧
      ∀ (P : Pol 2 I) x, L (U.mul P x) = V.mul P (L x) := by
  choose P m hP hm he using u.code
  obtain ⟨L,hL,hL'⟩ := lift_atoms v h u.cost P m hP hm
  have hf (f : Poly A I) : Linked u v L (embed A I f) :=
    linked_poly (fun a k => ⟨m a k,P a k,he a k,hL' a k⟩) f
  refine ⟨L,hL,?_,?_⟩
  · have h₁ := (hf u.one).eval h.1 (m:=0) (P:=1) (by rw [pow_zero])
    simpa only [pow_zero,V.mul_one] using h₁
  intro R
  have hl : L.comp (U.mul R) = (V.mul R).comp L := by
    apply (hL.comp (u.mul_reg R)).ext ((v.mul_reg R).comp hL)
    intro a k
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    obtain ⟨f,hf'⟩ := u.mul_finite R (atom a k)
    rw [hf']
    apply Local.injective_pow h.1 (m a k)
    rw [V.mul_comm,hL' a k,V.mul_mul]
    exact (hf f).eval h.1 (by rw [← hf',U.mul_comm,he a k,U.mul_mul])
  exact DFunLike.congr_fun hl

end ChowlaAndTwinPrimeOverFqT.Pole.BaseD
end
end

/- BaseDBridge -/
section
/-!
# The change of denominator intertwines coordinate derivations
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.BaseD

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin Dwork Finset MvPolynomial
open scoped Classical

variable {A B I : Type} [Fintype I] [Fintype A] [Fintype B]

variable {U : GD.Base I (Space A I)} {V : GD.Base I (Space B I)}
variable {E D : Pol 2 I}

private theorem fix_unit (u : Local U E) (G : Module.End ℂ_[2] (Space A I))
    (hG : Regular G) (hone : G (embed A I u.one) = embed A I u.one)
    (hm : ∀ (P : Pol 2 I) x, G (U.mul P x) = U.mul P (G x)) :
    G = LinearMap.id := by
  apply hG.ext Regular.id
  intro a k
  obtain ⟨P,m,_,_,he⟩ := u.code a k
  apply Local.injective_pow u.injective m
  rw [LinearMap.id_apply,← hm,he,hm,hone]

omit [Fintype B] in
private theorem preserve_der (u : Local U E) (v : Local V D)
    (hi : Function.Injective (V.mul E))
    (L : Space A I →ₗ[ℂ_[2]] Space B I) (hL : Regular L)
    (hu : L (embed A I u.one) = embed B I v.one)
    (hm : ∀ (P : Pol 2 I) x, L (U.mul P x) = V.mul P (L x)) (i : I) :
    L.comp (U.der i) = (V.der i).comp L := by
  apply (hL.comp (u.der_reg i)).ext ((v.der_reg i).comp hL)
  intro a k
  obtain ⟨P,m,_,_,he⟩ := u.code a k
  have h := congrArg (U.der i) he
  rw [U.leibniz,U.leibniz,u.const,map_zero,add_zero] at h
  have h₁ := congrArg L h
  rw [map_add,hm,hm,hm,hu] at h₁
  have h₂ := congrArg L he
  rw [hm,hm,hu] at h₂
  have h₃ := congrArg (V.der i) h₂
  rw [V.leibniz,V.leibniz,v.const,map_zero,add_zero] at h₃
  apply Local.injective_pow hi m
  exact add_left_cancel (h₁.trans h₃.symm)

/-- Nearby denominators give isomorphic localized spaces with the same
coordinate derivations and polynomial actions. -/
theorem bridge (u : Local U E) (v : Local V D) (h₁ : Near E D) (h₂ : Near D E) :
    ∃ L : Bridge U V, L.equiv (embed A I u.one) = embed B I v.one := by
  obtain ⟨L,hL,hL₁,hLm⟩ := transfer u v (reciprocal v h₂)
  obtain ⟨G,hG,hG₁,hGm⟩ := transfer v u (reciprocal u h₁)
  have hleft : G.comp L = LinearMap.id := by
    apply fix_unit u _ (hG.comp hL)
    · rw [LinearMap.comp_apply,hL₁,hG₁]
    · intro P x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,hLm,hGm]
  have hright : L.comp G = LinearMap.id := by
    apply fix_unit v _ (hL.comp hG)
    · rw [LinearMap.comp_apply,hG₁,hL₁]
    · intro P x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,hGm,hLm]
  let ρ : Space A I ≃ₗ[ℂ_[2]] Space B I :=
    LinearEquiv.ofLinearMap L G hright hleft
  exact ⟨⟨ρ,hL,hG,hLm,fun i => DFunLike.congr_fun
    (preserve_der u v (reciprocal v h₂).1 L hL hL₁ hLm i)⟩,hL₁⟩

end ChowlaAndTwinPrimeOverFqT.Pole.BaseD
end
end
