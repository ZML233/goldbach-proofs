import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeADual
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLiftBaseMonic
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinDiv
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFlagDelta
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinOrderDefs

/- FamilyDCubeOps -/
section
/-!
# Homotopies adapted to the faces of a cube

We track a fixed extra filtration during each restriction to an intersection.
The error of the composite homotopy is the composite of the two errors.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Gysin Finset
open scoped Classical

variable {J A I : Type}

namespace Cube

abbrev Operator (A I : Type) := Module.End ℂ_[2] (Poly A I)

variable {D H K : Operator A I}
    {B : J → Submodule ℂ_[2] (Poly A I)} {F : ℕ → Submodule ℂ_[2] (Poly A I)}

def common (B : J → Submodule ℂ_[2] (Poly A I)) (s : Finset J) (x : Poly A I) :=
  ∀ j ∈ s, x ∈ B j

def block (B : J → Submodule ℂ_[2] (Poly A I)) (s : Finset J) :=
  ⨆ j ∈ s, B j

def regular (F : ℕ → Submodule ℂ_[2] (Poly A I)) (H : Operator A I) :=
  TameMap H ∧ ∀ r, ∀ x ∈ F r, H x ∈ F r

def err (D H : Operator A I) : Operator A I := 1 - D*H - H*D

theorem err_apply (D H : Operator A I) (x : Poly A I) :
    err D H x = x - D (H x) - H (D x) := rfl

theorem err_comm (hsq : ∀ x, D (D x) = 0) (H : Operator A I) (x : Poly A I) :
    err D H (D x) = D (err D H x) := by
  simp only [err_apply,map_sub,hsq,map_zero,sub_zero]

theorem err_left (hsq : ∀ x, D (D x) = 0) (H K : Operator A I) (x : Poly A I) :
    err D (H + err D H * K) x = err D H (err D K x) := by
  rw [err_apply,LinearMap.add_apply,LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    map_add,← err_comm hsq,err_apply D K,map_sub,map_sub,err_apply D H x]
  abel

theorem err_right (hsq : ∀ x, D (D x) = 0) (H K : Operator A I) (x : Poly A I) :
    err D (H + K * err D H) x = err D K (err D H x) := by
  rw [err_apply,LinearMap.add_apply,LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    map_add,err_comm hsq,err_apply D K]
  conv => rhs; lhs; lhs; rw [err_apply]
  abel

theorem regular.add (hH : regular F H) (hK : regular F K) : regular F (H+K) :=
  ⟨hH.1.add hK.1,fun r x hx => (F r).add_mem (hH.2 r x hx) (hK.2 r x hx)⟩

theorem regular.mul (hH : regular F H) (hK : regular F K) : regular F (H*K) :=
  ⟨hH.1.mul hK.1,fun r x hx => hH.2 r _ (hK.2 r x hx)⟩

theorem regular.err_map (hD : regular F D) (hH : regular F H) : regular F (err D H) :=
  ⟨(TameMap.one.sub (hD.1.mul hH.1)).sub (hH.1.mul hD.1),fun r x hx =>
    (F r).sub_mem ((F r).sub_mem hx (hD.2 r _ (hH.2 r x hx))) (hH.2 r _ (hD.2 r x hx))⟩

theorem into_block {s : Finset J} {i : J} (hi : i ∈ s) : B i ≤ block B s :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem on_block {Y : Submodule ℂ_[2] (Poly A I)} {s : Finset J}
    (h : ∀ j ∈ s, ∀ x ∈ B j, H x ∈ Y) (x : Poly A I) (hx : x ∈ block B s) :
    H x ∈ Y := by
  have he : block B s ≤ Y.comap H :=
    iSup_le fun j => iSup_le fun hj => fun y hy => h j hj y hy
  exact he hx

theorem common_of_der (hd : ∀ i, ∀ x ∈ B i, D x ∈ B i) {t : Finset J}
    {x : Poly A I} (hx : common B t x) : common B t (D x) :=
  fun j hj => hd j _ (hx j hj)

theorem common_of_err (hd : ∀ i, ∀ x ∈ B i, D x ∈ B i) {t : Finset J}
    (hh : ∀ x, common B t x → common B t (H x)) {x : Poly A I} (hx : common B t x) :
    common B t (err D H x) :=
  fun j hj => (B j).sub_mem ((B j).sub_mem (hx j hj) (hd j _ (hh _ hx j hj)))
    (hh _ (common_of_der hd hx) j hj)

end Cube

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- FamilyDCubeStep -/
section
/-! Restricting the local homotopies to intersections of the given spaces. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Gysin Finset
open scoped Classical

variable {J A I : Type}

namespace Cube


variable {D H K : Operator A I}
    {B : J → Submodule ℂ_[2] (Poly A I)} {F : ℕ → Submodule ℂ_[2] (Poly A I)}

structure adapted (D H : Operator A I) (B : J → Submodule ℂ_[2] (Poly A I))
    (F : ℕ → Submodule ℂ_[2] (Poly A I)) (s t : Finset J) : Prop where
  bounded : regular F H
  zero : ∀ j ∈ s, ∀ x ∈ B j, H x = 0
  stable : ∀ x, common B t x → common B t (H x)
  reduces : ∀ x, common B t x → err D H x ∈ block B s

structure projector (M : Operator A I) (B : J → Submodule ℂ_[2] (Poly A I))
    (F : ℕ → Submodule ℂ_[2] (Poly A I)) (i : J) : Prop where
  bounded : regular F M
  lands : ∀ x, M x ∈ B i
  fixes : ∀ x ∈ B i, M x = x
  stable : ∀ j, ∀ x ∈ B j, M x ∈ B j

variable {s t : Finset J} {M : Operator A I} {i : J}

theorem projector.away (hm : projector M B F i)
    (x : Poly A I) (hx : x ∈ block B (Insert.insert i s)) :
    x - M x ∈ block B s := by
  change (1 - M : Operator A I) x ∈ block B s
  refine on_block ?_ x hx
  intro j hj y hy
  change y - M y ∈ block B s
  rcases mem_insert.mp hj with rfl|hj
  · rw [hm.fixes y hy,sub_self]
    exact Submodule.zero_mem _
  exact into_block hj ((B j).sub_mem hy (hm.stable _ _ hy))

theorem adapted.next (hd : ∀ j, ∀ x ∈ B j, D x ∈ B j) (ht : regular F D)
    (hsq : ∀ x, D (D x) = 0) (h : adapted D H B F s t)
    (k : adapted D K B F (Insert.insert i s) t) (hm : projector M B F i) :
    adapted D (M * (K + err D K * H)) B F s (Insert.insert i t) := by
  let L := K + err D K * H
  have hu (x : Poly A I) (hx : common B (Insert.insert i t) x) : common B t x :=
    fun j hj => hx j (mem_insert_of_mem hj)
  have he (x : Poly A I) (hx : common B (Insert.insert i t) x) :
      L x - M (L x) ∈ block B s := by
    apply hm.away
    rw [show L x = K x + err D K (H x) from rfl,k.zero i (mem_insert_self ..) _ (hx i (mem_insert_self ..)),zero_add]
    exact k.reduces _ (h.stable _ (hu x hx))
  have hl (x : Poly A I) (hx : common B t x) : err D L x ∈ block B s := by
    unfold L
    rw [err_left hsq]
    refine on_block ?_ _ (h.reduces _ hx)
    intro j hj y hy
    have hzero := k.zero j (mem_insert_of_mem hj)
    rw [err_apply,hzero y hy,hzero _ (hd j y hy),map_zero,sub_zero,sub_zero]
    exact into_block hj hy
  refine ⟨hm.bounded.mul (k.bounded.add ((ht.err_map k.bounded).mul h.bounded)),?_,?_,?_⟩
  · intro j hj x hx
    rw [mul_apply_eq_comp,LinearMap.add_apply,mul_apply_eq_comp,h.zero j hj x hx,
      k.zero j (mem_insert_of_mem hj) x hx,map_zero,add_zero,map_zero]
  · intro x hx j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hm.lands _
    refine hm.stable j _ ?_
    have hx' := hu x hx
    exact (B j).add_mem (k.stable _ hx' j hj)
      (common_of_err hd k.stable (h.stable _ hx') j hj)
  intro x hx
  have hh : err D (M * L) x =
      err D L x + D (L x - M (L x)) + (L (D x) - M (L (D x))) := by
    rw [err_apply,err_apply,mul_apply_eq_comp,mul_apply_eq_comp,map_sub]
    abel
  change err D (M * L) x ∈ block B s
  rw [hh]
  exact (block B s).add_mem ((block B s).add_mem (hl _ (hu _ hx))
    (on_block (fun j hj y hy => into_block hj (hd j y hy)) _ (he x hx))) (he _ (common_of_der hd hx))

theorem restrict (hd : ∀ j, ∀ x ∈ B j, D x ∈ B j) (ht : regular F D)
    (hsq : ∀ x, D (D x) = 0) (hm : ∀ i, ∃ M, projector M B F i)
    (hh : ∀ s : Finset J, s.Nonempty → ∃ H, adapted D H B F s ∅)
    (t s : Finset J) (hs : s.Nonempty) : ∃ H, adapted D H B F s t := by
  induction t using Finset.induction_on generalizing s with
  | empty => exact hh s hs
  | @insert i t _ ih =>
    obtain ⟨H,hH⟩ := ih s hs
    obtain ⟨K,hK⟩ := ih (Insert.insert i s) (insert_nonempty ..)
    obtain ⟨M,hM⟩ := hm i
    exact ⟨_,hH.next hd ht hsq hK hM⟩

theorem aggregate (hd : ∀ j, ∀ x ∈ B j, D x ∈ B j) (ht : regular F D)
    (hsq : ∀ x, D (D x) = 0) (hm : ∀ i, ∃ M, projector M B F i)
    (hh : ∀ s : Finset J, s.Nonempty → ∃ H, adapted D H B F s ∅)
    (u : Finset J) : ∃ H, regular F H ∧ (∀ x, common B u (err D H x)) ∧
      ∀ x, common B u x → H x = 0 := by
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨0,⟨TameMap.zero,fun r _ _ => (F r).zero_mem⟩,?_,fun _ _ => rfl⟩
    simp [common]
  | @insert i u _ ih =>
    obtain ⟨H,hH,hE,hZ⟩ := ih
    obtain ⟨K,hK⟩ := restrict hd ht hsq hm hh u {i} (singleton_nonempty _)
    refine ⟨H + K * err D H,hH.add (hK.bounded.mul (ht.err_map hH)),?_,?_⟩
    · intro x
      rw [err_right hsq]
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · have hl : block B {j} ≤ B j := iSup_le fun k => iSup_le fun hk => by
          rw [mem_singleton.mp hk]
        exact hl (hK.reduces _ (hE x))
      exact common_of_err hd hK.stable (hE x) j hj
    intro x hx
    have hx' : common B u x := fun j hj => hx j (mem_insert_of_mem hj)
    rw [LinearMap.add_apply,mul_apply_eq_comp,err_apply,hZ x hx',hZ _ (common_of_der hd hx'),
      map_zero,sub_zero,sub_zero,hK.zero i (mem_singleton_self _) x (hx i (mem_insert_self ..)),add_zero]

end Cube

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- FamilyDCube -/
section
/-! A filtered homotopy for the intersection from homotopies modulo all nonempty sums. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Gysin Finset
open scoped Classical

theorem cube {J A I : Type} [Fintype J] (D : Module.End ℂ_[2] (Gysin.Poly A I))
    (B : J → Submodule ℂ_[2] (Poly A I)) (F : ℕ → Submodule ℂ_[2] (Poly A I))
    (ht : TameMap D) (hsq : ∀ x, D (D x) = 0)
    (hd : ∀ i, ∀ x ∈ B i, D x ∈ B i) (hf : ∀ r, ∀ x ∈ F r, D x ∈ F r)
    (hm : ∀ i, ∃ M : Module.End ℂ_[2] (Poly A I), TameMap M ∧ (∀ x, M x ∈ B i) ∧
      (∀ x ∈ B i, M x = x) ∧ (∀ j, ∀ x ∈ B j, M x ∈ B j) ∧
      (∀ r, ∀ x ∈ F r, M x ∈ F r))
    (hh : ∀ s : Finset J, s.Nonempty → ∃ H : Module.End ℂ_[2] (Poly A I), TameMap H ∧
      (∀ x, x - D (H x) - H (D x) ∈ ⨆ j ∈ s, B j) ∧
      (∀ j ∈ s, ∀ x ∈ B j, H x = 0) ∧ (∀ r, ∀ x ∈ F r, H x ∈ F r)) :
    ∃ H : Module.End ℂ_[2] (Poly A I), TameMap H ∧
      (∀ x j, x - D (H x) - H (D x) ∈ B j) ∧
      (∀ x, (∀ j, x ∈ B j) → H x = 0) ∧ (∀ r, ∀ x ∈ F r, H x ∈ F r) := by
  have hM (i) : ∃ M, Cube.projector M B F i := by
    obtain ⟨M,hMr,hMl,hMf,hMs,hMt⟩ := hm i
    exact ⟨M,⟨hMr,hMt⟩,hMl,hMf,hMs⟩
  have hH (s : Finset J) (hs : s.Nonempty) : ∃ H, Cube.adapted D H B F s ∅ := by
    obtain ⟨H,hHr,hHe,hHz,hHt⟩ := hh s hs
    exact ⟨H,⟨hHr,hHt⟩,hHz,by simp [Cube.common],fun x _ => hHe x⟩
  obtain ⟨H,hR,hE,hZ⟩ := Cube.aggregate hd ⟨ht,hf⟩ hsq hM hH univ
  exact ⟨H,hR.1,fun x j => hE x j (mem_univ _),fun x hx => hZ x (fun j _ => hx j),hR.2⟩

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- FamilyDInterpolation -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N m : ℕ} {β u γ : Fin K → ℂ_[2]}

/-!
Distinct slopes give an integral relation for the parameter by reading
the highest coefficient in the Lagrange interpolation identity.
-/
namespace Centers

variable {S T : Finset (Fin K)}

def independent (n : ℕ) (β : Fin K → ℂ_[2]) : Finset (Finset (Fin K)) :=
  (powersetCard (n+1) univ).filter (fun T => Set.InjOn β ↑T)

lemma independent_card (n : ℕ) (β : Fin K → ℂ_[2]) :
    (independent n β).card ≤ K.choose (n+1) := by
  unfold independent
  refine (card_filter_le _ _).trans ?_
  rw [card_powersetCard,card_univ,Fintype.card_fin]

def weight (n : ℕ) (β : Fin K → ℂ_[2]) (T : Finset (Fin K)) (j : Fin K) : ℂ_[2] :=
  if j ∈ T then (Lagrange.basis T β j).coeff n else 0

def center (n : ℕ) (β u : Fin K → ℂ_[2]) (T : Finset (Fin K)) : ℂ_[2] :=
  -(∑ j ∈ T, weight n β T j * u j)

lemma norm_weight (hb : ∀ j, ‖β j‖ ≤ 1)
    (hsep : ∀ i j, β i ≠ β j → ‖β i - β j‖ = 1)
    (ht : T ∈ independent n β) (j : Fin K) : ‖weight n β T j‖ ≤ 1 := by
  have hi : Set.InjOn β ↑T := (mem_filter.mp ht).2
  unfold weight
  split
  next hj =>
    exact Coordinates.bound_basis hb
      (fun i hi' k hk hik => hsep _ _ (fun h => hik (hi hi' hk h))) j hj n
  simp

lemma norm_center (hb : ∀ j, ‖β j‖ ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hsep : ∀ i j, β i ≠ β j → ‖β i - β j‖ = 1)
    (ht : T ∈ independent n β) : ‖center n β u T‖ ≤ 1 := by
  rw [center,norm_neg]
  refine norm_sum_le_of_forall_le _ _ zero_le_one (fun j _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_weight hb hsep ht j)).trans (hu j)

lemma moment (ht : T ∈ independent n β) (k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ T, weight n β T j * β j ^ k) = if n = k then 1 else 0 := by
  have hi : Set.InjOn β ↑T := (mem_filter.mp ht).2
  have hc := (mem_powersetCard.mp (mem_filter.mp ht).1).2
  have hd : ((Polynomial.X : Polynomial ℂ_[2]) ^ k).degree < T.card := by
    rw [Polynomial.degree_X_pow,hc]
    exact Nat.cast_lt.mpr (Nat.lt_succ_of_le hk)
  have h := congrArg (fun f : Polynomial ℂ_[2] => f.coeff n) (Lagrange.eq_interpolate hi hd)
  rw [Polynomial.coeff_X_pow,Lagrange.interpolate_apply,Polynomial.finsetSum_coeff] at h
  rw [h]
  refine sum_congr rfl fun j hj => ?_
  rw [Polynomial.coeff_C_mul,Polynomial.eval_pow,Polynomial.eval_X,weight,ite_eq_left hj,mul_comm]

lemma relation (ht : T ∈ independent n β) (hs : T ⊆ S) (u : Fin K → ℂ_[2]) :
    ∑ j ∈ S, weight n β T j • eqn n β u j = BaseD.line none (center n β u T) := by
  rw [← sum_subset hs (fun j _ hj => by rw [weight,ite_eq_right hj,zero_smul])]
  have hcol (k : ℕ) (hk : k ≤ n) (i : Var n) :
      (∑ j ∈ T, C (weight n β T j) * (C (β j ^ k) * X i)) =
        C (if n = k then (1:ℂ_[2]) else 0) * X i := by
    rw [← moment ht k hk,map_sum,sum_mul]
    simp only [map_mul,mul_assoc]
  simp only [eqn,← C_mul',mul_add,sum_add_distrib,Finset.mul_sum]
  rw [hcol n le_rfl,ite_eq_left (rfl : n = n),map_one,one_mul,sum_comm (s:=T) (t:=univ)]
  have ht0 : (∑ i : Fin n, ∑ j ∈ T, C (weight n β T j) *
      (C (β j ^ i.val) * X (some i))) = (0 : RingPoly n) := by
    refine sum_eq_zero fun i _ => ?_
    rw [hcol i.val i.isLt.le,ite_eq_right (ne_of_gt i.isLt),map_zero,zero_mul]
  rw [ht0,add_zero,BaseD.line,center,map_neg,sub_neg_eq_add,map_sum,add_comm]
  simp only [map_mul]

end Centers

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- FamilyDBase -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N m : ℕ} {β u γ : Fin K → ℂ_[2]}

/-! The monic polynomial with the chosen centers as roots, counted with multiplicity. -/
namespace Centers

variable {S T : Finset (Fin K)}

lemma parallel {i j : Fin K} (hi : i ∈ S) (hj : j ∈ S) (hβ : β i = β j)
    (hu : ‖u i - u j‖ = 1) (n : ℕ) :
    ∃ c : Fin K → ℂ_[2], (∀ k, ‖c k‖ ≤ 1) ∧
      ∑ k ∈ S, c k • eqn n β u k = 1 := by
  let z := (u i - u j)⁻¹
  let a (i k : Fin K) := if k = i then z else 0
  have hbound (d k) : ‖a d k‖ ≤ 1 := by
    unfold a
    split
    · rw [show z = (u i - u j)⁻¹ from rfl,norm_inv,hu,inv_one]
    simp
  have hsum (i) (hi : i ∈ S) :
      ∑ k ∈ S, a i k • eqn n β u k = z • eqn n β u i := by
    rw [sum_eq_single_of_mem i hi]
    · simp [a]
    exact fun j _ hj => by simp [a,hj]
  refine ⟨fun k => a i k - a j k,fun k => Coordinates.sub_bound (hbound i k) (hbound j k),?_⟩
  simp only [sub_smul,sum_sub_distrib,hsum i hi,hsum j hj]
  have hz : u i - u j ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  rw [← smul_sub,eqn,eqn,hβ,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← map_sub,
    ← C_mul',← map_mul,inv_mul_cancel₀ hz,map_one]

private theorem product_bound (δ : Fin N → ℂ_[2]) (hδ : ∀ i, ‖δ i‖ ≤ 1)
    (s : Finset (Fin N)) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (δ i))).natDegree = s.card ∧
    Coordinates.bounded (∏ i ∈ s, (Polynomial.X - Polynomial.C (δ i))) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp,by simpa using Coordinates.bound_X 0⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi]
    refine ⟨?_,Coordinates.bounded.mul ?_ ih.2⟩
    · rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero
        (Polynomial.monic_prod_X_sub_C δ s).ne_zero,Polynomial.natDegree_X_sub_C,
        ih.1,Nat.add_comm]
    intro k
    rw [Polynomial.coeff_sub]
    exact Coordinates.sub_bound (by simpa using Coordinates.bound_X 1 k)
      (Coordinates.bound_const (hδ _) k)

def base (δ : Fin N → ℂ_[2]) (hδ : ∀ i, ‖δ i‖ ≤ 1) : MonicBase N where
  E := ∏ i, (Polynomial.X - Polynomial.C (δ i))
  monic := Polynomial.monic_prod_X_sub_C δ univ
  deg := by rw [(product_bound δ hδ univ).1,card_univ,Fintype.card_fin]
  unit := (product_bound δ hδ univ).2

private theorem tame_atVar (δ : Fin N → ℂ_[2]) (hδ : ∀ i, ‖δ i‖ ≤ 1) :
    Tame ((base δ hδ).atVar (none : Var n)) 1 N := by
  rw [BaseD.cuts_eq _ (δ:=δ) rfl]
  simpa only [Fintype.card_fin] using BaseD.tame_cuts (none : Var n) hδ

private theorem split_factor (δ : Fin N → ℂ_[2]) (hδ : ∀ i, ‖δ i‖ ≤ 1) (j : Fin N) :
    ∃ r : RingPoly n, Tame r 1 N ∧
      BaseD.line none (δ j) * r = (base δ hδ).atVar none := by
  rw [BaseD.cuts_eq _ (δ:=δ) rfl]
  refine ⟨∏ i ∈ univ.erase j, BaseD.line none (δ i),?_,mul_prod_erase _ _ (mem_univ _)⟩
  have h := Tame.prod (p:=2) (univ.erase j) (fun i => BaseD.line (none : Var n) (δ i))
    (fun _ => 1) (fun i _ => BaseD.tame_line _ (hδ i))
  refine h.mono le_rfl ?_
  rw [sum_const,smul_eq_mul,mul_one]
  exact (card_le_univ _).trans (Fintype.card_fin N).le

lemma reduction (δ : Fin N → ℂ_[2]) (hδ : ∀ i, ‖δ i‖ ≤ 1)
    (hb : ∀ j, ‖β j‖ ≤ 1) (hsep : ∀ i j, β i ≠ β j → ‖β i - β j‖ = 1)
    (hdup : ∀ i j, i ≠ j → β i = β j → ‖u i - u j‖ = 1)
    (hlist : ∀ T ∈ independent n β, ∃ j, δ j = center n β u T)
    (S : Finset (Fin K)) (hs : ¬ admissible n β S) :
    ∃ c : Fin K → ℂ_[2], ∃ r : RingPoly n, (∀ j, ‖c j‖ ≤ 1) ∧ Tame r 1 N ∧
      (∑ j ∈ S, c j • eqn n β u j) * r = (base δ hδ).atVar none := by
  by_cases hi : Set.InjOn β ↑S
  · have hcard : n+1 ≤ S.card := lt_of_not_ge (fun h => hs ⟨h,hi⟩)
    obtain ⟨T,ht,hT⟩ := exists_subset_card_eq hcard
    have ht' : T ∈ independent n β :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hT⟩,hi.mono (coe_subset.mpr ht)⟩
    obtain ⟨j,hj⟩ := hlist T ht'
    obtain ⟨r,hr,he⟩ := split_factor (n:=n) δ hδ j
    exact ⟨weight n β T,r,norm_weight hb hsep ht',hr,by rw [relation ht' ht,← hj,he]⟩
  have hh : ∃ i ∈ S, ∃ j ∈ S, β i = β j ∧ i ≠ j := by
    by_contra! h
    exact hi (fun i hi j hj he => h i hi j hj he)
  obtain ⟨i,hsi,j,hsj,he,hne⟩ := hh
  obtain ⟨c,hc,hc'⟩ := parallel hsi hsj he (hdup i j hne he) n
  exact ⟨c,_,hc,tame_atVar δ hδ,by rw [hc',one_mul]⟩

end Centers

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- FamilyD -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N m : ℕ} {β u γ : Fin K → ℂ_[2]}

/-! Select one center from each residue class, retaining all roots with their
multiplicities in the monic denominator. -/

namespace Centers

private theorem representatives (δ : Fin N → ℂ_[2]) (hδ : ∀ i, ‖δ i‖ ≤ 1)
    (S : Finset (Fin N)) :
    ∃ T ⊆ S, (∀ i ∈ S, ∃ j ∈ T, ‖δ i - δ j‖ < 1) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ‖δ i - δ j‖ = 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Subset.refl _,by simp,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨T,ht,hc,hs⟩ := ih
    by_cases h : ∃ j ∈ T, ‖δ i - δ j‖ < 1
    · refine ⟨T,ht.trans (subset_insert _ _),?_,hs⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact h
      exact hc j hj
    have hsep (j) (hj : j ∈ T) : ‖δ i - δ j‖ = 1 :=
      le_antisymm (Coordinates.sub_bound (hδ i) (hδ j)) (le_of_not_gt (fun e => h ⟨j,hj,e⟩))
    refine ⟨Insert.insert i T,insert_subset_insert i ht,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨j,mem_insert_self ..,by simp⟩
      obtain ⟨k,hk,he⟩ := hc j hj
      exact ⟨k,mem_insert_of_mem hk,he⟩
    intro j hj k hk he
    rcases mem_insert.mp hj with rfl|hjT
    · exact hsep _ ((mem_insert.mp hk).resolve_left he.symm)
    rcases mem_insert.mp hk with rfl|hkT
    · rw [norm_sub_rev]; exact hsep j hjT
    exact hs j hjT k hkT he

theorem poles (δ : Fin N → ℂ_[2]) (hδ : ∀ i, ‖δ i‖ ≤ 1) :
    ∃ (m : ℕ) (p : Gysin.Poles (Fin m)), m ≤ N ∧
      (∀ i, ∃ a, ‖δ i - p.val a‖ < 1) ∧ (∀ a, ∃ i, ‖δ i - p.val a‖ < 1) := by
  obtain ⟨T,_,hc,hs⟩ := representatives δ hδ univ
  let e := T.equivFin.symm
  let p : Gysin.Poles (Fin T.card) :=
    { val := fun a => δ (e a).val
      unit := fun a => hδ _
      sep := fun a b hab => hs _ (e a).property _ (e b).property
        (fun he => hab (e.injective (Subtype.ext he))) }
  refine ⟨T.card,p,(card_le_univ _).trans (Fintype.card_fin _).le,?_,?_⟩
  · intro i
    obtain ⟨j,hj,h⟩ := hc i (mem_univ i)
    refine ⟨e.symm ⟨j,hj⟩,?_⟩
    change ‖δ i - δ (e (e.symm ⟨j,hj⟩)).val‖ < 1
    rw [e.apply_symm_apply]
    exact h
  intro a
  exact ⟨(e a).val,by change ‖p.val a - p.val a‖ < 1; simp⟩

end Centers

open Centers in
theorem family_exists (hn : 0 < n) (hk : n ≤ K)
    (hb : ∀ j, ‖β j‖ ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1) (hg : ∀ j, γ j ≠ 0 → ‖γ j‖ = 1)
    (hsep : ∀ i j, β i ≠ β j → ‖β i - β j‖ = 1)
    (hdup : ∀ i j, i ≠ j → β i = β j → ‖u i - u j‖ = 1) :
    ∃ (N m : ℕ) (A : Family n K N) (p : Gysin.Poles (Fin m)) (δ : Fin N → ℂ_[2]),
      N ≤ K.choose (n+1) ∧ m ≤ N ∧ A.β = β ∧ A.u = u ∧ A.γ = γ ∧
      (∀ i, ‖δ i‖ ≤ 1) ∧ A.base.E = ∏ j, (Polynomial.X - Polynomial.C (δ j)) ∧
      (∀ i, ∃ a, ‖δ i - p.val a‖ < 1) ∧ (∀ a, ∃ i, ‖δ i - p.val a‖ < 1) := by
  let S := independent n β
  let e := S.equivFin.symm
  let δ (i : Fin S.card) := center n β u (e i).val
  have hδ (i) : ‖δ i‖ ≤ 1 := norm_center hb hu hsep (e i).property
  have hlist (T) (ht : T ∈ S) : ∃ j, δ j = center n β u T :=
    ⟨e.symm ⟨T,ht⟩,by simp [δ]⟩
  have hd : Function.Injective (fun j => (β j,u j)) := by
    intro i j h
    by_contra hij
    have he := hdup i j hij (congrArg Prod.fst h)
    have heu : u i = u j := congrArg Prod.snd h
    simp [heu] at he
  let A : Family n K S.card :=
    { β := β
      u := u
      γ := γ
      normβ := hb
      normu := hu
      normγ := hg
      chart := fun s => Classical.choice (chart_exists hn hk hb hu hsep hd s.property)
      base := base δ hδ
      reduce := reduction δ hδ hb hsep hdup hlist }
  obtain ⟨m,p,hm,h₁,h₂⟩ := poles δ hδ
  exact ⟨S.card,m,A,p,δ,independent_card n β,hm,rfl,rfl,rfl,hδ,rfl,h₁,h₂⟩

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- PassApply -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole
open Finset Dwork MvPolynomial Gysin
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {N : ℕ} {A I : Type} [Fintype I]

open RelD

theorem Gysin.applies_of_comparison
    (hc : ∀ {n K N}, (A : Family n K N) → Nonempty A.Comparison)
    (hf : ∀ {n K N}, (A : Family n K N) → (H : A.Comparison) →
      ∀ x, A.low x → H.tame.extend x = 0 → ∃ y, A.finite (x - H.tame.extend y))
    (ht : ∀ {n K N}, (A : Family n K N) → (H : A.Comparison) →
      ∀ {C : Type} [Fintype C] (α : C → ℂ_[2]) (hα : ∀ i, ‖α i‖ ≤ 1),
      A.ChartBridge α hα → A.ScalarBridge α hα →
      ∀ {R : ℕ}, GD.Low (A.diffScalar H) ∧ A.GeneratedScalar H R → A.Assembled α hα R) :
    Gysin.Applies := by
  intro n K hn β u γ hb hu hg hsep hdup ha
  have hk : n ≤ K := by
    refine ha.trans (card_image_le.trans ?_)
    simpa using card_le_univ (univ.filter (fun j => γ j ≠ 0))
  obtain ⟨N,m,A,p,δ,_,_,hb',hu',hg',hδ,he,h1,h2⟩ :=
    family_exists hn hk hb hu hg hsep hdup
  refine ⟨N,A,hb',hu',hg',Fin m,inferInstance,p.val,p.unit,p.sep,?_⟩
  obtain ⟨H⟩ := hc A
  obtain ⟨B⟩ := BaseD.comparison (some (none : Var n)) A.base p.unit p.sep hδ he h1 h2
  obtain ⟨B₀⟩ := BaseD.comparison () A.base p.unit p.sep hδ he h1 h2
  apply ht A H p.val p.unit B B₀
  exact A.flags H (by rw [hg',hb']; exact ha) (hf A H)

end ChowlaAndTwinPrimeOverFqT.Pole

end
end
