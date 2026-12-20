import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDProjBasic
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeADual

/- PassD -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

theorem edgeComponent {M : Type} [AddCommGroup M] [Module ℂ_[2] M]
    (D : Fin n → Module.End ℂ_[2] M) (x : Form (Fin n) M) (U : Finset (Fin n)) :
    exterior D x U = ∑ i ∈ U, sgn 2 U i • D i (x (U.erase i)) := by
  simp only [exterior,LinearMap.sum_apply,Finset.sum_apply]
  change (∑ i, if i ∈ U then sgn 2 U i • D i (x (U.erase i)) else 0) = _
  rw [← sum_filter]
  simp

theorem chainP (D : Module.End ℂ_[2] A.FormsP) (c : Fin n → Module.End ℂ_[2] A.ScalarP)
    (hD : ∀ x, A.unpack (D x) = A.delta (A.unpack x))
    (hC : ∀ i x, A.unpackScalar (c i x) = A.conn i (A.unpackScalar x))
    (x : A.FormsP) (U : Finset (Fin n)) :
    A.component U (D x) = ∑ i ∈ U, sgn 2 U i • c i (A.component (U.erase i) x) := by
  apply A.unpackScalar_inj
  rw [A.component_unpack,hD,delta,edgeComponent,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,hC,component_unpack]

theorem chain (D : Module.End ℂ_[2] A.FormsP) (hd : TameMap D)
    (c : Fin n → Module.End ℂ_[2] A.ScalarP) (hc : ∀ i, TameMap (c i))
    (hD : ∀ x, A.unpack (D x) = A.delta (A.unpack x))
    (hC : ∀ i x, A.unpackScalar (c i x) = A.conn i (A.unpackScalar x))
    (x : A.FormsD) :
    A.change (Dagger (Var n)) (hd.extend x) =
      exterior (fun i => (hc i).extend) (A.change (Dagger (Var n)) x) := by
  funext U
  rw [edgeComponent]
  let F (i : Fin n) := sgn 2 U i • (hc i).extend.comp (A.dagComponent (U.erase i))
  have he : (A.dagComponent U).comp hd.extend = ∑ i ∈ U, F i := by
    apply Regular.ext ((A.component_regular U).comp hd.regular) (Regular.sum U F
      fun i _ => ((hc i).regular.comp (A.component_regular (U.erase i))).smul _)
    intro a u
    have hv (V : Finset (Fin n)) (z : A.FormsP) :
        A.dagComponent V (embed _ _ z) = embed _ _ (A.component V z) := A.change_embed z V
    rw [LinearMap.comp_apply,TameMap.extend_embed,hv,A.chainP D c hD hC,map_sum,
      LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul]
    dsimp only [F,LinearMap.smul_apply,LinearMap.comp_apply]
    rw [hv,TameMap.extend_embed]
  change ((A.dagComponent U).comp hd.extend) x = _
  rw [he,LinearMap.sum_apply]
  rfl

theorem low_extend (F : Module.End ℂ_[2] A.FormsP) (hF : TameMap F)
    (hl : ∀ x, A.low_poly (F x)) (x : A.FormsD) : A.low (hF.extend x) := by
  intro s a T e he j
  by_contra hn
  obtain ⟨r,w,rfl⟩ := stage_exists x
  obtain ⟨t,U,hU⟩ := hF.regular r
  let P : Stage A.Tag (Var n) t →L[ℂ_[2]] Stage A.Tag (Var n) t :=
    ContinuousLinearMap.pi fun _ =>
      ((WeightedC0.coordCLM e).comp (ContinuousLinearMap.proj (s,a,T))).smulRight (basic 2 t e)
  have hp : P.comp U = 0 := by
    apply stage_ext
    intro b v
    funext d
    change U (enter r (atom b v)) (s,a,T) e • basic 2 t e = 0
    have hv : U (enter r (atom b v)) (s,a,T) e = 0 := by
      change (Gysin.insert t (U (enter r (atom b v))) (s,a,T)).val e = 0
      rw [hU,insert_enter,TameMap.extend_embed]
      exact Classical.byContradiction fun h => hn (hl _ s a T e h j)
    rw [hv,zero_smul]
  apply he
  rw [← hU w]
  change U w (s,a,T) e = 0
  have hz : U w (s,a,T) e • basic 2 t e = 0 :=
    congrFun (DFunLike.congr_fun hp w) (s,a,T)
  have hz' := DFunLike.congr_fun hz e
  simpa [basic,WeightedC0.single_apply] using hz'

theorem high_reduce (D : Module.End ℂ_[2] A.FormsP) (hd : TameMap D)
    (H : Module.End ℂ_[2] A.FormsP) (hh : TameMap H)
    (hl : ∀ x, A.low_poly (x - D (H x) - H (D x))) (x : A.FormsD) (hx : hd.extend x = 0) :
    ∃ y, A.low (x - hd.extend y) := by
  let F := LinearMap.id (M:=A.FormsP) (R:=ℂ_[2]) - D.comp H - H.comp D
  have ht : TameMap F := (TameMap.id.sub (hd.comp hh)).sub (hh.comp hd)
  have minus {f g : Module.End ℂ_[2] A.FormsD} (hf : Regular f) (hg : Regular g) :
      Regular (f-g) := by
    convert hf.add (hg.smul (-1)) using 1
    ext z b
    simp [sub_eq_add_neg]
  have he : ht.extend = LinearMap.id - hd.extend.comp hh.extend - hh.extend.comp hd.extend := by
    apply Regular.ext ht.regular (minus (minus Regular.id (hd.regular.comp hh.regular))
      (hh.regular.comp hd.regular))
    intro a u
    simp only [TameMap.extend_embed,F,LinearMap.sub_apply,LinearMap.comp_apply,
      LinearMap.id_apply,map_sub]
  have hs := A.low_extend F ht hl x
  rw [he,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.id_apply,hx,map_zero,sub_zero] at hs
  exact ⟨hh.extend x,hs⟩

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- PassHorizontal -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

def horizontal (r : ℕ) : Submodule ℂ_[2] A.FormsP := {
  carrier := {x | ∀ s a T (u : Index (Var n)), (x (s,a,T)).coeff (expn u) ≠ 0 →
    r < s.val.card ∨ (r = s.val.card ∧ ∀ i : Fin n, r ≤ i.val → i ∈ T)}
  zero_mem' := by
    intro s a T u h
    exact False.elim (h rfl), add_mem' := by
    intro x y hx hy s a T u h
    change (x (s,a,T)).coeff (expn u) + (y (s,a,T)).coeff (expn u) ≠ 0 at h
    by_cases he : (x (s,a,T)).coeff (expn u) = 0
    · rw [he,zero_add] at h
      exact hy s a T u h
    exact hx s a T u he
  smul_mem' := by
    intro c x hx s a T u h
    rw [Pi.smul_apply,coeff_smul] at h
    exact hx s a T u (fun he => h (by rw [he,smul_zero])) }

theorem mem_horizontal (r : ℕ) (x : A.FormsP) :
    x ∈ A.horizontal r ↔ ∀ s a T (u : Index (Var n)), (x (s,a,T)).coeff (expn u) ≠ 0 →
      r < s.val.card ∨ (r = s.val.card ∧ ∀ i : Fin n, r ≤ i.val → i ∈ T) := Iff.rfl

def rankForms (r : ℕ) : Submodule ℂ_[2] A.FormsP := {
  carrier := {x | ∀ U, A.rankGe r (A.component U x)}
  zero_mem' := by
    intro U
    rw [map_zero]
    exact rankGe.zero A r, add_mem' := by
    intro x y hx hy U
    rw [map_add]
    exact (hx U).add (hy U)
  smul_mem' := by
    intro c x hx U
    rw [map_smul]
    exact (hx U).smul c }

theorem mem_rankForms (r : ℕ) (x : A.FormsP) :
    x ∈ A.rankForms r ↔ ∀ U, A.rankGe r (A.component U x) := Iff.rfl

def filtration (d : ℕ) := if d % 2 = 0 then A.rankForms (d / 2) else A.horizontal (d / 2)

theorem filtration_even (r : ℕ) : A.filtration (2*r) = A.rankForms r := by
  rw [filtration,ite_eq_left (by omega),show 2*r/2 = r by omega]

theorem filtration_odd (r : ℕ) : A.filtration (2*r+1) = A.horizontal r := by
  rw [filtration,ite_eq_right (by omega),show (2*r+1)/2 = r by omega]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end
