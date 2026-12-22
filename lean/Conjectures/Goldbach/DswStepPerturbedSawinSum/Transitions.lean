import Conjectures.Goldbach.DswStepPerturbedSawinSum.Generators
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Tensor
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Theta
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Spectral
import Conjectures.Goldbach.DswStepPerturbedSawinSum.SingleRow
import Mathlib
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Cartier

/- RankLift -/
section
open Dwork TgfqtShortProof.Toric Finset Fruit.Silent.Tate
open Fruit.Rank.Tate (Ball Travel Presentation extend wordWeight)
open scoped Classical
noncomputable section
namespace Fruit.Rank.Lift

variable {p : ℕ} [Fact p.Prime] {E K J Y : Type}

def factor (E : Type) (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p]) (j : J) :
    Operator p E J :=
  q • mulVar (π j) + a j • ContinuousLinearMap.id _ _

lemma factor_apply (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p]) (j : J)
    (x : Coeffs p E J) :
    factor E π q a j x = q • mulVar (π j) x + a j • x := rfl

def Paid (ρ : ℝ) (w : E → ℕ) (x : Coeffs p E J) : Prop :=
  ∀ z, ‖x z‖ ≤ ρ ^ wordWeight w z

lemma paid_norm {ρ : ℝ} {w : E → ℕ} {x : Coeffs p E J} (h : Paid ρ w x)
    (hr : 0 ≤ ρ) (hu : ρ ≤ 1) : ‖x‖ ≤ 1 := by
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  intro z
  rw [PosReal.one_val,mul_one]
  exact (h z).trans (pow_le_one₀ hr hu)

lemma factor_paid {ρ : ℝ} (hr : 0 ≤ ρ) {w : E → ℕ}
    (π : Equiv.Perm J) {q : ℂ_[p]} (hq : ‖q‖ ≤ ρ)
    {a : J → ℂ_[p]} (ha : ∀ j, ‖a j‖ ≤ 1) (j : J)
    {x : Coeffs p E J} (hx : Paid ρ w x) : Paid ρ w (factor E π q a j x) := by
  rintro ⟨e,v⟩
  rw [factor_apply, WeightedC0.add_apply, WeightedC0.smul_apply, WeightedC0.smul_apply]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le
  · rw [mulVar, shift_coeff]
    split
    · rename_i hj
      have he : (v - Finsupp.single (π j) 1).degree + 1 = v.degree := by
        have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hj)
        rwa [map_add,Finsupp.degree_single] at h
      rw [norm_mul]
      apply le_trans (mul_le_mul hq (hx _) (norm_nonneg _) hr)
      change ρ * ρ ^ (w e + (v - Finsupp.single (π j) 1).degree) ≤ ρ ^ (w e + v.degree)
      rw [← pow_succ',add_assoc,he]
    · rw [mul_zero,norm_zero]
      exact pow_nonneg hr _
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans (hx _)

/- Extend prescribed generator images by the affine word action. The
input has infinitely many parameter coefficients. The output is an
actual continuous map on the same space used in the trace comparison. -/
theorem of_constants {ρ : ℝ} (hr : 0 ≤ ρ) (w : E → ℕ)
    (π : Equiv.Perm J) {q : ℂ_[p]} (hq : ‖q‖ ≤ ρ) {a : J → ℂ_[p]}
    (ha : ∀ j, ‖a j‖ ≤ 1) {T : Operator p E J} (ht : Semilinear T π q a)
    (h0 : ∀ e, Paid ρ w (T (basis p e 0))) : Travel ρ (wordWeight w) T := by
  rintro ⟨e,v⟩
  change Paid ρ w (T (basis p e v))
  induction v using steps with
  | hz => exact h0 e
  | hs v j ih =>
    rw [← shift_basis]
    change Paid ρ w (T (mulVar j (basis p e v)))
    rw [ht j]
    exact factor_paid hr π hq ha j ih

theorem assemble [Fintype E] [Fintype J] {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (w : E → ℕ) (π : Equiv.Perm J) {q : ℂ_[p]} (hq : ‖q‖ ≤ ρ) {a : J → ℂ_[p]}
    (ha : ∀ j, ‖a j‖ ≤ 1) (f : E → Coeffs p E J) (hf : ∀ e, Paid ρ w (f e)) :
    ∃ T : Operator p E J, (∀ e, T (basis p e 0) = f e) ∧
      Semilinear T π q a ∧ Travel ρ (wordWeight w) T := by
  let T := branch π (hq.trans hu) ha f
  have ht : Semilinear T π q a := branch_semilinear _ _ _ _
  have he (e : E) : T (basis p e 0) = f e := by simp [T,branch_constant]
  exact ⟨T,he,ht,of_constants hr w π hq ha ht (fun e => by rw [he]; exact hf e)⟩

/-- Free presentation with original column parameters on both chain groups. -/
structure Parametric (p : ℕ) [Fact p.Prime] (E K J Y : Type) extends
    Presentation (padicValSubring p) (E × (J →₀ ℕ)) Y (K × (J →₀ ℕ)) where
  offset : E → ℕ
  degrees : source = wordWeight offset
  col : J → Ball p Y →L[ℂ_[p]] Ball p Y
  aug_var : ∀ j x, Fruit.Rank.Tate.extend aug (mulVar j x) = col j (Fruit.Rank.Tate.extend aug x)
  bd_var : ∀ j x, Fruit.Rank.Tate.extend bd (mulVar j x) = mulVar j (Fruit.Rank.Tate.extend bd x)

variable (C D : Parametric p E K J Y)

def Covers (F : Ball p Y →L[ℂ_[p]] Ball p Y) : Prop :=
  ∀ x, Fruit.Rank.Tate.extend D.aug (Fruit.Rank.Tate.extend D.split.back (F (Fruit.Rank.Tate.extend C.aug x))) = F (Fruit.Rank.Tate.extend C.aug x)

def Compatible (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p])
    (F : Ball p Y →L[ℂ_[p]] Ball p Y) : Prop :=
  ∀ j x, F (Fruit.Rank.Tate.extend C.aug (mulVar j x)) =
    q • D.col (π j) (F (Fruit.Rank.Tate.extend C.aug x)) + a j • F (Fruit.Rank.Tate.extend C.aug x)

theorem propagate (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p])
    (F : Ball p Y →L[ℂ_[p]] Ball p Y) (hs : Compatible C D π q a F)
    (T : Operator p E J) (ht : Semilinear T π q a)
    (h0 : ∀ e, Fruit.Rank.Tate.extend D.aug (T (basis p e 0)) = F (Fruit.Rank.Tate.extend C.aug (basis p e 0))) :
    ∀ x, Fruit.Rank.Tate.extend D.aug (T x) = F (Fruit.Rank.Tate.extend C.aug x) := by
  have he : (Fruit.Rank.Tate.extend D.aug).comp T = F.comp (Fruit.Rank.Tate.extend C.aug) := by
    apply ext_basis
    intro e v
    change Fruit.Rank.Tate.extend D.aug (T (basis p e v)) = F (Fruit.Rank.Tate.extend C.aug (basis p e v))
    induction v using steps with
    | hz => exact h0 e
    | hs v j ih =>
      rw [← shift_basis]
      change Fruit.Rank.Tate.extend D.aug (T (mulVar j (basis p e v))) =
        F (Fruit.Rank.Tate.extend C.aug (mulVar j (basis p e v)))
      rw [ht j, hs j, map_add, map_smul, map_smul, D.aug_var, ih]
  exact fun x => DFunLike.congr_fun he x

structure Lifting (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p]) (ρ : ℝ)
    (F : Ball p Y →L[ℂ_[p]] Ball p Y) where
  base : Operator p E J
  upper : Operator p K J
  base_var : Semilinear base π q a
  upper_var : Semilinear upper π q a
  square : ∀ x, Fruit.Rank.Tate.extend D.aug (base x) = F (Fruit.Rank.Tate.extend C.aug x)
  chain : ∀ x, Fruit.Rank.Tate.extend D.bd (upper x) = base (Fruit.Rank.Tate.extend C.bd x)
  base_cost : Travel ρ D.source base
  upper_cost : Travel ρ D.rel upper

theorem lift [Fintype E] [Fintype J] {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (π : Equiv.Perm J) {q : ℂ_[p]} (hq : ‖q‖ ≤ ρ)
    {a : J → ℂ_[p]} (ha : ∀ j, ‖a j‖ ≤ 1)
    (F : Ball p Y →L[ℂ_[p]] Ball p Y)
    (hf : Travel ρ D.target F) (hc : Covers C D F) (hs : Compatible C D π q a F) :
    Nonempty (Lifting C D π q a ρ F) := by
  let f (e : E) := Fruit.Rank.Tate.extend D.split.back (F (Fruit.Rank.Tate.extend C.aug (basis p e 0)))
  have hb := (hf.pre hr _ (Tate.norm_extend C.aug)).post hr hu D.split.back_low.lower
  rw [D.degrees] at hb
  obtain ⟨T,ht,hts,htb⟩ := assemble hr hu D.offset π hq ha f (fun e => hb (e,0))
  have h0 (e : E) : Fruit.Rank.Tate.extend D.aug (T (basis p e 0)) = F (Fruit.Rank.Tate.extend C.aug (basis p e 0)) := by
    rw [ht]
    exact hc _
  have he := propagate C D π q a F hs T hts h0
  let U := (Fruit.Rank.Tate.extend D.split.retract).comp (T.comp (Fruit.Rank.Tate.extend C.bd))
  have hd (x : Coeffs p K J) : Fruit.Rank.Tate.extend D.bd (U x) = T (Fruit.Rank.Tate.extend C.bd x) := by
    have hz := DFunLike.congr_fun C.completed_zero x
    change Fruit.Rank.Tate.extend C.aug (Fruit.Rank.Tate.extend C.bd x) = 0 at hz
    have hv := DFunLike.congr_fun D.completed_sum (T (Fruit.Rank.Tate.extend C.bd x))
    change Fruit.Rank.Tate.extend D.bd (U x) + Fruit.Rank.Tate.extend D.split.back (Fruit.Rank.Tate.extend D.aug (T (Fruit.Rank.Tate.extend C.bd x))) =
      T (Fruit.Rank.Tate.extend C.bd x) at hv
    rwa [he,hz,map_zero,map_zero,add_zero] at hv
  rw [← D.degrees] at htb
  refine ⟨⟨T,U,hts,?_,he,hd,htb,?_⟩⟩
  · intro j x
    apply D.completed_inj
    rw [hd, C.bd_var, hts j, map_add, map_smul, map_smul, D.bd_var, hd]
  · exact (htb.pre hr _ (Tate.norm_extend C.bd)).post hr hu D.split.retract_low.lower

/- Identification of the polynomial translations with the parameter
shifts in the continuous trace comparison. -/
theorem translation (j : J) :
    Fruit.Rank.Tate.extend (Tate.translate (padicValSubring p) j) =
      (mulVar j : Operator p E J) := by
  apply ext_basis
  intro e m
  rw [mulVar, shift_basis]
  change Fruit.Rank.Tate.extend (Tate.translate (padicValSubring p) j) (Tate.basis p (e,m)) =
    Tate.basis p (e,m + Line.inc j)
  rw [Tate.extend_basis]
  change Tate.includeFinite (Tate.translate (padicValSubring p) j
    (Tate.unitVec _ (e,m))) = _
  rw [Tate.translate_unit]
  exact Tate.include_single _

variable {B : Type} [Fintype B]

def positive (a : B → padicValSubring p) (ha : Line.Nodes a)
    (U : Finset B) (t : ℕ) (hb : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B+1)
    (hp : 1 ≤ t) (he : U.card = t-1) :
    Parametric p (Line.Generator U t) Empty (Option B) (Line.Index B) where
  toPresentation := Line.freePresentation a 1 ha U t hb ht hp he
  offset := Line.generatorShift U t
  degrees := rfl
  col j := Fruit.Rank.Tate.extend (Line.column a 1 j)
  aug_var j v := by
    have hh := congrArg (fun A => Fruit.Rank.Tate.extend A) (Line.free_param a 1 U t j)
    simp only [Tate.extend_comp, translation] at hh
    exact DFunLike.congr_fun hh v
  bd_var j v := by
    change Fruit.Rank.Tate.extend (0 : Tate.Lattice p (Empty × Line.Mon B) →ₗ[padicValSubring p]
      Tate.Lattice p (Line.Source U t)) _ = mulVar j (Fruit.Rank.Tate.extend (0 : Tate.Lattice p
      (Empty × Line.Mon B) →ₗ[padicValSubring p] Tate.Lattice p (Line.Source U t)) v)
    rw [Tate.extend_zero, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, map_zero]

def zeroLayer (a : B → padicValSubring p) (ha : Line.Nodes a)
    (hb : 1 ≤ Fintype.card B) :
    Parametric p (Option B) Unit (Option B) (Line.Index B) where
  toPresentation := Line.columnPresentation a 1 ha hb
  offset _ := 0
  degrees := by
    funext i
    change i.2.degree = 0 + i.2.degree
    rw [zero_add]
  col j := Fruit.Rank.Tate.extend (Line.column a 1 j)
  aug_var j v := by
    have hh := congrArg (fun A => Fruit.Rank.Tate.extend A) (Line.col_param a 1 j)
    simp only [Tate.extend_comp, translation] at hh
    exact DFunLike.congr_fun hh v
  bd_var j v := by
    have hh := congrArg (fun A => Fruit.Rank.Tate.extend A) (Line.diagonal_param (padicValSubring p) j)
    simp only [Tate.extend_comp, translation] at hh
    exact DFunLike.congr_fun hh v

def Live (x : Ball p Y) : Prop := ∀ j, ¬C.valid j → x j = 0

lemma live_image (x : Coeffs p E J) : Live C (Fruit.Rank.Tate.extend C.aug x) := by
  intro j hj
  apply norm_le_zero_iff.mp
  apply Tate.output_bound (Fruit.Rank.Tate.extend C.aug) x j le_rfl
  intro i
  have hh := C.aug_mem (Tate.unit_mem (i := i) le_rfl)
  have hz (n : ℕ) (u : Tate.Lattice p Y)
      (hu : u ∈ Tate.validSlice (padicValSubring p) C.target C.valid n) : u j = 0 := by
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,hk,_,rfl⟩ := hy
      have hn : j ≠ k := by rintro rfl; exact hj hk
      exact Finsupp.single_eq_of_ne hn
    | zero => rfl
    | add x y _ _ hx hy => rw [Finsupp.add_apply,hx,hy,add_zero]
    | smul c y _ hy => rw [Finsupp.smul_apply,hy,smul_zero]
  rw [Tate.extend_matrix]
  change ‖x i‖ * ‖(C.aug (Tate.unitVec _ i) j : ℂ_[p])‖ ≤ 0
  rw [hz _ _ hh]
  change ‖x i‖ * ‖(0 : ℂ_[p])‖ ≤ 0
  rw [norm_zero,mul_zero]

lemma live_fixed (x : Ball p Y) (hx : Live C x) :
    Fruit.Rank.Tate.extend C.aug (Fruit.Rank.Tate.extend C.split.back x) = x := by
  let T := (Fruit.Rank.Tate.extend C.aug).comp (Fruit.Rank.Tate.extend C.split.back)
  have he (i : Y) (hi : C.valid i) : T (Tate.basis p i) = Tate.basis p i := by
    rw [show T = Fruit.Rank.Tate.extend (C.aug.comp C.split.back) from (Tate.extend_comp _ _).symm,
      Tate.extend_basis, LinearMap.comp_apply]
    change Tate.includeFinite (C.aug (C.split.back (Tate.unitVec _ i))) = _
    rw [C.split.section_valid i hi]
    exact Tate.include_single _
  have ht := (hasSum_points x).map T T.continuous
  have hu : T ∘ (fun i => x i • pt _ i) = fun i => x i • pt _ i := by
    funext i
    change T (x i • Tate.basis p i) = x i • Tate.basis p i
    by_cases hi : C.valid i
    · rw [map_smul, he i hi]
    · rw [hx i hi,zero_smul,map_zero]
  rw [hu] at ht
  exact ht.unique (hasSum_points x)

theorem lift_live [Fintype E] [Fintype J] {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (π : Equiv.Perm J) {q : ℂ_[p]} (hq : ‖q‖ ≤ ρ)
    {a : J → ℂ_[p]} (ha : ∀ j, ‖a j‖ ≤ 1)
    (F : Ball p Y →L[ℂ_[p]] Ball p Y)
    (hf : Travel ρ D.target F) (hv : ∀ x, Live C x → Live D (F x))
    (hs : ∀ j x, Live C x →
      F (C.col j x) = q • D.col (π j) (F x) + a j • F x) :
    Nonempty (Lifting C D π q a ρ F) := by
  apply lift C D hr hu π hq ha F hf
  · exact fun x => live_fixed D _ (hv _ (live_image C x))
  · intro j x
    rw [C.aug_var]
    exact hs _ _ (live_image C x)

/- The total affine substitution of a pair is computed on the input
variable. Its constant term uses the permutation of the first step. -/
section
variable {C D} {H : Parametric p E K J Y} {π σ : Equiv.Perm J}
  {q r : ℂ_[p]} {a b : J → ℂ_[p]} {ρ : ℝ}
  {F G : Ball p Y →L[ℂ_[p]] Ball p Y}

lemma combined {T V : Operator p E J} (ht : Semilinear T π q a)
    (hv : Semilinear V σ r b) :
    Semilinear (V.comp T) (π.trans σ) (q*r) (fun j => q*b (π j)+a j) := by
  intro j x
  simp only [ContinuousLinearMap.comp_apply, ht j, map_add, map_smul, hv (π j),
    Equiv.trans_apply, smul_add, smul_smul, add_smul, add_assoc]

lemma travel_norm {I Z : Type} {h : Z → ℕ}
    {V : Ball p I →L[ℂ_[p]] Ball p Z}
    (hv : Travel ρ h V) (hr : 0 ≤ ρ) (hu : ρ ≤ 1) : ‖V‖ ≤ 1 := by
  apply V.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  apply (WeightedC0.norm_le_iff (norm_nonneg x)).mpr
  intro j
  rw [PosReal.one_val, mul_one]
  apply Tate.output_bound V x j (norm_nonneg x)
  intro i
  exact (mul_le_of_le_one_right (norm_nonneg _) ((hv i j).trans
    (pow_le_one₀ hr hu))).trans (Tate.term_norm x i)

def Lifting.comp (N : Lifting D H σ r b ρ G) (M : Lifting C D π q a ρ F)
    (hr : 0 ≤ ρ) (hu : ρ ≤ 1) :
    Lifting C H (π.trans σ) (q*r) (fun j => q*b (π j)+a j) ρ (G.comp F) where
  base := N.base.comp M.base
  upper := N.upper.comp M.upper
  base_var := combined M.base_var N.base_var
  upper_var := combined M.upper_var N.upper_var
  square x := by
    rw [ContinuousLinearMap.comp_apply,N.square,M.square,ContinuousLinearMap.comp_apply]
  chain x := by
    rw [ContinuousLinearMap.comp_apply,N.chain,M.chain,ContinuousLinearMap.comp_apply]
  base_cost := N.base_cost.pre hr _ (travel_norm M.base_cost hr hu)
  upper_cost := N.upper_cost.pre hr _ (travel_norm M.upper_cost hr hu)

/- The choice of lifts can change the free maps. A homotopy with the
same output estimate is forced by injectivity of the boundary. -/
theorem homotopy (M N : Lifting C D π q a ρ F) (hr : 0 ≤ ρ) (hu : ρ ≤ 1) :
    ∃ L : Coeffs p E J →L[ℂ_[p]] Coeffs p K J,
      (∀ x, Fruit.Rank.Tate.extend D.bd (L x) = M.base x - N.base x) ∧
      (∀ x, L (Fruit.Rank.Tate.extend C.bd x) = M.upper x - N.upper x) ∧
      (∀ j x, L (mulVar j x) = q • mulVar (π j) (L x) + a j • L x) ∧
      Travel ρ D.rel L := by
  let L := (Fruit.Rank.Tate.extend D.split.retract).comp (M.base - N.base)
  have h (x : Coeffs p E J) : Fruit.Rank.Tate.extend D.bd (L x) = M.base x - N.base x := by
    have he := DFunLike.congr_fun D.completed_sum (M.base x - N.base x)
    change Fruit.Rank.Tate.extend D.bd (L x) + Fruit.Rank.Tate.extend D.split.back (Fruit.Rank.Tate.extend D.aug (M.base x - N.base x)) =
      M.base x - N.base x at he
    rwa [map_sub (Fruit.Rank.Tate.extend D.aug), M.square, N.square, sub_self, map_zero, add_zero] at he
  refine ⟨L,h,?_,?_,?_⟩
  · intro x
    apply D.completed_inj
    rw [h, map_sub, M.chain, N.chain]
  · intro j x
    apply D.completed_inj
    rw [h, M.base_var j, N.base_var j, map_add, map_smul, map_smul, D.bd_var, h, map_sub,
      smul_sub, smul_sub]
    abel
  · have ht : Travel ρ D.source (M.base - N.base) := by
      intro i j
      rw [ContinuousLinearMap.sub_apply, WeightedC0.sub_apply, sub_eq_add_neg]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_neg]
      exact max_le (M.base_cost i j) (N.base_cost i j)
    exact ht.post hr hu D.split.retract_low.lower

end

end Fruit.Rank.Lift
end
end

/- RankPeriod -/
section
open Dwork TgfqtShortProof TgfqtShortProof.Toric Finset
open Fruit.Rank.Tate (Ball Travel extend)
open Fruit.Silent.Tate
open scoped Classical
noncomputable section
namespace Fruit.Rank.Lift

variable {p : ℕ} [Fact p.Prime] {B : Type} [Fintype B]

theorem step_rate (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ ≤ Raw.rate p := by
  rw [teich_norm_p, ← Raw.rate_eq]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
    (LinearTheta.prime_gt p).le (by norm_num))

def Supported (t : ℕ) (x : Ball p (Line.Index B)) : Prop :=
  ∀ i, ¬Line.usable t i → x i = 0

abbrev RowOp (p : ℕ) [Fact p.Prime] (B : Type) :=
  Ball p (Line.Index B) →L[ℂ_[p]] Ball p (Line.Index B)

structure Step (a b : B → padicValSubring p) (t : ℕ)
    (digit : Option B → ℕ) (U : RowOp p B) : Prop where
  cost : Travel (Raw.rate p) Line.indexWeight U
  live : ∀ x, Supported t x → Supported t (U x)
  col : ∀ j x, Supported t x →
    U (Fruit.Rank.Tate.extend (Line.column a 1 j) x) =
      (p : ℂ_[p]) • Fruit.Rank.Tate.extend (Line.column b 1 j) (U x) + (digit j : ℂ_[p]) • U x

variable {a b : B → padicValSubring p} {t : ℕ} {digit : Option B → ℕ} {U : RowOp p B}

theorem Step.free (s : Step a b t digit U) (ha : Line.Nodes a) (hb : Line.Nodes b)
    (E : Finset B) (hc : 1 ≤ Fintype.card B) (ht : t ≤ Fintype.card B+1)
    (hp : 1 ≤ t) (he : E.card = t-1) :
    Nonempty (Lifting (positive a ha E t hc ht hp he) (positive b hb E t hc ht hp he)
      (Equiv.refl _) p (fun j => (digit j : ℂ_[p])) (Raw.rate p) U) :=
  lift_live _ _ (Raw.rate_pos p).le (Raw.rate_lt_one p).le (Equiv.refl _) (step_rate p)
    (a := fun j => (digit j : ℂ_[p]))
    (fun j => IsUltrametricDist.norm_natCast_le_one _ (digit j)) U s.cost s.live s.col

theorem Step.zero (s : Step a b 0 digit U) (ha : Line.Nodes a) (hb : Line.Nodes b)
    (hc : 1 ≤ Fintype.card B) :
    Nonempty (Lifting (zeroLayer a ha hc) (zeroLayer b hb hc)
      (Equiv.refl _) p (fun j => (digit j : ℂ_[p])) (Raw.rate p) U) :=
  lift_live _ _ (Raw.rate_pos p).le (Raw.rate_lt_one p).le (Equiv.refl _) (step_rate p)
    (a := fun j => (digit j : ℂ_[p]))
    (fun j => IsUltrametricDist.norm_natCast_le_one _ (digit j)) U s.cost s.live s.col

section
variable {E K J Y : Type} {C : Parametric p E K J Y}
  {π : Equiv.Perm J} {q : ℂ_[p]} {c : J → ℂ_[p]} {ρ : ℝ}
  {F : Ball p Y →L[ℂ_[p]] Ball p Y}

abbrev asBlock {I : Type} (V : Ball p I →L[ℂ_[p]] Ball p I)
    (h : IsNuclear V) : Nuclear.Block p := ⟨I,fun _ => PosReal.one,V,h⟩

/- The return map on the ambient row space may be extended away from
its legal indices. This construction computes the trace on the image
of the augmentation, independently of that extension. -/
def returnMap (M : Lifting C C π q c ρ F) : Ball p Y →L[ℂ_[p]] Ball p Y :=
  (Fruit.Rank.Tate.extend C.aug).comp (M.base.comp (Fruit.Rank.Tate.extend C.split.back))

lemma return_apply (M : Lifting C C π q c ρ F) (x : Ball p Y) :
    returnMap M x = F (Fruit.Rank.Tate.extend C.aug (Fruit.Rank.Tate.extend C.split.back x)) :=
  M.square _

lemma return_on_live (M : Lifting C C π q c ρ F) {x : Ball p Y} (hx : Live C x) :
    returnMap M x = F x := by
  rw [return_apply, live_fixed C x hx]

theorem Lifting.upper_nuclear (M : Lifting C C π q c ρ F) (hn : IsNuclear M.base) :
    IsNuclear M.upper := by
  have h : (Fruit.Rank.Tate.extend C.split.retract).comp (M.base.comp (Fruit.Rank.Tate.extend C.bd)) = M.upper := by
    apply ContinuousLinearMap.ext
    intro x
    change Fruit.Rank.Tate.extend C.split.retract (M.base (Fruit.Rank.Tate.extend C.bd x)) = M.upper x
    rw [← M.chain]
    exact DFunLike.congr_fun C.completed_left (M.upper x)
  rw [← h]
  exact (hn.comp_right _).comp_left _

def Lifting.resolution (M : Lifting C C π q c ρ F) (hn : IsNuclear M.base) :
    Nuclear.Resolution (asBlock M.upper (M.upper_nuclear hn)) (asBlock M.base hn)
      (asBlock (returnMap M) ((hn.comp_right _).comp_left _)) where
  inc := Fruit.Rank.Tate.extend C.bd
  ret := Fruit.Rank.Tate.extend C.split.retract
  aug := Fruit.Rank.Tate.extend C.aug
  back := Fruit.Rank.Tate.extend C.split.back
  split x := DFunLike.congr_fun C.completed_sum x
  left x := DFunLike.congr_fun C.completed_left x
  zero x := DFunLike.congr_fun C.completed_zero x
  lower x := (M.chain x).symm
  upper x := by
    change Fruit.Rank.Tate.extend C.aug (M.base x) = returnMap M (Fruit.Rank.Tate.extend C.aug x)
    rw [return_on_live M (live_image C x), M.square]
  supported x := live_fixed C _ (live_image C (M.base (Fruit.Rank.Tate.extend C.split.back x)))

theorem Lifting.power_trace (M : Lifting C C π q c ρ F) (hn : IsNuclear M.base)
    {n : ℕ} (h : 1 ≤ n) :
    nuclearTrace (M.base^n) - nuclearTrace (M.upper^n) = nuclearTrace (returnMap M ^ n) :=
  (M.resolution hn).alternating h

theorem Lifting.trace_on_rows [Fintype E] [Fintype J]
    (M : Lifting C C π q c ρ F) (hq : ‖q‖ < 1) (hc : ∀ j, ‖c j‖ ≤ 1)
    (hn : IsNuclear F) (hv : ∀ x, Live C (F x)) {n : ℕ} (h : 1 ≤ n) :
    nuclearTrace (M.base^n) - nuclearTrace (M.upper^n) = nuclearTrace (F^n) := by
  have hb := (trace_formula M.base_var hq hc).1
  let R : Nuclear.Resolution (asBlock M.upper (M.upper_nuclear hb)) (asBlock M.base hb)
      (asBlock F hn) :=
    { inc := Fruit.Rank.Tate.extend C.bd
      ret := Fruit.Rank.Tate.extend C.split.retract
      aug := Fruit.Rank.Tate.extend C.aug
      back := Fruit.Rank.Tate.extend C.split.back
      split := fun x => DFunLike.congr_fun C.completed_sum x
      left := fun x => DFunLike.congr_fun C.completed_left x
      zero := fun x => DFunLike.congr_fun C.completed_zero x
      lower := fun x => (M.chain x).symm
      upper := M.square
      supported := fun x => live_fixed C _ (hv x) }
  exact R.alternating h

end
end Fruit.Rank.Lift
end
end

/- RankMulti -/
section
open Dwork Finset Fruit.Silent.Tate
open Fruit.Rank.Tate (Ball Travel wordWeight)
open scoped Classical
noncomputable section
namespace Fruit.Rank.Multi

variable {p : ℕ} [Fact p.Prime] {A J K E : Type}

lemma full_degree [Fintype J] (n : J →₀ ℕ) : n.degree = ∑ j, n j := by
  exact Finsupp.sum_fintype n (fun _ k => k) (by simp)

variable [Fintype A] [Fintype J] (σ : Equiv.Perm A)

lemma sum_degree (n : (A × J) →₀ ℕ) :
    (∑ i, (rowExp σ n i).degree) = n.degree := by
  simp_rw [full_degree]
  rw [Fintype.sum_prod_type]
  exact Equiv.sum_comp σ (fun i => ∑ j, n (i,j))

lemma exp_add (v : (A × J) →₀ ℕ) (i : A) (j : J) :
    rowExp σ (v + Line.inc (σ i,j)) i = rowExp σ v i + Line.inc j := by
  ext k
  simp [rowExp, Line.inc, Finsupp.single_apply]

lemma exp_add_other (v : (A × J) →₀ ℕ) (i : A) (j : J) {l : A} (hl : l ≠ i) :
    rowExp σ (v + Line.inc (σ i,j)) l = rowExp σ v l := by
  ext k
  simp [rowExp, Line.inc, hl]

lemma exp_sub (v : (A × J) →₀ ℕ) (i : A) (j : J) :
    rowExp σ (v - Line.inc (σ i,j)) i = rowExp σ v i - Line.inc j := by
  ext k
  simp [rowExp, Line.inc, Finsupp.tsub_apply, Finsupp.single_apply]

lemma exp_sub_other (v : (A × J) →₀ ℕ) (i : A) (j : J) {l : A} (hl : l ≠ i) :
    rowExp σ (v - Line.inc (σ i,j)) l = rowExp σ v l := by
  ext k
  simp [rowExp, Line.inc, Finsupp.tsub_apply, hl]

lemma exp_le (v : (A × J) →₀ ℕ) (i : A) (j : J) :
    Line.inc (σ i,j) ≤ v ↔ Line.inc j ≤ rowExp σ v i := by
  rw [Line.inc, Line.inc, Finsupp.single_le_iff, Finsupp.single_le_iff]
  rfl

variable {B : A → Type} [∀ i, Fintype (B i)]

def totalShift (e : ∀ i, B i → ℕ) (x : ∀ i, B i) := ∑ i, e i (x i)

theorem product_paid {ρ : ℝ} (hr : 0 ≤ ρ) (e : ∀ i, B i → ℕ)
    (x : ∀ i, Coeffs p (B (σ i)) J) (hx : ∀ i, Lift.Paid ρ (e (σ i)) (x i)) :
    Lift.Paid ρ (totalShift e) (rowProduct (B := B) σ x) := by
  rintro ⟨f,n⟩
  change ‖∏ i, x i (f (σ i),rowExp σ n i)‖ ≤ ρ ^ ((∑ i, e i (f i)) + n.degree)
  rw [norm_prod]
  calc
    _ ≤ ∏ i, ρ ^ (e (σ i) (f (σ i)) + (rowExp σ n i).degree) :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hx i (f (σ i),rowExp σ n i))
    _ = _ := by
      rw [prod_pow_eq_pow_sum, sum_add_distrib, sum_degree,
        Equiv.sum_comp σ (fun i => e i (f i))]

omit [Fintype A] [Fintype J] in
theorem rename_paid {ρ : ℝ} (hr : 0 ≤ ρ) (e : E → ℕ) (f : J → K)
    {x : Coeffs p E J} (hx : Lift.Paid ρ e x) :
    Lift.Paid ρ e (rename f x) := by
  rintro ⟨g,n⟩
  apply Tate.output_bound _ _ _ (pow_nonneg hr _)
  rintro ⟨g',v⟩
  change ‖x (g',v)‖ * ‖rename f (basis p g' v) (g,n)‖ ≤ _
  rw [rename_basis,basis_apply]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [norm_one,mul_one,wordWeight,Finsupp.degree_mapDomain]
    exact hx (g,v)
  · rw [norm_zero,mul_zero]
    exact pow_nonneg hr _

theorem product_step (x y : ∀ i, Coeffs p (B (σ i)) J)
    (i : A) (j : J) (q c : ℂ_[p])
    (hi : y i = q • mulVar j (x i) + c • x i)
    (ho : ∀ l, l ≠ i → y l = x l) :
    rowProduct (B := B) σ y =
      q • mulVar (σ i,j) (rowProduct (B := B) σ x) + c • rowProduct (B := B) σ x := by
  apply WeightedC0.ext
  rintro ⟨f,n⟩
  let value (u : ∀ i, Coeffs p (B (σ i)) J) (m : (A × J) →₀ ℕ) (k : A) :=
    u k (f (σ k),rowExp σ m k)
  let rest := ∏ k ∈ univ.erase i, value x n k
  have hx (m : (A × J) →₀ ℕ) :
      rowProduct (B := B) σ x (f,m) = value x m i * ∏ k ∈ univ.erase i, value x m k :=
    (mul_prod_erase univ (value x m) (mem_univ i)).symm
  have hy : rowProduct (B := B) σ y (f,n) = value y n i * rest := by
    change (∏ k, value y n k) = _
    rw [← mul_prod_erase univ (value y n) (mem_univ i)]
    congr 1
    apply prod_congr rfl
    intro k hk
    unfold value
    rw [ho k (mem_erase.mp hk).1]
  have hrest : (∏ k ∈ univ.erase i, value x (n-Line.inc (σ i,j)) k) = rest := by
    apply prod_congr rfl
    intro k hk
    unfold value
    rw [exp_sub_other σ n i j (mem_erase.mp hk).1]
  have hc : value y n i = q * (if Line.inc j ≤ rowExp σ n i then
        x i (f (σ i),rowExp σ n i - Line.inc j) else 0) + c * value x n i := by
    unfold value
    rw [hi,WeightedC0.add_apply,WeightedC0.smul_apply,WeightedC0.smul_apply,mulVar,shift_coeff]
    rfl
  rw [hy, hc, WeightedC0.add_apply, WeightedC0.smul_apply, WeightedC0.smul_apply,
    mulVar, shift_coeff, hx n]
  change _ = q * (if Line.inc (σ i,j) ≤ n then
      rowProduct (B := B) σ x (f,n-Line.inc (σ i,j)) else 0) + c * (value x n i * rest)
  simp only [exp_le]
  rw [hx,hrest]
  have he : value x (n-Line.inc (σ i,j)) i =
      x i (f (σ i),rowExp σ n i - Line.inc j) := by
    unfold value
    rw [exp_sub]
  rw [he]
  split <;> ring

abbrev Family (p : ℕ) [Fact p.Prime] (B : A → Type) (J : Type) (σ : Equiv.Perm A) :=
  ∀ i, Coeffs p (B i) J →L[ℂ_[p]] Coeffs p (B (σ i)) J

def Seeds (T : Family p B J σ) (i : A) (e : B i) := T i (basis p e 0)

variable (τ : Equiv.Perm J) {q : ℂ_[p]} {a : J → ℂ_[p]}

def RowMaps (T : Family p B J σ) (q : ℂ_[p]) (a : J → ℂ_[p]) : Prop :=
  ∀ i j x, T i (mulVar j x) = q • mulVar (τ j) (T i x) + a j • T i x

/- The branch constructed from the constant columns really is the
completed tensor action, on every monomial with independent parameters. -/
theorem product_basis (T : Family p B J σ) (hs : RowMaps σ τ T q a)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (e : ∀ i, B i) (v : (A × J) →₀ ℕ) :
    branch (Equiv.prodCongr σ τ) hq (a := a ∘ Prod.snd) (fun j => ha j.2)
      (productColumns σ (Seeds σ T)) (basis p e v) =
    rowProduct (B := B) σ (fun i => T i (basis p (e i) (rowExp (Equiv.refl A) v i))) := by
  let U := branch (Equiv.prodCongr σ τ) hq (a := a ∘ Prod.snd) (fun j => ha j.2)
    (productColumns σ (Seeds σ T))
  have hu : Semilinear U (Equiv.prodCongr σ τ) q (a ∘ Prod.snd) :=
    branch_semilinear _ _ _ _
  induction v using steps with
  | hz =>
    rw [branch_constant]
    have he (i : A) : rowExp (Equiv.refl A) (0 : (A × J) →₀ ℕ) i = 0 := by
      ext k
      simp [rowExp]
    simp only [he]
    rfl
  | hs v j ih =>
    obtain ⟨i,j⟩ := j
    rw [← shift_basis]
    change U (mulVar (i,j) (basis p e v)) =
      rowProduct (B := B) σ (fun k => T k (basis p (e k)
        (rowExp (Equiv.refl A) (v+Line.inc (i,j)) k)))
    rw [hu]
    change U (basis p e v) = _ at ih
    rw [ih]
    symm
    apply product_step σ _ _ i (τ j) q (a j)
    · rw [show rowExp (Equiv.refl A) (v+Line.inc (i,j)) i =
          rowExp (Equiv.refl A) v i + Line.inc j from exp_add (Equiv.refl A) v i j]
      exact (congrArg (T i) (shift_basis (Line.inc j) (e i) _).symm).trans (hs i j _)
    · intro k hk
      rw [show rowExp (Equiv.refl A) (v+Line.inc (i,j)) k =
          rowExp (Equiv.refl A) v k from exp_add_other (Equiv.refl A) v i j hk]

theorem both_cost {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (hq : ‖q‖ ≤ ρ) (ha : ∀ j, ‖a j‖ ≤ 1)
    (e : ∀ i, B i → ℕ) (T : Family p B J σ)
    (ht : ∀ i, Travel ρ (wordWeight (e (σ i))) (T i)) :
    let G := productColumns σ (Seeds σ T)
    Travel ρ (wordWeight (totalShift e))
      (branch (Equiv.prodCongr σ τ) (hq.trans hu) (a := a ∘ Prod.snd) (fun k => ha k.2) G) ∧
    Travel ρ (wordWeight (totalShift e))
      (branch τ (hq.trans hu) ha (fun f => Fruit.Silent.Tate.diagonal (G f))) := by
  intro G
  have hg (f : ∀ i, B i) : Lift.Paid ρ (totalShift e) (G f) :=
    product_paid σ hr e _ fun i => ht i (f i,0)
  constructor
  · apply Lift.of_constants hr _ (Equiv.prodCongr σ τ) hq (a := a ∘ Prod.snd)
      (fun j => ha j.2) (branch_semilinear _ _ _ _)
    intro f
    rw [branch_constant]
    exact hg f
  · apply Lift.of_constants hr _ τ hq ha (branch_semilinear _ _ _ _)
    intro f
    rw [branch_constant]
    exact rename_paid hr _ Prod.snd (hg f)

end Fruit.Rank.Multi
end
end

/- Seats -/
section
open Finset Dwork Equiv TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage
open Rank.Line Rank.Tate Rank.Lift Silent.Tate

variable {p t n : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]

def shelf (B : Type) [Fintype B] (t : ℕ) : Finset B :=
  (exists_subset_card_eq (s:=univ) (show min t (Fintype.card B) ≤ (univ : Finset B).card
    by rw [card_univ]; exact min_le_right _ _)).choose

lemma shelf_card (t : ℕ) (ht : t ≤ Fintype.card B) : (shelf B t).card = t :=
  (exists_subset_card_eq (s:=univ) (show min t (Fintype.card B) ≤ (univ : Finset B).card
    by rw [card_univ]; exact min_le_right _ _)).choose_spec.2.trans (min_eq_left ht)

def Seat (B : Type) [Fintype B] : ℕ → Type
  | 0 => Option B
  | t+1 => Generator (shelf B t) (t+1)

def Slot : ℕ → Type
  | 0 => Unit
  | _+1 => Empty

instance seat_fintype (t : ℕ) : Fintype (Seat B t) := by
  cases t <;> unfold Seat <;> infer_instance

instance slot_fintype (t : ℕ) : Fintype (Slot t) := by
  cases t <;> unfold Slot <;> infer_instance

def depth (B : Type) [Fintype B] : (t : ℕ) → Seat B t → ℕ
  | 0 => fun _ => 0
  | t+1 => generatorShift (shelf B t) (t+1)

variable (hb : 1 ≤ Fintype.card B)
variable (S D : Stage p B)

def panel (hb : 1 ≤ Fintype.card B) (S : Stage p B) (t : ℕ)
    (ht : t ≤ Fintype.card B+1) :
    Parametric p (Seat B t) (Slot t) (Option B) (Index B) := by
  cases t with
  | zero => exact zeroLayer S.frame.a S.nodes hb
  | succ t =>
    exact positive S.frame.a S.nodes (shelf B t) (t+1) hb ht (Nat.succ_pos _)
      (shelf_card _ (Nat.le_of_succ_le_succ ht))

variable {S D}
variable (ht : t ≤ Fintype.card B+1)

lemma panel_source :
    (panel hb S t ht).source = wordWeight (depth B t) := by
  cases t with
  | zero => funext x; change x.2.degree = 0 + x.2.degree; rw [zero_add]
  | succ => rfl

lemma panel_target : (panel hb S t ht).target = indexWeight := by cases t <;> rfl

lemma panel_valid : (panel hb S t ht).valid = usable t := by cases t <;> rfl

lemma panel_live (x : Float.quotient p B) :
    Rank.Lift.Live (panel hb S t ht) x ↔ Cut.Live (usable t) x := by cases t <;> rfl

lemma panel_col (j : Option B) :
    (panel hb S t ht).col j = Rank.Tate.extend (Rank.Line.column S.frame.a 1 j) := by cases t <;> rfl

abbrev Free (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) :=
  Coeffs p (Seat B t) (Option B)

abbrev Lifted (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) :=
  Operator p (Seat B t) (Option B)

def degrees (p : ℕ) [Fact p.Prime] (z : Option B → Fin (p^n)) (j : Option B) : ℂ_[p] :=
  (Grid.digits z j:ℂ_[p])

lemma degrees_bound (z : Option B → Fin (p^n)) (j : Option B) : ‖degrees p z j‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ _

lemma charge_le (p n : ℕ) [Fact p.Prime] [NeZero n] :
    ‖((p^n:ℕ) : ℂ_[p])‖ ≤ Raw.rate p := by
  have h := IsUltrametricDist.norm_natCast_le_one ℂ_[p] p
  rw [Nat.cast_pow,norm_pow]
  exact (pow_le_pow_of_le_one (norm_nonneg _) h (NeZero.pos n)).trans
    (by rw [pow_one]; exact step_rate p)

variable (hp : 5 ≤ p) {π : Perm (Option B)}

def admissible (t : ℕ) (z : Option B → Fin (p^n)) : Prop :=
  ∃ I : Finset (Option B), I.card = t ∧ Word.Layer (p^n) I (Grid.digits z)

abbrev Board (hp : 5 ≤ p) (hb : 1 ≤ Fintype.card B) (S D : Stage p B) (π : Perm (Option B))
    (t : ℕ) (ht : t ≤ Fintype.card B+1) (z : Option B → Fin (p^n)) :=
  Lifting (panel hb S t ht) (panel hb D t ht) π ((p^n:ℕ):ℂ_[p]) (degrees p z)
    (Raw.rate p) (act hp S D n π t z)

variable {z : Option B → Fin (p^n)}

theorem board_exists [NeZero n] (h : Move S D n π) (hz : admissible t z) :
    Nonempty (Board hp hb S D π t ht z) := by
  refine lift_live _ _ (Raw.rate_pos p).le (Raw.rate_lt_one p).le π (charge_le p n)
    (degrees_bound z) _ ?_ ?_ ?_
  · rw [panel_target]
    exact act_cost hp h (NeZero.pos n) _ _
  · intro x _
    exact (panel_live (S:=D) hb ht _).mpr (act_live _ _ _ _ _ _)
  intro j x hx
  rw [panel_col,panel_col]
  have hx' := (panel_live (S:=S) hb ht x).mp hx
  obtain ⟨I,rfl,hi⟩ := hz
  exact act_var hp h hi j x hx'

def board [NeZero n] (h : Move S D n π) (hz : admissible t z) : Board hp hb S D π t ht z :=
  Classical.choice (board_exists hb ht hp h hz)

lemma is_costed (V : Board hp hb S D π t ht z) :
    Travel (Raw.rate p) (wordWeight (depth B t)) V.base := by
  rw [← panel_source (S:=D) hb ht]
  exact V.base_cost

lemma norm_base (V : Board hp hb S D π t ht z) : ‖V.base‖ ≤ 1 :=
  travel_norm V.base_cost (Raw.rate_pos p).le (Raw.rate_lt_one p).le

lemma norm_upper (V : Board hp hb S D π t ht z) : ‖V.upper‖ ≤ 1 :=
  travel_norm V.upper_cost (Raw.rate_pos p).le (Raw.rate_lt_one p).le

lemma on_return [NeZero n] (h : Move S S n π) (V : Board hp hb S S π t ht z)
    {k : ℕ} (hk : 1 ≤ k) :
    nuclearTrace (act hp S S n π t z ^ k) =
      nuclearTrace (V.base^k) - nuclearTrace (V.upper^k) :=
  (V.trace_on_rows (power_contract p n) (degrees_bound z)
    (act_nuclear hp h (NeZero.pos n) _ _)
    (fun x => (panel_live (S:=S) hb ht (act hp S S n π t z x)).mpr (act_live hp _ _ _ _ _)) hk).symm

variable {A : Type} [Fintype A] [DecidableEq A] (σ : Perm A)

theorem on_loops [NeZero n] (h : Move S S n π) (V : Board hp hb S S π t ht z) :
    loop hp σ S S n π t z =
      ∏ c : Silent.Cycles σ, (nuclearTrace (V.base^Fintype.card (Silent.Rows σ c)) -
        nuclearTrace (V.upper^Fintype.card (Silent.Rows σ c))) :=
  prod_congr rfl fun c _ => on_return hb ht hp h V (Fintype.card_pos_iff.mpr (Silent.cycle_nonempty σ c))

theorem positive_return [NeZero n] (h : Move S S n π)
    (ht' : t+1 ≤ Fintype.card B+1) (V : Board hp hb S S π (t+1) ht' z) :
    Grid.ratio σ π p n * loop hp σ S S n π (t+1) z =
      nuclearTrace (common σ π (power_contract p n).le (degrees_bound z) (fun _ => V.base)) := by
  have hz (k : ℕ) : nuclearTrace (V.upper^k) = 0 := by
    have he : V.upper^k = 0 := by
      apply ext_basis
      intro e
      exact Empty.elim e
    rw [he,nuclearTrace_zero]
  rw [on_loops hb ht' hp σ h V]
  simp only [hz,sub_zero]
  exact joint_trace σ π (fun _ => V.base) (fun _ => V.base_var)
    (fun _ => norm_base hb ht' hp V) (power_contract p n) (degrees_bound z)

theorem zero_return [NeZero n] (h : Move S S n π)
    (ht' : 0 ≤ Fintype.card B+1) (V : Board hp hb S S π 0 ht' z) :
    Grid.ratio σ π p n * loop hp σ S S n π 0 z =
      superTrace σ π (power_contract p n).le (degrees_bound z) V.base
        ((relation (none : Option B)).pad V.upper) := by
  rw [on_loops hb ht' hp σ h V]
  exact zero_ratio σ π none V.base_var V.upper_var
    (norm_base hb ht' hp V) (norm_upper hb ht' hp V) (degrees_bound z)

end Fruit.Stage
end
end

/- FiberWedge -/
section
open Finset
noncomputable section
namespace Fruit.Fiber.Koszul

abbrev Cube (B V : Type) := Finset B → V

variable {B R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

def coeff (B : Type) : Module.End R V →ₐ[R] Module.End R (Cube B V) where
  toFun f :=
    { toFun := fun x M => f (x M)
      map_add' := fun x y => funext fun M => map_add f (x M) (y M)
      map_smul' := fun c x => funext fun M => map_smul f c (x M) }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma coeff_apply (f : Module.End R V) (x : Cube B V) (M : Finset B) :
    coeff B f x M = f (x M) := rfl

section
variable {A : Type} [Ring A]

lemma square_sum (s : Finset B) (f : B → A) (sq : ∀ i, f i * f i = 0)
    (anti : ∀ i j, i ≠ j → f i * f j + f j * f i = 0) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha : f i * (∑ j ∈ s, f j) + (∑ j ∈ s, f j) * f i = 0 := by
      rw [mul_sum,sum_mul,← sum_add_distrib]
      exact sum_eq_zero fun j hj => anti i j (by rintro rfl; exact hi hj)
    rw [sum_insert hi,add_mul,mul_add,mul_add,sq,ih,zero_add,add_zero,ha]

end

variable [LinearOrder B]

def parity (R : Type) [CommRing R] (i : B) (M : Finset B) : R :=
  (-1 : R) ^ (M.filter fun j => j < i).card

lemma parity_square (i : B) (M : Finset B) : parity R i M * parity R i M = 1 := by
  rw [parity,← mul_pow,neg_mul_neg,one_mul,one_pow]

lemma parity_insert (i j : B) {M : Finset B} (hj : j ∉ M) :
    parity R i (insert j M) = (if j < i then -1 else 1 : R) * parity R i M := by
  rw [parity,parity,filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hj (mem_filter.mp h).1),pow_succ']
  · rw [one_mul]

lemma parity_erase (i j : B) {M : Finset B} (hj : j ∈ M) :
    parity R i M = (if j < i then -1 else 1 : R) * parity R i (M.erase j) := by
  simpa only [insert_erase hj] using parity_insert (R := R) i j (notMem_erase j M)

variable (R V)

def cut (i : B) : Module.End R (Cube B V) where
  toFun x M := if i ∈ M then 0 else parity R i M • x (insert i M)
  map_add' x y := by funext M; by_cases h : i ∈ M <;> simp [h,smul_add]
  map_smul' c x := by funext M; by_cases h : i ∈ M <;> simp [h,smul_comm (parity R i M) c]

def put (i : B) : Module.End R (Cube B V) where
  toFun x M := if i ∈ M then parity R i M • x (M.erase i) else 0
  map_add' x y := by funext M; by_cases h : i ∈ M <;> simp [h,smul_add]
  map_smul' c x := by funext M; by_cases h : i ∈ M <;> simp [h,smul_comm (parity R i M) c]

variable {R V}

lemma cut_apply (i : B) (x : Cube B V) (M : Finset B) :
    cut R V i x M = if i ∈ M then 0 else parity R i M • x (insert i M) := rfl

lemma put_apply (i : B) (x : Cube B V) (M : Finset B) :
    put R V i x M = if i ∈ M then parity R i M • x (M.erase i) else 0 := rfl

lemma coeff_cut (f : Module.End R V) (i : B) :
    coeff B f * cut R V i = cut R V i * coeff B f := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [mul_apply_eq_comp,cut_apply,coeff_apply]
  split <;> simp

lemma coeff_put (f : Module.End R V) (i : B) :
    coeff B f * put R V i = put R V i * coeff B f := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [mul_apply_eq_comp,put_apply,coeff_apply]
  split <;> simp

variable (R V)

lemma cut_square (i : B) : cut R V i * cut R V i = 0 := by
  apply LinearMap.ext
  intro x
  funext M
  simp [mul_apply_eq_comp,cut_apply]

lemma cut_cut (i j : B) (hne : i ≠ j) :
    cut R V i * cut R V j + cut R V j * cut R V i = 0 := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,cut_apply,
    LinearMap.zero_apply,Pi.zero_apply]
  by_cases hi : i ∈ M
  · simp [hi]
  by_cases hj : j ∈ M
  · simp [hj]
  simp only [mem_insert,hne,hne.symm,hi,hj,
    or_self,ite_false,insert_comm j i,smul_smul,← add_smul]
  rw [parity_insert j i hi,parity_insert i j hj]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
    ring_nf
    exact zero_smul _ _
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
    ring_nf
    exact zero_smul _ _

lemma cut_put_same (i : B) :
    cut R V i * put R V i + put R V i * cut R V i = 1 := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,cut_apply,put_apply,
    one_apply_eq_self]
  by_cases hi : i ∈ M
  · have h : parity R i M = parity R i (M.erase i) := by
      simpa using parity_erase (R := R) i i hi
    simp [hi,insert_erase hi,h,smul_smul,parity_square]
  · simp [hi,erase_insert hi,parity_insert i i hi,smul_smul,parity_square]

lemma cut_put_ne (i j : B) (hne : i ≠ j) :
    cut R V i * put R V j + put R V j * cut R V i = 0 := by
  apply LinearMap.ext
  intro x
  funext M
  simp only [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,cut_apply,put_apply,
    LinearMap.zero_apply,Pi.zero_apply]
  by_cases hi : i ∈ M
  · simp [hi,hne]
  by_cases hj : j ∈ M
  · simp only [hi,hj,mem_insert,mem_erase,hne.symm,and_false,
      or_true,ite_true,ite_false,erase_insert_of_ne hne,smul_smul,← add_smul]
    rw [parity_insert j i hi,parity_erase i j hj]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
      ring_nf
      exact zero_smul _ _
    · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]
      ring_nf
      exact zero_smul _ _
  · simp [hj,hne.symm]

variable [Fintype B]

def lower (a : B → R) := ∑ i, a i • cut R V i
def raise (a : B → R) := ∑ i, a i • put R V i

variable {R V}

lemma coeff_lower (f : Module.End R V) (a : B → R) :
    coeff B f * lower R V a = lower R V a * coeff B f := by
  simp only [lower,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,coeff_cut]

lemma coeff_raise (f : Module.End R V) (a : B → R) :
    coeff B f * raise R V a = raise R V a * coeff B f := by
  simp only [raise,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,coeff_put]

variable (V)

lemma lower_square (a : B → R) : lower R V a * lower R V a = 0 := by
  refine square_sum univ (fun i => a i • cut R V i) ?_ ?_
  · intro i
    rw [smul_mul_assoc,mul_smul_comm,cut_square,smul_zero,smul_zero]
  · intro i j hij
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      smul_comm (a j) (a i),← smul_add,← smul_add,cut_cut R V i j hij,smul_zero,smul_zero]

lemma lower_add (a b : B → R) : lower R V (a+b) = lower R V a + lower R V b := by
  simp only [lower,Pi.add_apply,add_smul,sum_add_distrib]

lemma lower_lower (a b : B → R) :
    lower R V a * lower R V b + lower R V b * lower R V a = 0 := by
  have h := lower_square V (a+b)
  rwa [lower_add,add_mul,mul_add,mul_add,lower_square,lower_square,zero_add,add_zero] at h

lemma lower_raise (a b : B → R) :
    lower R V a * raise R V b + raise R V b * lower R V a = (∑ i, b i * a i) • 1 := by
  rw [lower,mul_sum,sum_mul,← sum_add_distrib,Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [raise,mul_sum,sum_mul,← sum_add_distrib,sum_eq_single i]
  · rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      smul_comm (a i) (b i),← smul_add,← smul_add,cut_put_same,mul_smul]
  · intro j _ hji
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      smul_comm (a i) (b j),← smul_add,← smul_add,cut_put_ne R V i j hji.symm,
      smul_zero,smul_zero]
  · exact fun h => (h (mem_univ _)).elim

lemma raise_empty (a : B → R) (x : Cube B V) : raise R V a x ∅ = 0 := by
  simp [raise,LinearMap.sum_apply,Finset.sum_apply,put_apply]

omit [Fintype B] in
lemma lower_ne {x : Cube B V} (h : ∀ i, cut R V i x = 0) {M : Finset B} (hm : M ≠ ∅) :
    x M = 0 := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hm
  have he := congrFun (h i) (M.erase i)
  rw [cut_apply,ite_eq_right (notMem_erase _ _),insert_erase hi,Pi.zero_apply] at he
  have ht := congrArg (fun v : V => parity R i (M.erase i) • v) he
  simpa only [smul_smul,parity_square,one_smul,smul_zero] using ht

end Fruit.Fiber.Koszul
end
end

/- Oriented -/
section
open Finset Equiv Dwork
open scoped Classical
noncomputable section
namespace Fruit.Digits

open Fiber.Koszul
open Silent.Tate (twist koszul_twist)

variable {J R : Type} [LinearOrder J] [CommRing R]
variable {π τ : Perm J} {i j : J} {I : Finset J}

lemma send_insert (π : Perm J) (i : J) (I : Finset J) :
    send π (insert i I) = insert (π i) (send π I) := map_insert _ _ _

lemma send_erase (π : Perm J) (i : J) (I : Finset J) :
    send π (I.erase i) = (send π I).erase (π i) := by
  ext j
  obtain ⟨k,rfl⟩ := π.surjective j
  rw [mem_send,mem_erase,mem_erase,mem_send,π.injective.ne_iff]

lemma send_one (I : Finset J) : send 1 I = I :=
  (send_fixed _ _).mpr fun _ => Iff.rfl

lemma parity_product (R : Type) [CommRing R] (i : J) (I : Finset J) :
    parity R i I = ∏ j ∈ I, if j < i then (-1:R) else 1 := by
  rw [← prod_filter,prod_const,parity]

def inversion (R : Type) [CommRing R] (π : Perm J) (i j : J) : R :=
  if i < j ∧ π j < π i then -1 else 1

lemma inversion_product (R : Type) [CommRing R] (π : Perm J) (h : i ≠ j) :
    inversion R π i j * inversion R π j i =
      (if j < i then -1 else 1) * (if π j < π i then -1 else 1) := by
  rcases lt_or_gt_of_ne h with h₁|h₁ <;>
    rcases lt_or_gt_of_ne (π.injective.ne h) with h₂|h₂ <;>
    simp [inversion,h₁,h₂,not_lt.mpr h₁.le,not_lt.mpr h₂.le]

lemma twist_insert (R : Type) [CommRing R] (π : Perm J) (h : i ∉ I) :
    twist R π (insert i I) =
      parity R i I * parity R (π i) (send π I) * twist R π I := by
  change (∏ l ∈ insert i I, ∏ j ∈ insert i I, inversion R π l j) =
      _ * _ * (∏ l ∈ I, ∏ j ∈ I, inversion R π l j)
  have he : inversion R π i i = 1 := by simp [inversion]
  rw [prod_insert h,prod_insert h,he,one_mul]
  simp only [prod_insert h]
  rw [prod_mul_distrib,← mul_assoc,parity_product,parity_product,send,prod_map]
  congr 1
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  exact inversion_product R π (by rintro rfl; exact h hj)

theorem twist_face (π : Perm J) (h : i ∉ I) :
    twist R π (insert i I) * parity R (π i) (send π I) =
      parity R i I * twist R π I := by
  rw [twist_insert R π h,mul_right_comm,mul_assoc (parity R i I),parity_square,mul_one]

theorem twist_mul (R : Type) [CommRing R] (τ π : Perm J) (I : Finset J) :
    twist R (τ*π) I = twist R π I * twist R τ (send π I) := by
  induction I using Finset.induction_on with
  | empty => simp [twist,send]
  | @insert j I hj ih =>
    rw [twist_insert R _ hj,ih,twist_insert R π hj,send_insert,
      twist_insert R τ (mt (mem_send π I j).mp hj),send_mul,Perm.mul_apply]
    symm
    calc _ = (parity R (π j) (send π I) * parity R (π j) (send π I)) *
        (parity R j I * parity R (τ (π j)) (send τ (send π I)) *
          (twist R π I * twist R τ (send π I))) := by ac_rfl
         _ = _ := by rw [parity_square,one_mul]

lemma twist_one (R : Type) [CommRing R] (I : Finset J) : twist R 1 I = 1 := by
  refine prod_eq_one fun i _ => prod_eq_one fun j _ => if_neg ?_
  exact fun h => (not_lt.mpr h.1.le) h.2

lemma twist_unit (R : Type) [CommRing R] (π : Perm J) (I : Finset J) :
    twist R π I * twist R π I = 1 := by
  unfold twist
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  rw [← prod_mul_distrib]
  refine prod_eq_one fun j _ => ?_
  split <;> simp

variable [Fintype J]

def ink (β : J → R) (π : Perm J) (I : Finset J) (a : J → ℕ) : R :=
  twist R π I * (∏ j ∈ Iᶜ, β j ^ a j)

lemma weight {Q : ℕ} {a : J → ℕ} (β : J → R) (I : Fiber.ColumnLayer π Q a) :
    Fiber.columnWeight π β I = (-1:R)^I.val.card * ink β π I.val a := by
  have h := koszul_twist (R:=R) π ⟨I.val,I.property.1⟩
  rw [Fiber.columnWeight,ink,← mul_assoc]
  exact congrArg (fun z => (-1:R)^I.val.card * z * (∏ j ∈ I.valᶜ, β j ^ a j)) h

variable {p n m : ℕ} [Fact p.Prime]

lemma norm_twist (π : Perm J) (I : Finset J) : ‖twist ℂ_[p] π I‖ = 1 := by
  have h := congrArg norm (twist_unit ℂ_[p] π I)
  rw [norm_mul,norm_one] at h
  nlinarith [norm_nonneg (twist ℂ_[p] π I)]

lemma norm_ink {β : J → ℂ_[p]} (hβ : ∀ j, ‖β j‖ ≤ 1) (π : Perm J)
    (I : Finset J) (a : J → ℕ) : ‖ink β π I a‖ ≤ 1 := by
  rw [ink,norm_mul,norm_twist,one_mul,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hβ _)

theorem ink_append (β : J → ℂ_[p]) (ht : ∀ j, β (π j) = β j ^ p^n)
    (τ : Perm J) (I : Finset J) (a : J → Fin (p^n)) (d : J → Fin (p^m)) :
    ink β (τ*π) I (Grid.digits (append p π a d)) =
      ink β π I (Grid.digits a) * ink β τ (send π I) (Grid.digits d) := by
  rw [ink,ink,ink,twist_mul,Digits.beta π a d β ht]
  ac_rfl

end Fruit.Digits
end

open Finset Equiv Dwork
open scoped Classical
noncomputable section
namespace Fruit.Digits

open Fiber.Koszul
open Silent.Tate (twist koszul_twist)

variable {J M R : Type} [LinearOrder J] [CommRing R]
variable {π τ : Perm J} {i j : J} {I : Finset J} {q : ℕ}

abbrev Darts (q : ℕ) (I : Finset J) :=
  {a : J → Fin q // Word.Layer q I (Grid.digits a)}

def spin (q : ℕ) (i : J) : Perm (J → Fin q) :=
  Equiv.piCongrRight (β₁:=fun _ => Fin q) (β₂:=fun _ => Fin q)
    (fun j => if j=i then finRotate q else Equiv.refl _)

lemma spin_apply (q : ℕ) (i : J) (a : J → Fin q) (j : J) :
    spin q i a j = if j=i then finRotate q (a j) else a j := by
  unfold spin
  by_cases h : j=i <;> simp [h]

def next (hi : i ∉ I) (q : ℕ) : Perm (Darts q I) :=
  (spin q i).subtypePerm (p:=fun a => Word.Layer q I (Grid.digits a)) (by
    intro a
    have h (j) (hj : j ∈ I) : Grid.digits (spin q i a) j = Grid.digits a j := by
      rw [Grid.digits,Grid.digits,spin_apply,if_neg (by rintro rfl; exact hi hj)]
    exact ⟨fun H j hj => (h j hj).symm.trans (H j hj),
      fun H j hj => (h j hj).trans (H j hj)⟩)

lemma next_val (hi : i ∉ I) (a : Darts q I) (j : J) :
    (next hi q a).val j = if j=i then finRotate q (a.val j) else a.val j :=
  spin_apply q i a.val j

lemma next_up (hi : i ∉ I) (a : Darts q I) (h : Grid.digits a.val i + 1 < q) :
    Grid.digits (next hi q a).val = Raw.up (Grid.digits a.val) i := by
  funext j
  rw [Raw.up,Grid.digits,next_val]
  by_cases he : j=i
  · subst j
    simp only [ite_true]
    have he (x : Fin q) (hx : x.val + 1 < q) : (finRotate q x).val = x.val + 1 := by
      cases q with
      | zero => omega
      | succ n =>
        cases x with
        | mk k hk =>
          change k + 1 < n + 1 at hx
          rw [finRotate_of_lt (Nat.lt_of_succ_lt_succ hx)]
    exact he _ h
  rw [if_neg he,if_neg he,add_zero]
  rfl

lemma next_reset (hi : i ∉ I) (a : Darts q I) (h : Grid.digits a.val i = q-1) :
    Grid.digits (next hi q a).val = Raw.reset (Grid.digits a.val) i := by
  funext j
  rw [Raw.reset,Grid.digits,next_val]
  by_cases he : j=i
  · subst j
    simp only [ite_true]
    have he (x : Fin q) (hx : x.val = q - 1) : (finRotate q x).val = 0 := by
      cases q with
      | zero => omega
      | succ n =>
        have he : x = Fin.last n := Fin.ext (by simpa using hx)
        rw [he,finRotate_last]
        rfl
    exact he _ h
  rw [if_neg he,if_neg he]
  rfl

def forget (i : J) (I : Finset J) (a : Darts q (insert i I)) : Darts q I :=
  ⟨a.val,fun j hj => a.property j (mem_insert_of_mem hj)⟩

lemma forget_max (a : Darts q (insert i I)) :
    Grid.digits (forget i I a).val i = q-1 := a.property i (mem_insert_self _ _)

def atMax (q : ℕ) (i : J) (I : Finset J) :
    Darts q (insert i I) ≃ {a : Darts q I // Grid.digits a.val i = q-1} where
  toFun a := ⟨forget i I a,forget_max a⟩
  invFun a := ⟨a.val.val,by
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact a.property
    exact a.val.property j h⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype J]

lemma excl (hi : i ∉ I) : Iᶜ = insert i (insert i I)ᶜ := by
  ext j
  by_cases h : j=i <;> simp [h,hi]

lemma ink_separate (β : J → R) (π : Perm J) (hi : i ∉ I) (a : J → ℕ) :
    ink β π I a = β i ^ a i * twist R π I * ∏ j ∈ (insert i I)ᶜ, β j ^ a j := by
  rw [ink,excl hi,prod_insert (by simp)]
  ac_rfl

lemma ink_up (β : J → R) (π : Perm J) (hi : i ∉ I) (a : J → ℕ) :
    ink β π I (Raw.up a i) = ink β π I a * β i := by
  have he : (∏ j ∈ (insert i I)ᶜ, β j ^ Raw.up a i j) = ∏ j ∈ (insert i I)ᶜ, β j ^ a j := by
    apply prod_congr rfl
    intro j hj
    rw [Raw.up,if_neg (fun h => mem_compl.mp hj (mem_insert.mpr (Or.inl h))),add_zero]
  rw [ink_separate β π hi,ink_separate β π hi,he,Raw.up,if_pos rfl,pow_succ]
  ac_rfl

lemma ink_reset (β : J → R) (π : Perm J) (hi : i ∉ I) (a : J → ℕ) :
    parity R i I * ink β π I (Raw.reset a i) =
      parity R (π i) (send π I) * ink β π (insert i I) a := by
  have he : (∏ j ∈ (insert i I)ᶜ, β j ^ Raw.reset a i j) = ∏ j ∈ (insert i I)ᶜ, β j ^ a j := by
    apply prod_congr rfl
    intro j hj
    rw [Raw.reset,if_neg (fun h => mem_compl.mp hj (mem_insert.mpr (Or.inl h)))]
  rw [ink_separate β π hi,he,Raw.reset,if_pos rfl,pow_zero,one_mul,ink,← mul_assoc,
    ← twist_face π hi]
  ac_rfl

lemma ink_max (β : J → R) (π : Perm J) (hi : i ∉ I) {a : J → ℕ} (ha : a i = q-1)
    (hq : 0 < q) :
    parity R i I * (ink β π I a * β i) =
      parity R (π i) (send π I) * (ink β π (insert i I) a * β i ^ q) := by
  rw [← mul_assoc _ (ink _ _ (insert i I) a),← ink_reset _ _ hi,
    ink_separate β π hi,ink_separate β π hi]
  have he : (∏ j ∈ (insert i I)ᶜ, β j ^ Raw.reset a i j) = ∏ j ∈ (insert i I)ᶜ, β j ^ a j := by
    apply prod_congr rfl
    intro j hj
    rw [Raw.reset,if_neg (fun h => mem_compl.mp hj (mem_insert.mpr (Or.inl h)))]
  have hh := congrArg (β i ^ ·) (show a i + 1 = q by omega)
  rw [pow_succ] at hh
  rw [he,Raw.reset,if_pos rfl,pow_zero,one_mul,← hh]
  ac_rfl

variable [AddCommGroup M] [Module R M]

def blend (β : J → R) (π : Perm J) (I : Finset J) (F : Darts q I → M) : M :=
  ∑ a, ink β π I (Grid.digits a.val) • F a

theorem carry (β : J → R) (π : Perm J) (hi : i ∉ I) (F G : Darts q I → M)
    (U V : Darts q (insert i I) → M)
    (hn : ∀ a : Darts q I, Grid.digits a.val i + 1 < q → F (next hi q a) = G a)
    (hc : ∀ a, F (next hi q (forget i I a)) = U a)
    (hz : ∀ a, G (forget i I a) = V a) :
    parity R i I • blend β π I (fun a => F a - β i • G a) =
      parity R (π i) (send π I) • blend β π (insert i I) (fun a => U a - β i ^ q • V a) := by
  let H (a : Darts q I) := ink β π I (Grid.digits (next hi q a).val) • F (next hi q a) -
    ink β π I (Grid.digits a.val) • β i • G a
  have he : blend β π I (fun a => F a - β i • G a) = ∑ a, H a := by
    simp only [blend,H,smul_sub,Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (next hi q) (fun a => ink β π I (Grid.digits a.val) • F a)]
  have hsmall (a : Darts q I) (h : Grid.digits a.val i ≠ q-1) : H a = 0 := by
    have ht : Grid.digits a.val i < q := (a.val i).isLt
    have hl : Grid.digits a.val i + 1 < q := by omega
    dsimp only [H]
    rw [next_up hi a hl,hn a hl,ink_up β π hi,smul_smul,sub_self]
  rw [he,← Finset.sum_filter_of_ne (p:=fun a : Darts q I => Grid.digits a.val i = q-1)
    (fun a _ h => Classical.byContradiction fun h' => h (hsmall a h')),
    Finset.sum_subtype _ (p:=fun a : Darts q I => Grid.digits a.val i = q-1) (fun _ => by simp) H,blend,Finset.smul_sum,Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (atMax q i I) _ _ fun a => ?_
  change _ = parity R i I • H (forget i I a)
  have hq : 0 < q := Nat.zero_lt_of_lt (a.val i).isLt
  have hr : Grid.digits a.val i = q-1 := forget_max a
  dsimp only [H]
  rw [next_reset hi _ (forget_max a),hc,hz]
  simp only [forget,smul_sub,smul_smul,ink_reset β π hi,ink_max β π hi hr hq]

end Fruit.Digits
end
end

/- Mix -/
section
open Finset Dwork Equiv
open scoped Classical
noncomputable section
namespace Fruit.Digits

variable {J M R : Type} [LinearOrder J] {q : ℕ}
variable {p n m : ℕ} [Fact p.Prime]

def stack (p : ℕ) [Fact p.Prime] (π : Perm J) (I : Finset J)
    (x : Darts (p^n) I) (y : Darts (p^m) (send π I)) : Darts (p^(n+m)) I :=
  ⟨append p π x.val y.val,(layer_append π _ _).mpr ⟨x.property,y.property⟩⟩

def doubles (p n m : ℕ) [Fact p.Prime] (π : Perm J) (I : Finset J) :
    Darts (p^n) I × Darts (p^m) (send π I) ≃ Darts (p^(n+m)) I where
  toFun w := stack p π I w.1 w.2
  invFun z :=
    let w := (split p n m π).symm z.val
    have he : Word.Layer (p^(n+m)) I (Grid.digits (append p π w.1 w.2)) := by
      have h : append p π w.1 w.2 = z.val := (split p n m π).apply_symm_apply _
      rw [h]
      exact z.property
    (⟨w.1,((layer_append π _ _).mp he).1⟩,⟨w.2,((layer_append π _ _).mp he).2⟩)
  left_inv w := by
    have h := (split p n m π).symm_apply_apply (w.1.val,w.2.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  right_inv z := Subtype.ext ((split p n m π).apply_symm_apply z.val)

variable [Fintype J]

lemma ink_stack {β β' : J → ℂ_[p]} {π : Perm J} (ht : ∀ j, β' (π j) = β j ^ p^n)
    (τ : Perm J) (I : Finset J) (a : Darts (p^n) I) (d : Darts (p^m) (send π I)) :
    ink β (τ*π) I (Grid.digits (stack p π I a d).val) =
      ink β π I (Grid.digits a.val) * ink β' τ (send π I) (Grid.digits d.val) := by
  have he : (send π I)ᶜ = send π Iᶜ := by
    ext j
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [mem_compl,mem_send,mem_send,mem_compl]
  rw [ink,ink,ink,twist_mul,he,show send π Iᶜ = Iᶜ.map π.toEmbedding from rfl,prod_map]
  have hh : (∏ j ∈ Iᶜ, β j ^ Grid.digits (stack p π I a d).val j) =
      (∏ j ∈ Iᶜ, β j ^ Grid.digits a.val j) *
      (∏ j ∈ Iᶜ, β' (π j) ^ Grid.digits d.val (π j)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    change β j ^ ((a.val j).val + p^n * (d.val (π j)).val) =
      β j ^ (a.val j).val * β' (π j) ^ (d.val (π j)).val
    rw [ht,pow_add,pow_mul]
  rw [hh]
  simp only [Equiv.coe_toEmbedding]
  ac_rfl

theorem blend_product [Ring R]
    [Module ℂ_[p] R] [IsScalarTower ℂ_[p] R R] [SMulCommClass ℂ_[p] R R]
    {β β' : J → ℂ_[p]} {π : Perm J} (ht : ∀ j, β' (π j) = β j ^ p^n)
    (τ : Perm J) (I : Finset J)
    (F : Darts (p^n) I → R) (G : Darts (p^m) (send π I) → R)
    (H : Darts (p^(n+m)) I → R)
    (he : ∀ a d, H (stack p π I a d) = G d * F a) :
    blend β (τ*π) I H = blend β' τ (send π I) G * blend β π I F := by
  unfold blend
  rw [← Equiv.sum_comp (doubles p n m π I)
    (fun x => ink β (τ*π) I (Grid.digits x.val) • H x),Fintype.sum_prod_type,
    Finset.sum_comm,Finset.sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change ink β (τ*π) I (Grid.digits (stack p π I a d).val) • H (stack p π I a d) = _
  rw [ink_stack ht,he,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

theorem flip [AddCommMonoid M] (π : Perm J) (q : ℕ)
    (F : Finset J → (J → Fin q) → M) :
    (∑ z : J → Fin q, ∑ I : Fiber.ColumnLayer π q (Grid.digits z), F I.val z) =
      ∑ I ∈ univ.filter (fun I : Finset J => send π I = I),
        ∑ a : Darts q I, F I a.val := by
  have hu (z : J → Fin q) : (∑ I : Fiber.ColumnLayer π q (Grid.digits z), F I.val z) =
      ∑ I : Finset J, if send π I = I ∧ Word.Layer q I (Grid.digits z) then F I z else 0 := by
    rw [← sum_filter]
    symm
    apply sum_subtype _ (p := fun I => (∀ j, π j ∈ I ↔ j ∈ I) ∧
      ∀ j ∈ I, Grid.digits z j = q-1) _ (fun I => F I z)
    intro I
    simp only [mem_filter,mem_univ,true_and,send_fixed,Word.Layer]
  simp_rw [hu]
  rw [Finset.sum_comm,sum_filter]
  refine sum_congr rfl fun I _ => ?_
  by_cases hi : send π I = I
  · simp only [hi,true_and,ite_true]
    rw [← sum_filter]
    apply sum_subtype _ (p:=fun a => Word.Layer q I (Grid.digits a)) _ (F I)
    intro a
    simp
  simp [hi]

theorem change_order [CommRing R] (π : Perm J) (q : ℕ) (β : J → R)
    (F : Finset J → (J → Fin q) → R) :
    (∑ z : J → Fin q, ∑ I : Fiber.ColumnLayer π q (Grid.digits z),
      Fiber.columnWeight π β I * F I.val z) =
      ∑ I ∈ univ.filter (fun I : Finset J => send π I = I),
        (-1:R)^I.card * blend β π I (fun a : Darts q I => F I a.val) := by
  simp_rw [weight]
  rw [flip π q (fun I z => (-1:R)^I.card * ink β π I (Grid.digits z) * F I z)]
  refine sum_congr rfl fun I _ => ?_
  rw [blend,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by rw [smul_eq_mul,mul_assoc]

theorem by_degree [AddCommMonoid M] (π : Perm J) (F : Finset J → M) :
    (∑ I ∈ univ.filter (fun I : Finset J => send π I = I), F I) =
    ∑ t ∈ range (Fintype.card J + 1),
      ∑ I ∈ univ.filter (fun I : Finset J => I.card = t ∧ send π I = I), F I := by
  simp only [sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro I _
  rw [sum_eq_single I.card]
  · simp
  · intro n _ hn
    rw [if_neg (fun h => hn h.1.symm)]
  intro h
  exact (h (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ I)))).elim

end Fruit.Digits
end

open Finset Dwork Equiv
open scoped Classical
noncomputable section
namespace Fruit.Stage
open Digits Silent

variable {p n : ℕ} [Fact p.Prime] [NeZero n] {B A : Type}
variable [Fintype B] [DecidableEq B] [LinearOrder (Option B)] [Fintype A] [DecidableEq A]
variable (hp : 5 ≤ p) (σ : Perm A)
variable {π : Perm (Option B)} {S : Stage p B}

def paired (S : Stage p B) (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n)) :=
  Grid.ratio σ π p n * loop hp σ S S n π t z

theorem circle [Nonempty A] (h : Move S S n π) :
    Grid.circle σ π n (fun _ => S.coeff) S.β =
      ∑ t ∈ range (Fintype.card (Option B)+1),
        ∑ I ∈ univ.filter (fun I : Finset (Option B) => I.card=t ∧ send π I=I),
          (-1:ℂ_[p])^t * blend S.scalar π I
            (fun a : Darts (p^n) I => paired hp σ S n π t a.val) := by
  rw [Grid.circle,independent hp σ h]
  have he : Grid.ratio σ π p n *
      (∑ z, ∑ I : Fiber.ColumnLayer π (p^n) (Grid.digits z),
        Fiber.columnWeight π S.scalar I * loop hp σ S S n π I.val.card z) =
      ∑ z, ∑ I : Fiber.ColumnLayer π (p^n) (Grid.digits z),
        Fiber.columnWeight π S.scalar I * paired hp σ S n π I.val.card z := by
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun z _ => sum_congr rfl fun I _ => mul_left_comm _ _ _
  rw [he]
  have hc := change_order π (p^n) S.scalar (fun I => paired hp σ S n π I.card)
  refine Eq.trans ?_ (hc.trans ?_)
  · congr! 6 <;> first | rfl | exact Subsingleton.elim _ _
  rw [by_degree]
  apply sum_congr rfl
  intro t _
  refine sum_congr ?_ ?_
  · ext I
    simp
  intro I hI
  rw [(mem_filter.mp hI).2.1]
  all_goals congr! 5 <;> first | rfl | exact Subsingleton.elim _ _

end Fruit.Stage
end
end
