import Mathlib.Algebra.MvPolynomial.Basic
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Affine
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Traces
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Sort

/- SilentTate -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Finset TgfqtShortProof TgfqtShortProof.Toric Dwork
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {E J : Type}

abbrev Coeffs (p : ℕ) [Fact p.Prime] (E J : Type) :=
  WeightedC0 p (E × (J →₀ ℕ)) (fun _ => PosReal.one)

def basis (p : ℕ) [Fact p.Prime] (e : E) (m : J →₀ ℕ) : Coeffs p E J :=
  Toric.pt _ (e,m)

@[simp] theorem basis_norm (e : E) (m : J →₀ ℕ) : ‖basis p e m‖ = 1 :=
  pt_norm _

theorem basis_apply (e f : E) (m n : J →₀ ℕ) :
    basis p e m (f,n) = if f = e ∧ n = m then (1 : ℂ_[p]) else 0 := by
  simp only [basis,pt_apply,Prod.mk.injEq]

theorem ext_basis {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
    {S T : Coeffs p E J →L[ℂ_[p]] V}
    (h : ∀ e m, S (basis p e m) = T (basis p e m)) : S = T :=
  eq_points fun i => h i.1 i.2

theorem steps {P : (J →₀ ℕ) → Prop} (hz : P 0)
    (hs : ∀ m j, P m → P (m + Finsupp.single j 1)) (m : J →₀ ℕ) : P m := by
  induction m using Finsupp.induction with
  | zero => exact hz
  | single_add j n m _ _ ih =>
    rw [add_comm]
    suffices ∀ k : ℕ, P (m + Finsupp.single j k) from this n
    intro k
    induction k with
    | zero => simpa using ih
    | succ k hk =>
      rw [Finsupp.single_add,← add_assoc]
      exact hs _ j hk

/- Multiplication by an arbitrary monomial, including the coordinate variables. -/
def shift (s : J →₀ ℕ) : Coeffs p E J →L[ℂ_[p]] Coeffs p E J :=
  WeightedC0.mkCLM (fun i => basis p i.1 (i.2 + s)) 1 zero_le_one (by simp)

abbrev mulVar (j : J) : Coeffs p E J →L[ℂ_[p]] Coeffs p E J :=
  shift (Finsupp.single j 1)

@[simp] theorem shift_basis (s : J →₀ ℕ) (e : E) (m : J →₀ ℕ) :
    shift s (basis p e m) = basis p e (m + s) := by
  simp [shift,basis,Toric.pt]

theorem shift_bound (s : J →₀ ℕ) (x : Coeffs p E J) : ‖shift s x‖ ≤ ‖x‖ := by
  have h : ‖(shift s : Coeffs p E J →L[ℂ_[p]] Coeffs p E J)‖ ≤ 1 :=
    WeightedC0.norm_mkCLM_le _ _ _ _
  exact ((shift s).le_of_opNorm_le h x).trans_eq (one_mul _)

@[simp] theorem shift_zero (x : Coeffs p E J) : shift 0 x = x := by
  have h : (shift 0 : Coeffs p E J →L[ℂ_[p]] Coeffs p E J) =
      ContinuousLinearMap.id ℂ_[p] _ := by
    apply ext_basis
    simp
  exact DFunLike.congr_fun h x

theorem shift_add (s t : J →₀ ℕ) (x : Coeffs p E J) :
    shift (s + t) x = shift t (shift s x) := by
  have h : (shift (s + t) : Coeffs p E J →L[ℂ_[p]] Coeffs p E J) =
      (shift t).comp (shift s) := by
    apply ext_basis
    simp [add_assoc]
  exact DFunLike.congr_fun h x

theorem shift_coeff (s : J →₀ ℕ) (x : Coeffs p E J) (e : E) (n : J →₀ ℕ) :
    shift s x (e,n) = if s ≤ n then x (e,n - s) else 0 := by
  by_cases hn : s ≤ n
  · rw [ite_eq_left hn]
    have h : (WeightedC0.coordCLM (e,n)).comp
        (shift s : Coeffs p E J →L[ℂ_[p]] Coeffs p E J) =
        WeightedC0.coordCLM (e,n - s) := by
      apply ext_basis
      intro f m
      simp only [ContinuousLinearMap.comp_apply,shift_basis,WeightedC0.coordCLM_apply,
        basis_apply,tsub_eq_iff_eq_add_of_le hn]
    exact DFunLike.congr_fun h x
  rw [ite_eq_right hn]
  have h : (WeightedC0.coordCLM (e,n)).comp
      (shift s : Coeffs p E J →L[ℂ_[p]] Coeffs p E J) = 0 := by
    apply ext_basis
    intro f m
    have hne : n ≠ m + s := by
      rintro rfl
      exact hn le_add_self
    simp [basis_apply,hne]
  exact DFunLike.congr_fun h x

/- A polynomial supported on the e-th free generator. -/
def pack (e : E) (P : MvPolynomial J ℂ_[p]) : Coeffs p E J :=
  ∑ m ∈ P.support, WeightedC0.single (e,m) (P.coeff m)

theorem pack_apply (e f : E) (P : MvPolynomial J ℂ_[p]) (n : J →₀ ℕ) :
    pack e P (f,n) = if f = e then P.coeff n else 0 := by
  rw [pack,WeightedC0.sum_apply,sum_eq_single n]
  · simp [WeightedC0.single_apply]
  · intro m _ h
    simp [Ne.symm h]
  · intro hn
    simp [MvPolynomial.notMem_support_iff.mp hn]

theorem pack_one (e : E) : pack e (1 : MvPolynomial J ℂ_[p]) = basis p e 0 := by
  apply WeightedC0.ext
  rintro ⟨f,n⟩
  rw [pack_apply,basis_apply,MvPolynomial.coeff_one]
  by_cases h : f = e <;> simp [h,eq_comm]

theorem pack_step (e : E) (P : MvPolynomial J ℂ_[p]) (j : J) (a : ℂ_[p]) :
    pack e (P * (MvPolynomial.X j + MvPolynomial.C a)) =
      mulVar j (pack e P) + a • pack e P := by
  apply WeightedC0.ext
  rintro ⟨f,n⟩
  rw [pack_apply,mul_add,mul_comm P (MvPolynomial.C a),AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    MvPolynomial.coeff_C_mul,MvPolynomial.X,MvPolynomial.coeff_mul_monomial',
    WeightedC0.add_apply,WeightedC0.smul_apply,mulVar,shift_coeff,pack_apply,pack_apply]
  by_cases h : f = e <;> simp [h]

variable [Fintype J]

theorem prod_step {R : Type} [CommMonoid R] (u : J → R) (m : J →₀ ℕ) (j : J) :
    (∏ k, u k ^ (m + Finsupp.single j 1 : J →₀ ℕ) k) = (∏ k, u k ^ m k) * u j := by
  simp only [Finsupp.add_apply,pow_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single j]
  · simp
  · intro k _ hk
    simp [Finsupp.single_eq_of_ne hk]
  · simp

def translatedBasis (v : J → ℂ_[p]) (e : E) (m : J →₀ ℕ) : Coeffs p E J :=
  pack e (∏ j, (MvPolynomial.X j + MvPolynomial.C (v j)) ^ m j)

theorem translatedBasis_step (v : J → ℂ_[p]) (e : E) (m : J →₀ ℕ) (j : J) :
    translatedBasis v e (m + Finsupp.single j 1) =
      mulVar j (translatedBasis v e m) + v j • translatedBasis v e m := by
  unfold translatedBasis
  rw [prod_step (fun k => MvPolynomial.X k + MvPolynomial.C (v k)),pack_step]

@[simp] theorem translatedBasis_zero (v : J → ℂ_[p]) (e : E) :
    translatedBasis v e 0 = basis p e 0 := by
  simp [translatedBasis,pack_one]

theorem translatedBasis_bound {v : J → ℂ_[p]} (hv : ∀ j, ‖v j‖ ≤ 1) (e : E) (m : J →₀ ℕ) :
    ‖translatedBasis v e m‖ ≤ 1 := by
  induction m using steps with
  | hz => simp
  | hs m j ih =>
    rw [translatedBasis_step]
    refine (WeightedC0.norm_add_le_max _ _).trans (max_le ((shift_bound _ _).trans ih) ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv j)).trans ih

def translate (v : J → ℂ_[p]) (hv : ∀ j, ‖v j‖ ≤ 1) :
    Coeffs p E J →L[ℂ_[p]] Coeffs p E J :=
  WeightedC0.mkCLM (fun i => translatedBasis v i.1 i.2) 1 zero_le_one
    (by intro i; simpa using translatedBasis_bound hv (E := E) i.1 i.2)

variable {v : J → ℂ_[p]} (hv : ∀ j, ‖v j‖ ≤ 1)

theorem translate_norm : ‖(translate v hv : Coeffs p E J →L[ℂ_[p]] Coeffs p E J)‖ ≤ 1 :=
  WeightedC0.norm_mkCLM_le _ _ _ _

theorem translate_basis (e : E) (m : J →₀ ℕ) :
    translate v hv (basis p e m) = translatedBasis v e m := by
  simp [translate,basis,Toric.pt]

@[simp] theorem translate_constant (e : E) : translate v hv (basis p e 0) = basis p e 0 := by
  rw [translate_basis,translatedBasis_zero]

theorem translate_var (j : J) (x : Coeffs p E J) :
    translate v hv (mulVar j x) = mulVar j (translate v hv x) + v j • translate v hv x := by
  let T : Coeffs p E J →L[ℂ_[p]] Coeffs p E J := translate v hv
  have h : T.comp (mulVar j) = (mulVar j).comp T + v j • T := by
    apply ext_basis
    intro e m
    change translate v hv (shift (Finsupp.single j 1) (basis p e m)) =
      mulVar j (translate v hv (basis p e m)) + v j • translate v hv (basis p e m)
    rw [shift_basis,translate_basis,translate_basis,translatedBasis_step]
  exact DFunLike.congr_fun h x

theorem translate_cancel {w : J → ℂ_[p]} (hw : ∀ j, ‖w j‖ ≤ 1)
    (hvw : ∀ j, v j + w j = 0) (x : Coeffs p E J) :
    translate v hv (translate w hw x) = x := by
  have h : (translate v hv).comp (translate w hw) =
      ContinuousLinearMap.id ℂ_[p] (Coeffs p E J) := by
    apply ext_basis
    intro e m
    change translate v hv (translate w hw (basis p e m)) = basis p e m
    induction m using steps with
    | hz => simp
    | hs m j ih =>
      rw [← shift_basis]
      change translate v hv (translate w hw (mulVar j (basis p e m))) = mulVar j (basis p e m)
      rw [translate_var,map_add,map_smul,translate_var,ih,add_assoc,← add_smul,hvw,
        zero_smul,add_zero]
  exact DFunLike.congr_fun h x

/- The value at v is the constant term after translation. -/
def eval (v : J → ℂ_[p]) (hv : ∀ j, ‖v j‖ ≤ 1) (e : E) : Coeffs p E J →L[ℂ_[p]] ℂ_[p] :=
  (WeightedC0.coordCLM (e,0)).comp (translate v hv)

theorem eval_basis (e f : E) (m : J →₀ ℕ) :
    eval v hv e (basis p f m) = if e = f then ∏ j, v j ^ m j else 0 := by
  change translate v hv (basis p f m) (e,0) = _
  rw [translate_basis,translatedBasis,pack_apply,← MvPolynomial.constantCoeff_eq]
  simp

set_option maxHeartbeats 800000 in
theorem eval_hasSum (x : Coeffs p E J) (e : E) :
    HasSum (fun m : J →₀ ℕ => (∏ j, v j ^ m j) * x (e,m)) (eval v hv e x) := by
  let F (i : E × (J →₀ ℕ)) := eval v hv e (basis p i.1 i.2) * x i
  have h : HasSum F (eval v hv e x) := by
    have hm := (hasSum_points x).map (eval v hv e) (eval v hv e).continuous
    refine hm.congr_fun fun i => ?_
    change eval v hv e (basis p i.1 i.2) * x i = eval v hv e (x i • basis p i.1 i.2)
    rw [map_smul,smul_eq_mul,mul_comm]
  have hi : Function.Injective (fun m : J →₀ ℕ => (e,m)) := fun _ _ h => (Prod.mk.inj h).2
  have hz : ∀ i, i ∉ Set.range (fun m : J →₀ ℕ => (e,m)) → F i = 0 := by
    rintro ⟨f,m⟩ hm
    have hef : e ≠ f := fun he => hm ⟨m,by rw [he]⟩
    simp only [F,eval_basis,ite_eq_right hef,zero_mul]
  refine ((hi.hasSum_iff hz).mpr h).congr_fun fun m => ?_
  simp [F,eval_basis]

theorem eval_eq_tsum (x : Coeffs p E J) (e : E) :
    eval v hv e x = ∑' m : J →₀ ℕ, (∏ j, v j ^ m j) * x (e,m) :=
  (eval_hasSum hv x e).tsum_eq.symm

end Fruit.Silent.Tate
end
end

/- SilentTrace -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Filter Finset TgfqtShortProof TgfqtShortProof.Toric Dwork
open scoped Classical BigOperators Topology

variable {p : ℕ} [Fact p.Prime] {E J : Type}

abbrev Operator (p : ℕ) [Fact p.Prime] (E J : Type) :=
  Coeffs p E J →L[ℂ_[p]] Coeffs p E J

/- The input variable j is replaced by q times the output variable π j plus a j. -/
def Semilinear (T : Operator p E J) (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p]) : Prop :=
  ∀ j x, T (mulVar j x) = q • mulVar (π j) (T x) + a j • T x

def Fixed (π : Equiv.Perm J) (q : ℂ_[p]) (a v : J → ℂ_[p]) : Prop :=
  ∀ j, v j = q * v (π j) + a j

def fixedPoint (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p]) (j : J) : ℂ_[p] :=
  ∑' n : ℕ, q ^ n * a ((π ^ n) j)

variable {T : Operator p E J} {π : Equiv.Perm J} {q : ℂ_[p]} {a v : J → ℂ_[p]}

theorem fixedPoint_bound (π : Equiv.Perm J) (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (j : J) : ‖fixedPoint π q a j‖ ≤ 1 := by
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one
  intro n
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans (ha _)

theorem fixedPoint_spec (π : Equiv.Perm J) (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    Fixed π q a (fixedPoint π q a) := by
  intro j
  have hs : Summable (fun n : ℕ => q ^ n * a ((π ^ n) j)) := by
    refine Summable.of_norm_bounded (summable_norm_geometric_of_norm_lt_one hq) fun n => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ha _)
  unfold fixedPoint
  rw [hs.tsum_eq_zero_add,pow_zero,pow_zero,one_mul,Equiv.Perm.one_apply,add_comm,
    ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  rw [pow_succ q,pow_succ π,Equiv.Perm.mul_apply]
  ring

theorem Fixed.unique [Fintype J] {w : J → ℂ_[p]} (hv : Fixed π q a v)
    (hw : Fixed π q a w) (hq : ‖q‖ < 1) : v = w := by
  have h : ‖v - w‖ ≤ ‖q‖ * ‖v - w‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ?_
    intro j
    rw [Pi.sub_apply,hv j,hw j,add_sub_add_right_eq_sub,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (v - w) (π j)) (norm_nonneg q)
  by_contra hne
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hq).not_ge h

/- Small columns imply small rows since every column belongs to c₀. -/
theorem nuclear_of_columns (h : Tendsto (fun i : E × (J →₀ ℕ) =>
    ‖T (basis p i.1 i.2)‖) cofinite (𝓝 0)) : IsNuclear T := by
  rw [IsNuclear,Metric.tendsto_nhds]
  intro ε hε
  let B := {i : E × (J →₀ ℕ) | ‖T (basis p i.1 i.2)‖ < ε / 2}ᶜ
  have hf : B.Finite := h (Iio_mem_nhds (half_pos hε))
  have he : ∀ᶠ k in cofinite, ∀ i ∈ B, ‖T (basis p i.1 i.2) k‖ < ε / 2 := by
    refine (eventually_all_finite hf).mpr fun i _ => ?_
    have ht : Tendsto (fun k => ‖T (basis p i.1 i.2) k‖) cofinite (𝓝 0) := by
      simpa only [PosReal.one_val,mul_one,WeightedC0.toFun_eq_coe] using
        (T (basis p i.1 i.2)).tendsto_zero
    exact ht.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [he] with k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (rowSup_nonneg _ _)]
  refine ((rowSup_le_iff (half_pos hε).le).mpr fun i => ?_).trans_lt (half_lt_self hε)
  rw [PosReal.one_val,div_one,mul_one]
  change ‖T (basis p i.1 i.2) k‖ ≤ ε / 2
  by_cases hi : i ∈ B
  · exact (hk i hi).le
  have hi' : ‖T (basis p i.1 i.2)‖ < ε / 2 := by simpa [B] using hi
  simpa only [PosReal.one_val,mul_one] using
    (WeightedC0.term_le_norm (T (basis p i.1 i.2)) k).trans hi'.le

variable [Fintype J]

omit [Fintype J] in
theorem perm_step (π : Equiv.Perm J) (m : J →₀ ℕ) (j : J) :
    Finsupp.equivMapDomain π (m + Finsupp.single j 1) =
      Finsupp.equivMapDomain π m + Finsupp.single (π j) 1 := by
  rw [← Finsupp.equivMapDomain_single]
  ext k
  simp only [Finsupp.equivMapDomain_apply,Finsupp.add_apply]

theorem centered_basis (hT : Semilinear T π q 0) (e : E) (m : J →₀ ℕ) :
    T (basis p e m) = (∏ j, q ^ m j) •
      shift (Finsupp.equivMapDomain π m) (T (basis p e 0)) := by
  induction m using steps with
  | hz => simp [Finsupp.equivMapDomain_zero]
  | hs m j ih =>
    rw [← shift_basis]
    change T (mulVar j (basis p e m)) = _
    rw [hT j,Pi.zero_apply,zero_smul,add_zero,ih,map_smul,smul_smul,
      prod_step (fun _ => q),mul_comm q,perm_step,shift_add]

variable [Fintype E]

theorem centered_nuclear (hT : Semilinear T π q 0) (hq : ‖q‖ < 1) : IsNuclear T := by
  have hs : Summable (fun i : E × (J →₀ ℕ) => ‖∏ j, q ^ i.2 j‖) := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun _ => ?_,(hasSum_fintype _).summable⟩
    exact Finsupp.equivFunOnFinite.summable_iff.mpr
      (geometric_family (fun _ : J => q) (fun _ => hq)).2
  apply nuclear_of_columns
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun i : E × (J →₀ ℕ) => ‖∏ j, q ^ i.2 j‖ * ‖T‖) (fun i => ?_)
    (hs.mul_right ‖T‖).tendsto_cofinite_zero
  rw [centered_basis hT,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (shift_bound _ _).trans ?_
  simpa using T.le_opNorm (basis p i.1 (0 : J →₀ ℕ))

set_option maxHeartbeats 700000 in
theorem centered_trace [DecidableEq J] (hT : Semilinear T π q 0) (hq : ‖q‖ < 1) :
    nuclearTrace T = (∑ e, T (basis p e 0) (e,0)) / (1 - q • π.permMatrix ℂ_[p]).det := by
  rw [nuclearTrace_def,(centered_nuclear hT hq).summable_diag.tsum_prod,tsum_fintype,
    div_eq_mul_inv,Finset.sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [← div_eq_mul_inv]
  let F : MvPowerSeries J ℂ_[p] := fun n => T (basis p e 0) (e,n)
  refine HasSum.tsum_eq ((series_weighted π q hq F).congr_fun fun m => ?_)
  have he : (∑ j ∈ m.support, m j) = ∑ j, m j :=
    Fintype.sum_subset (f := fun j => m j) fun j hj => Finsupp.mem_support_iff.mpr hj
  rw [MvPowerSeries.coeff_mul_monomial,he,← prod_pow_eq_pow_sum]
  change T (basis p e m) (e,m) = _
  rw [centered_basis hT,WeightedC0.smul_apply,shift_coeff]
  split
  · exact mul_comm _ _
  · exact mul_zero _

omit [Fintype E] [Fintype J] in
theorem neg_bound (hv : ∀ j, ‖v j‖ ≤ 1) (j : J) : ‖(-v) j‖ ≤ 1 := by
  simpa using hv j

def center (v : J → ℂ_[p]) (hv : ∀ j, ‖v j‖ ≤ 1) (T : Operator p E J) : Operator p E J :=
  (translate v hv).comp (T.comp (translate (-v) (neg_bound hv)))

omit [Fintype E] in
theorem center_semilinear (hT : Semilinear T π q a) (hv : ∀ j, ‖v j‖ ≤ 1)
    (hf : Fixed π q a v) : Semilinear (center v hv T) π q 0 := by
  intro j x
  unfold Semilinear at hT
  simp only [center,ContinuousLinearMap.comp_apply,translate_var,map_add,map_smul,hT,
    Pi.neg_apply,Pi.zero_apply,zero_smul,add_zero,smul_add,smul_smul,neg_smul,map_neg]
  rw [add_assoc _ _ (a j • _),← add_smul,← hf j,add_assoc,add_neg_cancel,add_zero]

set_option maxHeartbeats 700000 in
theorem trace_at_fixed [DecidableEq J] (hT : Semilinear T π q a) (hq : ‖q‖ < 1)
    (hv : ∀ j, ‖v j‖ ≤ 1) (hf : Fixed π q a v) :
    IsNuclear T ∧ nuclearTrace T =
      (∑ e, eval v hv e (T (basis p e 0))) / (1 - q • π.permMatrix ℂ_[p]).det := by
  let L : Operator p E J := translate v hv
  let R : Operator p E J := translate (-v) (neg_bound hv)
  let C := center v hv T
  have hc : Semilinear C π q 0 := center_semilinear hT hv hf
  have hn := centered_nuclear hc hq
  have hL (x : Coeffs p E J) : L (R x) = x :=
    translate_cancel hv (neg_bound hv) (fun j => add_neg_cancel _) x
  have hR (x : Coeffs p E J) : R (L x) = x :=
    translate_cancel (neg_bound hv) hv (fun j => neg_add_cancel _) x
  have he : R.comp (C.comp L) = T := by
    apply ContinuousLinearMap.ext
    intro x
    change R (L (T (R (L x)))) = T x
    rw [hR,hR]
  have hc' : (C.comp L).comp R = C := by
    apply ContinuousLinearMap.ext
    intro x
    change C (L (R x)) = C x
    rw [hL]
  have hnT := (hn.comp_right L).comp_left R
  rw [he] at hnT
  refine ⟨hnT,?_⟩
  calc
    nuclearTrace T = nuclearTrace C := by
      have ht := nuclearTrace_comp_comm (hn.comp_right L) R
      rw [he,hc'] at ht
      exact ht.symm
    _ = _ := by
      rw [centered_trace hc hq]
      congr 1
      refine sum_congr rfl fun e _ => ?_
      change translate v hv (T (translate (-v) (neg_bound hv) (basis p e 0))) (e,0) = _
      rw [translate_constant]
      rfl

theorem trace_formula [DecidableEq J] (hT : Semilinear T π q a) (hq : ‖q‖ < 1)
    (ha : ∀ j, ‖a j‖ ≤ 1) :
    IsNuclear T ∧ nuclearTrace T =
      (∑ e, eval (fixedPoint π q a) (fixedPoint_bound π hq ha) e (T (basis p e 0))) /
        (1 - q • π.permMatrix ℂ_[p]).det :=
  trace_at_fixed hT hq (fixedPoint_bound π hq ha) (fixedPoint_spec π hq ha)

theorem trace_at_fixed_pow [DecidableEq J] {d : ℕ} [NeZero d]
    (hT : Semilinear T π ((p^d : ℕ) : ℂ_[p]) a)
    (hv : ∀ j, ‖v j‖ ≤ 1) (hf : Fixed π ((p^d : ℕ) : ℂ_[p]) a v) :
    IsNuclear T ∧ nuclearTrace T =
      (∑ e, eval v hv e (T (basis p e 0))) /
        (1 - ((p^d : ℕ) : ℂ_[p]) • π.permMatrix ℂ_[p]).det := by
  refine trace_at_fixed hT ?_ hv hf
  rw [Nat.cast_pow]
  exact norm_p_power (NeZero.pos d)

end Fruit.Silent.Tate
end
end

/- SilentComparison -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Finset TgfqtShortProof TgfqtShortProof.Toric Dwork
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {E A J K : Type}

/- Substitution of variables along any map. Exponents in the same fibre add. -/
def rename (g : J → K) : Coeffs p E J →L[ℂ_[p]] Coeffs p E K :=
  WeightedC0.mkCLM (fun i => basis p i.1 (i.2.mapDomain g)) 1 zero_le_one (by simp)

theorem rename_norm (g : J → K) :
    ‖(rename g : Coeffs p E J →L[ℂ_[p]] Coeffs p E K)‖ ≤ 1 :=
  WeightedC0.norm_mkCLM_le _ _ _ _

@[simp] theorem rename_basis (g : J → K) (e : E) (m : J →₀ ℕ) :
    rename g (basis p e m) = basis p e (m.mapDomain g) := by
  simp [rename,basis,Toric.pt]

theorem rename_var (g : J → K) (j : J) (x : Coeffs p E J) :
    rename g (mulVar j x) = mulVar (g j) (rename g x) := by
  have he : (rename g : Coeffs p E J →L[ℂ_[p]] Coeffs p E K).comp (mulVar j) =
      (mulVar (g j)).comp (rename g) := by
    apply ext_basis
    intro e m
    simp [mulVar,Finsupp.mapDomain_add]
  exact DFunLike.congr_fun he x

theorem eval_rename [Fintype J] [Fintype K] (g : J → K) {v : K → ℂ_[p]}
    (hv : ∀ k, ‖v k‖ ≤ 1) (e : E) (x : Coeffs p E J) :
    eval v hv e (rename g x) = eval (v ∘ g) (fun j => hv (g j)) e x := by
  have hpow (m : J →₀ ℕ) : (∏ k, v k ^ m.mapDomain g k) = ∏ j, (v ∘ g) j ^ m j := by
    induction m using steps with
    | hz => simp
    | hs m j ih =>
      rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,prod_step,prod_step,ih,Function.comp_apply]
  have he : (eval v hv e).comp (rename g) =
      eval (v ∘ g) (fun j => hv (g j)) e := by
    apply ext_basis
    intro f m
    rw [ContinuousLinearMap.comp_apply,rename_basis,eval_basis,eval_basis,hpow]
  exact DFunLike.congr_fun he x

variable {q : ℂ_[p]} {a : J → ℂ_[p]} {σ : Equiv.Perm A} {τ : Equiv.Perm J}
variable {U : Operator p E (A × J)} {T : Operator p E J}

abbrev diagonal : Coeffs p E (A × J) →L[ℂ_[p]] Coeffs p E J :=
  rename Prod.snd

/- Input series may be lifted through any one row before identifying all variables. -/
def shared (i : A) (U : Operator p E (A × J)) : Operator p E J :=
  diagonal.comp (U.comp (rename (Prod.mk i)))

theorem shared_semilinear (hU : Semilinear U (Equiv.prodCongr σ τ) q (a ∘ Prod.snd))
    (i : A) : Semilinear (shared i U) τ q a := by
  intro j x
  change rename Prod.snd (U (rename (Prod.mk i) (mulVar j x))) = _
  rw [rename_var,hU (i,j),map_add,map_smul,map_smul,rename_var]
  rfl

theorem shared_constant (U : Operator p E (A × J)) (i : A) (e : E) :
    shared i U (basis p e 0) = diagonal (U (basis p e 0)) := by
  simp [shared]

theorem intertwine (hU : Semilinear U (Equiv.prodCongr σ τ) q (a ∘ Prod.snd))
    (hT : Semilinear T τ q a)
    (h0 : ∀ e, diagonal (U (basis p e 0)) = T (basis p e 0)) :
    diagonal.comp U = T.comp diagonal := by
  apply ext_basis
  intro e m
  change diagonal (U (basis p e m)) = T (diagonal (basis p e m))
  induction m using steps with
  | hz => simpa [diagonal] using h0 e
  | hs m j ih =>
    rw [← shift_basis]
    change diagonal (U (mulVar j (basis p e m))) = T (diagonal (mulVar j (basis p e m)))
    unfold diagonal at ih ⊢
    rw [hU j,map_add,map_smul,map_smul,rename_var,ih,rename_var,hT j.2]
    rfl

theorem diagonal_section (i : A) (x : Coeffs p E J) :
    diagonal (rename (Prod.mk i) x) = x := by
  have he : diagonal.comp (rename (Prod.mk i)) =
      ContinuousLinearMap.id ℂ_[p] (Coeffs p E J) := by
    apply ext_basis
    intro e m
    rw [ContinuousLinearMap.comp_apply,diagonal,rename_basis,rename_basis,
      ← Finsupp.mapDomain_comp]
    change basis p e (m.mapDomain id) = basis p e m
    simp
  exact DFunLike.congr_fun he x

theorem shared_eq (hU : Semilinear U (Equiv.prodCongr σ τ) q (a ∘ Prod.snd))
    (hT : Semilinear T τ q a)
    (h0 : ∀ e, diagonal (U (basis p e 0)) = T (basis p e 0)) (i : A) :
    shared i U = T := by
  apply ContinuousLinearMap.ext
  intro x
  change (diagonal.comp U) (rename (Prod.mk i) x) = T x
  rw [intertwine hU hT h0,ContinuousLinearMap.comp_apply,diagonal_section]

theorem shared_independent (hU : Semilinear U (Equiv.prodCongr σ τ) q (a ∘ Prod.snd))
    (i k : A) : shared i U = shared k U :=
  shared_eq hU (shared_semilinear hU k) (fun e => (shared_constant U k e).symm) i

theorem Fixed.repeat {v : J → ℂ_[p]} (hv : Fixed τ q a v) (σ : Equiv.Perm A) :
    Fixed (Equiv.prodCongr σ τ) q (a ∘ Prod.snd) (v ∘ Prod.snd) :=
  fun i => hv i.2

variable [Fintype J] [DecidableEq J]

theorem det_ne (τ : Equiv.Perm J) (hq : ‖q‖ < 1) :
    (1 - q • τ.permMatrix ℂ_[p]).det ≠ 0 := by
  rw [det_one_sub_perm]
  refine prod_ne_zero_iff.mpr fun z _ => sub_ne_zero.mpr ?_
  have hn := (Fintype.card_pos_iff.mpr (cycle_nonempty τ z)).ne'
  have hlt : ‖q ^ Fintype.card (Rows τ z)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hn
  intro h
  rw [← h,norm_one] at hlt
  exact lt_irrefl _ hlt

variable [Fintype A] [DecidableEq A] [Fintype E]

theorem trace_ratio_at_fixed {v : J → ℂ_[p]}
    (hU : Semilinear U (Equiv.prodCongr σ τ) q (a ∘ Prod.snd))
    (hT : Semilinear T τ q a) (hq : ‖q‖ < 1) (hv : ∀ j, ‖v j‖ ≤ 1) (hf : Fixed τ q a v)
    (he : ∀ e, eval v hv e (T (basis p e 0)) =
      eval (v ∘ Prod.snd) (fun i : A × J => hv i.2) e (U (basis p e 0))) :
    nuclearTrace T =
      (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
        (1 - q • τ.permMatrix ℂ_[p]).det * nuclearTrace U := by
  have hd := det_ne (Equiv.prodCongr σ τ) hq
  rw [(trace_at_fixed hT hq hv hf).2,
    (trace_at_fixed hU hq (fun i => hv i.2) (hf.repeat σ)).2]
  simp_rw [he]
  rw [div_mul_div_comm,mul_comm (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det]
  exact (mul_div_mul_right _ _ hd).symm

theorem trace_ratio (hU : Semilinear U (Equiv.prodCongr σ τ) q (a ∘ Prod.snd))
    (hT : Semilinear T τ q a) (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (h0 : ∀ e, diagonal (U (basis p e 0)) = T (basis p e 0)) :
    nuclearTrace T =
      (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
        (1 - q • τ.permMatrix ℂ_[p]).det * nuclearTrace U := by
  refine trace_ratio_at_fixed hU hT hq (fixedPoint_bound τ hq ha) (fixedPoint_spec τ hq ha)
    (fun e => ?_)
  rw [← h0,diagonal,eval_rename]

theorem shared_trace (hU : Semilinear U (Equiv.prodCongr σ τ) q (a ∘ Prod.snd))
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) (i : A) :
    IsNuclear U ∧ IsNuclear (shared i U) ∧
      nuclearTrace (shared i U) =
        (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
          (1 - q • τ.permMatrix ℂ_[p]).det * nuclearTrace U := by
  have ht := shared_semilinear hU i
  exact ⟨(trace_formula hU hq (fun k => ha k.2)).1,(trace_formula ht hq ha).1,
    trace_ratio hU ht hq ha (fun e => (shared_constant U i e).symm)⟩

theorem trace_ratio_pow {d : ℕ} [NeZero d]
    (hU : Semilinear U (Equiv.prodCongr σ τ) ((p^d : ℕ) : ℂ_[p]) (a ∘ Prod.snd))
    (hT : Semilinear T τ ((p^d : ℕ) : ℂ_[p]) a) (ha : ∀ j, ‖a j‖ ≤ 1)
    (h0 : ∀ e, diagonal (U (basis p e 0)) = T (basis p e 0)) :
    nuclearTrace T =
      (1 - ((p^d : ℕ) : ℂ_[p]) • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
        (1 - ((p^d : ℕ) : ℂ_[p]) • τ.permMatrix ℂ_[p]).det * nuclearTrace U := by
  refine trace_ratio hU hT ?_ ha h0
  rw [Nat.cast_pow]
  exact norm_p_power (NeZero.pos d)

open Descent Fibre in
theorem trace_ratio_fibre [Nonempty A] {d : ℕ} [NeZero d] {β : J → Bar p}
    (hU : Semilinear U (Equiv.prodCongr σ τ) ((p^d : ℕ) : ℂ_[p]) (a ∘ Prod.snd))
    (hT : Semilinear T τ ((p^d : ℕ) : ℂ_[p]) a) (ha : ∀ j, ‖a j‖ ≤ 1)
    (h0 : ∀ e, diagonal (U (basis p e 0)) = T (basis p e 0))
    (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) :
    nuclearTrace T =
      orientation σ τ ℂ_[p] * (Fintype.card (Pts σ τ d β) : ℂ_[p]) * nuclearTrace U := by
  rw [trace_ratio_pow hU hT ha h0,det_ratio σ τ hβ hb,orientation]

/- Finite alternating traces and digit sums allow a separate basis in each summand. -/
omit [Fintype E] in
theorem trace_ratio_sum [Fintype K] {B : K → Type} [∀ k, Fintype (B k)]
    (weight : K → ℂ_[p]) {b : K → J → ℂ_[p]}
    {V : ∀ k, Operator p (B k) (A × J)} {W : ∀ k, Operator p (B k) J}
    (hV : ∀ k, Semilinear (V k) (Equiv.prodCongr σ τ) q (b k ∘ Prod.snd))
    (hW : ∀ k, Semilinear (W k) τ q (b k)) (hq : ‖q‖ < 1)
    (hb : ∀ k j, ‖b k j‖ ≤ 1)
    (h0 : ∀ k e, diagonal (V k (basis p e 0)) = W k (basis p e 0)) :
    (∑ k, weight k * nuclearTrace (W k)) =
      (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
        (1 - q • τ.permMatrix ℂ_[p]).det * ∑ k, weight k * nuclearTrace (V k) := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [trace_ratio (hV k) (hW k) hq (hb k) (h0 k),mul_left_comm]

end Fruit.Silent.Tate
end
end

/- SilentProduct -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Filter Finset TgfqtShortProof TgfqtShortProof.Toric Dwork
open scoped Classical BigOperators Topology

variable {p : ℕ} [Fact p.Prime] {E A J : Type}

/- Realize an arbitrary column matrix F as P ↦ F(v) P(qπv+a). -/
section MatrixBranch
variable [Fintype J] [Fintype E] {q : ℂ_[p]} {a : J → ℂ_[p]}
variable (π : Equiv.Perm J) (hq : ‖q‖ ≤ 1) (F : E → Coeffs p E J)

def column (π : Equiv.Perm J) (q : ℂ_[p]) (F : E → Coeffs p E J)
    (i : E × (J →₀ ℕ)) : Coeffs p E J :=
  (∏ j, q ^ i.2 j) • shift (Finsupp.equivMapDomain π i.2) (F i.1)

theorem column_bound (hq : ‖q‖ ≤ 1) (F : E → Coeffs p E J) (i : E × (J →₀ ℕ)) :
    ‖column π q F i‖ ≤ ‖F‖ := by
  have h : ‖∏ j, q ^ i.2 j‖ ≤ 1 := by
    rw [prod_pow_eq_pow_sum,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hq
  rw [column,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans
    ((shift_bound _ _).trans (norm_le_pi_norm F _))

def linearBranch (π : Equiv.Perm J) (hq : ‖q‖ ≤ 1) (F : E → Coeffs p E J) :
    Operator p E J :=
  WeightedC0.mkCLM (column π q F) ‖F‖ (norm_nonneg _)
    (by intro i; simpa using column_bound π hq F i)

theorem linearBranch_basis (e : E) (m : J →₀ ℕ) :
    linearBranch π hq F (basis p e m) = column π q F (e,m) := by
  simp [linearBranch,basis,Toric.pt]

theorem linearBranch_var (j : J) (x : Coeffs p E J) :
    linearBranch π hq F (mulVar j x) = q • mulVar (π j) (linearBranch π hq F x) := by
  let L := linearBranch π hq F
  have he : L.comp (mulVar j) = q • (mulVar (π j)).comp L := by
    apply ext_basis
    intro e m
    change linearBranch π hq F (shift (Finsupp.single j 1) (basis p e m)) =
      q • mulVar (π j) (linearBranch π hq F (basis p e m))
    rw [shift_basis,linearBranch_basis,linearBranch_basis]
    simp only [column,prod_step (fun _ : J => q),perm_step,shift_add,map_smul,smul_smul,mulVar]
    rw [mul_comm _ q]
  exact DFunLike.congr_fun he x

def branch (π : Equiv.Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (F : E → Coeffs p E J) : Operator p E J :=
  (linearBranch π hq F).comp (translate a ha)

theorem branch_semilinear (ha : ∀ j, ‖a j‖ ≤ 1) :
    Semilinear (branch π hq ha F) π q a := by
  intro j x
  simp only [branch,ContinuousLinearMap.comp_apply,translate_var,map_add,map_smul,
    linearBranch_var]

theorem branch_constant (ha : ∀ j, ‖a j‖ ≤ 1) (e : E) :
    branch π hq ha F (basis p e 0) = F e := by
  simp [branch,linearBranch_basis,column,Finsupp.equivMapDomain_zero]

omit [Fintype J] [Fintype E] in
theorem semilinear_ext {π : Equiv.Perm J} {S T : Operator p E J}
    (hS : Semilinear S π q a) (hT : Semilinear T π q a)
    (h : ∀ e, S (basis p e 0) = T (basis p e 0)) : S = T := by
  apply ext_basis
  intro e m
  induction m using steps with
  | hz => exact h e
  | hs m j ih =>
    rw [← shift_basis]
    change S (mulVar j (basis p e m)) = T (mulVar j (basis p e m))
    rw [hS j,hT j,ih]

theorem branch_unique {T : Operator p E J} (ha : ∀ j, ‖a j‖ ≤ 1)
    (hT : Semilinear T π q a) (hF : ∀ e, T (basis p e 0) = F e) :
    T = branch π hq ha F :=
  semilinear_ext hT (branch_semilinear π hq F ha)
    (fun e => (hF e).trans (branch_constant π hq F ha e).symm)

theorem branch_trace [DecidableEq J] (h : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    IsNuclear (branch π h.le ha F) ∧ nuclearTrace (branch π h.le ha F) =
      (∑ e, eval (fixedPoint π q a) (fixedPoint_bound π h ha) e (F e)) /
        (1 - q • π.permMatrix ℂ_[p]).det := by
  simpa only [branch_constant] using trace_formula (branch_semilinear π h.le F ha) h ha

end MatrixBranch

/- Unconditional products in the nonarchimedean coefficient field. -/
theorem bounded_summable {I : Type} {f : I → ℂ_[p]} (h : Summable f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖f i‖ ≤ B := by
  let x : WeightedC0 p I (fun _ => PosReal.one) :=
    ⟨f,by simpa only [PosReal.one_val,mul_one] using
      tendsto_zero_iff_norm_tendsto_zero.mp h.tendsto_cofinite_zero⟩
  refine ⟨‖x‖,norm_nonneg _,fun i => ?_⟩
  change ‖x i‖ ≤ ‖x‖
  simpa only [PosReal.one_val,mul_one] using WeightedC0.term_le_norm x i

theorem family_product {I : Type} [Fintype A] {f : A → I → ℂ_[p]} {s : A → ℂ_[p]}
    (h : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun n : A → I => ∏ i, f i (n i)) (∏ i, s i) := by
  suffices aux : ∀ N : ℕ, ∀ (T : Type) [Fintype T], Fintype.card T ≤ N →
      ∀ (g : T → I → ℂ_[p]) (u : T → ℂ_[p]), (∀ i, HasSum (g i) (u i)) →
        HasSum (fun n : T → I => ∏ i, g i (n i)) (∏ i, u i) from
    aux _ A le_rfl f s h
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro T inst hN g u hu
    cases isEmpty_or_nonempty T with
    | inl hT => simp
    | inr hT =>
      let i := Classical.arbitrary T
      let U := {j : T // j ≠ i}
      have hU : Fintype.card U < N :=
        (Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp)).trans_le hN
      have hs := ih _ hU U le_rfl (fun j => g j.val) (fun j => u j.val) (fun j => hu j.val)
      obtain ⟨B,hB,hb⟩ := bounded_summable (hu i).summable
      obtain ⟨C,_,hc⟩ := bounded_summable hs.summable
      have hm := Dwork.summable_prod_mul (hu i).summable hs.summable
        (M := max B C) (le_max_of_le_left hB)
        (fun n => le_max_of_le_left (hb n)) (fun n => le_max_of_le_right (hc n))
      rw [prod_at i u]
      refine ((Equiv.funSplitAt i I).hasSum_iff.mpr ((hu i).mul hs hm)).congr_fun ?_
      exact fun n => prod_at i (fun j => g j (n j))

theorem of_summable_rows [Fintype E] (x : E → (J →₀ ℕ) → ℂ_[p])
    (h : ∀ e, Summable (x e)) :
    Tendsto (fun i : E × (J →₀ ℕ) => ‖x i.1 i.2‖ * PosReal.one.val) cofinite (𝓝 0) := by
  simp only [PosReal.one_val,mul_one]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B (e : E) := {m | dist ‖x e m‖ 0 < ε}ᶜ
  have hf (e : E) : (B e).Finite :=
    Metric.tendsto_nhds.mp (tendsto_zero_iff_norm_tendsto_zero.mp (h e).tendsto_cofinite_zero) ε hε
  have hu := Set.finite_iUnion fun e => (hf e).image (Prod.mk e)
  filter_upwards [hu.compl_mem_cofinite] with i hi
  by_contra hn
  exact hi (Set.mem_iUnion.mpr ⟨i.1,i.2,hn,rfl⟩)

variable [Fintype A] [Fintype J] (σ : Equiv.Perm A)

def rowExp (σ : Equiv.Perm A) : ((A × J) →₀ ℕ) ≃ (A → (J →₀ ℕ)) where
  toFun m i := Finsupp.equivFunOnFinite.symm (fun j => m (σ i,j))
  invFun n := Finsupp.equivFunOnFinite.symm (fun k => n (σ.symm k.1) k.2)
  left_inv := by
    intro m
    ext k
    simp
  right_inv := by
    intro n
    funext i
    ext j
    simp

variable {B : A → Type} [∀ i, Fintype (B i)]

def rowProduct (σ : Equiv.Perm A) (x : ∀ i, Coeffs p (B (σ i)) J) :
    Coeffs p (∀ i, B i) (A × J) where
  toFun z := ∏ i, x i (z.1 (σ i),rowExp σ z.2 i)
  tendsto_zero := by
    refine of_summable_rows (fun (e : ∀ i, B i) (m : (A × J) →₀ ℕ) => ∏ i, x i (e (σ i),rowExp σ m i)) fun e => ?_
    have hs (i : A) : Summable (fun n => x i (e (σ i),n)) := by
      have ht : Summable (fun k => x i k) := by
        rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
          tendsto_zero_iff_norm_tendsto_zero]
        simpa only [PosReal.one_val,mul_one,WeightedC0.toFun_eq_coe] using (x i).tendsto_zero
      exact ht.comp_injective (i := fun n => (e (σ i),n)) fun _ _ h => (Prod.mk.inj h).2
    exact (rowExp σ).summable_iff.mpr (family_product (fun i => (hs i).hasSum)).summable

theorem eval_rowProduct (x : ∀ i, Coeffs p (B (σ i)) J) (e : ∀ i, B i)
    {v : J → ℂ_[p]} (hv : ∀ j, ‖v j‖ ≤ 1) :
    eval (v ∘ Prod.snd) (fun k : A × J => hv k.2) e (rowProduct (B := B) σ x) =
      ∏ i, eval v hv (e (σ i)) (x i) := by
  have h := family_product (fun i : A => eval_hasSum hv (x i) (e (σ i)))
  refine (eval_hasSum (v := v ∘ Prod.snd) (fun k : A × J => hv k.2) (rowProduct (B := B) σ x) e).unique
    (((rowExp σ).hasSum_iff.mpr h).congr_fun fun m => ?_)
  simp only [Function.comp_apply,prod_mul_distrib]
  rw [Fintype.prod_prod_type]
  have hp : (∏ i, ∏ j, v j ^ m (i,j)) = ∏ i, ∏ j, v j ^ rowExp σ m i j := by
    rw [← Equiv.prod_comp σ (fun i => ∏ j, v j ^ m (i,j))]
    simp [rowExp]
  rw [hp]
  rfl

def productColumns (σ : Equiv.Perm A) (F : ∀ i, B i → Coeffs p (B (σ i)) J)
    (e : ∀ i, B i) : Coeffs p (∀ i, B i) (A × J) :=
  rowProduct (B := B) σ (fun i => F i (e i))

variable [DecidableEq A] [DecidableEq J] (τ : Equiv.Perm J)
variable {q : ℂ_[p]} {a : J → ℂ_[p]}

set_option maxHeartbeats 900000 in
theorem product_trace (F : ∀ i, B i → Coeffs p (B (σ i)) J)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    let G := productColumns (B := B) σ F
    let U := branch (Equiv.prodCongr σ τ) hq.le (a := a ∘ Prod.snd) (fun k => ha k.2) G
    let T := branch τ hq.le ha (fun e => diagonal (G e))
    let v := fixedPoint τ q a
    let N := ∑ e : ∀ i, B i, ∏ i, eval v (fixedPoint_bound τ hq ha) (e (σ i)) (F i (e i))
    IsNuclear U ∧ IsNuclear T ∧
      nuclearTrace U = N / (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det ∧
      nuclearTrace T = N / (1 - q • τ.permMatrix ℂ_[p]).det ∧
      nuclearTrace T =
        (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
          (1 - q • τ.permMatrix ℂ_[p]).det * nuclearTrace U := by
  intro G U T v N
  have hU : Semilinear U (Equiv.prodCongr σ τ) q (a ∘ Prod.snd) :=
    branch_semilinear _ _ _ _
  have hT : Semilinear T τ q a := branch_semilinear _ _ _ _
  have h0 (e) : diagonal (U (basis p e 0)) = T (basis p e 0) := by
    simp only [U,T,branch_constant]
  have hv : ∀ j, ‖v j‖ ≤ 1 := fixedPoint_bound τ hq ha
  have hf : Fixed τ q a v := fixedPoint_spec τ hq ha
  obtain ⟨hu,eu⟩ := trace_at_fixed hU hq (fun k => hv k.2) (hf.repeat σ)
  obtain ⟨ht,et⟩ := trace_at_fixed hT hq hv hf
  have he (e : ∀ i, B i) :
      eval (v ∘ Prod.snd) (fun k : A × J => hv k.2) e (U (basis p e 0)) =
        ∏ i, eval v hv (e (σ i)) (F i (e i)) := by
    unfold U
    rw [branch_constant]
    exact eval_rowProduct (B := B) σ (fun i => F i (e i)) e hv
  refine ⟨hu,ht,?_,?_,trace_ratio hU hT hq ha h0⟩
  · rw [eu]
    exact congrArg (fun z : ℂ_[p] => z /
      (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det)
      (sum_congr rfl (fun e _ => he e))
  · rw [et]
    refine congrArg (fun z : ℂ_[p] => z / (1 - q • τ.permMatrix ℂ_[p]).det)
      (sum_congr rfl (fun e _ => ?_))
    rw [← h0,diagonal,eval_rename]
    exact he e

end Fruit.Silent.Tate
end
end

/- SilentBlocks -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {E H K J : Type}

theorem compact_comp_bound {I L N : Type} {v : I → PosReal} {w : L → PosReal}
    {u : N → PosReal} {S : WeightedC0 p L w →L[ℂ_[p]] WeightedC0 p N u}
    {T : WeightedC0 p I v →L[ℂ_[p]] WeightedC0 p L w} (hs : ‖S‖ ≤ 1) (ht : ‖T‖ ≤ 1) :
    ‖S.comp T‖ ≤ 1 :=
  (S.opNorm_comp_le T).trans ((mul_le_of_le_one_left (norm_nonneg _) hs).trans ht)

/- A split inclusion preserves the trace of every positive power. -/
theorem retract_trace {I L : Type} {w : I → PosReal} {u : L → PosReal}
    {T : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
    (i : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p L u)
    (r : WeightedC0 p L u →L[ℂ_[p]] WeightedC0 p I w)
    (h : ∀ x, r (i x) = x) (hT : IsNuclear T) {n : ℕ} (hn : 1 ≤ n) :
    nuclearTrace ((i.comp (T.comp r)) ^ n) = nuclearTrace (T ^ n) := by
  have he : (i.comp (T.comp r)) ^ n = i.comp ((T ^ n).comp r) := by
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      rw [pow_succ',pow_succ' T,ih]
      apply ContinuousLinearMap.ext
      intro x
      change i (T (r (i ((T ^ n) (r x))))) = i (T ((T ^ n) (r x)))
      rw [h]
  have hs : ((T ^ n).comp r).comp i = T ^ n := by
    apply ContinuousLinearMap.ext
    intro x
    change (T ^ n) (r (i x)) = _
    rw [h]
  rw [he,← nuclearTrace_comp_comm ((hT.pow hn).comp_right r) i,hs]

theorem center_trace_pow [Fintype J] {v : J → ℂ_[p]} (hv : ∀ j, ‖v j‖ ≤ 1)
    {T : Operator p E J} (hT : IsNuclear T) {n : ℕ} (hn : 1 ≤ n) :
    nuclearTrace ((center v hv T) ^ n) = nuclearTrace (T ^ n) :=
  retract_trace (translate v hv) (translate (-v) (neg_bound hv))
    (translate_cancel (neg_bound hv) hv (fun _ => neg_add_cancel _)) hT hn

theorem center_bound [Fintype J] {v : J → ℂ_[p]} (hv : ∀ j, ‖v j‖ ≤ 1)
    {T : Operator p E J} (hT : ‖T‖ ≤ 1) : ‖center v hv T‖ ≤ 1 :=
  compact_comp_bound (translate_norm hv) (compact_comp_bound hT (translate_norm (neg_bound hv)))

/- Move a basis label or kill it, leaving the series variable untouched. -/
def labels (f : E → Option H) : Coeffs p E J →L[ℂ_[p]] Coeffs p H J :=
  WeightedC0.mkCLM (fun i => (f i.1).elim 0 (fun h => basis p h i.2)) 1 zero_le_one
    (by intro i; cases f i.1 <;> simp)

theorem labels_basis (f : E → Option H) (e : E) (m : J →₀ ℕ) :
    labels f (basis p e m) = (f e).elim 0 (fun h => basis p h m) := by
  simp [labels,basis,TgfqtShortProof.Toric.pt]

theorem labels_bound (f : E → Option H) :
    ‖(labels f : Coeffs p E J →L[ℂ_[p]] Coeffs p H J)‖ ≤ 1 :=
  WeightedC0.norm_mkCLM_le _ _ _ _

theorem labels_var (f : E → Option H) (j : J) (x : Coeffs p E J) :
    labels f (mulVar j x) = mulVar j (labels f x) := by
  have he : (labels f : Coeffs p E J →L[ℂ_[p]] Coeffs p H J).comp (mulVar j) =
      (mulVar j).comp (labels f) := by
    apply ext_basis
    intro e m
    simp only [ContinuousLinearMap.comp_apply,mulVar,shift_basis,labels_basis]
    cases f e <;> simp
  exact DFunLike.congr_fun he x

structure Inclusion (E H : Type) where
  put : E → H
  get : H → Option E
  cancel : ∀ e, get (put e) = some e

namespace Inclusion

variable (s : Inclusion E H) {T : Operator p E J}

def pad (s : Inclusion E H) (T : Operator p E J) : Operator p H J :=
  (labels (some ∘ s.put)).comp (T.comp (labels s.get))

theorem cancels (x : Coeffs p E J) : labels s.get (labels (some ∘ s.put) x) = x := by
  have h : (labels s.get).comp (labels (some ∘ s.put)) =
      ContinuousLinearMap.id ℂ_[p] (Coeffs p E J) := by
    apply ext_basis
    intro e m
    simp [labels_basis,s.cancel]
  exact DFunLike.congr_fun h x

theorem pad_trace (hT : IsNuclear T) {n : ℕ} (hn : 1 ≤ n) :
    nuclearTrace ((s.pad T) ^ n) = nuclearTrace (T ^ n) :=
  retract_trace _ _ s.cancels hT hn

theorem pad_bound (hT : ‖T‖ ≤ 1) : ‖s.pad T‖ ≤ 1 :=
  compact_comp_bound (labels_bound _) (compact_comp_bound hT (labels_bound _))

theorem pad_semilinear {τ : Equiv.Perm J} {q : ℂ_[p]} {a : J → ℂ_[p]}
    (hT : Semilinear T τ q a) : Semilinear (s.pad T) τ q a := by
  intro j x
  unfold Semilinear at hT
  simp only [pad,ContinuousLinearMap.comp_apply,labels_var,hT,map_add,map_smul]

end Inclusion

def lowerPart (E K : Type) : Inclusion E (E ⊕ K) :=
  ⟨Sum.inl,Sum.elim some (fun _ => none),fun _ => rfl⟩

def upperPart (E K : Type) : Inclusion K (E ⊕ K) :=
  ⟨Sum.inr,Sum.elim (fun _ => none) some,fun _ => rfl⟩

def piece (U : Operator p E J) (V : Operator p K J) (b : Bool) : Operator p (E ⊕ K) J :=
  if b then (upperPart E K).pad V else (lowerPart E K).pad U

def parity (b : Bool) (R : Type) [Ring R] : R := if b then -1 else 1

variable {U : Operator p E J} {V : Operator p K J}

theorem piece_semilinear {τ : Equiv.Perm J} {q : ℂ_[p]} {a : J → ℂ_[p]}
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) (b : Bool) :
    Semilinear (piece U V b) τ q a := by
  cases b
  · exact (lowerPart E K).pad_semilinear hU
  · exact (upperPart E K).pad_semilinear hV

theorem piece_bound (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (b : Bool) :
    ‖piece U V b‖ ≤ 1 := by
  cases b
  · exact (lowerPart E K).pad_bound hU
  · exact (upperPart E K).pad_bound hV

theorem piece_difference (hU : IsNuclear U) (hV : IsNuclear V) {n : ℕ} (hn : 1 ≤ n) :
    nuclearTrace (U ^ n) - nuclearTrace (V ^ n) =
      ∑ b : Bool, parity b ℂ_[p] * nuclearTrace ((piece U V b) ^ n) := by
  simp only [Fintype.sum_bool,parity,piece,Bool.false_eq_true,ite_false,ite_true,
    Inclusion.pad_trace _ hU hn,Inclusion.pad_trace _ hV hn,neg_mul,one_mul]
  abel

end Fruit.Silent.Tate
end
end

/- SilentLoops -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A E K J : Type} [Fintype A] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J) {q : ℂ_[p]} {a v : J → ℂ_[p]}

def configurations (A E J : Type) [Fintype A] [Fintype J] :
    ((A → E) × ((A × J) →₀ ℕ)) ≃ (A → E × (J →₀ ℕ)) where
  toFun z i := (z.1 i,rowExp (Equiv.refl A) z.2 i)
  invFun x := (fun i => (x i).1,(rowExp (Equiv.refl A)).symm (fun i => (x i).2))
  left_inv := by intro z; simp
  right_inv := by intro x; funext i; simp

def diagonalValue (W : Cycles σ → Operator p E J) (v : J → ℂ_[p]) (hv : ∀ j, ‖v j‖ ≤ 1)
    (e : A → E) : ℂ_[p] :=
  ∏ i, eval v hv (e (σ i)) (W (cycleId σ i) (basis p (e i) 0))

omit [Fintype A] in
theorem centered_entry {T : Operator p E J} (ht : Semilinear T τ q a)
    (hv : ∀ j, ‖v j‖ ≤ 1) (hf : Fixed τ q a v) (e f : E) (m : J →₀ ℕ) :
    matrixEntry (center v hv T) (f,Finsupp.equivMapDomain τ m) (e,m) =
      (∏ j, q ^ m j) * eval v hv f (T (basis p e 0)) := by
  change center v hv T (basis p e m) _ = _
  rw [centered_basis (center_semilinear ht hv hf),WeightedC0.smul_apply,shift_coeff,
    ite_eq_left le_rfl,tsub_self]
  simp only [center,ContinuousLinearMap.comp_apply,translate_constant]
  rfl

omit [Fintype A] in
theorem centered_entry_le {T : Operator p E J} (ht : Semilinear T τ q a)
    (hv : ∀ j, ‖v j‖ ≤ 1) (hf : Fixed τ q a v) (e f : E) (m n : J →₀ ℕ)
    (h : matrixEntry (center v hv T) (f,n) (e,m) ≠ 0) :
    Finsupp.equivMapDomain τ m ≤ n := by
  change center v hv T (basis p e m) (f,n) ≠ 0 at h
  rw [centered_basis (center_semilinear ht hv hf),WeightedC0.smul_apply,shift_coeff] at h
  by_contra hn
  rw [ite_eq_right hn,mul_zero] at h
  contradiction

/- On a closed permutation loop each output exponent dominates the permuted input.
   Total degree forces equality on all rows at once. -/
set_option maxHeartbeats 700000 in
theorem loop_term (W : Cycles σ → Operator p E J) (hw : ∀ z, Semilinear (W z) τ q a)
    (hv : ∀ j, ‖v j‖ ≤ 1) (hf : Fixed τ q a v) (e : A → E) (m : (A × J) →₀ ℕ) :
    Loops.many σ (fun z => center v hv (W z)) (configurations A E J (e,m)) =
      diagonalValue σ W v hv e *
        (if ∀ k, m (Equiv.prodCongr σ τ k) = m k then q ^ (∑ k ∈ m.support, m k)
          else 0) := by
  let r := rowExp (Equiv.refl A) m
  change (∏ i, matrixEntry (center v hv (W (cycleId σ i)))
    (e (σ i),r (σ i)) (e i,r i)) = _
  by_cases hm : ∀ k, m (Equiv.prodCongr σ τ k) = m k
  · rw [ite_eq_left hm]
    have hr (i : A) : r (σ i) = Finsupp.equivMapDomain τ (r i) := by
      ext j
      change m (σ i,j) = m (i,τ.symm j)
      simpa [Equiv.prodCongr_apply] using hm (i,τ.symm j)
    have he : (∑ k ∈ m.support, m k) = ∑ k, m k :=
      Fintype.sum_subset (f := fun k => m k) fun k hk => Finsupp.mem_support_iff.mpr hk
    rw [he,← prod_pow_eq_pow_sum,Fintype.prod_prod_type,mul_comm,diagonalValue,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [hr i,centered_entry τ (hw (cycleId σ i)) hv hf]
    rfl
  rw [ite_eq_right hm,mul_zero]
  by_contra hn
  have hle (i : A) : Finsupp.equivMapDomain τ (r i) ≤ r (σ i) :=
    centered_entry_le τ (hw (cycleId σ i)) hv hf (e i) (e (σ i)) (r i) (r (σ i))
      ((prod_ne_zero_iff.mp hn) i (mem_univ i))
  apply hm
  apply (shifted_exponent_le (Equiv.prodCongr σ τ) m).mp
  rintro ⟨i,j⟩
  change m (σ.symm i,τ.symm j) ≤ m (i,j)
  have ht := hle (σ.symm i) j
  rw [Equiv.apply_symm_apply] at ht
  exact ht

variable [Fintype E] [DecidableEq A] [DecidableEq J]

set_option maxHeartbeats 800000 in
theorem cycle_product (W : Cycles σ → Operator p E J) (hw : ∀ z, Semilinear (W z) τ q a)
    (hn : ∀ z, ‖W z‖ ≤ 1) (hq : ‖q‖ < 1) (hv : ∀ j, ‖v j‖ ≤ 1)
    (hf : Fixed τ q a v) :
    (∏ z, nuclearTrace ((W z) ^ Fintype.card (Rows σ z))) =
      (∑ e, diagonalValue σ W v hv e) /
        (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det := by
  let C (z) := center v hv (W z)
  have hc (z) : IsNuclear (C z) := centered_nuclear (center_semilinear (hw z) hv hf) hq
  have he (z) : nuclearTrace ((C z) ^ Fintype.card (Rows σ z)) =
      nuclearTrace ((W z) ^ Fintype.card (Rows σ z)) :=
    center_trace_pow hv (trace_at_fixed (hw z) hq hv hf).1
      (Fintype.card_pos_iff.mpr (cycle_nonempty σ z))
  have hs := (configurations A E J).hasSum_iff.mpr
    (Loops.traces σ C hc (fun z => center_bound hv (hn z)))
  simp_rw [he] at hs
  rw [← hs.tsum_eq,hs.summable.tsum_prod,tsum_fintype,div_eq_mul_inv,Finset.sum_mul]
  refine sum_congr rfl fun e _ => ?_
  refine HasSum.tsum_eq (((series_finsupp (Equiv.prodCongr σ τ) q hq).mul_left
    (diagonalValue σ W v hv e)).congr_fun fun m => ?_)
  exact loop_term σ τ W hw hv hf e m

def jointColumns (W : Cycles σ → Operator p E J) (e : A → E) : Coeffs p (A → E) J :=
  diagonal (productColumns (B := fun _ => E) σ
    (fun i x => W (cycleId σ i) (basis p x 0)) e)

def joint (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (W : Cycles σ → Operator p E J) :
    Operator p (A → E) J :=
  branch τ hq ha (jointColumns σ W)

omit [DecidableEq A] [DecidableEq J] in
theorem joint_eval (W : Cycles σ → Operator p E J) (hv : ∀ j, ‖v j‖ ≤ 1) (e : A → E) :
    eval v hv e (jointColumns σ W e) = diagonalValue σ W v hv e := by
  rw [jointColumns,diagonal,eval_rename]
  exact eval_rowProduct (B := fun _ => E) σ
    (fun i => W (cycleId σ i) (basis p (e i) 0)) e hv

theorem joint_trace (W : Cycles σ → Operator p E J) (hw : ∀ z, Semilinear (W z) τ q a)
    (hn : ∀ z, ‖W z‖ ≤ 1) (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
        (1 - q • τ.permMatrix ℂ_[p]).det *
        (∏ z, nuclearTrace ((W z) ^ Fintype.card (Rows σ z))) =
      nuclearTrace (joint σ τ hq.le ha W) := by
  have hv := fixedPoint_bound τ hq ha
  have hd := det_ne (Equiv.prodCongr σ τ) hq
  rw [cycle_product σ τ W hw hn hq hv (fixedPoint_spec τ hq ha),joint,
    (branch_trace τ (jointColumns σ W) hq ha).2]
  simp_rw [joint_eval]
  rw [div_mul_div_comm,mul_comm (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det]
  exact mul_div_mul_right _ _ hd

variable [Fintype K] {U : Operator p E J} {V : Operator p K J}

def choiceSign (c : Cycles σ → Bool) (R : Type) [CommRing R] :=
  ∏ z, parity (c z) R

def jointChoice (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (U : Operator p E J) (V : Operator p K J) (c : Cycles σ → Bool) :
    Operator p (A → E ⊕ K) J :=
  joint σ τ hq ha (fun z => piece U V (c z))

def alternating (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (U : Operator p E J)
    (V : Operator p K J) : ℂ_[p] :=
  ∑ c : Cycles σ → Bool, choiceSign σ c ℂ_[p] * nuclearTrace (jointChoice σ τ hq ha U V c)

theorem alternating_trace (hU : Semilinear U τ q a) (hV : Semilinear V τ q a)
    (nu : ‖U‖ ≤ 1) (nv : ‖V‖ ≤ 1) (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
        (1 - q • τ.permMatrix ℂ_[p]).det *
        (∏ z, (nuclearTrace (U ^ Fintype.card (Rows σ z)) -
          nuclearTrace (V ^ Fintype.card (Rows σ z)))) =
      alternating σ τ hq.le ha U V := by
  have h (z : Cycles σ) := piece_difference (trace_formula hU hq ha).1
    (trace_formula hV hq ha).1 (n := Fintype.card (Rows σ z))
    (Fintype.card_pos_iff.mpr (cycle_nonempty σ z))
  simp_rw [h]
  rw [Fintype.prod_sum,Finset.mul_sum,alternating]
  refine sum_congr rfl fun c _ => ?_
  rw [prod_mul_distrib,mul_left_comm]
  exact congrArg (choiceSign σ c ℂ_[p] * ·)
    (joint_trace σ τ (fun z => piece U V (c z)) (fun z => piece_semilinear hU hV (c z))
      (fun z => piece_bound nu nv (c z)) hq ha)

omit [Fintype A] [Fintype J] [Fintype E] [Fintype K] [DecidableEq A] [DecidableEq J] in
theorem power_contract (p b : ℕ) [Fact p.Prime] [NeZero b] :
    ‖((p^b : ℕ) : ℂ_[p])‖ < 1 := by
  rw [Nat.cast_pow]
  exact norm_p_power (NeZero.pos b)

theorem ratio_loops {b : ℕ} [NeZero b]
    (hU : Semilinear U τ ((p^b : ℕ) : ℂ_[p]) a)
    (hV : Semilinear V τ ((p^b : ℕ) : ℂ_[p]) a)
    (nu : ‖U‖ ≤ 1) (nv : ‖V‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    Fruit.Grid.ratio σ τ p b * (∏ z : Cycles σ,
        (nuclearTrace (U ^ Fintype.card (Rows σ z)) -
        nuclearTrace (V ^ Fintype.card (Rows σ z)))) =
      alternating σ τ (power_contract p b).le ha U V :=
  alternating_trace σ τ hU hV nu nv (power_contract p b) ha

end Fruit.Silent.Tate
end
end

/- SilentSuper -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset Fruit.Fiber
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A E K J : Type}
variable [Fintype A] [Fintype E] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J) {q : ℂ_[p]} {a : J → ℂ_[p]}

abbrev Stable := {s : Finset A // ∀ i, σ i ∈ s ↔ i ∈ s}

def stableEquiv : Finset (Cycles σ) ≃ Stable σ where
  toFun s := ⟨cycleUnion σ s,cycleUnion_stable σ s⟩
  invFun s := s.val.image (cycleId σ)
  left_inv := image_cycleUnion σ
  right_inv s := Subtype.ext (cycleUnion_image σ s.val s.property)

/- s is the subset of rows in homological degree one. -/
def common (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (T : A → Operator p E J) :
    Operator p (A → E) J :=
  branch τ hq ha (fun e => diagonal
    (productColumns (B := fun _ => E) σ (fun i x => T i (basis p x 0)) e))

def onRows (U V : Operator p E J) (s : Finset A) (i : A) : Operator p E J :=
  if i ∈ s then V else U

variable [DecidableEq A]

theorem common_union (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (U V : Operator p E J)
    (s : Finset (Cycles σ)) :
    common σ τ hq ha (onRows U V (cycleUnion σ s)) =
      joint σ τ hq ha (fun z => if z ∈ s then V else U) := by
  have h : onRows U V (cycleUnion σ s) =
      (fun i => if cycleId σ i ∈ s then V else U) := by
    funext i
    simp only [onRows,mem_cycleUnion]
  rw [h]
  rfl

variable [DecidableEq J]

def koszul (s : Stable σ) (R : Type) [CommRing R] : R :=
  ((Equiv.Perm.sign (σ.subtypePerm (p := fun i => i ∈ s.val) s.property) : ℤ) : R)

def superTrace (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (U V : Operator p E J) : ℂ_[p] :=
  ∑ s : Stable σ, (-1 : ℂ_[p]) ^ s.val.card * koszul σ s ℂ_[p] *
    nuclearTrace (common σ τ hq ha (onRows U V s.val))

omit [DecidableEq J] [Fintype J] [Fintype E] in
theorem cycle_expansion {R : Type} [CommRing R] (f g : Cycles σ → R) :
    (∏ z, (f z - g z)) =
      ∑ s : Finset (Cycles σ), ((-1 : R) ^ (cycleUnion σ s).card *
        koszul σ (stableEquiv σ s) R) * (∏ z, if z ∈ s then g z else f z) := by
  have hd (z) : f z - g z = -g z + f z := by rw [sub_eq_add_neg,add_comm]
  simp_rw [hd]
  rw [Fintype.prod_add]
  refine sum_congr rfl fun s _ => ?_
  have hs : (-1 : R) ^ (cycleUnion σ s).card * koszul σ (stableEquiv σ s) R =
      ∏ _z ∈ s, (-1 : R) := by
    have hh := restriction_weight σ (1 : R) s
    simp only [one_pow] at hh
    unfold koszul
    refine Eq.trans ?_ hh
    congr! 7 <;> first | rfl | exact Subsingleton.elim _ _
  have hp : (∏ z, if z ∈ s then g z else f z) = (∏ z ∈ s, g z) * ∏ z ∈ sᶜ, f z := by
    rw [← prod_mul_prod_compl s]
    congr 1
    · exact prod_congr rfl fun z hz => ite_eq_left hz
    · exact prod_congr rfl fun z hz => ite_eq_right (mem_compl.mp hz)
  rw [hs,hp,← mul_assoc,← prod_mul_distrib]
  simp

section Order

variable {I R : Type} [Fintype I] [LinearOrder I] [CommRing R]

theorem ordered_sign (π : Equiv.Perm I) :
    ((Equiv.Perm.sign π : ℤ) : R) =
      ∏ i, ∏ j, if i < j ∧ π j < π i then (-1 : R) else 1 := by
  let e := monoEquivOfFin I rfl
  let ρ := (e.toEquiv.trans π).trans e.symm.toEquiv
  have he (i) : e (ρ i) = π (e i) := e.apply_symm_apply _
  have h := Equiv.Perm.sign_eq_sign_of_equiv ρ π e.toEquiv he
  rw [← h,Equiv.Perm.sign_eq_prod_prod_Ioi,Units.coe_prod,Int.cast_prod,
    ← Equiv.prod_comp e.toEquiv (fun i => ∏ j, if i < j ∧ π j < π i then (-1 : R) else 1)]
  refine prod_congr rfl fun i _ => ?_
  rw [Units.coe_prod,Int.cast_prod,show Finset.Ioi i = univ.filter (i < ·) by ext; simp,
    prod_filter,← Equiv.prod_comp e.toEquiv
      (fun j => if e.toEquiv i < j ∧ π j < π (e.toEquiv i) then (-1 : R) else 1)]
  refine prod_congr rfl fun j _ => ?_
  change _ = if e i < e j ∧ π (e j) < π (e i) then (-1 : R) else 1
  simp only [← he,e.lt_iff_lt]
  by_cases hij : i < j
  · rcases lt_or_gt_of_ne (ρ.injective.ne hij.ne) with ht | ht
    · simp [hij,ht,not_lt_of_ge ht.le]
    · simp [hij,ht,not_lt_of_ge ht.le]
  · simp [hij]

def twist (R : Type) [CommRing R] (π : Equiv.Perm I) (s : Finset I) : R :=
  ∏ i ∈ s, ∏ j ∈ s, if i < j ∧ π j < π i then (-1 : R) else 1

theorem koszul_twist (π : Equiv.Perm I) (s : Stable π) :
    koszul π s R = twist R π s.val := by
  let ρ : Equiv.Perm ↥s.val := π.subtypePerm (p := fun i => i ∈ s.val) s.property
  have h := ordered_sign (R := R) ρ
  refine Eq.trans ?_ (h.trans ?_)
  · unfold koszul
    congr! 5 <;> first | rfl | exact Subsingleton.elim _ _
  · rw [twist,← prod_attach s.val]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_attach s.val]
    rfl

end Order

variable {U V : Operator p E J}

theorem super_trace (hU : Semilinear U τ q a) (hV : Semilinear V τ q a)
    (nu : ‖U‖ ≤ 1) (nv : ‖V‖ ≤ 1) (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    (1 - q • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
        (1 - q • τ.permMatrix ℂ_[p]).det *
      (∏ z : Cycles σ, (nuclearTrace (U ^ Fintype.card (Rows σ z)) -
        nuclearTrace (V ^ Fintype.card (Rows σ z)))) =
      superTrace σ τ hq.le ha U V := by
  rw [cycle_expansion σ,Finset.mul_sum,superTrace]
  refine Fintype.sum_equiv (stableEquiv σ) _ _ fun s => ?_
  change _ = (-1 : ℂ_[p]) ^ (cycleUnion σ s).card * koszul σ (stableEquiv σ s) ℂ_[p] *
    nuclearTrace (common σ τ hq.le ha (onRows U V (cycleUnion σ s)))
  rw [common_union,mul_left_comm]
  let W (z : Cycles σ) := if z ∈ s then V else U
  have hw (z) : Semilinear (W z) τ q a := by unfold W; split <;> assumption
  have hn (z) : ‖W z‖ ≤ 1 := by unfold W; split <;> assumption
  refine congrArg ((-1 : ℂ_[p]) ^ (cycleUnion σ s).card *
    koszul σ (stableEquiv σ s) ℂ_[p] * ·) ?_
  refine Eq.trans ?_ (joint_trace σ τ W hw hn hq ha)
  congr 1
  refine prod_congr rfl fun z _ => ?_
  unfold W
  split <;> rfl

theorem super_ratio {b : ℕ} [NeZero b]
    (hU : Semilinear U τ ((p^b : ℕ) : ℂ_[p]) a)
    (hV : Semilinear V τ ((p^b : ℕ) : ℂ_[p]) a)
    (nu : ‖U‖ ≤ 1) (nv : ‖V‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    Fruit.Grid.ratio σ τ p b * (∏ z : Cycles σ,
      (nuclearTrace (U ^ Fintype.card (Rows σ z)) -
        nuclearTrace (V ^ Fintype.card (Rows σ z)))) =
      superTrace σ τ (power_contract p b).le ha U V :=
  super_trace σ τ hU hV nu nv (power_contract p b) ha

/- For the zero layer embed the single relation at c and collapse all labels to Unit. -/
def relation (c : E) : Inclusion Unit E := ⟨fun _ => c,fun _ => some (),fun _ => rfl⟩

theorem zero_ratio {b : ℕ} [NeZero b] {D : Operator p Unit J} (c : E)
    (hU : Semilinear U τ ((p^b : ℕ) : ℂ_[p]) a)
    (hD : Semilinear D τ ((p^b : ℕ) : ℂ_[p]) a)
    (nu : ‖U‖ ≤ 1) (nd : ‖D‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    Fruit.Grid.ratio σ τ p b * (∏ z : Cycles σ,
      (nuclearTrace (U ^ Fintype.card (Rows σ z)) -
        nuclearTrace (D ^ Fintype.card (Rows σ z)))) =
      superTrace σ τ (power_contract p b).le ha U ((relation c).pad D) := by
  rw [← super_ratio σ τ hU ((relation c).pad_semilinear hD) nu ((relation c).pad_bound nd) ha]
  congr 1
  refine prod_congr rfl fun z _ => ?_
  rw [(relation c).pad_trace (trace_formula hD (power_contract p b) ha).1
    (Fintype.card_pos_iff.mpr (cycle_nonempty σ z))]

end Fruit.Silent.Tate
end
end
