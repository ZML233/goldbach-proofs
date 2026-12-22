import Mathlib
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.RieszMultiplicity
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Cancellation
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Witt
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Theta
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Affine
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Lattice
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Signs

/- NuclearFitting -/
section
open Module Dwork
open scoped Classical
noncomputable section
namespace Fruit.Nuclear

variable {K X Y : Type} [NontriviallyNormedField K]
variable [NormedAddCommGroup X] [NormedSpace K X]
variable [NormedAddCommGroup Y] [NormedSpace K Y]

def FixedKernel (S : X →L[K] X) (n : ℕ) : Prop :=
  ∀ x, (S^(n+1)) x = 0 → (S^n) x = 0

def Root (T : X →L[K] X) (z : K) (x : X) : Prop :=
  ∃ n : ℕ, ((1-z • T)^n) x = 0

lemma power_zero {S : X →L[K] X} {n m : ℕ} {x : X}
    (hn : (S^n) x = 0) (hm : n ≤ m) : (S^m) x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm,pow_add,mul_apply_eq_comp,hn,map_zero]

lemma FixedKernel.lower {S : X →L[K] X} {n : ℕ} (h : FixedKernel S n)
    {m : ℕ} {x : X} (hx : (S^m) x = 0) : (S^n) x = 0 := by
  induction m generalizing x with
  | zero => exact power_zero hx (Nat.zero_le _)
  | succ m ih =>
    rw [pow_succ,mul_apply_eq_comp] at hx
    apply h
    rw [pow_succ,mul_apply_eq_comp]
    exact ih hx

lemma small_sub [CompleteSpace X] {A : X →L[K] X} (ha : ‖A‖ < 1) :
    Function.Bijective (1-A : X →L[K] X) := by
  rcases subsingleton_or_nontrivial X with hs | hn
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun x => ⟨x,Subsingleton.elim _ _⟩⟩
  have h := spectrum.mem_resolventSet_of_norm_lt
    (show ‖A‖ < ‖(1 : K)‖ by rwa [norm_one])
  rw [spectrum.mem_resolventSet_iff, map_one,
    ContinuousLinearMap.isUnit_iff_bijective] at h
  exact h

/- Solve the equation on the finite space containing the error. -/
lemma finite_perturbation (V : Submodule K X) [FiniteDimensional K V]
    (F : X →ₗ[K] X) (hi : Function.Injective F) (he : ∀ x, x - F x ∈ V) :
    Function.Surjective F := by
  have hv : ∀ x ∈ V, F x ∈ V := by
    intro x hx
    simpa using V.sub_mem hx (he x)
  have hh : Function.Injective (F.restrict hv) :=
    fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  intro x
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hh ⟨x-F x,he x⟩
  have hev : F v = x - F x := congrArg Subtype.val hv
  exact ⟨x + v,by rw [map_add,hev]; abel⟩

/- Factor out an invertible tail before using finite dimensionality. -/
lemma perturbation_bijective (V : Submodule K X) [FiniteDimensional K V]
    (S L : X →ₗ[K] X) (hl : Function.Bijective L) (hi : Function.Injective S)
    (he : ∀ x, L x - S x ∈ V) : Function.Bijective S := by
  let e := LinearEquiv.ofBijective L hl
  have hh := finite_perturbation V (S.comp e.symm.toLinearMap)
    (hi.comp e.symm.injective) (fun x => by
      have h := he (e.symm x)
      change e (e.symm x) - S (e.symm x) ∈ V at h
      rw [e.apply_symm_apply] at h
      exact h)
  refine ⟨hi,fun x => ?_⟩
  obtain ⟨y,hy⟩ := hh x
  exact ⟨e.symm y,hy⟩

variable {T : X →L[K] X} {V : Y →L[K] Y} {f : X →ₗ[K] Y} {z : K}

def roots (T : X →L[K] X) (z : K) : Submodule K X := by
  refine ⟨⟨⟨{x | Root T z x},?_⟩,?_⟩,?_⟩
  · rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨m+n,by rw [map_add,power_zero hm (Nat.le_add_right m n),
      power_zero hn (Nat.le_add_left n m),zero_add]⟩
  · exact ⟨0,map_zero _⟩
  · rintro c x ⟨n,hn⟩
    exact ⟨n,by rw [map_smul,hn,smul_zero]⟩

lemma FixedKernel.roots_eq {n : ℕ} (h : FixedKernel (1-z • T) n) :
    roots T z = ((1-z • T)^n).ker :=
  le_antisymm (fun _ ⟨_,hx⟩ => h.lower hx) (fun _ hx => ⟨n,hx⟩)

/- The map P may be taken continuous.  Its error factors through
   arbitrarily high powers of the shift. -/
def Resolved (T : X →L[K] X) (z : K) : Prop :=
  FiniteDimensional K (roots T z) ∧
  ∃ n, FixedKernel (1-z • T) n ∧ ∀ k : ℕ, ∃ P : X →L[K] X,
    ∀ x, Root T z (P x) ∧ ∃ w, x - P x = ((1-z • T)^k) w

section Nuclear
variable {p : ℕ} [Fact p.Prime] {I : Type} {w : I → PosReal}
variable {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}

lemma finite_rows (w : I → PosReal) (s : Finset I) :
    FiniteDimensional ℂ_[p] (truncProj (p := p) (w := w) s).range := by
  let V := (truncProj (p := p) (w := w) s).range
  let f : V →ₗ[ℂ_[p]] (s → ℂ_[p]) :=
    LinearMap.pi (fun i => (WeightedC0.coordCLM i.val).toLinearMap.comp V.subtype)
  refine FiniteDimensional.of_injective f ?_
  intro x y h
  apply Subtype.ext
  apply WeightedC0.ext
  intro i
  by_cases hi : i ∈ s
  · exact congrFun h ⟨i,hi⟩
  have hz (v : V) : v.val i = 0 := by
    obtain ⟨a,ha⟩ := v.property
    change truncProj s a = v.val at ha
    rw [← ha,truncProj_apply,ite_eq_right hi]
  rw [hz,hz]

theorem nuclear_bijective (hu : IsNuclear u) (hi : Function.Injective (1-u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)) :
    Function.Bijective (1-u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) := by
  obtain ⟨s,hs⟩ := hu.exists_finset_rowSup_le (show (0:ℝ) < 1/2 by norm_num)
  let A := (truncProj s).comp u
  have hsmall : ‖u - A‖ < 1 :=
    (norm_sub_truncProj_comp_le s u (by norm_num : (0:ℝ) ≤ 1/2) hs).trans_lt (by norm_num)
  letI := finite_rows (p := p) w s
  refine perturbation_bijective (truncProj (p := p) (w := w) s).range
    (1-u).toLinearMap (1-(u-A)).toLinearMap (small_sub hsmall) hi ?_
  intro x
  change x - (u x - A x) - (x - u x) ∈ _
  rw [show x - (u x - A x) - (x - u x) = A x by abel]
  exact ⟨u x,rfl⟩

lemma nuclear_power_error (hu : IsNuclear u) (k : ℕ) : IsNuclear (1 - (1-u)^k) := by
  induction k with
  | zero =>
    rw [pow_zero,sub_self]
    exact IsNuclear.zero
  | succ k ih =>
    have he : 1 - (1-u)^(k+1) = 1 - (1-u)^k + u * (1-u)^k := by
      rw [pow_succ',sub_mul,one_mul]
      abel
    rw [he]
    exact ih.add (hu.comp_right ((1-u)^k))

set_option maxHeartbeats 1200000 in
theorem resolved_of_fixed (hu : IsNuclear u) {z : ℂ_[p]} {m : ℕ}
    (hf : FiniteDimensional ℂ_[p] (genEigenspace u z m))
    (hm : FixedKernel (1-z • u) m) : Resolved u z := by
  let S := 1-z • u
  let E := genEigenspace u z m
  have hE : roots u z = E := hm.roots_eq
  refine ⟨by rw [hE]; exact hf, m,hm,fun k => ?_⟩
  obtain ⟨P,_,_,hp,_,_,_,hr,hid⟩ := exists_nuclear_proj E
  let n := m+k
  let A := S^n + P
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change (S^n) x + P x = 0 at hx
    have hxn : (S^n) x = -P x := eq_neg_of_add_eq_zero_left hx
    have hxE : x ∈ E := by
      have hmem : (S^n) x ∈ E := hxn.symm ▸ E.neg_mem (hr x)
      change (S^m) ((S^n) x) = 0 at hmem
      rw [← mul_apply_eq_comp,← pow_add] at hmem
      exact hm.lower hmem
    have hzero : (S^n) x = 0 :=
      power_zero (show (S^m) x = 0 from hxE) (Nat.le_add_right _ _)
    rwa [hzero,zero_add,hid x hxE] at hx
  have hb : Function.Bijective A := by
    have hnu : IsNuclear (1 - A) := by
      unfold A
      rw [← sub_sub]
      exact (nuclear_power_error (hu.smul z) n).sub hp
    have he : 1 - (1 - A) = A := sub_sub_cancel _ _
    rw [← he] at hi ⊢
    exact nuclear_bijective hnu hi
  obtain ⟨e,he⟩ := ContinuousLinearMap.isUnit_iff_bijective.mpr hb
  let U := (↑e⁻¹ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
  have hu' : A * U = 1 := by rw [← he]; exact e.mul_inv
  refine ⟨P.comp U,fun x => ⟨⟨m,hr (U x)⟩, (S^m) (U x),?_⟩⟩
  have ha : (S^n) (U x) + P (U x) = x := by
    change (A * U) x = x
    rw [hu',one_apply_eq_self]
  change x - P (U x) = (S^k) ((S^m) (U x))
  have hpow : (S^k) ((S^m) (U x)) = (S^n) (U x) := by
    rw [← mul_apply_eq_comp,← pow_add,Nat.add_comm k m]
  rw [hpow]
  exact sub_eq_of_eq_add ha.symm

theorem resolved_nuclear (hu : IsNuclear u) {z : ℂ_[p]} (hz : z ≠ 0) :
    Resolved u z := by
  obtain ⟨m,h,hh,_,hne,hdet⟩ := exists_vanishingOrder hu.isPadicEntire_fredholmCoeff
    (fredholmCoeff_zero u) hz
  have hmk : PowerSeries.mk (fredholmCoeff u) = fredholmDet u := by
    ext n
    rw [PowerSeries.coeff_mk,coeff_fredholmDet]
  rw [hmk] at hdet
  obtain ⟨hf,_,hstab⟩ := finrank_genEigenspace_eq_vanishingOrder hu hz hh hne hdet
  apply resolved_of_fixed hu hf
  intro x hx
  change x ∈ genEigenspace u z m
  rw [← hstab (m+1) (Nat.le_succ _)]
  exact hx

theorem roots_multiplicity [DecidableEq I] (hu : IsNuclear u) {z : ℂ_[p]}
    (hz : z ≠ 0) {m : ℕ} {h : ℕ → ℂ_[p]} (hh : IsPadicEntire p h)
    (hne : evalEntire h z ≠ 0)
    (he : fredholmDet u = oneSubInvX z ^ m * PowerSeries.mk h) :
    finrank ℂ_[p] (roots u z) = m := by
  obtain ⟨_,hf,hstab⟩ := finrank_genEigenspace_eq_vanishingOrder hu hz hh hne he
  have hm : FixedKernel (1-z • u) m := by
    intro x hx
    change x ∈ genEigenspace u z m
    rw [← hstab (m+1) (Nat.le_succ _)]
    exact hx
  rw [hm.roots_eq]
  exact hf

end Nuclear

end Fruit.Nuclear
end
end

/- SpectralModel -/
section
open Finset Filter Dwork TgfqtShortProof
open scoped Classical
noncomputable section
namespace Fruit.Spectrum

variable {p : ℕ} [Fact p.Prime] {R B : ℝ}
variable {I J : Type} {w : I → PosReal} {v : J → PosReal}

abbrev Operator (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) :=
  WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w

def mult (U : Operator p w) (z : ℂ_[p]) := Module.finrank ℂ_[p] (Nuclear.roots U z)

def Charge (R B : ℝ) (U : Operator p w) (V : Operator p v) :=
  ∀ s : Finset ℂ_[p], (∀ z ∈ s, z ≠ 0 ∧ 1 < ‖z⁻¹‖*R) →
    (∏ z ∈ s, (‖z⁻¹‖*R) ^ (mult U z - mult V z)) ≤ B

def Model (p : ℕ) [Fact p.Prime] (R B : ℝ) (T : ℕ → ℤ) : Prop :=
  ∃ (I J : Type) (w : I → PosReal) (v : J → PosReal)
    (U : Operator p w) (V : Operator p v), IsNuclear U ∧ IsNuclear V ∧
    (∀ k, 1 ≤ k → (T k:ℂ_[p]) = nuclearTrace (U^k) - nuclearTrace (V^k)) ∧
    Charge R B U V ∧ Charge R B V U

variable {U : Operator p w} {V : Operator p v} {T : ℕ → ℤ}

lemma fredholm_log [DecidableEq I] (h : IsNuclear U) :
    IsZeta (fun n => -nuclearTrace (U^n)) (fredholmDet U) := by
  refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff,coeff_fredholmDet,fredholmCoeff_zero],?_⟩
  rw [X_mul_derivative_fredholmDet h]
  congr 1
  ext k
  rw [map_neg,PowerSeries.coeff_mk,logs_coeff]
  split <;> simp

lemma charge_area [DecidableEq I] [DecidableEq J] (hu : IsNuclear U) (hv : IsNuclear V)
    (h : Charge R B U V) (s : Finset ℂ_[p]) (hs : 0 ∉ s) (a b : ℂ_[p] → ℕ)
    (ha : ∀ z ∈ s, AtOrder (fredholmDet U) z⁻¹ (a z))
    (hb : ∀ z ∈ s, AtOrder (fredholmDet V) z⁻¹ (b z)) :
    area R s (fun z => a z-b z) ≤ B := by
  let t := s.filter fun z => 1 < ‖z‖ * R
  have hz (z : ℂ_[p]) (h : z ∈ s) : z ≠ 0 := by rintro rfl; exact hs h
  have ht : ∀ z ∈ t.image Inv.inv, z ≠ 0 ∧ 1 < ‖z⁻¹‖*R := by
    intro z h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hh,he⟩ := mem_filter.mp hx
    exact ⟨inv_ne_zero (hz x hh),by rwa [inv_inv]⟩
  refine le_trans (le_of_eq ?_) (h _ ht)
  rw [prod_image inv_injective.injOn]
  unfold area
  rw [← prod_filter_of_ne (p:=fun z => 1 < ‖z‖*R)]
  · refine prod_congr rfl fun z hz' => ?_
    obtain ⟨hm,he⟩ := mem_filter.mp hz'
    have hne := inv_ne_zero (hz z hm)
    obtain ⟨_,hf,hf',he'⟩ := ha z hm
    obtain ⟨_,hg,hg',hg''⟩ := hb z hm
    rw [max_eq_right he.le,inv_inv,mult,mult,Nuclear.roots_multiplicity hu hne hf hf' he',
      Nuclear.roots_multiplicity hv hne hg hg' hg'']
  intro z _ h'
  by_contra hn
  exact h' (by rw [max_eq_left (le_of_not_gt hn),one_pow])

theorem model_cap {S : ℝ} {u : ℕ} (hS : 0 ≤ S) (hr : 0 < R)
    (hgr : Decimation.Growth S u T) (hi : IntegralTrace T)
    (h : Model p R B T) :
    capped (fun i => (T i:ℂ_[p])) R B := by
  obtain ⟨I,J,w,v,U,V,hu,hv,ht,h₁,h₂⟩ := h
  have hg : Decimation.Growth (S+5) u T := by
    obtain ⟨C,hC,hc⟩ := hgr
    refine ⟨C,hC,fun n hn => (hc n hn).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact pow_le_pow_left₀ (pow_nonneg hS _) (pow_le_pow_left₀ hS (by linarith) _) _
  refine spectral_cap (by linarith : 4 < S+5) hr hg hi ?_ ?_ (fredholm_log hu) (fredholm_log hv) ht ?_
  · simpa only [coeff_fredholmDet] using hu.isPadicEntire_fredholmCoeff
  · simpa only [coeff_fredholmDet] using hv.isPadicEntire_fredholmCoeff
  · intro s hs m n hm hn
    exact ⟨charge_area hu hv h₁ s hs m n hm hn,charge_area hv hu h₂ s hs n m hn hm⟩

end Fruit.Spectrum
end
end

/- Models -/
section
open Dwork Equiv Polynomial TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Marked
open Spectrum

def radius (p b r m : ℕ) := Real.sqrt ((p^b:ℕ):ℝ)^(r-m+3)

def family : Prop :=
  ∀ (p b : ℕ) [Fact p.Prime] [NeZero b], 5 ≤ p →
    ∀ (r m d : ℕ), 2 ≤ m → 8 < r-m → 0 < d → d+1 < m →
    ∀ (τ : Perm (Fin m)) (α β : Fin m → Bar p), Based τ α β b →
    ∀ T : ℕ → ℤ, tracks b r d α β T →
      Model p (radius p b r m) ((radius p b r m)^expense r m d) T

theorem localCap_of_models (h : family) : localCap := by
  intro K _ _ p b _ e hb hp r m d hm hs hd hd' g hg hsq a ha
  let _ : NeZero b := ⟨by omega⟩
  obtain ⟨τ,α,β,hb',ht⟩ := represent e (r:=r) (d:=d) (by omega) hg hsq ha
  have hf := h p b hp r m d hm hs hd hd' τ α β hb' _ ht
  have hc : Fintype.card K = p^b := by
    simpa only [mul_one] using (Fintype.card_congr e.toEquiv).trans (card_fqSubfield p b 1 hb le_rfl)
  have ho : Odd (Fintype.card K) := by
    rw [hc]
    exact ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
  have he : radius p b r m = Real.sqrt (q K)^(r-m+3) := by rw [radius,q,hc]
  rw [he] at hf
  have hq : 0 < q K := Nat.cast_pos.mpr Fintype.card_pos
  exact model_cap (Real.sqrt_nonneg _) (by positivity)
    (Weak.growth ho e hb hm (by omega) (by omega) hg hsq ha)
    (Orbit.integral e hb le_rfl (mem_monics.mp hg).1 a r d |>.congr
      (fun i _ => by rw [one_mul])) hf

theorem three_of_models (h : family) :
    LargeResidualBox ∧ SpecialResidualBox ∧ PerturbedSawinSum :=
  three_of_localCap (localCap_of_models h)

end Fruit.Marked
end
end

/- DirectSum -/
section
open Finset Equiv Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Grid
open Descent Table Fibre

variable {p b a r d : ℕ} [Fact p.Prime] [NeZero b]
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J] [DecidableEq A] [DecidableEq J]
variable (σ : Perm A) (τ : Perm J)

def ratio (p b : ℕ) [Fact p.Prime] :=
  (1 - ((p^b:ℕ) : ℂ_[p]) • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
    (1 - ((p^b:ℕ) : ℂ_[p]) • τ.permMatrix ℂ_[p]).det

def diagTerm (c : A → B → Option J → Bar p) (β : J → Bar p) (k : Terms b A B J) :=
  coeff c k * columnTrace σ τ (p^b) (fun j => teichLift p (β j)) (colW p k) *
    (∏ l, rowTrace σ p b (fun i => affW p k i l))

def independent (b : ℕ) [NeZero b] (c : A → B → Option J → Bar p) (β : J → Bar p) :=
  (∑' k : Terms b A B J, diagTerm σ τ c β k) / (scale A B (p^b):ℂ_[p])

def circle (b : ℕ) [NeZero b] (c : A → B → Option J → Bar p) (β : J → Bar p) :=
  ratio σ τ p b * independent σ τ b c β

def ySign (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] (σ : Perm A)
    (R : Type) [CommRing R] :=
  ((-1:R) ^ Fintype.card A * ((Perm.sign σ:ℤ):R)) ^ Fintype.card B

variable [Nonempty A] {β : J → Bar p}

theorem diag_eq (ht : invariant τ (p^b) β) (hβ : ∀ j, β j ≠ 0)
    (c : A → B → Option J → Bar p) (k : Terms b A B J) :
    (Fintype.card (Pts σ τ b β) : ℂ_[p]) * diagTerm σ τ c β k =
      ySign A B σ ℂ_[p] *
        (coeff c k * torusSum σ τ b β (colW p k) * affineSum (p:=p) σ b (affW p k)) := by
  have he : (Fintype.card (Pts σ τ b β) : ℂ_[p]) *
      columnTrace σ τ (p^b) (fun j => teichLift p (β j)) (colW p k) =
        torusSum σ τ b β (colW p k) := column_sum σ τ ht hβ _
  rw [diagTerm,all_rows σ (affW p k),← he,ySign,affineSum]
  ring

lemma pts_ne (ht : invariant τ (p^b) β) (hβ : ∀ j, β j ≠ 0) :
    (Fintype.card (Pts σ τ b β) : ℂ_[p]) ≠ 0 := by
  have _ := points_ex σ τ (Classical.arbitrary A) (NeZero.pos b) ht hβ
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

lemma scale_ne (p b : ℕ) [Fact p.Prime] (A B : Type) [Fintype A] [Fintype B] :
    (scale A B (p^b):ℂ_[p]) ≠ 0 := by
  have hp := (Fact.out : p.Prime).pos
  exact Nat.cast_ne_zero.mpr (by unfold scale; positivity)

variable {τ : Perm (Fin (a+1))} {α β : Fin (a+1) → Bar p}

set_option maxHeartbeats 1200000 in
theorem diagonal_hasSum (hp : 5 ≤ p) (hi : Function.Injective α)
    (hα : invariant τ (p^b) α) (ht : invariant τ (p^b) β) (hβ : ∀ j, β j ≠ 0) :
    HasSum (diagTerm (b:=b) σ τ (fun _ => Marked.matrix α) β)
     ((Fintype.card (Pts σ τ b β):ℂ_[p])⁻¹ *
        (ySign A (Fin a) σ ℂ_[p] *
          ((words σ b α β).card * (scale A (Fin a) (p^b):ℂ_[p])))) := by
  refine (((expansion σ hp hi hα β).mul_left _).mul_left _).congr_fun fun k => ?_
  rw [← diag_eq σ τ ht hβ,inv_mul_cancel_left₀ (pts_ne σ τ ht hβ)]

set_option maxHeartbeats 1400000 in
theorem circle_words (hp : 5 ≤ p) (hi : Function.Injective α)
    (hα : invariant τ (p^b) α) (ht : invariant τ (p^b) β) (hβ : ∀ j, β j ≠ 0) :
    circle σ τ b (fun _ => Marked.matrix α) β =
      Silent.orientation σ τ ℂ_[p] * ySign A (Fin a) σ ℂ_[p] * (words σ b α β).card := by
  have hq := scale_ne p b A (Fin a)
  have hc := pts_ne σ τ ht hβ
  have hd : ratio σ τ p b =
      Silent.orientation σ τ ℂ_[p] * Fintype.card (Pts σ τ b β) :=
    Silent.det_ratio σ τ ht hβ
  rw [circle,independent,hd,(diagonal_hasSum σ hp hi hα ht hβ).tsum_eq]
  field_simp

end Fruit.Grid

namespace Fruit.Marked
open Descent Table Fibre Grid

variable {p b a r d k j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (a+1))} {α β : Fin (a+1) → Bar p}

def parity (a r d : ℕ) := (r-1)*(a+1) + r*a + (r-d)

def twist (τ : Perm (Fin (a+1))) (r : ℕ) (R : Type) [CommRing R] :=
  ((Perm.sign τ : ℤ) : R) ^ (r-1)

lemma sign_square {R : Type} [CommRing R] (u : ℤˣ) : ((u:ℤ):R) * (u:ℤ) = 1 := by
  rcases Int.units_eq_one_or u with h|h <;> simp [h]

lemma self_pow {R : Type} [CommRing R] {z : R} (hz : z*z = 1) (k : ℕ) :
    z^k * z^k = 1 := by rw [← mul_pow,hz,one_pow]

lemma orient_simplify {R : Type} [CommRing R] {A : Type} [Fintype A] [DecidableEq A]
    (σ : Perm A) (τ : Perm (Fin (a+1))) :
    Silent.orientation σ τ R * ySign A (Fin a) σ R =
    (-1:R)^((Fintype.card A-1)*(a+1)+Fintype.card A*a) *
      ((Perm.sign σ:ℤ):R) * twist τ (Fintype.card A) R := by
  simp only [Silent.orientation,ySign,twist,Fintype.card_fin,mul_pow,
    pow_add (-1:R) ((Fintype.card A-1)*(a+1)) (Fintype.card A*a),
    pow_mul (-1:R),pow_succ ((Perm.sign σ:ℤ):R)]
  have he := self_pow (sign_square (R:=R) (Perm.sign σ)) a
  linear_combination ((-1:R)^(Fintype.card A-1))^(a+1) *
    ((-1:R)^Fintype.card A)^a * ((Perm.sign σ:ℤ):R) * ((Perm.sign τ:ℤ):R)^(Fintype.card A-1) * he

lemma orient_rows {R : Type} [CommRing R] (hd : d ≤ r) (σ : Perm (Fin d))
    (ρ : Perm (Fin (r-d))) (τ : Perm (Fin (a+1))) :
    ((-1:R)^parity a r d * twist τ r R) *
        (((Perm.sign σ:ℤ):R) *
          (Silent.orientation (Equiv.sumCongr σ ρ) τ R *
            ySign _ (Fin a) (Equiv.sumCongr σ ρ) R)) =
      (-1:R)^(r-d) * ((Perm.sign ρ:ℤ):R) := by
  rw [orient_simplify,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    Nat.add_sub_of_le hd,Perm.sign_sumCongr,Units.val_mul,Int.cast_mul,parity,pow_add]
  have he : twist τ r R * twist τ r R = 1 := self_pow (sign_square _) _
  have hf := self_pow (show (-1:R) * (-1) = 1 by simp) ((r-1)*(a+1)+r*a)
  calc
    _ = ((-1:R)^((r-1)*(a+1)+r*a) * (-1:R)^((r-1)*(a+1)+r*a)) *
        (twist τ r R * twist τ r R) * (((Perm.sign σ:ℤ):R) * (Perm.sign σ:ℤ)) *
        ((-1:R)^(r-d) * ((Perm.sign ρ:ℤ):R)) := by ring
    _ = _ := by rw [hf,he,sign_square,one_mul,one_mul,one_mul]

def projected (b r d : ℕ) [NeZero b] (τ : Perm (Fin (a+1))) (α β : Fin (a+1) → Bar p) :=
  (∑ σ : Perm (Fin d), ∑ ρ : Perm (Fin (r-d)), ((Perm.sign σ:ℤ):ℂ_[p]) *
    circle (Equiv.sumCongr σ ρ) τ b (fun _ => matrix α) β) / (multiple r d : ℂ_[p])

theorem multiple_ne (p r d : ℕ) [Fact p.Prime] : (multiple r d : ℂ_[p]) ≠ 0 := by
  have h₁ := Nat.factorial_pos d
  have h₂ := Nat.factorial_pos (r-d)
  rw [multiple,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr h₁.ne') (Nat.cast_ne_zero.mpr h₂.ne')

set_option maxHeartbeats 1500000 in
theorem projected_words (hp : 5 ≤ p) (hd : d ≤ r) (hd₀ : 0 < d)
    (hb : Based τ α β b) :
    ((-1:ℂ_[p])^parity a r d * twist τ r ℂ_[p]) *
      projected b r d τ α β = (wordSum r d b α β:ℂ_[p]) / (multiple r d:ℂ_[p]) := by
  let _ : NeZero d := ⟨hd₀.ne'⟩
  obtain ⟨hi,ha,ht,hβ⟩ := hb
  rw [projected,← mul_div_assoc]
  congr 1
  simp only [wordSum,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,mul_sum]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun ρ _ => ?_
  rw [circle_words _ hp hi ha ht hβ,← mul_assoc ((Perm.sign σ:ℤ):ℂ_[p]),← mul_assoc,
    orient_rows hd]

theorem twist_pow {R : Type} [CommRing R] (τ : Perm (Fin (a+1))) (r j : ℕ) :
    twist (τ^j) r R = (twist τ r R)^j := by
  rw [twist,twist,map_pow,Units.val_pow_eq_pow_val,Int.cast_pow,← pow_mul,← pow_mul,
    Nat.mul_comm j]

theorem tracks_projected {T : ℕ → ℤ} (hp : 5 ≤ p) (hd : d ≤ r) (hd₀ : 0 < d)
    (hb : Based τ α β b) (ht : tracks b r d α β T) (j : ℕ) [NeZero j] :
    (T j : ℂ_[p]) = ((-1:ℂ_[p])^parity a r d * twist τ r ℂ_[p] ^ j) *
      projected (b*j) r d (τ^j) α β := by
  have h : Based (τ^j) α β (b*j) :=
    ⟨hb.1,orbit_power hb.2.1 _,orbit_power hb.2.2.1 _,hb.2.2.2⟩
  rw [← twist_pow,projected_words hp hd hd₀ h,← ht j,Int.cast_mul,mul_div_cancel_left₀ _
    (multiple_ne p r d)]

open Spectrum

def operatorFamily : Prop :=
  ∀ (p b : ℕ) [Fact p.Prime] [NeZero b], 5 ≤ p →
    ∀ (r a d : ℕ), 1 ≤ a → 8 < r-(a+1) → 0 < d → d < a →
    ∀ (τ : Perm (Fin (a+1))) (α β : Fin (a+1) → Bar p), Based τ α β b →
    let R := radius p b r (a+1)
    let C := R ^ expense r (a+1) d
    ∃ (I J : Type) (w : I → PosReal) (v : J → PosReal)
      (U : Operator p w) (V : Operator p v), IsNuclear U ∧ IsNuclear V ∧
        (∀ j : ℕ, ∀ [NeZero j],
          ((-1:ℂ_[p])^parity a r d * twist τ r ℂ_[p] ^ j) *
            projected (b*j) r d (τ^j) α β = nuclearTrace (U^j) - nuclearTrace (V^j)) ∧
        Charge R C U V ∧ Charge R C V U

theorem family_of_operators (h : operatorFamily) : family := by
  intro p b _ _ hp r m d hm hmr hd hdm τ α β hb T ht
  cases m with
  | zero => omega
  | succ a =>
    obtain ⟨I,J,w,v,U,V,hu,hv,he,h₁,h₂⟩ :=
      h p b hp r a d (by omega) hmr hd (by omega) τ α β hb
    refine ⟨I,J,w,v,U,V,hu,hv,?_,h₁,h₂⟩
    intro j hj
    let _ : NeZero j := ⟨by omega⟩
    exact (tracks_projected hp (by omega) hd hb ht j).trans (he j)

theorem three_of_operators (h : operatorFamily) :
    LargeResidualBox ∧ SpecialResidualBox ∧ PerturbedSawinSum :=
  three_of_models (family_of_operators h)

end Fruit.Marked
end
end

/- WordGrid -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace Fruit.Word

abbrev State (A B J : Type) := A → Raw.Index B J
abbrev Ink (A B J : Type) := A → Raw.Digit B J

variable {A B J : Type} {p b : ℕ}

def turn (σ : Perm A) (τ : Perm J) : Perm (State A B J) where
  toFun x i := ((x (σ i)).1, fun j => (x (σ i)).2 (τ j))
  invFun x i := ((x (σ.symm i)).1, fun j => (x (σ.symm i)).2 (τ.symm j))
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def gridEquiv (b : ℕ) : (Fin b → Ink A B J) ≃ Grid.Terms b A B J where
  toFun k q := k q.1 q.2.2.1 (q.2.1, q.2.2.2)
  invFun k t i q := k (t, q.1, i, q.2)
  left_inv _ := rfl
  right_inv _ := rfl

def digit (p : ℕ) (a : J → Fin (p ^ b)) (t : ℕ) (j : J) :=
  (a j).val / p ^ t % p

lemma digit_sum (a : J → Fin (p ^ b)) : carrySum p b (digit p a) = Grid.digits a := by
  funext j
  have he (m : ℕ) : carrySum p m (digit p a) j = (a j).val % p ^ m := by
    induction m with
    | zero => simp [carrySum, Nat.mod_one]
    | succ m ih =>
      rw [carrySum_succ, pow_succ, Nat.mod_mul]
      exact congrArg (· + p ^ m * digit p a m j) ih
  exact (he b).trans (Nat.mod_eq_of_lt (a j).isLt)

lemma RawSteps.read_digit {wT T : ℕ → A → J → ℕ} {wY U : ℕ → A → B → ℕ}
    {d : ℕ → J → ℕ} (hp : 0 < p) (S : RawSteps p b wT wY T U d)
    {a : J → Fin (p ^ b)} (he : carrySum p b d = Grid.digits a) (t : ℕ) (ht : t < b) :
    d t = digit p a t := by
  funext j
  have h (n : ℕ) (hn : n ≤ b) (hl : t + 1 ≤ n) :
      carrySum p n d j % p ^ (t+1) = carrySum p (t+1) d j := by
    induction n, hl using Nat.le_induction with
    | base =>
      have P : RawSteps p (t+1) wT wY T U d := fun k hk => S k (hk.trans_le hn)
      exact Nat.mod_eq_of_lt (P.compose.digit j)
    | succ n hl ih =>
      have hd : p ^ (t+1) ∣ p ^ n * d n j := dvd_mul_of_dvd_left (pow_dvd_pow p hl) _
      rw [carrySum_succ, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]
      exact ih (Nat.le_of_succ_le hn)
  have P : RawSteps p t wT wY T U d := fun k hk => S k (hk.trans ht)
  have hh := h b le_rfl ht
  rw [he, Grid.digits, pow_succ, carrySum_succ] at hh
  rw [digit, ← Nat.mod_mul_right_div_self, hh]
  rw [Nat.add_mul_div_left _ _ (pow_pos hp t), Nat.div_eq_of_lt (P.compose.digit j), zero_add]

def part (k : Fin b → Ink A B J) (t : ℕ) : Ink A B J :=
  if h : t < b then k ⟨t, h⟩ else 0

lemma part_get (k : Fin b → Ink A B J) (t : Fin b) : part k t.val = k t := by
  simp [part, t.isLt]

variable [Fintype J] [Fintype B]

def cols (k : Fin b → Ink A B J) (t : ℕ) (i : A) (j : J) :=
  ∑ l, part k t i (l, some j)

def affs (k : Fin b → Ink A B J) (t : ℕ) (i : A) (l : B) :=
  ∑ j, part k t i (l, j)

lemma part_bound (k : Fin b → Ink A B J) (t : ℕ) : RowBound (cols k t) (affs k t) := by
  intro i
  unfold cols affs
  rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  rw [Fintype.sum_option]
  exact Nat.le_add_left _ _

omit [Fintype J] in
lemma cols_eq (k : Fin b → Ink A B J) :
    expansion p b (cols k) = Grid.colW p (gridEquiv b k) := by
  funext i j
  rw [expansion, ← Fin.sum_univ_eq_sum_range, Grid.colW]
  refine sum_congr rfl fun t _ => ?_
  rw [cols, part_get, mul_sum]
  rfl

omit [Fintype B] in
lemma affs_eq (k : Fin b → Ink A B J) :
    expansion p b (affs k) = Grid.affW p (gridEquiv b k) := by
  funext i l
  rw [expansion, ← Fin.sum_univ_eq_sum_range, Grid.affW]
  refine sum_congr rfl fun t _ => ?_
  rw [affs, part_get, mul_sum]
  rfl

def move (p : ℕ) (I : Finset J) (M : A → Finset B) (a : J → Fin (p ^ b))
    (t : ℕ) (k : Ink A B J) (y x : State A B J) : Prop :=
  ∀ i, Raw.valid I.card (M i) (y i) ∧ Raw.valid I.card (M i) (x i) ∧
    Raw.advances p (digit p a t) (x i) (y i) (k i)

variable {σ : Perm A} {τ : Perm J} {I : Finset J} {M : A → Finset B}
variable {a : J → Fin (p ^ b)} {x y : State A B J} {k : Fin b → Ink A B J}

lemma move_forward (hp : 0 < p) : Forward (move p I M a) := by
  intro t d y z x hy hz
  funext i
  refine Prod.ext (funext fun l => ?_) (funext fun j => ?_)
  · exact Nat.mul_left_cancel hp (((hy i).2.2.1 l).symm.trans ((hz i).2.2.1 l))
  · exact Nat.mul_left_cancel hp (Nat.add_right_cancel
      (((hy i).2.2.2 j).symm.trans ((hz i).2.2.2 j)))

def solution (σ : Perm A) (τ : Perm J) (p : ℕ) (M : A → Finset B)
    (a : J → Fin (p ^ b)) (k : Grid.Terms b A B J) (x : State A B J) : Prop :=
  (∀ i j, Grid.colW p k i j + (x i).2 j = p ^ b * (x (σ i)).2 (τ j) + (a j).val) ∧
  (∀ i l, Grid.affW p k i l + (x i).1 l = p ^ b * (x (σ i)).1 l) ∧
  ∀ i l, l ∉ M i → 0 < (x i).1 l

lemma Walk.solution (hp : 0 < p) (hb : 0 < b)
    (H : Walk (move p I M a) k (turn σ τ x) x) :
    solution σ τ p M a (gridEquiv b k) x := by
  obtain ⟨L, h0, hb', hL⟩ := H
  have G : RawLoop p b σ τ (cols k) (affs k) (fun t i => (L t i).2) (fun t i => (L t i).1)
      (digit p a) := by
    refine ⟨?_, by rw [hb', h0]; rfl, by rw [hb', h0]; rfl⟩
    intro t ht
    have ha (i : A) := (hL ⟨t, ht⟩ i).2.2
    refine ⟨fun j => Nat.mod_lt _ hp, ?_, ?_⟩
    · intro i j
      rw [cols, part, dite_eq_left ht]
      exact (ha i).2 j
    · intro i l
      rw [affs, part, dite_eq_left ht]
      exact (ha i).1 l
  have H := G.branch
  simp only [cols_eq, affs_eq, digit_sum, h0] at H
  refine ⟨H.torus, H.affine, fun i => ?_⟩
  rw [← h0]
  exact (hL ⟨0, hb⟩ i).2.1.1

variable [Fintype A]

lemma solution.unique {u : Grid.Terms b A B J} (hQ : 1 < p ^ b)
    (H : solution σ τ p M a u x) (G : solution σ τ p M a u y) : x = y := by
  let add (v : State A B J) (z : A × J) := (v z.1).2 z.2 + 1
  let w (z : A × J) := Grid.colW p u z.1 z.2 + p ^ b - ((a z.2).val + 1)
  have he (v : State A B J) (hv : solution σ τ p M a u v) (z : A × J) :
      w z + add v z = p ^ b * add v (Equiv.prodCongr σ τ z) := by
    change w z + add v z = p ^ b * ((v (σ z.1)).2 (τ z.2) + 1)
    rw [Nat.mul_succ]
    unfold w add
    have ha := (a z.2).isLt
    have e := hv.1 z.1 z.2
    omega
  have ht := Fiber.affine_solution_unique (Equiv.prodCongr σ τ) hQ (he x H) (he y G)
  funext i
  refine Prod.ext (funext fun l => ?_) (funext fun j => ?_)
  · exact congrFun (Fiber.affine_solution_unique σ hQ
      (w := fun i => Grid.affW p u i l) (e := fun i => (x i).1 l) (a := fun i => (y i).1 l)
      (fun i => H.2.1 i l) (fun i => G.2.1 i l)) i
  · exact Nat.add_right_cancel (congrFun ht (i, j))

lemma solution.walk [Nonempty A] (hp : 0 < p) (hQ : 1 < p ^ b)
    (hi : Layer (p ^ b) I (Grid.digits a))
    (H : solution σ τ p M a (gridEquiv b k) x) : Walk (move p I M a) k (turn σ τ x) x := by
  have S : Branch (p ^ b) σ τ (expansion p b (cols k)) (expansion p b (affs k))
      (fun i => (x i).2) (fun i => (x i).1) (Grid.digits a) := by
    rw [cols_eq, affs_eq]
    exact ⟨fun j => (a j).isLt, H.1, H.2.1⟩
  obtain ⟨T, U, d, L, hT, hU, hd⟩ := (branch_iff_raw hp).mp S
  have pos (t : ℕ) (ht : t ≤ b) (i : A) (l : B) (hl : l ∉ M i) : 0 < U t i l := by
    induction t with
    | zero =>
      rw [hU]
      exact H.2.2 i l hl
    | succ t ih =>
      have hm : 0 < p * U (t+1) i l := by
        rw [← (L.steps t ht).affine]
        exact Nat.add_pos_right _ (ih (Nat.le_of_succ_le ht))
      exact Nat.pos_of_mul_pos_left hm
  have ok (t : ℕ) (ht : t ≤ b) (i : A) : Raw.valid I.card (M i) (U t i, T t i) := by
    refine ⟨pos t ht i, ?_⟩
    exact L.fits hp hQ (fun s _ => part_bound k s) (I := I) (by rw [hd]; exact hi) t ht i
  refine ⟨fun t i => (U t i, T t i), ?_, ?_, ?_⟩
  · exact funext fun i => Prod.ext (congrFun hU i) (congrFun hT i)
  · funext i
    change (U b i, T b i) = _
    rw [L.endY, L.endT, hT, hU]
    rfl
  · intro t i
    have hs := L.steps t.val t.isLt
    rw [L.steps.read_digit hp hd _ t.isLt] at hs
    refine ⟨ok _ t.isLt i, ok _ t.isLt.le i, ?_, ?_⟩
    · intro l
      simpa only [affs, part_get] using hs.affine i l
    · intro j
      simpa only [cols, part_get] using hs.torus i j

theorem walk_iff_solution [Nonempty A] (hp : 0 < p) (hb : 0 < b) (hQ : 1 < p ^ b)
    (hi : Layer (p ^ b) I (Grid.digits a)) :
    Walk (move p I M a) k (turn σ τ x) x ↔ solution σ τ p M a (gridEquiv b k) x :=
  ⟨Walk.solution hp hb, solution.walk hp hQ hi⟩

end Fruit.Word
end
end

/- WordOperator -/
section
open Finset Filter Equiv Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical Topology
noncomputable section
namespace Fruit.Word

variable {p b : ℕ} [Fact p.Prime] {A B J : Type}
variable [Fintype A] [Fintype B] [Fintype J]

section Entries

variable (c : A → B → Option J → Bar p) (I : Finset J) (M : A → Finset B)
  (a : J → Fin (p ^ b))

def raised (t : ℕ) (i : A) (l : B) (j : Option J) := c i l j ^ (p ^ t)

def rows (t : ℕ) (y x : State A B J) :=
  ∏ i, Raw.entry (raised c t i) I.card (M i) (digit p a t) (y i) (x i)

def factor (p : ℕ) [Fact p.Prime] (M : A → Finset B) :=
  ∏ i, (p : ℂ_[p]) ^ (M i).card / (p : ℂ_[p]) ^ Fintype.card B

def gauge (p : ℕ) [Fact p.Prime] (x : State A B J) :=
  ∏ i, dworkGamma p ^ Raw.mass (x i)

def inkWeight (t : ℕ) (k : Ink A B J) := ∏ i, Raw.term (raised c t i) (k i)

omit [Fintype J] in
lemma gauge_ne (p : ℕ) [Fact p.Prime] (x : State A B J) : gauge p x ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (Raw.gamma_ne p)

omit [Fintype J] in
lemma gauge_turn (p : ℕ) [Fact p.Prime] (σ : Perm A) (τ : Perm J) (x : State A B J) :
    gauge p (turn σ τ x) = gauge p x :=
  Equiv.prod_comp σ (fun i => dworkGamma p ^ Raw.mass (x i))

omit [Fintype J] in
lemma scale_eq (p : ℕ) [Fact p.Prime] (y x : State A B J) :
    scale (factor p M) (gauge p) 1 y x = ∏ i, Raw.normFac p (M i) (y i) (x i) := by
  simp only [scale, pow_one, factor, gauge, Raw.normFac, prod_mul_distrib, prod_div_distrib]

lemma coeff_summable (hp : 5 ≤ p) (m : ℕ) :
    Summable (fun k : Grid.Terms m A B J => Grid.coeff c k) := by
  let z (q : Grid.Index m A B J) := teichLift p (c q.2.2.1 q.2.1 q.2.2.2) ^ (p ^ q.1.val)
  have hz (q) : ‖z q‖ ≤ 1 := by
    unfold z
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _)
  let f (q : Grid.Index m A B J) (n : ℕ) :=
    PowerSeries.coeff n (LinearTheta.series p) * z q ^ n
  have h := Grid.finite_expansion f (fun q => (LinearTheta.series_bound hp).summable (hz q))
  refine h.summable.congr fun k => ?_
  simp only [Grid.coeff, f, z, LinearTheta.series, PowerSeries.coeff_mk, ← pow_mul]

lemma pathWeight_eq (k : Fin b → Ink A B J) :
    pathWeight (inkWeight c) k = Grid.coeff c (gridEquiv b k) := by
  simp only [pathWeight, inkWeight, Raw.term, raised, teichLift_pow, ← pow_mul,
    Grid.coeff, Fintype.prod_prod_type]
  refine prod_congr rfl fun t _ => ?_
  exact Finset.prod_comm

lemma path_summable (hp : 5 ≤ p) (m : ℕ) :
    Summable (fun k : Fin m → Ink A B J => pathWeight (inkWeight c) k) :=
  ((gridEquiv m).summable_iff.mpr (coeff_summable c hp m)).congr fun k =>
    (pathWeight_eq c k).symm

private lemma prod_slices {D : Type} (f : A → D → ℂ_[p])
    (hf : ∀ i, (Function.support (f i)).Finite) :
    HasSum (fun k : A → D => ∏ i, f i (k i)) (∏ i, ∑' d, f i d) := by
  let s (i) := (hf i).toFinset
  have hz (i : A) (d : D) (hd : d ∉ s i) : f i d = 0 := by
    by_contra hn
    exact hd ((hf i).mem_toFinset.mpr hn)
  have he (i : A) : ∑' d, f i d = ∑ d ∈ s i, f i d := tsum_eq_sum (hz i)
  simp_rw [he, Finset.prod_univ_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [Fintype.mem_piFinset] at hk
  obtain ⟨i, hi⟩ := not_forall.mp hk
  exact prod_eq_zero (mem_univ i) (hz i _ hi)

lemma rows_hasSum (t : ℕ) (y x : State A B J) :
    HasSum (fun k => if move p I M a t k y x then
      scale (factor p M) (gauge p) 1 y x * inkWeight c t k else 0) (rows c I M a t y x) := by
  let f (i : A) := Raw.slice (raised c t i) (digit p a t) (y i) (x i)
  let s (i : A) := Raw.normFac p (M i) (y i) (x i)
  by_cases hv : ∀ i, Raw.valid I.card (M i) (y i) ∧ Raw.valid I.card (M i) (x i)
  · have he : rows c I M a t y x = (∏ i, s i) * ∏ i, ∑' d, f i d := by
      rw [rows, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [Raw.entry, ite_eq_left (hv i)]
      rfl
    rw [he]
    refine ((prod_slices f (fun i => Raw.support_slice _ _ _ _)).mul_left
      (∏ i, s i)).congr_fun fun k => ?_
    by_cases hk : move p I M a t k y x
    · rw [ite_eq_left hk, scale_eq, inkWeight]
      refine congrArg ((∏ i, s i) * ·) (prod_congr rfl fun i _ => ?_)
      exact (ite_eq_left (hk i).2.2).symm
    · have hn : ¬ ∀ i, Raw.advances p (digit p a t) (x i) (y i) (k i) :=
        fun h => hk (fun i => ⟨(hv i).1, (hv i).2, h i⟩)
      obtain ⟨i, hi⟩ := not_forall.mp hn
      have hz : f i (k i) = 0 := ite_eq_right hi
      have hz' : (∏ i, f i (k i)) = 0 := prod_eq_zero (mem_univ i) hz
      rw [ite_eq_right hk, hz', mul_zero]
  · have hn (k) : ¬ move p I M a t k y x := fun h =>
      hv (fun i => ⟨(h i).1, (h i).2.1⟩)
    obtain ⟨i, hi⟩ := not_forall.mp hv
    have hz : Raw.entry (raised c t i) I.card (M i) (digit p a t) (y i) (x i) = 0 :=
      ite_eq_right hi
    rw [rows, prod_eq_zero (mem_univ i) hz]
    simp only [ite_eq_right (hn _)]
    exact hasSum_zero

end Entries

section Realization

variable (c : A → B → Option J → Bar p) (I : Finset J) (M : A → Finset B)
  (a : J → Fin (p ^ b))

def rowsBound (p : ℕ) (I : Finset J) (M : A → Finset B) (y : State A B J) :=
  ∏ i, Raw.bound p I.card (M i) (y i)

lemma rowsBound_nonneg (y : State A B J) : 0 ≤ rowsBound p I M y :=
  prod_nonneg fun _ _ => Raw.bound_nonneg _ _ _ _

lemma rowsBound_zero (p : ℕ) [Fact p.Prime] :
    Tendsto (rowsBound p I M) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs (i : A) : {x : Raw.Index B J | ¬ Raw.bound p I.card (M i) x < ε}.Finite :=
    eventually_cofinite.mp ((Raw.bound_zero p I.card (M i)).eventually (gt_mem_nhds hε))
  let s := Fintype.piFinset fun i => (hs i).toFinset
  filter_upwards [s.eventually_cofinite_notMem] with y hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rowsBound_nonneg (p := p) I M y)]
  by_contra hn
  apply hy
  refine Fintype.mem_piFinset.mpr fun i => (hs i).mem_toFinset.mpr ?_
  change ¬ Raw.bound p I.card (M i) (y i) < ε
  intro h
  apply hn
  have he : rowsBound p I M y ≤ ∏ j ∈ ({i} : Finset A), Raw.bound p I.card (M j) (y j) := by
    refine prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun _ _ =>
      Raw.bound_nonneg _ _ _ _) ?_
    intro j _ _
    rw [Raw.bound]
    split
    · exact pow_le_one₀ (Raw.rate_pos p).le (Raw.rate_lt_one p).le
    · exact zero_le_one
  rw [prod_singleton] at he
  exact he.trans_lt h

theorem rows_realize (hp : 5 ≤ p) (t : ℕ) :
    ∃ U : Op p (State A B J), IsNuclear U ∧ ‖U‖ ≤ 1 ∧
      ∀ y x, matrixEntry U y x = rows c I M a t y x := by
  refine Raw.realize _ (rowsBound p I M) (rowsBound_nonneg I M) (rowsBound_zero I M p) ?_ ?_
  · intro y x
    rw [rows, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => Raw.bound_entry hp _ _ _ _ _ _)
  · intro y x
    rw [rows, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => Raw.entry_le_one hp _ _ _ _ _ _)

def operator (hp : 5 ≤ p) (t : ℕ) : Op p (State A B J) :=
  (rows_realize c I M a hp t).choose

lemma operator_spec (hp : 5 ≤ p) (t : ℕ) :
    IsNuclear (operator c I M a hp t) ∧ ‖operator c I M a hp t‖ ≤ 1 ∧
      ∀ y x, matrixEntry (operator c I M a hp t) y x = rows c I M a t y x :=
  (rows_realize c I M a hp t).choose_spec

lemma eq_operator (hp : 5 ≤ p) (t : ℕ) (U : Op p (State A B J))
    (hu : ∀ y x, matrixEntry U y x = rows c I M a t y x) : U = operator c I M a hp t := by
  apply ContinuousLinearMap.ext
  intro x
  apply WeightedC0.ext
  intro i
  rw [apply_eq_tsum_matrixEntry U, apply_eq_tsum_matrixEntry (operator c I M a hp t)]
  simp only [hu, (operator_spec c I M a hp t).2.2]

end Realization

section Trace

variable (σ : Perm A) (τ : Perm J) (c : A → B → Option J → Bar p)
  (I : Finset J) (M : A → Finset B) (a : J → Fin (p ^ b))

def twisted (σ : Perm A) (τ : Perm J) (b : ℕ) (U : ℕ → Op p (State A B J)) :=
  (relabel p (turn σ τ)).comp (compose U b)

omit [Fintype A] [Fintype B] [Fintype J] in
lemma twisted_nuclear (hb : 0 < b) (U : ℕ → Op p (State A B J))
    (hn : ∀ t, t < b → IsNuclear (U t)) : IsNuclear (twisted σ τ b U) := by
  cases b with
  | zero => exact (Nat.lt_irrefl _ hb).elim
  | succ b =>
    exact ((hn b (Nat.lt_succ_self _)).comp_right (compose U b)).comp_left (relabel p (turn σ τ))

def rowScale (p b : ℕ) [Fact p.Prime] (M : A → Finset B) : ℂ_[p] :=
  ∏ i, ((p ^ b : ℕ) : ℂ_[p]) ^ (M i).card / ((p ^ b : ℕ) : ℂ_[p]) ^ Fintype.card B

lemma factor_pow (b : ℕ) : factor p M ^ b = rowScale p b M := by
  rw [factor, ← prod_pow, rowScale]
  refine prod_congr rfl fun i _ => ?_
  rw [div_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    Nat.mul_comm (M i).card, Nat.mul_comm (Fintype.card B)]

def term (k : Grid.Terms b A B J) :=
  if ∃ x, solution σ τ p M a k x then rowScale p b M * Grid.coeff c k else 0

variable [NeZero b]

theorem trace_nuclear (hp : 5 ≤ p) (U : ℕ → Op p (State A B J))
    (hu : ∀ t, t < b → ∀ y x, matrixEntry (U t) y x = rows c I M a t y x) :
    IsNuclear (twisted σ τ b U) := by
  refine twisted_nuclear σ τ (NeZero.pos b) U fun t ht => ?_
  rw [eq_operator c I M a hp t _ (hu t ht)]
  exact (operator_spec c I M a hp t).1

variable [Nonempty A]

theorem trace_hasSum (hp : 5 ≤ p) (hi : Layer (p ^ b) I (Grid.digits a))
    (U : ℕ → Op p (State A B J))
    (hu : ∀ t, t < b → ∀ y x, matrixEntry (U t) y x = rows c I M a t y x) :
    HasSum (term σ τ c M a) (nuclearTrace (twisted σ τ b U)) := by
  have hp' := (Fact.out : p.Prime).pos
  have hQ := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne b)
  have hex : Expanded U (move p I M a) (inkWeight c) (factor p M) (gauge p) b := by
    intro t ht y x
    rw [hu t ht]
    exact rows_hasSum c I M a t y x
  have h := trace_walk (turn σ τ) (move_forward hp') (gauge_ne p) (gauge_turn p σ τ)
    (fun m _ => path_summable c hp m) hex
    (fun _ _ _ hx hy => (hx.solution hp' (NeZero.pos b)).unique hQ
      (hy.solution hp' (NeZero.pos b)))
  apply (gridEquiv b).hasSum_iff.mp
  refine h.congr_fun fun k => ?_
  simp only [Function.comp_apply, term, walk_iff_solution hp' (NeZero.pos b) hQ hi,
    pathWeight_eq, factor_pow]

def cycleOp (hp : 5 ≤ p) := twisted σ τ b (operator c I M a hp)

omit [Nonempty A] in
lemma cycle_nuclear (hp : 5 ≤ p) : IsNuclear (cycleOp σ τ c I M a hp) :=
  twisted_nuclear σ τ (NeZero.pos b) _ (fun t _ => (operator_spec c I M a hp t).1)

theorem cycle_hasSum (hp : 5 ≤ p) (hi : Layer (p ^ b) I (Grid.digits a)) :
    HasSum (term σ τ c M a) (nuclearTrace (cycleOp σ τ c I M a hp)) :=
  trace_hasSum σ τ c I M a hp hi _ (fun t _ => (operator_spec c I M a hp t).2.2)

end Trace
end Fruit.Word
end
end

/- WordTensor -/
section
open Finset Equiv Filter Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical Topology
noncomputable section
namespace Fruit.Word

variable {p b : ℕ} [Fact p.Prime] {A S B J : Type} [Fintype A]

section Tensor

private lemma boxes (A S : Type) [Fintype A] :
    Tendsto (fun s : Finset S => Fintype.piFinset (fun _ : A => s)) atTop atTop := by
  apply tendsto_atTop.2
  intro u
  have h : ∀ᶠ s : Finset S in atTop, ∀ x : u, ∀ i, x.val i ∈ s := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop ({x.val i} : Finset S)] with s hs
    exact hs (mem_singleton_self _)
  filter_upwards [h] with s hs
  exact fun x hx => Fintype.mem_piFinset.mpr (hs ⟨x,hx⟩)

theorem tsum_tensor (f : A → S → ℂ_[p]) (hf : ∀ i, Summable (f i))
    (h : Summable (fun x : A → S => ∏ i, f i (x i))) :
    (∑' x : A → S, ∏ i, f i (x i)) = ∏ i, ∑' j, f i j := by
  have ht : Tendsto (fun s : Finset (A → S) => ∑ x ∈ s, ∏ i, f i (x i)) atTop
      (𝓝 (∑' x : A → S, ∏ i, f i (x i))) := h.hasSum
  have hu : Tendsto (fun s : Finset S => ∏ i, ∑ j ∈ s, f i j) atTop
      (𝓝 (∏ i, ∑' j, f i j)) := tendsto_finsetProd _ fun i _ => (hf i).hasSum
  have hv := ht.comp (boxes A S)
  simp only [Function.comp_def, Finset.sum_prod_piFinset] at hv
  exact tendsto_nhds_unique hv hu

private lemma entry_summable (U V : Op p S) (y x : S) :
    Summable (fun z => matrixEntry U y z * matrixEntry V z x) :=
  summable_matrixEntry_mul U (V (WeightedC0.single x 1)) y

lemma tensor_comp (U V : Op p (A → S)) (u v : A → Op p S)
    (hu : ∀ y x, matrixEntry U y x = ∏ i, matrixEntry (u i) (y i) (x i))
    (hv : ∀ y x, matrixEntry V y x = ∏ i, matrixEntry (v i) (y i) (x i)) (y x : A → S) :
    matrixEntry (U.comp V) y x = ∏ i, matrixEntry ((u i).comp (v i)) (y i) (x i) := by
  have hs := entry_summable U V y x
  simp only [hu, hv, ← prod_mul_distrib] at hs
  simp only [matrixEntry_comp, hu, hv, ← prod_mul_distrib]
  exact tsum_tensor (fun i z => matrixEntry (u i) (y i) z * matrixEntry (v i) z (x i))
    (fun i => entry_summable _ _ _ _) hs

private lemma entry_id (p : ℕ) [Fact p.Prime] (y x : S) :
    matrixEntry (ContinuousLinearMap.id ℂ_[p] (Raw.Space p S)) y x =
      if y = x then 1 else 0 :=
  WeightedC0.single_apply (p := p) (w := fun _ => PosReal.one) x y 1

theorem tensor_compose (U : ℕ → Op p (A → S)) (u : A → ℕ → Op p S) (b : ℕ)
    (hu : ∀ t, t < b → ∀ y x, matrixEntry (U t) y x = ∏ i, matrixEntry (u i t) (y i) (x i))
    (y x : A → S) :
    matrixEntry (compose U b) y x = ∏ i, matrixEntry (compose (u i) b) (y i) (x i) := by
  induction b generalizing y x with
  | zero =>
    simp only [compose, entry_id, Fintype.prod_ite_zero, prod_const_one]
    by_cases he : y = x
    · rw [ite_eq_left he, ite_eq_left (congrFun he)]
    · rw [ite_eq_right he, ite_eq_right (mt funext he)]
  | succ b ih =>
    exact tensor_comp (U b) (compose U b) (fun i => u i b) (fun i => compose (u i) b)
      (hu b (Nat.lt_succ_self b)) (ih (fun t ht => hu t (Nat.lt_succ_of_lt ht))) y x

lemma norm_relabel_le (p : ℕ) [Fact p.Prime] (π : Perm S) : ‖relabel p π‖ ≤ 1 :=
  WeightedC0.norm_mkCLM_le _ _ _ _

lemma norm_compose_le (U : ℕ → Op p S) (hu : ∀ t, ‖U t‖ ≤ 1) (n : ℕ) :
    ‖compose U n‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    exact ((U n).opNorm_comp_le (compose U n)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ih).trans (hu n))

end Tensor

section Rows

variable [Fintype B] [Fintype J] (τ : Perm J) (c : B → Option J → Bar p)
  (I : Finset J) (m : Finset B) (a : J → Fin (p ^ b))

def rowTurn (τ : Perm J) : Perm (Raw.Index B J) where
  toFun y := (y.1, fun j => y.2 (τ j))
  invFun y := (y.1, fun j => y.2 (τ.symm j))
  left_inv y := by simp
  right_inv y := by simp

def rowStep (hp : 5 ≤ p) (t : ℕ) : Op p (Raw.Index B J) :=
  (Raw.transfer hp (fun l j => c l j ^ (p ^ t)) I.card m (digit p a t)).choose

lemma rowStep_spec (hp : 5 ≤ p) (t : ℕ) :
    IsNuclear (rowStep c I m a hp t) ∧ ‖rowStep c I m a hp t‖ ≤ 1 ∧
      ∀ y x, matrixEntry (rowStep c I m a hp t) y x =
        Raw.entry (fun l j => c l j ^ (p ^ t)) I.card m (digit p a t) y x :=
  (Raw.transfer hp (fun l j => c l j ^ (p ^ t)) I.card m (digit p a t)).choose_spec

def rowOp (hp : 5 ≤ p) : Op p (Raw.Index B J) :=
  (relabel p (rowTurn τ)).comp (compose (rowStep c I m a hp) b)

lemma rowOp_nuclear [NeZero b] (hp : 5 ≤ p) : IsNuclear (rowOp τ c I m a hp) := by
  cases b with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ b =>
    exact ((rowStep_spec c I m a hp b).1.comp_right
      (compose (rowStep c I m a hp) b)).comp_left (relabel p (rowTurn τ))

lemma rowOp_norm_le (hp : 5 ≤ p) : ‖rowOp τ c I m a hp‖ ≤ 1 := by
  have h := norm_compose_le (rowStep c I m a hp) (fun t => (rowStep_spec c I m a hp t).2.1) b
  exact ((relabel p (rowTurn τ)).opNorm_comp_le (compose (rowStep c I m a hp) b)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h).trans (norm_relabel_le _ _))

end Rows

section Cycle

variable [Fintype B] [Fintype J] (σ : Perm A) (τ : Perm J)
  (c : A → B → Option J → Bar p) (I : Finset J) (M : A → Finset B) (a : J → Fin (p ^ b))

theorem cycle_entry (hp : 5 ≤ p) (y x : State A B J) :
    matrixEntry (cycleOp σ τ c I M a hp) y x =
      ∏ i, matrixEntry (rowOp τ (c i) I (M i) a hp) (y (σ i)) (x i) := by
  simp only [cycleOp, twisted, rowOp, relabel_entry]
  refine tensor_compose (operator c I M a hp)
    (fun i => rowStep (c i) I (M i) a hp) b ?_ (turn σ τ y) x
  intro t _ z w
  rw [(operator_spec c I M a hp t).2.2, rows]
  exact prod_congr rfl fun i _ => ((rowStep_spec (c i) I (M i) a hp t).2.2 _ _).symm

theorem cycle_tensor [NeZero b] (hp : 5 ≤ p) :
    HasSum (fun x : State A B J => ∏ i, matrixEntry (rowOp τ (c i) I (M i) a hp) (x (σ i)) (x i))
      (nuclearTrace (cycleOp σ τ c I M a hp)) := by
  rw [nuclearTrace_def]
  exact (cycle_nuclear σ τ c I M a hp).summable_diag.hasSum.congr_fun fun x =>
    (cycle_entry σ τ c I M a hp x x).symm

end Cycle
end Fruit.Word
end
end

/- WordIndependent -/
section
open Finset Equiv Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Word

variable {p b : ℕ} [Fact p.Prime] {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (σ : Perm A) (τ : Perm J)

abbrev Mask := {S : Finset A // ∀ i, σ i ∈ S ↔ i ∈ S}

def missing (N : B → Mask σ) (i : A) := univ.filter fun l => i ∈ (N l).val

omit [Fintype A] in
lemma mem_missing (N : B → Mask σ) (i : A) (l : B) :
    l ∈ missing σ N i ↔ i ∈ (N l).val := by
  simp [missing]

omit [Fintype A] in
lemma missing_stable (N : B → Mask σ) (i : A) :
    missing σ N (σ i) = missing σ N i := by
  ext l
  rw [mem_missing, mem_missing, (N l).property]

def missingEquiv (B : Type) [Fintype B] :
    (B → Mask σ) ≃ {M : A → Finset B // ∀ i, M (σ i) = M i} where
  toFun N := ⟨missing σ N, missing_stable σ N⟩
  invFun M l := ⟨univ.filter (fun i => l ∈ M.val i), by
    intro i
    simp only [mem_filter, mem_univ, true_and, M.property]⟩
  left_inv N := by
    funext l
    apply Subtype.ext
    ext i
    simp [mem_missing]
  right_inv M := by
    apply Subtype.ext
    funext i
    ext l
    simp [mem_missing]

lemma missing_card (N : B → Mask σ) :
    (∑ i, (missing σ N i).card) = ∑ l, (N l).val.card := by
  simp_rw [← Raw.count_missing, mem_missing]
  rw [sum_comm]

lemma rowScale_eq (p b : ℕ) [Fact p.Prime] (N : B → Mask σ) :
    rowScale p b (missing σ N) =
      (∏ l, ((p ^ b : ℕ) : ℂ_[p]) ^ (N l).val.card) / (Table.scale A B (p ^ b) : ℂ_[p]) := by
  rw [rowScale, prod_div_distrib]
  simp only [prod_pow_eq_pow_sum, missing_card, sum_const, card_univ, smul_eq_mul,
    Table.scale, Nat.cast_pow]

def allowed (Q : ℕ) (w : A → ℕ) (S : Mask σ) :=
  ∃ e : A → ℕ, (∀ i, w i + e i = Q * e (σ i)) ∧ ∀ i, e i = 0 → i ∈ S.val

omit [Fintype A] in
lemma exists_solution (p : ℕ) (N : B → Mask σ) (a : J → Fin (p ^ b))
    (k : Grid.Terms b A B J) :
    (∃ x, solution σ τ p (missing σ N) a k x) ↔
      Grid.diagonal σ τ (Grid.colW p k) a ∧
      ∀ l, allowed σ (p ^ b) (fun i => Grid.affW p k i l) (N l) := by
  constructor
  · rintro ⟨x, ht, hu, hx⟩
    refine ⟨⟨fun i => (x i).2, ht⟩, fun l => ⟨fun i => (x i).1 l, fun i => hu i l, ?_⟩⟩
    intro i hi
    by_contra hn
    exact (hx i l (mt (mem_missing σ N i l).mp hn)).ne' hi
  · rintro ⟨⟨x, hx⟩, h⟩
    unfold allowed at h
    choose e he hm using h
    refine ⟨fun i => (fun l => e l i, x i), hx, fun i l => he l i, ?_⟩
    intro i l hl
    exact Nat.pos_of_ne_zero fun hz => hl ((mem_missing σ N i l).mpr (hm l i hz))

variable [DecidableEq A]

def maskSign (p : ℕ) [Fact p.Prime] (S : Mask σ) : ℂ_[p] :=
  (-1 : ℂ_[p]) ^ S.val.card *
    ((Perm.sign (σ.subtypePerm (p := fun i => i ∈ S.val) S.property) : ℤ) : ℂ_[p])

def rowPart (p b : ℕ) [Fact p.Prime] (w : A → ℕ) (S : Mask σ) : ℂ_[p] :=
  if allowed σ (p ^ b) w S then
    maskSign σ p S * ((p ^ b : ℕ) : ℂ_[p]) ^ S.val.card else 0

variable [NeZero b]

theorem rowPart_sum (w : A → ℕ) : ∑ S, rowPart σ p b w S = Grid.rowTrace σ p b w := by
  rw [Grid.rowTrace]
  split
  · rename_i h
    let P (S : Mask σ) := ∀ i, h.choose i = 0 → i ∈ S.val
    let E : {S : Mask σ // P S} ≃ Fiber.Missing σ h.choose :=
      { toFun := fun S => ⟨S.val.val, S.val.property, S.property⟩
        invFun := fun S => ⟨⟨S.val, S.property.1⟩, S.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he (S : Mask σ) : allowed σ (p ^ b) w S ↔ P S := by
      refine ⟨?_, fun hs => ⟨h.choose, h.choose_spec, hs⟩⟩
      rintro ⟨e, he, hs⟩
      have hu := Fiber.affine_solution_unique σ
        (one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne b)) he h.choose_spec
      subst e
      exact hs
    let f (S : Mask σ) := maskSign σ p S * ((p ^ b : ℕ) : ℂ_[p]) ^ S.val.card
    calc
      _ = ∑ S ∈ univ.filter P, f S := by
        rw [sum_filter]
        refine sum_congr rfl fun S _ => ?_
        unfold rowPart
        exact if_congr (he S) rfl rfl
      _ = ∑ S : {S : Mask σ // P S}, f S.val :=
        Finset.sum_subtype (univ.filter P) (p := P) (by simp) f
      _ = _ := by
        refine Fintype.sum_equiv E _ _ fun S => ?_
        change f S.val = (-((p ^ b : ℕ) : ℂ_[p])) ^ S.val.val.card *
          ((Perm.sign (σ.subtypePerm (p := fun i => i ∈ S.val.val) S.val.property) : ℤ) : ℂ_[p])
        unfold f
        rw [maskSign, neg_eq_neg_one_mul ((p ^ b : ℕ) : ℂ_[p]), mul_pow, mul_right_comm]
  · rename_i h
    refine sum_eq_zero fun S _ => ?_
    have hn : ¬ allowed σ (p ^ b) w S := fun ⟨e, he, _⟩ => h ⟨e, he⟩
    exact ite_eq_right hn

variable (c : A → B → Option J → Bar p) (β : J → Bar p)

def affineSign (p : ℕ) [Fact p.Prime] (N : B → Mask σ) := ∏ l, maskSign σ p (N l)

omit [NeZero b] in
lemma mask_term (N : B → Mask σ) (a : J → Fin (p ^ b)) (k : Grid.Terms b A B J) :
    affineSign σ p N * term σ τ c (missing σ N) a k =
      if Grid.diagonal σ τ (Grid.colW p k) a then
        Grid.coeff c k * (∏ l, rowPart σ p b (fun i => Grid.affW p k i l) (N l)) /
          (Table.scale A B (p ^ b) : ℂ_[p])
      else 0 := by
  rw [term, exists_solution]
  simp only [rowPart, Fintype.prod_ite_zero]
  by_cases hd : Grid.diagonal σ τ (Grid.colW p k) a
  · rw [ite_eq_left hd, and_iff_right hd]
    split
    · rw [affineSign, rowScale_eq, prod_mul_distrib]
      ring
    · rw [mul_zero, mul_zero, zero_div]
  · simp only [hd, false_and, ite_false, mul_zero]

theorem mask_sum (a : J → Fin (p ^ b)) (k : Grid.Terms b A B J) :
    (∑ N : B → Mask σ, affineSign σ p N * term σ τ c (missing σ N) a k) =
      if Grid.diagonal σ τ (Grid.colW p k) a then
        Grid.coeff c k * (∏ l, Grid.rowTrace σ p b (fun i => Grid.affW p k i l)) /
          (Table.scale A B (p ^ b) : ℂ_[p])
      else 0 := by
  simp_rw [mask_term]
  split
  · simp only [← Finset.sum_div, ← mul_sum, ← rowPart_sum, Fintype.prod_sum]
  · simp

variable [DecidableEq J]

def layers (a : J → Fin (p ^ b)) (k : Grid.Terms b A B J) :=
  ∑ I : Fiber.ColumnLayer τ (p ^ b) (Grid.digits a),
    Fiber.columnWeight τ (fun j => teichLift p (β j)) I *
    ∑ N : B → Mask σ, affineSign σ p N * term σ τ c (missing σ N) a k

theorem layers_sum (k : Grid.Terms b A B J) :
    ∑ a, layers σ τ c β a k = Grid.diagTerm σ τ c β k / (Table.scale A B (p ^ b) : ℂ_[p]) := by
  rw [Grid.diagTerm, Grid.columnTrace, mul_sum, Finset.sum_mul, Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [layers, ← Finset.sum_mul, mask_sum]
  split
  · ring
  · simp

variable [Nonempty A]

omit [DecidableEq A] in
theorem column_cancel (hp : 5 ≤ p) (ht : Descent.invariant τ (p ^ b) β)
    (hβ : ∀ j, β j ≠ 0) (a : J → Fin (p ^ b)) (M : A → Finset B) :
    (∑ I : Fiber.ColumnLayer τ (p ^ b) (Grid.digits a),
      Fiber.columnWeight τ (fun j => teichLift p (β j)) I *
        nuclearTrace (cycleOp σ τ c I.val M a hp)) =
      if NoFull (p ^ b) τ (Grid.digits a) then
        betaWeight (fun j => teichLift p (β j)) (Grid.digits a) *
          nuclearTrace (cycleOp σ τ c ∅ M a hp) else 0 := by
  have hv (j) : teichLift p (β (τ j)) = teichLift p (β j) ^ (p ^ b) := by
    rw [ht j, teichLift_pow]
  have hn (j) : teichLift p (β j) ≠ 0 := mt teichLift_eq_zero_iff.mp (hβ j)
  have h0 : Layer (p ^ b) ∅ (Grid.digits a) := fun _ hj => (notMem_empty _ hj).elim
  have he (I : Fiber.ColumnLayer τ (p ^ b) (Grid.digits a)) :
      nuclearTrace (cycleOp σ τ c I.val M a hp) = nuclearTrace (cycleOp σ τ c ∅ M a hp) :=
    (cycle_hasSum σ τ c I.val M a hp I.property.2).unique (cycle_hasSum σ τ c ∅ M a hp h0)
  simp_rw [he]
  rw [← Finset.sum_mul, Fiber.weighted_column_cancel τ _
    (pow_pos (Fact.out : p.Prime).pos b) hv hn, Grid.full_iff, ite_mul, zero_mul]

def superTrace (b : ℕ) [NeZero b] (hp : 5 ≤ p) :=
  ∑ a : J → Fin (p ^ b), ∑ I : Fiber.ColumnLayer τ (p ^ b) (Grid.digits a),
    Fiber.columnWeight τ (fun j => teichLift p (β j)) I *
    ∑ N : B → Mask σ, affineSign σ p N *
      nuclearTrace (cycleOp σ τ c I.val (missing σ N) a hp)

theorem superTrace_hasSum (b : ℕ) [NeZero b] (hp : 5 ≤ p) :
    HasSum (fun k : Grid.Terms b A B J =>
      Grid.diagTerm σ τ c β k / (Table.scale A B (p ^ b) : ℂ_[p]))
      (superTrace σ τ c β b hp) := by
  unfold superTrace
  refine (hasSum_sum fun a _ => hasSum_sum fun I _ => (hasSum_sum fun N _ =>
    (cycle_hasSum σ τ c I.val (missing σ N) a hp I.property.2).mul_left
      (affineSign σ p N)).mul_left (Fiber.columnWeight τ (fun j => teichLift p (β j)) I)).congr_fun
    fun k => ?_
  exact (layers_sum σ τ c β k).symm

theorem superTrace_eq_independent (b : ℕ) [NeZero b] (hp : 5 ≤ p) :
    superTrace σ τ c β b hp = Grid.independent σ τ b c β := by
  rw [← (superTrace_hasSum σ τ c β b hp).tsum_eq, tsum_div_const, Grid.independent]

end Fruit.Word
end
end

/- WordCycles -/
section
open Finset Equiv Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Word
open Silent

variable {p b : ℕ} [Fact p.Prime] {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (σ : Perm A) (τ : Perm J)

def selected (M : Cycles σ → Finset B) (l : B) :=
  univ.filter fun z => l ∈ M z

def byCycle (B : Type) [Fintype B] : (Cycles σ → Finset B) ≃ (B → Mask σ) where
  toFun M l := ⟨Fiber.cycleUnion σ (selected σ M l), Fiber.cycleUnion_stable σ _⟩
  invFun N z := univ.filter (fun l => z ∈ (N l).val.image (cycleId σ))
  left_inv M := by
    funext z
    ext l
    simp only [mem_filter, mem_univ, true_and, Fiber.image_cycleUnion, selected]
  right_inv N := by
    funext l
    apply Subtype.ext
    have h : selected σ (fun z => univ.filter (fun k => z ∈ (N k).val.image (cycleId σ))) l =
        (N l).val.image (cycleId σ) := by
      ext z
      simp [selected]
    exact (congrArg (Fiber.cycleUnion σ) h).trans (Fiber.cycleUnion_image σ _ (N l).property)

lemma missing_byCycle (M : Cycles σ → Finset B) :
    missing σ (byCycle σ B M) = fun i => M (cycleId σ i) := by
  funext i
  ext l
  rw [mem_missing]
  change i ∈ Fiber.cycleUnion σ (selected σ M l) ↔ _
  simp [Fiber.mem_cycleUnion, selected]

lemma selected_card (M : Cycles σ → Finset B) :
    (∑ l, (selected σ M l).card) = ∑ z, (M z).card := by
  have hs (l : B) (z : Cycles σ) : z ∈ selected σ M l ↔ l ∈ M z := by simp [selected]
  simp_rw [← Raw.count_missing, hs]
  rw [sum_comm]

variable [DecidableEq A]

lemma sign_byCycle (p : ℕ) [Fact p.Prime] (M : Cycles σ → Finset B) :
    affineSign σ p (byCycle σ B M) = ∏ z, (-1 : ℂ_[p]) ^ (M z).card := by
  have h (l : B) : maskSign σ p (byCycle σ B M l) = (-1 : ℂ_[p]) ^ (selected σ M l).card := by
    have hw := Fiber.restriction_weight σ (1 : ℂ_[p]) (selected σ M l)
    simp only [one_pow, prod_const] at hw
    exact hw
  simp only [affineSign, h, prod_pow_eq_pow_sum, selected_card]

variable [DecidableEq J] [Nonempty A]

theorem independent_rows (c : A → B → Option J → Bar p) (β : J → Bar p)
    (b : ℕ) [NeZero b] (hp : 5 ≤ p) :
    Grid.independent σ τ b c β =
      ∑ a : J → Fin (p ^ b), ∑ I : Fiber.ColumnLayer τ (p ^ b) (Grid.digits a),
        Fiber.columnWeight τ (fun j => teichLift p (β j)) I *
        ∑ M : Cycles σ → Finset B, (∏ z, (-1 : ℂ_[p]) ^ (M z).card) *
          ∑' x : A → Raw.Index B J, ∏ i,
            matrixEntry (rowOp τ (c i) I.val (M (cycleId σ i)) a hp) (x (σ i)) (x i) := by
  rw [← superTrace_eq_independent σ τ c β b hp, superTrace]
  refine sum_congr rfl fun a _ => sum_congr rfl fun I _ => ?_
  refine congrArg (Fiber.columnWeight τ (fun j => teichLift p (β j)) I * ·) ?_
  symm
  refine Fintype.sum_equiv (byCycle σ B) _ _ fun M => ?_
  rw [sign_byCycle, missing_byCycle,
    ← (cycle_tensor σ τ c I.val (fun i => M (cycleId σ i)) a hp).tsum_eq]

theorem independent_cycles (c : B → Option J → Bar p) (β : J → Bar p)
    (b : ℕ) [NeZero b] (hp : 5 ≤ p) :
    Grid.independent σ τ b (fun _ => c) β =
      ∑ a : J → Fin (p ^ b), ∑ I : Fiber.ColumnLayer τ (p ^ b) (Grid.digits a),
        Fiber.columnWeight τ (fun j => teichLift p (β j)) I *
        ∑ M : Cycles σ → Finset B, (∏ z, (-1 : ℂ_[p]) ^ (M z).card) *
          ∑' x : A → Raw.Index B J, ∏ i,
            matrixEntry (rowOp τ c I.val (M (cycleId σ i)) a hp) (x (σ i)) (x i) :=
  independent_rows σ τ (fun _ => c) β b hp

end Fruit.Word
end
end

/- Loops -/
section
open Finset Equiv Filter Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical Topology
noncomputable section
namespace Fruit.Loops
open Descent Silent

variable {p n : ℕ} [Fact p.Prime] {A I : Type} [Fintype A]

abbrev Operator (p : ℕ) [Fact p.Prime] (I : Type) := Raw.Space p I →L[ℂ_[p]] Raw.Space p I

lemma cofinite_sum {X : A → Type} {u : (∀ i, X i) → ℂ_[p]} {W : ∀ i, X i → ℝ}
    (hW : ∀ i, Tendsto (W i) cofinite (𝓝 0))
    (hu : ∀ x i, ‖u x‖ ≤ W i (x i)) : Summable u := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero,Metric.tendsto_nhds]
  intro ε hε
  have hf (i : A) : {a | ¬ W i a < ε}.Finite :=
    (hW i).eventually (gt_mem_nhds hε)
  let s := Fintype.piFinset fun i => (hf i).toFinset
  filter_upwards [s.finite_toSet.compl_mem_cofinite] with x hx
  rw [Real.dist_eq,sub_zero,abs_norm]
  by_contra! he
  exact hx (Fintype.mem_piFinset.mpr fun i =>
    (hf i).mem_toFinset.mpr (not_lt.mpr (he.trans (hu x i))))

lemma product_le (f : A → ℂ_[p]) (h : ∀ i, ‖f i‖ ≤ 1) (i : A) :
    ‖∏ j, f j‖ ≤ ‖f i‖ := by
  rw [norm_prod,← mul_prod_erase _ _ (mem_univ i)]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => h j)

lemma sums_pi {X : A → Type} {f : ∀ i, X i → ℂ_[p]} {L : A → ℂ_[p]}
    (h : ∀ i, HasSum (f i) (L i)) (hf : ∀ i x, ‖f i x‖ ≤ 1) :
    HasSum (fun x : ∀ i, X i => ∏ i, f i (x i)) (∏ i, L i) := by
  have hs : Summable (fun x : ∀ i, X i => ∏ i, f i (x i)) := by
    apply cofinite_sum (W:=fun i z => ‖f i z‖)
    · intro i
      have he := (h i).summable
      rwa [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
        tendsto_zero_iff_norm_tendsto_zero] at he
    exact fun x => product_le _ (fun i => hf i (x i))
  have hc : Tendsto (Fintype.piFinset (α:=A) (δ:=X)) atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (fun i => s.image (fun x => x i))] with t ht
    exact fun x hx => Fintype.mem_piFinset.mpr fun i =>
      ht i (mem_image.mpr ⟨x,hx,rfl⟩)
  have hl := hs.hasSum.comp hc
  simp only [Function.comp_def,← Finset.prod_univ_sum] at hl
  have hr : Tendsto (fun s : ∀ i, Finset (X i) => ∏ i, ∑ x ∈ s i, f i x)
      atTop (𝓝 (∏ i, L i)) := by
    refine tendsto_finsetProd _ fun i _ => (h i).comp ?_
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (Function.update (fun i => (∅ : Finset (X i))) i s)]
      with t ht
    simpa only [Function.update_self] using ht i
  exact (tendsto_nhds_unique hl hr) ▸ hs.hasSum

lemma prod_grid {X Y : Type} {f : X × Y → ℂ_[p]} {g : X → ℂ_[p]}
    (hf : Summable f) {L : ℂ_[p]} (hg : HasSum g L)
    (he : ∀ x, HasSum (fun y => f (x,y)) (g x)) : HasSum f L := by
  have ht := hf.tsum_prod
  simp_rw [fun x => (he x).tsum_eq] at ht
  rw [← hg.tsum_eq,← ht]
  exact hf.hasSum

variable {U : Operator p I}

lemma elem_le (U : Operator p I) (y x : I) :
    ‖matrixEntry U y x‖ ≤ rowSup U y := by
  simpa only [PosReal.one_val,div_one,mul_one] using weighted_matrixEntry_le_rowSup U y x

def arc (U : Operator p I) (x y : I) (z : Fin n → I) : ℂ_[p] :=
  ∏ i : Fin (n+1), matrixEntry U ((Fin.snoc z y : Fin (n+1) → I) i) ((Fin.cons x z : Fin (n+1) → I) i)

lemma arc_snoc (U : Operator p I) (x y w : I) (z : Fin n → I) :
    arc U x y (Fin.snoc z w : Fin (n+1) → I) = matrixEntry U y w * arc U x w z := by
  rw [arc,Fin.prod_univ_castSucc,Fin.cons_snoc_eq_snoc_cons,mul_comm]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,arc]

lemma summable_arc (hu : IsNuclear U) (hn : ‖U‖ ≤ 1) (x y : I) :
    Summable (arc (n:=n) U x y) := by
  apply cofinite_sum (W:=fun _ => rowSup U) (fun _ => hu)
  intro z i
  let f (a : Fin (n+1)) := matrixEntry U ((Fin.snoc z y : Fin (n+1) → I) a) ((Fin.cons x z : Fin (n+1) → I) a)
  have h : ∀ i, ‖f i‖ ≤ 1 := fun i => (elem_le U _ _).trans ((rowSup_le_norm _ _).trans hn)
  refine (product_le f h i.castSucc).trans ?_
  simp only [f,Fin.snoc_castSucc]
  exact elem_le U _ _

theorem arc_hasSum (hu : IsNuclear U) (hn : ‖U‖ ≤ 1) (n : ℕ) (x y : I) :
    HasSum (arc (n:=n) U x y) (matrixEntry (U^(n+1)) y x) := by
  induction n generalizing y with
  | zero =>
    have hz (z : Fin 0 → I) : (Fin.snoc z y : Fin 1 → I) 0 = y := by
      change (Fin.snoc z y : Fin 1 → I) (Fin.last 0) = y
      rw [Fin.snoc_last]
    simpa [arc,hz] using hasSum_fintype (arc (n:=0) U x y)
  | succ n ih =>
    let e := Fin.snocEquiv (n:=n) (fun _ => I)
    apply e.hasSum_iff.mp
    have hs := e.summable_iff.mpr (summable_arc (n:=n+1) hu hn x y)
    have he : U^(n+1+1) = U.comp (U^(n+1)) := by rw [pow_succ']; rfl
    rw [he,matrixEntry_comp]
    have hg := summable_matrixEntry_mul U ((U^(n+1)) (pt _ x)) y
    refine prod_grid hs hg.hasSum fun w => ?_
    refine ((ih w).mul_left (matrixEntry U y w)).congr_fun fun z => ?_
    exact arc_snoc U x y w z

def loop (σ : Perm A) (U : Operator p I) (x : A → I) :=
  ∏ i, matrixEntry U (x (σ i)) (x i)

lemma summable_loop (σ : Perm A) (hu : IsNuclear U) (hn : ‖U‖ ≤ 1) :
    Summable (loop σ U) := by
  apply cofinite_sum (W:=fun _ => rowSup U) (fun _ => hu)
  intro x i
  refine (product_le (fun j => matrixEntry U (x (σ j)) (x j))
    (fun _ => (elem_le U _ _).trans ((rowSup_le_norm _ _).trans hn)) (σ.symm i)).trans ?_
  rw [apply_symm_apply]
  exact elem_le U _ _

theorem loop_rotate (hu : IsNuclear U) (hn : ‖U‖ ≤ 1) (n : ℕ) :
    HasSum (loop (finRotate (n+1)) U) (nuclearTrace (U^(n+1))) := by
  let e := Fin.consEquiv (n:=n) (fun _ => I)
  apply e.hasSum_iff.mp
  have hs := e.summable_iff.mpr (summable_loop (finRotate (n+1)) hu hn)
  have hd : Summable (fun x => matrixEntry (U^(n+1)) x x) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => elem_le _ _ _) (hu.pow (Nat.succ_pos n))
  refine prod_grid hs hd.hasSum fun x => ?_
  refine (arc_hasSum hu hn n x x).congr_fun fun z => ?_
  simp only [arc,Fin.snoc_eq_cons_rotate,loop,e,Fin.consEquiv_apply,Function.comp_apply]

variable (σ : Perm A)

lemma full_period (hs : reaches σ) (a : A) :
    Function.minimalPeriod σ a = Fintype.card A := by
  have hu : roundSet σ a = univ := by
    refine eq_univ_of_forall fun i => ?_
    obtain ⟨n,rfl⟩ := hs a i
    induction n with
    | zero => simp only [pow_zero,Perm.one_apply]; exact round_start σ a
    | succ n ih => rw [pow_succ',Perm.mul_apply]; exact round_stable σ a _ ih
  have he := congrArg Finset.card hu
  rw [roundSet,card_image_of_injOn (round_inj σ a),card_range,card_univ] at he
  exact he

def ordering (hs : reaches σ) (a : A) (hc : Fintype.card A = n+1) :
    Fin (n+1) ≃ A := by
  refine Equiv.ofBijective (fun i => (σ^i.val) a)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by rw [Fintype.card_fin,hc]⟩)
  intro i j he
  have hm := (full_period σ hs a).trans hc
  exact Fin.ext (round_inj σ a (mem_range.mpr (hm.symm ▸ i.isLt))
    (mem_range.mpr (hm.symm ▸ j.isLt)) (by simpa only [Perm.coe_pow] using he))

lemma ordering_step (hs : reaches σ) (a : A) (hc : Fintype.card A = n+1) (i : Fin (n+1)) :
    ordering σ hs a hc (finRotate _ i) = σ (ordering σ hs a hc i) := by
  change (σ^(finRotate _ i).val) a = σ ((σ^i.val) a)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last,Fin.val_zero,pow_zero,Perm.one_apply,Fin.val_last,
      ← Perm.mul_apply,← pow_succ',← hc,cycle_return σ hs]
  rw [show finRotate (n+1) j.castSucc = j.succ from finRotate_of_lt j.isLt,Fin.val_succ,Fin.val_castSucc,pow_succ',Perm.mul_apply]

theorem single_loop [Nonempty A] (hs : reaches σ) (hu : IsNuclear U) (hn : ‖U‖ ≤ 1) :
    HasSum (loop σ U) (nuclearTrace (U ^ Fintype.card A)) := by
  let a := Classical.arbitrary A
  let n := Fintype.card A - 1
  have hc : Fintype.card A = n+1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let e := ordering σ hs a hc
  let E : (A → I) ≃ (Fin (n+1) → I) := Equiv.arrowCongr e.symm (Equiv.refl I)
  rw [hc]
  refine (E.hasSum_iff.mpr (loop_rotate hu hn n)).congr_fun fun x => ?_
  change (∏ i, matrixEntry U (x (σ i)) (x i)) =
    ∏ j, matrixEntry U (x (e (finRotate _ j))) (x (e j))
  rw [← Equiv.prod_comp e (fun i => matrixEntry U (x (σ i)) (x i))]
  simp only [e,ordering_step]

def partition (I : Type) : (A → I) ≃ (∀ c : Cycles σ, Rows σ c → I) where
  toFun x _ i := x i.val
  invFun := glue σ
  left_inv _ := rfl
  right_inv _ := funext fun c => funext (glue_on σ _ c)

def many (V : Cycles σ → Operator p I) (x : A → I) : ℂ_[p] :=
  ∏ i, matrixEntry (V (cycleId σ i)) (x (σ i)) (x i)

theorem traces (V : Cycles σ → Operator p I) (hu : ∀ c, IsNuclear (V c)) (hn : ∀ c, ‖V c‖ ≤ 1) :
    HasSum (many σ V) (∏ c, nuclearTrace ((V c)^Fintype.card (Rows σ c))) := by
  have h (c : Cycles σ) :
      HasSum (loop (cyclePerm σ c) (V c)) (nuclearTrace ((V c)^Fintype.card (Rows σ c))) := by
    let _ := cycle_nonempty σ c
    exact single_loop _ (cycle_reaches σ c) (hu c) (hn c)
  have he (c : Cycles σ) (x : Rows σ c → I) : ‖loop (cyclePerm σ c) (V c) x‖ ≤ 1 := by
    rw [loop,norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
      (elem_le _ _ _).trans ((rowSup_le_norm _ _).trans (hn c))
  refine ((partition σ I).hasSum_iff.mpr (sums_pi h he)).congr_fun fun x => ?_
  rw [many,← Fintype.prod_fiberwise (cycleId σ)]
  refine prod_congr rfl fun c _ => prod_congr rfl fun i _ => ?_
  rw [i.property]
  rfl

theorem signed_traces {B : Type} [Fintype B] (V : Finset B → Operator p I)
    (hu : ∀ m, IsNuclear (V m)) (hn : ∀ m, ‖V m‖ ≤ 1) :
    (∑ M : Cycles σ → Finset B, (∏ c, (-1:ℂ_[p]) ^ (M c).card) *
      ∑' x, many σ (fun z => V (M z)) x) =
    ∏ c, ∑ m : Finset B, (-1:ℂ_[p]) ^ m.card *
      nuclearTrace ((V m)^Fintype.card (Rows σ c)) := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun M _ => by
    rw [(traces σ (fun z => V (M z)) (fun _ => hu _) (fun _ => hn _)).tsum_eq,prod_mul_distrib]

end Fruit.Loops
end
end
