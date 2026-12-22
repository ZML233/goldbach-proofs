import Conjectures.Goldbach.DswStepPerturbedSawinSum.Tensor
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Transitions
import Mathlib
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Coordinates

/- SilentFactors -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Finset Dwork
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A E J : Type}
variable {τ π : Equiv.Perm J} {q r : ℂ_[p]} {a b : J → ℂ_[p]}
variable {S T : Operator p E J}

/- The branch on the right acts first. The affine substitution order is reversed. -/
def offset (τ : Equiv.Perm J) (q : ℂ_[p]) (a b : J → ℂ_[p]) (j : J) :=
  q * b (τ j) + a j

theorem offset_bound (τ : Equiv.Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hb : ∀ j, ‖b j‖ ≤ 1) (j : J) : ‖offset τ q a b j‖ ≤ 1 := by
  refine (PadicComplex.isNonarchimedean p _ _).trans (max_le ?_ (ha j))
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans (hb _)

theorem scalar_bound (hr : ‖r‖ ≤ 1) (hq : ‖q‖ ≤ 1) : ‖r * q‖ ≤ 1 :=
  (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hr).trans hq)

theorem Semilinear.comp (hs : Semilinear S π r b) (ht : Semilinear T τ q a) :
    Semilinear (S.comp T) (π * τ) (r * q) (offset τ q a b) := by
  intro j x
  change S (T (mulVar j x)) = (r * q) • mulVar (π (τ j)) (S (T x)) +
    (q * b (τ j) + a j) • S (T x)
  rw [ht j,map_add,map_smul,map_smul,hs (τ j),smul_add,smul_smul,smul_smul,
    mul_comm q r,add_assoc,add_smul]

theorem Semilinear.identity :
    Semilinear (1 : Operator p E J) 1 1 0 := by
  intro j x
  simp

def iterateOffset (τ : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p]) : ℕ → J → ℂ_[p]
  | 0 => 0
  | n + 1 => offset (τ ^ n) (q ^ n) (iterateOffset τ q a n) a

theorem scalar_pow_bound (hq : ‖q‖ ≤ 1) (n : ℕ) : ‖q ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hq

theorem iterateOffset_bound (τ : Equiv.Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (n : ℕ) (j : J) : ‖iterateOffset τ q a n j‖ ≤ 1 := by
  induction n generalizing j with
  | zero => simp [iterateOffset]
  | succ n ih => exact offset_bound (τ ^ n) (scalar_pow_bound hq n) ih ha j

theorem Semilinear.pow (ht : Semilinear T τ q a) (n : ℕ) :
    Semilinear (T ^ n) (τ ^ n) (q ^ n) (iterateOffset τ q a n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,pow_zero,iterateOffset]
    exact Semilinear.identity
  | succ n ih =>
    rw [pow_succ',pow_succ' τ,pow_succ' q,iterateOffset]
    exact ht.comp ih

theorem Fixed.iterate {v : J → ℂ_[p]} (hf : Fixed τ q a v) (n : ℕ) :
    Fixed (τ ^ n) (q ^ n) (iterateOffset τ q a n) v := by
  induction n with
  | zero => intro j; simp [iterateOffset]
  | succ n ih =>
    intro j
    rw [pow_succ' τ,pow_succ q,iterateOffset,offset,Equiv.Perm.mul_apply]
    calc
      v j = q ^ n * (q * v (τ ((τ ^ n) j)) + a ((τ ^ n) j)) + iterateOffset τ q a n j := by
        rw [← hf ((τ ^ n) j)]
        exact ih j
      _ = _ := by ring

variable [Fintype A] [Fintype J]

abbrev AllIndex (A E J : Type) := (A → E) × ((A × J) →₀ ℕ)

def Factors (σ : Equiv.Perm A) (T : A → Operator p E J)
    (W : Operator p (A → E) (A × J)) : Prop :=
  ∀ x y : AllIndex A E J, matrixEntry W y x =
    ∏ i, matrixEntry (T i) (configurations A E J y (σ i)) (configurations A E J x i)

variable {σ ρ : Equiv.Perm A} {L M : A → Operator p E J}
variable {X Y : Operator p (A → E) (A × J)}

theorem Factors.unique (hx : Factors σ L X) (hy : Factors σ L Y) : X = Y := by
  apply ext_basis
  intro e m
  apply WeightedC0.ext
  intro y
  exact (hx (e,m) y).trans (hy (e,m) y).symm

theorem Factors.of_basis [Fintype E] (h : ∀ (e : A → E) m, X (basis p e m) =
    rowProduct (B := fun _ => E) σ
      (fun i => L i (basis p (e i) (rowExp (Equiv.refl A) m i)))) :
    Factors σ L X := by
  rintro ⟨e,m⟩ ⟨f,n⟩
  change X (basis p e m) (f,n) = _
  rw [h]
  rfl

omit [Fintype A] [Fintype J] in
theorem entry_hasSum (S T : Operator p E J) (z x : E × (J →₀ ℕ)) :
    HasSum (fun y => matrixEntry S z y * matrixEntry T y x) (matrixEntry (S.comp T) z x) := by
  rw [matrixEntry_comp]
  have h : Summable (fun y => matrixEntry S z y * matrixEntry T y x) :=
    summable_matrixEntry_mul S (T (basis p x.1 x.2)) z
  exact h.hasSum

/- Tensor multiplication contracts every intermediate row exactly once, including
   all Tate exponents. Only unconditional summability in the coefficient field is used. -/
set_option maxHeartbeats 800000 in
theorem Factors.comp (hy : Factors ρ M Y) (hx : Factors σ L X) :
    Factors (ρ * σ) (fun i => (M (σ i)).comp (L i)) (Y.comp X) := by
  intro x z
  let C := configurations A E J
  let D := C.trans (Equiv.arrowCongr σ.symm (Equiv.refl (E × (J →₀ ℕ))))
  have h := family_product (fun i => entry_hasSum (M (σ i)) (L i) (C z (ρ (σ i))) (C x i))
  rw [matrixEntry_comp]
  refine HasSum.tsum_eq ((D.hasSum_iff.mpr h).congr_fun fun y => ?_)
  rw [hy y z,hx x y,← Equiv.prod_comp σ (fun i => matrixEntry (M i)
    (configurations A E J z (ρ i)) (configurations A E J y i))]
  change (∏ i, matrixEntry (M (σ i)) (C z (ρ (σ i))) (C y (σ i))) *
    (∏ i, matrixEntry (L i) (C y (σ i)) (C x i)) =
    ∏ i, matrixEntry (M (σ i)) (C z (ρ (σ i))) (C y (σ i)) *
      matrixEntry (L i) (C y (σ i)) (C x i)
  rw [prod_mul_distrib]

theorem Factors.one : Factors (1 : Equiv.Perm A) (fun _ => (1 : Operator p E J)) 1 := by
  intro x y
  have h {I : Type} (i j : I) :
      matrixEntry (1 : WeightedC0 p I (fun _ => PosReal.one) →L[ℂ_[p]]
        WeightedC0 p I (fun _ => PosReal.one)) i j =
        if i = j then (1 : ℂ_[p]) else 0 := by
    change WeightedC0.single (w := fun _ => PosReal.one) j 1 i = _
    exact WeightedC0.single_apply _ _ _
  simp only [h,Equiv.Perm.one_apply]
  by_cases he : y = x
  · simp [he]
  rw [ite_eq_right he]
  have hne := (configurations A E J).injective.ne he
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext hne)
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

def orbitMaps (σ : Equiv.Perm A) (L : A → Operator p E J) : ℕ → A → Operator p E J
  | 0 => fun _ => 1
  | n + 1 => fun i => (L ((σ ^ n) i)).comp (orbitMaps σ L n i)

omit [Fintype A] [Fintype J] in
theorem orbitMaps_var (h : ∀ i, Semilinear (L i) τ q a) (σ : Equiv.Perm A) (n : ℕ)
    (i : A) : Semilinear (orbitMaps σ L n i) (τ ^ n) (q ^ n) (iterateOffset τ q a n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,iterateOffset,orbitMaps]
    exact Semilinear.identity
  | succ n ih =>
    rw [pow_succ',pow_succ' q,iterateOffset,orbitMaps]
    exact (h _).comp ih

theorem Factors.orbit (hx : Factors σ L X) (n : ℕ) :
    Factors (σ ^ n) (orbitMaps σ L n) (X ^ n) := by
  induction n with
  | zero => rw [pow_zero,orbitMaps,pow_zero]; exact Factors.one
  | succ n ih =>
    rw [pow_succ',orbitMaps,pow_succ' X]
    exact hx.comp ih

theorem Factors.pow (hx : Factors 1 L X) (n : ℕ) :
    Factors 1 (fun i => L i ^ n) (X ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Factors.one (p := p) (A := A) (E := E) (J := J))
  | succ n ih =>
    have h := hx.comp ih
    rw [one_mul] at h
    simp only [pow_succ']
    exact h

end Fruit.Silent.Tate
end
end

/- SilentRows -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A E J : Type} [Fintype A] [Fintype E] [Fintype J]
variable {σ ρ : Equiv.Perm A} {τ π : Equiv.Perm J}
variable {q r : ℂ_[p]} {a b : J → ℂ_[p]} {L M : A → Operator p E J}

/- Independent parameters retain the full matrix factorization. -/
def apart (σ : Equiv.Perm A) (τ : Equiv.Perm J)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (L : A → Operator p E J) :
    Operator p (A → E) (A × J) :=
  branch (Equiv.prodCongr σ τ) hq (a := a ∘ Prod.snd) (fun j => ha j.2)
    (productColumns (B := fun _ => E) σ (fun i e => L i (basis p e 0)))

theorem apart_factors (σ : Equiv.Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hl : ∀ i, Semilinear (L i) τ q a) : Factors σ L (apart σ τ hq ha L) := by
  apply Factors.of_basis
  intro e m
  exact Rank.Multi.product_basis (B := fun _ => E) σ τ L hl hq ha e m

theorem apart_diagonal (σ : Equiv.Perm A) (τ : Equiv.Perm J)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (L : A → Operator p E J)
    (x : Coeffs p (A → E) (A × J)) :
    diagonal (apart σ τ hq ha L x) = common σ τ hq ha L (diagonal x) := by
  have h0 (e : A → E) : diagonal (apart σ τ hq ha L (basis p e 0)) =
      common σ τ hq ha L (basis p e 0) := by
    simp only [apart,common,branch_constant]
  have h1 : Semilinear (apart σ τ hq ha L) (Equiv.prodCongr σ τ) q (a ∘ Prod.snd) :=
    branch_semilinear _ _ _ _
  have h2 : Semilinear (common σ τ hq ha L) τ q a := branch_semilinear _ _ _ _
  exact DFunLike.congr_fun (intertwine h1 h2 h0) x

theorem common_var (σ : Equiv.Perm A) (τ : Equiv.Perm J)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (L : A → Operator p E J) :
    Semilinear (common σ τ hq ha L) τ q a :=
  branch_semilinear _ _ _ _

theorem common_one :
    common (1 : Equiv.Perm A) (1 : Equiv.Perm J)
      (q := (1 : ℂ_[p])) (a := 0) (by simp) (by simp)
      (fun _ => (1 : Operator p E J)) = 1 := by
  let L : A → Operator p E J := fun _ => 1
  have hv : ∀ j : J, ‖(0 : J → ℂ_[p]) j‖ ≤ 1 := by simp
  have hq : ‖(1 : ℂ_[p])‖ ≤ 1 := by simp
  have he : apart 1 1 hq hv L = 1 :=
    (apart_factors 1 hq hv (L := L) (fun _ => Semilinear.identity)).unique Factors.one
  apply semilinear_ext (common_var _ _ _ _ _) Semilinear.identity
  intro e
  have h := apart_diagonal 1 1 hq hv L (basis p e 0)
  rw [he] at h
  simpa only [diagonal,rename_basis,Finsupp.mapDomain_zero,one_apply_eq_self,L] using h.symm

theorem common_comp (ρ σ : Equiv.Perm A)
    (hr : ‖r‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) (hm : ∀ i, Semilinear (M i) π r b)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hl : ∀ i, Semilinear (L i) τ q a) :
    (common ρ π hr hb M).comp (common σ τ hq ha L) =
      common (ρ * σ) (π * τ) (scalar_bound hr hq) (offset_bound τ hq ha hb)
        (fun i => (M (σ i)).comp (L i)) := by
  let N (i) := (M (σ i)).comp (L i)
  have hn (i) : Semilinear (N i) (π * τ) (r * q) (offset τ q a b) := (hm _).comp (hl _)
  have he := ((apart_factors ρ hr hb hm).comp (apart_factors σ hq ha hl)).unique
    (apart_factors (ρ * σ) (scalar_bound hr hq) (offset_bound τ hq ha hb) hn)
  apply semilinear_ext
    ((common_var ρ π hr hb M).comp (common_var σ τ hq ha L)) (common_var _ _ _ _ _)
  intro e
  have h := congrArg (fun X : Operator p (A → E) (A × J) => diagonal (X (basis p e 0))) he
  simp only [ContinuousLinearMap.comp_apply,apart_diagonal] at h
  rw [show diagonal (basis p e (0 : (A × J) →₀ ℕ)) = basis p e 0 by
    simp [diagonal]] at h
  exact h

theorem common_pow (σ : Equiv.Perm A)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hl : ∀ i, Semilinear (L i) τ q a) (n : ℕ) :
    (common σ τ hq ha L) ^ n =
      common (σ ^ n) (τ ^ n) (scalar_pow_bound hq n) (iterateOffset_bound τ hq ha n)
        (orbitMaps σ L n) := by
  have he := ((apart_factors σ hq ha hl).orbit n).unique
    (apart_factors (σ ^ n) (scalar_pow_bound hq n) (iterateOffset_bound τ hq ha n)
      (orbitMaps_var hl σ n))
  have hd (k : ℕ) (x : Coeffs p (A → E) (A × J)) :
      diagonal ((apart σ τ hq ha L ^ k) x) = (common σ τ hq ha L ^ k) (diagonal x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ' (common σ τ hq ha L)]
      change diagonal (apart σ τ hq ha L ((apart σ τ hq ha L ^ k) x)) =
        common σ τ hq ha L ((common σ τ hq ha L ^ k) (diagonal x))
      rw [apart_diagonal,ih]
  apply semilinear_ext ((common_var σ τ hq ha L).pow n) (common_var _ _ _ _ _)
  intro e
  have h := hd n (basis p e 0)
  rw [he,apart_diagonal,show diagonal (basis p e (0 : (A × J) →₀ ℕ)) = basis p e 0 by
    simp [diagonal]] at h
  exact h.symm

def reorder (σ : Equiv.Perm A) : Operator p (A → E) J :=
  labels (fun e => some (e ∘ σ.symm))

omit [Fintype A] [Fintype E] [Fintype J] in
theorem reorder_basis (σ : Equiv.Perm A) (e : A → E) (m : J →₀ ℕ) :
    reorder σ (basis p e m) = basis p (e ∘ σ.symm) m := by
  rw [reorder,labels_basis]
  rfl

theorem common_perm (σ : Equiv.Perm A) :
    common σ (1 : Equiv.Perm J) (q := (1 : ℂ_[p])) (a := 0) (by simp) (by simp)
      (fun _ => (1 : Operator p E J)) = reorder σ := by
  apply semilinear_ext (common_var _ _ _ _ _)
  · intro j x
    simp [reorder,labels_var]
  intro e
  rw [reorder_basis,common,branch_constant]
  have hp : productColumns (B := fun _ => E) σ
      (fun _ x => (1 : Operator p E J) (basis p x 0)) e =
        basis p (e ∘ σ.symm) 0 := by
    apply WeightedC0.ext
    rintro ⟨f,m⟩
    change (∏ i, basis p (e i) 0 (f (σ i),rowExp σ m i)) = _
    rw [basis_apply]
    by_cases h : f = e ∘ σ.symm ∧ m = 0
    · obtain ⟨rfl,rfl⟩ := h
      have hz (i : A) : rowExp σ (0 : (A × J) →₀ ℕ) i = 0 := by ext; simp [rowExp]
      simp [basis_apply,hz]
    rw [ite_eq_right h]
    by_contra hn
    have hi (i : A) : f (σ i) = e i ∧ rowExp σ m i = 0 := by
      by_contra hc
      exact (prod_ne_zero_iff.mp hn i (mem_univ i)) (by rw [basis_apply,ite_eq_right hc])
    apply h
    constructor
    · funext i
      simpa using (hi (σ.symm i)).1
    · apply (rowExp σ).injective
      funext i
      simp [(hi i).2,show rowExp σ (0 : (A × J) →₀ ℕ) i = 0 by ext; simp [rowExp]]
  rw [hp,diagonal,rename_basis,Finsupp.mapDomain_zero]

omit [Fintype A] [Fintype E] [Fintype J] in
theorem reorder_comp (ρ σ : Equiv.Perm A) :
    (reorder ρ : Operator p (A → E) J).comp (reorder σ) = reorder (ρ * σ) := by
  apply ext_basis
  intro e m
  rw [ContinuousLinearMap.comp_apply,reorder_basis,reorder_basis,reorder_basis]
  rfl

theorem reorder_common (ρ σ : Equiv.Perm A)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hl : ∀ i, Semilinear (L i) τ q a) :
    (reorder ρ).comp (common σ τ hq ha L) = common (ρ * σ) τ hq ha L := by
  have h := common_comp ρ σ (r := (1 : ℂ_[p])) (b := 0) (π := 1)
    (M := fun _ => 1) (by simp) (by simp) (fun _ => Semilinear.identity) hq ha hl
  have ho : offset τ q a 0 = a := by ext; simp [offset]
  have hid (Y : Operator p E J) : (1 : Operator p E J).comp Y = Y := rfl
  simpa only [common_perm,one_mul,ho,hid] using h

theorem common_reorder (ρ σ : Equiv.Perm A)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hl : ∀ i, Semilinear (L i) τ q a) :
    (common ρ τ hq ha L).comp (reorder σ) =
      common (ρ * σ) τ hq ha (fun i => L (σ i)) := by
  have h := common_comp ρ σ hq ha hl (q := (1 : ℂ_[p])) (a := 0) (τ := 1)
    (L := fun _ => 1) (by simp) (by simp) (fun _ => Semilinear.identity)
  have ho : offset 1 1 0 a = a := by ext; simp [offset]
  have hid (Y : Operator p E J) : Y.comp (1 : Operator p E J) = Y := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  simpa only [common_perm,mul_one,ho,hid] using h

theorem common_uniform_pow (σ : Equiv.Perm A) {T : Operator p E J}
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (ht : Semilinear T τ q a) (n : ℕ) :
    (common σ τ hq ha (fun _ => T)) ^ n =
      common (σ ^ n) (τ ^ n) (scalar_pow_bound hq n) (iterateOffset_bound τ hq ha n)
        (fun _ => T ^ n) := by
  have he : orbitMaps σ (fun _ => T) n = (fun _ => T ^ n) := by
    induction n with
    | zero => simp [orbitMaps]
    | succ n ih =>
      rw [orbitMaps,ih,pow_succ']
      rfl
  rw [common_pow σ hq ha (fun _ => ht),he]

end Fruit.Silent.Tate
end
end

/- SilentCrossBase -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A E F G H J : Type}

abbrev RowMap (p : ℕ) [Fact p.Prime] (E F J : Type) :=
  Coeffs p E J →L[ℂ_[p]] Coeffs p F J

def Semimap (L : RowMap p E F J) (π : Equiv.Perm J) (q : ℂ_[p]) (a : J → ℂ_[p]) : Prop :=
  ∀ j x, L (mulVar j x) = q • mulVar (π j) (L x) + a j • L x

variable {π : Equiv.Perm J} {q : ℂ_[p]} {a : J → ℂ_[p]}

theorem semimap_ext {L M : RowMap p E F J} (hl : Semimap L π q a) (hm : Semimap M π q a)
    (h : ∀ e, L (basis p e 0) = M (basis p e 0)) : L = M := by
  apply ext_basis
  intro e m
  induction m using steps with
  | hz => exact h e
  | hs m j ih =>
    rw [← shift_basis]
    change L (mulVar j (basis p e m)) = M (mulVar j (basis p e m))
    rw [hl j,hm j,ih]

theorem labels_diagonal (g : E → Option F) (x : Coeffs p E (A × J)) :
    labels g (diagonal x) = diagonal (labels g x) := by
  have h : (labels g).comp diagonal =
      (diagonal.comp (labels g) : Coeffs p E (A × J) →L[ℂ_[p]] Coeffs p F J) := by
    apply ext_basis
    intro e m
    simp only [diagonal,ContinuousLinearMap.comp_apply,labels_basis,rename_basis]
    cases g e <;> simp
  exact DFunLike.congr_fun h x

namespace Inclusion
variable (s : Inclusion E H) (t : Inclusion F H)

theorem injective : Function.Injective s.put := by
  intro i j hij
  exact Option.some.inj (by rw [← s.cancel i,← s.cancel j,hij])

def words (s : Inclusion E H) (A : Type) : Inclusion (A → E) (A → H) where
  put x := s.put ∘ x
  get := Function.partialInv (fun x => s.put ∘ x)
  cancel := Function.partialInv_left (by
    intro x y h
    exact funext fun i => s.injective (congrFun h i))

def push (s : Inclusion E H) : RowMap p E H J := labels (some ∘ s.put)

theorem push_injective : Function.Injective (s.push : RowMap p E H J) :=
  Function.LeftInverse.injective (g := labels s.get) s.cancels

theorem push_basis (e : E) (m : J →₀ ℕ) : s.push (basis p e m) = basis p (s.put e) m := by
  rw [push,labels_basis]
  rfl

theorem push_at (x : Coeffs p E J) (e : E) (n : J →₀ ℕ) : s.push x (s.put e,n) = x (e,n) := by
  have h : (WeightedC0.coordCLM (s.put e,n)).comp (s.push : RowMap p E H J) =
      WeightedC0.coordCLM (e,n) := by
    apply ext_basis
    intro f m
    simp only [ContinuousLinearMap.comp_apply,push_basis,WeightedC0.coordCLM_apply,
      basis_apply,s.injective.eq_iff]
  exact DFunLike.congr_fun h x

theorem push_outside (x : Coeffs p E J) (u : H) (hu : ∀ e, u ≠ s.put e) (n : J →₀ ℕ) :
    s.push x (u,n) = 0 := by
  have h : (WeightedC0.coordCLM (u,n)).comp (s.push : RowMap p E H J) = 0 := by
    apply ext_basis
    intro f m
    simp [push_basis,basis_apply,hu]
  exact DFunLike.congr_fun h x

def liftMap (s : Inclusion E H) (t : Inclusion F H) (L : RowMap p E F J) : Operator p H J :=
  t.push.comp (L.comp (labels s.get))

theorem lift_push (L : RowMap p E F J) (x : Coeffs p E J) :
    s.liftMap t L (s.push x) = t.push (L x) := by
  change t.push (L (labels s.get (labels (some ∘ s.put) x))) = _
  rw [s.cancels]

theorem lift_var {L : RowMap p E F J} (hl : Semimap L π q a) :
    Semilinear (s.liftMap t L) π q a := by
  intro j x
  simp only [liftMap,push,ContinuousLinearMap.comp_apply,labels_var,hl j,map_add,map_smul]

theorem lift_bound {L : RowMap p E F J} (hl : ‖L‖ ≤ 1) : ‖s.liftMap t L‖ ≤ 1 :=
  compact_comp_bound (labels_bound _) (compact_comp_bound hl (labels_bound _))

theorem push_product [Fintype A] [Fintype J] [Fintype E] [Fintype H]
    (x : A → Coeffs p E J) :
    (s.words A).push (rowProduct (B := fun _ => E) (1 : Equiv.Perm A) x) =
      rowProduct (B := fun _ => H) (1 : Equiv.Perm A) (fun i => s.push (x i)) := by
  apply WeightedC0.ext
  rintro ⟨u,m⟩
  by_cases hu : ∀ i, ∃ e, u i = s.put e
  · choose e he using hu
    have heq : u = (s.words A).put e := funext he
    rw [heq,push_at]
    change (∏ i, x i (e i,rowExp (1 : Equiv.Perm A) m i)) =
      ∏ i, s.push (x i) (s.put (e i),rowExp (1 : Equiv.Perm A) m i)
    simp only [push_at]
  obtain ⟨i,hi⟩ := not_forall.mp hu
  have hn (e) : u i ≠ s.put e := fun he => hi ⟨e,he⟩
  have ho (e) : u ≠ (s.words A).put e := fun he => hn (e i) (congrFun he i)
  rw [push_outside _ _ _ ho]
  change 0 = ∏ k, s.push (x k) (u k,rowExp (1 : Equiv.Perm A) m k)
  exact (prod_eq_zero (mem_univ i) (s.push_outside _ _ hn _)).symm

end Inclusion

variable [Fintype A] [Fintype E] [Fintype F] [Fintype H] [Fintype J]

/- A single ambient alphabet is used only to realize a rectangular operator.
   The intrinsic constant columns below determine the result uniquely. -/
def cross (A : Type) [Fintype A] (π : Equiv.Perm J) (hq : ‖q‖ ≤ 1)
    (ha : ∀ j, ‖a j‖ ≤ 1) (L : RowMap p E F J) : RowMap p (A → E) (A → F) J :=
  let s := lowerPart E F
  let t := upperPart E F
  (labels (t.words A).get).comp
    ((common 1 π hq ha (fun _ => s.liftMap t L)).comp (s.words A).push)

variable (A π) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)

theorem cross_var (L : RowMap p E F J) : Semimap (cross A π hq ha L) π q a := by
  intro j x
  let T := common (1 : Equiv.Perm A) π hq ha
    (fun _ => (lowerPart E F).liftMap (upperPart E F) L)
  have ht : Semilinear T π q a := branch_semilinear _ _ _ _
  change labels ((upperPart E F).words A).get
    (T (((lowerPart E F).words A).push (mulVar j x))) = _
  unfold Inclusion.push
  rw [labels_var,ht j,map_add,map_smul,map_smul,labels_var]
  rfl

theorem common_lift_constant (s : Inclusion E H) (t : Inclusion F H) (L : RowMap p E F J)
    (e : A → E) :
    common 1 π hq ha (fun _ : A => s.liftMap t L) ((s.words A).push (basis p e 0)) =
      (t.words A).push (diagonal (rowProduct (B := fun _ => F) (1 : Equiv.Perm A)
        (fun i => L (basis p (e i) 0)))) := by
  rw [Inclusion.push_basis,common,branch_constant]
  unfold Inclusion.push
  rw [labels_diagonal]
  change diagonal (rowProduct (B := fun _ => H) (1 : Equiv.Perm A)
    (fun i => s.liftMap t L (basis p (s.put (e i)) 0))) =
    diagonal ((t.words A).push (rowProduct (B := fun _ => F) (1 : Equiv.Perm A)
      (fun i => L (basis p (e i) 0))))
  rw [t.push_product]
  simp only [← s.push_basis,s.lift_push]

theorem cross_constant (L : RowMap p E F J) (e : A → E) :
    cross A π hq ha L (basis p e 0) =
      diagonal (rowProduct (B := fun _ => F) (1 : Equiv.Perm A)
        (fun i => L (basis p (e i) 0))) := by
  let s := lowerPart E F
  let t := upperPart E F
  change labels (t.words A).get
    (common 1 π hq ha (fun _ : A => s.liftMap t L) ((s.words A).push (basis p e 0))) = _
  rw [common_lift_constant]
  exact (t.words A).cancels _

theorem cross_common (L : Operator p E J) :
    cross A π hq ha L = common 1 π hq ha (fun _ : A => L) := by
  have h : Semimap (common 1 π hq ha (fun _ : A => L)) π q a := branch_semilinear _ _ _ _
  apply semimap_ext (cross_var A π hq ha L) h
  intro e
  rw [cross_constant,common,branch_constant]
  rfl

theorem cross_push (s : Inclusion E H) (t : Inclusion F H) (L : RowMap p E F J) :
    (t.words A).push.comp (cross A π hq ha L) =
      (common 1 π hq ha (fun _ : A => s.liftMap t L)).comp (s.words A).push := by
  have ht := cross_var A π hq ha L
  have hg : Semilinear (common 1 π hq ha (fun _ : A => s.liftMap t L)) π q a :=
    branch_semilinear _ _ _ _
  apply semimap_ext (π := π) (q := q) (a := a)
  · intro j x
    simp only [Inclusion.push,ContinuousLinearMap.comp_apply,ht j,map_add,map_smul,labels_var]
  · intro j x
    simp only [Inclusion.push,ContinuousLinearMap.comp_apply,labels_var,hg j]
  intro e
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,cross_constant,
    common_lift_constant]

theorem cross_push_apply (s : Inclusion E H) (t : Inclusion F H) (L : RowMap p E F J)
    (x : Coeffs p (A → E) J) :
    (t.words A).push (cross A π hq ha L x) =
      common 1 π hq ha (fun _ : A => s.liftMap t L) ((s.words A).push x) :=
  DFunLike.congr_fun (cross_push A π hq ha s t L) x

theorem branch_norm {C : E → Coeffs p E J} (hc : ∀ e, ‖C e‖ ≤ 1) :
    ‖branch π hq ha C‖ ≤ 1 := by
  have h : ‖linearBranch π hq C‖ ≤ ‖C‖ :=
    WeightedC0.norm_mkCLM_le _ _ _ _
  exact compact_comp_bound (h.trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hc))
    (translate_norm ha)

theorem product_norm (σ : Equiv.Perm A) {x : A → Coeffs p E J} (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖rowProduct (B := fun _ => E) σ x‖ ≤ 1 := by
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  rintro ⟨f,m⟩
  rw [PosReal.one_val,mul_one]
  change ‖∏ i, x i (f (σ i),rowExp σ m i)‖ ≤ 1
  rw [norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  simpa only [PosReal.one_val,mul_one] using
    (WeightedC0.term_le_norm (x i) (f (σ i),rowExp σ m i)).trans (hx i)

theorem common_norm (σ : Equiv.Perm A) {T : A → Operator p E J} (ht : ∀ i, ‖T i‖ ≤ 1) :
    ‖common σ π hq ha T‖ ≤ 1 := by
  apply branch_norm
  intro e
  refine (diagonal.le_of_opNorm_le (rename_norm Prod.snd) _).trans ?_
  rw [one_mul]
  apply product_norm A σ
  intro i
  simpa using (T i).le_of_opNorm_le (ht i) (basis p (e i) (0 : J →₀ ℕ))

theorem cross_norm {L : RowMap p E F J} (hl : ‖L‖ ≤ 1) :
    ‖cross A π hq ha L‖ ≤ 1 := by
  exact compact_comp_bound (labels_bound _) (compact_comp_bound
    (common_norm A π hq ha 1 (fun _ : A => (lowerPart E F).lift_bound (upperPart E F) hl))
    (labels_bound _))

end Fruit.Silent.Tate
end
end

/- SilentCross -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A E F G H J : Type}
variable {π τ : Equiv.Perm J} {q r : ℂ_[p]} {a b : J → ℂ_[p]}

theorem Semimap.comp {L : RowMap p E F J} {M : RowMap p F G J}
    (hm : Semimap M π r b) (hl : Semimap L τ q a) :
    Semimap (M.comp L) (π * τ) (r * q) (offset τ q a b) := by
  intro j x
  change M (L (mulVar j x)) = (r * q) • mulVar (π (τ j)) (M (L x)) +
    (q * b (τ j) + a j) • M (L x)
  rw [hl j,map_add,map_smul,map_smul,hm (τ j),smul_add,smul_smul,smul_smul,
    mul_comm q r,add_assoc,add_smul]

def Inclusion.trans (s : Inclusion E F) (t : Inclusion F H) : Inclusion E H where
  put := t.put ∘ s.put
  get x := (t.get x).bind s.get
  cancel e := by simp [t.cancel,s.cancel]

theorem Inclusion.lift_comp (s : Inclusion E H) (t : Inclusion F H) (u : Inclusion G H)
    (M : RowMap p F G J) (L : RowMap p E F J) :
    (t.liftMap u M).comp (s.liftMap t L) = s.liftMap u (M.comp L) := by
  apply ContinuousLinearMap.ext
  intro x
  change t.liftMap u M (t.push (L (labels s.get x))) = _
  rw [t.lift_push]
  rfl

theorem Inclusion.push_reorder (s : Inclusion E H) (σ : Equiv.Perm A)
    (x : Coeffs p (A → E) J) :
    (s.words A).push (reorder σ x) = reorder σ ((s.words A).push x) := by
  have h : ((s.words A).push : RowMap p (A → E) (A → H) J).comp (reorder σ) =
      (reorder σ).comp (s.words A).push := by
    apply ext_basis
    intro e m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,reorder_basis,
      Inclusion.push_basis,Inclusion.push_basis,reorder_basis]
    rfl
  exact DFunLike.congr_fun h x

variable [Fintype A] [Fintype E] [Fintype F] [Fintype G] [Fintype J]

set_option maxHeartbeats 900000 in
theorem cross_comp (A : Type) [Fintype A] {M : RowMap p F G J} {L : RowMap p E F J}
    (hr : ‖r‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) (hm : Semimap M π r b)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hl : Semimap L τ q a) :
    (cross A π hr hb M).comp (cross A τ hq ha L) =
      cross A (π * τ) (scalar_bound hr hq) (offset_bound τ hq ha hb) (M.comp L) := by
  let s := lowerPart E (F ⊕ G)
  let t := (lowerPart F G).trans (upperPart E (F ⊕ G))
  let u := (upperPart F G).trans (upperPart E (F ⊕ G))
  have h := common_comp (1 : Equiv.Perm A) 1 hr hb (fun _ => t.lift_var u hm)
    hq ha (fun _ => s.lift_var t hl)
  simp only [one_mul,Inclusion.lift_comp] at h
  apply ContinuousLinearMap.ext
  intro x
  apply (u.words A).push_injective
  rw [ContinuousLinearMap.comp_apply,cross_push_apply A π hr hb t u,
    cross_push_apply A τ hq ha s t,cross_push_apply A (π * τ) _ _ s u]
  exact DFunLike.congr_fun h ((s.words A).push x)

theorem cross_reorder (σ : Equiv.Perm A) {L : RowMap p E F J}
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hl : Semimap L π q a) :
    (reorder σ).comp (cross A π hq ha L) = (cross A π hq ha L).comp (reorder σ) := by
  let s := lowerPart E F
  let t := upperPart E F
  have h1 := reorder_common σ 1 hq ha (fun _ => s.lift_var t hl)
  have h2 := common_reorder 1 σ hq ha (fun _ => s.lift_var t hl)
  rw [mul_one] at h1
  rw [one_mul] at h2
  apply ContinuousLinearMap.ext
  intro x
  apply (t.words A).push_injective
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,t.push_reorder,
    cross_push_apply A π hq ha s t,cross_push_apply A π hq ha s t,s.push_reorder]
  exact DFunLike.congr_fun (h1.trans h2.symm) ((s.words A).push x)

def Noninc (w : E → ℕ) (u : F → ℕ) (L : RowMap p E F J) : Prop :=
  ∀ e (m : J →₀ ℕ) f (n : J →₀ ℕ), w e + m.degree < u f + n.degree → L (basis p e m) (f,n) = 0

def sumWeight (A : Type) [Fintype A] (w : E → ℕ) (e : A → E) : ℕ := ∑ i, w (e i)

omit [Fintype E] [Fintype F] [Fintype J] in
theorem noninc_of_constants {L : RowMap p E F J} (hl : Semimap L π q a)
    {w : E → ℕ} {u : F → ℕ}
    (h : ∀ e f (n : J →₀ ℕ), w e < u f + n.degree → L (basis p e 0) (f,n) = 0) :
    Noninc w u L := by
  intro e m
  induction m using steps with
  | hz => simpa using h e
  | hs m j ih =>
    intro f n hn
    rw [map_add,Finsupp.degree_single] at hn
    have hm : L (basis p e m) (f,n) = 0 := ih f n (by omega)
    rw [← shift_basis]
    change L (mulVar j (basis p e m)) (f,n) = 0
    rw [hl j,WeightedC0.add_apply,WeightedC0.smul_apply,WeightedC0.smul_apply,hm,
      mul_zero,add_zero,mulVar,shift_coeff]
    split
    next hle =>
      have he := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add,Finsupp.degree_single] at he
      rw [ih f _ (by omega),mul_zero]
    next => exact mul_zero _

omit [Fintype A] [Fintype F] [Fintype J] in
theorem diagonal_noninc {x : Coeffs p F (A × J)} {f : F} {n : J →₀ ℕ}
    (h : ∀ m : (A × J) →₀ ℕ, m.degree = n.degree → x (f,m) = 0) :
    diagonal x (f,n) = 0 := by
  rw [apply_eq_tsum_matrixEntry]
  refine Eq.trans (tsum_congr (g := fun _ => (0 : ℂ_[p])) fun i => ?_) (by simp)
  rcases i with ⟨g,m⟩
  change diagonal (basis p g m) (f,n) * x (g,m) = 0
  rw [diagonal,rename_basis,basis_apply]
  split
  next he =>
    obtain ⟨rfl,rfl⟩ := he
    rw [h m (Finsupp.degree_mapDomain Prod.snd m).symm,mul_zero]
  next => exact zero_mul _

theorem cross_noninc (A : Type) [Fintype A] (π : Equiv.Perm J)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) {L : RowMap p E F J}
    {w : E → ℕ} {u : F → ℕ} (h : Noninc w u L) :
    Noninc (sumWeight A w) (sumWeight A u) (cross A π hq ha L) := by
  apply noninc_of_constants (cross_var _ _ _ _ _)
  intro e f n hlt
  rw [cross_constant]
  refine diagonal_noninc fun m hm => ?_
  let v := rowExp (1 : Equiv.Perm A) m
  change (∏ i, L (basis p (e i) 0) (f i,v i)) = 0
  by_contra hn
  have he (i : A) : u (f i) + (v i).degree ≤ w (e i) := by
    refine le_of_not_gt fun hi => prod_ne_zero_iff.mp hn i (mem_univ _) ?_
    exact h _ _ _ _ (by simpa using hi)
  have ht := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_add_distrib,show (∑ i, (v i).degree) = n.degree from
    (Rank.Multi.sum_degree 1 m).trans hm] at ht
  exact hlt.not_ge ht

end Fruit.Silent.Tate
end
end

/- ThinOrderedSaturation -/
section
noncomputable section

namespace Fruit.Thin.Ordered

section Branch

variable {R S M N U W : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup U] [Module S U] [AddCommGroup W] [Module S W]
    [Module.IsTorsionFree S W] {φ : R →+* S}
    {q : M →ₗ[R] N} (q' : U →ₗ[S] W) (f : M →ₛₗ[φ] U)

theorem branch_kernel (hφ : Function.Injective φ)
    (ht : ∀ x, q x = 0 → ∃ a : R, a ≠ 0 ∧ a • x = 0)
    {x : M} (hx : q x = 0) : q' (f x) = 0 := by
  obtain ⟨a,ha,hax⟩ := ht _ hx
  have hn : φ a ≠ 0 := by
    intro he
    exact ha (hφ (he.trans (map_zero φ).symm))
  have h := congrArg (fun z => q' (f z)) hax
  change q' (f (a • x)) = q' (f 0) at h
  rw [map_smulₛₗ, map_smul, map_zero, map_zero] at h
  exact (smul_eq_zero.mp h).resolve_left hn

/-- Descend one injective semilinear branch. No equivariant section is
required, and different branches may use different substitutions. -/
theorem descend_branch (hφ : Function.Injective φ)
    (hq : Function.Surjective q)
    (ht : ∀ x, q x = 0 → ∃ a : R, a ≠ 0 ∧ a • x = 0) :
    ∃! g : N →ₛₗ[φ] W, ∀ x, g (q x) = q' (f x) := by
  choose lift hl using hq
  have hsame (u v : M) (h : q u = q v) : q' (f u) = q' (f v) := by
    have he := branch_kernel q' f hφ ht (x := u-v) (by rw [map_sub, h, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at he
  let g : N →ₛₗ[φ] W := by
    refine ⟨⟨fun x => q' (f (lift x)), ?_⟩, ?_⟩
    · intro x y
      refine (hsame (lift (x+y)) (lift x + lift y) (by rw [hl, map_add, hl, hl])).trans ?_
      rw [map_add, map_add]
    · intro a x
      refine (hsame (lift (a • x)) (a • lift x) (by rw [hl, map_smul, hl])).trans ?_
      rw [map_smulₛₗ, map_smul]
  have hg (x : M) : g (q x) = q' (f x) := hsame _ _ (hl _)
  refine ⟨g,hg,?_⟩
  intro g' hg'
  apply LinearMap.ext
  intro y
  rw [← hl y]
  exact (hg' (lift y)).trans (hg (lift y)).symm

end Branch

section Mark

variable {r m d : ℕ}

/-- Among m distinct positions at least two belong to the second block. -/
theorem unmarked_pair (hd : d+1 < m) {a : Fin m → Fin r}
    (ha : Function.Injective a) :
    ∃ i j, i ≠ j ∧ d ≤ (a i).val ∧ d ≤ (a j).val := by
  let g : Fin m → Fin (d+1) := fun i => ⟨min d (a i).val, by omega⟩
  by_contra hn
  have hg : Function.Injective g := by
    intro i j he
    by_contra hij
    have hh : min d (a i).val = min d (a j).val := congrArg Fin.val he
    have hne : (a i).val ≠ (a j).val := fun h => hij (ha (Fin.ext h))
    exact hn ⟨i,j,hij,by omega,by omega⟩
  have hh := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin] at hh
  omega

variable {K V T I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup T] [Module K T]

/-- The generators of the saturation kernel are alternating in their
m selected positions. The second block acts trivially after projection. -/
theorem projected_kernel (h2 : (2 : K) ≠ 0) (hd : d+1 < m)
    (q : V →ₗ[K] T) (P : V →ₗ[K] V)
    (v : I → V) (a : I → Fin m → Fin r)
    (τ : Fin r → Fin r → V →ₗ[K] V)
    (ha : ∀ t, Function.Injective (a t))
    (hk : LinearMap.ker q ≤ Submodule.span K (Set.range v))
    (halt : ∀ t i j, i ≠ j → τ (a t i) (a t j) (v t) = -v t)
    (hs : ∀ i j : Fin r, d ≤ i.val → d ≤ j.val → ∀ y, P (τ i j y) = P y) :
    LinearMap.ker q ≤ LinearMap.ker P := by
  refine hk.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨t,rfl⟩
  obtain ⟨i,j,hij,hi,hj⟩ := unmarked_pair hd (ha t)
  have he := hs _ _ hi hj (v t)
  rw [halt _ _ _ hij, map_neg] at he
  have hz : (2:K) • P (v t) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp hz).resolve_left h2

end Mark
end Fruit.Thin.Ordered
end
end

/- ThinOrderedWords -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Words

variable {R : Type*} [CommRing R] {I J : Type*} [Fintype J]

abbrev Space (R I J : Type*) [Zero R] := (I → J) →₀ R

def word (R : Type*) [CommRing R] (w : I → J) : Space R I J :=
  Finsupp.single w 1

variable (v : J → R)

/-- Insert the single universal relation into one ordered position. -/
def relation (i : I) (w : I → J) : Space R I J :=
  ∑ a, v a • word R (Function.update w i a)

def relations (I : Type*) (v : J → R) : Submodule R (Space R I J) :=
  Submodule.span R {x | ∃ i w, x = relation v i w}

abbrev Ordinary (I : Type*) (v : J → R) := Space R I J ⧸ relations I v

theorem relation_mem (i : I) (w : I → J) : relation v i w ∈ relations I v :=
  Submodule.subset_span ⟨i,w,rfl⟩

variable (c : J)

/-- The correction subtracts a multiple of the relation only if the
current letter equals the chosen pivot. -/
def correction (i : I) : Module.End R (Space R I J) :=
  Finsupp.linearCombination R fun w => if w i = c then relation v i w else 0

theorem correction_word (i : I) (w : I → J) :
    correction v c i (word R w) = if w i = c then relation v i w else 0 := by
  rw [correction, word, Finsupp.linearCombination_single, one_smul]

theorem correction_mem (i : I) (x : Space R I J) :
    correction v c i x ∈ relations I v := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact (relations I v).add_mem hx hy
  | single w a =>
    have he : Finsupp.single w a = a • word R w := by
      rw [word, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [he,map_smul,correction_word]
    apply Submodule.smul_mem
    split
    · exact relation_mem _ _ _
    · exact zero_mem _

theorem correction_same (i : I) (w : I → J) :
    correction v c i (relation v i w) = v c • relation v i w := by
  rw [relation, map_sum, Finset.sum_eq_single c]
  · rw [map_smul, correction_word, Function.update_self, ite_eq_left rfl]
    simp only [relation, Function.update_idem]
  · intro a _ hac
    rw [map_smul, correction_word, Function.update_self, ite_eq_right hac, smul_zero]
  · simp

theorem correction_other {i j : I} (hij : i ≠ j) (w : I → J) :
    correction v c i (relation v j w) =
      if w i = c then ∑ a, v a • relation v j (Function.update w i a) else 0 := by
  rw [relation, map_sum]
  by_cases hw : w i = c
  · simp only [map_smul, correction_word, Function.update_of_ne hij, hw, ite_true,
      relation, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Function.update_comm hij.symm, smul_comm]
  · simp only [map_smul, correction_word, Function.update_of_ne hij, hw, ite_false,
      smul_zero, Finset.sum_const_zero]

def eliminate (i : I) : Module.End R (Space R I J) :=
  v c • LinearMap.id - correction v c i

theorem eliminate_apply (i : I) (x : Space R I J) :
    eliminate v c i x = v c • x - correction v c i x := rfl

/-- Clear one factor of the pivot in each listed position. -/
def sweep : List I → Module.End R (Space R I J)
  | [] => LinearMap.id
  | i :: l => (sweep l).comp (eliminate v c i)

theorem sweep_relation (l : List I) (j : I) (hj : j ∈ l) (w : I → J) :
    sweep v c l (relation v j w) = 0 := by
  induction l generalizing w with
  | nil => simp at hj
  | cons i l ih =>
    rw [sweep, LinearMap.comp_apply, eliminate_apply]
    by_cases h : i = j
    · subst i
      rw [correction_same, sub_self, map_zero]
    · have hj' := (List.mem_cons.mp hj).resolve_left (Ne.symm h)
      rw [map_sub, map_smul, ih hj', smul_zero, correction_other v c h]
      split
      · simp only [map_sum, map_smul, ih hj', smul_zero, Finset.sum_const_zero, sub_zero]
      · rw [map_zero, sub_zero]

theorem sweep_difference (l : List I) (x : Space R I J) :
    v c ^ l.length • x - sweep v c l x ∈ relations I v := by
  induction l generalizing x with
  | nil => rw [List.length_nil, pow_zero, one_smul,sweep,LinearMap.id_apply,sub_self]
           exact zero_mem _
  | cons i l ih =>
    have h := (relations I v).add_mem
      ((relations I v).smul_mem (v c ^ l.length) (correction_mem v c i x))
      (ih (eliminate v c i x))
    rw [List.length_cons, pow_succ, mul_smul, sweep, LinearMap.comp_apply]
    have he : correction v c i x + eliminate v c i x = v c • x := by
      rw [eliminate_apply]
      abel
    rw [← add_sub_assoc, ← smul_add, he] at h
    exact h

variable [Fintype I]

def chart (I : Type*) [Fintype I] (v : J → R) (c : J) :
    Module.End R (Space R I J) :=
  sweep v c (univ : Finset I).toList

theorem chart_relations : relations I v ≤ LinearMap.ker (chart I v c) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,w,rfl⟩
  exact LinearMap.mem_ker.mpr (sweep_relation v c _ i (by simp) w)

theorem chart_difference (x : Space R I J) :
    v c ^ Fintype.card I • x - chart I v c x ∈ relations I v := by
  simpa only [Finset.length_toList, Finset.card_univ, chart] using
    sweep_difference v c (univ : Finset I).toList x

abbrev Saturated (I : Type*) [Fintype I] (v : J → R) (c : J) :=
  ↥(LinearMap.range (chart I v c))

def augment (I : Type*) [Fintype I] (v : J → R) (c : J) :
    Ordinary I v →ₗ[R] Saturated I v c := by
  refine (relations I v).liftQ (R₂ := R) (M₂ := Saturated I v c) (τ₁₂ := RingHom.id R)
    (chart I v c).rangeRestrict ?_
  intro x hx
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  exact LinearMap.mem_ker.mp (chart_relations v c hx)

theorem augment_onto : Function.Surjective (augment I v c) := by
  intro y
  obtain ⟨x,hx⟩ := (chart I v c).surjective_rangeRestrict y
  exact ⟨(relations I v).mkQ x, hx⟩

theorem chart_annihilates (x : Ordinary I v) (hx : augment I v c x = 0) :
    v c ^ Fintype.card I • x = 0 := by
  obtain ⟨u,rfl⟩ := (relations I v).mkQ_surjective x
  have hu : chart I v c u = 0 := congrArg Subtype.val hx
  have hd := chart_difference v c u
  rw [hu, sub_zero] at hd
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hd

variable [IsDomain R]

/-- The kernel is precisely all torsion. In particular the choice of
a nonzero pivot does not affect the saturation. -/
theorem augment_kernel (hc : v c ≠ 0) (x : Ordinary I v) :
    augment I v c x = 0 ↔ ∃ a : R, a ≠ 0 ∧ a • x = 0 := by
  constructor
  · exact fun h => ⟨_,pow_ne_zero _ hc,chart_annihilates v c x h⟩
  · rintro ⟨a,ha,he⟩
    have h := congrArg (augment I v c) he
    rw [map_smul, map_zero] at h
    exact (smul_eq_zero.mp h).resolve_left ha

theorem all_charts (hc : v c ≠ 0) {x : Ordinary I v} (hx : augment I v c x = 0)
    (j : J) : v j ^ Fintype.card I • x = 0 :=
  chart_annihilates v j x (by
    obtain ⟨a,ha,he⟩ := (augment_kernel v c hc x).mp hx
    have h := congrArg (augment I v j) he
    rw [map_smul, map_zero] at h
    exact (smul_eq_zero.mp h).resolve_left ha)

theorem descend {S : Type*} [CommRing S] [IsDomain S]
    {φ : R →+* S} (hφ : Function.Injective φ) (hc : v c ≠ 0)
    (v' : J → S) (c' : J) (f : Ordinary I v →ₛₗ[φ] Ordinary I v') :
    ∃! g : Saturated I v c →ₛₗ[φ] Saturated I v' c',
      ∀ x, g (augment I v c x) = augment I v' c' (f x) :=
  descend_branch (R := R) (S := S) (φ := φ) (M := Ordinary I v) (U := Ordinary I v')
    (N := Saturated I v c) (W := Saturated I v' c') (q := augment I v c) (augment I v' c') f hφ (augment_onto v c)
    (fun x => (augment_kernel v c hc x).mp)

end Fruit.Thin.Ordered.Words
end

open Finset MvPolynomial Fruit.Rank
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Words

variable {R B I J : Type} [CommRing R]

abbrev Coeff (I J R : Type) [Zero R] := ((I → J) × (J →₀ ℕ)) →₀ R

/-- Rank word coordinates grouped by the ordered tuple of generators.
This works for the free positive layers as well as the zero layer. -/
def assemble (I J R : Type) [CommRing R] :
    Coeff I J R ≃ₗ[R] Space (MvPolynomial J R) I J :=
  (Finsupp.curryLinearEquiv R).trans
    (Finsupp.mapRange.linearEquiv (basisMonomials J R).repr.symm)

lemma assemble_unit (w : I → J) (u : J →₀ ℕ) :
    assemble I J R (Tate.unitVec R (w,u)) =
      monomial u (1 : R) • word (MvPolynomial J R) w := by
  change Finsupp.mapRange (basisMonomials J R).repr.symm
    (basisMonomials J R).repr.symm.map_zero (Finsupp.single (w,u) (1 : R)).curry = _
  rw [Finsupp.curry_single, Finsupp.mapRange_single, Module.Basis.repr_symm_single_one,
    word, Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

def insertRow (R : Type) [CommRing R] (i : I) (w : I → Option B) :
    (Line.Columns B →₀ R) →ₗ[R] Coeff I (Option B) R :=
  Finsupp.linearCombination R fun z => Tate.unitVec R (Function.update w i z.1, z.2)

variable [Fintype B]

lemma insert_diagonal (i : I) (w : I → Option B) (u : Line.Mon B) :
    assemble I (Option B) R
      (insertRow R i w (Line.diagonal B R (Tate.unitVec R ((),u)))) =
      monomial u (1 : R) • relation (X : Option B → MvPolynomial (Option B) R) i w := by
  rw [Line.diagonal_unit, map_sum, map_sum, relation, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [insertRow, Tate.lc_unit, assemble_unit, ← mul_smul]
  rw [show (X j : MvPolynomial (Option B) R) = monomial (Line.inc j) 1 from rfl]
  rw [monomial_mul_monomial, one_mul]

/-- These are precisely the relations obtained by inserting the actual
one-row presentation at a slot, with the other letters held fixed. -/
def rankRelations (I B R : Type) [CommRing R] [Fintype B] : Submodule R (Coeff I (Option B) R) :=
  Submodule.span R {x | ∃ i w u, x =
    insertRow R i w (Line.diagonal B R (Tate.unitVec R ((),u)))}

lemma rankRelations_mem (i : I) (w : I → Option B) (u : Line.Mon B) :
    monomial u (1 : R) • relation (R := MvPolynomial (Option B) R) X i w ∈
      (rankRelations I B R).map (assemble I (Option B) R).toLinearMap :=
  ⟨_,Submodule.subset_span ⟨i,w,u,rfl⟩,insert_diagonal i w u⟩

theorem rank_relations_eq :
    (rankRelations I B R).map (assemble I (Option B) R).toLinearMap =
      (relations I (X : Option B → MvPolynomial (Option B) R)).restrictScalars R := by
  apply le_antisymm
  · rw [rankRelations, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,w,u,rfl⟩,rfl⟩
    rw [LinearEquiv.coe_coe, insert_diagonal]
    exact (relations I (X : Option B → MvPolynomial (Option B) R)).smul_mem _ (relation_mem X i w)
  · let S := (rankRelations I B R).map (assemble I (Option B) R).toLinearMap
    intro x hx
    change x ∈ relations I (X : Option B → MvPolynomial (Option B) R) at hx
    suffices ∀ p : MvPolynomial (Option B) R, p • x ∈ S by simpa only [one_smul] using this 1
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,w,rfl⟩ := hx
      intro p
      have hp : p ∈ Submodule.span R (Set.range (basisMonomials (Option B) R)) := by
        rw [Module.Basis.span_eq]
        exact Submodule.mem_top
      induction hp using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u,rfl⟩ := hy
        exact rankRelations_mem i w u
      | zero => rw [zero_smul]; exact zero_mem _
      | add x y _ _ hx hy => rw [add_smul]; exact S.add_mem hx hy
      | smul a x _ hx => rw [smul_assoc]; exact S.smul_mem a hx
    | zero => intro p; rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => intro p; rw [smul_add]; exact S.add_mem (hx p) (hy p)
    | smul a x _ hx => intro p; rw [← mul_smul]; exact hx (p*a)

variable [Fintype I] [IsDomain R]

def saturatedRank (I B R : Type) [Fintype I] [Fintype B] [CommRing R] :
    Coeff I (Option B) R →ₗ[R] Space (MvPolynomial (Option B) R) I (Option B) :=
  ((chart I X none).restrictScalars R).comp (assemble I (Option B) R).toLinearMap

theorem rank_kernel (x : Coeff I (Option B) R) :
    saturatedRank I B R x = 0 ↔
      ∃ p : MvPolynomial (Option B) R, p ≠ 0 ∧
        (assemble I (Option B) R).symm (p • assemble I (Option B) R x) ∈
          rankRelations I B R := by
  let v : Option B → MvPolynomial (Option B) R := X
  let e := assemble I (Option B) R
  have hm (y : Space (MvPolynomial (Option B) R) I (Option B)) :
      e.symm y ∈ rankRelations I B R ↔ y ∈ relations I v := by
    change _ ↔ y ∈ (relations I v).restrictScalars R
    unfold v
    rw [← rank_relations_eq]
    constructor
    · exact fun h => ⟨_,h,e.apply_symm_apply y⟩
    · rintro ⟨u,hu,rfl⟩
      change e.symm (e u) ∈ rankRelations I B R
      rwa [e.symm_apply_apply]
  have hk := augment_kernel v none (X_ne_zero _) ((relations I v).mkQ (e x))
  have h0 : saturatedRank I B R x = 0 ↔ augment I v none ((relations I v).mkQ (e x)) = 0 :=
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [h0,hk]
  apply exists_congr
  intro p
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,← hm]

end Fruit.Thin.Ordered.Words
end
end

/- FiberShell -/
section
open Finset Dwork TgfqtShortProof
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Shell

variable {p : ℕ} [Fact p.Prime] {I : Type} {w : I → PosReal}

abbrev End (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) :=
  WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w

/-- A single Gaussian elimination step with a largest weighted pivot
is a contraction, even when the value group is dense. -/
def clear (i : I) (v : WeightedC0 p I w) : End p w :=
  ContinuousLinearMap.id ℂ_[p] _ -
    (WeightedC0.coordCLM i).smulRight ((v i)⁻¹ • v)

lemma clear_eval (i : I) (v x : WeightedC0 p I w) :
    clear i v x = x - (x i / v i) • v := by
  rw [div_eq_mul_inv,mul_smul]
  rfl

lemma clear_bound {i : I} {v : WeightedC0 p I w} (hn : v i ≠ 0)
    (hi : ‖v i‖ * (w i).val = ‖v‖) (x : WeightedC0 p I w) :
    ‖clear i v x‖ ≤ ‖x‖ := by
  rw [clear_eval,sub_eq_add_neg]
  refine (WeightedC0.norm_add_le_max _ _).trans (max_le le_rfl ?_)
  rw [norm_neg,norm_smul,norm_div,← hi,← mul_assoc,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
  exact WeightedC0.term_le_norm x i

theorem finite_retract (s : Finset I) (K : Submodule ℂ_[p] (WeightedC0 p I w))
    (hs : ∀ y ∈ K, ∀ i ∉ s, y i = 0) :
    ∃ S : End p w, (∀ x, ‖S x‖ ≤ ‖x‖) ∧ (∀ x, x - S x ∈ K) ∧ ∀ x ∈ K, S x = 0 := by
  induction s using Finset.strongInductionOn generalizing K
  rename_i s ih
  by_cases hz : ∀ v ∈ K, v = 0
  · refine ⟨ContinuousLinearMap.id ℂ_[p] _,fun _ => le_rfl,?_,hz⟩
    intro x
    rw [ContinuousLinearMap.id_apply,sub_self]
    exact K.zero_mem
  push Not at hz
  obtain ⟨v,hv,hne⟩ := hz
  obtain ⟨i,hi⟩ := WeightedC0.exists_eq_norm hne
  have hn : v i ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_mul] at hi
    exact hne (norm_eq_zero.mp hi.symm)
  have his : i ∈ s := Classical.byContradiction fun h => hn (hs _ hv i h)
  let U := K ⊓ (WeightedC0.coordCLM (p := p) (w := w) i).ker
  have hu : ∀ y ∈ U, ∀ j ∉ s.erase i, y j = 0 := by
    intro y hy j hj
    by_cases he : j = i
    · subst j
      exact hy.2
    exact hs _ hy.1 j (fun h => hj (mem_erase.mpr ⟨he,h⟩))
  obtain ⟨T,ht,hd,hk⟩ := ih (s.erase i) (erase_ssubset his) U hu
  refine ⟨T.comp (clear i v),fun x => (ht _).trans (clear_bound hn hi x),?_,?_⟩
  · intro x
    have he : x - clear i v x ∈ K := by
      rw [clear_eval,sub_sub_cancel]
      exact K.smul_mem _ hv
    rw [ContinuousLinearMap.comp_apply,← sub_add_sub_cancel x (clear i v x) (T (clear i v x))]
    exact K.add_mem he (hd _).1
  · intro x hx
    refine hk (clear i v x) ?_
    rw [clear_eval]
    refine ⟨K.sub_mem hx (K.smul_mem _ hv),?_⟩
    change (x - (x i / v i) • v) i = 0
    rw [WeightedC0.sub_apply,WeightedC0.smul_apply,div_mul_cancel₀ _ hn,sub_self]

def layer (p : ℕ) [Fact p.Prime] {I : Type} {w : I → PosReal}
    (h : I → ℕ) (n : ℕ) : End p w :=
  WeightedC0.diagCLM (fun i => if h i = n then 1 else 0) 1 zero_le_one
    (by intro i; split <;> simp)

lemma layer_apply (h : I → ℕ) (n : ℕ) (x : WeightedC0 p I w) (i : I) :
    layer p h n x i = if h i = n then x i else 0 := by
  rw [layer,WeightedC0.diagCLM_apply,ite_mul,one_mul,zero_mul]

lemma layer_point (h : I → ℕ) (n : ℕ) (i : I) :
    layer p h n (Toric.pt w i) = if h i = n then Toric.pt w i else 0 := by
  apply WeightedC0.ext
  intro j
  rw [layer_apply,Toric.pt_apply]
  by_cases hj : j = i
  · subst j
    by_cases e : h i = n <;> simp [e,Toric.pt_apply]
  · by_cases e : h i = n <;> simp [e,Toric.pt_apply,hj]

lemma layer_idem (h : I → ℕ) (n : ℕ) (x : WeightedC0 p I w) :
    layer p h n (layer p h n x) = layer p h n x := by
  apply WeightedC0.ext
  intro i
  by_cases he : h i = n <;> simp [layer_apply,he]

lemma layer_ext_zero (h : I → ℕ) (x : WeightedC0 p I w)
    (hz : ∀ n, layer p h n x = 0) : x = 0 := by
  apply WeightedC0.ext
  intro i
  rw [← hz (h i),layer_apply,ite_eq_left rfl]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable {h : I → ℕ} {W : WeightedC0 p I w →L[ℂ_[p]] V}

def GradedKernel (h : I → ℕ) (W : WeightedC0 p I w →L[ℂ_[p]] V) : Prop :=
  ∀ x, W x = 0 → ∀ n, W (layer p h n x) = 0

structure Projection (h : I → ℕ) (W : WeightedC0 p I w →L[ℂ_[p]] V) where
  proj : End p w
  bound : ‖proj‖ ≤ 1
  same : ∀ i j, h j ≠ h i → proj (Toric.pt w i) j = 0
  preserves : ∀ x, W (proj x) = W x
  kills : ∀ x, W x = 0 → proj x = 0

namespace Projection

variable (D : Projection h W)

theorem zero_iff (x : WeightedC0 p I w) : D.proj x = 0 ↔ W x = 0 :=
  ⟨fun e => by rw [← D.preserves x,e,map_zero],D.kills x⟩

theorem idem (x : WeightedC0 p I w) : D.proj (D.proj x) = D.proj x := by
  have he := D.kills (D.proj x - x) (by rw [map_sub,D.preserves,sub_self])
  rw [map_sub,sub_eq_zero] at he
  exact he

theorem square : D.proj * D.proj = D.proj := ContinuousLinearMap.ext D.idem

theorem commute (n : ℕ) (x : WeightedC0 p I w) :
    layer p h n (D.proj x) = D.proj (layer p h n x) := by
  have he : (layer p h n).comp D.proj = D.proj.comp (layer p h n) := by
    apply Toric.eq_points
    intro i
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,layer_point]
    apply WeightedC0.ext
    intro j
    rw [layer_apply]
    by_cases heq : h j = h i
    · by_cases e : h i = n <;> simp [heq,e]
    · by_cases e : h i = n <;> simp [e,D.same i j heq]
  exact DFunLike.congr_fun he x

end Projection

lemma on_layer (W : WeightedC0 p I w →L[ℂ_[p]] V) (n : ℕ)
    (hf : {i | h i = n}.Finite) :
    ∃ S : End p w, (∀ x, ‖S x‖ ≤ ‖x‖) ∧ (∀ x, W (S x) = W x) ∧
      (∀ x, layer p h n x = x → layer p h n (S x) = S x) ∧
      ∀ x, layer p h n x = x → W x = 0 → S x = 0 := by
  let K := W.ker ⊓ ((layer p (w := w) h n) - ContinuousLinearMap.id ℂ_[p] _).ker
  have hK (x : WeightedC0 p I w) :
      x ∈ K ↔ W x = 0 ∧ layer p h n x = x := by
    change (W x = 0 ∧ layer p h n x - x = 0) ↔ _
    rw [sub_eq_zero]
  have hs : ∀ y ∈ K, ∀ i ∉ hf.toFinset, y i = 0 := by
    intro y hy i hi
    have hne : h i ≠ n := fun e => hi (hf.mem_toFinset.mpr e)
    rw [← ((hK y).mp hy).2,layer_apply,ite_eq_right hne]
  obtain ⟨S,hb,hd,hk⟩ := finite_retract _ K hs
  refine ⟨S,hb,?_,?_,fun x he hx => hk x ((hK x).mpr ⟨hx,he⟩)⟩
  · intro x
    have he := ((hK _).mp (hd x)).1
    rw [map_sub,sub_eq_zero] at he
    exact he.symm
  · intro x hx
    have he := ((hK _).mp (hd x)).2
    rw [map_sub,hx] at he
    exact sub_right_inj.mp he

/-- The columns are determined separately on each finite level.
The projected level of a completed series depends only on that level. -/
def select (hf : ∀ n, {i | h i = n}.Finite) (hk : GradedKernel h W) :
    Projection h W := by
  choose S hb hw hs hz using fun n => on_layer W n (hf n)
  let f : I → WeightedC0 p I w := fun i => S (h i) (Toric.pt w i)
  have hnorm (i : I) : ‖f i‖ ≤ 1 * (w i).val := by
    rw [one_mul,← Toric.pt_norm (p := p) (w := w) i]
    exact hb _ _
  let T : End p w := WeightedC0.mkCLM f 1 zero_le_one hnorm
  have ht (i : I) : T (Toric.pt w i) = S (h i) (Toric.pt w i) :=
    Toric.mk_points _ _ _ _
  have he (i : I) : layer p h (h i) (T (Toric.pt w i)) = T (Toric.pt w i) := by
    rw [ht]
    exact hs _ _ (by rw [layer_point,ite_eq_left rfl])
  have hl (n : ℕ) : (layer p h n).comp T = (S n).comp (layer p h n) := by
    apply Toric.eq_points
    intro i
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,layer_point]
    by_cases hi : h i = n
    · subst n
      rw [ite_eq_left rfl,he,ht]
    · rw [ite_eq_right hi,map_zero]
      have hfix := he i
      apply WeightedC0.ext
      intro j
      rw [layer_apply,WeightedC0.zero_apply]
      split
      · rename_i hj
        rw [← hfix,layer_apply,ite_eq_right (show h j ≠ h i by omega)]
      · rfl
  refine ⟨T,WeightedC0.norm_mkCLM_le _ _ _ _,?_,?_,?_⟩
  · intro i j hij
    rw [← he i,layer_apply,ite_eq_right hij]
  · intro x
    have heq : W.comp T = W := by
      apply Toric.eq_points
      intro i
      rw [ContinuousLinearMap.comp_apply,ht,hw]
    exact DFunLike.congr_fun heq x
  · intro x hx
    refine layer_ext_zero h _ fun n => ?_
    exact (DFunLike.congr_fun (hl n) x).trans (hz n _ (layer_idem h n x) (hk x hx n))

end Fruit.Fiber.Shell
end

open Finset Dwork TgfqtShortProof Fruit.Silent.Tate
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Shell

variable {p : ℕ} [Fact p.Prime] {A E J : Type}

abbrev Space (p : ℕ) [Fact p.Prime] (A J : Type) := Coeffs p (A → J) J

def degree (z : E × (J →₀ ℕ)) := z.2.degree

lemma finite_degree [Finite E] [Finite J] (n : ℕ) :
    {z : E × (J →₀ ℕ) | degree z = n}.Finite :=
  (Set.finite_univ.prod (Finsupp.finite_of_degree_eq n)).subset fun _ hz =>
    ⟨Set.mem_univ _,hz⟩

variable [Fintype J]

def insertOp (p : ℕ) [Fact p.Prime] (i : A) : Operator p (A → J) J :=
  WeightedC0.mkCLM
    (fun z => ∑ j, basis p (Function.update z.1 i j) (z.2 + Finsupp.single j 1))
    1 zero_le_one (by
      intro z
      change _ ≤ (1 : ℝ) * 1
      rw [one_mul]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
        (fun _ _ => (basis_norm _ _).le))

lemma insert_basis (i : A) (e : A → J) (m : J →₀ ℕ) :
    insertOp p i (basis p e m) =
      ∑ j, basis p (Function.update e i j) (m + Finsupp.single j 1) :=
  Toric.mk_points _ _ _ _

def letter (p : ℕ) [Fact p.Prime] (c : J) (i : A) : Operator p (A → J) J :=
  WeightedC0.diagCLM (fun z => if z.1 i = c then 1 else 0) 1 zero_le_one
    (by intro z; split <;> simp)

omit [Fintype J] in
lemma letter_basis (c : J) (i : A) (e : A → J) (m : J →₀ ℕ) :
    letter p c i (basis p e m) = if e i = c then basis p e m else 0 := by
  apply WeightedC0.ext
  rintro ⟨f,n⟩
  rw [letter,WeightedC0.diagCLM_apply,basis_apply]
  by_cases he : f = e
  · subst f
    by_cases h : e i = c <;> simp [h,basis_apply]
  · by_cases h : e i = c <;> simp [h,he,basis_apply]

def remove (p : ℕ) [Fact p.Prime] (c : J) (i : A) : Operator p (A → J) J :=
  mulVar c - (insertOp p i).comp (letter p c i)

lemma remove_apply (c : J) (i : A) (x : Space p A J) :
    remove p c i x = mulVar c x - insertOp p i (letter p c i x) := rfl

lemma remove_basis (c : J) (i : A) (e : A → J) (m : J →₀ ℕ) :
    remove p c i (basis p e m) = basis p e (m + Finsupp.single c 1) -
      if e i = c then insertOp p i (basis p e m) else 0 := by
  rw [remove_apply,mulVar,shift_basis,letter_basis]
  split <;> simp

def sweep (p : ℕ) [Fact p.Prime] (c : J) : List A → Operator p (A → J) J
  | [] => 1
  | i :: l => (sweep p c l).comp (remove p c i)

lemma sweep_nil (c : J) (x : Space p A J) : sweep p c [] x = x := rfl

lemma sweep_cons (c : J) (i : A) (l : List A) (x : Space p A J) :
    sweep p c (i :: l) x = sweep p c l (remove p c i x) := rfl

lemma insert_var (i : A) (j : J) (x : Space p A J) :
    insertOp p i (mulVar j x) = mulVar j (insertOp p i x) := by
  have he : (insertOp p (J := J) i).comp (mulVar j) = (mulVar j).comp (insertOp p i) := by
    apply ext_basis
    intro e m
    simp only [ContinuousLinearMap.comp_apply,mulVar,shift_basis,insert_basis,map_sum]
    exact sum_congr rfl fun k _ => by rw [add_right_comm m]
  exact DFunLike.congr_fun he x

lemma remove_var (c : J) (i : A) (j : J) (x : Space p A J) :
    remove p c i (mulVar j x) = mulVar j (remove p c i x) := by
  have he : (remove p c i).comp (mulVar j) = (mulVar j).comp (remove p c i) := by
    apply ext_basis
    intro e m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,remove_basis,map_sub]
    have h : mulVar j (basis p e m) = basis p e (m + Finsupp.single j 1) := shift_basis _ _ _
    rw [h,remove_basis,add_right_comm m,show mulVar j (basis p e (m + Finsupp.single c 1)) =
      basis p e (m + Finsupp.single c 1 + Finsupp.single j 1) from shift_basis _ _ _]
    split
    · rw [← h,insert_var]
    · rw [map_zero]
  exact DFunLike.congr_fun he x

lemma sweep_var (c : J) (l : List A) (j : J) (x : Space p A J) :
    sweep p c l (mulVar j x) = mulVar j (sweep p c l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [sweep_cons,remove_var,ih,sweep_cons]

/-- Every elementary elimination raises total degree by one. -/
lemma sweep_degree (c : J) (l : List A) (e f : A → J) (m n : J →₀ ℕ)
    (hn : n.degree ≠ m.degree + l.length) :
    sweep p c l (basis p e m) (f,n) = 0 := by
  induction l generalizing e m with
  | nil =>
    rw [sweep_nil,basis_apply,ite_eq_right]
    rintro ⟨_,rfl⟩
    exact hn rfl
  | cons i l ih =>
    rw [List.length_cons] at hn
    have hd (j : J) : n.degree ≠ (m + Finsupp.single j 1).degree + l.length := by
      rw [map_add,Finsupp.degree_single]
      omega
    rw [sweep_cons,remove_basis,map_sub,WeightedC0.sub_apply,ih e _ (hd c)]
    split
    · rw [insert_basis,map_sum,WeightedC0.sum_apply,sum_eq_zero,sub_zero]
      exact fun j _ => ih _ _ (hd j)
    · rw [map_zero,WeightedC0.zero_apply,sub_zero]

variable [Fintype A]

def W (p : ℕ) [Fact p.Prime] (A : Type) [Fintype A] (c : J) : Operator p (A → J) J :=
  sweep p c (univ : Finset A).toList

theorem W_var (c j : J) (x : Space p A J) :
    W p A c (mulVar j x) = mulVar j (W p A c x) := sweep_var _ _ _ _

theorem W_degree (c : J) (e f : A → J) (m n : J →₀ ℕ)
    (hn : n.degree ≠ m.degree + Fintype.card A) : W p A c (basis p e m) (f,n) = 0 :=
  sweep_degree _ _ _ _ _ _ (by simpa using hn)

theorem W_layer (c : J) (t : ℕ) (x : Space p A J) :
    W p A c (layer p degree t x) = layer p degree (t + Fintype.card A) (W p A c x) := by
  have he : (W p A c).comp (layer p degree t) =
      (layer p degree (t + Fintype.card A)).comp (W p A c) := by
    apply ext_basis
    intro e m
    have hb : layer p degree t (basis p e m) =
        if m.degree = t then basis p e m else 0 := layer_point degree t (e,m)
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hb]
    apply WeightedC0.ext
    rintro ⟨f,n⟩
    rw [layer_apply,degree]
    dsimp only
    by_cases hm : m.degree = t
    · rw [ite_eq_left hm]
      split
      · rfl
      · exact W_degree _ _ _ _ _ (by omega)
    · rw [ite_eq_right hm,map_zero,WeightedC0.zero_apply]
      split
      · exact (W_degree _ _ _ _ _ (by omega)).symm
      · rfl
  exact DFunLike.congr_fun he x

theorem W_graded (p : ℕ) [Fact p.Prime] (A : Type) [Fintype A] (c : J) :
    GradedKernel degree (W p A c) := by
  intro x hx t
  rw [W_layer,hx,map_zero]

def splitting (p : ℕ) [Fact p.Prime] (A : Type) [Fintype A] (c : J) :
    Projection degree (W p A c) := select finite_degree (W_graded p A c)

def P (p : ℕ) [Fact p.Prime] (A : Type) [Fintype A] (c : J) : Operator p (A → J) J :=
  (splitting p A c).proj

theorem P_norm (p : ℕ) [Fact p.Prime] (A : Type) [Fintype A] (c : J) :
    ‖P p A c‖ ≤ 1 := (splitting p A c).bound

theorem P_sq (p : ℕ) [Fact p.Prime] (A : Type) [Fintype A] (c : J) :
    P p A c * P p A c = P p A c := (splitting p A c).square

theorem P_degree (c : J) (e : A → J) (m : J →₀ ℕ) (f : A → J) (n : J →₀ ℕ)
    (hn : n.degree ≠ m.degree) : P p A c (basis p e m) (f,n) = 0 :=
  (splitting p A c).same (e,m) (f,n) hn

theorem P_layer (c : J) (t : ℕ) (x : Space p A J) :
    layer p degree t (P p A c x) = P p A c (layer p degree t x) :=
  (splitting p A c).commute t x

theorem W_P (c : J) (x : Space p A J) : W p A c (P p A c x) = W p A c x :=
  (splitting p A c).preserves x

theorem P_zero (c : J) (x : Space p A J) : P p A c x = 0 ↔ W p A c x = 0 :=
  (splitting p A c).zero_iff x

end Fruit.Fiber.Shell
end

open Finset Dwork TgfqtShortProof Fruit.Silent.Tate MvPolynomial
open Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Shell

variable {p : ℕ} [Fact p.Prime] {A B J : Type}

abbrev Poly (p : ℕ) [Fact p.Prime] (A J : Type) :=
  Words.Space (MvPolynomial J ℂ_[p]) A J

def includeWord (p : ℕ) [Fact p.Prime] (A J : Type) :
    Words.Coeff A J ℂ_[p] →ₗ[ℂ_[p]] Space p A J :=
  Finsupp.linearCombination ℂ_[p] fun z => basis p z.1 z.2

def evaluate (p : ℕ) [Fact p.Prime] (A J : Type) :
    Poly p A J →ₗ[ℂ_[p]] Space p A J :=
  (includeWord p A J).comp (Words.assemble A J ℂ_[p]).symm.toLinearMap

def atom (p : ℕ) [Fact p.Prime] (e : A → J) (m : J →₀ ℕ) : Poly p A J :=
  monomial m (1 : ℂ_[p]) • Words.word (MvPolynomial J ℂ_[p]) e

lemma evaluate_atom (e : A → J) (m : J →₀ ℕ) :
    evaluate p A J (atom p e m) = basis p e m := by
  rw [atom,← Words.assemble_unit,evaluate,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,includeWord,Rank.Tate.unitVec,Finsupp.linearCombination_single,one_smul]

lemma atom_step (e : A → J) (m : J →₀ ℕ) (j : J) :
    (monomial m (1 : ℂ_[p]) * X j) • Words.word (MvPolynomial J ℂ_[p]) e =
      atom p e (m + Finsupp.single j 1) := by
  rw [X,monomial_mul_monomial,one_mul,atom]

variable [Fintype J]

lemma atom_insert (i : A) (e : A → J) (m : J →₀ ℕ) :
    monomial m (1 : ℂ_[p]) • Words.relation X i e =
      ∑ j, atom p (Function.update e i j) (m + Finsupp.single j 1) := by
  rw [Words.relation,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_smul,atom_step]

lemma eliminate_atom (c : J) (i : A) (e : A → J) (m : J →₀ ℕ) :
    Words.eliminate X c i (atom p e m) = atom p e (m + Finsupp.single c 1) -
      if e i = c then ∑ j, atom p (Function.update e i j) (m + Finsupp.single j 1)
      else 0 := by
  rw [Words.eliminate_apply,atom,map_smul,Words.correction_word,← mul_smul,
    mul_comm (X c),atom_step]
  split
  · rw [atom_insert]
  · rw [smul_zero]

lemma evaluate_sweep (c : J) (l : List A) (e : A → J) (m : J →₀ ℕ) :
    evaluate p A J (Words.sweep X c l (atom p e m)) = sweep p c l (basis p e m) := by
  induction l generalizing e m with
  | nil => exact evaluate_atom e m
  | cons i l ih =>
    rw [Words.sweep,LinearMap.comp_apply,eliminate_atom,map_sub,map_sub,ih,
      sweep_cons,remove_basis,map_sub]
    split
    · rw [insert_basis,map_sum,map_sum,map_sum]
      exact congrArg (_ - ·) (sum_congr rfl fun j _ => ih _ _)
    · simp

variable [Fintype A]

/-- Agreement with the given polynomial chart on the entire polynomial module. -/
theorem W_evaluate (c : J) (x : Poly p A J) :
    W p A c (evaluate p A J x) = evaluate p A J (Words.chart A X c x) := by
  let L : Module.End ℂ_[p] (Poly p A J) := (Words.chart A X c).restrictScalars ℂ_[p]
  change _ = evaluate p A J (L x)
  obtain ⟨v,rfl⟩ := (Words.assemble A J ℂ_[p]).surjective x
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,hx,hy,map_add,map_add]
  | single z a =>
    obtain ⟨e,m⟩ := z
    have he : Finsupp.single (e,m) a = a • Rank.Tate.unitVec ℂ_[p] (e,m) := by
      rw [Rank.Tate.unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,Words.assemble_unit,← atom,map_smul,map_smul,map_smul,map_smul,
      evaluate_atom]
    exact congrArg (a • ·) (evaluate_sweep c univ.toList e m).symm

theorem W_insert (c : J) (i : A) (x : Space p A J) :
    W p A c (insertOp p i x) = 0 := by
  have he : (W p A c).comp (insertOp p i) = 0 := by
    apply ext_basis
    intro e m
    have hv : insertOp p i (basis p e m) =
        evaluate p A J (monomial m (1 : ℂ_[p]) • Words.relation X i e) := by
      rw [insert_basis,atom_insert,map_sum]
      exact sum_congr rfl fun _ _ => (evaluate_atom _ _).symm
    rw [ContinuousLinearMap.comp_apply,hv,W_evaluate,map_smul,
      LinearMap.mem_ker.mp (Words.chart_relations X c (Words.relation_mem X i e)),
      smul_zero,map_zero,zero_apply]
  exact DFunLike.congr_fun he x

theorem P_insert (c : J) (i : A) (x : Space p A J) :
    P p A c (insertOp p i x) = 0 := (P_zero _ _).mpr (W_insert c i x)

theorem P_polynomial (c : J) (x : Poly p A J) (hx : x ∈ Words.relations A X) :
    P p A c (evaluate p A J x) = 0 := by
  rw [P_zero,W_evaluate,LinearMap.mem_ker.mp (Words.chart_relations X c hx),map_zero]

omit [Fintype J] in
theorem P_rankRelations [Fintype B] (c : Option B) (x : Words.Coeff A (Option B) ℂ_[p])
    (hx : x ∈ Words.rankRelations A B ℂ_[p]) : P p A c (includeWord p A (Option B) x) = 0 := by
  have hm : Words.assemble A (Option B) ℂ_[p] x ∈
      (Words.rankRelations A B ℂ_[p]).map (Words.assemble A (Option B) ℂ_[p]).toLinearMap :=
    ⟨x,hx,rfl⟩
  rw [Words.rank_relations_eq] at hm
  have he := P_polynomial c (Words.assemble A (Option B) ℂ_[p] x) hm
  rw [evaluate,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at he
  exact he

end Fruit.Fiber.Shell
end

open Finset Dwork TgfqtShortProof Fruit.Silent.Tate
open scoped Classical Topology
noncomputable section
namespace Fruit.Fiber.Shell

variable {p : ℕ} [Fact p.Prime] {A E J : Type}

lemma var_injective (j : J) : Function.Injective (mulVar (p := p) (E := E) j) := by
  intro x y h
  apply WeightedC0.ext
  rintro ⟨e,n⟩
  let s : J →₀ ℕ := Finsupp.single j 1
  have he := DFunLike.congr_fun h (e,n+s)
  change shift s x (e,n+s) = shift s y (e,n+s) at he
  rw [shift_coeff,shift_coeff,ite_eq_left le_add_self,
    ite_eq_left le_add_self,add_tsub_cancel_right] at he
  exact he

/-- Injectivity on series uses a recursion along one coordinate when the
constant term is nonzero, and a plain shift when it vanishes. -/
lemma affine_zero (j : J) {q a : ℂ_[p]} (hq : q ≠ 0) (x : Coeffs p E J)
    (hx : q • mulVar j x + a • x = 0) : x = 0 := by
  by_cases ha : a = 0
  · rw [ha,zero_smul,add_zero] at hx
    apply var_injective j
    rw [map_zero]
    exact (smul_eq_zero.mp hx).resolve_left hq
  apply WeightedC0.ext
  rintro ⟨e,m⟩
  rw [WeightedC0.zero_apply]
  let s : J →₀ ℕ := Finsupp.single j 1
  induction hd : m j using Nat.strong_induction_on generalizing m with
  | ind d ih =>
    have he := DFunLike.congr_fun hx (e,m)
    rw [WeightedC0.add_apply,WeightedC0.smul_apply,WeightedC0.smul_apply,
      WeightedC0.zero_apply,mulVar,shift_coeff] at he
    have hz : (if s ≤ m then x (e,m-s) else 0) = 0 := by
      split
      · rename_i hs
        have hj : 1 ≤ m j := by simpa [s] using hs j
        have hlt : (m-s) j < d := by
          rw [Finsupp.tsub_apply,show s j = 1 from Finsupp.single_eq_same]
          omega
        exact ih _ hlt _ rfl
      · rfl
    change q * (if s ≤ m then x (e,m-s) else 0) + a * x (e,m) = 0 at he
    rw [hz,mul_zero,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left ha

variable [Fintype J]

def polynomialRel (p : ℕ) [Fact p.Prime] (A J : Type) [Fintype J] :
    Submodule ℂ_[p] (Space p A J) :=
  Submodule.span ℂ_[p] {x | ∃ i e m, x = insertOp p i (basis p e m)}

def rel (p : ℕ) [Fact p.Prime] (A J : Type) [Fintype J] :
    Submodule ℂ_[p] (Space p A J) := (polynomialRel p A J).topologicalClosure

lemma insert_mem (i : A) (x : Space p A J) : insertOp p i x ∈ rel p A J := by
  have hs := (Toric.hasSum_points x).map (insertOp p i) (insertOp p i).continuous
  apply (polynomialRel p A J).isClosed_topologicalClosure.mem_of_tendsto hs
  refine Filter.Eventually.of_forall fun s => (rel p A J).sum_mem fun z _ => ?_
  change insertOp p i (x z • basis p z.1 z.2) ∈ rel p A J
  rw [map_smul]
  apply (rel p A J).smul_mem
  exact (polynomialRel p A J).le_topologicalClosure
    (Submodule.subset_span ⟨i,z.1,z.2,rfl⟩)

theorem maps_rel {U : Operator p (A → J) J}
    (hu : ∀ i x, U (insertOp p i x) ∈ rel p A J) :
    ∀ x ∈ rel p A J, U x ∈ rel p A J := by
  have hm : polynomialRel p A J ≤ (rel p A J).comap U.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,e,m,rfl⟩
    exact hu i _
  intro x hx
  exact (polynomialRel p A J).topologicalClosure_minimal hm
    ((polynomialRel p A J).isClosed_topologicalClosure.preimage U.continuous) hx

theorem var_rel (j : J) : ∀ x ∈ rel p A J, mulVar j x ∈ rel p A J := by
  apply maps_rel
  intro i x
  rw [← insert_var]
  exact insert_mem _ _

lemma var_pow_rel (j : J) (x : Space p A J) (hx : x ∈ rel p A J) (n : ℕ) :
    (mulVar j ^ n) x ∈ rel p A J := by
  induction n with
  | zero => rw [pow_zero]; exact hx
  | succ n ih =>
    rw [pow_succ']
    exact var_rel j _ ih

lemma sweep_difference (c : J) (l : List A) (x : Space p A J) :
    (mulVar c ^ l.length) x - sweep p c l x ∈ rel p A J := by
  induction l generalizing x with
  | nil =>
    rw [List.length_nil,pow_zero,sweep_nil]
    change x - x ∈ rel p A J
    rw [sub_self]
    exact Submodule.zero_mem _
  | cons i l ih =>
    rw [List.length_cons,pow_succ,sweep_cons]
    change (mulVar c ^ l.length) (mulVar c x) - sweep p c l (remove p c i x) ∈ _
    rw [← sub_add_sub_cancel _ ((mulVar c ^ l.length) (remove p c i x)) _]
    refine Submodule.add_mem _ ?_ (ih _)
    rw [← map_sub,remove_apply,sub_sub_cancel]
    exact var_pow_rel _ _ (insert_mem _ _) _

variable [Fintype A]

theorem W_rel (c : J) {x : Space p A J} (hx : x ∈ rel p A J) : W p A c x = 0 := by
  have hk : polynomialRel p A J ≤ (W p A c).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,e,m,rfl⟩
    exact W_insert c i _
  exact (polynomialRel p A J).topologicalClosure_minimal hk (W p A c).isClosed_ker hx

theorem W_difference (c : J) (x : Space p A J) :
    (mulVar c ^ Fintype.card A) x - W p A c x ∈ rel p A J := by
  simpa only [length_toList,card_univ,W] using sweep_difference c univ.toList x

theorem W_pow_zero (c j : J) (n : ℕ) (x : Space p A J)
    (hx : (mulVar j ^ n) x ∈ rel p A J) : W p A c x = 0 := by
  have he := W_rel c hx
  clear hx
  induction n with
  | zero => rw [pow_zero] at he; exact he
  | succ n ih =>
    rw [pow_succ'] at he
    change W p A c (mulVar j ((mulVar j ^ n) x)) = 0 at he
    rw [W_var] at he
    apply ih
    apply var_injective j
    rw [map_zero,he]

theorem P_iff (c j : J) (x : Space p A J) :
    P p A c x = 0 ↔ (mulVar j ^ Fintype.card A) x ∈ rel p A J := by
  rw [P_zero]
  refine ⟨fun hx => ?_,W_pow_zero c j _ x⟩
  have hc := W_difference c x
  rw [hx,sub_zero] at hc
  have hj := W_difference j x
  rw [W_pow_zero j c _ x hc,sub_zero] at hj
  exact hj

variable {U : Operator p (A → J) J} {π : Equiv.Perm J} {q : ℂ_[p]} {a : J → ℂ_[p]}

lemma branch_zero (hu : Semilinear U π q a) (hq : q ≠ 0)
    (c j : J) (x : Space p A J) (n : ℕ)
    (hx : W p A c (U ((mulVar j ^ n) x)) = 0) : W p A c (U x) = 0 := by
  induction n with
  | zero => rw [pow_zero] at hx; exact hx
  | succ n ih =>
    rw [pow_succ'] at hx
    change W p A c (U (mulVar j ((mulVar j ^ n) x))) = 0 at hx
    rw [hu j,map_add,map_smul,map_smul,W_var] at hx
    exact ih (affine_zero _ hq _ hx)

theorem descend (c d : J) (hu : Semilinear U π q a) (hq : q ≠ 0)
    (hr : ∀ x ∈ rel p A J, U x ∈ rel p A J) :
    P p A d * U * (1 - P p A c) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change P p A d (U (x - P p A c x)) = 0
  rw [P_zero]
  apply branch_zero hu hq d c _ (Fintype.card A)
  apply W_rel
  apply hr
  rw [← P_iff c c,P_zero,map_sub,W_P,sub_self]

theorem descend_edges (c d : J) (hu : Semilinear U π q a) (hq : q ≠ 0)
    (σ : Equiv.Perm A) (V : A → Operator p (A → J) J)
    (hv : ∀ i, (insertOp p (σ i)).comp (V i) = U.comp (insertOp p i)) :
    P p A d * U * (1 - P p A c) = 0 := by
  apply descend c d hu hq
  apply maps_rel
  intro i x
  change (U.comp (insertOp p i)) x ∈ _
  rw [← hv i,ContinuousLinearMap.comp_apply]
  exact insert_mem _ _

end Fruit.Fiber.Shell
end
end

/- SilentShell -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset Fruit.Fiber
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A E J : Type} [Fintype A] [Fintype J]

omit [Fintype A] in
theorem reorder_insert (σ : Equiv.Perm A) (i : A) :
    (Shell.insertOp p (σ i) : Operator p (A → J) J).comp (reorder σ) =
      (reorder σ).comp (Shell.insertOp p i) := by
  apply ext_basis
  intro e n
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,reorder_basis,
    Shell.insert_basis,Shell.insert_basis,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [reorder_basis]
  have he : Function.update (e ∘ σ.symm) (σ i) j = (Function.update e i j) ∘ σ.symm := by
    funext k
    obtain ⟨k,rfl⟩ := σ.surjective k
    by_cases h : k = i
    · simp [h]
    · simp [h,σ.injective.ne h]
  rw [he]

theorem reorder_descend (c d : J) (σ : Equiv.Perm A) (x : Shell.Space p A J) :
    Shell.P p A d (reorder σ (Shell.P p A c x)) = Shell.P p A d (reorder σ x) := by
  have h : Semilinear (reorder σ : Operator p (A → J) J) 1 1 0 := by
    intro j y
    simp [reorder,labels_var]
  have hz := Shell.descend_edges c d h one_ne_zero σ (fun _ => reorder σ) (reorder_insert σ)
  have he : Shell.P p A d (reorder σ (x - Shell.P p A c x)) = 0 :=
    DFunLike.congr_fun hz x
  rw [map_sub,map_sub,sub_eq_zero] at he
  exact he.symm

def shellAction (p : ℕ) [Fact p.Prime] (c : J) (σ : Equiv.Perm A) :
    Operator p (A → J) J :=
  (Shell.P p A c).comp (reorder σ)

theorem shellAction_mul (c : J) (ρ σ : Equiv.Perm A) :
    (shellAction p c ρ).comp (shellAction p c σ) = shellAction p c (ρ * σ) := by
  apply ContinuousLinearMap.ext
  intro x
  change Shell.P p A c (reorder ρ (Shell.P p A c (reorder σ x))) =
    Shell.P p A c (reorder (ρ * σ) x)
  rw [reorder_descend,← reorder_comp]
  rfl

theorem shell_noninc (c : J) :
    Noninc (fun _ => 0) (fun _ => 0) (Shell.P p A c) := by
  intro e m f n hn
  change 0 + m.degree < 0 + n.degree at hn
  exact Shell.P_degree c e m f n (by omega)

variable [Fintype E] {π : Equiv.Perm J} {q : ℂ_[p]} {a : J → ℂ_[p]}
variable {L : RowMap p E J J}

def projectedCross (A : Type) [Fintype A] (π : Equiv.Perm J)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (c : J) (L : RowMap p E J J) :
    RowMap p (A → E) (A → J) J :=
  (Shell.P p A c).comp (cross A π hq ha L)

theorem projectedCross_reorder (σ : Equiv.Perm A)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (c : J) (hl : Semimap L π q a) :
    (shellAction p c σ).comp (projectedCross A π hq ha c L) =
      (projectedCross A π hq ha c L).comp (reorder σ) := by
  apply ContinuousLinearMap.ext
  intro x
  change Shell.P p A c (reorder σ (Shell.P p A c (cross A π hq ha L x))) =
    Shell.P p A c (cross A π hq ha L (reorder σ x))
  rw [reorder_descend]
  exact congrArg (Shell.P p A c) (DFunLike.congr_fun (cross_reorder σ hq ha hl) x)

theorem projectedCross_norm (A : Type) [Fintype A] (π : Equiv.Perm J)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (c : J) (hl : ‖L‖ ≤ 1) :
    ‖projectedCross A π hq ha c L‖ ≤ 1 :=
  compact_comp_bound (Shell.P_norm _ _ _) (cross_norm A π hq ha hl)

omit [Fintype E] [Fintype J] in
theorem Noninc.comp {F G : Type} {w : E → ℕ} {v : F → ℕ} {u : G → ℕ}
    {T : RowMap p E F J} {U : RowMap p F G J} (hu : Noninc v u U) (ht : Noninc w v T) :
    Noninc w u (U.comp T) := by
  intro e m f n hn
  rw [ContinuousLinearMap.comp_apply,apply_eq_tsum_matrixEntry]
  refine Eq.trans (tsum_congr (g := fun _ => (0 : ℂ_[p])) fun i => ?_) (by simp)
  rcases i with ⟨k,t⟩
  change U (basis p k t) (f,n) * T (basis p e m) (k,t) = 0
  by_cases h : w e + m.degree < v k + t.degree
  · rw [ht _ _ _ _ h,mul_zero]
  rw [hu _ _ _ _ (by omega),zero_mul]

theorem projectedCross_noninc (A : Type) [Fintype A] (π : Equiv.Perm J)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (c : J)
    {w : E → ℕ} (hl : Noninc w (fun _ => 0) L) :
    Noninc (sumWeight A w) (fun _ => 0) (projectedCross A π hq ha c L) := by
  have h := cross_noninc A π hq ha hl
  have he : sumWeight A (fun _ : J => 0) = fun _ => 0 := by funext x; simp [sumWeight]
  rw [he] at h
  exact (shell_noninc c).comp h

theorem projectedCross_comp {F : Type} [Fintype F] {τ : Equiv.Perm J}
    {r : ℂ_[p]} {b : J → ℂ_[p]} {M : RowMap p F J J} {T : RowMap p E F J}
    (A : Type) [Fintype A] (c : J)
    (hr : ‖r‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) (hm : Semimap M π r b)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (ht : Semimap T τ q a) :
    (projectedCross A π hr hb c M).comp (cross A τ hq ha T) =
      projectedCross A (π * τ) (scalar_bound hr hq) (offset_bound τ hq ha hb) c (M.comp T) := by
  unfold projectedCross
  rw [← cross_comp A hr hb hm hq ha ht]
  rfl

theorem projectedCross_descend (c d : J)
    {U : Operator p (A → J) J} (hu : Semilinear U π q a) (hne : q ≠ 0)
    (hrel : ∀ x ∈ Shell.rel p A J, U x ∈ Shell.rel p A J)
    {τ : Equiv.Perm J} {r : ℂ_[p]} {b : J → ℂ_[p]}
    (hr : ‖r‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) (L : RowMap p E J J) :
    ((Shell.P p A d).comp U).comp (projectedCross A τ hr hb c L) =
      (Shell.P p A d).comp (U.comp (cross A τ hr hb L)) := by
  apply ContinuousLinearMap.ext
  intro x
  let z := cross A τ hr hb L x
  have hz : Shell.P p A d (U (z - Shell.P p A c z)) = 0 :=
    DFunLike.congr_fun (Shell.descend c d hu hne hrel) z
  rw [map_sub,map_sub,sub_eq_zero] at hz
  exact hz.symm

end Fruit.Silent.Tate
end
end
