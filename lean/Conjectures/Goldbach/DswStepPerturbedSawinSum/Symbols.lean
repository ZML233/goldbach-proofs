import Conjectures.Goldbach.DswStepPerturbedSawinSum.Coordinates
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Generators
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Transitions
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Saturation
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Charges
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Chain
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Integral
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Slots

/- ThinOrderedModel -/
section
open Finset Fruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model

variable {A B J K : Type} [Fintype B] [Field K]
    (E : ℕ → Finset B)

abbrev Letter : ℕ → Type
  | 0 => Option B
  | t+1 => Line.Generator (E (t+1)) (t+1)

def alphabet : ∀ t, Fintype (Letter E t)
  | 0 => inferInstanceAs (Fintype (Option B))
  | t+1 => inferInstanceAs (Fintype (Line.Generator (E (t+1)) (t+1)))

def offset : ∀ t, Letter E t → ℕ
  | 0 => fun _ => 0
  | t+1 => Line.generatorShift (E (t+1)) (t+1)

abbrev Row (K : Type) [Zero K] (t : ℕ) := (Letter E t × Line.Mon B) →₀ K

abbrev Dict (A K : Type) [Zero K] (t : ℕ) :=
  ((A → Letter E t) × Line.Mon B) →₀ K

abbrev Chain (A J K : Type) [Zero K] (ε k : ℕ) :=
  Finset J → Dict E A K (ε+k)

def aug (a : B → K) : ∀ t, Row E K t →ₗ[K] Line.Space B K
  | 0 => Line.colAug a 0
  | t+1 => Line.freeAug a 0 (E (t+1)) (t+1)

def node (a : B → K) : Option B → K
  | none => 0
  | some i => a i

def scale (s : B → Kˣ) : Option B → Kˣ
  | none => 1
  | some i => s i

def axis (a : B → K) (s : B → Kˣ) : Option B → Module.End K (Line.Space B K)
  | none => Line.timesX B K
  | some i => (s i : K) • (Line.timesX B K - a i • 1)

def Pure {L : Type} (w : L → ℕ) (h : ℕ) (x : (L × Line.Mon B) →₀ K) : Prop :=
  ∀ z, x z ≠ 0 → w z.1 + z.2.degree = h

abbrev Image (K : Type) [Zero K] (t : ℕ) := Letter E (t+1) → Row E K t

/-- Identity and positive column lifts are specified only on the
actual row generators. They need not use compatible choices of E. -/
structure Arrows (K J : Type) [Field K] where
  unit : ∀ t, Image E K t
  column : ∀ t, J → Image E K t

def RowLaw (a : B → K) (t : ℕ) (f : Image E K t)
    (L : Module.End K (Line.Space B K)) : Prop :=
  ∀ e, Pure (offset E t) (offset E (t+1) e) (f e) ∧
    aug E a t (f e) = L (aug E a (t+1) (Tate.unitVec K (e,0)))

def Correct (a : B → K) (s : B → Kˣ) (ι : J ↪ Option B)
    (D : Arrows E K J) : Prop :=
  ∀ t ≤ Fintype.card B, RowLaw E a t (D.unit t) 1 ∧
    ∀ i, RowLaw E a t (D.column t i) (axis a s (ι i))

abbrev Param (B K : Type) [CommRing K] := MvPolynomial (Option B) K

/-- Collect coefficients having the same letter. The exponent refers
to the single set of shared parameters. -/
def group (B K L : Type) [CommRing K] :
    ((L × Line.Mon B) →₀ K) ≃ₗ[K] (L →₀ Param B K) :=
  (Finsupp.curryLinearEquiv K).trans
    (Finsupp.mapRange.linearEquiv (basisMonomials (Option B) K).repr.symm)

lemma group_unit {L : Type} (l : L) (u : Line.Mon B) :
    group B K L (Tate.unitVec K (l,u)) =
      Finsupp.single l (monomial u (1 : K)) := by
  change Finsupp.mapRange (basisMonomials (Option B) K).repr.symm
    (basisMonomials (Option B) K).repr.symm.map_zero (Finsupp.single (l,u) (1 : K)).curry = _
  rw [Finsupp.curry_single,Finsupp.mapRange_single,Module.Basis.repr_symm_single_one]
  rfl

lemma group_zero (x : Dict E A K 0) :
    group B K (A → Letter E 0) x = Words.assemble A (Option B) K x := rfl

variable [Fintype A]

def weight (t : ℕ) (w : A → Letter E t) := ∑ i, offset E t (w i)

def Level (ε h k : ℕ) (x : Chain E A J K ε k) : Prop :=
  (∀ M, M.card ≠ k → x M = 0) ∧ ∀ M, Pure (weight E (ε+k)) h (x M)

def entry (t : ℕ) (f : Image E K t) (w : A → Letter E (t+1))
    (z : A → Letter E t) : Param B K :=
  ∏ i, group B K _ (f (w i)) (z i)

def tensor (A : Type) [Fintype A] (t : ℕ) (f : Image E K t) :
    ((A → Letter E (t+1)) →₀ Param B K) →ₗ[Param B K] ((A → Letter E t) →₀ Param B K) := by
  letI := alphabet E t
  exact Finsupp.linearCombination _ fun w => Finsupp.equivFunOnFinite.symm (entry E t f w)

def lift (A : Type) [Fintype A] (t : ℕ) (f : Image E K t) :
    Dict E A K (t+1) →ₗ[K] Dict E A K t :=
  (group B K _).symm.toLinearMap.comp
    (((tensor E A t f).restrictScalars K).comp (group B K _).toLinearMap)

lemma tensor_apply (t : ℕ) (f : Image E K t) (w : A → Letter E (t+1))
    (m : Param B K) (z : A → Letter E t) :
    tensor E A t f (Finsupp.single w m) z = m * entry E t f w z := by
  letI := alphabet E t
  rw [tensor,Finsupp.linearCombination_single,Finsupp.smul_apply,smul_eq_mul]
  exact congrArg (fun p : (A → Letter E t) → Param B K => m * p z)
    (Finsupp.equivFunOnFinite.apply_symm_apply _)

lemma group_lift (t : ℕ) (f : Image E K t) (x : Dict E A K (t+1)) :
    group B K _ (lift E A t f x) = tensor E A t f (group B K _ x) :=
  (group B K _).apply_symm_apply _

lemma lift_unit (t : ℕ) (f : Image E K t) (w : A → Letter E (t+1))
    (u : Line.Mon B) (z : A → Letter E t) :
    group B K _ (lift E A t f (Tate.unitVec K (w,u))) z =
      monomial u (1 : K) * ∏ i, group B K _ (f (w i)) (z i) := by
  rw [group_lift,group_unit,tensor_apply]
  rfl

variable (D : Arrows E K J) (β : J → Kˣ)

def edge (A : Type) [Fintype A] (t : ℕ) (i : J) :
    Dict E A K (t+1) →ₗ[K] Dict E A K t :=
  lift E A t (D.column t i) - (β i : K) • lift E A t (D.unit t)

lemma edge_unit (t : ℕ) (i : J) (w : A → Letter E (t+1)) (u : Line.Mon B)
    (z : A → Letter E t) :
    group B K _ (edge E D β A t i (Tate.unitVec K (w,u))) z =
      monomial u (1 : K) * (entry E t (D.column t i) w z -
        C (β i : K) * entry E t (D.unit t) w z) := by
  rw [edge,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,Finsupp.sub_apply,
    Finsupp.smul_apply,lift_unit,lift_unit,MvPolynomial.smul_eq_C_mul]
  unfold entry
  ring

variable [Fintype J] [LinearOrder J]

def boundary (ε k : ℕ) : Chain E A J K ε (k+1) →ₗ[K] Chain E A J K ε k := by
  let f := fun (x : Chain E A J K ε (k+1)) (M : Finset J) =>
    ∑ i ∈ univ \ M, Fiber.Koszul.parity K i M • edge E D β A (ε+k) i (x (insert i M))
  refine ⟨⟨f,?_⟩,?_⟩
  · intro x y
    funext M
    simp only [f,Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]
  · intro c x
    funext M
    simp only [f,Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma boundary_apply (ε k : ℕ) (x : Chain E A J K ε (k+1)) (M : Finset J) :
    boundary E D β ε k x M =
      ∑ i ∈ univ \ M, Fiber.Koszul.parity K i M • edge E D β A (ε+k) i (x (insert i M)) := rfl

def Vanishes : ∀ t, Dict E A K t → Prop
  | 0 => fun z => Words.saturatedRank A B K z = 0
  | _+1 => fun z => z = 0

def Cycle (ε k : ℕ) (x : Chain E A J K ε (k+1)) : Prop :=
  ∀ M, Vanishes E (ε+k) (boundary E D β ε k x M)

/-- Exactness at every strictly positive degree of one deleted endpoint. -/
def Exact (A : Type) [Fintype A] (ε h : ℕ) : Prop :=
  ∀ k < Fintype.card B, ∀ x : Chain E A J K ε (k+1), Level E ε h (k+1) x →
    Cycle E D β ε k x → ∃ y, Level E ε h (k+2) y ∧ boundary E D β ε (k+1) y = x

lemma top_zero {ε h k : ℕ} {x : Chain E A J K ε k}
    (hl : Level E ε h k x) (hk : Fintype.card J < k) : x = 0 := by
  funext M
  exact hl.1 M ((card_le_univ M).trans_lt hk).ne

end Fruit.Thin.Ordered.Model
end
end

/- Sigil -/
section
open Finset Equiv Dwork
open scoped Classical
noncomputable section
namespace Fruit.Sigil
open Rank.Line Rank.Tate Thin.Ordered.Model

variable {A B J K I : Type} [Field K] [Fintype B] {p : ℕ} [Fact p.Prime]

def shelves (B : Type) [Fintype B] (t : ℕ) := Stage.shelf B (t-1)

theorem letter_eq (B : Type) [Fintype B] (t : ℕ) :
    Letter (shelves B) t = Stage.Seat B t := rfl

theorem depth_eq (B : Type) [Fintype B] (t : ℕ) (v : Stage.Seat B t) :
    offset (shelves B) t v = Stage.depth B t v := rfl

def portion (φ : padicValSubring p →+* K) (w : I → ℕ) (h : ℕ)
    (x : Lattice p I) : I →₀ K :=
  (x.filter (fun i => w i = h)).mapRange φ (map_zero φ)

theorem portion_apply (φ : padicValSubring p →+* K) (w : I → ℕ) (h : ℕ)
    (x : Lattice p I) (i : I) :
    portion φ w h x i = if w i = h then φ (x i) else 0 := by
  rw [portion,Finsupp.mapRange_apply,Finsupp.filter_apply]
  by_cases he : w i = h <;> simp [he]

def hat (φ : padicValSubring p →+* K) {E F : Type} (e : E → ℕ) (f : F → ℕ)
    (L : Lattice p (E × Mon B) →ₗ[padicValSubring p] Lattice p (F × Mon B))
    (i : E) : (F × Mon B) →₀ K :=
  portion φ (wordWeight f) (e i) (L (unitVec (padicValSubring p) (i,0)))

def row (φ : padicValSubring p →+* K) (B : Type) [Fintype B] (t : ℕ)
    (L : Lattice p (Stage.Seat B (t+1) × Mon B) →ₗ[padicValSubring p]
      Lattice p (Stage.Seat B t × Mon B)) : Image (shelves B) K t :=
  hat φ (Stage.depth B (t+1)) (Stage.depth B t) L

def letters (B : Type) [Fintype B] (A : Type) (t : ℕ) :=
  (A → Letter (shelves B) t) × Mon B

def measure (B : Type) [Fintype B] (A : Type) [Fintype A] (t : ℕ) : letters B A t → ℕ :=
  wordWeight (Thin.Ordered.Model.weight (shelves B) (A:=A) t)

def alpha [DecidableEq B] (φ : padicValSubring p →+* K) (S : Stage p B) : B → K :=
  fun i => φ (S.frame.a i)

def scales [DecidableEq B] (φ : padicValSubring p →+* K) (S : Stage p B) : B → Kˣ :=
  fun i => Units.map φ.toMonoidHom (S.frame.s i)

end Fruit.Sigil
end
end

/- SilentPortion -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset MvPolynomial
open Fruit.Thin.Ordered Fruit.Fiber
open Fruit.Rank.Tate (Lattice includeFinite)
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A B J R S K : Type} [CommRing R] [CommRing S] [Field K]

section Change

variable (ρ : R →+* S)

def wordMap : Words.Space R A J →+ Words.Space S A J :=
  Finsupp.mapRange.addMonoidHom ρ.toAddMonoidHom

theorem wordMap_apply (x : Words.Space R A J) (w : A → J) :
    wordMap ρ x w = ρ (x w) := rfl

theorem wordMap_smul (r : R) (x : Words.Space R A J) :
    wordMap ρ (r • x) = ρ r • wordMap ρ x := by
  ext w
  rw [wordMap_apply,Finsupp.smul_apply,Finsupp.smul_apply,wordMap_apply,smul_eq_mul,
    smul_eq_mul,map_mul]

theorem wordMap_word (w : A → J) : wordMap ρ (Words.word R w) = Words.word S w := by
  change Finsupp.mapRange ρ (map_zero ρ) (Finsupp.single w 1) = Finsupp.single w 1
  rw [Finsupp.mapRange_single,map_one]

variable [Fintype J]

theorem wordMap_correction (v : J → R) (c : J) (i : A) (x : Words.Space R A J) :
    wordMap ρ (Words.correction v c i x) =
      Words.correction (ρ ∘ v) c i (wordMap ρ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single w a =>
    have he : Finsupp.single w a = a • Words.word R w := by
      rw [Words.word,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,wordMap_smul,wordMap_smul,wordMap_word,map_smul,
      Words.correction_word,Words.correction_word]
    by_cases hw : w i = c
    · simp only [ite_eq_left hw,Words.relation,map_sum,wordMap_smul,wordMap_word,
        Function.comp_apply]
    · simp [hw]

theorem wordMap_sweep (v : J → R) (c : J) (l : List A) (x : Words.Space R A J) :
    wordMap ρ (Words.sweep v c l x) = Words.sweep (ρ ∘ v) c l (wordMap ρ x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [Words.sweep,LinearMap.comp_apply,ih,Words.eliminate_apply,map_sub,
      wordMap_smul,wordMap_correction,Function.comp_apply]

theorem wordMap_chart [Fintype A] (c : J) (x : Words.Space (MvPolynomial J R) A J) :
    wordMap (MvPolynomial.map ρ) (Words.chart A X c x) =
      Words.chart A X c (wordMap (MvPolynomial.map ρ) x) := by
  rw [Words.chart,Words.chart,wordMap_sweep]
  simp only [Function.comp_def,map_X]

end Change

theorem assemble_coeff (x : Words.Coeff A J R) (z : A → J) (n : J →₀ ℕ) :
    (Words.assemble A J R x z).coeff n = x (z,n) :=
  congrArg (fun v : (J →₀ ℕ) →₀ R => v n)
    ((basisMonomials J R).repr.apply_symm_apply (x.curry z))

theorem assemble_portion (φ : padicValSubring p →+* K) (h : ℕ)
    (x : Lattice p ((A → J) × (J →₀ ℕ))) :
    Words.assemble A J K (Sigil.portion φ Shell.degree h x) =
      wordMap (MvPolynomial.map φ)
        (Words.assemble A J (padicValSubring p) (x.filter (fun z => Shell.degree z = h))) := by
  ext z n
  rw [wordMap_apply,coeff_map,assemble_coeff,assemble_coeff,Sigil.portion_apply,
    Finsupp.filter_apply]
  split <;> simp

theorem includeWord_coeff (x : Words.Coeff A J ℂ_[p]) (z : (A → J) × (J →₀ ℕ)) :
    Shell.includeWord p A J x z = x z := by
  simp only [Shell.includeWord,Finsupp.linearCombination_apply,Finsupp.sum,
    WeightedC0.sum_apply,WeightedC0.smul_apply,basis,TgfqtShortProof.Toric.pt_apply,
    Prod.mk.eta,mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq]
  split
  next => rfl
  next hz => exact (Finsupp.notMem_support_iff.mp hz).symm

theorem evaluate_inj (p : ℕ) [Fact p.Prime] (A J : Type) :
    Function.Injective (Shell.evaluate p A J) := by
  intro x y he
  apply (Words.assemble A J ℂ_[p]).symm.injective
  ext z
  rw [← includeWord_coeff,← includeWord_coeff]
  exact DFunLike.congr_fun he z

theorem evaluate_portion (h : ℕ) (x : Lattice p ((A → J) × (J →₀ ℕ))) :
    Shell.evaluate p A J (Words.assemble A J ℂ_[p]
      (Sigil.portion (padicValSubring p).subtype Shell.degree h x)) =
      Shell.layer p Shell.degree h (includeFinite x) := by
  rw [Shell.evaluate,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  apply WeightedC0.ext
  intro z
  rw [includeWord_coeff,Shell.layer_apply,Rank.Tate.include_apply,Sigil.portion_apply]
  rfl

variable [Fintype A] [Fintype J]

/- The equality in characteristic zero descends first to integral coefficients.
   Only then do we apply the chosen field map. -/
set_option maxHeartbeats 900000 in
theorem W_P_portion (φ : padicValSubring p →+* K) (c : J) (h : ℕ)
    {x y : Lattice p ((A → J) × (J →₀ ℕ))}
    (hP : Shell.P p A c (includeFinite x) = includeFinite y) :
    Words.chart A X c (Words.assemble A J K (Sigil.portion φ Shell.degree h y)) =
      Words.chart A X c (Words.assemble A J K (Sigil.portion φ Shell.degree h x)) := by
  let ι := (padicValSubring p).subtype
  have he : Words.chart A X c (Words.assemble A J ℂ_[p] (Sigil.portion ι Shell.degree h y)) =
      Words.chart A X c (Words.assemble A J ℂ_[p] (Sigil.portion ι Shell.degree h x)) := by
    apply evaluate_inj p A J
    rw [← Shell.W_evaluate,← Shell.W_evaluate,evaluate_portion,evaluate_portion,← hP,
      Shell.P_layer,Shell.W_P]
  rw [assemble_portion,assemble_portion,← wordMap_chart,← wordMap_chart] at he ⊢
  apply congrArg (wordMap (MvPolynomial.map φ))
  ext w : 1
  apply MvPolynomial.map_injective ι (padicValSubring p).subtype_injective
  exact DFunLike.congr_fun he w

omit [Fintype J] in
theorem measure_zero [Fintype B] :
    Sigil.measure B A 0 = (Shell.degree : (A → Option B) × (Option B →₀ ℕ) → ℕ) := by
  funext z
  simp [Sigil.measure,Rank.Tate.wordWeight,Model.weight,Model.offset,Shell.degree]

omit [Fintype J] in
theorem saturated_portion [Fintype B] (φ : padicValSubring p →+* K) (h : ℕ)
    {x y : Lattice p ((A → Option B) × (Option B →₀ ℕ))}
    (hP : Shell.P p A none (includeFinite x) = includeFinite y) :
    Words.saturatedRank A B K (Sigil.portion φ (Sigil.measure B A 0) h y) =
      Words.saturatedRank A B K (Sigil.portion φ (Sigil.measure B A 0) h x) := by
  rw [measure_zero]
  exact W_P_portion φ none h hP

omit [Fintype J] in
theorem P_saturatedRank [Fintype B] (x : Words.Coeff A (Option B) ℂ_[p]) :
    Shell.P p A none (Shell.includeWord p A (Option B) x) = 0 ↔
      Words.saturatedRank A B ℂ_[p] x = 0 := by
  have he : Shell.includeWord p A (Option B) x =
      Shell.evaluate p A (Option B) (Words.assemble A (Option B) ℂ_[p] x) := by
    rw [Shell.evaluate,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [Shell.P_zero,he,Shell.W_evaluate]
  change Shell.evaluate p A (Option B) (Words.saturatedRank A B ℂ_[p] x) = 0 ↔ _
  rw [← map_zero (Shell.evaluate p A (Option B)),(evaluate_inj p A (Option B)).eq_iff]

section Bottom

variable [Fintype B]

omit [Fintype J] in
theorem portion_vanish (φ : padicValSubring p →+* K)
    (x y : Rank.Tate.Lattice p (Sigil.letters B A 0))
    (he : Rank.Tate.includeFinite x =
      Fiber.Shell.P p A (none : Option B) (Rank.Tate.includeFinite y)) (h : ℕ) :
    Thin.Ordered.Words.saturatedRank A B K
      (Sigil.portion φ (Sigil.measure B A 0) h x - Sigil.portion φ (Sigil.measure B A 0) h y) = 0 := by
  let u : Words.Coeff A (Option B) K := Sigil.portion φ (Sigil.measure B A 0) h x
  let v : Words.Coeff A (Option B) K := Sigil.portion φ (Sigil.measure B A 0) h y
  exact (map_sub (Words.saturatedRank A B K) u v).trans
    (sub_eq_zero.mpr (saturated_portion φ h he.symm))

omit [Fintype J] in
theorem include_portion (x : Lattice p (Sigil.letters B A 0)) (h : ℕ) :
    Shell.includeWord p A (Option B)
      (Sigil.portion (padicValSubring p).subtype (Sigil.measure B A 0) h x) =
      Shell.layer p Shell.degree h (includeFinite x) := by
  have he := evaluate_portion (A := A) (J := Option B) (p := p) h x
  rw [Shell.evaluate,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at he
  rw [measure_zero]
  exact he

omit [Fintype J] in
theorem portion_vanish_iff (x y : Lattice p (Sigil.letters B A 0)) (h : ℕ) :
    Words.saturatedRank A B ℂ_[p]
      (Sigil.portion (padicValSubring p).subtype (Sigil.measure B A 0) h x -
       Sigil.portion (padicValSubring p).subtype (Sigil.measure B A 0) h y) = 0 ↔
    Shell.layer p Shell.degree h (Shell.P p A none (includeFinite x)) =
      Shell.layer p Shell.degree h (Shell.P p A none (includeFinite y)) := by
  let u (a : Lattice p (Sigil.letters B A 0)) : Words.Coeff A (Option B) ℂ_[p] :=
    Sigil.portion (padicValSubring p).subtype (Sigil.measure B A 0) h a
  let v (a : Lattice p (Sigil.letters B A 0)) : Shell.Space p A (Option B) := includeFinite a
  have hu (a) : Shell.includeWord p A (Option B) (u a) = Shell.layer p Shell.degree h (v a) :=
    include_portion a h
  change Words.saturatedRank A B ℂ_[p] (u x - u y) = 0 ↔
    Shell.layer p Shell.degree h (Shell.P p A none (v x)) =
    Shell.layer p Shell.degree h (Shell.P p A none (v y))
  rw [← P_saturatedRank,map_sub,hu,hu,map_sub,sub_eq_zero,Shell.P_layer,Shell.P_layer]

variable {G : Type} [Fintype G] (σ : G → Equiv.Perm A) (χ : G → ℂ_[p]) (h : ℕ)

/- This order agrees with the image used in the character rank calculation. -/
def characterLayer (B : Type) [Fintype B] :
    Words.Coeff A (Option B) ℂ_[p] →ₗ[ℂ_[p]] Shell.Space p A (Option B) :=
  ((Shell.P p A (none : Option B)).comp
    ((Nuclear.average (fun g => χ g • reorder (σ g))).comp
      (Shell.layer p Shell.degree h))).toLinearMap.comp (Shell.includeWord p A (Option B))

omit [Fintype J] in
theorem characterLayer_vanish (x : Words.Coeff A (Option B) ℂ_[p])
    (hx : Words.saturatedRank A B ℂ_[p] x = 0) : characterLayer σ χ h B x = 0 := by
  let y := Shell.layer p Shell.degree h (Shell.includeWord p A (Option B) x)
  have hy : Shell.P p A none y = 0 := by
    unfold y
    rw [← Shell.P_layer,(P_saturatedRank x).mpr hx,map_zero]
  change Shell.P p A none (Nuclear.average
    (fun g => χ g • (reorder (σ g) : Operator p (A → Option B) (Option B))) y) = 0
  rw [Nuclear.average_apply,map_smul,map_sum]
  suffices ∀ g : G, Shell.P p A none ((χ g • (reorder (σ g) : Operator p (A → Option B) (Option B))) y) = 0 by
    simp only [this,sum_const_zero,smul_zero]
  intro g
  rw [smul_apply,map_smul,← reorder_descend none none (σ g) y,
    hy,map_zero,map_zero,smul_zero]

def characterQuotient (B : Type) [Fintype B] :
    (Words.Coeff A (Option B) ℂ_[p] ⧸ (Words.saturatedRank A B ℂ_[p]).ker) →ₗ[ℂ_[p]]
      Shell.Space p A (Option B) :=
  (Words.saturatedRank A B ℂ_[p]).ker.liftQ (characterLayer σ χ h B)
    (fun x hx => LinearMap.mem_ker.mpr (characterLayer_vanish σ χ h x (LinearMap.mem_ker.mp hx)))

omit [Fintype J] in
theorem characterQuotient_mk (x : Words.Coeff A (Option B) ℂ_[p]) :
    characterQuotient σ χ h B ((Words.saturatedRank A B ℂ_[p]).ker.mkQ x) =
      characterLayer σ χ h B x := rfl

omit [Fintype J] in
theorem characterQuotient_range (B : Type) [Fintype B] :
    (characterQuotient σ χ h B).range =
      LinearMap.range ((Shell.P p A (none : Option B)).comp
        ((Nuclear.average (fun g => χ g • reorder (σ g))).comp
          (Shell.layer p Shell.degree h))).toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨q,rfl⟩
    obtain ⟨x,rfl⟩ := (Words.saturatedRank A B ℂ_[p]).ker.mkQ_surjective q
    exact ⟨Shell.includeWord p A (Option B) x,rfl⟩
  rintro _ ⟨x,rfl⟩
  let s := Shell.finite_degree (E := A → Option B) (J := Option B) h
  let u : Words.Coeff A (Option B) ℂ_[p] :=
    Finsupp.onFinset s.toFinset (Shell.layer p Shell.degree h x) (by
      intro z hz
      rw [Set.Finite.mem_toFinset]
      by_contra hn
      exact hz ((Shell.layer_apply _ _ x z).trans (ite_eq_right hn)))
  have hu : Shell.includeWord p A (Option B) u = Shell.layer p Shell.degree h x := by
    apply WeightedC0.ext
    intro z
    rw [includeWord_coeff]
    rfl
  refine ⟨(Words.saturatedRank A B ℂ_[p]).ker.mkQ u,?_⟩
  let χop : Operator p (A → Option B) (Option B) :=
    Nuclear.average (fun g => χ g • reorder (σ g))
  change Shell.P p A none (χop (Shell.layer p Shell.degree h
    (Shell.includeWord p A (Option B) u))) = Shell.P p A none (χop (Shell.layer p Shell.degree h x))
  rw [hu,Shell.layer_idem]

end Bottom

end Fruit.Silent.Tate
end
end

/- SilentSymbol -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset
open Fruit.Rank.Tate (Lattice unitVec includeFinite)
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A E F J : Type}

/- In the top layer the scalar summand in the affine substitution vanishes. -/
theorem top_shift {L : RowMap p E F J} {e : E → ℕ} {f : F → ℕ} {b : J → ℂ_[p]}
    (h : Noninc e f L) (hs : Semimap L 1 1 b)
    (w : E) (m : J →₀ ℕ) (z : F) (n : J →₀ ℕ)
    (he : f z + n.degree = e w + m.degree) :
    L (basis p w m) (z,n) = shift m (L (basis p w 0)) (z,n) := by
  induction m using steps generalizing n with
  | hz => rw [shift_zero]
  | hs m j ih =>
    rw [map_add,Finsupp.degree_single] at he
    have hz := h w m z n (by omega)
    rw [← shift_basis]
    change L (mulVar j (basis p w m)) (z,n) = _
    rw [hs j,Equiv.Perm.one_apply,one_smul,WeightedC0.add_apply,WeightedC0.smul_apply,
      hz,mul_zero,add_zero,mulVar,shift_add,shift_coeff,shift_coeff]
    split
    next hle =>
      have ht := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add,Finsupp.degree_single] at ht
      exact ih _ (by omega)
    next => rfl

abbrev IntegralMap (p : ℕ) [Fact p.Prime] (E F J : Type) :=
  Lattice p (E × (J →₀ ℕ)) →ₗ[padicValSubring p] Lattice p (F × (J →₀ ℕ))

theorem integral_basis (L : IntegralMap p E F J) (w : E) (m : J →₀ ℕ) :
    Rank.Tate.extend L (basis p w m) = includeFinite (L (unitVec _ (w,m))) :=
  Rank.Tate.extend_basis L (w,m)

theorem integral_coeff (L : IntegralMap p E F J) (w : E) (m : J →₀ ℕ) (z : F) (n : J →₀ ℕ) :
    (padicValSubring p).subtype (L (unitVec _ (w,m)) (z,n)) =
      Rank.Tate.extend L (basis p w m) (z,n) :=
  (Rank.Tate.extend_matrix L (z,n) (w,m)).symm

def zeroColumns (L : IntegralMap p E F J) (w : A → E) (i : A) :=
  L (unitVec _ (w i,0))

variable [Fintype A]

def choices (x : A → Lattice p (F × (J →₀ ℕ))) (z : A → F) : Finset (A → (J →₀ ℕ)) :=
  Fintype.piFinset fun i => ((x i).curry (z i)).support

theorem mem_choices {x : A → Lattice p (F × (J →₀ ℕ))} {z : A → F} {t : A → (J →₀ ℕ)} :
    t ∈ choices x z ↔ ∀ i, x i (z i,t i) ≠ 0 := by
  simp only [choices,Fintype.mem_piFinset,Finsupp.mem_support_iff,Finsupp.curry_apply]

variable [Fintype J]

theorem diagonal_exponent (m : (A × J) →₀ ℕ) :
    m.mapDomain Prod.snd = ∑ i, rowExp (1 : Equiv.Perm A) m i := by
  induction m using steps with
  | hz =>
    have he (i : A) : rowExp (J := J) (1 : Equiv.Perm A) 0 i = 0 := by
      ext j
      simp [rowExp]
    simp only [Finsupp.mapDomain_zero,he,sum_const_zero]
  | hs m k ih =>
    obtain ⟨i,j⟩ := k
    rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,ih,
      ← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun l => rowExp (1 : Equiv.Perm A)
        (m + Finsupp.single (i,j) 1) l) (mem_univ i),add_assoc]
    congr 1
    · exact sum_congr rfl fun l hl =>
        (Rank.Multi.exp_add_other 1 m i j (mem_erase.mp hl).1).symm
    · exact (Rank.Multi.exp_add 1 m i j).symm

variable [Fintype F]

set_option maxHeartbeats 900000 in
theorem diagonal_integral (x : A → Lattice p (F × (J →₀ ℕ))) (z : A → F) (n : J →₀ ℕ) :
    diagonal (rowProduct (B := fun _ => F) (1 : Equiv.Perm A) (fun i => includeFinite (x i)))
        (z,n) =
      (padicValSubring p).subtype
        (∑ t ∈ choices x z, if (∑ i, t i) = n then ∏ i, x i (z i,t i) else 0) := by
  let r := rowExp (J := J) (1 : Equiv.Perm A)
  let idx (t : A → (J →₀ ℕ)) := (z,r.symm t)
  have hi : Function.Injective idx := fun _ _ h => r.symm.injective (Prod.mk.inj h).2
  let y := rowProduct (B := fun _ => F) (1 : Equiv.Perm A) (fun i => includeFinite (x i))
  have hy (w : A → F) (m : (A × J) →₀ ℕ) :
      y (w,m) = ∏ i, (padicValSubring p).subtype (x i (w i,r m i)) := by
    change (∏ i, includeFinite (x i) (w i,r m i)) = _
    exact prod_congr rfl fun _ _ => Rank.Tate.include_apply _ _
  change diagonal y (z,n) = _
  rw [apply_eq_tsum_matrixEntry,tsum_eq_sum (s := (choices x z).image idx)]
  · rw [sum_image hi.injOn,map_sum]
    refine sum_congr rfl fun t _ => ?_
    change diagonal (basis p z (r.symm t)) (z,n) * y (z,r.symm t) = _
    rw [diagonal,rename_basis,basis_apply,diagonal_exponent,hy]
    simp only [r,Equiv.apply_symm_apply,true_and]
    by_cases ht : (∑ i, t i) = n
    · rw [ite_eq_left ht.symm,ite_eq_left ht,one_mul,map_prod]
    · rw [ite_eq_right (Ne.symm ht),ite_eq_right ht,zero_mul,map_zero]
  · rintro ⟨w,m⟩ hout
    change diagonal (basis p w m) (z,n) * y (w,m) = 0
    rw [diagonal,rename_basis,basis_apply]
    split
    next he =>
      obtain ⟨rfl,_⟩ := he
      rw [one_mul,hy]
      by_contra hn
      apply hout
      refine mem_image.mpr ⟨r m,mem_choices.mpr ?_,?_⟩
      · intro i hz
        exact prod_ne_zero_iff.mp hn i (mem_univ _) (by rw [hz,map_zero])
      · simp only [idx,r.symm_apply_apply]
    next => exact zero_mul _

variable [Fintype E] {e : E → ℕ} {f : F → ℕ} {b : J → ℂ_[p]}
variable {L : IntegralMap p E F J} {T : IntegralMap p (A → E) (A → F) J}

omit [Fintype J] [Fintype F] [Fintype E] in
theorem choice_height (h : Noninc e f (Rank.Tate.extend L)) (w : A → E) (z : A → F)
    {t : A → (J →₀ ℕ)} (ht : t ∈ choices (zeroColumns L w) z) (i : A) :
    f (z i) + (t i).degree ≤ e (w i) := by
  refine le_of_not_gt fun hn => mem_choices.mp ht i ?_
  apply Subtype.ext
  exact (integral_coeff L (w i) 0 (z i) (t i)).trans (h _ _ _ _ (by simpa using hn))

set_option maxHeartbeats 900000 in
theorem cross_top_integral (hb : ∀ j, ‖b j‖ ≤ 1) (h : Noninc e f (Rank.Tate.extend L))
    (hT : Rank.Tate.extend T = cross A 1 (q := 1) (by simp) hb (Rank.Tate.extend L))
    (w : A → E) (m : J →₀ ℕ) (z : A → F) (n : J →₀ ℕ)
    (he : sumWeight A f z + n.degree = sumWeight A e w + m.degree) :
    T (unitVec _ (w,m)) (z,n) =
      ∑ t ∈ choices (zeroColumns L w) z,
        if m + (∑ i, t i) = n then ∏ i, zeroColumns L w i (z i,t i) else 0 := by
  apply (padicValSubring p).subtype_injective
  rw [integral_coeff,hT,top_shift (cross_noninc A 1 (q := 1) (by simp) hb h)
    (cross_var A 1 (q := 1) (by simp) hb (Rank.Tate.extend L)) w m z n he,shift_coeff]
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm,cross_constant]
    simp only [integral_basis]
    rw [diagonal_integral]
    apply congrArg (padicValSubring p).subtype
    refine sum_congr rfl fun t _ => ?_
    have hi : (∑ i, t i) = n - m ↔ m + (∑ i, t i) = n := by
      rw [eq_comm,tsub_eq_iff_eq_add_of_le hm,add_comm,eq_comm]
    exact if_congr hi rfl rfl
  · rw [ite_eq_right hm]
    suffices (∑ t ∈ choices (zeroColumns L w) z,
        if m + (∑ i, t i) = n then ∏ i, zeroColumns L w i (z i,t i) else 0) = 0 by
      rw [this,map_zero]
    refine sum_eq_zero fun t _ => ite_eq_right ?_
    intro heq
    apply hm
    rw [← heq]
    exact le_self_add

end Fruit.Silent.Tate
end

noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset MvPolynomial
open Fruit.Rank.Line (Mon)
open Fruit.Rank.Tate (Lattice unitVec wordWeight)
open Fruit.Thin.Ordered
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A B E F K : Type} [Field K] [Fintype B]
variable (φ : padicValSubring p →+* K) {e : E → ℕ} {f : F → ℕ}
variable {L : IntegralMap p E F (Option B)}

omit [Fintype B] in
theorem symbol_coeff {G : Type} (x : (G × Mon B) →₀ K) (z : G) (n : Mon B) :
    (Model.group B K G x z).coeff n = x (z,n) :=
  congrArg (fun v : Mon B →₀ K => v n)
    ((basisMonomials (Option B) K).repr.apply_symm_apply (x.curry z))

/- Expand over the original support, allowing coefficients to die under the field map. -/
theorem group_portion (x : Lattice p (F × Mon B)) (h : ℕ) (z : F) :
    Model.group B K F (Sigil.portion φ (wordWeight f) h x) z =
      ∑ u ∈ (x.curry z).support, monomial u
        (if f z + u.degree = h then φ (x (z,u)) else 0) := by
  ext n
  rw [symbol_coeff,Sigil.portion_apply,coeff_sum]
  simp only [coeff_monomial,sum_ite_eq',wordWeight]
  by_cases hn : n ∈ (x.curry z).support
  · by_cases hd : f z + n.degree = h <;> simp [hd,hn]
  have hz : x.curry z n = 0 := Finsupp.notMem_support_iff.mp hn
  rw [Finsupp.curry_apply] at hz
  simp [hz,hn]

variable [Fintype A]

theorem product_portion (x : A → Lattice p (F × Mon B)) (h : A → ℕ) (z : A → F)
    (m n : Mon B) :
    (monomial m (1 : K) *
      ∏ i, Model.group B K F (Sigil.portion φ (wordWeight f) (h i) (x i)) (z i)).coeff n =
    ∑ t ∈ choices x z, if m + (∑ i, t i) = n then
      ∏ i, (if f (z i) + (t i).degree = h i then φ (x i (z i,t i)) else 0) else 0 := by
  simp_rw [group_portion]
  rw [prod_univ_sum,mul_sum,coeff_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← monomial_sum_prod,monomial_mul_monomial,one_mul,coeff_monomial]

omit [Fintype B] in
theorem choice_top_iff (h : Noninc e f (Rank.Tate.extend L)) (w : A → E) (m : Mon B)
    (z : A → F) (n : Mon B) {t : A → Mon B} (ht : t ∈ choices (zeroColumns L w) z)
    (hn : m + (∑ i, t i) = n) :
    sumWeight A f z + n.degree = sumWeight A e w + m.degree ↔
      ∀ i, f (z i) + (t i).degree = e (w i) := by
  have hu := Finset.sum_eq_sum_iff_of_le (s := univ)
    (f := fun i => f (z i) + (t i).degree) (g := fun i => e (w i))
    (fun i _ => choice_height h w z ht i)
  simp only [sum_add_distrib,mem_univ,forall_const] at hu
  rw [← hu,← hn,map_add,map_sum,sumWeight,sumWeight]
  omega

variable [Fintype E] [Fintype F] {b : Option B → ℂ_[p]}
variable {T : IntegralMap p (A → E) (A → F) (Option B)}

set_option maxHeartbeats 1000000 in
theorem cross_symbol (hb : ∀ j, ‖b j‖ ≤ 1)
    (h : Noninc e f (Rank.Tate.extend L))
    (hT : Rank.Tate.extend T = cross A 1 (q := 1) (by simp) hb (Rank.Tate.extend L))
    (w : A → E) (m : Mon B) (z : A → F) :
    Model.group B K _ (Sigil.portion φ (wordWeight (sumWeight A f))
      (sumWeight A e w + m.degree) (T (unitVec _ (w,m)))) z =
      monomial m (1 : K) * ∏ i, Model.group B K _ (Sigil.hat φ e f L (w i)) (z i) := by
  ext n
  rw [symbol_coeff,Sigil.portion_apply]
  change (if sumWeight A f z + n.degree = sumWeight A e w + m.degree
    then φ (T (unitVec _ (w,m)) (z,n)) else 0) =
    (monomial m (1 : K) *
      ∏ i, Model.group B K F (Sigil.portion φ (wordWeight f) (e (w i))
        (zeroColumns L w i)) (z i)).coeff n
  rw [product_portion]
  by_cases he : sumWeight A f z + n.degree = sumWeight A e w + m.degree
  · rw [ite_eq_left he,cross_top_integral hb h hT w m z n he,map_sum]
    refine sum_congr rfl fun t ht => ?_
    by_cases hn : m + (∑ i, t i) = n
    · rw [ite_eq_left hn,ite_eq_left hn,map_prod]
      have hh := (choice_top_iff h w m z n ht hn).mp he
      exact prod_congr rfl fun i _ => (ite_eq_left (hh i)).symm
    · rw [ite_eq_right hn,ite_eq_right hn,map_zero]
  rw [ite_eq_right he]
  symm
  refine sum_eq_zero fun t ht => ?_
  split
  next hn =>
    have hl := mt (choice_top_iff h w m z n ht hn).mpr he
    obtain ⟨i,hi⟩ := not_forall.mp hl
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  next => rfl

section Stage

variable (B A : Type) [Fintype B] [Fintype A] (t : ℕ)
variable {b : Option B → ℂ_[p]}
variable {L : IntegralMap p (Stage.Seat B (t+1)) (Stage.Seat B t) (Option B)}
variable {T : IntegralMap p (A → Stage.Seat B (t+1)) (A → Stage.Seat B t) (Option B)}

set_option maxHeartbeats 1000000 in
theorem cross_lift (hb : ∀ j, ‖b j‖ ≤ 1)
    (h : Noninc (Stage.depth B (t+1)) (Stage.depth B t) (Rank.Tate.extend L))
    (_hs : Semimap (Rank.Tate.extend L) 1 1 b)
    (hT : Rank.Tate.extend T = cross A 1 (q := 1) (by simp) hb (Rank.Tate.extend L))
    (x : Sigil.letters B A (t+1)) :
    Sigil.portion φ (Sigil.measure B A t) (Sigil.measure B A (t+1) x) (T (unitVec _ x)) =
      Model.lift (Sigil.shelves B) A t (Sigil.row φ B t L) (unitVec K x) := by
  obtain ⟨w,m⟩ := x
  apply (Model.group B K (A → Model.Letter (Sigil.shelves B) t)).injective
  ext z : 1
  rw [Model.lift_unit]
  exact cross_symbol φ hb h hT w m z

end Stage
end Fruit.Silent.Tate
end
end

/- FiberSymbol -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Symbol

open Fruit.Rank.Line Fruit.Rank.Chart Fruit.Rank.Tate
open Fruit.Thin.Ordered.Model

variable {B I J R K : Type} [CommRing R] [Field K]
variable (φ : R →+* K) {N : ℕ}

/-- A homogeneous component followed by scalar change. -/
def part (w : I → ℕ) (N : ℕ) : (I →₀ R) →ₛₗ[φ] (I →₀ K) where
  toFun x := (x.filter (fun i => w i = N)).mapRange φ (map_zero φ)
  map_add' x y := by
    ext i
    simp only [Finsupp.mapRange_apply,Finsupp.filter_apply,Finsupp.add_apply]
    split <;> simp
  map_smul' r x := by
    ext i
    simp only [Finsupp.mapRange_apply,Finsupp.filter_apply,Finsupp.smul_apply,smul_eq_mul]
    split <;> simp

lemma part_apply (w : I → ℕ) (N : ℕ) (x : I →₀ R) (i : I) :
    part φ w N x i = if w i = N then φ (x i) else 0 := by
  change φ ((x.filter (fun i => w i = N)) i) = _
  rw [Finsupp.filter_apply]
  split <;> simp

lemma part_unit (w : I → ℕ) (N : ℕ) (i : I) :
    part φ w N (unitVec R i) = if w i = N then unitVec K i else 0 := by
  ext j
  rw [part_apply]
  by_cases h : j = i
  · subst j
    split <;> simp [unitVec]
  · by_cases e : w i = N <;> simp [unitVec,Finsupp.single_eq_of_ne h,e]

lemma part_atom (N : ℕ) (u : B →₀ ℕ) (k : ℕ) :
    part φ indexWeight N (atom R u k) = if u.degree = N then atom K u k else 0 :=
  part_unit φ indexWeight N (u,k)

lemma part_below {w : I → ℕ} {H : ℕ} {x : I →₀ R} (hx : x ∈ slice R w H) (hl : H < N) :
    part φ w N x = 0 := by
  ext i
  rw [part_apply,Finsupp.zero_apply]
  split
  · rename_i hi
    rw [vanishes hx i (hl.trans_eq hi.symm),map_zero]
  · rfl

lemma atom_slice {u : B →₀ ℕ} (k : ℕ) (h : u.degree ≤ N) :
    atom R u k ∈ slice R indexWeight N := unit_mem (i := (u,k)) h

/-- Verifying the top coefficient on each generator suffices on the full slice. -/
lemma on_units (w : I → ℕ) (g : J → ℕ) (f : (I →₀ R) →ₗ[R] (J →₀ R))
    (d : (I →₀ K) →ₗ[K] (J →₀ K))
    (hf : ∀ i, f (unitVec R i) ∈ slice R g (w i) ∧
      part φ g (w i) (f (unitVec R i)) = d (unitVec K i))
    {x : I →₀ R} (hx : x ∈ slice R w N) :
    part φ g N (f x) = d (part φ w N x) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,hi,rfl⟩ := h
    rw [part_unit]
    rcases hi.eq_or_lt with he | hl
    · subst N
      rw [ite_eq_left rfl,(hf i).2]
    · rw [ite_eq_right hl.ne,map_zero,part_below φ (hf i).1 hl]
  | zero => simp
  | add x y _ _ ih jh => rw [map_add,map_add,ih,jh,map_add,map_add]
  | smul c x _ ih => rw [map_smul,map_smulₛₗ,ih,map_smulₛₗ,map_smul]

lemma down_part (δ : R) (i : B) {x : Space B R} (hx : x ∈ slice R indexWeight N) :
    part φ indexWeight N (down δ i x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨u,k⟩,hu,rfl⟩ := h
    change u.degree ≤ N at hu
    change part _ _ _ (down δ i (atom R u k)) = 0
    rw [down,operator_atom,map_smulₛₗ,part_atom]
    by_cases hi : u i = 0
    · simp [hi]
    have he := sub_degree (inc_le hi)
    rw [degree_inc] at he
    rw [ite_eq_right (by omega),smul_zero]
  | zero => simp
  | add x y _ _ ih jh => rw [map_add,map_add,ih,jh,zero_add]
  | smul c x _ ih => rw [map_smul,map_smulₛₗ,ih,smul_zero]

lemma times_part (x : Space B R) :
    part φ indexWeight N (timesX B R x) = timesX B K (part φ indexWeight N x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ih jh => rw [map_add,map_add,ih,jh,map_add,map_add]
  | single z c =>
    obtain ⟨u,k⟩ := z
    have he : Finsupp.single (u,k) c = c • atom R u k := by
      rw [atom,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,map_smulₛₗ,map_smulₛₗ,map_smul,timesX,operator_atom,part_atom,part_atom]
    split
    · rw [timesX,operator_atom]
    · rw [map_zero]

variable [Fintype B]

omit [Fintype B] in
lemma nodes_map {a : B → R} (ha : Nodes a) : Nodes (φ ∘ a) := by
  refine ⟨fun i => (ha.1 i).map φ,fun i j hij => ?_⟩
  rw [Function.comp_apply,Function.comp_apply,← map_sub]
  exact (ha.2 i j hij).map φ

def weights (s : B → Rˣ) (i : B) := Units.map φ.toMonoidHom (s i)

def principal (a : B → K) (s : B → Kˣ) : Option (Option B) → Module.End K (Space B K)
  | none => 1
  | some j => axis a s j

lemma line_part (F : Frame B R) (j : Option (Option B)) {x : Space B R}
    (hx : x ∈ slice R indexWeight N) :
    part φ indexWeight N (Fruit.Fiber.Row.lineMult F j x) =
      principal (φ ∘ F.a) (weights φ F.s) j (part φ indexWeight N x) := by
  rcases j with _ | (_ | i)
  · rfl
  · exact times_part φ x
  · rw [Fruit.Fiber.Row.lineMult,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,
      LinearMap.smul_apply,one_apply_eq_self,map_smulₛₗ,map_sub,map_add,down_part φ 1 i hx,
      zero_add,times_part,map_smulₛₗ,principal,axis,LinearMap.smul_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self]
    rfl

lemma column_slice (a : B → R) (δ : R) (j : Option B) {x : Space B R}
    (hx : x ∈ slice R indexWeight N) :
    column a δ j x ∈ slice R indexWeight (N+1) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨u,k⟩,hu,rfl⟩ := h
    change u.degree ≤ N at hu
    change column a δ j (atom R u k) ∈ _
    have hz : atom R u k ∈ slice R indexWeight (N+1) := atom_slice _ (by omega)
    have hs (i : B) (l : ℕ) : atom R (u+inc i) l ∈ slice R indexWeight (N+1) :=
      atom_slice l (by rw [map_add,degree_inc]; omega)
    cases j with
    | none =>
      rw [Rank.Line.star]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hz) (Submodule.sum_mem _ fun i _ => hs i _)
    | some i =>
      rw [pivot]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (hs i _) (Submodule.smul_mem _ _ (hs i _)))
        (Submodule.smul_mem _ _ hz)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ ih jh => rw [map_add]; exact Submodule.add_mem _ ih jh
  | smul c x _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

lemma column_part (a : B → R) (δ : R) (j : Option B) {x : Space B R}
    (hx : x ∈ slice R indexWeight N) :
    part φ indexWeight (N+1) (column a δ j x) =
      column (φ ∘ a) 0 j (part φ indexWeight N x) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨u,k⟩,hu,rfl⟩ := h
    change u.degree ≤ N at hu
    change part _ _ _ (column a δ j (atom R u k)) = column _ _ _ (part _ _ _ (atom R u k))
    have hz : u.degree ≠ N+1 := by omega
    cases j with
    | none =>
      rw [Rank.Line.star,map_sub,map_smulₛₗ,part_atom,ite_eq_right hz,smul_zero,map_sum,part_atom]
      simp only [part_atom,map_add,degree_inc,add_left_inj]
      split
      · rw [Rank.Line.star,zero_mul,zero_smul]
      · rw [sum_const_zero,sub_zero,map_zero]
    | some i =>
      rw [pivot,map_sub,map_sub,map_smulₛₗ,map_smulₛₗ]
      simp only [part_atom,map_add,degree_inc,add_left_inj,ite_eq_right hz,smul_zero,sub_zero]
      split
      · rw [pivot,zero_mul,zero_smul,sub_zero,Function.comp_apply]
      · simp
  | zero => simp
  | add x y _ _ ih jh => rw [map_add,map_add,ih,jh,map_add,map_add]
  | smul c x _ ih => rw [map_smul,map_smulₛₗ,ih,map_smulₛₗ,map_smul]

theorem power_part (a : B → R) (δ : R) (v : Mon B) {x : Space B R}
    (hx : x ∈ slice R indexWeight N) :
    power a δ v x ∈ slice R indexWeight (N+v.degree) ∧
    part φ indexWeight (N+v.degree) (power a δ v x) =
      power (φ ∘ a) 0 v (part φ indexWeight N x) := by
  induction hd : v.degree generalizing v with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff _).mp hd,power_zero,power_zero,add_zero,
      one_apply_eq_self,one_apply_eq_self]
    exact ⟨hx,rfl⟩
  | succ d ih =>
    obtain ⟨w,j,rfl⟩ := peel (show 0 < v.degree by omega)
    rw [map_add,degree_inc] at hd
    obtain ⟨hm,he⟩ := ih w (by omega)
    rw [power_inc,power_inc,mul_apply_eq_comp,mul_apply_eq_comp,← Nat.add_assoc N d 1]
    exact ⟨column_slice _ _ _ hm,(column_part φ a δ j hm).trans (by rw [he])⟩

theorem free_part (a : B → R) (δ : R) (E : Finset B) (t : ℕ) {x : Source E t →₀ R}
    (hx : x ∈ slice R (wordWeight (generatorShift E t)) N) :
    part φ indexWeight N (freeAug a δ E t x) =
      freeAug (φ ∘ a) 0 E t (part φ (wordWeight (generatorShift E t)) N x) := by
  refine on_units φ _ _ _ _ ?_ hx
  rintro ⟨e,v⟩
  rw [free_unit,free_unit]
  have hs : seedVector R E t e ∈ slice R indexWeight (generatorShift E t e) := by
    cases e with
    | inl k => exact atom_slice _ (by rw [map_zero]; exact le_rfl)
    | inr i => exact atom_slice _ (by rw [degree_inc]; exact le_rfl)
  have he : part φ indexWeight (generatorShift E t e) (seedVector R E t e) =
      seedVector K E t e := by
    cases e <;> simp [seedVector,generatorShift,part_atom,degree_inc]
  have hp := power_part φ a δ v hs
  rw [he] at hp
  exact hp

open Polynomial in
omit [Fintype B] in
lemma pack_zero (P : R[X]) :
    pack (0 : B →₀ ℕ) P ∈ slice R indexWeight 0 ∧
      part φ indexWeight 0 (pack (0 : B →₀ ℕ) P) = pack 0 (P.map φ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [map_add,map_add,hp.2,hq.2,Polynomial.map_add,map_add]
    exact ⟨Submodule.add_mem _ hp.1 hq.1,rfl⟩
  | monomial k c =>
    rw [pack_term,map_smulₛₗ,part_atom,map_zero,ite_eq_left rfl,
      Polynomial.map_monomial,pack_term]
    exact ⟨Submodule.smul_mem _ _ (atom_slice k (by rw [map_zero])),rfl⟩

lemma coordinate_map (a : B → R) (e : Option B) :
    (coordinate a e).map φ = coordinate (φ ∘ a) e := by
  cases e <;> simp [coordinate,root,minor,Polynomial.map_prod]

theorem col_part (a : B → R) (δ : R) {x : Columns B →₀ R}
    (hx : x ∈ slice R (wordWeight (fun _ : Option B => 0)) N) :
    part φ indexWeight N (colAug a δ x) =
      colAug (φ ∘ a) 0 (part φ (wordWeight (fun _ : Option B => 0)) N x) := by
  refine on_units φ _ _ _ _ ?_ hx
  rintro ⟨e,v⟩
  rw [colAug,colAug,LinearMap.comp_apply,LinearMap.comp_apply,change_unit,change_unit,
    evaluate_pack,evaluate_pack]
  obtain ⟨hm,he⟩ := pack_zero (B := B) φ (coordinate a e)
  have hp := power_part φ a δ v hm
  rw [he,coordinate_map] at hp
  exact hp

end Fruit.Fiber.Symbol
end

open Finset Dwork
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Symbol

open Fruit.Rank.Line Fruit.Rank.Tate Fruit.Thin.Ordered.Model
open Fruit.Stage

variable {K B : Type} [Field K] [Fintype B] [DecidableEq B]
variable {p t n : ℕ} [Fact p.Prime] (φ : padicValSubring p →+* K)
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B)

theorem alpha_nodes : Nodes (Sigil.alpha φ S) :=
  nodes_map φ S.nodes

lemma panel_filtered (ht : t ≤ Fintype.card B+1) :
    Filtered (wordWeight (depth B t)) indexWeight (panel hb S t ht).aug := by
  have he := (panel hb S t ht).filtered_aug
  rw [panel_source,panel_target] at he
  exact he

/-- Both presentations have the same principal specialization,
including the presentation with one relation at height zero. -/
theorem panel_part (ht : t ≤ Fintype.card B+1) {x : Lattice p (Jet B t)}
    (hx : x ∈ slice (padicValSubring p) (wordWeight (depth B t)) n) :
    part φ indexWeight n ((panel hb S t ht).aug x) =
      aug (Sigil.shelves B) (Sigil.alpha φ S) t (Sigil.portion φ (wordWeight (depth B t)) n x) := by
  cases t with
  | zero => exact col_part φ S.frame.a 1 hx
  | succ t => exact free_part φ S.frame.a 1 (shelf B t) (t+1) hx

variable (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B))

/-- Recover the identity over the valuation ring before scalar change. -/
lemma integral_square (U : Passage hb S t ht j) (x : Lattice p (Jet B (t+1))) :
    (panel hb S t (by omega)).aug (U.send x) =
      Fruit.Fiber.Row.lineMult S.frame j ((panel hb S (t+1) ht).aug x) := by
  have he := U.works (includeFinite x)
  rw [Stage.read,Stage.read,Stage.line,extend_apply,extend_apply,extend_apply,extend_apply] at he
  apply Finsupp.ext
  intro i
  apply Subtype.ext
  have hi := DFunLike.congr_fun he i
  rw [include_apply,include_apply] at hi
  exact hi

theorem portion_square (U : Passage hb S t ht j) {x : Lattice p (Jet B (t+1))}
    (hx : x ∈ slice (padicValSubring p) (wordWeight (depth B (t+1))) n) :
    aug (Sigil.shelves B) (Sigil.alpha φ S) t
        (Sigil.portion φ (wordWeight (depth B t)) n (U.send x)) =
      principal (Sigil.alpha φ S) (Sigil.scales φ S) j
        (aug (Sigil.shelves B) (Sigil.alpha φ S) (t+1)
          (Sigil.portion φ (wordWeight (depth B (t+1))) n x)) := by
  have hU : U.send x ∈ slice (padicValSubring p) (wordWeight (depth B t)) n := U.filt n hx
  have ha : (panel hb S (t+1) ht).aug x ∈ slice (padicValSubring p) indexWeight n :=
    panel_filtered hb S ht n hx
  rw [← panel_part φ hb S (by omega) hU,integral_square,← panel_part φ hb S ht hx]
  exact line_part φ S.frame j ha

theorem law_of_passage (U : Passage hb S t ht j) :
    RowLaw (Sigil.shelves B) (Sigil.alpha φ S) t (Sigil.row φ B t U.send)
      (principal (Sigil.alpha φ S) (Sigil.scales φ S) j) := by
  intro e
  let k : Jet B (t+1) := (e,0)
  let h := depth B (t+1) k.1
  let x := unitVec (padicValSubring p) k
  have he : wordWeight (depth B (t+1)) k = h := by
    change h + (0 : Mon B).degree = h
    rw [map_zero,add_zero]
  have hx : x ∈ slice (padicValSubring p) (wordWeight (depth B (t+1))) h :=
    unit_mem he.le
  constructor
  · suffices ∀ z : Jet B t, Sigil.portion φ (wordWeight (depth B t)) h (U.send x) z ≠ 0 →
        wordWeight (depth B t) z = h from this
    intro z hz
    by_contra hn
    rw [Sigil.portion_apply,ite_eq_right hn] at hz
    exact hz rfl
  · have hφ : Sigil.portion φ (wordWeight (depth B (t+1))) h x = unitVec K k :=
      (part_unit φ (wordWeight (depth B (t+1))) h k).trans (ite_eq_left he)
    have htop := portion_square φ hb S ht j U hx
    exact htop.trans (congrArg (fun y : Jet B (t+1) →₀ K =>
      principal (Sigil.alpha φ S) (Sigil.scales φ S) j
        (aug (Sigil.shelves B) (Sigil.alpha φ S) (t+1) y)) hφ)

theorem row_law :
    RowLaw (Sigil.shelves B) (Sigil.alpha φ S) t
      (Sigil.row φ B t (passage hb S ht j).send)
      (match j with
       | none => 1
       | some i => axis (Sigil.alpha φ S) (Sigil.scales φ S) i) := by
  cases j <;> exact law_of_passage φ hb S ht _ (passage hb S ht _)

end Fruit.Fiber.Symbol
end
end

/- Stencil -/
section
open Finset Dwork Equiv TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage
open Rank.Line Rank.Tate Thin.Ordered
open Sigil (shelves)
open Silent.Tate (Noninc)

variable {p t : ℕ} [Fact p.Prime] {B K : Type} [Field K] [Fintype B] [DecidableEq B]
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B) (φ : padicValSubring p →+* K)

theorem constant_unit (hs : S.Clear) (i : Option B) : IsUnit (Pivot.tc (S.β i)) := by
  apply unit_lift
  rw [Pivot.tc,padicRed_teichLift]
  exact fun h => hs i ((padicResidueLift p).injective (h.trans (map_zero _).symm))

def units (hs : S.Clear) (i : Option B) : Kˣ :=
  Units.map φ.toMonoidHom (constant_unit S hs i).unit

lemma units_val (hs : S.Clear) (i : Option B) :
    (S.units φ hs i:K) = φ (Pivot.tc (S.β i)) := rfl

def inked (t : ℕ) (j : Option (Option B)) : Model.Image (shelves B) K t :=
  if ht : t ≤ Fintype.card B then
    Sigil.row φ B t (passage hb S (Nat.succ_le_succ ht) j).send
  else 0

lemma inked_eq (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    inked hb S φ t j = Sigil.row φ B t (passage hb S ht j).send :=
  dif_pos (Nat.le_of_succ_le_succ ht)

def stencil : Model.Arrows (shelves B) K (Option B) where
  unit t := inked hb S φ t none
  column t i := inked hb S φ t (some i)

theorem stencil_correct :
    Model.Correct (shelves B) (Sigil.alpha φ S) (Sigil.scales φ S)
      (Function.Embedding.refl _) (stencil hb S φ) := by
  intro t ht
  have hu := Nat.succ_le_succ ht
  constructor
  · change Model.RowLaw _ _ _ (inked hb S φ t none) _
    rw [inked_eq hb S φ hu]
    exact Fiber.Symbol.row_law φ hb S hu none
  intro i
  change Model.RowLaw _ _ _ (inked hb S φ t (some i)) _
  rw [inked_eq hb S φ hu]
  exact Fiber.Symbol.row_law φ hb S hu (some i)

lemma step_lower (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Lower (wordWeight (depth B (t+1))) (wordWeight (depth B t)) (passage hb S ht j).send := by
  intro x y hxy
  exact vanishes ((passage hb S ht j).filt _ (unit_mem le_rfl)) y hxy

theorem step_noninc (ht : t+1 ≤ Fintype.card B+1) (j : Option (Option B)) :
    Noninc (depth B (t+1)) (depth B t) (step hb S ht j) := by
  intro e v f u h
  change Rank.Tate.extend (passage hb S ht j).send (Rank.Tate.basis p (e,v)) (f,u) = 0
  rw [Rank.Tate.extend_matrix,step_lower hb S ht j (e,v) (f,u) h,Subring.coe_zero]

lemma shelf_legal {k : ℕ} (hk : k ≤ Fintype.card B+1) :
    (shelves B k).card = k-1 := shelf_card _ (by omega)

end Fruit.Stage
end
end

/- WordLevel -/
section
open Equiv Finset Module Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Word.Column
open Slots

variable {A B J K C D : Type} [Fintype A] [Fintype B] [Field K]
    {ε t h d k r : ℕ} (E : ℕ → Finset B)

/-- The entire homogeneous layer, before taking the row character. -/
def space (A J K : Type) [Fintype A] [Field K] (ε h t : ℕ) :
    Submodule K (Model.Chain E A J K ε t) :=
  { carrier := {x | Model.Level E ε h t x}
    zero_mem' := ⟨fun _ _ => rfl, fun _ _ hz => (hz rfl).elim⟩, add_mem' := by
      intro x y hx hy
      constructor
      · intro M hm
        rw [Pi.add_apply, hx.1 M hm, hy.1 M hm, add_zero]
      · intro M z hz
        by_cases hu : x M z = 0
        · exact hy.2 M z fun hv => hz (by rw [Pi.add_apply, Finsupp.add_apply, hu, hv, add_zero])
        · exact hx.2 M z hu
    smul_mem' := by
      intro c x hx
      constructor
      · intro M hm
        rw [Pi.smul_apply, hx.1 M hm, smul_zero]
      · intro M z hz
        exact hx.2 M z fun hu => hz (by rw [Pi.smul_apply, Finsupp.smul_apply, hu, smul_zero]) }

lemma level (x : space E A J K ε h t) : Model.Level E ε h t x.val := x.property

def move (K : Type) [Field K] (n : ℕ) (π : Perm A) : Module.End K (Model.Dict E A K n) :=
  (Finsupp.domLCongr ((π.arrowCongr (Equiv.refl (Model.Letter E n))).prodCongr
    (Equiv.refl (Rank.Line.Mon B)))).toLinearMap

omit [Fintype A] in
lemma move_apply (n : ℕ) (π : Perm A) (x : Model.Dict E A K n)
    (w : A → Model.Letter E n) (v : Rank.Line.Mon B) :
    move E K n π x (w,v) = x (w ∘ π,v) := rfl

omit [Fintype A] in
lemma move_single (n : ℕ) (π : Perm A) (w : A → Model.Letter E n)
    (v : Rank.Line.Mon B) (a : K) :
    move E K n π (Finsupp.single (w,v) a) = Finsupp.single (w ∘ π.symm,v) a := by
  rw [move, LinearEquiv.coe_coe, Finsupp.domLCongr_single]
  rfl

def act (J K : Type) [Field K] (ε h t : ℕ) (π : Perm A) :
    Module.End K (space E A J K ε h t) where
  toFun x := ⟨fun M => move E K (ε+t) π (x.val M), by
    constructor
    · intro M hM
      dsimp only
      rw [(level E x).1 M hM, map_zero]
    · rintro M ⟨w,v⟩ hz
      have he : Model.weight E (ε+t) (w ∘ π) = Model.weight E (ε+t) w :=
        Equiv.sum_comp π (fun i => Model.offset E (ε+t) (w i))
      rw [move_apply] at hz
      exact (congrArg (· + v.degree) he.symm).trans ((level E x).2 M _ hz)⟩
  map_add' x y := Subtype.ext (funext fun M => map_add (move E K (ε+t) π) (x.val M) (y.val M))
  map_smul' a x := Subtype.ext (funext fun M => map_smul (move E K (ε+t) π) a (x.val M))

def project (e : A ≃ Fin d ⊕ Fin k) (J K : Type) [Field K] (ε h t : ℕ) :=
  Slots.weighted (V := ↥(space E A J K ε h t)) (G := Rows d k) (char K) (fun g => act E J K ε h t (perm e g))

lemma project_apply (e : A ≃ Fin d ⊕ Fin k) (x : space E A J K ε h t) :
    project E e J K ε h t x =
      (Fintype.card (Rows d k) : K)⁻¹ • ∑ g : Rows d k,
        char K g • act E J K ε h t (perm e g) x := by
  simp only [project, Slots.weighted, Slots.average, LinearMap.smul_apply, LinearMap.sum_apply]

lemma project_at (e : A ≃ Fin d ⊕ Fin k) (x : space E A J K ε h t) (M : Finset J) :
    (project E e J K ε h t x).val M =
      (Fintype.card (Rows d k) : K)⁻¹ • ∑ g : Rows d k,
        char K g • move E K (ε+t) (perm e g) (x.val M) := by
  rw [project_apply, Submodule.coe_smul_of_tower, Submodule.coe_sum,
    Pi.smul_apply, Finset.sum_apply]
  rfl

variable [Fintype J]

abbrev Masks (J : Type) [Fintype J] (t : ℕ) := ↥(powersetCard t (univ : Finset J))

section Coordinates
variable (c : Model.Letter E (ε+t) ≃ C ⊕ D)
    (hc : ∀ u, shift (c u) = Model.offset E (ε+t) u)

abbrev Positions (A J : Type) [Fintype A] [Fintype J] (h : ℕ) :=
  Place A (Masks J t) (Option B) c h (fun _ => True)

def read (A J K : Type) [Fintype A] [Fintype J] [Field K] (h : ℕ) :
    space E A J K ε h t →ₗ[K] (Positions E c A J h → K) where
  toFun x z := x.val z.layer.val (z.letter,z.v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hc in
lemma read_injective : Function.Injective (read E c A J K h) := by
  intro x y he
  have zeroOutside (u : space E A J K ε h t) (M : Finset J) (w : A → Model.Letter E (ε+t))
      (v : Rank.Line.Mon B) (hs : ¬(M.card = t ∧ degree c w + v.degree = h)) :
      u.val M (w,v) = 0 := by
    by_contra hn
    apply hs
    constructor
    · by_contra hm
      exact hn (by rw [(level E u).1 M hm]; rfl)
    · simp only [degree, hc]
      exact (level E u).2 M (w,v) hn
  apply Subtype.ext
  funext M
  apply Finsupp.ext
  rintro ⟨w,v⟩
  by_cases hs : M.card = t ∧ degree c w + v.degree = h
  · exact congrFun he ⟨⟨M,mem_powersetCard.mpr ⟨subset_univ _,hs.1⟩⟩, w, v, hs.2, trivial⟩
  rw [zeroOutside x M w v hs, zeroOutside y M w v hs]

def point (hc : ∀ u, shift (c u) = Model.offset E (ε+t) u) (z : Positions E c A J h) (a : K) : space E A J K ε h t :=
  ⟨Pi.single z.layer.val (Finsupp.single (z.letter,z.v) a), by
    constructor
    · intro M hm
      exact Pi.single_eq_of_ne (show M ≠ z.layer.val from
        fun he => hm (he ▸ (mem_powersetCard.mp z.layer.property).2)) _
    · intro M u hu
      by_cases hM : M = z.layer.val
      · subst M
        rw [Pi.single_eq_same] at hu
        have he : u = (z.letter,z.v) := by
          by_contra hn
          exact hu (Finsupp.single_eq_of_ne hn)
        subst u
        simpa only [degree,hc,Model.weight] using z.height
      · exact (hu (by rw [Pi.single_eq_of_ne hM]; rfl)).elim⟩

lemma read_point (z : Positions E c A J h) (a : K) :
    read E c A J K h (point E c hc z a) = Pi.single z a := by
  funext u
  change (Pi.single z.layer.val (Finsupp.single (z.letter,z.v) a) :
    Model.Chain E A J K ε t) u.layer.val (u.letter,u.v) = _
  by_cases he : u = z
  · subst u
    simp
  rw [Pi.single_eq_of_ne he]
  by_cases hm : u.layer.val = z.layer.val
  · have hn : (z.letter,z.v) ≠ (u.letter,u.v) := by
      intro hpair
      exact he (Place.ext (Subtype.ext hm) (congrArg Prod.fst hpair.symm)
        (congrArg Prod.snd hpair.symm))
    rw [hm, Pi.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hn)]
  rw [Pi.single_eq_of_ne hm]
  rfl

def coords (A J K : Type) [Fintype A] [Fintype J] [Field K] (h : ℕ) :
    space E A J K ε h t ≃ₗ[K] (Positions E c A J h → K) := by
  letI := Model.alphabet E (ε+t)
  refine LinearEquiv.ofBijective (read E c A J K h) ⟨read_injective E c hc, ?_⟩
  intro f
  refine ⟨∑ z, point E c hc z (f z), ?_⟩
  rw [map_sum]
  simp_rw [read_point]
  exact Finset.univ_sum_single f

variable [LinearOrder A]

lemma coords_project (e : A ≃ Fin d ⊕ Fin k) (x : space E A J K ε h t) :
    coords E c hc A J K h (project E e J K ε h t x) =
      (action K e False).project (coords E c hc A J K h x) := by
  rw [project_apply, Signed.project_apply, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [map_smul]
  let F : Signed K (Rows d k) (Positions E c A J h) := action K e False
  funext y
  obtain ⟨z,rfl⟩ : ∃ z, F.send g z = y := ⟨_,F.redo g y⟩
  rw [F.push_at]
  have hm : marks False z = ∅ := by ext i; simp [marks_at]
  have hw : F.weight g z = char K g := by simp [F,action,hm,Silent.Tate.twist]
  rw [hw, Pi.smul_apply, smul_eq_mul]
  change char K g * x.val z.layer.val ((z.letter ∘ (perm e g).symm) ∘ perm e g,z.v) =
    char K g * x.val z.layer.val (z.letter,z.v)
  simp [Function.comp_assoc]

end Coordinates

lemma offset_le (n : ℕ) (u : Model.Letter E n) : Model.offset E n u ≤ 1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => cases u <;> simp [Model.offset, Rank.Line.generatorShift]

instance finiteSpace : FiniteDimensional K (space E A J K ε h t) := by
  let := Model.alphabet E (ε+t)
  exact FiniteDimensional.of_injective (read E (ε := ε) (t := t)
    (split (Model.offset E (ε+t))) A J K h)
    (read_injective E _ (shift_split _ (offset_le E _)))

variable [LinearOrder A] [CharZero K]

lemma project_fix (e : A ≃ Fin d ⊕ Fin k) (x : space E A J K ε h t) :
    project E e J K ε h t (project E e J K ε h t x) = project E e J K ε h t x := by
  let c := split (Model.offset E (ε+t))
  let hc := shift_split _ (offset_le E (ε+t))
  apply (coords E (ε := ε) (t := t) c hc A J K h).injective
  rw [coords_project, coords_project]
  exact Signed.project_fix _ (Signed.project_mem _ _)

end Fruit.Word.Column
end
end
