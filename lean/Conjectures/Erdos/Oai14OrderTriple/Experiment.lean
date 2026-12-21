import Conjectures.Erdos.Oai14OrderTriple.Chain
import Conjectures.Erdos.Oai14OrderTriple.Lids

/-
SPDX-License-Identifier: Apache-2.0
Factoring the power-price rig through edge variables, with optional extra scaling of the noise.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
abbrev Vars (D : Type) (n : ℕ) := Edge D n ⊕ D
abbrev Poly (D : Type) (n : ℕ) (A : Type) [Field A] := MvPolynomial (Vars D n) A
abbrev Ext (D : Type) (n : ℕ) (A : Type) [Field A] := MvPolynomial (Option (Vars D n)) A

def marks {R : Type} [One R] (u : D → R) (i : D) := if m i then u i else 1
def edges : Rows D n (Poly D n A) := fun j i => MvPolynomial.X (.inl (j,i))
def extra : D → Poly D n A := fun i => MvPolynomial.X (.inr i)

def pref {R : Type} [Mul R] (v : Rows D n R) : Rows D n R :=
  Fin.induction (motive:=fun _ => D → R) (v 0) fun j r => r * v j.succ

@[simp] lemma pref_zero {R : Type} [Mul R] (v : Rows D n R) : pref v 0 = v 0 := rfl
lemma pref_succ {R : Type} [Mul R] (v : Rows D n R) (j : Fin n) :
    pref v j.succ = pref v j.castSucc * v j.succ := by
  rw [pref,Fin.induction_succ]

def inst (A : Type) [Field A] : Lid.Input A (Vars D n) P.Term where
  var i t := pref edges t.1 i * (if t.2.isSome then marks m extra i else 1)
  integral i t := by
    have hh (j : Fin (n+1)) : pref edges j i ∈ intPoly (Vars D n) A := by
      induction j using Fin.induction with
      | zero => exact intPoly_X _
      | succ j ih =>
        rw [pref_succ]
        exact mul_mem ih (intPoly_X _)
    refine mul_mem (hh _) ?_
    unfold marks
    split_ifs
    · exact intPoly_X _
    all_goals exact one_mem _

variable [CharZero A] [IsAlgClosed A] {b : ℝ}

def signal (x : P.Assign b) : Rows D n (Poly D n A) :=
  fun j i => MvPolynomial.C (e (P.carrier true i j x.1)) +
    ∑ a : P.Piece i, marks m extra i *
      MvPolynomial.C (e (P.win i).d * Seed.value A (x.2 ⟨i,j,a⟩))

variable [Fintype J] [Fintype D]
lemma input_eq (h T : ℝ) (x : P.Assign b) (i : D) :
    Lid.input (P.rig e h T true b) (inst P m A) i x =
      ∑ j, pref edges j i * signal P e m x j i := by
  rw [Lid.input,Rig.signal,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_option,signal,mul_add,Finset.mul_sum]
  simp only [Mux.rig,Mux.coefficient,inst,Option.isSome_none,Option.isSome_some,
    Bool.false_eq_true,↓reduceIte,mul_one,mul_assoc]

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Conjugate letters and the inverse action on roots of unity.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
def intEmb : 𝓞 K →+* A := e.comp (algebraMap (𝓞 K) K)

variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  {b : ℝ} (τ : K →+* ℂ)
lemma reflect_exists : ∃ g : Gal(K/ℚ), ∀ x : K, τ (g x) = star (τ x) := by
  obtain ⟨g,hg⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    τ ((starRingEnd ℂ).comp τ) (Subsingleton.elim (τ.comp (algebraMap ℚ K)) _)
  exact ⟨g.symm,RingHom.congr_fun hg⟩

def reflect := Classical.choose (reflect_exists τ)
lemma reflect_eq (x : K) : τ (reflect τ x) = star (τ x) :=
  Classical.choose_spec (reflect_exists τ) x

def mirror (x : P.Assign b) : Rows D n A := fun j i =>
  e (reflect τ (P.carrier true i j x.1)) +
    ∑ a : P.Piece i, e (reflect τ (P.win i).d) * (Seed.value A (x.2 ⟨i,j,a⟩))⁻¹

variable (σ : A →+* ℂ)
lemma inv_seed (x : Seed b) :
    σ ((Seed.value A x)⁻¹) = star (σ (Seed.value A x)) := by
  rw [map_inv₀]
  apply inv_eq_of_mul_eq_one_right
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma mirror_eq (x : P.Assign b) (j : Fin (n+1)) (i : D) (z : Vars D n → ℂ)
    (hi : m i = false) :
    σ (mirror P e (σ.comp e) x j i) = star ((MvPolynomial.eval₂Hom σ z) (signal P e m x j i)) := by
  have he (y : K) : σ (e (reflect (σ.comp e) y)) = star (σ (e y)) := reflect_eq (σ.comp e) y
  simp [mirror,signal,marks,hi,he,-map_inv₀,inv_seed,star_mul',star_sum]

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Polynomial array before applying the joint power and the penalty marks.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
abbrev Template (K D : Type) [Field K] (n : ℕ) :=
  Sketch D n (MvPolynomial (Edge D n) (𝓞 K))
open MvPolynomial

def printHom (D : Type) (n : ℕ) : MvPolynomial (Edge D n) (𝓞 K) →+* Ext D n A :=
  eval₂Hom (C.comp (intEmb e)) fun u => MvPolynomial.X (some (.inl u))

def ind (D : Type) (n : ℕ) (A : Type) [Field A] : Ext D n A := MvPolynomial.X none
def plugs (A D : Type) [Field A] (n : ℕ) : Rows D n (Ext D n A) :=
  fun j i => MvPolynomial.X (some (.inl (j,i)))

variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

def liftSig (x : P.Assign b) : Rows D n (Ext D n A) :=
  fun j i => rename some (signal P e m x j i)
def liftRef (x : P.Assign b) : Rows D n (Ext D n A) :=
  fun j i => C (mirror P e τ x j i)

def draft (b : ℕ) : Lid.Art A (P.Assign b) D (Vars D n) where
  y i x := (Q.map (printHom e D n)).y (ind D n A) (plugs A D n)
    (liftSig P e m x) (liftRef P e τ x) i
  Z := .of fun i j => C ((b:A)⁻¹) * (Q.map (printHom e D n)).Z (ind D n A) i j
  φ := (Q.map (printHom e D n)).φ (ind D n A)

lemma plain [Fintype J] (b : ℕ) (h T : ℝ) :
    (draft P e m τ Q b).plain (P.rig e h T true b) (inst P m A) := by
  refine ⟨?_,?_,?_⟩
  · intro i x
    unfold draft
    rw [Sketch.map_y,ind,freeze_ind,Sketch.y,sub_self,zero_smul,add_zero]
    have hv : Chain.each freeze (plugs A D n) = edges := by
      funext j k
      exact freeze_var _
    have ha : Chain.each freeze (liftSig P e m x) = signal P e m x := by
      funext j k
      change freeze (rename some _) = _
      generalize signal P e m x j k = r
      induction r using MvPolynomial.induction_on with
      | C r => simp
      | add f g hf hg => simp [hf,hg]
      | mul_X f k hf => simp [hf]
    rw [hv,ha,input_eq]
    apply Chain.final_sum
    · rfl
    · exact pref_succ edges
  · intro i j
    simp only [draft,Matrix.of_apply]
    rw [map_mul,Sketch.map_Z,ind,freeze_ind,Sketch.Z_one,Matrix.zero_apply,mul_zero]
  change freeze ((Q.map (printHom e D n)).φ (ind D n A)) = _
  rw [Sketch.map_φ,ind,freeze_ind,Sketch.φ_one]

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
A column with no conjugate coefficient does not require access to its reflected assignment.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {R : Type} [CommRing R] (Q : Sketch ι n R) (m : ι → Bool) (d : R)
  (v a c u : Rows ι n R)

lemma Sketch.same_y (hq : ∀ t i k, m k = true → Q.inner.adj t i k = 0)
    (hc : ∀ j k, m k = false → c j k = u j k) :
    Q.y d v a c = Q.y d v a u := by
  have he (j : Fin n) :
      Q.inner.adj j *ᵥ c j.castSucc = Q.inner.adj j *ᵥ u j.castSucc := by
    funext i
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    cases h : m k with
    | true => rw [hq _ _ k h,zero_mul,zero_mul]
    | false => rw [hc _ k h]
  have hr (j) : Q.inner.run v a c d j = Q.inner.run v a u d j := by
    induction j using Fin.reverseInduction with
    | last => simp
    | cast j ih => rw [Chain.run_cast,Chain.run_cast,ih,Chain.step,Chain.step,Chain.dest,
        Chain.dest,he]
  rw [Sketch.y,Sketch.y,Chain.final,Chain.final,hr]

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
The three evaluated polynomials over a test field.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open MvPolynomial
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

variable (σ : A →+* B) (z : Option (Vars D n) → B)

def baseVars (z : Option (Vars D n) → B) (u : Edge D n) := z (some (.inl u))
def read (e : K →+* B) := Q.map (eval₂Hom (intEmb e) (baseVars z))

omit [NumberField K] [IsGalois ℚ K] [Fintype D] [CharZero A] [IsAlgClosed A] in
lemma pull (σ : A →+* B) (z : Option (Vars D n) → B) :
    (eval₂Hom σ z).comp (printHom e D n) =
    eval₂Hom (intEmb (σ.comp e)) (baseVars z) := by
  ext p
  · simp [printHom,intEmb]
  · simp [printHom,baseVars]

omit [NumberField K] [IsGalois ℚ K] [Fintype D] [CharZero A] [IsAlgClosed A] in
lemma read_eq :
    (Q.map (printHom e D n)).map (eval₂Hom σ z) =
      read Q z (σ.comp e) := by
  rw [read,← pull e σ z]
  rfl

def reading (x : P.Assign b) :=
  Chain.each (eval₂Hom σ z) (liftSig P e m x)
def reflection (x : P.Assign b) :=
  Chain.each (eval₂Hom σ z) (liftRef P e τ x)

lemma eval_y (b : ℕ) (x : P.Assign b) (i : D) :
    eval₂Hom σ z ((draft P e m τ Q b).y i x) =
      (read Q z (σ.comp e)).y (z none) (fun j k => baseVars z (j,k))
        (reading P e m σ z x) (reflection P e τ σ z x) i := by
  simp only [draft,Sketch.map_y,ind,eval₂Hom_X',read_eq]
  have hv : Chain.each (eval₂Hom σ z) (plugs A D n) =
      (fun j i => baseVars z (j,i)) := by
    funext j i
    exact eval₂Hom_X' .. 
  rw [hv]
  rfl

lemma eval_Z (b : ℕ) :
    (draft P e m τ Q b).Z.map (eval₂Hom σ z) =
      ((b:B)⁻¹) • (read Q z (σ.comp e)).Z (z none) := by
  ext i j : 1
  simp only [draft,Matrix.map_apply,Matrix.of_apply,map_mul,eval₂Hom_C,map_inv₀,map_natCast,
    Sketch.map_Z,read_eq,ind,eval₂Hom_X']
  rfl

lemma eval_φ (b : ℕ) :
    eval₂Hom σ z (draft P e m τ Q b).φ = (read Q z (σ.comp e)).φ (z none) := by
  simp only [draft,Sketch.map_φ,read_eq,ind,eval₂Hom_X']

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Recognize the complex values of the transformed inputs as a mixture with rotated finite noise.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable (τ : K →+* ℂ) (η : D → ℝ)
def carrier (x : J → X) : Stream D n := fun t i => τ (P.carrier true i t x)

def size (i : D) := if m i then Real.exp (η i) else 1
def amplitude (i : D) : ℂ := size m η i * τ (P.win i).d

def noiseCoeff : Coeff D P.Noise n :=
  fun t i u => ∑ a : P.Piece i, if (⟨i,t,a⟩ : P.Noise) = u then amplitude P m τ η i else 0

def turns (z : Option (Vars D n) → ℂ) (i : D) :=
  marks m (fun k => z (some (.inr k))) i / (size m η i : ℂ)

lemma size_pos (i : D) : 0 < size m η i := by unfold size; split <;> positivity

lemma turns_norm (z : Option (Vars D n) → ℂ)
    (hz : ∀ k, ‖z (some (.inr k))‖ = Real.exp (η k)) (i : D) :
    ‖turns m η z i‖ = 1 := by
  rw [turns,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (size_pos _ _ _)]
  unfold size marks
  split <;> simp [hz]

variable [Fintype D]

lemma sum_mix (w : P.Noise → ℂ) (t : Fin (n+1)) (i : D) :
    ∑ u, noiseCoeff P m τ η t i u * w u =
      ∑ a : P.Piece i, amplitude P m τ η i * w ⟨i,t,a⟩ := by
  simp only [noiseCoeff,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

variable [CharZero A] [IsAlgClosed A]
  (σ : A →+* ℂ) (z : Option (Vars D n) → ℂ) {b : ℝ}

lemma reading_mix (x : P.Assign b) :
    reading P e m σ z x = mix (carrier P (σ.comp e)) (noiseCoeff P m (σ.comp e) η)
      (fun u y => turns m η z u.1 * σ (Seed.value A y)) x := by
  funext t i
  simp only [reading,liftSig,Chain.each,MvPolynomial.eval₂Hom_rename,signal,map_add,
    MvPolynomial.eval₂Hom_C,map_sum,map_mul,mix]
  rw [sum_mix P m _ η (fun u => turns m η z u.1 * σ (Seed.value A (x.2 u)))]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : MvPolynomial.eval₂Hom σ (z ∘ some) (marks m extra i) =
      marks m (fun k => z (some (.inr k))) i := by
    unfold marks
    split <;> simp [extra]
  rw [he,amplitude,turns,RingHom.comp_apply]
  have h : (size m η i:ℂ) ≠ 0 := by exact_mod_cast (size_pos m η i).ne'
  field_simp

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
The array acts on the genuine complex conjugate inputs on every column where they are used.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

def NoAdj := ∀ t i k, m k = true → Q.inner.adj t i k = 0

open MvPolynomial
variable (σ : A →+* ℂ) (z : Option (Vars D n) → ℂ) (η : D → ℝ)

omit [Fintype D] in
lemma reflection_eq (x : P.Assign b) (j : Fin (n+1)) (i : D) (hi : m i = false) :
    reflection P e (σ.comp e) σ z x j i = star (reading P e m σ z x j i) := by
  simp only [reflection,reading,Chain.each,liftRef,liftSig,eval₂Hom_C,eval₂Hom_rename]
  exact mirror_eq P e m σ x j i (z ∘ some) hi

lemma eval_vector (hq : NoAdj m Q) (b : ℕ) (x : P.Assign b) :
    (fun i => eval₂Hom σ z ((draft P e m (σ.comp e) Q b).y i x)) =
      (read Q z (σ.comp e)).y (z none) (fun j k => baseVars z (j,k))
       (mix (carrier P (σ.comp e)) (noiseCoeff P m (σ.comp e) η)
        (fun u y => turns m η z u.1 * σ (Seed.value A y)) x)
       (star (mix (carrier P (σ.comp e)) (noiseCoeff P m (σ.comp e) η)
        (fun u y => turns m η z u.1 * σ (Seed.value A y)) x)) := by
  simp only [eval_y]
  rw [← reading_mix P e m η σ z x]
  refine Sketch.same_y _ m _ _ _ _ _ ?_ (reflection_eq P e m σ z x)
  intro t i k hk
  simp [read,Sketch.map,Chain.map,hq t i k hk]

def radii (M : ℝ) (ρ : Rows D n ℝ) (η : D → ℝ) : Option (Vars D n) → ℝ
  | none => -M
  | some (.inl (j,i)) => ρ j i
  | some (.inr i) => η i

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Specialize the uniform estimate to the polynomial power experiment over an algebraic closure.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

lemma reindex {Y : Type} {t : Fintype Y} (u : Fintype Y) {r : D → ℝ} {h C : ℝ}
    {y : Y → D → ℂ} {F : Matrix D D ℂ} {φ : ℂ} (ha : @NormOK D _ Y t b r h C y F φ) :
    @NormOK D _ Y u b r h C y F φ := Subsingleton.elim t u ▸ ha

variable [Fintype J] [Fintype X] [Nonempty X]
    {ρ : Rows D n ℝ} {η r s : D → ℝ} {C M h α ε : ℝ} {L : Flow D n} {μ : Stream D n}

def Accepted (b : ℕ) (ρ : Rows D n ℝ) (η r : D → ℝ) (α M h C : ℝ) :=
  ∀ (σ : A →+* ℂ) (w : P.Noise → ℂ), (∀ i, ‖w i‖ = 1) →
    Succeeds (carrier P τ) (noiseCoeff P m τ η) ρ Q (intEmb τ) (Y:=Seed b)
      (fun i u => w i * σ (Seed.value A u)) (fun i => r i * Real.exp (-2*α)) b h C M

omit [Nonempty X] in
lemma tests (b : ℕ) (hq : NoAdj m Q) (ha : Accepted (A:=A) P m τ Q b ρ η r α M h C) :
    (draft P e m τ Q b).Tests e τ (radii M ρ η) b r α h C := by
  intro σ he z hz
  subst τ
  have hu := ha σ (fun i => turns m η z i.1) (fun i => turns_norm m η z (fun i => hz _) _)
    (z none) (hz none) (baseVars z) (fun i => hz (some (.inl i)))
  have hu := reindex (inferInstance : Fintype (P.Assign b)) hu
  simp only [Complex.ofReal_natCast] at hu
  obtain ⟨q,p,hu,hp,hq,hb⟩ := hu
  refine ⟨q,p,fun x => ?_,?_,hq,hb⟩
  · rw [eval_vector P e m Q σ z η ‹NoAdj m Q› b,eval_Z]
    exact hu x
  rw [eval_φ]
  exact hp

lemma tests_limit (hq : NoAdj m Q)
    (hd : DenseRange (intEmb τ))
    (hs : ∀ i, 0 < s i) (hr : ∀ i, r i * Real.exp (-2*α) * s i ^ 2 = 1) (he : 0 < ε)
    (hc : ∀ x : Box D n, -C ≤ (counter L (carrier P τ) (noiseCoeff P m τ η) μ (phases x)).re)
    (hf : Fine L (carrier P τ) (noiseCoeff P m τ η) μ s ρ Q (intEmb τ) ε M) :
    ∀ᶠ b : ℕ in atTop, (draft P e m τ Q b).Tests e τ (radii M ρ η) b r α
      (cost L (carrier P τ) (noiseCoeff P m τ η) μ + 2*ε) C := by
  filter_upwards [hf.grids A hd hs hr he hc] with b hb
  exact tests P e m τ Q b hq hb

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Sparsity under Schur complements and inversion on a union of disjoint sectors.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} {n : ℕ}
structure Sectors (ι : Type) where
  rel : ι → ι → Prop
  symm : ∀ {i j}, rel i j → rel j i
  trans : ∀ {i j k}, rel i j → rel j k → rel i k

namespace Sectors
variable (g : Sectors ι)
def together (i k : ι) := i = k ∨ g.rel i k
def Block (M : Matrix ι ι ℂ) := ∀ i k, ¬g.together i k → M i k = 0
def Sparse (M : Matrix ι ι ℂ) := ∀ i k, ¬g.rel i k → M i k = 0

variable {g} {M N : Matrix ι ι ℂ}

lemma flip {i j : ι} (h : g.together i j) : g.together j i :=
  h.imp Eq.symm g.symm

lemma link {i j k : ι} (h : g.together i j) (h' : g.together j k) : g.together i k := by
  rcases h with rfl|h
  · exact h'
  rcases h' with rfl|h'
  · exact .inr h
  exact .inr (g.trans h h')

lemma Sparse.block (h : g.Sparse M) : g.Block M :=
  fun i k hk => h i k (mt Or.inr hk)

lemma Block.mul [Fintype ι] (h : g.Block M) (h' : g.Block N) : g.Block (M*N) := by
  intro i k hk
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : g.together i j
  · exact mul_eq_zero_of_right _ (h' j k (mt (link hj) hk))
  exact mul_eq_zero_of_left (h i j hj) _

lemma Sparse.mul [Fintype ι] (h : g.Sparse M) (h' : g.Block N) : g.Sparse (M*N) := by
  intro i k hk
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : g.rel i j
  · refine mul_eq_zero_of_right _ (h' j k ?_)
    rintro (rfl|l)
    · exact hk hj
    exact hk (g.trans hj l)
  exact mul_eq_zero_of_left (h i j hj) _

lemma Block.mul_sparse [Fintype ι] (h : g.Block M) (h' : g.Sparse N) : g.Sparse (M*N) := by
  intro i k hk
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : g.rel j k
  · refine mul_eq_zero_of_left (h i j ?_) _
    rintro (rfl|l)
    · exact hk hj
    exact hk (g.trans l hj)
  exact mul_eq_zero_of_right _ (h' j k hj)

lemma Sparse.add (h : g.Sparse M) (h' : g.Sparse N) : g.Sparse (M+N) :=
  fun i k hk => by rw [Matrix.add_apply,h i k hk,h' i k hk,add_zero]

lemma Sparse.neg (h : g.Sparse M) : g.Sparse (-M) :=
  fun i k hk => by rw [Matrix.neg_apply,h i k hk,neg_zero]

lemma Block.add (h : g.Block M) (h' : g.Block N) : g.Block (M+N) :=
  fun i k hk => by rw [Matrix.add_apply,h i k hk,h' i k hk,add_zero]

lemma Block.neg (h : g.Block M) : g.Block (-M) :=
  fun i k hk => by rw [Matrix.neg_apply,h i k hk,neg_zero]

lemma Block.transpose (h : g.Block M) : g.Block Mᵀ :=
  fun i k hk => h k i (mt flip hk)

lemma Block.star (h : g.Block M) : g.Block (M.map star) :=
  fun i k hk => by rw [map_apply,h i k hk,star_zero]

lemma diag [DecidableEq ι] (v : ι → ℂ) : g.Block (diagonal v) :=
  fun _ _ h => diagonal_apply_ne _ (mt Or.inl h)

lemma id [DecidableEq ι] : g.Block (1 : Matrix ι ι ℂ) :=
  fun _ _ h => one_apply_ne (mt Or.inl h)

lemma Block.inv [Fintype ι] [DecidableEq ι] (h : g.Block M) (hu : IsUnit M.det) : g.Block M⁻¹ := by
  intro i k hk
  let v (a : ι) : ℂ := if g.together i a then 1 else 0
  have e : diagonal v * M = M * diagonal v := by
    ext a b : 1
    rw [diagonal_mul,mul_diagonal]
    by_cases hab : g.together a b
    · have he : v a = v b := by
        simp only [v,show g.together i a ↔ g.together i b from
          ⟨fun p => link p hab,fun p => link p (flip hab)⟩]
      rw [he,mul_comm]
    rw [h a b hab,mul_zero,zero_mul]
  have f := congrArg (fun t => M⁻¹ * t * M⁻¹) e
  simp only [← mul_assoc,nonsing_inv_mul _ hu,one_mul,mul_assoc _ M M⁻¹,
    mul_nonsing_inv _ hu,mul_one] at f
  have hf := congrArg (fun t : Matrix ι ι ℂ => t i k) f
  simpa [mul_diagonal,diagonal_mul,v,hk,show g.together i i from Or.inl rfl] using hf.symm

end Sectors

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Conjugate terms vanish outside the sectors with a genuine two-sided quadratic coupling.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace Flow
variable (P : Flow ι n) (g : Sectors ι)

structure Separated : Prop where
  C : ∀ j, g.Sparse (P.node j).C
  D : ∀ j, g.Sparse (P.node j).D
  T : ∀ j, g.Block (P.node j).T
  R : ∀ j, g.Block (P.R j)

variable {g P} (h : P.Separated g)
include h

lemma Separated.feedback (j : Fin n) {F : Matrix ι ι ℂ} (hf : Disk F)
    (hs : g.Sparse F) : g.Block ((P.node j).feedback F) :=
  (Sectors.id.add (hs.block.mul (h.C j).block)).inv ((P.node j).invertible hf)

lemma Separated.output (j : Fin n) {F : Matrix ι ι ℂ} (hf : Disk F)
    (hs : g.Sparse F) : g.Sparse ((P.node j).output F) :=
  (h.D j).add ((((h.T j).mul (h.feedback j hf hs)).mul_sparse hs).mul (h.T j).transpose)

variable {z : Stream ι n} (hz : ∀ j, Disk (P.F z j))
include hz

lemma Separated.F (j : Fin (n+1)) : g.Sparse (P.F z j) := by
  induction j using Fin.reverseInduction with
  | last => rw [F_last]; exact fun _ _ _ => rfl
  | cast j ih =>
    rw [F_cast]
    exact ((Sectors.diag _).mul_sparse (h.output j (hz _) ih)).mul (Sectors.diag _)

lemma Separated.G (j : Fin (n+1)) : g.Sparse (P.G z j) := by
  cases j using Fin.lastCases with
  | last => simp only [Flow.G,Fin.lastCases_last]; exact fun _ _ _ => rfl
  | cast j =>
    simp only [Flow.G,Fin.lastCases_castSucc]
    exact h.output j (hz _) (h.F hz _)

lemma Separated.remnant (j : Fin n) : g.Sparse (P.remnant z j) := by
  simp only [Flow.remnant,Node.kernel,sub_eq_add_neg]
  exact (Sectors.diag _).mul_sparse (((h.G hz _).mul (Sectors.diag _)).mul
    (Sectors.id.add ((((h.C j).block.mul (h.feedback j (hz _) (h.F hz _))).mul
      (h.F hz _).block).neg)))

lemma Separated.adj (j : Fin n) : g.Sparse ((P.wires z).adj j) :=
  (h.remnant hz j).mul (h.R j).star

end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
The integral polynomial approximation preserves triangular supports and vanishing of protected columns.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

variable [Fintype J] [Fintype X] [Nonempty X]
    {ρ : Rows D n ℝ} {η r s : D → ℝ} {C M h α ε : ℝ} {L : Flow D n} {μ : Stream D n}

def freq (j : Fin (n+1)) (i : D) := (Sensor.bandAt (P.base i) j.val).lo

def group : Sectors D where
  rel i k := m i = false ∧ m k = false ∧ P.sector i = P.sector k ∧ P.start i = P.start k
  symm h := ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩
  trans h l := ⟨h.1,l.2.1,h.2.2.1.trans l.2.2.1,h.2.2.2.trans l.2.2.2⟩

structure Suits (L : Flow D n) : Prop where
  lower : ∀ j i k, L.L j i k ≠ 0 → i = k ∨ freq P j k < freq P j i
  upper : ∀ j i k, L.U j i k ≠ 0 → i = k ∨ freq P j.succ i < freq P j.succ k
  sep : L.Separated (group P m)
  low : ∀ j, (group P m).Block (L.L j)
  high : ∀ j, (group P m).Block (L.U j)

structure Keeps {R : Type} [Zero R] (U : Chain D n R) : Prop where
  lo : ∀ j i k, ¬(group P m).together i k → U.lo j i k = 0
  hi : ∀ j i k, ¬(group P m).together i k → U.hi j i k = 0
  jump : ∀ j i k, ¬(group P m).rel i k → U.jump j i k = 0
  direct : ∀ j i k, ¬(group P m).rel i k → U.direct j i k = 0
  adj : ∀ j i k, ¬(group P m).rel i k → U.adj j i k = 0

structure Ordered : Prop where
  lower : ∀ j i k, Q.inner.lo j i k ≠ 0 → i = k ∨ freq P j k < freq P j i
  upper : ∀ j i k, Q.inner.hi j i k ≠ 0 → i = k ∨ freq P j.succ i < freq P j.succ k
  lo : ∀ j i, Q.inner.lo j i i = 1
  hi : ∀ j i, Q.inner.hi j i i = 1
  keeps : Keeps P m Q.inner

omit [Fintype J] [Fintype X] [Nonempty X] [Fintype D] [NumberField K] [IsGalois ℚ K] in
lemma Ordered.noAdj {P : Mux K env J D n} {m : D → Bool} {Q : Template K D n}
    (h : Ordered P m Q) : NoAdj m Q := by
  intro j i l hl
  exact h.keeps.adj j i l (fun e => Bool.noConfusion (hl.symm.trans e.2.1))

variable {P m τ} (hd : DenseRange (intEmb τ))
omit [NumberField K] [IsGalois ℚ K] [Nonempty X] in
lemma Suits.ordered (h : Suits P m L) (ht : L.Tuned ρ s) (k : ℕ) :
    Ordered P m (paint L (carrier P τ) (noiseCoeff P m τ η) μ s ρ hd k) := by
  let hz := rotations hd ρ
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j i l hn
    apply h.lower
    intro e
    exact hn (((L.approx_wires hz).lo j i l).seq_zero k
      fun x => by simp [Flow.wires,Matrix.diagonal_mul,e])
  · intro j i l hn
    apply h.upper
    intro e
    exact hn (((L.approx_wires hz).hi j i l).seq_zero k
      fun x => by simp [Flow.wires,Matrix.mul_diagonal,e])
  · intro j i
    exact ((L.approx_wires hz).lo j i i).seq_one k fun x => by
      simp only [Flow.wires, Matrix.diagonal_mul, Pi.inv_apply]
      exact inv_mul_cancel₀ (ht.nz_l j i)
  · intro j i
    exact ((L.approx_wires hz).hi j i i).seq_one k fun x => by
      simp only [Flow.wires, Matrix.mul_diagonal, Pi.inv_apply]
      exact mul_inv_cancel₀ (ht.nz_u j i)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j i l hn
    exact ((L.approx_wires hz).lo j i l).seq_zero k
      fun x => by simp [Flow.wires,Matrix.diagonal_mul,h.low j i l hn]
  · intro j i l hn
    exact ((L.approx_wires hz).hi j i l).seq_zero k
      fun x => by simp [Flow.wires,Matrix.mul_diagonal,h.high j i l hn]
  · intro j i l hn
    exact ((L.approx_wires hz).jump j i l).seq_zero k fun x =>
      (((h.sep.remnant (fun r => L.inside hz r x) j).mul (h.sep.C j).neg.block).mul
        (Sectors.diag _)) i l hn
  · intro j i l hn
    exact ((L.approx_wires hz).direct j i l).seq_zero k fun x =>
      (((h.sep.remnant (fun r => L.inside hz r x) j).mul (h.sep.C j).neg.block).mul
        (h.sep.R j)) i l hn
  · intro j i l hn
    exact ((L.approx_wires hz).adj j i l).seq_zero k
      fun x => h.sep.adj (fun r => L.inside hz r x) j i l hn

def Trimmed (Q : Template K D n) :=
    (∀ i, MvPolynomial.constantCoeff (Q.offset i) = 0) ∧
    (∀ i j, MvPolynomial.constantCoeff (Q.shape i j) = 0) ∧
      MvPolynomial.constantCoeff Q.correction = 0

omit [NumberField K] [IsGalois ℚ K] [Nonempty X] in
lemma trimmed (k : ℕ) :
    Trimmed (paint L (carrier P τ) (noiseCoeff P m τ η) μ s ρ hd k) :=
  L.sketch_zero μ s (rotations hd ρ)
    (approx_counter L (carrier P τ) (noiseCoeff P m τ η) μ (rotations hd ρ)) k

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Ultrametric estimates with rescaled scores for scalar and vector sums.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open Real
variable (p : PriceAt B)
def Gets (p : PriceAt B) (b r : ℝ) (x : B) := p.av x ≤ exp (-(r/b))
def Exact (p : PriceAt B) (b r : ℝ) (x : B) := p.av x = exp (-(r/b))

variable {p} {x y : B} {b r s : ℝ}
lemma Exact.gets (h : Exact p b r x) : Gets p b r x := le_of_eq h
lemma Exact.ne (h : Exact p b r x) : x ≠ 0 :=
  ne_zero_of_map (Eq.trans_ne h (exp_pos _).ne')
lemma Exact.mul (h : Exact p b r x) (k : Exact p b s y) : Exact p b (r+s) (x*y) := by
  unfold Exact at *
  rw [map_mul,h,k,add_div,neg_add,exp_add]

lemma Gets.mul (h : Gets p b r x) (k : Gets p b s y) : Gets p b (r+s) (x*y) := by
  unfold Gets
  rw [map_mul,add_div,neg_add,exp_add]
  exact mul_le_mul h k (p.av.nonneg _) (exp_pos _).le

lemma Gets.add (h : Gets p b r x) (k : Gets p b r y) : Gets p b r (x+y) :=
  (p.ultra _ _).trans (max_le h k)

lemma Gets.zero : Gets p b r (0:B) := by simp [Gets, (exp_pos _).le]
lemma Gets.sub (h : Gets p b r x) (k : Gets p b r y) : Gets p b r (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add (by unfold Gets; rw [p.av.map_neg]; exact k)

lemma Gets.sum {ι : Type} {d : Finset ι} {f : ι → B}
    (h : ∀ i ∈ d, Gets p b r (f i)) : Gets p b r (∑ i ∈ d, f i) := by
  induction d using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i d hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma Gets.weaken (h : Gets p b r x) (hb : 0 < b) (e : s ≤ r) : Gets p b s x :=
  le_trans h (exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right e hb.le)))

lemma gets_zero : Gets p b 0 x ↔ x ∈ p.int := by simp [Gets,p.mem_int]
lemma Gets.int (h : Gets p b r x) (hb : 0 < b) (hr : 0 ≤ r) : x ∈ p.int :=
  gets_zero.mp (h.weaken hb hr)

lemma Gets.left (h : Gets p b r x) (hy : y ∈ p.int) : Gets p b r (y*x) := by
  simpa only [zero_add] using ((gets_zero (b:=b)).mpr hy).mul h

lemma Gets.right (h : Gets p b r x) (hy : y ∈ p.int) : Gets p b r (x*y) := by
  rw [mul_comm]
  exact h.left hy

lemma Gets.mv [Fintype D] {M : Matrix D D B} {v : D → B}
    (hm : ∀ i j, M i j ∈ p.int) (hv : ∀ i, Gets p b r (v i)) (i : D) :
    Gets p b r ((M *ᵥ v) i) :=
  Gets.sum (f:=fun j => M i j * v j) fun j _ => (hv j).left (hm _ _)

lemma Gets.shorten {z : B} (h : Gets p b r x) (he : Exact p b s z) (hb : 0 < b) (hr : s ≤ r) :
    p.av x ≤ p.av z :=
  le_trans (h.weaken hb hr) (ge_of_eq he)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Integral polynomial matrices and the score bounds preserved along a normalized recurrence.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
structure Inside {R : Type} [CommRing R] (S : Subring R) (U : Chain D n R) : Prop where
  lo : ∀ j i k, U.lo j i k ∈ S
  hi : ∀ j i k, U.hi j i k ∈ S
  jump : ∀ j i k, U.jump j i k ∈ S
  direct : ∀ j i k, U.direct j i k ∈ S
  adj : ∀ j i k, U.adj j i k ∈ S

variable {R : Type} [CommRing R] {S : Subring R} [Fintype D]
lemma mat_mem {M : Matrix D D R} {x : D → R}
    (hm : ∀ i k, M i k ∈ S) (hx : ∀ k, x k ∈ S) (i : D) : (M *ᵥ x) i ∈ S :=
  sum_mem (f:=fun k => M i k*x k) fun _ _ => mul_mem (hm ..) (hx _)

lemma Inside.run {U : Chain D n R} (h : Inside S U)
    {v a c : Rows D n R} {d : R} (hv : ∀ j i, v j i ∈ S) (ha : ∀ j i, a j i ∈ S)
    (hc : ∀ j i, c j i ∈ S) (hd : d ∈ S) (j : Fin (n+1)) : ∀ i, U.run v a c d j i ∈ S := by
  induction j using Fin.reverseInduction with
  | last => rw [Chain.run_last]; exact ha _
  | cast j ih =>
    rw [Chain.run_cast]
    intro i
    have ht (k) : U.liftAt (v j.succ) j (U.run v a c d j.succ) k ∈ S :=
      mul_mem (hv _ _) (mat_mem (h.lo _) ih k)
    refine add_mem (ha _ _) (add_mem (mul_mem (hv _ _) (ih _))
      (mul_mem (sub_mem (one_mem _) hd) (sub_mem ?_ (mul_mem (hv _ _) (ih _)))))
    exact mat_mem (h.hi _) (fun k => add_mem (ht k) (mul_mem (hv _ _)
      (add_mem (add_mem (mat_mem (h.jump _) ht k) (mat_mem (h.direct _) (ha _) k))
        (mat_mem (h.adj _) (hc _) k)))) i

variable {p : PriceAt B} {b H : ℝ}
lemma Inside.bounded {U : Chain D n B} (h : Inside p.int U)
    {v a c : Rows D n B} {d : B} (hb : 0 < b) (hH : 0 ≤ H)
    (hv : ∀ j i, Gets p b H (v j i)) (ha : ∀ j i, Gets p b (-H) (a j i))
    (hc : ∀ j i, Gets p b (-H) (c j i)) (hd : Gets p b (-H) (1-d))
    (j : Fin (n+1)) : ∀ i, Gets p b (-H) (U.run v a c d j i) := by
  induction j using Fin.reverseInduction with
  | last => rw [Chain.run_last]; exact ha _
  | cast j ih =>
    rw [Chain.run_cast]
    have ht (k) : Gets p b (-H) (U.liftAt (v j.succ) j (U.run v a c d j.succ) k) :=
      ((hv _ _).mul (Gets.mv (h.lo _) ih k)).weaken hb (by linarith)
    have hu (i) := (hv j.succ i).mul (ih i)
    have hf (i) := (hv j.succ i).mul (((Gets.mv (h.jump j) ht i).add
      (Gets.mv (h.direct j) (ha j.castSucc) i)).add (Gets.mv (h.adj j) (hc j.castSucc) i))
    have hx (k) : Gets p b (H + -H) (U.liftAt (v j.succ) j (U.run v a c d j.succ) k) :=
      (hv _ _).mul (Gets.mv (h.lo _) ih k)
    intro i
    refine (ha _ _).add (((hu i).weaken hb (by linarith)).add ?_)
    exact (hd.mul ((Gets.mv (h.hi j) (fun k => (hx k).add (hf k)) i).sub
      (hu i))).weaken hb (by linarith)

omit [Fintype D] in
lemma inside (Q : Template K D n) (f : MvPolynomial (Edge D n) (𝓞 K) →+* R)
    (hf : ∀ g, f g ∈ S) : Inside S (Q.map f).inner :=
  ⟨fun _ _ _ => hf _,fun _ _ _ => hf _,fun _ _ _ => hf _,fun _ _ _ => hf _,fun _ _ _ => hf _⟩

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
All assigned polynomials in the intermediate power experiment have integral coefficients.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

open MvPolynomial
lemma eval_into {R ν H : Type} [CommRing R] [CommRing H] {f : R →+* H} {v : ν → H}
    {S : Subring H} (ha : ∀ r, f r ∈ S) (hv : ∀ i, v i ∈ S) (g : MvPolynomial ν R) :
    eval₂Hom f v g ∈ S := by
  induction g using MvPolynomial.induction_on with
  | C r => rw [eval₂Hom_C]; exact ha _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | mul_X x i hx => rw [map_mul,eval₂Hom_X']; exact mul_mem hx (hv _)

omit [NumberField K] [IsGalois ℚ K] [Fintype D] [CharZero A] [IsAlgClosed A] in
lemma printed (g : MvPolynomial (Edge D n) (𝓞 K)) :
    printHom e D n g ∈ intPoly (Option (Vars D n)) A :=
  by
    unfold printHom
    apply eval_into
    · intro r
      rw [RingHom.comp_apply,intEmb,RingHom.comp_apply]
      apply intPoly_C
      exact r.prop.map e.toIntAlgHom
    · exact fun _ => intPoly_X _

omit [Fintype D] in
lemma liftRef_int (x : P.Assign b) (j : Fin (n+1)) (i : D) :
    liftRef P e τ x j i ∈ intPoly (Option (Vars D n)) A := by
  have hg (a : 𝓞 K) : IsIntegral ℤ (e (reflect τ a)) :=
    (a.prop.map (reflect τ).toRingEquiv.toRingHom.toIntAlgHom).map e.toIntAlgHom
  apply intPoly_C
  apply (hg _).add
  refine IsIntegral.sum _ fun u _ => (hg _).mul ?_
  generalize x.2 ⟨i,j,u⟩ = y
  obtain ⟨r,hr,he⟩ := (Seed.value_finOrder A y).exists_pow_eq_one
  cases r with
  | zero => omega
  | succ r =>
    rw [show (Seed.value A y)⁻¹ = (Seed.value A y)^r from
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ',he])]
    exact (Seed.value_integral A y).pow _

omit [NumberField K] [IsGalois ℚ K] [Fintype D] in
lemma liftSig_int (x : P.Assign b) (j : Fin (n+1)) (i : D) :
    liftSig P e m x j i ∈ intPoly (Option (Vars D n)) A := by
  apply Lid.rename_int
  unfold signal
  refine add_mem (intPoly_C ((P.carrier true i j x.1).prop.map e.toIntAlgHom))
    (sum_mem fun u _ => mul_mem ?_ (intPoly_C
      (((P.win i).d.prop.map e.toIntAlgHom).mul (Seed.value_integral A _))))
  unfold marks
  split
  · exact intPoly_X _
  exact one_mem _

def emit (i : D) (x : P.Assign b) : Ext D n A :=
  plugs A D n 0 i * (Q.map (printHom e D n)).inner.run (plugs A D n)
    (liftSig P e m x) (liftRef P e τ x) (ind D n A) 0 i

lemma emit_int (i : D) (x : P.Assign b) :
    emit P e m τ Q i x ∈ intPoly (Option (Vars D n)) A :=
  mul_mem (intPoly_X _) ((inside Q (printHom e D n) (printed e)).run
    (fun _ _ => intPoly_X _) (liftSig_int P e m x) (liftRef_int P e τ x)
      (intPoly_X _) _ _)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Transmission at the first site uses a closed leg and the strict triangular score gap.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open Chain
variable {b H : ℝ} {p : PriceAt B} [Fintype D]
variable {d : B} {v : D → B} {R : D → ℝ}
lemma difference {M : Matrix D D B} (i : D) (hm : M i i = 1) (w : D → B) :
    (M *ᵥ w) i - w i = ∑ k ∈ Finset.univ.erase i, M i k * w k := by
  rw [Matrix.mulVec,dotProduct,← Finset.sum_erase_add _ _ (Finset.mem_univ i),hm,one_mul, add_sub_cancel_right]

lemma send_mem {U : Chain D n B} {Z : Leg p.lab X} {x : X → D → B}
    (hb : 0 < b) (hd : Gets p b (-H) (1-d)) (hv : ∀ i, Exact p b (R i) (v i))
    (hu : Inside p.int U) (he : ∀ i, U.lo 0 i i = 1)
    (hg : ∀ i k, i ≠ k → U.lo 0 i k ≠ 0 → R k + H ≤ R i)
    (hz : ∀ i, (fun a => v i*x a i) ∈ Z.space) (i : D) :
    (fun a => U.send v d (x a) i) ∈ Z.space := by
  have h (a) : U.send v d (x a) i = v i*x a i +
      ∑ k ∈ Finset.univ.erase i, (v i*(1-d)*U.lo 0 i k)*x a k := by
    simp only [send,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      difference _ (he _) _,mul_add,Finset.mul_sum,mul_assoc]
  simp_rw [h]
  rw [show (fun a => v i * x a i + ∑ k ∈ Finset.univ.erase i, (v i*(1-d)*U.lo 0 i k)*x a k) =
      (fun a => v i*x a i) + ∑ k ∈ Finset.univ.erase i,
        (v i*(1-d)*U.lo 0 i k) • (fun a => x a k) by
    funext; simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]]
  refine Z.space.add_mem (hz _) (sum_mem fun k hk => ?_)
  by_cases h0 : U.lo 0 i k = 0
  · rw [h0,mul_zero,zero_smul]; exact Z.space.zero_mem
  refine p.lab.shrink (b:=v k) (f:=fun a => x a k) ?_ (hz k)
  exact (((hv i).gets.mul hd).right (hu.lo _ _ _)).shorten (hv k) hb
    (by linarith [hg _ _ (Finset.ne_of_mem_erase hk).symm h0])

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Realize the common-site sum of closed powers as a single integral Gauss trial.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open MvPolynomial
variable {ν : Type} [Finite X] [Nonempty X] [Fintype D]
    {ι : D → Type} (R : Rig A X ι)
    (f : D → X → MvPolynomial ν A) (hf : ∀ i x, f i x ∈ intPoly ν A)

def experiment (hf : ∀ i x, f i x ∈ intPoly ν A) : Trial A ν X where
  env := R.env
  tap := R.tap
  S := D
  idx _ := Fin (Nat.card X)
  site i := up (R.top i)
  coeff i k x := (f i x)^k.val
  sep := R.separates
  unit _ := ⟨⟨0,Nat.card_pos⟩,fun _ => pow_zero _⟩
  integral i _ x := pow_mem (hf i x) _

variable (p : PriceAt B) (σ : A →+* B) (z : ν → B)

def offer (f : D → X → B) : Leg p.lab X := ∑ i, Leg.power p.lab (f i)

omit [Nonempty X] in
lemma closed (f : D → X → B) : (offer p f).Closed :=
  Leg.Closed.sum fun _ _ => Leg.closed_power ..

omit [Nonempty X] in
lemma offer_mem (f : D → X → B) (hb : ∀ i x, p.av (f i x) ≤ 1) (i : D) :
    f i ∈ (offer p f).space := by
  have h : Leg.power p.lab (f i) ≤ offer p f :=
    Finset.single_le_sum (f:=fun k => Leg.power p.lab (f k))
      (fun _ _ => Leg.nonneg _) (Finset.mem_univ _)
  exact Leg.le_iff.mp h (Leg.mem_power (hb i))

variable [Finite ν] (a : Arena A B) (w : ν → ℝ)
lemma experiment_leg (i : D) (h : ∀ x, p.av (a.eval w (f i x)) ≤ 1) :
    (experiment R f hf).leg a p w i = Leg.power p.lab (fun x => a.eval w (f i x)) := by
  apply ((experiment R f hf).gen_leg ..).unique
  simpa only [experiment,map_pow,Pi.pow_def] using (Leg.gen_power_card (L:=p.lab) h)

lemma experiment_price {H : ℝ} (ht : ∀ i, R.top i = H)
    (h : ∀ i x, p.av (a.eval w (f i x)) ≤ 1) :
    (experiment R f hf).price a p w =
      (Body.view p.lab R.tap + (offer p fun i x => a.eval w (f i x)).atSite (up H)).cost R.env := by
  change (Body.view p.lab R.tap + ∑ i : D, ((experiment R f hf).leg a p w i).atSite
    (up (R.top i))).cost R.env = _
  simp_rw [experiment_leg R f hf p a w _ (h _),ht]
  unfold offer
  let u : Leg p.lab X →+ Body p.lab X :=
    ⟨⟨fun G => G.atSite (up H), Leg.atSite_zero _⟩,fun _ _ => Leg.atSite_add ..⟩
  rw [show (∑ i, Leg.power p.lab (fun x => a.eval w (f i x))).atSite (up H) =
      ∑ i, (Leg.power p.lab (fun x => a.eval w (f i x))).atSite (up H) from
    map_sum u _ _]

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Evaluation of the intermediate vector and the nonarchimedean bound on trimmed polynomials.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

open MvPolynomial
variable (σ : A →+* B) (z : Option (Vars D n) → B)
variable {H : ℝ} {p : PriceAt B} {R : Rows D n ℝ}

def wireVars (z : Option (Vars D n) → B) : Rows D n B := fun j i => baseVars z (j,i)
def vals (i : D) (x : P.Assign b) := eval₂Hom σ z (emit P e m τ Q i x)
def row (x : P.Assign b) : Rows D n B :=
  (read Q z (σ.comp e)).inner.run (wireVars z) (reading P e m σ z x)
    (reflection P e τ σ z x) (z none)

lemma vals_eq (i : D) (x : P.Assign b) :
    vals P e m τ Q σ z i x = wireVars z 0 i * row P e m τ Q σ z x 0 i := by
  have hv : Chain.each (eval₂Hom σ z) (plugs A D n) = wireVars z := by
    funext j k
    exact eval₂Hom_X' ..
  have he := (Q.map (printHom e D n)).inner.map_run (plugs A D n) (liftSig P e m x)
    (liftRef P e τ x) (ind D n A) (eval₂Hom σ z) 0
  rw [hv,ind,eval₂Hom_X'] at he
  rw [vals,emit,map_mul]
  exact congrArg₂ (· * ·) (eval₂Hom_X' ..) ((congrFun he i).trans
    (by unfold row; rw [← read_eq]; rfl))

structure Fits (p : PriceAt B) (b H : ℝ) (R : Rows D n ℝ) : Prop where
  pos : 0 < b
  cost : 0 ≤ H
  coeff : ∀ a, σ a ∈ p.int
  edge : ∀ j i, Exact p b (R j i) (wireVars z j i)
  large : ∀ j i, H ≤ R j i
  aux : Gets p b (-H) (1-z none)
  noise : ∀ i, Gets p b (-H) (z (some (.inr i)))

variable {σ z}
namespace Fits
variable (h : Fits σ z p b H R)
include h
omit [Fintype D] [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A] in
lemma entry (g : MvPolynomial (Edge D n) (𝓞 K)) :
    eval₂Hom (intEmb (σ.comp e)) (baseVars z) g ∈ p.int :=
  by
    apply eval_into
    · exact fun _ => h.coeff _
    · intro i
      exact (h.edge i.1 i.2).gets.int h.pos (h.cost.trans (h.large ..))

omit [Fintype D] [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A] in
lemma trimmed_entry (g : MvPolynomial (Edge D n) (𝓞 K)) (hg : constantCoeff g = 0) :
    (1-z none)*eval₂Hom (intEmb (σ.comp e)) (baseVars z) g ∈ p.int := by
  let f := eval₂Hom (intEmb (σ.comp e)) (baseVars z)
  have ht : Gets p b H (f g - σ (intEmb e (constantCoeff g))) := by
    clear hg
    induction g using MvPolynomial.induction_on with
    | C r =>
      simp only [f,eval₂Hom_C,constantCoeff_C,intEmb,RingHom.comp_apply,sub_self]
      exact .zero
    | add x y hx hy =>
      rw [map_add,map_add,map_add,map_add,add_sub_add_comm]
      exact hx.add hy
    | mul_X x i =>
      simp only [map_mul,constantCoeff_X,mul_zero,map_zero,sub_zero]
      rw [show f (MvPolynomial.X i) = baseVars z i from eval₂Hom_X' ..]
      exact (((h.edge i.1 i.2).gets.weaken h.pos (h.large ..))).left (h.entry e x)
  rw [hg,map_zero,map_zero,sub_zero] at ht
  exact (h.aux.mul ht).int h.pos (by linarith)
end Fits

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
The corrected signals at the archimedean site are supplied by the sum of the intermediate power legs.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

open MvPolynomial
variable (σ : A →+* B) (z : Option (Vars D n) → B)
variable {H : ℝ} {p : PriceAt B} {R : Rows D n ℝ}

variable {σ z}
namespace Fits
variable (h : Fits σ z p b H R)
include h

omit [Fintype D] [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A] in
lemma normalized (x : A) : Gets p b (-H) (σ x) :=
  ((gets_zero (b:=b)).mpr (h.coeff x)).weaken h.pos (neg_nonpos.mpr h.cost)

omit [Fintype D] [NumberField K] [IsGalois ℚ K] in
lemma signal_bound (x : P.Assign b) (j : Fin (n+1)) (i : D) :
    Gets p b (-H) (reading P e m σ z x j i) := by
  simp only [reading,Chain.each,liftSig,eval₂Hom_rename,signal,map_add,map_sum,map_mul,
    eval₂Hom_C]
  refine (h.normalized _).add (Gets.sum fun k _ => Gets.right ?_ (mul_mem (h.coeff _) (h.coeff _)))
  unfold marks
  split
  · rw [extra,eval₂Hom_X']
    exact h.noise _
  rw [map_one,← σ.map_one]
  exact h.normalized _

lemma integral (i : D) (x : P.Assign b) :
    p.av (vals P e m τ Q σ z i x) ≤ 1 := by
  rw [vals_eq]
  have hc (j k) : Gets p b (-H) (reflection P e τ σ z x j k) := by
    simp only [reflection,Chain.each,liftRef,eval₂Hom_C]
    exact h.normalized _
  have ht := (inside Q _ (h.entry e)).bounded h.pos h.cost
    (v:=wireVars z) (fun j k => (h.edge j k).gets.weaken h.pos (h.large ..))
    (h.signal_bound P e m x) hc h.aux 0 i
  exact ((h.edge 0 i).gets.mul ht).int h.pos (by linarith [h.large 0 i])

variable [Fintype J] [Finite X]
lemma member (ho : Ordered P m Q) (ht : Trimmed Q)
    (hg : ∀ i k, freq P 0 k < freq P 0 i → R 0 k + H ≤ R 0 i) (i : D) :
    (fun x : P.Assign b => (read Q z (σ.comp e)).y (z none) (wireVars z)
      (reading P e m σ z x) (reflection P e τ σ z x) i) ∈
      (offer p (vals (b:=b) P e m τ Q σ z)).space := by
  let Z := offer p (vals (b:=b) P e m τ Q σ z)
  have hh (i) : (fun a : P.Assign b => wireVars z 0 i * row P e m τ Q σ z a 0 i) ∈ Z.space := by
    simp_rw [← vals_eq]
    exact offer_mem _ _ (h.integral P e m τ Q) _
  have hs : (fun a : P.Assign b => (read Q z (σ.comp e)).inner.send (wireVars z 0) (z none)
      (row P e m τ Q σ z a 0) i) ∈ Z.space := by
    refine send_mem h.pos h.aux (h.edge 0) (inside Q _ (h.entry e)) ?_ ?_ hh i
    · intro k
      simp [Sketch.map,Chain.map,ho.lo]
    · intro k l hn hu
      apply hg
      apply (ho.lower _ _ _ ?_).resolve_left hn
      intro he
      simp [Sketch.map,Chain.map,he] at hu
  exact Z.space.add_mem hs (Z.const_mem _ (h.trimmed_entry e _ (ht.1 i)))
end Fits

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
The cold bill is the exact price of the integral trial with only the intermediate signals.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

open MvPolynomial Lid
variable [Fintype J] [Fintype X] [Nonempty X] (h T : ℝ) (b : ℕ)

abbrev Labels := Option (Code (P.Assign b) D (Vars D n))
def game : Trial A (Labels P b) (P.Assign b) :=
  experiment (P.rig e h T true b)
    (fun i x => rename (includeVar (P.Assign b) D) (emit P e m τ Q i x))
    (fun _ _ => rename_int _ (emit_int ..))

variable (a : Arena A B) (p : PriceAt B) (w : Vars D n → ℝ) (t : ℝ)
    (u : Option (Vars D n) → ℝ)
def boxLeg : Leg p.lab (P.Assign b) :=
  offer p (vals P e m τ Q a.emb (Lid.vars (P.Assign b) D a w t u))

lemma bill (hi : ∀ i (x : P.Assign b), p.av (vals P e m τ Q a.emb
    (Lid.vars (P.Assign b) D a w t u) i x) ≤ 1) :
    (game P e m τ Q h T b).price a p (state (P.Assign b) D w t u) =
    (Body.view p.lab (P.rig e h T true b).tap +
      (boxLeg P e m τ Q b a p w t u).atSite (up (Mux.height h T))).cost (P.rig e h T true b).env := by
  unfold game boxLeg
  rw [experiment_price _ _ _ _ _ _ (H:=Mux.height h T) (fun _ => rfl)]
  · simp only [Arena.eval,eval₂Hom_rename,Lid.vars]
    rfl
  simp only [Arena.eval,eval₂Hom_rename]
  exact hi

variable {e} (S : PriceSystem e)
variable {H : ℝ} {R : Rows D n ℝ}

omit [Nonempty X] in
lemma supplied (ho : Ordered P m Q) (ht : Trimmed Q)
    (hf : Fits S.arena.emb (Lid.vars (P.Assign b) D S.arena w t u) S.cold b H R)
    (hg : ∀ i k, freq P 0 k < freq P 0 i → R 0 k + H ≤ R 0 i) :
    (draft P e m τ Q b).supplied S w t u
      (boxLeg P e m τ Q b S.arena S.cold w t u) := by
  refine ⟨closed ..,?_,?_,?_⟩
  · unfold Lid.subst
    rw [eval_φ]
    exact S.cold.mem_int.mp (add_mem (one_mem _) (hf.trimmed_entry e _ ht.2.2))
  · intro i j
    have he := congrArg (fun M : Matrix D D S.B => M i j)
      (eval_Z P e m τ Q S.arena.emb (Lid.vars (P.Assign b) D S.arena w t u) b)
    apply S.cold.mem_int.mp
    unfold Lid.subst
    simp only [Matrix.map_apply] at he
    rw [he]
    have hc := hf.coeff ((b:A)⁻¹)
    rw [map_inv₀,map_natCast] at hc
    exact mul_mem hc (hf.trimmed_entry e _ (ht.2.1 i j))
  · intro i
    unfold Lid.subst
    simp_rw [eval_y]
    exact hf.member P e m τ Q ho ht hg i

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Split each original coefficient score into successive edge increments and their fixed corrections.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open Sensor
def acc (ρ : Rows D n ℝ) : Rows D n ℝ :=
  Fin.induction (motive:=fun _ => D → ℝ) (ρ 0) fun j t => t+ρ j.succ

@[simp] lemma acc_zero (ρ : Rows D n ℝ) : acc ρ 0 = ρ 0 := rfl
lemma acc_succ (ρ : Rows D n ℝ) (j : Fin n) :
    acc ρ j.succ = acc ρ j.castSucc + ρ j.succ := by
  rw [acc,Fin.induction_succ]

def increment (h T : ℝ) : Rows D n ℝ := Fin.cases
  (fun i => P.floorScore h T i + P.coeffScore h T i 0)
  (fun j i => freq P j.succ i * (h*T))

def weights (h T : ℝ) : Vars D n → ℝ :=
  Sum.elim (fun x => increment P h T x.1 x.2) (fun _ => 0)
def adjusted (h T κ : ℝ) (ρ : Rows D n ℝ) : Rows D n ℝ :=
  fun j i => increment P h T j i + κ*ρ j i

variable (h T : ℝ)
lemma step_zero (i : D) :
    increment P h T 0 i = P.floorScore h T i + P.coeffScore h T i 0 := rfl

lemma step_succ (j : Fin n) (i : D) :
    increment P h T j.succ i = freq P j.succ i * (h*T) := by
  simp only [increment,Fin.cases_succ]

lemma coeff_succ (j : Fin n) (i : D) :
    P.coeffScore h T i j.succ =
      P.coeffScore h T i j.castSucc + increment P h T j.succ i := by
  change rate (P.base i) (j.val+1)*(h*T) = rate (P.base i) j.val*(h*T)+_
  simp only [rate_succ,add_mul,step_succ,freq,Fin.val_succ,lo_succ]

lemma acc_increment (j : Fin (n+1)) (i : D) :
    acc (increment P h T) j i = P.floorScore h T i + P.coeffScore h T i j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [acc_succ,Pi.add_apply,ih,coeff_succ,add_assoc]

lemma acc_adjusted (κ : ℝ) (ρ : Rows D n ℝ) (j : Fin (n+1)) (i : D) :
    acc (adjusted P h T κ ρ) j i =
      P.floorScore h T i + (P.coeffScore h T i j + κ*acc ρ j i) := by
  induction j using Fin.induction with
  | zero => simp only [acc_zero,adjusted,step_zero,add_assoc]
  | succ j ih =>
    rw [acc_succ,Pi.add_apply,ih,coeff_succ,acc_succ,Pi.add_apply]
    unfold adjusted
    ring

lemma freq_pos (j : Fin (n+1)) (i : D) : 0 < freq P j i := (bandAt ..).pos

lemma freq_zero (i : D) : freq P 0 i = (P.base i).lo := by simp [freq]

lemma score_step (i : D) (j : Fin (n+1)) :
    P.coeffScore h T i j = rate (P.base i) j.val * (h*T) := rfl

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
All edge scores and strict frequency gaps eventually dominate any fixed allowance.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
open Sensor
variable {h : ℝ} (hh : 0 < h)
include hh

lemma late (x : ℝ) : ∀ᶠ T : ℝ in atTop, x ≤ h*T :=
  (tendsto_id.const_mul_atTop hh).eventually (eventually_ge_atTop x)

lemma late_sq (x : ℝ) : ∀ᶠ T : ℝ in atTop, x ≤ h*T^2 :=
  ((tendsto_pow_atTop (n:=2) (by decide)).const_mul_atTop hh).eventually (eventually_ge_atTop x)

lemma late_affine {a : ℝ} (ha : 0 < a) (x : ℝ) : ∀ᶠ T in atTop, x ≤ a * (h*T) := by
  filter_upwards [late hh (x/a)] with T hT
  exact (div_le_iff₀' ha).mp hT

lemma late_quadratic {a : ℝ} (ha : 0 < a) (c x : ℝ) :
    ∀ᶠ T in atTop, x ≤ h*T^2 * a + c * (h*T) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop ((1-c)/a),late hh x] with T hT ht hx
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp ht) (mul_nonneg hh.le hT)
  linarith

lemma late_increment (x : ℝ) (j : Fin (n+1)) (i : D) :
    ∀ᶠ T in atTop, x ≤ increment P h T j i := by
  cases j using Fin.cases with
  | zero => exact late_quadratic hh (P.base i).pos (rate (P.base i) 0) _
  | succ j =>
    simp_rw [step_succ]
    exact late_affine hh (freq_pos ..) _

lemma late_gap (x : ℝ) (j : Fin (n+1)) (i k : D) (hk : freq P j k < freq P j i) :
    ∀ᶠ T in atTop, increment P h T j k + x ≤ increment P h T j i := by
  cases j using Fin.cases with
  | zero =>
    rw [freq_zero,freq_zero] at hk
    filter_upwards [late_quadratic hh (sub_pos.mpr hk)
      (rate (P.base i) 0 - rate (P.base k) 0) x] with T ht
    simp only [step_zero,Mux.floorScore,Mux.height,score_step,Fin.val_zero]
    linarith
  | succ j =>
    filter_upwards [late_affine hh (sub_pos.mpr hk) x] with T ht
    rw [step_succ,step_succ]
    linarith

lemma late_adjusted [Finite D] (x κ : ℝ) (ρ : Rows D n ℝ) :
    ∀ᶠ T in atTop, (∀ j i, x ≤ adjusted P h T κ ρ j i) ∧
      ∀ j i k, freq P j k < freq P j i →
        adjusted P h T κ ρ j k + x ≤ adjusted P h T κ ρ j i := by
  apply Eventually.and
  · refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    filter_upwards [late_increment P hh (x-κ*ρ j i) j i] with T ht
    unfold adjusted
    linarith
  refine eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  by_cases hk : freq P j k < freq P j i
  · filter_upwards [late_gap P hh (κ*ρ j k+x-κ*ρ j i) j i k hk] with T ht _
    unfold adjusted
    linarith
  exact .of_forall fun _ hu => False.elim (hk hu)

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform realization of the shifted scores, for the generic inner models and the cold model.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

open Lid Sensor
variable [Fintype J] [Fintype X] [Nonempty X] {κ h T M H : ℝ}
    {ρ : Rows D n ℝ} {η : D → ℝ}

abbrev config (h T κ M : ℝ) (ρ : Rows D n ℝ) (η : D → ℝ) (b : ℕ) :=
  Lid.state (P.Assign b) D (Lid.scale (weights P h T) b) (κ/b) (radii M ρ η)
def coords (a : Arena A B) (h T κ M : ℝ) (ρ : Rows D n ℝ) (η : D → ℝ) (b : ℕ) :=
  Lid.vars (P.Assign b) D a (Lid.scale (weights P h T) b) (κ/b) (radii M ρ η)

structure ExactValues (p : PriceAt B) (z : Option (Vars D n) → B)
    (b κ M : ℝ) (η : D → ℝ) (G : Rows D n ℝ) : Prop where
  edge : ∀ j i, Exact p b (G j i) (wireVars z j i)
  ind : Exact p b (-κ*M) (z none)
  mark : ∀ i, Exact p b (κ*η i) (z (some (.inr i)))

variable {p : PriceAt B} {a : Arena A B}
omit [Nonempty X] [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A] in
lemma regular (ha : a.Generic p) (b : ℕ) :
    ExactValues p (coords P a h T κ M ρ η b) b κ M η (adjusted P h T κ ρ) := by
  refine ⟨fun j i => ?_, ?_,fun i => ?_⟩
  · unfold Exact wireVars baseVars coords Lid.vars
    rw [Function.comp_apply,ha.av_x]
    simp only [includeVar,Option.map_some,state,Lid.scale,weights,Sum.elim_inl,radii,adjusted]
    rw [add_div,mul_div_right_comm]
  · unfold Exact coords Lid.vars
    rw [Function.comp_apply,ha.av_x]
    simp only [includeVar,Option.map_none,state,radii]
    rw [mul_neg,neg_mul,neg_div,mul_div_right_comm]
  · unfold Exact coords Lid.vars
    rw [Function.comp_apply,ha.av_x]
    simp only [includeVar,Option.map_some,state,Lid.scale,weights,Sum.elim_inr,
      zero_div,zero_add,radii]
    rw [mul_div_right_comm]

variable {e} (S : PriceSystem e)
omit [Nonempty X] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A] in
lemma fits_of_large {b : ℕ} (hb : 0 < (b:ℝ)) (hp : 0 ≤ H) (hm : κ*M ≤ H)
    (hy : ∀ i, -H ≤ κ*η i)
    (hd : ∀ j i, H ≤ adjusted P h T κ ρ j i) :
    Fits S.arena.emb (coords P S.arena h T κ M ρ η b) S.cold b H (adjusted P h T κ ρ) := by
  have hu := regular (h:=h) (T:=T) (κ:=κ) (M:=M) (ρ:=ρ) (η:=η) P S.generic_cold b
  refine ⟨hb,hp,fun a => ?_,hu.edge,hd,?_,fun i => (hu.mark i).gets.weaken hb (hy i)⟩
  · rw [S.cold.mem_int,S.cold_emb,trivAV_apply]
    split <;> norm_num
  · exact (((gets_zero (b:=(b:ℝ))).mpr (one_mem _)).weaken hb
      (neg_nonpos.mpr hp)).sub (hu.ind.gets.weaken hb (by linarith))

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Choose integral polynomials before the auxiliary radius and the score allowance, uniformly over embeddings.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

open Lid Sensor
variable [Fintype J] [Fintype X] [Nonempty X] {κ h T M H : ℝ}
    {ρ : Rows D n ℝ} {η : D → ℝ}

structure Recipe (D : Type) [Fintype D] (n : ℕ) where
  L : Flow D n
  μ : Stream D n
  η : D → ℝ
  ρ : Rows D n ℝ
  s : D → ℝ

variable (r : D → ℝ) (α : ℝ) (F : Recipe D n)
def fee := Noise.cost F.L (carrier P τ) (noiseCoeff P m τ F.η) F.μ

structure Ready : Prop where
  matchFlow : Suits P m F.L
  tune : F.L.Tuned F.ρ F.s
  pos : ∀ i, 0 < F.s i
  normalize : ∀ i, r i * Real.exp (-2*α) * F.s i ^ 2 = 1

def Radius (M : ℝ) := radii M F.ρ F.η

structure Prepared (A : Type) [Field A] [CharZero A] [IsAlgClosed A] (e : K →+* A)
    (r : D → ℝ) (α ε M C : ℝ) : Prop where
  ordered : Ordered P m Q
  trim : Trimmed Q
  tests : ∀ᶠ b : ℕ in atTop,
    (draft P e m τ Q b).Tests e τ (Radius F M) b r α (fee P m τ F + 2*ε) C

variable {P m F r α τ} {ε : ℝ}
lemma prepare (h : Ready P m r α F) (hd : DenseRange (intEmb τ)) (he : 0 < ε) :
    ∃ Q : Template K D n, ∃ C : ℝ, ∀ᶠ M in atTop, Prepared P m τ Q F A e r α ε M C := by
  let f := carrier P τ
  let c := noiseCoeff P m τ F.η
  obtain ⟨k,hk⟩ := precision F.L f c F.μ F.s F.ρ hd h.tune h.pos he
  let Q := paint F.L f c F.μ F.s F.ρ hd k
  have ho : Ordered P m Q := h.matchFlow.ordered hd h.tune k
  have ha := approx_counter F.L f c F.μ (rotations hd F.ρ)
  obtain ⟨C,hC⟩ := (isCompact_range (Complex.continuous_re.comp ha.cont)).bddBelow
  refine ⟨Q,-C,?_⟩
  filter_upwards [hk] with M hM
  refine ⟨ho,trimmed hd k,tests_limit _ _ _ _ _ ho.noAdj hd h.pos h.normalize he ?_ hM⟩
  intro x
  rw [neg_neg]
  exact hC (Set.mem_range_self x)

omit [Nonempty X] in
lemma Prepared.mono {Q : Template K D n} {C C' : ℝ}
    (h : Prepared P m τ Q F A e r α ε M C) (hle : C ≤ C') :
    Prepared P m τ Q F A e r α ε M C' := by
  refine ⟨h.ordered,h.trim,?_⟩
  filter_upwards [h.tests] with b hb
  intro σ hh z hz
  obtain ⟨g,u,hg,hu,hp,ha⟩ := hb σ hh z hz
  exact ⟨g,u,hg,hu,fun x => (hp x).trans (add_le_add le_rfl hle),ha⟩

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
One radius, test constant, and score budget work simultaneously at every complex place.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

open Lid Sensor
variable [Fintype J] [Fintype X] [Nonempty X] {κ h T M H : ℝ}
    {ρ : Rows D n ℝ} {η : D → ℝ}

variable {e} (S : PriceSystem e) (F : PlaceC K → Recipe D n)
    (Q' : PlaceC K → Template K D n) {r : D → ℝ} {α C ε : ℝ}

def LayoutOK (P : Mux K env J D n) (F : PlaceC K → Recipe D n) (h T κ H : ℝ) :=
  ∀ τ, (∀ j i, H ≤ adjusted P h T κ (F τ).ρ j i) ∧
    ∀ j i k, freq P j k < freq P j i →
      adjusted P h T κ (F τ).ρ j k + H ≤ adjusted P h T κ (F τ).ρ j i

structure Plans (e : K →+* A) (r : D → ℝ) (α ε κ M C H : ℝ) : Prop where
  pre : ∀ τ, Prepared P m τ (Q' τ) (F τ) A e r α ε M C
  pos : 0 ≤ H
  aux : κ*M ≤ H
  extra : ∀ τ i, -H ≤ κ*(F τ).η i

variable {P m F Q'}
lemma configure (e : K →+* A) (hd : ∀ τ : PlaceC K, DenseRange (intEmb τ))
    (h : ∀ τ, Ready P m r α (F τ)) (he : 0 < ε) (κ : ℝ) :
    ∃ Q M C H, Plans P m F Q e r α ε κ M C H := by
  choose Q C hQ using fun τ => prepare e (h τ) (hd τ) he
  obtain ⟨c,hc⟩ := (Set.finite_range C).bddAbove
  obtain ⟨M,hM⟩ := (eventually_all.mpr hQ).exists
  obtain ⟨D,hD⟩ := (Set.finite_range (fun x : PlaceC K × D => -(κ*(F x.1).η x.2))).bddAbove
  refine ⟨Q,M,c,max 0 (max (κ*M) D),fun τ => (hM τ).mono e (hc (Set.mem_range_self τ)),
    le_max_left ..,(le_max_left _ _).trans (le_max_right ..),?_⟩
  intro τ i
  exact neg_le.mp ((hD (Set.mem_range_self (τ,i))).trans
    ((le_max_right _ _).trans (le_max_right ..)))

omit [Fintype J] [Fintype X] [Nonempty X] [CharZero A] [IsAlgClosed A] [IsGalois ℚ K] in
lemma layout (P : Mux K env J D n) (F : PlaceC K → Recipe D n)
    (hh : 0 < h) (κ H : ℝ) :
    ∀ᶠ T in atTop, LayoutOK P F h T κ H :=
  eventually_all.mpr fun τ => late_adjusted P hh H κ (F τ).ρ

omit [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A] in
lemma overhead_limit (P : Mux K env J D n) :
    Tendsto (fun b : ℕ => overhead (P.Assign b) D / b) atTop (𝓝 0) := by
  have hu : Tendsto (fun b : ℕ => Real.log (Nat.card (P.Assign b)) / b) atTop (𝓝 0) :=
    P.tends_log_card.comp tendsto_natCast_atTop_atTop
  have hh := (((tendsto_const_div_atTop_nhds_zero_nat 2).add hu).const_mul
    (Fintype.card D : ℝ)).add (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  simpa only [Lid.overhead,add_div,mul_div_assoc,add_zero,mul_zero] using hh

end OrderTriple.Cascade
end

/-
SPDX-License-Identifier: Apache-2.0
Admission to the empirical product formula with the exact deformed price at each embedding.
-/
noncomputable section
namespace OrderTriple.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Beal.PowerPrice OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Hermite Noise Newton NumberField Filter Topology
open scoped Classical BigOperators Matrix
variable {K A B X D J : Type} [Field K] [Field A] [Field B]
    {env : Env X} {n : ℕ} (P : Mux K env J D n)
    (e : K →+* A) (m : D → Bool)
variable [NumberField K] [IsGalois ℚ K] [CharZero A] [IsAlgClosed A]
  [Fintype D] {b : ℝ} (τ : K →+* ℂ)
  (Q : Template K D n)

open Lid Sensor
variable [Fintype J] [Fintype X] [Nonempty X] {κ h T M H : ℝ}
    {ρ : Rows D n ℝ} {η : D → ℝ}

variable {e} (S : PriceSystem e) (F : PlaceC K → Recipe D n)
    (Q' : PlaceC K → Template K D n) {r : D → ℝ} {α C ε : ℝ}

variable (h T κ M : ℝ)
def coldBill (b : ℕ) (τ : PlaceC K) :=
  S.coldPrice (game P e m τ (Q' τ) h T b) (config P h T κ M (F τ).ρ (F τ).η b)

variable {P m S F Q' h T κ M}
lemma Plans.admissible (hp : Plans P m F Q' e r α ε κ M C H)
    (hr : ∀ i, 0 < r i) (hl : LayoutOK P F h T κ H) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b : ℕ in atTop,
      Admits S (P.rig e h T true b) (inst P m A) (Lid.scale (weights P h T) b)
        r α κ b ((𝔼 τ, (fee P m τ (F τ) + 2*ε)) + δ) (coldBill P m S F Q' h T κ M b) := by
  filter_upwards [eventually_all.mpr (fun τ => (hp.pre τ).tests),
    (overhead_limit P).eventually (ge_mem_nhds hd),eventually_gt_atTop 0] with b hb ho hpos
  have hv : 0 < (b:ℝ) := by exact_mod_cast hpos
  have hf (τ) := fits_of_large P S hv hp.pos hp.aux (hp.extra τ) (hl τ).1
  refine admit_art (H:=Mux.height h T) (C:=C)
    (L:=fun τ => draft P e m τ (Q' τ) b)
    (M:=fun τ => boxLeg P e m τ (Q' τ) b S.arena S.cold (Lid.scale (weights P h T) b)
      (κ/b) (Radius (F τ) M))
    (ρ:=fun τ => Radius (F τ) M) (h:=fun τ => fee P m τ (F τ) + 2*ε)
    hv hr (fun _ => rfl) (fun τ => plain ..) ?_ ?_ hb (add_le_add le_rfl ho)
  · intro τ
    exact supplied P m τ (Q' τ) b _ _ _ S (hp.pre τ).ordered (hp.pre τ).trim (hf τ)
      ((hl τ).2 0)
  intro τ
  exact le_of_eq (bill P e m τ (Q' τ) h T b S.arena S.cold _ _ _
    ((hf τ).integral P e m τ _)).symm

end OrderTriple.Cascade
end
