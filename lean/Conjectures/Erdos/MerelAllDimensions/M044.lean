import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M006
import Conjectures.Erdos.MerelAllDimensions.M022
import Conjectures.Erdos.MerelAllDimensions.M043

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.AsymptoticSpectrum.Tensor.Classes
section
abbrev sourceTypeUp0057.{u} {α : Sort u} (_ : α) : Sort u := α
open Finset
section
namespace Tensor
end Tensor
open Tensor
open Partitions
variable {K K' : Type} [CommRing K] [CommRing K'] {V V' W A B Ω Θ ι : Type} [Fintype Ω] [Fintype Θ]
  {κ : Partitions V Ω} {κ' : Partitions V Θ} [κ.HasFiniteSupport] [κ'.HasFiniteSupport]
  {μ : Ω → K} {ν : Θ → K}
structure Tensor.WeightedSamples (K V : Type) [CommRing K] : Type 1 where
  {Ω : Type}
  [fintype : Fintype Ω]
  partitions : Partitions V Ω
  [finite : partitions.HasFiniteSupport]
  weight : Ω → K
instance Tensor.srcUp00571 : sourceTypeUp0057 (@WeightedSamples.fintype) := @WeightedSamples.fintype
instance Tensor.srcUp00572 : sourceTypeUp0057 (@WeightedSamples.finite) := @WeightedSamples.finite
abbrev Tensor.WeightedSamples.kron (S T : WeightedSamples K V) : WeightedSamples K V :=
  ⟨S.partitions.prod T.partitions, (Tensor.kron S.weight T.weight)⟩
variable (K V) in
def Tensor.TensorClass : Type 1 := Quot fun S T : WeightedSamples K V => ∃ e : S.Ω ≃ T.Ω,
  (∀ s, S.weight s = T.weight (e s)) ∧ ∀ v s t, T.partitions v (e s) (e t) ↔ S.partitions v s t
variable (κ μ) in
def Tensor.classOf : TensorClass K V := Quot.mk _ ⟨κ, μ⟩
theorem Tensor.TensorClass.exists_classOf_eq (a : TensorClass K V) :
    ∃ T : WeightedSamples K V, classOf T.partitions T.weight = a := a.exists_rep
theorem Tensor.classOf_congr (e : Ω ≃ Θ) (eq : ∀ s, μ s = ν (e s))
    (iff : ∀ v s t, κ' v (e s) (e t) ↔ κ v s t) : classOf κ μ = classOf κ' ν :=
  Quot.sound ⟨e, eq, iff⟩
abbrev Tensor.TensorClass.scalar (γ : K) : TensorClass K V := classOf ⊤ fun _ : Unit => γ
instance : Zero (TensorClass K V) := ⟨.scalar 1⟩
instance : Add (TensorClass K V) where
  add := Quot.map₂ .kron
    (fun _ _ _ ⟨e, eq, iff⟩ => ⟨.prodCongr (.refl _) e, by simp [eq], by simp [iff]⟩)
    fun _ _ _ ⟨e, eq, iff⟩ => ⟨.prodCongr e (.refl _), by simp [eq], by simp [iff]⟩
instance : AddCommMonoid (TensorClass K V) :=
  { add_assoc a b c := Quot.induction_on₃ a b c fun _ _ _ =>
      classOf_congr (.prodAssoc ..) (fun _ => mul_assoc ..) fun _ _ _ => and_assoc.symm, add_comm a b := Quot.induction_on₂ a b fun _ _ =>
      classOf_congr (.prodComm ..) (fun _ => mul_comm ..) fun _ _ _ => and_comm
    zero_add := Quot.ind fun _ => classOf_congr (.punitProd _) (by simp) (by simp), add_zero := Quot.ind fun _ => classOf_congr (.prodPUnit _) (by simp) (by simp)
    nsmul := nsmulRec
  }
theorem Tensor.classOf_prod : classOf (κ.prod κ') ((Tensor.kron μ ν)) = classOf κ μ + classOf κ' ν := rfl
theorem Tensor.classOf_smul (γ : K) : classOf κ (γ • μ) = .scalar γ + classOf κ μ :=
  classOf_congr (Equiv.punitProd _).symm (by simp) (by simp)
@[simp] theorem Tensor.classOf_one [Unique Ω] : classOf κ (1 : Ω → K) = 0 :=
  classOf_congr (.ofUnique ..) (by simp) fun v s t => by simp [Subsingleton.elim s t]
theorem Tensor.classOf_pi [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    (κ : ∀ i, Partitions V (Ω i)) [∀ i, (κ i).HasFiniteSupport] (μ : ∀ i, Ω i → K) :
    classOf (.pi κ) (fun s => ∏ i, μ i (s i)) = ∑ i, classOf (κ i) (μ i) := by
  induction card_eq : Fintype.card ι generalizing ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 card_eq
    simp [← Pi.one_def]
  | succ n ih =>
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, ← ih _ _ (by simp [card_eq]), ← classOf_prod]
    exact classOf_congr (.piSplitAt i Ω) (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
      (by simp [← and_forall_ne (p := fun j => κ j _ _ _) i])
theorem Tensor.classOf_pow (n : ℕ) :
    classOf (.pi fun _ : Fin n => κ) (fun s => ∏ l, μ (s l)) = n • classOf κ μ := by
  simp [classOf_pi _ fun _ => μ]
section
namespace Tensor.TensorClass
end Tensor.TensorClass
open Tensor.TensorClass
def Tensor.TensorClass.push (h : V → V') : TensorClass K V →+ TensorClass K V' where
  toFun := Quot.map (fun T => ⟨T.partitions.push h, T.weight⟩)
    fun _ _ => .imp fun _ => .imp_right (by simp +contextual)
  map_zero' := classOf_congr (.refl _) (by simp) (by simp)
  map_add' a b := Quot.induction_on₂ a b fun _ _ =>
    classOf_congr (.refl _) (by simp) (by simp [forall_and])
variable (κ μ) in
theorem Tensor.TensorClass.push_classOf_eq (h : V → V') : push h (classOf κ μ) = classOf (κ.push h) μ := rfl
@[simp] theorem Tensor.TensorClass.push_id (a : TensorClass K V) : push id a = a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [push_classOf_eq]
theorem Tensor.TensorClass.push_push (f : V → V') (g : V' → W) (a : TensorClass K V) :
    push g (push f a) = push (g ∘ f) a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [push_classOf_eq]
theorem Tensor.TensorClass.exists_finset_push_classOf_eq (a : TensorClass K V) :
    ∃ (Q : Finset V) (T : WeightedSamples K Q), push (↑) (classOf T.partitions T.weight) = a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨Q, eq⟩ := T.partitions.exists_restrict_eq
  exact ⟨Q, ⟨(T.partitions ·), T.weight⟩, by simp [push_classOf_eq, eq]⟩
noncomputable def Tensor.TensorClass.images (a : TensorClass K V) (τ : Partitions V A) : Set (A → K) :=
  a.liftOn (fun T => Tensor.images T.partitions T.weight τ) fun _ _ ⟨e, eq, iff⟩ => by
    have ⟨le, ge⟩ := IsSimulatedBy.and_of_injective e.injective (by simp) eq
      fun v s t _ _ => iff v s t
    simpa using (le id τ).antisymm (ge id τ)
instance : Preorder (TensorClass K V) where
  le a b := ∀ ⦃W A⦄ (g : V → W) (τ : Partitions W A), (push g a).images τ ⊆ (push g b).images τ
  le_refl _ _ _ _ _ := le_rfl
  le_trans _ _ _ h h' _ _ g τ := (h g τ).trans (h' g τ)
variable {a b : TensorClass K V} {τ : Partitions V A}
theorem Tensor.TensorClass.images_classOf : (classOf κ μ).images τ = Tensor.images κ μ τ := rfl
theorem Tensor.TensorClass.images_subset (h : V → W) : a.images τ ⊆ (push h a).images (τ.push h) :=
  Quot.inductionOn a fun _ => Set.image_mono fun _ box =>
    box.preimage h id fun v _ _ => .imp (push_apply.1 · v rfl) (push_apply.1 · v rfl)
theorem Tensor.TensorClass.images_add : (a + classOf κ μ).images τ =
    (fun R x => ∑ u, μ u * R (x, u)) '' a.images (τ.prod κ) := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  let e := Equiv.prodAssoc A Ω T.Ω
  let B := {E | (τ.prod (κ.prod T.partitions)).IsBox E}
  let B' := {E | ((τ.prod κ).prod T.partitions).IsBox E}
  have boxes : (e ⁻¹' ·) '' B = B' := by
    refine subset_antisymm ?_ fun E box =>
      ⟨_, box.preimage id e.symm (by simp +contextual [e]), by simp⟩
    rintro _ ⟨E, box, rfl⟩
    exact box.preimage id e (by simp +contextual [e])
  let Φ (R : A × Ω → K) (x) := ∑ u, μ u * R (x, u)
  have sums (E) : fibreSum E ((Tensor.kron μ T.weight)) = Φ (fibreSum (e ⁻¹' E) T.weight) := by
    simp only [Φ, funext_iff, fibreSum_apply, sum_filter, Fintype.sum_prod_type, mul_sum,
      mul_ite, mul_zero]
    exact fun _ => rfl
  rw [add_comm, ← classOf_prod]
  calc (fibreSum · ((Tensor.kron μ T.weight))) '' B
    _ = Φ '' ((fibreSum · T.weight) '' ((e ⁻¹' ·) '' B)) := by simp only [Set.image_image, sums]
    _ = Φ '' ((fibreSum · T.weight) '' B') := by rw [boxes]
instance : IsOrderedAddMonoid (TensorClass K V) :=
  { add_le_add_left a b h c W A g τ := by
      obtain ⟨T, rfl⟩ := c.exists_classOf_eq
      simp only [map_add, push_classOf_eq]
      grw [images_add, images_add, h g _] }
theorem Tensor.IsSimulatedBy.classOf_le (h : IsSimulatedBy κ μ κ' ν) :
    classOf κ μ ≤ classOf κ' ν := h
def Tensor.TensorClass.map (f : K →+* K') : TensorClass K V →+ TensorClass K' V where
  toFun := Quot.map (fun T => ⟨T.partitions, f ∘ T.weight⟩)
    fun _ _ => .imp fun _ => .imp_left (by simp +contextual)
  map_zero' := classOf_congr (.refl _) (by simp) (by simp)
  map_add' a b := Quot.induction_on₂ a b fun _ _ => classOf_congr (.refl _) (by simp) (by simp)
variable {f : K →+* K'}
theorem Tensor.TensorClass.map_classOf : map f (classOf κ μ) = classOf κ (f ∘ μ) := rfl
@[simp] theorem Tensor.TensorClass.map_push (h : V → W) : map f (push h a) = push h (map f a) :=
  Quot.inductionOn a fun _ => rfl
theorem Tensor.TensorClass.images_push_map (g : V → W) {τ : Partitions W A} :
    (push g (map f a)).images τ = (f ∘ ·) '' (push g a).images τ := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [map_classOf, push_classOf_eq, images_classOf, Tensor.images, Set.image_image,
    Function.comp_def, fibreSum]
theorem Tensor.TensorClass.map_mono (le : a ≤ b) : map f a ≤ map f b :=
  fun _ _ g τ => by grw [images_push_map, images_push_map, le g τ]
variable [Fintype A] [Fintype B] [Finite V]
variable (A) in
def Tensor.TensorClass.ghz : TensorClass K V := classOf ⊥ (1 : A → K)
@[simp] theorem Tensor.TensorClass.map_ghz : map f (ghz A : TensorClass K V) = ghz A := by
  simp [ghz, map_classOf, Function.comp_def, Pi.one_def]
theorem Tensor.TensorClass.nsmul_ghz (n : ℕ) : (n • ghz A : TensorClass K V) = ghz (Fin n → A) :=
  (classOf_pow n).symm.trans (classOf_congr (.refl _) (by simp) (by simp [funext_iff]))
theorem Tensor.TensorClass.ghz_mono [Nonempty V] (h : Fintype.card A ≤ Fintype.card B) :
    (ghz A : TensorClass K V) ≤ ghz B := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact IsSimulatedBy.of_injective e.injective (by simp) (by simp +contextual [eq_comm]) (by simp)
theorem Tensor.TensorClass.push_ghz_le_nsmul [Nonempty V] (f : V → W) {l : ℕ} (h : Fintype.card A ≤ 2 ^ l) :
    push f (ghz A : TensorClass K V) ≤ l • push f (ghz Bool) := by
  rw [← map_nsmul, nsmul_ghz]
  exact IsSimulatedBy.push (ghz_mono (by simpa)) f
theorem Tensor.TensorClass.push_ghz_le [Finite V'] (f : V' → V) : push f (ghz A) ≤ (ghz A : TensorClass K V) :=
  IsSimulatedBy.of_le bot_le
variable (K) in
def Tensor.TensorClass.wire (p q : W) (A : Type := Bool) [Fintype A] : TensorClass K W :=
  push ![p, q] (ghz A)
@[simp] theorem Tensor.TensorClass.push_wire (y : W → V') (p q : W) :
    push y (wire K p q A) = wire K (y p) (y q) A :=
  (push_push ..).trans (congrArg (push · _) (FinVec.map_eq y ![p, q]).symm)
theorem Tensor.TensorClass.wire_comm (p q : W) : wire K p q A = wire K q p A :=
  classOf_congr (.refl _) (fun _ => rfl) (by simp [Fin.forall_fin_two, and_comm])
theorem Tensor.TensorClass.classOf_le_add_wire {κ κ' : Partitions W Ω} [κ.HasFiniteSupport] [κ'.HasFiniteSupport]
    {p q : W} (i : Ω → A) (knows : κ p ≤ .ker i)
    (learns : ∀ w s t, κ w s t → (q = w → i s = i t) → κ' w s t) :
    classOf κ' μ ≤ classOf κ μ + wire K p q A := by
  refine IsSimulatedBy.of_injective (h := fun s => (s, i s)) (fun _ _ => congrArg Prod.fst)
    (by simp) ?onto ?known
  case onto =>
    refine fun (t, a) _ near => ⟨t, Prod.ext rfl ?_⟩
    obtain ⟨_, ⟨s, -, rfl⟩, part, index⟩ := near p
    calc i t = i s := knows part
      _ = a := (push_apply.1 index 0 rfl).symm
  case known =>
    exact fun w s _ t _ ⟨part, index⟩ => learns w s t part (push_apply.1 index 1)
variable (K) in
theorem Tensor.TensorClass.wire_le_add_wire (p q r : W) : wire K p r ≤ wire K p q + wire K q r :=
  classOf_le_add_wire id (fun _ _ same => push_apply.1 same 1 rfl)
    (by simp +contextual [Fin.forall_fin_two])
theorem Tensor.TensorClass.exists_push_le_push_add_sum_wire (a : TensorClass K V') : ∃ (Q : Finset V') (n : ℕ),
    ∀ {W} (y y' : V' → W), push y' a ≤ push y a + ∑ v : Q, n • wire K (y v) (y' v) := by
  classical
  obtain ⟨Q, T, rfl⟩ := a.exists_finset_push_classOf_eq
  refine ⟨Q, Fintype.card T.Ω, fun {W} y y' => ?_⟩
  let moved (S : Finset Q) :=
    classOf (T.partitions.push fun v => if v ∈ S then y' v else y v) T.weight
  suffices ∀ S, moved S ≤ moved ∅ + ∑ v ∈ S, Fintype.card T.Ω • wire K (y v) (y' v) by
    simpa [moved, push_push, push_classOf_eq, Function.comp_def] using this univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | insert v S new ih =>
    have sent : moved (insert v S) ≤ moved S + wire K (y v) (y' v) (Quotient (T.partitions v)) := by
      refine classOf_le_add_wire (⟦·⟧) (fun s t same => ?knows) fun w s t same part => ?learns
      case knows => exact Quotient.sound (push_apply.1 same v (ite_eq_right new))
      refine push_apply.2 fun u placed => ?_
      obtain rfl | ne := eq_or_ne u v
      · exact Quotient.exact (part (by simpa using placed))
      · exact push_apply.1 same u (by simpa [ne] using placed)
    have bits : wire K (y v) (y' v) (Quotient (T.partitions v)) ≤
        Fintype.card T.Ω • wire K (y v) (y' v) :=
      push_ghz_le_nsmul _ ((Fintype.card_quotient_le _).trans Nat.lt_two_pow_self.le)
    grw [sent, bits, ih, sum_insert new, add_assoc, add_comm (∑ _ ∈ S, _)]
end
end
end

-- Lib.AsymptoticSpectrum.Tensor.Mass
section
open Finset Real
namespace Tensor
variable {K : Type} [ValuedSeminormedRing K] {V W Ω Θ : Type} [Fintype Ω] [Fintype Θ]
  {μ : Ω → K} {ν : Θ → K} {a b : TensorClass K V} {h h' : ℝ}
def mass {K : Type} [SeminormedAddGroup K] (μ : Ω → K) : ℝ := ∑ s, ‖μ s‖
theorem mass_nonneg {K : Type} [SeminormedAddGroup K] {μ : Ω → K} : 0 ≤ mass μ :=
  sum_nonneg fun _ _ => norm_nonneg _
theorem mass_kron_le_exp (hμ : mass μ ≤ exp h) (hν : mass ν ≤ exp h') :
    mass ((Tensor.kron μ ν)) ≤ exp (h + h') :=
  calc mass ((Tensor.kron μ ν)) ≤ mass μ * mass ν := by
        rw [mass, mass, mass, sum_mul_sum, ← Fintype.sum_prod_type']
        exact sum_le_sum fun _ _ => norm_mul_le ..
    _ ≤ exp h * exp h' := mul_le_mul hμ hν mass_nonneg (exp_nonneg h)
    _ = _ := (exp_add ..).symm
variable (Ω) in
theorem mass_one_le : mass (1 : Ω → K) ≤ exp (log (Fintype.card Ω)) := by
  grw [mass, ← le_exp_log, Pi.one_def, ValuedSeminormedRing.norm_one_le]
  simp
namespace TensorClass
variable (a) in
protected def mass : ℝ :=
  a.liftOn (Tensor.mass ·.weight) fun _ T ⟨e, eq, _⟩ => by
    simp only [Tensor.mass, eq, e.sum_comp (‖T.weight ·‖)]
@[simp] theorem mass_push (f : V → W) : (push f a).mass = a.mass :=
  a.inductionOn fun _ => rfl
theorem mass_zero_le : (0 : TensorClass K V).mass ≤ exp 0 := by
  simpa using! mass_one_le (K := K) Unit
theorem mass_wire_le (p q : V) : (wire K p q).mass ≤ exp (log 2) := by
  simpa [wire, ghz] using! mass_one_le (K := K) Bool
theorem mass_add_le_exp : a.mass ≤ exp h → b.mass ≤ exp h' → (a + b).mass ≤ exp (h + h') :=
  Quot.induction_on₂ a b fun _ _ => mass_kron_le_exp
theorem mass_sum_le_exp {a : Ω → TensorClass K V} {h : Ω → ℝ} (le : ∀ i, (a i).mass ≤ exp (h i)) :
    (∑ i, a i).mass ≤ exp (∑ i, h i) :=
  sum_hom_rel (r := fun a : TensorClass K V => (a.mass ≤ exp ·)) mass_zero_le
    fun i _ _ => mass_add_le_exp (le i)
end TensorClass
theorem norm_dotProduct_le_exp (hμ : mass μ ≤ exp h) (ha : a.mass ≤ exp h') {κ R}
    (hR : R ∈ a.images κ) : ‖μ ⬝ᵥ R‖ ≤ exp (h + h') := by
  classical
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨E, -, rfl⟩ := hR
  calc _ = ‖∑ z with z ∈ E, ((Tensor.kron μ T.weight)) z‖ := by
        simp [dotProduct, sum_filter, Fintype.sum_prod_type, mul_sum]
    _ ≤ mass ((Tensor.kron μ T.weight)) := by grw [norm_sum_le, filter_subset, mass]
    _ ≤ _ := mass_kron_le_exp hμ ha
end Tensor
end

-- New.Seed.VertexReduction.DegreeReduction
section
open Finset Classical
open Fintype (card)
namespace PlaneNet
open VertexModel
variable {R A D H : Type} [CommRing R] [Fintype D] {q e : ℕ}
theorem partitionFunction_legDarts (t : _ → R) (x) :
    (ofShapes D fun _ : Unit => legDarts Empty (q + 1)).partitionFunction t x =
      t ⟨(), x ∘ .cast List.length_ofFn⟩ := by
  let 𝒯 := ofShapes D fun _ : Unit => legDarts Empty (q + 1)
  let r : 𝒯.Site := ⟨(), x ∘ .cast List.length_ofFn⟩
  have letters : 𝒯.lettersOf {r} = legLetters x := by
    rw [lettersOf, Multiset.singleton_bind, legLetters, portLetters, Fin.univ_val_map]
    refine congrArg _ (List.ext_getElem ?_ ?_) <;> simp [𝒯, r, legDarts, -List.ofFn_succ]
  have only (K : Finset _) : 𝒯.IsConfiguration x K.1 ↔ K = {r} := by
    refine ⟨fun hK => ?_, fun eq => by simp [eq, IsConfiguration, letters]⟩
    have same : ∀ s ∈ K, s = r := fun ⟨_, δ⟩ hs => congrArg (Sigma.mk ()) <| funext fun i =>
      formsDiscs_legDarts.ofShapes.formsMaps.eq_of_mem_lettersAt_leg hK hs
        (List.mem_ofFn.2 ⟨i, Prod.ext (List.get_ofFn ..) rfl⟩)
    obtain ⟨s, hs, -⟩ := hK.exists_mem_lettersAt_leg 0
    exact eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨s, hs⟩, same⟩
  show 𝒯.partitionFunction t x = t r
  simp [partitionFunction, only, filter_eq']
variable [Fintype H] {M : H → List (Dart (Fin (e + 1) ⊕ A))} {T : H → Type} [∀ h, Fintype (T h)]
  {Γ : ∀ c : Sigma T, PlaneGraph (M c.1).length}
section
variable {c : Sigma T} (y : Fin (M c.1).length ⊕ (Γ c).Edge → D)
def graphSite : (Γ c).Vertex ↪ Σ p, Fin (substitute Γ p).length → D where
  toFun v := ⟨⟨c, v⟩, fun i => y (((Γ c).darts v).get (i.cast (List.length_map _))).1⟩
  inj' _ _ eq := by simpa using congr($eq.1)
theorem lettersAt_graphSite (v) :
    ((ofShapes D (PlaneNet.substitute Γ))).lettersAt (graphSite y v) = ((Γ c).darts v).map fun d => (placeDart Γ c d, y d.1) :=
  List.ext_getElem (by simp [graphSite, DFunLike.coe]) (by simp [graphSite, DFunLike.coe])
theorem ofFn_graphSite (v) : .ofFn (graphSite y v).2 = ((Γ c).darts v).map (y ·.1) := by
  simpa [Function.comp_def] using (have eqStep1 := lettersAt_graphSite y v; congr(($eqStep1).map Prod.snd))
end
variable (D Γ) in
noncomputable abbrev wholeGraphs : VertexModel (Fin (e + 1) ⊕ A ⊕ Σ c, (Γ c).Edge) D where
  Site := Σ r : (ofShapes D M).Site, Σ ν, (Γ ⟨r.1, ν⟩).Edge → D
  lettersAt q := ((ofShapes D M).lettersAt q.1).map (.map oldDart id)
noncomputable abbrev graphSites : (wholeGraphs D Γ).Site → Finset ((ofShapes D (PlaneNet.substitute Γ))).Site :=
  fun ⟨⟨_, δ⟩, _, η⟩ => univ.map (graphSite (Sum.elim δ η))
theorem pairsUp_graphSites (q) :
    PairsUp (((ofShapes D (PlaneNet.substitute Γ))).lettersOf (graphSites q).1) ((wholeGraphs D Γ).lettersAt q) := by
  obtain ⟨⟨h, δ⟩, ν, η⟩ := q
  let c : Sigma T := ⟨h, ν⟩
  let y := Sum.elim δ η
  let letter (d) := (placeDart Γ c d, y d.1)
  have flip_letter : Function.Semiconj letter Dart.flip flipLetter :=
    fun d => Prod.ext (semiconj_graft _ _ d) rfl
  have legs : (legDarts (Γ c).Edge (M c.1).length).map letter =
      (wholeGraphs D Γ).lettersAt ⟨⟨h, δ⟩, ν, η⟩ := by
    simp [legDarts, letter, y, c, graft, Function.comp_def, Prod.map, renameEdges, oldDart]
  have sites (v) : ((ofShapes D (PlaneNet.substitute Γ))).lettersAt (graphSite y v) = ((Γ c).darts v).map letter :=
    lettersAt_graphSite y v
  have closes : excess Dart.flip (dartsOf (univ.1.map (Γ c).darts)) =
      excess Dart.flip (.ofList (legDarts ..)) := (Γ c).planar.excess_eq
  rw [dartsOf, Multiset.bind_map] at closes
  exact excess_bind_map_eq letter flip_letter (congrArg _ <| sites ·) (congrArg _ legs) closes
theorem isPartitionedBy_graphSites {x} (maps : ((ofShapes D (PlaneNet.substitute Γ))).FormsMaps 0) (K : Finset _)
    (hK : ((ofShapes D (PlaneNet.substitute Γ))).IsConfiguration x K.1) : IsPartitionedBy graphSites K := by
  rintro ⟨⟨c, v⟩, l⟩ hs
  obtain ⟨η, hη, -⟩ := hK.exists_edge_data (maps.nodup_dartsOf hK)
  let y (a) := η (placeDart Γ c (a, false)).1
  have data {w l} (hs : ⟨⟨c, w⟩, l⟩ ∈ K) : graphSite y w = ⟨⟨c, w⟩, l⟩ :=
    congrArg (Sigma.mk _) <| funext fun i => by
      have shown := hη _ hs _ (List.mem_ofFn.2 ⟨i, rfl⟩)
      simpa [y] using! shown.symm
  obtain ⟨k, eq⟩ : ∃ k, K.1.map (·.1) = copies Γ k := exists_eq_copies <| by
    simpa only [Multiset.map_map, funext darts_ofShapes] using! hK.closesInside
  have whole (w) : graphSite y w ∈ K := by
    have occurs : ⟨c, w⟩ ∈ K.1.map (·.1) := by
      simpa [eq] using Multiset.mem_map_of_mem (·.1) hs
    obtain ⟨⟨p, l⟩, mem, rfl : p = ⟨c, w⟩⟩ := Multiset.mem_map.1 occurs
    exact data mem ▸ mem
  refine ⟨⟨⟨_, y ∘ .inl⟩, _, y ∘ .inr⟩, by simpa [subset_iff, whole] using ⟨v, data hs⟩, ?_⟩
  rintro ⟨⟨h, δ⟩, ν, ζ⟩ ⟨inside, mem⟩
  obtain ⟨_, -, ⟨⟩⟩ := mem_map.1 mem
  let c : Sigma T := ⟨h, ν⟩
  let y' := Sum.elim δ ζ
  suffices same : y' = y by simp [← same, y']
  ext a
  obtain ⟨w, hw⟩ := (Γ c).exists_mem a
  have shown : (placeDart Γ c (a, false), y' a) ∈ ((ofShapes D (PlaneNet.substitute Γ))).lettersAt (graphSite y' w) :=
    lettersAt_graphSite y' w ▸ List.mem_map_of_mem hw
  show y' a = η (placeDart Γ c (a, false)).1
  exact hη _ (inside (mem_map_of_mem _ (mem_univ w))) _ shown
theorem FormsDiscs.partitionFunction_substitute (discs : FormsDiscs M)
    (table : ∀ c, (Γ c).Vertex → List D → R) (x) :
    ((ofShapes D (PlaneNet.substitute Γ))).partitionFunction (fun s => table s.1.1 s.1.2 (.ofFn s.2)) x =
      (ofShapes D M).partitionFunction (fun r => ∑ ν, (Γ ⟨r.1, ν⟩).signature (table _) r.2) x := by
  let 𝒯 := ofShapes D M
  let 𝒬 := wholeGraphs D Γ
  let entry (s : ((ofShapes D (PlaneNet.substitute Γ))).Site) := table s.1.1 s.1.2 (.ofFn s.2)
  have maps : ((ofShapes D (PlaneNet.substitute Γ))).FormsMaps 0 :=
    ((discs.comp Sigma.fst fun _ => rfl).substitute Γ).ofShapes.formsMaps
  let product (q : 𝒬.Site) := ∏ s ∈ graphSites q, entry s
  have sum_eq (h δ) := calc ∑ q with q.1 = ⟨h, δ⟩, product q
    _ = ∑ ν, ∑ η, product ⟨⟨h, δ⟩, ν, η⟩ := by
      rw [sum_filter, Fintype.sum_sigma, Fintype.sum_eq_single ⟨h, δ⟩] <;>
        simp +contextual [Fintype.sum_sigma]
    _ = ∑ ν, (Γ ⟨h, ν⟩).signature (table _) δ := by
      simp only [product, prod_map, entry, ofFn_graphSite]
      rfl
  calc ((ofShapes D (PlaneNet.substitute Γ))).partitionFunction entry x
    _ = 𝒬.partitionFunction product x :=
      maps.partitionFunction_eq_of_isPartitionedBy pairsUp_graphSites
        (fun _ => univ_nonempty.map) (isPartitionedBy_graphSites maps) entry
    _ = 𝒯.partitionFunction (fun r => ∑ ν, (Γ ⟨r.1, ν⟩).signature (table _) r.2) x :=
      discs.ofShapes.formsMaps.partitionFunction_eq_of_sum_fibre Sigma.fst (f := .map oldDart id)
        (injective_oldDart.prodMap Function.injective_id) (comm := fun _ => rfl)
        (legs := fun _ => rfl) (letters := fun _ => rfl) (entries := fun _ _ r _ => sum_eq r.1 r.2)
end PlaneNet
end
