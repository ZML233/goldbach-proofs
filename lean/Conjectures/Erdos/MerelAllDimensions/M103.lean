import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M102

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Lift.Residue.BoxPair
section
open NumberField Function Discrete ModP DigitProfile Filter Module LatticeBox
open scoped NNReal Topology
noncomputable section
section
namespace FiltrationCone
end FiltrationCone
open FiltrationCone
variable {R δ : Type} [CommRing R] [Fintype δ] {ω : Basis δ ℤ R} {q M r : ℕ}
  {S X Y : SampleSpace → R}
theorem LatticeBox.FillsBox.dist_info_le {F} [Field F] [NumberField F] {A : FiltrationCone F}
    [NeZero M] (fills : FillsBox ω M r S) {k : ℝ} (one_le : 1 ≤ k) (le : k ^ 4 * r ≤ M) :
    dist (info A S) (info A (coordMod ω M ∘ S)) ≤ 2 * √(Fintype.card δ) / k := by
  set U := coordMod ω M ∘ S
  let excess (x : R) := x - boxRep ω (coordMod ω M x)
  let Q := excess ∘ S
  have parts : Function.Injective fun x => (excess x, coordMod ω M x) := fun _ _ eq => by
    simpa [excess] using congr(($eq).1 + boxRep ω ($eq).2)
  calc _ = dist (info A (pair Q U)) (info A U) := by
        rw [← info_comp_of_injective parts]
        rfl
    _ ≤ √(entropy Q) :=
      dist_info_pair_le (fills.dependsOnFinite.comp _) fills.uniform.dependsOnFinite
    _ ≤ _ := fills.sqrt_entropy_sub_boxRep_le one_le le
variable (ω q) in
inductive FiltrationCone.IsBoxPair : (SampleSpace → R) → (SampleSpace → R) → Prop
  | mk [NeZero q] {U K V} (joint : Uniform (pair U K)) (fresh : Independent (pair U K) V)
    (short : CoordLE ω V (q ^ 5)) :
    IsBoxPair (V + boxRep ω (q := q ^ 6) ∘ U) (boxRep ω (q := q ^ 4) ∘ K)
theorem FiltrationCone.exists_isBoxPair [NeZero q] {V} (hV : DependsOnFinite V) (short : CoordLE ω V (q ^ 5)) :
    ∃ T Y, IsBoxPair ω q (V + T) Y ∧ Independent (pair T Y) V := by
  obtain ⟨E, joint, fresh⟩ :=
    hV.exists_uniform_independent ((δ → ZMod (q ^ 6)) × (δ → ZMod (q ^ 4)))
  refine ⟨boxRep ω ∘ Prod.fst ∘ E, boxRep ω ∘ Prod.snd ∘ E, .mk joint fresh short, ?_⟩
  exact fresh.comp_left (Prod.map (boxRep ω) (boxRep ω))
namespace FiltrationCone.IsBoxPair
variable (box : IsBoxPair ω q X Y)
include box
theorem left : FillsBox ω (q ^ 6) (q ^ 5) X := by
  obtain ⟨joint, fresh, short⟩ := box
  simpa [add_comm] using (fillsBox_boxRep ω joint.fst).add (fresh.comp_left (boxRep ω ·.1)) short
theorem right : FillsBox ω (q ^ 4) 0 Y := by
  obtain ⟨joint, -, -⟩ := box
  exact fillsBox_boxRep ω joint.snd
theorem independent : Independent X Y := by
  obtain ⟨joint, fresh, -⟩ := box
  exact (joint.swap.independent_pair (fresh.comp_left Prod.swap)).symm.comp
    (fun x => x.1 + boxRep ω x.2) _
theorem uniformMod_left : UniformMod (q ^ 6) X Y := box.left.of_independent box.independent
theorem uniformMod_right : UniformMod (q ^ 4) Y X := box.right.of_independent box.independent.symm
theorem uniformMod_add_smul (s : R) : UniformMod (q ^ 6) (X + s • Y) Y :=
  box.uniformMod_left.add (.comp_left .rfl (s * ·))
theorem coordLE_natCast_smul {v : ℕ} (le : v ≤ q) : CoordLE ω ((v : R) • Y) (q ^ 5) := by
  rw [Nat.cast_smul_eq_nsmul]
  exact (box.right.coordLE.nsmul v).mono (by grw [le, add_zero, pow_succ' q 4])
theorem fillsBox_add_smul {s : R} (short : CoordLE ω (s • Y) (q ^ 5)) :
    FillsBox ω (q ^ 6) (2 * q ^ 5) (X + s • Y) :=
  two_mul (q ^ 5) ▸ box.left.add (box.independent.comp id (s * ·)) short
theorem fillsBox_add_pow_smul [NeZero q] :
    FillsBox ω (q ^ 7) (2 * q ^ 6) (X + (q ^ 3 : R) • Y) := by
  refine ⟨⟨(box.uniformMod_add_smul _).dependsOnFinite, fun π onto kills => ?_⟩, fun o i => ?_⟩
  ·
    let f := π.comp (.coprod (.id R) (.mulLeft (q ^ 3 : R)))
    have covers : Function.Surjective f := onto.comp fun x => ⟨(x, 0), by simp⟩
    have left (x : R) : (q ^ 6 • x, -(q ^ 3 * x)) ∈ f.ker := by simp [f, ← mul_assoc, ← pow_add]
    have right (y) : (0, q ^ 4 • y) ∈ f.ker := by simpa [f, ← mul_assoc, ← pow_add] using kills y
    have flat : Uniform (f ∘ pair X Y) :=
      box.uniformMod_left.uniform_comp_pair box.uniformMod_right covers (⟨_, left ·⟩) right
    exact ⟨flat, flat.dependsOnFinite.independent_unit⟩
  have inside : ω.repr (q ^ 3 * Y o) i ∈ Set.Ico (0 : ℤ) (q ^ 3 * q ^ 4) := by
    rw [← Nat.cast_pow (α := R), ← nsmul_eq_mul, map_nsmul]
    simpa [NeZero.pos q] using box.right.near o i
  have short : |ω.repr (X o) i| ≤ 2 * q ^ 6 := by
    grw [box.left.coordLE o i, Nat.pow_le_pow_right (NeZero.pos q) (Nat.le_succ 5)]
    exact le_of_eq (by push_cast; ring)
  have near : ω.repr (X o) i + ω.repr (q ^ 3 * Y o) i ∈
      Set.Ico (-(2 * q ^ 6) : ℤ) (q ^ 7 + 2 * q ^ 6) := by grind
  simpa using near
end FiltrationCone.IsBoxPair
variable {F : Type} [Field F] [NumberField F] [Algebra R (𝓞 F)]
theorem FiltrationCone.eventually_hasFullNorm_taylorCoordsAt (A : FiltrationCone F) {p : ℕ} (one_lt : 1 < p)
    {a c : Unit → DigitProfile} (compact : IsCompactlySupported (Sum.elim a c)) (N : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ {X Y}, IsBoxPair ω (p ^ i) X Y → ∀ u : 𝓞 F,
      A.HasFullNorm (Sum.elim a c) (taylorCoordsAt u ∘ concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y))
        ((i : ℝ≥0)⁻¹ ^ N) := by
  have boxes {b} hb := A.eventually_hasFullNorm_boxRep ω (a := b) hb one_lt (2 * N + 1)
  filter_upwards [boxes (b := a) (compact.comp .inl), boxes (b := c) (compact.comp .inr),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * profileNorm a + 2 * profileNorm c)]
    with i left right large
  rintro _ _ @⟨_, U, K, V, joint, fresh, -⟩ u
  set T := boxRep ω ∘ U
  set Y := boxRep ω ∘ K
  let V' := (algebraMap R (Unit → 𝓞 F)) ∘ V + u • (algebraMap R (Unit → 𝓞 F)) ∘ Y
  have split : taylorCoordsAt u ∘ concat ((algebraMap R (Unit → 𝓞 F)) ∘ (V + T)) ((algebraMap R (Unit → 𝓞 F)) ∘ Y) = concat ((algebraMap R (Unit → 𝓞 F)) ∘ T + V') ((algebraMap R (Unit → 𝓞 F)) ∘ Y) := by
    simp [V', funext_iff, add_assoc, add_left_comm]
  have apart : Independent ((algebraMap R (Unit → 𝓞 F)) ∘ T) (pair V' ((algebraMap R (Unit → 𝓞 F)) ∘ Y)) := by
    refine (joint.independent_pair fresh).mono ?_ ?_ <;> simp +contextual [FactorsThrough, T, V', Y]
  rw [split]
  refine (left joint.fst (Nat.le_self_pow (by simp) _)).sumElim
    (right joint.snd (Nat.le_self_pow (by simp) _)) apart ?_
  calc _ = (2 * profileNorm a + 2 * profileNorm c) / i * ((i : ℝ≥0)⁻¹ ^ N : ℝ≥0) ^ 2 := by
        push_cast
        ring
    _ ≤ _ := by grw [div_le_one_of_le₀ large i.cast_nonneg, one_mul]
end
end
end

-- New.Lift.Residue.Supermodular
section
open NumberField Function Discrete CatZeroCone ModP Filter Module LatticeBox
open scoped RealInnerProductSpace
noncomputable section
section
namespace FiltrationCone
end FiltrationCone
open FiltrationCone
variable {R δ α β : Type} {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
section Common
variable (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {U : SampleSpace → α} {E : SampleSpace → β}
    {w : A.LimitFibre v} {m : ℝ}
  (cap : -m ≤ ⟪w, v.red (oppositeInfo A (pair U E))⟫) (joint : Uniform (pair U E))
include cap joint
theorem IsDedekindDomain.HeightOneSpectrum.inner_coneAdd_add_le {u : A} [IsCentered u]
    (hu : DependsOnVar u E) :
    ⟪w, v.red ((ConeAdd.coneAdd u (info A U)))⟫ + ⟪w, v.red (info A E)⟫ ≤ ⟪w, v.red u⟫ + m := by
  set o := oppositeInfo A (pair U E)
  have dropped := calc ⟪w, v.red ((ConeAdd.coneAdd u (info A U)))⟫ + (⟪w, v.red (info A E)⟫ + ⟪w, v.red o⟫)
    _ ≤ ⟪w, (ConeAdd.coneAdd (v.red ((ConeAdd.coneAdd u (info A U)))) ((ConeAdd.coneAdd (v.red (info A E)) (v.red o))))⟫ := by
        grw [inner_add_inner_le, inner_add_inner_le]
    _ = ⟪w, v.red u⟫ := by
        rw [← v.red_info_coneAdd joint, v.red_coneAdd_info_coneAdd joint hu]
  linarith
theorem IsDedekindDomain.HeightOneSpectrum.inner_red_info_add_le :
    ⟪w, v.red (info A U)⟫ + ⟪w, v.red (info A E)⟫ ≤ m := by
  simpa using v.inner_coneAdd_add_le (u := 0) cap joint (.zero _)
end Common
open QuotientAddGroup in
theorem IsDedekindDomain.HeightOneSpectrum.inner_mk_add_inner_mk_le
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {w : A.LimitFibre v} {m : ℝ}
    (cap : ∀ {γ} (Z : SampleSpace → γ), -m ≤ ⟪w, v.red (oppositeInfo A Z)⟫) [AddCommGroup α]
    {W : SampleSpace → α} {Λ Λ' : AddSubgroup α} (flat : Uniform (mk' (Λ ⊓ Λ') ∘ W)) :
    letI φ (Λ) := ⟪w, v.red (info A (mk' Λ ∘ W))⟫
    φ Λ + φ Λ' ≤ φ (Λ ⊔ Λ') + m := by
  obtain ⟨_, U, joint, eq⟩ := flat.exists_mk_eq
  set k := mk' (Λ ⊔ Λ') ∘ W
  have known : k.FactorsThrough (mk' Λ' ∘ W) := .comp_left .rfl (map Λ' _ (.id α) le_sup_right)
  have given : Independent k U := joint.swap.independent.mono known .rfl
  simp only [← info_congr eq, info_pair given]
  exact v.inner_coneAdd_add_le (cap _) joint (dependsOnVar_info.mono known)
open Ideal
variable [CommRing R] [Fintype δ] {ω : Basis δ ℤ R} {q n n' : ℕ}
  {ρ : R →+* ZMod n} {π : R →+* ZMod n'} {K K' : Ideal R} {ϖ s : R}
variable (π K s) in
def FiltrationCone.shearedClass : R × R →+ (R ⧸ K) × ZMod n' :=
  ((Ideal.Quotient.mk K : R →+ R ⧸ K).comp (.coprod (.id R) (.mulLeft s))).prod
    ((π : R →+ ZMod n').comp (.snd R R))
@[simp] theorem FiltrationCone.shearedClass_eq_zero {x y : R} :
    shearedClass π K s (x, y) = 0 ↔ x + s * y ∈ K ∧ y ∈ (RingHom.ker π) := by
  simp [shearedClass, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, -map_add]
theorem FiltrationCone.shearedClass_surjective : Surjective (shearedClass π K s) := fun (z, d) => by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, rfl⟩ := ZMod.ringHom_surjective π d
  exact ⟨(x - s * y, y), by simp [shearedClass]⟩
theorem FiltrationCone.sup_ker_shearedClass (le : K ≤ K') : (AddMonoidHom.ker (shearedClass π K s)) ⊔ (AddMonoidHom.ker (shearedClass π K' 0)) = (AddMonoidHom.ker (shearedClass π (K' ⊔ span {s} * (RingHom.ker π)) 0)) := by
  refine (sup_le ?_ ?_).antisymm ?_ <;> intro (x, y) hxy <;>
    obtain ⟨hx, hy⟩ := shearedClass_eq_zero.1 hxy
  ·
    simpa [hy] using
      Submodule.sub_mem_sup (le hx) (mul_mem_mul (mem_span_singleton_self s) hy)
  · exact shearedClass_eq_zero.2 ⟨mem_sup_left hx, hy⟩
  ·
    obtain ⟨k, hk, _, multiple, eq⟩ := Submodule.mem_sup.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_span_singleton_mul.1 multiple
    have split : (x, y) = (s * v, -v) + (k, v + y) := by simp [add_comm _ k, eq]
    refine split ▸ AddSubgroup.add_mem_sup ?_ ?_
    all_goals simp [add_mem, hk, hv, hy]
theorem LatticeBox.info_coordMod_pow (j : ℕ) (V : SampleSpace → R) :
    info A (coordMod ω (q ^ j) ∘ V) = info A (Ideal.Quotient.mk (span {(q : R)} ^ j) ∘ V) := by
  have same (x y : R) :
      coordMod ω (q ^ j) x = coordMod ω (q ^ j) y ↔ x - y ∈ span {(q : R)} ^ j := by
    rw [← sub_eq_zero, ← map_sub]
    simp [coordMod_eq_zero_iff, ← dvd_def, span_singleton_pow, mem_span_singleton, -map_sub]
  exact info_congr (Setoid.ext fun _ _ => (same ..).trans Ideal.Quotient.eq.symm)
theorem LatticeBox.UniformMod.uniform_zmod {m} {V : SampleSpace → R} {Z : SampleSpace → β}
    (h : UniformMod m V Z) (dvd : n ∣ m) : Uniform (ρ ∘ V) :=
  (h.uniform_comp (ρ : R →+ ZMod n) (ZMod.ringHom_surjective ρ) fun x => by
    simp [(ZMod.natCast_eq_zero_iff ..).2 dvd]).1
namespace FiltrationCone.IsBoxPair
open QuotientAddGroup
variable {X Y : SampleSpace → R} (box : IsBoxPair ω q X Y)
include box
theorem uniform_pair (left : n ∣ q) (right : n' ∣ q) : Uniform (pair (ρ ∘ X) (π ∘ Y)) :=
  (box.independent.comp _ _).uniform_pair (box.uniformMod_left.uniform_zmod (left.pow (by simp)))
    (box.uniformMod_right.uniform_zmod (right.pow (by simp)))
theorem uniform_mk_inf_far (mem : ↑q ∈ (RingHom.ker π)) :
    Uniform (mk' ((AddMonoidHom.ker (shearedClass π ((span {(q : R)} ^ 7)) (q ^ 3))) ⊓ (AddMonoidHom.ker (shearedClass π ((span {(q : R)} ^ 6)) 0))) ∘ pair X Y) := by
  refine box.uniformMod_left.uniform_comp_pair box.uniformMod_right (mk'_surjective _)
    (fun x => ⟨-(q ^ 3 * x), ?_⟩) fun y => ?_
  all_goals
    simp [mul_mem_right, ((RingHom.ker π)).pow_mem_of_mem mem, ← mul_assoc, ← pow_add, span_singleton_pow]
theorem uniform_mk_inf_near (mem : ↑q ∈ (RingHom.ker π)) (mem' : (q ^ 4 : R) ∈ K) :
    Uniform (mk' ((AddMonoidHom.ker (shearedClass π ((span {(q : R)} ^ 6)) ϖ)) ⊓ (AddMonoidHom.ker (shearedClass π K 0))) ∘ pair X Y) := by
  refine box.uniformMod_right.uniform_comp_pair box.uniformMod_left
    (π := (mk' _).comp (.prod (.snd R R) (.fst R R)))
    ((mk'_surjective _).comp Prod.swap_surjective) (fun y => ⟨-(q ^ 4 * (ϖ * y)), ?_⟩) fun x => ?_
  ·
    simp [mul_mem_right, ((RingHom.ker π)).pow_mem_of_mem mem, mem', mul_left_comm ϖ]
  ·
    simp [mul_mem_right, K.pow_mem_of_pow_mem mem', span_singleton_pow]
variable {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} {w : A.LimitFibre v} {m : ℝ}
  (cap : ∀ {γ} (Z : SampleSpace → γ), -m ≤ ⟪w, v.red (oppositeInfo A Z)⟫)
include cap
theorem sub_inner_red_info_le (eq : span {(q ^ 3 : R), ϖ} * (RingHom.ker π) = RingHom.ker ρ) (dvd : n' ∣ q) :
    letI e (i) (s : R) := m - (⟪w, IsDedekindDomain.HeightOneSpectrum.red v (info A (coordMod ω (q ^ i) ∘ (X + s • Y)))⟫) - (⟪w, IsDedekindDomain.HeightOneSpectrum.red v (info A (π ∘ Y))⟫)
    m - (⟪w, IsDedekindDomain.HeightOneSpectrum.red v (info A (pair (ρ ∘ X) (π ∘ Y)))⟫) ≤ e 7 (q ^ 3) + e 6 0 + e 6 ϖ := by
  let W := pair X Y
  let ψ (L : AddSubgroup (R × R)) := (⟪w, IsDedekindDomain.HeightOneSpectrum.red v (info A (mk' L ∘ W))⟫)
  let M (K s) := ψ ((AddMonoidHom.ker (shearedClass π K s)))
  have classes (K s) : (⟪w, IsDedekindDomain.HeightOneSpectrum.red v (info A (pair (Ideal.Quotient.mk K ∘ (X + s • Y)) (π ∘ Y)))⟫) = M K s := by
    change (⟪w, IsDedekindDomain.HeightOneSpectrum.red v (info A (kerLift (shearedClass π K s) ∘ mk' ((AddMonoidHom.ker (shearedClass π K s))) ∘ W))⟫) = _
    rw [info_comp_of_injective (kerLift_injective _)]
  have split {L i s} (h : Uniform (mk' L ∘ W)) (le : L ≤ (AddMonoidHom.ker (shearedClass π ((span {(q : R)} ^ i)) s))) :
      (⟪w, IsDedekindDomain.HeightOneSpectrum.red v (info A (coordMod ω (q ^ i) ∘ (X + s • Y)))⟫) + (⟪w, IsDedekindDomain.HeightOneSpectrum.red v (info A (π ∘ Y))⟫) ≤ M ((span {(q : R)} ^ i)) s := by
    let U := Ideal.Quotient.mk ((span {(q : R)} ^ i)) ∘ (X + s • Y)
    have flat : Uniform (pair U (π ∘ Y)) := h.comp <|
      .of_surjective_addMonoidHom (lift L _ le) (.of_comp (g := mk' L) shearedClass_surjective)
    grw [info_coordMod_pow, ← classes, v.red_info_pair flat, inner_add_inner_le]
  have deficit_le {K K' K'' s} (le : K ≤ K') (sum : K' ⊔ span {s} * (RingHom.ker π) = K'')
      (h : Uniform (mk' ((AddMonoidHom.ker (shearedClass π K s)) ⊓ (AddMonoidHom.ker (shearedClass π K' 0))) ∘ W)) : m - M K'' 0 ≤ m - M K s + (m - M K' 0) := by
    have supermodular := calc M K s + M K' 0
      _ ≤ ψ ((AddMonoidHom.ker (shearedClass π K s)) ⊔ (AddMonoidHom.ker (shearedClass π K' 0))) + m := v.inner_mk_add_inner_mk_le cap h
      _ = M K'' 0 + m := by rw [sup_ker_shearedClass le, sum]
    linarith
  set J := RingHom.ker ρ
  have mem : ↑q ∈ (RingHom.ker π) := by simpa [RingHom.mem_ker, ZMod.natCast_eq_zero_iff]
  let K := span {(q ^ 3 : R)} * (RingHom.ker π)
  have mem_K : (q ^ 4 : R) ∈ K := pow_succ (q : R) 3 ▸ mul_mem_mul (mem_span_singleton_self _) mem
  have le : (span {(q : R)} ^ 6) ≤ K := by simp [span_singleton_pow, span_le, K.pow_mem_of_pow_mem mem_K]
  have sum : K ⊔ span {ϖ} * (RingHom.ker π) = J := by rw [← eq, span_insert, Ideal.sup_mul]
  have far := box.uniform_mk_inf_far mem
  have near := box.uniform_mk_inf_near (ϖ := ϖ) mem mem_K
  have first : m - M K 0 ≤ m - M ((span {(q : R)} ^ 7)) (q ^ 3) + (m - M ((span {(q : R)} ^ 6)) 0) :=
    deficit_le (pow_le_pow_right (Nat.le_succ 6)) (sup_eq_right.2 le) far
  have second : m - M J 0 ≤ m - M ((span {(q : R)} ^ 6)) ϖ + (m - M K 0) := deficit_le le sum near
  have residues : (⟪w, IsDedekindDomain.HeightOneSpectrum.red v (info A (pair (ρ ∘ X) (π ∘ Y)))⟫) = M J 0 := by
    rw [← classes, zero_smul, add_zero,
      ← info_comp_of_injective (ρ.kerLift_injective.prodMap injective_id)]
    rfl
  linarith only [residues, first, second, split far inf_le_left, split far inf_le_right,
    split near inf_le_left]
end FiltrationCone.IsBoxPair
end
end
end

-- New.Lift.Residue.OneDigit
section
open NumberField Function Discrete CatZeroCone ModP Filter ParabolicBundle LatticeBox
open scoped NNReal RealInnerProductSpace Topology House
noncomputable section
namespace FiltrationCone
variable {F R κ δ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ]
  [Fintype δ] {A : FiltrationCone F}
  {ω : Module.Basis δ ℤ R} {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {a : κ → DigitProfile} {lo : ℝ≥0} {𝔮 : Ideal R} {r : ℕ} {ϖ : R}
theorem norm_info_sq_eq_profileInner (A : FiltrationCone F) {p : ℕ}
    {e : κ → ℕ} (h : ∀ k, IsPeriodSum p (e k) (a k)) {Γ : Type}
    {E : SampleSpace → Γ} (uniform : Uniform E) (card : Nat.card Γ = ∏ k, p ^ e k) :
    ‖info A E‖ ^ 2 = profileInner a a := by
  have ne (k) : (p : ℝ) ^ e k ≠ 0 := by positivity [(h k).prime.pos]
  rw [uniform.norm_info_sq, card, profileInner_eq_profileMass fun k => (h k).eq_one]
  simp [Real.log_prod fun k _ => ne k, profileMass, (h _).logMass_eq]
theorem hasFullNorm_and_reduce_eq_of_red_eq {p : ℕ} {e : κ → ℕ}
    (h : ∀ k, IsPeriodSum p (e k) (a k)) {V : SampleSpace → κ → 𝓞 F} (hV : DependsOnFinite V)
    {Γ : Type} {E : SampleSpace → Γ} (uniform : Uniform E) (card : Nat.card Γ = ∏ k, p ^ e k)
    (reads : (IsDedekindDomain.HeightOneSpectrum.red 𝔭) (A.digitPoint a V) = (IsDedekindDomain.HeightOneSpectrum.red 𝔭) (info A E)) :
    A.HasFullNorm a V ∧ A.reduce (A.digitPoint a V) = A.limitDigitFiltration a V := by
  have long : ‖A.digitPoint a V‖ ^ 2 = profileInner a a := by
    rw [← 𝔭.norm_red, reads, 𝔭.norm_red, norm_info_sq_eq_profileInner A h uniform card]
  exact hasFullNorm_and_reduce_eq (isCompactlySupported_of_isPeriodSum h) hV long.ge
structure IsOneDigitExtension (p r : ℕ) (lo : ℝ≥0) (a c : Unit → DigitProfile) :
    Prop extends IsPencilProfile a c where
  left : ∀ s, IsPeriodSum p (r + 1) (a s)
  right : ∀ s, IsPeriodSum p r (c s)
  lo_pos : 0 < lo
  gap : ∀ s i μ, a s i μ ≠ c s i μ → μ ∈ Set.Ioc (lo : ℝ) (p * lo)
  compact := isCompactlySupported_of_isPeriodSum left
variable {a c : Unit → DigitProfile} {p : ℕ}
namespace IsOneDigitExtension
variable (h : IsOneDigitExtension p r lo a c)
include h
theorem profileNorm_sq_eq : profileNorm (Sum.elim a c) ^ 2 = profileMass a + profileMass c := by
  simp [profileNorm_sq, ← profileInner_eq_profileMass (h.left · |>.eq_one),
    ← profileInner_eq_profileMass (h.right · |>.eq_one)]
theorem hasSmallGaps : (linearPolynomialCoords Unit).HasSmallGaps (lo • Sum.elim a c) :=
  .linear fun x d μ pos => by
    suffices (lo : ℝ) * a x d μ ≤ lo * c x d μ + μ by simpa
    obtain eq | ne := eq_or_ne (a x d μ) (c x d μ)
    · simp [eq, pos.le]
    · rw [(h.left x).eq_one (h.ne_zero ne), NNReal.coe_one, mul_one]
      exact le_add_of_nonneg_of_le (by positivity) (h.gap x d μ ne).1.le
theorem orbitDegreeBound_le_gapWeight_add {t θ : ℝ≥0} (pos : 0 < t) (eq : p * lo = (1 + θ) * t) :
    (linearPolynomialCoords Unit).orbitDegreeBound (Sum.elim a c) ≤
      h.gapWeight t + t * ((r + 1) * θ ^ 2) := by
  set u : ℝ≥0 := p * lo
  let w (_ : Unit) := DigitProfile.window (r + 1) t u
  have le : a ≤ 1 := fun k => (h.left k).le_one
  have t_le : (t : ℝ) ≤ u := eq ▸ le_mul_of_one_le_left t.2 (by simp)
  have strip := calc h.gapIntegral w
    _ ≤ profileInner a w := sub_le_self _ (profileInner_nonneg c w)
    _ ≤ profileMass w := by
        grw [profileInner_comm, profileInner_mono (a := w)
          ⟨pos, fun _ => DigitProfile.isSupportedIn_window ..⟩ le_rfl le,
          profileInner_one_right]
    _ = (r + 1) * Real.log (1 + θ) := by
        simp only [profileMass, w, DigitProfile.logMass_window (NNReal.coe_pos.2 pos) t_le]
        simp [eq, pos.ne']
    _ ≤ (r + 1) * θ := by grw [Real.log_le_sub_one_of_pos (by positivity), add_sub_cancel_left]
  have above (x i μ) (ne : a x i μ ≠ c x i μ) : μ ≤ u := (h.gap x i μ ne).2
  have cut : h.gapWeight u ≤ h.gapWeight t + h.gapIntegral ((θ * t) • w) := by
    rw [← map_add]
    refine h.gapIntegral_mono fun x i μ ne => ?_
    obtain ⟨_, -, _, box⟩ := (h.left x).exists_isSupportedIn
    have digit : i < r + 1 := (box.mem_box (h.ne_zero ne)).1
    obtain low | high := le_or_gt μ t
    · simp [MeasureTheory.Profile.ramp, Real.toNNReal_le_iff_le_coe.2 low]
    · have inside : w x i μ = 1 := by
        simp [w, DigitProfile.window_apply, digit, above x i μ ne, high]
      simp [MeasureTheory.Profile.ramp, inside, eq, one_add_mul,
        (Real.lt_toNNReal_iff_coe_lt.2 high).le]
  calc _ ≤ h.gapWeight u := h.orbitDegreeBound_le_gapWeight above
    _ ≤ h.gapWeight t + θ * t * ((r + 1) * θ) := by
        grw [cut, map_smul, NNReal.smul_def, smul_eq_mul, strip, NNReal.coe_mul]
    _ = _ := by ring
end IsOneDigitExtension
variable {q i j B : ℕ} {η χ Λ : ℝ≥0}
variable (δ) in
structure HasScales (p r : ℕ) (lo : ℝ≥0) (q i B : ℕ) (η χ : ℝ≥0) : Prop where
  sizes : 10 + p + r + Fintype.card δ ≤ B
  eq_pow : q = p ^ B
  pos : 0 < i
  large : (2 * i ^ 8 : ℝ) ≤ q
  small : (η : ℝ) ≤ 1 / i ^ 8
  cheap : (χ * lo : ℝ) ≤ 1 / i ^ 18
namespace HasScales
section
variable (S : HasScales δ p r lo q i B η χ)
include S
theorem cast_le {n : ℕ} (le : n ≤ 10 + p + r + Fintype.card δ := by omega) : (n : ℝ) ≤ B :=
  mod_cast le.trans S.sizes
def magnitudes : Magnitudes ![10, 1] :=
  ⟨![B, i], by simpa [S.pos.nat_succ_le] using S.cast_le (n := 10)⟩
instance : S.magnitudes.IsMonomial B 1 (Pi.single 0 1) := S.magnitudes.isMonomial_var 0
instance : S.magnitudes.IsMonomial i 1 (Pi.single 1 1) := S.magnitudes.isMonomial_var 1
instance : (Magnitudes.IsBoundedBy (magnitudes S) p |1| (Pi.single 0 1)) := S.magnitudes.boundedBy_of_nonneg_of_le S.cast_le
instance : (Magnitudes.IsBoundedBy (magnitudes S) r |1| (Pi.single 0 1)) := S.magnitudes.boundedBy_of_nonneg_of_le S.cast_le
instance : (Magnitudes.IsBoundedBy (magnitudes S) (Fintype.card δ) |1| (Pi.single 0 1)) := S.magnitudes.boundedBy_of_nonneg_of_le S.cast_le
theorem log_le : Real.log q ≤ B * p := by
  grw [S.eq_pow, Nat.cast_pow, Real.log_pow, Real.log_le_self (by simp)]
theorem lt : r < B := by lia [S.sizes]
theorem pow_dvd (le : j ≤ r + 1) : p ^ j ∣ q := S.eq_pow ▸ pow_dvd_pow p (le.trans S.lt)
theorem profileNorm_le (h : IsOneDigitExtension p r lo a c) : profileNorm (Sum.elim a c) ≤ B ^ 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have mass : profileNorm (Sum.elim a c) ^ 2 = (2 * r + 1) * Real.log p := by
    simp [h.profileNorm_sq_eq, profileMass, (h.left _).logMass_eq, (h.right _).logMass_eq]
    ring
  grw [mass, Real.log_le_self (by simp)]
  exact S.magnitudes.le_monomial
theorem p_dvd : p ∣ q := S.eq_pow ▸ dvd_pow_self _ S.lt.ne_zero
theorem p_le [NeZero q] : p ≤ q := Nat.le_of_dvd (NeZero.pos q) S.p_dvd
variable [NeZero q] {V : SampleSpace → R} (fills : FillsBox ω (q ^ (j + 1)) (2 * q ^ j) V)
include fills
theorem dist_info_le : dist (info A V) (info A (coordMod ω (q ^ (j + 1)) ∘ V)) ≤ B ^ 2 / i ^ 2 := by
  have margin : (i ^ 2 : ℝ) ^ 4 * (2 * q ^ j : ℕ) ≤ (q ^ (j + 1) : ℕ) := calc
    _ = (2 * i ^ 8 : ℝ) * q ^ j := by push_cast; ring
    _ ≤ q * q ^ j := by grw [S.large]
    _ = _ := by simp [pow_succ']
  have root : 2 * √(Fintype.card δ) ≤ B ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by simp)]
    exact S.magnitudes.le_monomial
  calc _ ≤ 2 * √(Fintype.card δ) / i ^ 2 :=
        fills.dist_info_le (one_le_pow₀ (mod_cast S.pos)) margin
    _ ≤ _ := by grw [root]
theorem norm_info_le (hj : j + 1 ≤ 7) : ‖info A (coordMod ω (q ^ (j + 1)) ∘ V)‖ ≤ B ^ 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ = Fintype.card δ * ((j + 1 : ℕ) * Real.log q) := by
        simp [fills.uniform.norm_info_sq, Nat.card_fun]
    _ ≤ Fintype.card δ * (7 * (B * p)) := by grw [hj, S.log_le, Nat.cast_ofNat]
    _ ≤ _ := S.magnitudes.le_monomial
end
variable [Algebra R (𝓞 F)] [NeZero q] (S : HasScales δ 𝔭.p r lo q i B η χ)
  (h : IsOneDigitExtension 𝔭.p r lo a c) {X Y : SampleSpace → R} (box : IsBoxPair ω q X Y)
  {ρ : R →+* ZMod (𝔭.p ^ (r + 1))} {π : R →+* ZMod (𝔭.p ^ r)}
include S h
theorem isLightCondition_info {s V} (top : line s ∘ (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)) = (algebraMap R (Unit → 𝓞 F)) ∘ V)
    (listed : s ∈ (OnePoint.infty :: List.map OnePoint.some ((q ^ 3 : 𝓞 F) :: algebraMap R (𝓞 F) ϖ :: List.map Nat.cast (List.range 𝔭.p)))) (hj : j + 1 ≤ 7)
    (fills : FillsBox ω (q ^ (j + 1)) (2 * q ^ j) V) {t : ℝ≥0} (t_le : t ≤ 𝔭.p * lo) {b}
    (le : b ≤ t * profileMass c + h.gapWeight t) :
    (IsLightCondition (linearPolynomialCoords Unit) (Sum.elim a c) (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)) η Λ χ (lo * B ^ 3) (lo * (B ^ 6 / i ^ 2)) (OnePoint.infty :: List.map OnePoint.some ((q ^ 3 : 𝓞 F) :: algebraMap R (𝓞 F) ϖ :: List.map Nat.cast (List.range 𝔭.p)))) s (t • (info A) (coordMod ω (q ^ (j + 1)) ∘ V)) b := by
  set U := coordMod ω (q ^ (j + 1)) ∘ V
  have le_one : a ≤ (1 : ℝ≥0) • 1 := fun x => by simp [(h.left x).le_one]
  have absorbs : A.AbsorbsTranslation a ((algebraMap R (Unit → 𝓞 F)) ∘ V) (A.reduce ((info A) V)) := by
    simpa using A.absorbsTranslation_info fills.dependsOnFinite (.comp_left .rfl (algebraMap R (Unit → 𝓞 F))) le_one
  let b' := t * profileMass c + h.gapWeight t - t * (η * profileNorm a)
  have exact : IsLocalDegreeCondition _ (Sum.elim a c) (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)) s b' (t • (info A) V) η :=
    h.isCondition_smul_of_eq_one h.compact (fun x => (h.left x).eq_one) (top ▸ absorbs)
      (by simp [b'])
  have short : profileNorm a ≤ profileNorm (Sum.elim a c) :=
    Real.sqrt_le_sqrt (by simpa [profileInner] using profileInner_nonneg c c)
  have errors := calc t * (profileNorm (Sum.elim a c) * dist ((info A) V) ((info A) U) + η * profileNorm a)
    _ ≤ lo * (𝔭.p * (B ^ 4 / i ^ 2 + B ^ 2 / i ^ 8)) := by
        grw [t_le, S.dist_info_le fills, S.small, short, S.profileNorm_le h]
        exact le_of_eq (by push_cast; ring)
    _ ≤ lo * (B ^ 6 / i ^ 2) := mul_le_mul_of_nonneg_left S.magnitudes.le_monomial lo.2
  have moved : b - lo * (B ^ 6 / i ^ 2) + profileNorm (Sum.elim a c) * (t * dist ((info A) V) ((info A) U)) ≤ b' := by
    linear_combination le + errors
  have light : t * ‖(info A) U‖ ≤ lo * B ^ 3 := by
    grw [S.norm_info_le fills hj, t_le, NNReal.coe_mul, NNReal.coe_natCast, S.cast_le (n := 𝔭.p)]
    exact le_of_eq (by ring)
  refine ⟨⟨exact.of_dist_le ?_, inferInstance⟩, listed, (CatZeroCone.norm_smul ..).trans_le light⟩
  rw [dist_smul_smul, dist_comm, lipschitzHeight_smul, lipschitzHeight_info]
  simpa using moved
theorem exists_meetsConditions (loss : ∀ u : 𝓞 F, A.HasFullNorm (Sum.elim a c) (taylorCoordsAt u ∘ (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y))) η)
    (near : ‖algebraMap R (𝓞 F) ϖ‖₊ ≤ q ^ 3) :
    letI y (u : 𝓞 F) := cheapestLift Λ χ (A.limitDigitFiltration (Sum.elim a c) (taylorCoordsAt u ∘ (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y))))
    ∃ ξ : LimitBundleFiltration A, ξ.MeetsConditions (IsLightCondition (linearPolynomialCoords Unit) (Sum.elim a c) (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)) η Λ χ (lo * B ^ 3) (lo * (B ^ 6 / i ^ 2)) (OnePoint.infty :: List.map OnePoint.some ((q ^ 3 : 𝓞 F) :: algebraMap R (𝓞 F) ϖ :: List.map Nat.cast (List.range 𝔭.p)))) ((SpectralMeasure.PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords Unit)) + lo * (B ^ 19 / i ^ 2 : ℝ)) ∧
      (∀ o, ∃ u, dist ξ (.const o) ≤ dist (y u) o) ∧
      ∀ o b, (∀ u, b ≤ ⟪y u, o⟫) → b ≤ ⟪ξ, .const o⟫ := by
  have few : ((OnePoint.infty :: List.map OnePoint.some ((q ^ 3 : 𝓞 F) :: algebraMap R (𝓞 F) ϖ :: List.map Nat.cast (List.range 𝔭.p)))).length ≤ B := by simpa using by lia [S.sizes]
  have small : ∀ s ∈ (OnePoint.infty :: List.map OnePoint.some ((q ^ 3 : 𝓞 F) :: algebraMap R (𝓞 F) ϖ :: List.map Nat.cast (List.range 𝔭.p))), ‖s.elim 0 id‖₊ ≤ (q ^ 3 : ℕ) := by
    have cube_le : ‖(q : 𝓞 F) ^ 3‖₊ ≤ q ^ 3 := by grw [nnNorm_pow_le, nnnorm_natCast]
    have p_le : 𝔭.p ≤ q ^ 3 := S.p_le.trans (Nat.le_self_pow (by simp) q)
    simpa [near, cube_le] using mod_cast fun v lt => lt.le.trans p_le
  obtain ⟨lo_pos, i_pos⟩ := And.intro h.lo_pos S.pos
  have : NeZero i := .of_pos i_pos
  have many : i ^ 6 < q ^ 3 := by
    rify [← Nat.add_one_le_iff]
    grw [← S.large]
    exact S.magnitudes.le_monomial
  have log_le : Real.log (4 * q ^ 3) ≤ 4 + 3 * (B * 𝔭.p) := by
    grw [← S.log_le]
    simp [Real.log_mul, NeZero.ne, Real.log_le_self]
  let e : ℝ := profileNorm (Sum.elim a c) ^ 2 / 2 / i ^ 2 + i ^ 6 * η * profileNorm (Sum.elim a c) + B ^ 7 / i ^ 2 +
    B ^ 8 / i ^ 2 + χ * lo * (4 * (i ^ 6 + B + 1) ^ 2 * Real.log (4 * q ^ 3) *
      (i ^ 2 * profileNorm (Sum.elim a c) + B ^ 4) ^ 2)
  have errors : e ≤ (B ^ 19 / i ^ 2 : ℝ) := by
    unfold e
    grw [log_le, S.small, S.cheap, S.profileNorm_le h]
    exact S.magnitudes.le_monomial
  refine A.exists_meetsConditions (t := ((i : ℝ≥0)⁻¹) ^ 4) (.linear h.interlaced) loss h.hasSmallGaps
    (by positivity) many few small ?_
  calc _ = (SpectralMeasure.PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords Unit)) + lo * e := by
        push_cast [e]
        field
    _ ≤ (SpectralMeasure.PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords Unit)) + lo * (B ^ 19 / i ^ 2 : ℝ) := by grw [errors]
include box
theorem profileMass_le_inner_fibre [𝔭.asIdeal.LiesOver 𝔮] {ξ : LimitBundleFiltration A}
    (meets : ξ.MeetsConditions (IsLightCondition (linearPolynomialCoords Unit) (Sum.elim a c) (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)) η Λ χ (lo * B ^ 3) (lo * (B ^ 6 / i ^ 2)) (OnePoint.infty :: List.map OnePoint.some ((q ^ 3 : 𝓞 F) :: algebraMap R (𝓞 F) ϖ :: List.map Nat.cast (List.range 𝔭.p)))) ((SpectralMeasure.PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords Unit)) + lo * (B ^ 19 / i ^ 2 : ℝ)))
    (cap : ∀ x {β} (Z : SampleSpace → β), -(profileMass a + profileMass c) ≤
      ⟪(𝔭.redBundleFiltration ξ).fibre x, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) (oppositeInfo A Z)⟫)
    {s} (mem : s ∈ 𝔮) (listed : ↑(algebraMap R (𝓞 F) s) ∈ (OnePoint.infty :: List.map OnePoint.some ((q ^ 3 : 𝓞 F) :: algebraMap R (𝓞 F) ϖ :: List.map Nat.cast (List.range 𝔭.p)))) (hj : j + 1 ≤ 7)
    (fills : FillsBox ω (q ^ (j + 1)) (2 * q ^ j) (X + s • Y)) :
    letI Z := coordMod ω (q ^ (j + 1)) ∘ (X + s • Y)
    profileMass a ≤ ⟪(𝔭.redBundleFiltration ξ).fibre (.some 0), (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) Z)⟫ + B ^ 20 / i := by
  set ξ' := 𝔭.redBundleFiltration ξ
  let U (j) (s : R) := coordMod ω (q ^ (j + 1)) ∘ (X + s • Y)
  have finite {j s} listed hj fills :
      (IsLightCondition (linearPolynomialCoords Unit) (Sum.elim a c) (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)) η Λ χ (lo * B ^ 3) (lo * (B ^ 6 / i ^ 2)) (OnePoint.infty :: List.map OnePoint.some ((q ^ 3 : 𝓞 F) :: algebraMap R (𝓞 F) ϖ :: List.map Nat.cast (List.range 𝔭.p)))) (algebraMap R (𝓞 F) s) (lo • (info A) (U j s)) (lo * profileMass a) :=
    S.isLightCondition_info h (by simp [funext_iff, Algebra.smul_def]) listed hj fills
      (le_mul_of_one_le_left' (mod_cast 𝔭.prime_p.one_le))
      (h.mul_profileMass_le_add_gapWeight (h.gap · · · · |>.1.le))
  have linear (v : Fin 𝔭.p) : (IsLightCondition (linearPolynomialCoords Unit) (Sum.elim a c) (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)) η Λ χ (lo * B ^ 3) (lo * (B ^ 6 / i ^ 2)) (OnePoint.infty :: List.map OnePoint.some ((q ^ 3 : 𝓞 F) :: algebraMap R (𝓞 F) ϖ :: List.map Nat.cast (List.range 𝔭.p)))) (v : 𝓞 F) (lo • (info A) (U 5 v)) (lo * profileMass a) := by
    have fills : FillsBox ω (q ^ 6) (2 * q ^ 5) (X + (v : R) • Y) :=
      box.fillsBox_add_smul (box.coordLE_natCast_smul (v.2.le.trans S.p_le))
    simpa only [map_natCast] using finite (by grind [map_natCast]) (Nat.le_succ 6) fills
  obtain ⟨lo_pos, i_pos, p_pos⟩ := And.intro h.lo_pos (And.intro S.pos 𝔭.prime_p.pos)
  obtain ⟨t, t_pos, eq⟩ : ∃ t > 0, lo = (1 + ((i : ℝ≥0)⁻¹)) * t := ⟨lo / (1 + ((i : ℝ≥0)⁻¹)), by positivity, by field⟩
  have lt : t < lo := eq ▸ lt_mul_left t_pos (lt_add_of_pos_right _ (by positivity))
  let K := coordMod ω (q ^ 4) ∘ Y
  let g := h.gapWeight (𝔭.p * t)
  have hub : (IsLightCondition (linearPolynomialCoords Unit) (Sum.elim a c) (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)) η Λ χ (lo * B ^ 3) (lo * (B ^ 6 / i ^ 2)) (OnePoint.infty :: List.map OnePoint.some ((q ^ 3 : 𝓞 F) :: algebraMap R (𝓞 F) ϖ :: List.map Nat.cast (List.range 𝔭.p)))) .infty ((𝔭.p * t) • (info A) K) (𝔭.p * t * profileMass c + g) :=
    have fills : FillsBox ω (q ^ 4) (2 * q ^ 3) Y := box.right.mono zero_le
    S.isLightCondition_info h
      (by simp [funext_iff]) (by simp) (by norm_num) fills (by gcongr) le_rfl
  have degree : (SpectralMeasure.PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords Unit)) ≤ g + 𝔭.p * t * ((r + 1) * ((i : ℝ≥0)⁻¹) ^ 2) :=
    h.orbitDegreeBound_le_gapWeight_add (by positivity) (by rw [eq, mul_left_comm])
  have flat (v : R) : Uniform (pair (U 5 v) K) :=
    have given := box.uniformMod_add_smul v
    (given.independent.comp id _).uniform_pair given.uniform box.right.uniform
  have sum_le (v : Fin 𝔭.p) (x) : ⟪ξ'.fibre x, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (U 5 v))⟫ + ⟪ξ'.fibre x, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) K)⟫ ≤
      profileMass a + profileMass c := 𝔭.inner_red_info_add_le (cap x _) (flat v)
  have loss := calc ((SpectralMeasure.PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords Unit)) + lo * (B ^ 19 / i ^ 2 : ℝ) - g) / (lo - t)
    _ ≤ 𝔭.p * (r + 1) / i + (i + 1) * (B ^ 19 / i ^ 2 : ℝ) := by
        grw [degree, eq]
        · exact le_of_eq (by push_cast; field)
        · simpa using lt.le
    _ ≤ B ^ 20 / i := S.magnitudes.le_monomial
  have residue : 𝔭.toResidue (algebraMap R (𝓞 F) s) = 0 := by
    rwa [← RingHom.mem_ker, 𝔭.ker_toResidue, ← Ideal.mem_of_liesOver _ 𝔮]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 lo_pos)
  calc lo * profileMass a
    _ ≤ localParabolicDegree (.some 0) ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) (lo • (info A) (U j s))) ξ' +
        lo * ((SpectralMeasure.PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords Unit)) + lo * (B ^ 19 / i ^ 2 : ℝ) - g) / (lo - t) :=
        residue ▸ meets.le_localParabolicDegree lt hub linear sum_le (finite listed hj fills)
    _ ≤ lo * (⟪ξ'.fibre (.some 0), (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (U j s))⟫ + B ^ 20 / i) := by
        grw [localParabolicDegree_le_inner_fibre, 𝔭.red_smul, CatZeroCone.inner_smul_right,
          mul_div_assoc, loss, mul_add]
theorem exists_dist_sq_le [𝔭.asIdeal.LiesOver 𝔮] (ker : 𝔮 * RingHom.ker π = RingHom.ker ρ)
    (span_eq : Ideal.span {(q ^ 3 : R), ϖ} = 𝔮)
    (short : CoordLE ω (ϖ • Y) (q ^ 5)) (near : ‖algebraMap R (𝓞 F) ϖ‖₊ ≤ q ^ 3)
    (loss : ∀ u : 𝓞 F, A.HasFullNorm (Sum.elim a c) (taylorCoordsAt u ∘ (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y))) η)
    (ih : ∀ {V}, DependsOnFinite V → Uniform (π ∘ V) →
      (IsDedekindDomain.HeightOneSpectrum.red 𝔭) (A.digitPoint c ((algebraMap R (Unit → 𝓞 F)) ∘ V)) = (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (π ∘ V))) :
    letI y (u : 𝓞 F) := cheapestLift Λ χ (A.limitDigitFiltration (Sum.elim a c) (taylorCoordsAt u ∘ (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y))))
    letI Z := pair (ρ ∘ X) (π ∘ Y)
    letI e : ℝ := 3 * (χ * lipschitzHeight Λ (A.digitPoint c ((algebraMap R (Unit → 𝓞 F)) ∘ Y)) + B ^ 20 / i)
    ∃ w, (∃ u, dist w ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) Z)) ^ 2 ≤ ‖y u‖ ^ 2 - profileNorm (Sum.elim a c) ^ 2 + 2 * e) ∧
      (∀ {β} {E : SampleSpace → β}, Uniform (pair E Z) → ⟪w, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) E)⟫ ≤ e) ∧
      ∀ o, ∃ u, dist w ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) o) ≤ dist (y u) o := by
  obtain ⟨ξ, meets, mean, inner_mean⟩ := S.exists_meetsConditions (Λ := Λ) h loss near
  set ξ' := 𝔭.redBundleFiltration ξ
  let τ (u : 𝓞 F) := A.limitDigitFiltration (Sum.elim a c) (taylorCoordsAt u ∘ (concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)))
  let N (o : A) := χ * lipschitzHeight Λ o
  have sees {o b} [IsCentered o] (le : ∀ u, b ≤ ⟪τ u, A.reduce o⟫) (x) :
      b ≤ ⟪ξ'.fibre x, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) o⟫ + N o := by
    have seen : b - N o ≤ ⟪ξ, .const o⟫ := inner_mean o _ fun u => by
      grw [← isGradientOn_cheapestLift.le_inner o IsCentered.mem, le u]
    grw [← ξ'.inner_const_le_inner_fibre, ← 𝔭.inner_const_le_redBundleFiltration, ← seen,
      sub_add_cancel]
  have cap (x) {β} (Z : SampleSpace → β) :
      -(profileMass a + profileMass c) ≤ ⟪ξ'.fibre x, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) (oppositeInfo A Z)⟫ := by
    simpa [N, lipschitzHeight_oppositeInfo, profileMass] using sees (fun u =>
      A.neg_profileMass_le_inner_oppositeInfo Z h.isCompactlySupported (loss u).dependsOnFinite) x
  set w := ξ'.fibre (.some 0)
  have nearer (o) : ∃ u, dist w ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) o) ≤ dist (cheapestLift Λ χ (τ u)) o :=
    (mean o).imp fun _ => (𝔭.dist_fibre_redBundleFiltration_le ..).trans
  set y := A.digitPoint c ((algebraMap R (Unit → 𝓞 F)) ∘ Y)
  set z := (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (pair (ρ ∘ X) (π ∘ Y)))
  have residues : Uniform (pair (ρ ∘ X) (π ∘ Y)) :=
    box.uniform_pair (S.pow_dvd le_rfl) (S.pow_dvd r.le_succ)
  have norm_z : ‖z‖ ^ 2 = profileNorm (Sum.elim a c) ^ 2 := by
    rw [𝔭.norm_red, profileNorm_sq]
    exact A.norm_info_sq_eq_profileInner (e := Sum.elim (fun _ => r + 1) fun _ => r)
      (Sum.rec h.left h.right) residues (by simp)
  suffices paired : profileMass a + profileMass c ≤ ⟪w, z⟫ + 3 * (N y + B ^ 20 / i) by
    obtain ⟨u, shorter⟩ : ∃ u, ‖w‖ ≤ ‖cheapestLift Λ χ (τ u)‖ := by
      simpa [norm_def] using! nearer 0
    refine ⟨w, ⟨u, ?_⟩, fun {_ E} rest => ?_, nearer⟩
    · rw [dist_sq_eq, norm_z, h.profileNorm_sq_eq]
      linarith only [paired, pow_le_pow_left₀ (CatZeroCone.norm_nonneg w) shorter 2]
    ·
      have holds : ⟪w, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) E)⟫ + ⟪w, z⟫ ≤ profileMass a + profileMass c :=
        𝔭.inner_red_info_add_le (cap _ _) rest
      linarith only [paired, holds]
  have reduces : (IsDedekindDomain.HeightOneSpectrum.red 𝔭) y = (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (π ∘ Y)) := ih box.independent.right residues.snd
  have product : profileInner c c = profileMass c :=
    profileInner_eq_profileMass fun k => (h.right k).eq_one
  obtain ⟨full, lifts⟩ : A.HasFullNorm c ((algebraMap R (Unit → 𝓞 F)) ∘ Y) ∧ A.reduce y = A.limitDigitFiltration c ((algebraMap R (Unit → 𝓞 F)) ∘ Y) :=
    hasFullNorm_and_reduce_eq_of_red_eq h.right (box.independent.right.comp _) residues.snd
      (by simp) reduces
  have seen (u) : profileMass c ≤ ⟪τ u, A.reduce y⟫ :=
    product.ge.trans <| lifts ▸ full.profileInner_le_inner_of_eq_comp
      (loss u).dependsOnFinite .inr rfl (funext fun _ => by simp)
  let φ (j) (s : R) := ⟪w, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (coordMod ω (q ^ j) ∘ (X + s • Y)))⟫
  have count {j s} := S.profileMass_le_inner_fibre (𝔮 := 𝔮) (j := j) (s := s) h box meets cap
  have mem : {(q ^ 3 : R), ϖ} ⊆ (𝔮 : Set R) := span_eq ▸ Ideal.subset_span
  have far : profileMass a ≤ φ 7 (q ^ 3) + B ^ 20 / i :=
    count (mem (by simp)) (by simp) le_rfl box.fillsBox_add_pow_smul
  have zero : profileMass a ≤ φ 6 0 + B ^ 20 / i :=
    count 𝔮.zero_mem (by simp [𝔭.prime_p.pos]) (by simp)
      (box.fillsBox_add_smul fun _ _ => by simp)
  replace near : profileMass a ≤ φ 6 ϖ + B ^ 20 / i :=
    count (mem (by simp)) (by simp) (by simp) (box.fillsBox_add_smul short)
  have bottom : profileMass c ≤ ⟪w, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (π ∘ Y))⟫ + N y := reduces ▸ sees seen _
  have generate : Ideal.span {(q ^ 3 : R), ϖ} * RingHom.ker π = RingHom.ker ρ := by
    rw [span_eq, ker]
  have erased : φ 7 (q ^ 3) + φ 6 0 + φ 6 ϖ + 3 * ⟪w, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (π ∘ Y))⟫ ≤
      ⟪w, z⟫ + 2 * (profileMass a + profileMass c) := by
    linarith only [box.sub_inner_red_info_le (w := w) (cap _) generate (S.pow_dvd r.le_succ)]
  linarith only [erased, far, zero, near, bottom]
end HasScales
end FiltrationCone
end
end

-- New.Lift.Residue.Main
section
open NumberField Function Discrete CatZeroCone ModP Filter ParabolicBundle LatticeBox
open scoped NNReal RealInnerProductSpace Topology House
noncomputable section
open Ideal in
theorem IsDedekindDomain.exists_forall_span_pow_pair_eq {R : Type*} [CommRing R]
    [IsDedekindDomain R] {𝔮 : Ideal R} {x : R} (ne : x ≠ 0) (mem : x ∈ 𝔮) :
    ∃ ϖ, ∀ k ≠ 0, span {x ^ k, ϖ} = 𝔮 := by
  obtain ⟨ϖ, eq⟩ : ∃ ϖ, span {x} * 𝔮 ⊔ span {ϖ} = 𝔮 := exists_sup_span_eq mul_le_right (by aesop)
  refine ⟨ϖ, fun (k : ℕ) ne => ?_⟩
  have nilpotent : span {x} ≤ (span {x} ^ k).jacobson := by
    grw [← radical_le_jacobson, radical_pow _ ne, ← le_radical]
  have nakayama : span {ϖ} ⊔ 𝔮 = span {ϖ} ⊔ span {x} ^ k * 𝔮 :=
    Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson (IsNoetherian.noetherian 𝔮)
      nilpotent (eq.ge.trans_eq (sup_comm ..))
  rw [span_insert, ← span_singleton_pow]
  apply le_antisymm
  · exact sup_le ((pow_le_self ne).trans (by simpa)) (le_sup_right.trans eq.le)
  · calc 𝔮 ≤ span {ϖ} ⊔ span {x} ^ k * 𝔮 := le_sup_right.trans_eq nakayama
      _ ≤ span {x} ^ k ⊔ span {ϖ} := by grw [mul_le_left, sup_comm]
theorem ZMod.ker_intCastRingHom_pow (p j : ℕ) :
    RingHom.ker (Int.castRingHom (ZMod (p ^ j))) = .span {(p : ℤ)} ^ j := by
  rw [ZMod.ker_intCastRingHom, Ideal.span_singleton_pow, Nat.cast_pow]
namespace FiltrationCone
variable {β F R δ : Type} [Field F] [NumberField F] [CommRing R] [Algebra R (𝓞 F)]
  [Fintype δ] {A : FiltrationCone F}
  {ω : Module.Basis δ ℤ R} {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {a c : Unit → DigitProfile} {𝔮 : Ideal R}
  {r : ℕ} {ε : ℝ} {lo η : ℝ≥0} {V X Y : SampleSpace → R}
variable (δ) in
theorem eventually_hasScales {p : ℕ} (one_lt : 1 < p) (r : ℕ) (lo : ℝ≥0) :
    ∀ᶠ k : ℕ in atTop, HasScales δ p r lo (p ^ k) (k ^ 21) k ((k : ℝ≥0)⁻¹ ^ (21 * 8)) 0 := by
  have large : ∀ᶠ k : ℕ in atTop, ‖2 * (k : ℝ) ^ (21 * 8)‖ ≤ ‖(p : ℝ) ^ k‖ :=
    ((isLittleO_pow_const_const_pow_of_one_lt _ (mod_cast one_lt)).const_mul_left 2).eventuallyLE
  filter_upwards [eventually_gt_atTop 0, large, eventually_ge_atTop _] with k pos large sizes
  exact
    { sizes
      eq_pow := rfl
      pos := by positivity
      large := by simpa [← pow_mul] using large
      small := by simp [← pow_mul]
      cheap := by simp }
namespace IsOneDigitExtension
variable {ρ : R →+* ZMod (𝔭.p ^ (r + 1))} {π : R →+* ZMod (𝔭.p ^ r)}
variable (h : IsOneDigitExtension 𝔭.p r lo a c)
include h
omit [Fintype δ] in
theorem dist_digitPoint_sq_le {B : SampleSpace → β} (fresh : Independent B V)
    (known : (pair X Y).FactorsThrough B)
    {s : 𝓞 F} (loss : A.HasFullNorm (Sum.elim a c) ((taylorCoordsAt s ∘ concat ((algebraMap R (Unit → 𝓞 F)) ∘ (V + X)) ((algebraMap R (Unit → 𝓞 F)) ∘ Y))) η) :
    dist (A.digitPoint (Sum.elim a c) ((taylorCoordsAt s ∘ concat ((algebraMap R (Unit → 𝓞 F)) ∘ (V + X)) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)))) ((ConeAdd.coneAdd (digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V)) ((info A) B))) ^ 2 ≤
      ‖(info A) B‖ ^ 2 - profileInner c c + 2 * (η * profileNorm (Sum.elim a c)) := by
  classical
  set W := concat ((algebraMap R (Unit → 𝓞 F)) ∘ (V + X)) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)
  replace fresh : Independent B ((algebraMap R (Unit → 𝓞 F)) ∘ V) := fresh.comp id (algebraMap R (Unit → 𝓞 F))
  set f := (info A) B
  let τ := A.limitDigitFiltration (Sum.elim a c) (taylorCoordsAt s ∘ W)
  let σ := (ConeAdd.coneAdd (A.limitDigitFiltration a ((algebraMap R (Unit → 𝓞 F)) ∘ V)) (A.reduce f))
  have lift : A.nearestLift σ = (ConeAdd.coneAdd (digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V)) f) := by
    simpa using A.nearestLift_coneAdd_info (ϱ := 1) fresh
  have near : dist (A.digitPoint (Sum.elim a c) (taylorCoordsAt s ∘ W)) ((ConeAdd.coneAdd (digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V)) f)) ≤ dist τ σ := by
    rw [← lift, FiltrationCone.digitPoint]
    exact dist_nearestLift_le ..
  let T : (Unit → 𝓞 F) →ₗ[𝓞 F] Unit ⊕ Unit → 𝓞 F := .pi (Sum.elim .proj 0)
  let N := taylorCoordsAt s ∘ concat ((algebraMap R (Unit → 𝓞 F)) ∘ X) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)
  have split : taylorCoordsAt s ∘ W = T ∘ (algebraMap R (Unit → 𝓞 F)) ∘ V + N := by simp [W, T, N, funext_iff, add_assoc]
  have by_digits : A.AbsorbsTranslation (Sum.elim a c) (T ∘ (algebraMap R (Unit → 𝓞 F)) ∘ V) (A.limitDigitFiltration a ((algebraMap R (Unit → 𝓞 F)) ∘ V)) :=
    (A.absorbsTranslation_limitDigitFiltration fresh.right).comp T (by simp +contextual [T])
  have by_info : A.AbsorbsTranslation (Sum.elim a c) N (A.reduce f) := by
    have on_B : N.FactorsThrough B :=
      (known.comp_left fun x => Sum.elim ((algebraMap R (Unit → 𝓞 F)) x.1) ((algebraMap R (Unit → 𝓞 F)) x.2)).comp_left _
    simpa using A.absorbsTranslation_info (ϱ := 1) fresh.left on_B
      (by rintro (k | k) <;> simp [(h.left k).le_one, (h.right k).le_one])
  have absorbs : A.AbsorbsTranslation (Sum.elim a c) (taylorCoordsAt s ∘ W) σ :=
    split ▸ by_digits.coneAdd by_info
  have compact := h.isCompactlySupported
  have law : profileInner a a + profileInner c c ≤ ⟪τ, σ⟫ + η * profileNorm (Sum.elim a c) := by
    simpa using absorbs.profileInner_le_inner compact loss
  have orthogonal : ⟪A.reduce f, A.limitDigitFiltration a ((algebraMap R (Unit → 𝓞 F)) ∘ V)⟫ = 0 := by
    simpa using A.inner_limitDigitFiltration_info (ϱ := 1) fresh
  have norm_σ : ‖σ‖ ^ 2 ≤ profileInner a a + ‖f‖ ^ 2 := by
    grw [norm_coneAdd_sq, inner_comm, orthogonal, mul_zero, add_zero,
      A.norm_limitDigitFiltration_sq_le h.compact, A.isConeEmbedding_reduce.norm_map]
  have norm_τ : ‖τ‖ ^ 2 ≤ profileInner a a + profileInner c c := by
    simpa using A.norm_limitDigitFiltration_sq_le compact
  calc _ ≤ ‖τ‖ ^ 2 + ‖σ‖ ^ 2 - 2 * ⟪τ, σ⟫ := by grw [near, dist_sq_eq]
    _ ≤ _ := by linarith only [law, norm_σ, norm_τ]
omit [Fintype δ] in
theorem dist_red_digitPoint_sq_le (noise : Independent (pair X Y) V)
    (uniform : Uniform (ρ ∘ V)) (flat : Uniform (π ∘ Y))
    (loss : ∀ u : 𝓞 F, A.HasFullNorm (Sum.elim a c) ((taylorCoordsAt u ∘ concat ((algebraMap R (Unit → 𝓞 F)) ∘ (V + X)) ((algebraMap R (Unit → 𝓞 F)) ∘ Y))) η) {w} (close : dist w (((IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (pair (ρ ∘ (V + X)) (π ∘ Y))))) ^ 2 ≤ 2 * ε)
    (blind : ∀ {β} {E : SampleSpace → β},
      Uniform (pair E (pair (ρ ∘ (V + X)) (π ∘ Y))) → ⟪w, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) E)⟫ ≤ ε)
    (mean : ∀ o, ∃ u : 𝓞 F, dist w ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) o) ≤ dist (A.digitPoint (Sum.elim a c) ((taylorCoordsAt u ∘ concat ((algebraMap R (Unit → 𝓞 F)) ∘ (V + X)) ((algebraMap R (Unit → 𝓞 F)) ∘ Y)))) o) :
    dist ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V)))) ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (ρ ∘ V))) ^ 2 ≤ 4 * (2 * ε + η * profileNorm (Sum.elim a c)) := by
  obtain ⟨β, _, B, G, n, u, joint, on_B, eq⟩ := noise
  have known : (pair X Y).FactorsThrough B := on_B ▸ .comp_left .rfl n
  have on_G : V.FactorsThrough G := eq ▸ .comp_left .rfl u
  have fresh : Independent B V := joint.independent.mono .rfl on_G
  obtain ⟨e, f, rfl, rfl⟩ : ∃ e f, X = e ∘ B ∧ Y = f ∘ B :=
    ⟨Prod.fst ∘ n, Prod.snd ∘ n, congr(Prod.fst ∘ $on_B), congr(Prod.snd ∘ $on_B)⟩
  obtain ⟨_, g, coords : Bijective fun b => (π (f b), g b)⟩ :=
    joint.fst.isBalanced_of_comp (f := π ∘ f) flat
  set E := pair (ρ ∘ (V + e ∘ B)) (π ∘ f ∘ B)
  have both : Uniform (pair (ρ ∘ V) B) :=
    (fresh.symm.comp ρ id).uniform_pair uniform joint.fst
  let regroup (x : _ × β) := ((x.1 + ρ (e x.2), π (f x.2)), g x.2)
  have bijective : Bijective regroup :=
    ((Equiv.prodAssoc ..).symm.bijective.comp (bijective_id.prodMap coords)).comp
      (bijective_shear (ρ ∘ e))
  have parts : pair E (g ∘ B) = regroup ∘ pair (ρ ∘ V) B := by simp [E, regroup, funext_iff]
  have rest : Uniform (pair E (g ∘ B)) := parts ▸ both.comp (.of_bijective bijective)
  set z := (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) E)
  let y := (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((ConeAdd.coneAdd (digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V)) ((info A) B)))
  let y' := (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((ConeAdd.coneAdd ((info A) (ρ ∘ V)) ((info A) B)))
  let φ := (info A) (g ∘ B)
  have reads : DependsOnVar ((digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V))) V := dependsOnVar_digitPoint_comp
  have part : (g ∘ B).FactorsThrough B := .comp_left .rfl g
  have pythagoras : ‖(info A) B‖ ^ 2 = profileInner c c + ‖φ‖ ^ 2 := by
    have apart : Independent (π ∘ f ∘ B) (g ∘ B) := rest.independent.symm.of_pair_right.symm
    rw [← info_comp_of_injective coords.injective,
      ← A.norm_info_sq_eq_profileInner h.right flat (by simp)]
    exact apart.norm_info_pair_sq
  have ball : dist w y ^ 2 ≤ ‖φ‖ ^ 2 + 2 * (η * profileNorm (Sum.elim a c)) := by
    obtain ⟨s, le⟩ := mean ((ConeAdd.coneAdd (digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V)) ((info A) B)))
    calc _ ≤ ‖(info A) B‖ ^ 2 - profileInner c c + 2 * (η * profileNorm (Sum.elim a c)) := by
          grw [le, h.dist_digitPoint_sq_le fresh known (loss s)]
      _ = _ := by rw [pythagoras, add_sub_cancel_left]
  have little : ⟪w, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) φ⟫ ≤ ε := blind rest.swap
  have orthogonal : ⟪φ, (digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V))⟫ = 0 := fresh.inner_eq_zero (dependsOnVar_info.mono part) reads
  have centre : ‖φ‖ ^ 2 ≤ ⟪y, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) φ⟫ :=
    calc ‖φ‖ ^ 2 ≤ ⟪φ, (digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V))⟫ + ⟪φ, (info A) B⟫ := by
          grw [orthogonal, zero_add, inner_comm,
            norm_sq_le_inner_info joint.fst.dependsOnFinite part]
      _ ≤ ⟪φ, (ConeAdd.coneAdd (digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V)) ((info A) B))⟫ := inner_add_inner_le ..
      _ ≤ ⟪y, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) φ⟫ := by grw [𝔭.inner_le_inner_red, inner_comm]
  have near : dist y ((ConeAdd.coneAdd w ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) φ))) ^ 2 ≤ 2 * (ε + η * profileNorm (Sum.elim a c)) :=
    calc _ ≤ dist w y ^ 2 + ‖φ‖ ^ 2 - 2 * (⟪y, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) φ⟫ - ⟪w, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) φ⟫) := by
          grw [dist_coneAdd_sq_le, dist_comm, 𝔭.norm_red, inner_comm _ y, inner_comm _ w]
      _ ≤ _ := by linarith only [ball, centre, little]
  have sum := calc y'
    _ = (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (pair (ρ ∘ V) B)) := by rw [info_pair both.independent]
    _ = (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (pair E (g ∘ B))) := by rw [parts, info_comp_of_injective bijective.injective]
    _ = (ConeAdd.coneAdd z ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) φ)) := 𝔭.red_info_pair rest
  let v := (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((ConeAdd.coneAdd ((info A) G) (oppositeInfo A (pair B G))))
  have triangle := calc dist ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V)))) ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (ρ ∘ V)))
    _ = dist ((ConeAdd.coneAdd y v)) ((ConeAdd.coneAdd y' v)) := by
        rw [𝔭.red_coneAdd_info_coneAdd joint (reads.mono on_G),
          𝔭.red_coneAdd_info_coneAdd joint (dependsOnVar_info.mono (on_G.comp_left ρ))]
    _ ≤ dist y ((ConeAdd.coneAdd z ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) φ))) := by grw [dist_coneAdd_right_le, sum]
    _ ≤ dist y ((ConeAdd.coneAdd w ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) φ))) + dist w z := by
        grw [dist_triangle y ((ConeAdd.coneAdd w ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) φ))), dist_coneAdd_right_le w]
  calc _ ≤ 2 * (dist y ((ConeAdd.coneAdd w ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) φ))) ^ 2 + dist w z ^ 2) := by grw [triangle, add_sq_le]
    _ ≤ _ := by linarith only [near, close]
theorem red_digitPoint_eq_red_info [IsDedekindDomain R] (ω : Module.Basis δ ℤ R)
    [𝔭.asIdeal.LiesOver 𝔮] (ker : 𝔮 * RingHom.ker π = RingHom.ker ρ)
    (ih : ∀ {Y}, DependsOnFinite Y → Uniform (π ∘ Y) → (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((digitPoint (A := A) c ((algebraMap R (Unit → 𝓞 F)) ∘ Y))) = (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (π ∘ Y)))
    (hV : DependsOnFinite V) (uniform : Uniform (ρ ∘ V)) :
    (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V))) = (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (ρ ∘ V)) := by
  suffices ∀ᶠ k : ℕ in atTop,
      dist ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((digitPoint (A := A) a ((algebraMap R (Unit → 𝓞 F)) ∘ V)))) ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (ρ ∘ V))) ^ 2 ≤ 4 * (2 * 3 + profileNorm (Sum.elim a c)) / k by
    simpa using ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat _) this
  have ne : (𝔭.p : R) ≠ 0 := ne_zero_of_map (f := algebraMap R (𝓞 F)) (by simp [𝔭.prime_p.ne_zero])
  have mem : ↑𝔭.p ∈ 𝔮 := by simp [Ideal.mem_of_liesOver 𝔭.asIdeal, 𝔭.natCast_mem_iff]
  obtain ⟨ϖ, span_eq : ∀ k ≠ 0, Ideal.span {(𝔭.p ^ k : R), ϖ} = 𝔮⟩ :=
    IsDedekindDomain.exists_forall_span_pow_pair_eq ne mem
  let ϖ' := algebraMap R (𝓞 F) ϖ
  obtain ⟨B, bounded : CoordLE ω V B⟩ := exists_coordLE ω hV.finite_range
  obtain ⟨B', scaled : ∀ {Y n}, CoordLE ω Y n → CoordLE ω (ϖ • Y) (B' * n)⟩ :=
    exists_coordLE_comp ω (.mulLeft ϖ)
  have exceeds (n) : ∀ᶠ k in atTop, n ≤ 𝔭.p ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt 𝔭.prime_p.one_lt).eventually_ge_atTop n
  filter_upwards [eventually_hasScales δ 𝔭.prime_p.one_lt r lo,
    exceeds B, exceeds B', exceeds ⌈‖ϖ'‖₊⌉₊,
    A.eventually_hasFullNorm_taylorCoordsAt (ω := ω) 𝔭.prime_p.one_lt
      h.isCompactlySupported (21 * 8)]
    with k scales B_le B'_le ϖ'_le loss
  let q := 𝔭.p ^ k
  obtain ⟨T, Y, box : IsBoxPair ω q (V + T) Y, fresh : Independent (pair T Y) V⟩ :=
    exists_isBoxPair hV <| bounded.mono <| B_le.trans (Nat.le_self_pow (by simp) _)
  have short : CoordLE ω (ϖ • Y) (q ^ 5) :=
    (scaled box.right.coordLE).mono (show B' * q ^ 4 ≤ q ^ 5 by grw [B'_le, pow_succ' q 4])
  have near : ‖ϖ'‖₊ ≤ q ^ 3 :=
    (Nat.le_ceil _).trans (mod_cast ϖ'_le.trans (Nat.le_self_pow (by simp) _))
  have lt : r < k := scales.lt
  have flat : Uniform (π ∘ Y) :=
    box.uniformMod_right.uniform_zmod ((scales.pow_dvd r.le_succ).pow four_ne_zero)
  have generate : Ideal.span {(q ^ 3 : R), ϖ} = 𝔮 := by
    rw [Nat.cast_pow, ← pow_mul, span_eq _ (by omega)]
  let x (u : 𝓞 F) := A.digitPoint (Sum.elim a c) (taylorCoordsAt u ∘ concat ((algebraMap R (Unit → 𝓞 F)) ∘ (V + T)) ((algebraMap R (Unit → 𝓞 F)) ∘ Y))
  let Z := pair (ρ ∘ (V + T)) (π ∘ Y)
  let θ := (k : ℝ≥0)⁻¹
  have error : (k ^ 20 / ↑(k ^ 21) : ℝ) = θ := by simp [θ, field]
  obtain ⟨w, ⟨u, close⟩, blind, mean⟩ : ∃ w,
      (∃ u, dist w ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) Z)) ^ 2 ≤ ‖x u‖ ^ 2 - profileNorm (Sum.elim a c) ^ 2 + 2 * (3 * θ)) ∧
      (∀ {β} {E : SampleSpace → β}, Uniform (pair E Z) → ⟪w, (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) E)⟫ ≤ 3 * θ) ∧
      ∀ o, ∃ u, dist w ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) o) ≤ dist (x u) o := by
    simpa only [cheapestLift_zero, error, NNReal.coe_zero, zero_mul, zero_add] using
      scales.exists_dist_sq_le (Λ := 0) h box ker generate short near (loss box) ih
  have short_point : ‖x u‖ ^ 2 ≤ profileNorm (Sum.elim a c) ^ 2 := by
    grw [A.norm_digitPoint_sq_le, A.norm_limitDigitFiltration_sq_le h.isCompactlySupported,
      profileNorm_sq]
  replace close : dist w ((IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) Z)) ^ 2 ≤ 2 * (3 * θ) := by linarith only [close, short_point]
  have small : θ ^ (21 * 8) ≤ θ := pow_le_of_le_one zero_le k.cast_inv_le_one (by simp)
  calc _ ≤ 4 * (2 * (3 * θ) + ↑(θ ^ (21 * 8)) * profileNorm (Sum.elim a c)) :=
        h.dist_red_digitPoint_sq_le fresh uniform flat (loss box) close blind mean
    _ ≤ 4 * (2 * (3 * θ) + θ * profileNorm (Sum.elim a c)) := by gcongr
    _ = 4 * (2 * 3 + profileNorm (Sum.elim a c)) / k := by simp [θ, field]
end IsOneDigitExtension
open DigitProfile in
theorem IsPeriodSum.red_digitPoint_eq_red_info [IsDedekindDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] [𝔭.asIdeal.LiesOver 𝔮] {θ} (h : IsPeriodSum 𝔭.p r θ)
    {π : ∀ j : ℕ, R →+* ZMod (𝔭.p ^ j)} (ker : ∀ j : ℕ, RingHom.ker (π j) = 𝔮 ^ j)
    (hV : DependsOnFinite V) (uniform : Uniform (π r ∘ V)) :
    (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((digitPoint (A := A) (fun _ => θ) ((algebraMap R (Unit → 𝓞 F)) ∘ V))) = (IsDedekindDomain.HeightOneSpectrum.red 𝔭) ((info A) (π r ∘ V)) := by
  obtain @⟨_, s, t, prime, pos⟩ := h
  induction s using Finset.cons_induction generalizing V with
  | empty =>
    have : Subsingleton (ZMod (𝔭.p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
    have profile : (fun _ : Unit => ofCount 0 measurable_zero) = 0 := by
      refine funext fun _ => DigitProfile.ext fun j => MeasureTheory.Profile.ext fun μ => ?_
      simp [ofCount_apply]
    rw [Finset.card_empty, info_const fun _ _ => Subsingleton.elim ..]
    simp [profile, A.digitPoint_zero]
  | cons i s new ih =>
    let θ (s : Finset _) :=
      ofCount (∑ i ∈ s, (Set.Ioc (t i) (𝔭.p * t i)).indicator 1) (by measurability)
    have windows (s) : IsPeriodSum 𝔭.p s.card (θ s) := .mk s prime pos
    have step : IsOneDigitExtension 𝔭.p s.card ⟨t i, (pos i).le⟩
        (fun _ : Unit => θ (s.cons i new)) fun _ => θ s :=
      { left _ := Finset.card_cons new ▸ windows _
        right _ := windows s
        lo_pos := pos i
        interlaced _ := interlaced_ofCount fun μ => by
          simpa [add_comm] using! Set.indicator_le_self _ 1 μ
        gap _ j μ differ := by_contra fun off : μ ∉ Set.Ioc (t i) (𝔭.p * t i) =>
          differ (by simp [θ, ofCount_apply, off]) }
    rw [Finset.card_cons] at uniform ⊢
    exact step.red_digitPoint_eq_red_info (Module.finBasis ℤ R) (by rw [ker, ker, pow_succ'])
      ih hV uniform
end FiltrationCone
end
end

-- New.Lift.FullNorm.Criterion
section
open NumberField Function Discrete CatZeroCone ModP DigitProfile Module
  IsDedekindDomain PadicInt
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FiltrationCone
variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {e : κ → ℕ} {a : κ → DigitProfile}
variable (A : FiltrationCone F)
section
variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
  [Module.Finite ℤ R] [Algebra R (𝓞 F)] {𝔭 : HeightOneSpectrum (𝓞 F)} {𝔮 : Ideal R}
  [𝔭.asIdeal.LiesOver 𝔮] {π : ∀ j : ℕ, R →+* ZMod (𝔭.p ^ j)}
  (ker : ∀ j : ℕ, RingHom.ker (π j) = 𝔮 ^ j)
include ker
theorem red_digitPoint_pi (h : ∀ k, IsPeriodSum 𝔭.p (e k) (a k)) {V : SampleSpace → κ → R}
    (hV : DependsOnFinite V) (uniform : Uniform fun o k => π (e k) (V o k)) :
    𝔭.red (A.digitPoint a fun o k => algebraMap R (𝓞 F) (V o k)) =
      𝔭.red (info A fun o k => π (e k) (V o k)) := by
  let E (o : SampleSpace) (k : κ) := π (e k) (V o k)
  let W (o : SampleSpace) (k : κ) := algebraMap R (𝓞 F) (V o k)
  have hW : DependsOnFinite W := hV.comp (algebraMap R (𝓞 F) ∘ ·)
  have each (k) : Uniform (E · k) := uniform.apply k
  have compact : IsCompactlySupported a := isCompactlySupported_of_isPeriodSum h
  let x := A.digitPoint a W
  have sees (k) : profileInner (fun _ : Unit => a k) (fun _ => a k) ≤
      ⟪𝔭.red x, 𝔭.red (info A (E · k))⟫ := by
    let y := A.digitPoint (fun _ : Unit => a k) fun o _ => W o k
    have reads : 𝔭.red y = 𝔭.red (info A (E · k)) :=
      (h k).red_digitPoint_eq_red_info ker (hV.comp (· k)) (each k)
    obtain ⟨full, lifts : A.reduce y = _⟩ := hasFullNorm_and_reduce_eq_of_red_eq
      (fun _ : Unit => h k) (hW.comp fun w _ => w k) (each k) (by simp) reads
    calc _ ≤ ⟪A.limitDigitFiltration a W, A.reduce y⟫ :=
          lifts ▸ full.profileInner_le_inner_of_eq_comp hW (fun _ => k) rfl rfl
      _ ≤ ⟪x, y⟫ := A.inner_limitDigitFiltration_le_inner_digitPoint y
      _ ≤ _ := by grw [𝔭.inner_le_inner_red, reads]
  let z := 𝔭.red (info A E)
  have all : profileInner a a ≤ ⟪𝔭.red x, z⟫ := by
    grw [show z = _ from 𝔭.red_info_tuple uniform, ← sum_inner_le_inner_coneSum, ← sees]
    simp [profileInner]
  have norm_z : ‖z‖ ^ 2 = profileInner a a := by
    rw [𝔭.norm_red, norm_info_sq_eq_profileInner A h uniform (by simp [Nat.card_pi])]
  have short : ‖𝔭.red x‖ ≤ profileNorm a := (𝔭.norm_red x).trans_le (A.norm_digitPoint_le compact)
  exact eq_of_norm_le_of_sq_le_inner short (Real.le_sqrt_of_sq_le norm_z.le)
    (profileNorm_sq.trans_le all)
end
theorem hasFullNorm_and_reduce_eq_of_isPeriodSum (v : PadicIntPoint F)
    (h : ∀ k, IsPeriodSum v.p (e k) (a k)) {V : SampleSpace → κ → 𝓞 F} (hV : DependsOnFinite V)
    (uniform : Uniform fun o k => v.toZModPow (e k) (V o k)) :
    A.HasFullNorm a V ∧ A.reduce (A.digitPoint a V) = A.limitDigitFiltration a V := by
  let Q := v.ideal
  have : Q.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have reads : Q.red (A.digitPoint a V) = Q.red (info A fun o k => v.toZModPow (e k) (V o k)) :=
    A.red_digitPoint_pi v.ker_toZModPow h hV uniform
  exact hasFullNorm_and_reduce_eq_of_red_eq h hV uniform (by simp [Nat.card_pi]) reads
end FiltrationCone
end
end

-- New.Lift.FullNorm.Main
section
open NumberField Function Discrete CatZeroCone ModP DigitProfile AdelicModel Set
  MeasureTheory LatticeBox
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FiltrationCone
variable {F α : Type} [Field F] [NumberField F] {A : FiltrationCone F} {κ : Type} [Fintype κ]
  {a b : κ → DigitProfile} {V H : SampleSpace → κ → 𝓞 F} {Z : SampleSpace → α}
  {d : κ → ℕ} {lo hi : ℝ}
theorem lifts_zero : (limitDigitFiltration A) (0 : κ → DigitProfile) V ∈ (range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ)) := by
  simpa using A.isConeEmbedding_reduce_centered.isSubcone_range.zero_mem
namespace HasFullNorm
theorem lifts_add (h : A.HasFullNorm (a + b) V) (ha : (limitDigitFiltration A) a V ∈ (range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ)))
    (hb : (limitDigitFiltration A) b V ∈ (range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ))) : (limitDigitFiltration A) (a + b) V ∈ (range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ)) :=
  h.limitDigitFiltration_add ▸ A.isConeEmbedding_reduce_centered.isSubcone_range.coneAdd_mem
    _ ha _ hb
theorem of_isSupportedIn {γ} (h : A.HasFullNorm (fun _ => γ) V)
    (inside : ∀ k, (a k).IsSupportedIn γ) : A.HasFullNorm a V :=
  h.of_le_smul (exists_le_smul_of_isSupportedIn inside).choose_spec
theorem add_and_coneAdd_eq_of_absorbsTranslation (h : A.HasFullNorm a V) {ξ}
    (absorbs : A.AbsorbsTranslation a H ξ) (hH : DependsOnFinite H) (obtuse : ⟪ξ, (limitDigitFiltration A) a V⟫ ≤ 0) :
    A.HasFullNorm a (V + H) ∧ (ConeAdd.coneAdd ((limitDigitFiltration A) a (V + H)) ξ) = (ConeAdd.coneAdd ((limitDigitFiltration A) a V) ξ) := by
  have finite := h.dependsOnFinite.add hH
  set w := (ConeAdd.coneAdd ((limitDigitFiltration A) a (V + H)) ξ)
  have difference : A.AbsorbsTranslation a V w := by
    simpa using (A.absorbsTranslation_limitDigitFiltration finite).coneAdd absorbs.neg
  have bound := calc dist w ((ConeAdd.coneAdd ξ ((limitDigitFiltration A) a V))) ^ 2
    _ ≤ dist w ξ ^ 2 + ‖(limitDigitFiltration A) a V‖ ^ 2 - 2 * (⟪(limitDigitFiltration A) a V, w⟫ - ⟪(limitDigitFiltration A) a V, ξ⟫) := dist_coneAdd_sq_le ..
    _ ≤ ‖(limitDigitFiltration A) a (V + H)‖ ^ 2 - profileInner a a := by
        rw [dist_coneAdd_self, h.norm_limitDigitFiltration_sq, inner_comm _ ξ]
        linarith [h.profileInner_le_inner difference]
  have full : A.HasFullNorm a (V + H) :=
    ⟨h.isCompactlySupported, finite, by simpa using (sq_nonneg _).trans bound⟩
  exact ⟨full, by simpa [full.norm_limitDigitFiltration_sq, coneAdd_comm ξ] using bound⟩
theorem lifts_and_eq_coneAdd (h : A.HasFullNorm a V) {x y : A}
    (near : dist x y ^ 2 ≤ profileInner a a) (gain : ⟪(digitPoint (A := A)) a V, y⟫ + profileInner a a ≤ ⟪(digitPoint (A := A)) a V, x⟫) :
    A.reduce ((digitPoint (A := A)) a V) = (limitDigitFiltration A) a V ∧ x = (ConeAdd.coneAdd y ((digitPoint (A := A)) a V)) := by
  have bound := calc dist x ((ConeAdd.coneAdd y ((digitPoint (A := A)) a V))) ^ 2
    _ ≤ dist x y ^ 2 + ‖(digitPoint (A := A)) a V‖ ^ 2 - 2 * (⟪(digitPoint (A := A)) a V, x⟫ - ⟪(digitPoint (A := A)) a V, y⟫) := dist_coneAdd_sq_le ..
    _ ≤ ‖(digitPoint (A := A)) a V‖ ^ 2 - profileInner a a := by linarith
  have long : profileInner a a ≤ ‖(digitPoint (A := A)) a V‖ ^ 2 := sub_nonneg.1 ((sq_nonneg _).trans bound)
  have short : ‖(digitPoint (A := A)) a V‖ ^ 2 ≤ profileInner a a :=
    h.norm_limitDigitFiltration_sq ▸ A.norm_digitPoint_sq_le
  exact ⟨(hasFullNorm_and_reduce_eq h.isCompactlySupported h.dependsOnFinite long).2,
    by simpa using bound.trans (sub_nonpos.2 short)⟩
variable (h : A.HasFullNorm a V) (hb : A.HasFullNorm b H)
    (sum : A.HasFullNorm (b + a) (V + H)) {s : ℝ≥0}
  (level : ∀ k, b k = (b k + a k) ⊓ s • 1)
include h hb sum level
theorem lifts_and_coneAdd_info_eq {C : ℝ≥0} (le : b + a ≤ C • 1) {β : Type}
    {G : SampleSpace → β} (joint : Uniform (pair G Z)) (hV : V.FactorsThrough G)
    (hH : H.FactorsThrough Z) {x : A} [IsCentered x]
    (lifts : A.reduce x = (limitDigitFiltration A) (b + a) (V + H)) :
    A.reduce ((digitPoint (A := A)) a V) = (limitDigitFiltration A) a V ∧
      (ConeAdd.coneAdd (ConeAdd.coneAdd x (s • info _ G)) (C • info _ Z)) = (ConeAdd.coneAdd ((ConeAdd.coneAdd ((digitPoint (A := A)) a V) (s • info _ G))) ((ConeAdd.coneAdd ((digitPoint (A := A)) b H) (C • info _ Z)))) := by
  have embeds := A.isConeEmbedding_reduce
  have indep : Independent Z G := joint.swap.independent
  set f : A := s • info _ G
  set g : A := C • info _ Z
  have on_G : DependsOnVar f G := dependsOnVar_info.nnreal_smul s
  have on_Z : DependsOnVar g Z := dependsOnVar_info.nnreal_smul C
  have on_H : DependsOnVar ((digitPoint (A := A)) b H) Z := dependsOnVar_digitPoint.mono hH
  have on_V : DependsOnVar ((digitPoint (A := A)) a V) G := dependsOnVar_digitPoint.mono hV
  have apart : Independent G H := indep.symm.mono .rfl hH
  have b_le : b ≤ s • 1 := fun k i μ => (have eqStep1 := level k; congr(($eqStep1) i μ)).trans_le (min_le_right ..)
  have hf : A.AbsorbsTranslation b V (A.reduce f) := A.absorbsTranslation_info indep.right hV b_le
  have hg : A.AbsorbsTranslation (b + a) H (A.reduce g) :=
    A.absorbsTranslation_info indep.left hH le
  have hx : A.AbsorbsTranslation (b + a) (V + H) (A.reduce x) :=
    lifts ▸ A.absorbsTranslation_limitDigitFiltration sum.dependsOnFinite
  have absorbs : A.AbsorbsTranslation (b + a) V (A.reduce ((ConeAdd.coneAdd (ConeAdd.coneAdd x f) g))) := by
    have terms : A.AbsorbsTranslation (b + a) (V + H + 0 + -H)
        ((ConeAdd.coneAdd (ConeAdd.coneAdd (A.reduce x) (A.reduce f)) (A.reduce g))) := (hx.coneAdd hf.zero).coneAdd hg.neg
    simpa [embeds.map_coneAdd] using terms
  have moved : (ConeAdd.coneAdd ((limitDigitFiltration A) b (V + H)) (A.reduce f)) = (ConeAdd.coneAdd ((limitDigitFiltration A) b H) (A.reduce f)) := by
    have orthogonal : ⟪A.reduce f, (limitDigitFiltration A) b H⟫ = 0 := A.inner_limitDigitFiltration_info apart
    exact add_comm V H ▸
      (hb.add_and_coneAdd_eq_of_absorbsTranslation hf h.dependsOnFinite orthogonal.le).2
  have dist_le := calc dist ((ConeAdd.coneAdd (ConeAdd.coneAdd x f) g)) ((ConeAdd.coneAdd (ConeAdd.coneAdd ((digitPoint (A := A)) b H) f) g))
    _ ≤ dist ((ConeAdd.coneAdd x f)) ((ConeAdd.coneAdd ((digitPoint (A := A)) b H) f)) := dist_coneAdd_right_le ..
    _ = dist (A.nearestLift (A.reduce ((ConeAdd.coneAdd x f)))) (A.nearestLift ((ConeAdd.coneAdd ((limitDigitFiltration A) b H) (A.reduce f)))) := by
        rw [nearestLift_reduce, A.nearestLift_coneAdd_info apart]
    _ ≤ dist (A.reduce ((ConeAdd.coneAdd x f))) ((ConeAdd.coneAdd ((limitDigitFiltration A) b H) (A.reduce f))) := dist_nearestLift_le ..
    _ = dist ((ConeAdd.coneAdd ((limitDigitFiltration A) (b + a) (V + H)) (A.reduce f))) ((ConeAdd.coneAdd ((limitDigitFiltration A) b (V + H)) (A.reduce f))) := by
        rw [embeds.map_coneAdd, lifts, moved]
    _ ≤ dist ((limitDigitFiltration A) (b + a) (V + H)) ((limitDigitFiltration A) b (V + H)) := dist_coneAdd_right_le ..
    _ = ‖(limitDigitFiltration A) a (V + H)‖ := by rw [sum.limitDigitFiltration_add, coneAdd_comm, dist_coneAdd_self]
  have near : dist ((ConeAdd.coneAdd (ConeAdd.coneAdd x f) g)) ((ConeAdd.coneAdd (ConeAdd.coneAdd ((digitPoint (A := A)) b H) f) g)) ^ 2 ≤ profileInner a a := by
    grw [dist_le, A.norm_limitDigitFiltration_sq_le h.isCompactlySupported]
  have regroup : (ConeAdd.coneAdd (ConeAdd.coneAdd ((digitPoint (A := A)) b H) f) g) = (ConeAdd.coneAdd (ConeAdd.coneAdd ((digitPoint (A := A)) b H) g) f) := indep.coneAdd_right_comm on_H on_G on_Z
  have inner_le := calc ⟪(digitPoint (A := A)) a V, (ConeAdd.coneAdd (ConeAdd.coneAdd ((digitPoint (A := A)) b H) f) g)⟫
    _ = ⟪(digitPoint (A := A)) a V, f⟫ := by
        rw [regroup, inner_comm, indep.inner_coneAdd_left (on_H.coneAdd on_Z) on_G on_V, inner_comm]
    _ = profileInner a (s • 1) := by
        rw [CatZeroCone.inner_smul_right, h.inner_digitPoint_info joint.fst hV,
          profileInner_smul_right, profileInner_one_right]
    _ ≤ profileInner a b := profileInner_le_profileInner_of_le_on_support h.isCompactlySupported
        fun k i μ ne => by simpa [ne] using (have eqStep1 := level k; congr(($eqStep1) i μ)).ge
  have gain := calc ⟪(digitPoint (A := A)) a V, (ConeAdd.coneAdd (ConeAdd.coneAdd ((digitPoint (A := A)) b H) f) g)⟫ + profileInner a a
    _ ≤ profileInner a (b + a) := by grw [inner_le, profileInner_add_right h.isCompactlySupported]
    _ ≤ ⟪(digitPoint (A := A)) a V, (ConeAdd.coneAdd (ConeAdd.coneAdd x f) g)⟫ := h.profileInner_le_inner_digitPoint absorbs
  obtain ⟨reduces, eq : (ConeAdd.coneAdd (ConeAdd.coneAdd x f) g) = (ConeAdd.coneAdd (ConeAdd.coneAdd (ConeAdd.coneAdd ((digitPoint (A := A)) b H) f) g) ((digitPoint (A := A)) a V))⟩ := h.lifts_and_eq_coneAdd near gain
  exact ⟨reduces, calc (ConeAdd.coneAdd (ConeAdd.coneAdd x f) g)
    _ = (ConeAdd.coneAdd (ConeAdd.coneAdd ((ConeAdd.coneAdd ((digitPoint (A := A)) b H) g)) f) ((digitPoint (A := A)) a V)) := by rw [eq, regroup]
    _ = (ConeAdd.coneAdd ((ConeAdd.coneAdd ((digitPoint (A := A)) b H) g)) ((ConeAdd.coneAdd f ((digitPoint (A := A)) a V)))) := indep.coneAdd_assoc (on_H.coneAdd on_Z) on_G on_V
    _ = (ConeAdd.coneAdd ((ConeAdd.coneAdd ((digitPoint (A := A)) a V) f)) ((ConeAdd.coneAdd ((digitPoint (A := A)) b H) g))) := by rw [coneAdd_comm, coneAdd_comm f]⟩
end HasFullNorm
variable (F κ) in
def uniformVectors : Filter (SampleSpace → κ → 𝓞 F) where
  sets := {S | ∃ m ≠ 0, ∀ V, UniformMod m V → V ∈ S}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := fun ⟨m, ne, mem⟩ subset => ⟨m, ne, fun V hV => subset (mem V hV)⟩
  inter_sets := fun ⟨m, ne, mem⟩ ⟨m', ne', mem'⟩ => ⟨m * m', mul_ne_zero ne ne', fun V hV =>
    ⟨mem V (hV.mono (by simp)), mem' V (hV.mono (by simp))⟩⟩
theorem exists_independent_of_eventually {P : (SampleSpace → κ → 𝓞 F) → Prop}
    (hV : DependsOnFinite V)
    (hP : ∀ᶠ W in uniformVectors F κ, P W) : ∃ H, Independent H V ∧ P H ∧ P (V + H) := by
  obtain ⟨m, ne, uniform⟩ := hP
  have := NeZero.mk ne
  obtain ⟨H, noise : UniformMod m H V, fresh⟩ :=
    hV.exists_uniformMod m (Module.finBasis ℤ (κ → 𝓞 F))
  have shifted : UniformMod m (H + V) V := noise.add .rfl
  exact ⟨H, fresh, uniform _ noise.unconditional, add_comm V H ▸ uniform _ shifted.unconditional⟩
variable (A d) in
theorem eventually_hasFullNorm_and_lifts_period (v : PadicIntPoint F) (pos : 0 < lo) :
    ∀ᶠ V in uniformVectors F κ,
      A.HasFullNorm ((fun k => window (d k) lo (v.p * lo))) V ∧ (limitDigitFiltration A) ((fun k => window (d k) lo (v.p * lo))) V ∈ (range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ)) := by
  classical
  obtain ⟨n, le⟩ := Finite.exists_le d
  refine ⟨v.p ^ n, NeZero.ne _, fun V hV => ?_⟩
  let π (k) := v.toZModPow (d k)
  have kills (k) : (v.p : ZMod (v.p ^ d k)) ^ n = 0 :=
    mod_cast (ZMod.natCast_eq_zero_iff ..).2 (pow_dvd_pow _ (le k))
  have residues : Uniform fun o k => π k (V o k) :=
    (hV.uniform_comp (.piMap fun k => (π k).toAddMonoidHom)
      (.piMap fun k => ZMod.ringHom_surjective (π k)) fun x => funext fun k => by simp [kills]).1
  obtain ⟨full, reduces⟩ := hasFullNorm_and_reduce_eq_of_isPeriodSum A v
    (fun k => isPeriodSum_period v.prime_p pos (d k)) hV.dependsOnFinite residues
  exact ⟨full, ⟨_, IsCentered.mem⟩, reduces⟩
theorem exists_le_p_mul (pos : 0 < lo) (hi : ℝ) : ∃ v : PadicIntPoint F, hi ≤ v.p * lo :=
  (PadicIntPoint.exists_lt_p F ⌈hi / lo⌉₊).imp fun v lt => by
    grw [← div_le_iff₀ pos, Nat.le_ceil (hi / _), lt]
theorem eventually_hasFullNorm (compact : IsCompactlySupported a) :
    ∀ᶠ V in uniformVectors F κ, A.HasFullNorm a V := by
  obtain @⟨n, lo, hi, pos, inside⟩ := compact
  obtain ⟨v, up⟩ := exists_le_p_mul (F := F) pos hi
  filter_upwards [A.eventually_hasFullNorm_and_lifts_period (fun _ => n) v pos] with V ⟨box, _⟩
  exact box.of_isSupportedIn fun k => (inside k).mono le_rfl le_rfl up
theorem HasFullNorm.lifts_of_cut (h : A.HasFullNorm a V) {s : ℝ≥0}
    (level : ∀ i, b i = (b i + a i) ⊓ s • 1) (compact : IsCompactlySupported (b + a))
    (lifts : ∀ᶠ W in uniformVectors F κ, (limitDigitFiltration A) (b + a) W ∈ (range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ))) : A.reduce ((digitPoint (A := A)) a V) = (limitDigitFiltration A) a V := by
  obtain ⟨H, fresh : Independent H V, ⟨noise : A.HasFullNorm (b + a) H, -⟩,
      sum : A.HasFullNorm (b + a) (V + H), x, reduces : A.reduce x.1 = (limitDigitFiltration A) (b + a) (V + H)⟩ :=
    exists_independent_of_eventually h.dependsOnFinite
      ((eventually_hasFullNorm compact).and lifts)
  have hb : A.HasFullNorm b H := noise.of_le (by simp)
  obtain ⟨_, _, E, G, e, u, joint : Uniform (pair E G), on_E, on_G⟩ := fresh
  have hH : H.FactorsThrough E := on_E ▸ .comp_left .rfl e
  have hV : V.FactorsThrough G := on_G ▸ .comp_left .rfl u
  obtain ⟨C, le : b + a ≤ C • 1⟩ := exists_le_smul_one (b + a)
  exact (h.lifts_and_coneAdd_info_eq hb sum level le joint.swap hV hH reduces).1
namespace HasFullNorm
theorem lifts_window (h : A.HasFullNorm ((fun k => window (d k) lo hi)) V) (pos : 0 < lo) :
    (limitDigitFiltration A) ((fun k => window (d k) lo hi)) V ∈ (range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ)) := by
  obtain empty | le := le_total hi lo
  · have hw : (fun k => window (d k) lo hi) = 0 := by
      refine funext fun k => DigitProfile.ext fun j => Profile.ext fun μ => ?_
      simp [window_apply, empty]
    rw [hw]
    exact lifts_zero
  obtain ⟨v, up⟩ := exists_le_p_mul (F := F) pos hi
  have p_pos : (0 : ℝ) < v.p := mod_cast v.prime_p.pos
  obtain ⟨t, rfl⟩ : ∃ t, hi = v.p * t := ⟨_, (mul_div_cancel₀ _ p_pos.ne').symm⟩
  have t_pos : 0 < t := pos_of_mul_pos_right (pos.trans_le le) p_pos.le
  have t_le : t ≤ lo := le_of_mul_le_mul_left up p_pos
  let a := (fun k => window (d k) lo (v.p * t))
  let b := (fun k => window (d k) t (v.p * lo))
  have periods : b + a = ((fun k => window (d k) t (v.p * t))) + (fun k => window (d k) lo (v.p * lo)) :=
    funext fun _ => window_add_window t_le le up
  have level (k) : b k = (b k + a k) ⊓ (1 : ℝ≥0) • 1 := window_eq_add_inf t_le up
  have compact : IsCompactlySupported (b + a) := .of_forall fun k => ⟨_, t, t_pos, _,
    (isSupportedIn_window ..).add ((isSupportedIn_window ..).mono le_rfl t_le up)⟩
  have lifts : ∀ᶠ W in uniformVectors F κ, (limitDigitFiltration A) (b + a) W ∈ (range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ)) := by
    rw [periods] at compact ⊢
    filter_upwards [eventually_hasFullNorm compact,
      A.eventually_hasFullNorm_and_lifts_period d v t_pos,
      A.eventually_hasFullNorm_and_lifts_period d v pos] with W sum ⟨_, first⟩ ⟨_, second⟩
    exact sum.lifts_add first second
  exact ⟨⟨_, IsCentered.mem⟩, h.lifts_of_cut level compact lifts⟩
open Filter Topology in
theorem lifts_smul_window {n} (h : A.HasFullNorm (fun _ => window n lo hi) V) (pos : 0 < lo)
    (γ : κ → MeasureTheory.Profile) : (limitDigitFiltration A) (γ • fun _ => window n lo hi) V ∈ (range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ)) := by
  classical
  set box : κ → DigitProfile := fun _ => window n lo hi
  have full (δ : κ → MeasureTheory.Profile) : A.HasFullNorm (δ • box) V :=
    h.of_isSupportedIn fun k => isSupportedIn_smul_window le_rfl _
  have cone := A.isConeEmbedding_reduce_centered.isSubcone_range
  induction γ using Profile.induction_on_Ioc with
  | zero => simpa only [zero_smul] using lifts_zero
  | interval k s t =>
    let w (k') := window (if k' = k then n else 0) (max lo s) (min hi t)
    have eq : (Pi.single k (.indicator 1 (Ioc s t)) : κ → Profile) • box = w := by
      refine funext fun k' => DigitProfile.ext fun j => Profile.ext fun μ => ?_
      by_cases same : k' = k <;> simp [w, box, same, window_apply, Set.indicator_apply, ← ite_and,
        and_assoc, and_left_comm, and_comm]
    have full_w : A.HasFullNorm w V := eq ▸ full _
    rw [eq]
    exact full_w.lifts_window (lt_max_of_lt_left pos)
  | add γ δ hγ hδ =>
    have sum : A.HasFullNorm (γ • box + δ • box) V := add_smul γ δ box ▸ full _
    rw [add_smul]
    exact sum.lifts_add hγ hδ
  | smul s γ hγ =>
    rw [smul_assoc, limitDigitFiltration_smul]
    exact cone.smul_mem s _ hγ
  | @limit γ δ C hδ δ_le γ_le lim =>
    have bounded {δ : κ → Profile} (le : δ ≤ C • 1) : δ • box ≤ (C • 1 : κ → Profile) • box :=
      fun k i μ => mul_le_mul_left (le k μ) _
    have weights : ∀ᵐ μ, ∀ k i,
        Tendsto (fun m => (δ m • box) k i μ) atTop (𝓝 ((γ • box) k i μ)) :=
      lim.mono fun μ lim k i => (lim k).mul_const _
    have limit : Tendsto (fun m => (limitDigitFiltration A) (δ m • box) V) atTop (𝓝 ((limitDigitFiltration A) (γ • box) V)) :=
      (full (C • 1)).tendsto_limitDigitFiltration (fun m => bounded (δ_le m)) (bounded γ_le) weights
    exact cone.isClosed.mem_of_tendsto limit (.of_forall hδ)
end HasFullNorm
theorem eventually_lifts (compact : IsCompactlySupported a) :
    ∀ᶠ V in uniformVectors F κ, (limitDigitFiltration A) a V ∈ (range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ)) := by
  obtain @⟨n, lo, hi, pos, inside⟩ := compact
  induction n generalizing a with
  | zero => exact .of_forall fun _ => eq_zero_of_isSupportedIn inside ▸ lifts_zero
  | succ n ih =>
    obtain ⟨c, γ, lower, rfl⟩ := exists_eq_add_smul_window inside
    filter_upwards [ih lower, eventually_hasFullNorm ⟨pos, fun _ => isSupportedIn_window ..⟩]
      with V rest (box : A.HasFullNorm (fun _ => window (n + 1) lo hi) V)
    exact (box.of_isSupportedIn inside).lifts_add rest (box.lifts_smul_window pos γ)
theorem HasFullNorm.reduce_digitPoint (h : A.HasFullNorm a V) : A.reduce ((digitPoint (A := A)) a V) = (limitDigitFiltration A) a V := by
  have compact : IsCompactlySupported (0 + a) := by simpa using h.isCompactlySupported
  refine h.lifts_of_cut (s := 0) (fun _ => ?_) compact (eventually_lifts compact)
  refine DigitProfile.ext fun j => Profile.ext fun μ => ?_
  simp
end FiltrationCone
end
end


-- New.Vojta.Inequality.Determinant
section
open Set NumberField IsDedekindDomain Real Size LogTangent Matrix
namespace Vojta
variable (k₀ F : Type) {L ι κ : Type} [Field k₀] [NumberField k₀] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra F L] [Fintype κ] [DecidableEq κ] {x : ι → L} {c : κ → ι}
  {C : ℝ}
structure LEUpToSimplePole (w : Place L) (y : κ → L) (γ : ℝ) (Δ : L) : Prop where
  le_pole : w.abs Δ ≤ exp (γ + (w.under F).valueGroupStep)
  le_of_unramified : ∀ μ ≥ 0,
    (∀ p, w = .finite p → ∀ i, |log (w.abs (y i))| ≤ μ ∧ y i ∈ p.valuationRing.inertiaField F) →
      w.abs Δ ≤ exp (γ + μ)
omit [Fintype κ] [DecidableEq κ] in
variable {F} in
theorem LEUpToSimplePole.le_of_abs_log_le {w : Place F} {y : κ → F} {γ μ : ℝ} {Δ : F}
    (h : LEUpToSimplePole F w y γ Δ) (hμ : 0 ≤ μ) (le : ∀ i, |log (w.abs (y i))| ≤ μ) :
    w.abs Δ ≤ exp (γ + μ) :=
  h.le_of_unramified μ hμ fun _ _ i ↦ ⟨le i, IntermediateField.algebraMap_mem _ _⟩
variable (x C) in
def LogJacobiansLE (v : κ → ι → L) : Prop :=
  ∃ γ : Place L → ℝ, γ.HasFiniteSupport ∧ placeAverage γ ≤ C ∧ ∀ (I : κ → ι) w,
    LEUpToSimplePole F w (x ∘ I) (γ w) (of fun b i ↦ v b (I i) / x (I i)).det
variable {F} in
theorem LogJacobiansLE.mul {m : κ → ι → L} (h : LogJacobiansLE F x C m) (M : Matrix κ κ L) :
    LogJacobiansLE F x C (M * of m) := by
  obtain ⟨γ, finite, average_le, det_le⟩ := h
  have hdet := Place.hasFiniteSupport_log_abs M.det
  refine ⟨fun w ↦ log (w.abs M.det) + γ w, hdet.add finite,
    by rwa [placeAverage_add hdet finite, placeAverage_log_abs, zero_add], fun I w ↦ ?_⟩
  let A := of fun b i ↦ m b (I i) / x (I i)
  have rows : (of fun b i ↦ (M * of m) b (I i) / x (I i)) = M * A := by
    ext
    simp [A, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
  have scale {s} (le : w.abs A.det ≤ exp (γ w + s)) :
      w.abs (M * A).det ≤ exp (log (w.abs M.det) + γ w + s) := by
    grw [det_mul, map_mul, le, add_assoc, exp_add (log _), ← le_exp_log]
  obtain ⟨pole, unramified⟩ := det_le I w
  rw [rows]
  exact ⟨scale pole, fun μ μ_nonneg good ↦ scale (unramified μ μ_nonneg good)⟩
variable {F} in
theorem LogJacobiansLE.exists_dual {m : κ → ι → L} (h : LogJacobiansLE F x C m)
    {T : Submodule L (ι → L)} (mem : ∀ b, m b ∈ T) (det_ne : (of fun b i ↦ m b (c i)).det ≠ 0) :
    ∃ v : κ → ι → L, (∀ b, v b ∈ T) ∧ (∀ b i, v b (c i) = if b = i then 1 else 0) ∧
      LogJacobiansLE F x C v := by
  set M := of fun b i ↦ m b (c i)
  refine ⟨M⁻¹ * of m, fun b ↦ ?_, congrFun₂ (M.nonsing_inv_mul det_ne.isUnit), h.mul M⁻¹⟩
  simpa only [mul_apply_eq_vecMul, vecMul_eq_sum] using! T.sum_smul_mem _ fun j _ ↦ mem j
section Poles
variable [Algebra k₀ F] [Algebra k₀ L] [IsScalarTower k₀ F L] [IsGalois F L]
omit [Fintype κ] [DecidableEq κ] in
variable {k₀ F} in
theorem IsShortOver.abs_div_le_of_mem_inertiaField [Fintype ι] {u : κ → ι → L} {t : κ → ℝ}
    (short : IsShortOver k₀ t x u) {p : HeightOneSpectrum (𝓞 L)} {b l}
    (x_mem : x l ∈ p.valuationRing.inertiaField F)
    (u_mem : u b l ∈ p.valuationRing.inertiaField F) :
    (Place.finite p).abs (u b l / x l) ≤ exp (((Place.finite p).under k₀).valueGroupStep -
      ((Place.finite p).under F).valueGroupStep + |log ((Place.finite p).abs (x l))|) := by
  obtain ⟨a, a_eq⟩ := p.exists_abs_eq_of_mem_inertiaField (div_mem u_mem x_mem)
  obtain ⟨c, c_eq⟩ := p.exists_abs_eq_of_mem_inertiaField x_mem
  set w := Place.finite p
  set v := w.under F
  have gain : w.abs (u b l / x l) < exp ((w.under k₀).valueGroupStep + |log (w.abs (x l))|) :=
    (short.abs_div_le_exp_abs_log w b l).trans_lt
      (by simpa [w, add_comm] using Place.valueGroupStep_finite_pos p)
  have step_mem : (w.under k₀).valueGroupStep ∈ v.valueGroup := by
    rw [← w.under_under (K := F), Place.under_finite p, Place.valueGroupStep_under]
    exact v.natCast_mul_mem v.valueGroupStep_mem _
  have log_mem : |log (w.abs (x l))| ∈ v.valueGroup := by simp [← c_eq]
  rw [sub_add_eq_add_sub]
  rw [← a_eq] at gain ⊢
  exact v.abs_le_exp_sub_valueGroupStep (add_mem step_mem log_mem) gain
variable {k₀} in
theorem IsShortOver.logJacobiansLE [Fintype ι] {u : κ → ι → L} {t : κ → ℝ}
    (motion : IsShortOver k₀ t x u)
    (fixed : ∀ (σ : Gal(L/F)) b l, σ (x l) = x l → σ (u b l) = u b l)
    (le : ∑ b, t b + Fintype.card κ ^ 2 ≤ C) :
    LogJacobiansLE F x (log (rootDiscr F) - log (rootDiscr k₀) + C) u := by
  let ram (w : Place L) : ℝ := (w.under k₀).valueGroupStep - (w.under F).valueGroupStep
  let γ (w : Place L) : ℝ := ram w + w.arch * C
  have ⟨finite_ram, ram_nonneg, ram_le⟩ :
      IsEffectiveOfDegreeLE (log (rootDiscr F) - log (rootDiscr k₀)) ram := by
    simpa only [Place.under_under] using
      (isEffectiveOfDegreeLE_valueGroupStep_under_sub F k₀).comp_under (F := L)
  have harch : Function.HasFiniteSupport fun w : Place L ↦ (w.arch : ℝ) * C :=
    Place.hasFiniteSupport_arch.mul_left (fun _ ↦ C)
  have average_le : placeAverage γ ≤ log (rootDiscr F) - log (rootDiscr k₀) + C := by
    grw [placeAverage_add finite_ram harch, ram_le, placeAverage_arch_mul]
  refine ⟨γ, finite_ram.add harch, average_le, fun I w ↦ ?_⟩
  let A := of fun b i ↦ u b (I i) / x (I i)
  change LEUpToSimplePole F w (x ∘ I) (γ w) A.det
  obtain v | p := w
  ·
    set w := Place.infinite v
    have row_le (b i) : w.abs (A b i) ≤ exp (t b + 0) := by
      simpa [A, w] using motion.abs_div_le w b (I i)
    have det_le : w.abs A.det ≤ exp (γ w) :=
      calc w.abs A.det
        _ ≤ exp (∑ b, t b + log (Fintype.card κ).factorial) := by
          simpa [w] using w.abs.det_le_exp row_le
        _ ≤ exp C := by grw [log_factorial_le_sq, le]
        _ = exp (γ w) := by simp [γ, ram, w]
    exact ⟨by simpa [w] using det_le, fun μ μ_nonneg _ ↦ det_le.trans (by bound)⟩
  ·
    set w := Place.finite p
    have det_le {s} (s_nonneg : 0 ≤ s) (entry_le : ∀ b i, w.abs (A b i) ≤ exp (ram w + s)) :
        w.abs A.det ≤ exp (γ w + s) := by
      simpa [γ, w] using motion.abs_det_le p id I
        (one_le_exp (add_nonneg (ram_nonneg w) s_nonneg)) entry_le
    have pole (b i) : w.abs (A b i) ≤ exp (ram w + (w.under F).valueGroupStep) :=
      calc w.abs (u b (I i) / x (I i))
        _ ≤ exp (w.under k₀).valueGroupStep := by simpa [w] using motion.abs_div_le w b (I i)
        _ = exp (ram w + (w.under F).valueGroupStep) := by rw [sub_add_cancel]
    refine ⟨det_le (Place.valueGroupStep_nonneg _) pole,
      fun μ μ_nonneg good ↦ det_le μ_nonneg fun b i ↦ ?_⟩
    obtain ⟨log_le : |log (w.abs (x (I i)))| ≤ μ, x_mem⟩ := good p rfl i
    have u_mem : u b (I i) ∈ p.valuationRing.inertiaField F := fun σ ↦ fixed σ b _ (x_mem σ)
    calc w.abs (u b (I i) / x (I i))
      _ ≤ exp (ram w + |log (w.abs (x (I i)))|) :=
        motion.abs_div_le_of_mem_inertiaField x_mem u_mem
      _ ≤ exp (ram w + μ) := by gcongr
end Poles
end Vojta
end
