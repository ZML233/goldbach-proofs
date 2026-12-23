import Conjectures.Bsd.ClosureExportRadcomC03ext3
import Conjectures.Bsd.ClosureExportRadcomC03ext2
import Conjectures.Bsd.ClosureExportRadcomC03ext
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Goldbach.BsdClosureExportRadcomC02
import Conjectures.Bsd.ClosureExportRadcomC07C08

/-
BSD desk C03 extension 4 export: the Here-preparation layer (rank circuits
place fields, number fields NF, rational places and absolute values/sectors)
and the ultrafilter liminf carrier.  The Flag/TiltCompat/Core/Here/evalBase
stack is measured and disclosed in REPORT; it is not exported in this file.
Carrier: source theorem tendsto_ultraliminf from C04/First/Fee.lean.
-/

noncomputable section

open Filter
open scoped Topology ENNReal
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Conjectures.Bsd

theorem ClosureExportRadcomC03ext4 {ι : Type} (U : Ultrafilter ι) (f : ι → ℝ≥0∞) :
    Tendsto f U (𝓝 (liminf f U)) := by
  obtain ⟨x, _, h⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map f) univ_mem
  change Tendsto f U (𝓝 x) at h
  rwa [h.liminf_eq]

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.RankCircuits

scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
abbrev Cp (p : Nat.Primes) := PadicComplex p.val

variable (K : Type*) [Field K]

abbrev Arch := K →+* ℂ
abbrev FinEmb (p : Nat.Primes) := K →+* Cp p
abbrev FinPlace := Σ p, FinEmb K p

end Conjectures.Bsd.SeedC03.RankCircuits

namespace Conjectures.Bsd.SeedC03

/-- Bundled number field inside our algebraic closure. `F : NF` coerces to type
via `F.field : IntermediateField ℚ KB`, as well as set. -/
structure NF where
  field : IntermediateField ℚ KB
  fd : FiniteDimensional ℚ field

namespace NF

lemma field_injective : Function.Injective field := by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

instance : SetLike NF KB := ⟨fun F => F.field, SetLike.coe_injective.comp field_injective⟩

instance : CoeSort NF Type := ⟨fun F => F.field⟩

@[simp] lemma mem_field {x : KB} {F : NF} : x ∈ F.field ↔ x ∈ F := Iff.rfl

instance nfFd (F : NF) : FiniteDimensional ℚ F := F.fd

variable (F G : NF)

instance : NumberField F where

instance : PartialOrder NF := .lift field field_injective

instance : IsConcreteLE NF KB := ⟨Iff.rfl⟩

lemma ext {F G : NF} (h : ∀ x : KB, x ∈ F ↔ x ∈ G) : F = G := SetLike.ext h

instance : SubfieldClass NF KB :=
  { add_mem := fun {F} => F.field.add_mem
    zero_mem := fun F => F.field.zero_mem
    neg_mem := fun {F} => F.field.neg_mem
    mul_mem := fun {F} => F.field.mul_mem
    one_mem := fun F => F.field.one_mem
    inv_mem := fun {F} => F.field.inv_mem }

@[simp] lemma coe_mem (x : F) : (x : KB) ∈ F := x.property

lemma of_le_fd {K : IntermediateField ℚ KB} (h : K ≤ F.field) :
    FiniteDimensional ℚ K :=
  .of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

instance : Max NF := ⟨fun F G => ⟨F.field ⊔ G.field, inferInstance⟩⟩
instance : Min NF := ⟨fun F G => ⟨F.field ⊓ G.field, F.of_le_fd inf_le_left⟩⟩
instance : Lattice NF := field_injective.lattice _ Iff.rfl Iff.rfl (by intros; rfl) (by intros; rfl)
instance : OrderBot NF where
  bot := ⟨⊥, (IntermediateField.botEquiv ℚ KB).symm.toLinearEquiv.finiteDimensional⟩
  bot_le _ := bot_le (α := IntermediateField ℚ KB)

lemma field_bot : (⊥ : NF).field = ⊥ := rfl

lemma field_sup : (F ⊔ G).field = F.field ⊔ G.field := rfl
lemma field_inf : (F ⊓ G).field = F.field ⊓ G.field := rfl

variable {F G}
@[simp] lemma field_le_field : F.field ≤ G.field ↔ F ≤ G := Iff.rfl
@[simp] lemma field_inj : F.field = G.field ↔ F = G := field_injective.eq_iff
@[simp] lemma mem_inf {x : KB} : x ∈ F ⊓ G ↔ x ∈ F ∧ x ∈ G := Iff.rfl

def incl (h : F ≤ G) : F →ₐ[ℚ] G := IntermediateField.inclusion h

@[simp] lemma coe_incl (h : F ≤ G) (x : F) : (incl h x : KB) = x := rfl

def adjoin {S : Set KB} (h : S.Finite) : NF :=
  let := h.fintype
  ⟨IntermediateField.adjoin ℚ S,
    IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _⟩

lemma adjoin_le {S} (h : Set.Finite S) : adjoin h ≤ F ↔ S ⊆ F :=
  IntermediateField.adjoin_le_iff

lemma subset_adjoin {S} (h : Set.Finite S) : S ⊆ adjoin h := (adjoin_le h).mp le_rfl

lemma exists_mem (x : KB) : ∃ F : NF, x ∈ F :=
  ⟨_, subset_adjoin (Set.finite_singleton x) rfl⟩

end NF

/-- A fixed number field or the whole algebraic closure. -/
abbrev Ground := WithTop NF

end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.SeedC03

/-- Rational place; infinity or a prime. -/
abbrev RP := Option Nat.Primes

/-- Field for embeddings at a rational place. -/
abbrev RFld : RP → Type
  | none => ℂ
  | some p => Conjectures.Bsd.SeedC03.RankCircuits.Cp p

instance : (r : RP) → NormedField (RFld r)
  | none => inferInstanceAs (NormedField ℂ)
  | some p => inferInstanceAs (NormedField (Conjectures.Bsd.SeedC03.RankCircuits.Cp p))

instance (r : RP) : CharZero (RFld r) := by
  cases r with
  | none => exact inferInstanceAs (CharZero ℂ)
  | some p => exact inferInstanceAs (CharZero (Conjectures.Bsd.SeedC03.RankCircuits.Cp p))

instance (r : RP) : IsAlgClosed (RFld r) := by
  cases r with
  | none => exact inferInstanceAs (IsAlgClosed ℂ)
  | some p => exact inferInstanceAs (IsAlgClosed (Conjectures.Bsd.SeedC03.RankCircuits.Cp p))

abbrev Emb (K : Type*) [Field K] (r : RP) := K →+* RFld r

structure AV (K : Type*) [Field K] (r : RP) where
  abs : AbsoluteValue K ℝ
  isEmb : ∃ σ : Emb K r, ∀ x, abs x = ‖σ x‖

abbrev Abs := AV KB
abbrev Sector (F : NF) (r : RP) := AV F r

variable {r : RP} {F G : NF} {K L : Type*} [Field K] [Field L]

def Emb.av (σ : Emb K r) : AV K r where
  abs := (NormedField.toAbsoluteValue _).comp σ.injective
  isEmb := ⟨σ, fun _ => rfl⟩

@[simp] lemma Emb.abs_av (σ : Emb K r) (x : K) : σ.av.abs x = ‖σ x‖ := rfl

namespace AV

lemma abs_injective : Function.Injective (abs (K := K) (r := r)) := by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

lemma ext {v w : AV K r} (h : ∀ x, v.abs x = w.abs x) : v = w :=
  abs_injective (by ext; apply h)

def comp (v : AV L r) (i : K →+* L) : AV K r where
  abs := v.abs.comp i.injective
  isEmb := by obtain ⟨σ,h⟩ := v.isEmb; exact ⟨σ.comp i, fun _ => h _⟩

@[simp] lemma abs_comp (v : AV L r) (i : K →+* L) (x : K) : (v.comp i).abs x = v.abs (i x) := rfl

end AV

lemma Emb.av_surjective : Function.Surjective (av (K := K) (r := r)) := by
  intro v
  obtain ⟨σ,h⟩ := v.isEmb
  exact ⟨σ, AV.ext fun x => (h x).symm⟩

instance [NumberField K] : Fintype (AV K r) := by
  classical exact Fintype.ofSurjective _ Emb.av_surjective

instance [NumberField K] : Nonempty (AV K r) :=
  (inferInstance : Nonempty (Emb K r)).map Emb.av

def Emb.restr (σ : Emb KB r) (F : NF) : Emb F r := σ.comp (algebraMap _ _)

@[simp] lemma Emb.restr_apply (σ : Emb KB r) (x : F) : σ.restr F x = σ x := rfl

lemma Emb.restr_surjective (F : NF) : Function.Surjective (fun σ : Emb KB r => σ.restr F) := by
  intro τ
  let := τ.toAlgebra
  let σ : KB →ₐ[F] RFld r := IsAlgClosed.lift
  exact ⟨σ.toRingHom, RingHom.ext fun x => σ.commutes x⟩

namespace AV

def restr (v : Abs r) (F : NF) : Sector F r := v.comp (algebraMap _ _)

@[simp] lemma abs_restr (v : Abs r) (x : F) : (v.restr F).abs x = v.abs x := rfl

lemma av_restr (σ : Emb KB r) (F : NF) : (σ.restr F).av = σ.av.restr F := rfl

lemma restr_surjective (F : NF) : Function.Surjective (fun v : Abs r => v.restr F) := by
  intro s
  obtain ⟨τ,rfl⟩ := Emb.av_surjective s
  obtain ⟨σ,rfl⟩ := Emb.restr_surjective _ τ
  exact ⟨σ.av, rfl⟩

def lift (s : Sector F r) : Abs r := (restr_surjective _ s).choose

@[simp] lemma restr_lift (s : Sector F r) : s.lift.restr F = s :=
  (restr_surjective _ s).choose_spec

instance : Nonempty (Abs r) := (inferInstance : Nonempty (Sector ⊥ r)).map lift

@[simp] lemma abs_lift (s : Sector F r) (x : F) : s.lift.abs x = s.abs x := by
  rw [← abs_restr, restr_lift]

def down (s : Sector G r) (h : F ≤ G) : Sector F r := s.comp (NF.incl h).toRingHom

@[simp] lemma abs_down (s : Sector G r) (h : F ≤ G) (x : F) :
    (s.down h).abs x = s.abs (NF.incl h x) := rfl

@[simp] lemma down_restr (v : Abs r) (h : F ≤ G) :
    (v.restr G).down h = v.restr F := rfl

lemma down_eq (s : Sector G r) (h : F ≤ G) : s.down h = s.lift.restr F := by
  rw [← down_restr _ h, restr_lift]

lemma restr_mono (h : F ≤ G) {v w : Abs r} (h' : v.restr G = w.restr G) :
    v.restr F = w.restr F := congrArg (fun s => down s h) h'

lemma restr_eq_iff {v w : Abs r} :
    v.restr F = w.restr F ↔ ∀ x ∈ F, v.abs x = w.abs x :=
  ⟨fun h x hx => congrArg (fun s => abs s ⟨x,hx⟩) h, fun h => ext fun x => h _ x.property⟩

variable [NumberField K]

/-- Weight over the rational place. -/
def weight (s : AV K r) : ℝ := Nat.card {σ : Emb K r // σ.av = s} / (Module.finrank ℚ K : ℝ)

lemma weight_lb (s : AV K r) : 1 / (Module.finrank ℚ K : ℝ) ≤ s.weight := by
  unfold weight
  obtain ⟨σ,h⟩ := Emb.av_surjective s
  have : Nonempty {σ : Emb K r // σ.av = s} := ⟨⟨σ,h⟩⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_pos) (by positivity)

lemma weight_pos (s : AV K r) : 0 < s.weight := by
  have h : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact lt_of_lt_of_le (by positivity) s.weight_lb

open scoped BigOperators
lemma sum_weight_mul (f : AV K r → ℝ) :
    ∑ s, s.weight * f s = 𝔼 σ : Emb K r, f σ.av := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ,
    show Fintype.card (Emb K r) = _ from NumberField.Embeddings.card _ _,
    ← Fintype.sum_fiberwise' _ f]
  simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card, div_mul_eq_mul_div, Finset.sum_div]

lemma sum_weight : ∑ s : AV K r, s.weight = 1 := by
  simpa using sum_weight_mul (fun _ : AV K r => 1)

lemma weight_le_one (s : AV K r) : s.weight ≤ 1 :=
  (Finset.single_le_sum (f := weight) (fun s _ => s.weight_pos.le)
    (Finset.mem_univ s)).trans_eq sum_weight

end AV
end Conjectures.Bsd.SeedC03
