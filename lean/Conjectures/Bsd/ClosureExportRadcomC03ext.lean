import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Goldbach.BsdClosureExportRadcomC02
import Conjectures.Bsd.ClosureExportRadcomC07C08

/-
BSD desk C03 extension export: UPTheory (P01) and GoodSet vocabulary (C04).
Built over the verified C03V2, C02 and C07C08 modules.
Carrier: source lemma exp_lt_two from C04/Slot/BoxBasic.lean.
Blocked pieces are listed honestly in REPORT.
-/

noncomputable section

open Filter
open scoped Topology
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Conjectures.Bsd.SeedC03.Sheet

class HonestMeets (D : Sheet) : Prop where
  le_intersection (X : D.Ob) (s : Set (Set.Iic X.full)) (v : Set.Iic X.full)
    (hv : IsGLB s v) (x : D.El) (hx : x ∈ X.full)
    (hs : ∀ y ∈ s, x ∈ y.val) :
    x ∈ v.val

namespace UP

variable {ι : Type*}
variable (U : Ultrafilter ι) {C : ι → Sheet} [∀ i, (C i).Length]

def Fits (X : ∀ i, (C i).Ob) : Prop :=
  ∃ b : ℝ, ∀ᶠ i in (U : Filter ι), (X i).rk ≤ b

structure FitsArr (f : ∀ i, (C i).Arr) : Prop where
  src : Fits U (fun i => (f i).src)
  tgt : Fits U (fun i => (f i).tgt)

inductive FitsCut : (∀ i, (C i).Cut) → Prop
  | full {X : ∀ i, (C i).Ob} : Fits U X → FitsCut (fun i => (X i).full)
  | sup {A B} : FitsCut A → FitsCut B → FitsCut (fun i => A i ⊔ B i)
  | mono {A B} : FitsCut B → (∀ᶠ i in (U : Filter ι), A i ≤ B i) → FitsCut A

variable (C)

structure Data (D : Sheet) [D.Length] where
  ob : (∀ i, (C i).Ob) → D.Ob
  cut : (∀ i, (C i).Cut) → D.Cut
  arr : (∀ i, (C i).Arr) → D.Arr
  ob_congr {X Y} : (∀ᶠ i in (U : Filter ι), X i = Y i) → ob X = ob Y
  cut_congr {A B} : (∀ᶠ i in (U : Filter ι), A i = B i) → cut A = cut B
  arr_congr {f g} : (∀ᶠ i in (U : Filter ι), f i = g i) → arr f = arr g
  ob_reflect {X Y} : Fits U X → Fits U Y → ob X = ob Y →
    ∀ᶠ i in (U : Filter ι), X i = Y i
  ob_lift (X : D.Ob) : ∃ Y, Fits U Y ∧ ob Y = X
  cut_lift (A : D.Cut) : ∃ B, FitsCut U B ∧ cut B = A
  cut_len {A} : FitsCut U A → Tendsto (fun i => len (A i)) U (𝓝 (len (cut A)))
  cut_bot : cut (fun _ => ⊥) = ⊥
  cut_inf {A B} : FitsCut U A → FitsCut U B →
    cut (fun i => A i ⊓ B i) = cut A ⊓ cut B
  cut_sup {A B} : FitsCut U A → FitsCut U B →
    cut (fun i => A i ⊔ B i) = cut A ⊔ cut B
  cut_full {X} : Fits U X → cut (fun i => (X i).full) = (ob X).full
  src_arr (f) : (arr f).src = ob (fun i => (f i).src)
  tgt_arr (f) : (arr f).tgt = ob (fun i => (f i).tgt)
  ob_zero : ob (fun _ => 0) = 0
  arr_id {X} : Fits U X → arr (fun i => (X i).id) = (ob X).id
  arr_fst {X Y} : Fits U X → Fits U Y →
    arr (fun i => (X i).fst (Y i)) = (ob X).fst (ob Y)
  arr_snd {X Y} : Fits U X → Fits U Y →
    arr (fun i => (X i).snd (Y i)) = (ob X).snd (ob Y)
  arr_comp {g f} : FitsArr U g → FitsArr U f →
    arr (fun i => Arr.comp (g i) (f i)) = Arr.comp (arr g) (arr f)
  arr_add {f g} : FitsArr U f → FitsArr U g →
    arr (fun i => f i + g i) = arr f + arr g
  cut_map {f A} : FitsArr U f → FitsCut U A →
    cut (fun i => (f i).map (A i)) = (arr f).map (cut A)
  cut_comap {f A} : FitsArr U f → FitsCut U A →
    cut (fun i => (f i).comap (A i)) = (arr f).comap (cut A)

structure Model where
  D : Sheet
  [length : D.Length]
  [ranked : D.Ranked]
  [honestMeets : D.HonestMeets]
  data : Data U C D

instance modelLength (M : Model U C) : M.D.Length := M.length

instance modelRanked (M : Model U C) : M.D.Ranked := M.ranked

instance modelHonestMeets (M : Model U C) : M.D.HonestMeets := M.honestMeets

end UP

class UPTheory : Prop where
  exists_model {ι : Type 1} (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : Nonempty (UP.Model U C)

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC04

structure GoodSet where
  carrier : Set Nat.Primes
  cofinite : carrierᶜ.Finite

namespace GoodSet

instance : SetLike GoodSet Nat.Primes where
  coe := carrier
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

lemma ext {s t : GoodSet} (h : ∀ p : Nat.Primes, p ∈ s ↔ p ∈ t) : s = t :=
  SetLike.ext h

instance : PartialOrder GoodSet := PartialOrder.ofSetLike GoodSet

lemma mem_cofinite (s : GoodSet) : (s : Set Nat.Primes) ∈ Filter.cofinite := s.cofinite

lemma eventually_mem (s : GoodSet) : ∀ᶠ p in Filter.cofinite, p ∈ s := s.cofinite

lemma infinite (s : GoodSet) : (s : Set Nat.Primes).Infinite := by
  change s.carrier.Infinite
  simpa using s.cofinite.infinite_compl

instance (s : GoodSet) : Infinite s := s.infinite.to_subtype

lemma exists_mem (s : GoodSet) : ∃ p : Nat.Primes, p ∈ s := s.infinite.nonempty

lemma exists_mem_ne (s : GoodSet) (p : Nat.Primes) : ∃ q : Nat.Primes, q ∈ s ∧ q ≠ p :=
  (s.eventually_mem.and (Filter.eventually_cofinite_ne p)).exists

lemma exists_pair (s : GoodSet) :
    ∃ p ∈ s, ∃ q ∈ s, p ≠ q :=
  let ⟨p, hp⟩ := s.exists_mem
  let ⟨q, hq, h⟩ := s.exists_mem_ne p
  ⟨p, hp, q, hq, h.symm⟩

instance : OrderTop GoodSet where
  top := ⟨Set.univ, by simp⟩
  le_top _ := Set.subset_univ _

@[simp] lemma mem_top (p : Nat.Primes) : p ∈ (⊤ : GoodSet) := trivial

instance : Inhabited GoodSet := ⟨⊤⟩

instance : SemilatticeInf GoodSet where
  inf s t := ⟨s ∩ (t : Set Nat.Primes), Filter.inter_mem s.mem_cofinite t.mem_cofinite⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

@[simp] lemma mem_inf {s t : GoodSet} {p : Nat.Primes} : p ∈ s ⊓ t ↔ p ∈ s ∧ p ∈ t := Iff.rfl

@[simp] lemma mem_mk {s : Set Nat.Primes} {h} {p : Nat.Primes} :
    p ∈ (⟨s, h⟩ : GoodSet) ↔ p ∈ s := Iff.rfl

end GoodSet

end Conjectures.Bsd.SeedC04

namespace Conjectures.Bsd

private lemma exp_le_two_exp {e : ℝ} (h : e ≤ 0.54) : Real.exp e < 2 := by
  have hlog : (0.54 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  calc Real.exp e ≤ Real.exp (0.54 : ℝ) := Real.exp_le_exp.mpr h
    _ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlog
    _ = 2 := Real.exp_log (by norm_num)

theorem ClosureExportRadcomC03ext :
    ∀ {e : ℝ}, e ≤ (0.54 : ℝ) → Real.exp e < 2 :=
  fun h => exp_le_two_exp h

end Conjectures.Bsd
