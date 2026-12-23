import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Bsd.ClosureExportRadcomC03ext2
import Conjectures.Bsd.ClosureExportRadcomC03ext3
import Conjectures.Goldbach.BsdClosureExportRadcomC02
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Bsd.ClosureExportRadcomC06Ext2

/-!
BSD desk C10C13: C10-C13 core vocabulary over the verified C03V2, C03ext2,
C03ext3, C02, C07C08 and C06Ext2 modules.

Carrier: adjacent chord slopes of a midpoint-convex function on a rational
ray (source C13/RatConvex.lean, lemma MidConvex.adjacent), inlined to a
Mathlib-only statement.

Exported pieces: Beta, NW, Pulse, Hue, Plug, Twin, traceTest, QCol, ZSeq,
Spectrum (structure and matrix), Mix.Frame and C13.Marks with mixedDom.
Blocked pieces (StageA, Room, Rig, CalBase, Setup, Final, Stage, Mix and
friends) are listed with exact missing dependencies in REPORT_c10c13.md.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped Quaternion Topology Classical

namespace Conjectures.Bsd

private theorem nat_secant_le_aux (f : ℕ → ℝ)
    (h : ∀ n, f (n + 1) + f (n + 1) ≤ f n + f (n + 2)) :
    ∀ {m n : ℕ}, m ≤ n → n * (f m - f 0) ≤ m * (f n - f 0) := by
  have mono : Monotone fun n => f (n + 1) - f n := monotone_nat_of_le_succ fun n => by
    linear_combination h n
  have drop (m : ℕ) : f m - f 0 ≤ m * (f (m + 1) - f m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      calc
        _ ≤ (↑m + 1) * (f (m + 1) - f m) := by linear_combination ih
        _ ≤ _ := mul_le_mul_of_nonneg_left (mono (Nat.le_succ m)) (by positivity)
  intro m n mn
  induction n, mn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have drop' := (drop m).trans (mul_le_mul_of_nonneg_left (mono hn) (by positivity))
    rw [Nat.cast_succ]
    linear_combination ih + drop'

private theorem chord_aux {f : ℚ → ℝ} {a x y z : ℚ}
    (h : ∀ ⦃x' t : ℚ⦄, a ≤ x' → 0 < t → f (x' + t) + f (x' + t) ≤ f x' + f (x' + t + t))
    (hx : a ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    ((z : ℝ) - (x : ℝ)) * (f y - f x) ≤ ((y : ℝ) - (x : ℝ)) * (f z - f x) := by
  obtain rfl | hxz := (hxy.trans hyz).eq_or_lt
  · obtain rfl := hxy.antisymm hyz
    exact le_rfl
  have ez := sub_pos.mpr hxz
  let q := (y - x) / (z - x)
  have qp : 0 ≤ q := div_nonneg (sub_nonneg.mpr hxy) ez.le
  have qu : q ≤ 1 := (div_le_one ez).mpr (sub_le_sub_right hyz _)
  let m := q.num.toNat
  let n := q.den
  have np : (0 : ℚ) < n := by exact_mod_cast q.den_pos
  have qmn : (m : ℚ) / n = q := by
    have mq : (m : ℚ) = q.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr qp)
    rw [mq]; exact q.num_div_den
  have mn : m ≤ n := by
    have hm := (div_le_one np).mp (qmn ▸ qu)
    exact_mod_cast hm
  let t := (z - x) / n
  have tp : 0 < t := div_pos ez np
  have nz : n * t = z - x := mul_div_cancel₀ _ np.ne'
  have my : m * t = y - x := by
    calc
      _ = (m : ℚ) / n * (z - x) := by dsimp only [t]; ring
      _ = _ := qmn ▸ div_mul_cancel₀ _ ez.ne'
  let F := fun i : ℕ => f (x + i * t)
  have hf (i) : F (i + 1) + F (i + 1) ≤ F i + F (i + 2) := by
    have u : a ≤ x + i * t := hx.trans (le_add_of_nonneg_right (by positivity))
    simpa only [F, show i + 2 = i + 1 + 1 from rfl, Nat.cast_add, Nat.cast_one,
      one_mul, add_mul, ← add_assoc] using h u tp
  have H := nat_secant_le_aux F hf mn
  dsimp only [F] at H
  rw [my, nz, add_sub_cancel, add_sub_cancel, Nat.cast_zero, zero_mul, add_zero] at H
  have my' : (m : ℝ) * t = y - (x : ℝ) := by exact_mod_cast my
  have nz' : (n : ℝ) * t = z - (x : ℝ) := by exact_mod_cast nz
  rw [← my', ← nz']
  have tp' : 0 < (t : ℝ) := by exact_mod_cast tp
  linear_combination (t : ℝ) * H

/-- Carrier: adjacent chord slopes of a midpoint-convex function on a
rational ray are monotone (source C13/RatConvex.lean, MidConvex.adjacent). -/
theorem ClosureExportRadcomC10C13 {a x y z : ℚ} {f : ℚ → ℝ}
    (h : ∀ ⦃x' t : ℚ⦄, a ≤ x' → 0 < t → f (x' + t) + f (x' + t) ≤ f x' + f (x' + t + t))
    (hx : a ≤ x) (hxy : x < y) (hyz : y < z) :
    (f y - f x) / ((y : ℝ) - (x : ℝ)) ≤ (f z - f y) / ((z : ℝ) - (y : ℝ)) := by
  rw [div_le_div_iff₀ (by exact_mod_cast sub_pos.mpr hxy) (by exact_mod_cast sub_pos.mpr hyz)]
  linear_combination chord_aux h hx hxy.le hyz.le

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC07

lemma Z.continuous_R {G : QGroup} : Continuous (fun z : Z G => z.R) := by
  have ht : Continuous (fun z : Z G => z.t) := by
    have h : (fun z : Z G => z.t) = Prod.fst ∘ (Z.equivProd (G := G)) := rfl
    rw [h]
    exact continuous_fst.comp (Z.equivProd (G := G)).continuous
  have hc := Real.continuous_exp.comp ht
  simpa [Z.R, Function.comp_def] using hc

instance Z.continuousMul (G : QGroup) : ContinuousMul (Z G) where
  continuous_mul := by
    have hmul : Continuous (fun p : (ℝ × G) × (ℝ × G) => (p.1.1 + p.2.1, p.1.2 * p.2.2)) :=
      (continuous_fst.fst.add continuous_snd.fst).prodMk (continuous_fst.snd.mul continuous_snd.snd)
    have hpre : Continuous (fun p : Z G × Z G => (Z.equivProd p.1, Z.equivProd p.2)) :=
      ((Z.equivProd (G := G)).continuous.comp continuous_fst).prodMk
        ((Z.equivProd (G := G)).continuous.comp continuous_snd)
    have hkey : (fun p : Z G × Z G => p.1 * p.2) =
        (Z.equivProd (G := G)).symm ∘ (fun p : (ℝ × G) × (ℝ × G) => (p.1.1 + p.2.1, p.1.2 * p.2.2)) ∘
          (fun p : Z G × Z G => (Z.equivProd p.1, Z.equivProd p.2)) := by
      funext p
      rfl
    rw [hkey]
    exact ((Z.equivProd (G := G)).symm.continuous).comp (hmul.comp hpre)

instance Z.continuousInv (G : QGroup) : ContinuousInv (Z G) where
  continuous_inv := by
    have hinv : Continuous (fun p : ℝ × G => (-p.1, p.2⁻¹)) :=
      (continuous_fst.neg).prodMk continuous_snd.inv
    have hkey : (fun z : Z G => z⁻¹) =
        (Z.equivProd (G := G)).symm ∘ (fun p : ℝ × G => (-p.1, p.2⁻¹)) ∘ (Z.equivProd (G := G)) := by
      funext z
      rfl
    rw [hkey]
    exact ((Z.equivProd (G := G)).symm.continuous).comp (hinv.comp (Z.equivProd (G := G)).continuous)

end Conjectures.Bsd.SeedC07

namespace Conjectures.Bsd.SeedC10C13

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC06
open Conjectures.Bsd.SeedC07

/-! ### Beta (C05/EI/Unary.lean) -/

/-- Single-block parameter. -/
structure Beta where
  val : ℝ
  pos : 0 < val
  le : val ≤ 1

namespace Beta

theorem ext {β γ : Beta} (h : β.val = γ.val) : β = γ := by
  cases β with
  | mk v p l =>
    cases γ with
    | mk v' p' l' =>
      dsimp only at h
      subst h
      rfl

instance : Coe Beta ℝ := ⟨fun β => β.val⟩
instance : One Beta := ⟨⟨1, one_pos, le_rfl⟩⟩

@[simp] theorem val_one : ((1 : Beta) : ℝ) = 1 := rfl

variable (β : Beta)

theorem ne : (β : ℝ) ≠ 0 := β.pos.ne'

theorem nonneg : 0 ≤ (β : ℝ) := β.pos.le

end Beta

/-! ### C10 query core: NW, Pulse, Hue, Plug -/

/-- Lexicographic limiting indices: spread size, then wave. -/
abbrev NW := ℕ × ℕ

namespace NW

/-- Spread size. -/
def n (x : NW) : ℕ := x.1 + 1

/-- Wave window width. -/
def w (x : NW) : ℝ := x.2 + 2

lemma n_pos (x : NW) : 0 < n x := Nat.succ_pos _

lemma one_lt_w (x : NW) : 1 < w x := by
  unfold w
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_add_of_nonneg_left (Nat.cast_nonneg _))

end NW

/-- A query pulse: quaternion value and window offset, zero for the zero value. -/
structure Pulse where
  q : Quaternion ℝ
  offset : ℝ
  zero_offset : q = 0 → offset = 0

namespace Pulse

theorem ext {p r : Pulse} (hq : p.q = r.q) (ho : p.offset = r.offset) : p = r := by
  cases p with
  | mk q o hz =>
    cases r with
    | mk q' o' hz' =>
      dsimp only at hq ho
      subst hq
      subst ho
      rfl

instance : Zero Pulse := ⟨⟨0, 0, fun _ => rfl⟩⟩

@[simp] lemma q_zero : Pulse.q (0 : Pulse) = 0 := rfl

@[simp] lemma offset_zero : Pulse.offset (0 : Pulse) = 0 := rfl

lemma q_eq_zero {p : Pulse} : p.q = 0 ↔ p = 0 :=
  ⟨fun h => Pulse.ext h (p.zero_offset h), fun h => h ▸ rfl⟩

/-- Build a pulse, forcing zero offset on the zero quaternion. -/
def make (q : Quaternion ℝ) (s : ℝ) : Pulse :=
  ⟨q, if q = 0 then 0 else s, fun h => ite_eq_left h⟩

@[simp] lemma q_make (q : Quaternion ℝ) (s : ℝ) : (make q s).q = q := rfl

lemma offset_make {q : Quaternion ℝ} (h : q ≠ 0) (s : ℝ) : (make q s).offset = s :=
  ite_eq_right h

@[simp] lemma make_zero (s : ℝ) : make 0 s = 0 := q_eq_zero.mp rfl

end Pulse

/-- Tag palette for spread vertices. -/
abbrev Shade := ℕ ⊕ ℕ

/-- Colors of plug positions. -/
inductive Hue
| anc (tag : ℕ)
| spr (tag : Shade)
| ind (tag : ℕ)
| extra (tag : ℕ)
deriving DecidableEq

/-- Uncolored index for an anchor or exit object. -/
inductive Plug
| anc
| spr (width : NW → ℝ) (r : ℝ)
| ind (width : NW → ℝ) (l r : ℝ)

/-! ### C11 core: Twin, QCol, traceTest -/

/-- Two halves of a parameter pair. -/
abbrev Twin (r : ℕ) := (Fin r → ℝ) × (Fin r → ℝ)

/-- Column vectors of quaternions. -/
abbrev QCol (ι : Type) := QMat ι Unit

/-- Row vectors of quaternions. -/
abbrev QRow (ι : Type) := QMat Unit ι

/-- Covariance sum over axes. -/
def traceTest {r : ℕ} {ι : Type} [Finite ι] (T : Twin r →ₗ[ℝ] QCol ι) : HMat ι :=
  (∑ i : Fin r, (T (Pi.single i (1 : ℝ), (0 : Fin r → ℝ))).cov) +
    ∑ i : Fin r, (T ((0 : Fin r → ℝ), Pi.single i (1 : ℝ))).cov

/-! ### C12 core: ZSeq -/

/-- Compact-range phase sequences. -/
structure ZSeq (G : QGroup) (ι : Type*) where
  toFun : ι → Z G
  compact : ∃ K, IsCompact K ∧ ∀ i, toFun i ∈ K

namespace ZSeq

variable {G : QGroup} {ι κ : Type*}

instance : FunLike (ZSeq G ι) ι (Z G) where
  coe := toFun
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

theorem ext {x y : ZSeq G ι} (h : ∀ i, x i = y i) : x = y :=
  DFunLike.ext _ _ h

theorem exists_compact (x : ZSeq G ι) : ∃ K, IsCompact K ∧ ∀ i, x i ∈ K :=
  x.compact

def const (z : Z G) : ZSeq G ι :=
  ⟨fun _ => z, {z}, isCompact_singleton, fun _ => rfl⟩

@[simp] lemma const_apply (z : Z G) (i : ι) : const z i = z := rfl

def comp (x : ZSeq G ι) (f : κ → ι) : ZSeq G κ :=
  ⟨x ∘ f, let ⟨K, hK, h⟩ := x.compact; ⟨K, hK, fun _ => h _⟩⟩

@[simp] lemma comp_apply (x : ZSeq G ι) (f : κ → ι) (i : κ) :
    x.comp f i = x (f i) := rfl

instance : One (ZSeq G ι) := ⟨const 1⟩

instance : Mul (ZSeq G ι) where
  mul x y := ⟨fun i => x i * y i, by
    obtain ⟨K, hK, h⟩ := x.exists_compact
    obtain ⟨L, hL, k⟩ := y.exists_compact
    exact ⟨_, (hK.prod hL).image continuous_mul, fun i => ⟨(x i, y i), ⟨h i, k i⟩, rfl⟩⟩⟩

instance : Inv (ZSeq G ι) where
  inv x := ⟨fun i => (x i)⁻¹, by
    obtain ⟨K, hK, h⟩ := x.exists_compact
    exact ⟨_, hK.image continuous_inv, fun i => ⟨_, h i, rfl⟩⟩⟩

@[simp] lemma one_apply (i : ι) : (1 : ZSeq G ι) i = 1 := rfl
@[simp] lemma mul_apply (x y : ZSeq G ι) (i : ι) : (x * y) i = x i * y i := rfl
@[simp] lemma inv_apply (x : ZSeq G ι) (i : ι) : x⁻¹ i = (x i)⁻¹ := rfl

instance : Group (ZSeq G ι) where
  mul_assoc x y z := ext fun i => mul_assoc (x i) (y i) (z i)
  mul_one x := ext fun i => mul_one (x i)
  one_mul x := ext fun i => one_mul (x i)
  inv_mul_cancel x := ext fun i => inv_mul_cancel (x i)

instance : Inhabited (ZSeq G ι) := ⟨1⟩

/-- Compact-range ultralimit. -/
def lim (x : ZSeq G ι) (U : Ultrafilter ι) : Z G := limUnder U x

lemma tendsto (x : ZSeq G ι) (U : Ultrafilter ι) :
    Tendsto x U (𝓝 (x.lim U)) := by
  obtain ⟨K, hK, h⟩ := x.exists_compact
  have he : K ∈ U.map x := show ∀ᶠ i in (U : Filter ι), x i ∈ K from .of_forall h
  obtain ⟨z, _, hz⟩ := hK.ultrafilter_le_nhds' _ he
  exact tendsto_nhds_limUnder ⟨z, hz⟩

variable (U : Ultrafilter ι)

@[simp] lemma lim_const (z : Z G) : (const z).lim U = z :=
  tendsto_nhds_unique ((const z).tendsto U) tendsto_const_nhds

@[simp] lemma lim_one : (1 : ZSeq G ι).lim U = 1 := lim_const U _

@[simp] lemma lim_mul (x y : ZSeq G ι) : (x * y).lim U = x.lim U * y.lim U :=
  tendsto_nhds_unique ((x * y).tendsto U) ((x.tendsto U).mul (y.tendsto U))

@[simp] lemma lim_inv (x : ZSeq G ι) : (x⁻¹).lim U = (x.lim U)⁻¹ :=
  tendsto_nhds_unique ((x⁻¹).tendsto U) (x.tendsto U).inv

lemma tendsto_R (x : ZSeq G ι) :
    Tendsto (fun i => (x i).R) U (𝓝 (x.lim U).R) :=
  Z.continuous_R.continuousAt.tendsto.comp (x.tendsto U)

end ZSeq

/-! ### C12 core: Spectrum -/

/-- Spectrum of a pencil family; the predicate is not intended to hold for
arbitrary families with the right Gram matrix. -/
structure Spectrum (T : Tower) (D : Coh) (a : ℕ) where
  Shows : Pen T D.C → (ℕ → Fin a → Quaternion ℝ) → Prop

namespace Spectrum

variable {a : ℕ} {T : Tower} {D : Coh}

/-- Vector matrix on given marks (zero off). -/
def matrix (s : Finset ℕ) (v : ℕ → Fin a → Quaternion ℝ) : QMat ℕ (Fin a) :=
  QMat.of (fun i j => if i ∈ s then v i j else 0) ⟨s, Finset.univ, by
    intro i j hij
    refine ⟨?_, Finset.mem_univ j⟩
    by_contra hi
    exact hij (ite_eq_right hi)⟩

@[simp] lemma matrix_apply (s : Finset ℕ) (v : ℕ → Fin a → Quaternion ℝ) (i j) :
    matrix s v i j = if i ∈ s then v i j else 0 := rfl

end Spectrum

/-! ### Mix.Frame (Mix/Frame.lean) -/

namespace Mix

/-- Auxiliary axis: direction index and copy index. -/
abbrev Lane (a : ℕ) := Fin a × ℕ

variable {a : ℕ}

/-- Auxiliary axis in lane l at quartet position j. -/
def μ (l : Lane a) (j : Fin 4) : ℕ := 8 * Encodable.encode (l, j) + 2

/-- Fresh sequence of markers. -/
def ξ (n : ℕ) : ℕ := 8 * n

@[simp] lemma color_μ (l : Lane a) (j) : color (μ l j) = .E := by
  unfold μ color
  exact ite_eq_left (by omega)

@[simp] lemma color_ξ (n) : color (ξ n) = .E := by
  unfold ξ color
  exact ite_eq_left (by omega)

variable {l l' : Lane a} {j j' : Fin 4} {m n : ℕ} {s t : Finset (Lane a)}

@[simp] lemma μ_inj : μ l j = μ l' j' ↔ l = l' ∧ j = j' := by
  simp [μ, Encodable.encode_injective.eq_iff]

lemma μ_injective (l : Lane a) : Function.Injective (μ l) :=
  fun _ _ h => (μ_inj.mp h).2

@[simp] lemma ξ_inj : ξ m = ξ n ↔ m = n := by
  constructor
  · intro h
    unfold ξ at h
    omega
  · intro h
    subst h
    rfl

lemma ξ_injective : Function.Injective ξ := fun _ _ => ξ_inj.mp

@[simp] lemma ξ_ne_μ (n) (l : Lane a) (j) : ξ n ≠ μ l j := by
  unfold ξ μ; omega

@[simp] lemma μ_ne_ξ (l : Lane a) (j) (n) : μ l j ≠ ξ n := (ξ_ne_μ _ _ _).symm

/-- Auxiliary axes in a set of lanes. -/
def μsupp (s : Finset (Lane a)) : Finset ℕ :=
  s.biUnion fun l => Finset.univ.image (μ l)

lemma mem_μsupp : n ∈ μsupp s ↔ ∃ l ∈ s, ∃ j, μ l j = n := by
  simp [μsupp]

lemma μsupp_mono (h : s ⊆ t) : μsupp s ⊆ μsupp t :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

@[simp] lemma μsupp_empty : μsupp (a := a) ∅ = ∅ := by simp [μsupp]

@[simp] lemma μsupp_union (s t : Finset (Lane a)) :
    μsupp (s ∪ t) = μsupp s ∪ μsupp t :=
  Finset.union_biUnion

lemma μsupp_singleton (l : Lane a) : μsupp {l} = Finset.univ.image (μ l) := by
  simp [μsupp]

lemma color_μsupp (h : n ∈ μsupp s) : color n = .E := by
  obtain ⟨_, -, _, rfl⟩ := mem_μsupp.mp h
  exact color_μ ..

@[simp] lemma μ_mem_μsupp : μ l j ∈ μsupp s ↔ l ∈ s := by
  simp [mem_μsupp]

@[simp] lemma ξ_notMem_μsupp (n) (s : Finset (Lane a)) : ξ n ∉ μsupp s := by
  simp [mem_μsupp]

@[simp] lemma disjoint_μsupp : Disjoint (μsupp s) (μsupp t) ↔ Disjoint s t := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h l hs ht
    exact h (μ_mem_μsupp (j := 0) |>.mpr hs) (μ_mem_μsupp.mpr ht)
  · intro h n hs ht
    obtain ⟨l, hl, j, rfl⟩ := mem_μsupp.mp hs
    exact h hl (μ_mem_μsupp.mp ht)

/-- Marker and auxiliary frames. -/
structure Frame (a : ℕ) where
  mark : Finset ℕ
  slots : Finset (Lane a)
deriving DecidableEq

namespace Frame

variable {b c d e : Frame a}

theorem ext {b c : Frame a} (hmark : b.mark = c.mark) (hslots : b.slots = c.slots) : b = c := by
  cases b with
  | mk m s =>
    cases c with
    | mk m' s' =>
      dsimp only at hmark hslots
      subst hmark
      subst hslots
      rfl

instance : SemilatticeSup (Frame a) where
  le b c := b.mark ⊆ c.mark ∧ b.slots ⊆ c.slots
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Frame.ext (le_antisymm h.1 k.1) (le_antisymm h.2 k.2)
  sup b c := ⟨b.mark ∪ c.mark, b.slots ∪ c.slots⟩
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h k := ⟨sup_le h.1 k.1, sup_le h.2 k.2⟩

instance : OrderBot (Frame a) where
  bot := ⟨∅, ∅⟩
  bot_le _ := ⟨bot_le, bot_le⟩

lemma le_iff : b ≤ c ↔ b.mark ⊆ c.mark ∧ b.slots ⊆ c.slots := Iff.rfl

@[simp] lemma mark_sup (b c : Frame a) : (b ⊔ c).mark = b.mark ∪ c.mark := rfl
@[simp] lemma slots_sup (b c : Frame a) : (b ⊔ c).slots = b.slots ∪ c.slots := rfl
@[simp] lemma mark_bot : (⊥ : Frame a).mark = ∅ := rfl
@[simp] lemma slots_bot : (⊥ : Frame a).slots = ∅ := rfl

/-- Auxiliary axes. -/
def aux (b : Frame a) := μsupp b.slots

/-- All axes. -/
def axes (b : Frame a) := b.mark ∪ b.aux

lemma mark_sub (b : Frame a) : b.mark ⊆ b.axes := Finset.subset_union_left
lemma aux_sub (b : Frame a) : b.aux ⊆ b.axes := Finset.subset_union_right

lemma aux_mono (h : b ≤ c) : b.aux ⊆ c.aux := μsupp_mono h.2
lemma axes_mono (h : b ≤ c) : b.axes ⊆ c.axes := Finset.union_subset_union h.1 (aux_mono h)

@[simp] lemma aux_mk (I s) : (mk (a := a) I s).aux = μsupp s := rfl
@[simp] lemma axes_mk (I s) : (mk (a := a) I s).axes = I ∪ μsupp s := rfl

@[simp] lemma aux_sup (b c : Frame a) : (b ⊔ c).aux = b.aux ∪ c.aux := μsupp_union ..
@[simp] lemma axes_sup (b c : Frame a) : (b ⊔ c).axes = b.axes ∪ c.axes := by
  simp only [axes, mark_sup, aux_sup]
  ac_rfl

@[simp] lemma aux_bot : (⊥ : Frame a).aux = ∅ := μsupp_empty
@[simp] lemma axes_bot : (⊥ : Frame a).axes = ∅ := by simp [axes]

@[simp] lemma μ_mem_aux : μ l j ∈ b.aux ↔ l ∈ b.slots := μ_mem_μsupp

@[simp] lemma ξ_notMem_aux (n) (b : Frame a) : ξ n ∉ b.aux := ξ_notMem_μsupp _ _

lemma color_aux (h : n ∈ b.aux) : color n = .E := color_μsupp h

/-- Frames usable in the mixed system. -/
structure Valid (b : Frame a) : Prop where
  color_mark : ∀ i ∈ b.mark, color i = .E
  disj : Disjoint b.mark b.aux

lemma Valid.color_axes (h : b.Valid) (i) (hi : i ∈ b.axes) : color i = .E :=
  (Finset.mem_union.mp hi).elim (h.color_mark i) color_aux

lemma Valid.mono (h : b.Valid) (hc : c ≤ b) : c.Valid :=
  ⟨fun i hi => h.color_mark i (hc.1 hi), h.disj.mono hc.1 (aux_mono hc)⟩

@[simp] lemma valid_mk {I} :
    (mk I s : Frame a).Valid ↔ (∀ i ∈ I, color i = .E) ∧ Disjoint I (μsupp s) :=
  ⟨fun h => ⟨h.color_mark, h.disj⟩, fun h => ⟨h.1, h.2⟩⟩

@[simp] lemma valid_bot : (⊥ : Frame a).Valid := by
  change (mk ∅ ∅).Valid
  simp

/-- Apart frames, for split tensor assertions. -/
structure Apart (b c : Frame a) : Prop where
  left : b.Valid
  right : c.Valid
  disj : Disjoint b.axes c.axes

lemma apart_iff : b.Apart c ↔ b.Valid ∧ c.Valid ∧ Disjoint b.axes c.axes :=
  ⟨fun h => ⟨h.left, h.right, h.disj⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma Apart.symm (h : b.Apart c) : c.Apart b :=
  ⟨h.right, h.left, h.disj.symm⟩

lemma Apart.mono (h : b.Apart c) (hd : d ≤ b) (he : e ≤ c) : d.Apart e :=
  ⟨h.left.mono hd, h.right.mono he, h.disj.mono (axes_mono hd) (axes_mono he)⟩

lemma Apart.mark (h : b.Apart c) : Disjoint b.mark c.mark :=
  h.disj.mono b.mark_sub c.mark_sub

lemma Apart.aux (h : b.Apart c) : Disjoint b.aux c.aux :=
  h.disj.mono b.aux_sub c.aux_sub

lemma Apart.slots (h : b.Apart c) : Disjoint b.slots c.slots :=
  disjoint_μsupp.mp h.aux

lemma Apart.valid (h : b.Apart c) : (b ⊔ c).Valid := by
  refine ⟨fun i hi =>
    (Finset.mem_union.mp hi).elim (h.left.color_mark i) (h.right.color_mark i), ?_⟩
  rw [mark_sup, aux_sup]
  exact (h.left.disj.sup_right (h.disj.mono b.mark_sub c.aux_sub)).sup_left
    ((h.disj.symm.mono c.mark_sub b.aux_sub).sup_right h.right.disj)

lemma Apart.sup_left (h : b.Apart c) (k : b.Apart d) (l : c.Apart d) :
    (b ⊔ c).Apart d :=
  ⟨h.valid, k.right, (axes_sup ..).symm ▸ k.disj.sup_left l.disj⟩

lemma Apart.sup_right (h : b.Apart c) (k : b.Apart d) (l : c.Apart d) :
    b.Apart (c ⊔ d) :=
  (l.sup_left h.symm k.symm).symm

@[simp] lemma apart_bot : b.Apart ⊥ ↔ b.Valid := by simp [apart_iff]
@[simp] lemma bot_apart : Apart ⊥ b ↔ b.Valid := by simp [apart_iff]

lemma split (b : Frame a) : mk b.mark ∅ ⊔ mk ∅ b.slots = b :=
  Frame.ext (by simp) (by simp)

lemma Valid.split (h : b.Valid) : (Frame.mk b.mark ∅).Apart (Frame.mk ∅ b.slots) := by
  simpa [apart_iff, aux] using (show (∀ i ∈ b.mark, color i = .E) ∧ Disjoint b.mark b.aux
    from ⟨h.color_mark, h.disj⟩)

/-- Frame of one marker (indexed by ξ) and one lane. -/
def unary (n : ℕ) (l : Lane a) : Frame a := ⟨{ξ n}, {l}⟩

@[simp] lemma mark_unary (n) (l : Lane a) : (unary n l).mark = {ξ n} := rfl
@[simp] lemma slots_unary (n) (l : Lane a) : (unary n l).slots = {l} := rfl

@[simp] lemma valid_unary (n) (l : Lane a) : (unary n l).Valid := by
  simp [unary]

@[simp] lemma apart_unary : (unary m l).Apart (unary n l') ↔ m ≠ n ∧ l ≠ l' := by
  simp only [apart_iff, valid_unary, true_and]
  rw [axes, axes, Finset.disjoint_union_left, Finset.disjoint_union_right,
    Finset.disjoint_union_right]
  simp [aux]

section
variable {ι : Type*} {s : Finset ι} {f : ι → Frame a}

lemma mark_finset_sup :
    (s.sup f).mark = s.biUnion fun i => (f i).mark := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s _ ih => rw [Finset.sup_insert, mark_sup, ih, Finset.biUnion_insert]

lemma slots_finset_sup :
    (s.sup f).slots = s.biUnion fun i => (f i).slots := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s _ ih => rw [Finset.sup_insert, slots_sup, ih, Finset.biUnion_insert]

lemma aux_finset_sup :
    (s.sup f).aux = s.biUnion fun i => (f i).aux := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s _ ih => rw [Finset.sup_insert, aux_sup, ih, Finset.biUnion_insert]

lemma axes_finset_sup :
    (s.sup f).axes = s.biUnion fun i => (f i).axes := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s _ ih => rw [Finset.sup_insert, axes_sup, ih, Finset.biUnion_insert]

lemma valid_finset_sup (hv : ∀ i ∈ s, (f i).Valid)
    (hd : (s : Set ι).Pairwise fun i j => (f i).Apart (f j)) : (s.sup f).Valid := by
  constructor
  · rw [mark_finset_sup]
    intro n hn
    obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp hn
    exact (hv i hi).color_mark n h
  · rw [mark_finset_sup, aux_finset_sup, Finset.disjoint_biUnion_left]
    intro i hi
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    by_cases he : i = j
    · subst j; exact (hv i hi).disj
    exact (hd hi hj he).disj.mono (f i).mark_sub (f j).aux_sub

lemma apart_finset_sup (hb : b.Valid) (hv : ∀ i ∈ s, b.Apart (f i))
    (hd : (s : Set ι).Pairwise fun i j => (f i).Apart (f j)) : b.Apart (s.sup f) := by
  refine ⟨hb, valid_finset_sup (fun i hi => (hv i hi).right) hd, ?_⟩
  rw [axes_finset_sup, Finset.disjoint_biUnion_right]
  exact fun i hi => (hv i hi).disj

end

end Frame

end Mix

/-! ### C13 mixed domains and marks (C13/MixedDefs.lean) -/

namespace C13

/-- Mixed domains on marker set m and unrestricted set u. -/
def mixedDom (m u : Finset ℕ) (tail : HMat ℕ) : Set (HMat ℕ) :=
  {W | W.Width (m ∪ u) ∧ (W - tail).PosDefOn m}

theorem mem_mixedDom {m u : Finset ℕ} {tail W : HMat ℕ} :
    W ∈ mixedDom m u tail ↔ W.Width (m ∪ u) ∧ (W - tail).PosDefOn m := Iff.rfl

variable {ι : Type*} [Fintype ι]

/-- A diagonal collection of widths. -/
def diagWidth (y : ι → ℕ) (a : ι → ℚ) : HMat ℕ :=
  ∑ i, a i • (QMat.unitRow (y i)).sq

/-- The same width collection with centers t, pairing each marker y with
an auxiliary mark r. -/
def centerWidth (y r : ι → ℕ) (a t : ι → ℚ) : HMat ℕ :=
  ∑ i, a i • (QMat.unitRow (y i) - t i • QMat.unitRow (r i)).sq

@[simp] theorem centerWidth_zero (y r : ι → ℕ) (a : ι → ℚ) :
    centerWidth y r a 0 = diagWidth y a := by simp [centerWidth, diagWidth]

/-- Coordinate names for the simultaneous translation. -/
structure Marks (d : ℕ) where
  Y : Fin d → ℕ
  Z : Fin d → ℕ
  vl : ℕ
  mu : Fin d → Fin 4 → ℕ

namespace Marks

variable {d : ℕ} (M : Marks d)

/-- Distinguished elements of the reference quartets. -/
def vr (i : Fin d) : ℕ := M.mu i 0

def Ys : Finset ℕ := Finset.univ.image M.Y
def Zs : Finset ℕ := Finset.univ.image M.Z
def refs : Finset ℕ := Finset.univ.image (Function.uncurry M.mu)
def markers : Finset ℕ := M.Ys ∪ M.Zs
def free : Finset ℕ := {M.vl} ∪ M.refs
def all : Finset ℕ := M.markers ∪ M.free

/-- Distinct marks of color E. -/
structure Valid : Prop where
  y : Function.Injective M.Y
  z : Function.Injective M.Z
  yz : Disjoint M.Ys M.Zs
  mu : Function.Injective (Function.uncurry M.mu)
  notMem : M.vl ∉ M.refs
  disjoint : Disjoint M.markers M.free
  color : ∀ j ∈ M.all, color j = .E

def diag (a w : Fin d → ℚ) : HMat ℕ :=
  diagWidth M.Y a + diagWidth M.Z w

def center (a w t : Fin d → ℚ) : HMat ℕ :=
  centerWidth M.Y (fun _ => M.vl) a t + centerWidth M.Z M.vr w t

@[simp] theorem center_zero (a w : Fin d → ℚ) :
    M.center a w 0 = M.diag a w := by simp [center, diag]

def tail (ta tw : ℚ) : HMat ℕ := M.diag (fun _ => ta) (fun _ => tw)

def dom (ta tw : ℚ) : Set (HMat ℕ) :=
  mixedDom M.markers M.free (M.tail ta tw)

end Marks

end C13

/-! ### Mix frame domains (Mix/Defs.lean:29-56) -/

namespace Mix
namespace Frame

variable {a : ℕ} {b c : Frame a} {Q : HMat ℕ}

/-- The domain of the mixed horizontal system. -/
structure OK (b : Frame a) (Q : HMat ℕ) : Prop where
  valid : b.Valid
  width : Q.Width b.axes
  pd : Q.PosDefOn b.mark

def dom (b : Frame a) := Conjectures.Bsd.SeedC10C13.C13.mixedDom b.mark b.aux 0

lemma mem_dom : Q ∈ b.dom ↔ Q.Width b.axes ∧ Q.PosDefOn b.mark := by
  simp only [dom, Conjectures.Bsd.SeedC10C13.C13.mem_mixedDom, sub_zero, axes]

lemma ok_iff : b.OK Q ↔ b.Valid ∧ Q ∈ b.dom := by
  rw [mem_dom]
  exact ⟨fun h => ⟨h.valid, h.width, h.pd⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma OK.dom (h : b.OK Q) : Q ∈ b.dom := (ok_iff.mp h).2
lemma OK.on (h : b.OK Q) : Q.On b.axes := h.width.on
lemma OK.allowed (h : b.OK Q) : Q.Allowed := h.width.allowed

def colors (b : Frame a) : Set ℝ := Nat.cast '' b.axes

lemma Apart.colors (h : b.Apart c) : Disjoint b.colors c.colors := by
  rw [Set.disjoint_left]
  rintro x ⟨m, hm, rfl⟩ ⟨n, hn, he⟩
  have hmn : n = m := by exact_mod_cast he
  subst hmn
  exact Finset.disjoint_left.mp h.disj hm hn

end Frame
end Mix

end Conjectures.Bsd.SeedC10C13

