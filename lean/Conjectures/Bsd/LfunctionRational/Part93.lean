import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part91
import Conjectures.Bsd.LfunctionRational.Part92
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Integral -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

private def closedUnitBall (X : Type) [NormedCommRing X] [NormOneClass X] [IsUltrametricDist X] :
          Subring X where
        carrier := {x | ‖x‖ ≤ 1}
        zero_mem' := by simp
        one_mem' := by simp
        neg_mem' := by intro; simp
  /- -/ add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
        mul_mem' hx hy := (norm_mul_le _ _).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy)

def Spot.int (v : Spot K r) : Subring v.F :=
  match r, v with
  | none, _ => ⊤
  | some _, _ => closedUnitBall _

def B.int (K : Type) [Field K] [NumberField K] (r : Row) : Subring (B K r) :=
  match r with
  | none => ⊤
  | some _ => closedUnitBall _

@[simp] lemma Spot.mem_int {v : Spot K (some p)} {x : v.F} : x ∈ v.int ↔ ‖x‖ ≤ 1 := by rfl
@[simp] lemma B.mem_int {x : B K (some p)} : x ∈ B.int K (some p) ↔ ‖x‖ ≤ 1 := by rfl

@[simp] lemma Spot.int_none (v : Spot K none) : v.int = ⊤ := by rfl
@[simp] lemma B.int_none : B.int K none = ⊤ := by rfl

lemma cofinite_row {P : Row → Prop} :
    (∀ᶠ r in cofinite, P r) ↔ ∀ᶠ p in cofinite, P (some p) := by
  refine ⟨(Function.Injective.tendsto_cofinite (Option.some_injective _)).eventually, fun h => ?_⟩
  rw [eventually_cofinite] at *
  exact ((h.image some).insert none).subset (by rintro (_|p) h <;> simp; exact h)

lemma cofinite_large (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val := by
  have h := (Subtype.val_injective (p:=Nat.Prime)).tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h
  exact h.eventually (eventually_gt_atTop n)

lemma norm_rat_late (q : ℚ) : ∀ᶠ p : Nat.Primes in cofinite, ‖(q : ℚ_[p])‖ ≤ 1 := by
  filter_upwards [cofinite_large q.den] with p hp
  rw [Rat.cast_def, norm_div, Padic.norm_natCast_eq_one_iff.mpr
    (p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt q.den_pos hp)), div_one]
  exact IsUltrametricDist.norm_intCast_le_one _ _

namespace B

lemma diag_late (x : K) : ∀ᶠ r in cofinite, diag r x ∈ int K r := by
  rw [cofinite_row]
  let I := Fin (Module.finrank ℚ K)
  have : Nonempty I := Fin.pos_iff_nonempty.mp Module.finrank_pos
  let b : Module.Basis I ℚ K := Module.finBasis ℚ K
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    norm_rat_late ((b.repr (x*b i)) j)] with p hp
  rw [mem_int, norm_le_iff]
  intro a
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖diag (some p) (b i) a‖) Finset.univ_nonempty
  have h : 0 < ‖diag (some p) (b i) a‖ := norm_pos_iff.mpr
    ((map_ne_zero ((eval _ a).comp (diag (some p)))).mpr (b.ne_zero i))
  apply le_of_mul_le_mul_right _ h
  rw [one_mul, ← norm_mul, ← mul_apply, ← map_mul]
  conv_lhs =>
    rw [← b.sum_repr (x*b i), map_sum, sum_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro j hj
  rw [diag_qsmul, smul_apply_some, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hp i j)).trans (hi j hj)

lemma int_ball : (int K (some p) : Set (B K (some p))) = Metric.closedBall 0 1 := by
  ext; simp [Metric.mem_closedBall]

lemma int_compact : IsCompact (int K (some p) : Set (B K (some p))) := by
  rw [int_ball]; exact isCompact_closedBall _ _

lemma int_open : IsOpen (int K r : Set (B K r)) := by
  cases r
  · simp
  rw [int_ball]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

lemma int_iff {x : B K r} :
    x ∈ int K r ↔ ∀ v : Spot K r, v.read x ∈ v.int := by
  cases r <;> simp [norm_le_spots]

lemma map_int (f : K →+* L) {x : B K r} : map r f x ∈ int L r ↔ x ∈ int K r := by
  cases r <;> simp

end B

lemma Spot.int_ball (v : Spot K (some p)) : (v.int : Set v.F) = Metric.closedBall 0 1 := by
  ext; simp [Metric.mem_closedBall]

lemma Spot.int_compact (v : Spot K (some p)) : IsCompact (v.int : Set v.F) := by
  rw [int_ball]; exact isCompact_closedBall _ _

lemma Spot.int_open (v : Spot K r) : IsOpen (v.int : Set v.F) := by
  cases r
  · simp
  rw [int_ball]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Ade -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

open scoped RestrictedProduct

private abbrev package (K : Type) [Field K] [NumberField K] :=
  Πʳ r : Row, [B K r, B.int K r]

def Ade (K : Type) [Field K] [NumberField K] : Type := package K

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

namespace Ade

def ap (x : Ade K) : ∀ r, B K r := x.1

instance : CoeFun (Ade K) (fun _ => ∀ r, B K r) := ⟨ap⟩

lemma ext {x y : Ade K} (h : ∀ r, x r = y r) : x = y := Subtype.ext (funext h)
lemma late (x : Ade K) : ∀ᶠ r in cofinite, x r ∈ B.int K r := x.2

def mk (x : ∀ r, B K r) (h : ∀ᶠ r in cofinite, x r ∈ B.int K r) : Ade K := ⟨x,h⟩

@[simp] lemma mk_apply (x : ∀ r, B K r) (h) (r) : mk x h r = x r := by rfl

instance : CommRing (Ade K) := inferInstanceAs (CommRing (package K))
instance : TopologicalSpace (Ade K) := inferInstanceAs (TopologicalSpace (package K))

private local instance op : Fact (∀ r, IsOpen (B.int K r : Set (B K r))) :=
  ⟨fun _ => B.int_open⟩

instance : IsTopologicalRing (Ade K) := by
  change IsTopologicalRing (package K); infer_instance
instance : T2Space (Ade K) := by
  change T2Space (package K); infer_instance

section
variable (x y : Ade K) (r : Row)

@[simp] lemma zero_apply : (0:Ade K) r = 0 := by rfl
@[simp] lemma one_apply : (1:Ade K) r = 1 := by rfl
@[simp] lemma add_apply : (x+y) r = x r + y r := by rfl
@[simp] lemma sub_apply : (x-y) r = x r - y r := by rfl
@[simp] lemma neg_apply : (-x) r = -x r := by rfl
@[simp] lemma mul_apply : (x*y) r = x r * y r := by rfl

def get : Ade K →+* B K r where
  toFun x := x r
  map_zero' := zero_apply r
  map_one' := one_apply r
  map_add' _ _ := add_apply ..
  map_mul' _ _ := mul_apply ..

@[simp] lemma get_apply : get r x = x r := rfl

@[simp] lemma natCast_apply (n : ℕ) : (n : Ade K) r = n := map_natCast (get r) n
@[simp] lemma intCast_apply (n : ℤ) : (n : Ade K) r = n := map_intCast (get r) n
@[simp] lemma ofNat_apply (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Ade K) r = ofNat(n) :=
  natCast_apply r n
@[simp] lemma pow_apply (n : ℕ) : (x^n) r = (x r)^n := map_pow (get r) _ _

lemma continuous_ap : Continuous (fun x : Ade K => x r) :=
  RestrictedProduct.continuous_eval _

lemma continuous_get : Continuous (get r (K:=K)) := continuous_ap r

end

instance : Nontrivial (Ade K) := (get none).domain_nontrivial
instance : CharZero (Ade K) := (get none).charZero

lemma tail_open (S : Set Row) :
    IsOpen {x : Ade K | ∀ r ∈ S, x r ∈ B.int K r} :=
  RestrictedProduct.isOpen_forall_imp_mem (fun _ => B.int_open)

lemma tendsto {ι : Type*} {l : Filter ι} {x : Ade K} {f : ι → Ade K} :
    Tendsto f l (𝓝 x) ↔
      (∀ r, Tendsto (fun i => f i r) l (𝓝 (x r))) ∧
      ∀ᶠ ir in l ×ˢ cofinite, f ir.1 ir.2 ∈ B.int K ir.2 := by
  let C := {r | x r ∈ B.int K r}
  have hC : C ∈ cofinite := x.late
  constructor
  · intro h
    exact ⟨fun r => ((continuous_ap r).tendsto x).comp h, mem_prod_iff.mpr
      ⟨_, h ((tail_open C).mem_nhds (fun _ => id)), C, hC, fun ir hir => hir.1 _ hir.2⟩⟩
  rintro ⟨h,hf⟩
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp hf
  let X := Πʳ r : Row, [B K r, B.int K r]_[𝓟 (C ∩ t)]
  let y : X := ⟨x.ap, eventually_principal.mpr (fun _ h => h.1)⟩
  let F (i : ι) : X := if hi : i ∈ s then
    ⟨(f i).ap, eventually_principal.mpr (fun r hr => hst (a:=(i,r)) ⟨hi,hr.2⟩)⟩ else y
  have h' : Tendsto F l (𝓝 y) := by
    rw [RestrictedProduct.isEmbedding_coe_of_principal.tendsto_nhds_iff, tendsto_pi_nhds]
    intro r
    refine (h r).congr' (eventually_mem_set.mpr hs |>.mono fun i hi => ?_)
    simp [F, hi]
  refine (((RestrictedProduct.continuous_inclusion
    (le_principal_iff.mpr (inter_mem hC ht))).tendsto y).comp h').congr' ?_
  filter_upwards [hs] with i hi
  rw [Function.comp_apply, show F i = _ from dite_eq_left hi]
  rfl

lemma compact_box (s : ∀ r, Set (B K r)) (hs : ∀ r, IsCompact (s r))
    (he : ∀ᶠ r in cofinite, ∀ x ∈ s r, x ∈ B.int K r) :
    IsCompact {x : Ade K | ∀ r, x r ∈ s r} := by
  have hh (r) : CompactSpace (s r) := isCompact_iff_compactSpace.mp (hs r)
  let f (z : ∀ r, s r) : Ade K :=
    mk (fun r => z r) (he.mono fun r h => h _ (z r).property)
  have hf : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ => tendsto.mpr
      ⟨fun r => (continuous_subtype_val.comp (continuous_apply r)).tendsto _,
        (tendsto_snd.eventually he).mono fun qr h => h _ (qr.1 qr.2).property⟩
  convert isCompact_range hf using 1
  ext x
  exact ⟨fun h => ⟨fun r => ⟨_, h r⟩, rfl⟩, by rintro ⟨z,rfl⟩; exact fun r => (z r).property⟩

end Ade

lemma eventually_all_cofinite
    {X I : Type*} {l : Filter X} {P : X → I → Prop}
    (h : ∀ i, ∀ᶠ x in l, P x i)
    (he : ∀ᶠ xi in l ×ˢ cofinite, P xi.1 xi.2) : ∀ᶠ x in l, ∀ i, P x i := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp he
  filter_upwards [hs, (eventually_all_finite (show tᶜ.Finite from ht)).mpr (fun i _ => h i)]
    with x hx hx' i
  by_cases hi : i ∈ t
  · exact hst (a:=(x,i)) ⟨hx,hi⟩
  exact hx' i hi

namespace Ade

lemma open_box (s : ∀ r, Set (B K r)) (hs : ∀ r, IsOpen (s r))
    (he : ∀ᶠ r in cofinite, ∀ x ∈ B.int K r, x ∈ s r) :
    IsOpen {x : Ade K | ∀ r, x r ∈ s r} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨h,hf⟩ := tendsto.mp (tendsto_id (α:=Ade K) (x:=𝓝 x))
  exact eventually_all_cofinite (l:=𝓝 x) (P:=fun x r => x r ∈ s r)
    (fun r => h r ((hs r).mem_nhds (hx r)))
    ((hf.and (tendsto_snd.eventually he)).mono fun _ h => h.2 _ h.1)

instance : WeaklyLocallyCompactSpace (Ade K) :=
  RestrictedProduct.weaklyLocallyCompactSpace_of_cofinite (fun _ => B.int_open)
    (cofinite_row.mpr (Eventually.of_forall fun _ => B.int_compact))

instance : LocallyCompactSpace (Ade K) := by infer_instance

open TopologicalSpace

lemma tail_embedding {s : Set (Ade K)} (h : ∀ᶠ r in cofinite, ∀ x ∈ s, x r ∈ B.int K r) :
    IsEmbedding (fun x : s => x.val.ap) := by
  refine ⟨isInducing_iff_nhds.mpr (fun x => ?_), fun _ _ h => Subtype.ext (ext (congrFun h))⟩
  refine le_antisymm (map_le_iff_le_comap.mp ?_) ?_
  · exact tendsto_pi_nhds.mpr fun r => ((continuous_ap r).comp continuous_subtype_val).tendsto x
  · rw [← tendsto_id', tendsto_subtype_rng]
    exact tendsto.mpr ⟨tendsto_pi_nhds.mp tendsto_comap,
      (tendsto_snd.eventually h).mono fun xr h => h _ xr.1.property⟩

instance : SecondCountableTopology (Ade K) := by
  let U (s : Finset Row) := {x : Ade K | ∀ r ∈ (s : Set Row)ᶜ, x r ∈ B.int K r}
  have h (s : Finset Row) : SecondCountableTopology (U s) :=
    (tail_embedding (s:=U s) ((eventually_mem_set.mpr (show (s : Set Row)ᶜ ∈ cofinite by simp)).mono
      (fun _ hr _ hx => hx _ hr))).secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U:=U) (fun s => tail_open _) ?_
  refine Set.eq_univ_of_forall fun x => ?_
  have h := eventually_cofinite.mp x.late
  exact Set.mem_iUnion.mpr ⟨h.toFinset, fun r hr => by simpa using hr⟩

instance : MeasurableSpace (Ade K) := borel _
instance : BorelSpace (Ade K) := ⟨rfl⟩

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Ade K) (r : Row) :
    (∑ i ∈ s, f i) r = ∑ i ∈ s, f i r := map_sum (get r) _ _
@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Ade K) (r : Row) :
    (∏ i ∈ s, f i) r = ∏ i ∈ s, f i r := map_prod (get r) _ _

def diag : K →+* Ade K where
  toFun x := mk (fun r => B.diag r x) (B.diag_late x)
  map_zero' := by apply ext; intro r; simp
  map_one' := by apply ext; intro r; simp
  map_add' _ _ := by apply ext; intro r; simp
  map_mul' _ _ := by apply ext; intro r; simp

@[simp] lemma diag_apply (x : K) (r : Row) : diag x r = B.diag r x := by rfl

variable (f : K →+* L)

def map : Ade K →+* Ade L where
  toFun x := mk (fun r => B.map r f (x r)) (x.late.mono fun r => (B.map_int f).mpr)
  map_zero' := by apply ext; intro r; simp
  map_one' := by apply ext; intro r; simp
  map_add' _ _ := by apply ext; intro r; simp
  map_mul' _ _ := by apply ext; intro r; simp

@[simp] lemma map_apply (x : Ade K) (r : Row) : map f x r = B.map r f (x r) := by rfl
@[simp] lemma map_diag (x : K) : map f (diag x) = diag (f x) := ext (by simp)

lemma embedding_map : IsEmbedding (map f) := by
  constructor
  · refine isInducing_iff_nhds.mpr fun x => le_antisymm (map_le_iff_le_comap.mp ?_) ?_
    · obtain ⟨h,h'⟩ := tendsto.mp (tendsto_id (x:=𝓝 x))
      exact tendsto.mpr ⟨fun r => ((B.continuous_map r f).tendsto _).comp (h _),
        h'.mono fun _ => (B.map_int f).mpr⟩
    · obtain ⟨h,h'⟩ := tendsto.mp (show Tendsto (map f) _ (𝓝 (map f x)) from tendsto_comap)
      rw [← tendsto_id']
      exact tendsto.mpr ⟨fun r => (B.map_isometry r f).isEmbedding.tendsto_nhds_iff.mpr (h r),
        h'.mono fun _ => (B.map_int f).mp⟩
  · exact fun x y h => ext fun r => (B.map_isometry r f).injective (congrArg (·.ap r) h)

lemma continuous_map : Continuous (map f) := (embedding_map f).continuous
end Ade
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Dispatch -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
namespace Ade

lemma compact_late {s : Set (Ade K)} (h : IsCompact s) :
    ∀ᶠ r in cofinite, ∀ x ∈ s, x r ∈ B.int K r := by
  have hp : ∀ᶠ xr in 𝓝ˢ s ×ˢ cofinite, xr.1 xr.2 ∈ B.int K xr.2 :=
    h.mem_nhdsSet_prod_of_forall (fun x _ => (tendsto.mp (tendsto_id (x:=𝓝 x))).2)
  obtain ⟨u,hu,t,ht,hut⟩ := mem_prod_iff.mp hp
  exact mem_of_superset ht fun r hr x hx => hut (a:=(x,r)) ⟨subset_of_mem_nhdsSet hu hx,hr⟩

lemma precompact {s : Set (Ade K)}
    (h : ∀ r, IsCompact (closure (get r '' s)))
    (he : ∀ᶠ r in cofinite, ∀ x ∈ s, x r ∈ B.int K r) :
    IsCompact (closure s) := by
  have hp := compact_box _ h (by
    rw [cofinite_row] at he ⊢
    exact he.mono fun p hp => closure_minimal (Set.image_subset_iff.mpr hp)
      B.int_compact.isClosed)
  exact hp.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx _ => subset_closure ⟨x,hx,rfl⟩) hp.isClosed)
def send (r : Row) : B K r →ₙ+* Ade K where
  toFun x := mk (Pi.single r x)
    ((eventually_cofinite_ne r).mono fun _ h => by rw [Pi.single_eq_of_ne h]; exact zero_mem _)
  map_zero' := ext (by simp)
  map_add' _ _ := ext (by simp [Pi.single_add])
  map_mul' _ _ := ext (by simp [Pi.single_mul])

private lemma send_eq (x : B K r) (q : Row) :
    send r x q = Pi.single r x q := mk_apply _ _ _

@[simp] lemma send_apply (x : B K r) : send r x r = x := by simp [send_eq]
lemma send_apply_of_ne {q : Row} (h : q ≠ r) (x : B K r) :
    send r x q = 0 := by rw [send_eq, Pi.single_eq_of_ne h]

def post (r : Row) : B K r →* Ade K where
  toFun x := mk (Pi.mulSingle r x)
    ((eventually_cofinite_ne r).mono fun _ h => by rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _)
  map_one' := ext (by simp)
  map_mul' _ _ := ext (by simp [Pi.mulSingle_mul])

private lemma post_eq' (x : B K r) (q : Row) :
    post r x q = Pi.mulSingle r x q := by simp [post]

@[simp] lemma post_apply (x : B K r) : post r x r = x := by simp [post_eq']
lemma post_apply_of_ne {q : Row} (h : q ≠ r) (x : B K r) :
    post r x q = 1 := by rw [post_eq', Pi.mulSingle_eq_of_ne h]

lemma continuous_send (r : Row) : Continuous (send r (K:=K)) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto.mpr ⟨fun q => ?_, ?_⟩
  · by_cases h : q = r
    · subst q; simp only [send_apply]; exact tendsto_id
    simp [send_apply_of_ne h]
  · filter_upwards [tendsto_snd.eventually (eventually_cofinite_ne r)] with i h
    rw [send_apply_of_ne h]
    exact zero_mem _

lemma post_eq (x : B K r) : post r x = send r x + 1 - send r 1 := by
  refine ext fun q => ?_
  by_cases h : q = r
  · subst q; simp
  · simp [post_apply_of_ne h, send_apply_of_ne h]

lemma continuous_post (r : Row) : Continuous (post r (K:=K)) := by
  rw [show (post r : B K r → Ade K) = _ from funext post_eq]
  exact ((continuous_send r).add continuous_const).sub continuous_const

end Ade

structure Place (K : Type) [Field K] [NumberField K] where
  row : Row
  spot : Spot K row

abbrev Spot.place (v : Spot K r) : Place K := ⟨r,v⟩

namespace Place

variable (v : Place K)
abbrev F := v.spot.F
abbrev deg := v.spot.deg
abbrev int := v.spot.int

def under (f : K →+* L) (w : Place L) : Place K :=
  (w.spot.under f).place

def read : Ade K →+* v.F := v.spot.read.comp (Ade.get v.row)
def send : v.F →ₙ+* Ade K := (Ade.send v.row).comp v.spot.send
def post : v.F →* Ade K := (Ade.post v.row).comp v.spot.post

lemma read_def (x : Ade K) : v.read x = v.spot.read (x v.row) := by rfl
lemma send_def (x : v.F) : v.send x = Ade.send v.row (v.spot.send x) := by rfl
lemma post_def (x : v.F) : v.post x = Ade.post v.row (v.spot.post x) := by rfl

lemma continuous_read : Continuous v.read :=
  v.spot.continuous_read.comp (Ade.continuous_get _)
lemma continuous_send : Continuous v.send :=
  (Ade.continuous_send _).comp v.spot.continuous_send
lemma continuous_post : Continuous v.post :=
  (Ade.continuous_post _).comp v.spot.continuous_post

@[simp] lemma read_send (x : v.F) : v.read (v.send x) = x := by simp [read_def, send_def]
@[simp] lemma read_post (x : v.F) : v.read (v.post x) = x := by simp [read_def, post_def]

@[simp] lemma read_diag (x : K) : v.read (Ade.diag x) = v.spot.diag x := by simp [read_def]

variable {v}
lemma read_send_of_ne {w : Place K} (h : w ≠ v) (x : v.F) : w.read (v.send x) = 0 := by
  rcases v with ⟨r,v⟩
  rcases w with ⟨s,w⟩
  change w.read (Ade.send r (v.send x) s) = 0
  by_cases e : s = r
  · subst s
    rw [Ade.send_apply]
    exact Spot.read_send_of_ne (by simpa using h) _
  rw [Ade.send_apply_of_ne e, map_zero]
lemma read_post_of_ne {w : Place K} (h : w ≠ v) (x : v.F) : w.read (v.post x) = 1 := by
  rcases v with ⟨r,v⟩
  rcases w with ⟨s,w⟩
  change w.read (Ade.post r (v.post x) s) = 1
  by_cases e : s = r
  · subst s
    rw [Ade.post_apply]
    exact Spot.read_post_of_ne (by simpa using h) _
  rw [Ade.post_apply_of_ne e, map_one]

@[simp] lemma row_place (v : Spot K r) : v.place.row = r := rfl
@[simp] lemma spot_place (v : Spot K r) : v.place.spot = v := rfl
@[simp] lemma spot_eta (v : Place K) : v.spot.place = v := rfl

def equiv : Place K ≃ (Σ r, Spot K r) where
  toFun v := ⟨v.row,v.spot⟩
  invFun s := s.2.place
  left_inv _ := rfl
  right_inv _ := rfl

instance : Countable (Place K) := equiv.injective.countable

lemma cofinite_iff {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ r in cofinite, ∀ v : Spot K r, P v.place := by
  rw [eventually_cofinite, eventually_cofinite]
  constructor
  · intro h
    refine (h.image row).subset ?_
    intro r hr
    obtain ⟨v,hv⟩ := not_forall.mp hr
    exact ⟨v.place,hv,rfl⟩
  · intro h
    refine (h.biUnion (fun r _ => Set.finite_range (Spot.place (K:=K) (r:=r)))).subset ?_
    intro v hv
    refine Set.mem_biUnion (show v.row ∈ _ from fun h => hv (h v.spot)) ?_
    exact ⟨v.spot,rfl⟩

end Place

namespace Ade
lemma late_place (x : Ade K) : ∀ᶠ v : Place K in cofinite, v.read x ∈ v.int :=
  Place.cofinite_iff.mpr (x.late.mono fun _ => B.int_iff.mp)
lemma ext_place {x y : Ade K} (h : ∀ v : Place K, v.read x = v.read y) : x = y :=
  ext fun _ => B.ext_spot (fun v => h v.place)

lemma mk_place (x : ∀ v : Place K, v.F) (h : ∀ᶠ v in cofinite, x v ∈ v.int) :
    ∃ y : Ade K, ∀ v, v.read y = x v := by
  choose X hX using fun r => B.spot_surjective (r:=r) (fun v => x v.place)
  refine ⟨mk X ((Place.cofinite_iff.mp h).mono fun r hr =>
    B.int_iff.mpr fun v => by rw [hX]; exact hr v), fun v => ?_⟩
  rw [Place.read_def, mk_apply, hX]

lemma compact_late_place {s : Set (Ade K)} (h : IsCompact s) :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ s, v.read x ∈ v.int :=
  Place.cofinite_iff.mpr ((compact_late h).mono fun _ h v x hx => B.int_iff.mp (h x hx) v)

end Ade

lemma Place.prod_cofinite_iff {ι : Type*} {l : Filter ι} {P : ι × Place K → Prop} :
    (∀ᶠ iv in l ×ˢ cofinite, P iv) ↔
      ∀ᶠ ir in l ×ˢ cofinite, ∀ v : Spot K ir.2, P (ir.1,v.place) := by
  rw [eventually_prod_iff, eventually_prod_iff]
  constructor
  · rintro ⟨_,hi,_,hv,hp⟩
    exact ⟨_, hi, _, Place.cofinite_iff.mp hv, fun {_} a {_} b v => hp a (b v)⟩
  · rintro ⟨_,hi,q,hr,hp⟩
    exact ⟨_, hi, fun v => q v.row, Place.cofinite_iff.mpr (hr.mono fun _ h _ => h),
      fun {_} a {v} b => hp a b v.spot⟩

namespace Ade

lemma tendsto_place {ι : Type*} {l : Filter ι} {x : Ade K} {f : ι → Ade K} :
    Tendsto f l (𝓝 x) ↔
      (∀ v : Place K, Tendsto (fun i => v.read (f i)) l (𝓝 (v.read x))) ∧
      ∀ᶠ iv : ι × Place K in l ×ˢ cofinite, iv.2.read (f iv.1) ∈ iv.2.int := by
  rw [tendsto, Place.prod_cofinite_iff]
  simp only [B.tendsto_spot, B.int_iff]
  exact and_congr_left' ⟨fun h v => h _ v.spot, fun h _ v => h v.place⟩

lemma compact_place_box (s : ∀ v : Place K, Set v.F) (hs : ∀ v, IsCompact (s v))
    (he : ∀ᶠ v in cofinite, ∀ x ∈ s v, x ∈ v.int) :
    IsCompact {x : Ade K | ∀ v : Place K, v.read x ∈ s v} := by
  have hc (v) : CompactSpace (s v) := isCompact_iff_compactSpace.mp (hs v)
  choose f hf using fun x : ∀ v, s v =>
    mk_place (fun v => x v) (he.mono fun v h => h _ (x v).property)
  have hh : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => tendsto_place.mpr ?_
    simp only [hf]
    exact ⟨fun v => (continuous_subtype_val.comp (continuous_apply v)).tendsto x,
      (tendsto_snd.eventually he).mono fun iv h => h _ (iv.1 iv.2).property⟩
  convert isCompact_range hh using 1
  ext x
  exact ⟨fun h => ⟨fun v => ⟨_, h v⟩, ext_place (fun v => hf _ v)⟩,
    by rintro ⟨z,rfl⟩ v; rw [hf]; exact (z v).property⟩

lemma open_place_box (s : ∀ v : Place K, Set v.F) (hs : ∀ v, IsOpen (s v))
    (he : ∀ᶠ v in cofinite, ∀ x ∈ v.int, x ∈ s v) :
    IsOpen {x : Ade K | ∀ v : Place K, v.read x ∈ s v} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨h,hf⟩ := tendsto_place.mp (tendsto_id (x:=𝓝 x))
  exact eventually_all_cofinite (l:=𝓝 x) (P:=fun x (v:Place K) => v.read x ∈ s v)
    (fun v => h v ((hs v).mem_nhds (hx v)))
    ((hf.and (tendsto_snd.eventually he)).mono fun _ h => h.2 _ h.1)

lemma precompact_place {s : Set (Ade K)}
    (h : ∀ v : Place K, IsCompact (closure (v.read '' s)))
    (he : ∀ᶠ v : Place K in cofinite, ∀ x ∈ s, v.read x ∈ v.int) :
    IsCompact (closure s) := by
  have hp := compact_place_box _ h (by
    rw [Place.cofinite_iff, cofinite_row] at he ⊢
    exact he.mono fun p h v => closure_minimal (Set.image_subset_iff.mpr (h v))
      v.int_compact.isClosed)
  exact hp.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx _ => subset_closure ⟨x,hx,rfl⟩) hp.isClosed)
end Ade
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Signal -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

structure Good (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : Prop where
  large : Module.finrank ℚ K < p.val
  fixed : ∀ g ∈ inertia p, ∀ a : Emb K, loc p g • a = a

abbrev B.diagU (r : Row) : Kˣ →* (B K r)ˣ := Units.map (B.diag r).toMonoidHom
abbrev B.mapU (r : Row) (f : K →+* L) : (B K r)ˣ →* (B L r)ˣ :=
  Units.map (B.map r f).toMonoidHom

abbrev Ade.diagU : Kˣ →* (Ade K)ˣ := Units.map Ade.diag.toMonoidHom
abbrev Ade.getU (r : Row) : (Ade K)ˣ →* (B K r)ˣ := Units.map (Ade.get r).toMonoidHom
abbrev Ade.postU (r : Row) : (B K r)ˣ →* (Ade K)ˣ := Units.map (Ade.post r)
abbrev Ade.mapU (f : K →+* L) : (Ade K)ˣ →* (Ade L)ˣ := Units.map (Ade.map f).toMonoidHom

abbrev Place.readU (v : Place K) := Units.map v.read.toMonoidHom
abbrev Place.postU (v : Place K) := Units.map v.post

namespace Spot

abbrev diagU (v : Spot K r) := Units.map v.diag.toMonoidHom
abbrev readU (v : Spot K r) := Units.map v.read.toMonoidHom
abbrev postU (v : Spot K r) := Units.map v.post
abbrev mapU {v : Spot K r} {w : Spot L r} (f : K →+* L) (h : w.under f = v) :=
  Units.map (map f h).toMonoidHom

def mass (v : Spot K r) (x : v.F) : ℝ := ‖x‖ ^ v.deg

variable (v : Spot K (some p))

def size : ℕ := p.val ^ v.deg

def pi : v.Fˣ := Units.mk0 p.val (Nat.cast_ne_zero.mpr p.prop.ne_zero)

@[simp] lemma coe_pi : (v.pi : v.F) = p.val := by rfl

def P : (Ade K)ˣ := v.place.postU v.pi

end Spot

def B.mass (x : B K r) : ℝ :=
  ∏ a : Emb K, ‖x a‖

def Ade.mass (x : (Ade K)ˣ) : ℝ :=
  ∏ᶠ r : Row, (x.val r).mass

def Ade.dial (K : Type) [Field K] [NumberField K] (t : ℝ) : (Ade K)ˣ :=
  Ade.postU none (Units.map (algebraMap ℝ (B K none)).toMonoidHom
    (Units.mk0 (Real.exp t) (Real.exp_ne_zero _)))


structure Flight (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] where
  d : ℕ
  prime : d.Prime
  i : F →+* E
  σ : E ≃+* E
  order : orderOf σ = d
  fixed : ∀ x, σ x = x ↔ ∃ y, i y = x

namespace Flight

variable (t : Flight K L)
abbrev job : L →+* L := t.σ.toRingHom


def Split (v : Spot K r) : Prop :=
  ∃ w : Spot L r, w.under t.i = v ∧ w.under t.job ≠ w

def stretch (v : Spot K r) : ℕ := if t.Split v then 1 else t.d

end Flight
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Routes -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

abbrev B.diagG (r : Row) : GL2 K →* GL2 (B K r) := GL2.map (B.diag r)
abbrev B.mapG (r : Row) (f : K →+* L) := GL2.map (B.map r f)

abbrev Ade.diagG : GL2 K →* GL2 (Ade K) := GL2.map Ade.diag
abbrev Ade.getG (r : Row) : GL2 (Ade K) →* GL2 (B K r) := GL2.map (Ade.get r)
abbrev Ade.mapG (f : K →+* L) := GL2.map (Ade.map f)

abbrev Spot.diagG (v : Spot K r) := GL2.map v.diag
abbrev Spot.readG (v : Spot K r) := GL2.map v.read
abbrev Place.readG (v : Place K) := GL2.map v.read
abbrev Spot.mapG {v : Spot K r} {w : Spot L r} (f : K →+* L) (h : w.under f = v) :=
  GL2.map (Spot.map f h)

namespace Ade

def postG (r : Row) : GL2 (B K r) →* GL2 (Ade K) :=
  GL.slot (send r) (post r) post_eq

variable (f : K →+* L)

@[simp] lemma getG_diagG (r : Row) (x : GL2 K) :
    getG r (diagG x) = B.diagG r x := by apply GL2.ext <;> simp

@[simp] lemma getG_mapG (r : Row) (x : GL2 (Ade K)) :
    getG r (mapG f x) = B.mapG r f (getG r x) := by apply GL2.ext <;> simp

@[simp] lemma mapG_diagG (x : GL2 K) :
    mapG f (diagG x) = diagG (GL2.map f x) := by apply GL2.ext <;> simp

lemma ext_getG {x y : GL2 (Ade K)} (h : ∀ r, getG r x = getG r y) : x = y :=
  GL2.ext (ext fun r => congrArg a (h r)) (ext fun r => congrArg b (h r))
    (ext fun r => congrArg c (h r)) (ext fun r => congrArg d (h r))

lemma ext_readG {x y : GL2 (Ade K)}
    (h : ∀ v : Place K, v.readG x = v.readG y) : x = y :=
  GL2.ext (ext_place fun v => congrArg a (h v)) (ext_place fun v => congrArg b (h v))
    (ext_place fun v => congrArg c (h v)) (ext_place fun v => congrArg d (h v))

lemma continuous_getG (r : Row) : Continuous (getG r (K := K)) := GL2.continuous_map (continuous_get r)
lemma continuous_mapG : Continuous (mapG f) := GL2.continuous_map (continuous_map f)

lemma continuous_postG (r : Row) : Continuous (postG r (K := K)) :=
  GL.continuous_slot _ _ post_eq (continuous_send r) (continuous_post r)

variable (x : GL2 (B K r)) (z : B K r) (u : (B K r)ˣ)

@[simp] lemma postG_a : (postG r x).a = post r x.a := rfl
@[simp] lemma postG_b : (postG r x).b = send r x.b := rfl
@[simp] lemma postG_c : (postG r x).c = send r x.c := rfl
@[simp] lemma postG_d : (postG r x).d = post r x.d := rfl
@[simp] lemma det_postG : det (postG r x) = postU r (det x) :=
  GL.det_slot _ _ post_eq x

@[simp] lemma postG_scalar : postG r (scalar u) = scalar (postU r u) := by apply GL2.ext <;> simp
@[simp] lemma postG_diagA : postG r (diagA u) = diagA (postU r u) := by apply GL2.ext <;> simp
@[simp] lemma postG_diagD : postG r (diagD u) = diagD (postU r u) := by apply GL2.ext <;> simp
@[simp] lemma postG_upper : postG r (upper z) = upper (send r z) := by apply GL2.ext <;> simp
@[simp] lemma postG_lower : postG r (lower z) = lower (send r z) := by apply GL2.ext <;> simp

@[simp] lemma getG_postG : getG r (postG r x) = x := by apply GL2.ext <;> simp

lemma getG_postG_of_ne {q : Row} (h : q ≠ r) (x : GL2 (B K r)) :
    getG q (postG r x) = 1 := by
  apply GL2.ext <;> simp [post_apply_of_ne h, send_apply_of_ne h]

@[simp] lemma mapG_postG : mapG f (postG r x) = postG r (B.mapG r f x) := by
  refine ext_getG fun q => ?_
  by_cases h : q = r
  · subst q; simp
  simp [getG_postG_of_ne h]

end Ade

namespace B

lemma continuous_mapG (r : Row) (f : K →+* L) : Continuous (mapG r f) := GL2.continuous_map (continuous_map r f)

@[simp] lemma mapG_diagG (r : Row) (f : K →+* L) (x : GL2 K) :
    mapG r f (diagG r x) = diagG r (GL2.map f x) := by apply GL2.ext <;> simp

lemma ext_readG {x y : GL2 (B K r)}
    (h : ∀ v : Spot K r, v.readG x = v.readG y) : x = y :=
  GL2.ext (ext_spot fun v => congrArg a (h v)) (ext_spot fun v => congrArg b (h v))
    (ext_spot fun v => congrArg c (h v)) (ext_spot fun v => congrArg d (h v))

end B

namespace Spot

section
variable {v : Spot K r} {w : Spot L r} (f : K →+* L) (h : w.under f = v)

lemma continuous_mapG : Continuous (mapG f h) := GL2.continuous_map (continuous_map f h)

@[simp] lemma mapG_diagG (x : GL2 K) :
    mapG f h (v.diagG x) = w.diagG (GL2.map f x) := by apply GL2.ext <;> simp

@[simp] lemma mapG_readG (x : GL2 (B K r)) :
    mapG f h (v.readG x) = w.readG (B.mapG r f x) := by apply GL2.ext <;> simp

@[simp] lemma mapG_place_readG (x : GL2 (Ade K)) :
    mapG f h (v.place.readG x) = w.place.readG (Ade.mapG f x) := by
  rw [show v.place.readG x = v.readG (Ade.getG r x) from rfl, mapG_readG, ← Ade.getG_mapG]
  rfl
end

variable (v : Spot K r)

def postG : GL2 v.F →* GL2 (B K r) :=
  GL.slot v.send v.post v.post_eq

lemma continuous_readG : Continuous v.readG := GL2.continuous_map v.continuous_read

@[simp] lemma readG_diagG (x : GL2 K) : v.readG (B.diagG r x) = v.diagG x := by
  apply GL2.ext <;> simp

lemma continuous_postG : Continuous v.postG :=
  GL.continuous_slot _ _ _ v.continuous_send v.continuous_post

variable (x : GL2 v.F) (z : v.F) (u : v.Fˣ)

@[simp] lemma postG_a : (v.postG x).a = v.post x.a := rfl
@[simp] lemma postG_b : (v.postG x).b = v.send x.b := rfl
@[simp] lemma postG_c : (v.postG x).c = v.send x.c := rfl
@[simp] lemma postG_d : (v.postG x).d = v.post x.d := rfl
@[simp] lemma det_postG : det (v.postG x) = v.postU (det x) :=
  GL.det_slot _ _ v.post_eq x

@[simp] lemma postG_scalar : v.postG (scalar u) = scalar (v.postU u) := by apply GL2.ext <;> simp
@[simp] lemma postG_diagA : v.postG (diagA u) = diagA (v.postU u) := by apply GL2.ext <;> simp
@[simp] lemma postG_diagD : v.postG (diagD u) = diagD (v.postU u) := by apply GL2.ext <;> simp
@[simp] lemma postG_upper : v.postG (upper z) = upper (v.send z) := by apply GL2.ext <;> simp
@[simp] lemma postG_lower : v.postG (lower z) = lower (v.send z) := by apply GL2.ext <;> simp

@[simp] lemma readG_postG : v.readG (v.postG x) = x := by apply GL2.ext <;> simp

variable {v}
lemma readG_postG_of_ne {q : Spot K r} (h : q ≠ v) (x : GL2 v.F) :
    q.readG (v.postG x) = 1 := by
  apply GL2.ext <;> simp [read_post_of_ne h, read_send_of_ne h]

end Spot

namespace Place

variable (v : Place K)

lemma readG_def (x : GL2 (Ade K)) :
    v.readG x = v.spot.readG (Ade.getG v.row x) := rfl

def postG : GL2 v.F →* GL2 (Ade K) :=
  (Ade.postG v.row).comp v.spot.postG

lemma postG_def (x : GL2 v.F) :
    v.postG x = Ade.postG v.row (v.spot.postG x) := rfl

lemma continuous_readG : Continuous v.readG := GL2.continuous_map v.continuous_read

@[simp] lemma readG_diagG (x : GL2 K) : v.readG (Ade.diagG x) = v.spot.diagG x := by
  apply GL2.ext <;> simp

lemma continuous_postG : Continuous v.postG :=
  (Ade.continuous_postG _).comp v.spot.continuous_postG

variable (x : GL2 v.F) (z : v.F) (u : v.Fˣ)

@[simp] lemma postG_a : (v.postG x).a = v.post x.a := rfl
@[simp] lemma postG_b : (v.postG x).b = v.send x.b := rfl
@[simp] lemma postG_c : (v.postG x).c = v.send x.c := rfl
@[simp] lemma postG_d : (v.postG x).d = v.post x.d := rfl
@[simp] lemma det_postG : det (v.postG x) = v.postU (det x) := by
  rw [postG_def, Ade.det_postG, Spot.det_postG]
  rfl

@[simp] lemma postG_scalar : v.postG (scalar u) = scalar (v.postU u) := by apply GL2.ext <;> simp
@[simp] lemma postG_diagA : v.postG (diagA u) = diagA (v.postU u) := by apply GL2.ext <;> simp
@[simp] lemma postG_diagD : v.postG (diagD u) = diagD (v.postU u) := by apply GL2.ext <;> simp
@[simp] lemma postG_upper : v.postG (upper z) = upper (v.send z) := by apply GL2.ext <;> simp
@[simp] lemma postG_lower : v.postG (lower z) = lower (v.send z) := by apply GL2.ext <;> simp

@[simp] lemma readG_postG : v.readG (v.postG x) = x := by apply GL2.ext <;> simp

variable {v}
lemma readG_postG_of_ne {q : Place K} (h : q ≠ v) (x : GL2 v.F) :
    q.readG (v.postG x) = 1 := by
  apply GL2.ext <;> simp [read_post_of_ne h, read_send_of_ne h]

end Place

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Hall -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

open Arch Amp
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Knob
variable (h : Knob) (v : Spot K none)


def ade : Amp (GL2 (Ade K)) := (h.loc v).push v.place.postG

lemma rough_ade : (h.ade v).Rough v.place.postG :=
  (h.rough_loc v).push v.place.continuous_postG

lemma star_loc : star (h.loc v) = h.loc v := by
  rcases v.arch_cases with d|d
  · rw [h.loc_real _ d, ← push_star _ (map_continuous _), h.star_real]
  · rw [h.loc_complex _ d, ← push_star _ (map_continuous _), h.star_complex]

lemma commute_loc (h' : Knob) : Commute (h.loc v) (h'.loc v) := by
  rcases v.arch_cases with d|d
  · rw [h.loc_real _ d, h'.loc_real _ d]
    exact (h.commute_real h').map (pushHom _ (map_continuous (v.realG d).symm))
  · rw [h.loc_complex _ d, h'.loc_complex _ d]
    exact (h.commute_complex h').map (pushHom _ (map_continuous (v.cplxG d).symm))

lemma star_ade : star (h.ade v) = h.ade v := by
  rw [ade, ← push_star _ v.place.continuous_postG, h.star_loc]

lemma commute_ade (h' : Knob) : Commute (h.ade v) (h'.ade v) :=
  (h.commute_loc v h').map (pushHom _ v.place.continuous_postG)

lemma within_power_ade (n : ℕ) (hn : n ≠ 0) :
    (h.ade v).Within {g | ∃ x, x^n = det g} := by
  refine ((h.within_power v n hn).push v.place.postG).mono ?_
  rintro _ ⟨g, ⟨x,hx⟩, rfl⟩
  exact ⟨v.place.postU x, by rw [← map_pow, hx, Place.det_postG]⟩

lemma ade_real (d : v.deg = 1) :
    h.ade v = h.real.push (fun g ↦ v.place.postG ((v.realG d).symm g)) := by
  rw [ade, h.loc_real _ d]
  exact push_push _ (map_continuous _) v.place.continuous_postG

lemma ade_complex (d : v.deg = 2) :
    h.ade v = h.complex.push (fun g ↦ v.place.postG ((v.cplxG d).symm g)) := by
  rw [ade, h.loc_complex _ d]
  exact push_push _ (map_continuous _) v.place.continuous_postG


lemma push_ade (w : Spot L none) (f : K →+* L) (e : w.under f = v) (d : v.deg = w.deg) :
    (h.ade v).push (fun g ↦ w.place.postG (Spot.mapG f e (v.place.readG g))) = h.ade w := by
  have c := GL2.continuous_map (Spot.continuous_map f e)
  have cp : Continuous fun g ↦ w.place.postG (Spot.mapG f e (v.place.readG g)) :=
    w.place.continuous_postG.comp (c.comp v.place.continuous_readG)
  rw [ade, push_push _ v.place.continuous_postG cp, ade,
    ← h.push_loc v w (Spot.continuous_map f e) d, push_push _ c w.place.continuous_postG]
  simp only [Place.readG_postG]

end Knob
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Zenith -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

open scoped Manifold
open UpperHalfPlane



class Zenith : Prop where
  rise (v : Spot ℚ none) (f : GL2 (Ade ℚ) → ℂ) (cf : Continuous f)
      (bd : ∃ C, ∀ g, ‖f g‖ ≤ C)
      (left : ∀ γ g, f (Ade.diagG γ * g) = f g)
      (odd : ∀ g, f (g * scalar (v.place.postU (-1))) = -f g)
      (center : ∀ z : v.Fˣ, 0 < v.real v.deg_rat z →
        ∀ g, f (g * scalar (v.place.postU z)) = f g)
      (fixed : ∀ h : Knob, (h.ade v).act f = f)
      (a : GL2 (Ade ℚ)) :
    ∃ F : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
      ∀ g : GL2 ℝ, 0 < (det g:ℝ) →
        f (a * v.place.postG (GL2.map (algebraMap ℝ v.F) g)) =
          (Real.sqrt (det g:ℝ) : ℂ) / (g.c * Complex.I + g.d) * F (g.toGL • UpperHalfPlane.I)

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Shell -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Profile

variable (p : Profile)

lemma continuous : Continuous p := p.smooth.continuous

def diff : Profile where
  val := deriv p
  smooth := (contDiff_infty_iff_deriv.mp p.smooth).2
  tail := by
    obtain ⟨x, hx⟩ := eventually_atTop.1 p.tail
    filter_upwards [eventually_gt_atTop x] with t ht
    have h : p.val =ᶠ[𝓝 t] fun _ ↦ 0 :=
      (eventually_ge_nhds ht).mono fun y hy ↦ hx y hy
    rw [h.deriv.eq_of_nhds]
    simp

lemma hasDerivAt (x : ℝ) : HasDerivAt p (p.diff x) x :=
  (p.smooth.differentiable (by simp) x).hasDerivAt

def scale (a : ℝ) : Profile where
  val x := a * p x
  smooth := contDiff_const.mul p.smooth
  tail := p.tail.mono <| by intro x hx; simp [hx]

section shell

variable (𝕜 : Type*) [NormedAddCommGroup 𝕜]

lemma support_radial_bounded (a : ℝ) : ∃ r, ∀ x, a ≤ x → ∀ u : 𝕜,
    p (x + ‖u‖ ^ 2) ≠ 0 → u ∈ Metric.closedBall 0 r := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 p.tail
  refine ⟨b + 1 - a, fun x hx u h ↦ ?_⟩
  have : x + ‖u‖ ^ 2 < b := lt_of_not_ge (fun he ↦ h (hb _ he))
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [sq_nonneg (‖u‖-1)]

lemma radial_compact [ProperSpace 𝕜] (x : ℝ) :
    HasCompactSupport fun u : 𝕜 ↦ p (x + ‖u‖ ^ 2) := by
  obtain ⟨r, hr⟩ := p.support_radial_bounded 𝕜 x
  exact .of_support_subset_isCompact (isCompact_closedBall 0 r) (fun u ↦ hr x le_rfl u)

variable [MeasureSpace 𝕜]

lemma shell_scale (a x : ℝ) :
    shell 𝕜 (p.scale a) x = a * shell 𝕜 p x :=
  integral_const_mul _ _

variable [ProperSpace 𝕜] [BorelSpace 𝕜] [IsFiniteMeasureOnCompacts (volume (α := 𝕜))]

lemma radial_integrable (x : ℝ) :
    Integrable fun u : 𝕜 ↦ p (x + ‖u‖ ^ 2) :=
  (p.continuous.comp' (by fun_prop)).integrable_of_hasCompactSupport (p.radial_compact _ x)

private lemma hasDerivAt_shell (x : ℝ) :
    HasDerivAt (shell 𝕜 p) (shell 𝕜 p.diff x) x := by
  obtain ⟨r, hr⟩ := p.diff.support_radial_bounded 𝕜 (x-1)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := x-1) (b := x+1) |>.prod
      (isCompact_closedBall (0:𝕜) r)).exists_bound_of_continuousOn
      (f := fun z ↦ p.diff (z.1 + ‖z.2‖ ^ 2)) (p.diff.continuous.comp' (by fun_prop) |>.continuousOn)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y u ↦ p (y + ‖u‖ ^ 2)) (F' := fun y u ↦ p.diff (y + ‖u‖ ^ 2))
      (s := Icc (x-1) (x+1))
      (bound := (Metric.closedBall (0:𝕜) r).indicator (fun _ ↦ C))
      (Icc_mem_nhds (by linarith) (by linarith))
      (.of_forall fun y ↦ (p.radial_integrable _ y).aestronglyMeasurable)
      (p.radial_integrable _ x)
      (p.diff.radial_integrable _ x).aestronglyMeasurable
      (.of_forall fun u y hy ↦ ?_) ?_
      (.of_forall fun u y _ ↦ ?_)).2
  · by_cases hu : u ∈ Metric.closedBall 0 r
    · rw [indicator_of_mem hu]
      exact hC (y,u) ⟨hy,hu⟩
    · rw [indicator_of_notMem hu, not_ne_iff.mp (mt (hr y hy.1 u) hu), norm_zero]
  · rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  · simpa [Function.comp_def] using! (p.hasDerivAt _).comp y ((hasDerivAt_id' y).add_const (‖u‖ ^ 2))

def wrap : Profile where
  val := shell 𝕜 p
  smooth := by
    rw [contDiff_infty]
    intro n
    induction n generalizing p with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr (fun x ↦ (p.hasDerivAt_shell _ x).continuousAt)
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (p.hasDerivAt_shell _ x).differentiableAt, by simp, ?_⟩
      rw [show deriv (shell 𝕜 p) = shell 𝕜 p.diff from
        funext (fun x ↦ (p.hasDerivAt_shell _ x).deriv)]
      exact ih p.diff
  tail := by
    obtain ⟨a,h⟩ := eventually_atTop.1 p.tail
    filter_upwards [eventually_ge_atTop a] with x hx
    unfold shell
    rw [show (fun u : 𝕜 ↦ p (x+‖u‖^2)) = (fun _ ↦ 0) by
      exact funext fun u ↦ h _ (le_add_of_le_of_nonneg hx (sq_nonneg _))]
    exact integral_zero _ _

lemma wrap_apply (x : ℝ) : p.wrap 𝕜 x = shell 𝕜 p x := rfl

end shell

lemma shell_complex_diff (x : ℝ) : shell ℂ p.diff x =
    -volume.real (Metric.ball (0:ℂ) 1) * p x := by
  let g := fun t : ℝ ↦ p (x+t^2)
  have gc : HasCompactSupport g := by simpa [g] using p.radial_compact ℝ x
  have gs : ContDiff ℝ 1 g := (p.smooth.of_le (by simp)).comp (f := fun t : ℝ ↦ x+t^2) (by fun_prop)
  have gd : deriv g = fun t ↦ 2 * (t * p.diff (x+t^2)) := by
    funext t
    convert! ((p.hasDerivAt _).comp t (((hasDerivAt_id' t).pow 2).const_add x)).deriv using 1
    simp
    ring
  have I := gc.integral_Ioi_deriv_eq gs 0
  rw [gd, integral_const_mul, show g 0 = p x by simp [g]] at I
  rw [shell, integral_fun_norm_addHaar volume (fun t ↦ p.diff (x+t^2)),
    Complex.finrank_real_complex]
  simp only [show 2-1=1 from rfl, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination (volume.real (Metric.ball (0:ℂ) 1)) * I

lemma shell_real_twice (x : ℝ) : shell ℝ (p.wrap ℝ) x = shell ℂ p x := by
  let F := fun z : ℝ × ℝ ↦ p (x + ‖z.1‖^2 + ‖z.2‖^2)
  have h : F ∘ Complex.measurableEquivRealProd = fun z ↦ p (x + ‖z‖^2) := by
    funext z
    change p (x + ‖z.re‖^2 + ‖z.im‖^2) = _
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, add_assoc]
  have m := Complex.volume_preserving_equiv_real_prod
  have hi : Integrable F := by
    rw [← m.integrable_comp_emb (by exact MeasurableEquiv.measurableEmbedding _), h]
    exact p.radial_integrable _ _
  rw [shell, shell, ← h]
  simp only [Function.comp_def]
  rw [m.integral_comp (by exact MeasurableEquiv.measurableEmbedding _), Measure.volume_eq_prod,
    integral_prod _ hi]
  rfl

lemma exists_shell_complex : ∃ q : Profile, ∀ x, shell ℂ q x = p x := by
  have h : 0 < volume.real (Metric.ball (0:ℂ) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne'
      measure_ball_lt_top.ne
  refine ⟨p.diff.scale (-volume.real (Metric.ball (0:ℂ) 1))⁻¹, fun x ↦ ?_⟩
  rw [shell_scale, shell_complex_diff, inv_mul_cancel_left₀ (neg_ne_zero.mpr h.ne')]

lemma exists_shell_real : ∃ q : Profile, ∀ x, shell ℝ q x = p x := by
  obtain ⟨q, h⟩ := p.exists_shell_complex
  exact ⟨q.wrap ℝ, fun x ↦ by rw [shell_real_twice, h]⟩

lemma shell_pos (𝕜 : Type*) [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜]
    [IsFiniteMeasureOnCompacts (volume (α := 𝕜))] [Measure.IsOpenPosMeasure (volume (α := 𝕜))]
    (hp : 0 ≤ p.val) (x y : ℝ) (hxy : x ≤ y) (hy : 0 < p y) :
    0 < shell 𝕜 p x := by
  refine integral_pos_of_integrable_nonneg_nonzero
    (p.continuous.comp' (by fun_prop))
    (p.radial_integrable _ _) (fun _ ↦ hp _) (x := (Real.sqrt (y-x) : 𝕜)) ?_
  simpa [Real.sq_sqrt (sub_nonneg.mpr hxy)] using hy.ne'

def times (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Profile where
  val x := p x * f x
  smooth := p.smooth.mul hf
  tail := p.tail.mono <| by intro x hx; simp [hx]

def comp (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf' : Tendsto f atTop atTop) : Profile where
  val x := p (f x)
  smooth := p.smooth.comp hf
  tail := hf'.eventually p.tail

end Profile

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Tune -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Profile

def half (x : ℝ) : ℝ := Real.sqrt (Real.smoothTransition x * x + 2)

private lemma half_aux (x : ℝ) : 0 < Real.smoothTransition x * x + 2 := by
  rcases le_total x 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h]
    simp
  · have := Real.smoothTransition.nonneg x
    positivity

lemma half_pos (x : ℝ) : 0 < half x := Real.sqrt_pos.2 (half_aux x)

lemma half_smooth : ContDiff ℝ ∞ half :=
  ((Real.smoothTransition.contDiff.mul contDiff_id).add contDiff_const).sqrt
    (fun x ↦ (half_aux x).ne')

lemma half_top : Tendsto half atTop atTop := by
  have h : Tendsto (fun x : ℝ ↦ x+2) atTop atTop :=
    tendsto_atTop_mono (fun x ↦ by dsimp; linarith) tendsto_id
  apply (Real.tendsto_sqrt_atTop.comp h).congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp [half, Real.smoothTransition.one_of_one_le hx]

lemma double_cosh (t : ℝ) : (2 * Real.cosh (t/2))^2 - 2 = 2 * Real.cosh t := by
  have := Real.cosh_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at this
  linarith [Real.cosh_sq (t/2)]

lemma half_cosh (t : ℝ) : half (2 * Real.cosh t) = 2 * Real.cosh (t/2) := by
  rw [half, Real.smoothTransition.one_of_one_le (by linarith [Real.one_le_cosh t]),
    one_mul, ← double_cosh, sub_add_cancel, Real.sqrt_sq (by positivity)]

variable (p : Profile)

def wave (t : ℝ) : ℝ := p (2 * Real.cosh t)

lemma wave_smooth : ContDiff ℝ ∞ p.wave :=
  p.smooth.comp (contDiff_const.mul Real.contDiff_cosh)

lemma wave_compact : HasCompactSupport p.wave := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 p.tail
  refine .of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a)) ?_
  intro t ht
  have : 2 * Real.cosh t < a := lt_of_not_ge fun h ↦ ht (ha _ h)
  rw [Real.cosh_eq] at this
  constructor <;> linarith [Real.exp_pos t, Real.exp_pos (-t),
    Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

lemma wave_integral_pos (hp : 0 ≤ p.wave) (ht : 0 < p.wave 0) :
    0 < ∫ t, p.wave t :=
  integral_pos_of_integrable_nonneg_nonzero p.wave_smooth.continuous
    (p.wave_smooth.continuous.integrable_of_hasCompactSupport p.wave_compact)
    hp ht.ne'

def RealizesOdd (r : Profile) : Prop :=
  ∀ t, 2 * Real.cosh (t / 2) * shell ℝ r (2 * Real.cosh t) = p.wave t

def RealizesComplex (c : Profile) : Prop :=
  ∀ t, shell ℂ c (2 * Real.cosh (t / 2)) = p.wave t

lemma exists_odd : ∃ r, p.RealizesOdd r := by
  obtain ⟨r,h⟩ :=
    (p.times _ (half_smooth.inv (fun x ↦ (half_pos x).ne'))).exists_shell_real
  refine ⟨r, fun t ↦ ?_⟩
  rw [h]
  simp only [times, Pi.inv_apply, wave, half_cosh]
  field_simp

lemma exists_complex : ∃ c, p.RealizesComplex c := by
  have h2 : Tendsto (fun x : ℝ ↦ x^2 - 2) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_ge_atTop 2] with x hx
    dsimp; nlinarith
  obtain ⟨c,h⟩ := (p.comp _ (by fun_prop) h2).exists_shell_complex
  refine ⟨c, fun t ↦ ?_⟩
  rw [h]
  simp [comp, wave, double_cosh]

lemma exists_knob_scaled {r c : Profile} {a : ℝ}
    (hr : p.RealizesOdd r) (hc : p.RealizesComplex c)
    (hp : 0 ≤ p.wave) (ha : 0 ≤ a) (hn : a * (∫ t, p.wave t) = 1) :
    ∃ h : Knob, (∀ t, h.curve t = a * p.wave t) ∧
      h.realOdd = r.scale a ∧ h.complexEven = c.scale a := by
  obtain ⟨s,hs⟩ := p.exists_shell_real
  refine ⟨{
    curve t := a * p.wave t
    curve_smooth := contDiff_const.mul p.wave_smooth
    curve_compact := p.wave_compact.mul_left
    curve_even := fun t ↦ by simp [wave]
    curve_nonneg := fun t ↦ mul_nonneg ha (hp t)
    curve_one := by rw [integral_const_mul]; exact hn
    realEven := s.scale a
    realOdd := r.scale a
    complexEven := c.scale a
    abel_realEven := fun t ↦ by rw [shell_scale, hs]; rfl
    abel_realOdd := fun t ↦ by rw [shell_scale, ← hr]; ring
    abel_complexEven := fun t ↦ by rw [shell_scale, hc]
  }, fun _ ↦ rfl, rfl, rfl⟩

lemma exists_knob (hp : 0 ≤ p.wave) (hn : (∫ t, p.wave t) = 1) :
    ∃ h : Knob, h.curve = p.wave := by
  obtain ⟨r,hr⟩ := p.exists_odd
  obtain ⟨c,hc⟩ := p.exists_complex
  obtain ⟨h,hw,-⟩ := p.exists_knob_scaled hr hc hp zero_le_one (by rw [one_mul, hn])
  exact ⟨h, funext fun t ↦ by rw [hw, one_mul]⟩

lemma exists_knob_pos {r c : Profile} (hr : p.RealizesOdd r) (hc : p.RealizesComplex c)
    (hp : 0 ≤ p.wave) (h0 : 0 < p.wave 0) :
    ∃ (h : Knob) (a : ℝ), 0 < h.curve 0 ∧ 0 < a ∧
      h.realOdd = r.scale a ∧ h.complexEven = c.scale a := by
  have hi := p.wave_integral_pos hp h0
  have ha := inv_pos.2 hi
  obtain ⟨h, hw, hr', hc'⟩ :=
    p.exists_knob_scaled hr hc hp ha.le (inv_mul_cancel₀ hi.ne')
  exact ⟨h, _, by rw [hw]; exact mul_pos ha h0, ha, hr', hc'⟩

lemma exists_odd_knob (hp : 0 ≤ p.val) (y : ℝ) (hy : 2 ≤ y) (hpy : 0 < p y) :
    ∃ (h : Knob) (a : ℝ), 0 < h.curve 0 ∧ 0 < a ∧ h.realOdd = p.scale a := by
  let q := (p.wrap ℝ).times _ half_smooth
  have hr : q.RealizesOdd p := fun t ↦ by simp [wave, q, times, wrap_apply, half_cosh, mul_comm]
  obtain ⟨c,hc⟩ := q.exists_complex
  have hq : 0 ≤ q.wave := by
    intro t
    rw [← hr]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ show (0:ℝ) ≤ _ from hp _)
  have h0 : 0 < q.wave 0 := by
    rw [← hr, Real.cosh_zero, mul_one]
    exact mul_pos (by positivity) (p.shell_pos _ hp _ y hy hpy)
  obtain ⟨k,a,hk,ha,hr',-⟩ := q.exists_knob_pos hr hc hq h0
  exact ⟨k,a,hk,ha,hr'⟩

lemma exists_complex_knob (hp : 0 ≤ p.val) (y : ℝ) (hy : 2 ≤ y) (hpy : 0 < p y) :
    ∃ (h : Knob) (a : ℝ), 0 < h.curve 0 ∧ 0 < a ∧ h.complexEven = p.scale a := by
  let q := (p.wrap ℂ).comp _ half_smooth half_top
  have hc : q.RealizesComplex p := fun t ↦ by simp [wave, q, comp, wrap_apply, half_cosh]
  obtain ⟨r,hr⟩ := q.exists_odd
  have hq : 0 ≤ q.wave := by
    intro t
    rw [← hc]
    exact integral_nonneg fun _ ↦ hp _
  have h0 : 0 < q.wave 0 := by
    rw [← hc, zero_div, Real.cosh_zero, mul_one]
    exact p.shell_pos _ hp _ y hy hpy
  obtain ⟨k,a,hk,ha,-,hc'⟩ := q.exists_knob_pos hr hc hq h0
  exact ⟨k,a,hk,ha,hc'⟩

lemma exists_wave {f : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ f) (he : f.Even)
    (hz : ∀ t : ℝ, |t| ≤ 1 → f t = 0) (hf : ∀ᶠ t in atTop, f t = 0) :
    ∃ q : Profile, q.wave = f := by
  let u := fun x ↦ Real.arcosh (max (x/2) 1)
  have hu : ContDiff ℝ ∞ (f ∘ u) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 2 < x
    · refine ((hs.contDiffAt.comp _ ((Real.contDiffAt_arcosh
          (x := x/2) (by rw [mem_Ioi]; linarith)).comp (f := fun x : ℝ ↦ x / 2)
          x (by fun_prop)))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hx] with y hy
      simp [u, max_eq_left (show 1 ≤ y/2 by linarith)]
    · have h1 : 1 < Real.cosh 1 := by
        apply (Real.arcosh_lt_arcosh zero_lt_one (Real.cosh_pos _)).mp
        rw [Real.arcosh_zero, Real.arcosh_cosh zero_le_one]; norm_num
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds (show x < 2 * Real.cosh 1 by linarith)] with y hy
      apply hz
      dsimp [u]
      rw [abs_of_nonneg (Real.arcosh_nonneg (le_max_right _ _))]
      calc
        _ ≤ Real.arcosh (Real.cosh 1) :=
          (Real.arcosh_le_arcosh (by positivity) (Real.cosh_pos _)).2
            (max_le (by linarith) h1.le)
        _ = _ := Real.arcosh_cosh zero_le_one
  have ht : Tendsto u atTop atTop := by
    rw [tendsto_atTop]
    intro y
    filter_upwards [eventually_ge_atTop (2 * Real.cosh |y|)] with x hx
    calc
      y ≤ |y| := le_abs_self _
      _ = Real.arcosh (Real.cosh |y|) := (Real.arcosh_cosh (abs_nonneg _)).symm
      _ ≤ u x :=
        (Real.arcosh_le_arcosh (Real.cosh_pos _) (by positivity)).2
          ((show Real.cosh |y| ≤ x/2 by linarith).trans (le_max_left _ _))
  refine ⟨⟨_, hu, ht.eventually hf⟩, funext fun x ↦ ?_⟩
  change f (u _) = _
  dsimp [u]
  rw [mul_div_cancel_left₀ _ (by norm_num), max_eq_left (Real.one_le_cosh x)]
  rcases le_total 0 x with hx | hx
  · rw [Real.arcosh_cosh hx]
  · rw [← Real.cosh_neg x, Real.arcosh_cosh (neg_nonneg.mpr hx), he]

lemma exists_profile_nhds (y : ℝ) {s : Set ℝ} (hs : s ∈ 𝓝 y) :
    ∃ p : Profile, 0 ≤ p.val ∧ 0 < p y ∧ ∀ x, p x ≠ 0 → x ∈ s := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  let f := fun x ↦ Real.smoothTransition (r^2 - (x-y)^2)
  have ht : ∀ᶠ x in atTop, f x = 0 := by
    filter_upwards [eventually_ge_atTop (y+r)] with x hx
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  refine ⟨⟨f, Real.smoothTransition.contDiff.comp (by fun_prop), ht⟩,
    fun x ↦ Real.smoothTransition.nonneg _,
    Real.smoothTransition.pos_of_pos (by nlinarith), fun x hx ↦ hrs ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have : 0 < r^2 - (x-y)^2 :=
    lt_of_not_ge fun h ↦ hx (Real.smoothTransition.zero_of_nonpos h)
  constructor <;> nlinarith

lemma exists_knob_far (b : ℝ) : ∃ h : Knob, ∀ t, |t| ≤ b → h.curve t = 0 := by
  obtain ⟨p,hp,hy,hs⟩ := exists_profile_nhds (2 * Real.cosh (|b|+1))
    (Ioi_mem_nhds (mul_lt_mul_of_pos_left
      (Real.cosh_lt_cosh.2 (show |b| < _ by rw [abs_of_pos (by positivity : 0 < |b|+1)]; linarith))
      (by norm_num)))
  have hw : 0 ≤ p.wave := fun t ↦ hp (2 * Real.cosh t)
  have hi : 0 < ∫ t, p.wave t :=
    integral_pos_of_integrable_nonneg_nonzero p.wave_smooth.continuous
      (p.wave_smooth.continuous.integrable_of_hasCompactSupport p.wave_compact)
      hw (x := |b|+1) hy.ne'
  obtain ⟨r,hr⟩ := p.exists_odd
  obtain ⟨c,hc⟩ := p.exists_complex
  obtain ⟨k,hk,-⟩ :=
    p.exists_knob_scaled hr hc hw (inv_pos.2 hi).le (inv_mul_cancel₀ hi.ne')
  refine ⟨k, fun t ht ↦ ?_⟩
  have hc := Real.cosh_le_cosh.2 (ht.trans (le_abs_self b))
  have hz : p.wave t = 0 := by
    by_contra hn
    have hlo := hs _ hn
    rw [mem_Ioi] at hlo
    linarith
  rw [hk, hz, mul_zero]

end Profile

theorem knobs_exist : Nonempty Knob :=
  ⟨(Profile.exists_knob_far 0).choose⟩



theorem exists_knob_shift (b : ℝ) :
    ∃ h : Knob, ∀ s : ℝ, |s| ≤ b → ∃ k : Knob,
      ∀ t, k.curve t = (h.curve (t+s) + h.curve (t-s)) / 2 := by
  obtain ⟨h, hz⟩ := Profile.exists_knob_far (1 + b)
  refine ⟨h, fun s hs ↦ ?_⟩
  let f := fun t ↦ (h.curve (t+s) + h.curve (t-s)) / 2
  have he : f.Even := by
    intro t
    dsimp [f]
    rw [show -t+s=-(t-s) by ring, show -t-s=-(t+s) by ring, h.curve_even,
      h.curve_even, add_comm]
  have hfz : ∀ t, |t| ≤ 1 → f t = 0 := by
    intro t ht
    dsimp [f]
    rw [hz _ ((abs_add_le _ _).trans (add_le_add ht hs)), sub_eq_add_neg,
      hz _ ((abs_add_le _ _).trans (add_le_add ht (by simpa))), add_zero, zero_div]
  have htail : ∀ᶠ t in atTop, f t = 0 := by
    obtain ⟨a,ha⟩ := h.curve_compact.isCompact.bddAbove
    have hu (u : ℝ) (hu : a < u) : h.curve u = 0 := by
      by_contra hn
      exact hu.not_ge (ha (subset_tsupport _ hn))
    filter_upwards [eventually_gt_atTop (a+b)] with t ht
    rw [abs_le] at hs
    dsimp [f]
    rw [hu (t+s) (by linarith), hu (t-s) (by linarith), add_zero, zero_div]
  obtain ⟨p, hw⟩ := Profile.exists_wave
    (((h.curve_smooth.comp (by fun_prop)).add
      (h.curve_smooth.comp (by fun_prop))).div_const _) he hfz htail
  have hp : 0 ≤ p.wave := by
    rw [hw]
    exact fun t ↦ div_nonneg (add_nonneg (h.curve_nonneg _) (h.curve_nonneg _)) (by norm_num)
  have hn : (∫ t, p.wave t) = 1 := by
    have hi : Integrable h.curve :=
      h.curve_smooth.continuous.integrable_of_hasCompactSupport h.curve_compact
    rw [hw]
    simp only [Function.comp_apply, sub_eq_add_neg]
    rw [integral_div, integral_add (hi.comp_add_right _) (hi.comp_add_right _),
      integral_add_right_eq_self, integral_add_right_eq_self, h.curve_one]
    norm_num
  obtain ⟨k, hk⟩ := p.exists_knob hp hn
  exact ⟨k, congrFun (hk.trans hw)⟩

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Probe -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {𝕜 : Type} [RCLike 𝕜]

lemma radial_floor {g : GL2 𝕜} (hg : g ∈ pos 𝕜) : 2 ≤ radial g := by
  obtain ⟨z,t,u,k,hk,rfl⟩ := exists_tri_rots hg
  rw [radial_mul_orth _ hk.1, radial_tri]
  exact le_add_of_le_of_nonneg (by linarith [Real.one_le_cosh (t / dim 𝕜)]) (by positivity)


lemma slab_tube [Components 𝕜] (y : ℝ) (P : GL2 𝕜 → Prop)
    (h : ∀ g ∈ pos 𝕜, depth g = 0 → radial g = y → ∀ᶠ x in 𝓝 g, P x) :
    ∀ᶠ a in 𝓝 y, ∀ g ∈ pos 𝕜, depth g = 0 → radial g = a → P g := by
  let U := interior {g | P g}
  let K := ({g : GL2 𝕜 | radial g ≤ y+1 ∧ |depth g| ≤ 0} ∩ (pos 𝕜)) ∩ Uᶜ
  have hK : IsCompact K :=
    ((compact_slab _ _).inter_right Components.clopen_pos.1).inter_right
      isOpen_interior.isClosed_compl
  have ny : y ∉ radial '' K := by
    rintro ⟨g,⟨⟨⟨_,hd⟩,hp⟩,hn⟩,hr⟩
    exact hn (mem_interior_iff_mem_nhds.mpr (h g hp (by simpa using hd) hr))
  filter_upwards [(hK.image radial_continuous).isClosed.isOpen_compl.mem_nhds ny,
    eventually_lt_nhds (show y < y+1 by linarith)] with a ha hy g hp hd hr
  have : g ∈ U := by
    by_contra hn
    exact ha ⟨g,⟨⟨⟨by rw [hr]; exact hy.le, by simp [hd]⟩,hp⟩,hn⟩,hr⟩
  exact interior_subset this

lemma tri_tube [Components 𝕜] (P : ℝ × 𝕜 → Prop)
    (h : ∀ᶠ p in 𝓝 (0,0), P p) :
    ∀ᶠ a in 𝓝 (2:ℝ), ∀ z t u, radial (tri z t u) = a → P (t,u) := by
  let q := fun g : GL2 𝕜 ↦ ((coords g).1.2, (coords g).2)
  have b : ∀ g ∈ pos 𝕜, depth g = 0 → radial g = 2 → ∀ᶠ x in 𝓝 g, P (q x) := by
    intro g hg hd hr
    obtain ⟨k,hk,l,hl,e⟩ := kak (one_mem _) hg
      (by rw [hr, radial_one]) (by rw [hd, depth_orth (one_mem _)])
    have ho : g ∈ orth 𝕜 := by rw [e,mul_one]; exact mul_mem hk.1 hl.1
    have hz : q g = (0,0) := by
      rw [show q g = q (tri 0 0 0 * g) by rw [tri_zero, one_mul]]
      simp only [q, coords_mul_orth _ ho, coords_tri]
    have c : Continuous q := continuous_coords.fst.snd.prodMk continuous_coords.snd
    rw [← hz] at h
    exact (c.tendsto g).eventually h
  filter_upwards [slab_tube 2 (fun x ↦ P (q x)) b] with a ha z t u e
  have l := ha (tri 0 t u) (tri_pos ..) (depth_tri ..) (by simpa only [radial_tri] using e)
  simpa only [q, coords_tri] using l

variable [MeasureSpace 𝕜]


def Shade.Rich (q : Shade 𝕜) : Prop :=
  ∀ (p : Profile), 0 ≤ p.val → ∀ y, 2 ≤ y → 0 < p y →
    ∃ (h : Knob) (a : ℝ), 0 < h.curve 0 ∧ 0 < a ∧ q.profile h = p.scale a

lemma night_rich : night.Rich := fun p ↦ p.exists_odd_knob

lemma sphere_rich : sphere.Rich := fun p ↦ p.exists_complex_knob

variable [BorelSpace 𝕜] [Components 𝕜] [Measure.IsAddHaarMeasure (volume (α := 𝕜))]

lemma Shade.Rich.probe {q : Shade 𝕜} (r : q.Rich)
    (F : GL2 𝕜 → ℂ) (hc : Continuous F) (hF : ∀ h, (q.out h F).re = 0)
    (y : ℝ) (hy : 2 ≤ y)
    (hn : ∀ᶠ v in 𝓝 y, ∀ g ∈ pos 𝕜, radial g = v → 0 ≤ (q.α g * F g).re) :
    ∀ᶠ v in 𝓝 y, ∀ g, depth g = 0 → radial g = v → (q.α g * F g).re = 0 := by
  obtain ⟨p,pn,py,ps⟩ := Profile.exists_profile_nhds y hn
  obtain ⟨h,a,h0,ha,e⟩ := r p pn y hy py
  let c := iwaFactor (𝕜 := 𝕜)
  have cpos : 0 < c := iwa.1
  let f := fun g ↦ (c:ℂ)⁻¹ * q.kernel h g * F g
  have i : Integrable f Measure.haar := (q.density h).integrable_mul hc
  have z : (∫ g, (f g).re ∂Measure.haar) = 0 := by
    specialize hF h
    rw [(q.density h).eval hc] at hF
    exact (integral_re i).trans hF
  have form (g) : (f g).re = (c⁻¹ * h.curve (depth g) * (a * p (radial g))) *
      (q.α g * F g).re := by
    have h : f g = ((c⁻¹ * h.curve (depth g) * (a * p (radial g)) : ℝ) : ℂ) *
        (q.α g * F g) := by
      simp only [f, Shade.kernel, recipe, e, Profile.scale]
      push_cast; ring
    rw [h, Complex.re_ofReal_mul]
  have b (g) : 0 ≤ (f g).re := by
    by_cases hg : g ∈ pos 𝕜
    · rw [form]
      by_cases d : p (radial g) = 0
      · simp [d]
      have := h.curve_nonneg (depth g)
      have pn' : 0 ≤ p (radial g) := pn _
      exact mul_nonneg (by positivity) (ps _ d g hg rfl)
    · simp [f, q.kernel_zero h hg]
  filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) p.smooth.continuous).mem_nhds py]
    with v hv g hd hr
  have l : (f g).re = 0 := by
    by_contra hn'
    have cts : Continuous (fun x ↦ (f x).re) := Complex.continuous_re.comp ((continuous_const.mul (q.kernel_cont h)).mul hc)
    exact (integral_pos_of_integrable_nonneg_nonzero cts i.re b hn').ne' z
  change 0 < p v at hv
  rw [form, hd, hr] at l
  exact (mul_eq_zero.mp l).resolve_left (by positivity)

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Glow -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

lemma night_on {g : GL2 ℝ} (hg : g ∈ pos ℝ) : night.α g = spin g :=
  onPos_eq hg _

def glow (g : GL2 ℝ) : ℂ := 2 / night.α g

lemma glow_cont : Continuous glow := by
  rw [continuous_iff_continuousAt]
  intro g
  by_cases hg : g ∈ pos ℝ
  · exact continuousAt_const.div night.glossy.continuous.continuousAt (night.ne hg)
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [Components.clopen_pos.1.isOpen_compl.mem_nhds hg] with x hx
    simp [glow, night.zero hx]

private def half (h : Knob) (t : ℝ) : ℂ :=
  braid h t / (Real.cosh (t/2) : ℂ)

private lemma glow_tri (h : Knob) (k : rots ℝ) (z t : ℝ) :
    (∫ u, night.kernel h (tri z t u * (k:GL2 ℝ)) * glow (tri z t u * (k:GL2 ℝ))) =
      (h.curve z : ℂ) * half h t := by
  have i : Integrable (fun u => night.kernel h (tri z t u)) :=
    ((night.kernel_cont h).comp (continuous_const.mul GL2.continuous_upper)).integrable_of_hasCompactSupport
      ((night.kernel_compact h).comp_isClosedEmbedding (closed_tri z t))
  rw [half, ← mul_div_assoc, ← night.tri_integral, pair_neg i, ← integral_div]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have pair : night.α (tri z t u) + night.α (tri z t (-u)) =
      2 * (Real.cosh (t/2) : ℂ) * 2 := by
    rw [night_on (tri_pos ..), night_on (tri_pos ..), ← spin_tri_pair z t u]
    ring
  have e : radial (tri z t (-u)) = radial (tri z t u) := by simp [radial_tri]
  have ne := night.ne (mul_mem (tri_pos z t u) k.2.2)
  have : (Real.cosh (t/2) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  simp only [Shade.kernel, recipe, depth_mul, depth_orth k.2.1, depth_tri, add_zero,
    radial_mul_orth _ k.2.1, e, glow, smul_eq_mul]
  rw [← mul_add, pair]
  field_simp

private lemma integral_half (h : Knob) : (∫ t, half h t) = 1 := by
  have ne (t : ℝ) : (Real.cosh (t/2) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  have i : Integrable (half h) := by
    unfold half braid
    simp only [mul_div_assoc]
    have := h.curve_smooth.continuous
    exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      ((h.curve_compact.comp_left Complex.ofReal_zero).mul_right)
  rw [pair_neg i, ← Complex.ofReal_one, ← h.curve_one, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [half, braid, neg_div, neg_neg, Real.cosh_neg, h.curve_even t, smul_eq_mul]
  have := ne t
  field_simp
  rw [Real.cosh_eq]
  push_cast; ring

lemma glow_eval (h : Knob) : night.out h glow = 1 := by
  have step (k : rots ℝ) (z t) :
      (∫ u, night.kernel h (tri z t u * (k:GL2 ℝ)⁻¹) * glow (tri z t u * (k:GL2 ℝ)⁻¹)) =
        (h.curve z : ℂ) * half h t := glow_tri h k⁻¹ z t
  rw [night.eval h glow_cont]
  simp [Shade.showAt, step, integral_const_mul, integral_half,
    integral_complex_ofReal, h.curve_one]

lemma trim {g : GL2 ℝ} (hg : g ∈ pos ℝ) (D : ℝ) :
    ∃ m ∈ pos ℝ, depth m = D ∧ radial m = radial g ∧
      night.α m = night.α g ∧ ∃ s, m = scalar (ray ℝ s) * g := by
  obtain ⟨z,t,u,k,hk,rfl⟩ := exists_tri_rots hg
  let l : rots ℝ := ⟨k,hk⟩
  refine ⟨tri D t u * l, mul_mem (tri_pos ..) hk.2, ?_, ?_, ?_, D-z, ?_⟩
  · rw [depth_mul, depth_tri, depth_orth l.2.1, add_zero]
  · rw [radial_mul_orth _ l.2.1, radial_mul_orth _ hk.1, radial_tri, radial_tri]
  · rw [night.right, night.right _ l, night_on (tri_pos ..), night_on (tri_pos ..)]
    have hsp : spin (tri D t u) = spin (tri z t u) := by
      simp only [spin, tri_a, tri_b, tri_c, tri_d, sqrt_det_tri, val_real_ray,
        sub_eq_add_neg, Real.exp_add]
      simp only [Complex.ofReal_mul, Complex.ofReal_zero]
      have : (Real.exp D : ℂ) ≠ 0 := by simp
      have : (Real.exp z : ℂ) ≠ 0 := by simp
      field_simp
      ring
    rw [hsp]
  · rw [← mul_assoc, scalar_mul_tri, sub_add_cancel]

lemma radial_zero {f : GL2 ℝ → ℂ} (cf : Continuous f)
    (hf : ∀ h, night.out h f = 0)
    (rad : ∀ x ∈ pos ℝ, ∀ y ∈ pos ℝ, radial x = radial y →
      night.α x * f x = night.α y * f y)
    {g : GL2 ℝ} (hg : g ∈ pos ℝ) : f g = 0 := by
  by_contra h
  let c := (night.α g * f g)⁻¹
  let v x := c * f x
  have vr x (hx : x ∈ pos ℝ) y (hy : y ∈ pos ℝ) (e : radial x = radial y) :
      night.α x * v x = night.α y * v y := by
    unfold v
    rw [mul_left_comm, rad x hx y hy e, mul_left_comm]
  have vg : night.α g * v g = 1 := by
    unfold v
    rw [mul_left_comm]
    exact inv_mul_cancel₀ (mul_ne_zero (night.ne hg) h)
  have s := slab_tube (radial g) (fun x => 0 < (night.α x * v x).re) (by
    intro x hx _ e
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp
      (night.glossy.continuous.mul (continuous_const.mul cf)))).mem_nhds
        (show 0 < (night.α x * v x).re from by rw [vr x hx g hg e, vg]; simp))
  have z := night_rich.probe v (continuous_const.mul cf) (fun h => by
      rw [show night.out h v = c * night.out h f from Amp.eval_left _ c cf, hf]; simp)
    (radial g) (radial_floor hg) (by
      filter_upwards [s] with a ha x hx e
      obtain ⟨y,hy,d,r,_⟩ := trim hx 0
      rw [vr x hx y hy r.symm]
      exact (ha y hy d (r.trans e)).le)
  obtain ⟨y,hy,d,r,_⟩ := trim hg 0
  exact (s.self_of_nhds y hy d r).ne' (z.self_of_nhds y d r)

lemma characterize {W : GL2 ℝ → ℂ} (cw : Continuous W) (N : ℂ)
    (center : ∀ z x, W (scalar (ray ℝ z) * x) = W x)
    (left : ∀ (k : rots ℝ) x, W ((k:GL2 ℝ) * x) = night.χ k * W x)
    (right : ∀ (k : rots ℝ) x, W (x * (k:GL2 ℝ)) = night.χ k * W x)
    (eval : ∀ h, night.out h W = N)
    {g : GL2 ℝ} (hg : g ∈ pos ℝ) :
    W g = N * glow g := by
  apply sub_eq_zero.mp
  have c : Continuous (fun g => N * glow g) := continuous_const.mul glow_cont
  have b : Continuous (fun g => W g - N * glow g) := cw.sub c
  refine radial_zero b (fun h => by
    rw [Amp.eval_sub _ cw c, eval,
      Amp.eval_left _ _ glow_cont, glow_eval, mul_one, sub_self]) ?_ hg
  intro x hx y hy e
  simp only [mul_sub, glow]
  congr 1
  · obtain ⟨m,hm,d,r,n,z,q⟩ := trim hx (depth y)
    rw [← n, ← show W m = W x from by rw [q,center]]
    obtain ⟨k,hk,l,hl,mly⟩ := kak hm hy (r.trans e) d
    rw [mly, night.right _ ⟨l,hl⟩, night.left' ⟨k,hk⟩, right ⟨l,hl⟩, left ⟨k,hk⟩]
    have := night.χ_ne ⟨k,hk⟩
    have := night.χ_ne ⟨l,hl⟩
    field_simp
  · have := night.ne hx
    have := night.ne hy
    field_simp

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Gram -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open UpperHalfPlane
open scoped Manifold

namespace Arch

namespace Gram

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y]
variable (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

lemma compact_closure [CompactSpace Y] (V : Submodule ℂ C(Y,ℂ)) {F : X → C(Y,ℂ)}
    (cf : Continuous F) {C : ℝ} (bd : ∀ x, ‖F x‖ ≤ C)
    (hg : ∀ y, ∃ g ∈ V, ∀ t, g t = ∫ x, conj (F x y) * F x t ∂μ)
    (x₀ : X) :
    F x₀ ∈ closure (V : Set C(Y,ℂ)) := by
  let W := V.topologicalClosure
  have hW : IsClosed (W : Set C(Y,ℂ)) := V.isClosed_topologicalClosure
  change F x₀ ∈ W
  apply (Submodule.Quotient.mk_eq_zero W).mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
  intro L
  let A := L.comp W.mkQL
  change A (F x₀) = 0
  have hc : 0 ≤ C := (norm_nonneg _).trans (bd x₀)
  let B (D : C(Y,ℂ) →L[ℂ] ℂ) x := conj (D (F x)) • F x
  have db (D : C(Y,ℂ) →L[ℂ] ℂ) x : ‖D (F x)‖ ≤ ‖D‖ * C := D.le_opNorm_of_le (bd x)
  have bi (D) : Integrable (B D) μ := by
    refine .of_bound (Continuous.aestronglyMeasurable (by unfold B; fun_prop))
      (‖D‖ * C * C) (.of_forall fun x => ?_)
    unfold B
    rw [norm_smul, RCLike.norm_conj]
    exact mul_le_mul (db D x) (bd x) (norm_nonneg _) (by positivity)

  have van : (∫ x, B A x ∂μ) = 0 := by
    ext y
    obtain ⟨g,hg,e⟩ := hg y
    let D := ContinuousMap.evalCLM ℂ y (M := ℂ)
    have he : g = ∫ x, B D x ∂μ := by
      ext t
      rw [ContinuousMap.integral_apply (bi D), e t]
      rfl
    have za : A g = 0 := by
      have : W.mkQL g = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (subset_closure hg)
      rw [show A g = L (W.mkQL g) by rfl, this, map_zero]
    rw [he, ← A.integral_comp_comm (bi D)] at za
    rw [ContinuousMap.integral_apply (bi A)]
    simpa [B, D, mul_comm, ← integral_conj] using congrArg (conj) za
  have ha := congrArg A van
  rw [← A.integral_comp_comm (bi A), map_zero] at ha
  have idn (x) : A (B A x) = ((‖A (F x)‖^2:ℝ):ℂ) := by
    unfold B
    rw [map_smul, smul_eq_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have i := (A.integrable_comp (bi A)).re
  simp only [idn] at i
  simp only [idn, integral_complex_ofReal, Complex.ofReal_eq_zero] at ha
  by_contra h
  exact (integral_pos_of_integrable_nonneg_nonzero (by fun_prop) i
    (fun _ => sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr h))).ne' ha

lemma closure (V : Submodule ℂ C(Y,ℂ)) {F : X → C(Y,ℂ)}
    (cf : Continuous F)
    (bd : ∀ s, IsCompact s → ∃ C, ∀ x y, y ∈ s → ‖F x y‖ ≤ C)
    (hg : ∀ y, ∃ g ∈ V, ∀ t, g t = ∫ x, conj (F x y) * F x t ∂μ)
    (x₀ : X) :
    F x₀ ∈ closure (V : Set C(Y,ℂ)) := by
  rw [mem_closure_iff_frequently,
    (nhds_basis_uniformity' Metric.uniformity_basis_dist.compactConvergenceUniformity).frequently_iff]
  rintro ⟨s,ε⟩ ⟨hs,he⟩
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let r := ContinuousMap.compCLM ℂ ℂ (⟨_,continuous_subtype_val⟩ : C(s,Y))
  obtain ⟨C,hC⟩ := bd s hs
  have br (x) : ‖r (F x)‖ ≤ |C| :=
    (ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun y => (hC x y y.2).trans (le_abs_self C)
  have cl := compact_closure μ (V.map r.toLinearMap) (r.continuous.comp cf) br (fun y => by
    obtain ⟨g,hg,e⟩ := hg y
    exact ⟨r g,⟨g,hg,rfl⟩,fun t => e t⟩) x₀
  obtain ⟨_,⟨g,hg,rfl⟩,h⟩ := Metric.mem_closure_iff.mp cl ε he
  exact ⟨g,fun y hy => lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist ⟨y,hy⟩) h,hg⟩

lemma holo {q : Y → ℍ} {s : ℍ → Y} (cq : Continuous q) (cs : Continuous s)
    (e : ∀ z, q (s z) = z)
    {F : X → Y → ℂ} (cf : Continuous (Function.uncurry F))
    (bd : ∀ k, IsCompact k → ∃ C, ∀ x y, y ∈ k → ‖F x y‖ ≤ C)
    (hg : ∀ y, ∃ g : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
      ∀ t, (∫ x, conj (F x y) * F x t ∂μ) = g (q t)) (x : X) :
    ∃ g : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ ∀ y, F x y = g (q y) := by
  let V : Submodule ℂ C(Y,ℂ) :=
    { carrier := {f | DifferentiableOn ℂ ((f ∘ s) ∘ ofComplex) {z | 0 < z.im} ∧
        ∀ y, f y = f (s (q y))}
/- -/ add_mem' := fun h k => ⟨h.1.add k.1, fun y => congrArg₂ (· + ·) (h.2 y) (k.2 y)⟩
      zero_mem' := ⟨differentiableOn_const 0,fun _ => rfl⟩
      smul_mem' := fun c _ h => ⟨(differentiableOn_const c).mul h.1,
        fun y => congrArg (c * ·) (h.2 y)⟩ }
  let f := ContinuousMap.curry ⟨_,cf⟩
  let p := 𝓝[(V : Set C(Y,ℂ))] (f x)
  have : p.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (closure μ V f.continuous bd (fun y => by
    obtain ⟨g,h,t⟩ := hg y
    refine ⟨⟨_, h.continuous.comp cq⟩,⟨UpperHalfPlane.mdifferentiable_iff.mp ?_,
      fun u => congrArg g (e (q u)).symm⟩, fun _ => (t _).symm⟩
    change MDifferentiable _ _ (fun z => g (q (s z)))
    simpa only [e]) x)
  have ti : Tendsto id p (𝓝 (f x)) := tendsto_id.mono_left nhdsWithin_le_nhds
  let r := ContinuousMap.compCLM ℂ ℂ (⟨s,cs⟩ : C(ℍ,Y))
  have t := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    ((r.continuous.tendsto _).comp ti)
  refine ⟨r (f x), UpperHalfPlane.mdifferentiable_iff.mpr ?_, fun y => ?_⟩
  · exact (t.tendstoLocallyUniformlyOn.comp ofComplex (mapsTo_univ _ _) (fun _ h =>
      (mdifferentiableAt_ofComplex h).continuousAt.continuousWithinAt)).differentiableOn
      (eventually_mem_nhdsWithin.mono fun _ hf => hf.1)
      isOpen_upperHalfPlaneSet
  · exact (isClosed_eq (continuous_eval_const y) (continuous_eval_const (s (q y)))).mem_of_tendsto ti
      (eventually_mem_nhdsWithin.mono fun _ hf => hf.2 y)

end Gram
end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Sky -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

open UpperHalfPlane
open scoped Manifold

def sky (g : GL2 ℝ) : ℍ := g.toGL • UpperHalfPlane.I

def flag (g : GL2 ℝ) : ℂ := letter g / (Real.sqrt ‖(det g : ℝ)‖ : ℂ)

lemma sky_eq {g : GL2 ℝ} (hg : g ∈ pos ℝ) :
    (sky g : ℂ) = (g.a * Complex.I + g.b) / letter g := by
  rw [sky, coe_smul_of_det_pos (by rw [det_toGL]; exact pos_real.mp hg)]
  rfl

def stair (z : ℍ) : GL2 ℝ := upper z.re * diagA (ray ℝ (Real.log z.im))

lemma continuous_stair : Continuous stair := continuous_upper.comp continuous_re |>.mul
  (continuous_diagA.comp (ray_continuous.comp (continuous_im.log fun z => z.im_pos.ne')))

lemma stair_pos (z : ℍ) : stair z ∈ pos ℝ :=
  pos_real.mpr (by simp [stair, val_real_ray, Real.exp_pos])

lemma sky_stair (z : ℍ) : sky (stair z) = z := by
  apply UpperHalfPlane.ext
  rw [sky_eq (stair_pos z)]
  simp [stair, letter, val_real_ray, Real.exp_log z.im_pos]
  rw [add_comm]
  exact Complex.re_add_im z

lemma sqrt_det_ne (g : GL2 ℝ) : (Real.sqrt ‖(det g : ℝ)‖ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (det_norm_pos g)).ne'

lemma flag_cont : Continuous flag :=
  (((Complex.continuous_ofReal.comp GL2.continuous_c).mul continuous_const).add (Complex.continuous_ofReal.comp GL2.continuous_d)).div (Complex.continuous_ofReal.comp (Units.continuous_val.comp GL2.continuous_det).norm.sqrt) sqrt_det_ne

lemma sky_ne (z w : ℍ) : (w : ℂ) - conj (z : ℂ) ≠ 0 := by
  intro h
  have : w.im = -z.im := congrArg Complex.im (sub_eq_zero.mp h)
  linarith [w.im_pos,z.im_pos]

lemma spin_sky {g h : GL2 ℝ} (hg : g ∈ pos ℝ) (hh : h ∈ pos ℝ) :
    spin (g⁻¹ * h) * Complex.I =
      conj (flag g) * flag h * ((sky h : ℂ) - conj (sky g : ℂ)) := by
  let d (x : GL2 ℝ) := Real.sqrt ‖(det x : ℝ)‖
  have ed : (det g : ℝ) = d g ^ 2 := by
    rw [Real.sq_sqrt (det_norm_pos g).le, Real.norm_eq_abs, abs_of_pos (pos_real.mp hg)]
  rw [spin, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
    Real.sqrt_mul (by positivity), Real.sqrt_inv, flag, flag, sky_eq hg, sky_eq hh,
    map_div₀, map_div₀, Complex.conj_ofReal]
  simp only [show ∀ x : GL2 ℝ, Real.sqrt ‖(det x : ℝ)‖ = d x from fun _ => rfl, mul_a, mul_b, mul_c, mul_d,
    inv_a, inv_b, inv_c, inv_d, Units.val_inv_eq_inv_val]
  rw [ed]
  push_cast
  have : (d g : ℂ) ≠ 0 := sqrt_det_ne g
  have : (d h : ℂ) ≠ 0 := sqrt_det_ne h
  have := letter_ne h
  have : conj (letter g) ≠ 0 := by simp [letter_ne]
  field_simp
  apply Complex.ext <;> simp [letter] <;> ring

def beam (z w : ℍ) : ℂ := 2 * Complex.I / ((w : ℂ) - conj (z : ℂ))

lemma glow_sky {g h : GL2 ℝ} (hg : g ∈ pos ℝ) (hh : h ∈ pos ℝ) :
    conj (flag g) * flag h * glow (g⁻¹ * h) = beam (sky g) (sky h) := by
  have p := mul_mem (inv_mem hg) hh
  rw [glow, night_on p, beam, ← mul_div_assoc, div_eq_div_iff (spin_ne p) (sky_ne _ _)]
  linear_combination -2 * spin_sky hg hh

lemma beam_holo (N : ℂ) (z : ℍ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w => N * beam z w) := by
  intro w
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  dsimp only [Function.comp_def, beam]
  have t : DifferentiableAt ℂ (fun c : ℂ => (ofComplex c : ℂ)) (w : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (mdifferentiable_coe w)
  have h1 : DifferentiableAt ℂ (fun c : ℂ => (ofComplex c : ℂ) - conj (z : ℂ)) (w : ℂ) :=
    t.sub_const (conj (z : ℂ))
  have h2 : DifferentiableAt ℂ (fun c : ℂ => (2 * Complex.I : ℂ) / ((ofComplex c : ℂ) - conj (z : ℂ))) (w : ℂ) :=
    (differentiableAt_const (2 * Complex.I)).div h1 (sky_ne z (ofComplex (w : ℂ)))
  exact (differentiableAt_const N).mul h2


lemma sky_cont : Continuous (fun g : pos ℝ => sky g) := by
  rw [isOpenEmbedding_coe.isInducing.continuous_iff]
  simp only [Function.comp_def, sky_eq (Subtype.prop _)]
  have ha : Continuous (fun g : pos ℝ => ((g : GL2 ℝ).a : ℂ)) :=
    Complex.continuous_ofReal.comp (GL2.continuous_a.comp continuous_subtype_val)
  have hb : Continuous (fun g : pos ℝ => ((g : GL2 ℝ).b : ℂ)) :=
    Complex.continuous_ofReal.comp (GL2.continuous_b.comp continuous_subtype_val)
  have hc : Continuous (fun g : pos ℝ => ((g : GL2 ℝ).c : ℂ)) :=
    Complex.continuous_ofReal.comp (GL2.continuous_c.comp continuous_subtype_val)
  have hd : Continuous (fun g : pos ℝ => ((g : GL2 ℝ).d : ℂ)) :=
    Complex.continuous_ofReal.comp (GL2.continuous_d.comp continuous_subtype_val)
  have hnum : Continuous (fun g : pos ℝ => ((g : GL2 ℝ).a : ℂ) * Complex.I + ((g : GL2 ℝ).b : ℂ)) :=
    (ha.mul continuous_const).add hb
  have hden : Continuous (fun g : pos ℝ => letter (g : GL2 ℝ)) :=
    (hc.mul continuous_const).add hd
  exact hnum.div hden (fun g => letter_ne (g : GL2 ℝ))

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X]



lemma rise (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (f : X → GL2 ℝ → ℂ) (cf : Continuous (Function.uncurry f))
    {C : ℝ} (bd : ∀ x g, ‖f x g‖ ≤ C)
    (stationary : ∀ g h,
      (∫ x, conj (f x g) * f x h ∂μ) =
      ∫ x, conj (f x 1) * f x (g⁻¹ * h) ∂μ)
    (center : ∀ x z g, f x (scalar (ray ℝ z) * g) = f x g)
    (right : ∀ x g (k : rots ℝ), f x (g * (k:GL2 ℝ)) = night.χ k * f x g)
    (eval : ∀ h x, night.out h (f x) = f x 1)
    (a : X) :
    ∃ F : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
      ∀ g : GL2 ℝ, 0 < (det g:ℝ) →
        f a g = (Real.sqrt (det g:ℝ) : ℂ) / letter g * F (sky g) := by
  have c (x) : Continuous (f x) := cf.comp (continuous_const.prodMk continuous_id)
  have cn : 0 ≤ C := (norm_nonneg _).trans (bd a 1)
  let W g := ∫ x, conj (f x 1) * f x g ∂μ
  let N := W 1
  have coefficient (g) (hg : g ∈ pos ℝ) : W g = N * glow g := by
    have d : Amp.Dominated μ (fun g x => conj (f x 1) * f x g) :=
      Amp.dominated_of_bound (((cf.comp (continuous_snd.prodMk continuous_const)).star).mul
        (cf.comp continuous_swap))
        (fun _ _ => ⟨C*C, fun _ _ _ => by
          rw [norm_mul,RCLike.norm_conj]
          exact mul_le_mul (bd _ _) (bd _ _) (norm_nonneg _) cn⟩)
    refine characterize d.continuous N (by intros; simp only [center]) ?_ ?_ ?_ hg
    · intro k x
      rw [← inv_inv (k:GL2 ℝ), ← stationary, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have e : f y (k:GL2 ℝ)⁻¹ = night.χ k⁻¹ * f y 1 := by simpa using right y 1 k⁻¹
      dsimp only
      rw [e,map_mul,night.conj_χ,night.χ_inv,inv_inv,mul_assoc]
    · intro k x
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only
      rw [right,mul_left_comm]
    · intro h
      rw [Amp.integral_swap _ d]
      exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [Amp.eval_left _ _ (c x),eval])

  let H x (g : pos ℝ) := flag g * f x g
  have flg := flag_cont.comp (continuous_subtype_val (p := fun x => x ∈ pos ℝ))
  have ch : Continuous (Function.uncurry H) := (flg.comp continuous_snd).mul
    (cf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  refine (Gram.holo μ sky_cont (continuous_stair.subtype_mk stair_pos) sky_stair ch ?bd ?cross a).elim ?_main
  case _main =>
    rintro F ⟨hF,e⟩
    refine ⟨F,hF,fun g gp => ?_⟩
    have e' : flag g * f a g = F (sky g) := e ⟨g,pos_real.mpr gp⟩
    rw [← e', ← abs_of_pos gp, ← Real.norm_eq_abs, flag]
    have := sqrt_det_ne g
    have := letter_ne g
    field_simp
  · intro k hk
    obtain ⟨B,b⟩ := hk.exists_bound_of_continuousOn flg.continuousOn
    refine ⟨|B| * C,fun x g hg => ?_⟩
    unfold H
    rw [norm_mul]
    exact mul_le_mul ((b g hg).trans (le_abs_self _)) (bd x g) (norm_nonneg _) (abs_nonneg _)
  · intro g
    refine ⟨_,beam_holo N (sky g),fun h => ?_⟩
    rw [← glow_sky g.2 h.2, mul_left_comm, ← coefficient _ (mul_mem (inv_mem g.2) h.2)]
    unfold W
    rw [← stationary, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by simp only [H,map_mul]; ring)

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Kernel.GroundFloor -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}



abbrev Latch (K : Type) [Field K] := GL2 K × Multiplicative ℤ



def wall (K : Type) [Field K] [NumberField K] (s : ℝ) :
    Latch K →* GL2 (Ade K) where
  toFun γ := scalar (Ade.dial K s ^ Multiplicative.toAdd γ.2) * GL2.map Ade.diag γ.1
  map_one' := by simp
  map_mul' γ δ := by
    simp only [Prod.snd_mul, toAdd_mul, zpow_add, map_mul, Prod.fst_mul]
    exact (scalar_commute _ _).mul_mul_mul_comm ..

lemma wall_apply (s : ℝ) (γ : Latch K) :
    wall K s γ = scalar (Ade.dial K s ^ Multiplicative.toAdd γ.2) * GL2.map Ade.diag γ.1 := by
  simp [wall]

lemma wall_main (s : ℝ) (g : GL2 K) : wall K s (g, 1) = GL2.map Ade.diag g := by
  simp [wall_apply]

lemma wall_center (s : ℝ) (j : ℤ) :
    wall K s (1, Multiplicative.ofAdd j) = scalar (Ade.dial K s ^ j) := by
  simp [wall_apply]

def Periodic (s : ℝ) (f : (GL2 (Ade K)) → ℂ) : Prop :=
  ∀ γ x, f (wall K s γ * x) = f x

lemma Periodic.main {f : (GL2 (Ade K)) → ℂ} (h : Periodic s f) (g : GL2 K) (x : (GL2 (Ade K))) :
    f (GL2.map Ade.diag g * x) = f x := by
  rw [← wall_main s g, h]

lemma Periodic.center {f : (GL2 (Ade K)) → ℂ} (h : Periodic s f) (x : (GL2 (Ade K))) :
    f (scalar (Ade.dial K s) * x) = f x := by
  simpa only [wall_center, zpow_one] using h (1, Multiplicative.ofAdd 1) x

lemma periodic_of {f : (GL2 (Ade K)) → ℂ}
    (h : ∀ (g : GL2 K) x, f (GL2.map Ade.diag g * x) = f x)
    (hc : ∀ x, f (scalar (Ade.dial K s) * x) = f x) :
    Periodic s f := by
  have aux (j : ℤ) (x : (GL2 (Ade K))) : f (scalar (Ade.dial K s) ^ j * x) = f x := by
    induction j using Int.induction_on with
    | zero => simp
    | succ j ih =>
      rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, mul_assoc, hc, ih]
    | pred j ih =>
      rw [← hc, ← mul_assoc, ← zpow_one_add, ← add_sub_assoc,
  /- -/ add_sub_cancel_left, ih]
  intro γ x
  rw [wall_apply, mul_assoc, map_zpow, aux, h]

lemma countableLatch (K : Type) [Field K] [NumberField K] : Countable (Latch K) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have inj : Function.Injective (fun g : GL2 K => (g.a, g.b, g.c, g.d)) := by
    intro g h e
    simpa [GL2.ext_iff] using e
  have : Countable (GL2 K) := inj.countable
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  infer_instance


structure RoomSpec (s : ℝ) (μ : Measure (GL2 (Ade K))) : Prop where
  light : IsFiniteMeasure μ
  openPos : μ.IsOpenPosMeasure
  unfolds {f : (GL2 (Ade K)) → ℂ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => ∑' γ, f (wall K s γ * x)) μ ∧
    (∫ x, ∑' γ, f (wall K s γ * x) ∂μ) = ∫ x, f x ∂Measure.haar
  right {f : (GL2 (Ade K)) → ℂ} (hc : Continuous f) (hp : Periodic s f)
    (hb : ∃ b : ℝ, ∀ x, ‖f x‖ ≤ b) (g : (GL2 (Ade K))) :
    (∫ x, f (x * g) ∂μ) = ∫ x, f x ∂μ

variable (K)

def room (s : ℝ) : Measure (GL2 (Ade K)) := Classical.epsilon (RoomSpec s)

lemma room_spec (hex : ∃ μ : Measure (GL2 (Ade K)), RoomSpec s μ) :
    RoomSpec s (room K s) := by
  unfold room
  exact Classical.epsilon_spec hex

variable {K}

def kernel (s : ℝ) (f : (GL2 (Ade K)) → ℂ) (x y : (GL2 (Ade K))) : ℂ :=
  ∑' γ, f (x⁻¹ * wall K s γ * y)

def tr (s : ℝ) (σ : (GL2 (Ade K)) → (GL2 (Ade K))) (f : (GL2 (Ade K)) → ℂ) : ℂ :=
  ∫ x, kernel s f x (σ x) ∂room K s

variable (K)



structure FloorAt (s : ℝ) : Prop extends RoomSpec s (room K s) where
  discrete {C : Set (GL2 (Ade K))} (hC : IsCompact C) : (wall K s ⁻¹' C).Finite
  injective : Function.Injective (wall K s)
  siegel : ∃ C : Set (GL2 (Ade K)), IsCompact C ∧ ∀ x : (GL2 (Ade K)),
    ∃ γ, ∃ n : ℕ, ∃ c ∈ C, x = wall K s γ * diagA (Ade.dial K s ^ n) * c
  depart {C : Set (Ade K)} (hC : IsCompact C) :
    ∀ᶠ n : ℕ in atTop, ∀ y : K,
      (Ade.dial K s : Ade K) ^ n * Ade.diag y ∈ C → y = 0


class GroundFloor : Prop where
  floorAt (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 0 < s) : FloorAt K s

export GroundFloor (floorAt)

end OAI.NumberTheory.RankCircuits.LT.Kernel
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Dawn -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

open Kernel

variable (v : Spot ℚ none)

private def iso : ℝ →+* v.F := (v.real v.deg_rat).symm

private def send : GL2 ℝ →* GL2 (Ade ℚ) :=
  v.place.postG.comp (GL2.map (iso v))

private def embed : ℝˣ →* v.Fˣ := Units.map (iso v).toMonoidHom

private lemma iso_eq (t : ℝ) : iso v t = algebraMap _ _ t := by
  rw [iso, v.real_def]
  exact v.ground_symm _ _

private lemma dial_eq (x : ℝ) :
    Ade.dial ℚ x = v.place.postU (embed v (ray ℝ x)) := by
  apply Units.ext
  change Ade.post none (algebraMap _ _ (Real.exp x)) = v.place.post (iso v (ray ℝ x))
  rw [Place.post_def]
  apply congrArg (Ade.post none)
  change _ = v.post _
  apply B.ext_spot
  intro w
  obtain rfl : w = v := Subsingleton.elim ..
  rw [Spot.read_post, val_real_ray, iso_eq]
  exact w.read_algebraMap _

private lemma embed_pos (x : ℝ) : 0 < v.real v.deg_rat (embed v (ray ℝ x)) := by
  change 0 < v.real v.deg_rat ((v.real v.deg_rat).symm (ray ℝ x))
  rw [RingEquiv.apply_symm_apply, val_real_ray]
  exact Real.exp_pos _

private lemma send_scalar (u : ℝˣ) :
    send v (scalar u) = scalar (v.place.postU (embed v u)) := by
  rw [send,MonoidHom.comp_apply, map_scalar, Place.postG_scalar]
  rfl

theorem zenith [GroundFloor] : Zenith := by
  constructor
  intro v f cf bd left odd center fixed a
  obtain ⟨C,b⟩ := bd
  let F x g := f (x * send v g)
  have cs : Continuous (send v) :=
    v.place.continuous_postG.comp (map_continuous (v.realG v.deg_rat).symm)
  have c : Continuous (Function.uncurry F) := cf.comp (continuous_fst.mul (cs.comp continuous_snd))
  have cx (x) : Continuous (F x) := c.comp (continuous_const.prodMk continuous_id)
  have p : Periodic 1 f := periodic_of left (fun x => by
    rw [dial_eq v, (scalar_commute x _).eq, center _ (embed_pos _ _)])
  have fodd x g : F x (g * scalar (-1)) = -F x g := by
    have e : embed v (-1) = -1 := Units.ext (by simp [embed])
    unfold F
    rw [map_mul, send_scalar, e, ← mul_assoc, odd]
  have eval h x : night.out h (F x) = f x := by
    rw [← h.real_eval_odd (cx x) (fodd x)]
    have l := congrFun (fixed h) x
    have r : h.ade v = h.real.push (send v) := h.ade_real v v.deg_rat
    rw [r, Amp.act, Amp.push_apply _ cs (show Continuous (fun y => f (x * y)) from cf.comp (continuous_const.mul continuous_id))] at l
    exact l

  rw [← show iso v = algebraMap _ _ from RingHom.ext (iso_eq v)]
  have fl := floorAt ℚ zero_lt_one
  have := fl.light
  have := fl.openPos
  refine rise (room ℚ 1) F c (fun _ _ => b _) ?_ ?_ ?_ ?_ a
  · intro g h
    let A x := conj (F x g) * F x h
    have shift := fl.right (f := A) ((Complex.continuous_conj.comp (cf.comp (continuous_id.mul continuous_const))).mul (cf.comp (continuous_id.mul continuous_const)))
      (fun γ x => by simp only [A, F, mul_assoc, p γ])
      ⟨C*C, fun x => by
        unfold A; rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (b _) (b _) (norm_nonneg _) ((norm_nonneg _).trans (b 1))⟩
      (send v g)⁻¹
    simpa [A, F, mul_assoc] using shift.symm
  · intro x z g
    rw [(scalar_commute g _).eq]
    unfold F
    rw [map_mul, send_scalar, ← mul_assoc, center _ (embed_pos _ _)]
  · obtain ⟨h⟩ := knobs_exist
    intro x g k
    have act (g) : F x g = (night.out h).act (F x) g := by
      rw [Amp.act, show (fun y => F x (g*y)) = F (x * send v g) by ext; simp [F,mul_assoc]]
      exact (eval _ _).symm
    rw [act, night.act_rotate h k (cx x), ← act]
  · intro h x
    rw [eval]
    simp [F]

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Auxiliary -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open scoped Topology

namespace Flight

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]


def Aux (t : Flight F E) (S : Set Nat.Primes)
    (P : ∀ p : Nat.Primes, Spot E (some p) → Prop) : Prop :=
  ∀ U : ∀ p : Nat.Primes, Set (B E (some p)), (∀ p, U p ∈ 𝓝 1) →
    ∃ p ∈ S, ∃ w : Spot E (some p), P p w ∧ t.Split (w.under t.i) ∧
      ∃ α : E, ‖w.diag α‖ = ‖(p.val : w.F)‖ ∧
        (∀ (q : Nat.Primes) (v : Spot E (some q)), v.place ≠ w.place → ‖v.diag α‖ = 1) ∧
        (∀ q ∉ S, B.diag (some q) α ∈ U q)
end Flight
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Ball -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}


def Spot.ballG (v : Spot K r) : Subgroup (GL2 v.F) :=
  if r.isNone then ⊥ else GL.integral v.int

def B.ballG (K : Type) [Field K] [NumberField K] (r : Row) : Subgroup (GL2 (B K r)) :=
  if r.isNone then ⊥ else GL.integral (B.int K r)

abbrev Place.ballG (v : Place K) := v.spot.ballG

namespace Spot

@[simp] lemma ballG_none (v : Spot K none) : v.ballG = ⊥ := by simp [ballG]

lemma ballG_some (v : Spot K (some p)) : v.ballG = GL.integral v.int := by simp [ballG]

lemma ballG_compact (v : Spot K r) : IsCompact (v.ballG : Set (GL2 v.F)) := by
  cases r
  · simp
  rw [ballG_some]; exact GL.compact_integral v.int_compact

lemma ballG_open (v : Spot K (some p)) : IsOpen (v.ballG : Set (GL2 v.F)) := by
  rw [ballG_some]; exact GL.open_integral v.int_open

variable {v : Spot K (some p)}

lemma mem_ballG {x : GL2 v.F} :
    x ∈ v.ballG ↔ ‖x.a‖ ≤ 1 ∧ ‖x.b‖ ≤ 1 ∧ ‖x.c‖ ≤ 1 ∧ ‖x.d‖ ≤ 1 ∧ ‖(det x : v.F)‖ = 1 := by
  rw [ballG_some]
  have eqn : ‖GL.invdet x‖ ≤ 1 ↔ 1 ≤ ‖(det x : v.F)‖ := by
    rw [GL.invdet_eq, Units.val_inv_eq_inv_val, norm_inv,
      inv_le_one₀ (norm_pos_iff.mpr (det x).ne_zero)]
  constructor
  · intro h
    have d := GL.det_mem h
    simp only [GL.mem_integral, mem_int, eqn] at *
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,d.antisymm h.2.2.2.2⟩
  · simp only [GL.mem_integral, mem_int, eqn]
    exact fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e.ge⟩

lemma upper_mem_ballG {z : v.F} : upper z ∈ v.ballG ↔ ‖z‖ ≤ 1 := by simp [ballG_some]
lemma lower_mem_ballG {z : v.F} : lower z ∈ v.ballG ↔ ‖z‖ ≤ 1 := by simp [ballG_some]
lemma turn_mem_ballG (v : Spot K (some p)) : turn ∈ v.ballG := by simp [ballG_some]

lemma diagA_mem_ballG {z : v.Fˣ} : diagA z ∈ v.ballG ↔ ‖(z : v.F)‖ = 1 := by
  simp [mem_ballG, and_iff_right_of_imp]
  exact le_of_eq

lemma diagD_mem_ballG {z : v.Fˣ} : diagD z ∈ v.ballG ↔ ‖(z : v.F)‖ = 1 := by
  simp [mem_ballG, and_iff_right_of_imp]
  exact le_of_eq

lemma scalar_mem_ballG {z : v.Fˣ} : scalar z ∈ v.ballG ↔ ‖(z : v.F)‖ = 1 := by
  constructor
  · intro h
    have e := (mem_ballG.mp h).2.2.2.2
    simp at e
    rcases e with e|e <;> linarith [norm_nonneg (z : v.F)]
  · intro h; simp [mem_ballG, h]

lemma mapG_ballG {u : Spot K r} {w : Spot L r} (f : K →+* L) (h : w.under f = u)
    {x : GL2 u.F} : mapG f h x ∈ w.ballG ↔ x ∈ u.ballG := by
  cases r
  · simp only [ballG_none, Subgroup.mem_bot]
    exact map_eq_one_iff _ (GL2.map_injective _ (Spot.map f h).injective)
  · simp [ballG_some, GL.mem_integral]

end Spot

lemma Place.ballG_compact (v : Place K) : IsCompact (v.ballG : Set (GL2 v.F)) :=
  v.spot.ballG_compact

lemma Place.ballG_open (v : Place K) (h : v.row ≠ none) : IsOpen (v.ballG : Set (GL2 v.F)) := by
  rcases v with ⟨_|p,v⟩
  · exact (h rfl).elim
  exact v.ballG_open

namespace B

@[simp] lemma ballG_none : ballG K none = ⊥ := by simp [ballG]

lemma ballG_some : ballG K (some p) = GL.integral (int K (some p)) := by simp [ballG]

lemma ballG_compact : IsCompact (ballG K r : Set (GL2 (B K r))) := by
  cases r
  · simp
  rw [ballG_some]; exact GL.compact_integral int_compact

lemma ballG_open : IsOpen (ballG K (some p) : Set (GL2 (B K (some p)))) := by
  rw [ballG_some]; exact GL.open_integral int_open

lemma mapG_ballG (f : K →+* L) {x : GL2 (B K r)} :
    mapG r f x ∈ ballG L r ↔ x ∈ ballG K r := by
  cases r
  · simp only [ballG_none, Subgroup.mem_bot]
    exact map_eq_one_iff _ (GL2.map_injective _ (map_isometry _ f).injective)
  · simp only [ballG_some, GL.mem_integral, GL.invdet_map, map_a, map_b, map_c, map_d, map_int]

lemma ballG_iff {x : GL2 (B K r)} :
    x ∈ ballG K r ↔ ∀ v : Spot K r, v.readG x ∈ v.ballG := by
  cases r
  · simp only [ballG_none, Spot.ballG_none, Subgroup.mem_bot]
    exact ⟨by rintro rfl; simp, fun h => ext_readG (by simp [h])⟩
  simp only [ballG_some, Spot.ballG_some, GL.mem_integral, GL.invdet_map, map_a, map_b,
    map_c, map_d, int_iff, forall_and]

end B

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Average -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open scoped Pointwise
variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {A B D : Amp G} {s t : Set G} {f g : G → ℂ} {C C' : ℝ}

variable {K L : Subgroup G}


structure Avg (A : Amp G) (K : Subgroup G) : Prop where
  within : A.Within K
  mass : A.mass = 1
  left : ∀ x ∈ K, point x * A = A

lemma Avg.eq_of_right (h : A.Avg K) (b : B.Within K) (m : B.mass = 1)
    (r : ∀ x ∈ K, B * point x = B) : B = A := by
  have e := b.mul_of_point_mul h.left
  rw [m,one_smul,h.within.mul_of_mul_point r,h.mass,one_smul] at e
  exact e

lemma Avg.star_eq (h : A.Avg K) : star A = A := by
  apply h.eq_of_right
  · exact h.within.star.mono (fun x hx => (K.inv_mem_iff).mp hx)
  · rw [mass_star,h.mass,star_one]
  intro x hx
  rw [← inv_inv x, ← star_point, ← star_mul,h.left _ (K.inv_mem hx)]

lemma Avg.right (h : A.Avg K) (x : G) (hx : x ∈ K) : A * point x = A := by
  rw [← h.star_eq, ← inv_inv x, ← star_point, ← star_mul,h.left _ (K.inv_mem hx)]

lemma Avg.unique (h : A.Avg K) (h' : B.Avg K) : A = B :=
  h'.eq_of_right h.within h.mass h.right

lemma Avg.mirror_eq (h : A.Avg K) : A.mirror = A := by
  apply h.eq_of_right h.within.mirror
  · rw [mass_mirror,h.mass,star_one]
  intro x hx
  rw [← mirror_point x, ← mirror_mul,h.right x hx]

lemma Avg.push_inv (h : A.Avg K) : A.push (·⁻¹) = A := by
  have := h.star_eq; rwa [star_def,h.mirror_eq] at this

lemma Avg.mul_of_left (h : A.Avg K) (e : ∀ x ∈ K, point x * B = B) :
    A * B = B := by rw [h.within.mul_of_point_mul e,h.mass,one_smul]

lemma Avg.mul_of_right (h : A.Avg K) (e : ∀ x ∈ K, B * point x = B) :
    B * A = B := by rw [h.within.mul_of_mul_point e,h.mass,one_smul]

lemma Avg.mul_eq_iff (h : A.Avg K) : A * B = B ↔ ∀ x ∈ K, point x * B = B :=
  ⟨fun e x hx => by rw [← e, ← mul_assoc,h.left x hx], h.mul_of_left⟩

lemma Avg.rightMul_eq_iff (h : A.Avg K) : B * A = B ↔ ∀ x ∈ K, B * point x = B :=
  ⟨fun e x hx => by rw [← e,mul_assoc,h.right x hx], h.mul_of_right⟩

lemma Avg.idem (h : A.Avg K) : A * A = A := h.mul_of_left h.left

lemma Avg.push_of_surj (h : A.Avg K) {J : Subgroup H} {p : G → H}
    (c : Continuous p) (e : p '' (K : Set G) = J)
    (m : ∀ x ∈ K, ∀ y ∈ K, p (x*y) = p x * p y) :
    (A.push p).Avg J := by
  constructor
  · rw [← e]; exact h.within.push p
  · rw [mass_push _ c,h.mass]
  intro x hz
  obtain ⟨x,hx,rfl⟩ := show x ∈ p '' (K : Set G) by rw [e]; exact hz
  trans (point x * A).push p
  · rw [point_mul_push,push_push _ c (by fun_prop),point_mul_push,push_push _ (by fun_prop) c]
    exact h.within.push_eq (by fun_prop) (by fun_prop) (fun y hy => (m x hx y hy).symm)
  rw [h.left x hx]

lemma Avg.push (h : A.Avg K) {M : Type*} [FunLike M G H] [MonoidHomClass M G H]
    {p : M} (hp : Continuous p) : (A.push p).Avg (K.map p) :=
  h.push_of_surj hp rfl (fun _ _ _ _ => map_mul ..)

lemma Avg.prod {B : Amp H} {J : Subgroup H} (h : A.Avg K) (h' : B.Avg J) :
    (A.prod B).Avg (K.prod J) := by
  refine ⟨h.within.prod h'.within, ?_, ?_⟩
  · rw [mass_prod,h.mass,h'.mass,mul_one]
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  rw [← point_prod_point, ← prod_mul,h.left x hx,h'.left y hy]

lemma sandwich_apply (A B D : Amp G) (hf : Continuous f) :
    (A*D*B) f = D (fun x => (A * point x * B) f) := by
  rw [mul_assoc,mul_apply _ _ hf]
  simp only [mul_assoc, mul_apply _ _ hf]
  
  have e (a : G) : (D * B) (fun b => f (a*b)) =
      D (fun x => B (fun b => f (a*(x*b)))) :=
    mul_apply D B (by fun_prop)
  simp_rw [e]
  rw [A.swap D (B.continuous (hf.comp (continuous_fst.fst.mul (continuous_fst.snd.mul continuous_snd))))]
  refine congrArg _ (funext fun x => congrArg _ (funext fun a => ?_))
  exact (point_mul_apply x B (f := fun b => f (a*b)) (by fun_prop)).symm

lemma Within.sandwich (h : D.Within s) {P : Amp G}
    (e : ∀ x ∈ s, A * point x * B = P) :
    A * D * B = D.mass • P := by
  apply Amp.ext; intro f hf
  rw [sandwich_apply _ _ _ hf,smul_apply, ← eval_const]
  refine h ?_ continuous_const (fun x hx => by rw [e x hx])
  simp_rw [mul_apply _ _ hf]
  
  simp_rw [mul_point_apply A _ (f := fun a => B fun b => f (a*b)) (B.continuous (hf.comp continuous_mul))]
  exact A.continuous (B.continuous (hf.comp ((continuous_fst.snd.mul continuous_fst.fst).mul continuous_snd)))

lemma Avg.factor {J : Subgroup G} (h : D.Avg J) (a : A.Avg K) (b : B.Avg L)
    (k : K ≤ J) (l : L ≤ J) (fac : (J : Set G) ⊆ (K : Set G) * (L : Set G)) :
    D = A * B := by
  have e (x) (hx : x ∈ J) : A * point x * B = A * B := by
    obtain ⟨y,hy,z,hz,rfl⟩ := fac hx
    rw [point_mul, ← mul_assoc A,a.right y hy,mul_assoc,b.left z hz]
  have r := h.within.sandwich e
  rwa [h.mass,one_smul,a.mul_of_left (fun x hx => h.left x (k hx)),
    b.mul_of_right (fun x hx => h.right x (l hx))] at r

lemma avg_one : (1 : Amp G).Avg ⊥ := by
  refine ⟨within_point 1,mass_one,?_⟩
  rintro x (rfl : x = 1)
  rw [point_one,mul_one]

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Haar -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open scoped Pointwise
variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {A B D : Amp G} {s t : Set G} {f g : G → ℂ} {C C' : ℝ}

open MeasureTheory

section compact
variable [CompactSpace G]

section
variable [MeasurableSpace G] [BorelSpace G]

omit [CompactSpace G] in
lemma Density.avg_top {μ : Measure G} [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (h : A.Density μ (fun _ => 1)) : A.Avg ⊤ := by
  refine ⟨within_univ _, ?_, fun x _ => (h.point_mul x).eq h⟩
  rw [h.mass]; simp

lemma avg_prob (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    (ofDensity μ (fun _ => 1)).Avg ⊤ :=
  (density_ofDensity μ continuous_const (.of_compactSpace _)).avg_top

end

lemma prob_top [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (Measure.haarMeasure (G := G) ⊤) :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

local instance [MeasurableSpace G] [BorelSpace G] : IsProbabilityMeasure (Measure.haarMeasure (G := G) ⊤) := prob_top

lemma exists_avg_top : ∃ A : Amp G, A.Avg ⊤ := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  exact ⟨_,avg_prob (Measure.haarMeasure ⊤)⟩


def haar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] :
    Amp G := exists_avg_top.choose

lemma avg_haar : (haar G).Avg ⊤ := exists_avg_top.choose_spec

lemma density_haar [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    (haar G).Density μ (fun _ => 1) := by
  rw [avg_haar.unique (avg_prob μ)]
  exact density_ofDensity μ continuous_const (.of_compactSpace _)

lemma haar_apply [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] (hf : Continuous f) :
    haar G f = ∫ x, f x ∂μ := by
  simpa using (density_haar μ).eval hf

lemma bound_haar : (haar G).Bound 1 Set.univ := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  simpa [Function.support] using (density_haar (Measure.haarMeasure (G := G) ⊤)).bound

end compact

variable {K : Subgroup G}


def sub (K : Subgroup G) : Amp G := by
  classical
  exact if h : CompactSpace K then (haar K).push K.subtype else 0

lemma sub_eq_haar [CompactSpace K] : sub K = (haar K).push K.subtype := by
  rw [sub,dite_eq_left (inferInstance : CompactSpace K)]

lemma sub_of_not_compact (h : ¬IsCompact (K : Set G)) : sub K = 0 := by
  rw [sub,dite_eq_right (show ¬ CompactSpace K from mt isCompact_iff_compactSpace.mpr h)]

lemma avg_sub (h : IsCompact (K : Set G)) : (sub K).Avg K := by
  have := isCompact_iff_compactSpace.mp h
  rw [sub_eq_haar]
  apply avg_haar.push_of_surj continuous_subtype_val
  · simp
  · intros; rfl

lemma sub_bound (K : Subgroup G) : (sub K).Bound 1 K := by
  by_cases h : IsCompact (K : Set G)
  · have := isCompact_iff_compactSpace.mp h
    rw [sub_eq_haar]
    exact (bound_haar.push K.subtype).mono le_rfl (by rintro _ ⟨x,_,rfl⟩; exact x.2)
  rw [sub_of_not_compact h]
  exact (bound_zero _).mono zero_le_one (Set.Subset.refl _)

lemma sub_within (K : Subgroup G) : (sub K).Within K := (sub_bound K).within

@[simp] lemma sub_star_eq (K : Subgroup G) : star (sub K) = sub K := by
  by_cases h : IsCompact (K : Set G)
  · exact (avg_sub h).star_eq
  rw [sub_of_not_compact h,star_zero]

lemma sub_left {x : G} (hx : x ∈ K) : point x * sub K = sub K := by
  by_cases h : IsCompact (K : Set G)
  · exact (avg_sub h).left x hx
  rw [sub_of_not_compact h,mul_zero]

lemma sub_right {x : G} (hx : x ∈ K) : sub K * point x = sub K := by
  by_cases h : IsCompact (K : Set G)
  · exact (avg_sub h).right x hx
  rw [sub_of_not_compact h,zero_mul]

@[simp] lemma sub_idem (K : Subgroup G) : sub K * sub K = sub K := by
  by_cases h : IsCompact (K : Set G)
  · exact (avg_sub h).idem
  rw [sub_of_not_compact h,zero_mul]

lemma mass_sub_of_compact (h : IsCompact (K : Set G)) : (sub K).mass = 1 :=
  (avg_sub h).mass

@[simp] lemma sub_bot_eq : sub (⊥ : Subgroup G) = 1 :=
  (avg_sub (by simp)).unique avg_one

@[simp] lemma sub_top_eq [CompactSpace G] : sub (⊤ : Subgroup G) = haar G :=
  (avg_sub isCompact_univ).unique avg_haar

lemma sub_push_map (h : IsCompact (K : Set G)) {p : G →* H} (c : Continuous p) :
    (sub K).push p = sub (K.map p) :=
  ((avg_sub h).push c).unique (avg_sub (h.image c))

lemma sub_prod_eq {J : Subgroup H} (h : IsCompact (K : Set G)) (j : IsCompact (J : Set H)) :
    sub (K.prod J) = (sub K).prod (sub J) :=
  (avg_sub (h.prod j)).unique ((avg_sub h).prod (avg_sub j))

variable {J L : Subgroup G}

lemma sub_factor (h : IsCompact (K : Set G)) (l : IsCompact (L : Set G))
    (fac : (J : Set G) = (K : Set G) * (L : Set G)) :
    sub J = sub K * sub L := by
  have j : IsCompact (J : Set G) := fac.symm ▸ h.mul l
  refine (avg_sub j).factor (avg_sub h) (avg_sub l) ?_ ?_ fac.subset
  · intro x hx
    exact fac.symm.subset ⟨x,hx,1,L.one_mem,mul_one _⟩
  · intro x hx
    exact fac.symm.subset ⟨1,K.one_mem,x,hx,one_mul _⟩

lemma smaller_mul_sub (h : IsCompact (K : Set G)) (e : K ≤ L) :
    sub K * sub L = sub L :=
  (avg_sub h).mul_of_left (fun _ hx => sub_left (e hx))

lemma sub_mul_smaller (h : IsCompact (K : Set G)) (e : K ≤ L) :
    sub L * sub K = sub L :=
  (avg_sub h).mul_of_right (fun _ hx => sub_right (e hx))

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Terrace -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open Filter Topology

namespace Amp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A B : Amp G} {K J : Subgroup G}

lemma Avg.fixed_iff (h : A.Avg K) {f : G → ℂ} (hf : Continuous f) :
    A.act f = f ↔ ∀ g, ∀ k ∈ K, f (g*k) = f g := by
  constructor
  · intro e g k hk
    rw [← e, ← point_act k (A.continuous_act hf), ← mul_act _ _ hf, h.left _ hk]
  · intro e
    funext g
    rw [act_eq]
    calc
      _ = A (fun _ => f g) :=
        h.within (by fun_prop) continuous_const (fun k hk => e g k hk)
      _ = _ := by rw [eval_const, h.mass, one_mul]

lemma Avg.terrace (h : A.Avg K) (h' : B.Avg J)
    (l : J ≤ K) {ι : Type*} [Fintype ι] (r : ι → G)
    (hr : ∀ i, r i ∈ K)
    (cover : ∀ g ∈ K, ∃ i, (r i)⁻¹ * g ∈ J)
    (sep : ∀ i j, (r i)⁻¹ * r j ∈ J → i = j) :
    (Fintype.card ι : ℂ) • A = ∑ i, point (r i) * B := by
  have e (g) (hg : g ∈ K) :
      point g * (∑ i, point (r i) * B) = (∑ i, point (r i) * B) := by
    rw [Finset.mul_sum]
    choose j hj using fun i => cover _ (K.mul_mem hg (hr i))
    have hj' : Function.Injective j := by
      intro i i' hii'
      apply sep
      have := J.mul_mem (J.inv_mem (hj i)) (hj i')
      simpa [hii', mul_assoc] using this
    refine Fintype.sum_bijective j ((Finite.injective_iff_bijective).mp hj') _ _ fun i => ?_
    have := congrArg (point (r (j i)) * ·) (h'.left _ (hj i))
    rw [← mul_assoc, ← point_mul, mul_inv_cancel_left, point_mul, mul_assoc] at this
    exact this
  rw [← h.mul_of_left e, Finset.mul_sum]
  have e' (i : ι) : A * (point (r i) * B) = A := by
    rw [← mul_assoc, h.right _ (hr i)]
    exact h'.mul_of_right fun g hg => h.right g (l hg)
  simp_rw [e', Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

lemma Avg.commutes_normalizing (h : A.Avg K) (x : G)
    (e : ∀ g, x⁻¹ * g * x ∈ K ↔ g ∈ K) : Commute A (point x) := by
  calc
    A * point x = A * point x * A := by
      symm
      apply h.mul_of_right
      intro g hg
      have h' : x * g * x⁻¹ ∈ K := (e _).mp (by simpa [mul_assoc])
      have := congrArg (· * point x) (h.right _ h')
      rw [mul_assoc, ← point_mul, inv_mul_cancel_right, point_mul, ← mul_assoc] at this
      exact this
    _ = point x * A := by
      rw [mul_assoc]
      apply h.mul_of_left
      intro g hg
      have := congrArg (point x * ·) (h.left _ ((e _).mpr hg))
      rw [← mul_assoc, ← point_mul, mul_assoc x⁻¹, mul_inv_cancel_left, point_mul, mul_assoc] at this
      exact this

end Amp

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Sphere -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

def rootQ : ℂ := (Real.sqrt v.size : ℝ)

def eK : Amp (GL2 (Ade K)) := (Amp.sub v.ballG).push v.place.postG

def Z : Amp (GL2 (Ade K)) := point (scalar v.P)

def T : Amp (GL2 (Ade K)) :=
  (v.rootQ + v.rootQ⁻¹) • (v.eK * point (diagA v.P) * v.eK)

lemma rootQ_sq : v.rootQ^2 = v.size := by
  rw [rootQ, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

lemma rootQ_ne_zero : v.rootQ ≠ 0 := by
  have : 0 < v.size := Nat.pow_pos p.prop.pos
  unfold rootQ
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr this)).ne'

lemma eK_avg : v.eK.Avg (v.ballG.map v.place.postG) :=
  (avg_sub v.ballG_compact).push v.place.continuous_postG

@[simp] lemma eK_mul_self : v.eK * v.eK = v.eK := v.eK_avg.idem

@[simp] lemma star_eK : star v.eK = v.eK := v.eK_avg.star_eq

lemma point_mul_eK {x} (hx : x ∈ v.ballG) :
    point (v.place.postG x) * v.eK = v.eK :=
  v.eK_avg.left _ ⟨x,hx,rfl⟩

lemma eK_mul_point {x} (hx : x ∈ v.ballG) :
    v.eK * point (v.place.postG x) = v.eK :=
  v.eK_avg.right _ ⟨x,hx,rfl⟩

lemma eK_act_fixed {f : GL2 (Ade K) → ℂ} (hf : Continuous f) :
    v.eK.act f = f ↔ ∀ g, ∀ k ∈ v.ballG, f (g * v.place.postG k) = f g := by
  rw [v.eK_avg.fixed_iff hf]
  simp

@[simp] lemma eK_mul_T : v.eK * v.T = v.T := by
  rw [T, mul_smul_comm, ← mul_assoc, ← mul_assoc, eK_mul_self]

@[simp] lemma T_mul_eK : v.T * v.eK = v.T := by
  rw [T, smul_mul_assoc, mul_assoc, eK_mul_self]

lemma Z_commute (A : Amp (GL2 (Ade K))) : Commute v.Z A :=
  (A.within_univ.commute_of_point fun _ _ =>
    (scalar_commute ..).symm.map pointHom).symm

@[simp] lemma star_Z_mul_Z : star v.Z * v.Z = 1 := by
  rw [Z, star_point, ← point_mul, inv_mul_cancel, point_one]

end Spot

end OAI.NumberTheory.RankCircuits.LT
end
end
end

