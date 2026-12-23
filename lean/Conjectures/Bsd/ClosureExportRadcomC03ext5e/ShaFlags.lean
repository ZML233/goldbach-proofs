import Mathlib
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Bsd.ClosureExportRadcomC03ext5a
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureExportRadcomC03ext5e.ARSum

/-! ShaFiniteness Flags layer for 5e: 16 files (Sub, Basis, Maps, Calculus, Push, CutAdd,
Lives, Levels, Spread, Coalesce, Convex, LevelsApprox, LevelsLaw, LevelsPush,
LevelsTopology, SimpleDensity), mapped onto SeedC03.ShaFiniteness / SeedC03.HeckeWeil.AR. -/

noncomputable section

noncomputable section

open Filter Set Conjectures.Bsd.SeedC03.HeckeWeil.AR Topology

namespace CompleteSublattice

section
variable {L : Type*} [CompleteLattice L] (S : CompleteSublattice L)

theorem sup_mem {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S :=
  S.supClosed' hx hy

theorem inf_mem {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  S.infClosed' hx hy

theorem iSup_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ S) : ⨆ i, f i ∈ S :=
  sSupClosed (range_subset_iff.mpr h)

theorem iInf_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ S) : ⨅ i, f i ∈ S :=
  sInfClosed (range_subset_iff.mpr h)

instance : InfSet (CompleteSublattice L) where
  sInf t := mk' {x | ∀ s ∈ t, x ∈ s}
    (fun _ h s hs => sSupClosed fun _ hu => h hu s hs)
    (fun _ h s hs => sInfClosed fun _ hu => h hu s hs)

-- These lemmas concern the lattice of sublattices, not the elements of a
-- sublattice of sets as in Mathlib.Order.CompleteLattice.SetLike.
@[simp] lemma Family.mem_sInf {x : L} {t : Set (CompleteSublattice L)} :
    x ∈ sInf t ↔ ∀ s ∈ t, x ∈ s := Iff.rfl

instance : CompleteLattice (CompleteSublattice L) where
  __ := completeLatticeOfInf _ fun _ =>
    ⟨fun s hs _ h => Family.mem_sInf.mp h s hs, fun _ h _ hx => Family.mem_sInf.mpr fun _ hs => h hs hx⟩
  top := ⊤
  le_top _ _ _ := mem_univ _
  inf s t := mk' (s ∩ t : Set L)
    (fun _ h => ⟨sSupClosed fun _ hu => (h hu).1, sSupClosed fun _ hu => (h hu).2⟩)
    (fun _ h => ⟨sInfClosed fun _ hu => (h hu).1, sInfClosed fun _ hu => (h hu).2⟩)
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h k _ hx := ⟨h hx, k hx⟩

@[simp] lemma Family.mem_iInf {x : L} {ι : Sort*} {f : ι → CompleteSublattice L} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by simp [iInf]

@[simp] lemma Family.mem_inf {x : L} {s t : CompleteSublattice L} :
    x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t := Iff.rfl

@[simp] lemma Family.mem_top (x : L) : x ∈ (⊤ : CompleteSublattice L) := mem_univ _

lemma Family.ext {s t : CompleteSublattice L} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t :=
  SetLike.ext h

end
end CompleteSublattice

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

lemma tendsto_finset_sup {ι L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [SupConvergenceClass L] (f : ι → L) :
    Tendsto (fun s : Finset ι => s.sup f) atTop (𝓝 (⨆ i, f i)) := by
  have : (⨆ s : Finset ι, s.sup f) = ⨆ i, f i :=
    le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup _ i)
      (iSup_le fun i => le_iSup_of_le {i} (by simp))
  rw [← this]
  exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)

lemma tendsto_finset_inf {ι L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [InfConvergenceClass L] (f : ι → L) :
    Tendsto (fun s : Finset ι => s.inf f) atTop (𝓝 (⨅ i, f i)) :=
  tendsto_finset_sup (L := Lᵒᵈ) f

variable {L : Type*} [RankLat L]

lemma gap_le_dist (x y : L) : gap x y ≤ dist x y := by
  rw [dist_eq_d1]
  exact le_add_of_nonneg_right (gap_nonneg ..)

lemma gap_iSup_le {ι : Type*} (f : ι → L) (x : L) {b : ι → ℝ} {r : ℝ}
    (hb : HasSum b r) (h : ∀ i, gap (f i) x ≤ b i) :
    gap (⨆ i, f i) x ≤ r :=
  le_of_tendsto_of_tendsto' ((tendsto_finset_sup f).gap tendsto_const_nhds) hb
    (fun s => (gap_sup_sum s f x).trans (Finset.sum_le_sum fun i _ => h i))

end Conjectures.Bsd.SeedC03.ShaFiniteness

namespace CompleteSublattice

open Conjectures.Bsd.SeedC03.ShaFiniteness

variable {L : Type*} [RankLat L]

/-- Constructor from closure under finite operations and limits. -/
def ofClosed (s : Set L) (bot : ⊥ ∈ s) (top : ⊤ ∈ s)
    (sup : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊔ y ∈ s)
    (inf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s) (cl : IsClosed s) :
    CompleteSublattice L where
  carrier := s
  supClosed' _ hx _ hy := sup hx hy
  infClosed' _ hx _ hy := inf hx hy
  sSupClosed' t h := by
    rw [sSup_eq_iSup']
    exact cl.mem_of_tendsto (tendsto_finset_sup _) (.of_forall fun _ =>
      Finset.sup_mem s bot (fun _ hx _ hy => sup hx hy) _ _ fun i _ => h i.property)
  sInfClosed' t h := by
    rw [sInf_eq_iInf']
    exact cl.mem_of_tendsto (tendsto_finset_inf _) (.of_forall fun _ =>
      Finset.inf_mem s top (fun _ hx _ hy => inf hx hy) _ _ fun i _ => h i.property)

lemma isClosed (S : CompleteSublattice L) : IsClosed (S : Set L) := by
  apply isClosed_of_closure_subset
  intro x hx
  let y := sInf ((S : Set L) ∩ Ici x)
  have ym : y ∈ S := sInfClosed inter_subset_left
  have xy : x ≤ y := le_sInf fun _ h => h.2
  suffices yx : y ≤ x from le_antisymm yx xy ▸ ym
  by_contra ne
  have pos : 0 < gap y x := by
    rw [gap_of_ge xy]
    exact sub_pos_of_lt (strictMono_len (lt_of_le_not_ge xy ne))
  obtain ⟨ε, εpos, εlt⟩ := exists_between pos
  let b := fun n : ℕ => ε / 2 / 2 ^ n
  have sum : HasSum b ε := hasSum_geometric_two' _
  choose f fm fd using fun n => Metric.mem_closure_iff.mp hx (b n) (by unfold b; positivity)
  have d n : dist (f n) x ≤ b n := by rw [dist_comm]; exact (fd n).le
  have lim : Tendsto f atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) d sum.summable.tendsto_atTop_zero)
  have yi : y ≤ ⨆ i, f i := sInf_le
    ⟨S.iSup_mem fm, le_of_tendsto' lim (le_iSup _)⟩
  exact εlt.not_ge ((gap_mono_left yi x).trans
    (gap_iSup_le f x sum fun n => (gap_le_dist ..).trans (d n)))

variable (S : CompleteSublattice L)

instance : ValLat S where
  len x := len (x : L)
  len_mono _ _ h := len_mono h
  len_val x y := len_val (x : L) y

instance : RankLat S where
  len_bot := len_bot (L := L)
  dist_eq_d1 x y := dist_eq_d1 (x : L) y
  strict := ⟨fun _ _ h => strictMono_len (L := L) h⟩
  complete := S.isClosed.completeSpace_coe

lemma len_eq (x : S) : len x = len (x : L) := rfl
lemma gap_eq (x y : S) : gap x y = gap (x : L) y := rfl
lemma total_eq : total S = total L := rfl

end CompleteSublattice

namespace Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set

variable {L : Type*} [RankLat L]

/-- Sublattice including top and bottom, to be used as a dense set of cuts. -/
structure IsBasisLattice (D : Set L) : Prop extends IsSublattice D where
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D

theorem isBasisLattice_univ : IsBasisLattice (univ : Set L) :=
  ⟨isSublattice_univ, trivial, trivial⟩


namespace IsBasisLattice

variable {D E : Set L} (h : IsBasisLattice D)
include h

theorem inter (k : IsBasisLattice E) : IsBasisLattice (D ∩ E) :=
  ⟨h.1.inter k.1, ⟨h.bot_mem, k.bot_mem⟩, ⟨h.top_mem, k.top_mem⟩⟩

theorem sup_mem ⦃a b : L⦄ (ha : a ∈ D) (hb : b ∈ D) : a ⊔ b ∈ D :=
  h.supClosed ha hb

theorem inf_mem ⦃a b : L⦄ (ha : a ∈ D) (hb : b ∈ D) : a ⊓ b ∈ D :=
  h.infClosed ha hb

theorem ofClosure : IsBasisLattice (closure D) where
  supClosed _ ha _ hb := map_mem_closure₂ continuous_sup ha hb (fun _ a _ b => h.sup_mem a b)
  infClosed _ ha _ hb := map_mem_closure₂ continuous_inf ha hb (fun _ a _ b => h.inf_mem a b)
  bot_mem := subset_closure h.bot_mem
  top_mem := subset_closure h.top_mem

/-- Metric closure as a complete sublattice. -/
def complete (h : IsBasisLattice D) : CompleteSublattice L :=
  .ofClosed (closure D) h.ofClosure.bot_mem h.ofClosure.top_mem
    h.ofClosure.sup_mem h.ofClosure.inf_mem isClosed_closure

theorem mem_complete {x : L} : x ∈ h.complete ↔ x ∈ closure D := Iff.rfl

theorem subset_complete : D ⊆ h.complete := subset_closure

theorem restrict (S : CompleteSublattice L) : IsBasisLattice {x : S | (x : L) ∈ D} where
  supClosed _ ha _ hb := h.sup_mem ha hb
  infClosed _ ha _ hb := h.inf_mem ha hb
  bot_mem := h.bot_mem
  top_mem := h.top_mem

theorem dense : Dense {x : h.complete | (x : L) ∈ D} :=
  Subtype.dense_iff.mpr <| closure_mono (fun x hx => ⟨⟨x, h.subset_complete hx⟩, hx, rfl⟩)

end IsBasisLattice
end Conjectures.Bsd.SeedC03.ShaFiniteness

section

open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem CompleteSublattice.isBasisLattice {L : Type*} [RankLat L] (S : CompleteSublattice L) :
    IsBasisLattice (S : Set L) :=
  ⟨S.toSublattice.isSublattice, S.bot_mem, S.top_mem⟩

end


noncomputable section

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {L M : Type*} [RankLat L] [RankLat M]

/-- Pushable on flags with length cost c. -/
structure Push (c : ℝ) (f : L → M) : Prop where
  nonneg : 0 ≤ c
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤
  gap_le (U V : L) : gap (f U) (f V) ≤ c * gap U V

/-- Length-scaling (preserves single score laws up to scaling). -/
structure Grade (c : ℝ) (f : L → M) : Prop where
  nonneg : 0 ≤ c
  top : f ⊤ = ⊤
  mono : Monotone f
  len_eq (U : L) : len (f U) = c * len U

/-- Embedding up to scaling. -/
structure Embed (c : ℝ) (f : L → M) : Prop extends Grade c f where
  inf (U V : L) : f (U ⊓ V) = f U ⊓ f V

/-- Flag push by a cut map, via assembly of target cuts. -/
def push {X Y : Type*} [Flags X] [Flags Y] (f : Obj X → Obj Y) (x : X) : Y :=
  assemble Y (fun t => f (cut x t))

universe u v

/-- Same on canonical flag types, to help type inference. -/
abbrev pushF [FTh L] [FTh M] (f : L → M) : F L → F M := push f

/-- Length-preserving order isomorphism. -/
structure RIso (L M : Type*) [RankLat L] [RankLat M] where
  toOrderIso : L ≃o M
  len_eq : ∀ U, len (toOrderIso U) = len U

namespace RIso

instance : CoeFun (RIso L M) (fun _ => L → M) := ⟨fun e => e.toOrderIso⟩

lemma ext {f g : RIso L M} (h : ∀ U, f U = g U) : f = g := by
  cases f
  cases g
  congr
  exact DFunLike.ext _ _ h

def refl (L : Type*) [RankLat L] : RIso L L :=
  ⟨OrderIso.refl L, fun _ => rfl⟩

def symm (e : RIso L M) : RIso M L :=
  ⟨e.toOrderIso.symm, fun V => (e.len_eq _).symm.trans
    (congrArg len (e.toOrderIso.apply_symm_apply V))⟩

def trans {N : Type*} [RankLat N] (e : RIso L M) (f : RIso M N) : RIso L N :=
  ⟨e.toOrderIso.trans f.toOrderIso, fun U => (f.len_eq _).trans (e.len_eq U)⟩

instance : Group (RIso L L) where
  one := refl L
  mul e f := f.trans e
  inv := symm
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  mul_assoc _ _ _ := ext fun _ => rfl
  inv_mul_cancel e := ext e.toOrderIso.symm_apply_apply

end RIso
end Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

instance : CutAPI := cutAPI
instance : StrikeAPI := strikeAPI
instance : DisplAPI := displAPI
instance : ScoreAPI := scoreAPI

end Conjectures.Bsd.SeedC03.ShaFiniteness

noncomputable section

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open scoped unitInterval ENNReal

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {X Y Z : Type*} [Flags X] [Flags Y] [Flags Z]
variable {c d : ℝ}

namespace Push

section
variable {f : L → M} {g : M → N}

theorem id : Push 1 (id : L → L) where
  nonneg := zero_le_one
  bot := rfl
  top := rfl
  gap_le _ _ := (one_mul _).symm.le

lemma comp (q : Push d g) (p : Push c f) : Push (d * c) (g ∘ f) where
  nonneg := mul_nonneg q.nonneg p.nonneg
  bot := by rw [Function.comp_apply, p.bot, q.bot]
  top := by rw [Function.comp_apply, p.top, q.top]
  gap_le _ _ := by
    rw [mul_assoc]
    exact (q.gap_le ..).trans (mul_le_mul_of_nonneg_left (p.gap_le ..) q.nonneg)

lemma weaken (p : Push c f) (h : c ≤ d) : Push d f where
  nonneg := p.nonneg.trans h
  bot := p.bot
  top := p.top
  gap_le _ _ := (p.gap_le ..).trans (mul_le_mul_of_nonneg_right h (gap_nonneg ..))

variable (p : Push c f)
include p

lemma mono : Monotone f := by
  intro U V h
  have k := p.gap_le U V
  rw [gap_of_le h, mul_zero] at k
  exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))

lemma dist_le (U V : L) : dist (f U) (f V) ≤ c * dist U V := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, mul_add]
  exact add_le_add (p.gap_le ..) (p.gap_le ..)

lemma len_le (U : L) : len (f U) ≤ c * len U := by simpa [p.bot] using p.dist_le U ⊥

lemma total_le : total M ≤ c * total L := by simpa [p.top] using p.len_le ⊤

lemma lipschitz : LipschitzWith ⟨c, p.nonneg⟩ f := .of_dist_le_mul p.dist_le

lemma continuous : Continuous f := p.lipschitz.continuous

lemma abs_tail_le (u : ℝ → L) (t : ℝ) :
    |tailLen (fun t => f (u t)) t| ≤ c * |tailLen u t| := by
  unfold tailLen
  split
  · rw [abs_sub_comm, abs_sub_comm (len (u t)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _)),
      abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
    simpa [p.top] using p.dist_le (u t) ⊤
  · simpa [abs_of_nonneg (len_nonneg _)] using p.len_le (u t)

lemma isFil {u : ℝ → L} (h : IsFil u) : IsFil fun t => f (u t) := by
  have a : Antitone (fun t => f (u t)) := p.mono.comp_antitone h.anti
  refine ⟨a, fun t => p.continuous.continuousAt.comp_continuousWithinAt (h.left t), ?_⟩
  apply (h.tail.abs.const_mul c).mono'
  · exact ((measurable_const.add measurable_id'.norm).mul
      ((len_mono.comp_antitone a).measurable.sub
        (measurable_const.ite measurableSet_Iic measurable_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (p.abs_tail_le ..) (abs_nonneg _)

end

variable {f : Obj X → Obj Y} (p : Push c f)
include p

lemma cut_push (x : X) (t : ℝ) : cut (push f x : Y) t = f (cut x t) :=
  congrFun (cut_assemble (p.isFil (isFil_cut x))) t

lemma push_mono : Monotone (push f : X → Y) := by
  intro x y h
  rw [le_iff_cut]
  intro t
  rw [p.cut_push, p.cut_push]
  exact p.mono (cut_mono h t)

lemma push_zero : push f (0 : X) = (0 : Y) := by
  refine cut_ext fun t => ?_
  rw [p.cut_push, cut_zero, cut_zero]
  split
  · exact p.top
  · exact p.bot

lemma push_shift (x : X) (s : ℝ) : push f (shift x s) = shift (push f x : Y) s := by
  refine cut_ext fun t => ?_
  rw [cut_shift, p.cut_push, p.cut_push, cut_shift]

lemma push_anchor (s : ℝ) : push f (anchor s : X) = (anchor s : Y) := by
  rw [anchor, anchor, p.push_shift, p.push_zero]

lemma push_ind (U : Obj X) : push f (ind U : X) = (ind (f U) : Y) := by
  refine cut_ext fun t => ?_
  rw [p.cut_push, cut_ind, cut_ind, apply_ite f, apply_ite f, p.top, p.bot]

lemma push_dil (s : ℝ) (x : X) : push f (dil s x) = dil s (push f x : Y) := by
  rcases le_or_gt s 0 with h|h
  · rw [dil_nonpos h, dil_nonpos h, p.push_zero]
  · refine cut_ext fun t => ?_
    rw [cut_dil h, p.cut_push, p.cut_push, cut_dil h]

lemma push_clip (x : X) (a b : ℝ) : push f (clip x a b) = clip (push f x : Y) a b := by
  refine cut_ext fun t => ?_
  rw [cut_clip, p.cut_push, p.cut_push, cut_clip, apply_ite f, apply_ite f, p.top, p.bot]

lemma gap_push_le (x y : X) : gap (push f x : Y) (push f y) ≤ c * gap x y := by
  rw [← integral_gap_cut, ← integral_gap_cut x, ← integral_const_mul]
  refine integral_mono (integrable_gap_cut ..) ((integrable_gap_cut ..).const_mul _) fun t => ?_
  rw [p.cut_push, p.cut_push]
  exact p.gap_le ..

lemma d1_push_le (x y : X) : d1 (push f x : Y) (push f y) ≤ c * d1 x y := by
  rw [d1, d1, mul_add]
  exact add_le_add (p.gap_push_le ..) (p.gap_push_le ..)

lemma call_push_le (x y : X) (s : ℝ) :
    call (push f x : Y) (push f y) s ≤ c * call x y s := by
  rw [call, ← p.push_shift]
  exact p.gap_push_le ..

lemma dist_push_sq_le (x y : X) : dist (push f x : Y) (push f y) ^ 2 ≤ c * dist x y ^ 2 := by
  rw [← area_bt, ← area_bt, area, area, mul_left_comm c, ← integral_const_mul c]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) (by norm_num)
  · exact Integrable.add (integrableOn_call ..) (integrableOn_call ..)
  · exact (Integrable.add (integrableOn_call ..) (integrableOn_call ..)).const_mul _
  · intro t
    dsimp only
    rw [mul_add]
    exact add_le_add (p.call_push_le ..) (p.call_push_le ..)

lemma size_push_sq_le (x : X) : size (push f x : Y) ^ 2 ≤ c * size x ^ 2 := by
  simpa only [size, p.push_zero] using p.dist_push_sq_le x 0

lemma lipschitz_push : LipschitzWith (Real.sqrt c).toNNReal (push f : X → Y) := by
  refine .of_dist_le_mul fun x y => (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt p.nonneg]
  exact p.dist_push_sq_le ..

lemma continuous_push : Continuous (push f : X → Y) :=
  p.lipschitz_push.continuous

lemma push_comp {g : Obj Y → Obj Z} (q : Push d g) (x : X) :
    push (g ∘ f) x = (push g (push f x : Y) : Z) := by
  refine cut_ext fun t => ?_
  rw [(q.comp p).cut_push, q.cut_push, p.cut_push]
  rfl

end Push

lemma push_id (x : X) : push id x = x :=
  cut_ext fun _ => Push.id.cut_push ..

lemma chord_defect {A B : Type*} [Cat A] [Cat B] {f : A → B}
    (h : ∀ x y, dist (f x) (f y) ^ 2 ≤ c * dist x y ^ 2) (x y : A) (t : I) :
    dist (f (chord x y t)) (chord (f x) (f y) t) ^ 2 ≤
      (1 - t) * t * (c * dist x y ^ 2 - dist (f x) (f y) ^ 2) := by
  refine (cn ..).trans ((sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (h ..) (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left (h ..) t.2.1)) le_rfl).trans_eq ?_)
  rw [dist_chord_left, dist_chord_right]
  ring

lemma Push.push_chord {f : Obj X → Obj Y} (p : Push c f) {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) (t : I) :
    push f (chord x y t) = chord (push f x : Y) (push f y) t := by
  have k := chord_defect p.dist_push_sq_le x y t
  rw [h, sub_self, mul_zero] at k
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _)))

lemma Push.push_cadd {f : Obj X → Obj Y} (p : Push c f) {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) :
    push f (cadd x y) = cadd (push f x : Y) (push f y) := by
  rw [cadd_eq, cadd_eq, p.push_dil, p.push_chord h]

namespace Grade

section
variable {f : L → M} (p : Grade c f)
include p

lemma bot : f ⊥ = ⊥ := len_eq_zero.mp (by rw [p.len_eq, len_bot, mul_zero])

lemma total_eq : total M = c * total L := by simpa [p.top] using p.len_eq ⊤

lemma toPush : Push c f where
  nonneg := p.nonneg
  bot := p.bot
  top := p.top
  gap_le U V := by
    rw [gap, gap, mul_sub, ← p.len_eq, ← p.len_eq]
    exact sub_le_sub le_rfl (len_mono (le_inf (p.mono inf_le_left) (p.mono inf_le_right)))

lemma comp {g : N → L} (q : Grade d g) : Grade (c * d) (f ∘ g) where
  nonneg := mul_nonneg p.nonneg q.nonneg
  top := by rw [Function.comp_apply, q.top, p.top]
  mono := p.mono.comp q.mono
  len_eq _ := by rw [Function.comp_apply, p.len_eq, q.len_eq, mul_assoc]

end

end Grade

section Law
variable {x y : X} {z w : Y}

lemma tail_displ' (x : X) (t : ℝ) :
    displ 0 x (Set.Ici t) = ENNReal.ofReal (len (cut x t)) := by
  rw [← tail_displ, ofReal_measureReal]

lemma marginal_scale (hc : 0 ≤ c)
    (h : ∀ t, len (cut z t) = c * len (cut x t)) :
    displ 0 z = ENNReal.ofReal c • displ 0 x := by
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [tail_displ', Measure.smul_apply, tail_displ', h, ENNReal.ofReal_mul hc, smul_eq_mul]

instance finite_smul_ofReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)

lemma displ_scale_of_call (hc : 0 ≤ c)
    (h : ∀ t, call z w t = c * call x y t) :
    displ z w = ENNReal.ofReal c • displ x y := by
  refine displ_unique ((displ_int ..).smul_measure ENNReal.ofReal_ne_top) ?_
  intro t
  rw [h, ← displ_call, strike, strike, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hc]

lemma dist_sq_of_displ (hc : 0 ≤ c)
    (h : displ z w = ENNReal.ofReal c • displ x y) :
    dist z w ^ 2 = c * dist x y ^ 2 := by
  rw [← displ_second (bt_tight _) (bt_tight _), h, integral_smul_measure,
    displ_second (bt_tight _) (bt_tight _), smul_eq_mul, ENNReal.toReal_ofReal hc]

end Law

namespace Grade

variable {f : Obj X → Obj Y} (p : Grade c f)
include p

lemma rate_eq : rate Y = c * rate X := by rw [← total_obj, ← total_obj]; exact p.total_eq

lemma marginal_push (x : X) :
    displ 0 (push f x : Y) = ENNReal.ofReal c • displ 0 x :=
  marginal_scale p.nonneg fun t => by rw [p.toPush.cut_push, p.len_eq]

lemma len_push (x : X) : len (push f x : Y) = c * len x := by
  have h := @LawTheory.displ_mean Y inferInstance inferInstance 0 (push f x : Y)
  rw [p.marginal_push, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal p.nonneg, displ_mean,
    len_zero, len_zero, sub_zero, sub_zero] at h
  exact h.symm

lemma size_push_sq (x : X) : size (push f x : Y) ^ 2 = c * size x ^ 2 := by
  rw [size, size, dist_comm, dist_comm x]
  exact dist_sq_of_displ p.nonneg (p.marginal_push x)

lemma le_pair_push (x y : X) :
    c * pair x y ≤ pair (push f x : Y) (push f y) := by
  rw [pair, pair, p.size_push_sq, p.size_push_sq, ← mul_div_assoc, mul_sub, mul_add]
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl (p.toPush.dist_push_sq_le ..)) (by norm_num)

lemma displ_push_of_dist {x y : X}
    (h : dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2) :
    displ (push f x : Y) (push f y) = ENNReal.ofReal c • displ x y := by
  refine (strike_dominance (displ_sq ..) ((displ_sq ..).smul_measure ENNReal.ofReal_ne_top)
    ?_ ?_ ?_).resolve_right ?_
  · rw [displ_mass, measureReal_def, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal p.nonneg, ← measureReal_def,
      displ_mass, p.rate_eq]
  · rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal p.nonneg,
      displ_mean, displ_mean, p.len_push, p.len_push, mul_sub]
  · intro t
    rw [displ_call, strike, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal p.nonneg, ← strike, displ_call]
    exact p.toPush.call_push_le ..
  · rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal p.nonneg,
      displ_area, displ_area, area_bt, area_bt, h]
    exact lt_irrefl _

end Grade

namespace Embed

lemma id : Embed 1 (id : L → L) where
  nonneg := zero_le_one
  top := rfl
  mono := monotone_id
  len_eq _ := (one_mul _).symm
  inf _ _ := rfl

section
variable {f : L → M} (p : Embed c f)
include p

lemma toPush : Push c f := p.toGrade.toPush

lemma comp {g : N → L} (q : Embed d g) : Embed (c * d) (f ∘ g) where
  toGrade := p.toGrade.comp q.toGrade
  inf _ _ := by simp [q.inf, p.inf]

lemma gap_eq (U V : L) : gap (f U) (f V) = c * gap U V := by
  rw [gap, gap, ← p.inf, p.len_eq, p.len_eq, mul_sub]

lemma dist_eq (U V : L) : dist (f U) (f V) = c * dist U V := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, p.gap_eq, p.gap_eq, mul_add]

lemma sup (U V : L) : f (U ⊔ V) = f U ⊔ f V := by
  symm
  refine eq_of_len_eq (sup_le (p.mono le_sup_left) (p.mono le_sup_right)) ?_
  have h := p.gap_eq U V
  rw [gap_eq_sup, gap_eq_sup, mul_sub, ← p.len_eq, ← p.len_eq] at h
  exact sub_left_inj.mp h

lemma injective (h : 0 < c) : Function.Injective f := by
  intro x y e
  have k := p.dist_eq x y
  rw [e, dist_self] at k
  exact dist_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left h.ne')

end

variable {f : Obj X → Obj Y} (p : Embed c f)
include p

lemma gap_push (x y : X) :
    gap (push f x : Y) (push f y) = c * gap x y := by
  rw [← integral_gap_cut, ← integral_gap_cut x, ← integral_const_mul]
  simp_rw [p.toPush.cut_push, p.gap_eq]

lemma call_push (x y : X) (s : ℝ) :
    call (push f x : Y) (push f y) s = c * call x y s := by
  rw [call, ← p.toPush.push_shift, p.gap_push, call]

lemma displ_push (x y : X) :
    displ (push f x : Y) (push f y) = ENNReal.ofReal c • displ x y :=
  displ_scale_of_call p.nonneg (p.call_push x y)

lemma dist_push_sq (x y : X) :
    dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2 :=
  dist_sq_of_displ p.nonneg (p.displ_push x y)

lemma pair_push (x y : X) :
    pair (push f x : Y) (push f y) = c * pair x y := by
  rw [pair, pair, p.dist_push_sq, p.toGrade.size_push_sq, p.toGrade.size_push_sq,
    ← mul_div_assoc, mul_sub, mul_add]

lemma push_chord (x y : X) (t : I) :
    push f (chord x y t) = chord (push f x : Y) (push f y) t :=
  p.toPush.push_chord (p.dist_push_sq ..) t

lemma push_cadd (x y : X) :
    push f (cadd x y) = cadd (push f x : Y) (push f y) :=
  p.toPush.push_cadd (p.dist_push_sq ..)

lemma push_inf (x y : X) :
    push f (x ⊓ y) = (push f x : Y) ⊓ push f y := by
  apply cut_ext; intro t
  rw [cut_inf, p.toPush.cut_push, p.toPush.cut_push, p.toPush.cut_push, cut_inf, p.inf]

lemma push_sup (x y : X) :
    push f (x ⊔ y) = (push f x : Y) ⊔ push f y := by
  apply cut_ext; intro t
  rw [cut_sup, p.toPush.cut_push, p.toPush.cut_push, p.toPush.cut_push, cut_sup, p.sup]

end Embed

namespace RIso

lemma embed (e : RIso L M) : Embed 1 e where
  nonneg := zero_le_one
  top := e.toOrderIso.map_top
  mono := e.toOrderIso.monotone
  len_eq x := (e.len_eq x).trans (one_mul _).symm
  inf := e.toOrderIso.map_inf

lemma toPush (e : RIso L M) : Push 1 e := e.embed.toPush

@[simp] lemma trans_apply (e : RIso L M) (f : RIso M N) (x : L) :
    e.trans f x = f (e x) := rfl

@[simp] lemma one_apply (x : L) : (1 : RIso L L) x = x := rfl

@[simp] lemma mul_apply (e f : RIso L L) (x : L) : (e * f) x = e (f x) := rfl

@[simp] lemma symm_apply_apply (e : RIso L M) (x : L) : e.symm (e x) = x :=
  e.toOrderIso.symm_apply_apply _

@[simp] lemma apply_symm_apply (e : RIso L M) (x : M) : e (e.symm x) = x :=
  e.toOrderIso.apply_symm_apply _

@[simp] lemma inv_apply_apply (e : RIso L L) (x : L) : e⁻¹ (e x) = x :=
  e.toOrderIso.symm_apply_apply _

@[simp] lemma apply_inv_apply (e : RIso L L) (x : L) : e (e⁻¹ x) = x :=
  e.toOrderIso.apply_symm_apply _

variable (e : RIso (Obj X) (Obj Y))

lemma isometry_push : Isometry (push e : X → Y) := by
  refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [e.embed.dist_push_sq, one_mul]

lemma symm_push_push (x : X) : push e.symm (push e x : Y) = x := by
  apply cut_ext; intro t
  rw [e.symm.toPush.cut_push, e.toPush.cut_push, e.symm_apply_apply]

lemma push_symm_push (y : Y) : push e (push e.symm y : X) = y :=
  e.symm.symm_push_push y

end RIso
end Conjectures.Bsd.SeedC03.ShaFiniteness

noncomputable section

open MeasureTheory Filter

namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {X : Type*} [Flags X] {S : Set X}

/-- The (distributive) complete sublattice corresponding to a maximal flat. -/
def MaxFlat.lattice [CutTheory X] (h : MaxFlat S) : CompleteSublattice (Obj X) :=
  .ofClosed {U | ind U ∈ S} h.patch.bot_mem h.patch.top_mem
    (fun {_ _} => h.patch.sup_mem) (fun {_ _} => h.patch.inf_mem) (h.closed.preimage continuous_ind)

lemma MaxFlat.mem_lattice [CutTheory X] (h : MaxFlat S) {U : Obj X} :
    U ∈ h.lattice ↔ ind U ∈ S := Iff.rfl

namespace ScoreLaw

variable {μ : Measure (X → ℝ)} {c : ℝ} (h : ScoreLaw S μ c)
include h

lemma seen_mono {U V} (hu : ind U ∈ S) (hv : ind V ∈ S) (le : U ≤ V) :
    seen U ≤ᵐ[μ] seen V := by
  have e := h.seen_inf hu hv
  rw [inf_eq_left.mpr le] at e
  filter_upwards [e] with ω hw
  exact fun hU => (hw.mp hU).2

lemma seen_le_iff [CutTheory X] (hs : MaxFlat S)
    {U V} (hu : ind U ∈ S) (hv : ind V ∈ S) (hc : c ≠ 0 := by exact one_ne_zero) :
    seen U ≤ᵐ[μ] seen V ↔ U ≤ V := by
  refine ⟨fun le => ?_, h.seen_mono hu hv⟩
  apply inf_eq_left.mp
  apply eq_of_len_eq inf_le_left
  apply mul_left_cancel₀ hc
  rw [← h.measure_seen (hs.patch.inf_mem hu hv), ← h.measure_seen hu]
  apply measureReal_congr
  refine (h.seen_inf hu hv).trans ?_
  filter_upwards [le] with ω hω
  exact ⟨fun hw => hw.1, fun hw => ⟨hw, hω hw⟩⟩

end ScoreLaw

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]

lemma inf_le_cut_cadd (x y : X) (a b : ℝ) :
    cut x a ⊓ cut y b ≤ cut (cadd x y) (a + b) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  have hu := hs.cut_mem hx a
  have hv := hs.cut_mem hy b
  apply (h.seen_le_iff hs (hs.patch.inf_mem hu hv) (hs.cut_mem hz _)).mp
  filter_upwards [h.seen_inf hu hv, h.seen_cut hx a, h.seen_cut hy b, h.seen_cut hz (a + b),
    h.ae_cadd hx hy] with ω hinf hca hcb hcz hcad
  intro hw
  have h1 := hinf.mp hw
  have h2 := hca.mp h1.1
  have h3 := hcb.mp h1.2
  exact hcz.mpr (by linarith)

lemma cut_cadd_le (x y : X) {s t : ℝ} (hst : s < t) :
    cut (cadd x y) t ≤ ⨆ a, cut x a ⊓ cut y (s - a) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hs.scores
  have hz := hs.flat.cadd_mem hx hy
  let U a := cut x a ⊓ cut y (s - a)
  let V := ⨆ a, U a
  have hu a : ind (U a) ∈ S := hs.patch.inf_mem (hs.cut_mem hx a) (hs.cut_mem hy _)
  have hv : ind V ∈ S := hs.lattice.iSup_mem (f := U) hu
  have hr : ∀ᵐ ω ∂μ, ∀ a : ℚ, (a : ℝ) ≤ ω x → s - a ≤ ω y → ω ∈ seen V := by
    rw [ae_all_iff]
    intro a
    filter_upwards [h.seen_inf (hs.cut_mem hx (a : ℝ)) (hs.cut_mem hy (s - a)),
      h.seen_cut hx (a : ℝ), h.seen_cut hy (s - a), h.seen_mono (hu _) hv (le_iSup U _)]
      with ω hinf hca hcb hmono
    intro ha hb
    exact hmono (hinf.mpr ⟨hca.mpr ha, hcb.mpr hb⟩)
  apply (h.seen_le_iff hs (hs.cut_mem hz t) hv).mp
  filter_upwards [hr, h.seen_cut hz t, h.ae_cadd hx hy] with ω hr hcz hcad
  intro ht
  have ht' : t ≤ ω (cadd x y) := hcz.mp ht
  obtain ⟨a, ha, hb⟩ := exists_rat_btwn (show s - ω y < ω x by linarith)
  exact hr a hb.le (by linarith)

omit [CutTheory X] [ScoreTheory X] in
lemma le_cut_of_forall_lt {x : X} {U : Obj X} {t : ℝ} (h : ∀ s, s < t → U ≤ cut x s) :
    U ≤ cut x t :=
  ge_of_tendsto ((isFil_cut x).left t |>.mono Set.Iio_subset_Iic_self)
    (mem_of_superset self_mem_nhdsWithin h)

lemma cut_cadd (x y : X) (t : ℝ) :
    cut (cadd x y) t = ⨅ s < t, ⨆ a, cut x a ⊓ cut y (s - a) := by
  refine le_antisymm (le_iInf₂ fun s hs => cut_cadd_le x y hs) ?_
  refine le_cut_of_forall_lt fun s hs => iInf₂_le_of_le s hs <| iSup_le fun a => ?_
  simpa using inf_le_cut_cadd x y a (s - a)

end Conjectures.Bsd.SeedC03.ShaFiniteness

noncomputable section

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {X : Type*} [Flags X]

/-- All upper cuts of the flag are in the sublattice. -/
def Lives (D : CompleteSublattice (Obj X)) (x : X) : Prop :=
  ∀ t, cut x t ∈ D

variable {D E : CompleteSublattice (Obj X)} {x y : X}

lemma Lives.mono (h : D ≤ E) (hx : Lives D x) : Lives E x :=
  fun t => h (hx t)

lemma lives_ind {U : Obj X} : Lives D (ind U) ↔ U ∈ D := by
  constructor
  · intro hx; simpa [cut_ind, not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one)] using hx 1
  · intro hx t; rw [cut_ind]
    split_ifs
    · exact D.top_mem
    · exact hx
    · exact D.bot_mem

lemma lives_zero (D : CompleteSublattice (Obj X)) : Lives D (0 : X) := by
  intro t
  rw [cut_zero]; split
  · exact D.top_mem
  · exact D.bot_mem

lemma Lives.shift (hx : Lives D x) (s : ℝ) : Lives D (shift x s) := by
  intro t
  rw [cut_shift]
  exact hx _

lemma lives_anchor (D : CompleteSublattice (Obj X)) (s : ℝ) : Lives D (anchor s : X) :=
  (lives_zero D).shift s

lemma Lives.dil (hx : Lives D x) (s : ℝ) : Lives D (dil s x) := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h]; exact lives_zero _
  intro t; rw [cut_dil h]; exact hx _

variable [CutTheory X]

lemma Lives.inf (hx : Lives D x) (hy : Lives D y) : Lives D (x ⊓ y) := by
  intro t; rw [cut_inf]
  exact D.inf_mem (hx t) (hy t)

lemma Lives.sup (hx : Lives D x) (hy : Lives D y) : Lives D (x ⊔ y) := by
  intro t; rw [cut_sup]
  exact D.sup_mem (hx t) (hy t)

lemma lives_closed (D : CompleteSublattice (Obj X)) : IsClosed {x : X | Lives D x} :=
  closed_supported D.isClosed

variable [ScoreTheory X]

lemma Lives.cadd (hx : Lives D x) (hy : Lives D y) : Lives D (cadd x y) := by
  intro t
  rw [cut_cadd]
  exact D.iInf_mem fun _ => D.iInf_mem fun _ => D.iSup_mem fun _ => D.inf_mem (hx _) (hy _)

lemma Lives.chord (hx : Lives D x) (hy : Lives D y) (t) : Lives D (chord x y t) := by
  rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _)

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]

lemma lives_indic {D : CompleteSublattice L} {U : L} : Lives D (indic U) ↔ U ∈ D :=
  lives_ind

lemma lives_closed_F (D : CompleteSublattice L) : IsClosed {x : F L | Lives D x} :=
  lives_closed (X := F L) D

end Conjectures.Bsd.SeedC03.ShaFiniteness

noncomputable section
namespace Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter Topology

/-- Telescoping along a finite chain. -/
lemma sum_steps {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n+1) → A) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (.last _) := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  exact (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)

lemma sum_rises {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n+1) → A) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (.last _) - f 0 := by
  simpa only [← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg (sum_steps f)

/-- A nonempty finite increasing list of real scores. -/
structure Levels where
  n : ℕ
  val : Fin (n+1) → ℝ
  strictMono : StrictMono val

namespace Levels

instance : CoeFun Levels (fun g => Fin (g.n+1) → ℝ) := ⟨val⟩

variable (g : Levels)

def lo := g 0
def hi := g (.last _)

@[simp] lemma val_zero : g 0 = g.lo := rfl
@[simp] lemma val_last : g (.last _) = g.hi := rfl

lemma lo_le (i) : g.lo ≤ g i := g.strictMono.monotone (Fin.zero_le _)

lemma le_hi (i) : g i ≤ g.hi := g.strictMono.monotone (Fin.le_last _)

lemma lo_le_hi : g.lo ≤ g.hi := g.lo_le _

def jump (i : Fin g.n) : ℝ := g i.succ - g i.castSucc

lemma lt_succ (i : Fin g.n) : g i.castSucc < g i.succ :=
  g.strictMono Fin.castSucc_lt_succ

lemma jump_pos (i) : 0 < g.jump i := sub_pos.mpr (g.lt_succ i)

lemma sum_jump : ∑ i, g.jump i = g.hi - g.lo := sum_rises g.val

lemma exists_Ioc {t} (hl : g.lo < t) (hr : t ≤ g.hi) :
    ∃ i : Fin g.n, g i.castSucc < t ∧ t ≤ g i.succ := by
  by_contra! h
  exact hr.not_gt (Fin.induction (motive := fun j => g j < t) hl h (.last _))

lemma exists_Ico {t} (hl : g.lo ≤ t) (hr : t < g.hi) :
    ∃ i : Fin g.n, g i.castSucc ≤ t ∧ t < g i.succ := by
  by_contra! h
  exact hr.not_ge (Fin.induction (motive := fun j => g j ≤ t) hl h (.last _))

lemma cases {P : ℝ → Prop} (t : ℝ)
    (lo : ∀ {t}, t ≤ g.lo → P t)
    (hi : ∀ {t}, g.hi < t → P t)
    (gap : ∀ {t} (i : Fin g.n), g i.castSucc < t → t ≤ g i.succ → P t) : P t := by
  rcases le_or_gt t g.lo with h|h
  · exact lo h
  rcases lt_or_ge g.hi t with k|k
  · exact hi k
  obtain ⟨i,u,v⟩ := g.exists_Ioc h k
  exact gap i u v

lemma succ_le {i : Fin g.n} {j} (h : g i.castSucc < g j) : g i.succ ≤ g j :=
  g.strictMono.monotone ((g.strictMono.lt_iff_lt).mp h)

variable {X : Type*} [Flags X]

/-- Upper cuts change only at the score levels, i.e. are determined
by the comparisons of these finitely many scores to the threshold. -/
def Supports (x : X) : Prop :=
  ∀ ⦃s t : ℝ⦄, (∀ i, s ≤ g i ↔ t ≤ g i) → cut x s = cut x t

/-- Extend a list of cuts, one per gap, to all thresholds. -/
def extend {L : Type*} [CompleteLattice L] (f : Fin g.n → L) (t : ℝ) : L :=
  ⨆ i, ⨆ (_ : t ≤ g i), Fin.cons (α := fun _ => L) ⊤ f i

/-- Make a step flag from an antitone list of cuts. -/
def flag (f : Fin g.n → Obj X) : X := assemble X (g.extend f)

abbrev flagF {L : Type*} [RankLat L] [FTh L] (f : Fin g.n → L) : F L :=
  g.flag f

/-- List of cuts at the right endpoints. -/
def sample (x : X) (i : Fin g.n) : Obj X := cut x (g i.succ)

/-- Clip scores to the grid interval and round down to grid points. -/
def round (x : X) : X := g.flag (g.sample x)

lemma sample_anti (x : X) : Antitone (g.sample x) :=
  fun _ _ h => antitone_cut x (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr h))

section
variable {L : Type*} [CompleteLattice L] (f : Fin g.n → L)

lemma extend_anti : Antitone (g.extend f) :=
  fun _ _ h => iSup_mono fun _ => iSup_le fun k => le_iSup_of_le (h.trans k) le_rfl

lemma extend_eq {s t : ℝ} (h : ∀ i, s ≤ g i ↔ t ≤ g i) :
    g.extend f s = g.extend f t := by simp_rw [extend, h]

lemma extend_lo {t} (ht : t ≤ g.lo) : g.extend f t = ⊤ :=
  top_unique <| le_iSup_of_le 0 <| le_iSup_of_le ht <| by simp

lemma extend_hi {t} (ht : g.hi < t) : g.extend f t = ⊥ :=
  bot_unique <| iSup_le fun i => iSup_le fun k => (ht.not_ge (k.trans (g.le_hi i))).elim

variable {f}

lemma extend_gap (h : Antitone f) (i : Fin g.n) {t} (l : g i.castSucc < t) (r : t ≤ g i.succ) :
    g.extend f t = f i := by
  refine le_antisymm ?_ (le_iSup_of_le i.succ <| le_iSup_of_le r <| by simp)
  apply iSup_le
  intro j
  apply iSup_le
  intro k
  have ij : i.succ ≤ j := g.strictMono.lt_iff_lt.mp (l.trans_le k)
  cases j using Fin.cases with
  | zero => exact False.elim ((Fin.succ_pos i).not_ge ij)
  | succ j => simpa using h (Fin.succ_le_succ_iff.mp ij)
end

lemma eventually_left (t : ℝ) :
    ∀ᶠ s in 𝓝[≤] t, (∀ i, s ≤ g i ↔ t ≤ g i) := by
  refine eventually_all.mpr fun i => ?_
  rcases le_or_gt t (g i) with h|h
  · exact (eventually_mem_nhdsWithin).mono fun _ k => iff_of_true (le_trans k h) h
  · filter_upwards [Ioc_mem_nhdsLE h] with s hs using iff_of_false hs.1.not_ge h.not_ge

namespace Supports
variable {g} {x : X}

lemma mono {g' : Levels} (h : g.Supports x) (h' : range g ⊆ range g') :
    g'.Supports x := by
  intro s t hst
  apply h
  intro i
  obtain ⟨j, he⟩ := h' (mem_range_self i)
  rw [← he]
  exact hst j

lemma gap (h : g.Supports x) (i : Fin g.n)
    {t} (l : g i.castSucc < t) (r : t ≤ g i.succ) :
    cut x t = cut x (g i.succ) :=
  h fun _ => ⟨fun k => g.succ_le (l.trans_le k), r.trans⟩

variable [CutTheory X]

lemma lo (h : g.Supports x) {t} (ht : t ≤ g.lo) : cut x t = ⊤ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((eventually_le_atBot g.lo).mono fun _ hs =>
        h fun i => iff_of_true (ht.trans (g.lo_le i)) (hs.trans (g.lo_le i))))
    (tendsto_cut_bot x)

lemma hi (h : g.Supports x) {t} (ht : g.hi < t) : cut x t = ⊥ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((eventually_gt_atTop g.hi).mono fun _ hs =>
        h fun i => iff_of_false (not_le.mpr ((g.le_hi i).trans_lt ht))
          (not_le.mpr ((g.le_hi i).trans_lt hs))))
    (tendsto_cut_top x)

lemma cap (h : g.Supports x) : InCap g.lo g.hi x :=
  ⟨anchor_le_iff.mpr (h.lo le_rfl), le_anchor_iff.mpr (fun _ => h.hi)⟩

lemma cases_cut {P : Obj X → Prop} (h : g.Supports x)
    (top : P ⊤) (bot : P ⊥) (sample : ∀ i : Fin g.n, P (cut x (g i.succ))) (t : ℝ) :
    P (cut x t) := by
  cases t using g.cases with
  | lo k => rwa [h.lo k]
  | hi k => rwa [h.hi k]
  | gap i l r => rw [h.gap i l r]; exact sample i

lemma simple (h : g.Supports x) : Simple x :=
  (((finite_range (g.sample x)).insert ⊥).insert ⊤).subset
    (range_subset_iff.mpr <| h.cases_cut (.inl rfl) (.inr (.inl rfl))
      (fun i => .inr (.inr ⟨i, rfl⟩)))

lemma le {y : X} (hx : g.Supports x) (hy : g.Supports y)
    (h : ∀ i : Fin g.n, cut x (g i.succ) ≤ cut y (g i.succ)) : x ≤ y := by
  apply le_iff_cut.mpr
  intro t
  cases t using g.cases with
  | lo k => rw [hx.lo k, hy.lo k]
  | hi k => rw [hx.hi k, hy.hi k]
  | gap i l r => rw [hx.gap i l r, hy.gap i l r]; exact h i

lemma ext {y : X} (hx : g.Supports x) (hy : g.Supports y)
    (h : ∀ i : Fin g.n, cut x (g i.succ) = cut y (g i.succ)) : x = y :=
  le_antisymm (hx.le hy (fun i => (h i).le)) (hy.le hx (fun i => (h i).ge))

end Supports

variable [CutTheory X] {f : Fin g.n → Obj X}

lemma cut_flag_eq (f : Fin g.n → Obj X) : cut (g.flag f) = g.extend f :=
  cut_assemble <| isFil_bounded _ (g.extend_anti f)
    (fun t => tendsto_const_nhds.congr'
      ((g.eventually_left t).mono fun _ h => (g.extend_eq f h).symm))
    _ _ (fun _ => g.extend_lo f) (fun _ => g.extend_hi f)

lemma supports_flag (f : Fin g.n → Obj X) : g.Supports (g.flag f) := by
  intro s t h
  rw [cut_flag_eq, g.extend_eq f h]

lemma cut_flag (h : Antitone f) (i : Fin g.n) : cut (g.flag f) (g i.succ) = f i := by
  rw [cut_flag_eq]
  exact g.extend_gap h i (g.lt_succ i) le_rfl

lemma supports_round (x : X) : g.Supports (g.round x) := g.supports_flag _

lemma cut_round (x : X) (i : Fin g.n) : cut (g.round x) (g i.succ) = cut x (g i.succ) :=
  g.cut_flag (g.sample_anti x) i

lemma Supports.round {g : Levels} {x : X} (h : g.Supports x) : g.round x = x :=
  (g.supports_round x).ext h (g.cut_round x)

end Levels

end Conjectures.Bsd.SeedC03.ShaFiniteness

noncomputable section

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval

variable {X : Type*} [Flags X] {x y : X}

variable {f g : Obj X → ℝ} {a b : ℝ}

theorem spread_pair [ScoreTheory X] (x y : X) :
    spread (fun U => pair (ind U) y) x = pair x y :=
  integral_layer_pair ..

theorem spread_len (x : X) : spread len x = len x :=
  (len_eq_cut x).symm

theorem spread_zero (hf : f ⊥ = 0) : spread f 0 = 0 := by
  simp [spread, layer_eq hf]

theorem spread_eq_integral (ht : f ⊤ = 0) (x : X) :
    spread f x = ∫ t, f (cut x t) := by
  simp [spread, layer, ht]

theorem spread_neg (f : Obj X → ℝ) (x : X) :
    spread (fun a => -f a) x = -spread f x := by
  rw [spread, spread, ← integral_neg]
  congr 1
  funext t
  simp only [layer]; split_ifs <;> ring

theorem spread_mul (c : ℝ) (f : Obj X → ℝ) (x : X) :
    spread (fun a => c * f a) x = c * spread f x := by
  rw [spread, spread, ← integral_const_mul]
  congr 1
  funext t
  simp only [layer]; split_ifs <;> ring

theorem spread_anchor (hf : f ⊥ = 0) (a : ℝ) :
    spread f (anchor a) = a * f ⊤ := by
  unfold spread
  rcases le_total 0 a with ha|ha
  · have e : layer f (anchor a) = (Ioc 0 a).indicator (fun _ => f ⊤) := by
      funext t
      simp only [layer, cut_anchor, indicator_apply, mem_Ioc]
      split_ifs <;> grind
    rw [e, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
    simp [ha]
  · have e : layer f (anchor a) = (Ioc a 0).indicator (fun _ => -f ⊤) := by
      funext t
      simp only [layer, cut_anchor, indicator_apply, mem_Ioc]
      split_ifs <;> grind
    rw [e, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
    simp [ha]

theorem spread_dil (hf : f ⊥ = 0) (ha : 0 ≤ a) (x : X) :
    spread f (dil a x) = a * spread f x := by
  rcases ha.eq_or_lt with e|h
  · rw [← e, dil_nonpos le_rfl, spread_zero hf, zero_mul]
  have e : layer f (dil a x) = fun t => layer f x (t / a) := by
    funext t
    simp [layer, cut_dil h, div_le_iff₀ h]
  rw [spread, e, Measure.integral_comp_div, abs_of_pos h, smul_eq_mul, spread]

variable [CutTheory X]

theorem Simple.spread_sub_spread (hx : Simple x) (hy : Simple y) (hf : f ⊥ = 0) :
    spread f x - spread f y = ∫ t, f (cut x t) - f (cut y t) := by
  rw [spread, spread, ← integral_sub (hx.integrable_layer hf) (hy.integrable_layer hf)]
  simp [layer]

theorem Simple.spread_shift (hx : Simple x) (hf : f ⊥ = 0) (a : ℝ) :
    spread f (Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift x a) = spread f x + a * f ⊤ := by
  rw [← sub_eq_iff_eq_add, ← spread_anchor hf, anchor,
    (hx.shift a).spread_sub_spread (simple_zero.shift a) hf]
  simp_rw [cut_shift, ← layer_eq hf]
  exact integral_sub_right_eq_self _ _

theorem Simple.spread_eq (hx : Simple x) (hf : f ⊥ = 0) (h : InCap a b x) :
    spread f x = a * f ⊤ + ∫ t in Ioc a b, f (cut x t) := by
  rw [← sub_eq_iff_eq_add', ← spread_anchor hf,
    hx.spread_sub_spread (simple_anchor _) hf,
    ← integral_indicator measurableSet_Ioc]
  congr 1
  funext t
  simp only [cut_anchor, indicator_apply, mem_Ioc]
  by_cases ht : t ≤ a
  · simp [ht, h.cut_top ht, ht.not_gt]
  by_cases ht' : t ≤ b
  · simp [ht, not_le.mp ht, ht', hf]
  simp [ht, ht', hf, h.cut_bot (not_le.mp ht')]

theorem spread_ind (hf : f ⊥ = 0) (U : Obj X) :
    spread f (ind U) = f U := by
  rw [(simple_ind _).spread_eq hf (inCap_ind _)]
  have e : (∫ t in Ioc 0 1, f (cut (ind U) t)) = ∫ _t : ℝ in Ioc 0 1, f U :=
    setIntegral_congr_fun measurableSet_Ioc (by
      intro t ht; simp only [cut_ind_of_mem _ ht.1 ht.2])
  rw [e]
  simp [Real.volume_real_Ioc]

theorem Simple.spread_add (hx : Simple x) (hf : f ⊥ = 0) (hg : g ⊥ = 0) :
    spread (fun a => f a + g a) x = spread f x + spread g x := by
  unfold spread
  rw [← integral_add (hx.integrable_layer hf) (hx.integrable_layer hg)]
  congr 1
  funext t
  simp only [layer]; split_ifs <;> ring

theorem Simple.spread_mono (hx : Simple x) (hf : f ⊥ = 0) (hg : g ⊥ = 0)
    (ht : f ⊤ = g ⊤) (hle : ∀ t, f (cut x t) ≤ g (cut x t)) :
    spread f x ≤ spread g x :=
  integral_mono (hx.integrable_layer hf) (hx.integrable_layer hg)
    (fun _ => by simp [layer, ht, hle])

/-- Pointwise submodularity of the layer extension. -/
theorem Simple.spread_inf_sup (hx : Simple x) (hy : Simple y) (hf : f ⊥ = 0)
    (h : ∀ t, f (cut x t ⊓ cut y t) + f (cut x t ⊔ cut y t)
      ≤ f (cut x t) + f (cut y t)) :
    spread f (x ⊓ y) + spread f (x ⊔ y) ≤ spread f x + spread f y := by
  have i := (hx.inf hy).integrable_layer hf
  have j := (hx.sup hy).integrable_layer hf
  have u := hx.integrable_layer hf
  have v := hy.integrable_layer hf
  unfold spread
  rw [← integral_add i j, ← integral_add u v]
  refine integral_mono (i.add j) (u.add v) ?_
  intro t
  simp only [layer, cut_inf, cut_sup]
  linarith [h t]

end Conjectures.Bsd.SeedC03.ShaFiniteness

noncomputable section

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval

variable {X : Type*} [Flags X] {x y : X}


theorem Simple.finite_score (hx : Simple x)
    {D : Set X} {μ : Measure (X → ℝ)} {c : ℝ}
    (h : ScoreLaw D μ c) (xm : x ∈ D) :
    ∃ S : Finset ℝ, ∀ᵐ ω ∂μ, ω x ∈ S := by
  -- Recover the score from which of the finitely many cuts we see.
  let read (A : Set (Obj X)) :=
    sSup ((fun q : ℚ => (q : ℝ)) '' {q | cut x q ∈ A})
  have ae : ∀ᵐ ω ∂μ, ∀ q : ℚ, ω ∈ seen (cut x q) ↔ q ≤ ω x :=
    ae_all_iff.mpr fun q => (h.seen_cut xm (q : ℝ))
  refine ⟨(hx.finite.powerset.image read).toFinset, ?_⟩
  filter_upwards [ae] with ω hω
  rw [Finite.mem_toFinset]
  refine ⟨range (cut x) ∩ {U | ω ∈ seen U}, inter_subset_left, ?_⟩
  have hq (q : ℚ) :
      cut x q ∈ range (cut x) ∩ {U | ω ∈ seen U} ↔ q ≤ ω x :=
    (and_iff_right (mem_range_self _)).trans (hω q)
  apply IsLUB.csSup_eq
  · constructor
    · rintro _ ⟨q,h',rfl⟩
      exact (hq q).mp h'
    · intro b hb
      by_contra! he
      obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn he
      exact h₁.not_ge (hb ⟨q,(hq q).mpr h₂.le,rfl⟩)
  · obtain ⟨q,h'⟩ := exists_rat_lt (ω x)
    exact ⟨_,q,(hq q).mpr h'.le,rfl⟩

theorem Simple.finite_displ [ScoreTheory X] (hx : Simple x) :
    ∃ S : Finset ℝ, ∀ᵐ a ∂displ 0 x, a ∈ S := by
  obtain ⟨D,hD,xm,-⟩ := exists_maxFlat_pair x x
  obtain ⟨μ,h⟩ := hD.scores
  obtain ⟨S,hS⟩ := hx.finite_score h xm
  have e : μ.map (fun ω => ω x) = displ 0 x := by simpa using h.map_eval xm
  refine ⟨S, ?_⟩
  rw [← e]
  exact (ae_map_iff (measurable_pi_apply x).aemeasurable S.measurableSet).mpr hS

theorem Simple.of_finite_displ [CutTheory X] {S : Set ℝ} (hs : S.Finite)
    (h : ∀ᵐ a ∂displ 0 x, a ∈ S) : Simple x := by
  apply Set.Finite.of_finite_image (f := len)
  · refine (hs.powerset.image (displ 0 x).real).subset ?_
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    rw [← tail_displ]
    refine ⟨S ∩ Ici t, inter_subset_left, measureReal_congr ?_⟩
    filter_upwards [h] with a ha
    exact and_iff_right ha
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ he
    by_contra ne
    rcases le_total s t with hst|hts
    · exact (strictMono_len ((antitone_cut x hst).lt_of_ne (Ne.symm ne))).ne he.symm
    · exact (strictMono_len ((antitone_cut x hts).lt_of_ne ne)).ne he

namespace Coalesce
open Fold

/-- Effect of a schedule of folds on a single displacement value. -/
def effect : List ℝ → ℝ → ℝ
  | [], d => d
  | r :: l, d => |effect l d - 2 * r|

theorem effect_append_singleton (l : List ℝ) (d r : ℝ) :
    effect (l ++ [r]) d = effect l |d - 2 * r| := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, effect, ih]; rfl

theorem exists_schedule (S : Finset ℝ) :
    ∃ l, ∀ d ∈ S, effect l d = 0 := by
  classical
  induction n : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases h : ∃ a ∈ S, ∃ b ∈ S, a ≠ b
    · obtain ⟨a,ha,b,hb,ne⟩ := h
      let r := (a+b)/4
      let f := fun d => |d - 2*r|
      have eq : f a = f b := by
        dsimp [f,r]
        rw [abs_eq_abs]
        right; ring
      have lt : (S.image f).card < S.card :=
        Finset.card_image_le.lt_of_ne (fun e => ne (Finset.card_image_iff.mp e ha hb eq))
      obtain ⟨l, hl⟩ := ih _ (by omega : (S.image f).card < _) _ rfl
      exact ⟨l ++ [r], fun d hd =>
        (effect_append_singleton ..).trans (hl _ (Finset.mem_image_of_mem f hd))⟩
    · push Not at h
      rcases S.eq_empty_or_nonempty with e | ⟨a,ha⟩
      · exact ⟨[], by simp [e]⟩
      · refine ⟨[a/2], fun b hb => ?_⟩
        rw [h b hb a ha, effect, effect, abs_eq_zero]; ring


theorem run_effect {D : Set X} {μ : Measure (X → ℝ)} (hD : MaxFlat D)
    (h : ScoreLaw D μ) (xm : x ∈ D) (ym : y ∈ D) (l : List ℝ) :
    (run l (x,y)).1 ∈ D ∧ (run l (x,y)).2 ∈ D ∧
    (∀ᵐ ω ∂μ, ω (run l (x,y)).2 - ω (run l (x,y)).1 = effect l (ω y - ω x)) := by
  induction l with
  | nil => exact ⟨xm,ym,.of_forall fun _ => rfl⟩
  | cons r l ih =>
    obtain ⟨a,b,e⟩ := ih
    have u := hD.shift_mem a r
    have v := hD.shift_mem b (-r)
    refine ⟨hD.inf_mem u v, hD.sup_mem u v, ?_⟩
    simp only [run, step, effect]
    filter_upwards [h.ae_sup u v, h.ae_inf u v,
      h.ae_shift a r, h.ae_shift b (-r), e] with ω h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, max_sub_min_eq_abs, ← h5]
    congr 1; ring

theorem eq_of_score_ae {D : Set X} {μ : Measure (X → ℝ)}
    (h : ScoreLaw D μ) (xm : x ∈ D) (ym : y ∈ D)
    (e : ∀ᵐ ω ∂μ, ω x = ω y) : x = y := by
  have same (z : X) (zm : z ∈ D) : pair x z = pair y z := by
    have i : (∫ ω, ω x * ω z ∂μ) = ∫ ω, ω y * ω z ∂μ :=
      integral_congr_ae (e.mono fun _ e => congrArg (· * _) e)
    rwa [h.integral_mul xm zm, h.integral_mul ym zm, one_mul, one_mul] at i
  apply dist_eq_zero.mp
  rw [← sq_eq_zero_iff, dist_sq_eq, ← pair_self, ← pair_self,
    same _ xm, Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm y x, ← same _ ym]
  ring

theorem exists_spectrum [ScoreTheory X] (hx : Simple x) (hy : Simple y) :
    ∃ S : Finset ℝ, ∀ l, (∀ d ∈ S, effect l d = 0) →
      run l (x,y) = (halfChord x y, halfChord x y) := by
  obtain ⟨D,hD,xm,ym⟩ := exists_maxFlat_pair x y
  obtain ⟨μ,h⟩ := hD.scores
  obtain ⟨S,hS⟩ := hx.finite_score h xm
  obtain ⟨T,hT⟩ := hy.finite_score h ym
  refine ⟨Finset.image₂ (· - ·) T S, fun l hl => ?_⟩
  obtain ⟨a,b,e⟩ := run_effect hD h xm ym l
  have pab := eq_of_score_ae h b a (by
    filter_upwards [e,hS,hT] with ω e' xs ys
    rw [← sub_eq_zero, e']
    exact hl _ (Finset.mem_image₂_of_mem ys xs))
  have m := Fold.mid l (x,y)
  rw [pab] at m
  have m' : _ = halfChord x y := m
  have m'' : (run l (x,y)).1 = halfChord x y := by simpa [halfChord] using m'
  exact Prod.ext m'' (pab.trans m'')

/-- One list of folds carries each of finitely many pairs exactly to its midpoint. -/
theorem exists_run [ScoreTheory X] {ι : Type*} [Finite ι] {a b : ι → X}
    (ha : ∀ i, Simple (a i)) (hb : ∀ i, Simple (b i)) :
    ∃ l, ∀ i, run l (a i, b i) = (halfChord (a i) (b i), halfChord (a i) (b i)) := by
  classical
  let := Fintype.ofFinite ι
  choose S hS using fun i => exists_spectrum (ha i) (hb i)
  obtain ⟨l,hl⟩ := exists_schedule (Finset.univ.biUnion S)
  exact ⟨l, fun i => hS i _ fun d hd =>
    hl d (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hd⟩)⟩

theorem exists_run_one [ScoreTheory X] (hx : Simple x) (hy : Simple y) :
    ∃ l, run l (x,y) = (halfChord x y, halfChord x y) :=
  (exists_run (fun _ : Unit => hx) (fun _ => hy)).imp fun _ h => h ()

end Coalesce

end Conjectures.Bsd.SeedC03.ShaFiniteness

noncomputable section

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval

variable {X : Type*} [Flags X] {x y : X}

variable {D : Set (Obj X)} {f : Obj X → ℝ}

/-- A simple flag with cuts in D. -/
structure SimpleOn (D : Set (Obj X)) (x : X) : Prop where
  simple : Simple x
  mem (t : ℝ) : cut x t ∈ D

theorem Simple.on_univ (hx : Simple x) : SimpleOn univ x :=
  ⟨hx, fun _ => trivial⟩

theorem SimpleOn.shift (hx : SimpleOn D x) (a : ℝ) : SimpleOn D (shift x a) :=
  ⟨hx.simple.shift a, fun t => by rw [cut_shift]; exact hx.mem _⟩

variable [CutTheory X]

theorem SimpleOn.top_mem (hx : SimpleOn D x) : ⊤ ∈ D := by
  obtain ⟨t,ht⟩ := hx.simple.top_mem
  exact ht ▸ hx.mem t

theorem SimpleOn.bot_mem (hx : SimpleOn D x) : ⊥ ∈ D := by
  obtain ⟨t,ht⟩ := hx.simple.bot_mem
  exact ht ▸ hx.mem t

theorem SimpleOn.dil (hx : SimpleOn D x) (a : ℝ) : SimpleOn D (dil a x) := by
  refine ⟨hx.simple.dil a, fun t => ?_⟩
  rcases le_or_gt a 0 with ha|ha
  · rw [dil_nonpos ha, cut_zero]
    split
    · exact hx.top_mem
    · exact hx.bot_mem
  · rw [cut_dil ha]; exact hx.mem _

theorem SimpleOn.inf (hx : SimpleOn D x) (hy : SimpleOn D y) (hD : IsSublattice D) :
    SimpleOn D (x ⊓ y) :=
  ⟨hx.simple.inf hy.simple, fun t => by
    rw [cut_inf]; exact hD.infClosed (hx.mem _) (hy.mem _)⟩

theorem SimpleOn.sup (hx : SimpleOn D x) (hy : SimpleOn D y) (hD : IsSublattice D) :
    SimpleOn D (x ⊔ y) :=
  ⟨hx.simple.sup hy.simple, fun t => by
    rw [cut_sup]; exact hD.supClosed (hx.mem _) (hy.mem _)⟩

theorem SimpleOn.run (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (l : List ℝ) :
    SimpleOn D (Fold.run l (x,y)).1 ∧ SimpleOn D (Fold.run l (x,y)).2 := by
  induction l with
  | nil => exact ⟨hx,hy⟩
  | cons r l ih =>
    exact ⟨(ih.1.shift r).inf (ih.2.shift (-r)) hD, (ih.1.shift r).sup (ih.2.shift (-r)) hD⟩

theorem SimpleOn.spread_run (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b) (l : List ℝ) :
    spread f (Fold.run l (x,y)).1 + spread f (Fold.run l (x,y)).2 ≤ spread f x + spread f y := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    obtain ⟨a,b⟩ := hx.run hy hD l
    have h₁ := a.shift r
    have h₂ := b.shift (-r)
    apply (h₁.simple.spread_inf_sup h₂.simple hf
      (fun t => hs _ (h₁.mem t) _ (h₂.mem t))).trans
    rw [a.simple.spread_shift hf, b.simple.spread_shift hf]
    exact (le_of_eq (by ring)).trans ih

variable [ScoreTheory X]

theorem SimpleOn.cadd (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) : SimpleOn D (cadd x y) := by
  obtain ⟨l,e⟩ := Coalesce.exists_run_one hx.simple hy.simple
  have h := (hx.run hy hD l).1
  rw [e] at h
  exact h.dil 2

theorem Simple.cadd (hx : Simple x) (hy : Simple y) : Simple (cadd x y) :=
  (hx.on_univ.cadd hy.on_univ isSublattice_univ).simple

theorem SimpleOn.chord (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (t : I) : SimpleOn D (chord x y t) := by
  rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _) hD

theorem Simple.chord (hx : Simple x) (hy : Simple y) (t : I) : Simple (chord x y t) :=
  (hx.on_univ.chord hy.on_univ isSublattice_univ t).simple

theorem SimpleOn.spread_cadd_le (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b) :
    spread f (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y) ≤ spread f x + spread f y := by
  obtain ⟨l,e⟩ := Coalesce.exists_run_one hx.simple hy.simple
  have h := hx.spread_run hy hD hf hs l
  rw [e] at h
  rw [cadd_eq, spread_dil hf (by norm_num), two_mul]
  exact h

/-- The layer extension of a submodular function is convex on simple flags.
Only requires submodularity on a sublattice covering the inputs. -/
theorem SimpleOn.spread_chord_le (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b) (t : I) :
    spread f (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t) ≤ (1 - (t : ℝ)) * spread f x + t * spread f y := by
  rw [chord_eq_cadd, ← spread_dil hf (sub_nonneg.mpr t.prop.2), ← spread_dil hf t.prop.1]
  exact (hx.dil _).spread_cadd_le (hy.dil _) hD hf hs

theorem SimpleOn.le_spread_cadd (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≥ f a + f b) :
    spread f x + spread f y ≤ spread f (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y) := by
  have h := hx.spread_cadd_le hy hD (f := fun a => - f a)
    (by simp [hf]) (fun a ha b hb => by linarith [hs a ha b hb])
  rw [spread_neg, spread_neg, spread_neg] at h
  linarith

theorem SimpleOn.le_spread_chord (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≥ f a + f b) (t : I) :
    (1 - (t : ℝ)) * spread f x + t * spread f y ≤ spread f (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t) := by
  rw [chord_eq_cadd, ← spread_dil hf (sub_nonneg.mpr t.prop.2), ← spread_dil hf t.prop.1]
  exact (hx.dil _).le_spread_cadd (hy.dil _) hD hf hs

end Conjectures.Bsd.SeedC03.ShaFiniteness

noncomputable section
namespace Conjectures.Bsd.SeedC03.ShaFiniteness.Levels
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter Topology

variable (g : Levels)

/-- Maximum gap, or zero in the singleton case. -/
def mesh : ℝ := sSup (insert 0 (range g.jump))

lemma mesh_nonneg : 0 ≤ g.mesh :=
  le_csSup ((finite_range g.jump).insert 0).bddAbove (mem_insert _ _)

lemma jump_le (i) : g.jump i ≤ g.mesh :=
  le_csSup ((finite_range g.jump).insert 0).bddAbove (Or.inr (mem_range_self i))

lemma mesh_le {r} (hr : 0 ≤ r) (h : ∀ i, g.jump i ≤ r) : g.mesh ≤ r := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl|⟨i,rfl⟩)
  · exact hr
  · exact h i

/-- Arithmetic grid, with given left endpoint and step. -/
def uniform (n : ℕ) (a d : ℝ) (hd : 0 < d) : Levels where
  n := n
  val i := a + i.val * d
  strictMono := fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hd) a

section
variable (n : ℕ) (a d : ℝ) (hd : 0 < d)

lemma uniform_val (i) : uniform n a d hd i = a + i.val * d := rfl

@[simp] lemma uniform_lo : (uniform n a d hd).lo = a := by rw [lo, uniform_val]; simp

@[simp] lemma uniform_hi : (uniform n a d hd).hi = a + n * d := rfl

@[simp] lemma uniform_jump (i) : (uniform n a d hd).jump i = d := by
  simp only [jump, uniform_val, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

end

lemma exists_uniform {a b ε : ℝ} (h : a ≤ b) (he : 0 < ε) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.mesh ≤ ε ∧ ∀ i, g.jump i = g.mesh := by
  rcases h.eq_or_lt with rfl|hab
  · let g := uniform 0 a ε he
    exact ⟨g, uniform_lo .., by simp [g], g.mesh_le he.le (fun _ => (uniform_jump ..).le),
      fun i => Fin.elim0 i⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/ε)
  have ha : 0 < b-a := sub_pos.mpr hab
  have hn' : (0 : ℝ) < n := (div_pos ha he).trans hn
  let d := (b-a)/n
  have hd : 0 < d := div_pos ha hn'
  let g := uniform n a d hd
  have hm : g.mesh ≤ d := g.mesh_le hd.le fun _ => (uniform_jump ..).le
  have hme : d < ε := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hn)
  refine ⟨g, uniform_lo .., ?_, hm.trans hme.le, fun i =>
    le_antisymm (g.jump_le i) (hm.trans (uniform_jump ..).ge)⟩
  change a + (n : ℝ) * ((b-a)/n) = b
  field_simp
  ring

lemma exists_fine {a b ε : ℝ} (h : a ≤ b) (he : 0 < ε) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.mesh ≤ ε := by
  obtain ⟨g,ga,gb,hg,_⟩ := exists_uniform h he
  exact ⟨g,ga,gb,hg⟩

lemma exists_approx (n : ℕ) :
    ∃ g : Levels, g.lo = -n ∧ g.hi = n ∧ g.mesh ≤ 1 / (n + 1 : ℝ) :=
  exists_fine ((neg_nonpos.mpr (by positivity)).trans (by positivity)) (by positivity)

/-- A sequence of grids approximating all flags by rounding. -/
def approx (n : ℕ) : Levels := (exists_approx n).choose

@[simp] lemma approx_lo (n : ℕ) : (approx n).lo = -n := (exists_approx n).choose_spec.1

@[simp] lemma approx_hi (n : ℕ) : (approx n).hi = n := (exists_approx n).choose_spec.2.1

lemma approx_mesh (n : ℕ) : (approx n).mesh ≤ 1 / (n + 1 : ℝ) :=
  (exists_approx n).choose_spec.2.2

lemma tendsto_approx_mesh : Tendsto (fun n => (approx n).mesh) atTop (𝓝 0) :=
  squeeze_zero (fun _ => mesh_nonneg _) approx_mesh tendsto_one_div_add_atTop_nhds_zero_nat

variable {X : Type*} [Flags X] [CutTheory X]

lemma round_clip (x : X) : g.round (clip x g.lo g.hi) = g.round x := by
  apply (g.supports_round _).ext (g.supports_round _)
  intro i
  rw [cut_round, cut_round, cut_clip,
    ite_eq_right (not_le.mpr ((g.lo_le _).trans_lt (g.lt_succ i))), ite_eq_left (g.le_hi _)]

lemma round_le {x : X} (h : anchor g.lo ≤ x) : g.round x ≤ x := by
  apply le_iff_cut.mpr
  intro t
  cases t using g.cases with
  | lo k =>
    rw [anchor_le_iff.mp ((anchor_mono k).trans h)]
    exact le_top
  | hi k => rw [(g.supports_round x).hi k]; exact bot_le
  | gap i l r =>
    rw [(g.supports_round x).gap i l r, cut_round]
    exact antitone_cut x r

lemma le_shift_round {x : X} (h : x ≤ anchor g.hi) : x ≤ shift (g.round x) g.mesh := by
  apply le_iff_cut.mpr
  intro t
  rw [cut_shift]
  obtain ⟨t, rfl⟩ := (Equiv.addRight g.mesh).surjective t
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  cases t using g.cases with
  | lo k => rw [(g.supports_round x).lo k]; exact le_top
  | hi k =>
    rw [le_anchor_iff.mp h _ (k.trans_le (le_add_of_nonneg_right g.mesh_nonneg))]
    exact bot_le
  | gap i l r =>
    rw [(g.supports_round x).gap i l r, cut_round]
    apply antitone_cut
    have h := g.jump_le i
    unfold jump at h
    linarith

lemma dist_round {x : X} (h : InCap g.lo g.hi x) :
    dist (g.round x) x ≤ √(rate X) * g.mesh := by
  apply (dist_mono_left (g.round_le h.1) (g.le_shift_round h.2)).trans_eq
  rw [dist_comm, dist_to_shift, abs_of_nonneg g.mesh_nonneg]

lemma dist_round_clip (x : X) :
    dist (g.round x) (clip x g.lo g.hi) ≤ √(rate X) * g.mesh := by
  simpa only [round_clip] using g.dist_round (inCap_clip x g.lo_le_hi)

lemma tendsto_round_of_clip {ι : Type*} {l : Filter ι} {s : ι → Levels}
    (hm : Tendsto (fun i => (s i).mesh) l (𝓝 0)) {x : ι → X} {a : X}
    (h : Tendsto (fun i => clip (x i) (s i).lo (s i).hi) l (𝓝 a)) :
    Tendsto (fun i => (s i).round (x i)) l (𝓝 a) := by
  apply h.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (dist_comm ..).trans_le (dist_round_clip ..)) ?_
  simpa only [mul_zero] using hm.const_mul (√(rate X))

lemma tendsto_round_approx (x : X) : Tendsto (fun n => (approx n).round x) atTop (𝓝 x) := by
  apply tendsto_round_of_clip tendsto_approx_mesh
  simp only [approx_lo, approx_hi]
  exact (bt_tight x).tendsto_clip.comp tendsto_natCast_atTop_atTop

end Conjectures.Bsd.SeedC03.ShaFiniteness.Levels

noncomputable section
namespace Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter MeasureTheory

variable {X : Type*} [Flags X]

namespace Levels
variable (g : Levels)

lemma iUnion_Ioc :
    (⋃ i : Fin g.n, Ioc (g i.castSucc) (g i.succ)) = Ioc g.lo g.hi :=
  subset_antisymm (iUnion_subset fun _ => Ioc_subset_Ioc (g.lo_le _) (g.le_hi _))
    fun _ h => mem_iUnion.mpr (g.exists_Ioc h.1 h.2)

lemma integral_eq {f : ℝ → ℝ} {a : Fin g.n → ℝ}
    (h : ∀ (i : Fin g.n), ∀ t ∈ Ioc (g i.castSucc) (g i.succ), f t = a i) :
    (∫ t in Ioc g.lo g.hi, f t) = ∑ i, g.jump i * a i := by
  rw [← g.iUnion_Ioc, integral_iUnion_fintype (fun _ => measurableSet_Ioc)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [setIntegral_congr_fun measurableSet_Ioc (show EqOn f (fun _ => a i) _
          from fun t ht => h i t ht),
      setIntegral_const, Real.volume_real_Ioc, ← jump, max_eq_left (g.jump_pos i).le]
    rfl
  · rw [pairwise_disjoint_on]
    exact fun _ _ h => Ioc_disjoint_Ioc_of_le (g.strictMono.monotone h)
  · intro i
    exact (integrable_const (a i)).congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (h i t ht).symm)

namespace Supports
variable [CutTheory X] {g} {x : X}

lemma spread_eq (h : g.Supports x) {f : Obj X → ℝ} (hf : f ⊥ = 0) :
    spread f x = g.lo * f ⊤ + ∑ i, g.jump i * f (cut x (g i.succ)) := by
  rw [h.simple.spread_eq hf h.cap]
  congr 1
  apply g.integral_eq
  intro i t ht
  rw [h.gap i ht.1 ht.2]

lemma len_eq (h : g.Supports x) :
    len x = g.lo * rate X + ∑ i, g.jump i * len (cut x (g i.succ)) := by
  rw [← spread_len, h.spread_eq len_bot, ← total_obj]
  rfl

lemma pair_eq [ScoreTheory X] (h : g.Supports x) (y : X) :
    pair x y = g.lo * len y + ∑ i, g.jump i * pair (ind (cut x (g i.succ))) y := by
  rw [← spread_pair, h.spread_eq (by simp)]
  simp

lemma pair_ind_eq [ScoreTheory X] (h : g.Supports x) (a : Obj X) :
    pair x (ind a) = g.lo * len a + ∑ i, g.jump i * len (cut x (g i.succ) ⊓ a) := by
  simp only [h.pair_eq, len_ind, pair_ind]
end Supports

/-- Index of last point not above `t`, after clipping. -/
def index (t : ℝ) : Fin (g.n+1) :=
  ({i | g i ≤ max g.lo t} : Finset _).max' ⟨0, by simp⟩

lemma le_index {i} {t} : i ≤ g.index t ↔ g i ≤ max g.lo t :=
  ⟨fun h => (g.strictMono.monotone h).trans (Finset.mem_filter.mp
    (show g.index t ∈ ({i | g i ≤ max g.lo t} : Finset _) from Finset.max'_mem ..)).2,
    fun h => Finset.le_max' _ i (by simpa using h)⟩

/-- Score after clipping and rounding down. -/
def snap (t : ℝ) : ℝ := g (g.index t)

lemma snap_mem (t) : g.snap t ∈ range g := mem_range_self _

lemma lo_le_snap (t) : g.lo ≤ g.snap t := g.lo_le _

lemma snap_le_hi (t) : g.snap t ≤ g.hi := g.le_hi _

lemma le_snap_iff (i : Fin g.n) {s t} (l : g i.castSucc < s) (r : s ≤ g i.succ) :
    s ≤ g.snap t ↔ g i.succ ≤ t := by
  calc
    s ≤ g.snap t ↔ g i.succ ≤ g.snap t :=
      ⟨fun h => g.succ_le (l.trans_le h), fun h => r.trans h⟩
    _ ↔ _ := by
      rw [snap, g.strictMono.le_iff_le, le_index, le_max_iff,
        or_iff_right (not_le.mpr ((g.lo_le _).trans_lt (g.lt_succ i)))]

lemma monotone_snap : Monotone g.snap :=
  fun _ _ h => g.strictMono.monotone (g.le_index.mpr
    ((g.le_index.mp le_rfl).trans (by gcongr)))

variable [CutTheory X] {D : Set X} {x : X}

lemma round_mem [ScoreTheory X] (h : MaxFlat D) (hx : x ∈ D) : g.round x ∈ D := by
  apply h.of_cuts
  exact (g.supports_round x).cases_cut h.patch.top_mem h.patch.bot_mem
    fun i => by rw [cut_round]; exact h.cut_mem hx _

lemma round_score {μ : Measure (X → ℝ)} {c : ℝ} (h : ScoreLaw D μ c)
    (hx : x ∈ D) (hy : g.round x ∈ D) :
    ∀ᵐ ω ∂μ, ω (g.round x) = g.snap (ω x) := by
  have e (t : ℝ) : ∀ᵐ ω ∂μ, t ≤ ω (g.round x) ↔ t ≤ g.snap (ω x) := by
    have k := h.seen_cut hy t
    cases t using g.cases with
    | lo l =>
      rw [(g.supports_round x).lo l] at k
      filter_upwards [h.seen_top.symm.trans k] with ω hw using
        iff_of_true (hw.mp (mem_univ ω)) (l.trans (g.lo_le_snap _))
    | hi l =>
      rw [(g.supports_round x).hi l] at k
      filter_upwards [k.symm.trans h.seen_bot] with ω hw using
        iff_of_false (fun hm => hw.mp hm) (not_le.mpr ((g.snap_le_hi _).trans_lt l))
    | gap i l r =>
      rw [(g.supports_round x).gap i l r, cut_round] at k
      filter_upwards [k.symm.trans (h.seen_cut hx _)] with ω hw using
        hw.trans (g.le_snap_iff i l r).symm
  filter_upwards [ae_all_iff.mpr fun q : ℚ => e q] with ω hw
  apply le_antisymm <;> by_contra! lt <;> obtain ⟨q,l,r⟩ := exists_rat_btwn lt
  · exact l.not_ge ((hw q).mp r.le)
  · exact l.not_ge ((hw q).mpr r.le)

variable {g}

lemma Supports.score_mem (p : g.Supports x) {μ : Measure (X → ℝ)} {c : ℝ}
    (h : ScoreLaw D μ c) (hx : x ∈ D) : ∀ᵐ ω ∂μ, ω x ∈ range g := by
  have e := g.round_score h hx (p.round.symm ▸ hx)
  rw [p.round] at e
  exact e.mono fun ω h => h.symm ▸ g.snap_mem _

lemma Supports.ae_mem [ScoreTheory X] (p : g.Supports x) :
    ∀ᵐ t ∂displ 0 x, t ∈ range g := by
  obtain ⟨D,hd,hx,_⟩ := exists_maxFlat_pair x x
  obtain ⟨μ,h⟩ := hd.scores
  rw [← show μ.map (fun ω => ω x) = displ 0 x by simpa using h.map_eval hx]
  rw [ae_map_iff]
  · exact p.score_mem h hx
  · exact (measurable_pi_apply x).aemeasurable
  · exact (finite_range g.val).measurableSet

lemma supports_of_ae (h : ∀ᵐ t ∂displ 0 x, t ∈ range g) :
    g.Supports x := by
  intro s t hst
  have e : len (cut x s) = len (cut x t) := by
    simp only [← tail_displ]
    apply measureReal_congr
    filter_upwards [h] with r hr
    obtain ⟨i,rfl⟩ := hr
    exact hst i
  rcases le_total s t with k|k
  · exact (eq_of_len_eq (antitone_cut x k) e.symm).symm
  · exact eq_of_len_eq (antitone_cut x k) e

lemma exists_range {S : Set ℝ} (hs : S.Finite) (hn : S.Nonempty) : ∃ g : Levels, range g = S := by
  let := hs.fintype
  have := hn.coe_sort
  obtain ⟨n, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := S)).ne'
  let e := Fintype.orderIsoFinOfCardEq S hk
  refine ⟨⟨n, fun i => e i, e.strictMono⟩, subset_antisymm (range_subset_iff.mpr
    (fun i => (e i).property)) (fun x hx => ⟨e.symm ⟨x,hx⟩, ?_⟩)⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)

end Levels

variable [CutTheory X] [ScoreTheory X]

lemma Simple.levels {x : X} (h : Simple x) : ∃ g : Levels, g.Supports x := by
  obtain ⟨S, hs⟩ := h.finite_displ
  obtain ⟨g, hg⟩ := Levels.exists_range (S.finite_toSet.insert 0) (insert_nonempty ..)
  exact ⟨g, Levels.supports_of_ae (by rw [hg]; exact hs.mono fun _ => Or.inr)⟩

lemma exists_common_levels {ι : Type*} [Finite ι] {x : ι → X} (h : ∀ i, Simple (x i)) :
    ∃ g : Levels, ∀ i, g.Supports (x i) := by
  choose f hf using fun i => (h i).levels
  obtain ⟨g, hg⟩ := Levels.exists_range
    ((finite_iUnion fun i => finite_range (f i)).insert 0) (insert_nonempty ..)
  exact ⟨g, fun i => (hf i).mono (by
    rw [hg]
    exact (subset_iUnion (fun j => range (f j)) i).trans (subset_insert ..))⟩

end Conjectures.Bsd.SeedC03.ShaFiniteness

noncomputable section
namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory

variable {X Y : Type*} [Flags X] [Flags Y] {g : Levels} {x y : X}
variable {c : ℝ} {f : Obj X → Obj Y}

namespace Levels.Supports

theorem d1_eq (hx : g.Supports x) (hy : g.Supports y) :
    d1 x y = ∑ i, g.jump i * dist (cut x (g i.succ)) (cut y (g i.succ)) := by
  rw [← integral_dist_cut, ← g.integral_eq (f := fun t => dist (cut x t) (cut y t))]
  · symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rcases not_and_or.mp ht with l|h
    · rw [hx.lo (not_lt.mp l), hy.lo (not_lt.mp l), dist_self]
    · rw [hx.hi (not_le.mp h), hy.hi (not_le.mp h), dist_self]
  · intro i t ht
    rw [hx.gap i ht.1 ht.2, hy.gap i ht.1 ht.2]

theorem push (h : g.Supports x) (p : Push c f) : g.Supports (push f x : Y) := by
  intro s t hst
  rw [p.cut_push, p.cut_push, h hst]

end Levels.Supports

theorem Push.push_round (p : Push c f) (g : Levels) (x : X) :
    push f (g.round x) = g.round (push f x : Y) := by
  apply ((g.supports_round x).push p).ext (g.supports_round _)
  intro i
  rw [g.cut_round, p.cut_push, p.cut_push, g.cut_round]

end Conjectures.Bsd.SeedC03.ShaFiniteness

noncomputable section

namespace Conjectures.Bsd.SeedC03.ShaFiniteness

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter Topology

variable {X Y : Type*} [Flags X] [Flags Y]
variable {g : Levels} {x y : X} {f : Obj X → Obj Y} {c : ℝ}

namespace Levels

namespace Supports

lemma inf (hx : g.Supports x) (hy : g.Supports y) : g.Supports (x ⊓ y) := by
  intro _ _ h
  rw [cut_inf, cut_inf, hx h, hy h]

lemma sup (hx : g.Supports x) (hy : g.Supports y) : g.Supports (x ⊔ y) := by
  intro _ _ h
  rw [cut_sup, cut_sup, hx h, hy h]

end Supports

lemma tendsto_of_samples {ι : Type*} {l : Filter ι} {u : ι → X}
    (hx : g.Supports x) (hu : ∀ᶠ i in l, g.Supports (u i))
    (h : ∀ j : Fin g.n,
      Tendsto (fun i => cut (u i) (g j.succ)) l (𝓝 (cut x (g j.succ)))) :
    Tendsto u l (𝓝 x) := by
  have hd : Tendsto (fun i => d1 (u i) x) l (𝓝 0) := by
    have k := tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_iff_dist_tendsto_zero.mp (h j)).const_mul (g.jump j)
    simp only [mul_zero, Finset.sum_const_zero] at k
    exact k.congr' (hu.mono fun _ hi => (hi.d1_eq hx).symm)
  rw [tendsto_iff_dist_tendsto_zero]
  have k := (hd.const_mul (g.hi - g.lo)).sqrt
  rw [mul_zero, Real.sqrt_zero] at k
  exact squeeze_zero' (.of_forall (fun _ => dist_nonneg))
    (hu.mono fun _ hi => Real.le_sqrt_of_sq_le (dist_sq_cap hi.cap hx.cap)) k

variable (g)

lemma continuous_extend {L : Type*} [RankLat L] (t : ℝ) :
    Continuous fun a : Fin g.n → L => g.extend a t := by
  simp_rw [extend, ← Finset.sup_univ_eq_iSup]
  apply Continuous.finset_sup_apply
  intro i _
  by_cases h : t ≤ g i
  · simp only [h, iSup_pos]
    cases i using Fin.cases <;> simp [continuous_apply, continuous_const]
  · simp [h, continuous_const]

lemma continuous_cut_flag (t : ℝ) : Continuous fun a => cut (g.flag a : X) t := by
  simp_rw [cut_flag_eq]
  exact g.continuous_extend t

lemma continuous_flag : Continuous (g.flag : _ → X) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact tendsto_of_samples (g.supports_flag _) (.of_forall g.supports_flag)
    (fun _ => (g.continuous_cut_flag _).tendsto a)

end Levels

lemma Simple.push (hx : Simple x) (hf : Push c f) : Simple (push f x : Y) := by
  obtain ⟨_, h⟩ := hx.levels
  exact (h.push hf).simple

lemma Push.push_flag (hf : Push c f) {a : Fin g.n → Obj X} (ha : Antitone a) :
    push f (g.flag a : X) = (g.flag (fun i => f (a i)) : Y) := by
  refine ((g.supports_flag _).push hf).ext (g.supports_flag _) (fun i => ?_)
  rw [hf.cut_push, g.cut_flag ha]
  exact (g.cut_flag (hf.mono.comp_antitone ha) i).symm

end Conjectures.Bsd.SeedC03.ShaFiniteness

namespace Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter

variable {X Y : Type*} [Flags X] [Flags Y]
variable {D : Set (Obj X)} {x : X}

theorem SimpleOn.mono {E : Set (Obj X)} (hx : SimpleOn D x) (h : D ⊆ E) :
    SimpleOn E x :=
  ⟨hx.simple, fun t => h (hx.mem t)⟩

theorem SimpleOn.push {f : Obj X → Obj Y} {c : ℝ} {E : Set (Obj Y)}
    (hx : SimpleOn D x) (hf : Push c f) (h : MapsTo f D E) :
    SimpleOn E (push f x : Y) :=
  ⟨hx.simple.push hf, fun t => by rw [hf.cut_push]; exact h (hx.mem t)⟩

namespace IsBasisLattice

variable (b : IsBasisLattice D)
include b

theorem simpleOn_ind {a : Obj X} (ha : a ∈ D) : SimpleOn D (ind a : X) := by
  refine ⟨simple_ind _, fun t => ?_⟩
  rw [cut_ind]
  split_ifs
  · exact b.top_mem
  · exact ha
  · exact b.bot_mem

theorem simpleOn_zero : SimpleOn D (0 : X) := by
  simpa using b.simpleOn_ind b.bot_mem

theorem simpleOn_anchor (s) : SimpleOn D (anchor s : X) :=
  b.simpleOn_zero.shift s

theorem simpleOn_flag (g : Levels) {a : Fin g.n → Obj X} (ha : ∀ i, a i ∈ D) :
    SimpleOn D (g.flag a : X) := by
  refine ⟨(g.supports_flag _).simple, fun t => ?_⟩
  rw [g.cut_flag_eq]
  refine b.supClosed.iSup_mem b.bot_mem fun i => b.supClosed.iSup_mem b.bot_mem fun _ => ?_
  cases i using Fin.cases
  · simpa using b.top_mem
  · simpa using ha _

theorem simpleOn_round (hx : ∀ t, cut x t ∈ D) (g : Levels) :
    SimpleOn D (g.round x) :=
  b.simpleOn_flag g fun _ => hx _

theorem mem_closure_simpleOn_iff :
    x ∈ closure {y | SimpleOn D y} ↔ Lives b.complete x := by
  constructor
  · intro hx
    have hs : ({y : X | SimpleOn D y} : Set X) ⊆ {y : X | Lives b.complete y} := by
      intro y hy t
      exact b.subset_complete (SimpleOn.mem hy t)
    exact closure_minimal hs (lives_closed _) hx
  · intro hx
    apply isClosed_closure.mem_of_tendsto (Levels.tendsto_round_approx x)
    apply Eventually.of_forall
    intro n
    apply map_mem_closure (Levels.continuous_flag _) (s := univ.pi fun _ => D)
    · rw [closure_pi_set]
      exact fun _ _ => hx _
    · exact fun _ h => b.simpleOn_flag _ (fun i => h i trivial)

theorem dense_simpleOn (h : Dense D) : Dense {x : X | SimpleOn D x} :=
  fun _ => b.mem_closure_simpleOn_iff.mpr (fun _ => h _)

end IsBasisLattice

theorem dense_simple : Dense {x : X | Simple x} :=
  (isBasisLattice_univ.dense_simpleOn dense_univ).mono (fun _ h => SimpleOn.simple h)

theorem Lives.round {S : CompleteSublattice (Obj X)} (hx : Lives S x) (g : Levels) :
    Lives S (g.round x) :=
  (S.isBasisLattice.simpleOn_round hx g).mem

theorem SimpleOn.lives {S : CompleteSublattice (Obj X)} (hx : SimpleOn S x) :
    Lives S x :=
  hx.mem

end Conjectures.Bsd.SeedC03.ShaFiniteness
