import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Bsd.ClosureExportRadcomZFacts2.ZFacts

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Quaternion
open scoped Classical
open scoped ENNReal

namespace Conjectures.Bsd.SeedC07

namespace Z
variable {G : QGroup}

lemma continuous_R_local : Continuous (R : Z G → ℝ) := continuous_t.rexp
lemma R_pos (z : Z G) : 0 < z.R := Real.exp_pos _
lemma R_ne_zero (z : Z G) : z.R ≠ 0 := z.R_pos.ne'

end Z

instance properSpace_Z (G : QGroup) : ProperSpace (Z G) :=
  LipschitzWith.properSpace (f := Z.equivProd (G := G))
    (Z.equivProd (G := G)).toHomeomorph.isProperMap
    (Z.equivProd (G := G)).isometry.lipschitzWith

instance isFiniteMeasureOnCompacts_kappa (G : QGroup) :
    IsFiniteMeasureOnCompacts (kappa G) := by
  constructor
  intro K hK
  rw [kappa, Measure.map_apply (Z.equivProd (G := G)).symm.continuous.measurable hK.measurableSet]
  have hK' : IsCompact ((Z.equivProd (G := G)) '' K) :=
    hK.image (Z.equivProd (G := G)).continuous
  have hpre : (Z.equivProd (G := G)).symm ⁻¹' K = (Z.equivProd (G := G)) '' K := by
    ext x
    constructor
    · intro hx
      exact ⟨(Z.equivProd (G := G)).symm x, hx, by simp⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
  rw [hpre]
  haveI : IsFiniteMeasureOnCompacts ((volume : Measure ℝ).prod (QGroup.haar G)) := inferInstance
  exact hK'.measure_lt_top

end Conjectures.Bsd.SeedC07

namespace Conjectures.Bsd.SeedC08

open Conjectures.Bsd.SeedC07

/-- A bounded, measurable, compactly supported nonnegative height on phase space. -/
structure Profile (G : QGroup) where
  toFun : Z G → ℝ
  nonneg : ∀ z, 0 ≤ toFun z
  measurable : Measurable toFun
  bddAbove : BddAbove (Set.range toFun)
  hasCompactSupport : HasCompactSupport toFun

namespace Profile

variable {G : QGroup} (P Q : Profile G)

instance : CoeFun (Profile G) (fun _ => Z G → ℝ) where
  coe := Profile.toFun

theorem ext {P Q : Profile G} (h : ∀ z, P z = Q z) : P = Q := by
  cases P; cases Q
  congr
  exact funext h

theorem coe_injective : Function.Injective (Profile.toFun (G := G)) :=
  fun _ _ h => ext (congrFun h)

@[simp] theorem coe_mk (f : Z G → ℝ) (hf hg hh hi) :
    ((⟨f, hf, hg, hh, hi⟩ : Profile G) : Z G → ℝ) = f := rfl

/-! ### Height and support -/

def support : Set (Z G) := Function.support P

@[simp] theorem mem_support {z : Z G} : z ∈ P.support ↔ 0 < P z :=
  (P.nonneg z).lt_iff_ne'.symm

theorem isCompact_closure_support : IsCompact (closure P.support) :=
  P.hasCompactSupport

def height : ℝ := ⨆ z, P z

theorem le_height (z : Z G) : P z ≤ P.height := le_ciSup P.bddAbove _

theorem height_nonneg : 0 ≤ P.height := (P.nonneg 1).trans (P.le_height 1)

/-- Thinness at a point. -/
structure ThinAt (z : Z G) (h : ℝ) : Prop where
  le : ∀ x, P x ≤ h
  dist_le : ∀ {x}, 0 < P x → dist x z ≤ h

def Lsc : Prop := LowerSemicontinuous P

/-- Strict hypograph (nonnegative heights only). -/
def hypo : Set (Z G × ℝ) := {x | 0 ≤ x.2 ∧ x.2 < P x.1}

@[simp] theorem mem_hypo {x : Z G × ℝ} :
    x ∈ P.hypo ↔ 0 ≤ x.2 ∧ x.2 < P x.1 := Iff.rfl

def CompactlyBelow : Prop := closure P.hypo ⊆ Q.hypo

def Rect (F H : Profile G) : Prop :=
  ∀ ⦃x y⦄, 0 < F x → 0 < H y →
    x.R * F x + y.R * H y ≤ y.R * P (y * x⁻¹)

/-! ### Algebra -/

theorem bddAbove_of_le {f : Z G → ℝ} (b : ℝ) (hf : ∀ z, f z ≤ b) :
    BddAbove (range f) :=
  ⟨b, by rintro _ ⟨z, rfl⟩; exact hf z⟩

instance : Zero (Profile G) := ⟨⟨0, fun _ => le_rfl, measurable_const,
  bddAbove_of_le 0 (fun _ => le_rfl), HasCompactSupport.zero⟩⟩

instance : Inhabited (Profile G) := ⟨0⟩

@[simp] theorem zero_apply (z : Z G) : (0 : Profile G) z = 0 := rfl

instance : Add (Profile G) where
  add P Q :=
    { toFun := fun z => P z + Q z
      nonneg := fun z => add_nonneg (P.nonneg z) (Q.nonneg z)
      measurable := P.measurable.add Q.measurable
      bddAbove := bddAbove_of_le _ (fun z => add_le_add (P.le_height z) (Q.le_height z))
      hasCompactSupport := P.hasCompactSupport.add Q.hasCompactSupport }

@[simp] theorem add_apply (z : Z G) : (P + Q) z = P z + Q z := rfl

instance : AddCommMonoid (Profile G) :=
  { add_assoc := fun _ _ _ => Profile.ext (fun _ => add_assoc _ _ _), add_comm := fun _ _ => Profile.ext (fun _ => add_comm _ _), add_zero := fun _ => Profile.ext (fun _ => add_zero _), zero_add := fun _ => Profile.ext (fun _ => zero_add _), nsmul := nsmulRec }

@[simp] theorem nsmul_apply (n : ℕ) (z : Z G) : (n • P) z = n • P z := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; rfl
  | succ n ih => rw [succ_nsmul, succ_nsmul, add_apply, ih]

/-- Builder for profiles dominated by a profile. -/
def mkBelow (f : Z G → ℝ) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, f z ≤ P z)
    (hm : Measurable f) : Profile G where
  toFun := f
  nonneg := hf
  measurable := hm
  bddAbove := bddAbove_of_le P.height (fun z => (hg z).trans (P.le_height z))
  hasCompactSupport :=
    P.hasCompactSupport.mono (fun z hz => ((lt_of_le_of_ne (hf z) (Ne.symm hz)).trans_le (hg z)).ne')

instance : Max (Profile G) where
  max P Q :=
    (P + Q).mkBelow (fun z => P z ⊔ Q z)
      (fun z => (P.nonneg z).trans le_sup_left)
      (fun z => sup_le (le_add_of_nonneg_right (Q.nonneg z))
                        (le_add_of_nonneg_left (P.nonneg z)))
      (P.measurable.sup Q.measurable)

instance : Min (Profile G) where
  min P Q :=
    P.mkBelow (fun z => P z ⊓ Q z)
      (fun z => le_inf (P.nonneg z) (Q.nonneg z))
      (fun _ => inf_le_left)
      (P.measurable.inf Q.measurable)

instance : LE (Profile G) := ⟨fun P Q => P.toFun ≤ Q.toFun⟩
instance : LT (Profile G) := ⟨fun P Q => P.toFun < Q.toFun⟩

instance : DistribLattice (Profile G) :=
  coe_injective.distribLattice toFun Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem le_def : P ≤ Q ↔ ∀ z, P z ≤ Q z := Iff.rfl

@[simp] theorem sup_apply (z : Z G) : (P ⊔ Q) z = P z ⊔ Q z := rfl
@[simp] theorem inf_apply (z : Z G) : (P ⊓ Q) z = P z ⊓ Q z := rfl

instance : OrderBot (Profile G) where
  bot := 0
  bot_le Q := Q.nonneg

instance : IsOrderedCancelAddMonoid (Profile G) :=
  Function.Injective.isOrderedCancelAddMonoid toFun (fun _ _ => rfl) Iff.rfl

instance : Sub (Profile G) where
  sub P Q :=
    P.mkBelow (fun z => max (P z - Q z) 0)
      (fun _ => le_max_right ..)
      (fun z => max_le (sub_le_self _ (Q.nonneg z)) (P.nonneg z))
      ((P.measurable.sub Q.measurable).sup measurable_const)

theorem sub_apply (z : Z G) : (P - Q) z = max (P z - Q z) 0 := rfl

theorem sub_apply_of_le {P Q : Profile G} (h : Q ≤ P) (z : Z G) :
    (P - Q) z = P z - Q z :=
  max_eq_left (sub_nonneg.mpr (h z))

instance : OrderedSub (Profile G) where
  tsub_le_iff_right X Y W := by
    simp only [le_def, sub_apply, add_apply, max_le_iff, W.nonneg, and_true, sub_le_iff_le_add]

instance : CanonicallyOrderedAdd (Profile G) where
  exists_add_of_le {A B} h := ⟨B - A, Profile.ext fun z => by
    rw [add_apply, sub_apply_of_le h, add_sub_cancel]⟩
  le_add_self A B z := le_add_of_nonneg_left (B.nonneg z)
  le_self_add A B z := le_add_of_nonneg_right (B.nonneg z)

/-- Multiply by a continuous nonnegative weight. -/
def weight (w : Z G → ℝ) (hw : Continuous w) (h0 : ∀ z, 0 ≤ w z) : Profile G where
  toFun z := w z * P z
  nonneg z := mul_nonneg (h0 z) (P.nonneg z)
  measurable := hw.measurable.mul P.measurable
  bddAbove := by
    obtain ⟨c, hc⟩ := P.isCompact_closure_support.bddAbove_image hw.continuousOn
    refine bddAbove_of_le (max c 0 * P.height) (fun z => ?_)
    by_cases hz : P z = 0
    · rw [hz, mul_zero]
      exact mul_nonneg (le_max_right ..) P.height_nonneg
    · have hz' : w z ≤ c := hc ⟨z, subset_closure hz, rfl⟩
      exact mul_le_mul (hz'.trans (le_max_left ..)) (P.le_height z) (P.nonneg z) (le_max_right ..)
  hasCompactSupport := P.hasCompactSupport.mul_left (f := w)

/-- Restrict to a measurable piece. Reduced to zero if not measurable. -/
def piece (S : Set (Z G)) : Profile G :=
  if h : MeasurableSet S then
    P.mkBelow (S.indicator P)
      (fun _ => indicator_nonneg (fun z _ => P.nonneg z) _)
      (indicator_le_self' (fun z _ => P.nonneg z))
      (P.measurable.indicator h)
  else 0

theorem piece_apply {S : Set (Z G)} (h : MeasurableSet S) (z : Z G) :
    P.piece S z = S.indicator P z := by rw [piece, dite_eq_left h]; rfl

/-- Height max 0 b on S, zero elsewhere. -/
def step (S : Set (Z G)) (b : ℝ) : Profile G :=
  if h : MeasurableSet S ∧ Bornology.IsBounded S then
    { toFun := S.indicator (fun _ => max 0 b)
      nonneg := indicator_nonneg (fun _ _ => le_max_left ..)
      measurable := measurable_const.indicator h.1
      bddAbove := bddAbove_of_le (max 0 b) (indicator_le_self' (fun _ _ => le_max_left ..))
      hasCompactSupport :=
        .of_support_subset_isCompact h.2.isCompact_closure
          (support_indicator_subset.trans subset_closure) }
  else 0

theorem step_apply {S : Set (Z G)} (hm : MeasurableSet S) (hs : Bornology.IsBounded S)
    (b : ℝ) (z : Z G) :
    step S b z = S.indicator (fun _ => max 0 b) z := by
  rw [step, dite_eq_left (And.intro hm hs)]

theorem step_apply_of_nonneg {S : Set (Z G)} (hm : MeasurableSet S)
    (hs : Bornology.IsBounded S) {b : ℝ} (hb : 0 ≤ b) (z : Z G) :
    step S b z = S.indicator (fun _ => b) z := by rw [step_apply hm hs, max_eq_right hb]

/-! ### Integrals -/

theorem integrable' (μ : Measure (Z G)) [IsFiniteMeasureOnCompacts μ] :
    Integrable P μ := by
  refine (integrableOn_iff_integrable_of_support_subset subset_closure).mp ?_
  refine IntegrableOn.of_bound P.isCompact_closure_support.measure_lt_top
    P.measurable.aestronglyMeasurable P.height <| Eventually.of_forall (fun z => ?_)
  rw [Real.norm_of_nonneg (P.nonneg z)]
  exact P.le_height z

theorem integrable : Integrable P (kappa G) := P.integrable' _

theorem integrable_R : Integrable (fun z => z.R * P z) (kappa G) :=
  (P.weight Z.R Z.continuous_R_local (fun z => (Z.R_pos z).le)).integrable

def mass : ℝ := ∫ z, P z ∂kappa G

def comass : ℝ := ∫ z, z.R * P z ∂kappa G

theorem mass_nonneg : 0 ≤ P.mass := integral_nonneg P.nonneg

theorem mass_mono {P Q : Profile G} (h : P ≤ Q) : P.mass ≤ Q.mass :=
  integral_mono P.integrable Q.integrable (fun z => h z)

theorem comass_nonneg : 0 ≤ P.comass :=
  integral_nonneg (fun z => mul_nonneg (Z.R_pos z).le (P.nonneg z))

theorem comass_mono {P Q : Profile G} (h : P ≤ Q) : P.comass ≤ Q.comass :=
  integral_mono P.integrable_R Q.integrable_R
    (fun z => mul_le_mul_of_nonneg_left (h z) (Z.R_pos z).le)

/-! ### Hypographs -/

theorem measurableSet_hypo : MeasurableSet P.hypo :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (P.measurable.comp measurable_fst))

theorem isBounded_hypo : Bornology.IsBounded P.hypo := by
  refine (P.isCompact_closure_support.prod
    (isCompact_Icc (a := 0) (b := P.height))).isBounded.subset ?_
  rintro x ⟨hl, hu⟩
  exact ⟨subset_closure (P.mem_support.mpr (hl.trans_lt hu)), hl,
    hu.le.trans (P.le_height _)⟩

theorem isCompact_closure_hypo : IsCompact (closure P.hypo) :=
  P.isBounded_hypo.isCompact_closure

@[simp] theorem hypo_zero : (0 : Profile G).hypo = ∅ := by
  ext x; simp

theorem hypo_mono : Monotone (hypo (G := G)) :=
  fun _ _ h _ hx => ⟨hx.1, hx.2.trans_le (h _)⟩

theorem hypo_sup : (P ⊔ Q).hypo = P.hypo ∪ Q.hypo := by
  ext; simp [and_or_left]

theorem hypo_inf : (P ⊓ Q).hypo = P.hypo ∩ Q.hypo := by
  ext; simp [and_and_and_comm]

end Profile

/-- Joint intensity of log-frequency, phase and age. -/
structure Intensity (G : QGroup) where
  μ : Measure (Z G × ℝ)
  marginal : μ.map (fun x => (x.1.t, x.2)) = volume.prod (volume.restrict (Ici 0))

namespace Intensity

variable {G : QGroup}

def m (i : Intensity G) (P : Profile G) : ℝ := i.μ.real P.hypo

def M (i : Intensity G) (P : Profile G) : ℝ := ∫ x in P.hypo, x.1.R ∂i.μ

/-- Hypograph symmetric-difference pseudodistance. -/
def δ (i : Intensity G) (P Q : Profile G) : ℝ := i.μ.real (symmDiff P.hypo Q.hypo)

/-- Product intensity with Haar phase independent of log-frequency and age. -/
def haar (G : QGroup) : Intensity G where
  μ := (kappa G).prod (volume.restrict (Ici 0))
  marginal := (MeasurePreserving.prod (kappa_time (G := G))
    (MeasurePreserving.id (volume.restrict (Ici 0)))).map_eq

instance : Inhabited (Intensity G) := ⟨haar G⟩

lemma μ_haar : (haar G).μ = (kappa G).prod (volume.restrict (Ici 0)) := rfl

lemma marginal_preserving (i : Intensity G) :
    MeasurePreserving (fun x : Z G × ℝ => (x.1.t, x.2)) i.μ
      (volume.prod (volume.restrict (Ici 0))) :=
  ⟨(Z.measurable_t.comp measurable_fst).prodMk measurable_snd, i.marginal⟩

instance (i : Intensity G) : IsFiniteMeasureOnCompacts i.μ where
  lt_top_of_isCompact K hK := by
    let f : Z G × ℝ → ℝ × ℝ := fun x => (x.1.t, x.2)
    have hc : Continuous f :=
      (Z.continuous_t.comp continuous_fst).prodMk continuous_snd
    calc
      _ ≤ i.μ (f ⁻¹' (f '' K)) := measure_mono (subset_preimage_image ..)
      _ = _ := i.marginal_preserving.measure_preimage (hK.image hc).measurableSet.nullMeasurableSet
      _ < _ := (hK.image hc).measure_lt_top

lemma finite (i : Intensity G) (P : Profile G) : i.μ P.hypo ≠ ∞ :=
  P.isBounded_hypo.measure_lt_top.ne

lemma integrableOn_hypo (i : Intensity G) (P : Profile G) {f : Z G × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f P.hypo i.μ :=
  (hf.continuousOn.integrableOn_compact P.isCompact_closure_hypo).mono_set subset_closure

lemma integrableOn_R (i : Intensity G) (P : Profile G) :
    IntegrableOn (fun x => x.1.R) P.hypo i.μ :=
  i.integrableOn_hypo P (Z.continuous_R_local.comp continuous_fst)

@[simp] lemma m_zero (i : Intensity G) : i.m 0 = 0 := by simp [m]

@[simp] lemma M_zero (i : Intensity G) : i.M 0 = 0 := by simp [M]

lemma m_nonneg (i : Intensity G) (P : Profile G) : 0 ≤ i.m P := measureReal_nonneg

lemma M_nonneg (i : Intensity G) (P : Profile G) : 0 ≤ i.M P :=
  integral_nonneg (fun x => x.1.R_pos.le)

lemma m_mono (i : Intensity G) : Monotone i.m :=
  fun _ _ h => measureReal_mono (Profile.hypo_mono h) (i.finite _)

lemma M_mono (i : Intensity G) : Monotone i.M :=
  fun _ _ h => setIntegral_mono_set (i.integrableOn_R _)
    (.of_forall (fun x => x.1.R_pos.le)) (.of_forall (Profile.hypo_mono h))

lemma m_sup_add_m_inf (i : Intensity G) (P Q : Profile G) :
    i.m (P ⊔ Q) + i.m (P ⊓ Q) = i.m P + i.m Q := by
  unfold m
  rw [Profile.hypo_sup, Profile.hypo_inf,
    measureReal_union_add_inter Q.measurableSet_hypo (i.finite _) (i.finite _)]

lemma M_sup_add_M_inf (i : Intensity G) (P Q : Profile G) :
    i.M (P ⊔ Q) + i.M (P ⊓ Q) = i.M P + i.M Q := by
  classical
  have hi := fun S => (i.integrableOn_R S).integrable_indicator S.measurableSet_hypo
  simp only [M, ← integral_indicator (Profile.measurableSet_hypo _),
    ← integral_add (hi _) (hi _)]
  apply integral_congr_ae
  refine .of_forall (fun x => ?_)
  rw [Profile.hypo_sup, Profile.hypo_inf]
  by_cases hp : x ∈ P.hypo <;> by_cases hq : x ∈ Q.hypo <;>
    simp only [indicator, mem_union, mem_inter_iff, hp, hq, true_or, false_or,
      true_and, false_and, ↓reduceIte, add_zero, zero_add]

lemma δ_nonneg (i : Intensity G) (P Q : Profile G) : 0 ≤ i.δ P Q := measureReal_nonneg

lemma δ_comm (i : Intensity G) (P Q : Profile G) : i.δ P Q = i.δ Q P := by
  unfold δ; rw [symmDiff_comm]

end Intensity

end Conjectures.Bsd.SeedC08
