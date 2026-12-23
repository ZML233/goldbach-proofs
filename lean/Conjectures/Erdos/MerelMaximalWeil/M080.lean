import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M051
import Conjectures.Erdos.MerelMaximalWeil.M058
import Conjectures.Erdos.MerelMaximalWeil.M066
import Conjectures.Erdos.MerelMaximalWeil.M075

section Src_DotTwoNeronPort123

section

namespace AbelianVarieties
namespace NOSProofs
namespace EtaleTranslationPieces

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian Topology

universe u v

namespace TranslationPiece

open AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure
  (dense_of_forall_dense_fibre)
open AbelianVarieties.NOSProofs.DensityBaseChange.FibreDensity
  (dense_fibre_iff dense_preimage_of_isPullback dense_fibre_of_isPullback)
open AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts
  (universallyOpen_m)

section General

theorem eq_of_comp_ι_eq {X Z S : Scheme.{u}} [IsReduced X] (s : Z ⟶ S) [IsSeparated s]
    {f g : X ⟶ Z} (hs : f ≫ s = g ≫ s) (W : X.Opens) (hW : Dense (W : Set X)) (h : W.ι ≫ f =
        W.ι ≫ g) :
    f = g := by
  have : IsDominant W.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hW⟩
  exact ext_of_isDominant_of_isSeparated s hs W.ι h

end General

section Setup

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)

def lamFst {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) :
    pullback y c ⟶ pullback y y :=
  pullback.lift (pullback.snd y c ≫ g) (pullback.fst y c)
      (by rw [Category.assoc, hg, pullback.condition])

theorem lamFst_fst {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) :
    lamFst y c g hg ≫ pullback.fst y y = pullback.snd y c ≫ g := pullback.lift_fst _ _ _

theorem lamFst_fst_assoc {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) {Zra : _} (hra : _ ⟶ Zra) :
    lamFst y c g hg ≫ pullback.fst y y ≫ hra = pullback.snd y c ≫ g ≫ hra := by
  have w : lamFst y c g hg ≫ pullback.fst y y = pullback.snd y c ≫ g := by apply lamFst_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem lamFst_snd {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) :
    lamFst y c g hg ≫ pullback.snd y y = pullback.fst y c := pullback.lift_snd _ _ _

theorem lamFst_snd_assoc {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) {Zra : _} (hra : _ ⟶ Zra) :
    lamFst y c g hg ≫ pullback.snd y y ≫ hra = pullback.fst y c ≫ hra := by
  have w : lamFst y c g hg ≫ pullback.snd y y = pullback.fst y c := by apply lamFst_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem isPullback_lamFst {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y)
    (hg : g ≫ y = c) : IsPullback (pullback.snd y c) (lamFst y c g hg) g (pullback.fst y y) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd y y) (v₂₂ := y) (h₃₁ :=
      y) ?_ (lamFst_fst y c g hg).symm
    (IsPullback.of_hasPullback y y)
  rw [lamFst_snd, hg]
  exact (IsPullback.of_hasPullback y c).flip

end Setup

section Piece

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
  (a : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) y)

def sig : Y ⟶ pullback y y :=
  pullback.lift (y ≫ a.1) (𝟙 Y) (by rw [Category.assoc, a.2, Category.comp_id, Category.id_comp])

theorem sig_fst : sig y a ≫ pullback.fst y y = y ≫ a.1 := pullback.lift_fst _ _ _

theorem sig_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    sig y a ≫ pullback.fst y y ≫ hra = y ≫ a.1 ≫ hra := by
  have w : sig y a ≫ pullback.fst y y = y ≫ a.1 := by apply sig_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem sig_snd : sig y a ≫ pullback.snd y y = 𝟙 Y := pullback.lift_snd _ _ _

theorem sig_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    sig y a ≫ pullback.snd y y ≫ hra = hra := by
  have w : sig y a ≫ pullback.snd y y = 𝟙 Y := by apply sig_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem isPullback_sig : IsPullback (sig y a) y (pullback.fst y y) a.1 := by
  refine IsPullback.of_right (h₁₂ := pullback.snd y y) (v₁₃ := y) (h₂₂ := y) ?_ (sig_fst y a)
    (IsPullback.of_hasPullback y y).flip
  rw [sig_snd, a.2]
  exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩

def Ua : Y.Opens := sig y a ⁻¹ᵁ U

def zeta : (Ua y U a : Scheme.{u}) ⟶ U := sig y a ∣_ U

theorem zeta_ι : zeta y U a ≫ U.ι = (Ua y U a).ι ≫ sig y a := morphismRestrict_ι _ _

theorem zeta_ι_assoc {Zra : _} (hra : _ ⟶ Zra) :
    zeta y U a ≫ U.ι ≫ hra = (Ua y U a).ι ≫ sig y a ≫ hra := by
  have w : zeta y U a ≫ U.ι = (Ua y U a).ι ≫ sig y a := by apply zeta_ι <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

def Phia : (Ua y U a : Scheme.{u}) ⟶ Y := zeta y U a ≫ m.1

theorem Phia_y : Phia y U m a ≫ y = (Ua y U a).ι ≫ y := by
  rw [Phia, Category.assoc, m.2, zeta_ι_assoc, sig_fst_assoc, a.2, Category.comp_id]

theorem Phia_y_assoc {Zra : _} (hra : _ ⟶ Zra) :
    Phia y U m a ≫ y ≫ hra = (Ua y U a).ι ≫ y ≫ hra := by
  have w : Phia y U m a ≫ y = (Ua y U a).ι ≫ y := by apply Phia_y <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem Phia_sig : Phia y U m a ≫ sig y a = zeta y U a ≫ firstMultiplicationChart y U m := by
  apply pullback.hom_ext
  · rw [Category.assoc, sig_fst, Phia_y_assoc, Category.assoc, pullback.lift_fst, zeta_ι_assoc,
      sig_fst]
  · rw [Category.assoc, sig_snd, Category.comp_id, Category.assoc, pullback.lift_snd, Phia]

theorem isPullback_Phia : IsPullback (Phia y U m a) (zeta y U a) (sig y a)
    (firstMultiplicationChart y U m) := by
  refine IsPullback.of_right (h₁₂ := y) (v₁₃ := a.1) (h₂₂ := pullback.fst y y) ?_ (Phia_sig y U m a)
    (isPullback_sig y a).flip
  rw [Phia_y, pullback.lift_fst]
  exact ((isPullback_morphismRestrict (sig y a) U).paste_vert (isPullback_sig y a)).flip

theorem isOpenImmersion_Phia [IsOpenImmersion (firstMultiplicationChart y U m)]
    : IsOpenImmersion (Phia y U m a) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (isPullback_Phia y U m a).flip inferInstance

def Fa : (pullback y y).Opens := (pullback.fst y y ⁻¹ᵁ Ua y U a) ⊓ U

theorem Fa_le_fst : Fa y U a ≤ pullback.fst y y ⁻¹ᵁ Ua y U a := inf_le_left

theorem Fa_le_U : Fa y U a ≤ U := inf_le_right

def toUa : (Fa y U a : Scheme.{u}) ⟶ Ua y U a :=
  (pullback y y).homOfLE (Fa_le_fst y U a) ≫ (pullback.fst y y ∣_ Ua y U a)

theorem toUa_ι : toUa y U a ≫ (Ua y U a).ι = (Fa y U a).ι ≫ pullback.fst y y := by
  rw [toUa, Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]

theorem toUa_ι_assoc {Zra : _} (hra : _ ⟶ Zra) :
    toUa y U a ≫ (Ua y U a).ι ≫ hra = (Fa y U a).ι ≫ pullback.fst y y ≫ hra := by
  have w : toUa y U a ≫ (Ua y U a).ι = (Fa y U a).ι ≫ pullback.fst y y := by apply toUa_ι <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

def toU : (Fa y U a : Scheme.{u}) ⟶ U := (pullback y y).homOfLE (Fa_le_U y U a)

theorem toU_ι : toU y U a ≫ U.ι = (Fa y U a).ι := Scheme.homOfLE_ι _ _

theorem toU_ι_assoc {Zra : _} (hra : _ ⟶ Zra) :
    toU y U a ≫ U.ι ≫ hra = (Fa y U a).ι ≫ hra := by
  have w : toU y U a ≫ U.ι = (Fa y U a).ι := by apply toU_ι <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

scoped instance isOpenImmersion_toU : IsOpenImmersion (toU y U a) := by
  unfold toU
  infer_instance

def ja' : ((pullback.fst y y ⁻¹ᵁ Ua y U a : (pullback y y).Opens) : Scheme.{u}) ⟶ pullback y y :=
  pullback.lift ((pullback.fst y y ∣_ Ua y U a) ≫ Phia y U m a)
    ((pullback.fst y y ⁻¹ᵁ Ua y U a).ι ≫ pullback.snd y y)
    (by rw [Category.assoc, Phia_y, morphismRestrict_ι_assoc, Category.assoc, pullback.condition])

theorem isPullback_ja' :
    IsPullback (ja' y U m a) (pullback.fst y y ∣_ Ua y U a) (pullback.fst y y) (Phia y U m a) := by
  refine IsPullback.of_right (h₁₂ := pullback.snd y y) (v₁₃ := y) (h₂₂ :=
      y) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback y y).flip
  rw [ja', pullback.lift_snd, Phia_y]
  exact (isPullback_morphismRestrict (pullback.fst y y) (Ua y U a)).flip.paste_horiz
    (IsPullback.of_hasPullback y y).flip

scoped instance isOpenImmersion_ja' [IsOpenImmersion (firstMultiplicationChart y U m)]
    : IsOpenImmersion (ja' y U m a) :=
  have : IsOpenImmersion (Phia y U m a) := isOpenImmersion_Phia y U m a
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_ja' y U m a).flip inferInstance

def ja : (Fa y U a : Scheme.{u}) ⟶ pullback y y :=
  (pullback y y).homOfLE (Fa_le_fst y U a) ≫ ja' y U m a

scoped instance isOpenImmersion_ja [IsOpenImmersion (firstMultiplicationChart y U m)]
    : IsOpenImmersion (ja y U m a) :=
    by
  unfold ja; infer_instance

theorem ja_fst : ja y U m a ≫ pullback.fst y y = toUa y U a ≫ Phia y U m a := by
  rw [ja, Category.assoc, ja', pullback.lift_fst, toUa, Category.assoc]

theorem ja_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    ja y U m a ≫ pullback.fst y y ≫ hra = toUa y U a ≫ Phia y U m a ≫ hra := by
  have w : ja y U m a ≫ pullback.fst y y = toUa y U a ≫ Phia y U m a := by apply ja_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem ja_snd : ja y U m a ≫ pullback.snd y y = (Fa y U a).ι ≫ pullback.snd y y := by
  rw [ja, Category.assoc, ja', pullback.lift_snd, Scheme.homOfLE_ι_assoc]

theorem ja_fst_y : ja y U m a ≫ pullback.fst y y ≫ y = (Fa y U a).ι ≫ pullback.fst y y ≫ y := by
  rw [ja_fst_assoc, Phia_y, toUa_ι_assoc]

def ga {Y' : Scheme.{u}} {y' : Y' ⟶ Spec (CommRingCat.of R)} (τ : SchemeHomOver y y') :
    (Fa y U a : Scheme.{u}) ⟶ Y' :=
  toU y U a ≫ m.1 ≫ τ.1

theorem ga_y' {Y' : Scheme.{u}} {y' : Y' ⟶ Spec (CommRingCat.of R)} (τ : SchemeHomOver y y') :
    ga y U m a τ ≫ y' = ja y U m a ≫ pullback.fst y y ≫ y := by
  rw [ga, Category.assoc, Category.assoc, τ.2, m.2, toU_ι_assoc, ja_fst_y]

def theta : (Fa y U a : Scheme.{u}) ⟶ pullback y y := (toU y U a ≫ m.1) ≫ sig y a

def Ga : (Fa y U a : Scheme.{u}).Opens := (ja y U m a ⁻¹ᵁ U) ⊓ (theta y U m a ⁻¹ᵁ U)

theorem dense_Ua
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y)))) :
    Dense ((Ua y U a : Y.Opens) : Set Y) := by
  refine dense_of_forall_dense_fibre (fun c : Y => y c) _ fun s₀ => ?_
  rw [dense_fibre_iff y s₀]
  let c := (Spec (CommRingCat.of R)).fromSpecResidueField s₀
  have hg : (c ≫ a.1) ≫ y = c := by rw [Category.assoc, a.2, Category.comp_id]
  have hfac : pullback.fst y c ≫ sig y a = lamFst y c (c ≫ a.1) hg := by
    apply pullback.hom_ext
    · rw [Category.assoc, sig_fst, lamFst_fst, pullback.condition_assoc]
    · rw [Category.assoc, sig_snd, lamFst_snd, Category.comp_id]
  have hd : Dense ((lamFst y c (c ≫ a.1) hg) ⁻¹' (U : Set ↑(pullback y y))) :=
    dense_preimage_of_isPullback (pullback.fst y y) (a.1 s₀) (Spec.map
        (a.1.residueFieldMap s₀)) (c ≫ a.1)
      (by rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField])
      (isPullback_lamFst y c _ hg) _
      (hU₁ _)
  have h : (y.fiberι s₀) ⁻¹' ((Ua y U a : Y.Opens) : Set Y) = (lamFst y c (c ≫ a.1) hg) ⁻¹'
      (U : Set _) := by
    rw [← hfac]
    rfl
  rw [h]
  exact hd

theorem dense_theta_preimage [Smooth y] [IsOpenImmersion (firstMultiplicationChart y U m)]
    (hUa : Dense ((Ua y U a : Y.Opens) : Set Y)) :
    Dense ((theta y U m a ⁻¹ᵁ U : (Fa y U a : Scheme.{u}).Opens) : Set (Fa y U a)) := by
  have : UniversallyOpen m.1 := universallyOpen_m y U m
  have h : ((theta y U m a ⁻¹ᵁ U : (Fa y U a : Scheme.{u}).Opens) : Set (Fa y U a)) =
      (toU y U a ≫ m.1) ⁻¹' ((Ua y U a : Y.Opens) : Set Y) := rfl
  rw [h]
  exact hUa.preimage (toU y U a ≫ m.1).isOpenMap

theorem dense_Ga [Smooth y] [IsOpenImmersion (firstMultiplicationChart y U m)]
    (hU : Dense (U : Set ↑(pullback y y)))
    (hUa : Dense ((Ua y U a : Y.Opens) : Set Y)) :
    Dense ((Ga y U m a : (Fa y U a : Scheme.{u}).Opens) : Set (Fa y U a)) := by
  have h1 : Dense ((ja y U m a ⁻¹ᵁ U : (Fa y U a : Scheme.{u}).Opens) : Set (Fa y U a)) :=
    hU.preimage (ja y U m a).isOpenMap
  exact h1.inter_of_isOpen_left (dense_theta_preimage y U m a hUa) (ja y U m a ⁻¹ᵁ U).2

theorem agree_piece
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 →
          p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y →
          q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    {Y' : Scheme.{u}} {y' : Y' ⟶ Spec (CommRingCat.of R)} (ι τ : SchemeHomOver y y')
    (hτa : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t y)
        (w : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
        w.1 ≫ U.ι ≫ pullback.fst y y = t ≫ a.1 → w.1 ≫ U.ι ≫ pullback.snd y y = x.1 →
        x.1 ≫ τ.1 = w.1 ≫ m.1 ≫ ι.1)
    [IsOpenImmersion (firstMultiplicationChart y U m)]
    {T : Scheme.{u}} (t₁ : T ⟶ Fa y U a) (w : T ⟶ U) (h : t₁ ≫ ja y U m a = w ≫ U.ι)
    (hG : ∀ p : T, t₁ p ∈ Ga y U m a) :
    t₁ ≫ ga y U m a τ = w ≫ m.1 ≫ ι.1 := by
  have hθ : Set.range (t₁ ≫ theta y U m a) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact (hG p).2
  let q' : T ⟶ U := IsOpenImmersion.lift U.ι (t₁ ≫ theta y U m a) hθ
  have hq' : q' ≫ U.ι = t₁ ≫ theta y U m a := IsOpenImmersion.lift_fac _ _ _
  let tT : T ⟶ Spec (CommRingCat.of R) := t₁ ≫ (Fa y U a).ι ≫ pullback.fst y y ≫ y
  let u : T ⟶ U := t₁ ≫ toUa y U a ≫ zeta y U a
  let v : T ⟶ U := t₁ ≫ toU y U a
  have hu : u ≫ U.ι = t₁ ≫ (Fa y U a).ι ≫ pullback.fst y y ≫ sig y a := by
    simp only [u, Category.assoc, zeta_ι, toUa_ι_assoc]
  have hv : v ≫ U.ι = t₁ ≫ (Fa y U a).ι := by simp only [v, Category.assoc, toU_ι]
  have hw : w ≫ U.ι = t₁ ≫ ja y U m a := h.symm
  have hq : q' ≫ U.ι = v ≫ m.1 ≫ sig y a := by
    rw [hq', theta]
    simp only [v, Category.assoc]
  have hmy : m.1 ≫ y = U.ι ≫ pullback.fst y y ≫ y := m.2
  have e1 : u ≫ U.ι ≫ pullback.snd y y = v ≫ U.ι ≫ pullback.fst y y := by
    have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hu; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); have hra2 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hv; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra2); rw [hra1, sig_snd, Category.comp_id, hra2]
  have e2 : w ≫ U.ι ≫ pullback.fst y y = u ≫ m.1 := by
    have hra3 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra3); rw [hra3, ja_fst, Phia]
    simp only [u, Category.assoc]
  have e3 : w ≫ U.ι ≫ pullback.snd y y = v ≫ U.ι ≫ pullback.snd y y := by
    have hra4 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra4); have hra5 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hv; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra5); rw [hra4, ja_snd, hra5]
  have e4 : q' ≫ U.ι ≫ pullback.fst y y = u ≫ U.ι ≫ pullback.fst y y := by
    have hra6 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hq; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra6); have hra7 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hmy; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra7); have hra8 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hv; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra8); have hra9 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hu; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra9); rw [hra6, sig_fst, hra7, hra8, hra9, sig_fst]
  have e5 : q' ≫ U.ι ≫ pullback.snd y y = v ≫ m.1 := by
    have hra10 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hq; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra10); rw [hra10, sig_snd, Category.comp_id]
  have hu' : u ≫ (U.ι ≫ pullback.fst y y ≫ y) = tT := by
    have hra11 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hu; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra11); rw [hra11, sig_fst_assoc, a.2, Category.comp_id]
  have hv' : v ≫ (U.ι ≫ pullback.fst y y ≫ y) = tT := by have hra12 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hv; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra12); rw [hra12]
  have hw' : w ≫ (U.ι ≫ pullback.fst y y ≫ y) = tT := by have hra13 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra13); rw [hra13, ja_fst_y]
  have hq'' : q' ≫ (U.ι ≫ pullback.fst y y ≫ y) = tT := by
    calc q' ≫ (U.ι ≫ pullback.fst y y ≫ y) = (q' ≫ U.ι ≫ pullback.fst y y) ≫ y := by
          simp only [Category.assoc]
      _ = (u ≫ U.ι ≫ pullback.fst y y) ≫ y := by rw [e4]
      _ = tT := by simp only [Category.assoc]; exact hu'
  have hx : (v ≫ m.1) ≫ y = tT := by rw [Category.assoc, hmy, hv']
  have hqa : q' ≫ U.ι ≫ pullback.fst y y = tT ≫ a.1 := by
    have hra14 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hu; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra14); rw [e4, hra14, sig_fst]
    simp only [tT, Category.assoc]
  have H1 : w ≫ m.1 = q' ≫ m.1 := hassoc tT ⟨u, hu'⟩ ⟨v, hv'⟩ ⟨w, hw'⟩ ⟨q', hq''⟩ e1 e2 e3 e4 e5
  have H2 : (v ≫ m.1) ≫ τ.1 = q' ≫ m.1 ≫ ι.1 := hτa tT ⟨v ≫ m.1, hx⟩ ⟨q', hq''⟩ hqa e5
  calc t₁ ≫ ga y U m a τ = (v ≫ m.1) ≫ τ.1 := by simp only [ga, v, Category.assoc]
    _ = q' ≫ m.1 ≫ ι.1 := H2
    _ = w ≫ m.1 ≫ ι.1 := by have hra15 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ H1; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra15); rw [hra15]

end Piece

section Level

abbrev bS (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (R' : Type u) [CommRing R'] [Algebra R R'] (R'' : Type u) [CommRing R''] [Algebra R' R'']

abbrev Y1 : Scheme.{u} := pullback y (bS R R')

abbrev Y2 : Scheme.{u} := pullback y (bS R' R'' ≫ bS R R')

abbrev y1 : Y1 y R' ⟶ Spec (CommRingCat.of R') := pullback.snd y (bS R R')

abbrev y2 : Y2 y R' R'' ⟶ Spec (CommRingCat.of R'') := pullback.snd y (bS R' R'' ≫ bS R R')

abbrev p1 : Y1 y R' ⟶ Y := pullback.fst y (bS R R')

abbrev p2 : Y2 y R' R'' ⟶ Y := pullback.fst y (bS R' R'' ≫ bS R R')

def r : Y2 y R' R'' ⟶ Y1 y R' :=
  pullback.lift (p2 y R' R'') (y2 y R' R'' ≫ bS R' R'')
      (by rw [Category.assoc]; exact pullback.condition)

@[simp]
theorem r_p1 : r y R' R'' ≫ p1 y R' = p2 y R' R'' := pullback.lift_fst _ _ _

@[simp]
theorem r_p1_assoc {Zra : _} (hra : _ ⟶ Zra) :
    r y R' R'' ≫ p1 y R' ≫ hra = p2 y R' R'' ≫ hra := by
  have w : r y R' R'' ≫ p1 y R' = p2 y R' R'' := by apply r_p1 <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem r_y1 : r y R' R'' ≫ y1 y R' = y2 y R' R'' ≫ bS R' R'' := pullback.lift_snd _ _ _

@[simp]
theorem r_y1_assoc {Zra : _} (hra : _ ⟶ Zra) :
    r y R' R'' ≫ y1 y R' ≫ hra = y2 y R' R'' ≫ bS R' R'' ≫ hra := by
  have w : r y R' R'' ≫ y1 y R' = y2 y R' R'' ≫ bS R' R'' := by apply r_y1 <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem isPullback_r : IsPullback (r y R' R'') (y2 y R' R'') (y1 y R') (bS R' R'') := by
  refine IsPullback.of_right (h₁₂ := p1 y R') (v₁₃ := y) (h₂₂ := bS R R') ?_ (r_y1 y R' R'')
    (IsPullback.of_hasPullback y (bS R R'))
  rw [r_p1]
  exact IsPullback.of_hasPullback y (bS R' R'' ≫ bS R R')

abbrev P1 : Scheme.{u} := pullback (y1 y R') (y1 y R')

abbrev P2 : Scheme.{u} := pullback (y2 y R' R'') (y2 y R' R'')

def pi1 : P1 y R' ⟶ pullback y y :=
  pullback.map _ _ _ _ (p1 y R') (p1 y R') (bS R R') pullback.condition.symm pullback.condition.symm

def pi2 : P2 y R' R'' ⟶ pullback y y :=
  pullback.map _ _ _ _ (p2 y R' R'') (p2 y R' R'') (bS R' R'' ≫ bS R R')
    pullback.condition.symm pullback.condition.symm

def rho : P2 y R' R'' ⟶ P1 y R' :=
  pullback.map _ _ _ _ (r y R' R'') (r y R' R'') (bS R' R'') (r_y1 y R' R'').symm
      (r_y1 y R' R'').symm

@[simp]
theorem pi1_fst : pi1 y R' ≫ pullback.fst y y = pullback.fst _ _ ≫ p1 y R' :=
    pullback.lift_fst _ _ _

@[simp]
theorem pi1_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    pi1 y R' ≫ pullback.fst y y ≫ hra = pullback.fst _ _ ≫ p1 y R' ≫ hra := by
  have w : pi1 y R' ≫ pullback.fst y y = pullback.fst _ _ ≫ p1 y R' := by apply pi1_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem pi1_snd : pi1 y R' ≫ pullback.snd y y = pullback.snd _ _ ≫ p1 y R' :=
    pullback.lift_snd _ _ _

@[simp]
theorem pi1_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    pi1 y R' ≫ pullback.snd y y ≫ hra = pullback.snd _ _ ≫ p1 y R' ≫ hra := by
  have w : pi1 y R' ≫ pullback.snd y y = pullback.snd _ _ ≫ p1 y R' := by apply pi1_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem pi2_fst : pi2 y R' R'' ≫ pullback.fst y y = pullback.fst _ _ ≫ p2 y R' R'' :=
    pullback.lift_fst _ _ _

@[simp]
theorem pi2_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    pi2 y R' R'' ≫ pullback.fst y y ≫ hra = pullback.fst _ _ ≫ p2 y R' R'' ≫ hra := by
  have w : pi2 y R' R'' ≫ pullback.fst y y = pullback.fst _ _ ≫ p2 y R' R'' := by apply pi2_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem pi2_snd : pi2 y R' R'' ≫ pullback.snd y y = pullback.snd _ _ ≫ p2 y R' R'' :=
    pullback.lift_snd _ _ _

@[simp]
theorem pi2_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    pi2 y R' R'' ≫ pullback.snd y y ≫ hra = pullback.snd _ _ ≫ p2 y R' R'' ≫ hra := by
  have w : pi2 y R' R'' ≫ pullback.snd y y = pullback.snd _ _ ≫ p2 y R' R'' := by apply pi2_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem rho_fst : rho y R' R'' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r y R' R'' :=
    pullback.lift_fst _ _ _

@[simp]
theorem rho_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    rho y R' R'' ≫ pullback.fst _ _ ≫ hra = pullback.fst _ _ ≫ r y R' R'' ≫ hra := by
  have w : rho y R' R'' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r y R' R'' := by apply rho_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem rho_snd : rho y R' R'' ≫ pullback.snd _ _ = pullback.snd _ _ ≫ r y R' R'' :=
    pullback.lift_snd _ _ _

@[simp]
theorem rho_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    rho y R' R'' ≫ pullback.snd _ _ ≫ hra = pullback.snd _ _ ≫ r y R' R'' ≫ hra := by
  have w : rho y R' R'' ≫ pullback.snd _ _ = pullback.snd _ _ ≫ r y R' R'' := by apply rho_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem rho_pi1 : rho y R' R'' ≫ pi1 y R' = pi2 y R' R'' := by
  apply pullback.hom_ext
  · rw [Category.assoc, pi1_fst, rho_fst_assoc, r_p1, pi2_fst]
  · rw [Category.assoc, pi1_snd, rho_snd_assoc, r_p1, pi2_snd]

theorem isPullback_pi1_fst :
    IsPullback (pi1 y R') (pullback.fst (y1 y R') (y1 y R')) (pullback.fst y y) (p1 y R') := by
  refine IsPullback.of_right (h₁₂ := pullback.snd y y) (v₁₃ := y) (h₂₂ := y) ?_ (pi1_fst y R')
    (IsPullback.of_hasPullback y y).flip
  rw [pi1_snd]
  have h := (IsPullback.of_hasPullback (y1 y R') (y1 y R')).flip.paste_horiz
    (IsPullback.of_hasPullback y (bS R R'))
  rwa [← pullback.condition] at h

theorem isPullback_pi2_fst :
    IsPullback (pi2 y R' R'') (pullback.fst (y2 y R' R'') (y2 y R' R'')) (pullback.fst y y)
        (p2 y R' R'') := by
  refine IsPullback.of_right (h₁₂ := pullback.snd y y) (v₁₃ := y) (h₂₂ := y) ?_ (pi2_fst y R' R'')
    (IsPullback.of_hasPullback y y).flip
  rw [pi2_snd]
  have h := (IsPullback.of_hasPullback (y2 y R' R'') (y2 y R' R'')).flip.paste_horiz
    (IsPullback.of_hasPullback y (bS R' R'' ≫ bS R R'))
  rwa [← pullback.condition] at h

theorem isPullback_pi2_snd :
    IsPullback (pi2 y R' R'') (pullback.snd (y2 y R' R'') (y2 y R' R'')) (pullback.snd y y)
        (p2 y R' R'') := by
  refine IsPullback.of_right (h₁₂ := pullback.fst y y) (v₁₃ := y) (h₂₂ := y) ?_ (pi2_snd y R' R'')
    (IsPullback.of_hasPullback y y)
  rw [pi2_fst]
  have h := (IsPullback.of_hasPullback (y2 y R' R'') (y2 y R' R'')).paste_horiz
    (IsPullback.of_hasPullback y (bS R' R'' ≫ bS R R'))
  rwa [← pullback.condition] at h

theorem isPullback_pi2_base :
    IsPullback (pi2 y R' R'') (pullback.fst (y2 y R' R'') (y2 y R' R'') ≫ y2 y R' R'')
      (pullback.fst y y ≫ y) (bS R' R'' ≫ bS R R') :=
  (isPullback_pi2_fst y R' R'').paste_vert (IsPullback.of_hasPullback y (bS R' R'' ≫ bS R R'))

theorem isPullback_rho_snd :
    IsPullback (rho y R' R'') (pullback.snd (y2 y R' R'') (y2 y R' R'')) (pullback.snd
        (y1 y R') (y1 y R'))
      (r y R' R'') := by
  refine IsPullback.of_right (h₁₂ := pullback.fst (y1 y R') (y1 y R')) (v₁₃ := y1 y R') (h₂₂ :=
      y1 y R') ?_
    (rho_snd y R' R'') (IsPullback.of_hasPullback (y1 y R') (y1 y R'))
  rw [rho_fst]
  have h := (IsPullback.of_hasPullback (y2 y R' R'') (y2 y R' R'')).paste_horiz
      (isPullback_r y R' R'')
  rwa [← r_y1] at h

scoped instance etale_bS [Algebra.Etale R' R''] : Etale (bS R' R'') := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
  infer_instance

scoped instance etale_r [Algebra.Etale R' R''] : Etale (r y R' R'') :=
  MorphismProperty.of_isPullback (P := @Etale) (isPullback_r y R' R'').flip inferInstance

scoped instance etale_rho [Algebra.Etale R' R''] : Etale (rho y R' R'') :=
  MorphismProperty.of_isPullback (P := @Etale) (isPullback_rho_snd y R' R'').flip inferInstance

variable (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)

abbrev U2 : (P2 y R' R'').Opens := pi2 y R' R'' ⁻¹ᵁ U

abbrev piU : (U2 y R' R'' U : Scheme.{u}) ⟶ U := pi2 y R' R'' ∣_ U

theorem piU_ι : piU y R' R'' U ≫ U.ι = (U2 y R' R'' U).ι ≫ pi2 y R' R'' := morphismRestrict_ι _ _

theorem piU_ι_assoc {Zra : _} (hra : _ ⟶ Zra) :
    piU y R' R'' U ≫ U.ι ≫ hra = (U2 y R' R'' U).ι ≫ pi2 y R' R'' ≫ hra := by
  have w : piU y R' R'' U ≫ U.ι = (U2 y R' R'' U).ι ≫ pi2 y R' R'' := by apply piU_ι <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem piU_fst : piU y R' R'' U ≫ U.ι ≫ pullback.fst y y =
    (U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫ p2 y R' R'' := by
  rw [piU_ι_assoc, pi2_fst]

theorem piU_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    piU y R' R'' U ≫ U.ι ≫ pullback.fst y y ≫ hra = (U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫ p2 y R' R'' ≫ hra := by
  have w : piU y R' R'' U ≫ U.ι ≫ pullback.fst y y = (U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫ p2 y R' R'' := by apply piU_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem piU_snd : piU y R' R'' U ≫ U.ι ≫ pullback.snd y y =
    (U2 y R' R'' U).ι ≫ pullback.snd _ _ ≫ p2 y R' R'' := by
  rw [piU_ι_assoc, pi2_snd]

theorem m2_w : (piU y R' R'' U ≫ m.1) ≫ y =
    ((U2 y R' R'' U).ι ≫ pullback.fst (y2 y R' R'') (y2 y R' R'') ≫ y2 y R' R'') ≫ (bS R' R'' ≫
        bS R R') := by
  rw [Category.assoc, m.2, piU_fst_assoc, Category.assoc, Category.assoc, ← pullback.condition]

def m2 : SchemeHomOver ((U2 y R' R'' U).ι ≫ pullback.fst (y2 y R' R'') (y2 y R' R'') ≫ y2 y R' R'')
    (y2 y R' R'') :=
  ⟨pullback.lift (piU y R' R'' U ≫ m.1) ((U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫ y2 y R' R'')
      (m2_w y R' R'' U m),
    pullback.lift_snd _ _ _⟩

@[simp]
theorem m2_p2 : (m2 y R' R'' U m).1 ≫ p2 y R' R'' = piU y R' R'' U ≫ m.1 := pullback.lift_fst _ _ _

@[simp]
theorem m2_p2_assoc {Zra : _} (hra : _ ⟶ Zra) :
    (m2 y R' R'' U m).1 ≫ p2 y R' R'' ≫ hra = piU y R' R'' U ≫ m.1 ≫ hra := by
  have w : (m2 y R' R'' U m).1 ≫ p2 y R' R'' = piU y R' R'' U ≫ m.1 := by apply m2_p2 <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem m2_y2 : (m2 y R' R'' U m).1 ≫ y2 y R' R'' = (U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫
    y2 y R' R'' :=
  pullback.lift_snd _ _ _

@[simp]
theorem m2_y2_assoc {Zra : _} (hra : _ ⟶ Zra) :
    (m2 y R' R'' U m).1 ≫ y2 y R' R'' ≫ hra = (U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫ y2 y R' R'' ≫ hra := by
  have w : (m2 y R' R'' U m).1 ≫ y2 y R' R'' = (U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫ y2 y R' R'' := by apply m2_y2 <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem Phi2_pi2 : firstMultiplicationChart (y2 y R' R'') (U2 y R' R'' U) (m2 y R' R'' U m)
    ≫ pi2 y R' R'' =
    piU y R' R'' U ≫ firstMultiplicationChart y U m := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pi2_fst, pullback.lift_fst, pullback.lift_fst_assoc, piU_fst]
  · simp only [Category.assoc, pi2_snd, pullback.lift_snd, pullback.lift_snd_assoc, m2_p2]

theorem isPullback_Phi2 :
    IsPullback (firstMultiplicationChart (y2 y R' R'') (U2 y R' R'' U) (m2 y R' R'' U m))
      (piU y R' R'' U) (pi2 y R' R'')
      (firstMultiplicationChart y U m) := by
  have HU : IsPullback (piU y R' R'' U) ((U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫ y2 y R' R'')
      (U.ι ≫ pullback.fst y y ≫ y) (bS R' R'' ≫ bS R R') :=
    (isPullback_morphismRestrict (pi2 y R' R'') U).paste_vert (isPullback_pi2_base y R' R'')
  refine (IsPullback.of_bot (h₁₁ := piU y R' R'' U) (v₁₁ :=
      firstMultiplicationChart (y2 y R' R'') (U2 y R' R'' U) (m2 y R' R'' U m))
    (v₁₂ := firstMultiplicationChart y U m) ?_ (Phi2_pi2 y R' R'' U m).symm
      (isPullback_pi2_base y R' R'')).flip
  rwa [pullback.lift_fst_assoc, pullback.lift_fst_assoc]

scoped instance isOpenImmersion_Phi2 [IsOpenImmersion (firstMultiplicationChart y U m)] :
    IsOpenImmersion (firstMultiplicationChart (y2 y R' R'') (U2 y R' R'' U) (m2 y R' R'' U m)) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (isPullback_Phi2 y R' R'' U m).flip inferInstance

theorem dense_fibre_U2
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (x₂ : Y2 y R' R'') :
    Dense ((Subtype.val : {q : ↑(P2 y R' R'') // (pullback.fst (y2 y R' R'')
        (y2 y R' R'')).base q = x₂} →
      ↑(P2 y R' R'')) ⁻¹' (U2 y R' R'' U : Set ↑(P2 y R' R''))) :=
  dense_fibre_of_isPullback (pullback.fst y y) (pullback.fst _ _) (pi2 y R' R'') (p2 y R' R'')
    (isPullback_pi2_fst y R' R'') x₂ _ (hU₁ _)

theorem dense_U2
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y)))) :
    Dense (U2 y R' R'' U : Set ↑(P2 y R' R'')) :=
  dense_of_forall_dense_fibre (fun q => (pullback.fst (y2 y R' R'') (y2 y R' R'')).base q) _
    (dense_fibre_U2 y R' R'' U hU₁)

theorem hassoc2
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 →
          p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y →
          q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R''))
    (u v p q : SchemeHomOver t ((U2 y R' R'' U).ι ≫ pullback.fst (y2 y R' R'') (y2 y R' R'') ≫
        y2 y R' R''))
    (h₁ : u.1 ≫ (U2 y R' R'' U).ι ≫ pullback.snd _ _ = v.1 ≫ (U2 y R' R'' U).ι ≫ pullback.fst _ _)
    (h₂ : p.1 ≫ (U2 y R' R'' U).ι ≫ pullback.fst _ _ = u.1 ≫ (m2 y R' R'' U m).1)
    (h₃ : p.1 ≫ (U2 y R' R'' U).ι ≫ pullback.snd _ _ = v.1 ≫ (U2 y R' R'' U).ι ≫ pullback.snd _ _)
    (h₄ : q.1 ≫ (U2 y R' R'' U).ι ≫ pullback.fst _ _ = u.1 ≫ (U2 y R' R'' U).ι ≫ pullback.fst _ _)
    (h₅ : q.1 ≫ (U2 y R' R'' U).ι ≫ pullback.snd _ _ = v.1 ≫ (m2 y R' R'' U m).1) :
    p.1 ≫ (m2 y R' R'' U m).1 = q.1 ≫ (m2 y R' R'' U m).1 := by
  let t₀ : T ⟶ Spec (CommRingCat.of R) := t ≫ bS R' R'' ≫ bS R R'
  have hdn : ∀ z : SchemeHomOver t ((U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫ y2 y R' R''),
      (z.1 ≫ piU y R' R'' U) ≫ (U.ι ≫ pullback.fst y y ≫ y) = t₀ := by
    intro z
    have hz : z.1 ≫ (U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫ y2 y R' R'' = t := z.2
    simp only [Category.assoc, t₀]
    have hra16 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hz; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra16); rw [piU_fst_assoc, pullback.condition (f := y) (g := bS R' R'' ≫ bS R R'), hra16]
  have hf : ∀ z : T ⟶ (U2 y R' R'' U : Scheme.{u}), (z ≫ piU y R' R'' U) ≫ U.ι ≫ pullback.fst y y =
      z ≫ (U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫ p2 y R' R'' := by
    intro z; rw [Category.assoc, piU_fst]
  have hs : ∀ z : T ⟶ (U2 y R' R'' U : Scheme.{u}), (z ≫ piU y R' R'' U) ≫ U.ι ≫ pullback.snd y y =
      z ≫ (U2 y R' R'' U).ι ≫ pullback.snd _ _ ≫ p2 y R' R'' := by
    intro z; rw [Category.assoc, piU_snd]
  have hm : ∀ z : T ⟶ (U2 y R' R'' U : Scheme.{u}), (z ≫ piU y R' R'' U) ≫ m.1 =
      z ≫ (m2 y R' R'' U m).1 ≫ p2 y R' R'' := by
    intro z; rw [Category.assoc, m2_p2]
  have H := hassoc t₀ ⟨_, hdn u⟩ ⟨_, hdn v⟩ ⟨_, hdn p⟩ ⟨_, hdn q⟩
    (by have hra17 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h₁; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra17); rw [hs, hf, hra17])
    (by have hra18 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h₂; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra18); rw [hf, hm, hra18])
    (by have hra19 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h₃; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra19); rw [hs, hs, hra19])
    (by have hra20 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h₄; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra20); rw [hf, hf, hra20])
    (by have hra21 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h₅; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra21); rw [hs, hm, hra21])
  apply pullback.hom_ext
  · simpa only [Category.assoc, m2_p2] using H
  · have hp : p.1 ≫ (U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫ y2 y R' R'' = t := p.2
    have hq : q.1 ≫ (U2 y R' R'' U).ι ≫ pullback.fst _ _ ≫ y2 y R' R'' = t := q.2
    simp only [Category.assoc, m2_y2]
    rw [hp, hq]

end Level

structure Ctx where

  R : Type u

  [instR : CommRing R]

  Y : Scheme.{u}

  y : Y ⟶ Spec (CommRingCat.of R)

  [smooth : Smooth y]

  U : (pullback y y).Opens

  m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y

  hU₁ : ∀ x : Y,
    Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
        ↑(pullback y y)) ⁻¹'
        (U : Set ↑(pullback y y)))

  hΦ : IsOpenImmersion (firstMultiplicationChart y U m)

  hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
      (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
    u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
    p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 →
        p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
    q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y →
        q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
    p.1 ≫ m.1 = q.1 ≫ m.1

  R' : Type u

  [instR' : CommRing R']

  [alg : Algebra R R']

  Y' : Scheme.{u}

  y' : Y' ⟶ Spec (CommRingCat.of R')

  [sep : IsSeparated y']

  ι : SchemeHomOver (y1 y R') y'

  R'' : Type u

  [instR'' : CommRing R'']

  [dom : IsDomain R'']

  [dvr : IsDiscreteValuationRing R'']

  [alg' : Algebra R' R'']

  [etale : Algebra.Etale R' R'']

  a : Spec (CommRingCat.of R'') ⟶ Y

  ha : a ≫ y = bS R' R'' ≫ bS R R'

  τ : Y2 y R' R'' ⟶ pullback y' (bS R' R'')

  hτ₁ : τ ≫ pullback.snd y' (bS R' R'') = y2 y R' R''

  hτ₂ : ∀ {T : Scheme.{u}} (x : T ⟶ Y2 y R' R'') (w : T ⟶ (U : Scheme.{u})) (v : T ⟶ Y1 y R'),
      w ≫ U.ι ≫ pullback.fst y y = x ≫ y2 y R' R'' ≫ a →
      w ≫ U.ι ≫ pullback.snd y y = x ≫ p2 y R' R'' →
      v ≫ p1 y R' = w ≫ m.1 →
      v ≫ y1 y R' = x ≫ y2 y R' R'' ≫ bS R' R'' →
      x ≫ τ ≫ pullback.fst y' (bS R' R'') = v ≫ ι.1

local instance s2lia_Ctx_instR  (D : Ctx) :
    CommRing D.R := D.instR

local instance s2lia_Ctx_smooth  (D : Ctx) :
    Smooth D.y := D.smooth

local instance s2lia_Ctx_hΦ  (D : Ctx) :
    IsOpenImmersion (firstMultiplicationChart D.y D.U D.m) := D.hΦ

local instance s2lia_Ctx_instR'  (D : Ctx) :
    CommRing D.R' := D.instR'

local instance s2lia_Ctx_alg  (D : Ctx) :
    Algebra D.R D.R' := D.alg

local instance s2lia_Ctx_sep  (D : Ctx) :
    IsSeparated D.y' := D.sep

local instance s2lia_Ctx_instR''  (D : Ctx) :
    CommRing D.R'' := D.instR''

local instance s2lia_Ctx_dom  (D : Ctx) :
    IsDomain D.R'' := D.dom

local instance s2lia_Ctx_dvr  (D : Ctx) :
    IsDiscreteValuationRing D.R'' := D.dvr

local instance s2lia_Ctx_alg'  (D : Ctx) :
    Algebra D.R' D.R'' := D.alg'

local instance s2lia_Ctx_etale  (D : Ctx) :
    Algebra.Etale D.R' D.R'' := D.etale

namespace Ctx

variable (C : Ctx.{u})

def a2 : SchemeHomOver (𝟙 (Spec (CommRingCat.of C.R''))) (y2 C.y C.R' C.R'') :=
  ⟨pullback.lift C.a (𝟙 _) (by rw [C.ha, Category.id_comp]), pullback.lift_snd _ _ _⟩

theorem a2_p2 : C.a2.1 ≫ p2 C.y C.R' C.R'' = C.a := pullback.lift_fst _ _ _

def ι2 : SchemeHomOver (y2 C.y C.R' C.R'') (pullback.snd C.y' (bS C.R' C.R'')) :=
  ⟨pullback.lift (r C.y C.R' C.R'' ≫ C.ι.1) (y2 C.y C.R' C.R'')
      (by rw [Category.assoc, C.ι.2, r_y1]),
    pullback.lift_snd _ _ _⟩

theorem ι2_fst : C.ι2.1 ≫ pullback.fst C.y' (bS C.R' C.R'') = r C.y C.R' C.R'' ≫ C.ι.1 :=
    pullback.lift_fst _ _ _

def τ2 : SchemeHomOver (y2 C.y C.R' C.R'') (pullback.snd C.y' (bS C.R' C.R'')) := ⟨C.τ, C.hτ₁⟩

abbrev U₂ : (P2 C.y C.R' C.R'').Opens := U2 C.y C.R' C.R'' C.U

abbrev m₂ := m2 C.y C.R' C.R'' C.U C.m

theorem hτa2 {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of C.R'')) (x : SchemeHomOver t
    (y2 C.y C.R' C.R''))
    (w : SchemeHomOver t (C.U₂.ι ≫ pullback.fst _ _ ≫ y2 C.y C.R' C.R''))
    (h₁ : w.1 ≫ C.U₂.ι ≫ pullback.fst _ _ = t ≫ C.a2.1)
    (h₂ : w.1 ≫ C.U₂.ι ≫ pullback.snd _ _ = x.1) :
    x.1 ≫ C.τ2.1 = w.1 ≫ C.m₂.1 ≫ C.ι2.1 := by
  have hx : x.1 ≫ y2 C.y C.R' C.R'' = t := x.2
  have hw : w.1 ≫ C.U₂.ι ≫ pullback.fst _ _ ≫ y2 C.y C.R' C.R'' = t := w.2
  have H := C.hτ₂ x.1 (w.1 ≫ piU C.y C.R' C.R'' C.U) (w.1 ≫ C.m₂.1 ≫ r C.y C.R' C.R'')
    (by have hra22 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h₁; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra22); have hra23 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hx; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra23); rw [Category.assoc, piU_fst, hra22, a2_p2, hra23])
    (by have hra24 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h₂; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra24); rw [Category.assoc, piU_snd, hra24])
    (by simp only [Category.assoc, r_p1, m2_p2])
    (by simp only [Category.assoc, r_y1, m2_y2_assoc]; have hra25 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra25); have hra26 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hx; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra26); rw [hra25, hra26])
  apply pullback.hom_ext
  · simpa only [τ2, Category.assoc, ι2_fst] using H
  · have e₂ := C.ι2.2
    simp only [τ2, Category.assoc, C.hτ₁, hx]
    rw [e₂, m2_y2, hw]

abbrev F : (P2 C.y C.R' C.R'').Opens := Fa (y2 C.y C.R' C.R'') C.U₂ C.a2

abbrev j : (C.F : Scheme.{u}) ⟶ P2 C.y C.R' C.R'' := ja (y2 C.y C.R' C.R'') C.U₂ C.m₂ C.a2

abbrev g2 : (C.F : Scheme.{u}) ⟶ pullback C.y' (bS C.R' C.R'') :=
    ga (y2 C.y C.R' C.R'') C.U₂ C.m₂ C.a2 C.τ2

def g : (C.F : Scheme.{u}) ⟶ C.Y' := C.g2 ≫ pullback.fst C.y' (bS C.R' C.R'')

def f0 : (C.F : Scheme.{u}) ⟶ P1 C.y C.R' := C.j ≫ rho C.y C.R' C.R''

theorem f0_fst : C.f0 ≫ pullback.fst _ _ = C.j ≫ pullback.fst _ _ ≫ r C.y C.R' C.R'' := by
  rw [f0, Category.assoc, rho_fst]

theorem f0_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    C.f0 ≫ pullback.fst _ _ ≫ hra = C.j ≫ pullback.fst _ _ ≫ r C.y C.R' C.R'' ≫ hra := by
  have w : C.f0 ≫ pullback.fst _ _ = C.j ≫ pullback.fst _ _ ≫ r C.y C.R' C.R'' := by apply f0_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem f0_snd : C.f0 ≫ pullback.snd _ _ = C.j ≫ pullback.snd _ _ ≫ r C.y C.R' C.R'' := by
  rw [f0, Category.assoc, rho_snd]

theorem f0_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    C.f0 ≫ pullback.snd _ _ ≫ hra = C.j ≫ pullback.snd _ _ ≫ r C.y C.R' C.R'' ≫ hra := by
  have w : C.f0 ≫ pullback.snd _ _ = C.j ≫ pullback.snd _ _ ≫ r C.y C.R' C.R'' := by apply f0_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem f0_pi1 : C.f0 ≫ pi1 C.y C.R' = C.j ≫ pi2 C.y C.R' C.R'' := by
  rw [f0, Category.assoc, rho_pi1]

theorem isOpenMap_f0 : IsOpenMap C.f0.base := by
  rw [f0]; exact (C.j ≫ rho C.y C.R' C.R'').isOpenMap

theorem g_y' : C.g ≫ C.y' = C.f0 ≫ pullback.fst _ _ ≫ y1 C.y C.R' := by
  have h : C.g2 ≫ pullback.snd C.y' (bS C.R' C.R'') = C.j ≫ pullback.fst _ _ ≫ y2 C.y C.R' C.R'' :=
    ga_y' (y2 C.y C.R' C.R'') C.U₂ C.m₂ C.a2 C.τ2
  have hra27 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra27); rw [g, Category.assoc, pullback.condition, hra27, f0_fst_assoc, r_y1]

abbrev O : (C.F : Scheme.{u}).Opens := C.j ⁻¹ᵁ C.U₂

def wO : (C.O : Scheme.{u}) ⟶ C.U₂ :=
  IsOpenImmersion.lift C.U₂.ι (C.O.ι ≫ C.j) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    exact p.2)

theorem wO_ι : C.wO ≫ C.U₂.ι = C.O.ι ≫ C.j := IsOpenImmersion.lift_fac _ _ _

theorem wO_ι_assoc {Zra : _} (hra : _ ⟶ Zra) :
    C.wO ≫ C.U₂.ι ≫ hra = C.O.ι ≫ C.j ≫ hra := by
  have w : C.wO ≫ C.U₂.ι = C.O.ι ≫ C.j := by apply wO_ι <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

scoped instance isReduced_P2 : IsReduced (P2 C.y C.R' C.R'') :=
  AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian
    (pullback.fst (y2 C.y C.R' C.R'') (y2 C.y C.R' C.R'') ≫ y2 C.y C.R' C.R'')

theorem O_agree : C.O.ι ≫ C.g2 = C.wO ≫ C.m₂.1 ≫ C.ι2.1 := by
  let WO : (C.O : Scheme.{u}).Opens := C.O.ι ⁻¹ᵁ (theta (y2 C.y C.R' C.R'') C.U₂ C.m₂ C.a2 ⁻¹ᵁ C.U₂)
  have hWO : Dense (WO : Set C.O) :=
    (dense_theta_preimage (y2 C.y C.R' C.R'') C.U₂ C.m₂ C.a2
      (dense_Ua (y2 C.y C.R' C.R'') C.U₂ C.a2
          (dense_fibre_U2 C.y C.R' C.R'' C.U C.hU₁))).preimage C.O.ι.isOpenMap
  refine eq_of_comp_ι_eq (pullback.snd C.y' (bS C.R' C.R'')) ?_ WO hWO ?_
  · have e₂ := C.ι2.2
    rw [Category.assoc, ga_y', Category.assoc, Category.assoc, e₂, m2_y2, wO_ι_assoc]
  · rw [← Category.assoc, ← Category.assoc]
    refine agree_piece (y2 C.y C.R' C.R'') C.U₂ C.m₂ C.a2
      (fun t u v p q => hassoc2 C.y C.R' C.R'' C.U C.m C.hassoc t u v p q) C.ι2 C.τ2
      (fun t x w => C.hτa2 t x w) _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, wO_ι]
    · intro p
      refine ⟨?_, p.2⟩
      change C.j p.1.1 ∈ C.U₂
      exact p.1.2

theorem O_g : C.O.ι ≫ C.g = C.wO ≫ C.m₂.1 ≫ r C.y C.R' C.R'' ≫ C.ι.1 := by
  have hra28 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ C.O_agree; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra28); rw [g, hra28, ι2_fst]

theorem g_eq_of_O {T : Scheme.{u}} (o : T ⟶ (C.O : Scheme.{u})) (w : T ⟶ (C.U : Scheme.{u}))
    (hw : w ≫ C.U.ι = o ≫ C.wO ≫ piU C.y C.R' C.R'' C.U ≫ C.U.ι)
    (v : T ⟶ Y1 C.y C.R') (hv₁ : v ≫ p1 C.y C.R' = w ≫ C.m.1)
    (hv₂ : v ≫ y1 C.y C.R' = o ≫ C.O.ι ≫ C.f0 ≫ pullback.fst _ _ ≫ y1 C.y C.R') :
    o ≫ C.O.ι ≫ C.g = v ≫ C.ι.1 := by
  have hw' : w = o ≫ C.wO ≫ piU C.y C.R' C.R'' C.U := by
    rw [← cancel_mono C.U.ι, hw]; simp only [Category.assoc]
  rw [O_g]
  simp only [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, r_p1, m2_p2]
    rw [hv₁, hw']; simp only [Category.assoc]
  · simp only [Category.assoc, r_y1, m2_y2_assoc]
    rw [hv₂, wO_ι_assoc, f0_fst_assoc, r_y1]

def V : (P1 C.y C.R').Opens := ⟨Set.range C.f0.base, C.isOpenMap_f0.isOpen_range⟩

abbrev FV : (C.F : Scheme.{u}).Opens := C.f0 ⁻¹ᵁ C.V

scoped instance etale_f0 : Etale C.f0 := by rw [f0]; infer_instance

def c : (C.FV : Scheme.{u}) ⟶ C.V := C.f0 ∣_ C.V

scoped instance etale_c : Etale C.c := by rw [c]; infer_instance

scoped instance surjective_c : Surjective C.c := ⟨by
  rintro ⟨_, x, rfl⟩
  refine ⟨⟨x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
  rw [c]
  exact morphismRestrict_base_coe _ _ _⟩

theorem FVι_f0 : C.FV.ι ≫ C.f0 = C.c ≫ C.V.ι := by rw [c]; exact (morphismRestrict_ι _ _).symm

theorem FVι_f0_assoc {Zra : _} (hra : _ ⟶ Zra) :
    C.FV.ι ≫ C.f0 ≫ hra = C.c ≫ C.V.ι ≫ hra := by
  have w : C.FV.ι ≫ C.f0 = C.c ≫ C.V.ι := by apply FVι_f0 <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

def g' : (C.FV : Scheme.{u}) ⟶ C.Y' := C.FV.ι ≫ C.g

theorem key {T : Scheme.{u}} (i : T ⟶ (C.FV : Scheme.{u})) (hi : ∀ p : T, (i ≫ C.FV.ι) p ∈ C.O) :
    ∃ (w : T ⟶ (C.U : Scheme.{u})) (v : T ⟶ Y1 C.y C.R'),
      w ≫ C.U.ι = i ≫ C.c ≫ C.V.ι ≫ pi1 C.y C.R' ∧
      v ≫ p1 C.y C.R' = w ≫ C.m.1 ∧
      v ≫ y1 C.y C.R' = i ≫ C.c ≫ C.V.ι ≫ pullback.fst _ _ ≫ y1 C.y C.R' ∧
      i ≫ C.g' = v ≫ C.ι.1 := by
  let t : T ⟶ (C.F : Scheme.{u}) := i ≫ C.FV.ι
  have hr : Set.range t.base ⊆ (C.O : Set C.F) := by
    rintro _ ⟨p, rfl⟩; exact hi p
  let o := IsOpenImmersion.lift C.O.ι t (by rwa [Scheme.Opens.range_ι])
  have ho : o ≫ C.O.ι = t := IsOpenImmersion.lift_fac _ _ _
  let w : T ⟶ (C.U : Scheme.{u}) := o ≫ C.wO ≫ piU C.y C.R' C.R'' C.U
  have hw : w ≫ C.U.ι = i ≫ C.c ≫ C.V.ι ≫ pi1 C.y C.R' := by
    simp only [w, Category.assoc]
    have hra29 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ ho; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra29); rw [piU_ι, wO_ι_assoc, hra29, ← f0_pi1]
    simp only [t, Category.assoc]
    rw [FVι_f0_assoc]
  have hvw : (w ≫ C.m.1) ≫ C.y = (i ≫ C.c ≫ C.V.ι ≫ pullback.fst _ _ ≫ y1 C.y C.R') ≫
      bS C.R C.R' := by
    have hra30 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra30); rw [Category.assoc, C.m.2, hra30, pi1_fst_assoc, pullback.condition (f := C.y) (g :=
        bS C.R C.R')]
    simp only [Category.assoc]
  refine ⟨w, pullback.lift _ _ hvw, hw, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
  have := C.g_eq_of_O o w
      (by simp only [w, Category.assoc]) (pullback.lift _ _ hvw) (pullback.lift_fst _ _ _)
    (by
      have hra31 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ ho; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra31); rw [pullback.lift_snd, hra31]
      simp only [t, Category.assoc]
      rw [FVι_f0_assoc])
  have hra32 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ ho; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra32); rw [hra32] at this
  rw [g']
  simpa only [t, Category.assoc] using this

theorem desc_cond {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ (C.FV : Scheme.{u})) (h : g₁ ≫ C.c = g₂ ≫ C.c) :
    g₁ ≫ C.g' = g₂ ≫ C.g' := by
  let k : Z ⟶ pullback C.c C.c := pullback.lift g₁ g₂ h
  suffices H : pullback.fst C.c C.c ≫ C.g' = pullback.snd C.c C.c ≫ C.g' by
    have := congrArg (k ≫ ·) H
    simpa only [k, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using this
  have : IsReduced (pullback C.c C.c) :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian
      (pullback.fst C.c C.c ≫ C.FV.ι ≫ C.F.ι ≫ pullback.fst (y2 C.y C.R' C.R'')
          (y2 C.y C.R' C.R'') ≫ y2 C.y C.R' C.R'')
  let W : (pullback C.c C.c).Opens := ((pullback.fst C.c C.c ≫ C.FV.ι) ⁻¹ᵁ C.O) ⊓
      ((pullback.snd C.c C.c ≫ C.FV.ι) ⁻¹ᵁ C.O)
  have hO : Dense (C.O : Set C.F) := (dense_U2 C.y C.R' C.R'' C.U C.hU₁).preimage C.j.isOpenMap
  have hW : Dense (W : Set ↑(pullback C.c C.c)) := by
    refine Dense.inter_of_isOpen_left ?_ ?_ (TopologicalSpace.Opens.isOpen _)
    · exact hO.preimage (pullback.fst C.c C.c ≫ C.FV.ι).isOpenMap
    · exact hO.preimage (pullback.snd C.c C.c ≫ C.FV.ι).isOpenMap
  refine eq_of_comp_ι_eq C.y' ?_ W hW ?_
  · rw [g', Category.assoc, Category.assoc, Category.assoc, Category.assoc, g_y', FVι_f0_assoc,
      pullback.condition_assoc]
  · obtain ⟨w₁, v₁, hw₁, hv₁, hv₁', H₁⟩ := C.key (W.ι ≫ pullback.fst C.c C.c) (fun p => p.2.1)
    obtain ⟨w₂, v₂, hw₂, hv₂, hv₂', H₂⟩ := C.key (W.ι ≫ pullback.snd C.c C.c) (fun p => p.2.2)
    simp only [Category.assoc] at H₁ H₂
    rw [H₁, H₂]
    congr 1
    have hw12 : w₁ = w₂ := by
      rw [← cancel_mono C.U.ι, hw₁, hw₂]
      simp only [Category.assoc, pullback.condition_assoc]
    apply pullback.hom_ext
    · rw [hv₁, hv₂, hw12]
    · rw [hv₁', hv₂']
      simp only [Category.assoc, pullback.condition_assoc]

def G : (C.V : Scheme.{u}) ⟶ C.Y' :=
  EffectiveEpi.desc C.c C.g' (fun g₁ g₂ h => C.desc_cond g₁ g₂ h)

theorem c_G : C.c ≫ C.G = C.g' := EffectiveEpi.fac _ _ _

theorem G_y' : C.G ≫ C.y' = C.V.ι ≫ pullback.fst _ _ ≫ y1 C.y C.R' := by
  have : Epi C.c := Flat.epi_of_flat_of_surjective _
  have hra33 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ C.c_G; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra33); rw [← cancel_epi C.c, hra33, g', Category.assoc, g_y', FVι_f0_assoc]

theorem G_agree {T : Scheme.{u}} (s : T ⟶ (C.V : Scheme.{u})) (w : T ⟶ (C.U : Scheme.{u}))
    (v : T ⟶ Y1 C.y C.R')
    (h₁ : s ≫ C.V.ι ≫ pullback.fst _ _ ≫ p1 C.y C.R' = w ≫ C.U.ι ≫ pullback.fst C.y C.y)
    (h₂ : s ≫ C.V.ι ≫ pullback.snd _ _ ≫ p1 C.y C.R' = w ≫ C.U.ι ≫ pullback.snd C.y C.y)
    (h₃ : v ≫ p1 C.y C.R' = w ≫ C.m.1)
    (h₄ : v ≫ y1 C.y C.R' = s ≫ C.V.ι ≫ pullback.fst _ _ ≫ y1 C.y C.R') :
    s ≫ C.G = v ≫ C.ι.1 := by
  have : Epi (pullback.fst s C.c) := Flat.epi_of_flat_of_surjective _
  rw [← cancel_epi (pullback.fst s C.c), ← Category.assoc, pullback.condition, Category.assoc,
      C.c_G]
  have hsw : s ≫ C.V.ι ≫ pi1 C.y C.R' = w ≫ C.U.ι := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, pi1_fst] using h₁
    · simpa only [Category.assoc, pi1_snd] using h₂
  have hi : ∀ p, (pullback.snd s C.c ≫ C.FV.ι) p ∈ C.O := by
    intro p
    change ((pullback.snd s C.c ≫ C.FV.ι) ≫ C.j ≫ pi2 C.y C.R' C.R'') p ∈ C.U
    rw [← f0_pi1, Category.assoc, FVι_f0_assoc, ← pullback.condition_assoc, hsw,
        Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply]
    exact (w _).2
  obtain ⟨w', v', hw', hv', hv'', H⟩ := C.key (pullback.snd s C.c) hi
  rw [H, ← Category.assoc]
  congr 1
  have hww : w' = pullback.fst s C.c ≫ w := by
    rw [← cancel_mono C.U.ι, hw', Category.assoc, ← hsw, pullback.condition_assoc]
  apply pullback.hom_ext
  · rw [hv', Category.assoc, h₃, hww, Category.assoc]
  · rw [hv'', Category.assoc, h₄, pullback.condition_assoc]

theorem range_subset_V {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of C.R'')) (w₁ w₂ : T ⟶
    (C.U : Scheme.{u}))
    (s : T ⟶ P1 C.y C.R')
    (hw₁ : w₁ ≫ C.U.ι ≫ pullback.fst C.y C.y = t ≫ C.a)
    (hw₂ : w₂ ≫ C.U.ι ≫ pullback.fst C.y C.y = w₁ ≫ C.U.ι ≫ pullback.snd C.y C.y)
    (hs₁ : s ≫ pullback.fst _ _ ≫ p1 C.y C.R' = w₁ ≫ C.m.1)
    (hs₂ : s ≫ pullback.snd _ _ ≫ p1 C.y C.R' = w₂ ≫ C.U.ι ≫ pullback.snd C.y C.y)
    (hs₃ : s ≫ pullback.fst _ _ ≫ y1 C.y C.R' = t ≫ bS C.R' C.R'') :
    Set.range s.base ⊆ (C.V : Set ↑(P1 C.y C.R')) := by
  have hb : (w₁ ≫ C.U.ι ≫ pullback.snd C.y C.y) ≫ C.y = t ≫ bS C.R' C.R'' ≫ bS C.R C.R' := by
    have hra34 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw₁; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra34); rw [Category.assoc, Category.assoc, ← pullback.condition, hra34, C.ha]
  have hv : (w₂ ≫ C.U.ι ≫ pullback.snd C.y C.y) ≫ C.y = t ≫ bS C.R' C.R'' ≫ bS C.R C.R' := by
    have hra35 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw₂; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra35); rw [Category.assoc, Category.assoc, ← pullback.condition, hra35]
    simpa only [Category.assoc] using hb
  let b : T ⟶ Y2 C.y C.R' C.R'' := pullback.lift _ _ hb
  let v : T ⟶ Y2 C.y C.R' C.R'' := pullback.lift _ _ hv
  have hbv₀ : b ≫ y2 C.y C.R' C.R'' = v ≫ y2 C.y C.R' C.R'' := by
    simp only [b, v, pullback.lift_snd]
  let bv : T ⟶ P2 C.y C.R' C.R'' := pullback.lift b v hbv₀
  have hbv : bv ≫ pi2 C.y C.R' C.R'' = w₂ ≫ C.U.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, pi2_fst, pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc, hw₂]
    · rw [Category.assoc, pi2_snd, pullback.lift_snd_assoc, pullback.lift_fst, Category.assoc]
  have hbsig : b ≫ sig (y2 C.y C.R' C.R'') C.a2 ≫ pi2 C.y C.R' C.R'' = w₁ ≫ C.U.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pi2_fst, sig_fst_assoc, a2_p2,
        pullback.lift_snd_assoc, Category.assoc,
        hw₁]
    · rw [Category.assoc, Category.assoc, pi2_snd, sig_snd_assoc, pullback.lift_fst, Category.assoc]
  have hF : Set.range bv.base ⊆ (C.F : Set ↑(P2 C.y C.R' C.R'')) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨?_, ?_⟩
    · change (bv ≫ pullback.fst _ _ ≫ sig (y2 C.y C.R' C.R'') C.a2 ≫ pi2 C.y C.R' C.R'') p ∈ C.U
      rw [show bv ≫ pullback.fst _ _ ≫ sig (y2 C.y C.R' C.R'') C.a2 ≫ pi2 C.y C.R' C.R'' = w₁ ≫
          C.U.ι by
        rw [pullback.lift_fst_assoc, hbsig], Scheme.Hom.comp_apply]
      exact (w₁ p).2
    · change (bv ≫ pi2 C.y C.R' C.R'') p ∈ C.U
      rw [hbv, Scheme.Hom.comp_apply]
      exact (w₂ p).2
  let φ := IsOpenImmersion.lift C.F.ι bv (by rwa [Scheme.Opens.range_ι])
  have hφ : φ ≫ C.F.ι = bv := IsOpenImmersion.lift_fac _ _ _
  have hφu : φ ≫ toUa (y2 C.y C.R' C.R'') C.U₂ C.a2 ≫ zeta (y2 C.y C.R' C.R'') C.U₂ C.a2 ≫
      piU C.y C.R' C.R'' C.U =
      w₁ := by
    have hra36 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hφ; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra36); rw [← cancel_mono C.U.ι, Category.assoc, Category.assoc, Category.assoc, piU_ι,
        zeta_ι_assoc, toUa_ι_assoc,
      hra36, ← hbsig, pullback.lift_fst_assoc]
  have hja₁ : C.j ≫ pullback.fst _ _ ≫ p2 C.y C.R' C.R'' =
      toUa (y2 C.y C.R' C.R'') C.U₂ C.a2 ≫ zeta (y2 C.y C.R' C.R'') C.U₂ C.a2 ≫
          piU C.y C.R' C.R'' C.U ≫ C.m.1 := by
    rw [ja_fst_assoc, Phia, Category.assoc, m2_p2]
  have hja₂ : C.j ≫ pullback.fst _ _ ≫ y2 C.y C.R' C.R'' = C.F.ι ≫ pullback.fst _ _ ≫
      y2 C.y C.R' C.R'' := by
    rw [ja_fst_assoc, Phia_y, toUa_ι_assoc]
  have hja₃ : C.j ≫ pullback.snd _ _ = C.F.ι ≫ pullback.snd _ _ := ja_snd _ _ _ _
  have hs : s = φ ≫ C.f0 := by
    apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp only [Category.assoc]
    · have hra37 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hφu; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra37); rw [hs₁, f0_fst_assoc, r_p1, hja₁, hra37]
    · have hra38 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hja₂; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra38); have hra39 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hφ; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra39); rw [hs₃, f0_fst_assoc, r_y1, hra38, hra39, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc]
    · have hra40 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hja₃; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra40); have hra41 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hφ; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra41); rw [hs₂, f0_snd_assoc, r_p1, hra40, hra41, pullback.lift_snd_assoc,
        pullback.lift_fst]
    · have hra42 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hja₂; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra42); have hra43 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hφ; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra43); rw [← pullback.condition (f := y1 C.y C.R') (g :=
        y1 C.y C.R'), hs₃, f0_fst_assoc, r_y1, hra42,
        hra43, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  rw [hs]
  rintro _ ⟨p, rfl⟩
  exact ⟨φ p, by rw [Scheme.Hom.comp_apply]⟩

end Ctx

end TranslationPiece

end
end EtaleTranslationPieces
end NOSProofs
end AbelianVarieties

namespace NeronModelInfra

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Topology
open AbelianVarieties.NOSProofs.EtaleTranslationPieces.TranslationPiece

theorem exists_opens_forall_range_subset_of_comp_translation_eq_of_etale
    {R : Type u} [CommRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R)) [Smooth y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 →
          p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y →
          q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    (R' : Type u) [CommRing R'] [Algebra R R']
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R')) [IsSeparated y']
    (ι : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y')
    (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R' R'']
    [Algebra.Etale R' R'']
    (a : Spec (CommRingCat.of R'') ⟶ Y)
    (ha : a ≫ y = (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map
        (CommRingCat.ofHom (algebraMap R R'))))
    (τ : pullback y ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map
        (CommRingCat.ofHom (algebraMap R R')))) ⟶
      pullback y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))))
    (hτ₁ : τ ≫ pullback.snd y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) =
      pullback.snd y ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map
          (CommRingCat.ofHom (algebraMap R R')))))
    (hτ₂ : ∀ {T : Scheme.{u}}
        (x : T ⟶ pullback y ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map
            (CommRingCat.ofHom (algebraMap R R')))))
        (w : T ⟶ (U : Scheme.{u})) (v : T ⟶ pullback y (Spec.map (CommRingCat.ofHom
            (algebraMap R R')))),
      w ≫ U.ι ≫ pullback.fst y y = x ≫ pullback.snd y ((Spec.map (CommRingCat.ofHom
          (algebraMap R' R''))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) ≫ a →
      w ≫ U.ι ≫ pullback.snd y y = x ≫ pullback.fst y ((Spec.map (CommRingCat.ofHom
          (algebraMap R' R''))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) →
      v ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = w ≫ m.1 →
      v ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = x ≫ pullback.snd y
          ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map (CommRingCat.ofHom
          (algebraMap R R')))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) →
      x ≫ τ ≫ pullback.fst y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = v ≫ ι.1) :
    ∃ (V : (pullback (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
        (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))))).Opens)
      (G : SchemeHomOver (V.ι ≫ pullback.fst (pullback.snd y (Spec.map (CommRingCat.ofHom
          (algebraMap R R'))))
        (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) ≫
          pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y'),
      (∀ {T : Scheme.{u}} (s : T ⟶ (V : Scheme.{u})) (w : T ⟶ (U : Scheme.{u}))
          (v : T ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        s ≫ V.ι ≫ pullback.fst (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
            (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) ≫
          pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = w ≫ U.ι ≫
              pullback.fst y y →
        s ≫ V.ι ≫ pullback.snd (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
            (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) ≫
          pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = w ≫ U.ι ≫
              pullback.snd y y →
        v ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = w ≫ m.1 →
        v ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) =
          s ≫ V.ι ≫ pullback.fst (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
            (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) ≫
            pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) →
        s ≫ G.1 = v ≫ ι.1) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'')) (w₁ w₂ : T ⟶ (U : Scheme.{u}))
          (s : T ⟶ pullback (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
            (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))))),
        w₁ ≫ U.ι ≫ pullback.fst y y = t ≫ a →
        w₂ ≫ U.ι ≫ pullback.fst y y = w₁ ≫ U.ι ≫ pullback.snd y y →
        s ≫ pullback.fst (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
            (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) ≫
          pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = w₁ ≫ m.1 →
        s ≫ pullback.snd (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
            (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) ≫
          pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = w₂ ≫ U.ι ≫
              pullback.snd y y →
        s ≫ pullback.fst (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
            (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) ≫
          pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) =
          t ≫ (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) →
        Set.range s.base ⊆ (V : Set ↑(pullback (pullback.snd y (Spec.map (CommRingCat.ofHom
            (algebraMap R R'))))
          (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))))))) := by
  let C : Ctx.{u} :=
    { R := R, Y := Y, y := y, U := U, m := m, hU₁ := hU₁, hΦ := hΦ, hassoc := hassoc, R' :=
        R', Y' := Y', y' := y',
      ι := ι, R'' := R'', a := a, ha := ha, τ := τ, hτ₁ := hτ₁, hτ₂ := hτ₂ }
  refine ⟨C.V, ⟨C.G, C.G_y'⟩, ?_, ?_⟩
  · intro T s w v h₁ h₂ h₃ h₄
    exact C.G_agree s w v h₁ h₂ h₃ h₄
  · intro T t w₁ w₂ s hw₁ hw₂ hs₁ hs₂ hs₃
    exact C.range_subset_V t w₁ w₂ s hw₁ hw₂ hs₁ hs₂ hs₃

end
end NeronModelInfra
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace TranslationEnlargement

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace Enlargement

open AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure
  (dense_of_forall_dense_fibre)
open AbelianVarieties.NOSProofs.QuasiFiniteTranslationGluing.TranslationGluing
  (exists_lift_of_isClosedImmersion)
open AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts
  (jA jA_fst jA_snd jA_fst_assoc isPullback_jA)
open AbelianVarieties.NOSProofs.EtaleTranslationPieces.TranslationPiece (bS)

section General

theorem specMap_apply_ne_closedPoint {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsDomain B]
    [IsLocalRing B] [Ring.DimensionLEOne B] (hA : IsLocalRing.maximalIdeal A ≠ ⊥) (f : A →+* B)
    (hf : Function.Injective f) (p : ↥(Spec (CommRingCat.of B)))
        (hp : p ≠ IsLocalRing.closedPoint B) :
    (Spec.map (CommRingCat.ofHom f)).base p ≠ IsLocalRing.closedPoint A := by
  let p₀ : PrimeSpectrum B := p
  have hbot : p₀.asIdeal = ⊥ := by
    by_contra h
    exact hp (PrimeSpectrum.ext
      (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal p₀.isPrime h)))
  intro h
  have h' : Ideal.comap f p₀.asIdeal = IsLocalRing.maximalIdeal A := by
    exact congrArg PrimeSpectrum.asIdeal h
  rw [hbot, Ideal.comap_bot_of_injective f hf] at h'
  exact hA h'.symm

theorem maximal_fst_of_maximal {X S Z : Scheme.{u}} (f : X ⟶ S) (g : Z ⟶ S) (p : ↑(pullback f g))
    (hp : ∀ p' : ↑(pullback f g), p' ⤳ p → (pullback.snd f g).base p' =
        (pullback.snd f g).base p → p' = p) :
    ∀ x' : X, x' ⤳ (pullback.fst f g).base p → f.base x' = f.base ((pullback.fst f g).base p) →
      x' = (pullback.fst f g).base p := by
  obtain ⟨z, hz⟩ : ∃ z, (pullback.snd f g).base p = z := ⟨_, rfl⟩
  obtain ⟨φ, sq, hφ⟩ : ∃ φ : (pullback.snd f g).fiber z ⟶ f.fiber (g.base z),
      IsPullback φ ((pullback.snd f g).fiberToSpecResidueField z) (f.fiberToSpecResidueField
          (g.base z))
        (Spec.map (g.residueFieldMap z)) ∧
      φ ≫ f.fiberι (g.base z) = (pullback.snd f g).fiberι z ≫ pullback.fst f g :=
    ⟨_, isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f g) z,
      pullback.lift_fst _ _ _⟩
  let e₂ := (pullback.snd f g).fiberι z
  let e₁ := f.fiberι (g.base z)
  obtain ⟨ζ, hζ⟩ : p ∈ Set.range e₂.base := by
    rw [Scheme.Hom.range_fiberι]; exact hz
  have : Flat (Spec.map (g.residueFieldMap z)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let : Algebra (S.residueField (g z)) (Z.residueField z) :=
      (g.residueFieldMap z).hom.toAlgebra
    exact Module.Flat.of_free
  have : Flat φ := by rw [← sq.isoPullback_hom_fst]; infer_instance
  have hφp : e₁.base (φ.base ζ) = (pullback.fst f g).base p := by
    rw [← Scheme.Hom.comp_apply]
    change (φ ≫ f.fiberι (g.base z)).base ζ = _
    rw [hφ, Scheme.Hom.comp_apply]
    exact congrArg _ hζ
  intro x' hx' hfx'
  obtain ⟨ξ', rfl⟩ : x' ∈ Set.range e₁.base := by
    rw [Scheme.Hom.range_fiberι]
    change f.base x' = g.base z
    rw [hfx', ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hz]
  have h1 : ξ' ⤳ φ.base ζ := by
    apply (e₁.isEmbedding.isInducing.specializes_iff).mp
    rw [hφp]
    exact hx'
  obtain ⟨ζ', hζ', hζ'ξ⟩ := Flat.generalizingMap φ h1
  have hζ'ζ : ζ' = ζ := by
    apply e₂.isEmbedding.injective
    rw [hζ]
    refine hp _ ?_ ?_
    · have := hζ'.map e₂.continuous
      rwa [hζ] at this
    · have : e₂.base ζ' ∈ (pullback.snd f g).base ⁻¹' {z} := by
        rw [← Scheme.Hom.range_fiberι]; exact ⟨ζ', rfl⟩
      rw [hz]; exact this
  rw [hζ'ζ] at hζ'ξ
  rw [← hζ'ξ, hφp]

end General

section StrictLaw

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)

structure Strict : Prop where

  hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y)))

  hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y)))

  hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm))

  hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base))

  hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base))

  hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition])))

  hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base))

  hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base))

  hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of A))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 →
          p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y →
          q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1

theorem dense_preimage_jA (a : Spec (CommRingCat.of A) ⟶ Y) (ha : a ≫ y = 𝟙 _)
    (S : Set ↑(pullback y y))
    (hS : ∀ x : Y, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
      ↑(pullback y y)) ⁻¹' S)) :
    Dense ((jA y a ha).base ⁻¹' S) := by
  refine dense_of_forall_dense_fibre y.base _ fun x => ?_
  exact AbelianVarieties.NOSProofs.DensityBaseChange.FibreDensity.dense_fibre_of_isPullback
    (pullback.fst y y) y (jA y a ha) a (isPullback_jA y a ha) x S (hS (a x))

end StrictLaw

structure Ctx : Type (u + 1) where

  R : Type u

  [cR : CommRing R]

  [domR : IsDomain R]

  [dvrR : IsDiscreteValuationRing R]

  Y : Scheme.{u}

  y : Y ⟶ Spec (CommRingCat.of R)

  [sm : Smooth y]

  [sep : IsSeparated y]

  [loft : LocallyOfFiniteType y]

  [qc : QuasiCompact y]

  U : (pullback y y).Opens

  m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y

  hS : Strict y U m

  hUK : ∀ q : ↑(pullback y y), (pullback.fst y y ≫ y).base q ≠ IsLocalRing.closedPoint R → q ∈ U

  R' : Type u

  [cR' : CommRing R']

  [domR' : IsDomain R']

  [dvrR' : IsDiscreteValuationRing R']

  [alg' : Algebra R R']

  [ff' : Module.FaithfullyFlat R R']

  Y' : Scheme.{u}

  y' : Y' ⟶ Spec (CommRingCat.of R')

  [sm' : Smooth y']

  [sep' : IsSeparated y']

  [loft' : LocallyOfFiniteType y']

  [qc' : QuasiCompact y']

  ι : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y'

  [oi : IsOpenImmersion ι.1]

  hgen : ∀ p : Y', y'.base p ≠ IsLocalRing.closedPoint R' → p ∈ Set.range ι.1.base

  hmax : ∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.1.base

  U' : (pullback y' y').Opens

  m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y'

  hS' : Strict y' U' m'

  hext : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
        (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫
            pullback.fst y y ≫ y))
        (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y),
      a.1 = w.1 ≫ U.ι ≫ pullback.fst y y → b.1 = w.1 ≫ U.ι ≫ pullback.snd y y → c.1 = w.1 ≫ m.1 →
      ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.1 ≫ U'.ι ≫ pullback.fst y' y' =
          (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
              (algebraMap R R'))) a).1 ≫ ι.1 ∧
        w'.1 ≫ U'.ι ≫ pullback.snd y' y' =
          (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
              (algebraMap R R'))) b).1 ≫ ι.1 ∧
        w'.1 ≫ m'.1 =
          (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
              (algebraMap R R'))) c).1 ≫ ι.1

  R'' : Type u

  [cR'' : CommRing R'']

  [domR'' : IsDomain R'']

  [dvrR'' : IsDiscreteValuationRing R'']

  [alg'' : Algebra R' R'']

  [ff'' : Module.FaithfullyFlat R' R'']

  [algR'' : Algebra R R'']

  [tower : IsScalarTower R R' R'']

  a : Spec (CommRingCat.of R'') ⟶ Y

  ha : a ≫ y = Spec.map (CommRingCat.ofHom (algebraMap R R''))

local instance s2lib_Ctx_cR  (D : Ctx) :
    CommRing D.R := D.cR

local instance s2lib_Ctx_domR  (D : Ctx) :
    IsDomain D.R := D.domR

local instance s2lib_Ctx_dvrR  (D : Ctx) :
    IsDiscreteValuationRing D.R := D.dvrR

local instance s2lib_Ctx_sm  (D : Ctx) :
    Smooth D.y := D.sm

local instance s2lib_Ctx_sep  (D : Ctx) :
    IsSeparated D.y := D.sep

local instance s2lib_Ctx_loft  (D : Ctx) :
    LocallyOfFiniteType D.y := D.loft

local instance s2lib_Ctx_qc  (D : Ctx) :
    QuasiCompact D.y := D.qc

local instance s2lib_Ctx_cR'  (D : Ctx) :
    CommRing D.R' := D.cR'

local instance s2lib_Ctx_domR'  (D : Ctx) :
    IsDomain D.R' := D.domR'

local instance s2lib_Ctx_dvrR'  (D : Ctx) :
    IsDiscreteValuationRing D.R' := D.dvrR'

local instance s2lib_Ctx_alg'  (D : Ctx) :
    Algebra D.R D.R' := D.alg'

local instance s2lib_Ctx_ff'  (D : Ctx) :
    Module.FaithfullyFlat D.R D.R' := D.ff'

local instance s2lib_Ctx_sm'  (D : Ctx) :
    Smooth D.y' := D.sm'

local instance s2lib_Ctx_sep'  (D : Ctx) :
    IsSeparated D.y' := D.sep'

local instance s2lib_Ctx_loft'  (D : Ctx) :
    LocallyOfFiniteType D.y' := D.loft'

local instance s2lib_Ctx_qc'  (D : Ctx) :
    QuasiCompact D.y' := D.qc'

local instance s2lib_Ctx_oi  (D : Ctx) :
    IsOpenImmersion D.ι.1 := D.oi

local instance s2lib_Ctx_cR''  (D : Ctx) :
    CommRing D.R'' := D.cR''

local instance s2lib_Ctx_domR''  (D : Ctx) :
    IsDomain D.R'' := D.domR''

local instance s2lib_Ctx_dvrR''  (D : Ctx) :
    IsDiscreteValuationRing D.R'' := D.dvrR''

local instance s2lib_Ctx_alg''  (D : Ctx) :
    Algebra D.R' D.R'' := D.alg''

local instance s2lib_Ctx_ff''  (D : Ctx) :
    Module.FaithfullyFlat D.R' D.R'' := D.ff''

local instance s2lib_Ctx_algR''  (D : Ctx) :
    Algebra D.R D.R'' := D.algR''

local instance s2lib_Ctx_tower  (D : Ctx) :
    IsScalarTower D.R D.R' D.R'' := D.tower

namespace Ctx

variable (C : Ctx.{u})

abbrev s' : Spec (CommRingCat.of C.R') ⟶ Spec (CommRingCat.of C.R) := bS C.R C.R'

abbrev s'' : Spec (CommRingCat.of C.R'') ⟶ Spec (CommRingCat.of C.R) := bS C.R C.R''

abbrev t : Spec (CommRingCat.of C.R'') ⟶ Spec (CommRingCat.of C.R') := bS C.R' C.R''

theorem t_s' : C.t ≫ C.s' = C.s'' := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

theorem t_ne (s : ↥(Spec (CommRingCat.of C.R''))) (hs : s ≠ IsLocalRing.closedPoint C.R'') :
    C.t.base s ≠ IsLocalRing.closedPoint C.R' :=
  specMap_apply_ne_closedPoint (IsDiscreteValuationRing.not_a_field C.R') _
    (FaithfulSMul.algebraMap_injective C.R' C.R'') s hs

theorem s'_ne (s : ↥(Spec (CommRingCat.of C.R'))) (hs : s ≠ IsLocalRing.closedPoint C.R') :
    C.s'.base s ≠ IsLocalRing.closedPoint C.R :=
  specMap_apply_ne_closedPoint (IsDiscreteValuationRing.not_a_field C.R) _
    (FaithfulSMul.algebraMap_injective C.R C.R') s hs

abbrev Y1 : Scheme.{u} := pullback C.y C.s'

abbrev Y2 : Scheme.{u} := pullback C.y C.s''

abbrev Yp : Scheme.{u} := pullback C.y' C.t

abbrev yp : C.Yp ⟶ Spec (CommRingCat.of C.R'') := pullback.snd C.y' C.t

abbrev π : C.Yp ⟶ C.Y' := pullback.fst C.y' C.t

def k₁ : C.Y2 ⟶ C.Y1 :=
  pullback.lift (pullback.fst C.y C.s'') (pullback.snd C.y C.s'' ≫ C.t)
    (by rw [Category.assoc, C.t_s']; exact pullback.condition)

@[simp]
theorem k₁_fst : C.k₁ ≫ pullback.fst C.y C.s' = pullback.fst C.y C.s'' := pullback.lift_fst _ _ _

@[simp]
theorem k₁_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    C.k₁ ≫ pullback.fst C.y C.s' ≫ hra = pullback.fst C.y C.s'' ≫ hra := by
  have w : C.k₁ ≫ pullback.fst C.y C.s' = pullback.fst C.y C.s'' := by apply k₁_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem k₁_snd : C.k₁ ≫ pullback.snd C.y C.s' = pullback.snd C.y C.s'' ≫ C.t :=
    pullback.lift_snd _ _ _

@[simp]
theorem k₁_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    C.k₁ ≫ pullback.snd C.y C.s' ≫ hra = pullback.snd C.y C.s'' ≫ C.t ≫ hra := by
  have w : C.k₁ ≫ pullback.snd C.y C.s' = pullback.snd C.y C.s'' ≫ C.t := by apply k₁_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem isPullback_k₁ : IsPullback C.k₁ (pullback.snd C.y C.s'') (pullback.snd C.y C.s') C.t := by
  refine IsPullback.of_right ?_ C.k₁_snd (IsPullback.of_hasPullback C.y C.s')
  rw [k₁_fst, t_s']
  exact IsPullback.of_hasPullback _ _

def k : C.Y2 ⟶ C.Yp :=
  pullback.lift (C.k₁ ≫ C.ι.1) (pullback.snd C.y C.s'') (by rw [Category.assoc, C.ι.2, k₁_snd])

@[simp]
theorem k_π : C.k ≫ C.π = C.k₁ ≫ C.ι.1 := pullback.lift_fst _ _ _

@[simp]
theorem k_π_assoc {Zra : _} (hra : _ ⟶ Zra) :
    C.k ≫ C.π ≫ hra = C.k₁ ≫ C.ι.1 ≫ hra := by
  have w : C.k ≫ C.π = C.k₁ ≫ C.ι.1 := by apply k_π <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem k_yp : C.k ≫ C.yp = pullback.snd C.y C.s'' := pullback.lift_snd _ _ _

@[simp]
theorem k_yp_assoc {Zra : _} (hra : _ ⟶ Zra) :
    C.k ≫ C.yp ≫ hra = pullback.snd C.y C.s'' ≫ hra := by
  have w : C.k ≫ C.yp = pullback.snd C.y C.s'' := by apply k_yp <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem isPullback_k : IsPullback C.k C.k₁ C.π C.ι.1 := by
  refine IsPullback.of_right ?_ C.k_π (IsPullback.of_hasPullback C.y' C.t).flip
  rw [k_yp, C.ι.2]
  exact C.isPullback_k₁.flip

scoped instance isOpenImmersion_k : IsOpenImmersion C.k :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) C.isPullback_k.flip C.oi

theorem mem_range_k (z : ↥C.Yp)
    (hz : C.π.base z ∈ Set.range C.ι.1.base) : z ∈ Set.range C.k.base := by
  obtain ⟨w, hw⟩ : z ∈ Set.range (pullback.fst C.π C.ι.1).base := by
    rw [Scheme.Pullback.range_fst]; exact hz
  refine ⟨C.isPullback_k.isoPullback.inv.base w, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
  exact hw

def aa : Spec (CommRingCat.of C.R'') ⟶ C.Y2 :=
  pullback.lift C.a (𝟙 _) (by rw [C.ha, Category.id_comp])

@[simp]
theorem aa_fst : C.aa ≫ pullback.fst C.y C.s'' = C.a := pullback.lift_fst _ _ _

@[simp]
theorem aa_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    C.aa ≫ pullback.fst C.y C.s'' ≫ hra = C.a ≫ hra := by
  have w : C.aa ≫ pullback.fst C.y C.s'' = C.a := by apply aa_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem aa_snd : C.aa ≫ pullback.snd C.y C.s'' = 𝟙 _ := pullback.lift_snd _ _ _

@[simp]
theorem aa_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    C.aa ≫ pullback.snd C.y C.s'' ≫ hra = hra := by
  have w : C.aa ≫ pullback.snd C.y C.s'' = 𝟙 _ := by apply aa_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

def ap : Spec (CommRingCat.of C.R'') ⟶ C.Yp := C.aa ≫ C.k

theorem ap_yp : C.ap ≫ C.yp = 𝟙 _ := by
  rw [ap, Category.assoc, k_yp, aa_snd]

abbrev y1 : C.Y1 ⟶ Spec (CommRingCat.of C.R') := pullback.snd C.y C.s'

def pi1 : pullback C.y1 C.y1 ⟶ pullback C.y C.y :=
  pullback.map _ _ _ _ (pullback.fst C.y C.s') (pullback.fst C.y C.s') C.s'
    pullback.condition.symm pullback.condition.symm

def ιι : pullback C.y1 C.y1 ⟶ pullback C.y' C.y' :=
  pullback.map _ _ _ _ C.ι.1 C.ι.1 (𝟙 _)
      (by rw [Category.comp_id, C.ι.2]) (by rw [Category.comp_id, C.ι.2])

theorem ιι_fst : C.ιι ≫ pullback.fst C.y' C.y' = pullback.fst C.y1 C.y1 ≫ C.ι.1 :=
    pullback.lift_fst _ _ _

theorem ιι_snd : C.ιι ≫ pullback.snd C.y' C.y' = pullback.snd C.y1 C.y1 ≫ C.ι.1 :=
    pullback.lift_snd _ _ _

theorem mem_U'_of_ne (q : ↥(pullback C.y' C.y'))
    (hq : (pullback.fst C.y' C.y' ≫ C.y').base q ≠ IsLocalRing.closedPoint C.R') : q ∈ C.U' := by
  have h1 : (pullback.fst C.y' C.y').base q ∈ Set.range C.ι.1.base :=
    C.hgen _ (by rw [← Scheme.Hom.comp_apply]; exact hq)
  have h2 : (pullback.snd C.y' C.y').base q ∈ Set.range C.ι.1.base :=
    C.hgen _ (by rw [← Scheme.Hom.comp_apply, ← pullback.condition]; exact hq)
  obtain ⟨q₁, rfl⟩ : q ∈ Set.range C.ιι.base := by
    rw [ιι, Scheme.Pullback.range_map]; exact ⟨h1, h2⟩
  have e2 : C.ιι ≫ pullback.fst C.y' C.y' ≫ C.y' = pullback.fst C.y1 C.y1 ≫ C.y1 := by
    rw [ιι, pullback.lift_fst_assoc, Category.assoc, C.ι.2]
  let U₁ : (pullback C.y1 C.y1).Opens := C.pi1 ⁻¹ᵁ C.U
  have hq₁ : q₁ ∈ U₁ := by
    change C.pi1.base q₁ ∈ C.U
    apply C.hUK
    have e1 : C.pi1 ≫ pullback.fst C.y C.y ≫ C.y = (pullback.fst C.y1 C.y1 ≫ C.y1) ≫ C.s' := by
      rw [pi1, pullback.lift_fst_assoc, Category.assoc, pullback.condition, Category.assoc]
    rw [← Scheme.Hom.comp_apply, e1, Scheme.Hom.comp_apply]
    apply C.s'_ne
    rw [← e2, Scheme.Hom.comp_apply]
    exact hq
  let wU : (U₁ : Scheme.{u}) ⟶ C.U := C.pi1.resLE C.U U₁ le_rfl
  have hwU : wU ≫ C.U.ι = U₁.ι ≫ C.pi1 := Scheme.Hom.resLE_comp_ι _ _
  let t' : (U₁ : Scheme.{u}) ⟶ Spec (CommRingCat.of C.R') := U₁.ι ≫ pullback.fst C.y1 C.y1 ≫ C.y1
  have ht' : t' = U₁.ι ≫ pullback.snd C.y1 C.y1 ≫ C.y1 := by simp only [t', pullback.condition]
  have hA : wU ≫ C.U.ι ≫ pullback.fst C.y C.y = (U₁.ι ≫ pullback.fst C.y1 C.y1) ≫
      pullback.fst C.y C.s' := by
    have hra44 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hwU; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra44); rw [hra44, pi1, pullback.lift_fst, Category.assoc]
  have hB : wU ≫ C.U.ι ≫ pullback.snd C.y C.y = (U₁.ι ≫ pullback.snd C.y1 C.y1) ≫
      pullback.fst C.y C.s' := by
    have hra45 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hwU; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra45); rw [hra45, pi1, pullback.lift_snd, Category.assoc]
  have ha_ : (wU ≫ C.U.ι ≫ pullback.fst C.y C.y) ≫ C.y = t' ≫ C.s' := by
    rw [hA, Category.assoc, pullback.condition]; simp only [t', Category.assoc]
  have hb_ : (wU ≫ C.U.ι ≫ pullback.snd C.y C.y) ≫ C.y = t' ≫ C.s' := by
    rw [hB, Category.assoc, pullback.condition, ht']; simp only [Category.assoc]
  have hc_ : (wU ≫ C.m.1) ≫ C.y = t' ≫ C.s' := by
    rw [Category.assoc, C.m.2]; simpa only [Category.assoc] using ha_
  obtain ⟨w', hw'₁, hw'₂, -⟩ :=
    C.hext t' ⟨wU, by simpa only [Category.assoc] using ha_⟩ ⟨_, ha_⟩ ⟨_, hb_⟩ ⟨_, hc_⟩ rfl rfl rfl
  rw [RelativeGroupLaw.baseChangePointOfBase_coe] at hw'₁ hw'₂
  have e₁ : pullback.lift (wU ≫ C.U.ι ≫ pullback.fst C.y C.y) t' ha_ = U₁.ι ≫
      pullback.fst C.y1 C.y1 := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hA]
    · rw [pullback.lift_snd]; simp only [t', Category.assoc]
  have e₂ : pullback.lift (wU ≫ C.U.ι ≫ pullback.snd C.y C.y) t' hb_ = U₁.ι ≫
      pullback.snd C.y1 C.y1 := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hB]
    · rw [pullback.lift_snd, ht']; simp only [Category.assoc]
  have key : w'.1 ≫ C.U'.ι = U₁.ι ≫ C.ιι := by
    apply pullback.hom_ext
    · rw [Category.assoc, hw'₁, e₁, Category.assoc, Category.assoc, ιι_fst]
    · rw [Category.assoc, hw'₂, e₂, Category.assoc, Category.assoc, ιι_snd]
  let qU : (U₁ : Scheme.{u}) := ⟨q₁, hq₁⟩
  have hmem : (U₁.ι ≫ C.ιι) qU ∈ C.U' := by
    rw [← key, Scheme.Hom.comp_apply]
    exact (w'.1 qU).2
  exact hmem

def cc : pullback C.yp C.yp ⟶ pullback C.y' C.y' :=
  pullback.map _ _ _ _ C.π C.π C.t pullback.condition.symm pullback.condition.symm

theorem cc_fst : C.cc ≫ pullback.fst C.y' C.y' = pullback.fst C.yp C.yp ≫ C.π :=
    pullback.lift_fst _ _ _

theorem cc_snd : C.cc ≫ pullback.snd C.y' C.y' = pullback.snd C.yp C.yp ≫ C.π :=
    pullback.lift_snd _ _ _

abbrev Up : (pullback C.yp C.yp).Opens := C.cc ⁻¹ᵁ C.U'

theorem mem_Up_of_ne (q : ↥(pullback C.yp C.yp))
    (hq : (pullback.fst C.yp C.yp ≫ C.yp).base q ≠ IsLocalRing.closedPoint C.R'') : q ∈ C.Up := by
  change C.cc.base q ∈ C.U'
  apply C.mem_U'_of_ne
  have e : C.cc ≫ pullback.fst C.y' C.y' ≫ C.y' = (pullback.fst C.yp C.yp ≫ C.yp) ≫ C.t := by
    rw [cc, pullback.lift_fst_assoc, Category.assoc, pullback.condition, Category.assoc]
  rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]
  exact C.t_ne _ hq

abbrev jAp : C.Yp ⟶ pullback C.yp C.yp := jA C.yp C.ap C.ap_yp

abbrev W₀ : C.Yp.Opens := C.jAp ⁻¹ᵁ C.Up

theorem mem_W₀_of_ne (z : ↥C.Yp) (hz : C.yp.base z ≠ IsLocalRing.closedPoint C.R'') : z ∈ C.W₀ := by
  change C.jAp.base z ∈ C.Up
  apply C.mem_Up_of_ne
  have e : C.jAp ≫ pullback.fst C.yp C.yp ≫ C.yp = C.yp := by
    rw [jA_fst_assoc, ap_yp, Category.comp_id]
  rw [← Scheme.Hom.comp_apply, e]
  exact hz

abbrev jW : (C.W₀ : Scheme.{u}) ⟶ C.Up := C.jAp.resLE C.Up C.W₀ le_rfl

theorem jW_ι : C.jW ≫ C.Up.ι = C.W₀.ι ≫ C.jAp := Scheme.Hom.resLE_comp_ι _ _

theorem jW_fst : C.jW ≫ C.Up.ι ≫ pullback.fst C.yp C.yp = (C.W₀.ι ≫ C.yp) ≫ C.ap := by
  have hra46 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ C.jW_ι; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra46); rw [hra46, jA_fst, Category.assoc]

theorem jW_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    C.jW ≫ C.Up.ι ≫ pullback.fst C.yp C.yp ≫ hra = (C.W₀.ι ≫ C.yp) ≫ C.ap ≫ hra := by
  have w : C.jW ≫ C.Up.ι ≫ pullback.fst C.yp C.yp = (C.W₀.ι ≫ C.yp) ≫ C.ap := by apply jW_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem jW_snd : C.jW ≫ C.Up.ι ≫ pullback.snd C.yp C.yp = C.W₀.ι := by
  have hra47 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ C.jW_ι; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra47); rw [hra47, jA_snd, Category.comp_id]

theorem jW_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    C.jW ≫ C.Up.ι ≫ pullback.snd C.yp C.yp ≫ hra = C.W₀.ι ≫ hra := by
  have w : C.jW ≫ C.Up.ι ≫ pullback.snd C.yp C.yp = C.W₀.ι := by apply jW_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

end Ctx

structure Glued (C : Ctx.{u}) : Type (u + 1) where

  mp : SchemeHomOver (C.Up.ι ≫ pullback.fst C.yp C.yp ≫ C.yp) C.yp

  hmp : mp.1 ≫ C.π = C.cc.resLE C.U' C.Up le_rfl ≫ C.m'.1

  hSp : Strict C.yp C.Up mp

  Y'' : Scheme.{u}

  y'' : Y'' ⟶ Spec (CommRingCat.of C.R'')

  [sm : Smooth y'']

  [sep : IsSeparated y'']

  [loft : LocallyOfFiniteType y'']

  [qc : QuasiCompact y'']

  jj : SchemeHomOver C.yp y''

  τ : SchemeHomOver C.yp y''

  [oij : IsOpenImmersion jj.1]

  [oiτ : IsOpenImmersion τ.1]

  cover : ∀ p : ↥Y'', p ∈ Set.range jj.1.base ∨ p ∈ Set.range τ.1.base

  hjjd : ∀ p : ↥Y'', (∀ p' : ↥Y'', p' ⤳ p → y''.base p' = y''.base p → p' = p) →
      p ∈ Set.range jj.1.base

  tr : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of C.R'')) (x : SchemeHomOver t C.yp)
      (w : SchemeHomOver t (C.Up.ι ≫ pullback.fst C.yp C.yp ≫ C.yp)),
    w.1 ≫ C.Up.ι ≫ pullback.fst C.yp C.yp = t ≫ C.ap → w.1 ≫ C.Up.ι ≫ pullback.snd C.yp C.yp = x.1 →
    x.1 ≫ τ.1 = w.1 ≫ mp.1 ≫ jj.1

  U'' : (pullback y'' y'').Opens

  m'' : SchemeHomOver (U''.ι ≫ pullback.fst y'' y'' ≫ y'') y''

  hS'' : Strict y'' U'' m''

  hext'' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of C.R''))
      (w : SchemeHomOver t (C.Up.ι ≫ pullback.fst C.yp C.yp ≫ C.yp)),
    ∃ w' : SchemeHomOver t (U''.ι ≫ pullback.fst y'' y'' ≫ y''),
      w'.1 ≫ U''.ι ≫ pullback.fst y'' y'' = w.1 ≫ C.Up.ι ≫ pullback.fst C.yp C.yp ≫ jj.1 ∧
      w'.1 ≫ U''.ι ≫ pullback.snd y'' y'' = w.1 ≫ C.Up.ι ≫ pullback.snd C.yp C.yp ≫ jj.1 ∧
      w'.1 ≫ m''.1 = w.1 ≫ mp.1 ≫ jj.1

local instance s2li_Glued_sm {C : Ctx.{u}} (D : Glued C) :
    Smooth D.y'' := D.sm

local instance s2li_Glued_sep {C : Ctx.{u}} (D : Glued C) :
    IsSeparated D.y'' := D.sep

local instance s2li_Glued_loft {C : Ctx.{u}} (D : Glued C) :
    LocallyOfFiniteType D.y'' := D.loft

local instance s2li_Glued_qc {C : Ctx.{u}} (D : Glued C) :
    QuasiCompact D.y'' := D.qc

local instance s2li_Glued_oij {C : Ctx.{u}} (D : Glued C) :
    IsOpenImmersion D.jj.1 := D.oij

local instance s2li_Glued_oiτ {C : Ctx.{u}} (D : Glued C) :
    IsOpenImmersion D.τ.1 := D.oiτ

namespace Ctx

variable (C : Ctx.{u})

theorem nonempty_glued : Nonempty (Glued C) := by
  obtain ⟨mp, hmp, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_lift_forall_dense_preimage_fibre_of_isPullback_of_forall_dense_preimage_fibre
      C.t C.y' C.U' C.m' C.hS'.hU₁ C.hS'.hU₂ C.hS'.hΦ C.hS'.hΦ₁ C.hS'.hΦ₂
      C.hS'.hΨ C.hS'.hΨ₁ C.hS'.hΨ₂
      C.hS'.hassoc C.yp C.π (IsPullback.of_hasPullback C.y' C.t) C.cc C.cc_fst C.cc_snd
  obtain ⟨G, γ, hγ, -, hΓ, hq12, hq13, hq23, -⟩ :=
    exists_isClosedImmersion_range_eq_closure_isOpenImmersion_of_forall_dense_preimage_fibre
      C.yp C.Up mp h1 h2 h3 h4 h5 h6 h7 h8 h9
  have : IsClosedImmersion γ := hγ
  have := hq12
  have := hq13
  have := hq23
  have hsub : Set.range (pullback.lift (f := pullback.fst C.yp C.yp ≫ C.yp) (g :=
      C.yp) C.Up.ι mp.1 mp.2.symm).base ⊆
      Set.range γ.base := hΓ ▸ subset_closure
  obtain ⟨Y'', y'', jj, τ, hsm, hsep, hloft, hqc, hjj, hτ, hcov, hjjd, -, hpb, htr⟩ :=
    exists_isSeparated_isOpenImmersion_isPullback_glue_translate_of_isClosedImmersion_of_section
      C.yp C.Up mp h1 h4 γ hsub C.ap C.ap_yp
  have := hsm
  have := hsep
  have := hloft
  have := hqc
  have := hjj
  have := hτ
  obtain ⟨U'', m'', g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, gext⟩ :=
    exists_opens_forall_dense_preimage_fibre_of_isPullback_glue_translate_of_section
      C.yp C.Up mp h1 h2 h3 h4 h5 h6 h7 h8 h9 γ hΓ C.ap C.ap_yp y'' jj τ hcov hpb
  exact ⟨⟨mp, hmp, ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun t u v p q => h9 t u v p q⟩, Y'', y'',
      jj, τ, hcov, hjjd,
    fun t x w => htr t x w, U'', m'', ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈,
        fun t u v p q => g₉ t u v p q⟩,
    fun t w => gext t w⟩⟩

end Ctx

namespace Ctx

variable (C : Ctx.{u})

theorem dense_W₀ (G : Glued C) : Dense (C.W₀ : Set ↥C.Yp) :=
  dense_preimage_jA C.yp C.ap C.ap_yp _ G.hSp.hU₁

theorem tr_W₀ (G : Glued C) : C.W₀.ι ≫ G.τ.1 = C.jW ≫ G.mp.1 ≫ G.jj.1 :=
  G.tr (C.W₀.ι ≫ C.yp) ⟨C.W₀.ι, rfl⟩
    ⟨C.jW, by have hra48 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ C.jW_ι; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra48); rw [hra48, jA_fst_assoc, ap_yp, Category.comp_id]⟩
    C.jW_fst C.jW_snd

theorem gen₂ (G : Glued C) (p : ↥G.Y'') (hp : G.y''.base p ≠ IsLocalRing.closedPoint C.R'') :
    p ∈ Set.range (C.k ≫ G.jj.1).base := by
  obtain ⟨z, rfl⟩ : p ∈ Set.range G.jj.1.base := by
    rcases G.cover p with h | ⟨x, rfl⟩
    · exact h
    · have hx : x ∈ C.W₀ := C.mem_W₀_of_ne x (by
        have e : (G.τ.1 ≫ G.y'').base x = C.yp.base x := by rw [G.τ.2]
        rw [Scheme.Hom.comp_apply] at e
        rw [← e]; exact hp)
      let xW : (C.W₀ : Scheme.{u}) := ⟨x, hx⟩
      have h := congrArg (fun f : (C.W₀ : Scheme.{u}) ⟶ G.Y'' => f xW) (C.tr_W₀ G)
      exact ⟨(C.jW ≫ G.mp.1) xW, h.symm⟩
  have hz : C.yp.base z ≠ IsLocalRing.closedPoint C.R'' := by
    have e : (G.jj.1 ≫ G.y'').base z = C.yp.base z := by rw [G.jj.2]
    rw [Scheme.Hom.comp_apply] at e
    rw [← e]; exact hp
  have hπz : C.y'.base (C.π.base z) ≠ IsLocalRing.closedPoint C.R' := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact C.t_ne _ hz
  obtain ⟨w, rfl⟩ := C.mem_range_k z (C.hgen _ hπz)
  exact ⟨w, by rw [Scheme.Hom.comp_apply]⟩

theorem max₂ (G : Glued C) (p : ↥G.Y'') (hp : ∀ p' : ↥G.Y'', p' ⤳ p →
    G.y''.base p' = G.y''.base p → p' = p) :
    p ∈ Set.range (C.k ≫ G.jj.1).base := by
  obtain ⟨z, rfl⟩ := G.hjjd p hp
  have hz : ∀ z' : ↥C.Yp, z' ⤳ z → C.yp.base z' = C.yp.base z → z' = z := by
    intro z' h1 h2
    apply G.jj.1.isOpenEmbedding.injective
    apply hp _ (h1.map G.jj.1.continuous)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, G.jj.2]
    exact h2
  obtain ⟨w, rfl⟩ := C.mem_range_k z (C.hmax _ (maximal_fst_of_maximal C.y' C.t z hz))
  exact ⟨w, by rw [Scheme.Hom.comp_apply]⟩

theorem hext₂ (G : Glued C) {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of C.R''))
    (w : SchemeHomOver (t' ≫ C.s'') (C.U.ι ≫ pullback.fst C.y C.y ≫ C.y))
    (a b c : SchemeHomOver (t' ≫ C.s'') C.y)
    (ha : a.1 = w.1 ≫ C.U.ι ≫ pullback.fst C.y C.y) (hb : b.1 = w.1 ≫ C.U.ι ≫ pullback.snd C.y C.y)
    (hc : c.1 = w.1 ≫ C.m.1) :
    ∃ w' : SchemeHomOver t' (G.U''.ι ≫ pullback.fst G.y'' G.y'' ≫ G.y''),
      w'.1 ≫ G.U''.ι ≫ pullback.fst G.y'' G.y'' = pullback.lift a.1 t' a.2 ≫ C.k ≫ G.jj.1 ∧
      w'.1 ≫ G.U''.ι ≫ pullback.snd G.y'' G.y'' = pullback.lift b.1 t' b.2 ≫ C.k ≫ G.jj.1 ∧
      w'.1 ≫ G.m''.1 = pullback.lift c.1 t' c.2 ≫ C.k ≫ G.jj.1 := by
  have hT : (t' ≫ C.t) ≫ C.s' = t' ≫ C.s'' := by rw [Category.assoc, C.t_s']
  obtain ⟨w', hw'₁, hw'₂, hw'₃⟩ := C.hext (t' ≫ C.t) ⟨w.1,
      by rw [hT]; exact w.2⟩ ⟨a.1, by rw [hT]; exact a.2⟩
    ⟨b.1, by rw [hT]; exact b.2⟩ ⟨c.1, by rw [hT]; exact c.2⟩ ha hb hc
  simp only [RelativeGroupLaw.baseChangePointOfBase_coe] at hw'₁ hw'₂ hw'₃
  have hlift : ∀ (x : SchemeHomOver (t' ≫ C.s'') C.y) (h : x.1 ≫ C.y = (t' ≫ C.t) ≫ C.s'),
      pullback.lift x.1 t' x.2 ≫ C.k ≫ C.π = pullback.lift x.1 (t' ≫ C.t) h ≫ C.ι.1 := by
    intro x h
    rw [k_π, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, k₁_fst, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, k₁_snd, pullback.lift_snd_assoc, pullback.lift_snd]
  let wp : T ⟶ pullback C.yp C.yp :=
    pullback.lift (pullback.lift a.1 t' a.2 ≫ C.k) (pullback.lift b.1 t' b.2 ≫ C.k)
      (by simp only [Category.assoc, k_yp, pullback.lift_snd])
  have hwp : wp ≫ C.cc = w'.1 ≫ C.U'.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, cc_fst, pullback.lift_fst_assoc, Category.assoc, Category.assoc, hw'₁]
      exact hlift a _
    · rw [Category.assoc, cc_snd, pullback.lift_snd_assoc, Category.assoc, Category.assoc, hw'₂]
      exact hlift b _
  have hrange : Set.range wp.base ⊆ Set.range C.Up.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨θ, rfl⟩
    change (wp ≫ C.cc).base θ ∈ C.U'
    rw [hwp, Scheme.Hom.comp_apply]
    exact (w'.1.base θ).2
  let wU : T ⟶ C.Up := IsOpenImmersion.lift C.Up.ι wp hrange
  have hwU : wU ≫ C.Up.ι = wp := IsOpenImmersion.lift_fac _ _ _
  have hres : wU ≫ C.cc.resLE C.U' C.Up le_rfl = w'.1 := by
    have hra49 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hwU; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra49); rw [← cancel_mono C.U'.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, hra49, hwp]
  have hm : wU ≫ G.mp.1 = pullback.lift c.1 t' c.2 ≫ C.k := by
    apply pullback.hom_ext
    · have hra50 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hres; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra50); rw [Category.assoc, G.hmp, hra50, hw'₃]
      exact ((Category.assoc _ _ _).trans (hlift c _)).symm
    · have hra51 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hwU; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra51); rw [Category.assoc, G.mp.2, hra51, pullback.lift_fst_assoc, Category.assoc, k_yp,
        pullback.lift_snd, Category.assoc, k_yp, pullback.lift_snd]
  obtain ⟨w'', h₁, h₂, h₃⟩ := G.hext'' t' ⟨wU, by
    have hra52 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hwU; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra52); rw [hra52, pullback.lift_fst_assoc, Category.assoc, k_yp, pullback.lift_snd]⟩
  refine ⟨w'', ?_, ?_, ?_⟩
  · have hra53 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hwU; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra53); rw [h₁, hra53, pullback.lift_fst_assoc, Category.assoc]
  · have hra54 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hwU; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra54); rw [h₂, hra54, pullback.lift_snd_assoc, Category.assoc]
  · have hra55 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hm; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra55); rw [h₃, hra55]

theorem dom (G : Glued C) {T : Scheme.{u}} (x : T ⟶ C.Y2) (x₁ : T ⟶ C.Y1) (x₂ : T ⟶ C.Yp)
    (h₁ : x₁ ≫ pullback.fst C.y C.s' = x ≫ pullback.fst C.y C.s'')
    (h₂ : x₁ ≫ pullback.snd C.y C.s' = x ≫ pullback.snd C.y C.s'' ≫ C.t)
    (h₃ : x₂ ≫ C.π = x₁ ≫ C.ι.1) (h₄ : x₂ ≫ C.yp = x ≫ pullback.snd C.y C.s'') :
    x₂ ≫ G.jj.1 = x ≫ C.k ≫ G.jj.1 := by
  rw [← Category.assoc]
  congr 1
  have hx₁ : x ≫ C.k₁ = x₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, k₁_fst, h₁]
    · rw [Category.assoc, k₁_snd, h₂]
  apply pullback.hom_ext
  · rw [h₃, Category.assoc, k_π, ← Category.assoc, hx₁]
  · rw [h₄, Category.assoc, k_yp]

theorem progress (G : Glued C) :
    ∃ (D : (pullback G.y'' G.y'').Opens) (hle : G.U'' ≤ D)
      (M : SchemeHomOver (D.ι ≫ pullback.fst G.y'' G.y'' ≫ G.y'') G.y''),
      (pullback G.y'' G.y'').homOfLE hle ≫ M.1 = G.m''.1 ∧
      ∀ (a₂ : Spec (CommRingCat.of C.R'') ⟶ C.Y2),
        a₂ ≫ pullback.fst C.y C.s'' = C.a → a₂ ≫ pullback.snd C.y C.s'' = 𝟙 _ →
        ∀ {T : Scheme.{u}} (b : T ⟶ C.Y2) (q : T ⟶ pullback G.y'' G.y''),
          q ≫ pullback.fst G.y'' G.y'' = b ≫ pullback.snd C.y C.s'' ≫ a₂ ≫ C.k ≫ G.jj.1 →
          q ≫ pullback.snd G.y'' G.y'' = b ≫ C.k ≫ G.jj.1 →
          Set.range q.base ⊆ (D : Set ↥(pullback G.y'' G.y'')) := by
  obtain ⟨G₂, γ₂, hγ₂, -, hΓ₂, hq₁₂, -, -, -⟩ :=
    exists_isClosedImmersion_range_eq_closure_isOpenImmersion_of_forall_dense_preimage_fibre
      G.y'' G.U'' G.m'' G.hS''.hU₁ G.hS''.hU₂ G.hS''.hΦ G.hS''.hΦ₁ G.hS''.hΦ₂
      G.hS''.hΨ G.hS''.hΨ₁ G.hS''.hΨ₂
      G.hS''.hassoc
  have : IsClosedImmersion γ₂ := hγ₂
  let q12 : G₂ ⟶ pullback G.y'' G.y'' := γ₂ ≫ pullback.fst (pullback.fst G.y'' G.y'' ≫ G.y'') G.y''
  have : IsOpenImmersion q12 := hq₁₂
  let grm := multiplicationGraph G.y'' G.U'' G.m''
  have hsub : Set.range grm.base ⊆ Set.range γ₂.base := hΓ₂ ▸ subset_closure
  let D : (pullback G.y'' G.y'').Opens := q12.opensRange
  have hDr : Set.range D.ι.base ⊆ Set.range q12.base := by
    rw [Scheme.Opens.range_ι]; exact fun x hx => hx
  let l : (D : Scheme.{u}) ⟶ G₂ := IsOpenImmersion.lift q12 D.ι hDr
  have hl : l ≫ γ₂ ≫ pullback.fst _ _ = D.ι := IsOpenImmersion.lift_fac _ _ _
  let M₀ : (D : Scheme.{u}) ⟶ G.Y'' := l ≫ γ₂ ≫ pullback.snd _ _
  have hM₀ : M₀ ≫ G.y'' = D.ι ≫ pullback.fst G.y'' G.y'' ≫ G.y'' := by
    simp only [M₀, Category.assoc]
    have hra56 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hl; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra56); rw [← pullback.condition (f := pullback.fst G.y'' G.y'' ≫ G.y'') (g := G.y''), hra56]
  have hle : G.U'' ≤ D := by
    intro u hu
    let uG : (G.U'' : Scheme.{u}) := ⟨u, hu⟩
    obtain ⟨g, hg⟩ := hsub ⟨uG, rfl⟩
    refine ⟨g, ?_⟩
    change (γ₂ ≫ pullback.fst _ _).base g = u
    rw [Scheme.Hom.comp_apply, hg, ← Scheme.Hom.comp_apply, pullback.lift_fst]
    rfl
  have : IsReduced (G.U'' : Scheme.{u}) :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian
      (G.U''.ι ≫ pullback.fst G.y'' G.y'' ≫ G.y'')
  obtain ⟨g₀, hg₀⟩ := exists_lift_of_isClosedImmersion grm γ₂ hsub
  have hM : (pullback G.y'' G.y'').homOfLE hle ≫ M₀ = G.m''.1 := by
    have h1 : (pullback G.y'' G.y'').homOfLE hle ≫ l = g₀ := by
      rw [← cancel_mono q12, Category.assoc]
      change _ ≫ l ≫ γ₂ ≫ pullback.fst _ _ = g₀ ≫ γ₂ ≫ pullback.fst _ _
      have hra57 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hg₀; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra57); rw [hl, Scheme.homOfLE_ι, hra57, pullback.lift_fst]
    simp only [M₀]
    have hra58 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h1; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra58); have hra59 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hg₀; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra59); rw [hra58, hra59, pullback.lift_snd]
  refine ⟨D, hle, ⟨M₀, hM₀⟩, hM, ?_⟩
  intro a₂ ha₁ ha₂ T b q hq₁ hq₂
  have haa : a₂ = C.aa := by
    apply pullback.hom_ext
    · rw [ha₁, aa_fst]
    · rw [ha₂, aa_snd]
  subst haa
  let σ₁₂ : C.Yp ⟶ pullback G.y'' G.y'' :=
    pullback.lift (C.yp ≫ C.ap ≫ G.jj.1) G.jj.1
      (by rw [Category.assoc, Category.assoc, G.jj.2, ap_yp, Category.comp_id])
  let σ : C.Yp ⟶ pullback (pullback.fst G.y'' G.y'' ≫ G.y'') G.y'' :=
    pullback.lift σ₁₂ G.τ.1 (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, G.jj.2,
      ap_yp, Category.comp_id, G.τ.2])
  have hW : (C.W₀ : Set ↥C.Yp) ⊆ σ.base ⁻¹' Set.range γ₂.base := by
    intro v hv
    obtain ⟨w'', h₁, h₂, h₃⟩ := G.hext'' (C.W₀.ι ≫ C.yp)
      ⟨C.jW, by have hra60 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ C.jW_ι; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra60); rw [hra60, jA_fst_assoc, ap_yp, Category.comp_id]⟩
    have hgr : w''.1 ≫ grm = C.W₀.ι ≫ σ := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
        apply pullback.hom_ext
        · rw [Category.assoc, h₁, Category.assoc, pullback.lift_fst]
          exact C.jW_fst_assoc _
        · rw [Category.assoc, h₂, Category.assoc, pullback.lift_snd]
          exact C.jW_snd_assoc _
      · rw [Category.assoc, pullback.lift_snd, h₃, Category.assoc, pullback.lift_snd, tr_W₀]
    let vW : (C.W₀ : Scheme.{u}) := ⟨v, hv⟩
    have e : σ v = (w''.1 ≫ grm) vW := by rw [hgr]; rfl
    rw [Set.mem_preimage, e, Scheme.Hom.comp_apply]
    exact hsub ⟨_, rfl⟩
  have hall : σ.base ⁻¹' Set.range γ₂.base = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (C.dense_W₀ G).closure_eq]
    exact closure_minimal hW ((γ₂.isClosedEmbedding.isClosed_range).preimage σ.continuous)
  have hqσ : q = (b ≫ C.k) ≫ σ₁₂ := by
    apply pullback.hom_ext
    · rw [hq₁, Category.assoc, pullback.lift_fst, Category.assoc, k_yp_assoc, ap, Category.assoc]
    · rw [hq₂, Category.assoc, pullback.lift_snd, Category.assoc]
  rintro _ ⟨θ, rfl⟩
  obtain ⟨g, hg⟩ : σ.base ((b ≫ C.k).base θ) ∈ Set.range γ₂.base := by
    rw [← Set.mem_preimage, hall]; trivial
  refine ⟨g, ?_⟩
  change (γ₂ ≫ pullback.fst _ _).base g = q.base θ
  rw [Scheme.Hom.comp_apply, hg, ← Scheme.Hom.comp_apply, pullback.lift_fst, hqσ]
  simp only [Scheme.Hom.comp_apply]

end Ctx

end Enlargement

end
end TranslationEnlargement
end NOSProofs
end AbelianVarieties

namespace NeronModelInfra

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Topology
open AbelianVarieties.NOSProofs.TranslationEnlargement.Enlargement

theorem
 exists_glue_translate_baseChange_isOpenImmersion_forall_range_subset_of_forall_dense_preimage_fibre
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 →
          p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y →
          q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    (hUK : ∀ q : ↑(pullback y y), (pullback.fst y y ≫ y).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [Module.FaithfullyFlat R R']
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R'))
    [Smooth y'] [IsSeparated y'] [LocallyOfFiniteType y'] [QuasiCompact y']
    (ι : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y')
        [IsOpenImmersion ι.1]
    (hgen : ∀ p : Y', y'.base p ≠ IsLocalRing.closedPoint R' → p ∈ Set.range ι.1.base)
    (hmax : ∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) →
        p ∈ Set.range ι.1.base)
    (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y')
    (hU'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
          ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y'))))
    (hU'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
          ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y'))))
    (hΦ' : IsOpenImmersion
      (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)))
    (hΦ'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
          ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base)))
    (hΦ'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
          ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base)))
    (hΨ' : IsOpenImmersion
      (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
          ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
          ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
        (u v p q : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y')),
      u.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.fst y' y' →
      p.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ m'.1 →
          p.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.snd y' y' →
      q.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ U'.ι ≫ pullback.fst y' y' →
          q.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ m'.1 →
      p.1 ≫ m'.1 = q.1 ≫ m'.1)
    (hext : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
        (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫
            pullback.fst y y ≫ y))
        (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y),
      a.1 = w.1 ≫ U.ι ≫ pullback.fst y y → b.1 = w.1 ≫ U.ι ≫ pullback.snd y y → c.1 = w.1 ≫ m.1 →
      ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.1 ≫ U'.ι ≫ pullback.fst y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map
            (CommRingCat.ofHom (algebraMap R R'))) a).1 ≫ ι.1 ∧
        w'.1 ≫ U'.ι ≫ pullback.snd y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map
            (CommRingCat.ofHom (algebraMap R R'))) b).1 ≫ ι.1 ∧
        w'.1 ≫ m'.1 = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
            (algebraMap R R'))) c).1 ≫ ι.1)
    (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R' R'']
    [Module.FaithfullyFlat R' R''] [Algebra R R''] [IsScalarTower R R' R'']
    (a : Spec (CommRingCat.of R'') ⟶ Y) (ha : a ≫ y = Spec.map (CommRingCat.ofHom
        (algebraMap R R''))) :
    ∃ (Y'' : Scheme.{u}) (y'' : Y'' ⟶ Spec (CommRingCat.of R''))
      (ι₂ : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'')))) y'')
      (U'' : (pullback y'' y'').Opens) (m'' : SchemeHomOver (U''.ι ≫ pullback.fst y'' y'' ≫
          y'') y''),
      Smooth y'' ∧ IsSeparated y'' ∧ LocallyOfFiniteType y'' ∧ QuasiCompact y'' ∧
      IsOpenImmersion ι₂.1 ∧
      (∀ p : Y'', y''.base p ≠ IsLocalRing.closedPoint R'' → p ∈ Set.range ι₂.1.base) ∧
      (∀ p : Y'', (∀ p' : Y'', p' ⤳ p → y''.base p' = y''.base p → p' = p) →
          p ∈ Set.range ι₂.1.base) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.fst y'' y'').base q =
          x} → ↑(pullback y'' y'')) ⁻¹'
          (U'' : Set ↑(pullback y'' y'')))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.snd y'' y'').base q =
          x} → ↑(pullback y'' y'')) ⁻¹'
          (U'' : Set ↑(pullback y'' y'')))) ∧
      IsOpenImmersion
          (pullback.lift (f := y'') (g := y'') (U''.ι ≫ pullback.fst y'' y'') m''.1
            ((Category.assoc _ _ _).trans m''.2.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.fst y'' y'').base q =
          x} → ↑(pullback y'' y'')) ⁻¹'
          (Set.range (pullback.lift (f := y'') (g := y'') (U''.ι ≫ pullback.fst y'' y'') m''.1
            ((Category.assoc _ _ _).trans m''.2.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.snd y'' y'').base q =
          x} → ↑(pullback y'' y'')) ⁻¹'
          (Set.range (pullback.lift (f := y'') (g := y'') (U''.ι ≫ pullback.fst y'' y'') m''.1
            ((Category.assoc _ _ _).trans m''.2.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y'') (g := y'') m''.1 (U''.ι ≫ pullback.snd y'' y'')
            (m''.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.fst y'' y'').base q =
          x} → ↑(pullback y'' y'')) ⁻¹'
          (Set.range (pullback.lift (f := y'') (g := y'') m''.1 (U''.ι ≫ pullback.snd y'' y'')
            (m''.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y'' y'') // (pullback.snd y'' y'').base q =
          x} → ↑(pullback y'' y'')) ⁻¹'
          (Set.range (pullback.lift (f := y'') (g := y'') m''.1 (U''.ι ≫ pullback.snd y'' y'')
            (m''.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R''))
          (u v p q : SchemeHomOver t (U''.ι ≫ pullback.fst y'' y'' ≫ y'')),
        u.1 ≫ U''.ι ≫ pullback.snd y'' y'' = v.1 ≫ U''.ι ≫ pullback.fst y'' y'' →
        p.1 ≫ U''.ι ≫ pullback.fst y'' y'' = u.1 ≫ m''.1 →
        p.1 ≫ U''.ι ≫ pullback.snd y'' y'' = v.1 ≫ U''.ι ≫ pullback.snd y'' y'' →
        q.1 ≫ U''.ι ≫ pullback.fst y'' y'' = u.1 ≫ U''.ι ≫ pullback.fst y'' y'' →
        q.1 ≫ U''.ι ≫ pullback.snd y'' y'' = v.1 ≫ m''.1 →
        p.1 ≫ m''.1 = q.1 ≫ m''.1) ∧
      (∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R''))
          (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R'')))) (U.ι ≫
              pullback.fst y y ≫ y))
          (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R'')))) y),
        a.1 = w.1 ≫ U.ι ≫ pullback.fst y y → b.1 = w.1 ≫ U.ι ≫ pullback.snd y y → c.1 = w.1 ≫ m.1 →
        ∃ w' : SchemeHomOver t' (U''.ι ≫ pullback.fst y'' y'' ≫ y''),
          w'.1 ≫ U''.ι ≫ pullback.fst y'' y'' = (RelativeGroupLaw.baseChangePointOfBase
              (Spec.map (CommRingCat.ofHom (algebraMap R R''))) a).1 ≫ ι₂.1 ∧
          w'.1 ≫ U''.ι ≫ pullback.snd y'' y'' = (RelativeGroupLaw.baseChangePointOfBase
              (Spec.map (CommRingCat.ofHom (algebraMap R R''))) b).1 ≫ ι₂.1 ∧
          w'.1 ≫ m''.1 = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
              (algebraMap R R''))) c).1 ≫ ι₂.1) ∧
      (∃ a'' : Spec (CommRingCat.of R'') ⟶ Y'', a'' ≫ y'' = 𝟙 _) ∧
      (∃ j : pullback y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ⟶ Y'',
        IsOpenImmersion j ∧ j ≫ y'' = pullback.snd y' (Spec.map (CommRingCat.ofHom
            (algebraMap R' R''))) ∧
        ∀ {T : Scheme.{u}} (x : T ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R''))))
          (x₁ : T ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
              (x₂ : T ⟶ pullback y' (Spec.map (CommRingCat.ofHom (algebraMap R' R'')))),
          x₁ ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = x ≫
              pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) →
          x₁ ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = x ≫
              pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) ≫ Spec.map
              (CommRingCat.ofHom (algebraMap R' R'')) →
          x₂ ≫ pullback.fst y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = x₁ ≫ ι.1 →
          x₂ ≫ pullback.snd y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = x ≫
              pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) →
          x₂ ≫ j = x ≫ ι₂.1) ∧
      (∃ (D : (pullback y'' y'').Opens) (hle : U'' ≤ D)
        (M : SchemeHomOver (D.ι ≫ pullback.fst y'' y'' ≫ y'') y''),
        (pullback y'' y'').homOfLE hle ≫ M.1 = m''.1 ∧
        ∀ (a₂ : Spec (CommRingCat.of R'') ⟶ pullback y (Spec.map (CommRingCat.ofHom
            (algebraMap R R'')))),
          a₂ ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) = a →
              a₂ ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) = 𝟙 _ →
          ∀ {T : Scheme.{u}} (b : T ⟶ pullback y (Spec.map (CommRingCat.ofHom
              (algebraMap R R'')))) (q : T ⟶ pullback y'' y''),
            q ≫ pullback.fst y'' y'' = b ≫ pullback.snd y (Spec.map (CommRingCat.ofHom
                (algebraMap R R''))) ≫ a₂ ≫ ι₂.1 →
            q ≫ pullback.snd y'' y'' = b ≫ ι₂.1 →
            Set.range q.base ⊆ (D : Set ↑(pullback y'' y''))) := by
  let C : Ctx.{u} :=
    ⟨R, Y, y, U, m, ⟨hU₁, hU₂, hΦ, hΦ₁, hΦ₂, hΨ, hΨ₁, hΨ₂, fun t u v p q => hassoc t u v p q⟩,
        hUK, R', Y', y', ι,
      hgen, hmax, U', m', ⟨hU'₁, hU'₂, hΦ', hΦ'₁, hΦ'₂, hΨ', hΨ'₁, hΨ'₂,
          fun t u v p q => hassoc' t u v p q⟩,
      fun t' w a b c => hext t' w a b c, R'', a, ha⟩
  obtain ⟨G⟩ := C.nonempty_glued
  have : IsOpenImmersion C.k := Ctx.isOpenImmersion_k C
  have : IsOpenImmersion G.jj.1 := G.oij
  refine ⟨G.Y'', G.y'', ⟨C.k ≫ G.jj.1, ?_⟩, G.U'', G.m'', G.sm, G.sep, G.loft, G.qc, inferInstance,
    C.gen₂ G, C.max₂ G, G.hS''.hU₁, G.hS''.hU₂, G.hS''.hΦ, G.hS''.hΦ₁, G.hS''.hΦ₂, G.hS''.hΨ,
        G.hS''.hΨ₁,
    G.hS''.hΨ₂, fun t u v p q => G.hS''.hassoc t u v p q, ?_, ⟨C.ap ≫ G.jj.1, ?_⟩,
    ⟨G.jj.1, inferInstance, G.jj.2, fun x x₁ x₂ h₁ h₂ h₃ h₄ => C.dom G x x₁ x₂ h₁ h₂ h₃ h₄⟩,
        C.progress G⟩
  · rw [Category.assoc, G.jj.2, Ctx.k_yp]
  · intro T t' w a b c ha hb hc
    simp only [RelativeGroupLaw.baseChangePointOfBase_coe]
    exact C.hext₂ G t' w a b c ha hb hc
  · rw [Category.assoc, G.jj.2, Ctx.ap_yp]

end
end NeronModelInfra
end

end Src_DotTwoNeronPort123
