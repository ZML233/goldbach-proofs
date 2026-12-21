import Conjectures.BrownianBuriedPoints.ExtraBoundary.Geometry
import Conjectures.BrownianBuriedPoints.Catalogue

-- SPDX-License-Identifier: Apache-2.0

/-! Restore the buried component inside its closure and count visits to the remaining points. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux FrozenTargets AvoidanceRotationalTube

variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω} {x p : ℂ}

def Ends (f : Ω) := (∀ t ∈ Ioc (0:ℝ) 1, X f t ≠ X f 0) ∧
    (∀ t ∈ Ico (0:ℝ) 1, X f t ≠ X f 1)

lemma ends_ae (hb : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, Ends f := by
  have h : ∀ᵐ f ∂P.prod P, ∀ t ∈ Ioc (0:ℝ) 1, X f t ≠ X f 0 := by
    have hh : ∀ᵐ f ∂P.prod P, ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) ≤ 1 → X f 0 ∉ X f '' Icc (q:ℝ) 1 :=
      ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hq => ae_all_iff.mpr fun hq' =>
        ae_point_notMem_future hb le_rfl hq hq'
    filter_upwards [hh] with f hf t ht he
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ht.1
    exact hf q hq (hq'.le.trans ht.2) ⟨t,⟨hq'.le,ht.2⟩,he⟩
  filter_upwards [h,(back_law hb 1).quasiMeasurePreserving.ae h,ae_X_zero hb] with f hf hr h₀
  refine ⟨hf,?_⟩
  intro t ht he
  apply hr (1-t) ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1⟩
  rw [back_eq f h₀ ht.1 ht.2.le,he,← back_eq f h₀ zero_le_one le_rfl,sub_self]

def twiceOnly (f : Ω) (p : ℂ) (a b : ℝ) :=
  a ∈ I_unit ∧ b ∈ I_unit ∧ a < b ∧ (∀ t ∈ I_unit, X f t = p ↔ t = a ∨ t = b)

def extras (f : Ω) (c : ℝ) (C : Set ℂ) :=
  let S := T f c ∩ (X f '' Icc c 1)
  (closure C ∩ S) \ (C ∩ S)

lemma extra_pair (h : Ends f) (hx : x ∈ KSet (T f 1)) {c : ℝ}
    (hc : X f c ∉ closure (DComp f 1 x)) (hp : p ∈ extras f c (DComp f 1 x)) :
    exterior f p ∧ ∃ a b, 0 < a ∧ b < 1 ∧ a < b ∧ X f a = p ∧ X f b = p := by
  have hnot : p ∉ KSet (T f 1) := by
    intro hk
    apply hp.2
    refine ⟨?_,hp.1.2⟩
    unfold DComp
    rw [← CatalogueProof.restore hx]
    exact ⟨hp.1.1,hk⟩
  obtain ⟨a,ha,hxa⟩ := hp.1.2.1
  obtain ⟨b,hb,hxb⟩ := hp.1.2.2
  have hac : a < c := ha.2.eq_or_lt.resolve_left fun he => hc (he ▸ hxa.symm ▸ hp.1.1)
  have hab := hac.trans_le hb.1
  have he : X f a = X f b := hxa.trans hxb.symm
  have h₀ : 0 < a := ha.1.eq_or_lt.resolve_left fun hh =>
    h.1 b ⟨ha.1.trans_lt hab,hb.2⟩ (he.symm.trans (congrArg (X f) hh.symm))
  have h₁ : b < 1 := hb.2.eq_or_lt.resolve_left fun hh =>
    h.2 a ⟨ha.1,hab.trans_le hb.2⟩ (he.trans (congrArg (X f) hh))
  refine ⟨?_,a,b,h₀,h₁,hab,hxa,hxb⟩
  exact of_not_not fun hn => hnot ⟨⟨a,⟨ha.1,hab.le.trans hb.2⟩,hxa⟩,hn⟩

lemma only_pair (hB : IsBrownianReal (fun t (x : F) => x t) P) (hf : ClockAux.diffuse f)
    (h : Ends f) (hn : p ∉ witnessed (P.prod P) 3 f) (hp : exterior f p) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) (hab : a < b) (hxa : X f a = p) (hxb : X f b = p) :
    twiceOnly f p a b := by
  refine ⟨⟨ha.le,(hab.trans hb).le⟩,⟨(ha.trans hab).le,hb.le⟩,hab,?_⟩
  intro t ht
  constructor
  · intro he
    have ht₀ : 0 < t := ht.1.eq_or_lt.resolve_left fun hh =>
      h.1 a ⟨ha,(hab.trans hb).le⟩ (hxa.trans (he.symm.trans (congrArg (X f) hh.symm)))
    have ht₁ : t < 1 := ht.2.eq_or_lt.resolve_left fun hh =>
      h.2 b ⟨(ha.trans hab).le,hb⟩ (hxb.trans (he.symm.trans (congrArg (X f) hh)))
    rcases lt_trichotomy t a with h'|h'|h'
    · exact (hn (exposed_three hB hf hp ht₀ hb h' hab he hxa hxb)).elim
    · exact Or.inl h'
    rcases lt_trichotomy t b with h''|h''|h''
    · exact (hn (exposed_three hB hf hp ha hb h' h'' hxa he hxb)).elim
    · exact Or.inr h''
    exact (hn (exposed_three hB hf hp ha ht₁ hab h'' hxa hxb he)).elim
  rintro (rfl|rfl)
  · exact hxa
  exact hxb

lemma extra_main (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, ∀ c : ℝ, ∀ x ∈ KSet (T f 1), 0 < occMass f 1 (DComp f 1 x) →
      X f c ∉ closure (DComp f 1 x) →
      (∀ p ∈ extras f c (DComp f 1 x), ∃ a b, twiceOnly f p a b) ∧
      dimH (extras f c (DComp f 1 x)) ≤ ENNReal.ofReal ((1+Real.sqrt 97)/24) := by
  by_cases hz : (P.prod P) {f | ¬FiniteContactAux.BoundedOrder (T f 1)} = 0
  · filter_upwards [ae_iff.mpr hz,ClockAux.diffuse_ae hB] with f h hf
    intro _ x _ hm _
    have hd := FiniteContactAux.disconnected_of_bounded h
    have hs := hd _ (connectedComponentIn_subset _ (x := x)) isPreconnected_connectedComponentIn
    exact (hm.ne' (hf _ hs.countable)).elim
  obtain ⟨H⟩ := FiniteContactAux.lock_exists hB (pos_of_ne_zero hz)
  filter_upwards [ClockAux.diffuse_ae hB,ends_ae hB.toIsPreBrownianReal,
    no_witnessed_three hB H,witnessed_two hB H] with f hf he hn hd
  intro c x hx _ hc
  constructor
  · intro p hp
    obtain ⟨ho,a,b,ha,hb,hab,hxa,hxb⟩ := extra_pair he hx hc hp
    exact ⟨a,b,only_pair hB hf he (hn p) ho ha hb hab hxa hxb⟩
  refine (dimH_mono ?_).trans hd
  intro p hp
  obtain ⟨ho,a,b,ha,hb,hab,hxa,hxb⟩ := extra_pair he hx hc hp
  exact exposed_two hB hf ho ha hb hab hxa hxb

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux

theorem Conjectures.BrownianBuriedPoints.ExtraBoundary : (by
  classical
  exact
    let F := ContinuousMap NNReal ℝ
    let Ω := F × F
    let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
    let I := Set.Icc (0:ℝ) 1
    let T (f : Ω) (u : ℝ) := X f '' Set.Icc 0 u
    let K (S : Set ℂ) := S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}
    let D (f : Ω) (u : ℝ) := connectedComponentIn (K (T f u))
    let E : Set Ω := {f | ¬IsTotallyDisconnected (K (T f 1))}
    let L := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    ∀ P : MeasureTheory.Measure F, MeasureTheory.IsProbabilityMeasure P →
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    let mass (f : Ω) (t : ℝ) (S : Set ℂ) := L {s | s ∈ Set.Icc 0 t ∧ X f s ∈ S}
    let live (f : Ω) (C : Set ℂ) := (∃ x ∈ K (T f 1), C = D f 1 x) ∧ 0 < mass f 1 C
    let twice (f : Ω) (p : ℂ) (a b : ℝ) := a ∈ I ∧ b ∈ I ∧ a < b ∧
    (∀ t ∈ I, X f t = p ↔ t = a ∨ t = b)
    ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ f in MeasureTheory.ae μ,
    ∀ C : Set ℂ, live f C → 0 < mass f c C → 0 < L {t | t ∈ Set.Icc c 1 ∧ X f t ∈ C} →
    let S := T f c ∩ (X f '' Set.Icc c 1)
    let A := C ∩ S
    let J := closure C ∩ S
    X f c ∉ closure C → ((∀ p ∈ J \ A, ∃ a b, twice f p a b) ∧
    dimH (J \ A) ≤ ENNReal.ofReal ((1 + Real.sqrt 97)/24))
      |> fun conclusion =>
        let _ : Set Ω := E
        conclusion) := by
  dsimp only
  intro P hP hB c _ _
  have : IsProbabilityMeasure P := hP
  filter_upwards [Conjectures.BrownianBuriedPoints.ExtraBoundaryAux.extra_main hB] with f hf
  rintro C ⟨⟨x,hx,rfl⟩,hm⟩ _ _ hc
  exact hf c x hx hm hc
