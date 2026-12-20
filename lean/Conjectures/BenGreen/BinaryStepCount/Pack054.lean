import Conjectures.BenGreen.BinaryStepCount.Pack006
import Conjectures.BenGreen.BinaryStepCount.Pack052

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/ObservedPrefixFiltration.lean
section
open MeasureTheory Set
namespace Green17.PrefixHitting

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : ℕ → Type*} [∀ n, MeasurableSpace (P n)]

 
def observedPrefixFiltration (p : ∀ n, Ω → P n) (hp : ∀ n, Measurable (p n))
    (r : ∀ n l, n ≤ l → P l → P n) (hr : ∀ n l h, Measurable (r n l h))
    (he : ∀ n l h, p n = r n l h ∘ p l) : Filtration ℕ mΩ where
  seq n := MeasurableSpace.comap (p n) inferInstance
  mono' := by
    intro n l h
    change MeasurableSpace.comap (p n) inferInstance ≤ MeasurableSpace.comap (p l) inferInstance
    rw [he n l h]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hr n l h).comap_le
  le' n := (hp n).comap_le

 
theorem observations_prod_exhaust {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    {Q : ℕ → Type*} [∀ n, MeasurableSpace (Q n)]
    (p : ∀ n, Ω → P n) (q : ∀ n, Ω' → Q n)
    (hp : (⨆ n, MeasurableSpace.comap (p n) inferInstance) = mΩ)
    (hq : (⨆ n, MeasurableSpace.comap (q n) inferInstance) = mΩ') :
    (⨆ n, MeasurableSpace.comap (Prod.map (p n) (q n)) inferInstance) =
      (inferInstance : MeasurableSpace (Ω × Ω')) := by
  change (⨆ n, ((inferInstance : MeasurableSpace (P n)).prod
    (inferInstance : MeasurableSpace (Q n))).comap (Prod.map (p n) (q n))) = mΩ.prod mΩ'
  simp_rw [MeasurableSpace.comap_prodMap]
  unfold MeasurableSpace.prod
  rw [iSup_sup_eq]
  have h1 := congrArg (MeasurableSpace.comap (Prod.fst : Ω × Ω' → Ω)) hp
  have h2 := congrArg (MeasurableSpace.comap (Prod.snd : Ω × Ω' → Ω')) hq
  rw [MeasurableSpace.comap_iSup] at h1 h2
  rw [h1,h2]

theorem observations_id_exhaust :
    (⨆ _n : ℕ, MeasurableSpace.comap (id : Ω → Ω) inferInstance) = mΩ := by
  simp

 
theorem rawPrefix_exhaust {B : Type*} [MeasurableSpace B] :
    (⨆ n, MeasurableSpace.comap (rawPrefix (B := B) n) inferInstance) =
      (inferInstance : MeasurableSpace (ℕ → B)) := by
  apply le_antisymm
  · exact iSup_le fun n => (measurable_rawPrefix n).comap_le
  · change (⨆ i : ℕ, MeasurableSpace.comap (fun z : ℕ → B => z i) inferInstance) ≤ _
    apply iSup_le
    intro i
    apply le_iSup_of_le (i+1)
    have H : (fun z : ℕ → B => z i) =
        (fun y : Fin (i+1) → B => y ⟨i,Nat.lt_succ_self i⟩) ∘ rawPrefix (i+1) := rfl
    rw [H,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

def rawPrefixTransition {B : Type*} (n l : ℕ) (h : n ≤ l)
    (x : Fin l → B) (i : Fin n) : B := x (Fin.castLE h i)

theorem measurable_rawPrefixTransition {B : Type*} [MeasurableSpace B] (n l : ℕ) (h : n ≤ l) :
    Measurable (rawPrefixTransition (B := B) n l h) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

end Green17.PrefixHitting
end

-- Green17/InfiniteRawProductSplit.lean
section
open MeasureTheory ProbabilityTheory Filter
namespace Green17.PrefixHitting

variable {B : Type*} [MeasurableSpace B] (μ : Measure B) [IsProbabilityMeasure μ]

abbrev RawLater (B : Type*) (n : ℕ) := {i : ℕ // n ≤ i} → B

noncomputable def rawLaterLaw (n : ℕ) : Measure (RawLater B n) :=
  (Measure.infinitePi fun _ : ℕ => μ).map (rawTail n)

instance (n : ℕ) : IsProbabilityMeasure (rawLaterLaw μ n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_rawTail n).aemeasurable).mpr inferInstance

theorem rawSplit_preserving (n : ℕ) :
    MeasurePreserving (fun x => (rawPrefix n x,rawTail n x))
      (Measure.infinitePi fun _ : ℕ => μ)
      ((Measure.pi fun _ : Fin n => μ).prod (rawLaterLaw μ n)) := by
  refine ⟨(measurable_rawPrefix n).prodMk (measurable_rawTail n),?_⟩
  rw [(infiniteRawPrefix_independent μ n).map_prod_eq_prod_map_map
    (measurable_rawPrefix n).aemeasurable (measurable_rawTail n).aemeasurable,
    infiniteRawPrefix_map μ n]
  rfl

theorem rawJoin_preserving (n : ℕ) :
    MeasurePreserving (rawJoin (B := B) n)
      ((Measure.pi fun _ : Fin n => μ).prod (rawLaterLaw μ n))
      (Measure.infinitePi fun _ : ℕ => μ) := by
  refine ⟨measurable_rawJoin n,?_⟩
  rw [← (rawSplit_preserving μ n).map_eq, Measure.map_map (measurable_rawJoin n)
    (rawSplit_preserving μ n).measurable]
  rw [show rawJoin n ∘ (fun x : ℕ → B => (rawPrefix n x,rawTail n x)) = id from funext (rawJoin_recovers n)]
  exact Measure.map_id

variable {R : Type*} [MeasurableSpace R] (γ : Measure R) [IsProbabilityMeasure γ]

def rawResidSplit (n : ℕ) (x : R × (ℕ → B)) :
    (R × (Fin n → B)) × RawLater B n := ((x.1,rawPrefix n x.2),rawTail n x.2)

theorem rawResidSplit_preserving (n : ℕ) :
    MeasurePreserving (rawResidSplit (R := R) (B := B) n)
      (γ.prod (Measure.infinitePi fun _ : ℕ => μ))
      ((γ.prod (Measure.pi fun _ : Fin n => μ)).prod (rawLaterLaw μ n)) :=
  ((measurePreserving_prodAssoc γ (Measure.pi fun _ : Fin n => μ) (rawLaterLaw μ n)).symm
    (MeasurableEquiv.prodAssoc : ((R × (Fin n → B)) × RawLater B n) ≃ᵐ (R × ((Fin n → B) × RawLater B n)))).comp
      ((MeasurePreserving.id γ).prod (rawSplit_preserving μ n))

def rawResidHeadFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (R × (ℕ → B))) :=
  observedPrefixFiltration (fun n => Prod.map id (rawPrefix (B := B) n))
    (fun n => measurable_id.prodMap (measurable_rawPrefix n))
    (fun n l h => Prod.map id (rawPrefixTransition n l h))
    (fun n l h => measurable_id.prodMap (measurable_rawPrefixTransition n l h))
    (fun n l h => rfl)

theorem rawResidHeadFiltration_exhausts :
    (⨆ n, rawResidHeadFiltration (R := R) (B := B) n) =
      (inferInstance : MeasurableSpace (R × (ℕ → B))) :=
  observations_prod_exhaust (fun _ => id) rawPrefix observations_id_exhaust rawPrefix_exhaust

end Green17.PrefixHitting
end
