import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SmoothCoefficientMinorArc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedRemainderError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogErrorAllCutoffs
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientRationalArc
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MinorArcMeasurable.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

noncomputable def minorArcRegion (B j : ℕ) (X : ℝ) : Set ℝ :=
  {θ | θ ∈ Set.Ioc 0 1 ∧ ¬ InRationalArc (-(j : ℝ)*θ) ((B : ℝ)^12) ((B : ℝ)^13/X)}

theorem measurableSet_rationalArcs (Q δ : ℝ) : MeasurableSet {θ | InRationalArc θ Q δ} := by
  have he : {θ | InRationalArc θ Q δ} =
      ⋃ r : ℚ, {θ : ℝ | (r.den : ℝ) ≤ Q ∧ |θ-(r : ℝ)| ≤ δ} := by
    ext θ
    simp [InRationalArc]
  rw [he]
  apply MeasurableSet.iUnion
  intro r
  by_cases hr : (r.den : ℝ) ≤ Q
  · simp only [hr,true_and]
    exact isClosed_le (continuous_id.sub continuous_const).abs continuous_const |>.measurableSet
  · simp only [hr,false_and,Set.ofPred_false]
    exact MeasurableSet.empty

theorem minorArcRegion_measurable (B j : ℕ) (X : ℝ) : MeasurableSet (minorArcRegion B j X) := by
  exact measurableSet_Ioc.inter
    (((measurableSet_rationalArcs ((B : ℝ)^12) ((B : ℝ)^13/X)).preimage
      (continuous_const.mul continuous_id).measurable).compl)

theorem minorArcRegion_subset (B j : ℕ) (X : ℝ) : minorArcRegion B j X ⊆ Set.Ioc 0 1 :=
  fun _ h => h.1

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MajorArcPartition.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Set Function
open scoped Topology

noncomputable def majorArcRegion (B j : ℕ) (X : ℝ) : Set ℝ :=
  {θ | θ ∈ Ioc 0 1 ∧ InRationalArc (-(j : ℝ)*θ) ((B : ℝ)^12) ((B : ℝ)^13/X)}

noncomputable def rationalArcPiece (B j : ℕ) (X : ℝ) (r : ℚ) : Set ℝ :=
  {θ | θ ∈ Ioc 0 1 ∧ (r.den : ℝ) ≤ (B : ℝ)^12 ∧
    |-(j : ℝ)*θ-(r : ℝ)| ≤ (B : ℝ)^13/X}

theorem majorArcRegion_eq_iUnion (B j : ℕ) (X : ℝ) :
    majorArcRegion B j X = ⋃ r : ℚ, rationalArcPiece B j X r := by
  ext θ
  simp only [majorArcRegion,rationalArcPiece,mem_ofPred_eq,mem_iUnion,InRationalArc]
  aesop

theorem rationalArcPiece_measurable (B j : ℕ) (X : ℝ) (r : ℚ) :
    MeasurableSet (rationalArcPiece B j X r) := by
  by_cases hr : (r.den : ℝ) ≤ (B : ℝ)^12
  · have hs : MeasurableSet {θ : ℝ | |-(j : ℝ)*θ-(r : ℝ)| ≤ (B : ℝ)^13/X} :=
      (isClosed_le ((continuous_const.mul continuous_id).sub continuous_const).abs
        continuous_const).measurableSet
    convert (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)).inter hs using 1
    ext θ
    simp [rationalArcPiece,hr]
  · simp [rationalArcPiece,hr]

theorem majorArcRegion_measurable (B j : ℕ) (X : ℝ) :
    MeasurableSet (majorArcRegion B j X) := by
  rw [majorArcRegion_eq_iUnion]
  exact MeasurableSet.iUnion (rationalArcPiece_measurable B j X)

theorem majorMinor_partition (B j : ℕ) (X : ℝ) :
    majorArcRegion B j X ∪ minorArcRegion B j X = Ioc 0 1 := by
  ext θ
  simp only [majorArcRegion,minorArcRegion,mem_union,mem_ofPred_eq]
  tauto

theorem majorMinor_disjoint (B j : ℕ) (X : ℝ) :
    Disjoint (majorArcRegion B j X) (minorArcRegion B j X) := by
  rw [disjoint_left]
  intro θ hmaj hmin
  exact hmin.2 hmaj.2

theorem majorMinor_integral (B j : ℕ) (X : ℝ) {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ θ in (0 : ℝ)..1, F θ) =
      (∫ θ in majorArcRegion B j X, F θ)+(∫ θ in minorArcRegion B j X, F θ) := by
  have hI : IntegrableOn F (Ioc 0 1) := (hF.intervalIntegrable 0 1).1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← majorMinor_partition B j X]
  exact setIntegral_union (majorMinor_disjoint B j X) (minorArcRegion_measurable B j X)
    (hI.mono_set (fun _ h => h.1)) (hI.mono_set (minorArcRegion_subset B j X))

theorem rationalArcPiece_pairwise :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X → ∀ j : ℕ,
      Pairwise (Disjoint on (rationalArcPiece B j X)) := by
  filter_upwards [majorArc_rational_unique] with B hB
  intro X hX hlog j r s hrs
  change Disjoint (rationalArcPiece B j X r) (rationalArcPiece B j X s)
  rw [disjoint_left]
  intro θ hr hs
  exact hrs (hB X hX hlog (-(j : ℝ)*θ) r s hr.2.1 hs.2.1 hr.2.2 hs.2.2)

theorem majorArc_integral_sum :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X → ∀ j : ℕ,
      ∀ F : ℝ → ℂ, Continuous F →
      (∫ θ in majorArcRegion B j X, F θ) =
        ∑' r : ℚ, ∫ θ in rationalArcPiece B j X r, F θ := by
  filter_upwards [rationalArcPiece_pairwise] with B hB
  intro X hX hlog j F hF
  rw [majorArcRegion_eq_iUnion]
  apply integral_iUnion (rationalArcPiece_measurable B j X) (hB X hX hlog j)
  apply ((hF.intervalIntegrable (μ := volume) 0 1).1).mono_set
  intro θ hθ
  obtain ⟨r,hr⟩ := mem_iUnion.mp hθ
  exact hr.1

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MajorArcUnfolding.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Set Function
open scoped Topology

theorem scaled_arc_window {j : ℝ} (hj : 0 < j) (c D x k : ℝ) :
    |-j*x-(-j*(c-k))| ≤ D ↔ c-D/j ≤ k+x ∧ k+x ≤ c+D/j := by
  rw [show -j*x-(-j*(c-k)) = j*(c-(k+x)) by ring,
    abs_mul, abs_of_pos hj, mul_comm, ← le_div_iff₀ hj, abs_le]
  constructor <;> rintro ⟨hL,hU⟩ <;> constructor <;> linarith

theorem rationalArcPiece_lifted (B j : ℕ) [NeZero j] (X : ℝ)
    (q : ℕ+) (u : (ZMod (q : ℕ))ˣ) (t : Fin j) (k : ℤ) :
    rationalArcPiece B j X (liftedRationalEquiv j ⟨q,u,t,k⟩) =
      if (q : ℝ) ≤ (B : ℝ)^12 then
        {x : ℝ | x ∈ Ioc 0 1 ∧
          (((u : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+t.val)/j-((B : ℝ)^13/X)/j ≤ k+x ∧
          k+x ≤ (((u : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+t.val)/j+((B : ℝ)^13/X)/j}
      else ∅ := by
  have hj : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne j)
  ext x
  simp only [rationalArcPiece,mem_ofPred_eq,liftedRationalEquiv_den,
    liftedRationalEquiv_cast,scaled_arc_window hj]
  split_ifs with hq <;> simp [hq]

theorem rationalArc_lifted_sum (B j : ℕ) [NeZero j] {X : ℝ} (hX : 0 < X)
    (q : ℕ+) (u : (ZMod (q : ℕ))ˣ) (t : Fin j)
    {F : ℝ → ℂ} (hF : Continuous F) (hp : Periodic F 1) :
    (∑' k : ℤ, ∫ x in rationalArcPiece B j X (liftedRationalEquiv j ⟨q,u,t,k⟩), F x) =
      if (q : ℝ) ≤ (B : ℝ)^12 then
        ∫ x in
          ((((u : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+t.val)/j-((B : ℝ)^13/X)/j)..
          ((((u : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+t.val)/j+((B : ℝ)^13/X)/j), F x
      else 0 := by
  simp_rw [rationalArcPiece_lifted]
  split_ifs with hq
  · apply periodic_closed_windows hF hp
    have hj : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne j)
    have hd : 0 ≤ ((B : ℝ)^13/X)/j := div_nonneg
      (div_nonneg (pow_nonneg (Nat.cast_nonneg B) _) hX.le) hj.le
    linarith
  · simp

theorem rationalArc_integral_summable :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      ∀ j : ℕ, ∀ F : ℝ → ℂ, Continuous F →
        Summable (fun r : ℚ => ∫ x in rationalArcPiece B j X r, F x) := by
  filter_upwards [rationalArcPiece_pairwise] with B hB
  intro X hX hlog j F hF
  apply (hasSum_integral_iUnion (rationalArcPiece_measurable B j X)
    (hB X hX hlog j) ?_).summable
  apply ((hF.intervalIntegrable (μ := volume) 0 1).1).mono_set
  intro x hx
  obtain ⟨r,hr⟩ := mem_iUnion.mp hx
  exact hr.1


theorem majorArc_unfolded :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      ∀ j : ℕ, ∀ (_ : NeZero j), ∀ F : ℝ → ℂ, Continuous F → Periodic F 1 →
      (∫ x in majorArcRegion B j X, F x) =
        ∑' q : ℕ+, ∑ u : (ZMod (q : ℕ))ˣ, ∑ t : Fin j,
          if (q : ℝ) ≤ (B : ℝ)^12 then
            ∫ x in
              ((((u : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+t.val)/j-((B : ℝ)^13/X)/j)..
              ((((u : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+t.val)/j+((B : ℝ)^13/X)/j), F x
          else 0 := by
  filter_upwards [majorArc_integral_sum,rationalArc_integral_summable] with B hB hsB
  intro X hX hlog j hj F hF hp
  let : NeZero j := hj
  rw [hB X hX hlog j F hF, ← (liftedRationalEquiv j).tsum_eq]
  have hs := (hsB X hX hlog j F hF).comp_injective (liftedRationalEquiv j).injective
  dsimp only [Function.comp_def] at hs
  rw [hs.tsum_sigma]
  apply tsum_congr
  intro q
  rw [(hs.sigma_factor q).tsum_prod,tsum_fintype]
  apply Finset.sum_congr rfl
  intro u _
  rw [((hs.sigma_factor q).prod_factor u).tsum_prod,tsum_fintype]
  apply Finset.sum_congr rfl
  intro t _
  exact rationalArc_lifted_sum B j hX q u t hF hp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MajorArcFiniteSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Set Function Finset
open scoped Topology

def positiveDenominators (N : ℕ) : Finset ℕ+ :=
  (range (N+1)).subtype (fun n => 0 < n)

theorem mem_positiveDenominators (N : ℕ) (q : ℕ+) :
    q ∈ positiveDenominators N ↔ (q : ℕ) ≤ N := by
  exact (Finset.mem_subtype (p := fun n : ℕ => 0 < n) (s := range (N+1)) (a := q)).trans
    (by simp only [Finset.mem_range,Nat.lt_succ_iff]; rfl)

theorem tsum_denominator_cutoff (N : ℕ) (G : ℕ+ → ℂ) :
    (∑' q : ℕ+, if (q : ℝ) ≤ (N : ℝ) then G q else 0) =
      ∑ q ∈ positiveDenominators N, G q := by
  classical
  calc
    _ = ∑ q ∈ positiveDenominators N, if (q : ℝ) ≤ (N : ℝ) then G q else 0 := by
      apply tsum_eq_sum
      intro q hq
      have hn : ¬ (q : ℕ) ≤ N := by simpa [mem_positiveDenominators] using hq
      have hr : ¬ (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
      simp [hr]
    _ = _ := by
      apply sum_congr rfl
      intro q hq
      have hr : (q : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (mem_positiveDenominators N q).mp hq
      rw [ite_eq_left hr]

theorem majorArc_finite_sum :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      ∀ j : ℕ, ∀ (_ : NeZero j), ∀ F : ℝ → ℂ, Continuous F → Periodic F 1 →
      (∫ x in majorArcRegion B j X, F x) =
        ∑ q ∈ positiveDenominators (B^12), ∑ h : ZMod (j*(q : ℕ)),
          if h.val.Coprime (q : ℕ) then
            ∫ x in (h.val : ℝ)/(j*(q : ℕ) : ℕ)-(B : ℝ)^13/(j*X)..
              (h.val : ℝ)/(j*(q : ℕ) : ℕ)+(B : ℝ)^13/(j*X), F x
          else 0 := by
  filter_upwards [majorArc_unfolded] with B hB
  intro X hX hlog j hj F hF hp
  let : NeZero j := hj
  rw [hB X hX hlog j hj F hF hp]
  have hsum : (fun q : ℕ+ => ∑ u : (ZMod (q : ℕ))ˣ, ∑ t : Fin j,
      if (q : ℝ) ≤ (B : ℝ)^12 then
        ∫ x in
          ((((u : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+t.val)/j-((B : ℝ)^13/X)/j)..
          ((((u : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+t.val)/j+((B : ℝ)^13/X)/j), F x
      else 0) =
      (fun q : ℕ+ => if (q : ℝ) ≤ ((B^12 : ℕ) : ℝ) then
        ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then
          ∫ x in (h.val : ℝ)/(j*(q : ℕ) : ℕ)-(B : ℝ)^13/(j*X)..
            (h.val : ℝ)/(j*(q : ℕ) : ℕ)+(B : ℝ)^13/(j*X), F x
        else 0 else 0) := by
    funext q
    simp only [Nat.cast_pow]
    split_ifs with hq
    · have hd : ((B : ℝ)^13/X)/j = (B : ℝ)^13/(j*X) := by rw [div_div,mul_comm X]
      simp_rw [hd]
      exact sum_lifted_locations j (q : ℕ) (fun c =>
        ∫ x in c-(B : ℝ)^13/(j*X)..c+(B : ℝ)^13/(j*X), F x)
    · simp
  rw [hsum,tsum_denominator_cutoff]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MajorArcErrorSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

theorem positiveDenominators_card_le (N : ℕ) : (positiveDenominators N).card ≤ N+1 := by
  exact (Finset.card_subtype (fun n : ℕ => 0 < n) (range (N+1))).trans_le
    ((card_filter_le _ _).trans_eq (card_range _))

theorem total_reducedArc_count_le (N j : ℕ) [NeZero j] :
    (∑ q ∈ positiveDenominators N,
      ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then (1 : ℝ) else 0) ≤
        (j : ℝ)*N*(N+1) := by
  simp_rw [reducedArc_lift_count]
  calc
    _ ≤ ∑ _q ∈ positiveDenominators N, (j : ℝ)*N := by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg j)
      exact_mod_cast (Nat.totient_le (n := (q : ℕ))).trans
        ((mem_positiveDenominators N q).mp hq)
    _ = ((positiveDenominators N).card : ℝ)*((j : ℝ)*N) := by simp
    _ ≤ (N+1)*((j : ℝ)*N) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast positiveDenominators_card_le N
    _ = _ := by ring

theorem reducedArc_sum_error (N j : ℕ) [NeZero j]
    (A C : (q : ℕ+) → ZMod (j*(q : ℕ)) → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (herror : ∀ q ∈ positiveDenominators N, ∀ h : ZMod (j*(q : ℕ)),
      h.val.Coprime (q : ℕ) → ‖A q h-C q h‖ ≤ E) :
    ‖(∑ q ∈ positiveDenominators N, ∑ h : ZMod (j*(q : ℕ)),
        if h.val.Coprime (q : ℕ) then A q h else 0)-
      (∑ q ∈ positiveDenominators N, ∑ h : ZMod (j*(q : ℕ)),
        if h.val.Coprime (q : ℕ) then C q h else 0)‖ ≤ (j : ℝ)*N*(N+1)*E := by
  classical
  have heq : (∑ q ∈ positiveDenominators N, ∑ h : ZMod (j*(q : ℕ)),
        if h.val.Coprime (q : ℕ) then A q h else 0)-
      (∑ q ∈ positiveDenominators N, ∑ h : ZMod (j*(q : ℕ)),
        if h.val.Coprime (q : ℕ) then C q h else 0) =
      ∑ q ∈ positiveDenominators N, ∑ h : ZMod (j*(q : ℕ)),
        if h.val.Coprime (q : ℕ) then A q h-C q h else 0 := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro h _
    split_ifs <;> simp
  rw [heq]
  calc
    _ ≤ ∑ q ∈ positiveDenominators N,
        ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then E else 0 := by
      refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
      refine (norm_sum_le _ _).trans (sum_le_sum (fun h _ => ?_))
      split_ifs with hh
      · exact herror q hq h hh
      · simp
    _ = (∑ q ∈ positiveDenominators N,
        ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then (1 : ℝ) else 0)*E := by
      simp only [sum_mul]
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro h _
      split_ifs <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (total_reducedArc_count_le N j) hE

theorem weighted_interval_error {a b M E : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    {f g h : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hbound : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ M)
    (herror : ∀ x ∈ Set.Icc a b, ‖g x-h x‖ ≤ E) :
    ‖(∫ x in a..b, f x*g x)-(∫ x in a..b, f x*h x)‖ ≤ (b-a)*M*E := by
  rw [← intervalIntegral.integral_sub (f := fun x => f x*g x) (g := fun x => f x*h x)
    ((hf.mul hg).intervalIntegrable a b) ((hf.mul hh).intervalIntegrable a b)]
  have heq : (fun x => f x*g x-f x*h x) = fun x => f x*(g x-h x) := by
    funext x
    ring
  rw [heq]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := M*E) (f := fun x => f x*(g x-h x)) (fun x hx => by
      have hx' : x ∈ Set.Icc a b := Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc hx
      rw [norm_mul]
      exact mul_le_mul (hbound x hx') (herror x hx') (norm_nonneg _) hM)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab),mul_assoc,mul_comm (M*E)] using he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/FirstFormPairs.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def firstFormPairWeight (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (D A E : Finset ℕ) (m : ℕ) : ℝ :=
  firstFormWeight B L τ C u D m *
    (regularCoefficientWeight B L τ C (∏ p ∈ A, p) *
      arithmeticResidueWeight B L τ C (((∏ p ∈ A, p)*m+1)/(∏ p ∈ D, p)) *
        v (∏ p ∈ A, p) (∏ p ∈ D, p)) *
    (regularCoefficientWeight B L τ C (∏ p ∈ E, p) *
      arithmeticResidueWeight B L τ C (((∏ p ∈ E, p)*m+1)/(∏ p ∈ D, p)) *
        v (∏ p ∈ E, p) (∏ p ∈ D, p))

noncomputable def firstFormPairEnergy (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (J : ℕ → ℂ) (N : ℕ) (D A E : Finset ℕ) : ℝ :=
  ∑ m ∈ range N, firstFormWeight B L τ C u D m *
    (star (firstFormAtom B L τ C v J N D m A) * firstFormAtom B L τ C v J N D m E).re

theorem real_weighted_pair (r s : ℝ) (z w : ℂ) :
    (star ((r : ℂ)*z) * ((s : ℂ)*w)).re = r*s*(star z*w).re := by
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.conj_re, Complex.conj_im]
  ring

theorem firstFormPairEnergy_as_old (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (J : ℕ → ℂ) (N : ℕ) (D A E : Finset ℕ) :
    firstFormPairEnergy B L τ C u v J N D A E =
      ∑ m ∈ divisorEdgeOld (∏ p ∈ A, p) (∏ p ∈ E, p) (∏ p ∈ D, p) N,
        firstFormPairWeight B L τ C u v D A E m *
          (star (J ((∏ p ∈ A, p)*m)) * J ((∏ p ∈ E, p)*m)).re := by
  classical
  unfold firstFormPairEnergy divisorEdgeOld
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  unfold firstFormAtom
  dsimp only
  by_cases ha : (∏ p ∈ A, p)*m < N ∧ (∏ p ∈ D, p) ∣ (∏ p ∈ A, p)*m+1
  · by_cases hb : (∏ p ∈ E, p)*m < N ∧ (∏ p ∈ D, p) ∣ (∏ p ∈ E, p)*m+1
    · rw [ite_eq_left ha,ite_eq_left hb,ite_eq_left ⟨ha.1,hb.1,ha.2,hb.2⟩,real_weighted_pair]
      unfold firstFormPairWeight
      ring
    · have hh : ¬ ((∏ p ∈ A, p)*m < N ∧ (∏ p ∈ E, p)*m < N ∧
        (∏ p ∈ D, p) ∣ (∏ p ∈ A, p)*m+1 ∧ (∏ p ∈ D, p) ∣ (∏ p ∈ E, p)*m+1) :=
        fun h => hb ⟨h.2.1,h.2.2.2⟩
      simp only [ite_eq_right hb,ite_eq_right hh,mul_zero,Complex.zero_re]
  · have hh : ¬ ((∏ p ∈ A, p)*m < N ∧ (∏ p ∈ E, p)*m < N ∧
        (∏ p ∈ D, p) ∣ (∏ p ∈ A, p)*m+1 ∧ (∏ p ∈ D, p) ∣ (∏ p ∈ E, p)*m+1) :=
        fun h => ha ⟨h.1,h.2.2.1⟩
    simp only [ite_eq_right ha,ite_eq_right hh,star_zero,zero_mul,Complex.zero_re,mul_zero]

theorem firstFormOffDiagonal_eq_pairSum (B L : ℕ) (τ C : ℝ) (u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) (J : ℕ → ℂ) (N : ℕ) :
    firstFormOffDiagonal B L τ C u v J N =
      (∑ D ∈ (auxiliaryPrimes B).powerset, ∑ A ∈ (auxiliaryPrimes B).powerset,
        ∑ E ∈ (auxiliaryPrimes B).powerset,
          if A = E then 0 else firstFormPairEnergy B L τ C u v J N D A E)/(N : ℝ) := by
  classical
  unfold firstFormOffDiagonal firstFormPairEnergy
  congr 1
  rw [sum_product]
  apply sum_congr rfl
  intro D _
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  by_cases h : A = E <;> simp only [h,ite_true,ite_false,mul_zero,sum_const_zero]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ArithmeticGraphPair.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def arithmeticGraphPairWeight (B L : ℕ) (τ C : ℝ)
    (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (a b c : ℕ) (j : ℤ) (n : ℕ) : ℝ :=
  (u c * regularCoefficientWeight B L τ C c *
    arithmeticResidueWeight B L τ C (divisorEdgeInverse a b c n)) *
  (regularCoefficientWeight B L τ C a * arithmeticResidueWeight B L τ C (n/b) * v a c) *
  (regularCoefficientWeight B L τ C b *
    arithmeticResidueWeight B L τ C (((n : ℤ)+j).toNat/a) * v b c)

theorem divisorEdge_new_quotients {a b c N : ℕ} {j : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : (a : ℤ)-b = j*c) (hcop : a.Coprime j.natAbs)
    {n : ℕ} (hn : n ∈ divisorEdgeNew a b c N j) :
    (a*divisorEdgeInverse a b c n+1)/c = n/b ∧
      (b*divisorEdgeInverse a b c n+1)/c = ((n : ℤ)+j).toNat/a := by
  obtain ⟨hm,hback⟩ := divisorEdge_inverse_mem ha hc he hcop hn
  obtain ⟨_,_,_,hca,hcb⟩ := mem_filter.mp hm
  constructor
  · calc
      _ = (b*((a*divisorEdgeInverse a b c n+1)/c))/b :=
        (Nat.mul_div_cancel_left _ hb).symm
      _ = n/b := congrArg (fun t => t/b) hback
  · have hend : (n : ℤ)+j = ((a*((b*divisorEdgeInverse a b c n+1)/c) : ℕ) : ℤ) := by
      have h := natural_divisor_edge_endpoints hc hca hcb he
      rwa [hback] at h
    rw [hend,Int.toNat_natCast,Nat.mul_div_cancel_left _ ha]

theorem firstFormPairWeight_graph {B L : ℕ} (τ C : ℝ)
    (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) {D A E : Finset ℕ} {N : ℕ} {j : ℤ}
    (ha : 0 < ∏ p ∈ A, p) (hb : 0 < ∏ p ∈ E, p) (hc : 0 < ∏ p ∈ D, p)
    (he : ((∏ p ∈ A, p : ℕ) : ℤ)-(∏ p ∈ E, p : ℕ) = j*(∏ p ∈ D, p : ℕ))
    (hcop : (∏ p ∈ A, p).Coprime j.natAbs) {n : ℕ}
    (hn : n ∈ divisorEdgeNew (∏ p ∈ A, p) (∏ p ∈ E, p) (∏ p ∈ D, p) N j) :
    firstFormPairWeight B L τ C u v D A E
        (divisorEdgeInverse (∏ p ∈ A, p) (∏ p ∈ E, p) (∏ p ∈ D, p) n) =
      arithmeticGraphPairWeight B L τ C u v
        (∏ p ∈ A, p) (∏ p ∈ E, p) (∏ p ∈ D, p) j n := by
  obtain ⟨hqa,hqb⟩ := divisorEdge_new_quotients ha hb hc he hcop hn
  unfold firstFormPairWeight arithmeticGraphPairWeight firstFormWeight
  rw [hqa,hqb]


theorem firstFormPairEnergy_graph {B L : ℕ} (τ C : ℝ)
    (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) {D A E : Finset ℕ} {j : ℤ}
    (ha : 0 < ∏ p ∈ A, p) (hb : 0 < ∏ p ∈ E, p) (hc : 0 < ∏ p ∈ D, p)
    (he : ((∏ p ∈ A, p : ℕ) : ℤ)-(∏ p ∈ E, p : ℕ) = j*(∏ p ∈ D, p : ℕ))
    (hcop : (∏ p ∈ A, p).Coprime j.natAbs) (N : ℕ) (F : ℕ → ℂ)
    (hFa : ∀ n, F ((∏ p ∈ A, p)*n) = F n)
    (hFb : ∀ n, F ((∏ p ∈ E, p)*n) = F n)
    (hFc : ∀ n, F ((∏ p ∈ D, p)*n) = F n) :
    firstFormPairEnergy B L τ C u v (fun m => F (m+1)) N D A E =
      ∑ n ∈ divisorEdgeNew (∏ p ∈ A, p) (∏ p ∈ E, p) (∏ p ∈ D, p) N j,
        arithmeticGraphPairWeight B L τ C u v
          (∏ p ∈ A, p) (∏ p ∈ E, p) (∏ p ∈ D, p) j n *
          (star (F n) * F ((n : ℤ)+j).toNat).re := by
  rw [firstFormPairEnergy_as_old,
    weighted_divisor_edge_reindex ha hb hc he hcop N
      (firstFormPairWeight B L τ C u v D A E) F hFa hFb hFc]
  apply sum_congr rfl
  intro n hn
  rw [firstFormPairWeight_graph τ C u v ha hb hc he hcop hn]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/TruncatedMajorRegion.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Set Function
open scoped Topology

noncomputable def smallMajorArcRegion (B j : ℕ) (X : ℝ) (Q : ℕ) : Set ℝ :=
  ⋃ r : ℚ, if r.den ≤ Q then rationalArcPiece B j X r else ∅

noncomputable def largeMajorArcRegion (B j : ℕ) (X : ℝ) (Q : ℕ) : Set ℝ :=
  majorArcRegion B j X \ smallMajorArcRegion B j X Q

theorem smallMajorArcRegion_measurable (B j : ℕ) (X : ℝ) (Q : ℕ) :
    MeasurableSet (smallMajorArcRegion B j X Q) := by
  apply MeasurableSet.iUnion
  intro r
  split_ifs
  · exact rationalArcPiece_measurable B j X r
  · exact MeasurableSet.empty

theorem largeMajorArcRegion_measurable (B j : ℕ) (X : ℝ) (Q : ℕ) :
    MeasurableSet (largeMajorArcRegion B j X Q) :=
  (majorArcRegion_measurable B j X).diff (smallMajorArcRegion_measurable B j X Q)

theorem smallMajorArcRegion_subset (B j : ℕ) (X : ℝ) (Q : ℕ) :
    smallMajorArcRegion B j X Q ⊆ majorArcRegion B j X := by
  intro x hx
  obtain ⟨r,hr⟩ := mem_iUnion.mp hx
  split_ifs at hr with hq
  · exact ⟨hr.1,r,hr.2.1,hr.2.2⟩
  · exact hr.elim

theorem largeMajorArcRegion_witness {B j Q : ℕ} {X x : ℝ}
    (hx : x ∈ largeMajorArcRegion B j X Q) :
    ∃ r : ℚ, Q < r.den ∧ (r.den : ℝ) ≤ (B : ℝ)^12 ∧
      |-(j : ℝ)*x-(r : ℝ)| ≤ (B : ℝ)^13/X := by
  obtain ⟨r,hr,hnear⟩ := hx.1.2
  refine ⟨r,?_,hr,hnear⟩
  by_contra h
  have hq : r.den ≤ Q := le_of_not_gt h
  apply hx.2
  apply mem_iUnion.mpr
  exact ⟨r,by rw [ite_eq_left hq]; exact ⟨hx.1.1,hr,hnear⟩⟩

theorem majorArc_truncated_integral (B j Q : ℕ) (X : ℝ)
    {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ x in majorArcRegion B j X, F x) =
      (∫ x in smallMajorArcRegion B j X Q, F x)+
        (∫ x in largeMajorArcRegion B j X Q, F x) := by
  have hI : IntegrableOn F (majorArcRegion B j X) :=
    (hF.intervalIntegrable 0 1).1.mono_set (fun _ hx => hx.1)
  have hsmall := smallMajorArcRegion_subset B j X Q
  have heq : majorArcRegion B j X =
      smallMajorArcRegion B j X Q ∪ largeMajorArcRegion B j X Q := by
    exact (union_sdiff_cancel hsmall).symm
  rw [heq]
  apply setIntegral_union
  · exact disjoint_sdiff_right
  · exact largeMajorArcRegion_measurable B j X Q
  · exact hI.mono_set hsmall
  · exact hI.mono_set sdiff_subset

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SmallMajorArcFiniteSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Set Function Finset
open scoped Topology

theorem smallMajorArc_hasSum :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      ∀ j Q : ℕ, ∀ F : ℝ → ℂ, Continuous F →
      HasSum (fun r : ℚ => if r.den ≤ Q then ∫ x in rationalArcPiece B j X r, F x else 0)
        (∫ x in smallMajorArcRegion B j X Q, F x) := by
  filter_upwards [rationalArcPiece_pairwise] with B hB
  intro X hX hlog j Q F hF
  let S : ℚ → Set ℝ := fun r => if r.den ≤ Q then rationalArcPiece B j X r else ∅
  have hm (r : ℚ) : MeasurableSet (S r) := by
    dsimp [S]
    split_ifs
    · exact rationalArcPiece_measurable B j X r
    · exact MeasurableSet.empty
  have hd : Pairwise (Disjoint on S) := by
    intro r s hrs
    change Disjoint (S r) (S s)
    dsimp [S]
    split_ifs
    · exact hB X hX hlog j hrs
    all_goals simp
  have hi : IntegrableOn F (⋃ r, S r) := by
    apply ((hF.intervalIntegrable (μ := volume) 0 1).1).mono_set
    intro x hx
    obtain ⟨r,hr⟩ := mem_iUnion.mp hx
    dsimp [S] at hr
    split_ifs at hr
    · exact hr.1
    · exact hr.elim
  have h := hasSum_integral_iUnion hm hd hi
  have he : (fun r : ℚ => ∫ x in S r, F x) =
      fun r => if r.den ≤ Q then ∫ x in rationalArcPiece B j X r, F x else 0 := by
    funext r
    dsimp [S]
    split_ifs <;> simp
  rw [he] at h
  exact h

theorem smallMajorArc_finite_sum :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      ∀ j : ℕ, ∀ (_ : NeZero j), ∀ Q : ℕ,
      ∀ F : ℝ → ℂ, Continuous F → Periodic F 1 →
      (∫ x in smallMajorArcRegion B j X Q, F x) =
        ∑ q ∈ positiveDenominators (B^12), if (q : ℕ) ≤ Q then
          ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then
            ∫ x in (h.val : ℝ)/(j*(q : ℕ) : ℕ)-(B : ℝ)^13/(j*X)..
              (h.val : ℝ)/(j*(q : ℕ) : ℕ)+(B : ℝ)^13/(j*X), F x
          else 0 else 0 := by
  filter_upwards [smallMajorArc_hasSum] with B hB
  intro X hX hlog j hj Q F hF hp
  let : NeZero j := hj
  have hh := hB X hX hlog j Q F hF
  rw [← hh.tsum_eq,← (liftedRationalEquiv j).tsum_eq]
  have hs := hh.summable.comp_injective (liftedRationalEquiv j).injective
  dsimp only [Function.comp_def] at hs
  rw [hs.tsum_sigma]
  have heq : (fun q : ℕ+ => ∑' p : (ZMod (q : ℕ))ˣ × (Fin j × ℤ),
      if (liftedRationalEquiv j ⟨q,p⟩).den ≤ Q then
        ∫ x in rationalArcPiece B j X (liftedRationalEquiv j ⟨q,p⟩), F x else 0) =
      (fun q : ℕ+ => if (q : ℝ) ≤ ((B^12 : ℕ) : ℝ) then
        if (q : ℕ) ≤ Q then
          ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then
            ∫ x in (h.val : ℝ)/(j*(q : ℕ) : ℕ)-(B : ℝ)^13/(j*X)..
              (h.val : ℝ)/(j*(q : ℕ) : ℕ)+(B : ℝ)^13/(j*X), F x
          else 0 else 0 else 0) := by
    funext q
    rw [(hs.sigma_factor q).tsum_prod,tsum_fintype]
    have hinner (u : (ZMod (q : ℕ))ˣ) :
        (∑' p : Fin j × ℤ, if (liftedRationalEquiv j ⟨q,u,p⟩).den ≤ Q then
          ∫ x in rationalArcPiece B j X (liftedRationalEquiv j ⟨q,u,p⟩), F x else 0) =
        ∑ t : Fin j, if (q : ℕ) ≤ Q then
          if (q : ℝ) ≤ (B : ℝ)^12 then
            ∫ x in
              ((((u : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+t.val)/j-((B : ℝ)^13/X)/j)..
              ((((u : ZMod (q : ℕ)).val : ℝ)/(q : ℕ)+t.val)/j+((B : ℝ)^13/X)/j), F x
          else 0 else 0 := by
      rw [((hs.sigma_factor q).prod_factor u).tsum_prod,tsum_fintype]
      apply sum_congr rfl
      intro t _
      simp only [liftedRationalEquiv_den]
      by_cases hq : (q : ℕ) ≤ Q
      · simpa only [ite_eq_left hq] using rationalArc_lifted_sum B j hX q u t hF hp
      · simp [hq]
    simp_rw [hinner]
    simp only [Nat.cast_pow]
    have hwidth : ((B : ℝ)^13/X)/j = (B : ℝ)^13/(j*X) := by rw [div_div,mul_comm X]
    by_cases hqQ : (q : ℕ) ≤ Q
    · simp only [ite_eq_left hqQ]
      by_cases hqB : (q : ℝ) ≤ (B : ℝ)^12
      · simp only [ite_eq_left hqB,hwidth]
        exact sum_lifted_locations j (q : ℕ) (fun c =>
          ∫ x in c-(B : ℝ)^13/(j*X)..c+(B : ℝ)^13/(j*X), F x)
      · simp [hqB]
    · simp [hqQ]
  rw [heq,tsum_denominator_cutoff]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LocalArcIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory

theorem local_arc_change_variables {j X : ℝ} (hj : j ≠ 0) (hX : X ≠ 0)
    (c R : ℝ) (F : ℝ → ℂ) :
    (∫ ξ in -R..R, F (c+ξ/(j*X))) =
      ((j*X : ℝ) : ℂ)*(∫ θ in c-R/(j*X)..c+R/(j*X), F θ) := by
  have h := intervalIntegral.integral_comp_add_div (f := F) (a := -R) (b := R)
    (mul_ne_zero hj hX) c
  simpa only [neg_div,← sub_eq_add_neg,Complex.real_smul] using h


theorem local_arc_main_term {j X : ℝ} (hj : j ≠ 0) (hX : X ≠ 0)
    (c R kB B : ℝ) (a : ℂ) (F W : ℝ → ℂ) :
    ((kB*B : ℝ) : ℂ)*
      (∫ θ in c-R/(j*X)..c+R/(j*X),
        F θ*((X : ℂ)*a*W ((θ-c)*(j*X)))) =
      ((kB*B/j : ℝ) : ℂ)*a*
        (∫ ξ in -R..R, F (c+ξ/(j*X))*W ξ) := by
  have he : (fun ξ : ℝ =>
      (fun θ => F θ*((X : ℂ)*a*W ((θ-c)*(j*X)))) (c+ξ/(j*X))) =
      (fun ξ => ((X : ℂ)*a)*(F (c+ξ/(j*X))*W ξ)) := by
    funext ξ
    dsimp only
    have hx : (c+ξ/(j*X)-c)*(j*X) = ξ := by field_simp; ring
    rw [hx]
    ring
  have hc := local_arc_change_variables hj hX c R
    (fun θ => F θ*((X : ℂ)*a*W ((θ-c)*(j*X))))
  rw [he,intervalIntegral.integral_const_mul] at hc
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  push_cast at hc ⊢
  have hs := congrArg (fun z : ℂ => ((kB : ℂ)*B/(j*X))*z) hc
  field_simp at hs ⊢
  linear_combination -hs

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SmallMajorArcRescaling.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Function Finset
open scoped Topology

theorem smallMajorArc_rescaled_integral :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      ∀ j : ℕ, ∀ (_ : NeZero j), ∀ Q : ℕ,
      ∀ F : ℝ → ℂ, Continuous F → Periodic F 1 →
      (∫ x in smallMajorArcRegion B j X Q, F x) =
        (1/((j : ℂ)*X))*
          ∑ q ∈ positiveDenominators (B^12), if (q : ℕ) ≤ Q then
            ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then
              ∫ ξ in -(B : ℝ)^13..(B : ℝ)^13,
                F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))
            else 0 else 0 := by
  filter_upwards [smallMajorArc_finite_sum] with B hB
  intro X hX hlog j hj Q F hF hp
  let : NeZero j := hj
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne j
  have hjC : (j : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne j
  have hXC : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  rw [hB X hX hlog j hj Q F hF hp,mul_sum]
  apply sum_congr rfl
  intro q _
  split_ifs with hq
  · rw [mul_sum]
    apply sum_congr rfl
    intro h _
    split_ifs
    · rw [local_arc_change_variables hjR hX.ne']
      push_cast
      field_simp
    · simp
  · simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RealMajorIntegrals.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Function Finset
open scoped Topology

theorem smallMajorArc_finite_sum_real :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      ∀ j : ℕ, ∀ (_ : NeZero j), ∀ Q : ℕ,
      ∀ U : ℝ → ℝ, Continuous U → Periodic U 1 →
      (∫ x in smallMajorArcRegion B j X Q, U x) =
        ∑ q ∈ positiveDenominators (B^12), if (q : ℕ) ≤ Q then
          ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then
            ∫ x in (h.val : ℝ)/(j*(q : ℕ) : ℕ)-(B : ℝ)^13/(j*X)..
              (h.val : ℝ)/(j*(q : ℕ) : ℕ)+(B : ℝ)^13/(j*X), U x
          else 0 else 0 := by
  filter_upwards [smallMajorArc_finite_sum] with B hB
  intro X hX hlog j hj Q U hU hp
  let : NeZero j := hj
  have hh := hB X hX hlog j hj Q (fun x => (U x : ℂ))
    (Complex.continuous_ofReal.comp hU) (fun x => by simp only [hp x])
  apply Complex.ofReal_injective
  simpa only [integral_complex_ofReal,intervalIntegral.integral_ofReal,
    Complex.ofReal_sum,apply_ite,Complex.ofReal_zero] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RescaledMajorIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Function Finset
open scoped Topology

theorem smoothCoefficientAdditiveSum_continuous (B : ℕ) {a b X : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hX : 0 < X) {w : ℝ → ℝ}
    (hsupp : ∀ s, s ≤ a ∨ b < s → w s = 0) :
    Continuous (fun θ => smoothCoefficientAdditiveSum B X θ w) := by
  have heq : (fun θ => smoothCoefficientAdditiveSum B X θ w) =
      fun θ => ∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,
        (coefficientWeight B n : ℂ)*(w (n/X) : ℂ)*additivePhase ((n : ℝ)*θ) := by
    funext θ
    exact tsum_eq_Ioc_of_scaled_support ha hab hX hsupp _ (by intro n hn; simp [hn])
  rw [heq]
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul (continuous_additivePhase.comp (continuous_const.mul continuous_id))

theorem smoothCoefficientAdditiveSum_periodic (B j : ℕ) (X : ℝ) (w : ℝ → ℝ) :
    Periodic (fun θ => smoothCoefficientAdditiveSum B X (-(j : ℝ)*θ) w) 1 := by
  intro θ
  dsimp only
  have he : -(j : ℝ)*(θ+1) = -(j : ℝ)*θ+(-(j : ℤ) : ℤ) := by push_cast; ring
  rw [he,smoothCoefficientAdditiveSum_add_int]

theorem majorArc_rescaled_integral :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      ∀ j : ℕ, ∀ (_ : NeZero j), ∀ F : ℝ → ℂ, Continuous F → Periodic F 1 →
      (∫ x in majorArcRegion B j X, F x) =
        (1/((j : ℂ)*X))*
          ∑ q ∈ positiveDenominators (B^12), ∑ h : ZMod (j*(q : ℕ)),
            if h.val.Coprime (q : ℕ) then
              ∫ ξ in -(B : ℝ)^13..(B : ℝ)^13,
                F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))
            else 0 := by
  filter_upwards [majorArc_finite_sum] with B hB
  intro X hX hlog j hj F hF hp
  let : NeZero j := hj
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne j
  have hjC : (j : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne j
  have hXC : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  rw [hB X hX hlog j hj F hF hp,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  split_ifs with hh
  · rw [local_arc_change_variables hjR hX.ne']
    push_cast
    field_simp
  · simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/MajorArcApproximation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory Function Finset
open scoped Topology

noncomputable def majorArcModel (B j : ℕ) [NeZero j] (X : ℝ) (F W : ℝ → ℂ) (a : ℕ+ → ℂ) : ℂ :=
  (1/(j : ℂ))*∑ q ∈ positiveDenominators (B^12), ∑ h : ZMod (j*(q : ℕ)),
    if h.val.Coprime (q : ℕ) then a q*
      ∫ ξ in -(B : ℝ)^13..(B : ℝ)^13,
        F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*W ξ
    else 0

theorem majorArc_uniform_approximation :
    ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X → (9/10 : ℝ)*B ≤ Real.log X →
      ∀ j : ℕ, ∀ (_ : NeZero j), ∀ F G W : ℝ → ℂ,
      Continuous F → Continuous G → Continuous W → Periodic (fun x => F x*G x) 1 →
      ∀ a : ℕ+ → ℂ, ∀ L E : ℝ, 0 ≤ L → 0 ≤ E → (∀ x, ‖F x‖ ≤ L) →
      (∀ q ∈ positiveDenominators (B^12), ∀ h : ZMod (j*(q : ℕ)),
        h.val.Coprime (q : ℕ) → ∀ ξ : ℝ, |ξ| ≤ (B : ℝ)^13 →
        ‖G ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))-(X : ℂ)*a q*W ξ‖ ≤ E) →
      ‖(∫ x in majorArcRegion B j X, F x*G x)-majorArcModel B j X F W a‖ ≤
        (B : ℝ)^12*((B : ℝ)^12+1)*(2*(B : ℝ)^13)*L*E/X := by
  filter_upwards [majorArc_rescaled_integral] with B hB
  intro X hX hlog j hj F G W hF hG hW hp a L E hL hE hFb herror
  let : NeZero j := hj
  let A : (q : ℕ+) → ZMod (j*(q : ℕ)) → ℂ := fun q h =>
    ∫ ξ in -(B : ℝ)^13..(B : ℝ)^13,
      F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*
        G ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))
  let C : (q : ℕ+) → ZMod (j*(q : ℕ)) → ℂ := fun q h => (X : ℂ)*a q*
    ∫ ξ in -(B : ℝ)^13..(B : ℝ)^13,
      F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*W ξ
  have hR : 0 ≤ (B : ℝ)^13 := pow_nonneg (Nat.cast_nonneg B) _
  have hs := reducedArc_sum_error (B^12) j A C (E := (2*(B : ℝ)^13)*L*E)
    (by positivity) (by
      intro q hq h hh
      have hθ : Continuous (fun ξ : ℝ => (h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X)) :=
        continuous_const.add (continuous_id.div_const _)
      have hi := weighted_interval_error (a := -(B : ℝ)^13) (b := (B : ℝ)^13)
        (by linarith) hL (hF.comp hθ) (hG.comp hθ) (continuous_const.mul hW)
        (fun ξ _ => hFb _) (fun ξ hξ => herror q hq h hh ξ (abs_le.mpr hξ))
      dsimp only [Function.comp_def,Pi.mul_apply] at hi
      have heq : (fun ξ : ℝ => F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*
          ((X : ℂ)*a q*W ξ)) = fun ξ => ((X : ℂ)*a q)*
            (F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*W ξ) := by
        funext ξ
        ring
      rw [heq,intervalIntegral.integral_const_mul] at hi
      simpa only [A,C,sub_neg_eq_add,← two_mul] using hi)
  have hjC : (j : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne j
  have hXC : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne j
  have hmodel : (1/((j : ℂ)*X))*(∑ q ∈ positiveDenominators (B^12),
      ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then C q h else 0) =
      majorArcModel B j X F W a := by
    unfold majorArcModel
    simp only [mul_sum]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro h _
    split_ifs
    · dsimp [C]
      field_simp
    · simp
  rw [hB X hX hlog j hj (fun x => F x*G x) (hF.mul hG) hp,← hmodel]
  change ‖(1/((j : ℂ)*X))*(∑ q ∈ positiveDenominators (B^12),
      ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then A q h else 0)-_‖ ≤ _
  rw [← mul_sub,norm_mul,norm_div,norm_one,norm_mul,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1/((j : ℝ)*X))).trans_eq ?_
  push_cast
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/ProjectedMajorIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

theorem projected_residue_integral {j q : ℕ} [NeZero j] [NeZero q] [NeZero (j*q)]
    (L U : ℝ) (W A B : ℝ → ℂ) :
    ((μ q : ℂ)/(q.totient : ℂ))*(∑ h : ZMod (j*q), if h.val.Coprime q then
      ∫ ξ in L..U, W ξ*
        ((ramanujanSum (j*q) h/((j*q).totient : ℂ))*A ξ)*
        ((ramanujanSum (j*q) (-h)/((j*q).totient : ℂ))*B ξ) else 0) =
      (((j : ℝ)/j.totient*singularSeriesCoefficient j q : ℝ) : ℂ)*
        ∫ ξ in L..U, W ξ*A ξ*B ξ := by
  classical
  let I : ℂ := ∫ ξ in L..U, W ξ*A ξ*B ξ
  have hi (h : ZMod (j*q)) :
      (∫ ξ in L..U, W ξ*((ramanujanSum (j*q) h/((j*q).totient : ℂ))*A ξ)*
        ((ramanujanSum (j*q) (-h)/((j*q).totient : ℂ))*B ξ)) =
        ((ramanujanSum (j*q) h/((j*q).totient : ℂ))*I)*
          ((ramanujanSum (j*q) (-h)/((j*q).totient : ℂ))*1) := by
    have he : (fun ξ => W ξ*((ramanujanSum (j*q) h/((j*q).totient : ℂ))*A ξ)*
        ((ramanujanSum (j*q) (-h)/((j*q).totient : ℂ))*B ξ)) =
        fun ξ => ((ramanujanSum (j*q) h/((j*q).totient : ℂ))*
          (ramanujanSum (j*q) (-h)/((j*q).totient : ℂ)))*(W ξ*A ξ*B ξ) := by
      funext ξ
      ring
    rw [he,intervalIntegral.integral_const_mul]
    dsimp [I]
    ring
  simp_rw [hi]
  simpa only [mul_one,I] using projected_residue_kernel (j := j) (q := q) I 1

theorem projected_major_integral (j Q : ℕ) [NeZero j] (L U : ℝ) (W A B : ℝ → ℂ) :
    (∑ q ∈ positiveDenominators Q, ((μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))*
      (∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then
        ∫ ξ in L..U, W ξ*
          ((ramanujanSum (j*(q : ℕ)) h/((j*(q : ℕ)).totient : ℂ))*A ξ)*
          ((ramanujanSum (j*(q : ℕ)) (-h)/((j*(q : ℕ)).totient : ℂ))*B ξ)
      else 0)) =
      (((j : ℝ)/j.totient*(∑ q ∈ positiveDenominators Q,
        singularSeriesCoefficient j (q : ℕ)) : ℝ) : ℂ)*
          ∫ ξ in L..U, W ξ*A ξ*B ξ := by
  simp_rw [projected_residue_integral]
  push_cast
  rw [mul_sum,sum_mul]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SingularSeriesTruncation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open scoped ArithmeticFunction.Moebius

theorem sum_positiveDenominators {E : Type*} [AddCommMonoid E] (Q : ℕ)
    (f : ℕ → E) (hf : f 0 = 0) :
    (∑ q ∈ positiveDenominators Q, f (q : ℕ)) = ∑ q ∈ range (Q+1), f q := by
  classical
  calc
    _ = ∑ q ∈ (range (Q+1)).filter (fun n => 0 < n), f q :=
      sum_subtype_eq_sum_filter f
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro n hn hnnot
      have hn0 : n = 0 := by
        have hnp : ¬ 0 < n := fun hpos => hnnot (mem_filter.mpr ⟨hn,hpos⟩)
        omega
      simpa only [hn0] using hf

theorem singularSeries_positive_truncation_error
    (hMP : PublishedInputs.PrimeProductMertensInput) (j Q : ℕ) :
    |((j : ℝ)/j.totient)*(∑ q ∈ positiveDenominators Q, singularSeriesCoefficient j (q : ℕ))-
      singularSeries j| ≤ ((j : ℝ)/j.totient)*singularSeriesTail (Q+1) := by
  rw [sum_positiveDenominators Q _ (by simp [singularSeriesCoefficient])]
  unfold singularSeries
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j : ℝ)/j.totient)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := singularSeries_tail_bound hMP j (Q+1)
  simpa only [Real.norm_eq_abs,abs_sub_comm] using h

theorem projected_major_integral_error (hMP : PublishedInputs.PrimeProductMertensInput)
    (j Q : ℕ) [NeZero j] (L U : ℝ) (W A B : ℝ → ℂ) :
    ‖(∑ q ∈ positiveDenominators Q, ((μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))*
      (∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then
        ∫ ξ in L..U, W ξ*
          ((ramanujanSum (j*(q : ℕ)) h/((j*(q : ℕ)).totient : ℂ))*A ξ)*
          ((ramanujanSum (j*(q : ℕ)) (-h)/((j*(q : ℕ)).totient : ℂ))*B ξ)
      else 0))-(singularSeries j : ℂ)*(∫ ξ in L..U, W ξ*A ξ*B ξ)‖ ≤
      ((j : ℝ)/j.totient)*singularSeriesTail (Q+1)*‖∫ ξ in L..U, W ξ*A ξ*B ξ‖ := by
  rw [projected_major_integral,← sub_mul,norm_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (singularSeries_positive_truncation_error hMP j Q)
    (norm_nonneg _)

end JointDickman

end OAI

end
