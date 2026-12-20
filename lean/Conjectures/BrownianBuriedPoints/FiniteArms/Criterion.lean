import Conjectures.BrownianBuriedPoints.FiniteArms.Trials

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

namespace Cuts
variable {ι : Type} (p : ι → ℂ →L[ℝ] ℝ)
  {c ε a b d : ℝ} {f g : Ω} {P : Measure F} [IsProbabilityMeasure P]
lemma bonferroni {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {ι : Type} (s : Finset ι) (A : ι → Set α) {r u : ℝ} (hu : 0 ≤ u)
    (hm : ∀ i ∈ s, MeasurableSet (A i)) (hl : ∀ i ∈ s, r ≤ μ.real (A i))
    (hu' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ.real (A i ∩ A j) ≤ u) :
    (s.card:ℝ)*r - (s.card:ℝ)^2*u ≤ μ.real (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hm hl hu'
    have h := ih hm.2 hl.2 (fun j hj => (hu'.2 j hj).2)
    have h1 : μ.real ((⋃ j ∈ s, A j) ∩ A i) ≤ (s.card:ℝ)*u := by
      simp only [iUnion_inter]
      refine (measureReal_biUnion_finset_le s (fun j => A j ∩ A i)).trans ?_
      simpa using Finset.sum_le_sum (s := s) (g := fun _ => u)
        (fun j hj => (hu'.2 j hj).1 (by rintro rfl; contradiction))
    rw [Finset.set_biUnion_insert,union_comm,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have h2 := measureReal_union_add_inter (μ := μ) (s := ⋃ j ∈ s, A j) hm.1 (measure_ne_top _ _) (measure_ne_top _ _)
    nlinarith [hl.1,mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hu]

variable [Fintype ι]

lemma recurrence (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {N : ℕ} (hn : 0 < N) (hd : 0 < d) (hnd : (N:ℝ)*d ≤ 1/2)
    (hc : 0 < c) (hcd : 3*c ≤ Real.sqrt d) (he : 0 < ε) :
    let μ := P.prod P
    let q := μ.real (near p c ε)
    N * (chance p μ c * q) - (N:ℝ)^2*q^2 ≤ μ.real (near p c (ε/2)) := by
  let μ := P.prod P
  let a (i : ℕ) := 1/4 + i*d
  let A (i : ℕ) := near p c (ε/2) ∩ box (a i) d ⁻¹' near p c ε
  have ha (i) : 1/4 ≤ a i := le_add_of_nonneg_right (by positivity)
  have hb (i) (hi : i ∈ Finset.range N) : a i + d ≤ 3/4 := by
    have h : (i:ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hi
    unfold a
    nlinarith
  have hd' : d ≤ 1/2 := by nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hn]
  have hpair (i j : ℕ) (hij : i < j) :
      μ.real (A i ∩ A j) ≤ (μ.real (near p c ε))^2 := by
    have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have h : a i+d ≤ a j := by unfold a; nlinarith
    exact (measureReal_mono (inter_subset_inter inter_subset_right inter_subset_right)).trans_eq
      (box_indep p hB (by linarith [ha i]) hd h c ε)
  have hu (i : ℕ) (_ : i ∈ Finset.range N) (j : ℕ) (_ : j ∈ Finset.range N) (hij : i ≠ j) :
      μ.real (A i ∩ A j) ≤ (μ.real (near p c ε))^2 := by
    rcases hij.lt_or_gt with h|h
    · exact hpair _ _ h
    rw [inter_comm]; exact hpair _ _ h
  have h := bonferroni μ (Finset.range N) A (r := chance p μ c * μ.real (near p c ε))
    (u := (μ.real (near p c ε))^2) (sq_nonneg _)
    (fun i _ => (near_meas p _ _).inter (box_meas p hB _ _ _ hd))
    (fun i hi => grow p hB (ha i) hd hd' (hb i hi) hc hcd he)
    hu
  rw [Finset.card_range] at h
  refine h.trans ?_
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact iUnion₂_subset fun _ _ => inter_subset_left

theorem criterion [Nonempty ι] (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {N : ℕ} (hn : 0 < N) (hd : 0 < d) (hnd : (N:ℝ)*d ≤ 1/2)
    (hc : 0 < c) (hcd : 3*c ≤ Real.sqrt d)
    (h : 1 < N * chance p (P.prod P) c) :
    ∃ v : ℕ → ℝ, ok (P.prod P) v := by
  let μ := P.prod P
  have hb := hB.toIsPreBrownianReal
  have hp : 0 < chance p μ c := pos_of_mul_pos_right (zero_lt_one.trans h) (by positivity)
  have pos (ε) (he : 0 < ε) (hq : 0 < μ.real (near p c ε)) :
      0 < μ.real (near p c (ε/2)) :=
    lt_of_lt_of_le (mul_pos hp hq) ((grow p hb (a := 1/4) le_rfl hd
      (by nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hn])
      (by nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hn]) hc hcd he).trans
        (measureReal_mono inter_subset_left))
  have hq (n : ℕ) : 0 < μ.real (near p c (ρ n)) := by
    induction n with
    | zero =>
      rw [show ρ 0 = 1/2/2 by norm_num [ρ]]
      exact pos _ (by norm_num) (pos _ zero_lt_one (hp.trans_le (seed p hb hc)))
    | succ n ih => rw [rho_succ]; exact pos _ (rho_pos _) ih
  have lb (n : ℕ) : N * chance p μ c - 1 ≤ (N:ℝ)^2 * μ.real (near p c (ρ n)) := by
    have hi := recurrence p hb hn hd hnd hc hcd (rho_pos n)
    have hu := measureReal_mono (μ := μ) (near_mono p c (half_le_self (rho_pos n).le))
    apply le_of_mul_le_mul_right _ (hq n)
    dsimp only at hi
    change N * (chance p μ c * μ.real _) - _ ≤ μ.real _ at hi
    linarith only [hi,hu]
  let S (n : ℕ) := near p c (ρ n)
  have ht := tendsto_measure_iInter_atTop (μ := μ) (s := S)
    (fun _ => (near_meas p _ _).nullMeasurableSet) ((near_mono p c).comp_antitone rho_anti.antitone)
    ⟨0,measure_ne_top _ _⟩
  have ht' := ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).const_mul ((N:ℝ)^2)
  have hh : 0 < (N:ℝ)^2 * μ.real (⋂ n, S n) :=
    (sub_pos.mpr h).trans_le (ge_of_tendsto' ht' lb)
  have hm := pos_of_mul_pos_right hh (sq_nonneg _)
  apply of_local_cut hB
  exact lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp hm).1
    (measure_mono (fun _ h' => intersection p hc h'))

end Cuts

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
