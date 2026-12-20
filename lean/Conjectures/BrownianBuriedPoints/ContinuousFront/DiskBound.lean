import Conjectures.BrownianBuriedPoints.ContinuousFront.DiskTest

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {P : Measure F} [IsProbabilityMeasure P]
  {ι : Type} [Fintype ι] {p b m N ε s : ℝ} {z : ℂ} {d : ι → ℝ} {i : ι}
  {f g v : Ω} {n : ℕ}

lemma all_seen (hn : n < Fintype.card ι) {Z : ι → Ω → ℝ} (hs : ∀ i, Z i v ≤ s) :
    arrival Z n v ≤ s := by
  apply (arrival_le hn).mpr
  have he : checked Z v s = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => mem_checked.mpr (hs i))
  rwa [he,Finset.card_univ]

lemma end_before (hn : n < Fintype.card ι) (hv : v ∈ probeEnd z b m ε N d) :
    arrival (probe z ε N d) n v < N := by
  obtain ⟨_,_,hs,hh,_⟩ := hv
  exact (all_seen hn hh).trans_lt hs

lemma later_disk (hN : 0 ≤ N) (hn : n+1 < Fintype.card ι)
    (hs : arrival (probe z ε N d) (n+1) v < N)
    (hi : probe z ε N d i v = arrival (probe z ε N d) n v) :
    ∃ j ≠ i, dist (X v (arrival (probe z ε N d) (n+1) v)) (z - d j) ≤ ε*d j := by
  let Z := probe z ε N d
  by_contra! he
  have hne (j : ι) (hj : Z j v = arrival Z (n+1) v) : j = i := by
    by_contra h'
    have hhit := probe_hit hN (hj.trans_lt hs)
    rw [← show Z j v = probe z ε N d j v from rfl,hj] at hhit
    exact (he j h').not_ge hhit
  obtain ⟨j,hj,_⟩ := arrival_exists hn Z v
  have ht : arrival Z n v = arrival Z (n+1) v :=
    hi.symm.trans ((congrArg (fun j => Z j v) (hne _ hj).symm).trans hj)
  exact (arrival_strict hn (fun j k hj' hk' =>
    (hne j (hj'.trans ht)).trans (hne k (hk'.trans ht)).symm)).ne ht

set_option maxHeartbeats 600000 in
lemma interrupted (hN : 0 ≤ N) (hε : ε ≤ 1/8) (hm : 0 < m) (hd : ∀ i, m ≤ d i)
    (hb : z.re < b) (hn : n+1 < Fintype.card ι)
    (hi : probe z ε N d i f = arrival (probe z ε N d) n f)
    (hg : X g 0 = 0)
    (hgood : g ∈ interrupts z ε d i (X f (arrival (probe z ε N d) n f))) :
    spliceAt (arrival (probe z ε N d) n) f g ∉
      canReach (arrival (probe z ε N d) (n+1)) (probeEnd z b m ε N d) := by
  let Z := probe z ε N d
  let σ := arrival Z n
  let τ := arrival Z (n+1)
  let w := spliceAt σ f g
  have hp := probe_past z ε hN d
  have hs : Past σ univ := arrival_past hp (Nat.lt_of_succ_lt hn)
  have ht : Past τ univ := arrival_past hp hn
  have hw : σ w = σ f := (hs.prefix_eq f g).1
  have hw' : σ f ≤ τ w := hw.symm.trans_le (arrival_mono (Nat.le_succ n) hn)
  rintro ⟨v,hv,he⟩
  have heτ : τ v = τ w := (ht.same he).1
  have hσ : EqOn (X f) (X v) (Icc 0 (σ f)) :=
    (hs.before f g).trans (he.mono (Icc_subset_Icc_right hw'))
  have heσ : σ v = σ f := (hs.same hσ).1
  have hi' : Z i v = σ v := ((hp i).same (hσ.mono (Icc_subset_Icc_right hi.le))).1.trans
    (hi.trans heσ.symm)
  have hseg (r : ℝ) (hr : 0 ≤ r) (hr' : σ f + r ≤ τ v) :
      X v (σ f + r) = X f (σ f) + X g r :=
    (he ⟨add_nonneg (hs.1 f) hr,hr'.trans_eq heτ⟩).symm.trans (hs.after f hg hr)
  obtain ⟨t,ht',hmiss,y,hy,hfence⟩ := hgood
  have hlate : σ f + t < τ v := by
    by_contra! hle
    obtain ⟨j,hj,hj'⟩ := later_disk hN hn (end_before hn hv) hi'
    have h0 : 0 ≤ τ v - σ f := sub_nonneg.mpr (hw'.trans_eq heτ.symm)
    have h₁ := hmiss (τ v - σ f) ⟨h0,by linarith⟩ j hj
    have he' := hseg _ h0 (by rw [add_sub_cancel])
    rw [add_sub_cancel] at he'
    exact h₁.not_ge (he' ▸ hj')
  obtain ⟨s,hs₀,_,hseen,hnear,hfront⟩ := hv
  have hτs : τ v ≤ s := all_seen hn hseen
  have hbs : z.re - m/8 < b := by linarith
  apply hfront.not_ge
  refine le_of_active hs₀ hbs (activates hbs hs₀ Subset.rfl
    ⟨_,gap_small hε hm (hd i) hy hnear,hfence⟩ ?_)
  rintro _ ⟨r,hr,rfl⟩
  have hle := (add_le_add_right hr.2 (σ f)).trans hlate.le
  refine ⟨σ f + r,⟨add_nonneg (hs.1 f) hr.1,hle.trans hτs⟩,?_⟩
  dsimp only
  rw [hseg _ hr.1 hle,add_sub_cancel]

lemma disk_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hN : 0 ≤ N) (hε : ε ≤ 1/8) (hm : 0 < m) (hd : ∀ i, m ≤ d i)
    (hb : z.re < b) (hc : diskChance (P.prod P) p ε d)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : n < Fintype.card ι) :
    (P.prod P).real (probeEnd z b m ε N d) ≤ (1-p)^n := by
  have hz := probe_past z ε hN d
  refine eliminates.total ?_ hB hz hp hp' hn (probeEnd_meas z b m ε hN d)
  intro k hk f hf
  obtain ⟨v,hv,he⟩ := hf
  have hk' := Nat.lt_of_succ_lt hk
  obtain ⟨i,hi,_⟩ := arrival_exists hk' (probe z ε N d) f
  have hle := hi.trans_lt ((arrival_same hz hk' he).symm.trans_lt (end_before hk' hv))
  have hhit := probe_hit hN hle
  rw [hi] at hhit
  refine (hc z i _ hhit).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg hgood
  exact interrupted hN hε hm hd hb hk hi hg hgood

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
