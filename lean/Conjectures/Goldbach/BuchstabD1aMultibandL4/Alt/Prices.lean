import Conjectures.Goldbach.BuchstabD1aMultibandL4.Alt.Expansion
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Prices
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.InputBridge

/- Adapted from BuchstabD1aMultibandL2c/HybridMark, Low/Routing,
   Low/Prices and InputBridge, Goldbach-Proofs contributors, Apache-2.0.
   The extra rows need the full prime interval only. -/
noncomputable section
namespace L4Alt
open L2cCurve
open Finset Filter WangSieve Dyadic2k.RI L2cAlt Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Bounded Length liftSeed block_half rough_cut)
open WangS7 (hybridShape FourChoice FlexSplit hbMax)
open ChenMass.Pack.Hybrid (Fits allFits take6 take8 raw_fixed block_cost)

variable {N k D R J : ℕ} {l : Box} {L : List (Finset ℕ)} {g H ν η e : ℝ}
  {u : Bool} {a : Weight}

open Dyadic2k.RI (oddTotientMass)

theorem extra_support (hN : 1 < N) (hu : N ≤ 2^k)
    (ha : Admissible l) (hf : Fine l) (hlevel : g + center l ≤ 0.58249)
    (ht : MarkFit N L l) (hs : Seed η N a) (u : Bool) :
    WangSieve.Supported (hbMax k) (lineW N η g u L a) := by
  have hn : Near Prod.snd l l := by
    have hw := ha.2.2
    clear ha hf hlevel ht
    induction l with
    | nil => exact .nil
    | cons w t ih =>
      refine .cons ⟨by linarith [(hw w List.mem_cons_self).2.1],by linarith⟩
        (ih fun x hx => hw _ (List.mem_cons_of_mem _ hx))
  have hm : (l.map Prod.snd).sum + 1/100000 + (g+0.000002) ≤ WangS7.limit := by
    have h := mass_near hn hf ha.2.1
    unfold WangS1.Split.mass at h
    unfold WangS7.limit
    linarith only [h,hlevel]
  intro n hn'
  by_contra ht'
  obtain ⟨ho,hsize⟩ := whole_support hN ht hs (cutR g) (g+0.000002) u n ht'
  refine hn' ⟨ho,Nat.le_floor (hsize.trans ?_)⟩
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le : (1:ℝ) ≤ N) hm).trans
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num [WangS7.limit]))

theorem extra_split (leaf : Slice l g u false)
    (hη : 0 < η) (hη' : η < cutR g)
    (hN : 1 < N) (hev : Even N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    (hD : 2 ≤ ⌊(N:ℝ)^(g+0.000002)⌋₊)
    (hr : ∀ p : ℕ, (N:ℝ)^η < p → p ∉ r3Primes (2^k))
    (hR : ⌈1/(η/2)⌉₊ ≤ R) (hk : (R+2)*200000 ≤ k)
    (hJ : 4*(R+5)+3 ≤ J)
    (hcost : 4 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (ht : MarkFit N L l) (_hd : L.Pairwise Disjoint) (hs : Seed η N a) :
    FlexSplit (FourChoice hybridShape) J k (↑(lineW N η g u L a) : ℕ → ℝ) := by
  have hz : cutR g ≤ 7/100 := min_le_left _ _
  have hp (p : ℕ) (hm : p ∈ band η (cutR g) N) : ((2^k:ℕ) : ℝ)^(η/2) ≤ p :=
    (block_half hN hl hη.le).trans (band_mem.mp hm).2.2.2.1.le
  have hr' (p : ℕ) (hm : p ∈ band η (cutR g) N) : p ∉ r3Primes (2^k) :=
    hr p (band_mem.mp hm).2.2.2.1
  have hdis := marks_disjoint hN hev leaf.adm ht (hη'.le.trans hz)
  have hrm (p : ℕ) (hm : p ∈ tagUnion L) : p ∉ r3Primes (2^k) := by
    apply hr p
    by_contra! h
    obtain ⟨h₁,h₂,h₃⟩ := tagUnion_prime ht p hm
    exact disjoint_left.mp hdis hm (primeSet_mem.mpr ⟨h₁,h₂,h₃,h⟩)
  let s := (L.map BB.Mark.tags).prod * a
  rw [lineW,mul_left_comm,← mul_assoc]
  intro ν hν hν'
  have f := line_frame hN hu leaf.pos leaf.cap hD η ν
  obtain ⟨ms,hn,heq⟩ := marked_entries hu leaf.adm.2.2 ht hrm
  have pos : Positioned k g s u := by
    refine ⟨l,g+center l+0.00007,ms,a,leaf.adm,leaf.fine,hn,leaf.mode.fit,
      leaf.mode.base,leaf.mode.top,by ring,lift_bound hs.bounded,seed_length hu hs,?_⟩
    rw [heq,show s = a * (L.map BB.Mark.tags).prod from mul_comm _ _,lift_mul]
  exact extra_marked_raw f pos leaf.pos hν hν' hk (half_pos hη) hR hp hr' hJ hcost

def Special : Prop :=
  Goldbach.Dyadic2k.HighModulus.DirichletGRH → ∀ {l : Box} {g η e : ℝ} {u : Bool},
    Slice l g u false →
    0 < η → η < min (cutR g) (1/10^10) → 0 < e →
    ∀ᶠ N : ℕ in atTop, Even N → ∀ L : List (Finset ℕ),
      MarkFit N L l → L.Pairwise Disjoint → ∀ a : Weight, Seed η N a →
        let w := lineW N η g u L a
        |FIGold.upperSum N w - (N:ℝ) * oddTotientMass (WangS7.hbMax (Nat.clog 2 N)) w| ≤
          e * base N

theorem special : Special := by
  intro hgrh l g η e u leaf hη hη' he
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  have hd : 0 < g+0.000002 := by linarith only [leaf.pos]
  filter_upwards [eventually_gt_atTop 1,(floor_power_tendsto hd).eventually_ge_atTop 2,
    FIGold.upper_clog_tendsto.eventually hcost,
    FIGold.upper_clog_tendsto.eventually (line_rough hη),
    FIGold.upper_clog_tendsto.eventually_ge_atTop ((R+2)*200000),
    FIGold.upper_clog_tendsto.eventually (WangS7.hybrid_lower hgrh (J+12) e he)]
      with N hN hD hc hr hk hlow hev L ht hdis a hs
  obtain ⟨hl,hu⟩ := FIGold.upper_clog_bounds hN
  have hlevel : g + center l ≤ 0.58249 := by linarith only [leaf.mode.top]
  have hz := lt_min_iff.mp hη' |>.1
  refine line_two_sided hlow hev hl hu (extra_support hN hu leaf.adm leaf.fine hlevel ht hs u)
    (whole_coprime ht hs _ _ _) (whole_bound hN hev leaf.adm ht hdis hs hz.le
      (min_le_left _ _) _ _ ) ?_
  exact extra_split leaf hη hz hN hev hl hu hD (hr N hN hl) (le_refl R) hk (by omega)
    (hc.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by omega)))
    ht hdis hs

end L4Alt
end

noncomputable section
namespace L4Alt
open L2cCurve
open Finset Filter WangSieve L2cAlt Goldbach.Dyadic2k.HighModulus
open L2c07.Ordered (T P)
open scoped Classical
variable {l : Box} {z θ g : ℝ} {u : Bool}

theorem extra_dist (hgrh : DirichletGRH) (h : Slice l g u false) :
    Dist primeInputs (T l) (P l) 1 (cutR g) (g+0.000002) u := by
  have hz : cutR g ≤ 7/100 := min_le_left _ _
  have hs := (upper_total h.adm h.fine).2
  apply full_dist (D:=fun N => WangS7.hbMax (Nat.clog 2 N)) h.adm hz
  · intro N hN
    have hc : amount l (g+0.000002) ≤ WangS7.limit := by
      unfold amount WangS7.limit
      linarith only [h.mode.top,hs]
    apply Nat.floor_mono
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hc).trans
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (FIGold.upper_clog_bounds hN).2)
        (by norm_num [WangS7.limit]))
  exact fun _ hη hη' _ he => special hgrh h hη hη' he

open L2c07.Ordered (P_nn vol_nn)
theorem extra_cap (h : Slice l g u false) (hu : u = false) :
    amount l (25/1000) ≤ 0.4949 := by
  have he : g + center l ≤ 0.595 := by
    linarith only [h.mode.top]
  unfold amount
  linarith only [he,h.lower hu,(upper_total h.adm h.fine).2]

theorem extra_price (hgrh : DirichletGRH) (h : Slice l g u false) :
    Estimate primeInputs (T l) 1 (vol l) g u := by
  have hv : ValidR g u :=
    ⟨h.pos,by linarith only [h.cap],fun hu => by linarith only [h.lower hu]⟩
  have hg : g < g+0.000002 := by linarith
  have hn : 0 ≤ vol l := vol_nn h.adm.2.2
  obtain ⟨hp,hc,hr⟩ := priced_limits h.adm
  have aux (hu : u = false) := low_dists (u:=true) hgrh h.adm
    (by norm_num : (6:ℝ)/1000 ≤ 7/100) (extra_cap h hu)
  exact transfer hv hg zero_le_one hp hn
    (priced_ready l (fun _ => Subset.rfl) (Eventually.of_forall (P_nn l)))
    (extra_dist hgrh h) (fun hu => (aux hu).1)

open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
theorem extra_input (hgrh : DirichletGRH) (l : Box) (g : ℝ) (up mix : Bool)
    (h : Slice l g up mix) :
    Bound L2c07.Ordered.count l up (localFee l g suzukiLowerSieveAmplitude
      suzukiProposition118SourceTMinus suzukiProposition118SourceTPlus up mix * vol l) := by
  have hh := h.mode.pure
  subst mix
  intro ε he
  filter_upwards [extra_price hgrh h ε he] with N hN hev
  rw [count_eq hev]
  specialize hN hev
  rw [one_mul,mul_comm (vol l)] at hN
  exact hN

end L4Alt
end
