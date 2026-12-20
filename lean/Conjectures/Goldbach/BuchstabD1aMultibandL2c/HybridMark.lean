import Conjectures.Goldbach.BuchstabD1aMultibandL2c.MarkedExpansion
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Prefix
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Take6
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Take8

/- The hybrid split is uniform over all prime subsets of the windows.
   Adapted from BuchstabD1aMultibandL1/Flex.lean, tazocin and Goldbach-Proofs
   contributors, Apache-2.0. -/
noncomputable section
namespace L2cCurve
open Finset Filter WangSieve Dyadic2k.RI L2cAlt Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Bounded Length liftSeed block_half rough_cut)
open WangS7 (hybridShape FourChoice FlexSplit hbMax)
open ChenMass.Pack.Hybrid (Fits allFits take6 take8 raw_fixed block_cost)

variable {N k D R J : ℕ} {l : Box} {L : List (Finset ℕ)} {g H ν η e : ℝ}
  {u : Bool} {a : Weight}

theorem line_frame (hN : 1 < N) (hu : N ≤ 2^k) (hg : 0 < g) (hc : g ≤ 0.56)
    (hd : 2 ≤ ⌊(N:ℝ)^(g+0.000002)⌋₊) (η ν : ℝ) :
    ChenMass.Pack.Ready (cutR g) 0 (g+0.000002) ν k ⌊(N:ℝ)^(g+0.000002)⌋₊
      (band η (cutR g) N) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hm : (N:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have hle {x : ℝ} (hx : x ≤ 1) : (N:ℝ)^x ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le h1 hx).trans_eq (Real.rpow_one _)
  have hz : 0 ≤ cutR g := le_min (by norm_num) (by positivity)
  have hz' : cutR g ≤ 7/100 := min_le_left _ _
  refine ⟨⟨hz,by positivity,by norm_num,by linarith,fun _ _ => Or.inl (Or.inl (by linarith))⟩,
    hd,?_,?_,fun _ hp => (band_mem.mp hp).1,?_,?_⟩
  · exact (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(g+0.000002))).trans
      (Real.rpow_le_rpow (by positivity) hm (by positivity))
  · exact (Nat.floor_le_of_le (hle (show g+0.000002 ≤ 1 by linarith))).trans hu
  · intro p hp
    exact (band_mem.mp hp).2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hm hz)
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp
    ((band_mem.mp hp).2.2.2.2.trans (hle (by linarith)))).trans hu

theorem line_support (hN : 1 < N) (hu : N ≤ 2^k)
    (ha : Admissible l) (hf : Fine l) (hlevel : g + center l ≤ 0.578)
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

theorem line_rough (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 1 < N → 2^k ≤ 2*N →
      ∀ p : ℕ, (N:ℝ)^η < p → p ∉ r3Primes (2^k) := by
  filter_upwards [rough_cut (half_pos hη)] with k hr N hN hl p hp he
  exact (hr.trans_lt ((block_half hN hl hη.le).trans_lt hp)).not_ge
    (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)

theorem line_split (leaf : Leaf l g u false) (route : HighRoute l g u)
    (hη : 0 < η) (hη' : η < cutR g)
    (hN : 1 < N) (hev : Even N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    (hD : 2 ≤ ⌊(N:ℝ)^(g+0.000002)⌋₊)
    (hr : ∀ p : ℕ, (N:ℝ)^η < p → p ∉ r3Primes (2^k))
    (hR : ⌈1/(η/2)⌉₊ ≤ R) (hk : (R+2)*200000 ≤ k)
    (hJ : 4*(R+5)+3 ≤ J)
    (hcost : 4 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (ht : MarkFit N L l) (hd : L.Pairwise Disjoint) (hs : Seed η N a) :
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
  obtain ⟨H,he,hlo,hmode⟩ := route
  rw [lineW,mul_left_comm,← mul_assoc]
  intro ν hν hν'
  have f := line_frame hN hu leaf.pos leaf.cap hD η ν
  rcases hmode with ⟨hhi,hgood⟩ | ⟨rfl,hhi,hzone⟩
  · obtain ⟨ms,hn,heq⟩ := marked_entries hu leaf.adm.2.2 ht hrm
    have pos : Positioned k g s := by
      refine ⟨l,H,ms,a,leaf.adm,leaf.fine,hn,hgood,hlo,hhi,he,lift_bound hs.bounded,
        seed_length hu hs,?_⟩
      rw [heq,show s = a * (L.map BB.Mark.tags).prod from mul_comm _ _,lift_mul]
    exact marked_raw f pos leaf.pos hν hν' hk (half_pos hη) hR hp hr' hJ hcost u
  · obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hzone.1
    have hw := leaf.adm.2.2 w List.mem_cons_self
    have hwidth := leaf.fine w List.mem_cons_self
    have hm := hzone.2 w List.mem_cons_self w.2 (by linarith [hw.2.1]) (by linarith)
    simp only [center,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
    have hroom : w.2 + (g+0.000002) + 1/100000 ≤ H := by linarith only [he,hwidth]
    have hfit : Fits (cutR g) w.2 (g+0.000002) :=
      allFits (fun h => take6 h) (fun h => take8 h) hm hw.2.2 hroom (by linarith only [hz])
    have hb : Bounded 0 (liftSeed s) :=
      lift_bound (mul_bound hdis (tags_support ht) hs.prime (tags_bound ht hd) hs.bounded)
    have hsize : Length k w.2 (liftSeed (L.map BB.Mark.tags).prod) := by
      intro n hn
      have hh : (L.map BB.Mark.tags).prod n ≠ 0 := fun h => hn (by simp [liftSeed,h])
      have hs' := (tags_length hN ht n hh).2
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hs'
      exact hs'.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu)
        (by linarith only [hw.1,hw.2.1]))
    have hs' : Length k (w.2+1/100000) (liftSeed s) := by
      unfold s
      rw [lift_mul]
      exact hsize.mul (seed_length hu hs)
    have hk' : (R+2)*100000 ≤ k :=
      (Nat.mul_le_mul_left (R+2) (by decide : 100000 ≤ 200000)).trans hk
    have hJ' : 4*(R+2)+3 ≤ J :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4
        (Nat.add_le_add_left (by decide : 2 ≤ 5) R)) 3).trans hJ
    exact raw_fixed f hfit (by linarith only [hroom,hhi]) hν hν' hk'
      (half_pos hη) hR hp hr' hJ' hcost s hb hs'

theorem line_two_sided {w : Weight}
    (hlow : WangS7.LowerAt (FourChoice hybridShape) J k e)
    (hev : Even N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    (hs : WangSieve.Supported (hbMax k) w)
    (hc : ∀ r, w r ≠ 0 → Nat.Coprime N r) (hb : ∀ r, |w r| ≤ 1)
    (hf : FlexSplit (FourChoice hybridShape) J k (↑w : ℕ → ℝ)) :
    |FIGold.upperSum N w - (N:ℝ) * oddTotientMass (hbMax k) w| ≤ e * base N := by
  have h₁ := hlow N hev hl hu w hs hc ⟨0,by decide,by simpa only [pow_zero] using hb⟩ hf
  have hn : FlexSplit (FourChoice hybridShape) J k (↑(-w) : ℕ → ℝ) := by
    intro ν hν hν'
    have h : WangS2.Bins.Expansion hybridShape k J ν (↑w : ℕ → ℝ) ((1+(k:ℝ))^J) :=
      hf ν hν hν'
    simpa only [WangS2.Bins.Expansion,neg_one_mul,ArithmeticFunction.neg_apply]
      using h.scale (-1) (by norm_num)
  have hs' : WangSieve.Supported (hbMax k) (-w) := fun r hr => by simp [hs r hr]
  have h₂ := hlow N hev hl hu (-w) hs' (by simpa using hc) ⟨0,by decide,by simpa using hb⟩ hn
  have hm : oddTotientMass (hbMax k) (-w) = -oddTotientMass (hbMax k) w := by
    simp only [oddTotientMass,ArithmeticFunction.neg_apply,neg_div,sum_neg_distrib]
  have hu' : FIGold.upperSum N (-w) = -FIGold.upperSum N w := by
    simp [FIGold.upperSum,divisorSum,mul_neg]
  rw [hm,hu'] at h₂
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem hybrid_mark : HybridEstimate := by
  intro hgrh l g η e u leaf route hη hη' he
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
  have hlevel : g + center l ≤ 0.578 := by
    obtain ⟨H,he,_,⟨h,_⟩|⟨_,h,_⟩⟩ := route <;> linarith only [he,h]
  have hz := lt_min_iff.mp hη' |>.1
  refine line_two_sided hlow hev hl hu (line_support hN hu leaf.adm leaf.fine hlevel ht hs u)
    (whole_coprime ht hs _ _ _) (whole_bound hN hev leaf.adm ht hdis hs hz.le
      (min_le_left _ _) _ _ ) ?_
  exact line_split leaf route hη hz hN hev hl hu hD (hr N hN hl) (le_refl R) hk (by omega)
    (hc.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by omega)))
    ht hdis hs

end L2cCurve
end
