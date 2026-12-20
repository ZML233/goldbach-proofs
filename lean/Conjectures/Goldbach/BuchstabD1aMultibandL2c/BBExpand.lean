import Conjectures.Goldbach.BuchstabD1aMultibandL2c.BBBase
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.BBRank

/- Summation of the Fourier expansions over admissible Rosser
   boxes and ranks, adapted from MarkCombine.lean and
   BuchstabD1aMultibandL1/Expansion.lean, Goldbach-Proofs contributors,
   logtrusoul and tazocin, Apache-2.0. -/
noncomputable section
namespace L2cCurve
open Finset Filter WangSieve Dyadic2k.RI L2cAlt Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Bounded Length cost liftSeed block_half)
open BB.Pack (Expansion)
open scoped Classical

variable {N k D r J R : ℕ} {l : Box} {P : Finset ℕ}
  {L : List (Finset ℕ)} {η ν z θ : ℝ} {a : Weight} {u : Bool}

structure BBSource (k D : ℕ) (l : Box) (L : List (Finset ℕ)) (P : Finset ℕ)
    (u : Bool) (a : Weight) (ν : ℝ) : Prop where
  adm : Admissible l
  geom : GeomBB l k D P u ν
  bounded : Bounded 0 (liftSeed a)
  length : Length k (1/100000) (liftSeed a)
  rows : ∀ {r : ℕ} (j : Fin r → ℕ),
    TupleRows k r (tagUnion L ∪ P) (l.map Prod.snd)
      ((List.finRange r).map (fun i => Wang2.Sort.tagWeight k (j i)))
      (markCount L (rosserBoxCount P j D u))

theorem bb_degree (B : BBSource k D l L P u a ν) (hk : (r+5)*250000 ≤ k)
    (hJ : r+4 ≤ J) :
    Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, liftSeed a d * bigDegree l L k D r u P (n/d)).re)
      (4 * rosserExpansionCost (2^k) r) := by
  let F := bigBoxes l k D r u P
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors,
    liftSeed a d * markCount L (rosserBoxCount P j.val D u) (n/d)).re
  have hcost : 0 ≤ cost k r := by
    have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
      Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
    unfold cost
    positivity
  have hc (j : F) : Expansion k J ν (c j) (2 * cost k r) := by
    have hh := bb_piece (B.rows j.val) B.adm hk hJ B.geom (mem_filter.mp j.property).1
      (mem_filter.mp j.property).2 B.bounded B.length
    exact hh.transfer (by linarith only [hcost]) (fun _ => rfl)
  apply (Expansion.sum c (fun _ => 2 * cost k r) hc).transfer
  · have hcnt : F.card ≤ (Nat.log 2 (2^k) + 1)^r := by
      unfold F bigBoxes boxProfiles
      refine (card_filter_le ..).trans ((card_filter_le ..).trans_eq ?_)
      simp [Fintype.card_piFinset,prod_const]
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcnt)
      (show 0 ≤ 2 * cost k r by positivity)).trans_eq ?_
    rw [Nat.cast_pow,rosserExpansionCost,cost]
    ring
  intro n
  simp only [bigDegree,mul_sum]
  rw [sum_comm,Complex.re_sum,← sum_attach F]
  rfl

theorem bb_raw (B : BBSource k D l L P u a ν) (f : Wang2.Sort.Frame θ k D P)
    (hk : (R+5)*250000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hJ : R+4 ≤ J)
    (hcost : 4 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J) :
    Expansion k J ν
      (↑(a * ((L.map BB.Mark.tags).prod * selectBB true k l (rosserArithmeticWeight P D u))) :
        ℕ → ℝ) ((1+(k:ℝ))^J) := by
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed a d * bigDegree l L k D r.val u P (n/d)).re
  have hh (r : Fin (R+1)) : Expansion k J ν (c r) (4*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 5)).trans hk
    exact (bb_degree B he (by omega : r.val+4 ≤ J)).scale _ (by simp [abs_pow])
  apply (Expansion.sum c _ hh).transfer
  · rwa [← mul_sum]
  intro n
  rw [convolution_apply]
  simp_rw [big_rank f hη hR hp,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [c,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [show liftSeed a d = (a d : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  ring

theorem bb_frame (η : ℝ) (hN : 1 < N) (hu : N ≤ 2^k) (hd : 2 ≤ D) (hD : D ≤ 2^k)
    (hz : z ≤ 7/100) :
    Wang2.Sort.Frame (1+1/100000) k D (band η z N) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hm : (N:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  refine ⟨hd,?_,hD,fun _ hp => (band_mem.mp hp).1,?_,?_⟩
  · rw [add_sub_cancel_right,Real.rpow_one]
    exact_mod_cast hD
  · intro p hp
    refine (band_mem.mp hp).2.2.2.2.trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le h1
      (show z ≤ 162/1000 by linarith only [hz])).trans
      (Real.rpow_le_rpow (by positivity) hm (by norm_num))
  intro p hp
  have hh : (N:ℝ)^z ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le h1
      (show z ≤ 1 by linarith only [hz])).trans_eq (Real.rpow_one _)
  exact (Nat.cast_le (α:=ℝ) |>.mp ((band_mem.mp hp).2.2.2.2.trans hh)).trans hu

theorem expandBB : ExpandBB := by
  intro η hη
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := ChenMass.Pack.Hybrid.block_cost R
  refine ⟨J,by omega,?_⟩
  filter_upwards [hcost,line_rough hη,eventually_ge_atTop ((R+5)*250000)]
    with k hc hr hk N D l L z a u hN hev hl hu hd hD hη' hz ha hf ht hdis hs ν _ _ hgeom
  have f := bb_frame η hN hu hd hD hz
  have hp (p : ℕ) (hm : p ∈ band η z N) : ((2^k:ℕ):ℝ)^(η/2) ≤ p :=
    (block_half hN hl hη.le).trans (band_mem.mp hm).2.2.2.1.le
  have hr' (p : ℕ) (hm : p ∈ band η z N) : p ∉ r3Primes (2^k) :=
    hr N hN hl p (band_mem.mp hm).2.2.2.1
  have hrm (p : ℕ) (hm : p ∈ tagUnion L) : p ∉ r3Primes (2^k) := by
    apply hr N hN hl p
    by_contra! h
    obtain ⟨h₁,h₂,h₃⟩ := tagUnion_prime ht p hm
    exact disjoint_left.mp (marks_disjoint hN hev ha ht (hη'.trans hz)) hm
      (primeSet_mem.mpr ⟨h₁,h₂,h₃,h⟩)
  have hd' : Disjoint (tagUnion L) (band η z N) :=
    (marks_disjoint hN hev ha ht hz).mono_right sdiff_subset
  refine bb_raw ?_ f hk (half_pos hη) (le_refl R) hp (by omega : R+4 ≤ J) hc
  refine ⟨ha,hgeom,lift_bound hs.bounded,seed_length hu hs,?_⟩
  intro r j
  exact (masked_rows f (by omega : 0 < k) hr' u j).prepend hN hl hu ha.2.2 hf ht hdis hd' hrm

end L2cCurve
end
