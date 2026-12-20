import Conjectures.Goldbach.BuchstabD1aMultibandL2c.MarkedRows

/- Adapted from BuchstabD1aMultibandL1/Expansion.lean and
   WeakChenLi2026S2SieveLower/CutExpansion.lean, Goldbach-Proofs contributors,
   logtrusoul and tazocin, Apache-2.0. The independent marked rows are fixed
   before expanding the Rosser factor, with an identically true pruning test. -/
noncomputable section
namespace L2cCurve
open Finset WangSieve Dyadic2k.RI L2cAlt Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Bounded Length Rows Grid cost liftSeed acc term term_fin term_out)
open WangS7 (hybridShape)
open WangS2.Bins (Expansion)
open Wang2.Sort (boxes selected)
open ChenMass.Pack (tag rows_of_bin weight_eq)
open scoped Classical

def Positioned (k : ℕ) (g : ℝ) (s : Weight) : Prop :=
  ∃ (l : Box) (H : ℝ) (ms : List (Entry k)) (a : Weight),
    Admissible l ∧ Fine l ∧ Near Entry.val ms l ∧ GoodFit l H ∧
    0.57 ≤ H ∧ H ≤ 0.5711 ∧ g + center l = H-0.00007 ∧
    Bounded 0 (liftSeed a) ∧ Length k (1/100000) (liftSeed a) ∧
    liftSeed s = liftSeed a * (ms.map Entry.coeff).prod

variable {k D r J R : ℕ} {P : Finset ℕ} {u : Bool}
  {g ν η : ℝ} {s : Weight}

theorem full_cut (k D : ℕ) (u : Bool) (P : Finset ℕ) :
    Wang2.Sort.outer (fun _ => True) u k D P = rosserArithmeticWeight P D u := by
  ext n
  cases u <;> simp [Wang2.Sort.outer,Wang2.Cut.weight_apply,Wang2.Cut.Pass,Wang2.Sort.allow]

theorem cut_frame (f : ChenMass.Pack.Ready (cutR g) 0 (g+0.000002) ν k D P) :
    Wang2.Sort.Frame (g+0.000002+1/100000) k D P := by
  refine ⟨f.level₂,by rw [add_sub_cancel_right]; exact f.cost,
    f.level_cap,f.prime,?_,f.cap'⟩
  intro p hp
  exact (f.cap p hp).trans (Real.rpow_le_rpow_of_exponent_le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    ((min_le_left _ _).trans (by norm_num : (7:ℝ)/100 ≤ 162/1000)))

theorem marked_box (f : ChenMass.Pack.Ready (cutR g) 0 (g+0.000002) ν k D P)
    (pos : Positioned k g s) (hpos : 0 < g) (hk : (r+2)*200000 ≤ k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : 4*(r+5)+3 ≤ J)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    {j : Fin r → ℕ} (hj : j ∈ boxes (fun _ => True) u k D r P) :
    Expansion hybridShape k J ν
      (fun n => (∑ d ∈ n.divisors, liftSeed s d * rosserBoxCount P j D u (n/d)).re)
      (2 * cost k r) := by
  obtain ⟨w,b,hw,hb,hex⟩ := Wang2.Sort.fourier (cut_frame f) u j
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp (mem_filter.mp hj).1).2
  obtain ⟨l,H,ms,a,ha,hf,hn,hg,hl,hu,he,hb',hs,heq⟩ := pos
  let v (i : Fin r) := tag (cutR g) k (j i)
  have hv (i : Fin r) : 0 ≤ v i := le_min f.budget.pos (by positivity)
  have hbudget : ∀ i, acc v (List.finRange r) i + 2 * term v (List.finRange r) i
      ≤ g + 0.00001 := by
    unfold v
    rw [← weight_eq (cutR g) k hx]
    exact bin_budget hpos hk (fun i =>
      (f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).pos) f.cost ht
  have hcap (i : ℕ) : term v (List.finRange r) i ≤ 0.07001 := by
    by_cases hi : i < r
    · rw [term_fin hi]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans
        (by norm_num : (7:ℝ)/100 ≤ 0.07001))
    rw [term_out (le_of_not_gt hi)]
    norm_num
  let component (i : Grid k r) (n : ℕ) :=
    (w i * (liftSeed s * ∏ j, b i j) n).re
  have hpiece (i : Grid k r) : Expansion hybridShape k J ν (component i) (16 * ‖w i‖) := by
    have hr := rows_of_bin f (by omega : 0 < k) hrough (hb i)
    obtain ⟨hlen,hprod,hterm,hacc⟩ := appended hr hv
    have hh := mixed_row (xs:=appendEntries hr hv) (by omega) ha hf hn hg hl hu he
      (by linarith only [hν] : 0.333 ≤ ν) hν'
      (fun t => by rw [hterm]; exact hcap t)
      (fun t => by rw [hterm,hacc]; exact hbudget t)
      hb' hs (by rwa [hlen] : 4*((appendEntries hr hv).length+5)+3 ≤ J) (w i)
    simpa only [component,hprod,heq] using hh
  apply (WangS2.Bins.Expansion.sum component (fun a => 16*‖w a‖) hpiece).transfer
  · rw [← mul_sum,cost]
    linarith only [hw]
  intro n _
  simp_rw [hex,mul_sum]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [show component a n = (w a * (liftSeed s * ∏ i, b a i) n).re from rfl,
    convolution_apply,mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun d _ => by ring)

theorem marked_degree (f : ChenMass.Pack.Ready (cutR g) 0 (g+0.000002) ν k D P)
    (pos : Positioned k g s) (hpos : 0 < g) (hk : (r+2)*200000 ≤ k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : 4*(r+5)+3 ≤ J)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Expansion hybridShape k J ν
      (fun n => (∑ d ∈ n.divisors, liftSeed s d * selected (fun _ => True) u k D r P (n/d)).re)
      (4 * rosserExpansionCost (2^k) r) := by
  let F := boxes (fun _ => True) u k D r P
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors,
    liftSeed s d * rosserBoxCount P j.val D u (n/d)).re
  have hc (j : F) : Expansion hybridShape k J ν (c j) (2 * cost k r) :=
    marked_box f pos hpos hk hrough hJ hν hν' j.property
  apply (WangS2.Bins.Expansion.sum c (fun _ => 2 * cost k r) hc).transfer
  · have hcnt : F.card ≤ (Nat.log 2 (2^k) + 1)^r := by
      unfold F boxes boxProfiles
      refine (card_filter_le ..).trans ((card_filter_le ..).trans_eq ?_)
      simp [Fintype.card_piFinset,prod_const]
    have hcost : 0 ≤ 2 * cost k r := by
      have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
        Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
      unfold cost
      positivity
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcnt) hcost).trans_eq ?_
    rw [Nat.cast_pow,rosserExpansionCost,cost]
    ring
  intro n _
  simp only [selected,mul_sum]
  rw [sum_comm,Complex.re_sum,← sum_attach F]
  rfl

theorem marked_raw (f : ChenMass.Pack.Ready (cutR g) 0 (g+0.000002) ν k D P)
    (pos : Positioned k g s) (hpos : 0 < g)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) (hk : (R+2)*200000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : 4*(R+5)+3 ≤ J)
    (hcost : 4 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (u : Bool) :
    Expansion hybridShape k J ν (↑(s * rosserArithmeticWeight P D u) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
  rw [← full_cut k D u P]
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed s d * selected (fun _ => True) u k D r.val P (n/d)).re
  have hh (r : Fin (R+1)) : Expansion hybridShape k J ν (c r) (4*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 2)).trans hk
    exact (marked_degree (u:=u) f pos hpos he hrough (by omega) hν hν').scale _
      (by simp [abs_pow])
  have e : Expansion hybridShape k J ν (↑(s * Wang2.Sort.outer (fun _ => True) u k D P) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
    apply (WangS2.Bins.Expansion.sum c _ hh).transfer
    · rwa [← mul_sum]
    intro n _
    rw [convolution_apply]
    simp_rw [Wang2.Sort.rank_expansion (cut_frame f) hη hR hp,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    simp only [c,Complex.re_sum,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [show liftSeed s d = (s d : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  exact e

end L2cCurve
end
