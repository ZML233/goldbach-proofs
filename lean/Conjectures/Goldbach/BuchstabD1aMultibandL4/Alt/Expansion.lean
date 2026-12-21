import Conjectures.Goldbach.BuchstabD1aMultibandL4.Alt.Fit
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.HybridMark

/- Adapted from BuchstabD1aMultibandL2c/TailProfile, MarkedRows and
   MarkedExpansion, Goldbach-Proofs contributors, Apache-2.0. We keep
   the order and the second cubic test when passing to Fourier rows. -/
noncomputable section
namespace L4Alt
open L2cCurve
open Finset Dyadic2k.RI
open ChenMass.Pack (bin tag bin_log bin_mono weight_eq)
open WangS1.Split (term acc mass acc_zero acc_succ term_out term_fin
  initial mem_initial acc_fin)
open JointTenth.Sort (marked prior_marked)
variable {d z g : ℝ} {k r D : ℕ} {u : Bool} {x : Fin r → ℕ}

theorem bin_profile (hg : 0 < g) (hk : (r+2)*200000 ≤ k) (hp : ∀ i, 0 < x i)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(g+0.000002)) (h : tupleRosserCut D u x) :
    Profile u (fun j => bin (cutR g) k (x j)) (List.finRange r) (g + 0.00001) := by
  let v (i : Fin r) := bin (cutR g) k (x i)
  let xs := List.finRange r
  have hz : 0 < cutR g := lt_min (by norm_num) (by positivity)
  have hpos (i : ℕ) : 0 ≤ term v xs i := by
    by_cases hi : i < r
    · rw [show xs = List.finRange r by rfl,term_fin hi]
      exact le_min hz.le (by positivity)
    rw [show xs = List.finRange r by rfl,term_out (le_of_not_gt hi)]
  have hcap (i : ℕ) : term v xs i ≤ cutR g := by
    by_cases hi : i < r
    · rw [show xs = List.finRange r by rfl,term_fin hi]
      exact min_le_left _ _
    rw [show xs = List.finRange r by rfl,term_out (le_of_not_gt hi)]
    exact hz.le
  have hm : Antitone (term v xs) := by
    intro i j hij
    by_cases hj : j < r
    · rw [show xs = List.finRange r by rfl,term_fin hj,term_fin (hij.trans_lt hj)]
      exact bin_mono _ _ (h.1.antitone hij)
    rw [show xs = List.finRange r by rfl,term_out (le_of_not_gt hj)]
    exact hpos i
  have hc (i : ℕ) (hi : i < r) (ho : marked u i) :
      acc v xs i + 3 * term v xs i ≤ g + 0.00001 := by
    let j : Fin r := ⟨i,hi⟩
    have hj := h.2.2 j ho
    have he : Iic j = initial r (i+1) := by
      ext t
      rw [mem_Iic,mem_initial]
      exact (Nat.lt_succ_iff (m := t.val) (n := i)).symm
    rw [he] at hj
    have h₀ := short_prefix (cutR g) hk hp hD _ _ hj
    rw [← acc_fin (show i+1 ≤ r by omega),acc_succ,term_fin hi] at h₀
    rw [show xs = List.finRange r by rfl,term_fin hi]
    change acc v xs i + v j + 2 * v j ≤ _ at h₀
    change acc v xs i + 3 * v j ≤ _
    linarith
  refine ⟨fun i => (hcap i).trans ((min_le_left _ _).trans (by norm_num : (7:ℝ)/100 ≤ 0.07001)),
    bin_budget hg hk hp hD h,hm,?_⟩
  intro hu hi
  rw [List.length_finRange] at hi
  exact hc 1 hi (by rw [hu]; unfold marked; decide)

end L4Alt
end

noncomputable section
namespace L4Alt
open L2cCurve
open Finset WangSieve Dyadic2k.RI L2cAlt Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Bounded Length Rough Rows support_iff mass acc term liftSeed)

variable {k N r D : ℕ} {S : Finset ℕ} {w : Window}
  {L : List (Finset ℕ)} {l : Box} {η g θ ν H : ℝ} {a : Weight}

theorem placed_row {u : Bool} {ms xs : List (Entry k)} (hk : 0 < k)
    (ha : Admissible l) (hf : Fine l) (hn : Near Entry.val ms l)
    (hg : Fit l H u) (hl : 0.57 ≤ H) (hu : H ≤ 0.58249)
    (he : g + center l = H-0.00007) (hν : 0.333 ≤ ν) (hν' : ν ≤ 1/2)
    (p : Profile u Entry.val xs (g + 0.00001))
    (hb : Bounded 0 (liftSeed a)) (hs : Length k (1/100000) (liftSeed a))
    {J : ℕ} (hJ : 4*(xs.length+5)+3 ≤ J) (c : ℂ) :
    WangS2.Bins.Expansion WangS7.hybridShape k J ν
      (fun n => (c * (liftSeed a * (ms.map Entry.coeff).prod * (xs.map Entry.coeff).prod) n).re)
      (16*‖c‖) := by
  have hms : ms.length ≤ 3 := hn.length_eq.trans_le ha.2.1
  have ht : (0:ℝ) + mass Entry.val (ms ++ xs) ≤ 582495/1000000 := by
    have hh := p.square xs.length
    rw [acc,List.take_length,WangS1.Split.term_nil le_rfl] at hh
    rw [WangS1.Split.mass_append]
    linarith only [hh,he,hu,mass_near hn hf ha.2.1]
  have hj : 4*((ms ++ xs).length+2)+3 ≤ J := by rw [List.length_append]; omega
  have hle : g + 0.00001 ≤ H - mass Entry.val ms := by
    linarith only [he,mass_near hn hf ha.2.1]
  have hgood := hg Entry.val ms hn ν hν hν' xs
    ⟨p.cap,fun i => (p.square i).trans hle,p.mono,
      fun h hi => (p.cube h hi).trans hle⟩
  have hfit := finish hgood hl hu (by
    have hh := p.square xs.length
    rw [acc,List.take_length,WangS1.Split.term_nil le_rfl] at hh
    rw [WangS1.Split.mass_append]
    linarith only [hh,hle])
  have t := WangS3.Packets.allocated hk (all_entries k) (hb.mono (by decide : 0 ≤ 1))
    (by simpa only [zero_add] using hs : Length k (0+1/100000) (liftSeed a))
    (xs:=ms ++ xs) (fun p _ => p.pos) ht (fun _ => hfit) hν' hj c
  simpa only [List.map_append,List.prod_append,mul_assoc] using t

end L4Alt
end

noncomputable section
namespace L4Alt
open L2cCurve
open Finset WangSieve Dyadic2k.RI L2cAlt Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Bounded Length Rows Grid cost liftSeed acc term term_fin term_out)
open WangS7 (hybridShape)
open WangS2.Bins (Expansion)
open Wang2.Sort (boxes selected)
open ChenMass.Pack (tag rows_of_bin weight_eq)
open scoped Classical

def Positioned (k : ℕ) (g : ℝ) (s : Weight) (u : Bool) : Prop :=
  ∃ (l : Box) (H : ℝ) (ms : List (Entry k)) (a : Weight),
    Admissible l ∧ Fine l ∧ Near Entry.val ms l ∧ Fit l H u ∧
    0.57 ≤ H ∧ H ≤ 0.58249 ∧ g + center l = H-0.00007 ∧
    Bounded 0 (liftSeed a) ∧ Length k (1/100000) (liftSeed a) ∧
    liftSeed s = liftSeed a * (ms.map Entry.coeff).prod

variable {k D r J R : ℕ} {P : Finset ℕ} {u : Bool}
  {g ν η : ℝ} {s : Weight}

theorem extra_marked_box (f : ChenMass.Pack.Ready (cutR g) 0 (g+0.000002) ν k D P)
    (pos : Positioned k g s u) (hpos : 0 < g) (hk : (r+2)*200000 ≤ k)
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
  have hp : Profile u v (List.finRange r) (g + 0.00001) := by
    unfold v
    rw [← weight_eq (cutR g) k hx]
    exact bin_profile hpos hk (fun i =>
      (f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).pos) f.cost ht
  let component (i : Grid k r) (n : ℕ) :=
    (w i * (liftSeed s * ∏ j, b i j) n).re
  have hpiece (i : Grid k r) : Expansion hybridShape k J ν (component i) (16 * ‖w i‖) := by
    have hr := rows_of_bin f (by omega : 0 < k) hrough (hb i)
    obtain ⟨hlen,hprod,hterm,hacc⟩ := appended hr hv
    have hp' : Profile u Entry.val (appendEntries hr hv) (g + 0.00001) := by
      refine ⟨fun t => by rw [hterm]; exact hp.cap t,
        fun t => by rw [hterm,hacc]; exact hp.square t,?_,?_⟩
      · intro i j hij
        rw [hterm,hterm]
        exact hp.mono hij
      intro h hi
      rw [hterm,hacc]
      exact hp.cube h (by rw [List.length_finRange];rwa [hlen] at hi)
    have hh := placed_row (xs:=appendEntries hr hv) (by omega) ha hf hn hg hl hu he
      (by linarith only [hν] : 0.333 ≤ ν) hν'
      hp'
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

theorem extra_marked_degree (f : ChenMass.Pack.Ready (cutR g) 0 (g+0.000002) ν k D P)
    (pos : Positioned k g s u) (hpos : 0 < g) (hk : (r+2)*200000 ≤ k)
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
    extra_marked_box f pos hpos hk hrough hJ hν hν' j.property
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

theorem extra_marked_raw (f : ChenMass.Pack.Ready (cutR g) 0 (g+0.000002) ν k D P)
    (pos : Positioned k g s u) (hpos : 0 < g)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) (hk : (R+2)*200000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : 4*(R+5)+3 ≤ J)
    (hcost : 4 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    :
    Expansion hybridShape k J ν (↑(s * rosserArithmeticWeight P D u) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
  rw [← full_cut k D u P]
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed s d * selected (fun _ => True) u k D r.val P (n/d)).re
  have hh (r : Fin (R+1)) : Expansion hybridShape k J ν (c r) (4*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 2)).trans hk
    exact (extra_marked_degree (u:=u) f pos hpos he hrough (by omega) hν hν').scale _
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

end L4Alt
end
