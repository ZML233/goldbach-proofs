import Conjectures.Goldbach.BuchstabD1aMultibandL2c.TagBounds
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.TailProfile

/- Each marked window contributes one independent row. Dyadic
   subdivision is needed only for the remaining Rosser product. -/
noncomputable section
namespace L2cCurve
open Finset WangSieve Dyadic2k.RI L2cAlt Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Bounded Length Rough Rows support_iff mass acc term liftSeed)

structure Entry (k : ℕ) where
  val : ℝ
  coeff : ArithmeticFunction ℂ
  pos : 0 ≤ val
  bound : ∀ n, ‖coeff n‖ ≤ 1
  size : Length k val coeff
  rough : Rough k coeff

variable {k N r D : ℕ} {S : Finset ℕ} {w : Window}
  {L : List (Finset ℕ)} {l : Box} {η g θ ν H : ℝ} {a : Weight}

theorem all_entries (k : ℕ) : Rows k (Entry.val (k:=k)) Entry.coeff :=
  ⟨fun x => x.bound,fun x => x.size,fun x => x.rough⟩

theorem lift_mul (a b : Weight) : liftSeed (a*b) = liftSeed a * liftSeed b := by
  ext n
  change (((a*b) n:ℝ):ℂ) = _
  rw [convolution_apply,convolution_apply,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_mul _ _

theorem lift_one : liftSeed 1 = 1 := by
  ext n
  change (((1:Weight) n:ℝ):ℂ) = _
  by_cases hn : n = 1
  · simp [hn]
  rw [ArithmeticFunction.one_apply_ne hn,ArithmeticFunction.one_apply_ne hn,Complex.ofReal_zero]

theorem lift_bound (hb : ∀ n, |a n| ≤ 1) : Bounded 0 (liftSeed a) := by
  intro n
  change ‖(a n : ℂ)‖ ≤ _
  simpa only [Complex.norm_real,Real.norm_eq_abs,pow_zero] using hb n

theorem seed_length (hu : N ≤ 2^k) (hs : Seed η N a) :
    Length k (1/100000) (liftSeed a) := by
  intro n hn
  have h : n ≤ smallLevel N := le_of_not_gt fun h => hn
    (by simp [liftSeed,hs.support n (by omega)])
  exact (Nat.cast_le.mpr h).trans
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))

def markedEntry (hu : N ≤ 2^k) (hw : 0.07 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 0.3328)
    (hs : S ⊆ WangS4.marks N w.1 w.2) (hr : ∀ p ∈ S, p ∉ r3Primes (2^k)) : Entry k where
  val := w.2
  coeff := liftSeed (BB.Mark.tags S)
  pos := by linarith [hw.1,hw.2.1]
  bound := by
    intro n
    simpa only [pow_zero] using lift_bound (tag_bound S) n
  size := by
    intro n hn
    have ht : BB.Mark.tags S n ≠ 0 := fun h => hn (by simp [liftSeed,h])
    have hm := (WangS4.mem_marks.mp (hs (tag_mem ht))).2.2.2.2.2
    exact hm.le.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu)
      (by linarith [hw.1,hw.2.1]))
  rough := by
    intro n hn
    have ht : BB.Mark.tags S n ≠ 0 := fun h => hn (by simp [liftSeed,h])
    have hp := (WangS4.mem_marks.mp (hs (tag_mem ht))).2.1
    refine support_iff.mpr ⟨hp.pos,?_⟩
    intro p hp' hpn
    rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hpn]
    exact hr _ (tag_mem ht)

theorem marked_entries (hu : N ≤ 2^k)
    (ha : ∀ w ∈ l, 0.07 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 0.3328) (hf : MarkFit N L l)
    (hr : ∀ p ∈ tagUnion L, p ∉ r3Primes (2^k)) :
    ∃ ms : List (Entry k), Near Entry.val ms l ∧
      (ms.map Entry.coeff).prod = liftSeed (L.map BB.Mark.tags).prod := by
  induction hf with
  | nil => exact ⟨[],.nil,lift_one.symm⟩
  | @cons A w xs ws h hs ih =>
    have hw := ha w List.mem_cons_self
    obtain ⟨ms,hm,he⟩ := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
      (fun p hp => hr p (mem_union_right _ hp))
    let m := markedEntry hu hw h (fun p hp => hr p (mem_union_left _ hp))
    refine ⟨m :: ms,.cons ?_ hm,?_⟩
    · change w.1-0.00001 ≤ w.2 ∧ w.2 ≤ w.2+0.00001
      constructor <;> linarith [hw.2.1]
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,he,lift_mul]
    rfl

def appendEntries {v : Fin r → ℝ} {f : Fin r → ArithmeticFunction ℂ}
    (h : Rows k v f) (hp : ∀ i, 0 ≤ v i) : List (Entry k) :=
  (List.finRange r).map (fun i => ⟨v i,f i,hp i,h.bounded i,h.size i,h.rough i⟩)

theorem appended {v : Fin r → ℝ} {f : Fin r → ArithmeticFunction ℂ}
    (h : Rows k v f) (hp : ∀ i, 0 ≤ v i) :
    let xs := appendEntries h hp
    xs.length = r ∧ (xs.map Entry.coeff).prod = ∏ i, f i ∧
      (∀ i, term Entry.val xs i = term v (List.finRange r) i) ∧
      ∀ i, acc Entry.val xs i = acc v (List.finRange r) i := by
  dsimp only [appendEntries]
  refine ⟨by simp,?_,?_,?_⟩
  · simp [List.prod_ofFn,← List.ofFn_eq_map,Function.comp_def]
  · intro i
    by_cases hi : i < r <;> simp [term,hi]
  · intro i
    simp [acc,mass,← List.map_take,Function.comp_def]

theorem mixed_row {ms xs : List (Entry k)} (hk : 0 < k)
    (ha : Admissible l) (hf : Fine l) (hn : Near Entry.val ms l)
    (hg : GoodFit l H) (hl : 0.57 ≤ H) (hu : H ≤ 0.5711)
    (he : g + center l = H-0.00007) (hν : 0.333 ≤ ν) (hν' : ν ≤ 1/2)
    (hc : ∀ i, term Entry.val xs i ≤ 0.07001)
    (hr : ∀ i, acc Entry.val xs i + 2 * term Entry.val xs i ≤ g + 0.00001)
    (hb : Bounded 0 (liftSeed a)) (hs : Length k (1/100000) (liftSeed a))
    {J : ℕ} (hJ : 4*(xs.length+5)+3 ≤ J) (c : ℂ) :
    WangS2.Bins.Expansion WangS7.hybridShape k J ν
      (fun n => (c * (liftSeed a * (ms.map Entry.coeff).prod * (xs.map Entry.coeff).prod) n).re)
      (16*‖c‖) := by
  have hms : ms.length ≤ 3 := hn.length_eq.trans_le ha.2.1
  have ht : (0:ℝ) + mass Entry.val (ms ++ xs) ≤ 582495/1000000 := by
    have hh := hr xs.length
    rw [acc,List.take_length,WangS1.Split.term_nil le_rfl] at hh
    rw [WangS1.Split.mass_append]
    linarith only [hh,he,hu,mass_near hn hf ha.2.1]
  have hj : 4*((ms ++ xs).length+2)+3 ≤ J := by rw [List.length_append]; omega
  have hfit := good_leaf hg hl hu he hν hν' ha hf hn hc hr
  have t := WangS3.Packets.allocated hk (all_entries k) (hb.mono (by decide : 0 ≤ 1))
    (by simpa only [zero_add] using hs : Length k (0+1/100000) (liftSeed a))
    (xs:=ms ++ xs) (fun p _ => p.pos) ht (fun _ => hfit) hν' hj c
  simpa only [List.map_append,List.prod_append,mul_assoc] using t

end L2cCurve
end
