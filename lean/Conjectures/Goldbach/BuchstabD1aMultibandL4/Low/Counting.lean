import Conjectures.Goldbach.BuchstabD1aMultibandL4.Low.High
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Low.Integral
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Logged

/-
SPDX-License-Identifier: Apache-2.0
Adapted from L2c (d48a8dcf) for a fifth marked band. We retain the old
filtered set, normalization and first fourteen moments unchanged.
-/
noncomputable section
namespace L4Occ
open Finset Filter LC4
open L2c07 (A B C D interval inputs H good squareCost info high_score rank_bound)
open scoped Classical
variable {N p m : ℕ}

def E (N m : ℕ) := interval N m (3328/10000) (3600/10000)
def net (N m : ℕ) : ℝ := L2c07.score N m - 9 * (E N m).card

theorem poly_cost (a b c d e f : ℕ) (h : Pack.lowerCost [a,b,c,d,e,f] < 10000) :
    L2c07.poly a b c d - 9 * (e:ℝ) ≤ (Pack.coeff [a,b,c,d,e,f]:ℝ) := by
  simp only [L2c07.poly, Pack.coeff, ite_eq_left h,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some]
  rw [sub_sub]
  apply sub_le_iff_le_add.mpr
  have hr (x y : ℕ) : x ≤ x-y+y := by omega
  exact_mod_cast hr (Pack.gain a b c d) (Pack.loss a b c d + 9 * e)

theorem sum_counts (l : List (Fin 6)) :
    l.count 0 + l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 = l.length := by
  induction l with
  | nil => simp
  | cons i l ih => fin_cases i <;> simp <;> omega

theorem occ_sum (N m : ℕ) : (occupation N m).sum = m.primeFactorsList.length := by
  simpa [occupation,add_assoc] using sum_counts (m.primeFactorsList.map (factorClass N))

theorem count_band (hm : 0 < m) (hs : Squarefree m) (i : Fin 6) (a b : ℝ)
    (h : ∀ q ∈ m.primeFactorsList, factorClass N q = i ↔
        (N:ℝ)^a ≤ (q:ℝ) ∧ (q:ℝ) < (N:ℝ)^b) :
    (m.primeFactorsList.map (factorClass N)).count i = (interval N m a b).card := by
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (((Nat.squarefree_iff_nodup_primeFactorsList hm.ne').mp hs).filter _)]
  congr 1
  ext q
  rw [List.mem_toFinset,List.mem_filter,interval,mem_filter,← Nat.toFinset_factors,List.mem_toFinset]
  exact and_congr_right fun hq => (beq_iff_eq.trans (h q hq))

set_option maxHeartbeats 2300000 in
theorem classes (hn : 1 < N) (hm : 0 < m) (hs : Squarefree m)
    (hr : ∀ q ∈ m.primeFactorsList, (N:ℝ)^(7/100:ℝ) ≤ (q:ℝ)) :
    ∃ e : ℕ, occupation N m = [(A N m).card,(B N m).card,(C N m).card,(D N m).card,(E N m).card,e] := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn.le
  have h₁ := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (108:ℝ)/1000 ≤ 193/1000)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (193:ℝ)/1000 ≤ 239/1000)
  have h₃ := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (239:ℝ)/1000 ≤ 3328/10000)
  have h₄ := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (3328:ℝ)/10000 ≤ 3600/10000)
  refine ⟨(m.primeFactorsList.map (factorClass N)).count 5,?_⟩
  simp only [occupation,A,B,C,D,E,List.cons.injEq]
  refine ⟨count_band hm hs 0 _ _ ?_,count_band hm hs 1 _ _ ?_,
    count_band hm hs 2 _ _ ?_,count_band hm hs 3 _ _ ?_,count_band hm hs 4 _ _ ?_,by simp⟩
  all_goals
    intro q hq
    have := hr q hq
    unfold factorClass
    split_ifs <;> norm_num <;> grind


private def vSum (l : List (Fin 6)) : ℕ :=
  700*l.count 0 + 1080*l.count 1 + 1930*l.count 2 + 2390*l.count 3 + 3328*l.count 4 + 3600*l.count 5

private theorem vSum_cons (i : Fin 6) (l : List (Fin 6)) :
    vSum (i :: l) = endpoints[i.val]?.getD 0 + vSum l := by
  fin_cases i <;> norm_num [vSum,List.count_cons,endpoints] <;> omega

set_option maxHeartbeats 800000 in
private lemma class_range {N q : ℕ} (hl : (N:ℝ) ^ (7/100:ℝ) ≤ (q:ℝ)) (hu : q < N) :
    (N:ℝ)^edge (factorClass N q).val ≤ q ∧
      (q:ℝ) < (N:ℝ)^edge ((factorClass N q).val+1) := by
  have hn : (q:ℝ) < N := by exact_mod_cast hu
  unfold factorClass
  split_ifs <;> norm_num [edge,endpoints] at * <;>
    exact ⟨by assumption,by assumption⟩


theorem occupation_lt (hn : 1 < N) (hm : 0 < m) (hu : m < N)
    (hr : ∀ q ∈ m.primeFactorsList, (N:ℝ)^(7/100:ℝ) ≤ (q:ℝ)) :
    Pack.lowerCost (occupation N m) < 10000 := by
  have h1 : (1:ℝ) < N := by exact_mod_cast hn
  have aux (l : List ℕ) (hl : ∀ q ∈ l, (N:ℝ)^(7/100:ℝ) ≤ (q:ℝ) ∧ q < N) :
      (N:ℝ)^((vSum (l.map (factorClass N)):ℝ)/10000) ≤ (l.prod:ℝ) := by
    induction l with
    | nil => simp [vSum]
    | cons a l ih =>
      rw [List.prod_cons,List.map_cons,vSum_cons,Nat.cast_add,add_div,
        Real.rpow_add (by positivity),Nat.cast_mul]
      have h := hl a (by simp)
      exact mul_le_mul (class_range h.1 h.2).1 (ih (fun q hq => hl q (by simp [hq])))
        (by positivity) (by positivity)
  have h := aux m.primeFactorsList (fun q hq => ⟨hr q hq,
    (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactorsList hq)).trans_lt hu⟩)
  rw [Nat.prod_primeFactorsList hm.ne'] at h
  have h' := h.trans_lt (Nat.cast_lt.mpr hu)
  conv_rhs at h' => rw [← Real.rpow_one (N:ℝ)]
  have ht := (Real.rpow_lt_rpow_left_iff h1).mp h'
  change vSum (m.primeFactorsList.map (factorClass N)) < 10000
  exact_mod_cast (show (vSum (m.primeFactorsList.map (factorClass N)):ℝ) < 10000 by linarith)

open Pack
private theorem high_zero (v : List ℕ) (hv : v.length = 6)
    (ha : 12 ≤ v.sum) (hb : v.sum ≤ 14) : Pack.coeff v = 0 := by
  have mem : ∀ (u : List ℕ) (k t : ℕ), u.length = k → u.sum = t → u ∈ comps k t := by
    intro u
    induction u with
    | nil =>
      intro k t hk ht
      subst k t
      simp [comps]
    | cons x u ih =>
      intro k t hk ht
      subst k t
      change x::u ∈ (List.range ((x::u).sum+1)).flatMap
        (fun i => (comps u.length ((x::u).sum-i)).map (i :: ·))
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.sum_cons]
      exact ⟨x,by omega,u,ih _ _ rfl (by omega),rfl⟩
  have h := mem v 6 v.sum hv rfl
  have hx : (comps 6 v.sum).all (fun u => coeff u == 0) = true := by
    generalize v.sum = s at *
    interval_cases s
    · exact high12
    · exact high13
    · exact high14
  exact beq_iff_eq.mp (List.all_eq_true.mp hx v h)

def surcharge (N p : ℕ) (c : ℕ × List ℕ) : ℝ :=
  if p ∈ targets (c.1-1) c.2 N then coeff c.2 else 0

theorem surcharge_nn (N p : ℕ) (c : ℕ × List ℕ) : 0 ≤ surcharge N p c := by
  unfold surcharge
  split <;> positivity

set_option maxHeartbeats 1500000 in
theorem point {N p : ℕ} (hN : 1 < N) (he : Even N) (hp : p ∈ inputs N) :
    net N (N-p) ≤ (if p ∈ good N then (48:ℝ) else 0) +
      (if p ∈ squareCost N then (16000:ℝ) else 0) + ∑ c ∈ patterns, surcharge N p c := by
  obtain ⟨hpN,hpr,hnd,hr⟩ := info he hp
  have hm0 : 0 < N-p := by omega
  have hlen := rank_bound hN hm0 (Nat.sub_le N p) hr
  have ho : 0 ≤ (if p ∈ good N then (48:ℝ) else 0) := by split <;> norm_num
  have hz := sum_nonneg (s:=patterns) (fun c _ => surcharge_nn N p c)
  by_cases hs : p ∈ squareCost N
  · have hl := high_score hN hm0 (Nat.sub_le N p) hr
    rw [ite_eq_left hs]
    exact (sub_le_self _ (by positivity)).trans (by linarith only [hl,ho,hz])
  rw [ite_eq_right hs,add_zero]
  have ha : applies N p := L2c07.regular he hp hs
  obtain ⟨e,hv⟩ := classes hN hm0 ha.2.2.2.1 hr
  have hsum := occ_sum N (N-p)
  by_cases ht : (N-p).primeFactorsList.length ≤ 2
  · have hg : p ∈ good N := mem_filter.mpr ⟨mem_range.mpr hpN,hpr,
      (Nat.coprime_self_sub_left hpN.le).mpr (hpr.coprime_iff_not_dvd.mpr hnd),ht⟩
    rw [ite_eq_left hg]
    refine (sub_le_self _ (by positivity)).trans ((L2c07.poly_low ?_).trans (le_add_of_nonneg_right hz))
    rw [hv] at hsum
    simp only [List.sum_cons,List.sum_nil] at hsum
    omega

  have hb := occupation_lt hN hm0 (show N-p < N by have := hpr.pos; omega) hr
  have ht' : net N (N-p) ≤ (coeff (occupation N (N-p)):ℝ) := by
    rw [hv] at hb ⊢
    exact poly_cost _ _ _ _ _ _ hb
  by_cases small : (N-p).primeFactorsList.length ≤ 11
  case neg =>
    have hzero := high_zero (occupation N (N-p)) (by rw [hv]; rfl) (by omega) (by omega)
    rw [hzero,Nat.cast_zero] at ht'
    exact ht'.trans (add_nonneg ho hz)
  let c := ((N-p).primeFactorsList.length,occupation N (N-p))
  have hc : c ∈ patterns := List.mem_toFinset.mpr ((enumeration.1 _ _).mpr
    ⟨by omega,small,by rw [hv]; rfl,hsum⟩)
  have hmem : p ∈ targets (c.1-1) c.2 N := by
    refine mem_filter.mpr ⟨mem_range.mpr hpN,ha,?_⟩
    simp only [c,Nat.sub_add_cancel (show 1 ≤ (N-p).primeFactorsList.length by omega)]
  refine le_trans ?_ (le_add_of_nonneg_left ho)
  refine le_trans ?_ (single_le_sum (f:=surcharge N p) (fun i _ => surcharge_nn N p i) hc)
  rw [surcharge,ite_eq_left hmem]
  change net N (N-p) ≤ (coeff (occupation N (N-p)):ℝ)
  exact ht'

noncomputable def penalty (N : ℕ) : ℝ :=
  ∑ c ∈ patterns, (coeff c.2:ℝ) * (targets (c.1-1) c.2 N).card

theorem log_upper {N : ℕ} (hn : 1 < N) (he : Even N) :
    (∑ p ∈ inputs N, Real.log p * net N (N-p)) ≤
      Real.log N * (48 * (good N).card + 16000 * (squareCost N).card + penalty N) := by
  let bound (p : ℕ) :=
    (if p ∈ good N then (48:ℝ) else 0) +
    (if p ∈ squareCost N then (16000:ℝ) else 0) +
    ∑ c ∈ patterns, surcharge N p c
  have hpos (p : ℕ) : 0 ≤ bound p := by
    exact add_nonneg (add_nonneg (by split <;> norm_num) (by split <;> norm_num))
      (sum_nonneg fun _ _ => surcharge_nn _ _ _)
  have hpt (p : ℕ) (hp : p ∈ inputs N) : Real.log p * net N (N-p) ≤ Real.log N * bound p := by
    obtain ⟨h₁,h₂,_⟩ := info he hp
    exact (mul_le_mul_of_nonneg_left (point hn he hp) (Real.log_natCast_nonneg p)).trans
      (mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast h₂.pos)
        (Nat.cast_le.mpr h₁.le)) (hpos p))
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg N)
  unfold bound
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s:=inputs N) (t:=patterns)]
  refine add_le_add (add_le_add (L2c07.sum_cap _ _ (by norm_num)) (L2c07.sum_cap _ _ (by norm_num))) ?_
  exact sum_le_sum fun c _ => L2c07.sum_cap _ _ (Nat.cast_nonneg (coeff c.2))

end L4Occ
end
