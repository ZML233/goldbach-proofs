import Mathlib
import Conjectures.Goldbach.RoughSevenSharpPeak
import Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise
import Conjectures.Goldbach.RoughCoarseSevenPrimeSum.Simplex

/-!
Combine RoughSevenSharpPeak (pointwise 4/7 bound) with
PortWangRefinedOccupationAsymptoticUpperPremise (Wang occupation bound)
and the certified shifted 7-simplex integral bound from ChebCert and Simplex.
-/

namespace RoughCoarseSeven

open Finset
open scoped Classical

private lemma factorClass_eq_of_lt {N q : ℕ} :
    (if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then (0 : Fin 5)
      else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
      else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
      else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
      else 4) =
    (if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then (0 : Fin 5)
      else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
      else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
      else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
      else 4) := rfl

private lemma count_fin5_sum (l : List (Fin 5)) :
    l.count 0 + (l.count 1 + (l.count 2 + (l.count 3 + l.count 4))) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    fin_cases x <;> simp <;> omega

private lemma mem_compositions7_of_len7 (l : List (Fin 5)) (hl : l.length = 7) :
    [l.count 0, l.count 1, l.count 2, l.count 3, l.count 4] ∈ compositions7 := by
  have hspec : ∀ u : List ℕ, u ∈ compositions7 ↔ u.length = 5 ∧ u.sum = 7 := by
    intro u; unfold compositions7
    have gen : ∀ w t : ℕ, ∀ xs : List ℕ,
        xs ∈ (Nat.rec (motive := fun _ => ℕ → List (List ℕ))
          (fun t => if t = 0 then [[]] else [])
          (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
          w) t ↔ xs.length = w ∧ xs.sum = t := by
      intro w
      induction w with
      | zero =>
        intro t xs
        cases t with
        | zero => simp; rintro rfl; rfl
        | succ n => simp; intro h; subst h; simp
      | succ w ih =>
        intro t xs
        simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        constructor
        · rintro ⟨k, hk, ys, hys, rfl⟩
          obtain ⟨h1, h2⟩ := (ih (t - k) ys).mp hys
          simp only [List.length_cons, List.sum_cons]; omega
        · cases xs with
          | nil => simp
          | cons k ys =>
            simp only [List.length_cons, List.sum_cons]
            rintro ⟨h1, h2⟩
            exact ⟨k, by omega, ys, (ih (t - k) ys).mpr ⟨by omega, by omega⟩, rfl⟩
    exact gen 5 7 u
  rw [hspec]
  refine ⟨rfl, ?_⟩
  simp only [List.sum_cons, List.sum_nil, add_zero]
  rw [count_fin5_sum, hl]

private lemma length_compositions7_le : compositions7.length ≤ 330 := by
  have hsum_list (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  have hrec : ∀ w t : ℕ,
      ((Nat.rec (motive := fun _ => ℕ → List (List ℕ))
        (fun t => if t = 0 then [[]] else [])
        (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
        (w + 1)) t).length = Nat.choose (t + w) w := by
    intro w
    induction w with
    | zero =>
      intro t
      change ((List.range (t + 1)).flatMap (fun k =>
        (if t - k = 0 then [[]] else []).map (k :: ·))).length = Nat.choose t 0
      rw [List.length_flatMap, Nat.choose_zero_right]
      have hterm (k : ℕ) (hk : k ∈ List.range (t + 1)) :
          ((if t - k = 0 then [[]] else []).map (k :: ·)).length = if k = t then 1 else 0 := by
        have hlt : k < t + 1 := List.mem_range.mp hk
        by_cases he : k = t
        · subst he; simp
        · have hne : t - k ≠ 0 := by omega
          simp [hne, he]
      rw [List.map_congr_left hterm, hsum_list]
      simp
    | succ w ih =>
      intro t
      change ((List.range (t + 1)).flatMap (fun k =>
        ((Nat.rec (motive := fun _ => ℕ → List (List ℕ))
          (fun t => if t = 0 then [[]] else [])
          (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
          (w + 1)) (t - k)).map (k :: ·))).length = Nat.choose (t + (w + 1)) (w + 1)
      rw [List.length_flatMap]
      have hsum_eq :
          ((List.range (t + 1)).map (fun k =>
            (((Nat.rec (motive := fun _ => ℕ → List (List ℕ))
              (fun t => if t = 0 then [[]] else [])
              (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
              (w + 1)) (t - k)).map (k :: ·)).length)).sum =
          ∑ k ∈ Finset.range (t + 1), Nat.choose (t - k + w) w := by
        rw [← hsum_list]
        congr 1
        refine List.map_congr_left fun k _ => ?_
        rw [List.length_map, ih (t - k)]
      rw [hsum_eq]
      clear hsum_eq
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero]
        have hshift : ∑ k ∈ Finset.range (t + 1), Nat.choose (t + 1 - (k + 1) + w) w =
            ∑ k ∈ Finset.range (t + 1), Nat.choose (t - k + w) w := by
          refine Finset.sum_congr rfl fun k _ => by simp [Nat.succ_sub_succ_eq_sub]
        rw [hshift, iht, show t + (w + 1) = t + 1 + w by omega,
            show t + 1 + (w + 1) = (t + 1 + w).succ by omega, Nat.choose_succ_succ, add_comm]
  have h5 := hrec 4 7
  change compositions7.length = Nat.choose 11 4 at h5
  rw [h5]; norm_num [Nat.choose]

private lemma peak_bound_of_seven_factors {n a b c d e f g : ℕ}
    (hn : 2 ≤ n) (hl : n.primeFactorsList = [a, b, c, d, e, f, g]) :
    let X := n.primeFactorsList.map (fun p => Real.log (p : ℝ) / Real.log (n : ℝ))
    max ((X.foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t + x) - F (t - x))
      (fun t : ℝ => (max t 0) ^ 2)) 0) 0 ≤ 4 / 7 := by
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hsort : List.Pairwise (· ≤ ·) [a, b, c, d, e, f, g] := by
    rw [← hl]; exact (Nat.primeFactorsList_sorted n).pairwise
  have hab : a ≤ b := (List.pairwise_cons.mp hsort).1 b (by simp)
  have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp)
  have hcd : c ≤ d :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2).1 d (by simp)
  have hde : d ≤ e :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hsort).2).2).2).1 e (by simp)
  have hef : e ≤ f :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).2).2).2).1 f (by simp)
  have hfg : f ≤ g :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp
        (List.pairwise_cons.mp hsort).2).2).2).2).2).1 g (by simp)
  have hprime (q : ℕ) (hq : q ∈ [a, b, c, d, e, f, g]) : q.Prime :=
    Nat.prime_of_mem_primeFactorsList (by rw [hl]; exact hq)
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (hprime a (by simp)).one_lt.le
  have hpos (q : ℕ) (hq : q ∈ [a, b, c, d, e, f, g]) : 0 < (q : ℝ) := by
    exact_mod_cast (hprime q hq).pos
  have hle_log {u v : ℕ} (hu : 0 < (u : ℝ)) (huv : u ≤ v) :
      Real.log (u : ℝ) / Real.log (n : ℝ) ≤ Real.log (v : ℝ) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_right (Real.log_le_log hu (by exact_mod_cast huv)) hlogn.le
  have hprod_nat : a * b * c * d * e * f * g = n := by
    have h := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    rw [hl] at h
    simp only [List.prod_cons, List.prod_nil, mul_one] at h
    linarith [h]
  have hsum :
      Real.log (a : ℝ) / Real.log (n : ℝ) + Real.log (b : ℝ) / Real.log (n : ℝ) +
      Real.log (c : ℝ) / Real.log (n : ℝ) + Real.log (d : ℝ) / Real.log (n : ℝ) +
      Real.log (e : ℝ) / Real.log (n : ℝ) + Real.log (f : ℝ) / Real.log (n : ℝ) +
      Real.log (g : ℝ) / Real.log (n : ℝ) = 1 := by
    rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div]
    have hp : (a : ℝ) * b * c * d * e * f * g = (n : ℝ) := by exact_mod_cast hprod_nat
    have ha0 := (hpos a (by simp)).ne'
    have hb0 := (hpos b (by simp)).ne'
    have hc0 := (hpos c (by simp)).ne'
    have hd0 := (hpos d (by simp)).ne'
    have he0 := (hpos e (by simp)).ne'
    have hf0 := (hpos f (by simp)).ne'
    have hg0 := (hpos g (by simp)).ne'
    have hlog_eq :
        Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c : ℝ) + Real.log (d : ℝ) +
        Real.log (e : ℝ) + Real.log (f : ℝ) + Real.log (g : ℝ) = Real.log (n : ℝ) := by
      rw [← hp,
          Real.log_mul (by positivity) hg0,
          Real.log_mul (by positivity) hf0,
          Real.log_mul (by positivity) he0,
          Real.log_mul (by positivity) hd0,
          Real.log_mul (by positivity) hc0,
          Real.log_mul ha0 hb0]
    rw [hlog_eq, div_self hlogn.ne']
  have hpeak := Conjectures.Goldbach.RoughSevenSharpPeak
    (Real.log (a : ℝ) / Real.log (n : ℝ))
    (Real.log (b : ℝ) / Real.log (n : ℝ))
    (Real.log (c : ℝ) / Real.log (n : ℝ))
    (Real.log (d : ℝ) / Real.log (n : ℝ))
    (Real.log (e : ℝ) / Real.log (n : ℝ))
    (Real.log (f : ℝ) / Real.log (n : ℝ))
    (Real.log (g : ℝ) / Real.log (n : ℝ))
    (div_nonneg (Real.log_nonneg ha1) hlogn.le)
    (hle_log (hpos a (by simp)) hab)
    (hle_log (hpos b (by simp)) hbc)
    (hle_log (hpos c (by simp)) hcd)
    (hle_log (hpos d (by simp)) hde)
    (hle_log (hpos e (by simp)) hef)
    (hle_log (hpos f (by simp)) hfg)
    hsum
  change max (((n.primeFactorsList.map (fun p => Real.log (p : ℝ) / Real.log (n : ℝ))).foldr
    (fun x (F : ℝ → ℝ) (t : ℝ) => F (t + x) - F (t - x))
    (fun t : ℝ => (max t 0) ^ 2)) 0) 0 ≤ 4 / 7
  rw [hl]
  exact hpeak.2.2.1

private lemma twin_prime_const_nonneg :
    0 ≤ ∏' p : ℕ, if p.Prime ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  refine tprod_nonneg fun p => ?_
  split_ifs with hp
  · have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
    have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hsq
    linarith
  · norm_num

private lemma rpow_nine_hundred_le_of_pow_le {N a : ℕ} (h : N ^ 9 ≤ a ^ 100) :
    (N : ℝ) ^ (9 / 100 : ℝ) ≤ (a : ℝ) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hpow : ((N : ℝ) ^ (9 / 100 : ℝ)) ^ (100 : ℕ) ≤ (a : ℝ) ^ (100 : ℕ) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (9 / 100 : ℝ)) 100, ← Real.rpow_mul hN0]
    norm_num
    exact_mod_cast h
  exact le_of_pow_le_pow_left₀ (by norm_num : (100 : ℕ) ≠ 0) ha0 hpow

end RoughCoarseSeven

theorem Conjectures.Goldbach.RoughCoarseSevenPrimeSum : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let zone := fun N n : ℕ => ∃ a b c d e f g : ℕ,
      n.primeFactorsList = [a,b,c,d,e,f,g] ∧ N^9 ≤ a^100
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (I N).filter (fun n => good N n η ∧ zone N n), b n) ≤ (0.001562+ε)*Y N) := by
  classical
  intro C Y I X b good zone η _hη _hη1 ε hε
  let factorClass : ℕ → ℕ → Fin 5 := fun N q =>
    if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
    else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
    else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
    else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
    else 4
  let occupation : ℕ → ℕ → List ℕ := fun N m =>
    let c := m.primeFactorsList.map (factorClass N)
    [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4]
  let applies : ℕ → ℕ → Prop := fun N p =>
    let m := N - p
    p.Prime ∧ ¬ p ∣ N ∧ 2 ≤ m ∧ Squarefree m ∧
      ∀ q ∈ m.primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ)
  let defect : ℕ → ℝ := fun p =>
    if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  let universal : ℝ := ∏' p : ℕ, (1 - defect p)
  let divisors : ℕ → ℝ := fun N =>
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let H : ℕ → ℝ := fun N =>
    universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
  have hCeq : universal = C := by
    dsimp only [universal, defect, C]
    congr 1; funext p; split_ifs <;> ring
  have hYeq (N : ℕ) : Y N = 2 * H N := by
    dsimp only [Y, H, divisors]
    rw [hCeq]; ring
  have hH_nn (N : ℕ) : 0 ≤ H N := by
    dsimp only [H]
    refine div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (Nat.cast_nonneg N)) (sq_nonneg _)
    · rw [hCeq]; exact RoughCoarseSeven.twin_prime_const_nonneg
    · refine Finset.prod_nonneg fun p hp => ?_
      have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
  let comps := RoughCoarseSeven.compositions7.toFinset
  have hcard_comps : comps.card ≤ 330 :=
    (List.toFinset_card_le RoughCoarseSeven.compositions7).trans RoughCoarseSeven.length_compositions7_le
  let δ : ℝ := ε / 330
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hwang_all : ∀ v ∈ comps, ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      (((Finset.range N).filter (fun p =>
        applies N p ∧ ((N - p).primeFactorsList.length, occupation N (N - p)) = (7, v))).card : ℝ) / H N ≤
      (678273257 / 100000000 : ℝ) * RoughCoarseSeven.mass7 v / ((v.map Nat.factorial).prod : ℝ) + δ := by
    intro v hv
    have hmem : (7, v) ∈ (List.range 9).flatMap (fun k =>
        ((Nat.rec (motive := fun _ => ℕ → List (List ℕ))
          (fun t => if t = 0 then [[]] else [])
          (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
          5) (k + 3)).map (k + 3, ·)) := by
      refine List.mem_flatMap.mpr ⟨4, by decide, ?_⟩
      refine List.mem_map.mpr ⟨v, ?_, rfl⟩
      exact List.mem_toFinset.mp hv
    obtain ⟨N₀, hN₀⟩ := Conjectures.Goldbach.PortWangRefinedOccupationAsymptoticUpperPremise (7, v) hmem δ hδ
    refine ⟨N₀, fun N hN hEv => ?_⟩
    exact hN₀ N hN hEv
  choose N₀ hN₀ using hwang_all
  let M : ℕ := max 2 (comps.attach.sup (fun v => N₀ v.1 v.2))
  refine ⟨M, fun N hN hEv => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left 2 _).trans hN
  let S := (I N).filter (fun n => good N n η ∧ zone N n)
  have hmaps : ∀ n ∈ S, occupation N n ∈ comps := by
    intro n hn
    obtain ⟨_, _, a, b', c, d, e, f, g, hl, _⟩ := Finset.mem_filter.mp hn
    dsimp only [occupation, comps]
    rw [List.mem_toFinset]
    exact RoughCoarseSeven.mem_compositions7_of_len7 _ (by simp [hl])
  have hsplit : ∑ n ∈ S, b n =
      ∑ v ∈ comps, ∑ n ∈ S.filter (fun n => occupation N n = v), b n := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [hsplit]
  have hfibre (v : List ℕ) (hv : v ∈ comps) :
      ∑ n ∈ S.filter (fun n => occupation N n = v), b n ≤
        (4 / 7 : ℝ) * (((678273257 / 100000000 : ℝ) * RoughCoarseSeven.mass7 v /
          ((v.map Nat.factorial).prod : ℝ) + δ) * H N) := by
    have hpt : ∑ n ∈ S.filter (fun n => occupation N n = v), b n ≤
        (4 / 7 : ℝ) * ((S.filter (fun n => occupation N n = v)).card : ℝ) := by
      calc
        ∑ n ∈ S.filter (fun n => occupation N n = v), b n
            ≤ ∑ _n ∈ S.filter (fun n => occupation N n = v), (4 / 7 : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hnS := (Finset.mem_filter.mp hn).1
              obtain ⟨hnI, _, a, b', c, d, e, f, g, hl, _⟩ := Finset.mem_filter.mp hnS
              have hn2 : 2 ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnI).1).1
              exact RoughCoarseSeven.peak_bound_of_seven_factors hn2 hl
        _ = (4 / 7 : ℝ) * ((S.filter (fun n => occupation N n = v)).card : ℝ) := by
              simp [mul_comm]
    have hcard_le : (S.filter (fun n => occupation N n = v)).card ≤
        ((Finset.range N).filter (fun p =>
          applies N p ∧ ((N - p).primeFactorsList.length, occupation N (N - p)) = (7, v))).card := by
      refine Finset.card_le_card_of_injOn (fun n => N - n) ?_ ?_
      · intro n hn
        obtain ⟨hnS, hocc⟩ := Finset.mem_filter.mp hn
        obtain ⟨hnI, hgood, a, b', c, d, e, f, g, hl, hpow⟩ := Finset.mem_filter.mp hnS
        obtain ⟨hIco, hprime⟩ := Finset.mem_filter.mp hnI
        obtain ⟨hn2, hnlt⟩ := Finset.mem_Ico.mp hIco
        have hsub : N - (N - n) = n := Nat.sub_sub_self hnlt.le
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_, ?_⟩
        · refine ⟨hprime, ?_, by rw [hsub]; exact hn2, by rw [hsub]; exact hgood.1, ?_⟩
          · intro hdvd
            have hdn : N - n ∣ n := by
              have h1 := Nat.dvd_sub hdvd (dvd_refl (N - n))
              rwa [hsub] at h1
            have hd1 : N - n ∣ 1 := by
              rw [← hgood.2.1.gcd_eq_one]
              exact Nat.dvd_gcd hdn hdvd
            exact hprime.not_dvd_one hd1
          · rw [hsub]
            intro q hq
            have hsort : List.Pairwise (· ≤ ·) [a, b', c, d, e, f, g] := by
              rw [← hl]; exact (Nat.primeFactorsList_sorted n).pairwise
            have haq : a ≤ q := by
              rw [hl] at hq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              have htail := (List.pairwise_cons.mp hsort).1
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact le_rfl
              · exact htail _ (by simp)
              · exact htail _ (by simp)
              · exact htail _ (by simp)
              · exact htail _ (by simp)
              · exact htail _ (by simp)
              · exact htail _ (by simp)
            exact (RoughCoarseSeven.rpow_nine_hundred_le_of_pow_le hpow).trans (by exact_mod_cast haq)
        · rw [hsub, hl, hocc]; rfl
      · intro x hx y hy hxy
        have hxlt : x < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).2
        have hylt : y < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1).2
        dsimp only at hxy
        omega
    have hNv : N₀ v hv ≤ N :=
      (Finset.le_sup (f := fun u : {w // w ∈ comps} => N₀ u.1 u.2) (Finset.mem_attach comps ⟨v, hv⟩)).trans
        ((le_max_right 2 _).trans hN)
    have hbound := hN₀ v hv N hNv hEv
    have hmul : (((Finset.range N).filter (fun p =>
          applies N p ∧ ((N - p).primeFactorsList.length, occupation N (N - p)) = (7, v))).card : ℝ) ≤
        ((678273257 / 100000000 : ℝ) * RoughCoarseSeven.mass7 v /
          ((v.map Nat.factorial).prod : ℝ) + δ) * H N := by
      have hHpos : 0 < H N := by
        have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
        by_contra hle
        have hHz : H N = 0 := le_antisymm (not_lt.mp hle) (hH_nn N)
        -- If H N = 0, then the filter bound already gives card / 0 = 0 ≤ ... wait: check C > 0!
        have hdiv_pos : 0 < divisors N :=
          Finset.prod_pos fun p hp => by
            have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
            exact div_pos (by linarith) (by linarith)
        have hCz : universal = 0 := by
          dsimp only [H] at hHz
          have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
          have hsqpos : (0 : ℝ) < Real.log (N : ℝ) ^ 2 := sq_pos_of_pos hlog
          rw [div_eq_zero_iff] at hHz
          rcases hHz with h | h
          · rcases mul_eq_zero.mp h with h1 | h1
            · rcases mul_eq_zero.mp h1 with h2 | h2
              · exact h2
              · linarith
            · linarith
          · linarith
        exfalso
        have hposC : 0 < universal := by
          have hprod : ∏' p : ℕ, (1 - defect p) ≥ 1 / 2 := by
            -- Lower bound by telescoping ∏_{n=2}^K (1 - 1/n^2) = (K+1)/(2K) > 1/2!
            have hterm (p : ℕ) : 0 ≤ 1 - defect p := by
              dsimp only [defect]
              split_ifs with hp
              · have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
                have hpm1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
                have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hpm1]
                have hd1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
                  rw [div_le_one (by linarith only [hsq])]; exact hsq
                linarith only [hd1]
              · norm_num
            have hmulti : Multipliable (fun p : ℕ => 1 - defect p) := by
              have hsum : Summable (fun p : ℕ => -defect p) := by
                refine Summable.of_norm_bounded (g := fun p : ℕ => 1 / ((p : ℝ) - 1) ^ 2) ?_ ?_
                · have hs : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
                    Real.summable_one_div_nat_pow.mpr (by norm_num)
                  refine (summable_nat_add_iff 1).mp ?_
                  convert hs using 1; ext k; push_cast; ring
                · intro p
                  dsimp only [defect]
                  split_ifs with hp
                  · have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
                    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
                  · simp only [neg_zero, norm_zero]
                    positivity
              exact (Real.multipliable_one_add_of_summable hsum).congr (fun p => by ring)
            have hfin (s : Finset ℕ) : (1 / 2 : ℝ) ≤ ∏ p ∈ s, (1 - defect p) := by
              let K := s.sup id
              have hsub : ∏ p ∈ (Finset.Icc 3 K), (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
                  ∏ p ∈ s, (1 - defect p) := by
                let A := s.filter (fun p => p.Prime ∧ 2 < p)
                have h1 : ∏ p ∈ s, (1 - defect p) =
                    ∏ p ∈ A, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
                  rw [Finset.prod_filter]
                  exact Finset.prod_congr rfl fun p _ => by dsimp only [defect]; split_ifs <;> ring
                rw [h1]
                have hAsub : A ⊆ Finset.Icc 3 K := by
                  intro p hp
                  obtain ⟨hps, _, hp2⟩ := Finset.mem_filter.mp hp
                  exact Finset.mem_Icc.mpr ⟨by omega, Finset.le_sup (f := id) hps⟩
                have hsplit_p :
                    ∏ p ∈ Finset.Icc 3 K, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
                      (∏ p ∈ A, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
                      (∏ p ∈ Finset.Icc 3 K \ A, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
                  rw [mul_comm]; exact (Finset.prod_sdiff hAsub).symm
                rw [hsplit_p]
                have hrest_le : ∏ p ∈ Finset.Icc 3 K \ A, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 1 := by
                  refine Finset.prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
                  · have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp).1).1
                    have hpm1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
                    have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hpm1]
                    have hd1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
                      rw [div_le_one (by linarith only [hsq])]; exact hsq
                    linarith only [hd1]
                  · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
                    linarith only [this]
                have hA_nn : 0 ≤ ∏ p ∈ A, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
                  Finset.prod_nonneg fun p hp => by
                    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hAsub hp)).1
                    have hpm1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
                    have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hpm1]
                    have hd1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
                      rw [div_le_one (by linarith only [hsq])]; exact hsq
                    linarith only [hd1]
                exact mul_le_of_le_one_right hA_nn hrest_le
              have htel : ∀ m : ℕ, ∏ p ∈ Finset.Icc 3 (m + 2), (1 - 1 / ((p : ℝ) - 1) ^ 2) =
                  ((m + 2 : ℝ)) / (2 * (m + 1 : ℝ)) := by
                intro m
                induction m with
                | zero => simp
                | succ m ih =>
                  rw [show m + 1 + 2 = (m + 2) + 1 by omega,
                      Finset.prod_Icc_succ_top (by omega), ih]
                  push_cast
                  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
                  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
                  field_simp [hm1, hm2]
                  ring
              have hlow : (1 / 2 : ℝ) ≤ ∏ p ∈ Finset.Icc 3 K, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
                by_cases hK : K < 3
                · have : Finset.Icc 3 K = ∅ := Finset.Icc_eq_empty (by omega)
                  rw [this, Finset.prod_empty]; norm_num
                · have heq : K = (K - 2) + 2 := by omega
                  rw [heq, htel (K - 2)]
                  have : (0 : ℝ) < 2 * (((K - 2 : ℕ) : ℝ) + 1) := by positivity
                  rw [div_le_div_iff₀ (by norm_num) this]
                  linarith
              exact hlow.trans hsub
            exact ge_of_tendsto hmulti.hasProd (Filter.Eventually.of_forall hfin)
          linarith
        linarith
      exact (div_le_iff₀ hHpos).mp hbound
    exact hpt.trans (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr hcard_le).trans hmul) (by norm_num))
  calc
    ∑ v ∈ comps, ∑ n ∈ S.filter (fun n => occupation N n = v), b n
        ≤ ∑ v ∈ comps, (4 / 7 : ℝ) * (((678273257 / 100000000 : ℝ) * RoughCoarseSeven.mass7 v /
            ((v.map Nat.factorial).prod : ℝ) + δ) * H N) :=
          Finset.sum_le_sum hfibre
    _ = ((4 / 7 : ℝ) * ((678273257 / 100000000 : ℝ) / 2) *
          (∑ v ∈ comps, RoughCoarseSeven.mass7 v / ((v.map Nat.factorial).prod : ℝ)) +
          (4 / 7 : ℝ) * ((comps.card : ℝ) * δ) / 2) * Y N := by
          rw [hYeq N]
          simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
          ring
    _ ≤ (0.001562 + ε) * Y N := by
          refine mul_le_mul_of_nonneg_right ?_ (by rw [hYeq N]; linarith [hH_nn N])
          have h1 := RoughCoarseSeven.simplex_constant_le
          have h2 : (4 / 7 : ℝ) * ((comps.card : ℝ) * δ) / 2 ≤ ε := by
            have hc : (comps.card : ℝ) ≤ 330 := by exact_mod_cast hcard_comps
            have hmul : (comps.card : ℝ) * δ ≤ 330 * δ := mul_le_mul_of_nonneg_right hc hδ.le
            have h330 : 330 * δ = ε := by dsimp only [δ]; ring
            linarith
          linarith
