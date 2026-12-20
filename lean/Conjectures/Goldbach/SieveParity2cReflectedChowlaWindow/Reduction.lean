import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.Typical

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/FordDivisorParityGrhClosure.lean
Commit bd297fbee6b2212a0535985d0d03c57621402c22.
Changes include splitting out the required lemmas into a new namespace for the window problem.
We apply the sieve with one or two residues in each coordinate.
The two-residue bound accounts for the reflected integer as well.
-/

open scoped BigOperators Classical
open Finset
noncomputable section
namespace ReflectedWindow

abbrev Avoid (P : Finset ℕ) (n : ℕ) : Prop := ∀ q ∈ P, ¬ q ∣ n

def avoidWindow (H : ℕ) (x Δ : ℝ) (P : Finset ℕ) : Finset ℕ :=
  (window H x Δ).filter (Avoid P)

def countConst (K : ℕ) : ℝ := 3 * (Real.exp (2 * (3 * (K : ℝ) + 4)) + 3) + 1

set_option maxHeartbeats 4000000 in
lemma countConst_pos (K : ℕ) : 0 < countConst K := by
  unfold countConst
  positivity

set_option maxHeartbeats 4000000 in
lemma count_aux {b K H : ℕ} {η ε' : ℝ} (hb : 1 ≤ b)
    (hε'0 : 0 < ε') (hε'1 : ε' < 1) (ht : ExcThresholds b K η ε' H)
    (S : Finset ℕ) (hS_sub : S ⊆ range (blocks ε' H)) (hS_lt : S.card < 3 * K)
    (T : ℝ) (hT : 1 ≤ T)
    (hsize : (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ T)
    (X : ℕ) (hX : (X : ℝ) ≤ 3*T) (t : ℝ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    let L := Real.log (H : ℝ)
    let P₂ := prPS ε' H (blocks ε' H) S
    let r := ⌈10 * Real.log L⌉₊
    let Λ₂ := t * ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ)
    (X : ℝ) * Real.exp (-Λ₂) +
        (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) P₂.card, Λ₂ ^ j / (j.factorial : ℝ)) +
        2 * (∑ j ∈ Finset.range (2 * r + 1), (t * (P₂.card : ℝ)) ^ j) ≤
      countConst K * T / L ^ (t * (1 / 2 - ε' / 4)) := by
  intro L P₂ r Λ₂
  let B := blocks ε' H
  have ht0 : 0 ≤ t := by linarith
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hll_pos : 0 < Real.log L := by linarith [ht.hll40]
  have hP2_prime : ∀ q ∈ P₂, Nat.Prime q := fun q hq => by
    rcases Finset.mem_biUnion.mp hq with ⟨_, _, hqj⟩
    exact (Finset.mem_filter.mp hqj).2.1
  have hP2_harm := prPS_harmonic_bounds_exc hε'0 hε'1 ht S hS_sub hS_lt
  dsimp only at hP2_harm
  have hΛ₂_nn : 0 ≤ Λ₂ := mul_nonneg ht0 (Finset.sum_nonneg fun q _ => by positivity)
  have h5Λ₂ : 5 * Λ₂ ≤ (2 * r : ℝ) := by
    have hr_ge : 10 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
    have hll40 := ht.hll40
    have hP2u : (∑ q ∈ P₂, (1 : ℝ) / (q : ℝ)) ≤ Real.log L := by
      nlinarith [hP2_harm.2]
    have htu := mul_le_mul_of_nonneg_left hP2u ht0
    unfold Λ₂
    nlinarith
  have htail₂ : (∑ j ∈ Finset.Ioc (2 * r) P₂.card, Λ₂ ^ j / (j.factorial : ℝ)) ≤ 3 / L ^ (10 : ℕ) :=
    (tail_series_bound Λ₂ r P₂.card hΛ₂_nn h5Λ₂).trans ht.hbrun_tail
  have hP2_card_le : (P₂.card : ℝ) ≤ Real.exp (L / (100 * (b : ℝ) * Real.log L)) := by
    set z_p := Real.exp (L / (100 * (b : ℝ) * Real.log L))
    have hsub : P₂ ⊆ Finset.Icc 1 ⌊z_p⌋₊ := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨j, hj, hqj⟩
      have hjB : j < B := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
      rcases Finset.mem_filter.mp hqj with ⟨hIoc, hqP, _⟩
      have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hjB.le
      have hhi : q ≤ ⌊z_p⌋₊ := (Finset.mem_Ioc.mp hIoc).2.trans
        (Nat.floor_mono (Real.exp_le_exp.mpr (by
          have h1 := ht.hPS_le_zp
          have hu_nn : 0 ≤ L ^ (ε' / 8) := by positivity
          nlinarith)))
      exact Finset.mem_Icc.mpr ⟨hqP.pos, hhi⟩
    have hc : P₂.card ≤ ⌊z_p⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le)
  have hrem₂ : 2 * (∑ j ∈ Finset.range (2 * r + 1), (t * (P₂.card : ℝ)) ^ j) ≤ (H : ℝ) ^ (1 / (4 * (b : ℝ))) := by
    set z_p := Real.exp (L / (100 * (b : ℝ) * Real.log L))
    have hbase1 : 1 ≤ 2 * z_p := by
      have := Real.one_le_exp (show 0 ≤ L / (100 * (b : ℝ) * Real.log L) by positivity)
      dsimp only [z_p]; linarith
    have hsum_le : (∑ j ∈ Finset.range (2 * r + 1), (t * (P₂.card : ℝ)) ^ j) ≤
        (2 * (r : ℝ) + 1) * (2 * z_p) ^ (2 * r) := by
      calc ∑ j ∈ Finset.range (2 * r + 1), (t * (P₂.card : ℝ)) ^ j
          ≤ ∑ _j ∈ Finset.range (2 * r + 1), (2 * z_p) ^ (2 * r) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjle : j ≤ 2 * r := by have := Finset.mem_range.mp hj; omega
            exact (pow_le_pow_left₀ (by positivity) (mul_le_mul ht2 hP2_card_le (Nat.cast_nonneg _) (by norm_num)) j).trans
              (pow_le_pow_right₀ hbase1 hjle)
        _ = ((2 * r + 1 : ℕ) : ℝ) * (2 * z_p) ^ (2 * r) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (2 * (r : ℝ) + 1) * (2 * z_p) ^ (2 * r) := by push_cast; ring
    have h2m := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
    have hbr := ht.hbrun_rem
    exact h2m.trans hbr
  let a := t * (1 / 2 - ε' / 4)
  have ha : a ≤ 2 := by unfold a; nlinarith
  have hexp₂ : Real.exp (-Λ₂) ≤ Real.exp (2 * (3 * (K : ℝ) + 4)) / L ^ a := by
    rw [Real.rpow_def_of_pos hLpos, ← Real.exp_sub, Real.exp_le_exp]
    have htK := mul_le_mul_of_nonneg_right ht2 (by positivity : 0 ≤ 3 * (K : ℝ) + 4)
    unfold a Λ₂
    linarith only [htK, mul_le_mul_of_nonneg_left hP2_harm.1 ht0]
  have htail_le : 3 / L ^ (10 : ℕ) ≤ 3 / L ^ a := by
    refine div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hLpos _) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by norm_num; linarith)
  have hpow : L ^ a ≤ L ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by linarith)
  have hrem := hrem₂.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hLpos a)).mpr
    ((mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (Nat.cast_nonneg H) _)).trans hsize))
  refine (add_le_add (add_le_add
    (mul_le_mul hX hexp₂ (Real.exp_pos _).le (by linarith))
    (mul_le_mul hX (htail₂.trans htail_le) (sum_nonneg fun _ _ =>
      div_nonneg (pow_nonneg hΛ₂_nn _) (Nat.cast_nonneg _)) (by linarith))) hrem).trans ?_
  unfold countConst
  dsimp only [L, a]
  exact le_of_eq (by ring)


lemma count_avoid {b K H : ℕ} {η ρ : ℝ} (hb : 1 ≤ b)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : ExcThresholds b K η ρ H)
    (S : Finset ℕ) (hS : S ⊆ range (blocks ρ H)) (hSK : S.card < 3 * K)
    (x : ℝ) (hx : 1 ≤ x) (hsize : (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ x) :
    ((avoidWindow H x 2 (prPS ρ H (blocks ρ H) S)).card : ℝ) ≤
      countConst K * x / (Real.log H) ^ (1 / 2 - ρ / 4) := by
  let X := ⌊x*2⌋₊ + 1
  let P := prPS ρ H (blocks ρ H) S
  have hX : (X : ℝ) ≤ 3*x := by
    unfold X
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ x * 2)]
  have hsub : avoidWindow H x 2 P ⊆ (Ioo 0 X).filter (Avoid P) := by
    intro n hn
    obtain ⟨hw,ha⟩ := mem_filter.mp hn
    have h := mem_window.mp hw
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨h.1.1,Nat.lt_succ_of_le (Nat.le_floor h.2.2)⟩,ha⟩
  have hr := count_aux hb hρ0 hρ1 ht S hS hSK x hx hsize X hX 1 le_rfl one_le_two
  simp only [one_mul] at hr
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((brun_pure_sieve_1d X
    ⌈10 * Real.log (Real.log (H : ℝ))⌉₊ P ?_).trans hr)
  intro q hq
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hq
  exact (mem_filter.mp h).2.1

set_option maxHeartbeats 1000000 in
lemma count_double {b K H : ℕ} {η ρ : ℝ} (hb : 1 ≤ b)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : ExcThresholds b K η ρ H)
    (S : Finset ℕ) (hS : S ⊆ range (blocks ρ H)) (hSK : S.card < 3 * K)
    (x : ℝ) (hx : 1 ≤ x) (hsize : (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ x)
    (D : ℕ) (hd : 0 < D) (ha : Avoid (prPS ρ H (blocks ρ H) S) D) :
    let P := prPS ρ H (blocks ρ H) S
    (((avoidWindow H x 2 P).filter (fun m => D*m < H ∧ Avoid P (H-D*m))).card : ℝ) ≤
      countConst K * x / (Real.log H) ^ (2 * (1 / 2 - ρ / 4)) := by
  intro P
  let X := min (⌊x*2⌋₊ + 1) ((H-1) / D + 1)
  let r := ⌈10 * Real.log (Real.log (H : ℝ))⌉₊
  have hX : (X : ℝ) ≤ 3*x := by
    refine (Nat.cast_le.mpr (min_le_left _ _)).trans ?_
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ x * 2)]
  have hxD (m) (hm : m ∈ Ioo 0 X) : D * m < H := by
    have h1 : m ≤ (H-1) / D := Nat.le_of_lt_succ ((mem_Ioo.mp hm).2.trans_le (min_le_right _ _))
    have h2 := (Nat.le_div_iff_mul_le hd).mp h1
    rw [Nat.mul_comm] at h2
    have := ht.hH4
    omega
  have hq (q) (hq : q ∈ P) : q.Prime ∧ ¬ q ∣ D ∧ (q ∈ P → ¬ q ∣ H) := by
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hq
    exact ⟨(mem_filter.mp h).2.1,ha q hq, fun _ => (mem_filter.mp h).2.2⟩
  have hbr := brun_pure_sieve_affine_symm X H D r hxD P P hq
  have he : (∑ q ∈ P, (if q ∈ P then (2 : ℝ) else 1) / q) = 2 * ∑ q ∈ P, (1 : ℝ) / q := by
    rw [mul_sum]
    exact sum_congr rfl fun q h => by rw [ite_eq_left h,← mul_div_assoc,mul_one]
  dsimp only at hbr
  rw [he] at hbr
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hbr.trans
    (count_aux hb hρ0 hρ1 ht S hS hSK x hx hsize X hX 2 one_le_two le_rfl))
  intro m hm
  obtain ⟨hm,hlt,hc⟩ := mem_filter.mp hm
  obtain ⟨hw,havoid⟩ := mem_filter.mp hm
  have h := mem_window.mp hw
  have h1 : m*D ≤ H-1 := by rw [mul_comm]; omega
  refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨h.1.1,lt_min
    (Nat.lt_succ_of_le (Nat.le_floor h.2.2))
    (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr h1))⟩,?_⟩
  exact fun q hq' => not_or.mpr ⟨hc q hq', fun h => havoid q hq' h.2⟩


def siftedTuples {k : ℕ} (H : ℕ) (Y : Fin k → ℝ) (P : Finset ℕ) :=
  (choices (fun i => avoidWindow H (Y i) 2 P)).filter
    (fun m => valT m < H ∧ Avoid P (H - valT m))

def tupleCost (K k H : ℕ) (ρ : ℝ) : ℝ :=
  let L := Real.log (H : ℝ)
  let a := 1 / 2 - ρ / 4
  (countConst K / L ^ a) ^ k * H / L ^ a

set_option maxHeartbeats 1200000 in
lemma siftedTuples_bound {b K H ℓ : ℕ} {η ρ : ℝ} (hb : 1 ≤ b)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : ExcThresholds b K η ρ H)
    (S : Finset ℕ) (hS : S ⊆ range (blocks ρ H)) (hSK : S.card < 3 * K)
    (Y : Fin (ℓ + 1) → ℝ) (hY : ∀ i, 1 ≤ Y i) (hp : (∏ i, Y i) < (H : ℝ))
    (hsize : ∀ i, (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ Y i) :
    ((siftedTuples H Y (prPS ρ H (blocks ρ H) S)).card : ℝ) ≤ tupleCost K (ℓ+1) H ρ := by
  let P := prPS ρ H (blocks ρ H) S
  let B := fun i => avoidWindow H (Y i) 2 P
  let i : Fin (ℓ+1) := 0
  let L := Real.log (H : ℝ)
  let a := 1 / 2 - ρ / 4
  let G := countConst K / L ^ a
  let A := G * Y i / L ^ a
  have hL : 0 < L := by linarith [ht.hL100]
  have hG : 0 < G := div_pos (countConst_pos K) (Real.rpow_pos_of_pos hL _)
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hG.le (zero_le_one.trans (hY i)))
    (Real.rpow_pos_of_pos hL _).le
  have hB : Positive B := fun _ _ hn => (mem_window.mp (mem_filter.mp hn).1).1.1
  have hprod : ((choices (others B i)).card : ℝ) ≤ G ^ ℓ * ∏ j, Y (i.succAbove j) := by
    calc
      _ = ∏ j, ((others B i j).card : ℝ) := by
        rw [choices,Fintype.card_piFinset,Nat.cast_prod]
      _ ≤ ∏ j, G * Y (i.succAbove j) := by
        refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => ?_
        have hc := count_avoid hb hρ0 hρ1 ht S hS hSK _ (hY (i.succAbove j)) (hsize _)
        exact hc.trans_eq (by unfold G L a; ring)
      _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have htup : ((siftedTuples H Y P).card : ℝ) ≤ ((choices (others B i)).card : ℝ) * A := by
    unfold siftedTuples
    rw [← sum_boole, sum_choices_at B i, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun r hr => ?_
    have ha : Avoid P (valT r) := by
      intro q hq hdiv
      have hqp : q.Prime := by
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp hq
        exact (mem_filter.mp hj).2.1
      obtain ⟨j,_,hd⟩ := prime_dvd_finset_prod hqp univ r hdiv
      exact (mem_filter.mp (mem_choices.mp hr j)).2 q hq hd
    have hd := valT_pos (others_pos hB i) hr
    simp only [valT_joinAt, Nat.mul_comm _ (valT r)]
    rw [sum_boole]
    have hc := count_double hb hρ0 hρ1 ht S hS hSK _ (hY i) (hsize i) (valT r) hd ha
    refine hc.trans_eq ?_
    change _ / L ^ (2*a) = _
    rw [two_mul,Real.rpow_add hL]
    unfold A G
    ring
  refine (htup.trans (mul_le_mul_of_nonneg_right hprod hA)).trans ?_
  have hmain := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp.le
    (pow_nonneg hG.le (ℓ+1))) (Real.rpow_pos_of_pos hL a).le
  refine le_trans ?_ hmain
  rw [Fin.prod_univ_succAbove Y i,pow_succ]
  unfold A
  exact le_of_eq (by ring)

set_option maxHeartbeats 1400000 in
lemma exceptional_raw {b K₁ K₂ H ℓ : ℕ} {η ρ : ℝ} (hb : 1 ≤ b)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : ExcThresholds b (K₁+K₂) η ρ H)
    (Y : Fin (ℓ + 1) → ℝ) (hY : ∀ i, 1 ≤ Y i) (hp : (∏ i, Y i) < (H : ℝ))
    (hsize : ∀ i, (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ Y i) (fl : Bool) :
    |∑ u ∈ (Ioo 0 H).filter (fun u => ¬ typBlock ρ K₁ H u ∧ ¬ typBlock ρ K₂ H (H-u)),
      coeff (windows H Y 2) u * parity fl (H-u)| ≤
      (Real.log H) ^ (ρ / 8) * tupleCost (K₁+K₂) (ℓ+1) H ρ := by
  let K := K₁+K₂
  let B := blocks ρ H
  let T := (choices (windows H Y 2)).filter fun m =>
    valT m ∈ (Ioo 0 H).filter (fun u => ¬ typBlock ρ K₁ H u ∧ ¬ typBlock ρ K₂ H (H-u))
  let U := (range B).powerset.filter (fun S => S.card < 3 * K)
  let V := fun S => siftedTuples H Y (prPS ρ H B S)
  have hsub : T ⊆ U.biUnion V := by
    intro m hm
    obtain ⟨hm,ht'⟩ := mem_filter.mp hm
    obtain ⟨hlt,h₁,h₂⟩ := mem_filter.mp ht'
    let hits := fun u => (range B).filter (fun j => hitBlock ρ H j u)
    let S := hits (valT m) ∪ hits (H-valT m)
    have hcard : S.card < 3*K := by
      have h1 : (hits (valT m)).card < 3 * K₁ := lt_of_not_ge h₁
      have h2 : (hits (H-valT m)).card < 3 * K₂ := lt_of_not_ge h₂
      refine lt_of_le_of_lt (card_union_le _ _) ?_
      unfold K
      omega
    have hS : S ∈ U := mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset (filter_subset _ _) (filter_subset _ _)),hcard⟩
    refine mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨mem_choices.mpr ?_,(mem_Ioo.mp hlt).2,?_⟩⟩
    · intro i
      refine mem_filter.mpr ⟨mem_choices.mp hm i,?_⟩
      intro q hq hd
      obtain ⟨j,hj,hqj⟩ := mem_biUnion.mp hq
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      exact hj' (mem_union_left _ (mem_filter.mpr ⟨hj,(hitBlock_iff_mem_prPj ρ H j _).mpr
        ⟨q,hqj,hd.trans (dvd_valT m i)⟩⟩))
    · intro q hq hd
      obtain ⟨j,hj,hqj⟩ := mem_biUnion.mp hq
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      exact hj' (mem_union_right _ (mem_filter.mpr ⟨hj,(hitBlock_iff_mem_prPj ρ H j _).mpr
        ⟨q,hqj,hd⟩⟩))
  have hc : (U.card : ℝ) ≤ (Real.log H) ^ (ρ / 8) := by
    have hc1 := Nat.cast_le (α := ℝ) |>.mpr (card_subsets_lt B (3 * K))
    push_cast at hc1
    exact hc1.trans ht.hsub_cnt
  have hnn : 0 ≤ tupleCost K (ℓ+1) H ρ := by
    have hL : 0 < Real.log H := by linarith [ht.hL100]
    have := countConst_pos K
    unfold tupleCost
    dsimp only
    positivity
  rw [sum_weighted _ _ (fun u => parity fl (H-u))]
  calc |∑ m ∈ T, signT m * parity fl (H-valT m)|
      ≤ ∑ m ∈ T, |signT m * parity fl (H-valT m)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ T, (1 : ℝ) := by
        refine sum_le_sum fun m _ => ?_
        rw [abs_mul]
        exact (mul_le_mul (abs_signT_le_one m) (parity_abs _ _) (abs_nonneg _) zero_le_one).trans
          (by simp)
    _ = (T.card : ℝ) := by simp
    _ ≤ ((∑ S ∈ U, (V S).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ S ∈ U, ((V S).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _S ∈ U, tupleCost K (ℓ+1) H ρ := by
        refine sum_le_sum fun S hS => ?_
        rcases mem_filter.mp hS with ⟨hS,hSK⟩
        exact siftedTuples_bound hb hρ0 hρ1 ht S (mem_powerset.mp hS) hSK Y hY hp hsize
    _ = (U.card : ℝ) * tupleCost K (ℓ+1) H ρ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hnn

set_option maxHeartbeats 4000000 in
lemma sieve_depth (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : ℕ, k ≤ b ∧ ∃ H₁ : ℕ, ∀ H ≥ H₁, 4 ≤ H →
      (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ (H : ℝ) ^ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  let b := max k n
  have hb : k ≤ b := le_max_left _ _
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hk.trans hb
  have hbd : 1 < (b : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp (hn.trans_le (Nat.cast_le.mpr (le_max_right k n)))
  have he : 1 / (4 * (b : ℝ)) + δ / 2 ≤ δ := by
    have h : 1 / (4 * (b : ℝ)) ≤ δ / 2 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  obtain ⟨H₁,h₁⟩ := Filter.eventually_atTop.1 (eventually_log_power 2 (δ / 2) (by positivity))
  refine ⟨b,hb,H₁,?_⟩
  intro H hH h4
  have h1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hp := h₁ H hH
  rw [Real.rpow_two] at hp
  have hs : (Real.log H) ^ 2 ≤ (H : ℝ) ^ (δ / 2) := by nlinarith [sq_nonneg (Real.log H)]
  refine (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (Nat.cast_nonneg H) _)).trans ?_
  rw [← Real.rpow_add (by linarith : (0 : ℝ) < H)]
  exact Real.rpow_le_rpow_of_exponent_le h1 he

lemma exceptional_bound {b k K₁ K₂ H : ℕ} {ε ρ : ℝ} (hk : 1 ≤ k) (hb : k ≤ b)
    (he : ρ * (2 * (b : ℝ) + 4) = ε) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht : ExcThresholds b (K₁+K₂) ε ρ H)
    (Y : Fin k → ℝ) (hY : ∀ i, 1 ≤ Y i) (hp : (∏ i, Y i) < (H : ℝ))
    (hsize : ∀ i, (H : ℝ) ^ (1 / (4 * (b : ℝ))) * (Real.log H) ^ 2 ≤ Y i) (fl : Bool) :
    |∑ u ∈ (Ioo 0 H).filter (fun u => ¬ typBlock ρ K₁ H u ∧ ¬ typBlock ρ K₂ H (H-u)),
      coeff (windows H Y 2) u * parity fl (H-u)| ≤
      countConst (K₁+K₂) ^ k * ((H : ℝ) / (Real.log H) ^ (((k : ℝ)+1)/2-ε)) := by
  have hm : |∑ u ∈ (Ioo 0 H).filter (fun u => ¬ typBlock ρ K₁ H u ∧ ¬ typBlock ρ K₂ H (H-u)),
      coeff (windows H Y 2) u * parity fl (H-u)| ≤
      (Real.log H) ^ (ρ / 8) * tupleCost (K₁+K₂) k H ρ := by
    cases k with
    | zero => omega
    | succ ℓ => exact exceptional_raw (hk.trans hb) hρ0 hρ1 ht Y hY hp hsize fl
  let L := Real.log (H : ℝ)
  let a := 1 / 2 - ρ / 4
  let C := countConst (K₁+K₂)
  have hL : 1 ≤ L := by linarith [ht.hL100]
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hscale : ((k : ℝ)+1)/2-ε ≤ a * k + a - ρ / 8 := by
    have hb' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hb) hρ0.le
    unfold a
    nlinarith
  refine hm.trans ?_
  calc
    L ^ (ρ / 8) * tupleCost (K₁+K₂) k H ρ =
        C ^ k * ((H : ℝ) / L ^ (a * k + a - ρ / 8)) := by
      change L ^ (ρ / 8) * ((C / L ^ a) ^ k * H / L ^ a) = _
      rw [Real.rpow_sub hl (a*k+a) (ρ/8),Real.rpow_add hl,Real.rpow_mul_natCast hl.le,div_pow]
      have h1 := (Real.rpow_pos_of_pos hl (ρ/8)).ne'
      have h2 := (Real.rpow_pos_of_pos hl a).ne'
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hl _)
        (Real.rpow_le_rpow_of_exponent_le hL hscale)) (pow_nonneg (countConst_pos _).le _)

end ReflectedWindow

/- The first typical term, the one-coordinate reflection, and the final
three-way split. The remaining estimate is stated for all positive savings. -/
namespace ReflectedWindow

open Filter
variable {k K K₁ K₂ H : ℕ} {ρ δ ε A : ℝ}

abbrev miss (ρ : ℝ) (K H : ℕ) := fun n => ¬ typBlock ρ K H n

def Secondary (k K₁ : ℕ) (δ ρ A : ℝ) : Prop :=
  ∃ K₂ : ℕ, 1 ≤ K₂ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, Even H →
    ∀ (Y : Fin k → ℝ) (b : Bool), (∀ i, (H : ℝ) ^ δ ≤ Y i) →
      |typSum H H ρ K₂ (mask (miss ρ K₁ H) (coeff (windows H Y 2))) (parity b)| ≤
        C * saved H A

lemma split_correlation (H K₁ K₂ : ℕ) (ρ : ℝ) (g f : ℕ → ℝ) :
    ∑ u ∈ Ioo 0 H, g u * f (H-u) =
      typSum H H ρ K₁ f g +
      typSum H H ρ K₂ (mask (miss ρ K₁ H) g) f +
      ∑ u ∈ (Ioo 0 H).filter (fun u => ¬ typBlock ρ K₁ H u ∧ ¬ typBlock ρ K₂ H (H-u)),
        g u * f (H-u) := by
  unfold typSum
  simp only [sum_filter]
  rw [sum_reflect H (fun n => if typBlock ρ K₁ H (H-n) then f n * g (H-n) else 0),
      ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [Nat.sub_sub_self (mem_Ioo.mp hu).2.le]
  by_cases h : typBlock ρ K₁ H u <;> by_cases h' : typBlock ρ K₂ H (H-u) <;>
    simp [mask,miss,h,h',mul_comm]

lemma primary_bound (hGRH : GoldbachQuasiRh.q7f (1/2)) (hk : 1 ≤ k)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hA : 0 < A) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, Even H →
      ∀ (Y : Fin k → ℝ) (b : Bool), (∀ i, (H : ℝ) ^ δ ≤ Y i) →
        |typSum H H ρ K (parity b) (coeff (windows H Y 2))| ≤ C * saved H A := by
  obtain ⟨C,hC,hap⟩ := ap_windows hGRH k hk
  obtain ⟨K,hK,B,hB,H₀,h₀,h₂⟩ := second_bound k hk δ ρ hδ hρ hρ1
    (vExp k A) (A+1) (vExp_pos _ hA) (by linarith)
  obtain ⟨D,hD,h⟩ := typical_bound hC hk hK hρ hρ1 hA hB
  refine ⟨K,hK,D,hD,?_⟩
  filter_upwards [h,eventually_ge_atTop H₀] with H ht hH
  intro hev Y b hY
  have h4 := h₀.trans hH
  have hmask : mask (fun _ => True) (parity b) = parity b := by ext; simp [mask]
  have hb := ht H le_rfl _ (abs_coeff_le (windows_pos H Y 2))
    (hap H (by omega) Y 2 H le_rfl) (h₂ H hH hev Y 2 hY)
    (fun _ => True) (fun _ _ _ _ => Iff.rfl) b
  rwa [hmask] at hb

def prefixEnd (H : ℕ) (x : ℝ) := min H (⌊x⌋₊ + 1)

lemma prefixEnd_iff {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    n ∈ Ioo 0 (prefixEnd H x) ↔ n ∈ Ioo 0 H ∧ (n : ℝ) ≤ x := by
  rw [mem_Ioo,prefixEnd,lt_min_iff,mem_Ioo,Nat.lt_succ_iff,Nat.le_floor_iff hx,and_assoc]

lemma prefixEnd_window (Y : Fin 1 → ℝ) (hy : 0 ≤ Y 0) (P : ℕ → Prop) (g : ℕ → ℝ) :
    typSum H H ρ K (mask P (coeff (windows H Y 2))) g =
    typSum H (prefixEnd H (Y 0 * 2)) ρ K (mask P (parity false)) g -
    typSum H (prefixEnd H (Y 0)) ρ K (mask P (parity false)) g := by
  let T := (Ioo 0 H).filter fun n => typBlock ρ K H (H-n)
  have ht (x) (hx : 0 ≤ x) :
      (Ioo 0 (prefixEnd H x)).filter (fun n => typBlock ρ K H (H-n)) =
        T.filter (fun n : ℕ => (n : ℝ) ≤ x) := by
    ext n
    simp only [T,mem_filter,prefixEnd_iff hx]
    tauto
  unfold typSum
  rw [ht _ (by positivity : 0 ≤ Y 0 * 2),ht _ hy,sum_filter (s := T),sum_filter (s := T),
    ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have h := mem_Ioo.mp (mem_filter.mp hn).1
  have hw : n ∈ windows H Y 2 0 ↔ Y 0 < (n : ℝ) ∧ (n : ℝ) ≤ Y 0*2 := by
    rw [windows,mem_window,and_iff_right (show 1 ≤ n ∧ n ≤ H from ⟨h.1,h.2.le⟩)]
  simp only [mask,coeff_single,atom,hw,parity,Bool.false_eq_true,ite_false]
  by_cases h₁ : (n : ℝ) ≤ Y 0
  · have h₂ : (n : ℝ) ≤ Y 0 * 2 := by linarith
    simp [h₁,h₂,not_lt_of_ge h₁]
  · simp only [h₁,lt_of_not_ge h₁,true_and,ite_false,sub_zero]
    split_ifs <;> simp

lemma secondary_single (hGRH : GoldbachQuasiRh.q7f (1/2)) (K₁ : ℕ)
    (δ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hA : 0 < A) :
    Secondary 1 K₁ δ ρ A := by
  obtain ⟨C,hC,hap⟩ := ap_parity hGRH
  obtain ⟨K,hK,B,hB,H₀,_,h₂⟩ := parity_second ρ hρ hρ1 (vExp 1 A) (A+1)
    (vExp_pos _ hA) (by linarith)
  obtain ⟨D,hD,h⟩ := typical_bound hC le_rfl hK hρ hρ1 hA hB
  refine ⟨K,hK,2*D,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop H₀,eventually_ge_atTop 16] with H ht hH h16
  intro hev Y b hY
  have hy : 0 ≤ Y 0 := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans (hY 0)
  have hs := stable_exclusion K₁ h16 hρ hρ1 (thin_le_thick (by omega) hρ)
  have hb (x : ℝ) := ht (prefixEnd H x) (min_le_left _ _) (parity b) (parity_tau b)
    (hap H (by omega) b _ (min_le_left _ _)) (h₂ H hH hev b) _ hs false
  rw [prefixEnd_window Y hy]
  exact (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (by ring))

lemma reduction (hGRH : GoldbachQuasiRh.q7f (1/2)) (hk : 1 ≤ k) (hδ : 0 < δ)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hsec : ∀ K₁ : ℕ, ∀ ρ A : ℝ, 0 < ρ → ρ < 1 → 0 < A → Secondary k K₁ δ ρ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      ∀ (Y : Fin k → ℝ) (b : Bool), (∀ i, (H : ℝ) ^ δ ≤ Y i) → (∏ i, Y i) < (H : ℝ) →
        |∑ u ∈ Ioo 0 H, coeff (windows H Y 2) u * parity b (H-u)| ≤
          C * saved H (((k : ℝ)+1)/2-ε) := by
  obtain ⟨d,hkd,Hd,hd⟩ := sieve_depth k hk δ hδ
  let ρ := ε / (2 * (d : ℝ) + 4)
  let A := ((k : ℝ)+1)/2-ε
  have he : ρ * (2 * (d : ℝ)+4) = ε := div_mul_cancel₀ _ (by positivity)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ1 : ρ < 1 := (div_lt_iff₀ (by positivity : 0 < 2*(d : ℝ)+4)).mpr (by linarith)
  have hA : 0 < A := by
    have : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    unfold A
    linarith
  obtain ⟨K₁,hK₁,C₁,hC₁,h₁⟩ := primary_bound hGRH hk hδ hρ hρ1 hA
  obtain ⟨K₂,_,C₂,hC₂,h₂⟩ := hsec K₁ ρ A hρ hρ1 hA
  obtain ⟨Ht,h4,ht⟩ := eventually_exc_thresholds d (K₁+K₂) (hk.trans hkd) (by omega) ε hε hε1
  let C₃ := countConst (K₁+K₂)^k
  have hC₃ : 0 < C₃ := pow_pos (countConst_pos _) _
  have hb : ∀ᶠ H : ℕ in atTop, 4 ≤ H ∧ ∀ _ : Even H, ∀ (Y : Fin k → ℝ) (b : Bool),
      (∀ i, (H : ℝ) ^ δ ≤ Y i) → (∏ i, Y i) < (H : ℝ) →
        |∑ u ∈ Ioo 0 H, coeff (windows H Y 2) u * parity b (H-u)| ≤
          (C₁+C₂+C₃) * saved H A := by
    filter_upwards [h₁,h₂,eventually_ge_atTop Hd,eventually_ge_atTop Ht] with H hp hs hHd hHt
    have hH := h4.trans hHt
    refine ⟨hH,?_⟩
    intro hev Y b hY hprod
    have hy (i) : 1 ≤ Y i := (Real.one_le_rpow
      (by exact_mod_cast (by omega : 1 ≤ H) : (1:ℝ) ≤ H) hδ.le).trans (hY i)
    have h₃ := exceptional_bound (K₁ := K₁) (K₂ := K₂) hk hkd he hρ hρ1 (ht H hHt)
      Y hy hprod (fun i => (hd H hHd hH).trans (hY i)) b
    rw [split_correlation H K₁ K₂ ρ]
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (hp hev Y b hY) (hs hev Y b hY))) h₃).trans_eq
        (by unfold C₃ saved logN A; ring))
  obtain ⟨H₀,h₀⟩ := eventually_atTop.mp hb
  exact ⟨_,by positivity, H₀,(h₀ H₀ le_rfl).1,fun H h => (h₀ H h).2⟩

end ReflectedWindow
