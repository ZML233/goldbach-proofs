import Conjectures.Goldbach.DswResidual.LowUnsignedCountsHSDefs
import Conjectures.TwinPrimes.OddtwinBoxMinimumTube

-- Copy of OddtwinLowUnsignedCounts.HSStrip by zcxiaobao; module and space names changed only (HalfSelected to HalfSelectedLow).
/- SPDX-License-Identifier: Apache-2.0
Source: CGandGameEngineLearner/goldbach-proofs, OddtwinHalfSelectedSwitch (PR #13068,
a399d7a2791003b33ef914a740fd632ef1fedd6a), contributor kanfanle233.
Adapted for this proof with local module references and names. -/

namespace HalfSelectedLow
open Hat EightSecondProof Finset Polynomial FqtShort
open scoped Classical
noncomputable section

def stripBit (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∃ U : Finset ↥(mLabels m), 1/2 - κ^256 < Hat.mass n m U ∧ Hat.mass n m U ≤ 1/2
    then 1 else 0

namespace Strip
open TubeSieve

private def indices (δ : ℝ) (n z : ℕ) :=
  (Icc ⌊(1/2 - δ) * (n : ℝ)⌋₊ (n / 2)).filter fun l => 8*z ≤ l ∧ l + 8*z ≤ n

set_option maxRecDepth 4096 in
private lemma indices_card {δ : ℝ} {n z : ℕ} (hd : 2 ≤ δ * n) :
    ((indices δ n z).card : ℝ) ≤ 2 * δ * n := by
  unfold indices
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [Nat.card_Icc]
  by_cases h : ⌊(1/2 - δ) * (n : ℝ)⌋₊ ≤ n / 2 + 1
  · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
    have hu : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
    have hl := Nat.lt_floor_add_one ((1/2 - δ) * (n : ℝ))
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
    linarith

set_option maxRecDepth 4096 in
private lemma indices_mem {δ : ℝ} {n z l : ℕ} (hd : δ ≤ 1/4)
    (hn : 0 < (n : ℝ)) (hz : 1000*z ≤ n)
    (hl : 1/2 - δ < (l : ℝ)/n) (hu : (l : ℝ)/n ≤ 1/2) : l ∈ indices δ n z := by
  have hl' := (lt_div_iff₀ hn).mp hl
  have hu' := (div_le_iff₀ hn).mp hu
  have h1 : n ≤ 4*l := by
    have hδ := mul_le_mul_of_nonneg_right hd hn.le
    exact_mod_cast (show (n : ℝ) ≤ 4*(l : ℝ) by linarith)
  have h2 : 2*l ≤ n := by exact_mod_cast (show 2*(l : ℝ) ≤ n by linarith)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.floor_le_of_le hl'.le, by omega⟩, by omega⟩

set_option maxRecDepth 4096 in
private lemma witness {κ : ℝ} {n : ℕ} {m : Multiset ℕ} (hb : stripBit κ n m ≠ 0) :
    ∃ u ≤ m, 1/2 - κ^256 < (u.sum : ℝ)/n ∧ (u.sum : ℝ)/n ≤ 1/2 := by
  unfold stripBit at hb
  split at hb
  next h =>
    obtain ⟨S,hS⟩ := h
    let f : ↥(mLabels m) → ℕ := fun x => x.1.1
    have hstored : (univ : Finset ↥(mLabels m)).val.map f = m := TubeSieve.stored m
    refine ⟨S.val.map f, (Multiset.map_le_map (f := f)
      (Finset.val_le_iff.mpr (subset_univ S))).trans_eq hstored, ?_⟩
    rw [← sum_eq_multiset_sum, Nat.cast_sum, sum_div]
    exact hS
  next => contradiction

variable {F : Type} [Field F] [Fintype F]
section
variable [DecidableEq F]

-- 固定第一侧除子，第二侧仅要求没有小素因子。
private def layer (n z : ℕ) (r : F[X]) (l : ℕ) :=
  (allowed F z l).biUnion fun A => sliced z n r A 1

private def band (δ : ℝ) (n z : ℕ) (r : F[X]) :=
  (indices δ n z).biUnion (layer n z r)

set_option maxRecDepth 4096 in
private lemma layer_bound (ho : Odd (Fintype.card F)) {r : F[X]} (hr : r ≠ 0)
    {z l n : ℕ} (hz : 0 < z) (hl : 8*z ≤ l) (hd : l + 8*z ≤ n) :
    ((layer n z r l).card : ℝ) * (z+1 : ℝ)^3 ≤
      4 * orderF F ^ n * (TubeSieve.sing r / TubeSieve.sing (1 : F[X])) := by
  have hone : (1 : F[X]) ∈ allowed F z 0 := by
    refine mem_filter.mpr ⟨mem_mon.mpr ⟨monic_one, natDegree_one⟩, ?_⟩
    intro p hp hdvd
    exact (TubeSieve.good F z p hp).2.not_isUnit (isUnit_of_dvd_one hdvd)
  let t := (z+1 : ℝ)
  let V := 2 * orderF F ^ (n-l) * (TubeSieve.sing r / TubeSieve.sing (1 : F[X]))
  have hq : 0 < orderF F := zero_lt_one.trans order_gt
  have h1 := sing_pos ho (one_ne_zero (α := F[X]))
  have h2 := sing_pos ho hr
  have hv : 0 ≤ V := by unfold V; positivity
  have h : ((layer n z r l).card : ℝ) * t^2 ≤ (allowed F z l).card * V :=
    union_bound _ _ (sq_nonneg _) fun _ ha =>
      two_bound ho hr hz (show l + 0 + 8*z ≤ n by omega) ha hone
  calc
    _ = ((layer n z r l).card : ℝ) * t^2 * t := by unfold t; ring
    _ ≤ ((allowed F z l).card : ℝ) * V * t :=
      mul_le_mul_of_nonneg_right h (by unfold t; positivity)
    _ = ((allowed F z l).card : ℝ) * t * V := mul_right_comm _ _ _
    _ ≤ (2 * orderF F ^ l) * V := mul_le_mul_of_nonneg_right (one_bound ho hz hl) hv
    _ = 4 * (orderF F ^ l * orderF F ^ (n-l)) *
        (TubeSieve.sing r / TubeSieve.sing (1 : F[X])) := by unfold V; ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega : l ≤ n)]

set_option maxRecDepth 4096 in
private lemma band_bound (ho : Odd (Fintype.card F)) {r : F[X]} (hr : r ≠ 0)
    {z n : ℕ} (hz : 0 < z) {δ : ℝ} (hd : 2 ≤ δ*n) :
    ((band δ n z r).card : ℝ) * (z+1 : ℝ)^3 ≤ 2 * δ * n *
      (4 * orderF F ^ n * (TubeSieve.sing r / TubeSieve.sing (1 : F[X]))) := by
  have hq : 0 < orderF F := zero_lt_one.trans order_gt
  have h1 := sing_pos ho (one_ne_zero (α := F[X]))
  have h2 := sing_pos ho hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (indices_card (z := z) hd) (by positivity))
  refine union_bound _ _ (by positivity) fun l hl => ?_
  exact layer_bound ho hr hz (mem_filter.mp hl).2.1 (mem_filter.mp hl).2.2

private def term (κ : ℝ) (n z : ℕ) (s : Fˣ) (h x : F[X]) : ℝ :=
  let y := C (s:F) * x + h
  if y.Monic ∧ y.natDegree = n ∧ Squarefree (x*y) ∧
      (∀ j ∈ shape x, z < j) ∧ (∀ j ∈ shape y, z < j) then
    stripBit κ n (shape x) * 1 else 0

set_option maxRecDepth 4096 in
private lemma term_mem {κ : ℝ} {n z : ℕ} (hd : κ^256 ≤ 1/4)
    (hn : 0 < (n : ℝ)) (hz : 1000*z ≤ n) (s : Fˣ) (h : F[X]) {x : F[X]}
    (hx : x ∈ mon F n) (ht : term κ n z s h x ≠ 0) :
    x ∈ band (κ^256) n z (translate s h) := by
  unfold term at ht
  dsimp only at ht
  split at ht
  next hy =>
    obtain ⟨hm, _, _, hf, hg⟩ := hy
    have hx' := (mem_mon.mp hx).1
    have hfree := shape_free hx' hf
    obtain ⟨u, hu, hl, hu'⟩ := witness (left_ne_zero_of_mul ht)
    obtain ⟨A,ha,hax⟩ := choose_anchor hx' hfree hu
    have hdeg := indices_mem (δ := κ^256) (l := u.sum) hd hn hz hl hu'
    refine mem_biUnion.mpr ⟨u.sum, hdeg, ?_⟩
    refine mem_biUnion.mpr ⟨A,ha,mem_filter.mpr ⟨hx, isCoprime_one_right, hax,
      one_dvd _, hfree, ?_⟩⟩
    exact fun p hp hp' => shape_free hm hg p hp ((trans_dvd s h x p).mp hp')
  next => contradiction

set_option maxRecDepth 4096 in
private lemma raw_bound {κ : ℝ} {n z : ℕ} (hd : κ^256 ≤ 1/4)
    (hn : 0 < (n : ℝ)) (hz : 1000*z ≤ n) (s : Fˣ) (h : F[X]) :
    (∑ x, term κ n z s h (TubeSieve.enc n x)) ≤
      ((band (κ^256) n z (translate s h)).card : ℝ) := by
  rw [mon_sum, ← sum_filter_ne_zero]
  let T := (mon F n).filter fun x => term κ n z s h x ≠ 0
  have hs : T ⊆ band (κ^256) n z (translate s h) :=
    fun x hx => term_mem hd hn hz s h (mem_filter.mp hx).1 (mem_filter.mp hx).2
  calc
    _ ≤ ∑ _x ∈ T, (1 : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      unfold term stripBit
      dsimp only
      split_ifs <;> norm_num
    _ = (T.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hs)

end

set_option maxRecDepth 4096 in
private lemma scale {q s S n t x b κ δ : ℝ} (hq : 0 < q) (hs : 0 < s)
    (hS : 0 < S) (hn : 0 < n) (ht : 0 ≤ t) (hk : 0 < κ)
    (hb : κ*n ≤ b) (hx : x ≤ t) (hw : t*b^3 ≤ 2*δ*n*(4*q*(s/S))) :
    n^2/(q*s)*x ≤ 8*δ/(S*κ^3) := by
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 3) ht).trans hw
  calc
    _ ≤ n^2/(q*s)*t := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = t*(κ*n)^3 * (1/(q*s*κ^3*n)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/(q*s*κ^3*n))
    _ = _ := by field_simp; ring

set_option maxRecDepth 4096 in
lemma estimate (ho : Odd (Fintype.card F)) {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/1000) :
    ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : F[X]), h ≠ 0 →
      Hat.emp κ n s h (stripBit κ n) (fun _ => 1) ≤
        8 * κ^256 / (TubeSieve.sing (1 : F[X]) * κ^3) := by
  have hd : κ^256 ≤ 1/4 :=
    (pow_le_of_le_one hk.le (by linarith) (by decide : 256 ≠ 0)).trans (by linarith)
  have hq : 0 < orderF F := zero_lt_one.trans order_gt
  have hs := sing_pos ho (one_ne_zero (α := F[X]))
  have hδ : 0 < κ^256/2 := div_pos (pow_pos hk _) (by norm_num)
  filter_upwards [cuts (δ := κ^256/2) hk hk' hδ] with n hn
  obtain ⟨hn,hz,hz',hu,hw⟩ := hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hwidth : 2 ≤ κ^256 * (n : ℝ) := by
    linarith only [hw, Nat.cast_nonneg (α := ℝ) n.sqrt]
  intro s h hh
  change (n : ℝ)^2/(orderF F ^ n * series h) *
    (∑ x, term κ n (cutoff κ n) s h (TubeSieve.enc n x)) ≤ _
  rw [series_eq]
  have hb := band_bound ho (trans_ne s hh) hz hwidth
  rw [trans_sing] at hb
  exact scale (pow_pos hq n) (sing_pos ho hh) hs hn' (Nat.cast_nonneg _) hk hu.le
    (raw_bound hd hn' hz' s h) hb

end Strip

set_option maxRecDepth 4096 in
lemma strip_bound {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : F[X]), Hat.good n s h →
        Hat.emp κ n s h (stripBit κ n) (fun _ => 1) ≤ ε * κ^192 := by
  classical
  have ho := TubeSieve.parity h2
  let S := TubeSieve.sing (1 : F[X])
  have hs : 0 < S := TubeSieve.sing_pos ho one_ne_zero
  refine ⟨min (1/1000) (ε*S/8), lt_min (by norm_num) (by positivity), fun κ hk hkle => ?_⟩
  obtain ⟨hk',hε⟩ := le_min_iff.mp hkle
  have h61 : κ^61 ≤ ε*S/8 :=
    (pow_le_of_le_one hk.le (by linarith) (by decide : 61 ≠ 0)).trans hε
  have hh61 : 8*κ^61/S ≤ ε := (div_le_iff₀ hs).mpr (by linarith)
  filter_upwards [Strip.estimate ho hk hk'] with n hn
  intro s h hh
  calc
    _ ≤ 8 * κ^256 / (S * κ^3) := hn s h hh.1
    _ = 8 * κ^61 / S * κ^192 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hh61 (by positivity)

end
end HalfSelectedLow
