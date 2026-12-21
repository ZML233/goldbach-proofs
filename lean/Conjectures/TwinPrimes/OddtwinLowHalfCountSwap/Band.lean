import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Conjectures.TwinPrimes.OddtwinBoxMinimumTube
import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Tail

section
/- Adapted from goldbach-proofs, Apache-2.0, OddtwinHalfSelectedSwitch.Defs.
   Specialized to the low-band proof and moved into LowBandAux. -/
namespace LowBandAux
open Hat EightSecondProof Finset
open scoped Classical
noncomputable section

def raw (I : Set ℝ) (g : ℝ → ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    if mass n m S ∈ I then g (mass n m S) * (-1:ℝ)^Sᶜ.card else 0

def restricted (I : Set ℝ) (g : ℝ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∀ j ∈ m, Hat.y κ n < j then raw I g n m else 0

lemma raw_bound (I : Set ℝ) (g : ℝ → ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (n : ℕ) (m : Multiset ℕ) : |raw I g n m| ≤ (2:ℝ)^m.card := by
  unfold raw
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans_eq ?_
  · split
    next h => rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]; exact hg _ h
    · norm_num
  · rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

lemma restricted_bound (I : Set ℝ) (g : ℝ → ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : |restricted I g κ n m| ≤ (2:ℝ)^m.card := by
  unfold restricted
  split
  · exact raw_bound I g hg n m
  · rw [abs_zero]; positivity

end
end LowBandAux
end

section
/- Adapted from goldbach-proofs, Apache-2.0, OddtwinHalfSelectedSwitch.Small.
   Specialized to the low-band proof and moved into LowBandAux. -/
namespace LowBandAux
open Filter Topology

lemma small : ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ N : ℕ, (8:ℝ)^N ≤ (((κ^512)⁻¹ ^ 516)^8) → κ*(N:ℝ) ≤ 1/100 := by
  have h8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun κ : ℝ => Real.log κ * κ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have he : ∀ᶠ κ : ℝ in 𝓝[>] 0, -(Real.log 8 / (100*8*516*512)) < Real.log κ * κ :=
    ht.eventually (lt_mem_nhds (neg_neg_of_pos (by positivity)))
  obtain ⟨k, hk, hk'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨k, hk, fun κ hκ hκk N hN => ?_⟩
  have hlog : -(Real.log 8 / (100*8*516*512)) < Real.log κ * κ := hk' ⟨hκ, hκk⟩
  have h := Real.log_le_log (by positivity) hN
  rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, Real.log_pow] at h
  push_cast at h
  apply le_of_mul_le_mul_right _ h8
  linarith only [hlog, mul_le_mul_of_nonneg_right h hκ.le]

end LowBandAux
end

section
/- Adapted from goldbach-proofs, Apache-2.0, OddtwinHalfSelectedSwitch.Mark.
   Specialized to the low-band proof and moved into LowBandAux. -/
namespace LowBandAux

open Hat EightSecondProof Finset
open scoped Classical

noncomputable section

def W (I : Set ℝ) (g : ℝ → ℝ) (κ : ℝ) : Hat.Mark := by
  intro n ι inst deg S
  let A := S.filter fun x => Hat.y κ n < deg x
  let B := S \ A
  exact if (∑ x ∈ A, (deg x : ℝ) / n) ∈ I ∧ (∑ x ∈ B, (deg x : ℝ) / n) ≤ 1/100
    then g (∑ x ∈ A, (deg x : ℝ) / n) else 0

lemma W_bound (I : Set ℝ) (g : ℝ → ℝ) (κ : ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (n : ℕ) {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι) :
    |W I g κ n deg S| ≤ 1 := by
  dsimp only [W]
  split
  next ht => exact hg _ ht.1
  next => norm_num

private lemma cancel_label {α : Type} [Fintype α] [DecidableEq α] (a : α)
    (f : Finset α → ℝ) (hf : ∀ S, f (insert a S) = f S) :
    (∑ S, f S * (-1 : ℝ)^Sᶜ.card) = 0 := by
  rw [← sum_filter_add_sum_filter_not _ (fun S : Finset α => a ∈ S),
    ← eq_neg_iff_add_eq_zero, ← sum_neg_distrib]
  refine sum_bij' (fun S _ => S.erase a) (fun T _ => insert a T)
    (fun S _ => by simp) (fun T _ => by simp)
    (fun S hS => insert_erase (mem_filter.mp hS).2)
    (fun T hT => erase_insert (mem_filter.mp hT).2) ?_
  intro S hS
  have ha : a ∈ S := (mem_filter.mp hS).2
  have hc : a ∉ Sᶜ := by simp [ha]
  have h := hf (S.erase a)
  rw [insert_erase ha] at h
  rw [h, compl_erase, card_insert_of_notMem hc, pow_succ]
  ring

private lemma small_mass (κ : ℝ) (n : ℕ) (m : Multiset ℕ)
    (hk : 0 < κ) (hm : κ * m.card ≤ 1/100) (S : Finset ↥(mLabels m)) :
    (∑ x ∈ S \ S.filter (fun x => Hat.y κ n < x.1.1), (x.1.1 : ℝ) / n) ≤ 1/100 := by
  let B := S \ S.filter (fun x => Hat.y κ n < x.1.1)
  have hsmall (x : ↥(mLabels m)) (hx : x ∈ B) : (x.1.1 : ℝ) / n ≤ κ := by
    obtain ⟨hS, hnA⟩ := mem_sdiff.mp hx
    have hy : x.1.1 ≤ Hat.y κ n := le_of_not_gt fun h => hnA (mem_filter.mpr ⟨hS, h⟩)
    have hf : x.1.1 ≤ ⌊κ * (n : ℝ)⌋₊ := hy.trans (min_le_left _ _)
    by_cases hn : n = 0
    · simp [hn, hk.le]
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (div_le_iff₀ hn').mpr ((Nat.cast_le.mpr hf).trans (Nat.floor_le (by positivity)))
  have hcard : B.card ≤ m.card := by
    simpa only [Fintype.card_coe, card_mLabels] using card_le_univ B
  calc
    _ ≤ ∑ _ ∈ B, κ := sum_le_sum hsmall
    _ = κ * B.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ κ * m.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hk.le
    _ ≤ _ := hm

lemma equal (I : Set ℝ) (g : ℝ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ)
    (hk : 0 < κ) (hm : κ * m.card ≤ 1/100) :
    Hat.Z (W I g κ) n m = restricted I g κ n m := by
  let p := fun x : ↥(mLabels m) => Hat.y κ n < x.1.1
  let : DecidablePred p := fun x => inferInstanceAs (Decidable (Hat.y κ n < x.1.1))
  have hw (S : Finset ↥(mLabels m)) :
      W I g κ n (fun x : ↥(mLabels m) => x.1.1) S =
        if mass n m (S.filter p) ∈ I then g (mass n m (S.filter p)) else 0 := by
    simp only [W, p, mass, small_mass κ n m hk hm S, and_true]
  unfold Hat.Z restricted
  by_cases hall : ∀ j ∈ m, Hat.y κ n < j
  · rw [ite_eq_left hall, raw]
    refine sum_congr rfl fun S _ => ?_
    have he : S.filter p = S := filter_eq_self.mpr fun x _ =>
      hall x.1.1 (Multiset.count_pos.mp ((Nat.zero_le _).trans_lt ((mem_mLabels m x.1).mp x.2)))
    rw [hw, he, ite_mul, zero_mul]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨j, hj, hjy⟩ := hall
    let a : ↥(mLabels m) := ⟨(j, 0), (mem_mLabels m (j, 0)).mpr (Multiset.count_pos.mpr hj)⟩
    have ha : ¬ p a := not_lt.mpr hjy
    refine cancel_label a _ fun S => ?_
    rw [hw, hw, filter_insert, ite_eq_right ha]

end
end LowBandAux
end

section
/- Adapted from goldbach-proofs, Apache-2.0, OddtwinHalfSelectedSwitch.Strip.
   Specialized to the low-band proof and moved into LowBandAux. -/
namespace LowBandAux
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
end LowBandAux
end

section
/- Adapted from goldbach-proofs, Apache-2.0, OddtwinHalfSelectedSwitch.Narrow.
   Specialized to the low-band proof and moved into LowBandAux. -/
namespace LowBandAux
open Hat

open EightSecondProof OddGoldbach DswLeastPrime Polynomial Finset
open scoped Classical

noncomputable section


section
variable {F : Type} [Field F] [Fintype F]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma series_inverse (s : Fˣ) (h : Polynomial F) :
    sing (-C ((s : F)⁻¹) * h) = sing h := by
  have hu : IsUnit (-C ((s : F)⁻¹) : Polynomial F) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero s.ne_zero))).neg
  unfold sing
  refine tprod_congr fun π => ?_
  simp only [hu.dvd_mul_left]

private def summand (n y : ℕ) (f g : Multiset ℕ → ℝ) (P Q : Polynomial F) :=
  if Q.Monic ∧ Q.natDegree = n ∧ Squarefree (P * Q) ∧
      (∀ j ∈ typ P, y < j) ∧ (∀ j ∈ typ Q, y < j)
  then f (typ P) * g (typ Q) else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma emp_inverse {p : ℕ} [CharP F p] (hp : 3 ≤ p) {n : ℕ} (κ : ℝ)
    (s : Fˣ) (h : Polynomial F)
    (f g : Multiset ℕ → ℝ)
    (hh : h ≠ 0 ∧ h - C (1 - (s : F)) * X^n ∈ degreeLT F n) :
    emp κ n s h f g = emp κ n s⁻¹ (-C ((s : F)⁻¹) * h) g f := by
  let _ : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hv := mem_vectors.mpr (mem_degreeLT.mp hh.2)
  have hv' := mem_vectors.mpr (mem_degreeLT.mp (good_inverse s h hh).2)
  unfold emp
  rw [series_inverse]
  congr 1
  let a := dswG (s : F) h
  let b := dswG (↑(s⁻¹) : F) (-C ((s : F)⁻¹) * h)
  have hi : (↑(s⁻¹) : F) = (s : F)⁻¹ := by simp
  have ba (P : Polynomial F) : b (a P) = P := by
    dsimp only [a, b, dswG]
    rw [hi, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ s.ne_zero, map_one,
      one_mul, neg_mul, add_neg_cancel_right]
  have ab (P : Polynomial F) : a (b P) = P := by
    dsimp only [a, b, dswG]
    rw [hi, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ s.ne_zero,
      map_one, one_mul, sub_add_cancel]
  refine (TubeSieve.mon_sum n (fun P => summand n (y κ n) f g P (a P))).trans
    (Eq.trans ?_ (TubeSieve.mon_sum n (fun Q => summand n (y κ n) g f Q (b Q))).symm)
  rw [← monics_eq_mon hp n]
  refine Finset.sum_bij' (fun P _ => a P) (fun Q _ => b Q)
    (fun _ hP => G_mem_monics hv hP) (fun _ hQ => G_mem_monics hv' hQ)
    (fun P _ => ba P) (fun Q _ => ab Q) ?_
  intro P hP
  have hm := mem_monics.mp hP
  have ha : (a P).Monic ∧ (a P).natDegree = n := mem_monics.mp (G_mem_monics hv hP)
  rw [ba, summand, summand, mul_comm (a P) P, mul_comm (g (typ (a P)))]
  exact if_congr
    ⟨fun t => ⟨hm.1, hm.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩,
     fun t => ⟨ha.1, ha.2, t.2.2.1, t.2.2.2.2, t.2.2.2.1⟩⟩ rfl rfl

end


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma emp_inv {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ)
    (hh : Hat.good n s h) :
    emp κ n s h f g = emp κ n s⁻¹ (-C ((s : F)⁻¹) * h) g f := by
  have hp : 3 ≤ ringChar F := by
    have hmin := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro he
      apply h2
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [he] at heq
      simpa using heq
    omega
  exact emp_inverse hp κ s h f g hh

private def countWeight (x : Multiset ℕ) : ℝ := 2 ^ x.card

private def large (κ : ℝ) (x : Multiset ℕ) : ℝ :=
  if (κ⁻¹ ^ 12) ^ 8 < countWeight x then countWeight x else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma large_bound {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), good n s h →
        emp κ n s h (large κ) countWeight ≤ ε := by
  obtain ⟨k,hk,hb⟩ :=
    OddtwinEightTail.high_omega_tail_vanish (F := F) (TubeSieve.parity h2)
      (by norm_num : (0 : ℝ) ≤ 1)
      (f := fun _ => countWeight) (g := fun _ => countWeight)
      (fun _ m => by
        rw [one_mul]
        exact (abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^m.card)).le)
      (fun _ m => (abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^m.card)).le) he
  refine ⟨k,hk,fun κ hκ hκk => ?_⟩
  filter_upwards [hb κ hκ hκk] with n hn
  intro s h hh
  refine le_trans (le_of_eq ?_) (hn s h hh.1)
  unfold emp
  rw [show Hat.sing h = TubeSieve.sing h from TubeSieve.series_eq h]
  change (n : ℝ)^2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * _ = _
  congr 1
  refine (TubeSieve.mon_sum n (fun X =>
    let Y := C (s : F) * X + h
    if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
        (∀ j ∈ Hat.typ X, Hat.y κ n < j) ∧ (∀ j ∈ Hat.typ Y, Hat.y κ n < j)
    then large κ (Hat.typ X) * countWeight (Hat.typ Y) else 0)).trans ?_
  refine sum_congr rfl fun X _ => ?_
  dsimp only [Hat.typ, Hat.y, TubeSieve.shape, TubeSieve.cutoff, large, countWeight]
  simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  by_cases hv : (κ⁻¹ ^ 12)^8 <
      (2 : ℝ)^((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree).card
  · simp only [hv, and_true, ↓reduceIte]
  · simp only [hv, and_false, ↓reduceIte, zero_mul, ite_self]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma emp_dom {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (hh : good n s h)
    (f g b : Multiset ℕ → ℝ) (L : ℝ)
    (hb : ∀ x y, |f x * g y| ≤ large κ x * countWeight y +
      countWeight x * large κ y + L * b x) :
    |emp κ n s h f g| ≤ emp κ n s h (large κ) countWeight +
      emp κ n s h countWeight (large κ) + L * emp κ n s h b (fun _ => 1) := by
  have hsing : 0 < Hat.sing h := by
    change 0 < TubeSieve.series h
    rw [TubeSieve.series_eq]
    exact TubeSieve.sing_pos (TubeSieve.parity h2) hh.1
  have hc : 0 ≤ (n : ℝ)^2 / ((Fintype.card F : ℝ)^n * Hat.sing h) := by positivity
  unfold emp
  rw [abs_mul, abs_of_nonneg hc, ← mul_add, mul_left_comm L, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hc
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  dsimp only
  split
  · rw [mul_one]
    exact hb _ _
  · simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma trunc_bound (κ : ℝ) (n : ℕ) (f g : Multiset ℕ → ℝ)
    (hf : ∀ m, |f m| ≤ (2 : ℝ)^m.card) (hg : ∀ m, |g m| ≤ (2 : ℝ)^m.card)
    (hs : ∀ m, f m ≠ 0 → ∃ U : Finset ↥(mLabels m),
      1/2 - κ^256 < mass n m U ∧ mass n m U ≤ 1/2) (x y : Multiset ℕ) :
    |f x * g y| ≤ large κ x * countWeight y + countWeight x * large κ y +
      ((κ⁻¹ ^ 12)^8)^2 * stripBit κ n x := by
  have hw (m) : 0 ≤ countWeight m := by unfold countWeight; positivity
  have hl (m) : 0 ≤ large κ m := by
    unfold large
    split
    · exact hw m
    · exact le_rfl
  have ht : 0 ≤ stripBit κ n x := by unfold stripBit; split <;> norm_num
  have hb : |f x * g y| ≤ countWeight x * countWeight y := by
    rw [abs_mul]
    exact mul_le_mul (hf x) (hg y) (abs_nonneg _) (hw x)
  by_cases hx : (κ⁻¹ ^ 12)^8 < countWeight x
  · rw [show large κ x = countWeight x from ite_eq_left hx]
    exact hb.trans ((le_add_of_nonneg_right (mul_nonneg (hw x) (hl y))).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ht)))
  by_cases hy : (κ⁻¹ ^ 12)^8 < countWeight y
  · rw [show large κ y = countWeight y from ite_eq_left hy]
    exact hb.trans ((le_add_of_nonneg_left (mul_nonneg (hl x) (hw y))).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ht)))
  refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (hl x) (hw y))
    (mul_nonneg (hw x) (hl y))) ?_
  by_cases hfx : f x = 0
  · rw [hfx,zero_mul,abs_zero]
    exact mul_nonneg (sq_nonneg _) ht
  rw [stripBit, ite_eq_left (hs x hfx), mul_one, sq]
  exact hb.trans (mul_le_mul (le_of_not_gt hx) (le_of_not_gt hy) (hw y)
    ((hw x).trans (le_of_not_gt hx)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma narrow (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (g : ℕ → Multiset ℕ → ℝ)
    (hf : ∀ κ n m, |f κ n m| ≤ (2 : ℝ)^m.card)
    (hg : ∀ n m, |g n m| ≤ (2 : ℝ)^m.card)
    (hs : ∀ κ n m, f κ n m ≠ 0 → ∃ U : Finset ↥(mLabels m),
      1/2 - κ^256 < mass n m U ∧ mass n m U ≤ 1/2) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (f κ n) (g n)) := by
  intro ε hε
  obtain ⟨kt,hkt,ht⟩ := large_bound h2 (by positivity : 0 < ε/3)
  obtain ⟨ks,hks,hb⟩ := strip_bound h2 (by positivity : 0 < ε/3)
  refine ⟨min kt ks, lt_min hkt hks, fun κ hκ hkk => ?_⟩
  obtain ⟨hkt',hks'⟩ := le_min_iff.mp hkk
  filter_upwards [ht κ hκ hkt', hb κ hκ hks'] with n htn hbn
  intro s h hh
  refine (emp_dom h2 κ n s h hh (f κ n) (g n) (stripBit κ n)
    (((κ⁻¹ ^ 12)^8)^2) (trunc_bound κ n (f κ n) (g n) (hf κ n) (hg n) (hs κ n))).trans ?_
  have hrev : emp κ n s h countWeight (large κ) ≤ ε/3 := by
    rw [emp_inv h2 κ n s h countWeight (large κ) hh]
    exact htn s⁻¹ _ (good_inverse s h hh)
  have hsmall : ((κ⁻¹ ^ 12)^8)^2 * emp κ n s h (stripBit κ n) (fun _ => 1) ≤ ε/3 := by
    refine (mul_le_mul_of_nonneg_left (hbn s h hh) (sq_nonneg _)).trans_eq ?_
    have hc : ((κ⁻¹ ^ 12)^8)^2 * κ^192 = 1 := by
      rw [← pow_mul, ← pow_mul]
      change (κ⁻¹)^192 * κ^192 = 1
      rw [← mul_pow, inv_mul_cancel₀ hκ.ne', one_pow]
    rw [mul_left_comm, hc, mul_one]
  linarith only [htn s h hh, hrev, hsmall]

end
end LowBandAux
end
