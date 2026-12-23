import Conjectures.TriangleLogSaving.Pf16.Setup
import Conjectures.TriangleLogSaving.Pf16.Differences
import Conjectures.TriangleLogSaving.Pf16.Translation

-- RevVec
noncomputable section
namespace Six
open scoped Classical

def revVec (X : ℕ) (T : Finset ℕ) (d y i : ℕ) : ℝ :=
  if i ≤ 2*X-1-y ∧ domain (2*X-1-y-i) y ∧ domain (2*X-1-y-i) (y+d)
  then PF.chi (diff T y (y+d)) (2*X-1-y-i) else 0

end Six
end

-- RevInterval
noncomputable section
namespace Six
open scoped Classical symmDiff
open PF (pairRoots effective signP loc fieldProd chi a loc_symmDiff window ip)

/- The pointwise identities below are from our PF17 VDPair proof, applied
   here before summing over the reflected interval. -/
private lemma pair_nonempty {p n b : ℕ} (hp : p.Prime) (V W : Finset ℕ) :
    (pairRoots n b V W p).Nonempty ↔
      p ∈ V ∪ W ∧ ¬ (p ∈ V ∩ W ∧ n % p = b % p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hmod : (n : ZMod p) = b ↔ n % p = b % p := by
    rw [← ZMod.val_natCast p n, ← ZMod.val_natCast p b, (ZMod.val_injective p).eq_iff]
  unfold pairRoots
  rw [Finset.symmDiff_nonempty]
  by_cases hv : p ∈ V <;> by_cases hw : p ∈ W <;> simp [hv, hw, hmod]

theorem rev_pair_valid {T V W : Finset ℕ} {p n b : ℕ} (hp : p.Prime)
    (he : p ∈ effective T V W n b) :
    (pairRoots n b V W p).Nonempty ∧ (pairRoots n b V W p).card ≤ 2 := by
  refine ⟨(pair_nonempty hp V W).mpr (Finset.mem_filter.mp he).2, ?_⟩
  unfold pairRoots
  refine (Finset.card_le_card Finset.symmDiff_subset_union).trans
    ((Finset.card_union_le _ _).trans ?_)
  split_ifs <;> simp

private lemma pair_sign {n x : ℕ} (hx : x ≤ n) (p : ℕ) :
    (-1:ℝ)^(a p (n-x)) = signP p ((n:ZMod p) - x) := by
  rw [← Nat.cast_sub hx, signP, ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left, a]
  split_ifs <;> simp

private lemma pair_single {T V : Finset ℕ} {n x : ℕ} (hV : V ⊆ T) (hx : x ≤ n) :
    chi V (n-x) = ∏ p ∈ T,
      loc p (if p ∈ V then {(n:ZMod p)} else ∅) x := by
  calc
    _ = ∏ p ∈ V, (-1:ℝ)^a p (n-x) :=
      (Finset.prod_pow_eq_pow_sum V (fun p => a p (n-x)) (-1:ℝ)).symm
    _ = ∏ p ∈ T, (if p ∈ V then (-1:ℝ)^a p (n-x) else 1) := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hV]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : p ∈ V
      · simpa [loc, hp] using pair_sign hx p
      · simp [hp, loc]

private lemma pair_prod {n b x : ℕ} {T V W : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hV : V ⊆ T) (hW : W ⊆ T) (hn : x ≤ n) (hb : x ≤ b) :
    chi V (n-x) * chi W (b-x) =
      fieldProd (effective T V W n b) (pairRoots n b V W) x := by
  rw [pair_single hV hn, pair_single hW hb, ← Finset.prod_mul_distrib, fieldProd]
  calc
    _ = ∏ p ∈ T, loc p (pairRoots n b V W p) x := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [pairRoots, loc_symmDiff]
    _ = _ := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) ?_
      intro p hp hpe
      have he : pairRoots n b V W p = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        exact fun h => hpe (Finset.mem_filter.mpr ⟨hp, (pair_nonempty (hT p hp) V W).mp h⟩)
      rw [he, loc, Finset.prod_empty]

private def inside (X d y i : ℕ) : Prop :=
  i ≤ 2*X-1-y ∧ domain (2*X-1-y-i) y ∧ domain (2*X-1-y-i) (y+d)

private lemma between {X d y l r i : ℕ} (hl : inside X d y l) (hr : inside X d y r)
    (h₁ : l ≤ i) (h₂ : i ≤ r) : inside X d y i := by
  unfold inside domain at *
  omega

private def support (X d y z : ℕ) :=
  (window X).filter fun i => inside X d y i ∧ inside X d z i

private lemma support_Ico (X d y z : ℕ) :
    ∃ l r : ℕ, r ≤ 2*X ∧ support X d y z = Finset.Ico l r := by
  let A := support X d y z
  by_cases h : A.Nonempty
  · have hl := Finset.mem_filter.mp (A.min'_mem h)
    have hr := Finset.mem_filter.mp (A.max'_mem h)
    have hbound := Finset.mem_range.mp hr.1
    refine ⟨A.min' h, A.max' h + 1, hbound, ?_⟩
    ext i
    rw [Finset.mem_Ico]
    constructor
    · intro hi
      exact ⟨A.min'_le i hi, Nat.lt_succ_of_le (A.le_max' i hi)⟩
    · rintro ⟨h₁,h₂⟩
      have hi := Nat.le_of_lt_succ h₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hi hbound),
        between hl.2.1 hr.2.1 h₁ hi, between hl.2.2 hr.2.2 h₁ hi⟩
  · refine ⟨0,0,Nat.zero_le _, ?_⟩
    rw [Finset.Ico_self]
    exact Finset.not_nonempty_iff_eq_empty.mp h

theorem rev_interval {X d y z : ℕ} {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hV : diff T y (y+d) ⊆ T) (hW : diff T z (z+d) ⊆ T) :
    ∃ l r : ℕ, r ≤ 2*X ∧ ip (window X) (revVec X T d y) (revVec X T d z) =
      ∑ i ∈ Finset.Ico l r,
        fieldProd (effective T (diff T y (y+d)) (diff T z (z+d)) (2*X-1-y) (2*X-1-z))
          (pairRoots (2*X-1-y) (2*X-1-z) (diff T y (y+d)) (diff T z (z+d))) i := by
  obtain ⟨l,r,hr,he⟩ := support_Ico X d y z
  refine ⟨l,r,hr,?_⟩
  rw [← he, ip]
  calc
    _ = ∑ i ∈ support X d y z, revVec X T d y i * revVec X T d z i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i hi h
      by_cases hy : inside X d y i
      · have hz : ¬ inside X d z i := fun hz => h (Finset.mem_filter.mpr ⟨hi,hy,hz⟩)
        unfold inside at hz
        simp [revVec, hz]
      · unfold inside at hy
        simp [revVec, hy]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨_, hy, hz⟩ := Finset.mem_filter.mp hi
      unfold inside at hy hz
      rw [revVec, revVec, ite_eq_left hy, ite_eq_left hz]
      exact pair_prod hT hV hW hy.1 hz.1

end Six
end

-- Effective16
namespace Six
open Filter Real

private theorem lost_card {X n m : ℕ} {T V W : Finset ℕ}
    (hL : 2 ≤ log X) (hp : primes X T) (hV : V ⊆ T)
    (hn : n < 2*X) (hm : m < 2*X) (hne : n ≠ m) :
    ((V \ PF.effective T V W n m).card:ℝ) * (2*log (log X)) ≤ log X + log 2 := by
  let D := V \ PF.effective T V W n m
  let d := n-m+(m-n)
  have hd : 0 < d := by unfold d; omega
  have hdX : (d:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (show d ≤ 2*X by unfold d; omega)
  have hsub : D ⊆ d.primeFactors := by
    intro p h
    obtain ⟨hpV,hout⟩ := Finset.mem_sdiff.mp h
    have heq : n ≡ m [MOD p] := by
      by_contra hne'
      exact hout (Finset.mem_filter.mpr ⟨hV hpV, Finset.mem_union_left _ hpV,
        fun he => hne' he.2⟩)
    exact Nat.mem_primeFactors.mpr ⟨(hp p (hV hpV)).1, dvd_add heq.symm.dvd' heq.dvd', hd.ne'⟩
  have hdvd : (∏ p ∈ D, p) ∣ d :=
    dvd_trans (Finset.prod_dvd_prod_of_subset D d.primeFactors (fun p => p) hsub)
      (Nat.prod_primeFactors_dvd d)
  have hpow : ((log X)^2)^D.card ≤ 2*(X:ℝ) := calc
    _ = ∏ _p ∈ D, (log X)^2 := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ D, (p:ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity)
      fun p h => (hp p (hV (Finset.mem_sdiff.mp h).1)).2.1.le
    _ ≤ (d:ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hd hdvd
    _ ≤ _ := hdX
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl : 0 < log X := by linarith
  have hlog := log_le_log (by positivity) hpow
  rw [log_pow, log_pow, Nat.cast_ofNat, log_mul (by norm_num) hx.ne', add_comm] at hlog
  exact hlog

/-- The product of the lost primes divides the nonzero difference of the two
row indices. Each prime contributes at least twice the iterated logarithm. -/
theorem effective_lower : ∀ᶠ X : ℕ in Filter.atTop, ∀ (T V W : Finset ℕ),
    primes X T → V ⊆ T → W ⊆ T → minSize X ≤ V.card →
    ∀ (n m : ℕ), n < 2*X → m < 2*X → n ≠ m →
    Real.log X / (4*Real.log (Real.log X)) ≤ ((PF.effective T V W n m).card:ℝ) := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with X hL
  intro T V W hp hV _ hc n m hn hm hne
  let E := PF.effective T V W n m
  have hJ : 0 < log (log X) := log_pos (by linarith)
  have hsize : log X/log (log X) ≤ (V.card:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hc)
  have hcard : (V.card:ℝ) ≤ (V \ E).card + (E.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := V) (t := E))
  have hbound := lost_card (W := W) hL hp hV hn hm hne
  have hsum := (div_le_iff₀ hJ).mp (hsize.trans hcard)
  rw [div_le_iff₀ (by positivity)]
  change ((V \ E).card:ℝ) * (2*log (log X)) ≤ log X + log 2 at hbound
  change log X ≤ (E.card:ℝ) * (4*log (log X))
  linarith only [hsum, hbound, hL, log_two_lt_d9]

end Six

-- RevCorr
namespace Six
open Filter
open PF (effective pairRoots)

theorem rev_corr :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ T : Finset ℕ, primes X T → size X T →
    ∀ A : Finset ℕ, A ⊆ T →
    (A.card:ℝ) ≤ (1-eta X)*Real.log X / (2*Real.log 2) →
    ∀ γ : ℕ → ℝ, ∀ d y z : ℕ, y ∈ exceptional X T A γ d →
    z ∈ exceptional X T A γ d → y ≠ z →
    |PF.ip (PF.window X) (revVec X T d y) (revVec X T d z)| ≤
      (X:ℝ)/(Real.log X)^1000 := by
  filter_upwards [van_bound, effective_lower] with X hvan hmin
  intro T hp _ A hsub hmax γ d y z hy hz hne
  obtain ⟨hy₀,_,hyA,hycard,_⟩ := Finset.mem_filter.mp hy
  obtain ⟨hz₀,_,hzA,_,_⟩ := Finset.mem_filter.mp hz
  have hyX := Finset.mem_range.mp hy₀
  have hzX := Finset.mem_range.mp hz₀
  let V := diff T y (y+d)
  let W := diff T z (z+d)
  let n := 2*X-1-y
  let m := 2*X-1-z
  let D := effective T V W n m
  have hV : V ⊆ T := hyA.trans hsub
  have hW : W ⊆ T := hzA.trans hsub
  have hDT : D ⊆ T := Finset.filter_subset _ _
  have hDA : D ⊆ A := fun p h =>
    Finset.union_subset hyA hzA (Finset.mem_filter.mp h).2.1
  have hD := hmin T V W hp hV hW hycard n m
    (by unfold n; omega) (by unfold m; omega) (by unfold n m; omega)
  have hupper := (Nat.cast_le.mpr (Finset.card_le_card hDA)).trans hmax
  obtain ⟨l,r,hr,he⟩ := rev_interval (fun p h => (hp p h).1) hV hW
  rw [he]
  exact hvan D (fun p h => hp p (hDT h)) hD hupper l r hr (pairRoots n m V W)
    (fun p h => rev_pair_valid (hp p (hDT h)).1 h)

end Six

-- Bessel16
noncomputable section
namespace Six
open Filter
open PF (a chi ip window)
open scoped Classical symmDiff

-- The following two elementary identities are adapted from our PF17 modules
-- Same and Change, specialized here to the reflected rows.
private theorem bessel_energy (N Q : Finset ℕ) (v : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    (∑ n ∈ N, |ip Q g (v n)|)^2 ≤
    ip Q g g * (∑ n ∈ N, ∑ m ∈ N, |ip Q (v n) (v m)|) := by
  let e (n : ℕ) : ℝ := if 0 ≤ ip Q g (v n) then 1 else -1
  let w (q : ℕ) : ℝ := ∑ n ∈ N, e n * v n q
  have he (n : ℕ) : |e n| = 1 := by
    unfold e
    split <;> simp
  have hw (f : ℕ → ℝ) : ip Q f w = ∑ n ∈ N, e n * ip Q f (v n) := by
    simp only [ip, w, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _
  have hgw : ip Q g w = ∑ n ∈ N, |ip Q g (v n)| := by
    rw [hw]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : 0 ≤ ip Q g (v n)
    · simp only [e, ite_eq_left h, one_mul, abs_of_nonneg h]
    · simp only [e, ite_eq_right h, neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hww : ip Q w w ≤ ∑ n ∈ N, ∑ m ∈ N, |ip Q (v n) (v m)| := by
    rw [hw]
    refine Finset.sum_le_sum fun n _ => ?_
    have hc : ip Q w (v n) = ip Q (v n) w :=
      Finset.sum_congr rfl fun q _ => mul_comm _ _
    rw [hc, hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    exact (le_abs_self _).trans (by rw [abs_mul, abs_mul, he, he, one_mul, one_mul])
  have hg : 0 ≤ ip Q g g := Finset.sum_nonneg fun q _ => mul_self_nonneg _
  rw [← hgw]
  apply le_trans _ (mul_le_mul_of_nonneg_left hww hg)
  simpa only [ip, sq] using Finset.sum_mul_sq_le_sq_mul_sq Q g w

private theorem bessel_symm (U V : Finset ℕ) (q : ℕ) :
    chi U q * chi V q = chi (U ∆ V) q := by
  have hsub : U ∩ V ⊆ U ∪ V := Finset.inter_subset_left.trans Finset.subset_union_left
  have he : U ∆ V = (U ∪ V) \ (U ∩ V) := symmDiff_eq_sup_sdiff_inf U V
  unfold chi
  rw [← pow_add, ← Finset.sum_union_inter, ← Finset.sum_sdiff hsub, he, add_assoc, ← two_mul, pow_add, pow_mul]
  norm_num

private theorem bessel_bits (T : Finset ℕ) (x y : ℕ) :
    signT T x y = chi (bits T y) x := by
  rw [signT, chi, bits, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp : a p y = 0 ∨ a p y = 1 := by unfold a; split <;> simp
  rcases hp with h | h <;> simp [h]

private def revWeight (X d : ℕ) (γ : ℕ → ℝ) (i : ℕ) : ℝ :=
  γ (2*X-1-i) * γ (2*X-1-i+d)

private theorem bessel_term {X d y i : ℕ} (hi : i < 2*X-y)
    (T : Finset ℕ) (γ : ℕ → ℝ) :
    vec T γ y (2*X-y-1-i) * vec T γ (y+d) (2*X-y-1-i) =
      revWeight X d γ i * revVec X T d y i := by
  have h0 : i ≤ 2*X-1-y := by omega
  have h1 : 2*X-y-1-i = 2*X-1-y-i := by omega
  have h2 : 2*X-1-y-i+y = 2*X-1-i := by omega
  have h3 : 2*X-1-y-i+(y+d) = 2*X-1-i+d := by omega
  simp only [vec, revWeight, revVec, h0, true_and, h1, h2, h3]
  by_cases h : domain (2*X-1-y-i) y
  · by_cases h' : domain (2*X-1-y-i) (y+d)
    · rw [ite_eq_left h, ite_eq_left h', ite_eq_left ⟨h,h'⟩, bessel_bits, bessel_bits,
        diff, ← bessel_symm]
      ring
    · simp [h']
  · simp [h]

private theorem bessel_reflect {X d y : ℕ} {γ : ℕ → ℝ} (T : Finset ℕ)
    (hy : y ∈ window X) (hs : ∀ n, 2*X ≤ n → γ n = 0) :
    gram X T γ y (y+d) = ip (window X) (revWeight X d γ) (revVec X T d y) := by
  have hy' : y < 2*X := Finset.mem_range.mp hy
  have hsub : Finset.range (2*X-y) ⊆ window X := Finset.range_mono (Nat.sub_le _ _)
  calc
    _ = ∑ x ∈ Finset.range (2*X-y), vec T γ y x * vec T γ (y+d) x := by
      symm
      refine Finset.sum_subset hsub fun x _ hx => ?_
      have hx' : ¬ x < 2*X-y := fun h => hx (Finset.mem_range.mpr h)
      have hzero := hs (x+y) (by omega)
      simp [vec, hzero]
    _ = ∑ i ∈ Finset.range (2*X-y), revWeight X d γ i * revVec X T d y i := by
      rw [← Finset.sum_range_reflect]
      exact Finset.sum_congr rfl fun i hi => bessel_term (Finset.mem_range.mp hi) T γ
    _ = _ := by
      refine Finset.sum_subset hsub fun i _ hi => ?_
      have hi' : ¬ i < 2*X-y := fun h => hi (Finset.mem_range.mpr h)
      simp [revVec, show ¬ i ≤ 2*X-1-y by omega]

private theorem bessel_diag (X : ℕ) {f : ℕ → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |ip (window X) f f| ≤ 2*(X:ℝ) := by
  unfold ip
  calc
    _ ≤ ∑ i ∈ window X, |f i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ window X, (1:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact (mul_le_mul (hf i) (hf i) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    _ = _ := by simp [window]

private theorem bessel_gram (X : ℕ) {N : Finset ℕ} {w : ℕ → ℕ → ℝ} {W : ℝ}
    (hW : 0 < W) (hw : ∀ y i, |w y i| ≤ 1)
    (hoff : ∀ y ∈ N, ∀ z ∈ N, y ≠ z → |ip (window X) (w y) (w z)| ≤ X/W) :
    (∑ y ∈ N, ∑ z ∈ N, |ip (window X) (w y) (w z)|) ≤
      N.card * (2*(X:ℝ) + N.card * (X/W)) := by
  have hrow (y : ℕ) (hy : y ∈ N) :
      (∑ z ∈ N, |ip (window X) (w y) (w z)|) ≤ 2*(X:ℝ) + N.card * (X/W) := by
    calc
      _ ≤ ∑ z ∈ N, ((if y = z then 2*(X:ℝ) else 0) + X/W) := by
        refine Finset.sum_le_sum fun z hz => ?_
        by_cases he : y = z
        · subst z
          rw [ite_eq_left rfl]
          exact (bessel_diag X (hw y)).trans (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right he, zero_add]
          exact hoff y hy z hz he
      _ = _ := by simp [Finset.sum_add_distrib, hy, nsmul_eq_mul]
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hrow

private theorem bessel_card {m X U W : ℝ} (hX : 0 < X) (hU : 0 < U)
    (hW : 4*U^2 ≤ W)
    (he : (m*(X/U))^2 ≤ 2*X * (m * (2*X + m*(X/W)))) :
    m ≤ 8*U^2 := by
  by_cases hm : m ≤ 0
  · exact hm.trans (by positivity)
  have hm' := lt_of_not_ge hm
  have hb : (m*(X/U))^2 ≤ 2*X * (m * (2*X + m*(X/(4*U^2)))) := by
    apply he.trans
    gcongr
  field_simp at hb
  linarith only [hb]

private theorem bessel_count {X : ℕ} {N : Finset ℕ} {w : ℕ → ℕ → ℝ} {H : ℕ → ℝ}
    {U W : ℝ} (hX : 0 < (X:ℝ)) (hU : 0 < U) (hW : 4*U^2 ≤ W)
    (hH : ∀ i, |H i| ≤ 1) (hw : ∀ y i, |w y i| ≤ 1)
    (hd : ∀ y ∈ N, X/U ≤ |ip (window X) H (w y)|)
    (hoff : ∀ y ∈ N, ∀ z ∈ N, y ≠ z → |ip (window X) (w y) (w z)| ≤ X/W) :
    (N.card:ℝ) ≤ 8*U^2 := by
  have hpos : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hsum : (N.card:ℝ)*(X/U) ≤ ∑ y ∈ N, |ip (window X) H (w y)| := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hd
  apply bessel_card hX hU hW
  refine (pow_le_pow_left₀ (by positivity) hsum 2).trans ((bessel_energy N (window X) w H).trans ?_)
  exact mul_le_mul ((le_abs_self _).trans (bessel_diag X hH)) (bessel_gram X hpos hw hoff)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

private theorem bessel_log {L : ℝ} (hL : 8 ≤ L) {r : ℕ} (hr : 121 ≤ r) :
    8*(L^60)^2 ≤ L^r := by
  have hl : 1 ≤ L := by linarith
  calc
    _ ≤ L * (L^60)^2 := mul_le_mul_of_nonneg_right hL (sq_nonneg _)
    _ = L^121 := by rw [← pow_mul, ← pow_succ']
    _ ≤ _ := pow_le_pow_right₀ hl hr

/-- For each fixed difference d, all exceptional rows correlate with the same
reflected weight. Their pairwise correlations are small away from the diagonal. -/
theorem far_bound : FarBound := by
  unfold FarBound
  filter_upwards [rev_corr, eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 8)] with X hcorr hX hL
  intro T hp ht γ hg hs A ha hA d
  have h₁ : 8 ≤ Real.log X := hL
  have h₂ : 0 < Real.log X := by linarith
  have hW : 4*((Real.log X)^60)^2 ≤ (Real.log X)^1000 := by
    apply le_trans _ (bessel_log h₁ (by decide : 121 ≤ 1000))
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  refine le_trans (bessel_count (N := exceptional X T A γ d) (w := revVec X T d)
    (H := revWeight X d γ) (Nat.cast_pos.mpr hX) (pow_pos h₂ 60) hW ?_ ?_ ?_ ?_)
    (bessel_log h₁ (by decide : 121 ≤ 130))
  · intro i
    rw [revWeight, abs_mul]
    exact (mul_le_mul (hg _) (hg _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  · intro y i
    unfold revVec
    split <;> simp [chi, abs_pow]
  · intro y hy
    obtain ⟨hy₀,_,_,_,hd⟩ := Finset.mem_filter.mp hy
    rw [← bessel_reflect T hy₀ hs]
    exact hd
  · intro y hy z hz hne
    exact hcorr T hp ht A ha hA γ d y z hy hz hne

end Six
end
