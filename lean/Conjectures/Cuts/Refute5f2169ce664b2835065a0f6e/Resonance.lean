import Mathlib

/- Logarithmic resonances from TriangleLogSaving.Ir1 by sputnikl957 (6e9428b97).
Retain the phase shifts and extend the approximation to every small ratio. -/
namespace WrapOsc
noncomputable section
open Filter Finset

private lemma budgetBase (ε d : ℝ) (he : 0 < ε) (hd : 0 < d) :
    ∀ᶠ M : ℕ in atTop, ∃ B : ℕ, 0 < B ∧ 32 * Real.log M ≤ ε * B ∧
      (M.primeCounting:ℝ) * Real.log B ≤ d/4 * M := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one),
    hl.eventually (eventually_ge_atTop 2), hl.eventually (eventually_ge_atTop (32/ε)),
    hl.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < d/48 by positivity))]
      with M hπ h₁ h₂ h₃
  let L := Real.log M
  change 2 ≤ L at h₁
  change 32/ε ≤ L at h₂
  have hL : 0 < L := by linarith
  change ‖Real.log L‖ ≤ d/48 * ‖L‖ at h₃
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hL.le] at h₃
  have hp : (M.primeCounting:ℝ) ≤ 4*M/L := by
    rw [Nat.floor_natCast] at hπ
    have h4 : Real.log 4 + 1 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
    exact hπ.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg M)) hL.le)
  let B := ⌈L^2⌉₊
  have hb : L^2 ≤ (B:ℝ) := Nat.le_ceil _
  have hb' : 1 ≤ (B:ℝ) := by nlinarith
  have hb0 : (0:ℝ) < B := by linarith
  have hb3 : (B:ℝ) ≤ L^3 := by
    have hu : (B:ℝ) < L^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
    nlinarith only [hu, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₁ 2,
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg L)]
  have hlog : Real.log B ≤ 3*(d/48 * L) := by
    calc
      _ ≤ Real.log (L^3) := Real.log_le_log hb0 hb3
      _ = 3 * Real.log L := by rw [Real.log_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₃) (by norm_num)
  refine ⟨B, Nat.cast_pos.mp hb0, ?_, ?_⟩
  · change 32 * L ≤ _
    have ht' := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp h₂) hL.le
    nlinarith only [ht', mul_le_mul_of_nonneg_left hb he.le]
  · refine (mul_le_mul hp hlog (Real.log_nonneg hb') (by positivity)).trans_eq ?_
    field_simp; ring

private lemma budget (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ B : ℕ, 0 < B ∧
      32 * Real.log ((9 + ⌈Real.log X⌉₊ : ℕ) : ℝ) ≤ ε * B ∧
      (1000:ℝ) * (B:ℝ) ^ (9 + ⌈Real.log X⌉₊ : ℕ).primeCounting ≤ (X:ℝ) ^ ε ∧
      100 * ((1000:ℝ) * (B:ℝ) ^ (9 + ⌈Real.log X⌉₊ : ℕ).primeCounting) ≤ X := by
  let d := min ε 1
  have hd : 0 < d := lt_min he zero_lt_one
  obtain ⟨m,hm⟩ := eventually_atTop.1 (budgetBase ε d he hd)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hl.eventually (eventually_ge_atTop 10),
    hl.eventually (eventually_ge_atTop (m:ℝ)),
    hl.eventually (eventually_ge_atTop (2 * Real.log 100000 / d))] with X hx hx₁ hx₂ hx₃
  change 10 ≤ Real.log X at hx₁
  change (m:ℝ) ≤ Real.log X at hx₂
  change 2 * Real.log 100000 / d ≤ Real.log X at hx₃
  have hx0 : (0:ℝ) < X := Nat.cast_pos.mpr hx
  have hxL : 0 ≤ Real.log X := by linarith
  let M := 9 + ⌈Real.log X⌉₊
  have hmX : m ≤ M := by
    have hc : m ≤ ⌈Real.log X⌉₊ := Nat.cast_le.mp (hx₂.trans (Nat.le_ceil _))
    dsimp only [M]
    omega
  have hM : (M:ℝ) ≤ 2 * Real.log X := by
    dsimp only [M]
    push_cast
    linarith [Nat.ceil_lt_add_one hxL]
  obtain ⟨B,hB,hbudget,hcount⟩ := hm M hmX
  refine ⟨B, hB, hbudget, ?_⟩
  have hest (s : ℝ) (hs : d ≤ s) :
      100000 * (B:ℝ)^M.primeCounting ≤ (X:ℝ)^s := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx0 s)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_rpow hx0]
    have hi := hcount.trans (mul_le_mul_of_nonneg_left hM (show 0 ≤ d/4 by positivity))
    nlinarith only [hi, (div_le_iff₀ hd).mp hx₃, mul_le_mul_of_nonneg_right hs hxL]
  constructor
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (1000:ℝ) ≤ 100000)
      (show 0 ≤ (B:ℝ)^M.primeCounting by positivity)).trans (hest ε (min_le_left _ _))
  · have h1 := hest 1 (min_le_right _ _)
    rw [Real.rpow_one] at h1
    rw [← mul_assoc]
    rw [show (100:ℝ) * 1000 = 100000 by norm_num]
    exact h1

private lemma approxCell (B : ℕ) (x y : ℝ)
    (he : ⌊Int.fract x * B⌋₊ = ⌊Int.fract y * B⌋₊) :
    |(Int.fract x - Int.fract y) * B| ≤ 1 := by
  have h₁ := Nat.floor_le (mul_nonneg (Int.fract_nonneg x) (Nat.cast_nonneg B))
  have h₂ := Nat.floor_le (mul_nonneg (Int.fract_nonneg y) (Nat.cast_nonneg B))
  have h₃ := Nat.lt_floor_add_one (Int.fract x * B)
  have h₄ := Nat.lt_floor_add_one (Int.fract y * B)
  rw [he] at h₁ h₃
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

private lemma approxPrimes (M B : ℕ) (hB : 0 < B) :
    ∃ ω : ℝ, 1000 ≤ ω ∧ ω ≤ 1000 * (B:ℝ)^M.primeCounting ∧
      ∀ p : ℕ, Nat.Prime p → p ≤ M → ∃ z : ℤ,
        |ω*Real.log p - 2*Real.pi*z| * B ≤ 8 := by
  classical
  let K := B^M.primeCounting
  let t (r p : ℕ) := 1000*(r:ℝ)*Real.log p/(2*Real.pi)
  let bin (x : ℝ) : Fin B :=
    ⟨⌊Int.fract x * B⌋₊, (Nat.floor_lt (mul_nonneg (Int.fract_nonneg x)
      (Nat.cast_nonneg B))).mpr (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hB)
        (Int.fract_lt_one x))⟩
  let F : Fin (K+1) → (M.primesLE → Fin B) :=
    fun i p => bin (t i.val p.val)
  have hcard : Fintype.card (M.primesLE → Fin B) < Fintype.card (Fin (K+1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
      Nat.primesLE_card_eq_primeCounting]
    exact Nat.lt_succ_self K
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
  have ordered : ∃ a b : Fin (K+1), a.val < b.val ∧ F a = F b := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨a,b,hab,heq⟩ := ordered
  have hlo : (a.val:ℝ)+1 ≤ b.val := by
    exact_mod_cast (show a.val + 1 ≤ b.val from hab)
  have hhi : (b.val:ℝ) ≤ (B:ℝ)^M.primeCounting := by
    exact_mod_cast (show b.val ≤ B^M.primeCounting from Nat.le_of_lt_succ b.isLt)
  refine ⟨1000*((b.val:ℝ)-a.val), by linarith only [hlo], ?_, ?_⟩
  · linarith only [hhi, show (0:ℝ) ≤ a.val by positivity]
  intro p hp hpm
  have hf := congrArg Fin.val (congrFun heq.symm
    (⟨p,Nat.mem_primesLE.mpr ⟨hpm,hp⟩⟩ : M.primesLE))
  have hc := approxCell B (t b.val p) (t a.val p) hf
  refine ⟨⌊t b.val p⌋ - ⌊t a.val p⌋, ?_⟩
  have scale (r : ℕ) : 2*Real.pi*t r p = 1000*(r:ℝ)*Real.log p := by
    unfold t
    field_simp
  have ep : 1000*((b.val:ℝ)-a.val)*Real.log p -
      2*Real.pi*((⌊t b.val p⌋ - ⌊t a.val p⌋ : ℤ):ℝ) =
      2*Real.pi*(Int.fract (t b.val p) - Int.fract (t a.val p)) := by
    rw [Int.cast_sub, ← Int.self_sub_floor, ← Int.self_sub_floor]
    linarith only [scale b.val, scale a.val]
  have pi2 : 0 < 2*Real.pi := by positivity
  rw [ep, abs_mul, abs_of_pos pi2, mul_assoc (2*Real.pi)]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B)] at hc
  exact (mul_le_of_le_one_right pi2.le hc).trans (by linarith only [Real.pi_lt_four])

private lemma liftLogs (M B : ℕ) (ω : ℝ)
    (h : ∀ p : ℕ, Nat.Prime p → p ≤ M →
      ∃ z : ℤ, |ω*Real.log p - 2*Real.pi*z| * B ≤ 8)
    (n : ℕ) (hn : 0 < n) (hm : n ≤ M) :
    ∃ z : ℤ, |ω*Real.log n - 2*Real.pi*z| * B ≤ 16 * Real.log n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ho : n = 1
    · exact ⟨0, by simp [ho]⟩
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd ho
    obtain ⟨q,rfl⟩ := hpn
    have hq : 0 < q := by
      by_contra! hq
      simp [Nat.eq_zero_of_le_zero hq] at hn
    have hlt : q < p*q := by simpa only [one_mul] using
      Nat.mul_lt_mul_of_pos_right hp.one_lt hq
    obtain ⟨u,hu⟩ := h p hp ((Nat.le_mul_of_pos_right p hq).trans hm)
    obtain ⟨v,hv⟩ := ih q hlt hq (hlt.le.trans hm)
    have hlog : 8 ≤ 16 * Real.log p := by
      have hx : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hx, Real.log_two_gt_d9]
    refine ⟨u+v, ?_⟩
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by positivity), Int.cast_add,
      show ω * (Real.log p + Real.log q) - 2*Real.pi*((u:ℝ)+v) =
        ω*Real.log p-2*Real.pi*u+(ω*Real.log q-2*Real.pi*v) by ring]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg B)).trans ?_
    rw [add_mul]
    linarith only [hu,hv,hlog]

lemma ratios (M B : ℕ) (ω ε : ℝ) (hB : 0 < B) (he : 32 * Real.log M ≤ ε * B)
    (h : ∀ p : ℕ, Nat.Prime p → p ≤ M →
      ∃ z : ℤ, |ω*Real.log p - 2*Real.pi*z| * B ≤ 8)
    (j : ℕ) (hj : 0 < j) (hj' : j+1 ≤ M) :
    ∃ z : ℤ, |ω*Real.log (1 + 1/(j:ℝ)) - 2*Real.pi*z| ≤ ε := by
  obtain ⟨u,hu⟩ := liftLogs M B ω h (j+1) (by omega) hj'
  obtain ⟨v,hv⟩ := liftLogs M B ω h j hj (by omega)
  have hj0 : (0:ℝ) < j := by positivity
  have hl := Real.log_le_log (by positivity : (0:ℝ)< ((j+1:ℕ):ℝ)) (Nat.cast_le.mpr hj')
  have hl' := Real.log_le_log hj0 (Nat.cast_le.mpr (by omega : j ≤ M))
  have hr : 1 + 1/(j:ℝ) = ((j+1:ℕ):ℝ)/(j:ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hj0.ne']
  refine ⟨u-v, le_of_mul_le_mul_right ?_ (show (0:ℝ) < B by positivity)⟩
  rw [hr, Real.log_div (by positivity) hj0.ne', Int.cast_sub,
    show ω * (Real.log ((j+1:ℕ):ℝ) - Real.log j) - 2*Real.pi*((u:ℝ)-v) =
      ω*Real.log ((j+1:ℕ):ℝ)-2*Real.pi*u-(ω*Real.log j-2*Real.pi*v) by ring]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (Nat.cast_nonneg B)).trans ?_
  rw [add_mul]
  linarith only [hu,hv,hl,hl',he]
private lemma phaseStep {X ω k y r : ℝ} (hX : 0 < X)
    (hω : 0 < ω) (hω' : 100 * ω ≤ X) (hx : X ≤ k)
    (hy : k ≤ y) (hy' : 100*y ≤ 102*X) (hr : 0 ≤ r) (hr' : r ≤ 4)
    (hlo : r*X - 2*ω ≤ ω*(y-k)) (hhi : ω*(y-k) ≤ r*X) :
    |ω*Real.log (y/X) - (ω*Real.log (k/X) + r)| ≤ 1/10 := by
  have hk := hX.trans_le hx
  have hp := hk.trans_le hy
  rw [Real.log_div hp.ne' hX.ne', Real.log_div hk.ne' hX.ne',
    show ω*(Real.log y - Real.log X) - (ω*(Real.log k - Real.log X)+r) =
      ω*(Real.log y-Real.log k)-r by ring, ← Real.log_div hp.ne' hk.ne']
  refine abs_le.mpr ⟨?_,?_⟩
  · have ha := Real.one_sub_inv_le_log_of_pos (div_pos hp hk)
    rw [inv_div] at ha
    have hlow : r - 1/10 ≤ ω*(1-k/y) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,sub_mul 1,one_mul,div_mul_cancel₀ _ hp.ne']
      linarith only [mul_le_mul_of_nonneg_left hy' hr,
        mul_le_mul_of_nonneg_right hr' hX.le,hω',hlo,hx,hy]
    linarith only [hlow,mul_le_mul_of_nonneg_left ha hω.le]
  · have hhi' : ω * (y/k-1) ≤ r := by
      apply le_of_mul_le_mul_right _ hk
      rw [mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hk.ne']
      exact hhi.trans (mul_le_mul_of_nonneg_left hx hr)
    linarith only [hhi',mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp hk)) hω.le]

lemma shifts (X : ℕ) (ω : ℝ) (hx : 16 ≤ X) (hw : 1000 ≤ ω)
    (hω : 100 * ω ≤ X) :
    ∃ h : ℕ, ∀ k ∈ Icc X (X+X/100), k + 2*h ≤ 5*X/4 ∧
      |ω*Real.log (((k+h:ℕ):ℝ)/X) - (ω*Real.log ((k:ℝ)/X)+Real.pi/2)| ≤ 1/10 ∧
      |ω*Real.log (((k+2*h:ℕ):ℝ)/X) - (ω*Real.log ((k:ℝ)/X)+Real.pi)| ≤ 1/10 := by
  let h := ⌊Real.pi*X/(2*ω)⌋₊
  have hω0 : 0 < ω := by linarith
  have hX : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hp := Real.pi_pos
  have ha := (le_div_iff₀ (show 0 < 2*ω by positivity)).mp
    (Nat.floor_le (by positivity : 0 ≤ Real.pi*X/(2*ω)))
  have hb := (div_lt_iff₀ (show 0 < 2*ω by positivity)).mp
    (Nat.lt_floor_add_one (Real.pi*X/(2*ω)))
  have hsize : 500*(h:ℝ) ≤ X := by
    have h1 := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) h)
    have h2 := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hX.le
    unfold h at h1 ⊢
    linarith only [h1,h2,ha]
  have hs : 500*h ≤ X := by exact_mod_cast hsize
  refine ⟨h, ?_⟩
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  have hkl : (X:ℝ) ≤ k := by exact_mod_cast hk₁
  have hku : 100*(k:ℝ) ≤ 101*X := by exact_mod_cast (by omega : 100*k ≤ 101*X)
  change h * (2*ω) ≤ Real.pi*X at ha
  change Real.pi*X < ((h:ℝ)+1) * (2*ω) at hb
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.cast_add]
    exact phaseStep hX hω0 hω hkl (by simp) (by linarith) (by positivity)
      (by linarith [Real.pi_lt_four]) (by linarith only [hb,hω0]) (by linarith only [ha])
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact phaseStep hX hω0 hω hkl (by simp) (by linarith) hp.le
      Real.pi_lt_four.le (by linarith only [hb]) (by linarith only [ha])

lemma resonance (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      ∃ ω : ℝ, 1000 ≤ ω ∧ ω ≤ (X:ℝ)^ε ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 8+⌈Real.log X⌉₊ →
          ∃ n : ℤ, |ω*Real.log (1+1/(j:ℝ)) - 2*Real.pi*n| ≤ ε) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 11 →
          ∃ n : ℤ, |ω*Real.log i - 2*Real.pi*n| ≤ ε) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [budget ε hε, hl.eventually (eventually_ge_atTop 2)] with X hX hlog
  obtain ⟨B,hB,hE,hP,_⟩ := hX
  let M := 9+⌈Real.log X⌉₊
  obtain ⟨ω,hω,hu,hp⟩ := approxPrimes M B hB
  refine ⟨ω,hω,hu.trans hP,?_,?_⟩
  · intro j hj hj'
    exact ratios M B ω ε hB hE hp j hj (by unfold M; omega)
  intro i hi hi'
  have hc : 2 ≤ ⌈Real.log X⌉₊ := Nat.cast_le.mp (by
    push_cast
    exact le_trans hlog (Nat.le_ceil _))
  have hiM : i ≤ M := by unfold M; omega
  obtain ⟨z,hz⟩ := liftLogs M B ω hp i hi hiM
  refine ⟨z,le_of_mul_le_mul_right (hz.trans ?_) (by positivity : (0:ℝ) < B)⟩
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h2 := Real.log_le_log (by linarith : (0:ℝ) < i) (Nat.cast_le.mpr hiM)
  change 32 * Real.log M ≤ ε*B at hE
  linarith [Real.log_nonneg h1]
end
end WrapOsc
