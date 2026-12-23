import Conjectures.TriangleLogSaving.Fb13.FBRam

noncomputable section
namespace FB
open Finset Filter
open scoped Classical
open Real (log)

/- We use one Dirichlet approximation for both the prime sum and the
   finite sum over reduced fractions. Retaining the denominator in the
   error bound lets us separate all the other fractions simultaneously.
   The approximation argument adapts our PF17 Summation proof. -/

private structure PrimeView (K X : ℕ) (p : Frac) (β : ℝ) : Prop where
  pos : 1 ≤ p.1
  unit : p.2 ∈ units p.1
  den : (p.1:ℝ) * (log X)^K ≤ X
  err : |β| * (p.1:ℝ) * X ≤ (log X)^K
  sharp : |β| ≤ 1 / (p.1:ℝ)^2

private theorem rational_view (r : ℚ) :
    ∃ p : Frac, p.1 = r.den ∧ p.2 ∈ units p.1 ∧ (r:ℝ) = freq p + ⌊r⌋ := by
  let s := Int.fract r
  have hs : 0 ≤ s.num := Rat.num_nonneg.mpr (Int.fract_nonneg r)
  have hlt : s.num < s.den := Rat.num_lt_denom_iff.mpr (Int.fract_lt_one r)
  have hlt' : s.num.natAbs < s.den := by omega
  refine ⟨⟨s.den,s.num.natAbs⟩, Rat.den_intFract r,
    mem_filter.mpr ⟨mem_range.mpr hlt', s.reduced⟩, ?_⟩
  have he : (s:ℝ) + (⌊r⌋:ℝ) = r := by
    exact_mod_cast Int.fract_add_floor r
  have hn : (s.num.natAbs:ℝ) = s.num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hs]
  change (r:ℝ) = (s.num.natAbs:ℝ)/s.den + (⌊r⌋:ℝ)
  rw [hn, ← Rat.cast_def, he]

private theorem find_view {K X : ℕ} (hL : 0 < log X) (hX : (log X)^K ≤ (X:ℝ))
    (α : ℝ) : ∃ (p : Frac) (β : ℝ) (z : ℤ), α = freq p + β + z ∧ PrimeView K X p β := by
  let L := (log X)^K
  let n := ⌊(X:ℝ)/L⌋₊
  have hl : 0 < L := pow_pos hL K
  have hn : 0 < n := Nat.floor_pos.mpr ((one_le_div hl).mpr hX)
  have hlow : (n:ℝ)*L ≤ X := (le_div_iff₀ hl).mp (Nat.floor_le (by positivity))
  have hup : (X:ℝ) ≤ ((n:ℝ)+1)*L := ((div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)).le
  obtain ⟨r,hr,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn
  obtain ⟨p,hd,hu,he⟩ := rational_view r
  have hdr : (r.den:ℝ) ≤ n := by exact_mod_cast hden
  have hd0 : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.pos
  refine ⟨p,α-r,⌊r⌋,by linarith only [he], ?_⟩
  refine ⟨hd.symm ▸ r.pos, hu, ?_, ?_, ?_⟩
  · rw [hd]
    exact (mul_le_mul_of_nonneg_right hdr hl.le).trans hlow
  · rw [hd]
    have ht : |α - (r:ℝ)| * r.den ≤ 1 / ((n:ℝ)+1) := by
      refine (mul_le_mul_of_nonneg_right hr hd0.le).trans_eq ?_
      field_simp
    refine (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg X)).trans ?_
    rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    exact hup
  · rw [hd]
    refine hr.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hd0.le

private theorem phase_period (α : ℝ) (z : ℤ) (x : ℕ) :
    PF.phase (α+z) x = PF.phase α x := by
  have h : PF.phase z x = 1 := by
    unfold PF.phase
    convert Complex.exp_int_mul_two_pi_mul_I (z*x) using 2
    push_cast
    ring
  rw [PF.phase_add, h, mul_one]

private theorem packet_count (h : ℕ) : (packet h).card ≤ h^2 := by
  rw [packet, card_sigma]
  calc
    _ ≤ ∑ _q ∈ Icc 1 h, h := by
      refine sum_le_sum fun q hq => ?_
      exact (card_filter_le (range q) _).trans
        ((card_range q).le.trans (mem_Icc.mp hq).2)
    _ = h^2 := by simp [Nat.card_Icc, sq]

private theorem wt_small (q : ℕ) :
    ‖wt q‖ ≤ 1 / (q.totient:ℝ) := by
  rw [wt, mu, norm_div, Complex.norm_natCast, Complex.norm_intCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))

private theorem wt_le_one {q : ℕ} (hq : 1 ≤ q) : ‖wt q‖ ≤ 1 := by
  have ht : (1:ℝ) ≤ q.totient := by
    exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr hq)
  exact (wt_small q).trans (one_div_le_one_div_of_le zero_lt_one ht |>.trans_eq one_div_one)

private theorem exact_distance (hgap : GapBound) {K X : ℕ} {p r : Frac} {β : ℝ}
    (v : PrimeView K X p β) (hr : r ∈ packet (cap X)) (hne : r ≠ p) (z : ℤ) :
    1 ≤ (p.1:ℝ) * r.1 * |freq p - freq r - z| := by
  obtain ⟨hr1,hru⟩ := mem_sigma.mp hr
  have hpr := (mem_Icc.mp hr1).1
  let H := max p.1 r.1
  have hv : p ∈ packet H := mem_sigma.mpr
    ⟨mem_Icc.mpr ⟨v.pos, le_max_left _ _⟩, v.unit⟩
  have hw : r ∈ packet H := mem_sigma.mpr
    ⟨mem_Icc.mpr ⟨hpr, le_max_right _ _⟩, hru⟩
  have hd : 0 < |freq p - freq r - z| := by
    have h := hgap H p hv r hw (Ne.symm hne) z
    exact pos_of_mul_pos_right (zero_lt_one.trans_le h) (sq_nonneg _)
  let c : ℤ := p.2 * (r.1:ℤ) - r.2 * (p.1:ℤ) - z * p.1 * r.1
  have hp0 : 0 < (p.1:ℝ) := Nat.cast_pos.mpr v.pos
  have hr0 : 0 < (r.1:ℝ) := Nat.cast_pos.mpr hpr
  have he : (p.1:ℝ) * r.1 * |freq p - freq r - z| = (|c|:ℤ) := by
    rw [Int.cast_abs, ← abs_of_pos (mul_pos hp0 hr0), ← abs_mul]
    congr 1
    unfold c freq
    push_cast
    field_simp
  have hc : c ≠ 0 := by
    intro h
    have ht : 0 < ((|c|:ℤ):ℝ) := he ▸ mul_pos (mul_pos hp0 hr0) hd
    simp [h] at ht
  rw [he]
  exact_mod_cast Int.one_le_abs hc

private theorem perturbed_distance (hgap : GapBound) {K X : ℕ} {p r : Frac} {β : ℝ}
    (v : PrimeView K X p β) (hr : r ∈ packet (cap X)) (hne : r ≠ p)
    (hβ : 2 * (p.1:ℝ) * cap X * |β| ≤ 1) (z : ℤ) :
    1 ≤ 2 * (p.1:ℝ) * cap X * |freq p + β - freq r - z| := by
  have hle : (r.1:ℝ) ≤ cap X :=
    Nat.cast_le.mpr (mem_Icc.mp (mem_sigma.mp hr).1).2
  have hd := (exact_distance hgap v hr hne z).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
      (abs_nonneg _))
  have he : |freq p - freq r - z| ≤ |freq p + β - freq r - z| + |β| := by
    convert abs_sub (freq p + β - freq r - z) β using 2
    ring
  have ht := hd.trans (mul_le_mul_of_nonneg_left he (by positivity))
  linarith only [ht,hβ]

private theorem error_distance {K X : ℕ} {p : Frac} {β : ℝ} (v : PrimeView K X p β)
    (hl : 4 ≤ log X) (hx : (log X)^(K+241) ≤ (X:ℝ)) (hx0 : 0 < X) :
    2 * (p.1:ℝ) * cap X * |β| ≤ 1 := by
  have hL : 0 < log X := by linarith
  have hh : (cap X:ℝ) ≤ (log X)^240 := Nat.floor_le (by positivity)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hx0 : (0:ℝ) < X)
  rw [one_mul]
  calc
    _ = (|β| * (p.1:ℝ) * X) * (cap X:ℝ) * 2 := by ring
    _ ≤ (log X)^K * (log X)^240 * log X := by
      have h2 : 2 ≤ log X := by linarith
      exact mul_le_mul (mul_le_mul v.err hh (Nat.cast_nonneg _) (by positivity))
        h2 (by norm_num) (by positivity)
    _ = (log X)^(K+241) := by rw [← pow_add, ← pow_succ]
    _ ≤ X := hx

private theorem total_distance {K X : ℕ} {p : Frac} {β : ℝ} (v : PrimeView K X p β)
    (hl : 4 ≤ log X) (hk : 831 ≤ K) :
    (cap X:ℝ)^2 * (2 * (p.1:ℝ) * cap X) ≤ PF.save X 110 := by
  have hL : 0 < log X := by linarith
  have h1 : 1 ≤ log X := by linarith
  have hh : (cap X:ℝ) ≤ (log X)^240 := Nat.floor_le (by positivity)
  rw [PF.save, le_div_iff₀ (by positivity)]
  calc
    _ = (p.1:ℝ) * (2 * (cap X:ℝ)^3 * (log X)^110) := by ring
    _ ≤ (p.1:ℝ) * (log X * ((log X)^240)^3 * (log X)^110) := by
      have h2 : 2 ≤ log X := by linarith
      gcongr
    _ = (p.1:ℝ) * (log X)^831 := by
      rw [← pow_mul, ← pow_succ', ← pow_add]
    _ ≤ (p.1:ℝ) * (log X)^K :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hk) (Nat.cast_nonneg _)
    _ ≤ X := v.den

private def block (u : ℝ) (a b : ℕ) (r : Frac) :=
  wt r.1 * ∑ x ∈ Ioc a b, PF.phase (u - freq r) x

private theorem other_sum (hg : Geometric) (hgap : GapBound) {K X : ℕ} {p : Frac} {β : ℝ}
    (v : PrimeView K X p β) (hl : 4 ≤ log X) (hk : 831 ≤ K)
    (hx : (log X)^(K+241) ≤ (X:ℝ)) (hx0 : 0 < X) (a b : ℕ) :
    ‖∑ r ∈ (packet (cap X)).erase p, block (freq p + β) a b r‖ ≤ PF.save X 110 := by
  let S := (packet (cap X)).erase p
  let B : ℝ := 2 * (p.1:ℝ) * cap X
  have hc : 1 ≤ cap X := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_pow₀ (by linarith)
  have hp := v.pos
  have hB : 0 < B := by unfold B; positivity
  have hn : (S.card:ℝ) ≤ (cap X:ℝ)^2 := by
    exact_mod_cast (card_erase_le.trans (packet_count (cap X)) : S.card ≤ (cap X)^2)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ S, B := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hne,hr⟩ := mem_erase.mp hr
      have hr1 := (mem_Icc.mp (mem_sigma.mp hr).1).1
      have hsep := perturbed_distance hgap v hr hne (error_distance v hl hx hx0)
      rw [block, norm_mul]
      exact (mul_le_mul (wt_le_one hr1) (hg _ B hB hsep a b) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    _ = (S.card:ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (cap X:ℝ)^2 * B := mul_le_mul_of_nonneg_right hn hB.le
    _ ≤ _ := total_distance v hl hk

private theorem phase_sum_le {X a b : ℕ} (hb : b ≤ X) (β : ℝ) :
    ‖∑ x ∈ Ioc a b, PF.phase β x‖ ≤ (X:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have hn (x : ℕ) : ‖PF.phase β x‖ = 1 := by simp [PF.phase, Complex.norm_exp]
  simp only [hn, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
  exact Nat.cast_le.mpr ((Nat.sub_le b a).trans hb)

private theorem outside_weight (hp : PhiBound) {X q : ℕ} (hl : 4 ≤ log X)
    (hq : cap X < q) : ‖wt q‖ ≤ 1 / (log X)^110 := by
  have hL : 0 < log X := by linarith
  have h1 : 1 ≤ log X := by linarith
  have hq' : (log X)^240 ≤ (q:ℝ) := by
    have ht : (cap X:ℝ)+1 ≤ q := by exact_mod_cast (Nat.succ_le_of_lt hq)
    exact (Nat.lt_floor_add_one ((log X)^240)).le.trans ht
  have ht : (log X)^110 ≤ (q.totient:ℝ) := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    calc
      _ ≤ log X * ((log X)^110)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (log X)^240 := by
        rw [← pow_mul, ← pow_succ']
        exact pow_le_pow_right₀ h1 (by decide)
      _ ≤ (q:ℝ) := hq'
      _ ≤ _ := hp q (lt_of_le_of_lt (Nat.zero_le _) hq)
  exact (wt_small q).trans (one_div_le_one_div_of_le (by positivity) ht)

private theorem outside_block (hp : PhiBound) {K X a b : ℕ} {p : Frac} {β : ℝ}
    (v : PrimeView K X p β) (hl : 4 ≤ log X) (hb : b ≤ X) (hn : p ∉ packet (cap X)) :
    ‖block (freq p + β) a b p‖ ≤ PF.save X 110 := by
  have hq : cap X < p.1 := lt_of_not_ge fun h =>
    hn (mem_sigma.mpr ⟨mem_Icc.mpr ⟨v.pos,h⟩,v.unit⟩)
  rw [block, norm_mul]
  refine (mul_le_mul (outside_weight hp hl hq) (phase_sum_le hb _) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [one_div, mul_comm, ← div_eq_mul_inv, PF.save]

private theorem prime_minor {K X a b : ℕ} {p : Frac} {β : ℝ}
    (v : PrimeView K X p β) (hl : 4 ≤ log X)
    (hmi : ∀ α : ℝ, PF.minor X K α → ∀ b : ℕ, X/4-1 ≤ b → b ≤ X →
      ‖PF.arcSum α PF.theta 0 b‖ ≤ PF.save X 220)
    (hq : (log X)^K ≤ (p.1:ℝ)) (hab : PF.span X a b) :
    ‖PF.arcSum (freq p + β) PF.theta a b‖ ≤ 2 * PF.save X 110 := by
  have hL : 0 < log X := by linarith
  have ht : PF.minor X K (freq p + β) := by
    refine ⟨p.1, ⟨(p.2:ℤ),v.pos,?_,?_⟩, hq, v.den⟩
    · simpa using (mem_filter.mp v.unit).2
    · rw [Int.cast_natCast, ← show freq p = (p.2:ℝ)/p.1 from rfl, add_sub_cancel_left]
      exact v.sharp
  obtain ⟨ha,hab,hb⟩ := hab
  have ha' := hmi _ ht a ha (hab.trans hb)
  have hb' := hmi _ ht b (ha.trans hab) hb
  have he : PF.arcSum (freq p + β) PF.theta a b =
      PF.arcSum (freq p + β) PF.theta 0 b - PF.arcSum (freq p + β) PF.theta 0 a := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact sum_Ioc_consecutive _ (Nat.zero_le _) hab
  have hsave : PF.save X 220 ≤ PF.save X 110 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by linarith) (by decide))
  rw [he, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb'.trans hsave) (ha'.trans hsave))

private theorem main_compare (hp : PhiBound) {K X a b : ℕ} {p : Frac} {β : ℝ}
    (v : PrimeView K X p β) (hl : 4 ≤ log X) (hk : 831 ≤ K)
    (hma : ∀ p ∈ packet ⌊(log X)^K⌋₊, ∀ β : ℝ, |β| * X ≤ 2*(log X)^K →
      ∀ a b : ℕ, PF.span X a b → ‖PF.arcSum (freq p + β) PF.theta a b -
        wt p.1 * (∑ j ∈ Ioc a b, PF.phase β j)‖ ≤ PF.save X 110)
    (hmi : ∀ α : ℝ, PF.minor X K α → ∀ b : ℕ, X/4-1 ≤ b → b ≤ X →
      ‖PF.arcSum α PF.theta 0 b‖ ≤ PF.save X 220)
    (hab : PF.span X a b) :
    ‖PF.arcSum (freq p + β) PF.theta a b -
      (if p ∈ packet (cap X) then block (freq p + β) a b p else 0)‖ ≤ 2 * PF.save X 110 := by
  have hL : 0 < log X := by linarith
  by_cases hq : (p.1:ℝ) ≤ (log X)^K
  · have hm : p ∈ packet ⌊(log X)^K⌋₊ :=
      mem_sigma.mpr ⟨mem_Icc.mpr ⟨v.pos,Nat.le_floor hq⟩,v.unit⟩
    have hβ : |β| * X ≤ 2 * (log X)^K := by
      have hp1 : (1:ℝ) ≤ p.1 := by exact_mod_cast v.pos
      have hh := (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (abs_nonneg β) hp1) (Nat.cast_nonneg X)).trans v.err
      exact hh.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    have he : ‖PF.arcSum (freq p + β) PF.theta a b -
        block (freq p + β) a b p‖ ≤ PF.save X 110 := by
      rw [block, add_sub_cancel_left]
      exact hma _ hm β hβ a b hab
    rw [two_mul]
    split
    · exact he.trans (le_add_of_nonneg_right (by unfold PF.save; positivity))
    · rename_i hn
      rw [sub_zero]
      have ht := norm_add_le (PF.arcSum (freq p + β) PF.theta a b - block (freq p + β) a b p)
        (block (freq p + β) a b p)
      rw [sub_add_cancel] at ht
      exact ht.trans (add_le_add he (outside_block hp v hl hab.2.2 hn))
  · have hn : p ∉ packet (cap X) := by
      intro hm
      have hm' : (p.1:ℝ) ≤ cap X := Nat.cast_le.mpr (mem_Icc.mp (mem_sigma.mp hm).1).2
      exact hq (hm'.trans ((Nat.floor_le (by positivity : 0 ≤ (log X)^240)).trans
        (pow_le_pow_right₀ (by linarith) (by omega))))
    rw [ite_eq_right hn, sub_zero]
    exact prime_minor v hl hmi (le_of_not_ge hq) hab

private theorem packet_expansion (h a b : ℕ) (u : ℝ) (p : Frac) :
    (∑ x ∈ Ioc a b, ((theta x:ℂ) - ram h x) * PF.phase u x) =
      (PF.arcSum u PF.theta a b - (if p ∈ packet h then block u a b p else 0)) -
        ∑ r ∈ (packet h).erase p, block u a b r := by
  have he : (∑ x ∈ Ioc a b, ram h x * PF.phase u x) = ∑ r ∈ packet h, block u a b r := by
    simp only [ram, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [block, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sub_eq_add_neg, PF.phase_add]
    ring
  simp only [sub_mul, sum_sub_distrib, he]
  rw [sub_sub]
  by_cases hp : p ∈ packet h
  · rw [ite_eq_left hp, add_sum_erase _ _ hp]
    rfl
  · rw [ite_eq_right hp, zero_add, erase_eq_of_notMem hp]
    rfl

private theorem save_collect {X : ℕ} (hl : 4 ≤ log X) :
    2 * PF.save X 110 + PF.save X 110 ≤ PF.save X 100 := by
  have hL : 0 < log X := by linarith
  have h3 : (3:ℝ) ≤ (log X)^10 :=
    (show 3 ≤ log X by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  calc
    _ = 3 * PF.save X 110 := by ring
    _ ≤ (log X)^10 * PF.save X 110 :=
      mul_le_mul_of_nonneg_right h3 (by unfold PF.save; positivity)
    _ = PF.save X 100 := by
      unfold PF.save
      rw [show 110 = 10 + 100 from rfl, pow_add]
      field_simp

private theorem eventual_power (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, (log X)^K ≤ (X:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (K:ℝ) zero_lt_one).def zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hX
  simpa only [Real.rpow_one, Real.rpow_natCast, Real.norm_of_nonneg (Nat.cast_nonneg X),
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) K), one_mul] using hX

theorem prime_fourier (hg : Geometric) (hgap : GapBound) (hm : MajorTheta) (hp : PhiBound) :
    SmoothPrime := by
  let K := PF.minorK 220
  have hk : 831 ≤ K := by unfold K PF.minorK; decide
  filter_upwards [hm K 110, PF.minor_theta 220, eventual_power K, eventual_power (K+241),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4),
    eventually_gt_atTop 0] with X hma hmi hlp hx hl hx0 α a b hab
  change 4 ≤ log X at hl
  obtain ⟨p,β,z,he,v⟩ := find_view (by linarith) hlp α
  simp only [he,phase_period]
  rw [packet_expansion _ _ _ _ p]
  exact (norm_sub_le _ _).trans ((add_le_add (main_compare hp v hl hk hma hmi hab)
    (other_sum hg hgap v hl hk hx hx0 a b)).trans (save_collect hl))

end FB
end
