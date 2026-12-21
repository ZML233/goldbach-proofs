import Conjectures.TriangleLogSaving.By08.AnalyticInputs
import Conjectures.TriangleLogSaving.By08.CharConstruction

namespace Conjectures.TriangleLogSaving.By08Proof

lemma ite_inst_eq {P : Prop} {inst1 inst2 : Decidable P} (a b : ℕ) :
    @ite ℕ P inst1 a b = @ite ℕ P inst2 a b := by
  cases inst1 <;> cases inst2 <;> first | rfl | contradiction

private lemma log_pow_thirteen_le_exp {X : ℕ} (hX : 3 ≤ X) :
    (Real.log (X : ℝ)) ^ 13 ≤ (13 : ℝ) ^ 13 * (X : ℝ) := by
  let L : ℝ := Real.log (X : ℝ)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have h1 : L / 13 ≤ Real.exp (L / 13) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (L / 13))
  have h2 : (L / 13) ^ 13 ≤ (Real.exp (L / 13)) ^ 13 :=
    pow_le_pow_left₀ (by positivity) h1 13
  rw [div_pow, ← Real.exp_nat_mul, show ((13 : ℕ) : ℝ) * (L / 13) = L by push_cast; ring,
    Real.exp_log hX_pos] at h2
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (13 : ℝ) ^ 13)).mp h2

theorem not_thick_of_two_mixed_supports :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      let L := Real.log (X : ℝ)
      let K := ⌊L * Real.exp (-(6 / 5 : ℝ) * Real.sqrt (Real.log L))⌋₊
      ∀ n ∈ Finset.Ico X (2 * X),
        (∃ S ∈ (rows n).powerset, ∃ T ∈ (rows n).powerset,
          S.Nonempty ∧ T.Nonempty ∧ S ≠ T ∧ ok n S ∧ ok n T ∧ (S ∪ T).card ≤ K) →
        ¬ BuyiPr08.PrimeMatrix.Community.thick (1 / 8) n := by
  obtain ⟨C_all, hC_pos, h_all⟩ := no_all_ones_nontrivial_char
  let A13 : ℝ := (13 : ℝ) ^ 13
  have hA13_pos : 0 < A13 := by dsimp [A13]; positivity
  let M₀ : ℝ := max 10 (max (160 * C_all) (64 * A13))
  let X₁ : ℕ := max 3 (⌈Real.exp M₀⌉₊ + 1)
  refine ⟨X₁, le_max_left _ _, ?_⟩
  intro X hX L K n hnI hex hthick
  have hX3 : 3 ≤ X := (le_max_left 3 _).trans hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h_exp_le : Real.exp M₀ ≤ (X : ℝ) := by
    have hceil_lt : ⌈Real.exp M₀⌉₊ < X := by
      have : ⌈Real.exp M₀⌉₊ + 1 ≤ X := (le_max_right 3 _).trans hX
      omega
    exact (Nat.le_ceil (Real.exp M₀)).trans (by exact_mod_cast hceil_lt.le)
  have hM₀_le_L : M₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos M₀) h_exp_le
    rwa [Real.log_exp] at this
  have hL10 : (10 : ℝ) ≤ L := (le_max_left 10 _).trans hM₀_le_L
  have hLC : 160 * C_all ≤ L :=
    ((le_max_left _ _).trans (le_max_right 10 _)).trans hM₀_le_L
  have hLA : 64 * A13 ≤ L :=
    ((le_max_right _ _).trans (le_max_right 10 _)).trans hM₀_le_L
  have hL_pos : 0 < L := by linarith
  -- Derive 64 * L^12 ≤ X using L^13 ≤ 13^13 * X and 64 * 13^13 ≤ L.
  have h64L12 : 64 * L ^ 12 ≤ (X : ℝ) := by
    have hpow : L ^ 13 ≤ A13 * (X : ℝ) := log_pow_thirteen_le_exp hX3
    have hmul : A13 * (64 * L ^ 12) ≤ A13 * (X : ℝ) := by
      calc
        A13 * (64 * L ^ 12) = (64 * A13) * L ^ 12 := by ring
        _ ≤ L * L ^ 12 := mul_le_mul_of_nonneg_right hLA (by positivity)
        _ = L ^ 13 := by ring
        _ ≤ A13 * (X : ℝ) := hpow
    exact le_of_mul_le_mul_left hmul hA13_pos
  -- Bound Y := ⌊L^10⌋₊.
  let Y : ℕ := ⌊L ^ 10⌋₊
  have hL10_ge4 : (4 : ℝ) ≤ L ^ 10 := by
    have h1 : (1 : ℝ) ≤ L ^ 9 := one_le_pow₀ (by linarith)
    have h4 : (4 : ℝ) ≤ L := by linarith
    calc
      (4 : ℝ) = 4 * 1 := by ring
      _ ≤ L * L ^ 9 := mul_le_mul h4 h1 zero_le_one hL_pos.le
      _ = L ^ 10 := by ring
  have hY4 : 4 ≤ Y := Nat.le_floor (by exact_mod_cast hL10_ge4)
  have hY_le : (Y : ℝ) ≤ L ^ 10 := Nat.floor_le (by positivity)
  have hY_ge : (1 / 2 : ℝ) * L ^ 10 ≤ (Y : ℝ) := by
    have hsub : L ^ 10 - 1 ≤ (Y : ℝ) := (Nat.sub_one_lt_floor (L ^ 10)).le
    linarith
  -- Deduce Y < m n from thick (1 / 8) n.
  obtain ⟨hXn, hn2X⟩ := Finset.mem_Ico.mp hnI
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * L := by
    have hle2X : Real.log (n : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log hn_pos (by exact_mod_cast hn2X.le)
    rw [Real.log_mul two_ne_zero hX_pos.ne'] at hle2X
    have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans_le (by norm_num)
    linarith
  have hlogn_sq : (Real.log (n : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
    calc
      (Real.log (n : ℝ)) ^ 2 ≤ (2 * L) ^ 2 :=
        pow_le_pow_left₀ hlogn_pos.le hlogn_le 2
      _ = 4 * L ^ 2 := by ring
  have hm_ge : 2 * L ^ 10 ≤ (m n : ℝ) := by
    have hth : (1 / 8 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (m n : ℝ) := hthick
    have hmul1 : (1 / 8 : ℝ) * (n : ℝ) ≤ (m n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hlogn_pos)).mp hth
    have hmul2 : (1 / 8 : ℝ) * (n : ℝ) ≤ (m n : ℝ) * (4 * L ^ 2) :=
      hmul1.trans (mul_le_mul_of_nonneg_left hlogn_sq (Nat.cast_nonneg _))
    have hXnR : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hXn
    have h8L12 : (2 * L ^ 10) * (4 * L ^ 2) ≤ (m n : ℝ) * (4 * L ^ 2) := by
      calc
        (2 * L ^ 10) * (4 * L ^ 2) = (1 / 8 : ℝ) * (64 * L ^ 12) := by ring
        _ ≤ (1 / 8 : ℝ) * (X : ℝ) := by linarith
        _ ≤ (1 / 8 : ℝ) * (n : ℝ) := by linarith
        _ ≤ (m n : ℝ) * (4 * L ^ 2) := hmul2
    exact le_of_mul_le_mul_right h8L12 (by positivity : 0 < 4 * L ^ 2)
  have hY_lt_m : Y < m n := by
    have hL10_pos : 0 < L ^ 10 := by positivity
    have hltR : (Y : ℝ) < (m n : ℝ) := by linarith
    exact Nat.cast_lt.mp hltR
  -- Construct nontrivial character χ mod Q with χ(p) = 1 for all primes 5 ≤ p ≤ Y.
  obtain ⟨S, hSpow, T, hTpow, hSne, hTne, hSTne, hokS, hokT, hSTcard⟩ := hex
  obtain ⟨W, hWsub, hWne, hWcard, b, hb, hWeq⟩ :=
    exists_zero_const_subset (Finset.mem_powerset.mp hSpow) (Finset.mem_powerset.mp hTpow)
      hSne hTne hSTne hokS hokT hSTcard
  obtain ⟨Q, hQnz, χ, hQ_le, hχ_ne1, hχ_primes⟩ :=
    exists_nontrivial_char_of_subset hWsub hWne hb hWeq
  have : NeZero Q := hQnz
  -- Bound K ≤ L and log(2 * Q * Y) ≤ 4 * L^2.
  have hK_le_L : (K : ℝ) ≤ L := by
    have hexp_le1 : Real.exp (-(6 / 5 : ℝ) * Real.sqrt (Real.log L)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := Real.sqrt_nonneg (Real.log L)
        linarith)
    have hprod_nn : 0 ≤ L * Real.exp (-(6 / 5 : ℝ) * Real.sqrt (Real.log L)) := by positivity
    exact (Nat.floor_le hprod_nn).trans (mul_le_of_le_one_right hL_pos.le hexp_le1)
  have hQ_le_2XK : (Q : ℝ) ≤ 4 * ((2 * (X : ℝ)) ^ K) := by
    have h1 : Q ≤ 4 * (2 * X) ^ K := by
      calc
        Q ≤ 4 * n ^ W.card := hQ_le
        _ ≤ 4 * (2 * X) ^ W.card :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hn2X.le W.card)
        _ ≤ 4 * (2 * X) ^ K :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega : 0 < 2 * X) hWcard)
    have h1R : (Q : ℝ) ≤ ((4 * (2 * X) ^ K : ℕ) : ℝ) := by exact_mod_cast h1
    simpa [Nat.cast_mul, Nat.cast_pow] using h1R
  have h2QY_exp : 2 * (Q : ℝ) * (Y : ℝ) ≤ Real.exp (4 * L ^ 2) := by
    have h8_exp : (8 : ℝ) ≤ Real.exp L :=
      (show (8 : ℝ) ≤ L + 1 by linarith).trans (Real.add_one_le_exp L)
    have h2X_exp : 2 * (X : ℝ) ≤ Real.exp (2 * L) := by
      have h2_exp : (2 : ℝ) ≤ Real.exp L := by
        have h21 : (2 : ℝ) ≤ Real.exp 1 := by
          simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
        exact h21.trans (Real.exp_le_exp.mpr (by linarith))
      calc
        2 * (X : ℝ) = 2 * Real.exp L := by rw [Real.exp_log hX_pos]
        _ ≤ Real.exp L * Real.exp L :=
          mul_le_mul_of_nonneg_right h2_exp (Real.exp_nonneg L)
        _ = Real.exp (2 * L) := by rw [← Real.exp_add, two_mul]
    have h2XK_exp : (2 * (X : ℝ)) ^ K ≤ Real.exp (2 * L ^ 2) := by
      calc
        (2 * (X : ℝ)) ^ K ≤ (Real.exp (2 * L)) ^ K :=
          pow_le_pow_left₀ (by positivity) h2X_exp K
        _ = Real.exp ((K : ℝ) * (2 * L)) := (Real.exp_nat_mul (2 * L) K).symm
        _ ≤ Real.exp (2 * L ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hY_exp : (Y : ℝ) ≤ Real.exp (L ^ 2) := by
      have hL_exp : L ≤ Real.exp L :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp L)
      calc
        (Y : ℝ) ≤ L ^ 10 := hY_le
        _ ≤ (Real.exp L) ^ 10 := pow_le_pow_left₀ hL_pos.le hL_exp 10
        _ = Real.exp (((10 : ℕ) : ℝ) * L) := (Real.exp_nat_mul L 10).symm
        _ ≤ Real.exp (L ^ 2) := Real.exp_le_exp.mpr (by push_cast; nlinarith)
    calc
      2 * (Q : ℝ) * (Y : ℝ) ≤ 2 * (4 * (2 * (X : ℝ)) ^ K) * (Y : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (Y : ℝ) by positivity]
      _ = (8 * (2 * (X : ℝ)) ^ K) * (Y : ℝ) := by ring
      _ ≤ (Real.exp L * Real.exp (2 * L ^ 2)) * Real.exp (L ^ 2) := by
        refine mul_le_mul (mul_le_mul h8_exp h2XK_exp (by positivity) (Real.exp_nonneg _))
          hY_exp (by positivity) (by positivity)
      _ = Real.exp (L + 2 * L ^ 2 + L ^ 2) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (4 * L ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hQ_pos : (1 : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by
    exact_mod_cast (show 1 ≤ Y by omega)
  have hlog_nn : 0 ≤ Real.log (2 * (Q : ℝ) * (Y : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have hlog_le : Real.log (2 * (Q : ℝ) * (Y : ℝ)) ≤ 4 * L ^ 2 := by
    have := Real.log_le_log (by positivity : 0 < 2 * (Q : ℝ) * (Y : ℝ)) h2QY_exp
    rwa [Real.log_exp] at this
  -- Apply GRH character contradiction.
  have hgrh := h_all Q χ hχ_ne1 Y hY4 (hχ_primes Y hY_lt_m)
  have hsqY_le : Real.sqrt (Y : ℝ) ≤ L ^ 5 := by
    calc
      Real.sqrt (Y : ℝ) ≤ Real.sqrt (L ^ 10) := Real.sqrt_le_sqrt hY_le
      _ = Real.sqrt ((L ^ 5) ^ 2) := by rw [show L ^ 10 = (L ^ 5) ^ 2 by ring]
      _ = L ^ 5 := Real.sqrt_sq (by positivity)
  have hlog_sq_le : (Real.log (2 * (Q : ℝ) * (Y : ℝ))) ^ 2 ≤ 16 * L ^ 4 := by
    calc
      (Real.log (2 * (Q : ℝ) * (Y : ℝ))) ^ 2 ≤ (4 * L ^ 2) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = 16 * L ^ 4 := by ring
  have hY_upper : (Y : ℝ) ≤ (16 * C_all) * L ^ 9 := by
    calc
      (Y : ℝ) ≤ C_all * Real.sqrt (Y : ℝ) * (Real.log (2 * (Q : ℝ) * (Y : ℝ))) ^ 2 := hgrh
      _ ≤ C_all * (L ^ 5) * (16 * L ^ 4) := by
        have h1 : C_all * Real.sqrt (Y : ℝ) ≤ C_all * L ^ 5 :=
          mul_le_mul_of_nonneg_left hsqY_le hC_pos.le
        exact mul_le_mul h1 hlog_sq_le (sq_nonneg _) (by positivity)
      _ = (16 * C_all) * L ^ 9 := by ring
  have hL9_pos : 0 < L ^ 9 := by positivity
  have hstrict : (16 * C_all) * L ^ 9 < (1 / 2 : ℝ) * L ^ 10 := by
    have hlt_C : 16 * C_all < (1 / 2 : ℝ) * L := by linarith
    calc
      (16 * C_all) * L ^ 9 < ((1 / 2 : ℝ) * L) * L ^ 9 :=
        mul_lt_mul_of_pos_right hlt_C hL9_pos
      _ = (1 / 2 : ℝ) * L ^ 10 := by ring
  linarith

end Conjectures.TriangleLogSaving.By08Proof

theorem Conjectures.TriangleLogSaving.By08 : (open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
let m := fun n : ℕ => (rows n).card
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x*x) % q = (Nat.nth Nat.Prime j) % q then (0:ℕ) else 1
let inds := fun n : ℕ => Finset.range (m n)
let tail := fun n => (inds n).filter fun j => 2 ≤ j
let eta := fun j => if (Nat.nth Nat.Prime j) % 4 = 3 then (1:ℕ) else 0
let b0 := fun q j => (bit q j + bit q 1 * eta j) % 2
let ok := fun n (S : Finset ℕ) =>
  ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧ ∀ j ∈ tail n, (∑ q ∈ S, b0 q j) % 2 = (a+b*eta j) % 2
∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let L := Real.log X
let F := (Finset.Ico X (2*X)).filter fun n => Even n ∧
  ∃ S ∈ (rows n).powerset, ∃ T ∈ (rows n).powerset,
    S.Nonempty ∧ T.Nonempty ∧ S ≠ T ∧ ok n S ∧ ok n T ∧
    (S ∪ T).card ≤ ⌊L*Real.exp (-(6/5:ℝ)*Real.sqrt (Real.log L))⌋₊
(F.card:ℝ)*L^d ≤ C*X) := by
  dsimp only
  intro d
  obtain ⟨C, hC, X₀, hX₀, hsp⟩ := Conjectures.TriangleLogSaving.By08Proof.sparse_not_thick d
  obtain ⟨X₁, _, hnot_thick⟩ := Conjectures.TriangleLogSaving.By08Proof.not_thick_of_two_mixed_supports
  refine ⟨C, hC, max X₀ X₁, hX₀.trans (le_max_left _ _), ?_⟩
  intro X hX
  have hX0' : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX1' : X₁ ≤ X := (le_max_right _ _).trans hX
  have hX3 : 3 ≤ X := hX₀.trans hX0'
  have hL_nn : 0 ≤ (Real.log (X : ℝ)) ^ d :=
    pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))) d
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) hL_nn).trans
    (hsp X hX0')
  intro n hn
  rw [Conjectures.TriangleLogSaving.By08Proof.mem_filter_any] at hn
  obtain ⟨hnI, hev, S, hSpow, T, hTpow, hSne, hTne, hSTne, hokS, hokT, hSTcard⟩ := hn
  rw [Conjectures.TriangleLogSaving.By08Proof.mem_filter_any]
  refine ⟨hnI, hev, hnot_thick X hX1' n hnI ?_⟩
  have hrows_eq :
      ((Finset.range n).filter fun q =>
        n < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n - q) ∧ Odd (n - q)) =
      Conjectures.TriangleLogSaving.By08Proof.rows n :=
    Finset.filter_congr (fun _ _ => Iff.rfl)
  have htail_eq :
      ((Finset.range (((Finset.range n).filter fun q =>
        n < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n - q) ∧ Odd (n - q)).card)).filter
          fun j => 2 ≤ j) =
      Conjectures.TriangleLogSaving.By08Proof.tail n := by
    rw [hrows_eq]
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  have hbit_eq (q j : ℕ)
      {inst : Decidable (∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q)} :
      (@ite _ (∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q)
        inst (0 : ℕ) 1) =
      Conjectures.TriangleLogSaving.By08Proof.bit q j := by
    dsimp only [Conjectures.TriangleLogSaving.By08Proof.bit,
      BuyiPr08.PrimeMatrix.Community.bit]
    exact Conjectures.TriangleLogSaving.By08Proof.ite_inst_eq 0 1
  have heta_eq (j : ℕ)
      {inst : Decidable ((Nat.nth Nat.Prime j) % 4 = 3)} :
      (@ite _ ((Nat.nth Nat.Prime j) % 4 = 3) inst (1 : ℕ) 0) =
      Conjectures.TriangleLogSaving.By08Proof.eta j := by
    dsimp only [Conjectures.TriangleLogSaving.By08Proof.eta]
    exact Conjectures.TriangleLogSaving.By08Proof.ite_inst_eq 1 0
  have hb0_eq (q j : ℕ)
      {inst1 : Decidable (∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q)}
      {inst2 : Decidable (∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime 1) % q)}
      {inst3 : Decidable ((Nat.nth Nat.Prime j) % 4 = 3)} :
      ((@ite _ (∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q)
        inst1 (0 : ℕ) 1) +
        (@ite _ (∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime 1) % q)
          inst2 (0 : ℕ) 1) *
        (@ite _ ((Nat.nth Nat.Prime j) % 4 = 3) inst3 (1 : ℕ) 0)) % 2 =
      Conjectures.TriangleLogSaving.By08Proof.b0 q j := by
    rw [hbit_eq q j, hbit_eq q 1, heta_eq j]
    rfl
  rw [hrows_eq] at hSpow hTpow
  refine ⟨S, hSpow, T, hTpow, hSne, hTne, hSTne, ?_, ?_, hSTcard⟩
  · obtain ⟨a, b, ha, hb, hS⟩ := hokS
    refine ⟨a, b, ha, hb, fun j hj => ?_⟩
    rw [← htail_eq] at hj
    refine Eq.trans ?_ (Eq.trans (hS j hj) ?_)
    · exact congrArg (· % 2) (Finset.sum_congr rfl fun q _ => (hb0_eq q j).symm)
    · exact congrArg (fun x => (a + b * x) % 2) (heta_eq j)
  · obtain ⟨a, b, ha, hb, hT⟩ := hokT
    refine ⟨a, b, ha, hb, fun j hj => ?_⟩
    rw [← htail_eq] at hj
    refine Eq.trans ?_ (Eq.trans (hT j hj) ?_)
    · exact congrArg (· % 2) (Finset.sum_congr rfl fun q _ => (hb0_eq q j).symm)
    · exact congrArg (fun x => (a + b * x) % 2) (heta_eq j)
