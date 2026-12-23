import Mathlib
import Conjectures.Goldbach.JointThetaVariance

noncomputable section

namespace JointMass

def modulus (N : ℕ) := 6 * 2^(Nat.log 2 (Nat.sqrt N / 6))
def window (N : ℕ) :=
  (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (m*(N-m)).Coprime 6)
def cell (N r : ℕ) := (window N).filter (fun m => m % modulus N = r)
def leftCount (S : Finset ℕ) : ℝ := (S.filter Nat.Prime).card
def rightCount (N : ℕ) (S : Finset ℕ) : ℝ :=
  (S.filter (fun m => (N-m).Prime)).card
def mass (N : ℕ) (S : Finset ℕ) : ℝ :=
  leftCount S * rightCount N S / (S.card : ℝ)

def Coverage : Prop :=
  ∃ N₀ : ℕ, 36 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
    ∃ G : Finset ℕ, G ⊆ Finset.range (modulus N) ∧
      modulus N ≤ 12 * G.card ∧
      ∀ r ∈ G,
        (N : ℝ) ≤ 4 * (modulus N : ℝ) * (Real.log N * leftCount (cell N r)) ∧
        (N : ℝ) ≤ 4 * (modulus N : ℝ) * (Real.log N * rightCount N (cell N r))

theorem modulus_pos (N : ℕ) : 0 < modulus N := by
  unfold modulus
  positivity

set_option maxHeartbeats 1600000 in
theorem totalSize (N : ℕ) (G : Finset ℕ) :
    (∑ r ∈ G, ((cell N r).card : ℝ)) ≤ (N : ℝ) := by
  have h : (∑ r ∈ G, (cell N r).card) ≤ N := by
    calc
      _ = ∑ r ∈ G, ∑ m ∈ window N, if m % modulus N = r then 1 else 0 := by
        simp [cell, ← Finset.sum_filter]
      _ = ∑ m ∈ window N, ∑ r ∈ G, if m % modulus N = r then 1 else 0 :=
        Finset.sum_comm
      _ ≤ ∑ _m ∈ window N, 1 := by
        apply Finset.sum_le_sum
        intro m _
        by_cases hmem : m % modulus N ∈ G <;> simp [Finset.sum_ite_eq, hmem]
      _ = (window N).card := by simp
      _ ≤ N := by
        simpa [window] using (Finset.card_le_card
          (Finset.filter_subset (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧
            (m*(N-m)).Coprime 6) (Finset.range N)))
  exact_mod_cast h

set_option maxHeartbeats 1600000 in
theorem localBound (n q l a b s : ℝ) (hn : 0 < n) (hq : 0 < q) (hs : 0 < s)
    (ha : n ≤ 4*q*(l*a)) (hb : n ≤ 4*q*(l*b)) :
    n / (96*q) ≤ l^2 * (a*b/s) + s/2304 := by
  have h₁ : n/(4*q) ≤ l*a := (div_le_iff₀ (by positivity : 0 < 4*q)).2
    (by linarith)
  have h₂ : n/(4*q) ≤ l*b := (div_le_iff₀ (by positivity : 0 < 4*q)).2
    (by linarith)
  have hp := mul_le_mul h₁ h₂ (by positivity) (by linarith [show 0 < n/(4*q) by positivity])
  have hh : 2 * (n/(4*q)) * (s/48) ≤ l^2*(a*b) + (s/48)^2 := by
    nlinarith [sq_nonneg (n/(4*q) - s/48)]
  have he : n/(96*q)*s = 2 * (n/(4*q)) * (s/48) := by
    field_simp
    <;> ring
  suffices h : n / (96*q) * s ≤ (l^2 * (a*b/s) + s/2304) * s from
    le_of_mul_le_mul_right h hs
  rw [he, add_mul, mul_assoc (l^2) (a*b/s) s, div_mul_cancel₀ _ hs.ne']
  nlinarith

set_option maxHeartbeats 1600000 in
theorem fromCoverage (h : Coverage) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 36 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      c * (N : ℝ) ≤ (Real.log N)^2 *
        ∑ r ∈ Finset.range (modulus N), mass N (cell N r) := by
  obtain ⟨N₀, h₀, hc⟩ := h
  refine ⟨1/2304, by norm_num, N₀, h₀, ?_⟩
  intro N hN he
  obtain ⟨G, hG, hcard, hgood⟩ := hc N hN he
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : (0 : ℝ) < modulus N := by exact_mod_cast modulus_pos N
  have hsum : (∑ _r ∈ G, (N : ℝ)/(96*modulus N)) ≤
      ∑ r ∈ G, ((Real.log N)^2 * mass N (cell N r) + ((cell N r).card : ℝ)/2304) := by
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨ha,hb⟩ := hgood r hr
    have hs : (0 : ℝ) < (cell N r).card := by
      by_contra! hz
      have hz' : (cell N r).card = 0 := by exact_mod_cast (le_antisymm hz (by positivity))
      have hempty := Finset.card_eq_zero.mp hz'
      have hzero : leftCount (cell N r) = 0 := by simp [hempty, leftCount]
      rw [hzero, mul_zero, mul_zero] at ha
      exact hn.not_ge ha
    exact localBound (N : ℝ) (modulus N : ℝ) (Real.log N) (leftCount (cell N r))
      (rightCount N (cell N r)) ((cell N r).card : ℝ) hn hq hs ha hb
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_div] at hsum
  have hcount : (modulus N : ℝ) ≤ 12 * (G.card : ℝ) := by exact_mod_cast hcard
  have hlow : (N : ℝ)/1152 ≤ G.card * ((N : ℝ)/(96*modulus N)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 96 * modulus N)).2
    nlinarith [mul_le_mul_of_nonneg_left hcount hn.le]
  have hsub : (∑ r ∈ G, mass N (cell N r)) ≤
      ∑ r ∈ Finset.range (modulus N), mass N (cell N r) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hG
    intro r _ _
    unfold mass leftCount rightCount
    positivity
  have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg (Real.log N))
  linarith [totalSize N G]


-- Select one admissible progression mod 6. For even N both r and N-r
-- avoid 2 and 3. Reflection permutes admissible classes.
def rows (N : ℕ) : Finset ℕ :=
  (Finset.range (modulus N)).filter
    (fun r => r % 6 = if N % 3 = 1 then 5 else 1)

theorem rows_large (N : ℕ) : modulus N ≤ 6 * (rows N).card := by
  let d : ℕ := 2 ^ (Nat.log 2 (Nat.sqrt N / 6))
  let a : ℕ := if N % 3 = 1 then 5 else 1
  have ha : a < 6 := by unfold a; split <;> decide
  have hq : modulus N = 6*d := rfl
  let f : ℕ → ℕ := fun i => 6*i+a
  have hf : (Finset.range d).image f ⊆ rows N := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    have hi' := Finset.mem_range.mp hi
    apply Finset.mem_filter.mpr
    change f i ∈ Finset.range (modulus N) ∧ f i % 6 = a
    rw [Finset.mem_range, hq]
    unfold f
    constructor <;> omega
  have hinj : Function.Injective f := by
    intro i j h
    unfold f at h
    omega
  have h := Finset.card_le_card hf
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h
  rw [hq]
  exact Nat.mul_le_mul_left 6 h

def scaled (N : ℕ) (v : ℝ) : ℝ := 4 * (modulus N : ℝ) * (Real.log N * v)
def loss (N : ℕ) (v : ℝ) : ℝ := (max 0 (2 * (N : ℝ) - scaled N v))^2
def energy (N r : ℕ) : ℝ :=
  loss N (leftCount (cell N r)) + loss N (rightCount N (cell N r))

-- A one-sided mean square estimate on two marginal counts only.
-- The natural scaled mean is asymptotic to 6N, not 2N.
def MarginalEstimate : Prop :=
  ∃ N₀ : ℕ, 36 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
    12 * (∑ r ∈ rows N, energy N r) ≤ (modulus N : ℝ) * (N : ℝ)^2

theorem energy_nonneg (N r : ℕ) : 0 ≤ energy N r := by
  unfold energy loss
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem scaled_of_small_loss {N : ℕ} {v : ℝ} (h : loss N v < (N : ℝ)^2) :
    (N : ℝ) ≤ scaled N v := by
  by_contra! hh
  have hx : (N : ℝ) ≤ max 0 (2 * (N : ℝ) - scaled N v) :=
    le_trans (by linarith : (N : ℝ) ≤ 2 * (N : ℝ) - scaled N v) (le_max_right _ _)
  exact (not_le_of_gt h) (pow_le_pow_left₀ (by positivity) hx 2)

set_option maxHeartbeats 1600000 in
theorem coverage_of_marginal (h : MarginalEstimate) : Coverage := by
  obtain ⟨N₀,h₀,hE⟩ := h
  refine ⟨N₀,h₀,?_⟩
  intro N hN he
  let G := (rows N).filter (fun r => energy N r < (N : ℝ)^2)
  let B := rows N \ G
  have hG : G ⊆ rows N := Finset.filter_subset _ _
  have hB : B ⊆ rows N := Finset.sdiff_subset
  have hsum : (B.card : ℝ) * (N : ℝ)^2 ≤ ∑ r ∈ rows N, energy N r := by
    calc
      _ = ∑ _r ∈ B, (N : ℝ)^2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ B, energy N r := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hr₁,hr₂⟩ := Finset.mem_sdiff.mp hr
        exact le_of_not_gt (fun hlt => hr₂ (Finset.mem_filter.mpr ⟨hr₁,hlt⟩))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB (fun r _ _ => energy_nonneg N r)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : 12 * (B.card : ℝ) ≤ (modulus N : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (N : ℝ)^2 by positivity)
    linarith [hE N hN he]
  have hb' : 12 * B.card ≤ modulus N := by exact_mod_cast hb
  have hc : B.card = (rows N).card - G.card := Finset.card_sdiff_of_subset hG
  have hrows : rows N ⊆ Finset.range (modulus N) := Finset.filter_subset _ _
  refine ⟨G, hG.trans hrows, ?_, ?_⟩
  · have hr := rows_large N
    omega
  · intro r hr
    have hu : energy N r < (N : ℝ)^2 := (Finset.mem_filter.mp hr).2
    unfold energy at hu
    exact ⟨scaled_of_small_loss (N := N) (v := leftCount (cell N r)) (lt_of_le_of_lt (le_add_of_nonneg_right
      (show 0 ≤ loss N (rightCount N (cell N r)) from sq_nonneg _)) hu),
      scaled_of_small_loss (N := N) (v := rightCount N (cell N r)) (lt_of_le_of_lt (le_add_of_nonneg_left
      (show 0 ≤ loss N (leftCount (cell N r)) from sq_nonneg _)) hu)⟩

def units (N : ℕ) := (Finset.range (modulus N)).filter (fun r => r.Coprime (modulus N))
def flipRow (N r : ℕ) := (N-r) % modulus N

theorem mod_small (N : ℕ) (hn : 36 ≤ N) : modulus N ≤ Nat.sqrt N := by
  have hs : 6 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa using hn)
  have ht := Nat.pow_log_le_self 2 (show Nat.sqrt N / 6 ≠ 0 by omega)
  unfold modulus
  omega

theorem six_dvd (N : ℕ) : 6 ∣ modulus N := by
  unfold modulus
  exact dvd_mul_right _ _

theorem unit_of_six {N r : ℕ} (hr : r < modulus N) (h : r % 6 = 1 ∨ r % 6 = 5) :
    r ∈ units N := by
  have hc : r.Coprime 6 := by
    apply (ZMod.coprime_mod_iff_coprime r 6).mp
    rcases h with h|h <;> rw [h] <;> decide
  have h₂ : r.Coprime 2 := hc.coprime_dvd_right (by decide : 2 ∣ 6)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hc.mul_right (h₂.pow_right _)⟩

set_option maxHeartbeats 1600000 in
theorem row_props {N r : ℕ} (hn : 36 ≤ N) (he : Even N) (hr : r ∈ rows N) :
    r ∈ units N ∧ flipRow N r ∈ units N ∧ r ≤ N := by
  obtain ⟨hr₀,ha⟩ := Finset.mem_filter.mp hr
  have hr' := Finset.mem_range.mp hr₀
  have hle := le_trans hr'.le ((mod_small N hn).trans (Nat.sqrt_le_self N))
  have hmod : flipRow N r % 6 = (N-r) % 6 :=
    (Nat.mod_modEq (N-r) (modulus N)).of_dvd (six_dvd N)
  have hev := Nat.even_iff.mp he
  refine ⟨unit_of_six hr' ?_, unit_of_six (Nat.mod_lt _ (modulus_pos N)) ?_, hle⟩
  · split at ha <;> omega
  · rw [hmod]
    split at ha <;> omega

theorem flip_inj {N : ℕ} (hn : 36 ≤ N) (he : Even N) :
    Set.InjOn (flipRow N) (↑(rows N) : Set ℕ) := by
  intro r hr s hs h
  obtain ⟨hr',_,hrn⟩ := row_props hn he hr
  obtain ⟨hs',_,hsn⟩ := row_props hn he hs
  have h₁ : N-r ≡ N-s [MOD modulus N] := h
  have h₂ : N-r+r ≡ N-s+s [MOD modulus N] := by
    rw [Nat.sub_add_cancel hrn, Nat.sub_add_cancel hsn]
  have h₃ : r % modulus N = s % modulus N := h₁.add_left_cancel h₂
  rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr').1),
       Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hs').1)] at h₃

def primesTo (x : ℝ) (q a : ℕ) :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q])
def theta (x : ℝ) (q a : ℕ) := ∑ p ∈ primesTo x q a, Real.log (p : ℝ)
def band (N a : ℕ) :=
  primesTo (3*(N:ℝ)/4) (modulus N) a \ primesTo ((N:ℝ)/4) (modulus N) a
def err (N : ℕ) (x : ℝ) (a : ℕ) :=
  (theta x (modulus N) a - x / ((modulus N).totient : ℝ))^2

theorem band_props {N a p : ℕ} (hp : p ∈ band N a) :
    p.Prime ∧ p ≡ a [MOD modulus N] ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧ p < N := by
  obtain ⟨hh,hl⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hi,pr,hm⟩ := Finset.mem_filter.mp hh
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_Icc.mp hi
  have hu : (p:ℝ) ≤ 3*(N:ℝ)/4 := (Nat.le_floor_iff (by positivity)).mp hp₂
  have hl' : (N:ℝ)/4 < p := by
    by_contra! h
    exact hl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₁,Nat.le_floor h⟩,pr,hm⟩)
  have h₁ : N < 4*p := by exact_mod_cast (show (N:ℝ) < 4*p by linarith)
  have h₂ : 4*p ≤ 3*N := by exact_mod_cast (show 4*(p:ℝ) ≤ 3*N by linarith)
  exact ⟨pr,hm,h₁.le,h₂,by omega⟩

theorem band_upper {N : ℕ} (hn : 36 ≤ N) (a : ℕ) :
    theta (3*(N:ℝ)/4) (modulus N) a - theta ((N:ℝ)/4) (modulus N) a ≤
      Real.log N * (band N a).card := by
  have hsub : primesTo ((N:ℝ)/4) (modulus N) a ⊆
      primesTo (3*(N:ℝ)/4) (modulus N) a := by
    intro p hp
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.Icc_subset_Icc le_rfl
      (Nat.floor_mono (by linarith [show (0:ℝ) ≤ N by positivity])) hi,h⟩
  have he : theta (3*(N:ℝ)/4) (modulus N) a - theta ((N:ℝ)/4) (modulus N) a =
      ∑ p ∈ band N a, Real.log (p:ℝ) := by
    apply sub_eq_iff_eq_add.mpr
    exact (Finset.sum_sdiff hsub).symm
  rw [he]
  calc
    _ ≤ ∑ _p ∈ band N a, Real.log (N:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨pr,_,_,_,hle⟩ := band_props hp
      exact Real.log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast hle.le)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem reflected {N r p : ℕ} (hr : r ≤ N) (hp : p ≤ N)
    (hm : p ≡ r [MOD modulus N]) : N-p ≡ N-r [MOD modulus N] := by
  apply hm.add_left_cancel
  rw [Nat.add_sub_of_le hp, Nat.add_sub_of_le hr]

theorem point_in_cell {N r p : ℕ} (hn : 36 ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hm : p ≡ r [MOD modulus N]) (h₁ : N ≤ 4*p) (h₂ : 4*p ≤ 3*N) :
    p ∈ cell N r := by
  obtain ⟨ha,hb,hle⟩ := row_props hn he hr
  have cop : ∀ m a : ℕ, a ∈ units N → m ≡ a [MOD modulus N] → m.Coprime 6 := by
    intro m a hu hma
    have h6 : m % 6 = a % 6 := hma.of_dvd (six_dvd N)
    rw [← ZMod.coprime_mod_iff_coprime m 6, h6, ZMod.coprime_mod_iff_coprime]
    exact (Finset.mem_filter.mp hu).2.coprime_dvd_right (six_dvd N)
  have hb' : N-p ≡ flipRow N r [MOD modulus N] :=
    (reflected hle (by omega) hm).trans (Nat.mod_modEq _ _).symm
  have hcop := (cop p r ha hm).mul_left (cop (N-p) _ hb hb')
  have hr' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),h₁,h₂,hcop⟩,
    Eq.trans (show p % modulus N = r % modulus N from hm) (Nat.mod_eq_of_lt hr')⟩

set_option maxHeartbeats 1600000 in
theorem band_counts {N r : ℕ} (hn : 36 ≤ N) (he : Even N) (hr : r ∈ rows N) :
    ((band N r).card : ℝ) ≤ leftCount (cell N r) ∧
    ((band N (flipRow N r)).card : ℝ) ≤ rightCount N (cell N r) := by
  unfold leftCount rightCount
  constructor
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    obtain ⟨pr,hm,h₁,h₂,_⟩ := band_props hp
    exact Finset.mem_filter.mpr ⟨point_in_cell hn he hr hm h₁ h₂,pr⟩
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      obtain ⟨pr,hm,h₁,h₂,hle⟩ := band_props hp
      have hrn := (row_props hn he hr).2.2
      have hmod : p ≡ N-r [MOD modulus N] := hm.trans (Nat.mod_modEq _ _)
      have hmod' := reflected (N := N) (r := N-r) (by omega) hle.le hmod
      rw [Nat.sub_sub_self hrn] at hmod'
      change N-p ∈ (cell N r).filter (fun m => (N-m).Prime)
      exact Finset.mem_filter.mpr ⟨point_in_cell hn he hr hmod' (by omega) (by omega),
        by simpa only [Nat.sub_sub_self hle.le] using pr⟩
    · intro p hp t ht h
      have hp' := (band_props hp).2.2.2.2
      have ht' := (band_props ht).2.2.2.2
      change N-p = N-t at h
      omega

def pairErr (N a : ℕ) := err N (3*(N:ℝ)/4) a + err N ((N:ℝ)/4) a

set_option maxHeartbeats 1600000 in
theorem loss_bound {N : ℕ} (hn : 36 ≤ N) (a : ℕ) (v : ℝ)
    (hv : ((band N a).card : ℝ) ≤ v) :
    loss N v ≤ 32 * (modulus N : ℝ)^2 * pairErr N a := by
  let q : ℝ := modulus N
  let φ : ℝ := (modulus N).totient
  let x : ℝ := 3*(N:ℝ)/4
  let y : ℝ := (N:ℝ)/4
  let A := theta x (modulus N) a - x/φ
  let B := theta y (modulus N) a - y/φ
  have hq : 0 < q := by dsimp [q]; exact_mod_cast modulus_pos N
  have hφ : 0 < φ := by dsimp [φ]; exact_mod_cast Nat.totient_pos.mpr (modulus_pos N)
  have hφq : φ ≤ q := by dsimp [φ,q]; exact_mod_cast Nat.totient_le (modulus N)
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hb : theta x (modulus N) a - theta y (modulus N) a ≤ Real.log N * v :=
    (band_upper hn a).trans (mul_le_mul_of_nonneg_left hv hl)
  have hmain : 2*(N:ℝ) ≤ 4*q*(x/φ-y/φ) := by
    rw [← sub_div, ← mul_div_assoc]
    apply (le_div_iff₀ hφ).2
    dsimp [x,y]
    nlinarith [mul_le_mul_of_nonneg_right hφq (Nat.cast_nonneg (α := ℝ) N)]
  have hdiff : 2*(N:ℝ) - 4*q*(Real.log N*v) ≤ 4*q*(B-A) := by
    unfold A B
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*q by positivity)]
  change (max 0 (2*(N:ℝ) - 4*q*(Real.log N*v)))^2 ≤ 32*q^2*(A^2+B^2)
  rcases le_total (2*(N:ℝ) - 4*q*(Real.log N*v)) 0 with h|h
  · rw [max_eq_left h, zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  · rw [max_eq_right h]
    apply (pow_le_pow_left₀ h hdiff 2).trans
    nlinarith [sq_nonneg (4*q*(A+B))]

theorem sum_rows {N : ℕ} {f : ℕ → ℕ} (hf : ∀ r ∈ rows N, f r ∈ units N)
    (hi : Set.InjOn f (↑(rows N) : Set ℕ)) :
    (∑ r ∈ rows N, pairErr N (f r)) ≤ ∑ a ∈ units N, pairErr N a := by
  rw [← Finset.sum_image hi]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
    exact hf r hr
  · intro a _ _
    unfold pairErr err
    positivity

set_option maxHeartbeats 1600000 in
theorem total_energy {N : ℕ} (hn : 36 ≤ N) (he : Even N) :
    (∑ r ∈ rows N, energy N r) ≤
      64 * (modulus N : ℝ)^2 * ∑ a ∈ units N, pairErr N a := by
  have hs := sum_rows (N := N) (f := id)
    (fun _ hr => (row_props hn he hr).1) (fun _ _ _ _ h => h)
  have ht := sum_rows (N := N) (f := flipRow N)
    (fun _ hr => (row_props hn he hr).2.1) (flip_inj hn he)
  calc
    _ ≤ ∑ r ∈ rows N, 32*(modulus N : ℝ)^2 *
          (pairErr N (id r) + pairErr N (flipRow N r)) := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨ha,hb⟩ := band_counts hn he hr
      rw [mul_add]
      exact add_le_add (loss_bound hn r _ ha) (loss_bound hn (flipRow N r) _ hb)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      linarith [mul_le_mul_of_nonneg_left (add_le_add hs ht)
        (show 0 ≤ 32*(modulus N : ℝ)^2 by positivity)]

open Filter

theorem eventual_log (C : ℝ) (hc : 0 < C) :
    ∃ n : ℕ, ∀ N : ℕ, n ≤ N →
      1536*C*(Real.log N)^4 ≤ Real.sqrt N := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (show (0:ℝ) < 1/2 by norm_num)).def
      (show 0 < (1536*C)⁻¹ by positivity)
  have hh := (tendsto_natCast_atTop_atTop.eventually h)
  obtain ⟨n,hn⟩ := eventually_atTop.1 hh
  refine ⟨n,?_⟩
  intro N hN
  have ht := hn N hN
  change ‖Real.log (N:ℝ) ^ (4:ℝ)‖ ≤ (1536*C)⁻¹ * ‖(N:ℝ) ^ ((1:ℝ)/2)‖ at ht
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show (4:ℝ) = ((4:ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (by positivity)] at ht
  exact (le_inv_mul_iff₀ (by positivity : 0 < 1536*C)).mp ht

theorem variance_pair {C : ℝ} (hc : 0 < C)
    (hv : ∀ (q : ℕ) [NeZero q] (x : ℝ), 4 ≤ x →
      (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        (theta x q a - x / (q.totient : ℝ))^2) ≤ C*x*(Real.log x)^4)
    {N : ℕ} (hn : 36 ≤ N) :
    (∑ a ∈ units N, pairErr N a) ≤ 2*C*N*(Real.log N)^4 := by
  letI : NeZero (modulus N) := ⟨(modulus_pos N).ne'⟩
  have hN : (36:ℝ) ≤ N := by exact_mod_cast hn
  have aux : ∀ x : ℝ, 4 ≤ x → x ≤ N →
      (∑ a ∈ units N, err N x a) ≤ C*N*(Real.log N)^4 := by
    intro x hx hxn
    apply (hv (modulus N) x hx).trans
    have hp : 0 < x := by linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxn hc.le)
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ x))
        (Real.log_le_log hp hxn) 4) (by positivity) (by positivity)
  unfold pairErr
  rw [Finset.sum_add_distrib]
  linarith [aux (3*(N:ℝ)/4) (by linarith) (by linarith),
    aux ((N:ℝ)/4) (by linarith) (by linarith)]

set_option maxHeartbeats 1600000 in
theorem marginalEstimate : MarginalEstimate := by
  obtain ⟨C,hc,hv⟩ := Conjectures.Goldbach.JointThetaVariance
  obtain ⟨n,hn⟩ := eventual_log C hc
  refine ⟨max 36 n, le_max_left _ _, ?_⟩
  intro N hN he
  have h₀ := (max_le_iff.mp hN).1
  have h₁ := hn N (max_le_iff.mp hN).2
  have h₂ : (modulus N : ℝ) ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast (pow_le_pow_left₀ (Nat.zero_le _) (mod_small N h₀) 2).trans
      (Nat.sqrt_le' N)
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt (by positivity)] at h₃
  calc
    _ ≤ 12 * (64*(modulus N : ℝ)^2 * (2*C*N*(Real.log N)^4)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (total_energy h₀ he).trans
      exact mul_le_mul_of_nonneg_left (variance_pair hc hv h₀) (by positivity)
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (modulus N : ℝ)*N by positivity)]

theorem centralCoverage : Coverage := coverage_of_marginal marginalEstimate

end JointMass

theorem Conjectures.Goldbach.JointMarginalMassLowerBound :
  (by
      classical
      exact
        ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 36 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        let W := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (m*(N-m)).Coprime 6)
        let A := fun S : Finset ℕ => ((S.filter Nat.Prime).card : ℝ)
        let B := fun S : Finset ℕ => ((S.filter (fun m => (N-m).Prime)).card : ℝ)
        let E := fun S : Finset ℕ => A S * B S / (S.card:ℝ)
        let T := fun q r : ℕ => W.filter (fun m => m % q = r)
        let M := fun q : ℕ => ∑ r ∈ Finset.range q, E (T q r)
        let q := 6 * 2^(Nat.log 2 (Nat.sqrt N / 6))
        c * (N : ℝ) ≤ (Real.log (N : ℝ))^2 * M q) := by
  exact JointMass.fromCoverage JointMass.centralCoverage

end
