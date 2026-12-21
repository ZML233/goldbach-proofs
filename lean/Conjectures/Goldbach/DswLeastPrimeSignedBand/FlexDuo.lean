import Mathlib
import Conjectures.Goldbach.DswCartierPelletOddRows.ScaleClosure
import Conjectures.Goldbach.FfsumOdd.SliceEstimates

section

open OddCarrier Polynomial Finset Filter
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswLeastPrime

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound

theorem flex_duo_shape {N A Q b d k m v u w h₁ h₂ y r s K c n U Δ a j : ℕ}
    (p : FlexScale N A Q b k U y a K j)
    (g : Region N A (v + u) (v + w) m h₁ h₂ N)
    (l : Lengths N (v + u) (v + w) m h₂ a Δ s r c d n)
    (ht : smallDepth K b ≤ y) :
    DuoShape v u w m h₁ h₂ y y s r a d (testDepth b) b (smallDepth K b) c n K
      (3 + 4 * (k + 2) * y) := by
  obtain ⟨hb, hy, ha⟩ := p.Bbound
  have hp := l.prime
  have hn := l.total
  have hs := p.small
  have hc := l.room
  have hl := p.sieve
  have hm := l.length
  have hd := g.separated
  have hf := p.depth
  have hpt := Nat.mul_le_mul_left 𝓹 (ht.trans ha.le)
  have hpm := l.high
  have hpa := Cost.scaled a
  unfold testDepth at hf
  exact ⟨⟨hb.trans hy, by omega, by omega, p.positive, by omega, le_rfl⟩, g.left, g.left',
    g.right, by omega, ht, by omega, l.upper, l.mod, l.diff, l.total, l.max.trans p.limit, by omega⟩

theorem flex_duo_divisor (Q : ℕ) (hq : 0 < Q) :
    ∀ᶠ N : ℕ in atTop, ∀ {x y U : ℕ}, x ≤ N → fourth N ≤ U →
      N ≤ 2 * Q * y → U = y / 5000 → 1 ≤ U →
      x + divisorLoss (20000 * Q) N ≤ 𝓺 ^ (4 * U) := by
  filter_upwards [duo_power (𝓺 ^ (20000 * Q + 1)), duo_power 1] with N hd hn
  intro x y U hx hU hlow hu hh
  have hq' : 0 < 20000 * Q := by positivity
  have hy_le : y ≤ 2 * 5000 * U := by
    rw [hu] at hh ⊢
    exact Pick.coarse (by decide : 0 < 5000) hh
  have hN_le : N ≤ (20000 * Q) * U :=
    hlow.trans ((Nat.mul_le_mul_left (2 * Q) hy_le).trans_eq (by ring))
  have hdiv : N / (20000 * Q + 1) ≤ U := by
    have h1 : N / (20000 * Q + 1) ≤ N / (20000 * Q) :=
      Nat.div_le_div_left (Nat.le_succ _) hq'
    have h2 : N / (20000 * Q) ≤ U := (Nat.div_le_iff_le_mul_add_pred hq').mpr (by omega)
    exact h1.trans h2
  have hl : 2 ^ (N / (20000 * Q + 1)) ≤ 𝓺 ^ U :=
    (Nat.pow_le_pow_left (by have := order_ge; omega : 2 ≤ 𝓺) _).trans
      (Nat.pow_le_pow_right order_pos hdiv)
  have hp := Nat.pow_le_pow_right order_pos hU
  have ht : divisorLoss (20000 * Q) N ≤ 𝓺 ^ (2 * U) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul (hd.trans hp) hl
  rw [pow_one] at hn
  have hx' : x ≤ 𝓺 ^ (2 * U) := hx.trans ((Nat.le_succ N).trans ((hn.trans hp).trans
    (Nat.pow_le_pow_right order_pos (by omega))))
  refine le_trans ?_ (Nat.pow_le_pow_right order_pos (show 2 * U + 1 ≤ 4 * U by omega))
  rw [pow_succ]
  have hmul := Nat.mul_le_mul_left (𝓺 ^ (2 * U)) (show 2 ≤ 𝓺 by have := order_ge; omega)
  rw [mul_two] at hmul
  omega

theorem flex_duo_depth (K : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N : ℕ in atTop, smallDepth K (fourth N) ≤ ⌊κ * (N : ℝ)⌋₊ := by
  let M : ℕ := ⌈1 / κ⌉₊ + 1
  have hM : 0 < M := Nat.succ_pos _
  filter_upwards [fourth_small (M * 2 ^ (K + K + 2) * 2),
    (tendsto_floor_mul_atTop hκ).eventually (eventually_ge_atTop 1)] with N hsmall hy1
  have h1 : 1 / κ < (M : ℝ) := by
    have := Nat.le_ceil (1 / κ)
    dsimp only [M]
    push_cast
    linarith
  have hN_le : (N : ℝ) ≤ (M : ℝ) * ((⌊κ * (N : ℝ)⌋₊ : ℝ) + 1) := by
    have hlt := Nat.lt_floor_add_one (κ * (N : ℝ))
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h2 : (1 : ℝ) < (M : ℝ) * κ := (div_lt_iff₀ hκ).mp h1
    nlinarith
  have hN_nat : N ≤ 2 * M * ⌊κ * (N : ℝ)⌋₊ := by
    have h2 : (⌊κ * (N : ℝ)⌋₊ : ℝ) + 1 ≤ 2 * (⌊κ * (N : ℝ)⌋₊ : ℝ) := by
      have hy1' : (1 : ℝ) ≤ (⌊κ * (N : ℝ)⌋₊ : ℝ) := by exact_mod_cast hy1
      linarith
    have h3 : (N : ℝ) ≤ 2 * (M : ℝ) * (⌊κ * (N : ℝ)⌋₊ : ℝ) := by nlinarith
    exact_mod_cast h3
  have hsq : smallDepth K (fourth N) ≤ 2 ^ (K + K + 2) * (fourth N) ^ 2 := by
    unfold smallDepth
    have hle : fourth N ≤ (fourth N) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    calc
      fourth N * 2 ^ (K + K + 2) ≤ (fourth N) ^ 2 * 2 ^ (K + K + 2) :=
        Nat.mul_le_mul_right _ hle
      _ = 2 ^ (K + K + 2) * (fourth N) ^ 2 := by ring
  have hmul : (2 * M) * smallDepth K (fourth N) ≤ (2 * M) * ⌊κ * (N : ℝ)⌋₊ := by
    calc
      (2 * M) * smallDepth K (fourth N)
          ≤ (2 * M) * (2 ^ (K + K + 2) * (fourth N) ^ 2) := Nat.mul_le_mul_left _ hsq
      _ = M * 2 ^ (K + K + 2) * 2 * (fourth N) ^ 2 := by ring
      _ ≤ N := hsmall
      _ ≤ (2 * M) * ⌊κ * (N : ℝ)⌋₊ := hN_nat
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

def flex_duo_parameters {N A Q b d k m v u w h₁ h₂ y r s K c n U Δ a j z : ℕ}
    {D : Fin z → ℕ}
    (hd : DirectionSize s c (4 * A + 3) (rankFactor A) D)
    (q : Panel D (v + u) (v + w) s r h₂ (labelLength h₂ (v + w) m j) ((fixedMod j) ^ 𝓹).natDegree
        (Cost.marginalPrice K * n) U y)
    (hnarrow : v + w + 32 * U ≤ v + u + r)
    (hf : DuoFlat (4 * A + 3) (rankFactor A) k j (rate 3 k))
    (p : FlexScale N A Q b k U y a K j)
    (g : Region N A (v + u) (v + w) m h₁ h₂ N)
    (l : Lengths N (v + u) (v + w) m h₂ a Δ s r c d n)
    (ht : smallDepth K b ≤ y) (hv : v ≤ u) (hn : 2 * v + u ≤ N)
    (hb : v + u + divisorLoss (20000 * Q) N ≤ 𝓺 ^ (4 * U)) :
    DuoParameters D v u w m h₁ h₂ y y where
  s := s
  r := r
  k := k
  U := U
  H := Cost.marginalPrice K * n
  a := a
  d := d
  K := K
  n := n
  c := c
  b := b
  t := smallDepth K b
  T := testDepth b
  l := 4 * b
  o := freeLength m j
  j := labelLength h₂ (v + w) m j
  M := fixedMod j
  ε := rate 3 k
  N := N
  g := 20000 * Q
  shape := flex_duo_shape p g l ht
  panel := q
  narrow := hnarrow
  ctrl := p.ctrl l
  order := hv
  lower := le_rfl
  prime := q.big
  slots := q.lower
  room := p.enough l
  free := Nat.sub_le _ _
  leading := (p.label g.area l).1
  monic := fixedMod_monic j
  error := (tri_rate k).le
  cap := hn
  budget := hb
  supply := fun _ he hk hr => p.supplies g.area l he hk hr
  bound := hf hd q.length (p.room_for_sieve l) (p.jet l).1 (p.jet l).2 l.lower l.upper a

theorem flex_duo_region {N A v u w m h₁ h₂ : ℕ}
    (hs : u + Nat.sqrt N ≤ w) (hd : v + u + w + m = N)
    (hm : (𝓹 - 1) * (w - u) + 30 * (𝓹 * (N / A)) ≤ m)
    (hl : v + u + m ≤ h₁) (hl' : h₁ ≤ v + u + m + 1)
    (hr : v + w + m ≤ h₂) (hr' : h₂ ≤ v + w + m + 1) :
    Region N A (v + u) (v + w) m h₁ h₂ N := by
  refine ⟨le_rfl, by omega, by omega, hl, hl', hr, hr', by omega, ?_⟩
  rw [Nat.add_sub_add_left]
  exact hm

set_option maxHeartbeats 1500000 in
theorem flex_duo_uniform (A B D : ℕ) (ha : 0 < A) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ v u w m h₁ h₂ : ℕ,
      v ≤ u → u + Nat.sqrt n ≤ w → v + u + w + m = n →
      (𝓹 - 1) * (w - u) + 30 * (𝓹 * (n / A)) ≤ m →
      v + u + m ≤ h₁ → h₁ ≤ v + u + m + 1 →
      v + w + m ≤ h₂ → h₂ ≤ v + w + m + 1 →
      DuoEstimate v u w m h₁ h₂ y y ((2 : ℝ) ^ B * κ ^ B) (1 / (n : ℝ) ^ D) := by
  let K : ℕ := 16 * A
  have hk : 0 < K := by unfold K; positivity
  let C : ℕ := Cost.marginalPrice K
  obtain ⟨Q_rate, hQ_rate⟩ := Filter.eventually_atTop.mp (tri_enough C B ha)
  let Q_min : ℕ := max 3 (max (K * (Cost.baseLength K + 1)) Q_rate)
  refine ⟨1 / ((Q_min + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro κ hκ0 hκk
  set Q : ℕ := ⌊1 / κ⌋₊
  have hQ_ge : Q_min ≤ Q := by
    have hlt : ((Q_min + 1 : ℕ) : ℝ) < 1 / κ := by
      rw [lt_div_iff₀ hκ0]
      have hk' := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((Q_min + 1 : ℕ) : ℝ))).mp hκk
      linarith
    exact (Nat.le_succ Q_min).trans (Nat.le_floor hlt.le)
  have hQ3 : 3 ≤ Q := (le_max_left 3 _).trans hQ_ge
  have hq : 0 < Q := by omega
  have hQ_rate_le : Q_rate ≤ Q :=
    ((le_max_right _ Q_rate).trans (le_max_right 3 _)).trans hQ_ge
  have hQ_kbase : Cost.baseLength K + 1 ≤ Q / K := by
    rw [Nat.le_div_iff_mul_le hk, mul_comm]
    exact ((le_max_left _ Q_rate).trans (le_max_right 3 _)).trans hQ_ge
  have hk₀ : 1 ≤ Q / (16 * A) := by change 1 ≤ Q / K; omega
  have hk₁ : Cost.baseLength (16 * A) ≤ Q / (16 * A) := by change Cost.baseLength K ≤ Q / K; omega
  have hQ_inv_le : 1 / (Q : ℝ) ^ B ≤ (2 : ℝ) ^ B * κ ^ B := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
    have h2 : 1 / κ ≤ 2 * (Q : ℝ) := by linarith
    have h3 : 1 / (Q : ℝ) ≤ 2 * κ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Q)]
      have h2' := (div_le_iff₀ hκ0).mp h2
      linarith
    calc
      1 / (Q : ℝ) ^ B = (1 / (Q : ℝ)) ^ B := (one_div_pow (Q : ℝ) B).symm
      _ ≤ (2 * κ) ^ B := pow_le_pow_left₀ (by positivity) h3 B
      _ = (2 : ℝ) ^ B * κ ^ B := mul_pow 2 κ B
  have hr : factorCap C Q * (rate 3 (Q / (16 * A)) + rate 3 (Q / (16 * A))) ≤
      (2 : ℝ) ^ B * κ ^ B := (hQ_rate Q hQ_rate_le).trans hQ_inv_le
  have hp : 0 < rankFactor A := by unfold rankFactor; positivity
  obtain ⟨j, hj⟩ := exists_duo_flat (4 * A + 3) (rankFactor A) (Q / K) hp (tri_rate (Q / K))
  have h_ev : ∀ᶠ n : ℕ in atTop,
      FlexScale n A Q (fourth n) (Q / (16 * A))
        (⌊κ * (n : ℝ)⌋₊ / 5000) ⌊κ * (n : ℝ)⌋₊ (n / A) (16 * A) j ∧
      (∀ {p_mult q_modes : ℝ} {v w s r h m T t y U : ℕ},
        0 ≤ p_mult → p_mult ≤ factorCap C Q → 0 ≤ q_modes →
        q_modes ≤ (𝓺 : ℝ) ^ Pick.width j → fourth n ≤ U →
        v + w + h ≤ 8 * n → s ≤ 8 * n → r ≤ 8 * n → m ≤ 8 * n →
        T ≤ 8 * n → t ≤ 8 * n → y ≤ 8 * n →
        p_mult * (duoOmitCost (v + w) s r h m T t / (𝓺 : ℝ) ^ fourth n) +
          q_modes * (p_mult * duoCellCost v w h m y s (fourth n)) +
          1 / (𝓺 : ℝ) ^ (5 * U) ≤ 1 / (n : ℝ) ^ D) ∧
      smallDepth K (fourth n) ≤ ⌊κ * (n : ℝ)⌋₊ ∧
      (∀ {x y U : ℕ}, x ≤ n → fourth n ≤ U → n ≤ 2 * Q * y → U = y / 5000 → 1 ≤ U →
        x + divisorLoss (20000 * Q) n ≤ 𝓺 ^ (4 * U)) := by
    filter_upwards [
      flex_scales ha hκ0 hQ3 hk₀ hk₁ j,
      duo_decay (factorCap C Q) ((𝓺 : ℝ) ^ Pick.width j) D,
      flex_duo_depth K hκ0,
      flex_duo_divisor Q hq] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨p, hl, ht, hd⟩ := hN n hn
  intro y v u w m h₁ h₂ hv hs he hm h₁l h₁r h₂l h₂r
  have g := flex_duo_region hs he hm h₁l h₁r h₂l h₂r
  obtain ⟨s, c, d, t, l⟩ := choose_lengths g p.coarse p.positive
  obtain ⟨z, D₀, hD, q⟩ := p.choose_slots g.area l
  have hb := hd (show v + u ≤ n by omega) p.height p.cut_lower p.size (p.start.trans p.height)
  let params := flex_duo_parameters hD q
    (by have := p.cutoff; have := p.sparse; have := l.offset; omega) hj p g l ht hv (by omega) hb
  have hM : params.multiplier ≤ factorCap C Q := p.cap l
  have hη : params.scale ≤ (2 : ℝ) ^ B * κ ^ B :=
    (mul_le_mul_of_nonneg_right hM (add_nonneg (tri_rate (Q / K)).le (tri_rate (Q / K)).le)).trans hr
  have hτ : params.leakage + 1 / (𝓺 : ℝ) ^ (5 * params.U) ≤ 1 / (n : ℝ) ^ D := by
    have hy := p.ymax
    have hx := g.free
    obtain ⟨h₀, hT, ht', h₃, h₄⟩ := p.maximums g.area l
    exact hl params.multiplier_nonneg hM (Nat.cast_nonneg _) (p.power_bound l) p.height
      (show v + w + h₂ ≤ 8 * n by omega) h₃ h₄ (show m ≤ 8 * n by omega) hT ht'
      (show y ≤ 8 * n by omega)
  intro F S X Y Z hS f
  exact params.estimate hη hτ hS f

end

end DswLeastPrime

end
