import Mathlib
import Conjectures.Goldbach.DswCartierPelletOddRows.GeneralEstimate

section

open OddCarrier Polynomial Finset
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswCartierPellet

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick Filter
open Pattern.Degree (PolyBound)
open SuperPolyChar2.Part52JointBinBound

structure FlexScale (N A Q b k U y a K j : ℕ) : Prop where
  pos : 0 < A
  coarse : a = N / A
  cost : K = 16 * A
  index : b = fourth N
  cut_upper : Q * y ≤ N
  cut_lower : N ≤ 2 * Q * y
  count : 0 < Q
  size : U = y / 5000
  start : 1 ≤ b
  height : b ≤ U
  width : Pick.width j ≤ U
  sparse : 4 * y < a
  sieve : 3 + 4 * (k + 2) * y ≤ a
  room : Cost.baseLength K * U ≤ a
  slots : 12 * (4 * A + 3) ≤ a
  depth : 4 * testDepth b + 𝓹 * testDepth b ≤ Nat.sqrt N
  small : 5 * testDepth b + b * smallDepth K b ≤ a
  large : Cost.Large K (160000 * Q) U
  panel : PanelCost A (Cost.marginalPrice K) N U

theorem flex_capacity {N Q y U n : ℕ} (hlow : N ≤ 2 * Q * y)
    (hu : U = y / 5000) (hU : 1 ≤ U) (hn : n ≤ 8 * N) :
    n ≤ 160000 * Q * U := by
  subst U
  have hy : y ≤ 2 * 5000 * (y / 5000) := Pick.coarse (by decide : 0 < 5000) hU
  have hN : N ≤ 2 * Q * (2 * 5000 * (y / 5000)) :=
    hlow.trans (Nat.mul_le_mul_left (2 * Q) hy)
  exact hn.trans ((Nat.mul_le_mul_left 8 hN).trans_eq (by ring))

theorem flex_sieve_lengths {N A Q k K U y a : ℕ}
    (ha : 0 < A) (hk : 1 ≤ k) (hk' : k = Q / (16 * A))
    (hc : Cost.baseLength K ≤ k) (hu : U = y / 5000) (h₀ : 1 ≤ U)
    (hx : Q * y ≤ N) (hh : a = N / A) :
    4 * y < a ∧ 3 + 4 * (k + 2) * y ≤ a ∧ Cost.baseLength K * U ≤ a := by
  have hlo : 16 * k * y ≤ a := by
    rw [hh, Nat.le_div_iff_mul_le ha]
    have hm : k * (16 * A) ≤ Q := by rw [hk']; exact Nat.div_mul_le_self _ _
    exact (show 16 * k * y * A = k * (16 * A) * y by ring).trans_le
      ((Nat.mul_le_mul_right _ hm).trans hx)
  have hmin : y ≤ k * y := Nat.le_mul_of_pos_left _ hk
  have hmax : Cost.baseLength K * U ≤ k * y := Nat.mul_le_mul hc (by omega)
  rw [mul_assoc] at hlo
  refine ⟨by omega, ?_, by omega⟩
  rw [mul_assoc, add_mul]
  omega

theorem tendsto_floor_mul_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun N : ℕ => ⌊κ * (N : ℝ)⌋₊) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((M : ℝ) / κ)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  apply Nat.le_floor
  have h1 : (M : ℝ) / κ ≤ (N : ℝ) := hN₀.le.trans (by exact_mod_cast hN)
  rw [div_le_iff₀ hκ] at h1
  linarith

theorem floor_inv_cut_upper {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ⌊1 / κ⌋₊ * ⌊κ * (N : ℝ)⌋₊ ≤ N := by
  have h1 : (⌊1 / κ⌋₊ : ℝ) ≤ 1 / κ := Nat.floor_le (by positivity)
  have h2 : (⌊κ * (N : ℝ)⌋₊ : ℝ) ≤ κ * (N : ℝ) := Nat.floor_le (by positivity)
  have hmul : (⌊1 / κ⌋₊ : ℝ) * (⌊κ * (N : ℝ)⌋₊ : ℝ) ≤ (1 / κ) * (κ * (N : ℝ)) :=
    mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  have hsimp : (1 / κ) * (κ * (N : ℝ)) = (N : ℝ) := by
    rw [← mul_assoc, one_div_mul_cancel hκ.ne', one_mul]
  rw [hsimp] at hmul
  exact_mod_cast hmul

theorem floor_inv_cut_lower {κ : ℝ} (hκ : 0 < κ) (hQ : 3 ≤ ⌊1 / κ⌋₊)
    {N : ℕ} (hy : ⌊1 / κ⌋₊ ≤ ⌊κ * (N : ℝ)⌋₊) :
    N ≤ 2 * ⌊1 / κ⌋₊ * ⌊κ * (N : ℝ)⌋₊ := by
  set Q := ⌊1 / κ⌋₊
  set y := ⌊κ * (N : ℝ)⌋₊
  have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
  have h1' : (1 : ℝ) < ((Q : ℝ) + 1) * κ := (div_lt_iff₀ hκ).mp h1
  have h2 : κ * (N : ℝ) < (y : ℝ) + 1 := Nat.lt_floor_add_one (κ * (N : ℝ))
  have hN_le : (N : ℝ) ≤ ((Q : ℝ) + 1) * (κ * (N : ℝ)) := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hN_lt_real : (N : ℝ) < ((Q : ℝ) + 1) * ((y : ℝ) + 1) :=
    hN_le.trans_lt (mul_lt_mul_of_pos_left h2 (by positivity))
  have hN_lt : N < (Q + 1) * (y + 1) := by
    exact_mod_cast hN_lt_real
  have h3y : 3 * y ≤ Q * y := Nat.mul_le_mul_right y hQ
  nlinarith

theorem flex_scales {A : ℕ} {κ : ℝ} (ha : 0 < A) (hκ : 0 < κ)
    (hQ3 : 3 ≤ ⌊1 / κ⌋₊) (hk : 1 ≤ ⌊1 / κ⌋₊ / (16 * A))
    (hk' : Cost.baseLength (16 * A) ≤ ⌊1 / κ⌋₊ / (16 * A)) (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, FlexScale N A ⌊1 / κ⌋₊ (fourth N) (⌊1 / κ⌋₊ / (16 * A))
      (⌊κ * (N : ℝ)⌋₊ / 5000) ⌊κ * (N : ℝ)⌋₊ (N / A) (16 * A) j := by
  set Q := ⌊1 / κ⌋₊
  have hq : 0 < Q := by omega
  have hy_top : Tendsto (fun N : ℕ => ⌊κ * (N : ℝ)⌋₊) atTop atTop :=
    tendsto_floor_mul_atTop hκ
  have ht : Tendsto (fun N : ℕ => ⌊κ * (N : ℝ)⌋₊ / 5000) atTop atTop :=
    (div_to_top 5000 (by decide)).comp hy_top
  filter_upwards [ht.eventually (Cost.eventually_large (16 * A) (160000 * Q)),
    ht.eventually (eventually_ge_atTop (Pick.width j)),
    (div_to_top _ ha).eventually (eventually_ge_atTop (12 * (4 * A + 3))),
    fourth_top.eventually (eventually_ge_atTop 1),
    fourth_depth (16 * A) ha,
    fourth_small (10000 * Q),
    hy_top.eventually (eventually_ge_atTop Q),
    panel_low A (Cost.marginalPrice (16 * A))]
    with N hg hw hl hb hs hv hyQ hp
  have hb' : 1 ≤ fourth N := hb
  have hupper : Q * ⌊κ * (N : ℝ)⌋₊ ≤ N := floor_inv_cut_upper hκ N
  have hlower : N ≤ 2 * Q * ⌊κ * (N : ℝ)⌋₊ := floor_inv_cut_lower hκ hQ3 hyQ
  have hh : fourth N ≤ ⌊κ * (N : ℝ)⌋₊ / 5000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 5000)).mpr
    have hx := Nat.le_self_pow (by decide : 2 ≠ 0) (fourth N)
    have hmul1 : (10000 * Q) * fourth N ≤ (10000 * Q) * fourth N ^ 2 :=
      Nat.mul_le_mul_left _ hx
    have hmul2 : 2 * Q * (fourth N * 5000) ≤ 2 * Q * ⌊κ * (N : ℝ)⌋₊ := by
      calc
        2 * Q * (fourth N * 5000) = (10000 * Q) * fourth N := by ring
        _ ≤ (10000 * Q) * fourth N ^ 2 := hmul1
        _ ≤ N := hv
        _ ≤ 2 * Q * ⌊κ * (N : ℝ)⌋₊ := hlower
    exact Nat.le_of_mul_le_mul_left hmul2 (by omega : 0 < 2 * Q)
  obtain ⟨h₁, h₂, h₃⟩ := flex_sieve_lengths ha hk rfl hk' rfl (hb'.trans hh) hupper rfl
  exact ⟨ha, rfl, rfl, rfl, hupper, hlower, hq, rfl, hb, hh, hw,
    h₁, h₂, h₃, hl, hs.1, hs.2, hg, hp hh⟩

section FlexScaleProps

variable {N A Q b d k m v u h e y r s K c n U Δ f a j : ℕ}

theorem FlexScale.cutoff (p : FlexScale N A Q b k U y a K j) : 5000 * U ≤ y := by
  rw [p.size]
  exact Nat.mul_div_le _ _

theorem FlexScale.positive (p : FlexScale N A Q b k U y a K j) : 0 < a :=
  (Nat.zero_le _).trans_lt p.sparse

theorem FlexScale.limit (p : FlexScale N A Q b k U y a K j) : 8 * N ≤ K * a := by
  have ha := p.positive
  rw [p.coarse] at ha
  rw [p.cost, p.coarse]
  exact (Nat.mul_le_mul_left 8 (Pick.coarse p.pos ha)).trans_eq (by ring)

theorem FlexScale.top (p : FlexScale N A Q b k U y a K j) : 8 * N ≤ (4 * b) ^ 4 := by
  have hb := p.start
  rw [p.index] at hb
  have hn : 1 ≤ N := hb.trans ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))
  rw [p.index, mul_pow]
  exact (Nat.mul_le_mul_left 8 (fourth_bound hn)).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide))

theorem FlexScale.Bbound (p : FlexScale N A Q b k U y a K j) :
    1 ≤ b ∧ b ≤ y ∧ y < a := by
  have h₁ := p.cutoff
  have h₂ := p.sparse
  have h₃ := p.height
  exact ⟨p.start, by omega, by omega⟩

theorem FlexScale.enough (p : FlexScale N A Q b k U y a K j)
    (w : Lengths N u v m h a Δ s r c d n) : 3 + 4 * (k + 2) * y ≤ m :=
  p.sieve.trans ((show a ≤ 3 * a by omega).trans w.length)

theorem FlexScale.room_for_sieve (p : FlexScale N A Q b k U y a K j)
    (w : Lengths N u v m h a Δ s r c d n) : Room m y (s + (𝓹 - 1) * r) c k := by
  obtain ⟨_, hy, ha⟩ := p.Bbound
  have hl := w.room
  have hw := w.high
  have hp := w.prime
  have hsc := Cost.scaled a
  have hpa := Nat.mul_le_mul_left 𝓹 ha.le
  exact ⟨by omega, p.sieve.trans (by omega), by omega, by omega⟩

theorem FlexScale.ctrl (p : FlexScale N A Q b k U y a K j)
    (w : Lengths N u v m h a Δ s r c d n) :
    Control m y s r (testDepth b) b (smallDepth K b) (4 * b) := by
  obtain ⟨hb, hy, _⟩ := p.Bbound
  have hs := p.small
  have hh := w.high
  have hsc := Cost.scaled a
  have hpt := Nat.mul_le_mul_left 𝓹 (show testDepth b ≤ a by omega)
  exact ⟨hy, by omega, by omega, le_rfl, Nat.mul_pos hb (by positivity),
    by omega, by omega, by omega⟩

theorem FlexScale.size_bound (p : FlexScale N A Q b k U y a K j)
    (w : Lengths N u v m h a Δ s r c d n) : n ≤ 160000 * Q * U :=
  flex_capacity p.cut_lower p.size (p.start.trans p.height) w.max

theorem FlexScale.group (p : FlexScale N A Q b k U y a K j)
    (g : RowArea N u v m e h f) (w : Lengths N u v m h a Δ s r c d n) :
    GroupShape v s r h Δ a (testDepth b) b (smallDepth K b) (4 * b)
      c d n K (3 + 4 * (k + 2) * y) := by
  have hv := g.separated
  have hu := w.offset
  exact w.shape p.positive p.start p.top p.limit p.small
    (p.depth.trans (by omega)) p.sieve g.right

theorem FlexScale.ymax (p : FlexScale N A Q b k U y a K j) : y ≤ N :=
  (Nat.le_mul_of_pos_left y p.count).trans p.cut_upper

theorem FlexScale.max (p : FlexScale N A Q b k U y a K j) : a ≤ N := by
  rw [p.coarse]
  exact Nat.div_le_self _ _

theorem FlexScale.jet (p : FlexScale N A Q b k U y a K j)
    (w : Lengths N u v m h a Δ s r c d n) :
    j < c ∧ ((fixedMod j) ^ 𝓹).natDegree + 𝓹 ≤ s + (𝓹 - 1) * r := by
  have ht := p.width
  unfold Pick.width at ht
  have hy := p.cutoff
  have ha := p.sparse
  have hr := w.room
  have hp := w.prime
  have hsc := Cost.scaled a
  have h1 := Nat.le_mul_of_pos_right 𝓹 (show 0 < j + 1 by omega)
  have h2 := Nat.le_mul_of_pos_left (j + 1) char_pos
  omega

theorem FlexScale.modes (p : FlexScale N A Q b k U y a K j)
    (w : Lengths N u v m h a Δ s r c d n) :
    (keptModes m ((fixedMod j) ^ 𝓹) (freeLength m j)).card ≤ 𝓺 ^ Pick.width j := by
  have ht := p.width
  unfold Pick.width at ht
  have hy := p.cutoff
  have ha := p.sparse
  have hm := w.length
  unfold freeLength Pick.width
  rw [modes_count (pow_ne_zero _ (fixedMod_monic _).ne_zero) (by omega) (by omega)]
  exact Nat.pow_le_pow_right order_pos (by omega)

theorem FlexScale.label (p : FlexScale N A Q b k U y a K j)
    (g : RowArea N u v m e h f) (w : Lengths N u v m h a Δ s r c d n) :
    labelLength h v m j + v + freeLength m j = h ∧
      labelLength h v m j + ((fixedMod j) ^ 𝓹).natDegree ≤ U := by
  have ht := p.width
  unfold Pick.width at ht
  have hh := g.right
  have hl := g.right'
  have hm := w.length
  have hy := p.cutoff
  have ha := p.sparse
  unfold labelLength freeLength
  omega

theorem FlexScale.scope (p : FlexScale N A Q b k U y a K j)
    (g : RowArea N u v m e h f) (w : Lengths N u v m h a Δ s r c d n) :
    Cost.Scope K (160000 * Q) n d (labelLength h v m j) (fixedMod j).natDegree y a U := by
  have hh := w.max.trans p.limit
  have hr := hh.trans (Nat.mul_le_mul_left _ w.base)
  exact ⟨p.size_bound w, hr, hh, by rw [← natDegree_pow]; exact (p.label g w).2,
    p.room.trans w.base, p.cutoff⟩

theorem FlexScale.supplies (p : FlexScale N A Q b k U y a K j)
    (g : RowArea N u v m e h f) (w : Lengths N u v m h a Δ s r c d n)
    {E : Poly} (he : monicAt v E) (hk : Squarefree E) (hr : OddGoldbach.rough y E) :
    goodSupply E ((fixedMod j) ^ 𝓹) a s h r (labelLength h v m j)
      (Cost.marginalPrice K * n) U := by
  have hp := w.prime
  have hpa := Cost.scaled a
  have hy := p.sparse
  have hb : 0 < K := by rw [p.cost]; exact Nat.mul_pos (by decide) p.pos
  exact Pick.supplies hb p.large (p.scope g w) w.total w.mod (by omega) he hk
    (fixedMod_monic j) hr w.diff

set_option maxHeartbeats 2000000 in
theorem FlexScale.choose_slots (p : FlexScale N A Q b k U y a K j)
    (g : RowArea N u v m e h f) (w : Lengths N u v m h a Δ s r c d n) :
    ∃ z : ℕ, ∃ D : Fin z → ℕ, DirectionSize s c (4 * A + 3) (rankFactor A) D ∧
      Panel D u v s r h (labelLength h v m j) ((fixedMod j) ^ 𝓹).natDegree
        (Cost.marginalPrice K * n) U y := by
  have hp := w.prime
  have hpa := Cost.scaled a
  have hq := w.slots
  have hr := w.offset
  have hs := p.sparse
  have ht := p.cutoff
  have ha := p.positive
  have hz := p.max
  have hv := g.exterior
  have hΔ : r - a ≤ N := (Nat.sub_le _ _).trans w.slotsMax
  obtain ⟨z, hz', D, hi, he, hd⟩ := spread_exists p.pos hΔ (p.coarse ▸ p.slots)
  have hj := (p.label g w).2
  have hw := w.high
  have hl := g.right
  have hc := w.size
  have hc' := w.primeMax
  have hc'' := p.panel.linear
  have hh : N ≤ 2 * A * a := by
    rw [p.coarse] at ha ⊢
    exact Pick.coarse p.pos ha
  have hD (i : Fin z) : a ≤ 4 * D i ∧ D i ≤ a := p.coarse.symm ▸ hd i
  refine ⟨z, D, ⟨by omega, by simpa using hz', Nat.le_add_right _ _, ?_, ?_⟩, ?_⟩
  · intro i
    have h_di := hD i
    have h_mul := Nat.mul_le_mul (Nat.sub_le 𝓹 1) h_di.2
    omega
  · intro i
    have hh' := Nat.mul_le_mul_left (2 * A) (hD i).1
    refine hc.trans (hh.trans (hh'.trans ?_))
    rw [show 2 * A * (4 * D i) = 8 * A * D i by ring]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · refine ⟨(show 2 ≤ 𝓹 by have := char_ge; omega).trans p.large.1,
        by omega, he.trans ?_, by omega, by omega, by omega, hj, by omega,
        fun i => by have := hD i; omega, fun i => by have := hD i; omega, hi, by omega,
        panel_fee p.panel w.max, by omega, ?_, ?_⟩
    · rw [← p.coarse, Nat.sub_add_cancel hq]
    · apply panel_powers p.panel (by omega) _ (by omega)
      rw [Fintype.card_fin]
      omega
    · apply panel_powers p.panel (by omega) _ (by omega)
      rw [Fintype.card_fin]
      omega

def FlexScale.params {z : ℕ} {D : Fin z → ℕ}
    (hd : DirectionSize s c (4 * A + 3) (rankFactor A) D)
    (q : Panel D u v s r h (labelLength h v m j) ((fixedMod j) ^ 𝓹).natDegree
        (Cost.marginalPrice K * n) U y)
    (hf : Flat (4 * A + 3) (rankFactor A) k j (rate 2 k))
    (scale : FlexScale N A Q b k U y a K j)
    (reg : RowArea N u v m e h f)
    (len : Lengths N u v m h a Δ s r c d n)
    (rarely : RareBound (fixedMod j) D v y a h (labelLength h v m j)
      (Cost.marginalPrice K * n) U u s) :
    RowParameters D u v m h y f where
  s := s
  r := r
  Δ := Δ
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
  j := labelLength h v m j
  M := fixedMod j
  ε := rate 2 k
  price := scale.group reg len
  panel := q
  ctrl := scale.ctrl len
  offset := len.offset
  lower := scale.start.trans scale.Bbound.2.1
  step := len.upper
  room := scale.enough len
  top := reg.target.trans ((show N ≤ 8 * N by omega).trans scale.top)
  free := Nat.sub_le _ _
  leading := (scale.label reg len).1
  monic := fixedMod_monic j
  error := (positive_rate k).le
  supply := rarely
  bound := fun E J F X Y hx => hf hd q.length (scale.room_for_sieve len)
    (scale.jet len).1 (scale.jet len).2 len.lower len.upper E J F X Y a hx

theorem FlexScale.cap (p : FlexScale N A Q b k U y a K j)
    (w : Lengths N u v m h a Δ s r c d n) :
    16 * ((Cost.marginalPrice K * n : ℕ) : ℝ) / U ≤
      factorCap (Cost.marginalPrice K) Q :=
  factor_bound (p.start.trans p.height) (p.size_bound w) rfl

theorem FlexScale.power_bound (p : FlexScale N A Q b k U y a K j)
    (w : Lengths N u v m h a Δ s r c d n) :
    ((keptModes m ((fixedMod j) ^ 𝓹) (freeLength m j)).card : ℝ) ≤
      (𝓺 : ℝ) ^ Pick.width j := by
  exact_mod_cast p.modes w

theorem FlexScale.maximums (p : FlexScale N A Q b k U y a K j)
    (g : RowArea N u v m e h f) (w : Lengths N u v m h a Δ s r c d n) :
    h ≤ 8 * N ∧ testDepth b ≤ 8 * N ∧ smallDepth K b ≤ 8 * N ∧ s ≤ 8 * N ∧ r ≤ 8 * N := by
  have hh := g.right'
  have hv := g.exterior
  have hm := g.free
  have hl := p.max
  have hd := p.positive
  have ht := p.small
  have hb := p.start
  have hs := w.primeMax
  have hr := w.slotsMax
  have ht' : smallDepth K b ≤ b * smallDepth K b := Nat.le_mul_of_pos_left _ hb
  omega

theorem flex_wide_available {z : ℕ} {D : Fin z → ℕ}
    (hp : 5 ≤ 𝓹) (g : RowArea N u v m e h f)
    (p : FlexScale N A Q b k U y a K j) (hQ : 160000 * Q ≤ U)
    (hm : 3 * (v - u) + u + 10000 * (𝓹 * a) ≤ m) (hc : Wide.Choice m (v - u) a r)
    (w : Lengths N u v m h a (v - u) s r c d n)
    (q : Panel D u v s r h (labelLength h v m j) ((fixedMod j) ^ 𝓹).natDegree
        (Cost.marginalPrice K * n) U y) :
    RareBound (fixedMod j) D v y a h (labelLength h v m j)
      (Cost.marginalPrice K * n) U u s := by
  have h₀ := p.sparse
  have h₁ := p.cutoff
  have h₂ := p.large.1
  have h₃ := hc.many
  have h₄ := hc.cap
  have h₅ := w.total
  have h₆ := w.base
  have hK : 0 < K := by rw [p.cost]; exact Nat.mul_pos (by decide) p.pos
  have hA : Wide.Funds (fixedMod j) K (160000 * Q) n d (labelLength h v m j) y a U :=
    ⟨hK, by omega, hQ, p.large, p.scope g w, fixedMod_monic j⟩
  let τ := v - u - r + 100 * a
  obtain ⟨_, _, _, L, l, sp, hL⟩ := Wide.range_data (y := y) hp (by omega) g hc w hm
    (q.labels.trans (by omega)) (show τ = v - u - r + 100 * a from rfl)
  exact Wide.wide_rare q (fixedMod_monic j) (by omega) w.total w.mod l.free w.diff
    (by unfold τ; omega) (l.total_bound hA sp hL (by omega))

end FlexScaleProps

section ExponentialDecay

theorem fourth_quarter_bound {N : ℕ} (hN : 1 ≤ N) (hb4 : 1 ≤ fourth N / 4) :
    N ≤ 65536 * (fourth N / 4) ^ 4 := by
  have hfb : N ≤ 16 * (fourth N) ^ 4 := fourth_bound hN
  have hle : fourth N ≤ 8 * (fourth N / 4) := by omega
  calc
    N ≤ 16 * (fourth N) ^ 4 := hfb
    _ ≤ 16 * (8 * (fourth N / 4)) ^ 4 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hle 4)
    _ = 65536 * (fourth N / 4) ^ 4 := by ring

theorem fourth_quarter_top : Tendsto (fun N : ℕ => fourth N / 4) atTop atTop :=
  (div_to_top 4 (by decide)).comp fourth_top

theorem fourth_quarter_exp (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * N ^ d ≤ 𝓺 ^ (fourth N / 4) := by
  filter_upwards [fourth_quarter_top.eventually (exp_eventually (C * 65536 ^ d) (4 * d)),
    fourth_quarter_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with N hn hb4 hp
  refine (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (fourth_quarter_bound hp hb4) d)).trans ?_
  rw [mul_pow, ← mul_assoc, ← pow_mul]
  exact hn

theorem fourth_quarter_dominates {p : ℕ → ℝ} (hp : PolyBound p) :
    ∀ᶠ N : ℕ in atTop, p N ≤ (𝓺 : ℝ) ^ (fourth N / 4) := by
  obtain ⟨M, _, d, hd⟩ := hp
  obtain ⟨C, hC⟩ := exists_nat_gt M
  filter_upwards [fourth_quarter_exp C d, eventually_ge_atTop 1] with N h hn
  exact (le_abs_self _).trans ((hd N hn).trans ((mul_le_mul_of_nonneg_right hC.le
    (by positivity)).trans (by exact_mod_cast h)))

theorem rpow_quarter_decay {N : ℕ} (hN : 1 ≤ N) (hb4 : 1 ≤ fourth N / 4) :
    1 / (𝓺 : ℝ) ^ (fourth N / 4) ≤
      Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (N : ℝ) (1 / 10 : ℝ))) := by
  set b := fourth N
  have hb1 : 1 ≤ b := by omega
  have hN_pow10_nat : N ≤ (2 * b) ^ 10 := by
    have hfb : N ≤ 16 * b ^ 4 := fourth_bound hN
    have hb_pow : b ^ 4 ≤ b ^ 10 := Nat.pow_le_pow_right hb1 (by decide)
    calc
      N ≤ 16 * b ^ 4 := hfb
      _ ≤ 1024 * b ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 1024 * b ^ 10 := Nat.mul_le_mul_left _ hb_pow
      _ = (2 * b) ^ 10 := by ring
  have hN_pow10 : (N : ℝ) ≤ (2 * (b : ℝ)) ^ (10 : ℕ) := by
    exact_mod_cast hN_pow10_nat
  have h_rpow : Real.rpow (N : ℝ) (1 / 10 : ℝ) ≤ 2 * (b : ℝ) := by
    calc
      Real.rpow (N : ℝ) (1 / 10 : ℝ)
          ≤ Real.rpow ((2 * (b : ℝ)) ^ (10 : ℕ)) (1 / 10 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hN_pow10 (by norm_num)
      _ = Real.rpow (Real.rpow (2 * (b : ℝ)) ((10 : ℕ) : ℝ)) (1 / 10 : ℝ) :=
            congrArg (fun z : ℝ => Real.rpow z (1 / 10 : ℝ))
              (Real.rpow_natCast (2 * (b : ℝ)) 10).symm
      _ = Real.rpow (2 * (b : ℝ)) (((10 : ℕ) : ℝ) * (1 / 10 : ℝ)) :=
            (Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * (b : ℝ))
              ((10 : ℕ) : ℝ) (1 / 10 : ℝ)).symm
      _ = 2 * (b : ℝ) :=
            (congrArg (Real.rpow (2 * (b : ℝ)))
              (by norm_num : ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = (1 : ℝ))).trans
              (Real.rpow_one (2 * (b : ℝ)))
  have hb_div_nat : b ≤ 10 * (b / 4) := by omega
  have hb_div_real : (b : ℝ) ≤ 10 * ((b / 4 : ℕ) : ℝ) := by exact_mod_cast hb_div_nat
  have h_exp_le : (1 / 20 : ℝ) * Real.rpow (N : ℝ) (1 / 10 : ℝ) ≤ ((b / 4 : ℕ) : ℝ) := by
    linarith
  have hq1 : (1 : ℝ) ≤ (𝓺 : ℝ) := order_gt_one_real.le
  have hq0 : (0 : ℝ) ≤ (𝓺 : ℝ) := by positivity
  calc
    1 / (𝓺 : ℝ) ^ (b / 4)
        = ((𝓺 : ℝ) ^ (b / 4))⁻¹ := one_div _
    _ = (Real.rpow (𝓺 : ℝ) ((b / 4 : ℕ) : ℝ))⁻¹ :=
        congrArg Inv.inv (Real.rpow_natCast (𝓺 : ℝ) (b / 4)).symm
    _ = Real.rpow (𝓺 : ℝ) (-(((b / 4 : ℕ) : ℝ))) := (Real.rpow_neg hq0 _).symm
    _ ≤ Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (N : ℝ) (1 / 10 : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg h_exp_le)

set_option maxHeartbeats 2000000 in
theorem exp_error_eventually (L_cap V_cap : ℝ) (hL0 : 0 ≤ L_cap) (hV0 : 0 ≤ V_cap) :
    ∀ᶠ N : ℕ in atTop,
      ∀ {p_mult q_modes : ℝ} {f v s r h m T t y n_crit U M_cut : ℕ},
        0 ≤ p_mult → p_mult ≤ L_cap → 0 ≤ q_modes → q_modes ≤ V_cap →
        fourth N ≤ U → fourth N ≤ M_cut →
        f ≤ 8 * N → v ≤ 8 * N → s ≤ 8 * N → r ≤ 8 * N → h ≤ 8 * N → m ≤ 8 * N →
        T ≤ 8 * N → t ≤ 8 * N → y ≤ 8 * N → n_crit ≤ 8 * N →
        residueCost f v s r h m T t (fourth N) y n_crit p_mult q_modes +
          1 / (𝓺 : ℝ) ^ (14 * U) + (N : ℝ) / (𝓺 : ℝ) ^ M_cut ≤
          Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (N : ℝ) (1 / 10 : ℝ))) := by
  filter_upwards [
    fourth_quarter_dominates ((PolyBound.const (4 * L_cap)).mul (height_poly (euler 1)⁻¹)),
    fourth_quarter_dominates ((PolyBound.const (16 * (V_cap * L_cap * (𝓺 : ℝ)) ^ 2)).mul
      (square_poly (euler 1)⁻¹)),
    fourth_quarter_dominates (PolyBound.const 4),
    fourth_quarter_dominates ((PolyBound.const 4).mul PolyBound.arg),
    fourth_quarter_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1]
    with N h1 h2 h3 h4 hb4 hN1
  intro p_mult q_modes f v s r h m T t y n_crit U M_cut
    hp0 hpL hq0 hqV hU hM hf hv hs hr hh hm hT ht hy hn
  set b := fourth N
  set b₄ := fourth N / 4
  set X : ℝ := (𝓺 : ℝ) ^ b₄
  have hX_pos : 0 < X := by positivity
  have hXX_le_b : X * X ≤ (𝓺 : ℝ) ^ b := by
    dsimp only [X]
    rw [← pow_add]
    exact pow_le_pow_right₀ order_gt_one_real.le (by omega)
  have hXXX_le_b : X * X ^ 2 ≤ (𝓺 : ℝ) ^ b := by
    dsimp only [X]
    rw [pow_two, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ order_gt_one_real.le (by omega)
  have hXX_le_U : X * X ≤ (𝓺 : ℝ) ^ (14 * U) := by
    dsimp only [X]
    rw [← pow_add]
    exact pow_le_pow_right₀ order_gt_one_real.le (by omega)
  have hXX_le_M : X * X ≤ (𝓺 : ℝ) ^ M_cut := by
    dsimp only [X]
    rw [← pow_add]
    exact pow_le_pow_right₀ order_gt_one_real.le (by omega)
  have h_hl := height_loss hf hv hs hr hh hm hT ht
  have h_sl := square_loss hy hn
  have h_om0 := omitCost_nonneg f v s r h m T t
  have h_hl0 : 0 ≤ heightLoss (euler 1)⁻¹ N := h_om0.trans h_hl
  have h_sc0 : 0 ≤ screenCost y * ((1 + 2 * (n_crit : ℝ)) + 3) :=
    mul_nonneg (screenCost_nonneg y) (by positivity)
  have h_sl0 : 0 ≤ squareLoss (euler 1)⁻¹ N := h_sc0.trans h_sl
  have h_term1 : p_mult * (omitCost f v s r h m T t / (𝓺 : ℝ) ^ b) ≤ (1 / 4) * (1 / X) := by
    have ha : p_mult * (omitCost f v s r h m T t / (𝓺 : ℝ) ^ b) ≤
        L_cap * (heightLoss (euler 1)⁻¹ N / (X * X)) := by
      refine mul_le_mul hpL ?_ (by positivity) hL0
      exact (div_le_div_of_nonneg_right h_hl (by positivity)).trans
        (div_le_div_of_nonneg_left h_hl0 (by positivity) hXX_le_b)
    refine ha.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < X * X)]
    have h1' : 4 * L_cap * heightLoss (euler 1)⁻¹ N ≤ X := h1
    have hgoal : (1 / 4) * (1 / X) * (X * X) = X / 4 := by
      calc
        (1 / 4) * (1 / X) * (X * X) = ((1 / X) * X) * (X / 4) := by ring
        _ = X / 4 := by rw [one_div_mul_cancel hX_pos.ne', one_mul]
    rw [hgoal]
    linarith
  have h_term2 : q_modes * (p_mult * ((𝓺 : ℝ) * packetRate (screenCost y) b n_crit)) ≤
      (1 / 4) * (1 / X) := by
    unfold packetRate
    have ha : q_modes * (p_mult * ((𝓺 : ℝ) *
        Real.sqrt (screenCost y * ((1 + 2 * (n_crit : ℝ)) + 3) / (𝓺 : ℝ) ^ b))) ≤
        V_cap * L_cap * (𝓺 : ℝ) * Real.sqrt (squareLoss (euler 1)⁻¹ N / (X * X ^ 2)) := by
      have hsqrt : Real.sqrt (screenCost y * ((1 + 2 * (n_crit : ℝ)) + 3) / (𝓺 : ℝ) ^ b) ≤
          Real.sqrt (squareLoss (euler 1)⁻¹ N / (X * X ^ 2)) := by
        apply Real.sqrt_le_sqrt
        exact (div_le_div_of_nonneg_right h_sl (by positivity)).trans
          (div_le_div_of_nonneg_left h_sl0 (by positivity) hXXX_le_b)
      have hm1 : p_mult * ((𝓺 : ℝ) *
          Real.sqrt (screenCost y * ((1 + 2 * (n_crit : ℝ)) + 3) / (𝓺 : ℝ) ^ b)) ≤
          L_cap * ((𝓺 : ℝ) * Real.sqrt (squareLoss (euler 1)⁻¹ N / (X * X ^ 2))) :=
        mul_le_mul hpL (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (by positivity) hL0
      refine (mul_le_mul hqV hm1 (by positivity) hV0).trans_eq (by ring)
    refine ha.trans ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (div_nonneg h_sl0 (by positivity)),
      ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < X * X ^ 2)]
    have h2' : 16 * (V_cap * L_cap * (𝓺 : ℝ)) ^ 2 * squareLoss (euler 1)⁻¹ N ≤ X := h2
    have hgoal : ((1 / 4) * (1 / X)) ^ 2 * (X * X ^ 2) = X / 16 := by
      calc
        ((1 / 4) * (1 / X)) ^ 2 * (X * X ^ 2) = ((1 / X) * X) ^ 2 * (X / 16) := by ring
        _ = X / 16 := by rw [one_div_mul_cancel hX_pos.ne', one_pow, one_mul]
    rw [hgoal]
    linarith
  have h_term3 : 1 / (𝓺 : ℝ) ^ (14 * U) ≤ (1 / 4) * (1 / X) := by
    refine (one_div_le_one_div_of_le (by positivity) hXX_le_U).trans ?_
    rw [div_le_iff₀ (by positivity : 0 < X * X)]
    have h3' : (4 : ℝ) ≤ X := h3
    have hgoal : (1 / 4) * (1 / X) * (X * X) = X / 4 := by
      calc
        (1 / 4) * (1 / X) * (X * X) = ((1 / X) * X) * (X / 4) := by ring
        _ = X / 4 := by rw [one_div_mul_cancel hX_pos.ne', one_mul]
    rw [hgoal]
    linarith
  have h_term4 : (N : ℝ) / (𝓺 : ℝ) ^ M_cut ≤ (1 / 4) * (1 / X) := by
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hXX_le_M).trans ?_
    rw [div_le_iff₀ (by positivity : 0 < X * X)]
    have h4' : 4 * (N : ℝ) ≤ X := h4
    have hgoal : (1 / 4) * (1 / X) * (X * X) = X / 4 := by
      calc
        (1 / 4) * (1 / X) * (X * X) = ((1 / X) * X) * (X / 4) := by ring
        _ = X / 4 := by rw [one_div_mul_cancel hX_pos.ne', one_mul]
    rw [hgoal]
    linarith
  unfold residueCost
  have hsum : (p_mult * (omitCost f v s r h m T t / (𝓺 : ℝ) ^ b) +
      q_modes * (p_mult * ((𝓺 : ℝ) * packetRate (screenCost y) b n_crit))) +
      1 / (𝓺 : ℝ) ^ (14 * U) + (N : ℝ) / (𝓺 : ℝ) ^ M_cut ≤ 1 / X := by
    linarith [h_term1, h_term2, h_term3, h_term4]
  exact hsum.trans (rpow_quarter_decay hN1 hb4)

end ExponentialDecay

set_option maxHeartbeats 2000000 in
theorem dsw_main_odd_carrier (hp : 5 ≤ 𝓹) :
    ∀ δ : ℝ, 0 < δ → ∀ L : ℕ, 1 ≤ L → ∃ B : ℝ, 0 < B ∧ ∃ k : ℝ, 0 < k ∧
    ∀ κ : ℝ, 0 < κ → κ < k → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ dswV n →
    ∀ u v : ℕ, u ≤ v → 2 * v ≤ n → n ≤ (v - u) ^ 2 →
    let m := n - u - v
    (((𝓹 : ℝ) - 1) * (v - u : ℕ) + δ * n ≤ (m : ℝ) ∨
      4 * (v : ℝ) + δ * n ≤ (n : ℝ) + u) →
    ∀ R : Finset (Poly × Poly),
    (∀ r ∈ R, r.1 ∈ dswM v ∧ r.2 ∈ dswM u ∧ dswRough y (r.1 * r.2) ∧ IsCoprime (r.1 * r.2) h) →
    ∀ A₀ C₀ : Poly × Poly → Poly,
    (∀ r ∈ R, A₀ r ∈ dswM (n - v) ∧ C₀ r ∈ dswM (n - u) ∧
      r.2 * C₀ r = Polynomial.C a * r.1 * A₀ r + h) →
    ∀ b : Poly → Poly → ℂ, (∀ A J, ‖b A J‖ ≤ 1) →
    ∀ χ : Poly × Poly → Poly → ℂ,
    (∀ r ∈ R, (∀ x ∈ dswV m, ‖χ r x‖ = 1) ∧
      ∀ x ∈ dswV m, ∀ z ∈ dswV m, χ r (x + z) = χ r x * χ r z) →
    (∑ r ∈ R, ‖∑ x ∈ dswV m,
      let A := A₀ r + r.2 * x
      let C := C₀ r + Polynomial.C a * r.1 * x
      if dswRough y (A * C) then b A r.2 * dswMu C * χ r x else 0‖) / (𝓺 : ℝ) ^ n ≤
      B * κ ^ L * R.card * dswDensity y h / (𝓺 : ℝ) ^ (u + v) +
      Real.rpow (𝓺 : ℝ) (-(c * Real.rpow (n : ℝ) (1 / 10 : ℝ))) := by
  intro δ hδ L _
  let A_coarse : ℕ := max 1 ⌈(20000 * (𝓹 : ℝ)) / δ⌉₊
  have hA : 0 < A_coarse := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hA_δ : 20000 * (𝓹 : ℝ) ≤ δ * (A_coarse : ℝ) := by
    have hceil : (20000 * (𝓹 : ℝ)) / δ ≤ (A_coarse : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rwa [div_le_iff₀ hδ, mul_comm (A_coarse : ℝ) δ] at hceil
  let K_cost : ℕ := 16 * A_coarse
  have hK : 0 < K_cost := by unfold K_cost; positivity
  let C_price : ℕ := Cost.marginalPrice K_cost
  obtain ⟨Q_rate, hQ_rate⟩ := Filter.eventually_atTop.mp (rate_enough C_price L hA)
  let Q_min : ℕ := max 3 (max (K_cost * (Cost.baseLength K_cost + 1)) Q_rate)
  refine ⟨(2 : ℝ) ^ L, by positivity, 1 / ((Q_min + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro κ hκ0 hκk
  set Q : ℕ := ⌊1 / κ⌋₊
  have hQ_ge : Q_min ≤ Q := by
    have hlt : ((Q_min + 1 : ℕ) : ℝ) < 1 / κ := by
      rw [lt_div_iff₀ hκ0]
      have hk' := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((Q_min + 1 : ℕ) : ℝ))).mp hκk
      linarith
    exact (Nat.le_succ Q_min).trans (Nat.le_floor hlt.le)
  have hQ3 : 3 ≤ Q := (le_max_left 3 _).trans hQ_ge
  have hQ_rate_le : Q_rate ≤ Q :=
    ((le_max_right _ Q_rate).trans (le_max_right 3 _)).trans hQ_ge
  have hQ_kbase : Cost.baseLength K_cost + 1 ≤ Q / K_cost := by
    rw [Nat.le_div_iff_mul_le hK, mul_comm]
    exact ((le_max_left _ Q_rate).trans (le_max_right 3 _)).trans hQ_ge
  have hk0 : 1 ≤ Q / (16 * A_coarse) := by
    change 1 ≤ Q / K_cost
    omega
  have hk1 : Cost.baseLength (16 * A_coarse) ≤ Q / (16 * A_coarse) := by
    change Cost.baseLength K_cost ≤ Q / K_cost
    omega
  have hQ_inv_le : 1 / (Q : ℝ) ^ L ≤ (2 : ℝ) ^ L * κ ^ L := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
    have h2 : 1 / κ ≤ 2 * (Q : ℝ) := by linarith
    have h3 : 1 / (Q : ℝ) ≤ 2 * κ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Q)]
      have h2' := (div_le_iff₀ hκ0).mp h2
      linarith
    calc
      1 / (Q : ℝ) ^ L = (1 / (Q : ℝ)) ^ L := (one_div_pow (Q : ℝ) L).symm
      _ ≤ (2 * κ) ^ L := pow_le_pow_left₀ (by positivity) h3 L
      _ = (2 : ℝ) ^ L * κ ^ L := mul_pow 2 κ L
  have h_rate_Q : factorCap C_price Q * (rate 2 (Q / (16 * A_coarse)) + rate 2 (Q / (16 * A_coarse))) ≤
      (2 : ℝ) ^ L * κ ^ L :=
    (hQ_rate Q hQ_rate_le).trans hQ_inv_le
  obtain ⟨j, hj⟩ := exists_flat (4 * A_coarse + 3) (rankFactor A_coarse) (Q / K_cost)
    (by unfold rankFactor; positivity) (positive_rate (Q / K_cost))
  let M_inv : ℕ := max ⌈1 / δ⌉₊ ⌈1 / κ⌉₊ + 1
  have h_ev : ∀ᶠ n : ℕ in atTop,
      FlexScale n A_coarse Q (fourth n) (Q / (16 * A_coarse))
        (⌊κ * (n : ℝ)⌋₊ / 5000) ⌊κ * (n : ℝ)⌋₊ (n / A_coarse) (16 * A_coarse) j ∧
      160000 * Q ≤ ⌊κ * (n : ℝ)⌋₊ / 5000 ∧
      (∀ {p_mult q_modes : ℝ} {f v s r h m T t y n_crit U M_cut : ℕ},
        0 ≤ p_mult → p_mult ≤ factorCap C_price Q → 0 ≤ q_modes →
        q_modes ≤ (𝓺 : ℝ) ^ Pick.width j →
        fourth n ≤ U → fourth n ≤ M_cut →
        f ≤ 8 * n → v ≤ 8 * n → s ≤ 8 * n → r ≤ 8 * n → h ≤ 8 * n → m ≤ 8 * n →
        T ≤ 8 * n → t ≤ 8 * n → y ≤ 8 * n → n_crit ≤ 8 * n →
        residueCost f v s r h m T t (fourth n) y n_crit p_mult q_modes +
          1 / (𝓺 : ℝ) ^ (14 * U) + (n : ℝ) / (𝓺 : ℝ) ^ M_cut ≤
          Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) ∧
      M_inv * (fourth n) ^ 2 ≤ n := by
    have ht : Tendsto (fun n : ℕ => ⌊κ * (n : ℝ)⌋₊ / 5000) atTop atTop :=
      (div_to_top 5000 (by decide)).comp (tendsto_floor_mul_atTop hκ0)
    filter_upwards [
      flex_scales hA hκ0 hQ3 hk0 hk1 j,
      ht.eventually (eventually_ge_atTop (160000 * Q)),
      exp_error_eventually (factorCap C_price Q) ((𝓺 : ℝ) ^ Pick.width j)
        (factor_nonneg _ _) (by positivity),
      fourth_small M_inv] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
  refine ⟨1 / 20, by norm_num, N, ?_⟩
  intro n hn
  obtain ⟨p_scale, hQ_wide, h_err, h_min_inv⟩ := hN n hn
  intro y a ha h hh0 hh_top u v huv h2v hsep m hbranch R hR A₀ C₀ hAC b hb χ hχ
  rw [dswV_eq_vectors] at hh_top
  have hh_deg : h.natDegree ≤ n := h_natDegree_le hh_top
  have h_coarse_δ : 10000 * ((𝓹 : ℝ) * ((n / A_coarse : ℕ) : ℝ)) ≤ δ * (n : ℝ) := by
    have hdiv : (A_coarse : ℝ) * ((n / A_coarse : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.mul_div_le n A_coarse
    have hmul := mul_le_mul_of_nonneg_right hA_δ (Nat.cast_nonneg (n / A_coarse))
    nlinarith
  have h_coarse_30 : 30 * ((𝓹 : ℝ) * ((n / A_coarse : ℕ) : ℝ)) ≤ δ * (n : ℝ) := by
    have hp0 : (0 : ℝ) ≤ (𝓹 : ℝ) * ((n / A_coarse : ℕ) : ℝ) := by positivity
    linarith
  have hm_eq_real : (m : ℝ) + (u : ℝ) + (v : ℝ) = (n : ℝ) := by
    exact_mod_cast (show m + u + v = n by omega)
  have hvu_real : ((v - u : ℕ) : ℝ) = (v : ℝ) - (u : ℝ) := Nat.cast_sub huv
  have hδn_le_m : δ * (n : ℝ) ≤ (m : ℝ) := by
    rcases hbranch with hb1 | hb2
    · have hp_ge : (1 : ℝ) ≤ (𝓹 : ℝ) := by exact_mod_cast char_pos
      have hnonneg : (0 : ℝ) ≤ ((𝓹 : ℝ) - 1) * (v - u : ℕ) :=
        mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    · linarith [hm_eq_real, (show (u : ℝ) ≤ (v : ℝ) by exact_mod_cast huv)]
  have h_fourth_cut : fourth n ≤ min m (y + 1) := by
    have hb1 : 1 ≤ fourth n := p_scale.start
    have hfn_le : M_inv * fourth n ≤ n := by
      have hsq : fourth n ≤ (fourth n) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
      exact (Nat.mul_le_mul_left M_inv hsq).trans h_min_inv
    have hfn_real : (M_inv : ℝ) * (fourth n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfn_le
    have hM_δ : (1 : ℝ) ≤ δ * (M_inv : ℝ) := by
      have hc : 1 / δ ≤ (M_inv : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (Nat.le_succ _)))
      rw [div_le_iff₀ hδ, mul_comm] at hc
      exact hc
    have hM_κ : (1 : ℝ) ≤ κ * (M_inv : ℝ) := by
      have hc : 1 / κ ≤ (M_inv : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (Nat.le_succ _)))
      rw [div_le_iff₀ hκ0, mul_comm] at hc
      exact hc
    have hfm : fourth n ≤ m := by
      have hr : (fourth n : ℝ) ≤ (m : ℝ) := by
        calc
          (fourth n : ℝ) ≤ (δ * (M_inv : ℝ)) * (fourth n : ℝ) :=
            le_mul_of_one_le_left (Nat.cast_nonneg _) hM_δ
          _ = δ * ((M_inv : ℝ) * (fourth n : ℝ)) := by ring
          _ ≤ δ * (n : ℝ) := mul_le_mul_of_nonneg_left hfn_real hδ.le
          _ ≤ (m : ℝ) := hδn_le_m
      exact_mod_cast hr
    have hfy : fourth n ≤ y + 1 := by
      have hy1 : κ * (n : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by
        have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := Nat.lt_floor_add_one (κ * (n : ℝ))
        push_cast
        linarith
      have hr : (fourth n : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by
        calc
          (fourth n : ℝ) ≤ (κ * (M_inv : ℝ)) * (fourth n : ℝ) :=
            le_mul_of_one_le_left (Nat.cast_nonneg _) hM_κ
          _ = κ * ((M_inv : ℝ) * (fourth n : ℝ)) := by ring
          _ ≤ κ * (n : ℝ) := mul_le_mul_of_nonneg_left hfn_real hκ0.le
          _ ≤ ((y + 1 : ℕ) : ℝ) := hy1
      exact_mod_cast hr
    exact le_min hfm hfy
  have hsqrt_sep : u + Nat.sqrt n ≤ v := by
    have hsq : Nat.sqrt n ≤ v - u := by
      by_contra hlt
      have hs := Nat.sqrt_le n
      nlinarith
    omega
  have g_area : RowArea n u v m (u + m) (n - u) h.natDegree :=
    ⟨hh_deg, by omega, by omega, le_rfl, Nat.le_succ _, by omega, by omega, hsqrt_sep⟩
  have hex_params : ∃ (z : ℕ) (D₀ : Fin z → ℕ),
      ∃ params : RowParameters D₀ u v m (n - u) y h.natDegree,
        params.scale ≤ (2 : ℝ) ^ L * κ ^ L ∧
        params.leakage + 1 / (𝓺 : ℝ) ^ (14 * params.U) +
          (n : ℝ) / (𝓺 : ℝ) ^ (min m (y + 1)) ≤
          Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) := by
    rcases le_or_gt ((𝓹 - 1) * (v - u) + 30 * (𝓹 * (n / A_coarse))) m with hr | hr
    · have g_reg : Region n A_coarse u v m (u + m) (n - u) h.natDegree :=
        ⟨g_area.target, g_area.exterior, g_area.free, g_area.left, g_area.left',
          g_area.right, g_area.right', g_area.separated, hr⟩
      obtain ⟨s, c_len, d, n_crit, w⟩ := choose_lengths g_reg p_scale.coarse p_scale.positive
      obtain ⟨z, D₀, hd, q⟩ := p_scale.choose_slots g_area w
      have hRare := q.rare_total
        (by have := p_scale.sparse; have := p_scale.cutoff; have := w.offset; omega)
        (fixedMod_monic j) rfl (fun _ he hk hr' => p_scale.supplies g_area w he hk hr')
      let params := FlexScale.params hd q hj p_scale g_area w hRare
      have hM : params.multiplier ≤ factorCap C_price Q := p_scale.cap w
      refine ⟨z, D₀, params, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right hM
          (add_nonneg (positive_rate _).le (positive_rate _).le)).trans h_rate_Q
      · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := p_scale.maximums g_area w
        have hy_max := p_scale.ymax
        exact h_err params.multiplier_nonneg hM (Nat.cast_nonneg _)
          (p_scale.power_bound w) p_scale.height h_fourth_cut
          (by omega) (by omega) h₃ h₄ h₀ (by omega) h₁ h₂ (by omega) w.max
    · have hm_wide : 3 * (v - u) + u + 10000 * (𝓹 * (n / A_coarse)) ≤ m := by
        rcases hbranch with hb1 | hb2
        · exfalso
          have hr_real : (m : ℝ) < (((𝓹 - 1) * (v - u) + 30 * (𝓹 * (n / A_coarse)) : ℕ) : ℝ) := by
            exact_mod_cast hr
          have hp1 : ((𝓹 - 1 : ℕ) : ℝ) = (𝓹 : ℝ) - 1 := by
            exact_mod_cast (Nat.cast_sub char_pos)
          push_cast at hr_real
          rw [hp1] at hr_real
          linarith [hb1, hr_real, h_coarse_30]
        · have hreal : ((3 * (v - u) + u + 10000 * (𝓹 * (n / A_coarse)) : ℕ) : ℝ) ≤ (m : ℝ) := by
            push_cast
            rw [hvu_real]
            linarith [hm_eq_real, h_coarse_δ, hb2]
          exact_mod_cast hreal
      obtain ⟨r_slot, hc⟩ := Wide.slots_exist p_scale.positive
        ((Nat.le_add_left _ _).trans hm_wide) hr
      obtain ⟨s, c_len, d, n_crit, w⟩ :=
        Wide.wide_lengths g_area p_scale.positive hc
      obtain ⟨z, D₀, hd, q⟩ := p_scale.choose_slots g_area w
      have hRare := flex_wide_available hp g_area p_scale hQ_wide hm_wide hc w q
      let params := FlexScale.params hd q hj p_scale g_area w hRare
      have hM : params.multiplier ≤ factorCap C_price Q := p_scale.cap w
      refine ⟨z, D₀, params, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right hM
          (add_nonneg (positive_rate _).le (positive_rate _).le)).trans h_rate_Q
      · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := p_scale.maximums g_area w
        have hy_max := p_scale.ymax
        exact h_err params.multiplier_nonneg hM (Nat.cast_nonneg _)
          (p_scale.power_bound w) p_scale.height h_fourth_cut
          (by omega) (by omega) h₃ h₄ h₀ (by omega) h₁ h₂ (by omega) w.max
  obtain ⟨z, D₀, params, h_scale_le, h_err_le⟩ := hex_params
  have h_valid : ∀ r ∈ R,
      GenValid r.1 r.2 h (C (-a) * A₀ r) (C₀ r) u v m (n - u) y := by
    intro r hr_mem
    obtain ⟨hr1, hr2, hrough_r, hcop_r⟩ := hR r hr_mem
    obtain ⟨hA0, hC0, heq_r⟩ := hAC r hr_mem
    rw [dswM_eq_monics, mem_monics] at hr1 hr2 hA0 hC0
    rw [dswRough_iff, squarefree_mul_iff] at hrough_r
    obtain ⟨⟨hrel_EJ, hsqE, hsqJ⟩, hrough_EJ⟩ := hrough_r
    have hrE : OddGoldbach.rough y r.1 :=
      fun P hP hd => hrough_EJ P hP (dvd_mul_of_dvd_left hd r.2)
    have hrJ : OddGoldbach.rough y r.2 :=
      fun P hP hd => hrough_EJ P hP (dvd_mul_of_dvd_right hd r.1)
    obtain ⟨hcopE, hcopJ⟩ := IsCoprime.mul_left_iff.mp hcop_r
    have hum : n - v = u + m := by omega
    rw [hum] at hA0
    refine ⟨hr1, hr2, scaled_monic_mem_vectors_succ (-a) hA0, hC0, ?_,
      hsqE, hsqJ, hrE, hrJ, hcopE, hcopJ, hrel_EJ.isCoprime⟩
    rw [C_neg]
    linear_combination heq_r
  have h_row_bound : ∀ r : Poly × Poly, ∃ ξ_r : Frequency,
      r ∈ R →
      ‖∑ x ∈ vectors m,
        let A := A₀ r + r.2 * x
        let C_val := C₀ r + C a * r.1 * x
        if dswRough y (A * C_val) then b A r.2 * dswMu C_val * χ r x else 0‖ ≤
      realRow r.1 r.2 h (C (-a) * A₀ r) (C₀ r) m y (weightOf a b r.2) ξ_r +
        (n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1)) := by
    intro r
    by_cases hr_mem : r ∈ R
    · have hv_r := h_valid r hr_mem
      have heq_r := (hAC r hr_mem).2.2
      obtain ⟨hχ1, hχ2⟩ := hχ r hr_mem
      rw [dswV_eq_vectors] at hχ1 hχ2
      obtain ⟨ξ_r, hξ_r⟩ := row_sum_le_realRow ha hh0 hh_deg hv_r.left hv_r.right
        hv_r.re hv_r.rj hv_r.invJ hv_r.second g_area.right heq_r b hb (χ r) hχ1 hχ2
      exact ⟨ξ_r, fun _ => hξ_r⟩
    · exact ⟨0, fun hm_abs => (hr_mem hm_abs).elim⟩
  choose ξ hξ using h_row_bound
  rw [dswV_eq_vectors, dswDensity_eq_avoid]
  have hsum_rows : (∑ r ∈ R, ‖∑ x ∈ vectors m,
      let A := A₀ r + r.2 * x
      let C_val := C₀ r + C a * r.1 * x
      if dswRough y (A * C_val) then b A r.2 * dswMu C_val * χ r x else 0‖) ≤
      (∑ r ∈ R, onPair h (fun r => C (-a) * A₀ r) C₀ m y (weightOf a b) ξ r) +
        (R.card : ℝ) * ((n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1))) := by
    refine (sum_le_sum fun r hr_mem => hξ r hr_mem).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    rfl
  have h_est := gen_estimate params g_area.right h_scale_le (le_refl _)
    hh0 rfl h_valid (fun J X => weightOf_norm_le a b hb J X) ξ
  have hR_card : (R.card : ℝ) ≤ (𝓺 : ℝ) ^ (v + u) := by
    have hsub := genValid_grid h_valid
    have hnat : R.card ≤ 𝓺 ^ (v + u) := by
      refine (card_le_card hsub).trans_eq ?_
      rw [card_product, card_monics, card_monics, ← pow_add]
    exact_mod_cast hnat
  have h_nc_err : (R.card : ℝ) * ((n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1))) ≤
      (𝓺 : ℝ) ^ n * ((n : ℝ) / (𝓺 : ℝ) ^ (min m (y + 1))) := by
    have h_mvu : v + u + (m - min m (y + 1)) + min m (y + 1) = n := by
      have hmin : min m (y + 1) ≤ m := min_le_left _ _
      omega
    have h1 : (R.card : ℝ) * ((n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1))) ≤
        (𝓺 : ℝ) ^ (v + u) * ((n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1))) :=
      mul_le_mul_of_nonneg_right hR_card (by positivity)
    refine h1.trans_eq ?_
    have hpow : (𝓺 : ℝ) ^ (v + u) * (𝓺 : ℝ) ^ (m - min m (y + 1)) *
        (𝓺 : ℝ) ^ (min m (y + 1)) = (𝓺 : ℝ) ^ n := by
      rw [← pow_add, ← pow_add, h_mvu]
    have hq_ne : ((𝓺 : ℝ) ^ (min m (y + 1))) ≠ 0 := by positivity
    apply mul_right_cancel₀ hq_ne
    calc
      (𝓺 : ℝ) ^ (v + u) * ((n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1))) * (𝓺 : ℝ) ^ (min m (y + 1))
          = (n : ℝ) * ((𝓺 : ℝ) ^ (v + u) * (𝓺 : ℝ) ^ (m - min m (y + 1)) * (𝓺 : ℝ) ^ (min m (y + 1))) := by ring
      _ = (n : ℝ) * (𝓺 : ℝ) ^ n := by rw [hpow]
      _ = (𝓺 : ℝ) ^ n * ((n : ℝ) / (𝓺 : ℝ) ^ (min m (y + 1)) * (𝓺 : ℝ) ^ (min m (y + 1))) := by
          rw [div_mul_cancel₀ _ hq_ne]
          ring
      _ = (𝓺 : ℝ) ^ n * ((n : ℝ) / (𝓺 : ℝ) ^ (min m (y + 1))) * (𝓺 : ℝ) ^ (min m (y + 1)) := by ring
  have h_mvu_n : m + v + u = n := by omega
  rw [h_mvu_n] at h_est
  have h_total_num : (∑ r ∈ R, ‖∑ x ∈ vectors m,
      let A := A₀ r + r.2 * x
      let C_val := C₀ r + C a * r.1 * x
      if dswRough y (A * C_val) then b A r.2 * dswMu C_val * χ r x else 0‖) ≤
      (R.card : ℝ) * ((𝓺 : ℝ) ^ m * avoid y h * ((2 : ℝ) ^ L * κ ^ L)) +
      (𝓺 : ℝ) ^ n * (params.leakage + 1 / (𝓺 : ℝ) ^ (14 * params.U) +
        (n : ℝ) / (𝓺 : ℝ) ^ (min m (y + 1))) := by
    linarith [hsum_rows, h_est, h_nc_err]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (𝓺 : ℝ) ^ n)]
  refine h_total_num.trans ?_
  have h_main_eq : (2 : ℝ) ^ L * κ ^ L * (R.card : ℝ) * avoid y h /
      (𝓺 : ℝ) ^ (u + v) * (𝓺 : ℝ) ^ n =
      (R.card : ℝ) * ((𝓺 : ℝ) ^ m * avoid y h * ((2 : ℝ) ^ L * κ ^ L)) := by
    have hqn : (𝓺 : ℝ) ^ n = (𝓺 : ℝ) ^ (u + v) * (𝓺 : ℝ) ^ m := by
      rw [← pow_add, show u + v + m = n by omega]
    have hquv : ((𝓺 : ℝ) ^ (u + v)) ≠ 0 := by positivity
    rw [hqn, ← mul_assoc _ ((𝓺 : ℝ) ^ (u + v)), div_mul_cancel₀ _ hquv]
    ring
  have h_err_mul : (𝓺 : ℝ) ^ n * (params.leakage + 1 / (𝓺 : ℝ) ^ (14 * params.U) +
      (n : ℝ) / (𝓺 : ℝ) ^ (min m (y + 1))) ≤
      Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) * (𝓺 : ℝ) ^ n := by
    rw [mul_comm ((𝓺 : ℝ) ^ n)]
    exact mul_le_mul_of_nonneg_right h_err_le (by positivity)
  rw [add_mul, h_main_eq]
  linarith [h_err_mul]

end
end DswCartierPellet

end
