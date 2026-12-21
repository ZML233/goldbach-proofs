import Conjectures.Cuts.Refute400895c1c96b4519222533ca.FinishInput
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConditionalMain

/- OpenAI, The additive indecomposability of the primes, §§7–9.
   The estimates of OAI.Ostmann are applied to one selected scale at a time. -/

namespace E432
open Filter OAI.Ostmann
open scoped SchwartzMap FourierTransform

noncomputable section

namespace Finisher

def baseRate : ℝ := 6 * Real.log 2 + 13

def rate : ℝ := baseRate + 1

def win (Bs : ℝ) (k : ℕ) : ℝ := Bs + 1 + 8 * Real.log ((k : ℝ) ^ 4)

def half (k : ℕ) (L : ℝ) : ℕ := spectatorBulkCount k L / 2

theorem count_eq (k : ℕ) (L : ℝ) :
    spectatorBulkCount k L = half k L + half k L := by
  have h := Nat.even_iff.mp (spectatorBulkCount_even k L)
  unfold half
  omega

structure Frame where
  P0 : PublishedProgressionInput
  C : ℝ
  ψ : 𝓢(ℝ, ℂ)
  a : ℝ
  Bs : ℝ
  BD : ℝ
  Bz : ℝ

structure Frame.Sound (t : Frame) : Prop where
  mertens : MertensEstimate t.C
  bs : 1 ≤ t.Bs
  bd : t.Bs + 1 ≤ t.BD
  bz : 9 ≤ t.Bz
  init : 2 * ((4 - 2 * Real.log (1 / 320000)) + 2 + 2 * Real.log 4 +
    (4 * (Real.log 2 + 2) + 2 * Real.log 2 + 4) + 3) ≤ t.Bs - 1
  gap : (t.Bs + 1) + 2 * rate +
    (Real.log 2 - Real.log (1 / 16000 : ℝ) + 5 / 4 + 1 + Real.log 12 + 1 + 1) + 6 ≤
    t.BD - 1

def chooseFrame (P0 : PublishedProgressionInput) (C : ℝ) (ψ : 𝓢(ℝ, ℂ)) (a : ℝ) : Frame :=
  let s := 2 * ((4 - 2 * Real.log (1 / 320000)) + 2 + 2 * Real.log 4 +
    (4 * (Real.log 2 + 2) + 2 * Real.log 2 + 4) + 3)
  let g := 2 * rate +
    (Real.log 2 - Real.log (1 / 16000 : ℝ) + 5 / 4 + 1 + Real.log 12 + 1 + 1) + 7
  let Bs := 1 + max 0 s
  ⟨P0, C, ψ, a, Bs, Bs + 1 + max 0 g, 9⟩

theorem chooseFrame_sound (P0 : PublishedProgressionInput) (C : ℝ)
    (hM : MertensEstimate C) (ψ : 𝓢(ℝ, ℂ)) (a : ℝ) :
    (chooseFrame P0 C ψ a).Sound := by
  let s := 2 * ((4 - 2 * Real.log (1 / 320000)) + 2 + 2 * Real.log 4 +
    (4 * (Real.log 2 + 2) + 2 * Real.log 2 + 4) + 3)
  let g := 2 * rate +
    (Real.log 2 - Real.log (1 / 16000 : ℝ) + 5 / 4 + 1 + Real.log 12 + 1 + 1) + 7
  refine ⟨hM, ?_, ?_, le_rfl, ?_, ?_⟩
  · exact le_add_of_nonneg_right (le_max_left 0 s)
  · exact le_add_of_nonneg_right (le_max_left 0 g)
  · change s ≤ 1 + max 0 s - 1
    linarith only [le_max_right 0 s]
  · dsimp only [chooseFrame]
    have hg := le_max_right 0 g
    unfold g at hg
    linarith only [hg]

variable {t : Frame} {k : ℕ} {L : ℝ}

theorem Frame.Sound.bs0 (ht : t.Sound) : 0 ≤ t.Bs := zero_le_one.trans ht.bs
theorem Frame.Sound.bd1 (ht : t.Sound) : 1 ≤ t.BD :=
  (le_add_of_nonneg_left ht.bs0).trans ht.bd
theorem Frame.Sound.bd0 (ht : t.Sound) : 0 ≤ t.BD := zero_le_one.trans ht.bd1
theorem Frame.Sound.bz0 (ht : t.Sound) : 0 ≤ t.Bz := le_trans (by norm_num) ht.bz

structure Depth (t : Frame) (k : ℕ) : Prop where
  two : 2 ≤ k
  cube : 120 ≤ (k : ℝ) ^ 3
  large : 14 * (64 * tailCellLinearRate t.a t.C + 3) ≤ (k : ℝ) ^ 3
  error : 20480 * tailCellLinearRate t.a t.C + 720 ≤ (k : ℝ) ^ 4
  cell : 1024 * tailCellLinearRate t.a t.C + 52 ≤ (k : ℝ) ^ 4

theorem Depth.pos (hk : Depth t k) : 0 < k := Nat.zero_lt_of_lt (Nat.lt_of_succ_le hk.two)

theorem Depth.four (hk : Depth t k) : 4 ≤ (k : ℝ) ^ 4 := by
  linarith only [hk.cell, tailCellLinearRate_nonneg t.a t.C]

theorem Depth.win (hk : Depth t k) (ht : t.Sound) : 0 ≤ Finisher.win t.Bs k := by
  have hlog := Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 4) hk.four)
  unfold Finisher.win
  linarith only [ht.bs, hlog]

theorem Depth.scale (hk : Depth t k) (hL : 1 ≤ L) : 4 ≤ (k : ℝ) ^ 4 * L :=
  hk.four.trans (le_mul_of_one_le_right (by positivity) hL)

theorem Depth.error_budget (hk : Depth t k) (hL : 1 ≤ L) {Y : ℝ} (hY : 0 < Y)
    (hu : Y ≤ Real.exp L) :
    256 * tailDefectBudget t.a t.C Y + 9 ≤ (spectatorBulkCount k L : ℝ) / 40 := by
  have hlinear := tailDefectBudget_linear t.a t.C L Y hL hY hu
  have hr := mul_le_mul_of_nonneg_right hk.error (zero_le_one.trans hL)
  linarith only [hL, hlinear, hr, spectatorBulkCount_half k L (hk.scale hL)]

structure Site where
  A : Set ℕ
  B : Set ℕ
  N : ℕ
  lo : ℝ
  fav : ℕ → Bool
  Y : ℝ
  hi : ℕ
  G : ℤ
  Qd : Finset ℕ
  cb : ℤ
  cd : ℤ
  top : ℕ
  cs : List ℕ

def Site.target (d : Site) (t : Frame) (k : ℕ) (L : ℝ) : ℝ :=
  movingProtectedTarget k d.Y d.G d.cd (movingInitialGapTotal k t.Bs t.BD t.Bz L)

def Site.cells (d : Site) : List ℕ := initialSmallCellList d.top d.cs

def Site.width (d : Site) : ℝ := 2 * (d.cells.length + 3)

structure Site.Bounds (d : Site) (k : ℕ) (L : ℝ) : Prop where
  lo : Real.exp ((1 / 20 : ℝ) * L) ≤ d.lo
  Ylo : 2 * d.lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ d.Y
  Yhi : d.Y ≤ 2 * d.lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1
  Ylow : Real.exp ((4 / 100 : ℝ) * L) ≤ d.Y
  Yup : d.Y ≤ Real.exp L
  Glo : d.lo - 2 ≤ d.G
  Ghi : (d.G : ℝ) ≤ d.lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L)
  cb : d.cb ∈ Finset.Icc (0 : ℤ)
    ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 1000 : ℝ) * L)⌉₊
  cd : d.cd ∈ Finset.Icc (0 : ℤ)
    ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 10000 : ℝ) * L)⌉₊

structure Site.Cells (d : Site) (t : Frame) (k : ℕ) (L : ℝ) (D : Finset ℕ) : Prop where
  top : SelectedSmallTailCell d.A d.B d.N t.a t.C L d.Y d.hi D
    ((d.target t k L - 2 * d.cb) / 6) d.top
  cs : List.Forall₂ (fun j w => SelectedSmallTailCell d.A d.B d.N t.a t.C L d.Y d.hi D (w / 4) j)
    d.cs (movingCompensationTargets (d.target t k L) (movingCompensationGaps k t.BD t.Bz L))
  len : d.cs.length = k

variable {d : Site}

theorem Site.Bounds.pos (h : d.Bounds k L) : 0 < d.Y :=
  (Real.exp_pos _).trans_le h.Ylow

structure Site.Early (d : Site) (t : Frame) (k : ℕ) (L : ℝ) : Prop where
  scale : 1 ≤ L
  count : (8 + 4 * d.cs.length : ℕ) ≤ L
  mass : 256 ≤ (spectatorBulkCount k L : ℝ)
  budget : 40 * (2 * (d.cells.length + 3) + 14 + 4 * d.cs.length) +
    20 * Real.log 2 < (spectatorBulkCount k L : ℝ)
  target : 16 * Real.exp ((1 / 100 : ℝ) * L) ≤ d.target t k L
  cb : 0 ≤ (d.cb : ℝ)
  lower : ∀ j ∈ d.cells, Real.exp ((1 / 100 : ℝ) * L) ≤ (j : ℝ)

theorem eventual_early (ht : t.Sound) (hk : Depth t k) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : Site) (D : Finset ℕ), d.Bounds k L →
      d.Cells t k L D → d.Early t k L := by
  have hm := spectatorBulkCount_tendsto k hk.pos
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((8 + 4 * k : ℕ) : ℝ),
    hm.eventually (eventually_ge_atTop (256 : ℝ)),
    hm.eventually (eventually_gt_atTop
      (40 * (2 * ((3 + 2 * k : ℕ) + 3) + 14 + 4 * k) + 20 * Real.log 2)),
    eventual_initial_protected_target k hk.two t.Bs t.BD t.Bz ht.bs0 ht.bd0 ht.bz0,
    eventual_initial_selected_centers_lower k hk.two t.Bs t.BD t.Bz ht.bs0 ht.bd0 ht.bz0]
    with L hL hc hm' hb hj hlow
  intro d D h hcells
  obtain ⟨hJ, _, hcb, _⟩ := hj d.cb d.cd h.cb h.cd d.lo d.G d.Y h.Ylo h.Yhi h.Glo h.Ghi
  refine ⟨hL, ?_, hm', ?_, hJ, ?_, ?_⟩
  · rw [hcells.len]
    exact hc
  · rw [Site.cells, initialSmallCellList_length, hcells.len]
    exact hb
  · linarith only [hcb]
  · exact hlow d.cb d.cd h.cb h.cd h.Ylo h.Yhi h.Glo h.Ghi hcells.top hcells.cs

/-- A nonzero frozen average has a tuple with live cutoffs for both spectators. -/
theorem live_slot {P : Finset ℕ} [∀ p : P, NeZero (p : ℕ)]
    {b r : ℕ} {μg : P → ℝ} {μb : Fin b → P → ℝ} {μc : Fin r → P → ℝ}
    {F : Fin (b + (b + r) + 1 + (b + (b + r) + 1)) → (p : P) → ZMod (p : ℕ) → ℂ}
    {ψ : 𝓢(ℝ, ℂ)} {X cb cd : ℝ} {V : ℕ} {sl sr : Fin b → P}
    (h : 0 < ‖initialFrozenAmplitude P b b r μg μb μc F ψ X V
      (doubledHalfWeight (fun y =>
        (initialHalfCutoffWeight Subtype.val b b r cb cd (Fin.tail y) : ℂ))) sl sr‖) :
    ∃ y, initialMovingCutoffWeight Subtype.val b b r cb cd sl sr y ≠ 0 := by
  by_contra hzero
  apply norm_pos_iff.mp h
  rw [initialFrozenAmplitude_moving]
  refine Finset.sum_eq_zero (fun x _ => mul_eq_zero_of_right _ ?_)
  refine Finset.sum_eq_zero (fun x' _ => mul_eq_zero_of_right _ ?_)
  refine Finset.sum_eq_zero (fun y _ => mul_eq_zero_of_right _ ?_)
  have hy : initialMovingCutoffWeight Subtype.val b b r cb cd sl sr y = 0 :=
    by_contra fun hy => hzero ⟨y, hy⟩
  simp only [initialMovingTuple_cutoff, hy, zero_mul]

theorem spectator_prod_pos {I : Type} [Fintype I] (q : I → ℕ) [∀ i, Fact (q i).Prime] :
    (0 : ℝ) < ((∏ i, q i : ℕ) : ℝ) := by
  exact Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (Fact.out : (q i).Prime).pos)


def bulk (L : ℝ) (D : Finset ℕ) : Finset ℕ :=
  primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
    (Real.exp ((6 / 1000 : ℝ) * L)) \ D

def Site.range (d : Site) : Finset ℕ := Nat.primesLE (tailCollisionCutoff d.Y)

theorem Site.prime (d : Site) (p : ℕ) (hp : p ∈ d.range) : p.Prime :=
  Nat.prime_of_mem_primesLE hp

def Site.center (d : Site) : ℝ := selectedInitialLogCenter d.G d.Y d.cb d.cd d.top d.cs

def Site.delta (d : Site) : ℝ := d.center - d.width

def Site.upper (d : Site) : ℝ := Real.exp (d.center + d.width)

structure Site.Initial (d : Site) (t : Frame) (k : ℕ) (L : ℝ) (D : Finset ℕ) : Prop where
  left : d.A.Infinite
  right : d.B.Infinite
  dis : ∀ p, p.Prime → Disjoint (tailResidues d.A d.N p) (negTailResidues d.B d.N p)
  pos : d.Bounds k L
  cells : d.Cells t k L D
  giant : 0 < smoothGiantMass (smoothGiantPrimeRange d.G) logCellProfile d.G
  norm : smoothGiantLogNormalizer (smoothGiantPrimeRange d.G) logCellProfile d.G ≤ (91 / 100) * L
  pool : d.Qd ⊆ primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
    (Real.exp ((6 / 10000 : ℝ) * L)) \ D

structure Site.Ready (d : Site) (t : Frame) (k : ℕ) (L : ℝ) (D : Finset ℕ) : Prop where
  start : d.Initial t k L D
  early : d.Early t k L
  tier : 48 * (64 * tailDefectBudget t.a t.C d.Y + 2) ≤ d.target t k L
  comp : (2 : ℝ) ^ k * (movingCompensationGapRate k t.BD t.Bz * L) ≤ d.target t k L / 4
  two : 2 ≤ (d.G : ℝ)
  giant : Real.exp ((49 / 1000 : ℝ) * L) ≤ (d.G : ℝ) - 1
  defect : 0 ≤ tailDefectBudget t.a t.C d.Y
  regular : initialRegularPrimeRange L ⊆ d.range
  ambient : smoothGiantPrimeRange d.G ⊆ d.range

variable {D : Finset ℕ}

theorem Site.Ready.defect_bound (h : d.Ready t k L D) :
    tailDefectBudget t.a t.C d.Y ≤ tailCellLinearRate t.a t.C * L :=
  tailDefectBudget_linear t.a t.C L d.Y h.early.scale h.start.pos.pos h.start.pos.Yup

theorem Site.Ready.pool_sub (h : d.Ready t k L D) : d.Qd ⊆ initialRegularPrimeRange L :=
  h.start.pool.trans (initial_broad_cell_subset L _ _ (zero_le_one.trans h.early.scale)
    (by norm_num) D)

theorem Site.Ready.norm (h : d.Ready t k L D) :
    smoothGiantLogNormalizer (smoothGiantPrimeRange d.G) logCellProfile d.G ≤ L := by
  linarith only [h.start.norm, h.early.scale]

structure Sample (b : ℕ) (Q : Finset ℕ) where
  sl : Fin b → Q
  sr : Fin b → Q
  fallback : Q
  q : Fin (b + b) → ℕ
  prime : ∀ i : Fin (b + b), Fact (q i).Prime
  Dq : ∀ i : Fin (b + b), (ZMod (q i))ˣ

abbrev Seed (k : ℕ) (L : ℝ) := Sample (half k L) (initialRegularPrimeRange L)

def Seed.prod (z : Seed k L) : ℝ := ((∏ i, z.q i : ℕ) : ℝ)
def Seed.log (z : Seed k L) : ℝ := Real.log z.prod
def Seed.X (z : Seed k L) (d : Site) : ℝ := Real.exp d.Y / z.prod
def Seed.W (z : Seed k L) (d : Site) : ℝ := d.Y + d.center + d.width - z.log

theorem Seed.prod_pos (z : Seed k L) : 0 < z.prod := by
  let _ := z.prime
  exact spectator_prod_pos z.q

def Frame.freq (t : Frame) (k n : ℕ) : ℝ :=
  movingFrequencyRate (t.Bs + 1) (t.BD + 2) t.Bz ((k : ℝ) ^ 4) n


def Site.pivot (d : Site) : ℕ → ℝ :=
  movingCellPivotExponent (fun _ => d.G) (selectedCompensationCenter d.cs)

def Seed.V (z : Seed k L) (d : Site) : ℕ → ℕ :=
  movingProductNaturalCutoff d.pivot (z.W d) (d.Y - z.log)
    ((spectatorBulkCount k L : ℝ) / 4)

theorem Seed.zero (z : Seed k L) (d : Site) : z.V d 0 =
    movingProductNaturalCutoff d.pivot (d.Y + d.center + d.width) d.Y
      ((spectatorBulkCount k L : ℝ) / 4) 0 :=
  movingProductNaturalCutoff_zero_translate _ _ _ _ _

structure Seed.Window (z : Seed k L) (t : Frame) (d : Site) : Prop where
  distance : |z.log - 2 * d.cd| ≤ 2
  pos : 0 < z.X d
  bound : z.X d * d.upper ≤ Real.exp (z.W d)
  mono : Monotone (z.V d)
  uniform : ∀ n ≤ k, (z.V d n : ℝ) ≤ Real.exp (t.freq k k * spectatorBulkCount k L) ∧
    ((transferFrequencyRange (z.V d n)).card : ℝ) ≤ Real.exp (t.freq k k * spectatorBulkCount k L)
  sep : ∀ n ≤ k, (z.V d n : ℝ) < Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ∧
    (z.V d n : ℝ) < Real.exp ((d.G : ℝ) - 1)
  zero : (z.V d 0 : ℝ) ≤ Real.exp (d.delta + Real.sqrt (4 * (spectatorBulkCount k L : ℝ)))
  delta : 0 ≤ d.delta
  gap : d.delta ≤ spectatorBaseGap (t.Bs + 1) ((k : ℝ) ^ 4) (spectatorBulkCount k L : ℝ)
  upper : Real.exp d.delta ≤ d.upper
  length : d.upper - Real.exp d.delta ≤ Real.exp (win t.Bs k * spectatorBulkCount k L)


def Frame.moving (t : Frame) : 𝓢(ℝ, ℂ) := 𝓕 t.ψ

def Seed.leaf (z : Seed k L) (t : Frame) (d : Site) :
    MovingSlotState (initialRegularPrimeRange L) → ℤ → ℂ :=
  let _ := z.prime
  movingOriginalLeaf Subtype.val z.q
    (initialMovingDataCutoff Subtype.val (half k L) (half k L) d.cells.length
      d.cb d.cd z.sl z.sr z.fallback)
    (fun i => normalizedResidueTransform (tailDensityMask d.A d.N (z.q i)))
    z.Dq Finset.univ t.moving (z.X d) (Real.exp d.delta) d.upper


/-- The comparison theorems index the two half-lists separately. -/
theorem Seed.Window.frequency {z : Seed k L} (h : z.Window t d) (n : ℕ) (hn : n ≤ k) :
    (z.V d n : ℝ) ≤ Real.exp (t.freq k k * (half k L + half k L : ℕ)) ∧
    ((transferFrequencyRange (z.V d n)).card : ℝ) ≤
      Real.exp (t.freq k k * (half k L + half k L : ℕ)) := by
  rw [← count_eq]
  exact h.uniform n hn

theorem Seed.Window.initial {z : Seed k L} (h : z.Window t d) :
    (z.V d 0 : ℝ) ≤ Real.exp (d.delta + Real.sqrt (4 * (half k L + half k L : ℕ))) := by
  rw [← count_eq]
  exact h.zero

theorem Seed.Window.base {z : Seed k L} (h : z.Window t d) :
    d.delta ≤ spectatorBaseGap (t.Bs + 1) ((k : ℝ) ^ 4) (half k L + half k L : ℕ) := by
  rw [← count_eq]
  exact h.gap

theorem Seed.Window.extent {z : Seed k L} (h : z.Window t d) :
    d.upper - Real.exp d.delta ≤ Real.exp (win t.Bs k * (half k L + half k L : ℕ)) := by
  rw [← count_eq]
  exact h.length

theorem cast_rate (B : ℝ) (k n : ℕ) (L : ℝ) :
    Real.exp (-(2 * B + 3) * (2 ^ n : ℕ) * (half k L + half k L : ℕ)) =
    Real.exp (-(2 * B + 3) * (2 : ℝ) ^ n * spectatorBulkCount k L) := by
  rw [← count_eq, Nat.cast_pow, Nat.cast_ofNat]


theorem eventual_ready (ht : t.Sound) (hk : Depth t k) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : Site) (D : Finset ℕ),
      d.Initial t k L D → d.Ready t k L D := by
  filter_upwards [eventual_early ht hk,
    eventual_selected_tier_budgets k hk.pos t.a t.C t.BD t.Bz ht.bd0 ht.bz0,
    eventual_scheduled_giant_lower, eventual_tailDefectBudget_nonneg t.a t.C,
    eventual_initial_regular_prime_range, eventual_initial_giant_prime_range k hk.two]
    with L he htier hg hn hr hgiant
  intro d D h
  have e := he d D h.pos h.cells
  obtain ⟨hj, hc⟩ := htier d.Y (d.target t k L) h.pos.pos h.pos.Yup e.target
  obtain ⟨hG, hglow⟩ := hg d.lo d.G h.pos.lo h.pos.Glo
  exact ⟨h, e, hj, hc, hG, hglow, hn d.Y h.pos.Ylow, hr d.Y h.pos.Ylow h.pos.Yup,
    hgiant d.lo d.Y d.G h.pos.Ylow h.pos.Yup h.pos.Ylo h.pos.Ghi⟩

def Frame.deletions (t : Frame) (L : ℝ) : Finset ℕ :=
  scheduledPageDeletions t.P0 L (scheduledComparisonCutoff L)

def Site.Good (d : Site) (ε : ℝ) (cutoff : ℕ) : Prop :=
  ∀ p ∈ d.Qd, cutoff ≤ p ∧
    ((1 / 3 : ℝ) ≤ residueDensity (tailDensityMask d.A d.N p) ∧
      residueDensity (tailDensityMask d.A d.N p) ≤ 2 / 3) ∧
    tailCharacterBias d.A d.N p ≤ ε / 2

def Frame.Prior (t : Frame) (k : ℕ) (L : ℝ) (d : Site) : Prop :=
  FinishFrozen d.A d.B d.N d.hi (t.deletions L) d.Qd t.ψ d.fav k L d.Y d.G d.cb d.cd d.top d.cs

theorem Frame.unpack {ε : ℝ} {cutoff : ℕ} (h :
    FinishWitness t.P0 t.C t.ψ t.a k t.Bs t.BD t.Bz cutoff ε L) :
    ∃ d : Site, d.Initial t k L (t.deletions L) ∧ d.Good ε cutoff ∧ t.Prior k L d := by
  obtain ⟨A, B, N, hl, hr, hdis, lo, hlo, _, fav, Y, hi, hYlo, hYhi, hYlow, hYup,
    G, hGlo, hGhi, hg, hn, Qd, cb, cd, top, cs, hpool, good, hcb, hcd,
    htop, hcs, hlen, hfr⟩ := h
  exact ⟨⟨A, B, N, lo, fav, Y, hi, G, Qd, cb, cd, top, cs⟩,
    ⟨hl, hr, hdis, ⟨hlo, hYlo, hYhi, hYlow, hYup, hGlo, hGhi, hcb, hcd⟩,
      ⟨htop, hcs, hlen⟩, hg, hn, hpool⟩, good, hfr⟩


def Site.firstCut (d : Site) (k : ℕ) (L : ℝ) : ℕ :=
  movingProductNaturalCutoff d.pivot (d.Y + d.center + d.width) d.Y
    ((spectatorBulkCount k L : ℝ) / 4) 0

def Site.original (d : Site) (t : Frame) (k : ℕ) (L : ℝ) (D : Finset ℕ)
    (sl sr : Fin (half k L) → d.range) : ℂ :=
  let _ : ∀ p : d.range, NeZero (p : ℕ) := fun p => ⟨(d.prime p p.property).ne_zero⟩
  let b := half k L
  let r := d.cells.length
  let w := initialHalfCutoffWeight (fun p : d.range => (p : ℕ)) b b r d.cb d.cd
  let F : Fin (b + (b + r) + 1) → (p : d.range) → ZMod (p : ℕ) → ℂ :=
    primeHalfTests d.range (fun p => tailDensityMask d.A d.N p) (fun p => d.fav p)
  initialFrozenAmplitude d.range b b r
    (smoothGiantPrior d.range logCellProfile d.G) (fun _ => primeSubsetPrior d.range (bulk L D))
    (fun i => primeSubsetPrior d.range
      (selectedTailCellPrimes d.A d.B d.N d.Y d.hi D (d.cells.get i)))
    (Fin.append F F) t.ψ (Real.exp d.Y) (d.firstCut k L)
    (doubledHalfWeight (fun y => (w (Fin.tail y) : ℂ))) sl sr

theorem original_distance {sl sr : Fin (half k L) → d.range}
    (h : 0 < ‖d.original t k L D sl sr‖) :
    |Real.log ((∏ i, ((Fin.append sl sr i : d.range) : ℕ) : ℕ) : ℝ) - 2 * d.cd| < 2 := by
  let _ : ∀ p : d.range, NeZero (p : ℕ) := fun p => ⟨(d.prime p p.property).ne_zero⟩
  obtain ⟨y, hy⟩ := live_slot (P := d.range) (b := half k L) (r := d.cells.length)
    (cb := d.cb) (cd := d.cd) (sl := sl) (sr := sr) h
  exact initialMovingCutoffWeight_spectator_product Subtype.val
    (fun p => (d.prime p p.property).pos) _ _ _ d.cb d.cd sl sr y hy


theorem eventual_window (ht : t.Sound) (hk : Depth t k) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : Site) (D : Finset ℕ), d.Ready t k L D →
      ∀ z : Seed k L, |z.log - 2 * d.cd| ≤ 2 → z.Window t d := by
  have hR := tailCellLinearRate_nonneg t.a t.C
  filter_upwards [eventual_selected_initial_energy_window k hk.two t.Bs t.BD t.Bz
    (tailCellLinearRate t.a t.C) ht.bs hR hk.large,
    eventual_selected_frequency_separation k t.Bs t.BD t.Bz] with L he hs
  intro d D h z hd
  have hb := h.start.pos
  have hc := h.start.cells
  obtain ⟨_, hδ, hgap, hu, hlen, _, hz⟩ := he (G := d.G) (cb := d.cb) (cd := d.cd)
    h.defect_bound hc.top hc.cs hc.len
  obtain ⟨hX, hwin⟩ := frozen_spectator_window z.prod z.prod_pos d.Y d.center d.width
  obtain ⟨hmono, _, _, hV⟩ := selected_scheduled_cutoff_data
    (G := d.G) (cb := d.cb) (cd := d.cd) (width := d.width)
    (Bs := t.Bs) (BD := t.BD) (Bz := t.Bz) k hk.two h.early.scale hb.pos hb.Yup hR
    h.defect h.defect_bound hk.large (hk.scale h.early.scale) hk.cell h.early.count
    h.early.mass (le_trans (by norm_num) h.two) h.early.cb hd rfl ht.bs0 ht.bd1 ht.bz0 hc.top hc.cs
  refine ⟨hd, hX, le_of_eq hwin, hmono, ?_, ?_, ?_, hδ, hgap, hu, hlen⟩
  · exact movingFrequencyRate_uniform_bounds (t.Bs + 1) (t.BD + 2) t.Bz ((k : ℝ) ^ 4)
      (spectatorBulkCount k L) k (z.V d)
      (add_nonneg ht.bs0 zero_le_one) (add_nonneg ht.bd0 (by norm_num)) ht.bz0
      (le_trans (by norm_num) hk.four) (Nat.cast_nonneg _) hV
  · exact hs (z.V d) d.G (fun n hn => (hV n hn).1) h.giant
  · rw [Seed.zero]
    exact hz d.pivot


def Seed.amp (z : Seed k L) (t : Frame) (d : Site) (n : ℕ) : ℂ :=
  let Q := initialRegularPrimeRange L
  let D := t.deletions L
  let P := smoothGiantPrimeRange d.G
  let mask := normalizedResidueFamily (tailDensityMask d.A d.N)
  scheduledCellAmplitude Subtype.val (List.ofFn z.q)
    (completedCompensationPrior d.A d.B d.N d.Y d.hi D Q d.top d.cs)
    (scheduledChildBound (z.V d)) (scheduledPivotCaps d.G d.cs) (z.V d)
    (z.leaf t d) logCellProfile (fun _ => d.G) P (smoothGiantPrior P logCellProfile d.G)
    (fun j => primeSubsetPrior Q (selectedTailCellPrimes d.A d.B d.N d.Y d.hi D j))
    (primeSubsetPrior Q (bulk L D)) d.top d.cs n (half k L + half k L) mask mask d.fav

def Seed.diag (z : Seed k L) (t : Frame) (d : Site) (n : ℕ) : ℝ :=
  let Q := initialRegularPrimeRange L
  let D := t.deletions L
  let P := smoothGiantPrimeRange d.G
  let I := Finset.Ioc ⌊Real.exp ((d.G : ℝ) - 1)⌋₊ ⌊Real.exp ((d.G : ℝ) + 1)⌋₊
  let mask := normalizedResidueFamily (tailDensityMask d.A d.N)
  scheduledCellDiagonal Subtype.val (List.ofFn z.q)
    (completedCompensationPrior d.A d.B d.N d.Y d.hi D Q d.top d.cs)
    (scheduledChildBound (z.V d)) (scheduledPivotCaps d.G d.cs) (z.V d)
    (z.leaf t d) logCellProfile (fun _ => d.G) P I (smoothGiantPrior P logCellProfile d.G)
    (fun j => primeSubsetPrior Q (selectedTailCellPrimes d.A d.B d.N d.Y d.hi D j))
    (primeSubsetPrior Q (bulk L D)) d.top d.cs n (half k L + half k L) mask mask d.fav

def Seed.Watched (z : Seed k L) (t : Frame) (d : Site) (ε : ℝ) (cutoff : ℕ) : Prop :=
  FrozenInitialSpectatorData d.A d.N z.q L ε cutoff (t.deletions L)

def Seed.Low (z : Seed k L) (t : Frame) (d : Site) : Prop :=
  Real.exp (-baseRate * spectatorBulkCount k L) ≤ ‖z.amp t d 0‖

def Seed.High (z : Seed k L) (t : Frame) (d : Site) : Prop :=
  Real.exp (-rate * (2 : ℝ) ^ k * spectatorBulkCount k L) ≤ ‖z.amp t d k‖

def Seed.Small (z : Seed k L) (t : Frame) (d : Site) : Prop :=
  ∀ n < k, z.diag t d n ≤ Real.exp (-(2 * rate + 3) * (2 : ℝ) ^ n * spectatorBulkCount k L)

variable {z : Seed k L} {ε : ℝ} {cutoff : ℕ}

theorem Seed.Watched.mono {ε' : ℝ} {cutoff' : ℕ} (h : z.Watched t d ε cutoff)
    (hε : ε ≤ ε') (hp : cutoff' ≤ cutoff) : z.Watched t d ε' cutoff' :=
  FrozenInitialSpectatorData.mono h hε hp


/-- Take the initial test at the prescribed sequence of pivots. -/
theorem extract_pair (h : t.Prior k L d) :
    ∃ sl sr : Fin (half k L) → d.range,
      Function.Injective (Fin.append sl sr) ∧ (∀ i, (sl i : ℕ) ∈ d.Qd) ∧
      (∀ i, (sr i : ℕ) ∈ d.Qd) ∧
      Real.exp (-baseRate * spectatorBulkCount k L) ≤
        ‖d.original t k L (t.deletions L) sl sr‖ :=
  h d.pivot

/-- Restrict the two injected lists to the regular alphabet. The giant
    coordinates stay in the full alphabet until the frozen identity. -/
theorem make_seed (h : d.Ready t k L (t.deletions L))
    (hcut : 3 ≤ cutoff) (good : d.Good ε cutoff) (prior : t.Prior k L d) :
    ∃ z : Seed k L, z.Watched t d ε cutoff ∧ |z.log - 2 * d.cd| ≤ 2 ∧
      (z.Window t d → z.Low t d) := by
  obtain ⟨sl, sr, hi, hl, hr, hb⟩ := extract_pair prior
  let q := frozenInitialSpectatorPrimes sl sr
  have hp : ∀ i, Fact (q i).Prime := fun i => ⟨d.prime _ (Fin.append sl sr i).property⟩
  have hc : Pairwise (fun i j => (q i).Coprime (q j)) :=
    (prime_sample_pairwise_iff_injective d.range d.prime (Fin.append sl sr)).mpr hi
  let left := restrictPrimeSamples sl (fun i => h.pool_sub (hl i))
  let right := restrictPrimeSamples sr (fun i => h.pool_sub (hr i))
  have hf := selected_regular_alphabet_nonempty h.start.cells.top
  let fallback : initialRegularPrimeRange L := ⟨hf.choose, hf.choose_spec⟩
  let z : Seed k L := ⟨left, right, fallback, q, hp, initialSpectatorCofactor q hc⟩
  refine ⟨z, ?_, ?_, ?_⟩
  · exact frozen_initial_spectator_data h.start.left h.start.right d.N h.start.dis
      hcut h.start.pool good sl sr hi hl hr
  · exact (original_distance (t := t) (k := k) (L := L) (D := t.deletions L)
      (sl := sl) (sr := sr) ((Real.exp_pos _).trans_le hb)).le
  intro w
  let _ : ∀ p : d.range, NeZero (p : ℕ) := fun p => ⟨(d.prime p p.property).ne_zero⟩
  have cs := h.start.cells
  have hbulk := (selected_bulk_prime_range L (zero_le_one.trans h.early.scale)
    (t.deletions L)).1
  have eq := frozen_initial_small_amplitude
    (G := d.G) (cb := d.cb) (cd := d.cd) (Qd := d.Qd)
    cs.top cs.cs d.range d.prime h.regular h.ambient
    (bulk L (t.deletions L)) hbulk (half k L) (half k L) left right hi hl hr fallback
    (tailDensityMask d.A d.N) d.fav t.ψ
    (completedCompensationSets d.A d.B d.N d.Y d.hi (t.deletions L) d.top d.cs)
    (scheduledChildBound (z.V d)) (scheduledPivotCaps d.G d.cs) (z.V d)
    (w.sep 0 (Nat.zero_le k)).2
  let _ : ∀ i, Fact (z.q i).Prime := z.prime
  have eg : (fun i => normalizedResidueTransform (tailDensityMask d.A d.N (z.q i))) =
      fun i => normalizedResidueFamily (tailDensityMask d.A d.N) (z.q i) :=
    funext fun i => (normalizedResidueFamily_eq (tailDensityMask d.A d.N) (z.q i)).symm
  refine hb.trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) ?_))
  unfold Site.original Seed.amp
  dsimp only [Seed.leaf]
  rw [eg, show d.firstCut k L = z.V d 0 from (z.zero d).symm]
  exact eq


/-- Apply the upper bound for the bad diagonal at the very same sequence
    of scales, cutoffs and spectators used in the iteration. -/
theorem comparison (ht : t.Sound) (hk : Depth t k) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ cutoff : ℕ, 3 ≤ cutoff ∧
      ∀ᶠ L : ℝ in atTop, ∀ d : Site, d.Ready t k L (t.deletions L) →
      ∀ z : Seed k L, z.Window t d → z.Watched t d ε cutoff → z.Small t d := by
  obtain ⟨Dφ, hD, hφ⟩ := logCellProfile_lipschitz
  obtain ⟨ε, hε, _, p, hp, hdiag⟩ := t.P0.selected_scheduled_diagonal t.C ht.mertens
    t.moving k hk.two t.Bs t.BD t.Bz rate (win t.Bs k) Dφ ht.bs ht.bd1 ht.bz
    (hk.win ht) hD hφ hk.cube ht.gap
  refine ⟨ε, hε, p, hp, ?_⟩
  filter_upwards [hdiag] with L hd
  intro d h z w hs
  have s := h.start
  have e := h.early
  let _ : ∀ i, Fact (z.q i).Prime := z.prime
  have bound := hd d.A d.B s.left s.right d.N s.dis (half k L) d.hi d.top t.a
    d.Y d.G (d.target t k L) d.cb d.cd d.delta d.upper (z.X d) d.cs
    (count_eq k L) s.cells.len s.pos.pos s.pos.Yup e.cb hk.cell e.count e.target h.tier h.comp
    s.cells.top s.cells.cs e.lower h.giant s.norm z.q hs z.sl z.sr z.fallback z.Dq
    (scheduledChildBound (z.V d)) (scheduledPivotCaps d.G d.cs) (z.V d) w.mono
    (fun n hn => (w.frequency n hn).1) (fun n hn => (w.frequency n hn).2)
    w.initial w.delta w.base w.upper w.extent d.fav
  intro n hn
  exact (bound n hn).trans (le_of_eq (cast_rate rate k n L))

/-- The terminal estimate is uniform in the sets themselves. This is the
    point that permits the separated representatives to depend on L. -/
theorem terminal (ht : t.Sound) :
    ∀ᶠ k : ℕ in atTop, Depth t k →
    ∃ ε : ℝ, 0 < ε ∧ ∃ cutoff : ℕ, 3 ≤ cutoff ∧
      ∀ᶠ L : ℝ in atTop, ∀ d : Site, d.Ready t k L (t.deletions L) →
      ∀ z : Seed k L, z.Window t d → z.Watched t d ε cutoff → z.High t d → False := by
  obtain ⟨Dφ, hD, hφ⟩ := logCellProfile_lipschitz
  filter_upwards [t.P0.selected_scheduled_final_contradiction t.C ht.mertens t.moving
    t.Bs t.BD t.Bz rate Dφ ht.bs0 ht.bd0 ht.bz0 hD hφ] with k hterm
  intro hk
  obtain ⟨ε, hε, _, p, hp, hfinal⟩ := hterm (win t.Bs k) (hk.win ht) hk.cube
  refine ⟨ε, hε, p, hp, ?_⟩
  filter_upwards [hfinal] with L hd
  intro d h z w hs hhigh
  have s := h.start
  have e := h.early
  let _ : ∀ i, Fact (z.q i).Prime := z.prime
  have bound := hd d.A d.B s.left s.right d.N s.dis (half k L) d.hi d.top t.a
    d.Y d.G (d.target t k L) d.cb d.cd d.delta d.upper (z.X d) d.cs
    (count_eq k L) s.cells.len e.cb e.target h.tier h.comp s.cells.top s.cells.cs e.lower
    h.giant h.norm z.q hs z.sl z.sr z.fallback z.Dq
    (scheduledChildBound (z.V d)) (scheduledPivotCaps d.G d.cs) (z.V d) w.mono
    (w.frequency k le_rfl).1 (w.frequency k le_rfl).2 w.initial w.delta w.base w.upper
    w.extent d.fav
  have lower : Real.exp (-rate * (2 : ℝ) ^ k * (half k L + half k L : ℕ)) ≤
      ‖z.amp t d k‖ := by
    rw [← count_eq]
    exact hhigh
  exact bound lower

theorem iterate (ht : t.Sound) (hk : Depth t k) (h : d.Ready t k L (t.deletions L))
    (w : z.Window t d) (low : z.Low t d) (small : z.Small t d) : z.High t d := by
  have s := h.start
  have e := h.early
  have hQ := initialRegularPrimeRange_prime L
  obtain ⟨hbulk, hlarge⟩ := selected_bulk_prime_range L (zero_le_one.trans e.scale) (t.deletions L)
  let _ : ∀ i, Fact (z.q i).Prime := z.prime
  have step := selected_scheduled_iteration (A := d.A) (B := d.B) (N := d.N)
    (hi := d.hi) (top := d.top) (a := t.a) (C := t.C) (L := L) (Y := d.Y)
    (G := d.G) (cb := d.cb) (cd := d.cd) (Dlog := z.log)
    (Bs := t.Bs) (BD := t.BD) (Bz := t.Bz) (D := t.deletions L) (Qb := bulk L (t.deletions L))
    (cs := d.cs) s.left s.right k hk.two hQ (Finset.Subset.refl _)
    e.scale s.pos.pos s.pos.Yup hk.cell e.count e.mass (le_trans (by norm_num) h.two)
    e.cb w.distance ht.bs0 ht.bd (le_trans (by norm_num) ht.bz)
    (hk.error_budget e.scale s.pos.pos s.pos.Yup) e.budget
    s.cells.top s.cells.cs e.lower hbulk hlarge (fun p hp => s.dis p (hQ p hp))
    (half k L) (half k L) z.sl z.sr z.fallback z.q
    (fun i => normalizedResidueTransform (tailDensityMask d.A d.N (z.q i)))
    z.Dq Finset.univ t.moving (z.X d) (Real.exp d.delta) d.upper w.pos
    logCellProfile logCellProfile_nonneg logCellProfile_zero_outside s.giant
    (List.ofFn z.q) d.fav baseRate
  exact step w.bound (fun n hn => (w.sep n hn).1) (fun n hn => (w.sep n hn).2)
    h.norm low small k le_rfl


theorem eventual_depth (t : Frame) : ∀ᶠ k : ℕ in atTop, Depth t k := by
  filter_upwards [eventual_scheduled_depth_reserves (tailCellLinearRate t.a t.C)] with k hk
  exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2⟩

/-- First fix a depth, then satisfy both comparison thresholds simultaneously.
    Only now do we choose the scale and its separated representatives. -/
theorem close (ht : t.Sound)
    (supply : ∀ k : ℕ, Depth t k → ∀ cutoff : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ᶠ L : ℝ in atTop, FinishWitness t.P0 t.C t.ψ t.a k t.Bs t.BD t.Bz cutoff ε L) :
    False := by
  obtain ⟨k, hk, hf⟩ := ((eventual_depth t).and (terminal ht)).exists
  obtain ⟨ε₁, hε₁, p₁, hp₁, hd⟩ := comparison ht hk
  obtain ⟨ε₂, hε₂, p₂, _, he⟩ := hf hk
  have hav := supply k hk (max p₁ p₂) (min ε₁ ε₂) (lt_min hε₁ hε₂)
  obtain ⟨L, hsel, hready, hwindow, hdiag, hfinal⟩ := (hav.and_eventually
    ((eventual_ready ht hk).and ((eventual_window ht hk).and (hd.and he)))).exists
  obtain ⟨d, hi, good, prior⟩ := Frame.unpack (t := t) hsel
  have r := hready d (t.deletions L) hi
  obtain ⟨z, hs, hlog, hlow⟩ := make_seed r (hp₁.trans (le_max_left _ _)) good prior
  have w := hwindow d (t.deletions L) r z hlog
  have small := hdiag d r z w (hs.mono (min_le_left _ _) (le_max_left _ _))
  exact hfinal d r z w (hs.mono (min_le_right _ _) (le_max_right _ _))
    (iterate ht hk r w (hlow w) small)

theorem finish (P0 : PublishedProgressionInput) (C : ℝ) (hM : MertensEstimate C)
    (ψ : 𝓢(ℝ, ℂ)) (h : FinishInput P0 C ψ) : False := by
  obtain ⟨a, _, supply⟩ := h
  let t := chooseFrame P0 C ψ a
  have ht : t.Sound := chooseFrame_sound P0 C hM ψ a
  apply close ht
  intro k hk
  exact supply k hk.two t.Bs t.BD t.Bz ht.bs0 ht.bd0 ht.bz0 ht.init hk.large



end Finisher
end
end E432
