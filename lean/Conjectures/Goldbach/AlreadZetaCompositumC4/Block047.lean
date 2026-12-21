import Conjectures.Goldbach.AlreadZetaCompositumC4.Block045
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block046
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block020
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block007
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block037
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block042
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block029
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block043

section FileGBCoolPrice
/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/-
Signal and cover arguments specialized from NeutralSubstitutionPart01, platform0227.
SHA256 553f0634e0c3b2e6ac28e9f8a4b413dfc9298a4f2ac07851d8356bdc25a3030b.
Uses the local window price port in GBSystem and the verified local jets.
-/

/-!
# 辅助带上的整值信号

每个有限行字母只用一个非零系数，同时加入全部共轭。
每行都有自己的高度和减量。辅助带与主带共用尺度 κ。
-/

noncomputable section
namespace Goldbach.Arithmetic.Substitution
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone Sensor ProbeCalculus Profile NumberField Finset Real
open Cascade Filter NeutralSubstitution Spectral
open scoped Classical BigOperators Topology

structure Rows (K : Type) [Field K] {X : Type} (A : Env X) (J : Type) (I : Sector) where
  y : J → X → 𝓞 K
  typed : ∀ j, A.Typed I (y j)
  t : J → ℝ

abbrev Index (K : Type) [Field K] [NumberField K] (J : Type) (m : ℕ) :=
  Fin m × J × Gal(K/ℚ)

structure Bundle (K : Type) [Field K] [NumberField K] {J : Type} (d : J → ℝ)
    (u : Factor) (m : ℕ) where
  pos : ∀ j, 0 ≤ d j
  D : Fin m → Band
  ratio_eq : ∀ i, ratio (D i) = u.val
  χ : Index K J m → K
  order : Index K J m → FinPlace K → ℕ
  fits : ∀ r, Scalar.Fits (order r) ((D r.1).hi * d r.2.1) (χ r)

namespace Rows
variable {K X J : Type} [Field K] [NumberField K] {A : Env X} {I : Sector}
  (Y : Rows K A J I)

def arg (j : J) : Tap K A := ⟨.full I,Y.y j,Y.typed j,0⟩

def Conjugates (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (j : J) (a : X) (σ : Gal(K/ℚ)) (θ : K →+* ℂ),
    ‖θ ((σ • Y.y j a : 𝓞 K) : K)‖ ≤ C

theorem conjugates [Finite X] [Finite J] : ∃ C, Y.Conjugates C := by
  let f (p : J × X × Gal(K/ℚ) × (K →+* ℂ)) :=
    ‖p.2.2.2 ((p.2.2.1 • Y.y p.1 p.2.1 : 𝓞 K) : K)‖
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 0 C,le_max_left ..,fun j a σ θ => ?_⟩
  exact (hC (Set.mem_range_self (j,a,σ,θ))).trans (le_max_right ..)

variable [Fintype J] {d : J → ℝ} {u : Factor} {m : ℕ}
  (a : Bundle K d u m) {κ C : ℝ} (hk : 0 < κ) (hC : Y.Conjugates C)

def taps (t : J → ℝ) := ∑ j, Test.tap (Y.arg j) (t j)

theorem taps_only (t : J → ℝ) : (Y.taps t).Taps := by
  simp [taps,Test.Taps]

def window (r : Index K J m) :=
  Scalar.win (c := .full I) (Y.typed r.2.1) r.2.2 (a.χ r)
    (mul_nonneg (a.D r.1).hi_pos.le (a.pos r.2.1))

theorem lower (r : Index K J m) :
    Y.t r.2.1 + bump ((a.D r.1).scale κ hk) (-κ * (Y.window a r).tau) ≤
      Y.t r.2.1 - d r.2.1 := by
  let D := a.D r.1
  let e := d r.2.1
  have hl := D.pos
  have hr := D.hi_pos
  have he : 0 ≤ e := a.pos _
  change _ + max (-κ * (D.hi * e) / (κ * D.lo)) (-κ * (D.hi * e) / (κ * D.hi)) ≤ _ - e
  rw [sub_eq_add_neg]
  refine add_le_add le_rfl (max_le ?_ ?_)
  · rw [div_le_iff₀ (mul_pos hk hl)]
    have h := mul_le_mul_of_nonneg_right D.lt.le (mul_nonneg hk.le he)
    linarith only [h]
  · rw [div_le_iff₀ (mul_pos hk hr)]
    exact le_of_eq (by ring)

def family : Companion.Family K A u κ where
  L := Index K J m
  win := Y.window a
  band r := (a.D r.1).scale κ hk
  high r := Y.t r.2.1
  low r := Y.t r.2.1 - d r.2.1
  full _ := rfl
  same r := by rw [ratio_scale,a.ratio_eq]
  drop := Y.lower a hk
  C := C
  nonneg := hC.1
  bounded θ r x := Scalar.bound (c := .full I) (Y.typed _) _ _ (a.fits r).small θ x
    (hC.2 _ _ _ _)

theorem extra_eq (q : Factor) :
    κ * (Y.family a hk hC).extra q =
      ∑ r : Index K J m, I.mass * Padding.rate q u C / (a.D r.1).lo := by
  rw [Companion.Family.extra,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  change κ * (I.mass / (κ * (a.D r.1).lo) * Padding.rate q u C) = _
  have hl := (a.D r.1).pos
  field_simp

theorem small (q u : Factor) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ a : Bundle K d u m, (∀ i, B ≤ (a.D i).lo) →
      κ * (Y.family a hk hC).extra q ≤ ε := by
  let M := |I.mass * Padding.rate q u C|
  have ht : Tendsto (fun B : ℝ => ∑ _r : Index K J m, M/B) atTop (𝓝 0) := by
    simp only [sum_const,nsmul_eq_mul,← mul_div_assoc]
    exact tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨B,hB,hB'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const hε)).exists
  refine ⟨B,fun a ha => le_trans ?_ hB'⟩
  rw [extra_eq]
  exact sum_le_sum fun r _ =>
    (div_le_div_of_nonneg_right (le_abs_self _) (a.D r.1).pos.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hB (ha _))

variable {v : FinPlace K} {b : ℝ} {L : ScaledModel v b} {W : World L.series}
  {x : W.Val (fun _ => X)}

def readout (x : W.Val (fun _ => X)) (j : J) : W.Val (fun _ => 𝓞 K) :=
  fun k ω => Y.y j (x k ω)

theorem sees_taps (ha : W.Assigns (fun _ => A) x) (t : J → ℝ)
    [Finite X] [Nonempty X] :
    W.Sees ((Y.taps t).read L) x ↔
      ∀ j, W.HasTapMod (.full I) (t j) 0 (Y.readout x j) := by
  simp only [taps,Test.read_sum,World.sees_finset_sup,Test.read_tap,Tap.sees_read,
    ha,true_and,mem_univ,forall_true_left]
  rfl

variable [Finite X] [Nonempty X]

theorem sees_scaled (ha : W.Assigns (fun _ => A) x) (r : ℝ) :
    W.Sees (((Y.taps Y.t).scale r).read L) x ↔
      ∀ j, W.HasTapMod (.full I) (r * Y.t j) 0 (Y.readout x j) := by
  simp only [taps,map_sum,Test.tap,Test.scale_run,Test.read_sum,
    World.sees_finset_sup,Test.read_run,Cmd.read,Tap.sees_read,
    ha,true_and,mem_univ,forall_true_left]
  rfl

theorem sees_family (ha : W.Assigns (fun _ => A) x) (t : J → ℝ) :
    W.Sees (((Y.family a hk hC).readout (fun r => t r.2.1)).read L) x ↔
      ∀ r : Index K J m,
        Scalar.Carries L W (.full I) ((a.D r.1).scale κ hk) (t r.2.1) (a.χ r)
          (r.2.2 • Y.readout x r.2.1) := by
  simp only [Companion.Family.readout,Test.read_sum,World.sees_finset_sup,
    Test.read_win,Win.sees_read,ha,true_and,mem_univ,forall_true_left]
  rfl

theorem sees_top (ha : W.Assigns (fun _ => A) x) :
    W.Sees ((Y.family a hk hC).top.read L) x ↔
      ∀ r : Index K J m,
        Scalar.Carries L W (.full I) ((a.D r.1).scale κ hk) (Y.t r.2.1) (a.χ r)
          (r.2.2 • Y.readout x r.2.1) :=
  Y.sees_family a hk hC ha Y.t

theorem sees_bottom (ha : W.Assigns (fun _ => A) x) :
    W.Sees ((Y.family a hk hC).bottom.read L) x ↔
      ∀ r : Index K J m,
        Scalar.Carries L W (.full I) ((a.D r.1).scale κ hk) (Y.t r.2.1-d r.2.1) (a.χ r)
          (r.2.2 • Y.readout x r.2.1) :=
  Y.sees_family a hk hC ha (Y.t-d)

theorem extract {L : ScaledModel v 0} [L.WindowLaws] {W : World L.series}
    {x : W.Val (fun _ => X)} (hx : W.Sees ((Y.family a hk hC).top.read L) x)
    (j : J) (σ : Gal(K/ℚ)) (i : Fin m) :
    L.RealizesProfile W (.full I) (((a.D i).scale κ hk).up 0 (Y.t j))
      (σ • Y.readout x j) :=
  Scalar.recover (a.fits (i,j,σ)).ne ((Y.sees_top a hk hC hx.assigns).mp hx (i,j,σ))

end Rows
end Goldbach.Arithmetic.Substitution
end

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/-
Adapted increment, cooling and price transfer from NeutralSubstitutionPart01, platform0227.
SHA256 553f0634e0c3b2e6ac28e9f8a4b413dfc9298a4f2ac07851d8356bdc25a3030b.
Uses the local window price port in GBSystem and the verified local jets.
-/

/-!
# 单系数替代的费用比较

对选定素位直接恢复原行读数。其余素位用同一比例缩放所有行。
只有实际分母阶数为正的坐标才要求额外的窗口供给。
-/
noncomputable section
namespace Goldbach.Arithmetic.Substitution.Rows
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone Sensor ProbeCalculus Profile NumberField Finset Real
open Filter NeutralSubstitution Spectral
open scoped Classical BigOperators Topology

variable {K : Type} [Field K] [NumberField K]

lemma discr_unit : ∀ᶠ v : FinPlace K in cofinite, v.abv (NumberField.discr K) = 1 :=
  Place.eventually_iff_fin.mp (Place.eventually_one (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private lemma good_place :
    ∃ R : ℝ, ∀ p : Nat.Primes, R ≤ log p.val →
      ∃ v : FinPlace K, v.resPrime = p ∧ v.abv (NumberField.discr K) = 1 := by
  obtain ⟨b, hb⟩ := ((eventually_cofinite.mp (discr_unit (K := K))).image
    (fun v => log v.resPrime.val)).bddAbove
  refine ⟨b+1, fun p hp => ?_⟩
  obtain ⟨_ | v, he⟩ := Place.base_surjective (K := K) (some p)
  · contradiction
  obtain rfl : v.resPrime = p := Option.some.inj he
  exact ⟨v, rfl, of_not_not fun hv => (lt_add_one b).not_ge (hp.trans (hb ⟨v, hv, rfl⟩))⟩

variable {X J : Type} [Finite X] [Nonempty X] [Fintype J] {A : Env X} {I : Sector}
  (Y : Rows K A J I) {d : J → ℝ} {u : Factor} {m : ℕ}
  (a : Bundle K d u m) {κ C : ℝ} (hk : 0 < κ) (hC : Y.Conjugates C)
  (P : PriceSystem K) (T : Test K A) {v : FinPlace K}

section
variable [Profiles]

theorem bottom :
    P.C.cost (T + (Y.family a hk hC).bottom) ≤ P.C.cost (T + Y.taps (Y.t-d)) := by
  refine P.C_transfer.cost_le fun L => ?_
  rw [Test.read_add,Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  refine (Y.sees_bottom a hk hC hx.assigns).mpr fun r => ?_
  exact Scalar.carry_of_tap _ (a.fits r).ne
    ((Y.sees_taps hx.assigns (Y.t-d)).mp hx r.2.1) (.inl rfl)

theorem plain (hz : ∀ i, a.order i v = 0) :
    (P.W v κ).cost (T + (Y.family a hk hC).top) ≤ (P.W v κ).cost (T + Y.taps Y.t) := by
  refine (P.W_transfer v hk).cost_le fun L => ?_
  rw [Test.read_add,Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  refine (Y.sees_top a hk hC hx.assigns).mpr fun r => ?_
  refine Scalar.carry_of_tap _ (a.fits r).ne
    ((Y.sees_taps hx.assigns Y.t).mp hx r.2.1) (.inr ?_)
  simpa [hz,Scalar.capAt] using (a.fits r).limit v

variable [IsGalois ℚ K]

theorem increase (ht : ∀ j, 0 ≤ Y.t j) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Bundle K d u m), NeutralSubstitution.Covers p a.D → ∀ T : Test K A,
        P.C.cost (T + (Y.family a hk hC).top + Y.taps Y.t) ≤
          P.C.cost (T + (Y.family a hk hC).top) + ε / log p.val := by
  letI : JetAPI K := Jets.jets K
  suffices h : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Bundle K d u m), NeutralSubstitution.Covers p a.D → ∀ T : Test K A,
        P.C.cost (T + (Y.family a hk hC).top + Y.taps Y.t) ≤
          P.C.cost (T + (Y.family a hk hC).top) + ε / log p.val from h ε hε
  unfold taps
  refine Finset.sum_induction _ (fun t => ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
    ∀ (p : Nat.Primes), R ≤ log p.val →
    ∀ {m} (a : Bundle K d u m), NeutralSubstitution.Covers p a.D → ∀ T : Test K A,
      P.C.cost (T + (Y.family a hk hC).top + t) ≤
        P.C.cost (T + (Y.family a hk hC).top) + ε / log p.val) ?_ ?_ ?_
  · intro x y hx hy ε hε
    obtain ⟨R,hx⟩ := hx _ (half_pos hε)
    obtain ⟨R',hy⟩ := hy _ (half_pos hε)
    refine ⟨max R R',fun p hp m a hc T => ?_⟩
    have h₁ := hx p (le_trans (le_max_left ..) hp) a hc T
    have h₂ := hy p (le_trans (le_max_right ..) hp) a hc (T+x)
    rw [add_right_comm T x] at h₂
    rw [← add_assoc]
    linear_combination h₁ + h₂
  · intro ε hε
    exact ⟨0,fun p _ _ a _ T => by
      rw [add_zero]; exact le_add_of_nonneg_right (div_nonneg hε.le (prime_log_pos p).le)⟩
  intro j _ ε hε
  obtain ⟨R,hR⟩ := increment (.full I) P (Y.typed j) (ht j) hε
  obtain ⟨B,hB⟩ := good_place (K := K)
  refine ⟨max R B,fun p hp m a hc T => ?_⟩
  obtain ⟨v,rfl,hu⟩ := hB p (le_trans (le_max_right ..) hp)
  refine hR hu (le_trans (le_max_left ..) hp) (hc.scale hk) (T + (Y.family a hk hC).top) ?_
  intro L W x hx σ i
  rw [Test.read_add,World.sees_sup] at hx
  exact Y.extract a hk hC hx.2 j σ i

theorem gap (ht : ∀ j, 0 ≤ Y.t j) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Bundle K d u m), NeutralSubstitution.Covers p a.D →
      (P.C.cost (T + Y.taps Y.t) - P.C.cost (T + (Y.family a hk hC).top)) *
        log p.val ≤ ε := by
  obtain ⟨R,hR⟩ := Y.increase (d := d) (u := u) hk hC P ht hε
  refine ⟨R,fun p hp m a hc => (le_div_iff₀ (prime_log_pos p)).mp ?_⟩
  rw [sub_le_iff_le_add']
  apply le_trans _ (hR p hp a hc T)
  exact P.C_transfer.cost_mono (by gcongr; exact le_self_add)

end

def Supply (v : FinPlace K) (r : ℝ) : Prop :=
  ∀ (L : ScaledModel v κ) (W : World L.series) x,
    W.Sees (((T + Y.taps Y.t).scale r).read L) x →
      ∀ i : Index K J m, 0 < a.order i v →
        L.RealizesProfile W (.full I)
          (((a.D i.1).scale κ hk).lid 0 (r * Y.t i.2.1) (κ * Scalar.capAt v (a.order i v)))
          (i.2.2 • Y.readout x i.2.1)

theorem cooled [Profiles] (hT : T.Pure) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : Y.Supply a hk T v r) :
    (P.W v κ).cost (T + (Y.family a hk hC).top) ≤ r * P.C.cost (T + Y.taps Y.t) +
      (1-r) * P.C.cost (T + (Y.family a hk hC).top) := by
  apply (P.recession_scale v hk hr.2 _).trans
  rw [← P.C_scale_nonneg hr.1]
  refine add_le_add ?_ le_rfl
  have hp : ((T + Y.taps Y.t).scale r).Pure := by
    rw [Test.Pure,Test.all_scale,Test.all_add]
    exact ⟨hT,(Y.taps_only _).pure⟩
  apply le_trans _ (P.dom v hk hp)
  refine (P.W_transfer v hk).cost_le fun L => Read.le_iff.mpr fun W x hx => ?_
  have h := hx
  rw [map_add,Test.read_add,World.sees_sup] at h
  obtain ⟨h₁,h₂⟩ := h
  rw [map_add,Test.read_add]
  refine World.sees_sup.mpr ⟨h₁,?_⟩
  simp only [Companion.Family.top,Companion.Family.readout,map_sum,Test.win,Test.scale_run]
  refine (Y.sees_family a hk hC hx.assigns (fun j => r*Y.t j)).mpr fun i => ?_
  rcases Nat.eq_zero_or_pos (a.order i v) with hi | hi
  · refine Scalar.carry_of_tap _ (a.fits i).ne
      ((Y.sees_scaled hx.assigns r).mp h₂ i.2.1) (.inr ?_)
    simpa [hi,Scalar.capAt] using (a.fits i).limit v
  exact Scalar.carry_of_lid (a.fits i).ne ((a.fits i).limit v) (hs L W x hx i hi)

end Goldbach.Arithmetic.Substitution.Rows
end

/-!
# 辅助带的连续等比分割

辅助素数先固定，覆盖一个乘法周期所需的带数只依赖素数和公比。
每个带的起点随后可同时放大。冷却总费的系数不依赖素数和起点。
-/
noncomputable section
namespace Goldbach.Arithmetic.Substitution
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone Sensor ProbeCalculus NumberField Finset Real
open Filter NeutralSubstitution
open scoped Classical BigOperators Topology

variable (u : Factor) (hu : u.val < 1)

include hu in
theorem bigger : 1 < u.val⁻¹ := (one_lt_inv₀ u.property).mpr hu

def count (p : Nat.Primes) := ⌈log p.val / log u.val⁻¹⌉₊

def multiple (u : Factor) := 1/log u.val⁻¹ + 1

include hu in
theorem multiple_pos : 0 < multiple u := by
  exact add_pos (one_div_pos.mpr (log_pos (bigger u hu))) one_pos

include hu in
theorem count_le (p : Nat.Primes) (hp : 1 ≤ log p.val) :
    (count u p : ℝ) ≤ multiple u * log p.val := by
  have hd := log_pos (bigger u hu)
  have hh : (count u p:ℝ) < _ := Nat.ceil_lt_add_one
    (div_nonneg (prime_log_pos p).le hd.le)
  unfold multiple
  rw [add_mul,one_mul,one_div,← div_eq_inv_mul]
  exact hh.le.trans (add_le_add le_rfl hp)

include hu in
theorem spans (p : Nat.Primes) : (p.val:ℝ) ≤ u.val⁻¹ ^ count u p := by
  have hi := inv_pos.mpr u.property
  rw [← log_le_log_iff (prime_pos p) (pow_pos hi _),log_pow]
  exact (div_le_iff₀ (log_pos (bigger u hu))).mp (Nat.le_ceil _)

variable {x : ℝ} (hx : 0 < x)

def cell (i : ℕ) : Band where
  lo := x * u.val⁻¹ ^ i
  hi := x * u.val⁻¹ ^ (i+1)
  pos := mul_pos hx (pow_pos (inv_pos.mpr u.property) i)
  lt := by
    rw [pow_succ,← mul_assoc]
    exact lt_mul_of_one_lt_right (mul_pos hx (pow_pos (inv_pos.mpr u.property) _))
      (bigger u hu)

theorem cell_ratio (i : ℕ) : ratio (cell u hu hx i) = u.val := by
  change x * u.val⁻¹ ^ i / (x * u.val⁻¹ ^ (i+1)) = u.val
  have hd := u.property
  rw [pow_succ]
  field_simp

theorem cell_left (i : ℕ) : x ≤ (cell u hu hx i).lo :=
  le_mul_of_one_le_right hx.le (one_le_pow₀ (bigger u hu).le)

theorem cell_hit {z : ℝ} (hz : x ≤ z) (m : ℕ) (ht : z < x * u.val⁻¹ ^ m) :
    ∃ i : Fin m, z ∈ cell u hu hx i.val := by
  induction m with
  | zero =>
    rw [pow_zero,mul_one] at ht
    exact (hz.not_gt ht).elim
  | succ m ih =>
    rcases lt_or_ge z (x * u.val⁻¹ ^ m) with hl | hl
    · obtain ⟨i,hi⟩ := ih hl
      exact ⟨i.castSucc,hi⟩
    exact ⟨Fin.last m,hl,ht⟩

def bands (p : Nat.Primes) (i : Fin (count u p)) := cell u hu hx i.val

theorem covers (p : Nat.Primes) : Covers p (bands u hu hx p) := by
  intro r hr
  obtain ⟨k,hk,hk'⟩ := Profile.covers_Ico (prime_one_lt p) hx r hr
  have hh : (p.val:ℝ)^k * r < x * u.val⁻¹ ^ count u p :=
    lt_of_lt_of_le hk' ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (spans u hu p) hx.le))
  obtain ⟨i,hi⟩ := cell_hit u hu hx hk _ hh
  exact ⟨i,k,hi⟩

theorem prime_above (R : ℝ) : ∃ p : Nat.Primes, R ≤ log p.val := by
  obtain ⟨_,_,h⟩ := PrimeEstimate.result.exists_prime
  obtain ⟨y,hy,p,hp,-⟩ := ((eventually_ge_atTop R).and h).exists
  exact ⟨p,hy.trans hp.le⟩

variable {K : Type} [Field K] [NumberField K]

include hu in
theorem plan (W : Band) {δ : ℝ} (hδ : 0 < δ) {G : FinPlace K → Prop}
    (hG : ∀ᶠ v in cofinite, G v) :
    ∃ C > (0:ℝ), ∃ B : ℝ, ∀ (p : Nat.Primes), 1 ≤ log p.val →
      ∀ {x : ℝ} (hx : 0 < x), B ≤ x →
        Nonempty (Plan W δ G (bands u hu hx p) (C * log p.val)) := by
  obtain ⟨C,hC,B,hB⟩ := cooling_plan PrimeEstimate.result W hδ hG
  refine ⟨C * multiple u,mul_pos hC (multiple_pos u hu),B,fun p hp x hx hh => ?_⟩
  obtain ⟨P⟩ := hB _ (bands u hu hx p) (fun i => hh.trans (cell_left u hu hx i.val))
  refine ⟨{P with cost := fun V => (P.cost V).trans ?_}⟩
  rw [mul_comm _ C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (count_le u hu p hp) hC.le

end Goldbach.Arithmetic.Substitution
end

/-!
# 从带上阶数配额到可冷却的非零系数

阶数依赖有限位、行和共轭。容量计算在未放大的带上进行。
同一组冷却比例适用于整个有限表。
-/
noncomputable section
namespace Goldbach.Arithmetic.Substitution
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone Sensor ProbeCalculus NumberField Finset Real
open Filter NeutralSubstitution
open scoped Classical BigOperators Topology

structure Allowance (K J : Type) [Field K] [NumberField K] where
  span : Band
  ord : Band → J → Gal(K/ℚ) → FinPlace K → ℕ
  active : ∀ D j σ v, 0 < ord D j σ v → v.resPrime ∈ denominators span D

namespace Allowance
variable {K J X : Type} [Field K] [NumberField K]
  (R : Allowance K J) {d : J → ℝ} {u : Factor} {m : ℕ}

def Capacity (d : J → ℝ) (u : Factor) : Prop :=
  ∀ M : ℝ, ∃ B : ℝ, ∀ D : Band, ratio D = u.val → B ≤ D.lo → ∀ j σ,
    d j = 0 ∨ ∃ V : Finset (FinPlace K),
      (∀ v, v ∉ V → R.ord D j σ v = 0) ∧
      D.hi * d j + M ≤ Scalar.available V (R.ord D j σ)

theorem coefficients (hc : R.Capacity d u) :
    ∃ B : ℝ, ∀ D : Band, ratio D = u.val → B ≤ D.lo → ∀ j σ,
      ∃ χ : K, Scalar.Fits (R.ord D j σ) (D.hi * d j) χ := by
  obtain ⟨M,_,hM⟩ := Scalar.exists_scalar K
  obtain ⟨B,hB⟩ := hc M
  refine ⟨B,fun D he hb j σ => ?_⟩
  rcases hB D he hb j σ with hz | ⟨V,hv,ht⟩
  · rw [hz,mul_zero]
    refine ⟨1,one_ne_zero,by simp,fun v => ?_⟩
    rw [map_one]
    exact one_le_exp (mul_nonneg (Nat.cast_nonneg _) (prime_log_pos _).le)
  exact hM V _ _ hv (.inr ht)

theorem bundles (hd : ∀ j, 0 ≤ d j) (hc : R.Capacity d u) :
    ∃ B : ℝ, ∀ {m : ℕ} (D : Fin m → Band),
      (∀ i, ratio (D i) = u.val) → (∀ i, B ≤ (D i).lo) →
      ∃ a : Bundle K d u m, a.D = D ∧
        ∀ r, a.order r = R.ord (D r.1) r.2.1 r.2.2 := by
  obtain ⟨B,hB⟩ := R.coefficients hc
  refine ⟨B,?_⟩
  intro m D hh hb
  choose χ hχ using fun r : Index K J m => hB (D r.1) (hh r.1) (hb r.1) r.2.1 r.2.2
  exact ⟨⟨hd,D,hh,χ,fun r => R.ord (D r.1) r.2.1 r.2.2,hχ⟩,rfl,fun _ => rfl⟩

variable {I : Sector} {A : Env X} [Fintype J] [Finite X] [Nonempty X]
  (Y : Rows K A J I) (T : Test K A) {κ δ : ℝ} (hk : 0 < κ)

def Reads (δ : ℝ) (v : FinPlace K) : Prop :=
  let r := cooling R.span δ v.resPrime
  ∀ (L : ScaledModel v κ) (W : World L.series) x,
    W.Sees (((T + Y.taps Y.t).scale r).read L) x →
    ∀ (D : Band) (j : J) (σ : Gal(K/ℚ)), 0 < R.ord D j σ v →
      L.RealizesProfile W (.full I)
        ((D.scale κ hk).lid 0 (r * Y.t j) (κ * Scalar.capAt v (R.ord D j σ v)))
        (σ • Y.readout x j)

def Good (δ : ℝ) (S : Finset (FinPlace K)) (v : FinPlace K) :=
  v ∉ S ∧ R.Reads Y T hk δ v

variable {S : Finset (FinPlace K)} {C : ℝ} {a : Bundle K d u m}
  (hR : ∀ r, a.order r = R.ord (a.D r.1) r.2.1 r.2.2)
  (P : Plan R.span δ (R.Good Y T hk δ S) a.D C)
include P hR

theorem inactive {v : FinPlace K} (hv : v ∈ S) (r : Index K J m) :
    a.order r v = 0 := by
  rw [hR]
  exact Nat.eq_zero_of_not_pos fun h => (P.hits v _ (R.active _ _ _ _ h)).1.1 hv

theorem supply (v : FinPlace K) : Y.Supply a hk T v (P.scale v) := by
  intro L W x hx r hi
  rw [hR] at hi ⊢
  obtain ⟨⟨_,h⟩,hr⟩ := P.hits v _ (R.active _ _ _ _ hi)
  rw [hr] at hx ⊢
  exact h L W x hx _ _ _ hi

end Allowance

namespace Rows
variable {K J X : Type} [Field K] [NumberField K]
  {I : Sector} {A : Env X} [Fintype J] [Finite X] [Nonempty X]
  (Y : Rows K A J I) (T : Test K A) {κ δ : ℝ} (hk : 0 < κ)
  {C : ℝ} (hC : Y.Conjugates C) (q : Factor) (S : Finset (FinPlace K))

structure Cooling {d : J → ℝ} {u : Factor} {m : ℕ} (a : Bundle K d u m) (B : ℝ) where
  scale : FinPlace K → ℝ
  inactive : ∀ v ∈ S, ∀ i, a.order i v = 0
  range : ∀ v, scale v ∈ Set.Icc (0:ℝ) 1
  cost : ∀ V : Finset (FinPlace K), ∑ v ∈ V, v.place.weight * scale v ≤ B
  receives : ∀ v, Y.Supply a hk T v (scale v)

theorem select (R : Allowance K J) {d : J → ℝ} (hd : ∀ j, 0 ≤ d j)
    {u : Factor} (hu : u.val < 1) (hc : R.Capacity d u) (hδ : 0 < δ)
    (hR : ∀ᶠ v in cofinite, R.Reads Y T hk δ v) :
    ∃ B > (0:ℝ), ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ p : Nat.Primes, L ≤ log p.val ∧
      ∃ (m : ℕ) (a : Bundle K d u m), Covers p a.D ∧
        κ * (Y.family a hk hC).extra q ≤ ε ∧
        Nonempty (Y.Cooling T hk S a (B * log p.val)) := by
  have hg : ∀ᶠ v in cofinite, R.Good Y T hk δ S v :=
    S.finite_toSet.eventually_cofinite_notMem.and hR
  obtain ⟨B,hB,M,hM⟩ := plan u hu R.span hδ hg
  obtain ⟨N,hN⟩ := R.bundles hd hc
  refine ⟨B,hB,fun ε hε L => ?_⟩
  obtain ⟨p,hp⟩ := prime_above (max L 1)
  obtain ⟨hpL,hp1⟩ := max_le_iff.mp hp
  obtain ⟨D,hD⟩ := Y.small (d := d) hk hC q u (count u p) hε
  obtain ⟨x,hx,hxM,hxN,hxD⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop M).and
      ((eventually_ge_atTop N).and (eventually_ge_atTop D)))).exists
  let F := bands u hu hx p
  obtain ⟨a,ha,hr⟩ := hN F (fun i => cell_ratio u hu hx i.val)
    (fun i => hxN.trans (cell_left u hu hx i.val))
  have hf : ∀ r, a.order r = R.ord (a.D r.1) r.2.1 r.2.2 := by rw [ha]; exact hr
  obtain ⟨w⟩ : Nonempty (Plan R.span δ (R.Good Y T hk δ S) a.D (B * log p.val)) := by
    rw [ha]
    exact hM p hp1 hx hxM
  refine ⟨p,hpL,count u p,a,?_,hD a ?_,⟨⟨w.scale,?_,w.range,w.cost,?_⟩⟩⟩
  · rw [ha]; exact covers u hu hx p
  · rw [ha]; exact fun i => hxD.trans (cell_left u hu hx i.val)
  · exact fun _ hv => R.inactive Y T hk hf w hv
  exact R.supply Y T hk hf w

end Rows
end Goldbach.Arithmetic.Substitution
end

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/-
Finite sum argument adapted from NeutralSubstitutionPart01, platform0227.
SHA256 553f0634e0c3b2e6ac28e9f8a4b413dfc9298a4f2ac07851d8356bdc25a3030b.
Uses the local window price port in GBSystem and the verified local jets.
-/

/-!
# 在同一试验中消去辅助素位

原有限集合内的分母阶数为零。集合外按共同的冷却计划控制。
先在每个固定的辅助公比上消除任意误差，最后才让各行减量趋于目标。
-/

noncomputable section
namespace Goldbach.Arithmetic.Substitution.Rows
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone Sensor ProbeCalculus NumberField Finset Real
open Filter NeutralSubstitution
open scoped Classical BigOperators Topology

variable {K J X : Type} [Field K] [NumberField K]
  {I : Sector} {A : Env X} [Fintype J] [Finite X] [Nonempty X]
  (Y : Rows K A J I) (T : Test K A) {κ δ : ℝ} (hk : 0 < κ)
  (q : Factor) (S : Finset (FinPlace K)) (P : PriceSystem K)

theorem covered {u : Factor} (a : Companion.Family K A u κ) :
    ∀ᶠ V : Finset (FinPlace K) in atTop, a.Covered V := by
  unfold Companion.Family.Covered
  refine eventually_all.mpr fun i => ?_
  have h : ∀ᶠ v : FinPlace K in cofinite, v.abv (a.win i).d = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one (by exact_mod_cast (a.win i).ne))
  filter_upwards [eventually_ge_atTop (eventually_cofinite.mp h).toFinset] with V hV
  exact fun v hv => of_not_not fun hn =>
    hv (hV ((eventually_cofinite.mp h).mem_toFinset.mpr hn))

theorem remove_error (c : ℝ) {x y : ℝ} (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε * c) : x ≤ y :=
  le_of_forall_pos_le_add fun _ ha => by
    simpa [div_mul_cancel₀ _ hc.ne'] using h _ (div_pos ha hc)

variable [Profiles] [IsGalois ℚ K]

include hk in
set_option maxHeartbeats 1700000 in
theorem transfer (hT : T.Pure) (ht : ∀ j, 0 ≤ Y.t j)
    (R : Allowance K J) {d : J → ℝ} (hd : ∀ j, 0 ≤ d j)
    {u : Factor} (hu : u.val < 1) (hc : R.Capacity d u)
    (hδ : 0 < δ) (hR : ∀ᶠ v in cofinite, R.Reads Y T hk δ v)
    {fee : ℝ}
    (hpay : ∀ (a : Companion.Family K A u κ) (V : Finset (FinPlace K)), a.Covered V →
      Glass.difference (T + a.top) (T + a.bottom) V P κ ≤ fee + κ * a.extra q) :
    Glass.difference (T + Y.taps Y.t) (T + Y.taps (Y.t-d)) S P κ ≤ fee := by
  obtain ⟨C,hC⟩ := Y.conjugates
  obtain ⟨B,hB,choose⟩ := Y.select T hk hC q S R hd hu hc hδ hR
  let n (v : FinPlace K) := v.place.weight
  have hn : ∀ v, 0 ≤ n v := fun v => v.place.weight_pos.le
  refine remove_error _ (charge_pos n hn S ∅ hB.le) fun ε hε => ?_
  obtain ⟨L,hL⟩ := Y.gap (d := d) (u := u) hk hC P T ht hε
  obtain ⟨p,hp,m,a,hcover,ha,⟨r⟩⟩ := choose ε hε (max L 1)
  obtain ⟨hpr,hp1⟩ := max_le_iff.mp hp
  let E := Y.family a hk hC
  obtain ⟨V,hv,hsv⟩ := ((covered E).and (eventually_ge_atTop S)).exists
  have hprice := hpay E V hv
  have hbot := Y.bottom a hk hC P T
  have hpf :
      ∑ v ∈ V, n v * (P.C.cost (T + E.top) - (P.W v κ).cost (T + E.top)) ≤
        P.C.cost (T + Y.taps (Y.t-d)) - P.C.cost (T + E.top) + fee + ε := by
    change P.C.cost (T + E.bottom) ≤ _ at hbot
    change κ * E.extra q ≤ ε at ha
    unfold Glass.difference at hprice
    dsimp only [n]
    linarith only [hprice,hbot,ha]
  have hs := balance n hn (S := S) (H := ∅) (V := V) (by simp) hsv (empty_subset _)
    (w := fun v => (P.W v κ).cost (T + E.top))
    (wf := fun v => (P.W v κ).cost (T + Y.taps Y.t)) (w0 := fun _ => 0)
    hε hp1 (hL p hpr a hcover) hpf
    (fun v hx => Y.plain a hk hC P T (r.inactive v hx))
    (fun _ hx => (notMem_empty _ hx).elim) (fun v => (r.range v).1) r.cost
    (fun v _ _ => Y.cooled a hk hC P T hT (r.range v) (r.receives v))
  rw [sum_empty,add_zero] at hs
  rw [Glass.difference,sub_le_iff_le_add]
  exact hs.trans_eq (by ring)

def reduce (d : J → ℝ) (l : ℝ) : J → ℝ := fun j => l * d j

theorem continuous (d : J → ℝ) :
    Continuous (fun l => P.C.cost (T + Y.taps (Y.t - reduce d l))) := by
  refine P.C_transfer.continuous_cost fun x y t _ =>
    (Test.Mix.refl T t).add (Test.Mix.sum fun j _ => Test.Mix.run ?_)
  exact le_of_eq (by simp only [Pi.sub_apply,reduce]; ring)

include hk in
set_option maxHeartbeats 1300000 in
theorem limit (hT : T.Pure) (ht : ∀ j, 0 ≤ Y.t j)
    (R : Allowance K J) {d : J → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hδ : 0 < δ) (hR : ∀ᶠ v in cofinite, R.Reads Y T hk δ v)
    (hc : ∀ᶠ l in 𝓝[<] (1:ℝ), ∃ u : Factor, q.val < u.val ∧ u.val < 1 ∧
      R.Capacity (reduce d l) u)
    {fee : ℝ}
    (hpay : ∀ (u : Factor), q.val < u.val → u.val < 1 →
      ∀ (a : Companion.Family K A u κ) (V : Finset (FinPlace K)), a.Covered V →
      Glass.difference (T + a.top) (T + a.bottom) V P κ ≤ fee + κ * a.extra q) :
    Glass.difference (T + Y.taps Y.t) (T + Y.taps (Y.t-d)) S P κ ≤ fee := by
  have h := ((Y.continuous T P d).continuousWithinAt
    (x := 1) (s := Set.Iio 1)).tendsto
  have he : reduce d 1 = d := by funext j; simp [reduce]
  rw [he] at h
  let total := ∑ v ∈ S, v.place.weight * (P.C.cost (T + Y.taps Y.t) -
    (P.W v κ).cost (T + Y.taps Y.t))
  unfold Glass.difference
  apply le_of_tendsto (tendsto_const_nhds (x := total) |>.sub (h.sub_const _))
  filter_upwards [hc,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with l hl hpos
  obtain ⟨u,hqu,hu,hcap⟩ := hl
  have hl' : 0 < l := hpos
  exact Y.transfer T hk q S P hT ht R (fun j => mul_nonneg hl'.le (hd j)) hu
    hcap hδ hR (hpay u hqu hu)

end Goldbach.Arithmetic.Substitution.Rows
end
end FileGBCoolPrice

section FileGBCap
/-!
# 每个标记带的实际有限位配额

含整段 D 的条件为 D.hi/I.hi < p ≤ D.lo/I.lo。
从一开始排除判别式绝对值以内的素数。
输入标记 g 到目标共轭 σ 需要的群元是 σ*g⁻¹。
-/

noncomputable section
namespace Goldbach.Arithmetic.Substitution.Local
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Quotient.Window
open NumberField Finset Jets NeutralSubstitution Sensor Filter Real
open scoped Classical BigOperators Topology

variable {K : Type} [Field K] [NumberField K]
  (I D : Band) (g σ : Gal(K/ℚ))

def cutoff (K : Type) [Field K] [NumberField K] := (NumberField.discr K).natAbs

def block (K : Type) [Field K] [NumberField K] :=
  (Finset.Iic ⌊D.lo/I.lo⌋₊).filter fun p => p.Prime ∧ cutoff K < p ∧ D.hi/I.hi < (p:ℝ)

theorem mem (p : Nat.Primes) :
    p.val ∈ block I D K ↔ cutoff K < p.val ∧ p ∈ denominators I D := by
  rw [block,mem_filter,mem_Iic,Nat.le_floor_iff (div_pos D.pos I.pos).le,
    mem_denominators,div_lt_iff₀ I.hi_pos,le_div_iff₀ I.pos]
  exact ⟨fun h => ⟨h.2.2.1,h.1,h.2.2.2⟩,fun h => ⟨h.2.1,p.property,h.1,h.2.2⟩⟩

theorem free {p : ℕ} (hp : cutoff K < p) : ¬ (p:ℤ) ∣ NumberField.discr K := by
  rw [Int.natCast_dvd]
  exact fun h => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) h)

def target := σ * g⁻¹

def part (v : FinPlace K) : ℕ :=
  if v.resPrime.val ∈ block I D K ∧ frob v = target g σ then 1 else 0

theorem pos (v : FinPlace K) :
    0 < part I D g σ v ↔ cutoff K < v.resPrime.val ∧
      v.resPrime ∈ denominators I D ∧ frob v * g = σ := by
  have indicator (Q : Prop) [Decidable Q] : (0 < if Q then (1:ℕ) else 0) ↔ Q := by
    by_cases h : Q <;> simp [h]
  rw [part,indicator,mem,target,eq_mul_inv_iff_mul_eq,and_assoc]

theorem off {v : FinPlace K} (hv : v ∉ Period.Book.above K (block I D K)) :
    part I D g σ v = 0 :=
  ite_eq_right (fun h => hv (Period.Book.above_iff.mpr h.1))

variable [IsGalois ℚ K]

theorem label {v : FinPlace K} {z : Gal(K/ℚ)} (hu : ¬ (v.resPrime.val:ℤ) ∣ NumberField.discr K)
    (he : IsArithFrobAt ℤ z v.asIdeal) : frob v = z := by
  apply (Prism.branchEquiv (Prism.atPlace v)).injective
  apply Fontaine.unram_ext (Prism.unit_place v hu)
  intro x
  rw [Prism.branchEquiv_apply,Prism.branchEquiv_apply]
  have hz : ‖Prism.atPlace v (frob v x) - (Prism.atPlace v x)^v.resPrime.val‖ < 1 := by
    rw [← map_pow,← map_sub,Prism.norm_atPlace]
    exact frob_spec v x
  refine Prism.residue_join hz ?_
  rw [norm_sub_rev]
  exact Prism.residue_place v he x

theorem one_prime (p : ℕ) (hp : p ∈ block I D K) :
    ∑ v ∈ pPlaces K p, v.place.weight * Scalar.capAt v (part I D g σ v) =
      log p * primeShare K (target g σ) p := by
  obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp hp
  let f := fun z : Gal(K/ℚ) => if z = target g σ then log p else 0
  have he := Shares.weighted (K := K) ⟨p,h₁⟩ (free h₂) f
    (fun v => Scalar.capAt v (part I D g σ v))
  have hcalc : ∀ (v : FinPlace K), v.resPrime = (⟨p,h₁⟩ : Nat.Primes) →
      ∀ z, IsArithFrobAt ℤ z v.asIdeal → f z = Scalar.capAt v (part I D g σ v) := by
    intro v hv z hz
    have hv' : v.resPrime.val = p := congrArg Subtype.val hv
    have ht := label (free (K := K) (p := v.resPrime.val) (by rwa [hv'])) hz
    by_cases h : z = target g σ <;> simp [f,Scalar.capAt,part,hv',hp,ht,h]
  rw [← he hcalc]
  simp [f,mul_ite,mul_comm]

theorem local_sum :
    Scalar.available (Period.Book.above K (block I D K)) (part I D g σ) =
      Primes.interval K (cutoff K) (target g σ) (D.hi/I.hi) (D.lo/I.lo) := by
  rw [Scalar.available,Period.Book.fibers]
  exact sum_congr rfl fun p hp => one_prime I D g σ p hp

theorem extend {V : Finset (FinPlace K)} (h : Period.Book.above K (block I D K) ⊆ V) :
    Scalar.available V (part I D g σ) =
      Primes.interval K (cutoff K) (target g σ) (D.hi/I.hi) (D.lo/I.lo) := by
  rw [← local_sum]
  symm
  exact sum_subset h fun v _ hv => by simp [off I D g σ hv,Scalar.capAt]

end Goldbach.Arithmetic.Substitution.Local
end

/-!
# 有限个标记带的共同配额

以 D 的右端 x 作归一化。对公比 u 的每一段 I，
一次素数计数的伸缩端点是 x/I.hi 和 u*x/I.lo。
-/
noncomputable section
namespace Goldbach.Arithmetic.Substitution
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic NumberField Finset WindowPrice Sensor NeutralSubstitution Filter Real
open scoped Classical BigOperators Topology

structure Strips (K : Type) [Field K] [NumberField K] (E J : Type) where
  span : Band
  I : E → Band
  inside : ∀ e, I e ≤ span
  label : E → Gal(K/ℚ)
  degree : J → E → ℕ

namespace Strips

variable {K E J : Type} [Field K] [NumberField K] [Fintype E]
  (R : Strips K E J) (D : Band) (j : J) (σ : Gal(K/ℚ))

def units (v : FinPlace K) (e : E) :=
  R.degree j e * Local.part (R.I e) D (R.label e) σ v

def ord (v : FinPlace K) := ∑ e, R.units D j σ v e

theorem active {v : FinPlace K} {e : E} (h : 0 < R.units D j σ v e) :
    0 < R.degree j e ∧ v.resPrime ∈ denominators (R.I e) D ∧
      frob v * R.label e = σ := by
  unfold units at h
  have hp := Nat.pos_of_mul_pos_right h
  have hh := Nat.pos_of_mul_pos_left h
  have hm := (Local.pos _ _ _ _ _).mp hh
  exact ⟨hp,hm.2⟩

theorem positive {v : FinPlace K} (h : 0 < R.ord D j σ v) :
    ∃ e, 0 < R.degree j e ∧ v.resPrime ∈ denominators (R.I e) D ∧
      frob v * R.label e = σ := by
  by_contra hn
  have he : R.ord D j σ v = 0 :=
    sum_eq_zero fun i _ => Nat.eq_zero_of_not_pos fun hi =>
      hn ⟨i,R.active D j σ hi⟩
  exact h.ne' he

def allowance : Allowance K J where
  span := R.span
  ord := R.ord
  active D j σ v h := by
    obtain ⟨i,_,hi,_⟩ := R.positive D j σ h
    obtain ⟨hl,hr⟩ := mem_denominators.mp hi
    obtain ⟨ha,hb⟩ := Band.le_iff.mp (R.inside i)
    have hv := (prime_pos v.resPrime).le
    exact mem_denominators.mpr
      ⟨(mul_le_mul_of_nonneg_left ha hv).trans hl,hr.trans_le
        (mul_le_mul_of_nonneg_left hb hv)⟩

def places := univ.biUnion fun e => Period.Book.above K (Local.block (R.I e) D K)

theorem covers (e : E) : Period.Book.above K (Local.block (R.I e) D K) ⊆ R.places D :=
  fun _ hv => mem_biUnion.mpr ⟨e,mem_univ _,hv⟩

theorem outside (v : FinPlace K) (hv : v ∉ R.places D) : R.ord D j σ v = 0 := by
  refine sum_eq_zero fun i _ => ?_
  unfold units
  rw [Local.off _ _ _ _ (fun h => hv (R.covers D i h)),mul_zero]

def sumAt [IsGalois ℚ K] (u x : ℝ) :=
  ∑ e, (R.degree j e:ℝ) *
    Primes.interval K (Local.cutoff K) (Local.target (R.label e) σ)
      (1/(R.I e).hi*x) (u/(R.I e).lo*x)

def density (u : ℝ) :=
  ∑ e, (R.degree j e:ℝ) *
    ((u/(R.I e).lo - 1/(R.I e).hi) / Fintype.card Gal(K/ℚ))

theorem density_continuous : Continuous (R.density j) := by
  unfold density
  fun_prop

theorem density_eq :
    R.density j 1 = (∑ e, (R.degree j e:ℝ) * (R.I e).width) /
      Fintype.card Gal(K/ℚ) := by
  simp only [density,Band.width,mul_div_assoc,sum_div]

variable [IsGalois ℚ K]

set_option maxHeartbeats 1150000 in
theorem available {u : ℝ} (hu : ratio D = u) :
    Scalar.available (R.places D) (R.ord D j σ) = R.sumAt j σ u D.hi := by
  have he (v : FinPlace K) :
      v.place.weight * Scalar.capAt v (R.ord D j σ v) =
        ∑ e, (R.degree j e:ℝ) * (v.place.weight *
          Scalar.capAt v (Local.part (R.I e) D (R.label e) σ v)) := by
    simp only [Scalar.capAt,ord,units,Nat.cast_sum,Nat.cast_mul,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [Scalar.available,sumAt]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  have hs := Local.extend (R.I i) D (R.label i) σ (R.covers D i)
  change (R.degree j i:ℝ) * Scalar.available (R.places D)
    (Local.part (R.I i) D (R.label i) σ) = _
  have hr := (div_eq_iff D.hi_pos.ne').mp hu
  rw [hs,show 1 / (R.I i).hi * D.hi = D.hi / (R.I i).hi by ring,
    show u / (R.I i).lo * D.hi = D.lo / (R.I i).lo by rw [hr]; ring]

theorem normalized {u : ℝ} (hu : ∀ i, ratio (R.I i) < u) :
    Tendsto (fun x => R.sumAt j σ u x / x) atTop (𝓝 (R.density j u)) := by
  simp only [sumAt,density,sum_div]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h : 1/(R.I i).hi ≤ u/(R.I i).lo := by
    rw [div_le_div_iff₀ (R.I i).hi_pos (R.I i).pos,one_mul]
    exact (div_lt_iff₀ (R.I i).hi_pos).mp (hu i) |>.le
  simp only [mul_div_assoc]
  exact (Primes.primes_interval K (Local.cutoff K) (Local.target (R.label i) σ)
    (one_div_pos.mpr (R.I i).hi_pos) h).const_mul _

variable [Fintype J]

theorem capacity {u : Factor} (hu : ∀ i, ratio (R.I i) < u.val)
    {d : J → ℝ} (hd : ∀ j, d j = 0 ∨ d j < R.density j u.val) :
    R.allowance.Capacity d u := by
  intro M
  have he : ∀ᶠ x : ℝ in atTop, ∀ j σ,
      d j = 0 ∨ x*d j + M ≤ R.sumAt j σ u.val x := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun σ => ?_
    rcases hd j with h | h
    · exact .of_forall fun _ => Or.inl h
    have h₁ : Tendsto (fun x : ℝ => d j + M/x) atTop (𝓝 (d j)) := by
      simpa only [add_zero,id_eq] using (tendsto_const_nhds (x := d j)).add
        ((tendsto_const_nhds (x := M)).div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
    filter_upwards [eventually_gt_atTop (0:ℝ),
      h₁.eventually_lt (R.normalized j σ hu) h] with x hx hh
    right
    rw [← div_le_div_iff_of_pos_right hx,add_div,mul_comm x, mul_div_cancel_right₀ _ hx.ne']
    exact hh.le
  obtain ⟨B,hB⟩ := eventually_atTop.mp he
  refine ⟨B,fun D hD hb j σ => ?_⟩
  rcases hB D.hi (hb.trans D.lt.le) j σ with hz | hz
  · exact Or.inl hz
  exact Or.inr ⟨R.places D,R.outside D j σ,hz.trans_eq (R.available D j σ hD).symm⟩

theorem attainable (q : Factor) (hq : q.val < 1) {d : J → ℝ}
    (hd : ∀ j, 0 ≤ d j) (h : ∀ j, d j ≤ R.density j 1) :
    ∀ᶠ l in 𝓝[<] (1:ℝ), ∃ u : Factor, q.val < u.val ∧ u.val < 1 ∧
      R.allowance.Capacity (Rows.reduce d l) u := by
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl' : l < 1 := hl
  have he : ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ j,
      Rows.reduce d l j = 0 ∨ Rows.reduce d l j < R.density j t := by
    refine eventually_all.mpr fun j => ?_
    rcases (hd j).eq_or_lt with hz | hz
    · exact .of_forall fun _ => Or.inl (by simp [Rows.reduce,← hz])
    have h₀ : Rows.reduce d l j < R.density j 1 :=
      (mul_lt_of_lt_one_left hz hl').trans_le (h j)
    have ht : Tendsto (R.density j) (𝓝[<] (1:ℝ)) (𝓝 (R.density j 1)) :=
      (R.density_continuous j).continuousWithinAt
    exact (ht.eventually (lt_mem_nhds h₀)).mono fun _ hx => Or.inr hx
  have hi : ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ i, ratio (R.I i) < t :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (ratio_lt _))
  have hh : ∀ᶠ t in 𝓝[<] (1:ℝ), q.val < t := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hq)
  have hs : ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  obtain ⟨t,ht,hi,ht₀,ht'⟩ := (he.and (hi.and (hh.and hs))).exists
  exact ⟨⟨t,q.property.trans ht₀⟩,ht₀,ht',R.capacity (u := ⟨t,q.property.trans ht₀⟩) hi ht⟩

end Strips
end Goldbach.Arithmetic.Substitution
end

/-!
# 已切分的真实行阶数

将一个底层网格固定一次，对每个标签、每个非空小格取原行在左端点的阶数。
对全部行复用同一网格。一个素位和目标共轭至多命中一个正阶小格。
-/
noncomputable section
namespace Goldbach.Arithmetic.Substitution.Strips
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open NumberField Finset Jets NeutralSubstitution Sensor WindowPrice Filter
open scoped Classical BigOperators Topology

variable {K E D J : Type} [Field K] [NumberField K]
  {p : Nat.Primes} {N : ℕ}

def Apart (R : Strips K E J) := ∀ i k, R.label i = R.label k →
  ∀ x, x ∈ R.I i → x ∈ R.I k → i = k

variable [Fintype E] (R : Strips K E J) {F : Band} {j : J}
  {σ : Gal(K/ℚ)} {v : FinPlace K}

theorem occurrence (ha : R.Apart) (hh : 0 < R.ord F j σ v) :
    ∃ i, v.resPrime ∈ denominators (R.I i) F ∧ frob v * R.label i = σ ∧
      R.ord F j σ v = R.degree j i := by
  obtain ⟨i,_,hp,he⟩ := R.positive F j σ hh
  have hm {k} (h : v.resPrime ∈ denominators (R.I k) F) :
      F.lo / v.resPrime.val ∈ R.I k :=
    (Band.mem_scale _ _ (prime_pos _)).mp (denominators_band h F.lo_mem)
  refine ⟨i,hp,he,?_⟩
  have ht : ∀ k, k ≠ i → R.units F j σ v k = 0 := by
    intro k hk
    apply Nat.eq_zero_of_not_pos
    intro hx
    obtain ⟨_,hb,hc⟩ := R.active F j σ hx
    exact hk (ha k i (mul_left_cancel (hc.trans he.symm)) _ (hm hb) (hm hp))
  have hs := sum_eq_single_of_mem i (mem_univ i)
    (f := R.units F j σ v) (fun k _ h => ht k h)
  have hz : 0 < R.units F j σ v i := hh.trans_eq hs
  refine hs.trans ?_
  unfold units at hz ⊢
  unfold Local.part at hz ⊢
  by_cases hx : v.resPrime.val ∈ Local.block (R.I i) F K ∧
      frob v = Local.target (R.label i) σ
  · rw [if_pos hx,mul_one]
  rw [if_neg hx,mul_zero] at hz
  exact False.elim (lt_irrefl _ hz)

def envelope (M : Mesh p N D) : Band :=
  ⟨M.whole.lo,M.upper+M.whole.hi,M.whole.pos,
    M.whole.lt.trans_le (le_add_of_nonneg_left
      (mul_nonneg (factor_pos _ _).le M.whole.pos.le))⟩

theorem contains (M : Mesh p N D) (s : Fin N) (d : D) :
    M.slab s d ≤ envelope M := by
  intro x hx
  obtain ⟨hl,hh⟩ := M.slab_in s d hx
  have hs : factor p (s.val+1) ≤ factor p N :=
    pow_le_pow_right₀ (prime_gt p).le s.isLt
  refine ⟨(le_mul_of_one_le_left M.whole.pos.le (one_le_pow₀ (prime_gt p).le)).trans hl,?_⟩
  exact hh.trans_le ((mul_le_mul_of_nonneg_right hs M.whole.pos.le).trans
    (le_add_of_nonneg_right M.whole.hi_pos.le))

abbrev Location (K D : Type) [Field K] [NumberField K] (N : ℕ) :=
  D × Fin N × Gal(K/ℚ)

variable (s : E → Period.Band Gal(K/ℚ)) (M : Mesh p N D)
  (a : J → E → ℕ)

def onGrid : Strips K (Location K D N) J where
  span := envelope M
  I i := M.slab i.2.1 i.1
  inside i := contains M _ _
  label i := i.2.2
  degree j i := counts s (a j) i.2.2 (M.slab i.2.1 i.1).lo

theorem apart : (onGrid s M a).Apart := by
  rintro ⟨d,k,g⟩ ⟨e,l,t⟩ h x hx hy
  change g = t at h
  have he : (k,d) = (l,e) := by
    by_contra hn
    exact Set.disjoint_left.mp (M.slabs_sep (k,d) (l,e) hn) hx hy
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  cases h
  rfl

theorem mark (j : J) (d : D) (k : Fin N) (g : Gal(K/ℚ)) :
    (onGrid s M a).degree j (d,k,g) = marks s M (a j) d (toLex (k,g)) := by
  change counts s (a j) g (M.slab k d).lo = _
  unfold counts marks Mesh.orders Mesh.active
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (s i).tag = g <;> simp [h]

variable [Fintype D]

theorem moment (hm : onMesh s M) (j : J) :
    (∑ i, ((onGrid s M a).degree j i : ℝ) * ((onGrid s M a).I i).width) =
      depth (withOrders s (a j)) := by
  have ht := M.moment (fun e => (s e).lo) (fun e => (s e).hi)
    (fun e => (s e).tag) (a j) (fun k d => (M.band d).width / factor p k.val)
  unfold onMesh at hm
  have hx i := hm.weight i (s i).ordered
  simp_rw [hx] at ht
  refine Eq.trans ?_ ht
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun g _ => ?_
  rw [mark]
  exact congrArg (((marks s M (a j) d (toLex (k,g))):ℝ) * ·) (M.slab_width k d)

theorem depth_eq (hm : onMesh s M) (j : J) :
    (onGrid s M a).density j 1 = depth (withOrders s (a j)) / Fintype.card Gal(K/ℚ) := by
  rw [density_eq,moment s M a hm]

theorem take [IsGalois ℚ K] [Fintype J] (hm : onMesh s M) (q : Factor)
    (hq : q.val < 1) {d : J → ℝ} (hd : ∀ j, 0 ≤ d j)
    (h : ∀ j, d j ≤ depth (withOrders s (a j)) / Fintype.card Gal(K/ℚ)) :
    ∀ᶠ l in 𝓝[<] (1:ℝ), ∃ u : Factor, q.val < u.val ∧ u.val < 1 ∧
      (onGrid s M a).allowance.Capacity (Rows.reduce d l) u := by
  refine (onGrid s M a).attainable q hq hd fun j => ?_
  rw [depth_eq s M a hm]
  exact h j

end Goldbach.Arithmetic.Substitution.Strips
end

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/-
Generalization of sections of JetBoundsPart03, platform0227.
SHA256 565efcc77f76d362debb761cb64b2e86152e65ae3acc9230c7c05552b9e076b7.
Allows any order supplied by the finite tree in a sufficiently large frame.
-/


/-!
# 任意有限阶的换位

给目标窗单独选择阶数和能量同时足够的帧。读入整棵树的同一槽位，
使用冷却后的阶数估计完成一次 Frobenius 换位。
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {c : Cut} {f : ℝ → ℝ}

theorem frame_high (n : ℕ) (av : Available v P) (L : ScaledModel v κ) (hk : 0 < κ) (hf : Window 0 f) :
    ∃ (b : Budget v.resPrime) (T : Frame L.series P b) (g : Strip b),
      Ready T ∧ 1 ≤ b.shifts ∧ 2*n ≤ b.n ∧ ∀ r, 0 < r → g r = f (freq v κ 1 * r) := by
  have w := hf.dilate (freq_pos (v := v) (m := 1) hk)
  obtain ⟨M, hM⟩ := w.bdd
  obtain ⟨_, u, hp, hu, high⟩ := w.band.compactRange
  obtain ⟨b, T, hr, he, hs, hn⟩ := available av L hk (u*M) 1 (2*n)
  refine ⟨b, T, Strip.clip b _ w, hr, hs, hn, fun r h => Strip.clip_of_low h ?_⟩
  by_cases hn : f (freq v κ 1 * r) = 0
  · rw [hn, mul_zero]
    exact b.pos.le
  exact (mul_le_mul (high ⟨h, hn⟩).2 (hM _ h) (w.le h) (hp.trans hu).le).trans he

variable [IsGalois ℚ K]

namespace Frame

variable (T)

theorem twist_high (hu : v.abv (NumberField.discr K) = 1) (hs : 1 ≤ b.shifts)
    (I : Sector) (τ : Gal(K/ℚ)) {j : ℕ} (hj : 2*j ≤ b.n) {g : Strip b}
    (low : g.Low (j * threshold v.resPrime 1)) :
    T.jet I (1,emb v (twist v τ)) 1 g ≤ T.jet I (0,emb v τ) j g := by
  let s : Slot v.resPrime K := (1,emb v (twist v τ))
  let t : Slot v.resPrime K := (0,emb v τ)
  have hw : P.w s (P.eta t) = threshold v.resPrime 1 := by
    have he : ‖P.ev s (P.eta t)‖ = ‖(v.resPrime.val : ℂ_[v.resPrime])‖ :=
      P.contact_frob ((discr_norm v).trans hu) 0 _ _ (twist_spec v τ)
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]
    rfl
  have hn : P.ev s (P.eta t ^ j) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (P.ev_eta_ne (by simp [s, t]))
  change T.jet I s 1 g ≤ T.jet I t j g
  rw [T.high_kernel I (s := t) (Nat.zero_le _) hj]
  refine T.C.le_ker.mpr ⟨T.jet_le _ _ _ _, ?_⟩
  rw [T.one_scalar I (s := s) hs hn, P.w_pow, hw, Strip.tilt_eq_bot low, jet_bot]

end Frame

def Backed (L : ScaledModel v κ) (W : World L.series) (G : Gal(K/ℚ)) (c : Cut)
    (I : Band) (n : ℕ) (t : ℝ) (x : W.Val (fun _ => 𝓞 K)) : Prop :=
  ∃ m : ℕ, ∀ {P : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series P b},
    Ready T → 2*m ≤ b.n → ∀ {q : Strip b}, q.Wants (freq v κ 0) I t →
      W.Supplies c (T.jet c.J (0,Prism.branchEquiv (Prism.atPlace v) G) n q) (T.push W x)

theorem Branches.backed {G : Gal(K/ℚ)} {I : Band} {n : ℕ} {t : ℝ}
    (h : Branches L W G c I n t x) : Backed L W G c I n t x :=
  ⟨n,fun hr hn _ hq => Branches.supplies hr (Nat.zero_le _) h hn hq⟩

theorem Backed.exchange (hk : 0 < κ) (hu : v.abv (NumberField.discr K) = 1)
    (hf : Window 0 f) {G : Gal(K/ℚ)} {I : Band} {n : ℕ} {a t : ℝ}
    (ha : 0 ≤ a) (ht : a ≤ t)
    (low : ∀ r, 0 < r → r * (f r - a) ≤ κ * (n * Real.log v.resPrime.val))
    (le : ∀ r, 0 < r → f (v.resPrime.val * r) ≤ I.up a t r)
    (hx : Backed L W G c I n t x) (basal : W.HasTapMod c a 0 x) :
    L.RealizesProfile W c f ((frob v * G) • x) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  obtain ⟨P, av⟩ := all_places K
  obtain ⟨m,hm⟩ := hx
  obtain ⟨b, T, g, h, hs, hj, hg⟩ := frame_high (n+m) (av v) L hk hf
  have hn : 2*n ≤ b.n := by omega
  have gl (r) (hr : 0 < r) : g r ≤ I.up a t (κ*r) := by
    rw [hg r hr, ← freq_step, freq_zero]
    exact le _ (mul_pos hk hr)
  let D := I.scale _ (inv_pos.mpr hk)
  have d (r) : r ∈ D ↔ κ*r ∈ I := by
    rw [Band.mem_scale, div_inv_eq_mul, mul_comm]
  have hw : (g.cut D).Wants (freq v κ 0) I t := by
    rw [freq_zero]
    refine ⟨fun r hr => ?_, fun r _ hd => g.cut_on D (mt (d r).mp hd)⟩
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
      exact (gl r hr).trans_eq (by rw [I.up_of_mem _ _ ((d r).mp hd), max_eq_right ht])
    · rw [g.cut_on D hd]
      exact ha.trans ht
  have eq : (g.cut D).cool a = g.cool a := by
    refine Strip.ext_pos fun r hr => ?_
    rw [Strip.cool_apply _ ha, Strip.cool_apply _ ha]
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
    · have := gl r hr
      rw [I.up_of_notMem _ _ (mt (d r).mpr hd)] at this
      rw [max_eq_left (sub_nonpos.mpr this), g.cut_on D hd, max_eq_left (sub_nonpos.mpr ha)]
  have hjet := hm h (by omega) hw
  rw [Prism.same_emb] at hjet
  rw [show frob v * G = (twist v G⁻¹)⁻¹ by simp [twist],
    h.realizesProfile_iff hs _ hf hg]
  refine ⟨basal.typed, basal.floor, supply_of_cool ha basal hjet ?_⟩
  rw [T.jet_cool _ _ _ _ ha, T.jet_cool _ _ _ _ ha, eq]
  refine T.twist_high hu hs _ _ hn ?_
  intro r hr
  rw [g.cool_apply ha, mul_max_of_nonneg _ _ hr.le, mul_zero]
  refine max_le (mul_nonneg (Nat.cast_nonneg _) (threshold_pos ..).le) ?_
  rw [hg _ hr, threshold, pow_one, ← mul_div_assoc]
  exact step_threshold hk (low _ (mul_pos (freq_pos hk) hr))

end OAI.NumberTheory.Beal.Jets
end

/-!
# 同一个降温比例下的真实换位

格子的频率按 κ 放大，阶数不变。温度只作用在高度上。
任一带 D 上多余的 n log p / u 在同一个正的余量内支付。
-/
noncomputable section
namespace Goldbach.Arithmetic.Substitution
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone Filter NumberField Jets Profile
open NeutralSubstitution Real
open scoped Classical

variable {K E J X : Type} [Field K] [NumberField K]
  {v : FinPlace K} {D I H : Band} {a κ γ δ : ℝ} {n : ℕ}

theorem cap_nonneg (v : FinPlace K) (n : ℕ) : 0 ≤ Scalar.capAt v n :=
  mul_nonneg (Nat.cast_nonneg _) (prime_log_pos _).le

theorem cap_low (hk : 0 < κ) (ha : 0 ≤ a) (D : Band) (v : FinPlace K)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    r * (D.lid 0 a (κ * Scalar.capAt v n) r - a) ≤ κ * Scalar.capAt v n := by
  have hc := mul_nonneg hk.le (cap_nonneg v n)
  by_cases hm : r ∈ D
  · rw [D.lid_of_mem _ _ _ hm,max_eq_right (add_nonneg ha (div_nonneg hc hr.le)),add_sub_cancel_left,
      mul_div_cancel₀ _ hr.ne']
  rw [D.lid_of_notMem _ _ _ hm]
  exact (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr ha)).trans hc

theorem cap_slack (hδ : 0 < δ) (hp : v.resPrime ∈ denominators H D)
    (hn : (n:ℝ) * δ ≤ 2 * γ) {u : ℝ} (hu : u ∈ D) :
    Scalar.capAt v n / u ≤ cooling H δ v.resPrime * γ := by
  have h := mul_le_mul_of_nonneg_left (cooling_budget hδ hp hu) (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  have h' := mul_le_mul_of_nonneg_left hn (cooling_pos (I := H) (p := v.resPrime) hδ).le
  unfold Scalar.capAt
  rw [div_eq_mul_inv] at h ⊢
  linarith only [h,h']

theorem cap_high (hk : 0 < κ) (ha : 0 ≤ a) (hδ : 0 < δ)
    (hp : v.resPrime ∈ denominators H D) (hi : v.resPrime ∈ denominators I D)
    (hn : (n:ℝ) * δ ≤ 2 * γ) {r : ℝ} (hr : 0 < r) :
    (D.scale κ hk).lid 0 (cooling H δ v.resPrime * a) (κ * Scalar.capAt v n)
        (v.resPrime.val * r) ≤
      (I.scale κ hk).up (cooling H δ v.resPrime * a) (cooling H δ v.resPrime * (a+γ)) r := by
  by_cases hm : (v.resPrime.val:ℝ)*r ∈ D.scale κ hk
  · have hd := (Band.mem_scale _ _ hk).mp hm
    have hx : (v.resPrime.val:ℝ)*r/κ ∈ I.scale _ (prime_pos v.resPrime) :=
      denominators_band hi hd
    rw [mul_div_assoc] at hx
    have hy := (Band.mem_scale I κ hk).mpr
      ((Band.mul_mem_scale I _ (prime_pos v.resPrime)).mp hx)
    have hb := cap_slack hδ hp hn hd
    rw [div_div_eq_mul_div] at hb
    rw [Band.lid_of_mem _ _ _ _ hm,Band.up_of_mem _ _ _ hy]
    refine max_le_max (mul_nonneg (cooling_pos hδ).le ha) ?_
    rw [mul_add,mul_comm κ]
    exact add_le_add le_rfl hb
  rw [Band.lid_of_notMem _ _ _ _ hm]
  have ht : 0 ≤ cooling H δ v.resPrime * a := mul_nonneg (cooling_pos hδ).le ha
  by_cases hx : r ∈ I.scale κ hk
  · rw [Band.up_of_mem _ _ _ hx]
    exact ht.trans (le_max_left ..)
  rwa [Band.up_of_notMem _ _ _ hx]

namespace Strips

variable [Fintype E] [Fintype J] (R : Strips K E J)

theorem choose_delta (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j i, (R.degree j i : ℝ) * δ ≤ 2 * γ := by
  obtain ⟨m,hm⟩ := (Set.finite_range fun p : J × E => (R.degree p.1 p.2:ℝ)).bddAbove
  let b := max 1 m
  have hb : 0 < b := lt_max_of_lt_left one_pos
  refine ⟨2*γ/b,by positivity,fun j i => ?_⟩
  have hi : (R.degree j i:ℝ) ≤ b := (hm ⟨(j,i),rfl⟩).trans (le_max_right ..)
  exact (mul_le_mul_of_nonneg_right hi (div_nonneg (by positivity : 0 ≤ 2*γ) hb.le)).trans_eq
    (mul_div_cancel₀ _ hb.ne')

variable [IsGalois ℚ K] [Finite X] [Nonempty X] {A : Env X} {c : Sector}
  (Y : Rows K A J c) (T : Test K A) (hk : 0 < κ)

def Feeds (γ : ℝ) (v : FinPlace K) : Prop := ∀ (L : ScaledModel v κ) [L.WindowLaws]
    (W : World L.series) (x : W.Val (fun _ => X)) (r : ℝ), 0 < r →
    W.Sees (((T+Y.taps Y.t).scale r).read L) x →
    ∀ j i, 0 < R.degree j i →
      Backed L W (R.label i) (.full c) ((R.I i).scale κ hk)
        (R.degree j i) (r * (Y.t j + γ)) (Y.readout x j)

theorem all_reads (hR : R.Apart) (hy : ∀ j, 0 ≤ Y.t j)
    (hγ : 0 < γ) (hf : ∀ᶠ v in cofinite, R.Feeds Y T hk γ v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ v in cofinite, R.allowance.Reads Y T hk δ v := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  obtain ⟨δ,hδ,hd⟩ := R.choose_delta hγ
  have hu : ∀ᶠ v : FinPlace K in cofinite, v.abv (NumberField.discr K) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hu,hf] with v hv hf
  let r := cooling R.span δ v.resPrime
  have hr : 0 < r := cooling_pos hδ
  intro L W x hx D j σ hj
  have h := hx
  rw [map_add,Test.read_add,World.sees_sup] at h
  have basal := (Y.sees_scaled hx.assigns r).mp h.2 j
  have hp := R.allowance.active D j σ v hj
  change 0 < R.ord D j σ v at hj
  obtain ⟨i,hi,he,hn⟩ := R.occurrence hR hj
  rw [hn] at hj
  have hx' := hf L W x r hr hx j i hj
  change L.RealizesProfile W (.full c) ((D.scale κ hk).lid 0 (r*Y.t j)
    (κ * Scalar.capAt v (R.ord D j σ v))) (σ • Y.readout x j)
  rw [hn,← he]
  refine Backed.exchange hk hv (Band.window_lid ..) (mul_nonneg hr.le (hy j))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hγ.le) hr.le) ?_ ?_ hx' basal
  · exact fun s hs => cap_low hk (mul_nonneg hr.le (hy j)) (D.scale κ hk) v _ hs
  exact fun s hs => cap_high hk (hy j) hδ hp hi (hd j i) hs

end Strips
end Goldbach.Arithmetic.Substitution
end
end FileGBCap

section FileGBShiftBook
/-!
# 同一批终端行的降顶联合价

降顶只作用于最终精确行。前缀、树带、试验空间和原始叶全部固定。
在每个降顶量上复用 b 个整坐标。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Batch
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone Sensor ProbeCalculus NumberField Finset Filter
open Substitution Board Fan
open scoped Classical BigOperators Topology

variable {K B J : Type} [Field K] [NumberField K] [Fintype B] [Fintype J] [DecidableEq J]
  {I : Sector} {b : ℕ} (M : Mixer B) (c : J → ℕ) (F : (J → Row B) → Pack K b I)
  (P : ℕ) [NeZero P] (p : ℝ) (y d : (J → Row B) → ℝ)

def readings : Rows K (env F) ((J → Row B) × Fin b) I where
  y r x := (result M c F r.1).out x r.2
  typed r := (result M c F r.1).typed.post (fun x => x r.2)
  t r := y r.1

def clean := bundle F (fun i => (F i).base + Plain.prior (F i) P p)

theorem clean_taps (hb : ∀ i, (F i).base.Taps) : (clean F P p).Taps :=
  bundle_taps F _ fun i => (Test.all_add ..).mpr ⟨hb i,Plain.prior_taps _ _ _⟩

theorem prepaid_eq :
    prepaid F P p = clean F P p + bundle F (fun i => (F i).mark) := by
  rw [prepaid,clean,← bundle_add]
  apply congrArg (bundle F)
  funext i
  rw [Pack.all,add_right_comm]

theorem prepaid_pure (hp : ∀ i, (F i).all.Pure) : (prepaid F P p).Pure :=
  bundle_pure F _ fun i => (Test.all_add ..).mpr ⟨hp i,(Plain.prior_taps _ _ _).pure⟩

theorem finish_top :
    finish M c F P p y =
      prepaid F P p + (readings M c F y).taps (readings M c F y).t := by
  rw [finish,Rows.taps,Fintype.sum_prod_type]
  rfl

theorem finish_bottom :
    finish M c F P p (y-d) =
      prepaid F P p + (readings M c F y).taps
        ((readings M c F y).t - fun r => d r.1) := by
  rw [finish,Rows.taps,Fintype.sum_prod_type]
  rfl

variable {κ : ℝ} (hk : 0 < κ) (q : Factor)

structure Supply where
  R : Allowance K ((J → Row B) × Fin b)
  δ : ℝ
  pos : 0 < δ
  upper : ∀ i, 0 ≤ y i
  lower : ∀ i, 0 ≤ d i
  reads : ∀ᶠ v in cofinite, R.Reads (readings M c F y) (prepaid F P p) hk δ v
  cap : ∀ᶠ l in 𝓝[<] (1:ℝ), ∃ u : Factor, q.val < u.val ∧ u.val < 1 ∧
    R.Capacity (Rows.reduce (fun r => d r.1) l) u

variable (V : Finset (FinPlace K)) (Ξ : PriceSystem K) (x : (J → Row B) → ℝ)

def adjusted :=
  (∑ v ∈ V, v.place.weight * (normalized M c F P p y Ξ.C x -
    normalized M c F P p y (Ξ.W v κ) x)) -
    (normalized M c F P p (y-d) Ξ.C x - normalized M c F P p y Ξ.C x)

include hk in
theorem adjusted_eq (hb : ∀ i, (F i).base.Taps) :
    adjusted M c F P p y d (κ := κ) V Ξ x =
      Glass.difference (finish M c F P p y) (finish M c F P p (y-d)) V Ξ κ /
        volume I b (J → Row B) := by
  rw [adjusted,Chorus.due_normalized M c P p y V F Ξ hk hb,Glass.difference,due,sub_div]
  congr 1
  rw [normalized,normalized,premium,premium,sub_sub_sub_cancel_right,
    ← sub_div,sub_sub_sub_cancel_right]

end Goldbach.Arithmetic.Terminal.Batch
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Chorus
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open WindowPrice Cone ProbeCalculus NumberField Finset Board Fan EqualEdge Batch
open Goldbach.Cubic.Period.Arch
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {b n : ℕ} {η κ h C t : ℝ} {g : Stretch η} {hk : 0 < κ}
  {s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)} {I : Sector}
  (M : Mixer B) (c : J → ℕ) (P : ℕ) [NeZero P] (p : ℝ) (y Δ : (J → Row B) → ℝ)
  (V : Finset (FinPlace K)) (T : Glass.Realization K)
  (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ i, χ i*χ i = 1)
  (hconj : ∀ i, ComplexEmbedding.IsConj i (χ i))
  (r : Gal(K/ℚ) ≃ (K →+* ℂ))
  (R : (J → Row B) → Leaf K b) (e : (J → Row B) → ℝ)
  (d : (J → Row B) → ℕ → Stage K b)
  (β : Module.Basis (K →+* ℂ) ℤ (𝓞 K))
  (C₀ ℓ H : ℝ) (tr : (J → Row B) → Tree η n I)
  (a : (J → Row B) → Path n → E → ℕ)
  (G : Grid h (windows s g n hk)) (Z : Bounds (η := η) (n := n) (h := h) s C t)

include hconj in
set_option maxRecDepth 5400 in
set_option maxHeartbeats 3200000 in
theorem shifted [Profiles] {ω : ℝ} (ho : 0 < ω)
    (U : Quote a G s R) (F : (J → Row B) → Pack K b I)
    (z : ∀ i, Path n → Goldbach.Arithmetic.Fan.Source (F i).env (R i) ω)
    (hb : ∀ i, (F i).base.Taps) (hp : ∀ i, (F i).all.Pure)
    (hm : ∀ i, (F i).mark = ∑ j, (z i j).sheet s (a i j) G.mother H)
    (D : Batch.Supply M c F P p y Δ hk (Offer.rate (h := h))) :
    Glass.difference (finish M c F P p y) (finish M c F P p (y-Δ)) V T.actual κ ≤
      κ * U.price (signAt χ hχ hconj) gamma0 ω := by
  rw [finish_bottom M c F P p y Δ,finish_top M c F P p y]
  refine (readings M c F y).limit (prepaid F P p) hk (Offer.rate (h := h)) V T.actual
    (prepaid_pure F P p hp) (fun i => D.upper i.1) D.R
    (d := fun r => Δ r.1) (fun i => D.lower i.1) D.pos D.reads D.cap ?_
  intro u hqu hu S A hv
  rw [prepaid_eq,← mul_add]
  exact U.paired_cost F z H S (signAt χ hχ hconj) hconj T A hk hv hqu hu ho
    (clean F P p) (clean_taps F P p hb) hm

include hconj Z in
set_option maxRecDepth 5700 in
set_option maxHeartbeats 3300000 in
theorem shifted_cost (ha : Live s a) (hs : ∀ i, (R i).Shaped (e i)) :
    let F := prepared s R d β C₀ ℓ H tr a G.mother
    Batch.Supply M c F P p y Δ hk (Offer.rate (h := h)) →
    Glass.difference (finish M c F P p y) (finish M c F P p (y-Δ)) V T.posted κ ≤
      volume I b (J → Row B) * (2^n * 𝔼 i, page_cost χ hχ r R e a s C h t i) := by
  let _ : Profiles := @profiles (@bose Cone.costs)
  intro F D
  have hf (i) : (F i).base.Taps ∧ ∃ q : Path n → Goldbach.Arithmetic.Fan.Source (F i).env (R i) (η^2/100),
      (F i).mark = ∑ j, (q j).sheet s (a i j) G.mother H :=
    Fan.trace (R i) (d i) β (Goldbach.Arithmetic.radius (R i) C₀ ℓ)
      H ℓ s G.mother (tr i) (a i)
  have hp (i) : (F i).all.Pure := Fan.pure (R i) (d i) β
    (Goldbach.Arithmetic.radius (R i) C₀ ℓ) H ℓ s G.mother (tr i) (a i)
  choose z hz using fun i => (hf i).2
  have hη : 0 < η^2/100 := div_pos (pow_pos g.pos 2) (by norm_num)
  have hx := shifted M c P p y Δ V T χ hχ hconj R H a G hη
    ((rates G Z ha).quote R e) F z (fun i => (hf i).1) hp hz D
  refine hx.trans ((mul_le_mul_of_nonneg_left
    ((rates G Z ha).price_bound χ hχ hconj r R e hs hη.le) hk.le).trans ?_)
  have hu := total_bound G Z ha χ hχ r R e
  have he := (tr (fun _ => Sum.inl M.root)).mass
  rw [volume,he]
  have hw := mul_le_mul_of_nonneg_left hu (show 0 ≤ η^2/100 * b by positivity)
  linarith only [hw]

include hconj Z in
set_option maxRecDepth 5500 in
set_option maxHeartbeats 2500000 in
theorem shifted_color (hb : 0 < b) (ha : Live s a) (hs : ∀ i, (R i).Shaped (e i)) :
    let F := prepared s R d β C₀ ℓ H tr a G.mother
    Batch.Supply M c F P p y Δ hk (Offer.rate (h := h)) →
    let f := fun y Ξ => color s β C₀ ℓ H P p M c R d tr a y Ξ G.mother
    (∑ v ∈ V, v.place.weight * (f y T.posted.C - f y (T.posted.W v κ))) -
      (f (y-Δ) T.posted.C - f y T.posted.C) ≤
      2^n * 𝔼 i, page_cost χ hχ r R e a s C h t i := by
  let _ : Nonempty B := ⟨M.root⟩
  intro F D f
  have hF (i) : (F i).base.Taps :=
    (Fan.trace (R i) (d i) β (Goldbach.Arithmetic.radius (R i) C₀ ℓ)
      H ℓ s G.mother (tr i) (a i)).1
  have hm : 0 < volume I b (J → Row B) :=
    mul_pos (mul_pos I.mass_pos (Nat.cast_pos.mpr hb)) (Nat.cast_pos.mpr Fintype.card_pos)
  change adjusted M c F P p y Δ (κ := κ) V T.posted
    (reference (K := K) H a P p G.mother) ≤ _
  rw [adjusted_eq M c F P p y Δ hk V T.posted _ hF,div_le_iff₀' hm]
  exact shifted_cost M c P p y Δ V T χ hχ hconj r R e d β C₀ ℓ H tr a G Z ha hs D

end Goldbach.Arithmetic.Terminal.Chorus
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family
open WindowPrice Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch EqualEdge Chorus
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {n k : ℕ} {C ℓ η W z L t : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z)
  (M : Mixer B) (T : Glass.Realization K) (P : ℕ) [NeZero P] (H h : ℝ)
  (V : Finset (FinPlace K))
  (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
  (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ))
  (r : Gal(K/ℚ) ≃ (K →+* ℂ)) (e : (J → Row B) → ℝ)
  (Φ Δ : (J → Row B) → ℝ)

def assembled := prepared A.V A.R A.S A.β C ℓ H A.T A.activeAt A.grid.mother

abbrev Supply :=
  Batch.Supply M A.c (A.assembled H) P h Φ Δ A.hk (Offer.rate (h := A.step))

def net_price :=
  (∑ v ∈ V, v.place.weight * (A.tally M P H h Φ T.posted.C -
    A.tally M P H h Φ (T.posted.W v A.κ))) -
  (A.tally M P H h (Φ-Δ) T.posted.C - A.tally M P H h Φ T.posted.C)

set_option maxRecDepth 5500 in
set_option maxHeartbeats 2900000 in
include hconj in
theorem shifted_at (D : A.Supply M P H h Φ Δ)
    (Z : EqualEdge.Bounds (η := η) (n := n) (h := A.step) A.V L t)
    (hs : ∀ i, (A.R i).Shaped (e i)) :
    A.net_price M T P H h V Φ Δ ≤ A.original_cost χ hχ r e + A.cost_error e L t := by
  have ha : Live A.V A.activeAt := live_at A.a
  have hp := shifted_color M A.c P h Φ Δ V T
    χ hχ hconj r A.R e A.S A.β C ℓ H A.T A.activeAt A.grid Z A.hb ha hs D
  refine hp.trans_eq ?_
  simp only [page_cost,expect_add_distrib,mul_add,original_cost,cost_error]

end Goldbach.Arithmetic.Terminal.Inputs
end

/-!
# 同一行表两顶差价的账册上界

扣去一笔共同的终端差价后，按原来的当列切分、
逐叶宽度和有限位接触公式结账。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch Scale EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open scoped Classical BigOperators

variable {K B J E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype J] [DecidableEq J] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {M : Mixer B} {k a r D l j s P : ℕ} [NeZero P] {η C ℓ W z h x ρ : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  {w : FinPlace K} [NeZero (D^l)]
  {A : Inputs u q J (a+1) k C ℓ η W z}
  (F : Deep M K E r (a+1) k x C ℓ η W z h)
  (X : ∀ i, A.Route w D l r i)
  (Φ Δ : (J → Row B) → ℝ)
  (T : Glass.Realization K) (H y : ℝ)
  (V : Finset (FinPlace K))
  (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
  (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ))
  (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))
  (D₀ : A.Supply M P H y Φ Δ)

include F hχ hconj D₀
set_option maxRecDepth 6700 in
set_option maxHeartbeats 3700000 in
theorem shifted_book (hj : Fintype.card J ≤ r) (hb : (r:ℝ)^810 ≤ A.b)
    (hη : η = ((A.b:ℝ)^4)⁻¹) (hs : A.step = 1/(16*(A.b:ℝ)))
    (hu : Span u r) (hd : DisjointTags A.V)
    {R C₀ ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ r)
    (ha : ∀ i, (X i).G.Bounds R ε C₀) (hr : 3*ModO.repConstant A.β ≤ R)
    (o : J) {v : J → ℝ} {hv : ∀ j, 0 < v j}
    (hm : A.V = moved u v hv) (hg : A.spacing o r)
    (hu' : ∀ k, 1/(u k).lo ≤ (r:ℝ)) (hc : 1/v o ≤ r)
    (I : Type) [Fintype I] (L : B → U → E → ℕ) (hL : A.assigned o (duplicate I L))
    (mesh : ∀ p : Nat.Primes, ℝ → Goldbach.Cubic.Period.LatticeData p)
    (labs : ∀ v : FinPlace K, Prism v.resPrime K)
    (G : Period.FormData K) (p N : ℕ) (x₀ : ℝ)
    (hD : G.disc = Chorus.discriminant K) (hG : G.conj = fun g => χ (r₀ g))
    {y₀ : ℝ} (hy : ∀ b j, width (withOrders u (L b j)) = Fintype.card Gal(K/ℚ)*y₀)
    (hz : z = (2:ℝ)^(a+1)*y₀) (hcov : ∀ t, (mesh t x₀).covers u)
    (hcap : capIndex u ≤ N)
    (hbad : ∀ t : ℕ, t.Prime → G.cutoff < t → ¬ (t:ℤ) ∣ NumberField.discr K) :
    Board.scale B * (v o * A.net_price M T P H y V Φ Δ) ≤
    2^(a+1)*Fintype.card I*(leaf_read u L (Period.Book.data mesh labs G p) x₀ +
      Period.Book.total (Period.Book.run G.cutoff p N)
        (fun t => ∑ b, ∑ j, Period.LatticeData.amount mesh labs x₀ u (L b j) t)) +
    depthSum u q * (W + 2^(a+1)*ε + old_mean J z) + Board.scale B*(v o*(2/r)) := by
  let _ : Nonempty B := ⟨M.root⟩
  obtain ⟨hi,ho⟩ := spaced o F.time hm hg hu' hc
  have Z := route_schedule (e := fun _ => ε) F X hj hb hη hs hu hi hd (fun _ => he) (fun _ => he')
  have hp : A.net_price M T P H y V Φ Δ ≤ A.current_cost χ hχ r₀ (fun _ => ε) o + 2/r := by
    refine (A.shifted_at M T P H y V χ hχ hconj r₀ (fun _ => ε) Φ Δ D₀ Z.grid
      (fun i => (X i).reserved (ha i) hr)).trans ?_
    refine (add_le_add (A.current_bound χ hχ r₀ (fun _ => ε) o M Z hi ho) (Z.error M)).trans_eq ?_
    rw [div_eq_mul_inv]
    ring
  have h₀ : 0 ≤ Board.scale B := by unfold Board.scale; positivity
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (hv o).le) h₀
  have hm' (i : E) : A.V (o,i) = (u i).move (v o) (hv o) := by rw [hm]; rfl
  rw [mul_add (v o),mul_add (Board.scale B),
    A.current_invoice o (duplicate I L) χ hχ r₀ (hv o) hm' hL ε
      (fun i => (X i).final_width)] at hh
  have heq := repeated_price χ hχ r₀ (Period.Book.data mesh labs G p) x₀ I hL hD hG hy hz ε
  rw [leaf_book u L x₀ mesh labs G p hcov hcap hbad]
  exact hh.trans_eq (congrArg (· + Board.scale B*(v o*(2/r))) heq)

end Goldbach.Arithmetic.Terminal.Inputs
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s m l j : ℕ} [NeZero D] [NeZero m]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)


set_option maxRecDepth 7300 in
set_option maxHeartbeats 4100000 in
theorem shifted_upper (c : Fin (s+1) → OptionAt B U a ν v.resPrime.val) (hs : s+1 ≤ 2^ν)
    (Φ Δ : (Fin (s+1) → Row B) → ℝ)
    (A : Glass.Realization K) (H y : ℝ) (V : Finset (FinPlace K))
    (D₀ : (T.input c hs).Supply M m H y Φ Δ)
    (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
    (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ)) (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))
    (rates : ∀ p : Nat.Primes, ℝ → Goldbach.Cubic.Period.LatticeData p)
    (labs : ∀ w : FinPlace K, Prism w.resPrime K)
    (F : Period.FormData K) (p N : ℕ) (x : ℝ)
    (hD : F.disc = Chorus.discriminant K) (hG : F.conj = fun g => χ (r₀ g))
    (hcov : ∀ t, (rates t x).covers u) (hcap : capIndex u ≤ N)
    (hbad : ∀ t : ℕ, t.Prime → F.cutoff < t → ¬ (t:ℤ) ∣ NumberField.discr K) :
    Board.scale B * (T.input c hs).net_price M A m H y V Φ Δ ≤
    2^(a+1)*((ν^2:ℕ):ℝ)*(Inputs.leaf_read u R (Period.Book.data rates labs F p) x +
      Period.Book.total (Period.Book.run F.cutoff p N)
        (fun t => ∑ b, ∑ j, Period.LatticeData.amount rates labs x u (R b j) t)) +
    depthSum u (multiple q ν) * (target Y.w D (2^ν) (a+1) + 2^(a+1)*ε +
      s*((2^(a+1)*log v.resPrime.val)/3)) + Board.scale B*(2/((2^ν:ℕ):ℝ)) := by
  have hj : Fintype.card (Fin (s+1)) ≤ 2^ν := by simpa only [Fintype.card_fin] using hs
  have hc : 1/Station.loc (slotMap c) (0 : Fin (s+1)) ≤ ((2^ν:ℕ):ℝ) := by
    rw [Station.loc_zero,div_one]
    exact T.work.fit.rank
  have ht := Inputs.shifted_book (A := T.input c hs) (P := m) T.work.time
    (T.work.stageRoutes T.layout c hs) Φ Δ A H y V χ hχ hconj r₀ D₀ hj T.Z.size rfl rfl
    T.span (T.work.stageEnds T.layout c hs).2.2 T.positive.le T.small
    (T.work.stageBounds T.layout c hs) Y.triple 0
    (v := Station.loc (slotMap c)) (hv := Station.loc_pos (slotMap c)) rfl (T.spaced c hs)
    T.work.fit.initial hc (Fin (ν^2)) R (T.assigned c hs 0)
    rates labs F p N x hD hG T.width_leaf rfl hcov hcap hbad
  simpa only [Station.loc_zero,one_mul,Fintype.card_fin,previous] using ht


end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
end FileGBShiftBook

section FileGBSupply
/-!
# 整棵树的统一高度缩放

缩放保留输出、整系数、盒子及其定义域，只改变每一笔测试的高度。
标记可在原窗或包含它的母带上读出。
-/
noncomputable section
namespace Goldbach.Arithmetic
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Jets Profile
open Goldbach.Cubic.Period.Family
open scoped Classical Matrix BigOperators

variable {K E V : Type} [Field K] [NumberField K] [Fintype E] [Finite V]
  {b n : ℕ} {J : Sector} {η κ H ℓ : ℝ} {a : Angle}

namespace Pack

def temper (P : Pack K b J) (w : ℝ) : Pack K b J :=
  { P with base := P.base.scale w, mark := P.mark.scale w }

theorem temper_all (P : Pack K b J) (w : ℝ) : (P.temper w).all = P.all.scale w := by
  rw [all,all,map_add]
  rfl

theorem temper_raw (R : Leaf K b) (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ))
    (m : E → ℕ) (Z : E → Band) (w : ℝ) :
    (raw J R s m Z H).temper w = raw J R s m Z (w*H) := by
  simp only [temper,raw,map_zero,map_sum,Test.win,Test.scale_run]

set_option maxHeartbeats 700000 in
theorem temper_combine (P : Pack K b a.left) (Q : Pack K b a.right)
    (S : Stage K b) (B : Module.Basis V ℤ (𝓞 K)) (r : Fin b → ℝ) (w : ℝ) :
    (combine P Q S B r H ℓ).temper w =
      combine (P.temper w) (Q.temper w) S B r (w*H) ℓ := by
  simp only [temper,combine,map_add,Shadow.tests,map_sum,Test.tap,Test.scale_run]
  rw [← Test.pull_scale P.base (Pack.left (V := V) P Q r ℓ) w,
      ← Test.pull_scale Q.base (Pack.right (V := V) P Q r ℓ) w,
      ← Test.pull_scale P.mark (Pack.left (V := V) P Q r ℓ) w,
      ← Test.pull_scale Q.mark (Pack.right (V := V) P Q r ℓ) w] <;> rfl

end Pack

namespace Fan
variable (R : Leaf K b) (S : ℕ → Stage K b) (B : Module.Basis V ℤ (𝓞 K))
  (r : ℕ → Fin b → ℝ) (H ℓ : ℝ)
  (s : E → Goldbach.Cubic.Period.Band Gal(K/ℚ)) (Z : E → Band)

theorem temper (T : Tree η n J) (a : Path n → E → ℕ) (w : ℝ) :
    (assemble R S B r H ℓ s Z T a).temper w =
      assemble R S B r (w*H) ℓ s Z T a := by
  induction T with
  | leaf => rw [assemble,assemble,Pack.temper_raw]
  | join g he u v ih ik => rw [assemble,assemble,Pack.temper_combine,ih,ik]

theorem under_cover (hs : Goldbach.Cubic.Period.Arch.DisjointTags s) (h : Stretch η)
    (T : Tree η n J) (a : Path n → E → ℕ) (ha : ∀ i e, a i e ≤ 1) (hk : 0 < κ)
    (hz : ∀ e, windows s h n hk e ≤ Z e) (t : ℝ) (ht : 0 ≤ t) (hh : 3^n*t ≤ H) :
    (assemble R S B r H ℓ s Z T (live s ∘ a)).Marks s
      (∑ i, a i) (fun I => I.scale κ hk) t := by
  have ha' : ∀ i e, (live s ∘ a) i e ≤ 1 := by
    intro i e
    simp only [Function.comp_apply,live]
    split <;> simp [ha]
  have hr := raises R S B r H ℓ s Z hs h T (live s ∘ a)
    ha' (fun I => I.scale κ hk) (by
      intro e I hc hx
      refine le_trans ?_ (hz e)
      apply h.monotone
      have hu := Band.le_iff.mp (inside s hc hx)
      exact Band.le_iff.mpr ⟨mul_le_mul_of_nonneg_left hu.1 hk.le,
        mul_le_mul_of_nonneg_left hu.2 hk.le⟩) t ht hh
  intro g I hc
  have he : (∑ i, (live s ∘ a) i) = live s (∑ i, a i) := by
    funext e
    simp only [Finset.sum_apply,Function.comp_apply,live]
    split <;> simp
  intro v κ' L hl W z hx j
  have hv := hr g I hc L hx j
  rw [he,live_counts] at hv
  exact hv


theorem tempered (hs : Goldbach.Cubic.Period.Arch.DisjointTags s) (h : Stretch η)
    (T : Tree η n J) (a : Path n → E → ℕ) (ha : ∀ i e, a i e ≤ 1) (hk : 0 < κ)
    (hz : ∀ e, windows s h n hk e ≤ Z e) {w t : ℝ} (hw : 0 ≤ w)
    (ht : 0 ≤ t) (hh : 3^n*t ≤ H) :
    ((assemble R S B r H ℓ s Z T (live s ∘ a)).temper w).Marks s
      (∑ i, a i) (fun I => I.scale κ hk) (w*t) := by
  rw [temper]
  exact under_cover R S B r (w*H) ℓ s Z hs h T a ha hk hz (w*t) (mul_nonneg hw ht)
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hh hw)

end Fan

namespace Terminal.Batch

variable {D : Type} [Fintype D] (F : D → Pack K b J)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {W : World L.series}
  {x : W.Val (fun _ => Domain F)} {w : ℝ}

theorem scale_bundle (g : ∀ a, Test K (F a).env) (w : ℝ) :
    (bundle F g).scale w = bundle F (fun a => (g a).scale w) := by
  simp only [bundle,map_sum,Test.pull_scale]

theorem seen_scaled {P : ℕ} [NeZero P] {p : ℝ}
    (h : W.Sees (((prepaid F P p).scale w).read L) x) (a : D) :
    W.Sees (((F a).temper w).all.read L) (fun d z => x d z a) := by
  rw [prepaid,scale_bundle] at h
  have hh := pick F L h a
  rw [map_add,Test.read_add,World.sees_sup] at hh
  rw [Pack.temper_all]
  exact hh.1

end Terminal.Batch
end Goldbach.Arithmetic
end

/-!
# 从实际整值变换提取指定位置的连续格读数

每个坐标在一个小格上的阶数使用指定位置的一次 gate。
旧位置参与完整的张量变换和已有高度，不重复索取其阶数。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open WindowPrice Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch EqualEdge
open Jets Substitution Substitution.Strips Filter
open scoped Classical BigOperators Topology

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {n k : ℕ} {C ℓ η W z H h γ : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z)
  (M : Mixer B) (o : J) (mix : Bool) (P : ℕ) [NeZero P]
  (Φ : (J → Row B) → ℝ)

def localOrder (q : B → E → ℕ) (a : J → Row B) (i : J × E) :=
  if i.1 = o then M.supply (copies J q i) mix (a o) else 0

theorem units (ho : 1 ≤ A.c o) :
    ∀ᶠ v : FinPlace K in cofinite, (A.c o).Coprime v.resPrime.val := by
  have ht : Tendsto (fun v : FinPlace K => v.resPrime.val) cofinite cofinite :=
    fun _ hs => Set.Finite.preimage' hs fun p _ => FinPlace.finite_resPrime K p
  rw [Nat.cofinite_eq_atTop] at ht
  filter_upwards [ht.eventually (eventually_gt_atTop (A.c o))] with v hv
  exact (Nat.coprime_of_lt_prime (Nat.ne_of_gt ho) hv v.resPrime.property).symm

def Earlier (M : Mixer B) (o : J) (mix : Bool) (Φ : (J → Row B) → ℝ) (γ : ℝ) :=
  ∀ a i, M.before mix (a o) i → Φ a + γ ≤ Φ (Function.update a o i)

variable {v : FinPlace K} {L : ScaledModel v A.κ} [L.WindowLaws]
  {Z : World L.series} {x : Z.Val (fun _ => Domain (A.assembled H))} {w : ℝ}

set_option maxHeartbeats 1100000 in
theorem from_marks (hd : DisjointTags A.V) (hw : 0 < w)
    (hx : Z.Sees (((prepaid (A.assembled H) P h).scale w).read L) x)
    (a : J → Row B) (i : Fin A.b) {t : ℝ} (ht : 0 ≤ t) (hH : 3^n*t ≤ H) :
    markedOn A.V (initial (copies J q) a) L Z (.full A.I) A.hk (w*t)
      (fun d r => raw (A.assembled H) a (x d r) i) := by
  have hh := seen_scaled (A.assembled H) L hx a
  have hx' := Fan.tempered (A.R a) (A.S a) A.β
    (Goldbach.Arithmetic.radius (A.R a) C ℓ) H ℓ A.V A.grid.mother hd A.g
    (A.T a) (A.a a) (A.ha a) A.hk A.grid.cover hw.le ht hH
  rw [A.he] at hx'
  intro G D hc
  exact hx' G D hc L hh i

set_option maxRecDepth 4600 in
set_option maxHeartbeats 1700000 in
theorem read_cell (hd : DisjointTags A.V) (hw : 0 < w)
    (hu : (A.c o).Coprime v.resPrime.val)
    (hp : 0 < γ) (hy : ∀ a, 0 ≤ Φ a)
    (hH : ∀ a, 3^n*(Φ a+γ) ≤ H) (he : Earlier M o mix Φ γ)
    (hx : Z.Sees (((prepaid (A.assembled H) P h +
      (readings M A.c (A.assembled H) Φ).taps (readings M A.c (A.assembled H) Φ).t).scale w).read L) x)
    (a : J → Row B) (i : Fin A.b) (g : Gal(K/ℚ)) (D : Band)
    (hc : Goldbach.Cubic.Period.Family.cell A.V D)
    (hn : 0 < counts A.V (localOrder M o mix q a) g D.lo) :
    Backed L Z g (.full A.I) (D.scale A.κ A.hk)
      (counts A.V (localOrder M o mix q a) g D.lo) (w*(Φ a+γ))
      ((readings M A.c (A.assembled H) Φ).readout x (a,i)) := by
  let F := A.assembled H
  let Y := readings M A.c F Φ
  let y (e : J → Row B) : Z.Val (fun _ => 𝓞 K) := fun d r => raw F e (x d r) i
  have ty (e) : Z.Typed A.I (y e) :=
    hx.assigns.typed (.of_forall fun _ => (typed_raw F e).post (fun z => z i))
  have fy (e) : Z.At 0 (y e) := hx.assigns.zero.map (fun _ z => raw F e z i)
  have out (e) : M.worldTensor A.c Z y e = Y.readout x (e,i) := rfl
  have ot (e) : Z.Typed A.I (M.worldTensor A.c Z y e) := by
    rw [out]
    exact hx.assigns.typed (.of_forall fun _ => Y.typed (e,i))
  have hs := hx
  rw [map_add,Test.read_add,World.sees_sup] at hs
  have prev (j) (hj : M.before mix (a o) j) :
      Z.At (up (w*(Φ a+γ))) (M.worldTensor A.c Z y (Function.update a o j)) := by
    let e := Function.update a o j
    have ht : Z.HasTapMod (.full A.I) (w*Φ e) 0 (M.worldTensor A.c Z y e) := by
      rw [out]
      exact (Y.sees_scaled hx.assigns w).mp hs.2 (e,i)
    exact (ht.mono (mul_le_mul_of_nonneg_left (he a j hj) hw.le)).at_exact (ot e)
  rcases Mixer.pick_cell A.V hd g D.lo with hn' | ⟨p,hit⟩
  · rw [hn'] at hn
    exact (lt_irrefl _ hn).elim
  rw [hit,localOrder] at hn ⊢
  by_cases ho : p.1 = o
  · rw [if_pos ho] at hn ⊢
    have ht : 0 ≤ Φ a + γ := add_nonneg (hy _) hp.le
    have input (j : B) (_ : 0 < copies J q p j) (e : J → Row B) (hj : e o = .inl j) :
        ∃ t : ℝ, w*(Φ a+γ) ≤ t ∧
          Branches L Z g (.full A.I) (D.scale A.κ A.hk) (copies J q p j) t (y e) := by
      have h₁ := A.from_marks P hd hw hs.1 e i ht (hH a) g D hc
      have h₂ : initial (copies J q) e p = copies J q p j := by
        unfold initial
        rw [ho,hj]
        rfl
      rw [hit,h₂] at h₁
      exact ⟨_,le_rfl,h₁⟩
    refine ⟨2^n,?_⟩
    intro Q b T hr hb f hf
    exact M.terminal_jet A.c y a o (copies J q p) mix hr g
      (fun j => le_trans (Nat.mul_le_mul_left 2 (order_bound q A.a A.ha A.he p j)) hb)
      (fun _ => hu) ty fy input (fun _ _ => ot _) prev (mul_nonneg hw.le ht) hf hn
  rw [if_neg ho] at hn
  exact (lt_irrefl _ hn).elim

variable {p : Nat.Primes} {N : ℕ} {D : Type} [Fintype D] (U : Mesh p N D)

def org := onGrid A.V U
  (fun r : (J → Row B) × Fin A.b => localOrder M o mix q r.1)

theorem provides (hd : DisjointTags A.V) (hm : onMesh A.V U)
    (hp : 0 < γ) (hy : ∀ a, 0 ≤ Φ a) (hH : ∀ a, 3^n*(Φ a+γ) ≤ H)
    (he : Earlier M o mix Φ γ) (h : ℝ) :
    ∀ᶠ v in cofinite, (A.org M o mix U).Feeds (readings M A.c (A.assembled H) Φ)
      (prepaid (A.assembled H) P h) A.hk γ v := by
  filter_upwards [A.units o (A.hc o)] with v hv
  intro L hL Z x w hw hx j i hi
  exact A.read_cell M o mix P Φ hd hw hv hp hy hH he hx j.1 j.2 i.2.2
    (U.slab i.2.1 i.1) (fun e => hm.2.2 e i.2.1 i.1) hi

end Goldbach.Arithmetic.Terminal.Inputs
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open WindowPrice Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch EqualEdge
open Jets Substitution Substitution.Strips Filter
open scoped Classical BigOperators Topology

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {n k : ℕ} {C ℓ η W z H h γ : ℝ}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ}
  (A : Inputs u q J n k C ℓ η W z)
  (M : Mixer B) (o : J) (mix : Bool) (P : ℕ) [NeZero P]
  (Φ : (J → Row B) → ℝ)

set_option maxRecDepth 4600 in
set_option maxHeartbeats 1700000 in
theorem funded (hd : DisjointTags A.V)
    (hp : 0 < γ) (hy : ∀ a, 0 ≤ Φ a) (hH : ∀ a, 3^n*(Φ a+γ) ≤ H)
    (he : Earlier M o mix Φ γ)
    (Δ : (J → Row B) → ℝ) (h₀ : ∀ a, 0 ≤ Δ a)
    (hΔ : ∀ a, Δ a ≤ depth (withOrders A.V (localOrder M o mix q a)) / Fintype.card Gal(K/ℚ))
    (h : ℝ) : Nonempty (A.Supply M P H h Φ Δ) := by
  obtain ⟨N,D,fi,U,hm⟩ := Period.Family.realize A.V (⟨2,Nat.prime_two⟩ : Nat.Primes)
  letI : Fintype D := fi
  let a := fun i : (J → Row B) × Fin A.b => localOrder M o mix q i.1
  let R := Strips.onGrid A.V U a
  have ha : R.Apart := Strips.apart A.V U a
  obtain ⟨δ,hδ,hr⟩ := R.all_reads ha (Y := readings M A.c (A.assembled H) Φ)
    (T := prepaid (A.assembled H) P h) (hk := A.hk) (fun i => hy _) hp
    (A.provides M o mix P Φ U hd hm hp hy hH he h)
  refine ⟨R.allowance,δ,hδ,hy,h₀,hr,?_⟩
  exact Strips.take A.V U a hm (Offer.rate (h := A.step)) (Offer.below A.grid)
    (d := fun i => Δ i.1) (fun i => h₀ i.1) (fun i => hΔ i.1)

end Goldbach.Arithmetic.Terminal.Inputs
end

/-!
# 当前纯位的降顶等式

只在当前位置修改 y 行。D 和储备行保持在 U，其余位置保留原来的张量高度。
指定位置的原带未作平移，因而可直接使用其真实倒数质量。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Inputs
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open WindowPrice Cone ProbeCalculus NumberField Finset Board Mixer Fan Batch
open scoped Classical BigOperators

variable {K B J E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype B] [Fintype J] [DecidableEq J] [Fintype E]
  {n k l j : ℕ} {C ℓ η W z H h ρ : ℝ}
  (M : Mixer B) (u : E → Period.Band Gal(K/ℚ)) (q : B → E → ℕ)
  (o : J) (m : J → Bool) (G : Schedule.Layout M ρ l j (M.notch u q)) (d : ℝ)

def relief (a : J → Row B) :=
  three (fun _ => 0) (M.notch u q) (fun _ => 0) (a o)

def gross (a : J → Row B) :=
  height (board M u q m G) d a + relief M u q o a

theorem discount :
    gross M u q o m G d - relief M u q o = height (board M u q m G) d := by
  funext a
  exact add_sub_cancel_right _ _

theorem relief_nonneg (a : J → Row B) : 0 ≤ relief M u q o a := by
  unfold relief
  rcases a o with i|i|i
  · exact le_rfl
  · exact M.notch_nonneg u q i
  exact le_rfl

theorem current (hm : m o = false) (a : J → Row B) :
    gross M u q o m G d a =
      d + (∑ i ∈ univ.erase o, board M u q m G i (a i)) +
        three (fun _ => G.U) G.t (fun _ => G.U) (a o) := by
  rw [gross,height,Board.total,← add_sum_erase _ _ (mem_univ o),relief]
  have he : board M u q m G o (a o) +
      three (fun _ => 0) (M.notch u q) (fun _ => 0) (a o) =
        three (fun _ => G.U) G.t (fun _ => G.U) (a o) := by
    rw [board,hm]
    rcases a o with i|i|i <;> simp [roof,three]
  rw [← he]
  ring

theorem step_gap {b c : Row B} (h : M.before false b c) :
    three (fun _ => G.U) G.t (fun _ => G.U) b + ((l:ℝ)+j)*ρ ≤
      three (fun _ => G.U) G.t (fun _ => G.U) c := by
  have he (i : B) : G.t i + ((l:ℝ)+j)*ρ ≤ G.u i :=
    by linarith only [G.gap i]
  rcases b with i|i|i <;> rcases c with t|t|t <;>
    simp [before,three] at h ⊢ <;>
    first | exact (he _).trans (G.high _) | exact (he _).trans (G.prev _ _ h)

theorem priority_gap (hm : m o = false) :
    Earlier M o false (gross M u q o m G d) (((l:ℝ)+j)*ρ) := by
  intro a b hb
  have h₀ : (∑ i ∈ univ.erase o, board M u q m G i (Function.update a o b i)) =
      ∑ i ∈ univ.erase o, board M u q m G i (a i) := by
    refine sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [current M u q o m G d hm,current M u q o m G d hm,h₀,
    Function.update_self,add_assoc]
  exact add_le_add le_rfl (step_gap M u q G hb)

theorem gross_nonneg (hρ : 0 < ρ) (hd : 0 ≤ d) (a : J → Row B) :
    0 ≤ gross M u q o m G d a := by
  exact add_nonneg (hd.trans (height_limits M u q m G hρ d a).1) (relief_nonneg M u q o a)

theorem gross_bound (hρ : 0 < ρ) (a : J → Row B) :
    gross M u q o m G d a + ((l:ℝ)+j)*ρ ≤ d + Fintype.card J*G.U + 2*G.U := by
  have hu := (G.bot M.root).trans (M.peak u q G hρ _)
  have hr : relief M u q o a ≤ G.U := by
    unfold relief
    rcases a o with i|i|i
    · exact hu
    · exact (sub_nonneg.mp (G.reduced i)).trans (M.peak u q G hρ _)
    exact hu
  unfold gross
  linarith only [hr,G.top,(height_limits M u q m G hρ d a).2]

variable {u q} (A : Inputs u q J n k C ℓ η W z)

theorem local_depth (ha : ∀ e, (A.V (o,e)).lo = (u e).lo ∧ (A.V (o,e)).hi = (u e).hi)
    (a : J → Row B) :
    depth (withOrders A.V (localOrder M o false q a)) / Fintype.card Gal(K/ℚ) =
      relief M u q o a := by
  have he : depth (withOrders A.V (localOrder M o false q a)) =
      depth (withOrders u (fun e => M.supply (fun b => q b e) false (a o))) := by
    rw [Period.Family.depth,Fintype.sum_prod_type,sum_eq_single_of_mem o (mem_univ _),Period.Family.depth]
    · refine sum_congr rfl fun e _ => ?_
      simp only [Period.Band.depth,withOrders,(ha e).1,(ha e).2,localOrder,ite_true]
      rfl
    intro j _ hj
    simp [Period.Band.depth,withOrders,localOrder,hj]
  rw [he,relief]
  rcases a o with i|i|i
  · simp [supply,three,Period.Family.depth,withOrders,Period.Band.depth]
  · rfl
  simp [supply,three,Period.Family.depth,withOrders,Period.Band.depth]

theorem actual_supply (ha : ∀ e, (A.V (o,e)).lo = (u e).lo ∧ (A.V (o,e)).hi = (u e).hi)
    (hd : DisjointTags A.V) (hm : m o = false) (hρ : 0 < ρ)
    (hg : 0 < (l:ℝ)+j) (hd₀ : 0 ≤ d)
    (hh : 3^n*(d + Fintype.card J*G.U + 2*G.U) ≤ H)
    (P : ℕ) [NeZero P] (h : ℝ) :
    Nonempty (A.Supply M P H h (gross M u q o m G d) (relief M u q o)) := by
  refine A.funded M o false P _ hd (mul_pos hg hρ)
    (gross_nonneg M u q o m G d hρ hd₀) ?_ (priority_gap M u q o m G d hm)
    _ (relief_nonneg M u q o) (fun a => (A.local_depth M o ha a).symm.le) h
  exact fun a => (mul_le_mul_of_nonneg_left (gross_bound M u q o m G d hρ a)
    (by positivity)).trans hh

end Goldbach.Arithmetic.Terminal.Inputs
end

/-!
# 原顶、降顶和当前联合价

试验参数沿同一对角线增长。全部行在旧位置的高度不变。
降顶后恰好回到既有的纯历史，叶片及先验的参考值完全相同。
-/
noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.Clock

variable {r : ℕ} {U w x : ℝ}

theorem padded (F : Clock r x) {i j : ℕ} (hj : j ≤ r) (hU : 1+U ≤ x)
    (hw : w ≤ r) (hi : i < r^6) :
    Scale.depth r w i + j*U + 2*U ≤ (r:ℝ)^250 := by
  have ha : ((0 : ℕ) : ℝ) ≤ x * (r:ℝ)^2 := by
    rw [Nat.cast_zero]
    exact mul_nonneg F.xpos.le (sq_nonneg (r:ℝ))
  have hh := F.ceiling (i := i) (a := 0) hj hU hw ha hi
  have ht : U ≤ (r:ℝ)^9 := by
    have h : U ≤ (r:ℝ) := by linarith only [hU,F.le]
    exact h.trans (le_self_pow₀ F.oneR (by decide : (9:ℕ) ≠ 0))
  refine le_trans ?_ (grow F.oneR (by decide : 9 < 250) 3 (by linarith only [F.minR]))
  unfold Scale.depth
  linarith only [hh,ht]

end Goldbach.Arithmetic.Terminal.Scale.Clock
end

noncomputable section
namespace Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Goldbach.Cubic Goldbach.Cubic.Period.Family Goldbach.Cubic.Period.Arch
open ProbeCalculus Cone NumberField Module WindowPrice Finset Board Mixer Fan Batch Width
open TreePrice TreePrice.Depth TreePrice.Zoom Launch EqualEdge
open OAI.NumberTheory.Beal.Jets Goldbach.Cubic.Period.LatticeData
open Real (log)
open scoped Classical BigOperators

variable {K B E U : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  [Fintype B] [Fintype E] [Fintype U] [LinearOrder Gal(K/ℚ)]
  {D a ν s m l j : ℕ} [NeZero D] [NeZero m]
  {ε ρ : ℝ} {L : Low K D} {v : FinPlace K}
  {Y : Grounds L v.resPrime.val ε} {M : Mixer B}
  {u : E → Period.Band Gal(K/ℚ)} {q : B → E → ℕ} {R : B → U → E → ℕ}
  {P : LeafPeriod u R v.resPrime (frob v)}
  (T : Trial Y P q M a ν)

variable (c : Fin (s+1) → OptionAt B U a ν v.resPrime.val) (hs : s+1 ≤ 2^ν)
  (b : Fin (s+1) → Bool) (G : Schedule.Layout M ρ l j (M.notch u (multiple q ν)))
  {w : ℝ} {i : ℕ}

include T in
theorem unmoved (e : E) :
    ((T.input c hs).V (0,e)).lo = (u e).lo ∧ ((T.input c hs).V (0,e)).hi = (u e).hi := by
  change (u e).lo * Station.loc (slotMap c) (0 : Fin (s+1)) = (u e).lo ∧
    (u e).hi * Station.loc (slotMap c) (0 : Fin (s+1)) = (u e).hi
  rw [Station.loc_zero,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
theorem supply_at (hb : b 0 = false) (hρ : 0 < ρ) (hg : 0 < (l:ℝ)+j)
    (hG : 1+G.U ≤ (ν:ℝ)^10) (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ))
    (hi : i < (2^ν:ℕ)^6) (h : ℝ) :
    Nonempty ((T.input c hs).Supply M m (((2^ν:ℕ):ℝ)^300) h
      (Inputs.gross M u (multiple q ν) 0 b G (Scale.depth (2^ν) w i))
      (Inputs.relief M u (multiple q ν) 0)) := by
  have hj : Fintype.card (Fin (s+1)) ≤ 2^ν := by simpa only [Fintype.card_fin] using hs
  have hh := T.work.time.time.padded hj hG hw hi
  exact (T.input c hs).actual_supply M 0 b G (Scale.depth (2^ν) w i)
    (T.unmoved c hs) (T.work.stageEnds T.layout c hs).2.2 hb hρ hg
    (by unfold Scale.depth; positivity)
    ((mul_le_mul_of_nonneg_left hh (by positivity)).trans T.work.time.markers) m h

def before_price (m : ℕ) [NeZero m] (H y d : ℝ) (Ξ : TestPrice K) :=
  (T.input c hs).tally M m H y (Inputs.gross M u (multiple q ν) 0 b G d) Ξ

def saving (A : Glass.Realization K) (m : ℕ) [NeZero m] (H y d : ℝ)
    (V : Finset (FinPlace K)) :=
  (∑ v ∈ V, v.place.weight * (T.before_price c hs b G m H y d A.posted.C -
    T.before_price c hs b G m H y d (A.posted.W v (T.input c hs).κ))) +
    T.before_price c hs b G m H y d A.posted.C - T.measured c b G A.posted.C m H y d hs

set_option maxRecDepth 6500 in
theorem saving_eq (A : Glass.Realization K) (m : ℕ) [NeZero m] (H y d : ℝ)
    (V : Finset (FinPlace K)) :
    T.saving c hs b G A m H y d V =
      (T.input c hs).net_price M A m H y V
        (Inputs.gross M u (multiple q ν) 0 b G d) (Inputs.relief M u (multiple q ν) 0) := by
  rw [Inputs.net_price,Inputs.discount,saving,sub_sub_eq_add_sub] <;> rfl

set_option maxRecDepth 7500 in
set_option maxHeartbeats 3400000 in
theorem current_price (hb : b 0 = false) (hρ : 0 < ρ) (hg : 0 < (l:ℝ)+j)
    (hG : 1+G.U ≤ (ν:ℝ)^10) (hw₀ : 0 ≤ w) (hw : w ≤ ((2^ν:ℕ):ℝ))
    (hi : i < (2^ν:ℕ)^6) (A : Glass.Realization K) (y : ℝ) (V : Finset (FinPlace K))
    (χ : (K →+* ℂ) → Gal(K/ℚ)) (hχ : ∀ σ, χ σ*χ σ = 1)
    (hconj : ∀ σ, ComplexEmbedding.IsConj σ (χ σ)) (r₀ : Gal(K/ℚ) ≃ (K →+* ℂ))
    (rates : ∀ p : Nat.Primes, ℝ → Goldbach.Cubic.Period.LatticeData p)
    (labs : ∀ w : FinPlace K, Prism w.resPrime K)
    (F : Period.FormData K) (p N : ℕ) (x : ℝ)
    (hD : F.disc = Chorus.discriminant K) (hG₀ : F.conj = fun g => χ (r₀ g))
    (hcov : ∀ t, (rates t x).covers u) (hcap : capIndex u ≤ N)
    (hbad : ∀ t : ℕ, t.Prime → F.cutoff < t → ¬ (t:ℤ) ∣ NumberField.discr K) :
    Board.scale B * T.saving c hs b G A m (((2^ν:ℕ):ℝ)^300) y (Scale.depth (2^ν) w i) V ≤
    2^(a+1)*((ν^2:ℕ):ℝ)*(Inputs.leaf_read u R (Period.Book.data rates labs F p) x +
      Period.Book.total (Period.Book.run F.cutoff p N)
        (fun t => ∑ b, ∑ j, Period.LatticeData.amount rates labs x u (R b j) t)) +
    depthSum u (multiple q ν) * (target Y.w D (2^ν) (a+1) + 2^(a+1)*ε +
      s*((2^(a+1)*log v.resPrime.val)/3)) + Board.scale B*(2/((2^ν:ℕ):ℝ)) := by
  obtain ⟨h⟩ := T.supply_at (m := m) c hs b G hb hρ hg hG hw₀ hw hi y
  rw [T.saving_eq]
  exact T.shifted_upper c hs _ _ A _ _ V h χ hχ hconj r₀ rates labs F p N x hD hG₀
    hcov hcap hbad

end Goldbach.Arithmetic.Terminal.Scale.BatchWidth.Trial
end
end FileGBSupply
