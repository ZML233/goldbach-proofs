import Mathlib
import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1

noncomputable section

-- ===== OAI.NumberTheory.RankCircuits.Window.Thin.Offset




namespace Conjectures.Bsd.SeedTests.Window

open Filter Real
open scoped Topology


namespace Thin

abbrev Pattern := Set.Icc (1:ℤ) 8 × Set.Icc (-20:ℤ) 20 × ZMod 30

def offset (f : Pattern) (x : ℝ) : ℤ :=
  f.1.val * ⌊x⌋ + if (⌊x⌋ : ZMod 30) = f.2.2 then f.2.1.val else 0

def hash (p : ℕ) (f : Pattern) (x : ℝ) : ZMod p := offset f x

private lemma small_zero {e : ℤ} {p : ℕ} (h : (e : ZMod p) = 0)
    (hs : |e| < (p:ℤ)) : e = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  rcases abs_cases e with ⟨he,he'⟩|⟨he,he'⟩ <;> rw [he] at hs
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt he' hs h
  · exact neg_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) hs (by simpa))

private lemma offset_close (f : Pattern) (x : ℝ) :
    |(offset f x:ℝ) - f.1.val * x| ≤ 28 := by
  have hc : (f.1.val:ℝ) ∈ Set.Icc (1:ℝ) 8 :=
    ⟨by exact_mod_cast f.1.property.1, by exact_mod_cast f.1.property.2⟩
  have hc0 := zero_le_one.trans hc.1
  have he₁ : (-20:ℝ) ≤ f.2.1.val := by exact_mod_cast f.2.1.property.1
  have he₂ : (f.2.1.val:ℝ) ≤ 20 := by exact_mod_cast f.2.1.property.2
  rw [offset, abs_le]
  have h₁ := mul_le_mul_of_nonneg_left (Int.floor_le x) hc0
  have h₂ := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one x).le hc0
  split <;> push_cast <;> constructor <;> linarith [hc.2]

lemma hash_ne {p : ℕ} {U x y : ℝ} (hp : 8*U + 56 < p) (f : Pattern)
    (hx : x ∈ Set.Icc 0 U) (hy : y ∈ Set.Icc 0 U) (hd : 100 < |x-y|) :
    hash p f x ≠ hash p f y := by
  intro h
  have hc : (1:ℝ) ≤ f.1.val := by exact_mod_cast f.1.property.1
  have hc' : (f.1.val:ℝ) ≤ 8 := by exact_mod_cast f.1.property.2
  have he : offset f x = offset f y := by
    rw [← sub_eq_zero]
    apply small_zero (p := p)
    · rw [Int.cast_sub]
      exact sub_eq_zero.mpr h
    · have hxy : |f.1.val * (x-y)| ≤ 8*U := by
        rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hc)]
        gcongr
        rw [abs_le]; constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
      have : |(offset f x:ℝ) - offset f y| < p := by
        rw [abs_lt]
        constructor <;> linarith only [abs_le.mp hxy, hp,
          abs_le.mp (offset_close f x), abs_le.mp (offset_close f y)]
      exact_mod_cast this
  have hx' := offset_close f x
  rw [he] at hx'
  have : |f.1.val * (x-y)| ≤ 56 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hx', abs_le.mp (offset_close f y)]
  rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hc)] at this
  linarith only [this, hd, le_mul_of_one_le_left (abs_nonneg (x-y)) hc]

private lemma exists_offset {x y z : ℝ} {a b : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 8)
    (h : |a*x + b*y - ((a:ℝ)+b)*z| ≤ 10) :
    ∃ f, a * offset f x + b * offset f y = (a+b) * offset f z := by
  let e := a*⌊x⌋ + b*⌊y⌋ - (a+b)*⌊z⌋
  have he : -20 ≤ e ∧ e ≤ 20 := by
    have aux (t : ℝ) {c : ℝ} (hc : 0 < c) :
        c * t - c ≤ c * ⌊t⌋ ∧ c * ⌊t⌋ ≤ c * t :=
      ⟨by linarith only [mul_lt_mul_of_pos_left (Int.lt_floor_add_one t) hc],
       mul_le_mul_of_nonneg_left (Int.floor_le t) hc.le⟩
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have hab' : (a:ℝ)+b ≤ 8 := by exact_mod_cast hab
    have : (-20:ℝ) ≤ e ∧ (e:ℝ) ≤ 20 := by
      unfold e
      push_cast
      constructor <;> linarith only [aux x ha', aux y hb', aux z (add_pos ha' hb'),
        hab', abs_le.mp h]
    exact_mod_cast this
  by_cases hx : (⌊x⌋ : ZMod 30) = ⌊z⌋
  · by_cases hy : (⌊y⌋ : ZMod 30) = ⌊z⌋
    · have : e = 0 := by
        apply small_zero (p := 30) _ (by rw [abs_lt]; omega)
        unfold e
        push_cast
        rw [hx, hy]; ring
      refine ⟨(⟨1, by constructor <;> omega⟩, ⟨e, he⟩, ⌊z⌋), ?_⟩
      simpa [offset, this] using sub_eq_zero.mp this
    · refine ⟨(⟨b, by constructor <;> omega⟩, ⟨e, he⟩, ⌊z⌋), ?_⟩
      simp [offset, hx, hy]; unfold e; ring
  · by_cases hy : (⌊y⌋ : ZMod 30) = ⌊z⌋
    · refine ⟨(⟨a, by constructor <;> omega⟩, ⟨e, he⟩, ⌊z⌋), ?_⟩
      simp [offset, hx, hy]; unfold e; ring
    · refine ⟨(⟨a+b, by constructor <;> omega⟩, ⟨e, he⟩, ⌊z⌋), ?_⟩
      simp [offset, hx, hy]; unfold e; ring

lemma hash_detect (p : ℕ) {x y z : ℝ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 8)
    (h : |a*x + b*y - ((a:ℝ)+b)*z| ≤ 10) :
    ∃ f, (a : ZMod p) * hash p f x + b * hash p f y = (a+b) * hash p f z := by
  obtain ⟨f,hf⟩ := exists_offset (a := a) (b := b) (x := x) (y := y) (z := z)
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hab) (by push_cast; exact h)
  have := congrArg (fun i : ℤ => (i : ZMod p)) hf
  push_cast at this
  exact ⟨f,this⟩

end Thin

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Thin.Sparsify




namespace Conjectures.Bsd.SeedTests.Window

open Filter Real
open scoped Topology


namespace Thin

open Finset

section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private lemma card_affine (s : Finset K) {x y : K} (h : x ≠ y) :
    #{g : K × K | g.1 ≠ 0 ∧ g.1*x + g.2 ∈ s ∧ g.1*y + g.2 ∈ s} = #s.offDiag := by
  apply card_bij (fun g _ => (g.1*x + g.2, g.1*y + g.2))
  · intro g hg
    obtain ⟨h0,hx,hy⟩ := (mem_filter.mp hg).2
    exact mem_offDiag.mpr ⟨hx, hy, fun he =>
      h (mul_left_cancel₀ h0 (add_right_cancel he))⟩
  · intro g _ k _ he
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    have h₁ : g.1 = k.1 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr h)
      linear_combination hx - hy
    rw [h₁] at hx
    exact Prod.ext h₁ (add_left_cancel hx)
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv,hne⟩ := mem_offDiag.mp huv
    let a := (u-v)/(x-y)
    have ha : a*(x-y) = u-v := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    have hx : a*x + (u-a*x) = u := by ring
    have hy : a*y + (u-a*x) = v := by linear_combination -ha
    refine ⟨(a,u-a*x), mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, Prod.ext hx hy⟩
    · exact div_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr h)
    · simpa only [hx] using hu
    · simpa only [hy] using hv

end

variable {p : ℕ}

private abbrev Keep (s : Finset (ZMod p)) (g : Pattern → ZMod p × ZMod p) (x : ℝ) : Prop :=
  ∀ f, (g f).1 ≠ 0 ∧ (g f).1 * hash p f x + (g f).2 ∈ s

private lemma card_keep [Fact p.Prime] (s : Finset (ZMod p)) {x y : ℝ}
    (h : ∀ f, hash p f x ≠ hash p f y) :
    #{g | Keep s g x ∧ Keep s g y} = #s.offDiag ^ Fintype.card Pattern := by
  have heq : ({g | Keep s g x ∧ Keep s g y} : Finset _) =
      Fintype.piFinset fun f =>
        {a : ZMod p × ZMod p | a.1 ≠ 0 ∧ a.1 * hash p f x + a.2 ∈ s ∧ a.1 * hash p f y + a.2 ∈ s} := by
    ext
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h f => ⟨(h.1 f).1,(h.1 f).2,(h.2 f).2⟩,
      fun h => ⟨fun f => ⟨(h f).1,(h f).2.1⟩, fun f => ⟨(h f).1,(h f).2.2⟩⟩⟩
  rw [heq, Fintype.card_piFinset]
  simp_rw [fun f => card_affine s (h f), prod_const, card_univ]

universe u
variable {ι : Type u}

private lemma keep_separated [Fact p.Prime] {s : Finset (ZMod p)} (hs : Avoid s)
    (g : Pattern → ZMod p × ZMod p)
    {t : Finset ι} {x : ι → ℝ} (ht : Spaced t x)
    (hx : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ f, hash p f (x i) ≠ hash p f (x j)) :
    Separated (t.filter (fun i => Keep s g (x i))) x := by
  refine ⟨ht.subset (filter_subset ..), ?_⟩
  intro i hi j hj k hk hne a b ha hb hab
  by_contra! h
  obtain ⟨f,hf⟩ := hash_detect p ha hb hab h
  obtain ⟨hi, hi'⟩ := mem_filter.mp hi
  obtain ⟨hj, hj'⟩ := mem_filter.mp hj
  obtain ⟨-, hk'⟩ := mem_filter.mp hk
  apply hx i hi j hj hne f
  apply mul_left_cancel₀ (hi' f).1
  have he := hs _ (hi' f).2 _ (hj' f).2 _ (hk' f).2 a b ha hb hab
  exact add_right_cancel (he (by linear_combination (g f).1 * hf))

private lemma thin_sum {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → ι → Prop) [∀ w i, Decidable (P w i)]
    (t : Finset ι) (F : ι × ι → ℝ) (n : ℕ) {X D : ℝ}
    (hc : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → #{w | P w i ∧ P w j} = n)
    (hn : (Fintype.card Ω : ℝ) ≤ n * X)
    (hD : 0 ≤ D)
    (h : ∀ w, ∑ ij ∈ (t.filter (P w)).offDiag, F ij ≤ D) :
    ∑ ij ∈ t.offDiag, F ij ≤ X * D := by
  have he (w) : (t.filter (P w)).offDiag =
      t.offDiag.filter (fun ij => P w ij.1 ∧ P w ij.2) := by
    ext
    simp only [mem_offDiag, mem_filter]
    tauto
  have hn' : n ≠ 0 := by
    intro he
    rw [he, Nat.cast_zero, zero_mul] at hn
    exact (not_lt.mpr hn) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  calc
    _ = ∑ w, ∑ ij ∈ (t.filter (P w)).offDiag, F ij := by
      simp_rw [he, sum_filter]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl ?_
      rintro ⟨i,j⟩ hij
      obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp hij
      rw [← sum_filter, sum_const, hc i hi j hj hne, nsmul_eq_mul]
    _ ≤ ∑ _w : Ω, D := sum_le_sum fun w _ => h w
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
      gcongr

/-- Upgrade an upper bound on pair sums over all separated sublayouts. -/
theorem sparsify (A : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {ι : Type u} (t : Finset ι) (x : ι → ℝ) (F : ι × ι → ℝ) (D : ℝ),
      0 ≤ D → (∀ i ∈ t, x i ∈ Set.Icc 0 (X^A)) → Spaced t x →
      (∀ s ⊆ t, Separated s x → ∑ ij ∈ s.offDiag, F ij ≤ D) →
      ∑ ij ∈ t.offDiag, F ij ≤ X * D := by
  filter_upwards [eventually_ge_atTop 64, behrend (A+1) (Fintype.card Pattern)] with X hX hb
  obtain ⟨p,s,L,hp,hp',hs,_,hL,hc⟩ := hb
  have hp'' : 8*X^A + 56 < p := by
    have h₁ := one_le_pow₀ (n := A) (show 1 ≤ X by linarith)
    rw [pow_succ] at hp'
    linarith [mul_le_mul_of_nonneg_left hX (zero_le_one.trans h₁)]
  let : Fact p.Prime := ⟨hp⟩
  intro I t x F D hD hx ht h
  have hxy (i) (hi : i ∈ t) (j) (hj : j ∈ t) (hne : i ≠ j) (f) :=
    hash_ne hp'' f (hx i hi) (hx j hj) (ht i hi j hj hne)
  refine thin_sum (fun g i => Keep s g (x i)) t F (#s.offDiag ^ Fintype.card Pattern)
    (fun i hi j hj hne => card_keep s (hxy i hi j hj hne)) ?_ hD
    (fun g => h _ (filter_subset ..) (keep_separated hs g ht hxy))
  rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, Nat.cast_pow, Nat.cast_mul,
    ← sq, Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) hc _).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hL (pow_nonneg (Nat.cast_nonneg _) _)

end Thin

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Thin.Lift




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


open Finset

/-- Pair sum bound on separated layouts (Bool mark for signs). -/
def SepBound (U D : ℝ) (F : Bool → Bool → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (t : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool),
    (∀ i ∈ t, x i ∈ Set.Icc 0 U) → Separated t x → (∀ i, 0 < m i) →
    off t m (fun i j => F (σ i) (σ j) |x i - x j|) ≤ D * ∑ i ∈ t, m i ^ 2

def patchScore (U D : ℝ) (F : Bool → Bool → ℝ → ℝ) (a b : Bool) (d : ℝ) : ℝ :=
  if 100 < d ∧ d ≤ U then F a b d else -D

def LawBound (F : Bool → Bool → ℝ → ℝ) : Prop :=
  ∀ (μ : Measure (Bool × ℝ)) [IsProbabilityMeasure μ],
    let G := fun p : (Bool × ℝ) × Bool × ℝ =>
      F p.1.1 p.2.1 |p.1.2 - p.2.2|
    Integrable G (μ.prod μ) → ∫ p, G p ∂μ.prod μ ≤ 0

namespace Thin

private lemma empirical {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω × Ω → ℝ) (hf : Integrable F (μ.prod μ))
    (D : ℝ)
    (h : ∀ n (x : Fin n → Ω),
      ∑ p ∈ univ.offDiag, F (x p.1, x p.2) ≤ D * n) :
    ∫ p, F p ∂μ.prod μ ≤ 0 := by
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt (D / (∫ p, F p ∂μ.prod μ))
  have hr := random_pairs (fun _ : Fin (n+1) => μ) univ.offDiag Prod.fst Prod.snd
    (fun _ h => (mem_offDiag.mp h).2.2) (fun _ => F) (fun _ _ => hf) (h _)
  rw [sum_const, nsmul_eq_mul, offDiag_card, card_univ, Fintype.card_fin,
    Nat.cast_sub (by nlinarith)] at hr
  push_cast at hr
  rw [div_lt_iff₀ hp] at hn
  linarith only [hr, mul_lt_mul_of_pos_right hn (show (0:ℝ) < n+1 by positivity)]

private lemma shift_to_interval {ι : Type*} {U : ℝ} (hU : 0 ≤ U)
    (t : Finset ι) (x : ι → ℝ)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → |x i - x j| ≤ U) :
    ∃ c, ∀ i ∈ t, x i - c ∈ Set.Icc 0 U := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨0, by simp⟩
  obtain ⟨k,hk,hmin⟩ := t.exists_min_image x ht
  refine ⟨x k, fun i hi => ⟨sub_nonneg.mpr (hmin i hi), ?_⟩⟩
  by_cases he : i = k
  · simpa [he]
  exact (le_abs_self _).trans (h i hi k hk he)

theorem lift_law (A : ℕ) :
    ∀ᶠ X in atTop, ∀ D : ℝ, 0 ≤ D → ∀ F, SepBound (X^A) D F →
      LawBound (patchScore (X^A) (X*D) F) := by
  filter_upwards [eventually_ge_atTop 0, sparsify.{0} A] with X hX hs
  intro D hD F hf μ _ G hG
  apply empirical μ G hG (X*D)
  intro n y
  let σ (i : Fin n) := (y i).1
  let x (i : Fin n) := (y i).2
  let L (i j) := G (y i, y j)
  let R (i j) := 100 < |x i - x j| ∧ |x i - x j| ≤ X^A
  have hlow (i j) (h : ¬ R i j) : L i j = -(X*D) := ite_eq_right h
  suffices off univ (fun _ => 1) L ≤ X*D * ∑ _i : Fin n, (1:ℝ)^2 by
    simpa [off, L] using this
  apply collapse L R (X*D) (fun i => hlow i i (by norm_num [R]))
    (fun i j h => ⟨hlow i j h, hlow j i (by unfold R; rwa [abs_sub_comm])⟩) _ _ _
    (fun _ => zero_lt_one)
  intro t ht m hm
  obtain ⟨c,hc⟩ := shift_to_interval (by positivity) t x
    (fun i hi j hj he => (ht i hi j hj he).2)
  have hsp : Spaced t (fun i => x i - c) := by
    intro i hi j hj he
    rw [sub_sub_sub_cancel_right]
    exact (ht i hi j hj he).1
  rw [mul_assoc]
  apply hs t (fun i => x i - c) (fun p => m p.1 * m p.2 * L p.1 p.2)
    _ (by positivity) hc hsp
  intro s hst hsep
  have hsub := hf n s (fun i => x i - c) m σ (fun i hi => hc i (hst hi)) hsep hm
  calc
    _ = off s m (fun i j => F (σ i) (σ j) |(x i - c) - (x j - c)|) := by
      apply off_congr (F := L)
      intro i hi j hj he
      rw [sub_sub_sub_cancel_right]
      exact ite_eq_left (ht i (hst hi) j (hst hj) he)
    _ ≤ _ := hsub.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => sq_nonneg _)) hD)

end Thin

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Cell.Average




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Palette

variable (P : Palette) (X : ℝ)

lemma int_moment {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun a => P.moment X a g) P.law ∧
    ∫ a, P.moment X a g ∂P.law = P.bankAvg X * ∫ z in band, g z := by
  have ig : Integrable g (volume.restrict band) := hg.integrableOn_Ioc
  have hi : Integrable (Function.uncurry (fun a z => P.fb X (P.atStyle z a) * g z))
      (P.law.prod (volume.restrict band)) :=
    intable_of_bound _ ((integrable_const (2 * (bank X * 2))).mul_prod ig.abs)
      (Measurable.aestronglyMeasurable (by unfold Function.uncurry; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)))
      (fun ⟨a,z⟩ => by
        rw [Function.uncurry_apply_pair, abs_mul]
        exact mul_le_mul_of_nonneg_right (P.abs_fb _ _) (abs_nonneg _))
  refine ⟨hi.integral_prod_left, ?_⟩
  unfold moment
  rw [integral_integral_swap hi, ← integral_const_mul]
  congr 1
  ext z
  rw [integral_mul_const, int_map (P.at_mp z) _ (P.fb_int X).aestronglyMeasurable]
  rfl

lemma mean_charge (d : ℝ) :
    TwinMean P.law (fun _ a => P.charge X d a)
      (P.zCoeff X * (tentMoment * (exp (d/2) + exp (-d/2)))) := by
  have h (g k : ℝ → ℝ) (hg : Continuous g) (hk : Continuous k) :
      TwinMean P.law (fun _ a => P.moment X a.1 g * P.moment X a.2 k)
        (P.zCoeff X * ((∫ z in band, g z) * ∫ z in band, k z)) := by
    obtain ⟨ig,vg⟩ := P.int_moment X hg
    obtain ⟨ik,vk⟩ := P.int_moment X hk
    refine ⟨fun _ => ig.mul_prod ik, ShiftMean.of_eq (fun _ => ?_)⟩
    rw [integral_prod_mul (fun a => P.moment X a g) (fun a => P.moment X a k),
      vg, vk, zCoeff]
    ring
  let g (z : ℝ) := exp (z/2)
  let k (z : ℝ) := exp (-z/2)
  have hg : Continuous g := by unfold g; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)
  have hk : Continuous k := by unfold k; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)
  convert! ((h k g hk hg).mul (exp (d/2))).add ((h g k hg hk).mul (exp (-d/2))) using 1
  unfold tentMoment band g k
  ring

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

lemma mean_cellScore (R : Tracks S θ) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (χ : Color) (x y i : ℝ) :
    TwinMean P.law (P.cellScore X R χ x y i) (P.cellAvg X S θ χ i (y-x)) := by
  let d := y-x
  have sum := TwinMean.sum (s := patch S d) (fun q hq =>
    (P.mean_reward X R χ q ((mem_patch S).mp hq).1
      (ht _ ((mem_patch S).mp hq).1) x y i).mul (weight q))
  convert! sum.sub (P.mean_charge X d) using 1
  change P.cellAvg X S θ χ i d = _
  rw [cellAvg, scalar, angular, Z, mixedAvg, mixedAvg, mul_sub]
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub]
  congr 1
  simp only [kernel, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  unfold d
  ring

lemma mean_echoScore (R : Tracks S θ) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (χ : Color) (ζ g x y i : ℝ) :
    TwinMean P.law (P.echoScore X R χ ζ g x y i)
      (P.echoAvg X S θ χ ζ g i (y-x)) := by
  have h := P.mean_cellScore X R ht χ
  rw [echoAvg, show g+(y-x) = y-(x-g) by ring, show g-(y-x) = x-(y-g) by ring]
  exact (h x y i).add (((h (x-g) y (ζ*i)).add (h (y-g) x (ζ*i)).swap).mul _)

lemma mean_sortedScore (R : Tracks S θ) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (χ : Color) (ζ g x y i : ℝ) :
    TwinMean P.law (P.sortedScore X R χ ζ g x y i)
      (P.echoAvg X S θ χ ζ g i |x-y|) := by
  unfold sortedScore
  by_cases h : x < y
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
    simpa only [h, ↓reduceIte] using P.mean_echoScore X R ht χ ζ g x y i
  · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h))]
    simpa only [h, ↓reduceIte] using (P.mean_echoScore X R ht χ ζ g y x i).swap

end Palette

lemma LayoutBound.sep {S θ χ spin P X U D c ζ g}
    (h : LayoutBound S θ χ spin P X U D c ζ g)
    (ht : ∀ p ∈ S, TraceAngle p (θ p)) :
    SepBound U D (fun a b d =>
      P.echoAvg X S θ χ ζ g (mark spin a b) d + (width^2*c - X⁻¹/4)) := by
  obtain ⟨R,hR⟩ := h
  intro n s x m σ hx hsep hm
  exact TwinMean.random (s := s.offDiag) Prod.fst Prod.snd
    (fun _ hp => (Finset.mem_offDiag.mp hp).2.2)
    (fun p _ =>
      ((P.mean_sortedScore X R ht χ ζ g (x p.1) (x p.2)
        (mark spin (σ p.1) (σ p.2))).add (.const _ (width^2*c - X⁻¹/4))).mul
          (m p.1 * m p.2)) (hR n s x m σ hx hsep hm)

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Echo.Approx




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Echo

open UnitAddTorus

variable {d : Type*} [Fintype d]


private lemma mFourier_apply_add (n : d → ℤ) (x y : (UnitAddTorus d)) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp [mFourier, fourier_apply, smul_add, AddCircle.toCircle_add, Finset.prod_mul_distrib]

private lemma coboundary {p : C((UnitAddTorus d), ℂ)} (hp : p ∈ Submodule.span ℂ (Set.range mFourier)) :
    ∃ F : Finset (d → ℤ), ∀ x y : (UnitAddTorus d),
      (∀ n ∈ F, mFourier n x = 1 → mFourier n y = 1) →
      ∃ g : C((UnitAddTorus d), ℂ), ∀ z, p (z+y) - p z = g (z+x) - g z := by
  classical
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨n, rfl⟩ := h
    refine ⟨{n}, fun x y h => ?_⟩
    by_cases hx : mFourier n x = 1
    · exact ⟨0, by simp [mFourier_apply_add, h n (by simp) hx]⟩
    refine ⟨((mFourier n y - 1) / (mFourier n x - 1)) • mFourier n, fun z => ?_⟩
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mFourier_apply_add]
    field_simp [sub_ne_zero.mpr hx]
  | zero => exact ⟨∅, fun _ _ _ => ⟨0, by simp⟩⟩
  | add p q _ _ ih jh =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨H, hH⟩ := jh
    refine ⟨F ∪ H, fun x y h => ?_⟩
    obtain ⟨f, hf⟩ := hF x y (fun n hn => h n (Finset.mem_union_left _ hn))
    obtain ⟨g, hg⟩ := hH x y (fun n hn => h n (Finset.mem_union_right _ hn))
    refine ⟨f+g, fun z => ?_⟩
    simp only [ContinuousMap.add_apply]
    linear_combination hf z + hg z
  | smul a p _ ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨F, fun x y h => ?_⟩
    obtain ⟨f, hf⟩ := hF x y h
    exact ⟨a • f, fun z => by simp only [ContinuousMap.smul_apply, ← smul_sub, hf]⟩

private lemma some_step (f : C((UnitAddTorus d), ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset (d → ℤ), ∀ x y : (UnitAddTorus d),
      (∀ n ∈ F, mFourier n x = 1 → mFourier n y = 1) →
      ∃ k : ℤ, (f (k • x + y)).re < (f (k • x)).re + ε := by
  have : f ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨p, hp, hp'⟩ := Metric.mem_closure_iff.mp this (ε/3) (by positivity)
  have herr (z : (UnitAddTorus d)) : |(f z).re - (p z).re| < ε/3 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans_lt
      (by rw [← dist_eq_norm]
          exact (ContinuousMap.dist_apply_le_dist z).trans_lt hp')
  obtain ⟨F, hF⟩ := coboundary hp
  refine ⟨F, fun x y h => ?_⟩
  obtain ⟨g, hg⟩ := hF x y h
  let r (k : ℤ) := (g (k • x)).re
  have hr : BddAbove (Set.range r) :=
    ⟨‖g‖, Set.forall_mem_range.mpr fun k =>
      (Complex.re_le_norm _).trans (g.norm_coe_le_norm _)⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (Set.range_nonempty r)
    (sub_lt_self _ (show 0 < ε/3 by positivity))
  refine ⟨k, ?_⟩
  have hk' := le_csSup hr (Set.mem_range_self (k+1))
  simp only [r, add_smul, one_smul] at hk hk'
  have hstep := congrArg Complex.re (hg (k • x))
  simp only [Complex.sub_re] at hstep
  linarith only [hk, hk', hstep, abs_lt.mp (herr (k • x)), abs_lt.mp (herr (k • x + y))]

/-- Quantitative Kronecker: finite frequency conditions ensuring approximate generation. -/
lemma approx_gen {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset (d → ℤ), ∀ x y : (UnitAddTorus d),
      (∀ n ∈ F, mFourier n x = 1 → mFourier n y = 1) →
      ∃ k : ℤ, dist (k • x) y < ε := by
  classical
  obtain ⟨s, -, hs, hcov⟩ := (isCompact_univ (X := (UnitAddTorus d))).finite_cover_balls
    (show 0 < ε/3 by positivity)
  let f (t : Finset (UnitAddTorus d)) : C((UnitAddTorus d), ℂ) :=
    ⟨fun z => Metric.infDist z ↑t,
     Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt _)⟩
  choose F hF using fun t => some_step (f t) (show 0 < ε/3 by positivity)
  refine ⟨hs.toFinset.powerset.biUnion F, fun x y h => ?_⟩
  let t := hs.toFinset.filter fun z => ∃ k : ℤ, dist (k • x) z < ε/3
  have ht := Finset.mem_powerset.mpr (show t ⊆ hs.toFinset from Finset.filter_subset _ _)
  obtain ⟨k, hk⟩ := hF t x y (fun n hn => h n (Finset.mem_biUnion.mpr ⟨t, ht, hn⟩))
  change Metric.infDist (k • x + y) ↑t < Metric.infDist (k • x) ↑t + ε/3 at hk
  obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ (k • x)))
  have hz'' : z ∈ (t : Set (UnitAddTorus d)) :=
    Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hz, k, hz'⟩
  have : Metric.infDist (k • x + y) ↑t < ε/3 + ε/3 :=
    hk.trans (add_lt_add_left ((Metric.infDist_le_dist_of_mem hz'').trans_lt hz') _)
  obtain ⟨w, hw, hw'⟩ := (Metric.infDist_lt_iff ⟨z, hz''⟩).mp this
  obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hw).2
  refine ⟨l-k, ?_⟩
  rw [← dist_add_left (k • x), sub_smul, add_sub_cancel]
  linarith only [hl, hw', dist_triangle_right (l • x) (k • x + y) w]

end Echo

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Echo.Sparse




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Echo

private def tag (A x : ℝ) : Bool := by
  classical
  exact decide (∃ u, 0 < u ∧ u < x ∧ sin u = A * cos u)

private lemma tag_sep {A B x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π) (hlt : x < y)
    (ht : tag A x = tag A y)
    (he : exp (A*x+B) * cos x = exp (A*y+B) * cos y) : False := by
  have hd (z : ℝ) : HasDerivAt (fun z => exp (A*z+B) * cos z)
      (exp (A*z+B) * (A * cos z - sin z)) z := by
    convert! ((((hasDerivAt_id' z).const_mul A).add_const B).exp.mul (hasDerivAt_cos z)) using 1
    ring
  obtain ⟨v, ⟨hv,hv'⟩, he'⟩ := exists_hasDerivAt_eq_zero hlt
    (fun z _ => (hd z).continuousAt.continuousWithinAt) he (fun z _ => hd z)
  have h₁ := (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (exp_ne_zero _))).symm
  simp only [tag, decide_eq_decide] at ht
  obtain ⟨u, hu, hu', h₂⟩ := ht.mpr ⟨v, hx.trans_lt hv, hv', h₁⟩
  have := sin_pos_of_pos_of_lt_pi (x := v-u) (by linarith) (by linarith)
  rw [sin_sub, h₁, h₂] at this
  linarith

private def coverWeight (A b : ℝ) (i : ℤ × ℤ × Bool) : ℝ :=
  ((|(i.1:ℝ)| + 1)/3)^(-(3:ℝ)/2) * (exp ((|A| * π - |b| * |(i.2.1:ℝ)|)/2) * 1)

private lemma summable_coverWeight {A b : ℝ} (hb : b ≠ 0) : Summable (coverWeight A b) := by
  have h₁ : Summable (fun k : ℤ => ((|(k:ℝ)| + 1)/3)^(-(3:ℝ)/2)) := by
    simp_rw [show ∀ k : ℝ, ((|k| + 1)/3)^(-(3:ℝ)/2) =
        (|k| + 1)^(-(3:ℝ)/2) / (3:ℝ)^(-(3:ℝ)/2) from
      fun _ => Real.div_rpow (by positivity) (by norm_num) _]
    apply Summable.div_const
    rw [summable_int_iff_summable_nat_and_neg]
    have := (summable_nat_add_iff 1).mpr
      (summable_nat_rpow.mpr (by norm_num : -(3:ℝ)/2 < -1))
    constructor <;> simpa using this
  have h₂ : Summable (fun k : ℤ => exp ((|A| * π - |b| * |(k:ℝ)|)/2)) := by
    have h : Summable (fun n : ℕ => exp ((|A| * π - |b| * n)/2)) := by
      have ht : exp (-|b| / 2) < 1 := exp_lt_one_iff.mpr (by linarith [abs_pos.mpr hb])
      refine ((summable_geometric_of_lt_one (exp_pos _).le ht).mul_left (exp (|A| * π/2))).congr ?_
      intro n
      rw [← exp_nat_mul, ← exp_add]
      ring_nf
    simpa [summable_int_iff_summable_nat_and_neg] using h
  have h₃ : Summable (fun _ : Bool => (1:ℝ)) := (hasSum_fintype _).summable
  have h₄ := h₂.mul_of_nonneg h₃ (fun _ => (exp_pos _).le) (fun _ => zero_le_one)
  have h₅ := h₁.mul_of_nonneg h₄
  apply h₅ <;> intro x <;> simp only [Pi.zero_apply] <;> positivity

private lemma exp_half (p : Nat.Primes) :
    exp (logp p / 2) = √(p.val:ℝ) := by
  rw [Real.exp_half, logp, exp_log (by exact_mod_cast p.property.pos)]

private lemma cover_le {A b x : ℝ} {p : Nat.Primes} {a m : ℤ} (t : Bool)
    (hx : x ∈ Set.Icc 0 π) (ha : 2 * √(p.val:ℝ) * cos x = a)
    (hm : logp p / 2 = A*x + b*m) :
    1 / (p.val:ℝ) ≤ coverWeight A b (a, m, t) := by
  let y := logp p / 2
  have hy : 0 ≤ y := by unfold y; linarith [logp_pos p]
  have h₁ : (|(a:ℝ)| + 1)/3 ≤ exp y := by
    have : |(a:ℝ)| ≤ 2 * exp y := by
      rw [← ha, ← exp_half, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    linarith [one_le_exp_iff.mpr hy]
  have h₂ : |b| * |(m:ℝ)| ≤ y + |A| * π := calc
    _ = |y - A*x| := by rw [← abs_mul]; congr 1; unfold y; linarith
    _ ≤ |y| + |A*x| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg hy, abs_mul, abs_of_nonneg hx.1]; gcongr; exact hx.2
  simp only [coverWeight, mul_one]
  calc
    _ = exp (-logp p) := by rw [exp_neg, logp, exp_log, one_div]; exact_mod_cast p.property.pos
    _ = exp y ^ (-(3:ℝ)/2) * exp (-y/2) := by
      rw [← exp_mul, ← exp_add]; unfold y; ring_nf
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (by norm_num))
      (exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)

def reciproc (p : Nat.Primes) : ℝ := 1 / (p.val:ℝ)

private lemma recip_nonneg (p : Nat.Primes) : 0 ≤ reciproc p := by unfold reciproc; positivity

private lemma resonant_sparse (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (ht : ∀ p ∈ S, TraceAngle p (θ p))
    {A b : ℝ} (hb : b ≠ 0)
    (hr : ∀ p ∈ S, ∃ m : ℤ, logp p / 2 = A * θ p + b*m) :
    Summable (S.indicator reciproc) := by
  choose a ha using fun p : S => (ht p p.property).integral
  choose m hm using fun p : S => hr p p.property
  have he (p : S) :
      exp (A * θ p + b * (m p : ℝ)) * cos (θ p) = (a p : ℝ)/2 := by
    rw [← hm, exp_half]
    linarith only [ha p]
  let f (p : S) := (a p, m p, tag A (θ p))
  have hf : Function.Injective f := by
    intro p q h
    simp only [f, Prod.mk.injEq] at h
    have hx := (ht p p.property).mem
    have hy := (ht q q.property).mem
    have he' := he p
    rw [h.1, h.2.1, ← he] at he'
    rcases lt_trichotomy (θ p) (θ q) with hlt|heq|hgt
    · exact (tag_sep hx.1 hy.2 hlt h.2.2 he').elim
    · have hlog := hm p
      rw [heq, h.2.1, ← hm] at hlog
      have hlog' : exp (logp p) = exp (logp q) := congrArg exp (by linarith only [hlog])
      rw [logp, logp, exp_log (by exact_mod_cast p.val.property.pos),
        exp_log (by exact_mod_cast q.val.property.pos)] at hlog'
      exact Subtype.ext (Subtype.ext (by exact_mod_cast hlog'))
    · exact (tag_sep hy.1 hx.2 hgt h.2.2.symm he'.symm).elim
  rw [← summable_subtype_iff_indicator]
  refine ((summable_coverWeight (A := A) hb).comp_injective hf).of_nonneg_of_le
    (fun p => recip_nonneg p) (fun p => ?_)
  exact cover_le (tag A (θ p)) (ht p p.property).mem (ha p) (hm p)

/-- Filter ignoring sets with summable reciprocal primes. -/
def abundant : Filter Nat.Primes where
  sets := {s | Summable (sᶜ.indicator reciproc)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs h
    change Summable (sᶜ.indicator reciproc) at hs
    exact hs.of_nonneg_of_le (Set.indicator_nonneg (fun p _ => recip_nonneg p))
      (Set.indicator_le_indicator_of_subset (Set.compl_subset_compl.mpr h) recip_nonneg)
  inter_sets := by
    intro s t hs ht
    change Summable (sᶜ.indicator reciproc) at hs
    refine (hs.add ht).of_nonneg_of_le (Set.indicator_nonneg (fun p _ => recip_nonneg p)) ?_
    intro p
    by_cases h : p ∈ s <;> by_cases h' : p ∈ t <;>
      simp [Set.indicator, h, h', recip_nonneg]

instance : abundant.NeBot := by
  constructor
  intro h
  have : ∅ ∈ abundant := by rw [h]; trivial
  change Summable ((∅ : Set Nat.Primes)ᶜ.indicator reciproc) at this
  rw [Set.compl_empty, Set.indicator_univ] at this
  exact Nat.Primes.not_summable_one_div this

lemma abundant_le_cofinite : abundant ≤ cofinite := by
  intro s (hs : sᶜ.Finite)
  change Summable (sᶜ.indicator reciproc)
  exact summable_of_ne_finset_zero (s := hs.toFinset) (fun p h =>
    Set.indicator_of_notMem (mt hs.mem_toFinset.mpr h) _)

lemma no_resonance (θ : Nat.Primes → ℝ) {l β : ℝ} (hb : β ≠ 0) :
    ∀ᶠ p in abundant, TraceAngle p (θ p) →
      ∀ m : ℤ, β * logp p + l * (θ p / π) ≠ m := by
  apply resonant_sparse _ θ _ (A := -l / (π * 2 * β))
    (b := 1/(2*β)) (by simp [hb])
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    push Not
    rintro p ⟨_, m, hm⟩
    refine ⟨m, ?_⟩
    rw [← hm]
    field_simp; ring
  · intro p h
    exact (Classical.not_imp.mp h).1

end Echo

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Echo.Pair




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Echo

open UnitAddTorus

private def triple (a b c : ℝ) : UnitAddTorus (Fin 3) :=
  ![(a : UnitAddCircle), (b : UnitAddCircle), (c : UnitAddCircle)]

private lemma criterion (k : Fin 3 → ℤ) (a b c : ℝ) :
    mFourier k (triple a b c) = 1 ↔ ∃ m : ℤ, k 0 * a + k 1 * b + k 2 * c = m := by
  simp [mFourier, triple, Fin.prod_univ_succ, ← Complex.exp_add,
    Complex.exp_eq_one_iff]
  refine exists_congr fun m => ?_
  let s := k 0 * a + k 1 * b + k 2 * c
  calc
    _ ↔ (s:ℂ) * (2 * π * Complex.I) = m * (2 * π * Complex.I) := by
      unfold s; push_cast; ring_nf
    _ ↔ (s:ℂ) = m := mul_left_inj' (by simp [pi_ne_zero])
    _ ↔ s = m := by exact_mod_cast Iff.rfl

variable {θ : Nat.Primes → ℝ}

private lemma resonance (k : Fin 3 → ℤ) {p : Nat.Primes} (hp : TraceAngle p (θ p)) :
    ∀ᶠ q in abundant, TraceAngle q (θ q) →
      mFourier k (triple (logp q / logp p) (logp q / logp p * (θ p / π)) (θ q / π)) = 1 →
      mFourier k (triple 0 (1/2) 0) = 1 := by
  simp_rw [criterion]
  by_cases hz : k 0 + k 1 * (θ p / π) = 0
  · obtain ⟨n, hn⟩ := hp.even_of_relation hz
    exact Eventually.of_forall fun _ _ _ => ⟨n, by rw [hn]; push_cast; ring⟩
  · filter_upwards [no_resonance θ (l := k 2)
      (div_ne_zero hz (logp_pos p).ne')] with q hq ht h
    obtain ⟨m, hm⟩ := h
    exact (hq ht m (by rw [← hm]; ring)).elim

private lemma round_lift {n : ℤ} {a b δ : ℝ}
    (h : dist (n • (a : UnitAddCircle)) (b : UnitAddCircle) < δ) :
    ∃ m : ℤ, |n * a - b - m| < δ := by
  rw [← AddCircle.coe_zsmul, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq,
    mul_one, zsmul_eq_mul] at h
  exact ⟨_, h⟩

private lemma cos_close {n j : ℤ} {a b δ : ℝ}
    (h : |n * (a / π) - b - j| < δ) :
    |cos (2 * n.natAbs * a) - cos (2 * π * b)| < 2 * π * δ := by
  have : cos (2 * n.natAbs * a) = cos (2 * n * a) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases abs_cases (n:ℝ) with h|h <;> simp [h.1]
  rw [this, ← cos_add_int_mul_two_pi (2 * π * b) j]
  apply (abs_cos_sub_cos_le _ _).trans_lt
  convert! mul_lt_mul_of_pos_left h (show 0 < 2 * π by positivity) using 1
  nth_rw 3 [← abs_of_pos (show 0 < 2 * π by positivity)]
  rw [← abs_mul]
  congr 1
  field_simp; ring

private lemma gap_close {n m : ℤ} {p q : Nat.Primes} {δ : ℝ}
    (h : |n * (logp q / logp p) - 0 - m| < δ) :
    |2 * m.natAbs * logp p - 2 * n.natAbs * logp q| < 2 * logp p * δ := by
  have heq (a : ℤ) (b : Nat.Primes) : 2 * a.natAbs * logp b = |2 * a * logp b| := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_mul, abs_mul,
      abs_of_pos (logp_pos b), abs_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [heq, heq, abs_sub_comm]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans_lt
  have hp := logp_pos p
  have hz : 0 < 2 * logp p := by positivity
  convert! mul_lt_mul_of_pos_left h hz using 1
  rw [← abs_of_pos hz, ← abs_mul]
  congr 1
  field_simp; ring

theorem exists_pair {S : Set Nat.Primes} (hs : Sᶜ.Finite)
    (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      T < logp p ∧ T < logp q ∧
      |2 * m * logp p - 2 * n * logp q| < ε ∧
      |cos (2 * m * θ p) - (-1)| < ε ∧ |cos (2 * n * θ q) - 1| < ε := by
  have hlarge : ∀ᶠ p in abundant, p ∈ S ∧ T < logp p := by
    apply abundant_le_cofinite
    filter_upwards [hs, (finite_logp_le T).eventually_cofinite_notMem] with p hp hT
    exact ⟨hp, lt_of_not_ge (show ¬ logp p ≤ T from hT)⟩
  obtain ⟨p, hp, hp'⟩ := hlarge.exists
  obtain ⟨δ, hd, hd₁, hd₂⟩ : ∃ δ : ℝ, 0 < δ ∧
      2 * logp p * δ < min ε 1 ∧ 2 * π * (δ+δ) < min ε 1 := by
    have h₁ : ContinuousAt (fun δ => 2 * logp p * δ) 0 := by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)
    have h₂ : ContinuousAt (fun δ => 2 * π * (δ + δ)) 0 := by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)
    have this : ∀ᶠ δ : ℝ in 𝓝 0, 2 * logp p * δ < min ε 1 ∧ 2 * π * (δ+δ) < min ε 1 :=
      (h₁.eventually (gt_mem_nhds (by simp [he]))).and
        (h₂.eventually (gt_mem_nhds (by simp [he])))
    exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from eventually_mem_nhdsWithin).and
      (this.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨F, hF⟩ := approx_gen (d := Fin 3) hd
  obtain ⟨q, ⟨hq,hq'⟩, hr⟩ := (hlarge.and
    ((eventually_all_finset F).mpr (fun k _ => resonance k (ht p hp)))).exists
  let t := logp q / logp p
  obtain ⟨n, hn⟩ := hF (triple t (t * (θ p / π)) (θ q / π)) (triple 0 (1/2) 0)
    (fun k hk => hr k hk (ht q hq))
  have hn' (i : Fin 3) := (dist_le_pi_dist _ _ i).trans_lt hn
  obtain ⟨m, hm⟩ := round_lift (n := n) (a := t) (b := 0) (hn' 0)
  obtain ⟨j, hj⟩ := round_lift (n := n) (a := t * (θ p / π)) (b := 1/2) (hn' 1)
  obtain ⟨k, hk⟩ := round_lift (n := n) (a := θ q / π) (b := 0) (hn' 2)
  have hj' : |m * (θ p / π) - 1/2 - j| < δ + δ := by
    rw [show (m:ℝ) * (θ p / π) - 1/2 - j =
      (n * (t * (θ p / π)) - 1/2 - j) - (n*t-0-m) * (θ p / π) by ring]
    refine (abs_sub _ _).trans_lt (add_lt_add hj ?_)
    rw [abs_mul, abs_div, abs_of_nonneg (ht p hp).mem.1, abs_of_pos pi_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one pi_pos).mpr (ht p hp).mem.2)).trans_lt hm
  have hg := lt_min_iff.mp ((gap_close hm).trans hd₁)
  have hc := lt_min_iff.mp ((cos_close hj').trans hd₂)
  rw [show 2*π*(1/2) = π by ring, cos_pi] at hc
  have hc' := lt_min_iff.mp ((cos_close (hk.trans (lt_add_of_pos_right _ hd))).trans hd₂)
  rw [mul_zero, cos_zero] at hc'
  have hmpos : 0 < m.natAbs := by
    by_contra! h
    have := hc.2
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero, zero_mul, cos_zero] at this
    norm_num at this
  refine ⟨p, hp, q, hq, m.natAbs, n.natAbs, hmpos, ?_, hp', hq', hg.1, hc.1, hc'.1⟩
  by_contra! h
  have hlt := (abs_lt.mp hg.2).2
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero, zero_mul] at hlt
  have : (1:ℝ) ≤ m.natAbs := by exact_mod_cast hmpos
  nlinarith only [this, hlt, half_le_logp p]

end Echo

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Growth




namespace Conjectures.Bsd.SeedTests.Window

open Filter Real
open scoped Topology


def PowGrowth (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∀ᶠ x in atTop, |f x| ≤ x^n

namespace PowGrowth

variable {f g : ℝ → ℝ}

lemma const (c : ℝ) : PowGrowth (fun _ => c) :=
  ⟨1, by simpa only [pow_one] using eventually_ge_atTop |c|⟩

lemma self : PowGrowth (fun x => x) := by
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_nonneg hx, pow_one]

lemma mono (hf : PowGrowth f) (h : ∀ᶠ x in atTop, |g x| ≤ |f x|) :
    PowGrowth g := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, (h.and hn).mono fun _ hp => hp.1.trans hp.2⟩

lemma add (hf : PowGrowth f) (hg : PowGrowth g) :
    PowGrowth (fun x => f x + g x) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨max m n + 1, ?_⟩
  filter_upwards [hm, hn, eventually_ge_atTop 2] with x hf hg hx
  have h1 : 1 ≤ x := by linarith
  have h0 := zero_le_one.trans h1
  calc
    _ ≤ x ^ m + x ^ n := (abs_add_le ..).trans (add_le_add hf hg)
    _ ≤ x ^ max m n + x ^ max m n := by
      gcongr <;> simp
    _ ≤ _ := by rw [pow_succ, ← mul_two]; gcongr

lemma mul (hf : PowGrowth f) (hg : PowGrowth g) :
    PowGrowth (fun x => f x * g x) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨m+n, ?_⟩
  filter_upwards [hm, hn] with x hf hg
  rw [abs_mul, pow_add]
  exact mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)

lemma pow (hf : PowGrowth f) (n : ℕ) :
    PowGrowth (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma div_const (hf : PowGrowth f) (c : ℝ) :
    PowGrowth (fun x => f x / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const _)

lemma decay_linear (hf : PowGrowth f) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => f x * exp (-b * x)) atTop (𝓝 0) := by
  obtain ⟨n, hn⟩ := hf
  refine squeeze_zero_norm' ?_ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n b hb)
  filter_upwards [hn] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), rpow_natCast]
  gcongr

lemma decay (hf : PowGrowth f) :
    Tendsto (fun x => f x * exp (-x)) atTop (𝓝 0) := by
  simpa using decay_linear hf zero_lt_one

end PowGrowth

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.End.Gaps




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

/-- Obtain layouts with positive-polarity echoes; another layout with nearby
negative-polarity gap if given both tests. -/
private lemma pick_gaps (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    {A B : ℝ → Prop}
    (ha : ∃ T : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ S, T < logp p → ∀ k : ℕ, 0 < k → |cos (2 * k * θ p) - -1| < δ →
        A (2 * k * logp p))
    (hb : ∃ T : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ S, T < logp p → ∀ k : ℕ, 0 < k → |cos (2 * k * θ p) - - -1| < δ →
        B (2 * k * logp p))
    {G : ℝ → Prop} (hg : ∀ᶠ g in atTop, G g) {ε : ℝ} (he : 0 < ε) :
    ∃ g g', G g ∧ G g' ∧ |g-g'| ≤ ε ∧ A g ∧ B g' := by
  obtain ⟨T,δ,hδ,ha⟩ := ha
  obtain ⟨T',δ',hδ',hb⟩ := hb
  obtain ⟨U,hU⟩ := eventually_atTop.mp hg
  obtain ⟨p,hp,q,hq,m,n,hm,hn,hpl,hql,hg,hc,hc'⟩ :=
    Echo.exists_pair hS ht (max U (max T T')) (show 0 < min ε (min δ δ') by positivity)
  rw [max_lt_iff, max_lt_iff] at hpl hql
  rw [lt_min_iff, lt_min_iff] at hg hc hc'
  have aux {p} (hp : U < logp p) {m : ℕ} (hm : 0 < m) : G (2 * m * logp p) := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact hU _ (hp.le.trans (le_mul_of_one_le_left (logp_pos _).le (by linarith only [this])))
  exact ⟨_, _, aux hpl.1 hm, aux hql.1 hn, hg.1.le,
    ha p hp hpl.2.1 m hm hc.2.1,
    hb q hq hql.2.2 n hn (by rw [neg_neg]; exact hc'.2.2)⟩

variable {χ : Color} {spin : Bool} {P : Palette} {X U D c : ℝ} {G : ℝ → Prop}

lemma CellBound.gaps (h : CellBound S θ χ spin P X U D c 1)
    (h' : CellBound S θ χ spin P X U D c (-1))
    (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hg : ∀ᶠ g in atTop, G g) {ε : ℝ} (he : 0 < ε) :
    ∃ g g', G g ∧ G g' ∧ |g-g'| ≤ ε ∧
      LayoutBound S θ χ spin P X U D c 1 g ∧
      LayoutBound S θ χ spin P X U D c (-1) g' :=
  pick_gaps hS ht h h' hg he

lemma CellBound.gap (h : CellBound S θ χ spin P X U D c 1)
    (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hg : ∀ᶠ g in atTop, G g) :
    ∃ g, G g ∧ LayoutBound S θ χ spin P X U D c 1 g := by
  obtain ⟨g,g',hg,-,-,hb,-⟩ := pick_gaps (B := fun _ => True)
    (A := LayoutBound S θ χ spin P X U D c 1) hS ht h
    ⟨0, 1, zero_lt_one, by simp⟩ hg zero_lt_one
  exact ⟨g,hg,hb⟩

lemma growth_of_poly {f : ℝ → ℝ} (h : polyBound f) : PowGrowth f := by
  obtain ⟨C,n,_,hb⟩ := h
  have hg : PowGrowth (fun x => C * (1+x)^n) := (PowGrowth.const C).mul (((PowGrowth.const 1).add PowGrowth.self).pow n)
  exact hg.mono ((eventually_ge_atTop 0).mono
    (fun x hx => (hb x hx).trans (le_abs_self _)))

lemma PowGrowth.gap {f : ℝ → ℝ} (hf : PowGrowth f) (X : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g in atTop, ∀ y, g-X ≤ y → y ≤ g+X → |exp (-g/2) * f y| ≤ ε := by
  obtain ⟨n,h⟩ := hf
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 0))
  have hp : PowGrowth (fun g => (g+X)^n) := (PowGrowth.self.add (PowGrowth.const X)).pow n
  filter_upwards [eventually_ge_atTop (T+X),
    (hp.decay_linear (by norm_num : (0:ℝ) < 1/2)).eventually (ge_mem_nhds he)]
    with g hg hdec y hlo hhi
  obtain ⟨hb,hy⟩ := hT y (by linarith)
  rw [abs_mul, abs_of_pos (exp_pos _), mul_comm, show -g/2 = -(1/2)*g by ring]
  exact (mul_le_mul_of_nonneg_right (hb.trans (pow_le_pow_left₀ hy hhi n))
    (exp_pos _).le).trans hdec

lemma jitter_le (X : ℝ) : jitter X ≤ exp (-(100*X)) := by
  rw [jitter, exp_neg]
  gcongr
  exact ((Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

lemma jitWeight_le {X : ℝ} (hx : 0 ≤ X) : jitWeight X ≤ exp (-X) := calc
  _ ≤ jitter X ^ 2 := div_le_self (by positivity) (by norm_num)
  _ ≤ exp (-(100*X)) ^ 2 := pow_le_pow_left₀ (jitter_pos _).le (jitter_le _) _
  _ ≤ _ := by rw [sq, ← exp_add]; gcongr; linarith

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.End.Cancel




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


private lemma sep_pair {X D : ℝ} (hX : 100 < X) {F}
    (h : SepBound X D F) (a b : Bool) (hs : F a b X = F b a X) :
    F a b X ≤ D := by
  let x (i : Fin 2) := if i = 0 then 0 else X
  let s := (Finset.univ : Finset (Fin 2))
  have hx : 0 ≤ X := by linarith
  have sep : Separated s x := by
    constructor
    · intro i _ j _ h
      fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
      all_goals simpa [x, abs_of_nonneg hx]
    · intro i _ j _ k _ h u v hu hv _
      have aux {n : ℕ} (hn : 0 < n) : (10:ℝ) < n*X :=
        (by linarith : (10:ℝ) < X).trans_le
          (le_mul_of_one_le_left hx (by exact_mod_cast hn))
      have h₁ := aux hu
      have h₂ := aux hv
      fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
      all_goals
        fin_cases k <;> simp [x, add_mul, abs_of_pos (by linarith : (0:ℝ) < u*X),
          abs_of_pos (by linarith : (0:ℝ) < v*X)] <;> assumption
  specialize h 2 s x (fun _ => 1) (fun i => if i = 0 then a else b)
    (fun i _ => by unfold x; split <;> simp [hx]) sep (fun _ => zero_lt_one)
  rw [off, show s.offDiag = {(0,1),(1,0)} by unfold s; decide] at h
  simp [x, s, abs_of_nonneg hx] at h
  linarith

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color} {X : ℝ}

private lemma abs_echo {P : Palette} {ζ g B : ℝ}
    (h : LayoutBound S θ χ true P X X (X^10) 0 ζ g)
    (ht : ∀ p ∈ S, TraceAngle p (θ p)) (hx : 100 < X)
    (h₀ : |P.scalar X S θ X| ≤ B)
    (h₁ : |exp (-g/2) * P.scalar X S θ (g+X)| ≤ B)
    (h₂ : |exp (-g/2) * P.scalar X S θ (g-X)| ≤ B) :
    |P.angular S θ χ X +
      ζ * exp (-g/2) * (P.angular S θ χ (g+X) + P.angular S θ χ (g-X))| ≤
        X^10 + 1 + 3*B := by
  have hp := sep_pair hx (h.sep ht) false false rfl
  have hn := sep_pair hx (h.sep ht) false true rfl
  simp [mark, Palette.echoAvg, Palette.cellAvg] at hp hn
  have hi : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hx])
  rw [abs_le] at h₀ h₁ h₂ ⊢
  constructor <;> linarith only [hp,hn,hi,h₀,h₁,h₂]

private lemma scaled_mass {M g d : ℝ} (hM : 0 < M)
    (hm : mass S d ≤ M * exp (d/2)) (hd : d ≤ g+X) :
    exp (-g/2) * mass S d ≤ M * exp (X/2) := calc
  _ ≤ exp (-g/2) * (M * exp (d/2)) := by gcongr
  _ ≤ _ := by rw [mul_left_comm, ← exp_add]; gcongr; linarith

private lemma scaled_scalar (P : Palette) (hx : 0 ≤ X) {M g d C : ℝ} (hM : 0 < M)
    (hm : mass S d ≤ M * exp (d/2)) (hd : d ≤ g+X)
    (hz : |exp (-g/2) * Z S d| ≤ C) :
    |exp (-g/2) * P.scalar X S θ d| ≤ (2 * (bank X * 2))^2 * C + M * 2 := by
  rw [Palette.scalar, mul_add]
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [mul_left_comm, abs_mul]
    exact mul_le_mul (P.zCoeff_le X) hz (abs_nonneg _) (sq_nonneg _)
  · rw [mul_left_comm, abs_mul, abs_of_nonneg (jitWeight_nonneg _),
      abs_mul, abs_of_pos (exp_pos _)]
    have hmb : exp (-g/2) * |P.mixedAvg S θ (jitter X) d| ≤ M * exp (X/2) * 2 :=
      (mul_le_mul_of_nonneg_left (P.mixedAvg_le ..) (exp_pos _).le).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (scaled_mass hM hm hd) (by norm_num))
    apply (mul_le_mul (jitWeight_le hx) hmb (by positivity) (exp_pos _).le).trans
    rw [← mul_assoc, mul_left_comm, ← exp_add]
    gcongr
    exact mul_le_of_le_one_right hM.le (exp_le_one_iff.mpr (by linarith))

private lemma angular_lip (P : Palette) {M g d d' ε : ℝ} (hM : 0 < M)
    (hm : mass S d ≤ M * exp (d/2)) (hd : d ≤ g+X)
    (he : ε ≤ 1/2) (he' : M*exp (X/2) * ε ≤ 1) (hg : |d-d'| ≤ ε) :
    |exp (-g/2) * (P.angular S θ χ d - P.angular S θ χ d')| ≤ 2 := by
  rw [abs_mul, abs_of_pos (exp_pos _), abs_sub_comm]
  rw [abs_sub_comm] at hg
  apply (mul_le_mul_of_nonneg_left (P.mixedAvg_lip _ _ _ (hg.trans he)) (exp_pos _).le).trans
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_of_le_one_left (by norm_num)
    ((mul_le_mul (scaled_mass hM hm hd) hg (abs_nonneg _) (by positivity)).trans he')

private lemma cancel {x a b u v D : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : |x + u*a| ≤ D) (hb : |x - v*b| ≤ D)
    (hc : |u*(a-b)| ≤ 4) : |x| ≤ D + 4 := by
  rw [abs_le] at *
  rcases le_total 0 b with h|h
  · constructor <;> linarith [mul_nonneg hu h, mul_nonneg hv h]
  · constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos hu h,
      mul_nonpos_of_nonneg_of_nonpos hv h]

lemma angular_poly (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hf : KernelFacts S) (hs : CellShort S θ χ) :
    ∃ n : ℕ, ∀ᶠ X in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) →
      |P.angular S θ χ X| ≤ X^n := by
  obtain ⟨M,hM,hm⟩ := hf.patch_mass
  let C (X : ℝ) := 1 + |Z S X|
  let B (X : ℝ) := (2 * (bank X * 2))^2 * C X + M * 2
  have hz := growth_of_poly hf.poly_Z
  have hc : PowGrowth C :=
    (PowGrowth.const 1).add (hz.mono (.of_forall (fun _ => by simp)))
  have hp : PowGrowth (fun X => X^10 + 1 + 3*B X + 4) := by
    unfold B bank
    exact (((PowGrowth.self.pow 10).add (PowGrowth.const 1)).add ((PowGrowth.const 3).mul (((((PowGrowth.const 2).mul (((PowGrowth.const (10^5)).mul (PowGrowth.self.pow 4)).mul (PowGrowth.const 2))).pow 2).mul hc).add ((PowGrowth.const M).mul (PowGrowth.const 2))))).add (PowGrowth.const 4)
  obtain ⟨n,hp⟩ := hp
  refine ⟨n, ?_⟩
  filter_upwards [hs, hp, eventually_gt_atTop 100] with X hs hp hx P hcap hn
  apply le_trans _ ((le_abs_self _).trans hp)
  have hx0 : 0 ≤ X := by linarith only [hx]
  have hC : 0 < C X := by unfold C; positivity
  let ε := min (1/2) (1 / (M*exp (X/2)))
  have he : ε ≤ 1/2 := min_le_left ..
  have he' : M*exp (X/2) * ε ≤ 1 := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  let a g := P.angular S θ χ (g+X) + P.angular S θ χ (g-X)
  have goal : ∀ᶠ g in atTop, ∀ ζ,
      LayoutBound S θ χ true P X X (X^10) 0 ζ g →
      |P.angular S θ χ X + ζ * exp (-g/2) * a g| ≤ X^10 + 1 + 3*B X := by
    filter_upwards [hz.gap X hC] with g hg ζ hb
    have lo : g-X ≤ g+X := by linarith only [hx0]
    apply abs_echo hb ht hx
    · simpa using scaled_scalar (θ := θ) (g := 0) (C := C X) P hx0 hM (hm X)
        (by simp) (by simp [C])
    · exact scaled_scalar P hx0 hM (hm _) le_rfl (hg _ lo le_rfl)
    · exact scaled_scalar P hx0 hM (hm _) lo (hg _ le_rfl lo)
  obtain ⟨g,k,hg,hk,hgk,b,b'⟩ := (hs P hcap hn 1 (.inl rfl)).gaps
    (hs P hcap hn (-1) (.inr rfl)) hS ht goal (by unfold ε; positivity : 0 < ε)
  specialize hg 1 b
  specialize hk (-1) b'
  rw [one_mul] at hg
  rw [neg_one_mul, neg_mul, ← sub_eq_add_neg] at hk
  apply cancel (exp_pos _).le (exp_pos _).le hg hk
  unfold a
  rw [add_sub_add_comm, mul_add, show (4:ℝ) = 2+2 by norm_num]
  exact (abs_add_le ..).trans (add_le_add
    (angular_lip P hM (hm _) le_rfl he he' (by simpa))
    (angular_lip P hM (hm _) (by linarith only [hx0]) he he' (by simpa)))

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.End.Polar




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Palette

variable (P : Palette)

lemma untilt (F : ℝ → ℝ) :
    ∫ a, P.f a.1 * F a.2 ∂P.law = ∫ x, F x ∂P.base := by
  rw [law, integral_prod_mul, P.int_f, one_mul]

lemma untilt_two {F : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry F))
    {B : ℝ} (hb : ∀ x y, |F x y| ≤ B) :
    ∫ a, P.ff a * F a.1.2 a.2.2 ∂P.two =
      ∫ x, ∫ y, F x y ∂P.base ∂P.base := by
  have m : Measurable (fun a : Two => F a.1.2 a.2.2) :=
    hm.fun_comp (f := fun a : Two => (a.1.2,a.2.2)) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop))
  rw [integral_prod _ (P.intable_weighted m (fun _ => hb ..))]
  unfold ff
  simp_rw [mul_assoc, integral_const_mul]
  simp_rw [show ∀ x, (∫ a, P.f a.1 * F x a.2 ∂P.law) = ∫ y, F x y ∂P.base from
    fun _ => P.untilt _]
  exact P.untilt (fun x => ∫ y, F x y ∂P.base)

lemma mixedAvg_near (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d : ℝ) :
    |(∫ x, ∫ y, mixed S θ d (P.c x) (P.c y) ∂P.base ∂P.base) - P.mixedAvg S θ 1 d| ≤
      mass S d * (2 * (P.period * P.cap + P.period * P.cap)) := by
  rw [← P.untilt_two (by unfold Function.uncurry; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop))
    (fun x y => mixed_bound S θ d (P.c x) (P.c y)), mixedAvg_int]
  simp_rw [div_one]
  rw [← integral_sub
    (P.intable_weighted (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)) (fun _ => mixed_bound ..))
    (P.intable_weighted (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)) (fun _ => mixed_bound ..))]
  simp_rw [← mul_sub]
  apply P.abs_weighted
  intro a
  rw [abs_sub_comm]
  exact (mixed_sub ..).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (P.C_sub _) (P.C_sub _)) (by norm_num))
    (mass_nonneg S d))

end Palette

private def coin : Measure ℝ :=
  (2:ENNReal)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

private lemma coin_prob : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma int_coin (f : ℝ → ℝ) : ∫ x, f x ∂coin = (f 0 + f 1)/2 := by
  rw [coin, integral_smul_measure, integral_add_measure, integral_dirac, integral_dirac,
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  · ring
  all_goals exact integrable_dirac (by simp)

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

private lemma polar {X M B : ℝ} (hx : 1 ≤ X) (hM : 0 < M) (hm : mass S X ≤ M * exp (X/2))
    (h : ∀ P : Palette, P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) → |P.mixedAvg S θ 1 X| ≤ B)
    {a b : ℝ} (ha : a ∈ Set.Ioc 0 X) (hb : b ∈ Set.Ioc 0 X) :
    |mixed S θ X a b| ≤ 3*(B + 4*M*X) := by
  let f := mixed S θ X
  have hx₀ : 0 ≤ X := by linarith
  have step {u v : ℝ} (hu : u ∈ Set.Ioc 0 X) (hv : v ∈ Set.Ioc 0 X) :
      |(f u u + 2*f u v + f v v)/4| ≤ B + 4*M*X := by
    let P : Palette := {
      n := ⌈exp X⌉₊
      np := by positivity
      c := fun t => if t = 0 then u else v
      meas := measurable_const.ite (measurableSet_singleton _) measurable_const
      cap := X
      mem := by intro; split <;> assumption
      base := coin
      prob := coin_prob }
    have hcap : P.cap ≤ 4*X^4 := (le_self_pow₀ hx (by decide : 4 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
    have hn : P.n ≤ exp (2*X) := by
      apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
      rw [two_mul, exp_add]
      nlinarith only [hx, add_one_le_exp X]
    have hpe : exp (X/2) * P.period ≤ 1 := by
      rw [Palette.period, ← mul_div_assoc, div_le_one (by exact_mod_cast P.np)]
      exact (mul_le_of_le_one_right (exp_pos _).le
        (by norm_num [width])).trans
        ((exp_le_exp.mpr (by linarith only [hx])).trans (Nat.le_ceil _))
    have hnear := P.mixedAvg_near S θ X
    rw [show P.base = coin from rfl, int_coin, int_coin, int_coin,
      show P.c 0 = u by simp [P], show P.c 1 = v by simp [P],
      mixed_comm S θ X v u] at hnear
    have hbnd : mass S X * (2*(P.period*P.cap + P.period*P.cap)) ≤ 4*M*X := calc
      _ ≤ (M * exp (X/2)) * (2*(P.period*X + P.period*X)) :=
        mul_le_mul_of_nonneg_right hm (by have := P.period_pos; positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hpe (mul_nonneg hM.le hx₀)]
    unfold f
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h P hcap hn), abs_le.mp hnear,hbnd]
  change |f a b| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (step ha hb), abs_le.mp (step ha ha),
    abs_le.mp (step hb hb)]

theorem mixed_poly {χ : Color} (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hf : KernelFacts S) (hs : CellShort S θ χ) : MixedPoly S (colored θ χ) := by
  obtain ⟨n,h⟩ := angular_poly hS ht hf hs
  obtain ⟨M,hM,hm⟩ := hf.patch_mass
  have hg : PowGrowth (fun x => 3*(x^n + 4*M*x)) := (PowGrowth.const 3).mul ((PowGrowth.self.pow n).add (((PowGrowth.const 4).mul (PowGrowth.const M)).mul PowGrowth.self))
  obtain ⟨k,hk⟩ := hg
  apply mixedPoly_of_eventually S _ hf zero_le_one (n := k)
  filter_upwards [h, hk, eventually_ge_atTop 1] with X h hk hx a ha b hb
  have hx₀ := zero_le_one.trans hx
  rw [one_mul]
  rcases ha.1.eq_or_lt with e|ha'
  · subst a
    have he := mixed_neg_left S (colored θ χ) X 0 b
    rw [neg_zero] at he
    rw [show mixed S (colored θ χ) X 0 b = 0 by linarith only [he], abs_zero]
    positivity
  rcases hb.1.eq_or_lt with e|hb'
  · subst b
    have he := mixed_neg_right S (colored θ χ) X a 0
    rw [neg_zero] at he
    rw [show mixed S (colored θ χ) X a 0 = 0 by linarith only [he], abs_zero]
    positivity
  exact (polar hx hM (hm X) h ⟨ha',ha.2⟩ ⟨hb',hb.2⟩).trans
    (((le_abs_self _).trans hk).trans (by gcongr; linarith only))

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Lap.Exponential




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Lap

open Set

def expo (t : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x =>
    ENNReal.ofReal (t⁻¹ * exp (-t⁻¹*x))

lemma ae_expo (t : ℝ) : ∀ᵐ x ∂expo t, 0 < x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

variable {s t : ℝ}

lemma int_expo (ht : 0 < t) (f : ℝ → ℝ) :
    ∫ x, f x ∂expo t = t⁻¹ * lap f t⁻¹ := by
  rw [expo, integral_withDensity_eq_integral_toReal_smul (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop))
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ t⁻¹ * exp _), smul_eq_mul,
    mul_assoc, integral_const_mul]
  rfl

lemma mgf (ht : 0 < t) {a : ℝ} (ha : a < t⁻¹) :
    ∫ x, exp (a*x) ∂expo t = 1 / (1-a*t) := by
  rw [int_expo ht, lap]
  simp_rw [← exp_add, ← add_mul]
  rw [integral_exp_mul_Ioi (by linarith), mul_zero, exp_zero]
  rw [show -t⁻¹ + a = -(t⁻¹ * (1-a*t)) by field_simp; ring, neg_div_neg_eq]
  rw [div_mul_eq_div_div, ← mul_div_assoc, ← mul_div_assoc,
    mul_one, div_self (by positivity)]

lemma prob (ht : 0 < t) : IsProbabilityMeasure (expo t) := by
  have h : (expo t Set.univ).toReal = 1 := by
    simpa [measureReal_def] using mgf ht (show 0 < t⁻¹ by positivity)
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

lemma int_memory (ht : 0 < t) (f g : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y)
    (h₁ : ∀ x, y < x → g x = f (x-y))
    (h₂ : ∀ x, x < y → g x = 0) :
    ∫ x, g x ∂expo t = exp (-t⁻¹*y) * ∫ x, f x ∂expo t := by
  rw [int_expo ht, int_expo ht, mul_left_comm _ t⁻¹]
  congr 1
  calc
    lap g t⁻¹ =
        ∫ x in Ioi (0:ℝ), (Ioi y).indicator (fun x => exp (-t⁻¹*x) * f (x-y)) x := by
      apply integral_congr_ae
      have hn : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), x ≠ y := by rw [ae_iff]; simp
      filter_upwards [hn] with x hx
      rcases hx.lt_or_gt with hx|hx
      · rw [h₂ x hx, mul_zero, indicator_of_notMem (show x ∉ Ioi y from not_lt.mpr hx.le)]
      · rw [h₁ x hx, indicator_of_mem (mem_Ioi.mpr hx)]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_left (Ioi_subset_Ioi hy),
        ← (measurePreserving_add_left volume y).setIntegral_preimage_emb
          (MeasurableEquiv.addLeft y).measurableEmbedding,
        show (fun x => y+x) ⁻¹' Ioi y = Ioi 0 by ext; simp]
      simp [mul_add, exp_add, mul_assoc, integral_const_mul, lap]

private lemma memory₂ (hs : 0 < s) (ht : 0 < t) (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (h₁ : ∀ y x, y < x → g y x = f (x-y))
    (h₂ : ∀ y x, x < y → g y x = 0) :
    ∫ y, ∫ x, g y x ∂expo s ∂expo t = s/(s+t) * ∫ x, f x ∂expo s := by
  have he : ∫ y, exp (-s⁻¹*y) ∂expo t = s/(s+t) := by
    rw [mgf ht (by exact (neg_neg_of_pos (by positivity)).trans (by positivity)), neg_mul,
      sub_neg_eq_add]
    field_simp
  rw [← he, ← integral_mul_const]
  exact integral_congr_ae ((ae_expo t).mono
    (fun y hy => int_memory hs _ _ hy.le (h₁ y) (h₂ y)))

lemma int_distance (hs : 0 < s) (ht : 0 < t) (f : ℝ → ℝ)
    (hi : Integrable (fun z => f |z.1-z.2|) ((expo s).prod (expo t))) :
    ∫ z, f |z.1-z.2| ∂(expo s).prod (expo t) =
      s/(s+t) * (∫ x, f x ∂expo s) + t/(t+s) * ∫ y, f y ∂expo t := by
  have := prob hs
  have := prob ht
  let A := {z : ℝ × ℝ | z.2 < z.1}
  have hm : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  rw [← integral_add_compl hm hi, ← integral_indicator hm, ← integral_indicator hm.compl,
    integral_prod_symm _ (hi.indicator hm), integral_prod _ (hi.indicator hm.compl)]
  refine congrArg₂ (· + ·) (memory₂ hs ht f _ ?_ ?_) (memory₂ ht hs f _ ?_ ?_)
  · intro y x h
    simp [A, h, abs_of_pos (sub_pos.mpr h)]
  · intro y x h
    simp [A, not_lt.mpr h.le]
  · intro x y h
    simp [A, h.le, abs_sub_comm x y, abs_of_pos (sub_pos.mpr h)]
  · intro x y h
    simp [A, h]

end Lap

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Lap.Law




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Lap

/-- Choose like- or unlike-mark profile. -/
def profiles (f g : ℝ → ℝ) (a b : Bool) : ℝ → ℝ :=
  if a = b then f else g

def cut (U D : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if 100 < x ∧ x ≤ U then f x else -D

def score (t U D : ℝ) (f : ℝ → ℝ) := ∫ x, cut U D f x ∂expo t

variable {f g : ℝ → ℝ} {U D : ℝ}

lemma measurable_cut (hf : Continuous f) : Measurable (cut U D f) :=
  Measurable.ite measurableSet_Ioc hf.measurable measurable_const

lemma bounded_cut (U D : ℝ) (hf : Continuous f) : ∃ C, ∀ x, |cut U D f x| ≤ C := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := 100) (b := U)).bddAbove_image hf.abs.continuousOn
  refine ⟨max b |-D|, fun x => ?_⟩
  unfold cut
  split
  · rename_i h
    exact le_max_of_le_left (hb ⟨x, ⟨h.1.le, h.2⟩, rfl⟩)
  · exact le_max_right ..

lemma intable_cut (hf : Continuous f) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (cut U D f) μ := by
  obtain ⟨C,h⟩ := bounded_cut U D hf
  exact intable_c (measurable_cut hf).aestronglyMeasurable C h

private lemma mixture {α : Type*} [MeasurableSpace α] (G : α × α → ℝ)
    (hi : ∀ μ : Measure (α × α), [IsFiniteMeasure μ] → Integrable G μ)
    (h : ∀ ρ : Measure α, [IsProbabilityMeasure ρ] → ∫ z, G z ∂ρ.prod ρ ≤ 0)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∫ z, G z ∂μ.prod μ) + (∫ z, G z ∂μ.prod ν) +
    ((∫ z, G z ∂ν.prod μ) + (∫ z, G z ∂ν.prod ν)) ≤ 0 := by
  have : IsProbabilityMeasure ((2:ENNReal)⁻¹ • (μ+ν)) := by
    constructor
    simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  specialize h ((2:ENNReal)⁻¹ • (μ+ν))
  rw [Measure.prod_smul_right, Measure.prod_smul_left, integral_smul_measure,
    integral_smul_measure, smul_eq_mul, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,
    Measure.add_prod, Measure.prod_add, Measure.prod_add,
    integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _),
    integral_add_measure (hi _) (hi _)] at h
  linarith

lemma law_test (hf : Continuous f) (hg : Continuous g)
    (h : LawBound (patchScore U D (profiles f g)))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    score s U D f + score t U D f +
      2 * (s/(s+t) * score s U D g + t/(s+t) * score t U D g) ≤ 0 := by
  let G (z : (Bool × ℝ) × Bool × ℝ) :=
    cut U D (profiles f g z.1.1 z.2.1) |z.1.2-z.2.2|
  have hi (μ : Measure _) [IsFiniteMeasure μ] : Integrable G μ := by
    unfold G profiles
    simp_rw [apply_ite (cut U D), ite_apply]
    obtain ⟨C,hC⟩ := bounded_cut U D hf
    obtain ⟨B,hB⟩ := bounded_cut U D hg
    exact intable_c (Measurable.aestronglyMeasurable (Measurable.ite
      (measurableSet_eq_fun (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)))
      ((measurable_cut hf).fun_comp (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)))
      ((measurable_cut hg).fun_comp (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop))))) (max C B) (by
        intro z; split
        · exact le_max_of_le_left (hC _)
        · exact le_max_of_le_right (hB _))
  let L a t : Measure (Bool × ℝ) := (expo t).map (Prod.mk a)
  have hp (a : Bool) {u} (hu : 0 < u) : IsProbabilityMeasure (L a u) := by
    have := prob hu
    infer_instance
  have eq {u v} (hu : 0 < u) (hv : 0 < v) (a b : Bool) :
      ∫ z, G z ∂(L a u).prod (L b v) =
        u/(u+v) * score u U D (profiles f g a b) +
        v/(v+u) * score v U D (profiles f g a b) := by
    have := prob hu
    have := prob hv
    have := hp a hu
    have := hp b hv
    have hl a t : MeasurePreserving (Prod.mk a) (expo t) (L a t) := ⟨by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop), rfl⟩
    have hm := (hl a u).prod (hl b v)
    rw [← int_map hm G (hi _).aestronglyMeasurable]
    exact int_distance hu hv (cut U D (profiles f g a b))
      (hm.integrable_comp_of_integrable (hi _))
  have := hp false hs
  have := hp true ht
  have hh := mixture G hi (fun ρ _ => h ρ (hi _)) (L false s) (L true t)
  have half {x : ℝ} (hx : 0 < x) : x/(x+x) = 1/2 := by field_simp; ring
  rw [eq hs hs, eq hs ht, eq ht hs, eq ht ht,
    half hs, half ht, add_comm t s] at hh
  simp only [profiles, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] at hh
  linarith only [hh]

lemma law_rank (hf : Continuous f)
    (h : LawBound (patchScore U D (profiles f f)))
    {t : ℝ} (ht : 0 < t) : score t U D f ≤ 0 := by
  have hh := law_test hf hf h ht ht
  rw [show t/(t+t) = 1/2 by field_simp; ring] at hh
  linarith

end Lap

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Lap.Cut




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Lap

private lemma mgf_int {t a : ℝ} (ht : 0 < t) (ha : a < t⁻¹) :
    Integrable (fun x => exp (a*x)) (expo t) := by
  have : 0 < 1-a*t := sub_pos.mpr ((lt_div_iff₀ ht).mp (by rwa [one_div]))
  by_contra h
  exact (by positivity : 1/(1-a*t) ≠ 0) ((mgf ht ha).symm.trans (integral_undef h))

variable {A B ε : ℝ}

lemma cut_approx (n p : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {U D : ℝ} {f g : ℝ → ℝ}, Continuous f → Continuous g →
      (∀ x, 0 ≤ x → |cut U D f x - g x| ≤ X^n * (A + B*(1+x)^p)) →
      (∀ x ∈ Set.Ioc 100 (X^(n+2)), |cut U D f x - g x| ≤ ε) →
      Integrable g (expo (X^(n+1))) ∧
        |score (X^(n+1)) U D f - ∫ x, g x ∂expo (X^(n+1))| ≤ 4*ε := by
  let C := (A+B*(1+100)^p) / exp (-1*100)
  have hC : 0 ≤ C := by unfold C; positivity
  have hp : PowGrowth (fun y => (2*y)^n * (A + B*(1+2*y*(2*y)^(n+1))^p)) := (((PowGrowth.const 2).mul PowGrowth.self).pow n).mul ((PowGrowth.const A).add ((PowGrowth.const B).mul (((PowGrowth.const 1).add (((PowGrowth.const 2).mul PowGrowth.self).mul (((PowGrowth.const 2).mul PowGrowth.self).pow (n+1)))).pow p)))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hp.decay.eventually (ge_mem_nhds he))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (C/ε),
    eventually_ge_atTop (2*M)] with X hX hC' hM'
  intro U D f g hf hg h h'
  let t := X^(n+1)
  let a := t⁻¹/2
  have ht : 0 < t := by unfold t; positivity
  have ha : a < t⁻¹ := half_lt_self (by positivity)
  have hn : -1 < t⁻¹ := (by norm_num : (-1:ℝ) < 0).trans (by positivity)
  have := prob ht
  let H (x : ℝ) := X^n*C * exp (-1*x) + ε + ε * exp (a*x)
  have i₁ := (mgf_int ht hn).const_mul (X^n*C)
  have i₂ := (mgf_int ht ha).const_mul ε
  have i₃ : Integrable (fun _ => ε) (expo t) := integrable_const ε
  have iH : Integrable H (expo t) := (i₁.add i₃).add i₂
  have hb : ∀ᵐ x ∂expo t, ‖cut U D f x - g x‖ ≤ H x := by
    filter_upwards [ae_expo t] with x hx
    rw [Real.norm_eq_abs]
    unfold H
    rcases le_or_gt x 100 with hlo | hlo
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_add_of_le_of_nonneg _ he.le
      calc
        _ ≤ _ := h x hx.le
        _ ≤ X^n * (A + B*(1+100)^p) := by gcongr
        _ = X^n*C * exp (-1*100) := by
          rw [mul_assoc _ C]
          unfold C; rw [div_mul_cancel₀ _ (exp_ne_zero _)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hlo]))
          (by positivity)
    rcases le_or_gt x (X^(n+2)) with hhi | hhi
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
        (h' x ⟨hlo,hhi⟩)) (by positivity)
    apply le_add_of_nonneg_of_le (by positivity)
    let y := a*x
    have eq : x = 2*y*X^(n+1) := by
      change x = 2*(t⁻¹/2*x)*t
      field_simp
    have hy : X ≤ 2*y := by
      rw [eq, pow_succ' _ (n+1)] at hhi
      exact le_of_mul_le_mul_right hhi.le ht
    have hx' : x ≤ 2*y*(2*y)^(n+1) :=
      eq.le.trans (mul_le_mul_of_nonneg_left (by gcongr) (hX.le.trans hy))
    specialize hM y (by linarith only [hy,hM'])
    change _ * exp (-y) ≤ ε at hM
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at hM
    apply (h x hx.le).trans (le_trans _ hM)
    gcongr
  have fi := intable_cut (U := U) (D := D) hf (expo t)
  have diff : Integrable (fun x => cut U D f x - g x) (expo t) :=
    iH.mono' (fi.aestronglyMeasurable.sub hg.aestronglyMeasurable) hb
  have gi : Integrable g (expo t) := by simpa [Pi.sub_def] using fi.sub diff
  refine ⟨gi, ?_⟩
  rw [score, ← integral_sub fi gi]
  apply (norm_integral_le_of_norm_le iH hb).trans
  unfold H
  have i₄ : Integrable (fun x => X^n*C * exp (-1*x) + ε) (expo t) := i₁.add i₃
  rw [integral_add i₄ i₂, integral_add i₁ i₃, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, mgf ht hn, mgf ht ha,
    show a*t = 1/2 by unfold a; field_simp, neg_one_mul, sub_neg_eq_add]
  have : X^n*C * (1/(1+t)) ≤ ε := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ he] at hC'
    calc
      _ ≤ X^n*(X*ε) := by gcongr
      _ = ε*t := by unfold t; ring
      _ ≤ _ := by gcongr; linarith only
  linarith only [this]

end Lap

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Heat.Transfer




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


/-- Clip-radius schedule. -/
def radius (X x : ℝ) : ℝ := 3 * X^4 + X^3 * clip X x

lemma continuous_radius : Continuous fun p : ℝ × ℝ => radius p.1 p.2 := by
  unfold radius; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)

lemma measurable_radius : Measurable fun p : ℝ × ℝ => radius p.1 p.2 :=
  continuous_radius.measurable

lemma radius_mem {X : ℝ} (h : 0 ≤ X) (x : ℝ) :
    radius X x ∈ Set.Icc (2 * X^4) (4 * X^4) := by
  have hc := clip_le_left X x
  rw [abs_of_nonneg h, abs_le] at hc
  have hp := pow_nonneg h 3
  unfold radius
  constructor <;> linarith only [
    mul_le_mul_of_nonneg_left hc.1 hp, mul_le_mul_of_nonneg_left hc.2 hp]

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

private lemma bulk {X d a b M B : ℝ} (hX : 64 ≤ X) (hd : d ≤ X^13)
    (ha : X^7 ≤ a) (hb : X ≤ b)
    (hM : 0 ≤ M) (hm : mass S d ≤ M * exp (d/2)) (hk : |K S θ d| ≤ B) :
    |mixed S θ d a b - K S θ d| ≤ (128*M + 64*B) * exp (-X) := by
  have hX1 : 1 ≤ X := by linarith
  have hx := zero_le_one.trans hX1
  have hB := (abs_nonneg _).trans hk
  apply (mixed_sub_K _ _ _ ((pow_nonneg hx 7).trans ha) (hx.trans hb)).trans
  rw [add_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right hm (by positivity)).trans
    calc
      _ = 128*M * exp (d/2 + -(a^2/16)) := by rw [exp_add]; ring
      _ ≤ _ := by
        have h₁ : X ≤ X^13 := le_self_pow₀ hX1 (by decide)
        have h₂ : (X^7)^2 ≤ a^2 := by gcongr
        gcongr
        linarith only [hd, h₁, h₂, mul_le_mul_of_nonneg_right hX (pow_nonneg hx 13), hx]
  · rw [← mul_assoc, mul_comm _ (64:ℝ)]
    gcongr
    have h₁ : X^2 ≤ b^2 := by gcongr
    linarith only [h₁, hx, mul_le_mul_of_nonneg_right hX hx]

lemma transfer_bound {X d a z M B : ℝ} (hX : 64 ≤ X) (hd : d ≤ X^13)
    (ha : 2 * X^4 ≤ a) (hz : 1 ≤ z)
    (hM : 0 ≤ M) (hm : mass S d ≤ M * exp (d/2)) (hk : MixedBound S θ d B) :
    |(∫ x, mixed S θ d a (z * radius X x) ∂gauss) - K S θ d| ≤
      (128*M + 72*B) * exp (-X) := by
  have h₁ : 1 ≤ X := by linarith
  have hx : 0 < X := by linarith
  have hB := (abs_nonneg _).trans hk.1
  let t := z * X^3
  let u := √(1+t^2)
  have ht : X^3 ≤ t := le_mul_of_one_le_left (by positivity) hz
  have ht' := (one_le_pow₀ h₁).trans ht
  have hu : 0 < u := by unfold u; positivity
  have hu' : u^2 = 1+t^2 := sq_sqrt (by positivity)
  have tu : t ≤ u := by nlinarith only [hu, hu']
  have ut : u ≤ 3*t := by nlinarith only [hu, hu', ht']
  let b := (3*t*X)/u
  have hub : u*b = 3*t*X := mul_div_cancel₀ _ hu.ne'
  have hb : X ≤ b := (le_div_iff₀ hu).mpr (by rw [mul_comm X]; gcongr)
  let f (x : ℝ) :=
    mixed S θ d a (z * radius X x) - mixed S θ d a (u*b + t*x)
      + mixed S θ d (u*a + t*x) b - K S θ d
  have heq : ∫ x, f x ∂gauss =
      (∫ x, mixed S θ d a (z * radius X x) ∂gauss) - K S θ d := by
    have i₁ : Integrable (fun x => mixed S θ d a (z * radius X x)) gauss :=
      intable_c (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; have := @continuous_radius; have := @measurable_radius; fun_prop)) B (fun _ => hk.2 ..)
    have i₂ : Integrable (fun x => mixed S θ d a (u*b + t*x)) gauss :=
      intable_c (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; have := @continuous_radius; have := @measurable_radius; fun_prop)) B (fun _ => hk.2 ..)
    have i₃ : Integrable (fun x => mixed S θ d (u*a + t*x) b) gauss :=
      intable_c (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; have := @continuous_radius; have := @measurable_radius; fun_prop)) B (fun _ => hk.2 ..)
    unfold f
    rw [integral_sub _ (integrable_const _), integral_add _ i₃,
      integral_sub i₁ i₂, integral_const, probReal_univ, one_smul,
      mixed_heat S θ d a b t hu hu', sub_add_cancel]
    · exact i₁.sub i₂
    · exact (i₁.sub i₂).add i₃
  have hf (x : ℝ) : |f x| ≤ 4*B := by
    unfold f
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hk.1,
      abs_le.mp (hk.2 a (z * radius X x)), abs_le.mp (hk.2 a (u*b + t*x)),
      abs_le.mp (hk.2 (u*a + t*x) b)]
  have hf' (x : ℝ) (h : |x| ≤ X) : |f x| ≤ (128*M + 64*B) * exp (-X) := by
    have : z * radius X x = u*b + t*x := by
      rw [radius, clip_of_abs_le h, hub]
      unfold t
      ring
    unfold f
    rw [this, sub_self, zero_add]
    apply bulk hX hd _ hb hM hm hk.1
    have ht0 := zero_le_one.trans ht'
    calc
      _ = X^3 * X^4 := by ring
      _ ≤ t * X^4 := by gcongr
      _ = t * (2 * X^4) + t * (-(X^4)) := by ring
      _ ≤ _ := by
        have : -(X^4) ≤ x := (neg_le_neg (le_self_pow₀ h₁ (by decide))).trans (abs_le.mp h).1
        gcongr
  rw [← heq]
  apply (gauss_split hx.le (by positivity) hf hf').trans
  have he : exp (-(X^2/8)) ≤ exp (-X) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hX hx.le, hx]
  linarith only [mul_le_mul_of_nonneg_left he hB]

theorem transfer (hf : KernelFacts S) (hp : MixedPoly S θ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ d ∈ Set.Icc 0 (X^13), ∀ a ≥ 2 * X^4, ∀ z ≥ 1,
      |(∫ x, mixed S θ d a (z * radius X x) ∂gauss) - K S θ d| ≤ ε := by
  obtain ⟨C,n,hC,hk⟩ := hp
  obtain ⟨M,hM,hm⟩ := hf.patch_mass
  have hp : PowGrowth (fun X => 128*M + 72*(C*(1+X^13)^n)) := ((PowGrowth.const 128).mul (PowGrowth.const M)).add ((PowGrowth.const 72).mul ((PowGrowth.const C).mul (((PowGrowth.const 1).add (PowGrowth.self.pow 13)).pow n)))
  filter_upwards [eventually_ge_atTop 64, hp.decay.eventually (ge_mem_nhds he)]
    with X hX he d hd a ha z hz
  apply (transfer_bound hX hd.2 ha hz hM.le (hm d) _).trans he
  apply (hk d hd.1).mono
  have := hd.1
  gcongr
  exact hd.2

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Lap.Short




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


/-- A continuous kernel agreeing pointwise with (closed) convex combinations
of heat averages. -/
structure HeatAvg (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (X : ℝ) (J : ℝ → ℝ) : Prop where
  cont : Continuous J
  bound : ∀ (d c B : ℝ), (∀ a ≥ 2 * X^4, ∀ z ≥ 1,
    |(∫ x, mixed S θ d a (z * radius X x) ∂gauss) - c| ≤ B) →
    |J d - c| ≤ B

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

lemma HeatAvg.le {X d B : ℝ} {J} (hj : HeatAvg S θ X J) (h : MixedBound S θ d B) : |J d| ≤ B := by
  simpa using hj.bound d 0 B (fun _ _ _ _ => by
    rw [sub_zero]
    exact abs_int_le fun _ => h.2 ..)

namespace Lap

lemma short_score (hf : KernelFacts S) (hp : MixedPoly S θ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {J U}, HeatAvg S θ X J → X^13 ≤ U →
      (X^12)⁻¹ * lap (K S θ) (X^12)⁻¹ ≤ score (X^12) U 0 J + 4*ε := by
  have tr := transfer hf hp he
  obtain ⟨C,n,hC,hb⟩ := hp
  filter_upwards [eventually_ge_atTop 1, tr,
    cut_approx 11 n (A := 0) (B := 2*C) le_rfl (by positivity) he] with X hX tr ha
  intro J U hj hU
  have hx := zero_lt_one.trans_le hX
  have ht : 0 < X^12 := by positivity
  rw [← int_expo ht]
  apply sub_le_iff_le_add'.mp
  apply (le_abs_self _).trans
  rw [abs_sub_comm]
  refine (ha hj.cont (continuous_K _ _) ?_ ?_).2
  · intro d hd
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hX))
    rw [zero_add, mul_assoc, two_mul]
    apply (abs_sub ..).trans (add_le_add _ (hb d hd).1)
    unfold cut; split
    · exact hj.le (hb d hd)
    · rw [neg_zero, abs_zero]; positivity
  · rintro d ⟨hd,hd'⟩
    rw [cut, ite_eq_left (And.intro hd (hd'.trans hU))]
    exact hj.bound _ _ _ (tr d ⟨by linarith only [hd],hd'⟩)

end Lap

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.End.Hot




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Palette

/-- The Gaussian palette used on large layouts. -/
def hot {X : ℝ} (hx : 0 < X) : Palette where
  n := 1
  np := zero_lt_one
  c := radius X
  meas := by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; have := @continuous_radius; have := @measurable_radius; fun_prop)
  cap := 4*X^4
  mem := fun x => ⟨lt_of_lt_of_le (by positivity) (radius_mem hx.le x).1,
    (radius_mem hx.le x).2⟩
  base := gauss
  prob := inferInstance

-- One-sided tilted averaging.
private lemma tilted_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f w : Ω → ℝ} {c B : ℝ} (hi : Integrable f μ)
    (hw : Integrable w μ) (hw' : ∫ a, w a ∂μ = 1)
    (h : ∀ a, |f a - w a * c| ≤ w a * B) :
    |(∫ a, f a ∂μ) - c| ≤ B := by
  have he : ∫ a, w a * c ∂μ = c := by rw [integral_mul_const, hw', one_mul]
  rw [← he, ← integral_sub hi (hw.mul_const _)]
  exact abs_int_bound _ (hw.mul_const B) h (by rw [integral_mul_const, hw', one_mul])

variable (P : Palette)

lemma f_int : Integrable (fun a => P.f a.1) P.law :=
  measurePreserving_fst.integrable_comp_of_integrable P.intable_f

lemma tilt_two {F : Style → Style → ℝ} {c B M : ℝ}
    (hm : Measurable (Function.uncurry F)) (hM : ∀ a b, |F a b| ≤ M)
    (h : ∀ a u, |(∫ v, F a (u,v) ∂P.base) - c| ≤ B) :
    |(∫ p, P.ff p * F p.1 p.2 ∂P.two) - c| ≤ B := by
  have hi := P.intable_weighted (F := fun p => F p.1 p.2) hm (fun _ => hM ..)
  rw [integral_prod _ hi]
  apply tilted_bound hi.integral_prod_left P.f_int P.law_f
  intro a
  simp only [ff, mul_assoc, integral_const_mul]
  rw [← mul_sub, abs_mul, abs_of_pos (P.f_pos _)]
  apply mul_le_mul_of_nonneg_left _ (P.f_pos _).le
  have hm' : Measurable (F a) := hm.fun_comp (f := fun b => (a,b)) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; have := @continuous_radius; have := @measurable_radius; fun_prop))
  have hi' : Integrable (fun b => P.f b.1 * F a b) (P.unif.prod P.base) :=
    intable_of_bound _ (P.f_int.mul_const M)
      (Measurable.aestronglyMeasurable ((P.meas_f.fun_comp measurable_fst).mul hm'))
      (fun b => by
        rw [abs_mul, abs_of_pos (P.f_pos _)]
        exact mul_le_mul_of_nonneg_left (hM _ _) (P.f_pos _).le)
  rw [law, integral_prod _ hi']
  apply tilted_bound hi'.integral_prod_left P.intable_f P.int_f
  intro u
  dsimp only
  rw [integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (P.f_pos _)]
  exact mul_le_mul_of_nonneg_left (h _ _) (P.f_pos _).le

lemma hot_mean (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) {X : ℝ} (hx : 0 < X) :
    HeatAvg S θ X ((hot hx).mixedAvg S θ 1) := by
  refine ⟨cont_mixedAvg .., fun d c B h => ?_⟩
  rw [mixedAvg_int]
  simp_rw [div_one]
  let Q := hot hx
  apply Q.tilt_two (F := fun a b => mixed S θ d (Q.C a) (Q.C b))
    (by unfold Function.uncurry; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; have := @continuous_radius; have := @measurable_radius; fun_prop)) (fun _ _ => mixed_bound ..)
  intro a u
  exact h (Q.C a)
    (((radius_mem hx.le _).1).trans (le_mul_of_one_le_left (Q.mem _).1.le (Q.z_lower _)))
    (Q.z u) (Q.z_lower _)

end Palette

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Lap.Scalar




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Lap

variable (S : Set Nat.Primes)

/-- Full score kernel. `z` is storage-squared, `c` rank correction,
`J` average mixed kernel, `i` like-mark sign ±1. -/
def profile (X z c : ℝ) (J : ℝ → ℝ) (i : ℝ) (d : ℝ) : ℝ :=
  (z * Z S d + (c-X⁻¹)) + i * J d

lemma cont_profile {J : ℝ → ℝ} (h : Continuous J) (X z c i : ℝ) :
    Continuous (profile S X z c J i) :=
  (((continuous_Z _).const_mul _).add_const _).add (h.const_mul _)

variable {S}

lemma scalar_score (hf : KernelFacts S) (n : ℕ) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {U D z : ℝ} {J : ℝ → ℝ}, X^(n+2) ≤ U → |D| ≤ X^n → |z| ≤ X^n →
      Continuous J → ∀ i, c + i * score (X^(n+1)) U 0 J ≤
        score (X^(n+1)) U D (profile S X z c J i) + 6*ε := by
  obtain ⟨C,p,hC,hZ⟩ := hf.poly_Z
  obtain ⟨M,hM,hl⟩ := hf.lap_Z
  have htend : Tendsto (fun X : ℝ => (X^(n+1))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop (by omega))
  filter_upwards [htend.eventually hl, eventually_ge_atTop 1,
    eventually_ge_atTop ε⁻¹, eventually_ge_atTop (M/ε),
    cut_approx n p (A := 2+|c|) (by positivity) hC.le he] with X hl hX hi hM' ha
  intro U D z J hU hD hz hJ i
  let t := X^(n+1)
  have hx := zero_lt_one.trans_le hX
  have ht : 0 < t := by unfold t; positivity
  have := prob ht
  let g (d : ℝ) := z * Z S d + (c-X⁻¹)
  have hg : Continuous g := ((continuous_Z _).const_mul _).add_const _
  have hb (x : ℝ) (h : 0 ≤ x) :
      |cut U D g x - g x| ≤ X^n * (2 + |c| + C*(1+x)^p) := by
    unfold cut
    split
    · rw [sub_self, abs_zero]; positivity
    have hb₀ : |c-X⁻¹| ≤ X^n * (|c|+1) :=
      (abs_sub ..).trans ((add_le_add le_rfl (by
        rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hX)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hX)))
    unfold g
    apply (abs_sub ..).trans
    rw [abs_neg]
    calc
      _ ≤ X^n + (X^n * (C*(1+x)^p) + X^n * (|c|+1)) := add_le_add hD ((abs_add_le ..).trans (add_le_add
          (by rw [abs_mul]; gcongr; exact hZ x h) hb₀))
      _ = _ := by ring
  obtain ⟨gi,herr⟩ := ha hg hg hb (by
    rintro x ⟨h,h'⟩
    rw [cut, ite_eq_left (And.intro h (h'.trans hU)), sub_self, abs_zero]
    exact he.le)
  have zi : Integrable (fun d => z * Z S d) (expo t) := by
    simpa [g, Pi.sub_def] using gi.sub (integrable_const (c-X⁻¹))
  change |score t U D g - (∫ d, z * Z S d + (c-X⁻¹) ∂expo t)| ≤ 4*ε at herr
  rw [integral_add zi (integrable_const _), integral_const, probReal_univ,
    one_smul, integral_const_mul, int_expo ht] at herr
  have herr' : |z * (t⁻¹ * lap (Z S) t⁻¹)| ≤ ε := calc
    _ ≤ X^n * (t⁻¹*M) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht)]
      apply mul_le_mul hz (mul_le_mul_of_nonneg_left hl (by positivity))
        (by positivity) (by positivity)
    _ = M/X := by unfold t; rw [pow_succ]; field_simp
    _ ≤ ε := (div_le_iff₀ hx).mpr (by rw [mul_comm]; exact (div_le_iff₀ he).mp hM')
  have eq : score t U D (profile S X z c J i) = score t U D g + i * score t U 0 J := by
    rw [score, score, score, ← integral_const_mul, ← integral_add
      (intable_cut hg (expo t)) ((intable_cut hJ (expo t)).const_mul _)]
    congr 1
    ext d
    unfold cut
    split
    · rfl
    · simp
  rw [eq]
  have hi' : X⁻¹ ≤ ε := by simpa using one_div_le_one_div_of_le (inv_pos.mpr he) hi
  linarith only [hi', abs_le.mp herr, abs_le.mp herr']

end Lap

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Lap.End




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


open Lap

variable (S : Set Nat.Primes)

def testProf (X z : ℝ) (J : ℝ → ℝ) :=
  profiles (profile S X z 0 J 1) (profile S X z 0 J (-1))

def rankProf (X z r : ℝ) (J : ℝ → ℝ) :=
  let f := profile S X z (width^2*r) J 1
  profiles f f

def LargeBounds (θ : Nat.Primes → ℝ) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < r → ∃ c' ≥ c, ∃ k : ℕ, 11 ≤ k ∧
    ∀ᶠ X in atTop, ∃ z J, HeatAvg S θ X J ∧ |z| ≤ X^11 ∧
      SepBound (X^(k+3)) (X^10) (testProf S X z J) ∧
      SepBound (X^(k+3)) (X^k) (rankProf S X z c' J)

private lemma combine {s t ε P Q R W I J : ℝ}
    (hs : 0 < s) (ht : 4*s ≤ t) (he : 0 < ε)
    (h : P + Q + 2 * (s/(s+t)*R + t/(s+t)*W) ≤ 0)
    (hp : 0 + 1*I ≤ P + 6*ε)
    (hq : 0 + 1*J ≤ Q + 6*ε)
    (hr : 0 + -1*I ≤ R + 6*ε)
    (hw : 0 + -1*J ≤ W + 6*ε) :
    I ≤ J + 48*ε := by
  have hp' : 0 < t := by linarith
  have hd : 0 < t-s := by linarith
  field_simp at h
  apply le_of_mul_le_mul_left _ hd
  linarith only [h,
    mul_le_mul_of_nonneg_left (add_le_add hp hq) (add_nonneg hs.le hp'.le),
    mul_le_mul_of_nonneg_left hr hs.le, mul_le_mul_of_nonneg_left hw hp'.le,
    mul_le_mul_of_nonneg_right (show 3*s ≤ t by linarith) he.le]

private lemma scaled {θ r} (hf : KernelFacts S) (hp : MixedPoly S θ) (hb : LargeBounds S θ r)
    {c ε : ℝ} (hc : c < r) (he : 0 < ε) :
    ∀ᶠ X in atTop, (X^12)⁻¹ * lap (K S θ) (X^12)⁻¹ ≤ -(width^2)*c + 58*ε := by
  obtain ⟨c',hc',k,hk,h⟩ := hb c hc
  filter_upwards [h, Thin.lift_law (k+3), short_score hf hp he,
    scalar_score hf 11 0 he, scalar_score hf (k+1) 0 he, scalar_score hf (k+1) (width^2*c') he,
    eventually_ge_atTop 4] with X h lift short testS testT rankT hX
  obtain ⟨z,J,hj,hz,htest,hrank⟩ := h
  have hx : 0 < X := by linarith only [hX]
  have hx1 : 1 ≤ X := by linarith only [hX]
  let s := X^12
  let t := X^(k+1+1)
  let U := X^(k+3)
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < t := by unfold t; positivity
  have hu : X^13 ≤ U := pow_le_pow_right₀ hx1 (by omega)
  have hpow : X^11 ≤ X^(k+1) := pow_le_pow_right₀ hx1 (by omega)
  have hst : 4*s ≤ t := calc
    _ ≤ X*s := by gcongr
    _ = X^13 := by unfold s; ring
    _ ≤ t := pow_le_pow_right₀ hx1 (by omega)
  have hD (n : ℕ) : |X * X^n| ≤ X^(n+1) := by rw [abs_of_pos (by positivity), ← pow_succ']
  specialize testS hu (hD 10) hz hj.cont
  specialize testT (U := U) le_rfl ((hD 10).trans hpow) (hz.trans hpow) hj.cont
  specialize rankT (U := U) le_rfl (hD k) (hz.trans hpow) hj.cont 1
  have cont c i := cont_profile S hj.cont X z c i
  have hs' : score s U 0 J ≤ score t U 0 J + 48*ε :=
    combine hs hst he
      (law_test (cont 0 1) (cont 0 (-1)) (lift _ (by positivity) _ htest) hs ht)
      (testS 1) (testT 1) (testS (-1)) (testT (-1))
  have ht' := law_rank (cont (width^2*c') 1) (lift _ (by positivity) _ hrank) ht
  linarith only [hs',ht',rankT,short hj hu, mul_le_mul_of_nonneg_left hc' (sq_nonneg width)]

theorem radial_of_large {θ r} (hf : KernelFacts S) (hp : MixedPoly S θ) (hb : LargeBounds S θ r) :
    RadialScores S θ r := by
  refine ⟨hp.poly_K, fun c hc => ?_⟩
  obtain ⟨c',hcc,hc'⟩ := exists_between hc
  have he : 0 < width^2*(c'-c)/58 :=
    div_pos (mul_pos (pow_pos width_pos _) (sub_pos.mpr hcc)) (by norm_num)
  have hl : Tendsto (fun σ : ℝ => σ⁻¹ ^ ((12:ℕ):ℝ)⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_inv_nhdsGT_zero
  filter_upwards [hl.eventually (scaled S hf hp hb hc' he), self_mem_nhdsWithin] with σ h hσ
  rw [rpow_inv_natCast_pow (inv_nonneg.mpr (Set.mem_Ioi.mp hσ).le) (by decide), inv_inv] at h
  exact h.trans (by apply le_of_eq; ring)

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.End.Large




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color}

lemma Palette.growth (P : Palette) (hp : MixedPoly S θ) (t : ℝ) :
    PowGrowth (P.mixedAvg S θ t) := by
  obtain ⟨C,n,hC,h⟩ := hp
  exact growth_of_poly ⟨C,n,hC,fun d hd => P.mixedAvg_bound _ _ _ (h d hd)⟩

private lemma tiny_jitter (hp : MixedPoly S θ) (k : ℕ) :
    ∀ᶠ X in atTop, ∀ P : Palette, ∀ d ∈ Set.Icc 0 (X^k),
      |jitWeight X * P.mixedAvg S θ (jitter X) d| ≤ X⁻¹ / 4 := by
  obtain ⟨C,n,hC,h⟩ := hp
  have hg : PowGrowth (fun X => C * (1+X^k)^n * X) := ((PowGrowth.const C).mul (((PowGrowth.const 1).add (PowGrowth.self.pow k)).pow n)).mul PowGrowth.self
  filter_upwards [eventually_gt_atTop 0,
    hg.decay.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with X hx hx' P d hd
  rw [abs_mul, abs_of_nonneg (jitWeight_nonneg _)]
  have hm := P.mixedAvg_bound _ _ (jitter X) (h d hd.1)
  calc
    _ ≤ exp (-X) * (C * (1+X^k)^n) := by
      have := hd.1
      apply mul_le_mul (jitWeight_le hx.le) (hm.trans _) (abs_nonneg _) (exp_pos _).le
      gcongr
      exact hd.2
    _ ≤ _ := by
      apply le_of_mul_le_mul_right _ hx
      rw [div_mul_eq_mul_div, inv_mul_cancel₀ hx.ne']
      linarith only [hx']

lemma SepBound.weaken {U D : ℝ} {F G} (h : SepBound U D F)
    (hle : ∀ a b d, d ∈ Set.Icc 0 U → G a b d ≤ F a b d) :
    SepBound U D G := by
  intro n s x m σ hx hs hm
  apply le_trans _ (h n s x m σ hx hs hm)
  apply Finset.sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hm _).le (hm _).le)
  apply hle
  obtain ⟨hi,hj,-⟩ := Finset.mem_offDiag.mp hp
  have ⟨hi,hi'⟩ := hx _ hi
  have ⟨hj,hj'⟩ := hx _ hj
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith,by linarith⟩⟩

private lemma CellBound.wide (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hf : KernelFacts S) (hp : MixedPoly S θ) (hp' : MixedPoly S (colored θ χ))
    {spin P X U D c} (h : CellBound S θ χ spin P X U D c 1) (hx : 0 < X)
    (hj : ∀ d ∈ Set.Icc 0 U, |jitWeight X * P.mixedAvg S θ (jitter X) d| ≤ X⁻¹ / 4) :
    SepBound U D (fun a b => Lap.profile S X (P.zCoeff X) (width^2*c)
      (P.angular S θ χ) (mark spin a b)) := by
  have hg (i) : PowGrowth (P.cellAvg X S θ χ i) :=
    (((PowGrowth.const _).mul (growth_of_poly hf.poly_Z)).add
      ((PowGrowth.const _).mul (P.growth hp _))).add ((PowGrowth.const _).mul (P.growth hp' _))
  have he : 0 < X⁻¹ / 4 := by positivity
  obtain ⟨g,hg,hb⟩ := h.gap hS ht (eventually_all.mpr (fun a =>
    eventually_all.mpr (fun b => (hg (mark spin a b)).gap U he)))
  apply (hb.sep ht).weaken
  intro a b d hd
  obtain ⟨hd₀,hd₁⟩ := hd
  have hl := (abs_le.mp (hg a b (g+d) (by linarith) (by linarith))).1
  have hr := (abs_le.mp (hg a b (g-d) (by linarith) (by linarith))).1
  rw [Lap.profile, Palette.echoAvg, one_mul, Palette.cellAvg, Palette.scalar]
  linarith only [hl,hr,(abs_le.mp (hj d ⟨hd₀,hd₁⟩)).1]

lemma z_size : ∀ᶠ X in atTop, ∀ P : Palette, |P.zCoeff X| ≤ X^11 := by
  filter_upwards [eventually_ge_atTop (10^12)] with X hx P
  have hx' : 1 ≤ X := by linarith
  calc
    _ ≤ (2*(bank X * 2))^2 := P.zCoeff_le _
    _ = (4*10^5)^2 * X^8 := by unfold bank; ring
    _ ≤ X^3 * X^8 := by
      gcongr
      exact ((by norm_num : (4*(10:ℝ)^5)^2 ≤ 10^12).trans hx).trans
        (le_self_pow₀ hx' (by decide))
    _ = _ := by ring

theorem CellTests.radial {r} (h : CellTests S θ χ r)
    (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p)) (hf : KernelFacts S) :
    RadialScores S (colored θ χ) r := by
  have hp := mixed_poly hS ht hf h.raw
  rw [show colored θ clear = θ by ext; simp [colored, clear]] at hp
  have hp' := mixed_poly hS ht hf h.twist
  apply radial_of_large S hf hp'
  intro c hc
  obtain ⟨c',hc',k,hk,hl⟩ := h.long c hc
  refine ⟨c',hc',k,hk,?_⟩
  filter_upwards [hl, eventually_gt_atTop 0, z_size, tiny_jitter hp (k+3)]
    with X hl hx hz hj
  let P := Palette.hot hx
  obtain ⟨htest,hrank⟩ := hl P le_rfl (fun a => (radius_mem hx.le a).1) rfl
  refine ⟨P.zCoeff X, P.angular S θ χ, Palette.hot_mean S (colored θ χ) hx, hz P, ?_, ?_⟩
  · apply (htest.wide hS ht hf hp hp' hx (hj P)).weaken
    intro a b d _
    by_cases e : a = b <;> simp [testProf, Lap.profiles, mark, e]
  · apply (hrank.wide hS ht hf hp hp' hx (hj P)).weaken
    intro a b d _
    simp [rankProf, Lap.profiles, mark]

end Conjectures.Bsd.SeedTests.Window

