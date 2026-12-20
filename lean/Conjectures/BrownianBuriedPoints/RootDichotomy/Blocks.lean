import Conjectures.BrownianBuriedPoints.RootDichotomy.Placement
import Conjectures.BrownianBuriedPoints.RootDichotomy.Payment
import Conjectures.BrownianBuriedPoints.Clock.Motion
import Conjectures.BrownianBuriedPoints.Clock.Series
import Conjectures.BrownianBuriedPoints.Clock.Foundation.Gaussian

/-
SPDX-License-Identifier: Apache-2.0
Dyadic bounds on the initial offset and the time needed to exit the outer
circle. Uses the Goldbach community Clock and FiniteContact modules.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {δ p : ℝ} {m j H : ℕ} {N : Set ℕ}

def stamp (m : ℕ) := sizeAt (m^4) ^ 2

lemma stamp_pos (m : ℕ) : 0 < stamp m := sq_pos_of_pos (size_pos _)
lemma stamp_le (m : ℕ) : stamp m ≤ 1 :=
  pow_le_one₀ (size_pos _).le (ClockAux.dy_le _)

lemma stamp_gap (hm : 2 ≤ m) : stamp m / 4 ≤ stamp m - stamp (4*m) := by
  have hp : 0 < m^4 := by positivity
  have hn : m^4 + 1 ≤ (4*m)^4 := by norm_num [mul_pow]; omega
  have h := pow_le_pow_left₀ (size_pos _).le (size_strict.antitone hn) 2
  rw [size_next] at h
  unfold stamp
  linarith [sq_nonneg (sizeAt (m^4))]

lemma size_add (a b : ℕ) : sizeAt (a+b) = sizeAt a * sizeAt b := pow_add _ _ _

lemma slow (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (m : ℕ) :
    (P.prod P).real {f | ‖X f (stamp m / 4)‖ ≤ sizeAt (outside m)} ≤ sizeAt m := by
  let r := sizeAt m
  let R := sizeAt (outside m)
  have hr : 0 < r := size_pos _
  have hR : 0 < R := size_pos _
  have he : R = sizeAt (m^4) * r / 2 := by unfold R outside; rw [size_next,size_add]
  have ht : r⁻¹ ^ 4 * (R*r)^2 = stamp m / 4 := by rw [he,stamp]; field_simp; ring
  have h := ClockFoundation.gaussian_disk hB (mul_pos hR hr) (inv_pos.mpr hr)
  rw [ht,show r⁻¹*(R*r) = R by field_simp] at h
  refine h.trans ?_
  change 1 / (2*r⁻¹^2) ≤ r
  have hle : r ≤ 1 := ClockAux.dy_le m
  field_simp
  linarith

lemma small_start (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (hδ : 0 < δ) :
    ∀ᵐ f ∂P.prod P, ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, j + 4*m ≤ m^4 →
      ‖X f (stamp m)‖ ≤ δ * sizeAt j := by
  let c (m : ℕ) : ℝ≥0 := ⟨stamp m,(stamp_pos m).le⟩
  let E (m : ℕ) := scaleMap2 (c m) ⁻¹' ClockAux.large (sizeAt m)
  let C := 2*(ClockAux.fourth P * 256^4)
  have hC : 0 ≤ C := by unfold C ClockAux.fourth; positivity
  have he (m) : (P.prod P) (E m) ≤ ENNReal.ofReal (C*(ClockAux.dy m)^4) := by
    have hp := size_pos m
    have hl : 0 < (c m : ℝ) := stamp_pos _
    have law := measurePreserving_scaleMap2 hB (NNReal.coe_pos.mp hl).ne'
    refine (law.measure_preimage_le _).trans ((ClockAux.large_bound hB hp).trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le (ClockAux.dy_le m) (by decide : 4 ≤ 12)) hC)
  have hev := ae_eventually_notMem (s := E) ((tsum_le_tsum he).trans_lt (ClockAux.dy_sum hC)).ne
  filter_upwards [hev] with f hf
  filter_upwards [hf,ClockAux.dy_tends.eventually (gt_mem_nhds hδ)] with m hm hs j hj
  have hb : ‖X (scaleMap2 (c m) f) 1‖ ≤ 1/(128*sizeAt m^3) :=
    le_of_not_gt fun h => hm ⟨1,one_mem_I_unit,h⟩
  have hp := size_pos m
  have heq : Real.sqrt (c m : ℝ) = sizeAt (m^4) := Real.sqrt_sq (size_pos _).le
  rw [X_scaleMap2 _ _ zero_le_one,mul_one,norm_mul,norm_inv,Complex.norm_real,heq,
    Real.norm_of_nonneg (size_pos _).le,inv_mul_le_iff₀ (size_pos _)] at hb
  have hle := size_strict.antitone hj
  rw [size_add,show sizeAt (4*m) = sizeAt m ^ 4 by rw [mul_comm]; exact pow_mul _ _ _] at hle
  refine hb.trans ((mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1/(128*sizeAt m^3))).trans ?_)
  change sizeAt m < δ at hs
  have hk := size_pos j
  calc
    _ = sizeAt m / 128 * sizeAt j := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hk.le

def Pattern.missed (L : Pattern μ) (f : Ω) :=
  {j : ℕ | ¬ ∃ C ⊆ KSet (T f 1), L.route (sizeAt j) (2 * sizeAt j) C}

def Pattern.ready (L : Pattern μ) (δ p : ℝ) (m : ℕ) (N : Set ℕ) (H : ℕ) : Set Ω :=
  {g | ∃ J : Finset ℕ, (J ⊆ request m N ∧ budget p (fee p m H) J (outside m) < 1) ∧
    ∀ j ∈ request m N, j ∉ J →
      L.link δ (sizeAt j) (T g (stamp m - stamp (4*m)))}

def Pattern.chance (L : Pattern μ) (δ p : ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ z : ℂ, ‖z‖ = r → p/2 ≤ μ.real (trial (L.link δ r) r z)

lemma ready_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {L : Pattern (P.prod P)} (hp : 0 < p) (hp' : p ≤ 1) (ht : L.chance δ p)
    (hm : 2 ≤ m) (hF : feasible m N H) :
    1 - (289/(p*m) + sizeAt m) ≤ (P.prod P).real (L.ready δ p m N H) := by
  let M := fun k => L.link δ (sizeAt k)
  have hM (k : ℕ) : Monotone (M k) := prepared_mono _ _
  have hd (i : ℕ) (hi : i ∈ request m N) : i ≤ (4*m)^4 :=
    (Nat.le_add_right i _).trans (distances hm (requested hm hi)).2
  have hab : outside m ≤ (4*m)^4 := by
    obtain ⟨h₁,h₂⟩ := powers hm
    unfold outside
    norm_num [mul_pow]
    omega
  let G (J : Finset ℕ) := J ⊆ request m N ∧ budget p (fee p m H) J (outside m) < 1
  let E := collect (sizeAt (outside m)) M G (request m N) 0
  let S := {g | ‖X g (stamp m / 4)‖ ≤ sizeAt (outside m)}
  have hlow : 1 - 289/(p*m) ≤ (P.prod P).real E :=
    (sub_le_sub_left (sum_fee hm hp hF) _).trans
      (weighted hB hM hp hp' (fun k => ht _ (size_pos k)) hab hd
        (fun j _ => fee_nonneg hp m H j))
  have hsub : E ⊆ L.ready δ p m N H ∪ S := by
    rintro g ⟨u,_,hs,J,hg,hj⟩
    rcases le_or_gt u (stamp m / 4) with h | h
    · left
      refine ⟨J,hg,fun j hi hn => hM j ?_ (hj j hi hn)⟩
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨v,⟨hv.1,hv.2.trans (h.trans (stamp_gap hm))⟩,by simp⟩
    right
    have hh := hs _ ⟨(by have := stamp_pos m; positivity),h⟩
    rw [zero_add] at hh
    exact hh.le
  have hle := (measureReal_mono (μ := P.prod P) hsub).trans (measureReal_union_le _ _)
  have hS : (P.prod P).real S ≤ sizeAt m := slow hB.toIsPreBrownianReal m
  linarith only [hlow,hle,hS]

lemma fits_covers {L : Pattern μ} (hp : 0 < p) (hm : 2 ≤ m) (hH : 0 < H)
    {f g : Ω} (hf : ∀ j : ℕ, j + 4*(4*m) ≤ (4*m)^4 → ‖X f (stamp (4*m))‖ ≤ δ * sizeAt j)
    (hg : g ∈ L.ready δ p m N H) (he : fits (stamp (4*m)) (stamp m) f g) :
    covers m N H (L.missed f) := by
  obtain ⟨J,⟨hs,hb⟩,hj⟩ := hg
  apply coverage hm hp hH hs hb
  intro j hi hn hno
  have hd := (distances hm (requested hm hi)).2
  obtain ⟨C,hc,hr⟩ := hj j hi hn _ (hf j (by omega))
  apply hno
  refine ⟨C,hc.trans (SpliceAux.K_mono ?_),hr⟩
  rintro _ ⟨_,⟨s,hs',rfl⟩,rfl⟩
  exact ⟨stamp (4*m)+s,⟨add_nonneg (stamp_pos _).le hs'.1,
    by linarith [hs'.2,stamp_le m]⟩,he _ hs'⟩

end
end Conjectures.BrownianBuriedPoints.RootAux
