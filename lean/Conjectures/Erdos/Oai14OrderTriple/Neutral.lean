import Conjectures.Erdos.Oai14OrderTriple.Pooled
import Conjectures.Erdos.Oai14OrderTriple.ShortRows
import Conjectures.Erdos.Oai14OrderTriple.Stability
import Conjectures.Erdos.Oai14OrderTriple.Sweep

/-
SPDX-License-Identifier: Apache-2.0
A unimodular flag is determined up to orientation by a single nonzero vector on its line.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}

open Mass
lemma primitive_parallel {A B : Spectral.Flag} (h : A.cross B.α = 0) :
    Aligned A B := by
  have he (i) : B.α i = A.pivot B.α * A.α i := by
    simpa [h] using A.coords B.α i
  have hu : IsUnit (A.pivot B.α) := by
    apply isUnit_of_dvd_one
    refine ⟨B.pivot A.α, Eq.symm ?_⟩
    have hb : B.α 0 * B.β 1 - B.α 1 * B.β 0 = 1 := by
      simpa using B.det_cast (R:=ℤ)
    rw [← hb,he 0,he 1]
    simp [Spectral.Flag.pivot,mul_sub,mul_assoc]
  rcases Int.isUnit_iff.mp hu with h|h
  · left; ext i; simpa [h] using (he i).symm
  right; ext i; simp [he i,h]

lemma parallel {A B : Spectral.Flag} (hx : x ≠ 0) (ha : A.cross x = 0)
    (hb : B.cross x = 0) : Aligned A B := by
  have he : x = B.pivot x • (fun i => (B.α i : K)) := by
    funext i
    simpa [hb] using B.coords x i
  have hn : B.pivot x ≠ 0 := fun h => hx (by simpa [h] using he)
  have hv := congrArg A.cross he
  rw [Spectral.Flag.cross_smul,ha] at hv
  have hm := (mul_eq_zero.mp hv.symm).resolve_left hn
  apply primitive_parallel
  apply Int.cast_injective (α:=K)
  simpa [Spectral.Flag.cross] using hm

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Conversion from the global balance condition to the signed allowance on each line.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}
open Mass Weighted Cyclic Cyclic.Bridge
variable {y : Fin 2 → K} {k : Cover} {f : FinPlace K → Spectral.Flag}
    {w : FinPlace K → ℝ} {S : Finset (FinPlace K)}

def setWeights (f : FinPlace K → Spectral.Flag) (w : FinPlace K → ℝ)
    (h : ∀ v, 0 ≤ w v) (v : FinPlace K) : Spectral.Flag :=
  { f v with w := w v * lp v, w_nonneg := mul_nonneg (h v) (lp_pos v).le }

lemma balanced_rate (h : ∀ v, 0 ≤ w v) (hb : Balanced k f w)
    (hs : ∀ v, v ∉ S → w v = 0) (hx : x ≠ 0) :
    ∑ v ∈ S, v.place.weight * bias (setWeights f w h v) x ≤ Energy.R k/2 := by
  by_cases ht : ∃ A : Spectral.Flag, A.cross x = 0
  · obtain ⟨A,hA⟩ := ht
    have ha := hb A
    unfold wsum at ha
    rw [finsum_eq_sum_of_support_subset _ (s:=S) (by
      intro v hv
      by_contra hn
      exact hv (by simp [excess,hs v hn]))] at ha
    refine le_trans ?_ (div_le_div_of_nonneg_right ha.le zero_le_two)
    rw [sum_div]
    apply sum_le_sum
    intro v _
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    change (if (f v).cross x = 0 then w v*lp v/2 else -(w v*lp v/2)) ≤ _
    rw [excess]
    by_cases hl : (f v).cross x = 0
    · rw [ite_eq_left hl,ite_eq_left (parallel hx hA hl)]
    rw [ite_eq_right hl]
    split
    · exact neg_le_self (div_nonneg (mul_nonneg (h v) (lp_pos v).le) zero_le_two)
    rw [neg_div]
  apply le_trans _ (div_nonneg (Energy.mass_pos k).le zero_le_two)
  apply sum_nonpos
  intro v _
  rw [bias,ite_eq_right (fun hh => ht ⟨_,hh⟩)]
  exact mul_nonpos_of_nonneg_of_nonpos v.place.weight_pos.le
    (neg_nonpos.mpr (div_nonneg (setWeights f w h v).w_nonneg zero_le_two))

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Ready marks and balanced flags give the simultaneous short-row problem at full mass.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}
open Mass Weighted Cyclic Cyclic.Bridge
variable {y : Fin 2 → K} {k : Cover} {f : FinPlace K → Spectral.Flag}
    {w : FinPlace K → ℝ} {S : Finset (FinPlace K)}

lemma ratio (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    (τ : Gal(K/ℚ)) (B : Spectral.Flag) : B.cross ![1,τ (y 1/y 0)] ≠ 0 := by
  refine nonzero B one_ne_zero (fun t ht => hi t ?_)
  change τ (y 1 / y 0) = (t:K)*1 at ht
  rw [mul_one,← map_ratCast τ t] at ht
  exact (div_eq_iff h₀).mp (τ.injective ht)

lemma uniform [IsGalois ℚ K] (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    (hy : Ready y) (h : ∀ v, 0 ≤ w v) (hw : w.HasFiniteSupport) (hb : Balanced k f w)
    (hR : Energy.R k ≤ L.R) (U : Finset (FinPlace K)) :
    ∃ M : Task K L, M.flags = setWeights f w h ∧ M.z = y 1/y 0 ∧ U ⊆ M.S ∧
      ∀ v, v ∉ M.S → w v = 0 := by
  obtain ⟨ζ,hζ⟩ := hy.guide
  obtain ⟨s⟩ := Quadratic.split hζ
  have hz : y 1/y 0 ≠ 0 := div_ne_zero (by simpa using hi 0) h₀
  have ho : ∀ᶠ v : FinPlace K in cofinite, ∀ τ : Gal(K/ℚ), v.abv (τ (y 1/y 0)) = 1 :=
    eventually_all.mpr fun τ =>
      Place.eventually_iff_fin.mp (Place.eventually_one ((map_ne_zero τ).mpr hz))
  obtain ⟨S,hS⟩ := (eventually_cofinite.mp
    ((ho.and s.detect).and ((total_wsum hw).eventually.and
      (show ∀ᶠ v in cofinite, v ∉ U from U.finite_toSet.compl_mem_cofinite)))).exists_finset_coe
  have hv (v) (hn : v ∉ S) := not_not.mp (fun he => hn (show v ∈ S from
    (show v ∈ (S : Set (FinPlace K)) by rw [hS]; exact he)))
  have hs (v) (hn : v ∉ S) : w v = 0 := (hv v hn).2.1
  exact ⟨⟨setWeights f w h,S,_,s,fun v hn => ((hv v hn).1.1 (frob v)).le,
    fun v hn => (hv v hn).1.2,ratio h₀ hi,fun _ hx =>
      (balanced_rate h hb hs hx).trans (div_le_div_of_nonneg_right hR zero_le_two)⟩,
    rfl,rfl,fun v hU => by_contra fun hn => (hv v hn).2.2 hU,hs⟩

end Task

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Each sufficiently high rank-two basis band offers every fixed block with the requested discount.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open OrderTriple.Sym Spectral
open scoped Matrix
variable {n : ℕ} {B F : Two K} {c : K} {u : ℝ}
variable {L : Layers ι} {M : Task K L} {m : ℕ} [NeZero m] {ι' : Type} [Fintype ι']
  {A : (ZMod m)ˣ → Layers ι'}

lemma sparse (L : Layers ι) (hg : 0 < g) {P : FinPlace K → Prop} (hp : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ t in atTop, ∀ v : FinPlace K, v.resPrime ∈ L.primes (logBand hg t) → P v := by
  have h (i : ι) : ∀ᶠ t in atTop,
      ∀ v : FinPlace K, v.resPrime ∈ denominators (L.band i) (logBand hg t) → P v := by
    obtain ⟨B,hB⟩ := denominators_eventually (L.band i) hp
    filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop B)] with t ht
    exact hB _ ht
  filter_upwards [eventually_all.mpr h] with t ht v hv
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  exact ht i v hi

lemma isolated (A : (ZMod m)ˣ → Layers ι') (hg : 0 < g) (S : Finset (FinPlace K)) :
    ∀ᶠ t in atTop, ∀ v ∈ S, Scalar.q A (logBand hg t) v.resPrime = 0 := by
  filter_upwards [eventually_all.mpr fun i => sparse (A i) hg
    (show ∀ᶠ v in cofinite, v ∉ S from S.finite_toSet.compl_mem_cofinite)] with t ht v hv
  apply sum_eq_zero
  intro i _
  simp [Scalar.selected,(A i).level_zero (show v.resPrime ∉ (A i).primes (logBand hg t) from
    fun e => ht i v e hv)]

lemma offered (M : Task K L) (A : (ZMod m)ˣ → Layers ι')
    (hR : 0 < L.R) (hd : d = 0 ∨ d < delta L n A) :
    ∀ᶠ r in 𝓝[<] (L.R/2), ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ hg : 0 < g, ∀ᶠ t in atTop,
      M.BasisAt r (logBand hg t) → Nonempty (Block M n A d (logBand hg t)) := by
  filter_upwards [discount A hR hd] with r hr
  obtain ⟨b,hb,hs⟩ := hr
  filter_upwards [Scalar.shift_bound (K:=K) A hb] with g h hg
  filter_upwards [isolated A hg M.S,h hg,spare_cost hg hs] with t ht hc ha hh
  apply assemble hh ht _ ha
  intro v
  rcases le_total b 0 with h'|h'
  · rw [max_eq_left h',mul_zero,exp_zero]
    exact remove_high .. 
  rw [max_eq_right h']
  exact hc v

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
One common periodic cover for a finite family of scalar and symmetric blocks, including all labels.
-/
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open OrderTriple.Sym Spectral
open scoped Matrix
variable {n : ℕ} {B F : Two K} {c : K} {u : ℝ}
variable {L : Layers ι} {M : Task K L} {m : ℕ} [NeZero m] {ι' : Type} [Fintype ι']
  {A : (ZMod m)ˣ → Layers ι'}

variable {H : Type} [Fintype H]

structure SetOfRows (M : Task K L) (rank : H → ℕ)
    (U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι') (d₀ : H → ℝ)
    (p : Nat.Primes) (k : ℕ) where
  D : Fin k → Band
  χ : ∀ i h σ, Block M (rank h) (U h σ) (d₀ h) (D i)
  cover : Covers p D

lemma common_cover (M : Task K L) (hR : 0 < L.R) (rank : H → ℕ)
    (U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι') (d₀ : H → ℝ)
    (hd : ∀ h σ, d₀ h = 0 ∨ d₀ h < delta L (rank h) (U h σ)) :
    ∃ z C : ℝ, 0 < C ∧ ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∃ k : ℕ, (k:ℝ) ≤ C * log p.val ∧ ∀ B : ℝ, ∃ a : SetOfRows M rank U d₀ p k,
        (∀ i, B ≤ (a.D i).lo) ∧ ∀ i, (a.D i).lo/(a.D i).hi = z := by
  have hr := eventually_all.mpr fun h => eventually_all.mpr fun σ =>
    offered M (U h σ) hR (hd h σ)
  have hr₀ : ∀ᶠ r in 𝓝[<] (L.R/2), 0 < r := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (half_pos hR))
  obtain ⟨r,hs,hr₁,hr₂⟩ := (hr.and (hr₀.and self_mem_nhdsWithin)).exists
  have hg := eventually_all.mpr fun h => eventually_all.mpr fun σ => hs h σ
  obtain ⟨g,he,hc,hg⟩ := (hg.and ((M.cover hr₁.le hr₂).and self_mem_nhdsWithin)).exists
  obtain ⟨C,hC,hc⟩ := hc hg
  refine ⟨(exp g)⁻¹,C,hC,fun R => ?_⟩
  obtain ⟨p,hp,k,hk,hu⟩ := hc R
  refine ⟨p,hp,k,hk,fun B => ?_⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_exp_atTop.eventually (eventually_ge_atTop B)).and
    (eventually_all.mpr fun h => eventually_all.mpr fun σ => he h σ hg))
  obtain ⟨t,ht,hc⟩ := hu T
  refine ⟨⟨fun i => logBand hg (t i),fun i h σ =>
    ((hT _ (ht i).1).2 h σ (ht i).2).some,hc⟩,fun i => (hT _ (ht i).1).1,fun i => ?_⟩
  change exp (t i)/(exp g * exp (t i)) = _
  field_simp

end OrderTriple.Short
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/NeutralSubstitution/Cooling and Balance. Retain the general prime sum and error bounds with no profile dependency.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Spectral Gauge
def cooling (I : Band) (δ : ℝ) (p : Nat.Primes) : ℝ :=
  (2 / (I.lo * δ)) * (log p.val / p.val)

variable {I D : Band} {δ : ℝ} {p : Nat.Primes}

lemma cooling_pos (hδ : 0 < δ) : 0 < cooling I δ p :=
  mul_pos (div_pos zero_lt_two (mul_pos I.pos hδ))
    (div_pos (prime_log_pos _) (prime_pos _))

lemma cooling_budget (hδ : 0 < δ) (hp : p ∈ denominators I D) {u : ℝ} (hu : u ∈ D) :
    2 * log p.val / u ≤ cooling I δ p * δ := by
  have hlo := I.pos
  have hpp := prime_pos p
  calc
    _ ≤ 2 * log p.val / (p.val * I.lo) :=
      div_le_div_of_nonneg_left (mul_nonneg zero_le_two (prime_log_pos p).le)
        (by positivity) ((mem_denominators.mp hp).1.trans hu.1)
    _ = _ := by unfold cooling; field_simp

lemma cooling_sum_band (hpnt : PrimeEstimate.Result) (I : Band) (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      ∀ V : Finset (FinPlace K),
        ∑ v ∈ V, v.place.weight *
          (if v.resPrime ∈ denominators I D then cooling I δ v.resPrime else 0) ≤ C := by
  obtain ⟨C, hC, B, h⟩ := denominators_sum_bound hpnt I
  have ha : 0 < 2 / (I.lo * δ) := div_pos zero_lt_two (mul_pos I.pos hδ)
  refine ⟨_, mul_pos ha hC, B, fun D hD V => ?_⟩
  refine ((finitePart_mean V _).le
    (primePart_mean K (denominators I D) (cooling I δ)) ?_).trans ?_
  · rintro (v | v)
    · exact le_rfl
    · rw [finitePart, primePart]
      split
      · exact le_rfl
      · split
        · exact (cooling_pos hδ).le
        · exact le_rfl
  · unfold cooling
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h D hD) ha.le

structure Plan (I : Band) (δ : ℝ) (G : FinPlace K → Prop)
    {m : ℕ} (D : Fin m → Band) (M : ℝ) where
  scale : FinPlace K → ℝ
  range (v) : scale v ∈ Set.Icc (0 : ℝ) 1
  hits (v i) : v.resPrime ∈ denominators I (D i) → G v ∧ scale v = cooling I δ v.resPrime
  cost (V : Finset (FinPlace K)) : ∑ v ∈ V, v.place.weight * scale v ≤ M

lemma cooling_plan (hpnt : PrimeEstimate.Result) (I : Band) (hδ : 0 < δ)
    {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ (m : ℕ) (D : Fin m → Band), (∀ i, B ≤ (D i).lo) →
      Nonempty (Plan I δ G D (m * C)) := by
  obtain ⟨C, hC, B, hB⟩ := cooling_sum_band (K := K) hpnt I hδ
  obtain ⟨A, hA⟩ := denominators_eventually I hG
  obtain ⟨pmin, hpmin⟩ := eventually_atTop.mp
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2 / (I.lo * δ))).eventually_le_const
      (show 2 / (I.lo * δ) * 0 < 1 by simp))
  obtain ⟨R, hR⟩ := denominators_large I pmin
  refine ⟨C, hC, max B (max A R), fun m D hD => ?_⟩
  let hit (v : FinPlace K) := ∃ i, v.resPrime ∈ denominators I (D i)
  refine ⟨⟨fun v => if hit v then cooling I δ v.resPrime else 0, ?_, ?_, ?_⟩⟩
  · intro v
    split
    · rename_i hv
      obtain ⟨i, hi⟩ := hv
      exact ⟨(cooling_pos hδ).le, hpmin _ (hR (D i)
        (le_trans (le_trans (le_max_right ..) (le_max_right ..)) (hD i)) _ hi)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro v i hi
    exact ⟨hA (D i) (le_trans (le_trans (le_max_left ..) (le_max_right ..)) (hD i)) v hi,
      ite_eq_left (show hit v from ⟨i, hi⟩)⟩
  · intro V
    calc
      _ ≤ ∑ v ∈ V, v.place.weight *
          (∑ i, if v.resPrime ∈ denominators I (D i) then cooling I δ v.resPrime else 0) := by
        refine Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
        have hpos i : 0 ≤ if v.resPrime ∈ denominators I (D i)
            then cooling I δ v.resPrime else 0 :=
          ite_nonneg (cooling_pos hδ).le le_rfl
        split
        · rename_i hv
          obtain ⟨i, hi⟩ := hv
          exact le_trans (by rw [ite_eq_left hi])
            (Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i))
        · exact Finset.sum_nonneg fun i _ => hpos i
      _ ≤ ∑ _i : Fin m, C := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun i _ => hB (D i) (le_trans (le_max_left ..) (hD i)) V
      _ = m * C := by simp
section

variable {ι : Type} (n : ι → ℝ)

def charge (S H : Finset ι) (C : ℝ) : ℝ :=
  2 + (∑ v ∈ S, n v) + (∑ v ∈ H, n v) + C

lemma charge_pos (hn : ∀ v, 0 ≤ n v) (S H : Finset ι) {C : ℝ} (hC : 0 ≤ C) :
    0 < charge n S H C := by
  unfold charge
  linarith [S.sum_nonneg (fun v _ => hn v), H.sum_nonneg (fun v _ => hn v)]

lemma balance (hn : ∀ v, 0 ≤ n v) {S H V : Finset ι}
    (hSH : Disjoint S H) (hSV : S ⊆ V) (hHV : H ⊆ V)
    {c c0 cdisc fee C L ε : ℝ} {w wf w0 r : ι → ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hgap : (c0 - c) * L ≤ ε)
    (hpf : ∑ v ∈ V, n v * (c - w v) ≤ cdisc - c + fee + ε)
    (hS : ∀ v ∈ S, w v ≤ wf v)
    (hH : ∀ v ∈ H, w v ≤ w0 v)
    (hr : ∀ v, 0 ≤ r v) (hC : ∀ W : Finset ι, ∑ v ∈ W, n v * r v ≤ C * L)
    (hout : ∀ v ∉ S, v ∉ H → w v ≤ r v * c0 + (1 - r v) * c) :
    (∑ v ∈ S, n v * (c0 - wf v)) + (∑ v ∈ H, n v * (c0 - w0 v)) ≤
      cdisc - c0 + fee + ε * charge n S H C := by
  have hpos := zero_lt_one.trans_le hL
  have hδ := (le_div_iff₀ hpos).mpr hgap
  have hδ' := hδ.trans (div_le_self hε.le hL)
  let g v := n v * (c - w v)
  have inside (A : Finset ι) (f : ι → ℝ) (hf : ∀ v ∈ A, w v ≤ f v) :
      ∑ v ∈ A, n v * (c0 - f v) ≤ (∑ v ∈ A, g v) + (∑ v ∈ A, n v) * ε := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    unfold g
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hf v hv]) (hn _)
  let W := V \ (S ∪ H)
  have outside : -(∑ v ∈ W, g v) ≤ C * ε := calc
    _ ≤ (∑ v ∈ W, n v * r v) * (ε / L) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      have hout' := hout v (fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h))
        (fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ h))
      unfold g
      rw [← mul_neg, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by
        linarith [mul_le_mul_of_nonneg_left hδ (hr v)]) (hn _)
    _ ≤ C * L * (ε / L) := mul_le_mul_of_nonneg_right (hC W) (by positivity)
    _ = C * ε := by field_simp
  change ∑ v ∈ V, g v ≤ _ at hpf
  rw [← Finset.sum_sdiff (Finset.union_subset hSV hHV), Finset.sum_union hSH] at hpf
  unfold charge
  linarith [inside S wf hS, inside H w0 hH]

end
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open scoped Topology

lemma covered {X : Type} {A : Env X} (T : Test K A) :
    ∀ᶠ V : Finset (FinPlace K) in atTop, T.Covered V := by
  induction T using Test.induct2 with
  | zero => simp [Test.Covered]
  | tap => simp [Test.Covered]
  | win w =>
    have h : ∀ᶠ v : FinPlace K in cofinite, v.abv w.d = 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_one (by exact_mod_cast w.ne))
    filter_upwards [eventually_ge_atTop (eventually_cofinite.mp h).toFinset] with V hV
    simp only [Test.Covered, Test.all_win]
    exact fun v hv => of_not_not fun hn =>
      hv (hV ((eventually_cofinite.mp h).mem_toFinset.mpr hn))
  | add x y hx hy =>
    filter_upwards [hx, hy] with V h k
    exact (Test.all_add ..).mpr ⟨h, k⟩

lemma remove_error (c : ℝ) {x y : ℝ} (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε * c) : x ≤ y :=
  le_of_forall_pos_le_add fun _ ha => by
    simpa [div_mul_cancel₀ _ hc.ne'] using h _ (div_pos ha hc)

lemma discr_unit : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
  Place.eventually_iff_fin.mp (Place.eventually_one (Int.cast_ne_zero.mpr (discr_ne_zero K)))

lemma good_place :
    ∃ R : ℝ, ∀ p : Nat.Primes, R ≤ log p.val →
      ∃ v : FinPlace K, v.resPrime = p ∧ v.abv (discr K) = 1 := by
  obtain ⟨b, hb⟩ := ((eventually_cofinite.mp (discr_unit (K := K))).image
    (fun v => log v.resPrime.val)).bddAbove
  refine ⟨b+1, fun p hp => ?_⟩
  obtain ⟨_ | v, he⟩ := Place.base_surjective (K := K) (some p)
  · contradiction
  obtain rfl : v.resPrime = p := Option.some.inj he
  exact ⟨v, rfl, of_not_not fun hv => (lt_add_one b).not_ge (hp.trans (hb ⟨v, hv, rfl⟩))⟩
end OAI.NumberTheory.Beal.NeutralSubstitution
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/NeutralSubstitution/Approximation. Use just the lower theory at the selected auxiliary prime.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut}

lemma tapped_conj (σ : Gal(K/ℚ)) {y : W.Val (fun _ => 𝓞 K)} {t : ℝ}
    (hy : W.HasTapMod c t 0 y) : W.HasTapMod c t 0 (σ • y) :=
  hy.map (fun _ => ⟨⟨fun a => σ • a, smul_zero _⟩, smul_add _⟩)

private lemma refocus {W : World L.series} {c : Cut} {g : ℝ → ℝ}
    {x : W.Val (fun _ => 𝓞 K)}
    (hx : L.RealizesProfile W c g x) (ht : W.Typed c.J x) :
    L.RealizesProfile W (.full c.J) g x := by
  refine ⟨ht, hx.floor, ?_⟩
  rw [ScaledModel.view_full, ← L.view_res (c := c)]
  exact (World.has_res c.le).mpr ⟨ht.map _, hx.has⟩

private abbrev play {n : ℕ} : ModO K n → 𝓞 K :=
  ModO.rep (RingOfIntegers.basis K)

variable {ι : Type} [Fintype ι]

private def tile (I : Sector) (t : ℝ) (D : ι → Band) (n : ℕ) :
    Test K (Env.atom I (ModO K n)) :=
  ∑ σ : Gal(K/ℚ), ∑ i, Test.win
    (.marker I (fun x => σ • play x) Env.typed_atom) (D i) t

variable {I : Sector} {t : ℝ} {D : ι → Band} {n : ℕ} [NeZero n]

private lemma sees_tile {W : World L.series} {x : W.Val (fun _ => ModO K n)}
    (ha : W.Assigns (fun _ => Env.atom I (ModO K n)) x) :
    W.Sees ((tile I t D n).read L) x ↔ ∀ σ : Gal(K/ℚ), ∀ i,
      L.RealizesProfile W (.full I) ((D i).up 0 t) (σ • (fun j ω => play (x j ω))) := by
  simp only [tile, Test.read_sum, World.sees_finset_sup, ha, true_and, Finset.mem_univ,
    forall_true_left, Test.read_win, Win.sees_read,
    Win.slope_one (w := Win.marker _ _ _) rfl, Band.lid_zero]
  rfl

private lemma tile_lower [IsGalois ℚ K] (lo : Jets.Lower K)
    (P : PriceSystem K) (ht : 0 ≤ t)
    (hu : v.abv (discr K) = 1) (hc : Covers v.resPrime D)
    [NeZero v.resPrime.val] :
    I.mass * t * Module.finrank ℚ K * log v.resPrime.val ≤
      P.C.cost (tile I t D v.resPrime.val) := by
  obtain ⟨κ, hk, low⟩ : ∃ κ > 0, ∀ i, t * (D i).hi ≤ κ * log v.resPrime.val := by
    obtain ⟨M, hM⟩ := (Set.finite_range (fun i => t * (D i).hi / log v.resPrime.val)).bddAbove
    exact ⟨max 1 M, lt_max_of_lt_left zero_lt_one, fun i =>
      (div_le_iff₀ (prime_log_pos _)).mp ((hM (Set.mem_range_self i)).trans (le_max_right ..))⟩
  apply le_trans _ (P.dom v hk (by simp [tile, Test.Pure, Win.marker]))
  refine TestPrice.transferLE (P.W_transfer v hk) (fun oracle => I.mass * t * ↑(Module.finrank ℚ K) * log ↑↑v.resPrime) (fun oracle => oracle.cost (tile I t D ↑v.resPrime)) (TestPrice.Aff.const (I.mass * t * ↑(Module.finrank ℚ K) * log ↑↑v.resPrime)) (TestPrice.Aff.cost (tile I t D ↑v.resPrime)) ?_
  intro L
  have he : I.mass * t * Module.finrank ℚ K * log v.resPrime.val =
      I.mass * t * log (Nat.card (ModO K v.resPrime.val)) := by
    rw [ModO.card, Nat.cast_pow, log_pow]
    ring
  rw [← Asymptotic.const_le (u := L.U), he, L.const_testPrice, ← Read.cost_tap_id_atom_up ht]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  rw [World.sees_tap]
  refine ⟨hx.assigns, ?_⟩
  have got := Jets.covers lo hk hu ht hc low ((sees_tile hx.assigns).mp hx)
  simpa [play] using got

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K} {T : Test K A}

def HasWindows (L : ScaledModel v κ) (D : ι → Band) (t : ℝ)
    (f : X → 𝓞 K) (T : Test K A) : Prop :=
  ∀ (W : World L.series) x, W.Sees (T.read L) x → ∀ (σ : Gal(K/ℚ)) i,
    L.RealizesProfile W c ((D i).up 0 t) (σ • (fun j ω => f (x j ω)))

omit [Finite X] [Nonempty X] in
private lemma sum_typed (hf : A.Typed c.I f) (n : ℕ) :
    (A.prod (Env.atom c.J (ModO K n))).Typed c.I (fun x => f x.1 + play x.2) := by
  intro x y h
  simp only [hf h.1, h.2 c.le]

private lemma decouple [L.WindowLaws] (hf : A.Typed c.I f) (hw : HasWindows c L D t f T) :
    ((T + Test.tap ⟨c, f, hf, 0⟩ t).read L).cost + ((tile c.J t D n).read L).cost ≤
      ((T.read L).left (fun _ => Env.atom c.J (ModO K n)) ⊔
        Read.tapMod c t 0 (fun x => f x.1 + play x.2)).cost := by
  refine Read.cost_decouple ?_ (Read.tapMod c t 0 play) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_left, World.sees_tapMod (sum_typed c hf n), World.sees_right]
    rintro ⟨⟨ha, ht⟩, -, hs⟩
    have hy := (World.assigns_prod.mp ha).2
    refine ⟨ha, (sees_tile hy).mpr fun σ i => ?_⟩
    refine refocus ?_ ((World.assigns_atom.mp hy).1.map fun _ y => σ • play y)
    have hprofile := ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hs) (D i)
    exact (hprofile.sub (hw W _ ht σ i)).congr (.of_forall fun j => funext fun ω => by simp)
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_sup, World.sees_left,
      World.sees_tapMod (sum_typed c hf n), World.sees_right,
      World.sees_tapMod (Env.typed_atom.mono c.le), World.sees_left, Test.read_add,
      World.sees_sup, Test.read_tap, Tap.sees_read]
    rintro ⟨⟨⟨ha, ht⟩, -, hs⟩, -, -, hy⟩
    exact ⟨ha, ht, (World.assigns_prod.mp ha).1,
      (hs.sub hy).congr (.of_forall fun j => funext fun ω => by simp)⟩

lemma increment [IsGalois ℚ K] (lo : Jets.Lower K)
    (P : PriceSystem K) (hf : A.Typed c.I f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {v : FinPlace K}, v.abv (discr K) = 1 → R ≤ log v.resPrime.val →
      ∀ {ι : Type} [Fintype ι] {D : ι → Band}, Covers v.resPrime D →
      ∀ T : Test K A, (∀ L : ScaledModel P.v₀ 0, HasWindows c L D t f T) →
        P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) ≤ P.C.cost T + ε / log v.resPrime.val := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Read.tile_ub (RingOfIntegers.basis K) ht hf ε hε)
  refine ⟨N, fun {v} hu hv {ι} _ {D} hc T hw => ?_⟩
  have hp : N ≤ v.resPrime.val := by
    exact_mod_cast hv.trans (log_le_self (prime_pos _).le)
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  let cap := c.J.mass * t * Module.finrank ℚ K * log v.resPrime.val
  have lo : cap ≤ P.C.cost (tile c.J t D v.resPrime.val) := tile_lower lo P ht hu hc
  suffices P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) + P.C.cost (tile c.J t D v.resPrime.val)
      ≤ P.C.cost T + (cap + ε / log v.resPrime.val) by linarith
  refine TestPrice.transferLE (PriceSystem.C_transfer P) (fun oracle => oracle.cost (T + Test.tap { cut := c, x := f, typed := hf, m := 0 } t) + oracle.cost (tile c.J t D ↑v.resPrime)) (fun oracle => oracle.cost T + (cap + ε / log ↑↑v.resPrime)) (TestPrice.Aff.add (id (TestPrice.Aff.cost (T + Test.tap { cut := c, x := f, typed := hf, m := 0 } t))) (id (TestPrice.Aff.cost (tile c.J t D ↑v.resPrime)))) (TestPrice.Aff.add (id (TestPrice.Aff.cost T)) (id (TestPrice.Aff.const (cap + ε / log ↑↑v.resPrime)))) ?_
  intro L
  rw [← Asymptotic.const_le (u := L.U), map_add, map_add]
  simp only [L.const_testPrice]
  refine (decouple c hf (hw L)).trans ?_
  simpa only [sup_bot_eq, Read.cost_left] using
    ((hN _ hp L.series).sup_left ((T.read L).left _)).cost

end OAI.NumberTheory.Beal.NeutralSubstitution
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
OAI/NumberTheory/Beal/NeutralSubstitution. Coordinate signals and short windows of arbitrary rank.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
structure Track (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)
    (J : Type) (n : ℕ) where
  cut : Cut
  y : J → X → N n → 𝓞 K
  typed : ∀ j, A.Typed cut.I (y j)
  t : J → ℝ

structure Cleared (x : (N n → K)) where
  d : 𝓞 K
  ne : d ≠ 0
  num : N n → 𝓞 K
  eqn (i) : (num i : K) = d * x i

lemma cleared_nonempty (x : (N n → K)) : Nonempty (Cleared x) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) x
  choose n hn using hd
  exact ⟨⟨d, nonZeroDivisors.coe_ne_zero _, n, hn⟩⟩

def clearRow (x : (N n → K)) : Cleared x := Classical.choice (cleared_nonempty x)

namespace Track

variable {X : Type} {A : Env X} {J : Type} (Y : Track K A J n)

def rowWin (j : J) (σ : Gal(K/ℚ)) (χ : (N n → K)) (τ : ℝ) (hτ : 0 ≤ τ) :
    Win K A where
  cut := Y.cut
  x a := ∑ i, (clearRow χ).num i * (σ • Y.y j a i)
  typed := (Y.typed j).post (fun v => ∑ i, (clearRow χ).num i * (σ • v i))
  d := (clearRow χ).d
  ne := (clearRow χ).ne
  tau := τ
  nonneg := hτ

lemma rowWin_value (j : J) (σ : Gal(K/ℚ)) (χ : (N n → K)) (τ : ℝ) (hτ : 0 ≤ τ) (a : X) :
    ((Y.rowWin j σ χ τ hτ).x a : K) / (Y.rowWin j σ χ τ hτ).d =
      ∑ i, χ i * (σ • Y.y j a i : 𝓞 K) := by
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  · simp [rowWin, Cleared.eqn, mul_assoc]
  · exact_mod_cast (Y.rowWin j σ χ τ hτ).ne

lemma rowWin_rms [Finite X] [Nonempty X] [Finite J] :
    ∃ C : ℝ, ∀ (j : J) (σ : Gal(K/ℚ)) (χ : (N n → K)) (τ : ℝ) (hτ : 0 ≤ τ),
      (∀ (v : InfinitePlace K) (i : N n), v (χ i) ≤ exp (-τ)) →
      (Y.rowWin j σ χ τ hτ).rms ≤ C := by
  let f (p : J × X × Gal(K/ℚ) × (K →+* ℂ)) : ℝ :=
    ∑ i, ‖p.2.2.2 ((p.2.2.1 • Y.y p.1 p.2.1 i : 𝓞 K) : K)‖
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨(3 + C^2) / 2, ?_⟩
  intro j σ χ τ hτ hχ
  unfold Win.rms
  let := Fintype.ofFinite X
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine le_trans (log_le_self ?_) ?_
  · exact add_nonneg (by split <;> norm_num) (mul_nonneg (exp_pos _).le
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _))
  apply add_le_add (by split <;> norm_num)
  change exp (2*τ) * _ ≤ C^2
  rw [Finset.mul_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  rw [Finset.mul_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro a _
  rw [two_mul, exp_add, ← sq, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← le_inv_mul_iff₀ (exp_pos τ), ← exp_neg, rowWin_value, map_sum]
  calc
    _ ≤ exp (-τ) * f (j, a, σ, v) := by
      apply (norm_sum_le _ _).trans
      unfold f
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hχ (.mk v) i) (norm_nonneg _)
    _ ≤ exp (-τ) * C :=
      mul_le_mul_of_nonneg_left (hC (Set.mem_range_self _)) (exp_pos _).le

end Track

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
OAI/NumberTheory/Beal/NeutralSubstitution. Local linear combinations and reconstruction using a left inverse.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut}
private lemma clear_eq (χ : (N n → K)) (y : N n → 𝓞 K) :
    ((∑ i, (clearRow χ).num i * y i : 𝓞 K) : K) = (clearRow χ).d * ∑ i, χ i * y i := by
  simp [Cleared.eqn, Finset.mul_sum, mul_assoc]

def RealizesRow (W : World L.series) (c : Cut) (D : Band) (t : ℝ) (χ : (N n → K))
    (y : N n → W.Val (fun _ => 𝓞 K)) : Prop :=
  L.RealizesProfile W c (D.lid 0 t (κ * -log (v.abv (clearRow χ).d)))
    (fun j ω => ∑ i, (clearRow χ).num i * y i j ω)

variable {y : N n → W.Val (fun _ => 𝓞 K)} {D : Band} {t : ℝ} {χ : (N n → K)}
variable [L.WindowLaws]

lemma RealizesRow.of_linearCombination {ι : Type} [Fintype ι] (x : ι → W.Val (fun _ => 𝓞 K))
    (a : ι → K) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Window 0 (f i))
    (hx : ∀ i, L.RealizesProfile W c (f i) (x i))
    (hy : ∀ j ω, ∑ k, χ k * y k j ω = ∑ i, a i * x i j ω)
    (hle : ∀ i, a i ≠ 0 → ∀ r ∈ D, t * r + κ * log (v.abv (a i)) ≤ f i r * r) :
    RealizesRow W c D t χ y := by
  let d := (clearRow χ).d
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ (fun i => d * a i) (fun i _ => hx i)
    ?_ (fun i _ => (hf i).toRadial) (D.window_lid ..).toRadial ?_
  · intro j ω
    rw [clear_eq, hy, Finset.mul_sum]
    simp only [d, mul_assoc]
  intro i _ hai r hr h
  obtain ⟨hd, ha⟩ := mul_ne_zero_iff.mp hai
  by_cases hD : r ∈ D
  · rw [D.lid_of_mem _ _ _ hD] at h ⊢
    rw [max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le,
      map_mul, log_mul (v.abv.pos hd).ne' (v.abv.pos ha).ne']
    field_simp
    linarith [hle i ha r hD]
  rw [D.lid_of_notMem _ _ _ hD] at h
  exact False.elim (lt_irrefl _ h)

lemma RealizesRow.of_taps (σ : Gal(K/ℚ)) (hy : ∀ k, W.HasTapMod c t 0 (y k))
    (h : κ = 0 ∨ ∀ i, v.abv (χ i) ≤ 1) :
    RealizesRow W c D t χ (σ • y) := by
  refine RealizesRow.of_linearCombination (σ • y) χ (fun _ => D.up 0 t)
    (fun _ => D.window_up ..) (fun i => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _)
    (fun _ _ => rfl) ?_
  intro i _ r hr
  rw [D.up_of_mem _ _ hr]
  have h' : κ * log (v.abv (χ i)) ≤ 0 := by
    rcases h with h | h
    · simp [h]
    exact mul_nonpos_of_nonneg_of_nonpos L.nonneg (log_nonpos (v.abv.nonneg _) (h i))
  exact (add_le_of_nonpos_right h').trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (D.pos.le.trans hr.1))
lemma realizesProfile_of_basis (hk : κ = 0) (b : Matrix (N n) (N n) K) (hspan : ∃ C, C*b = 1)
    (hy : ∀ i, RealizesRow W c D t (b i) y) (k : N n) :
    L.RealizesProfile W c (D.up 0 t) (y k) := by
  subst κ
  simp only [RealizesRow, zero_mul, Band.lid_zero] at hy
  obtain ⟨C,hC⟩ := hspan
  let a i := C k i
  refine ScaledModel.RealizesProfile.linearCombination Finset.univ (fun i => a i / (clearRow (b i)).d)
    (fun i _ => hy i) ?_ (fun _ _ => (D.window_up ..).toRadial)
    (D.window_up ..).toRadial (by simp)
  intro j ω
  calc
    _ = ∑ l : N n, (Pi.single k 1 : (N n → K)) l * y l j ω := by simp [Pi.single_apply]
    _ = ∑ l, ∑ i, a i * (b i l * y l j ω) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have ha : ∑ i, a i * b i l = (Pi.single k 1 : (N n → K)) l := by
        simpa [Matrix.mul_apply,a,Pi.single_apply,Matrix.one_apply,eq_comm] using congrFun (congrFun hC k) l
      rw [← ha, Finset.sum_mul]
      simp_rw [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : ((clearRow (b i)).d : K) ≠ 0 := by exact_mod_cast (clearRow (b i)).ne
      rw [clear_eq, ← Finset.mul_sum]
      field_simp

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
The three literal tests on a block of arbitrary rank.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Track
variable {X : Type} {A : Env X} {J : Type} (Y : Track K A J n)

def arg (j : J) (i : N n) : Tap K A where
  cut := Y.cut
  x a := Y.y j a i
  typed := (Y.typed j).post (fun v => v i)
  m := 0

def flagArg (F : Spectral.Flag) (j : J) (i : N n) : Tap K A where
  cut := Y.cut
  x a := ∑ k, ((rep n F.mat i k : ℤ) : 𝓞 K) * Y.y j a k
  typed := (Y.typed j).post (fun v => ∑ k, ((rep n F.mat i k : ℤ) : 𝓞 K) * v k)
  m := 0

variable [Fintype J]

def taps (d : ℝ) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.arg j i) (Y.t j - d)

def flagTaps (F : Spectral.Flag) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.flagArg F j i) (Y.t j + flagWeight F i)

lemma only_taps (d : ℝ) : (Y.taps d).Taps := by simp [Test.Taps, taps]

lemma flag_only_taps (F : Spectral.Flag) : (Y.flagTaps F).Taps := by simp [Test.Taps, flagTaps]

omit [NumberField K] in
lemma mapped_flag (F : Spectral.Flag) (i j : N n) :
    ((rep n F.mat i j : ℤ):K) = rep n (flagMatrix F) i j := by
  exact congrFun (congrFun (rep_map (Int.castRingHom K) n F.mat) i) j

end Track

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
A common family of covering bands with a separate basis for each Galois label.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
structure Edition (K : Type) [Field K] [NumberField K] (n k : ℕ) (d : ℝ) where
  D : Fin k → Band
  χ : Fin k → Gal(K/ℚ) → Matrix (N n) (N n) K
  spans (i σ) : ∃ C, C*χ i σ = 1
  small (i σ) (τ : K →+* ℂ) (l j) : ‖τ (χ i σ l j)‖ ≤ exp (-(D i).hi*d)

namespace Track
variable {X : Type} {A : Env X} {J : Type} (Y : Track K A J n)
variable {k : ℕ} {d : ℝ} (a : Edition K n k d) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)

def auxWin (hd : 0 ≤ d) (i : Fin k) (l : N n) (j : J) (σ : Gal(K/ℚ)) : Win K A :=
  Y.rowWin j σ (a.χ i σ l) ((a.D i).hi*d) (mul_nonneg (a.D i).hi_pos.le hd)

variable [Fintype J]

def starAt (t : J → ℝ) : Test K A :=
  ∑ i, ∑ l, ∑ j, ∑ σ, Test.win (Y.auxWin a hd i l j σ) ((a.D i).scale κ hk) (t j)

def star (hd : 0 ≤ d) (hk : 0 < κ) : Test K A := Y.starAt a hd hk Y.t

lemma star_discount : (Y.star a hd hk).discount κ =
    Y.starAt a hd hk (fun j => Y.t j-d) := by
  have h (i : Fin k) : κ * ((a.D i).hi * d / (κ * (a.D i).hi)) = d := by
    have := (a.D i).hi_pos
    field_simp
  simp [star,starAt,Test.win,auxWin,rowWin,h]

lemma star_scale (r : ℝ) : (Y.star a hd hk).scale r =
    Y.starAt a hd hk (fun j => r*Y.t j) := by
  simp [star,starAt,Test.win]

end Track

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Literal flag measurements supply the short-row readings at full positive scale.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut}

variable {y : N n → W.Val (fun _ => 𝓞 K)} {D : Band} {t : ℝ}
  {Z : Matrix (N n) (N n) K} [L.WindowLaws]

lemma RealizesRow.of_flag {F : Spectral.Flag} (hk : 0 < κ) (σ : Gal(K/ℚ))
    (hy : ∀ i : N n, W.HasTapMod c (t + flagWeight F i) 0
        (fun j ω => ∑ k, ((rep n F.mat i k : ℤ) : 𝓞 K) * y k j ω))
    (h : Express Z (rep n (flagMatrix F)) v (blend n (flagRate F D))) (l : N n) :
    RealizesRow W c (D.scale κ hk) t (Z l) (σ • y) := by
  obtain ⟨a,rfl,ha⟩ := h
  refine RealizesRow.of_linearCombination _ (a l) _ (fun i => (D.scale κ hk).window_up ..)
    (fun i => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _) ?_ ?_
  · intro j ω
    have e (z : ℤ) : σ • (z : 𝓞 K) = z := by
      apply RingOfIntegers.ext
      change σ ((z : 𝓞 K) : K) = _
      simp
    simp [Matrix.mul_apply,Finset.sum_mul,Finset.smul_sum,smul_mul',e,Track.mapped_flag,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  intro i hai r hr
  rw [(D.scale κ hk).up_of_mem _ _ hr]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..)
    ((D.scale κ hk).pos.le.trans hr.1))
  rw [Band.mem_scale] at hr
  have hp := ((log_le_iff_le_exp (v.abv.pos hai)).mpr (ha l i)).trans
    (flag_price F hr i)
  have hq := mul_le_mul_of_nonneg_left hp hk.le
  rw [← mul_assoc,mul_div_cancel₀ _ hk.ne'] at hq
  linarith

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
OAI/NumberTheory/Beal/NeutralSubstitution. Test readings on every block, with label-specific short bases.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Track
variable {X : Type} {A : Env X} {J : Type} (Y : Track K A J n)
variable {k : ℕ} {d : ℝ} (a : Edition K n k d) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
variable {v : FinPlace K} [Fintype J] [Finite X] [Nonempty X]

section
variable {κ₀ : ℝ} {L : ScaledModel v κ₀} {W : World L.series} {x : W.Val (fun _ => X)}

def signal (x : W.Val (fun _ => X)) (j : J) (k : N n) : W.Val (fun _ => 𝓞 K) :=
  fun n ω => Y.y j (x n ω) k

lemma sees_taps (ha : W.Assigns (fun _ => A) x) (d : ℝ) :
    W.Sees ((Y.taps d).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (Y.t j - d) 0 (signal Y x j k) := by
  simp only [Track.taps, Test.read_sum, World.sees_finset_sup, Test.read_tap, Tap.sees_read,
    ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

lemma sees_taps_scale (ha : W.Assigns (fun _ => A) x) (r : ℝ) :
    W.Sees (((Y.taps 0).scale r).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (r * Y.t j) 0 (signal Y x j k) := by
  simp only [Track.taps, map_sum, Test.tap, Test.scale_run, sub_zero, Test.read_sum,
    World.sees_finset_sup, Test.read_run, Cmd.read, Tap.sees_read,
    ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

lemma sees_flag (ha : W.Assigns (fun _ => A) x) (F : Spectral.Flag) :
    W.Sees ((Y.flagTaps F).read L) x ↔
      ∀ j (i : N n), W.HasTapMod Y.cut (Y.t j + flagWeight F i) 0
        (fun b ω => ∑ k, ((rep n F.mat i k : ℤ) : 𝓞 K) * signal Y x j k b ω) := by
  simp only [Track.flagTaps, Test.read_sum, World.sees_finset_sup, Test.read_tap,
    Tap.sees_read, ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

lemma sees_aux (ha : W.Assigns (fun _ => A) x) (t : J → ℝ) :
    W.Sees ((∑ i, ∑ k, ∑ j, ∑ σ, Test.win (Y.auxWin a hd i k j σ)
      ((a.D i).scale κ hk) (t j)).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D i).scale κ hk) (t j) (a.χ i σ k)
        ((σ : Gal(K/ℚ)) • signal Y x j) := by
  simp only [Test.read_sum, World.sees_finset_sup, Test.read_win, Win.sees_read, ha,
    true_and, Finset.mem_univ, forall_true_left]
  rfl

lemma sees_star (ha : W.Assigns (fun _ => A) x) :
    W.Sees ((Y.star a hd hk).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D i).scale κ hk) (Y.t j) (a.χ i σ k)
        ((σ : Gal(K/ℚ)) • signal Y x j) :=
  sees_aux Y a hd hk ha _

end

lemma extract {L : ScaledModel v 0} [L.WindowLaws] {W : World L.series} {x : W.Val (fun _ => X)}
    (hx : W.Sees ((Y.star a hd hk).read L) x)
    (i : Fin k) (j : J) (σ : Gal(K/ℚ)) (k : N n) :
    L.RealizesProfile W Y.cut (((a.D i).scale κ hk).up 0 (Y.t j)) (σ • signal Y x j k) :=
  realizesProfile_of_basis rfl (a.χ i σ) (a.spans i σ) (fun l => (sees_star Y a hd hk hx.assigns).mp hx i l j σ) k


end Track

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
OAI/NumberTheory/Beal/NeutralSubstitution. Restoration of a block of literal taps over any initial test.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Track
variable {X : Type} {A : Env X} {J : Type} (Y : Track K A J n)
variable {k : ℕ} {d : ℝ} (a : Edition K n k d) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
variable {v : FinPlace K} [Fintype J] [Finite X] [Nonempty X]
omit [Finite X] [Nonempty X] in
lemma tap_induction (Q : Test K A → Prop) (h0 : Q 0)
    (ht : ∀ j k, Q (Test.tap (Y.arg j k) (Y.t j)))
    (ha : ∀ x y, Q x → Q y → Q (x+y)) : Q (Y.taps 0) := by
  simp only [Track.taps, sub_zero]
  exact Finset.sum_induction _ _ ha h0 fun j _ => Finset.sum_induction _ _ ha h0 fun k _ => ht j k

variable [IsGalois ℚ K] (lo : Jets.Lower K) (P : PriceSystem K)

include lo
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
lemma total (ht : ∀ j, 0 ≤ Y.t j) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Edition K n m d) (_ : Covers p a.D) (T : Test K A),
      P.C.cost (T + Y.star a hd hk + Y.taps 0) ≤
        P.C.cost (T + Y.star a hd hk) + ε / log p.val := by
  refine tap_induction Y (fun t =>
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Edition K n m d) (_ : Covers p a.D) (T : Test K A),
      P.C.cost (T + Y.star a hd hk + t) ≤
        P.C.cost (T + Y.star a hd hk) + ε / log p.val) ?_ ?_ ?_
  · intro ε hε
    exact ⟨0, fun p _ _ a _ T => by
      rw [add_zero]; exact le_add_of_nonneg_right (div_nonneg hε.le (prime_log_pos p).le)⟩
  · intro j k ε hε
    obtain ⟨R, hR⟩ := increment Y.cut lo P (Y.arg j k).typed (ht j) hε
    obtain ⟨B, hB⟩ := good_place (K := K)
    refine ⟨max R B, fun p hp m a hc T => ?_⟩
    obtain ⟨v, rfl, hu⟩ := hB p (le_trans (le_max_right ..) hp)
    refine hR hu (le_trans (le_max_left ..) hp) (hc.scale hk) (T + Y.star a hd hk) ?_
    intro L W x hx σ i
    rw [Test.read_add, World.sees_sup] at hx
    exact extract Y a hd hk hx.2 i j σ k
  · intro x y hx hy ε hε
    obtain ⟨R, hx⟩ := hx _ (half_pos hε)
    obtain ⟨R', hy⟩ := hy _ (half_pos hε)
    refine ⟨max R R', fun p hp m a hc T => ?_⟩
    have h₁ := hx p (le_trans (le_max_left ..) hp) a hc T
    have h₂ := hy p (le_trans (le_max_right ..) hp) a hc (T+x)
    rw [add_right_comm T x] at h₂
    rw [← add_assoc]
    linear_combination h₁ + h₂

end Track

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
The short windows are supplied by discounted taps at scale zero and flagged taps at positive scale.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Track
variable {X : Type} {A : Env X} {J : Type} (Y : Track K A J n)
variable {k : ℕ} {d : ℝ} (a : Edition K n k d) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
variable {v : FinPlace K} [Fintype J] [Finite X] [Nonempty X]

lemma lowered (L : ScaledModel v 0) [L.WindowLaws] :
    ((Y.star a hd hk).discount κ).read L ≤ (Y.taps d).read L := by
  rw [Y.star_discount]
  refine Read.le_iff.mpr fun W x hx => ?_
  exact (sees_aux Y a hd hk hx.assigns (fun j => Y.t j - d)).mpr fun _ _ j σ =>
    RealizesRow.of_taps σ ((sees_taps Y hx.assigns d).mp hx j) (.inl rfl)

lemma flagged (L : ScaledModel v κ) [L.WindowLaws] (F : Spectral.Flag)
    (h : ∀ i σ, Express (a.χ i σ) (rep n (flagMatrix F)) v (blend n (flagRate F (a.D i)))) :
    (Y.star a hd hk).read L ≤ (Y.flagTaps F).read L := by
  refine Read.le_iff.mpr fun W x hx => ?_
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    RealizesRow.of_flag hk σ ((sees_flag Y hx.assigns F).mp hx j) (h i σ) k

def Boost (L : ScaledModel v κ) (r : ℝ) {W : World L.series}
    (x : W.Val (fun _ => X)) (i : Fin k) (σ : Gal(K/ℚ)) (l : N n) (j : J) :=
  RealizesRow W Y.cut ((a.D i).scale κ hk) (r*Y.t j) (a.χ i σ l)
    (σ • signal Y x j)

lemma scaled_supply {L : ScaledModel v κ} {r : ℝ} {W : World L.series}
    {x : W.Val (fun _ => X)} (ha : W.Assigns (fun _ => A) x)
    (h : ∀ i σ l j, Y.Boost a hk L r x i σ l j) :
    W.Sees (((Y.star a hd hk).scale r).read L) x := by
  rw [Y.star_scale]
  exact (sees_aux Y a hd hk ha (fun j => r*Y.t j)).mpr fun i l j σ => h i σ l j

end Track

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
OAI/NumberTheory/Beal/NeutralSubstitution. The total ordinary charge of the auxiliary windows vanishes at high starting frequencies.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Track
variable {X : Type} {A : Env X} {J : Type} (Y : Track K A J n)
variable {k : ℕ} {d : ℝ} (a : Edition K n k d) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
variable {v : FinPlace K} [Fintype J] [Finite X] [Nonempty X]
lemma star_fee (k : ℕ) (hκ : 0 < κ) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ a : Edition K n k d, (∀ i, B ≤ (a.D i).lo) →
      (∀ i, (a.D i).lo / (a.D i).hi = z) →
        κ * (Y.star a hd hκ).fee ≤ ε := by
  obtain ⟨C, hC⟩ := Y.rowWin_rms
  let M := Y.cut.I.mass * |WindowPrice.psi z + C|
  have ht : Tendsto (fun B =>
      ∑ _i : Fin k, ∑ _k : N n, ∑ _j : J, ∑ _σ : Gal(K/ℚ), M / B) atTop (𝓝 0) := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    exact tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨B, hB, hB'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const hε)).exists
  refine ⟨B, ?_⟩
  intro a ha hz
  apply le_trans _ hB'
  simp only [star,starAt, map_sum, Test.win, Test.fee_run, Cmd.fee, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ => ?_
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, mul_div_mul_left _ _ hκ.ne', hz]
  have hmass : 0 ≤ Y.cut.I.mass := by unfold Sector.mass; positivity
  have hrms : (Y.auxWin a hd i k j σ).rms ≤ C :=
    hC _ _ _ _ _ (by
      intro v l
      simpa only [← neg_mul,InfinitePlace.norm_embedding_eq] using a.small i σ v.embedding k l)
  have hw : (a.D i).width ≤ B⁻¹ := calc
    _ ≤ 1 / (a.D i).lo := sub_le_self _ (one_div_nonneg.mpr (a.D i).hi_pos.le)
    _ ≤ B⁻¹ := by rw [← one_div]; gcongr; exact ha i
  calc
    _ = (a.D i).width *
        (Y.cut.I.mass * (WindowPrice.psi z + (Y.auxWin a hd i k j σ).rms)) := by
          rw [show (Y.auxWin a hd i k j σ).cut = Y.cut from rfl]
          field_simp
    _ ≤ B⁻¹ * M :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((add_le_add_right hrms _).trans (le_abs_self _)) hmass) (a.D i).width_pos.le
      |>.trans (mul_le_mul_of_nonneg_right hw (mul_nonneg hmass (abs_nonneg _)))
    _ = M / B := by ring

end Track

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Auxiliary windows on a full family of blocks and a joint price condition at infinity.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}

abbrev Family (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X) (J : Type)
    {H : Type} (rank : H → ℕ) := ∀ h : H, Track K A J (rank h)

abbrev Album (K : Type) [Field K] [NumberField K] {H : Type} (rank : H → ℕ)
    (k : ℕ) (d : H → ℝ) := ∀ h : H, Edition K (rank h) k (d h)

def edition (a : SetOfRows M rank U d p k) : Album K rank k d := fun h =>
  ⟨a.D,fun i σ => (a.χ i h σ).rows,fun i σ => (a.χ i h σ).spans,fun i σ => (a.χ i h σ).small⟩

namespace Family
variable [Fintype H] [Fintype J] (Y : Family K A J rank)
  (hd : ∀ h, 0 ≤ d h) (hk : 0 < κ)

def taps (d : H → ℝ) : Test K A := ∑ h, (Y h).taps (d h)
def flags (F : Spectral.Flag) : Test K A := ∑ h, (Y h).flagTaps F
def stars (a : Album K rank k d) : Test K A := ∑ h, (Y h).star (a h) (hd h) hk

variable [Finite X] [Nonempty X]

def Joint (P : PriceSystem K) (T : Test K A) (fee : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (k : ℕ) (z : ℝ), ∃ B : ℝ, ∀ a : Album K rank k d,
    (∀ h i, B ≤ ((a h).D i).lo) → (∀ h i, ((a h).D i).lo / ((a h).D i).hi = z) →
    ∀ V, (T + Y.stars hd hk a).Covered V →
      ∑ v ∈ V, v.place.weight * (P.C.cost (T + Y.stars hd hk a) -
        (P.W v κ).cost (T + Y.stars hd hk a)) ≤
          P.C.cost (T + Y.taps d) - P.C.cost (T + Y.stars hd hk a) + fee + ε

end Family

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
A uniform zero-scale restoration bound for an entire finite family.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}
namespace Family
variable [Fintype H] [Fintype J] [Finite X] [Nonempty X] (Y : Family K A J rank)
  (hd : ∀ h, 0 ≤ d h) (hk : 0 < κ) (P : PriceSystem K) (T : Test K A)
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

variable [IsGalois ℚ K] (lo : Jets.Lower K)
include lo

lemma total (ht : ∀ h j, 0 ≤ (Y h).t j) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Nat.Primes, R ≤ log p.val →
      ∀ {k} (a : Album K rank k d), (∀ h, Covers p (a h).D) → ∀ T : Test K A,
        P.C.cost (T+Y.stars hd hk a+Y.taps 0) ≤ P.C.cost (T+Y.stars hd hk a)+ε/log p.val := by
  unfold taps
  refine Finset.sum_induction _ (fun t =>
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Nat.Primes, R ≤ log p.val →
      ∀ {k} (a : Album K rank k d), (∀ h, Covers p (a h).D) → ∀ T : Test K A,
        P.C.cost (T+Y.stars hd hk a+t) ≤ P.C.cost (T+Y.stars hd hk a)+ε/log p.val) ?_ ?_ ?_
  · intro x y hx hy ε hε
    obtain ⟨R, hx⟩ := hx _ (half_pos hε)
    obtain ⟨R', hy⟩ := hy _ (half_pos hε)
    refine ⟨max R R', fun p hp k a hc T => ?_⟩
    have h₁ := hx p (le_trans (le_max_left ..) hp) a hc T
    have h₂ := hy p (le_trans (le_max_right ..) hp) a hc (T+x)
    rw [add_right_comm T x] at h₂
    rw [← add_assoc]
    linear_combination h₁+h₂
  · exact fun _ he => ⟨0,fun p _ _ _ _ _ => by
      rw [add_zero]; exact le_add_of_nonneg_right (div_nonneg he.le (prime_log_pos p).le)⟩
  intro h hh ε hε
  obtain ⟨R,hR⟩ := (Y h).total (hd h) hk lo P (ht h) ε hε
  refine ⟨R,fun p hp k a hc T => ?_⟩
  unfold stars
  rw [← Finset.sum_erase_add _ _ hh,← add_assoc T]
  exact hR p hp (a h) (hc h) _

lemma gap (ht : ∀ h j, 0 ≤ (Y h).t j) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ p : Nat.Primes, R ≤ log p.val →
      ∀ {k} (a : Album K rank k d), (∀ h, Covers p (a h).D) →
        (P.C.cost (T+Y.taps 0)-P.C.cost (T+Y.stars hd hk a))*log p.val ≤ ε := by
  obtain ⟨R,hR⟩ := Y.total hd hk P lo ht ε hε
  refine ⟨R,fun p hp k a hc => (le_div_iff₀ (prime_log_pos p)).mp ?_⟩
  rw [sub_le_iff_le_add']
  exact le_trans (P.C_transfer.cost_mono (by gcongr; exact le_self_add)) (hR p hp a hc T)

end Family

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Placing the weighted flags at the specified finite places and cooling the remaining ones.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}
namespace Family
variable [Fintype H] [Fintype J] [Finite X] [Nonempty X] (Y : Family K A J rank)
  (hd : ∀ h, 0 ≤ d h) (hk : 0 < κ) (P : PriceSystem K) (T : Test K A)
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

lemma flagged (a : SetOfRows M rank U d p k) (hv : v ∈ M.S) :
    (P.W v κ).cost (T+Y.stars hd hk (edition a)) ≤
      (P.W v κ).cost (T+Y.flags (M.flags v)) := by
  refine (P.W_transfer v hk).cost_le fun E => ?_
  rw [Test.read_add,Test.read_add,stars,flags,Test.read_sum,Test.read_sum]
  refine sup_le_sup le_rfl (Finset.sup_mono_fun fun h _ => ?_)
  exact (Y h).flagged _ (hd h) hk E _ fun i σ => (a.χ i h σ).flag v hv

lemma taps_at (E : ScaledModel v κ) (r : ℝ)
    {W : World E.series} {x : W.Val (fun _ => X)}
    (hx : W.Sees (((T + Y.taps 0).scale r).read E) x) (h : H) (j : J) (l : N (rank h)) :
    W.HasTapMod (Y h).cut (r*(Y h).t j) 0 ((Y h).signal x j l) := by
  have hx' := hx
  simp only [taps,map_add,map_sum,Test.read_add,World.sees_sup,Test.read_sum,
    World.sees_finset_sup,Finset.mem_univ,forall_true_left] at hx'
  exact ((Y h).sees_taps_scale hx.assigns r).mp (hx'.2.2 h) j l

lemma cooled (hT : T.Pure) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (a : Album K rank k d)
    (hu : ∀ (E : ScaledModel v κ) (W : World E.series) x,
      W.Sees (((T+Y.taps 0).scale r).read E) x →
        ∀ h i σ l j, (Y h).Boost (a h) hk E r x i σ l j) :
    (P.W v κ).cost (T+Y.stars hd hk a) ≤
      r*P.C.cost (T+Y.taps 0)+(1-r)*P.C.cost (T+Y.stars hd hk a) := by
  apply (P.recession_scale v hk hr.2 _).trans
  rw [← P.C_scale_nonneg hr.1]
  refine add_le_add ?_ le_rfl
  have hp : ((T+Y.taps 0).scale r).Pure := by
    rw [Test.Pure,Test.all_scale,Test.all_add]
    exact ⟨hT,by simp [taps,Track.taps]⟩
  apply le_trans _ (P.dom v hk hp)
  refine (P.W_transfer v hk).cost_le fun E => Read.le_iff.mpr fun W x hx => ?_
  have h₁ := hx
  rw [map_add, Test.read_add, World.sees_sup] at h₁
  rw [map_add, Test.read_add, World.sees_sup, stars,map_sum,Test.read_sum,World.sees_finset_sup]
  exact ⟨h₁.1,hx.assigns,fun h _ => (Y h).scaled_supply _ (hd h) hk hx.assigns (hu E W x hx h)⟩

end Family

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
A single resonant interval bounds every active prime, uniformly in the chosen auxiliary bands.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}

def Includes (I : Band) (L : Layers ι) (U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι') :=
  ∀ D p, p ∉ denominators I D → L.level D p = 0 ∧ ∀ h σ, Scalar.q (U h σ) D p = 0

lemma absent {I D : Band} (h : ∀ i, L.band i ≤ I) (hp : p ∉ denominators I D) :
    L.level D p = 0 := by
  apply L.level_zero
  intro e
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp e
  obtain ⟨h₁,h₂⟩ := mem_denominators.mp hi
  obtain ⟨h₃,h₄⟩ := Band.le_iff.mp (h i)
  exact hp (mem_denominators.mpr ⟨(mul_le_mul_of_nonneg_left h₃ (prime_pos p).le).trans h₁,
    h₂.trans_le (mul_le_mul_of_nonneg_left h₄ (prime_pos p).le)⟩)

lemma includes_of {I : Band} (hL : ∀ i, L.band i ≤ I)
    (hU : ∀ h σ a i, (U h σ a).band i ≤ I) : Includes I L U := by
  intro D p hp
  refine ⟨absent hL hp,fun h σ => ?_⟩
  exact Finset.sum_eq_zero fun a _ => by simp [Scalar.selected,absent (hU h σ a) hp]

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Local substitution needs extra readings only at primes resonant with the outer interval.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}
namespace Family
variable [Fintype H] [Fintype J] [Finite X] [Nonempty X] (Y : Family K A J rank)
  (hd : ∀ h, 0 ≤ d h) (hk : 0 < κ) (P : PriceSystem K) (T : Test K A)
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

def Release (I : Band) (δ : ℝ) (L : Layers ι) (z : K)
    (U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι') (v : FinPlace K) :=
  ∀ (r : ℝ), r = cooling I δ v.resPrime → r ≤ 1 →
    ∀ (E : ScaledModel v κ) (W : World E.series) x,
      W.Sees (((T+Y.taps 0).scale r).read E) x →
    ∀ D : Band, v.resPrime ∈ denominators I D →
    ∀ h σ (Z : Matrix (N (rank h)) (N (rank h)) K),
      Express Z (rep (rank h) (poleMatrix (frob v z))) v
        (fun j => Short.charge L (U h σ) D v.resPrime j * lp v) →
    ∀ l j, RealizesRow W (Y h).cut (D.scale κ hk) (r*(Y h).t j) (Z l) (σ • (Y h).signal x j)

lemma resonate (hT : T.Pure) {I : Band} (hi : Includes I L U)
    (a : SetOfRows M rank U d p k) (hv : v ∉ M.S) {δ r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ i, v.resPrime ∈ denominators I (a.D i) →
      Y.Release hk T I δ L M.z U v ∧ r = cooling I δ v.resPrime) :
    (P.W v κ).cost (T+Y.stars hd hk (edition a)) ≤
      r*P.C.cost (T+Y.taps 0)+(1-r)*P.C.cost (T+Y.stars hd hk (edition a)) := by
  refine Y.cooled hd hk P T hT hr _ fun E W x hx h i σ l j => ?_
  by_cases hh : v.resPrime ∈ denominators I (a.D i)
  · obtain ⟨hr',he⟩ := hu i hh
    exact hr' r he hr.2 E W x hx _ hh h σ _ ((a.χ i h σ).pole v hv) l j
  obtain ⟨h₁,h₂⟩ := hi _ _ hh
  exact RealizesRow.of_taps σ (Y.taps_at T E r hx h j)
    (.inr ((a.χ i h σ).plain v hv h₁ (h₂ h σ) l))

end Family

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Neutral substitution with a uniform loss on every resonant prime, before taking the final discount limit.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}
namespace Family
variable [Fintype H] [Fintype J] [Finite X] [Nonempty X] (Y : Family K A J rank)
  (hd : ∀ h, 0 ≤ d h) (hk : 0 < κ) (P : PriceSystem K) (T : Test K A)
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

open Finset
variable [IsGalois ℚ K]

def debt (Y : Family K A J rank) (κ : ℝ) (P : PriceSystem K) (T : Test K A)
    (f : FinPlace K → Spectral.Flag) (S : Finset (FinPlace K)) :=
  ∑ v ∈ S, v.place.weight * (P.C.cost (T+Y.taps 0) - (P.W v κ).cost (T+Y.flags (f v)))

lemma replace_rows (lo : Jets.Lower K)
    (ht : ∀ h j, 0 ≤ (Y h).t j) (hT : T.Pure) {I : Band} {δ fee : ℝ}
    (hi : Includes I L U) (hδ : 0 < δ) (hR : 0 < L.R)
    (hs : ∀ᶠ v in cofinite, Y.Release hk T I δ L M.z U v)
    (hc : ∀ h σ, d h = 0 ∨ d h < delta L (rank h) (U h σ))
    (hj : Y.Joint hd hk P T fee) :
    Y.debt κ P T M.flags M.S ≤ P.C.cost (T+Y.taps d)-P.C.cost (T+Y.taps 0)+fee := by
  obtain ⟨z,C,hC,hc⟩ := common_cover M hR rank U d hc
  obtain ⟨C',hC',B,hB⟩ := cooling_plan PrimeEstimate.result I hδ hs
  let w (v : FinPlace K) := v.place.weight
  have hn : ∀ v, 0 ≤ w v := fun v => v.place.weight_pos.le
  refine remove_error _ (charge_pos w hn M.S ∅ (mul_pos hC' hC).le) fun ε hε => ?_
  obtain ⟨R,hR⟩ := Y.gap hd hk P T lo ht hε
  obtain ⟨p,hp,k,hk',ha⟩ := hc (max R 1)
  obtain ⟨R',hR'⟩ := hj ε hε k z
  obtain ⟨a,hA,hz⟩ := ha (max R' B)
  obtain ⟨b⟩ := hB k a.D (fun i => (le_max_right ..).trans (hA i))
  obtain ⟨V,hV,hSV⟩ := ((covered (T+Y.stars hd hk (edition a))).and
    (eventually_ge_atTop M.S)).exists
  have hp' := max_le_iff.mp hp
  have hcost (W : Finset (FinPlace K)) :
      ∑ v ∈ W, w v * b.scale v ≤ C'*C*log p.val := by
    apply (b.cost W).trans
    rw [mul_comm _ C',mul_assoc]
    exact mul_le_mul_of_nonneg_left hk' hC'.le
  have h := balance w hn (by simp : Disjoint M.S (∅ : Finset (FinPlace K))) hSV (empty_subset V)
    (w := fun v => (P.W v κ).cost (T+Y.stars hd hk (edition a)))
    (wf := fun v => (P.W v κ).cost (T+Y.flags (M.flags v))) (w0 := fun _ => 0)
    hε hp'.2 (hR p hp'.1 (edition a) (fun _ => a.cover))
    (hR' (edition a) (fun _ i => (le_max_left ..).trans (hA i)) (fun _ => hz) V hV)
    (fun _ hv => Y.flagged hd hk P T a hv) (by simp) (fun v => (b.range v).1)
    hcost (fun v hv _ => Y.resonate hd hk P T hT hi a hv (b.range v) (b.hits v))
  simpa only [debt,w,sum_empty, add_zero] using h

end Family

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
The finite-place bound with full per-block discounts, including blocks with no available discount.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}
namespace Family
variable [Fintype H] [Fintype J] [Finite X] [Nonempty X] (Y : Family K A J rank)
  (hd : ∀ h, 0 ≤ d h) (hk : 0 < κ) (P : PriceSystem K) (T : Test K A)
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

variable [IsGalois ℚ K]
include hd

lemma neutral (lo : Jets.Lower K)
    (ht : ∀ h j, 0 ≤ (Y h).t j) (hT : T.Pure) {I : Band} {δ fee : ℝ}
    (hi : Includes I L U) (hδ : 0 < δ) (hR : 0 < L.R)
    (hs : ∀ᶠ v in cofinite, Y.Release hk T I δ L M.z U v)
    (hc : ∀ h σ, d h ≤ delta L (rank h) (U h σ))
    (hj : ∀ b : H → ℝ, ∀ hb : ∀ h, 0 ≤ b h, b ≤ d → Y.Joint hb hk P T fee) :
    Y.debt κ P T M.flags M.S ≤ P.C.cost (T+Y.taps d)-P.C.cost (T+Y.taps 0)+fee := by
  let f (u : ℝ) (h : H) := u*d h
  have ht' : Continuous (fun u => P.C.cost (T+Y.taps (f u))) :=
    P.C_transfer.continuous_cost fun x y t _ =>
      (Test.Mix.refl T t).add (Test.Mix.sum fun _ _ => Test.Mix.sum fun _ _ =>
        Test.Mix.sum fun _ _ => .run (le_of_eq (by simp only [f]; ring)))
  have he := (ht'.continuousWithinAt (x:=1) (s:=Set.Iio 1)).tendsto
  have hu : f 1 = d := funext fun h => one_mul (d h)
  rw [hu] at he
  apply ge_of_tendsto ((he.sub_const _).add_const _)
  have hn : ∀ᶠ u in 𝓝[<] (1:ℝ), 0 < u := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  filter_upwards [hn,self_mem_nhdsWithin] with u hu hu'
  have hb (h) : 0 ≤ f u h := mul_nonneg hu.le (hd h)
  have hbd : f u ≤ d := fun h => mul_le_of_le_one_left (hd h) (le_of_lt hu')
  apply Y.replace_rows hb hk P T lo ht hT hi hδ hR hs _ (hj _ hb hbd)
  intro h σ
  rcases (hd h).eq_or_lt with h₀ | hp
  · exact Or.inl (by simp only [f,← h₀,mul_zero])
  exact Or.inr ((mul_lt_of_lt_one_left hp hu').trans_le (hc h σ))

end Family

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
JetBounds. Choose the jet precision after the pole order is known.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Jets ProbeCalculus.BProbe OrderTriple.Sweep
variable {v : FinPlace K} {κ : ℝ} {E : ScaledModel v κ} {W : World E.series}
  {P : Prism v.resPrime K} {f : ℝ → ℝ} {I : Sector} {D B : Band}
  {τ σ : Gal(K/ℚ)} {x y : W.Val (fun _ => 𝓞 K)} {a t u δ : ℝ} {j : ℕ}

def Feed (W : World E.series) (I : Sector) (τ : Gal(K/ℚ)) (j : ℕ) (D : Band)
    (t : ℝ) (x : W.Val (fun _ => 𝓞 K)) : Prop :=
  ∃ N : ℕ, ∀ ⦃P : Prism v.resPrime K⦄ ⦃b : Budget v.resPrime⦄
    ⦃T : Jets.Frame E.series P b⦄, Ready T → N ≤ b.n →
      Given W T I (0,emb v τ) j D t x

theorem tall_frame (N : ℕ) (av : Available v P) (L : ScaledModel v κ) (hk : 0 < κ) (hf : Window 0 f) :
    ∃ (b : Budget v.resPrime) (T : Frame L.series P b) (g : Strip b),
      Ready T ∧ 1 ≤ b.shifts ∧ N ≤ b.n ∧ ∀ r, 0 < r → g r = f (freq v κ 1 * r) := by
  have w := hf.dilate (freq_pos (v := v) (m := 1) hk)
  obtain ⟨M, hM⟩ := w.bdd
  obtain ⟨_, u, hp, hu, high⟩ := w.band.compactRange
  obtain ⟨b, T, hr, he, hs, hn⟩ := available av L hk (u*M) 1 N
  refine ⟨b, T, Strip.clip b _ w, hr, hs, hn, fun r h => Strip.clip_of_low h ?_⟩
  by_cases hn : f (freq v κ 1 * r) = 0
  · rw [hn, mul_zero]
    exact b.pos.le
  exact (mul_le_mul (high ⟨h, hn⟩).2 (hM _ h) (w.le h) (hp.trans hu).le).trans he

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
JetBounds. Frobenius transfer from a jet of any positive order.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Jets ProbeCalculus.BProbe OrderTriple.Sweep
variable {v : FinPlace K} {κ : ℝ} {E : ScaledModel v κ} {W : World E.series}
  {P : Prism v.resPrime K} {f : ℝ → ℝ} {I : Sector} {D B : Band}
  {τ σ : Gal(K/ℚ)} {x y : W.Val (fun _ => 𝓞 K)} {a t u δ : ℝ} {j : ℕ}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

variable [IsGalois ℚ K]
lemma carry (lo : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hf : Window 0 f) (ha : 0 ≤ a) (ht : a ≤ t) (hj : 1 ≤ j)
    (low : ∀ r, 0 < r → r * (f r - a) ≤ κ * (j * Real.log v.resPrime.val))
    (le : ∀ r, 0 < r → f (freq v κ 1 * r) ≤ D.up a t r)
    (hx : Feed W I τ j D t x) (basal : W.HasTapMod (.full I) a 0 x) :
    E.RealizesProfile W (.full I) f (frob v • τ⁻¹ • x) := by
  obtain ⟨N,hx⟩ := hx
  obtain ⟨P, av⟩ := lo v
  obtain ⟨b,T,g,h,hs,hn,hg⟩ := tall_frame (max N (2*j)) av E hk hf
  have gl (r) (hr : 0 < r) : g r ≤ D.up a t r := (hg r hr).trans_le (le r hr)
  have hw : (g.cut D).Ceil t := by
    intro r hr
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
      exact (gl r hr).trans_eq (by rw [D.up_of_mem _ _ hd,max_eq_right ht])
    rw [g.cut_on D hd]
    exact ha.trans ht
  have eq : (g.cut D).cool a = g.cool a := by
    refine Strip.ext_pos fun r hr => ?_
    rw [Strip.cool_apply _ ha, Strip.cool_apply _ ha]
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
    · have := gl r hr
      rw [D.up_of_notMem _ _ hd] at this
      rw [max_eq_left (sub_nonpos.mpr this), g.cut_on D hd, max_eq_left (sub_nonpos.mpr ha)]
  rw [← mul_smul, show frob v * τ⁻¹ = (twist v τ)⁻¹ by simp [twist],
    h.realizesProfile_iff hs _ hf hg]
  have h₀ := hx h (le_trans (le_max_left ..) hn) (g.cut D) (fun _ he => g.cut_on D he) hw
  refine ⟨basal.typed,basal.floor,supply_of_cool ha basal (World.supplies_full.mpr h₀) ?_⟩
  change (T.jet I (1,emb v (twist v τ)) 1 g).cool a ≤ (T.jet I (0,emb v τ) j (g.cut D)).cool a
  rw [T.jet_cool _ _ _ _ ha,T.jet_cool _ _ _ _ ha,eq]
  refine T.twist_order _ hu hs _ ((le_max_right ..).trans hn) hj ?_
  intro r hr
  rw [g.cool_apply ha,mul_max_of_nonneg _ _ hr.le,mul_zero,Nat.add_sub_cancel]
  refine max_le (mul_nonneg (Nat.cast_nonneg _) (threshold_pos ..).le) ?_
  rw [hg _ hr,threshold,pow_one,← mul_div_assoc]
  exact step_threshold hk (low _ (mul_pos (freq_pos hk) hr))

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
On a resonant interval the energy of each pole fits in a single cooled depth step.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Jets ProbeCalculus.BProbe OrderTriple.Sweep
variable {v : FinPlace K} {κ : ℝ} {E : ScaledModel v κ} {W : World E.series}
  {P : Prism v.resPrime K} {f : ℝ → ℝ} {I : Sector} {D B : Band}
  {τ σ : Gal(K/ℚ)} {x y : W.Val (fun _ => 𝓞 K)} {a t u δ : ℝ} {j : ℕ}

lemma pole_coupon {B₀ : Band} (hδ : 0 < δ) (hp : v.resPrime ∈ denominators B₀ D)
    (hj : (j:ℝ)*δ ≤ 2) {r : ℝ} (hr : r ∈ D) :
    j*log v.resPrime.val/r ≤ cooling B₀ δ v.resPrime := by
  have hr' := D.pos.trans_le hr.1
  apply le_of_mul_le_mul_right _ hδ
  refine le_trans ?_ (cooling_budget hδ hp hr)
  rw [div_mul_eq_mul_div,mul_right_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj (prime_log_pos _).le) hr'.le

lemma pole_lid {B₀ : Band} (hk : 0 < κ) (hδ : 0 < δ) (ha : a = cooling B₀ δ v.resPrime)
    (hp : v.resPrime ∈ denominators B₀ D) (hb : v.resPrime ∈ denominators B D)
    (hj : (j:ℝ)*δ ≤ 2) (ht : 0 ≤ t) (r : ℝ) (hr : 0 < r) :
    (D.scale κ hk).lid 0 (a*t) (κ * (j * log v.resPrime.val)) (freq v κ 1*r) ≤
      B.up (a*t) (a*(t+1)) r := by
  subst a
  have ha := (cooling_pos (I:=B₀) (p:=v.resPrime) hδ).le
  have ht' := mul_nonneg ha ht
  by_cases h : freq v κ 1*r ∈ D.scale κ hk
  · have hm := (Band.mem_scale ..).mp h
    have hm' : r ∈ B := by
      rw [← Band.mul_mem_scale _ _ (prime_pos v.resPrime)]
      apply denominators_band hb
      rwa [← freq_step,freq_zero,← mul_assoc,mul_comm _ κ,mul_assoc,mul_div_cancel_left₀ _ hk.ne'] at hm
    rw [Band.lid_of_mem _ _ _ _ h,Band.up_of_mem _ _ _ hm',mul_add,mul_one]
    refine max_le_max ht' (add_le_add le_rfl ?_)
    rw [mul_comm κ]
    apply le_trans _ (pole_coupon hδ hp hj hm)
    rw [div_div_eq_mul_div]
  rw [Band.lid_of_notMem _ _ _ _ h]
  exact ht'.trans ((B.window_up ..).le hr)

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Transfer of every positive pole order, with a separate trivial reading at order zero.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Jets ProbeCalculus.BProbe OrderTriple.Sweep
variable {v : FinPlace K} {κ : ℝ} {E : ScaledModel v κ} {W : World E.series}
  {P : Prism v.resPrime K} {f : ℝ → ℝ} {I : Sector} {D B : Band}
  {τ σ : Gal(K/ℚ)} {x y : W.Val (fun _ => 𝓞 K)} {a t u δ : ℝ} {j : ℕ}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

variable [IsGalois ℚ K]

lemma lift_positive (lo : Lower K) {B₀ : Band} (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hδ : 0 < δ) (ha : a = cooling B₀ δ v.resPrime)
    (hp : v.resPrime ∈ denominators B₀ D) (hb : v.resPrime ∈ denominators B D)
    (hj : (j:ℝ)*δ ≤ 2) (hj' : 1 ≤ j) (ht : 0 ≤ t)
    (hx : Feed W I τ j B (a*(t+1)) x) (basal : W.HasTapMod (.full I) (a*t) 0 x) :
    E.RealizesProfile W (.full I) ((D.scale κ hk).lid 0 (a*t) (κ * (j * lp v)))
      (frob v • τ⁻¹ • x) := by
  have ha' : 0 < a := ha ▸ cooling_pos hδ
  have hp' := mul_nonneg ha'.le ht
  refine carry lo hk hu (Band.window_lid ..) hp'
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha'.le) hj'
    ?_ (pole_lid hk hδ ha hp hb hj ht) hx basal
  intro r hr
  have hu' : 0 ≤ κ * (j * lp v) :=
    mul_nonneg hk.le (mul_nonneg (Nat.cast_nonneg _) (lp_pos _).le)
  by_cases h : r ∈ D.scale κ hk
  · rw [Band.lid_of_mem _ _ _ _ h,max_eq_right (add_nonneg hp' (div_nonneg hu' hr.le)), add_sub_cancel_left,mul_div_cancel₀ _ hr.ne']
    exact le_rfl
  rw [Band.lid_of_notMem _ _ _ _ h]
  exact (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr hp')).trans hu'

lemma lift_all (lo : Lower K) {B₀ : Band} (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hδ : 0 < δ) (ha : a = cooling B₀ δ v.resPrime)
    (hp : v.resPrime ∈ denominators B₀ D) (hj : (j:ℝ)*δ ≤ 2) (ht : 0 ≤ t)
    (hx : 1 ≤ j → ∃ B : Band, v.resPrime ∈ denominators B D ∧ Feed W I τ j B (a*(t+1)) x)
    (basal : W.HasTapMod (.full I) (a*t) 0 x) :
    E.RealizesProfile W (.full I) ((D.scale κ hk).lid 0 (a*t) (κ * (j * lp v)))
      (frob v • τ⁻¹ • x) := by
  by_cases h : 1 ≤ j
  · obtain ⟨B,hB,hx⟩ := hx h
    exact lift_positive lo hk hu hδ ha hp hB hj h ht hx basal
  rw [show j = 0 by omega,Nat.cast_zero,zero_mul,mul_zero,Band.lid_zero]
  exact ScaledModel.RealizesProfile.up_of_exact (tapped_conj _ (tapped_conj _ basal)) _

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
The residue row is lifted through an integral form at each label. All but finitely many primes permit every denominator.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Jets ProbeCalculus.BProbe OrderTriple.Sweep
variable {v : FinPlace K} {κ : ℝ} {E : ScaledModel v κ} {W : World E.series}
  {P : Prism v.resPrime K} {f : ℝ → ℝ} {I : Sector} {D B : Band}
  {τ σ : Gal(K/ℚ)} {x y : W.Val (fun _ => 𝓞 K)} {a t u δ : ℝ} {j : ℕ}
variable {z : K} {Y : N n → W.Val (fun _ => 𝓞 K)} {S : Matrix (N n) (N n) K}

def form (b : N n → K) (Y : N n → W.Val (fun _ => 𝓞 K)) :
    W.Val (fun _ => 𝓞 K) := fun l ω => ∑ i, (clearRow b).num i * Y i l ω

lemma form_tap {c : Cut} (b : N n → K) (hy : ∀ i, W.HasTapMod c t 0 (Y i)) :
    W.HasTapMod c t 0 (form b Y) :=
  World.hasTapMod_pointwise_sum fun i _ => (hy i).mul_left _

def route (n : ℕ) (z : K) (τ : Gal(K/ℚ)) := rep n (poleMatrix (τ z))

lemma clear_unit (z : K) (n : ℕ) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ (σ τ : Gal(K/ℚ)) (i : N n),
      v.abv (σ ((clearRow (route n z τ i)).d:K)) = 1 := by
  refine eventually_all.mpr fun σ => eventually_all.mpr fun τ => eventually_all.mpr fun i =>
    Place.eventually_iff_fin.mp (Place.eventually_one ((map_ne_zero σ).mpr ?_))
  exact_mod_cast (clearRow (route n z τ i)).ne

lemma route_apply (z : K) (σ τ : Gal(K/ℚ)) (i j : N n) :
    σ (route n z τ i j) = route n z (σ*τ) i j := by
  have he : (poleMatrix (τ z)).map σ.toRingEquiv.toRingHom = poleMatrix ((σ*τ) z) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [poleMatrix]
  change ((rep n (poleMatrix (τ z))).map σ.toRingEquiv.toRingHom) i j = _
  rw [rep_map,he]
  rfl

lemma form_eq (Y : N n → W.Val (fun _ => 𝓞 K)) (z : K) (σ τ : Gal(K/ℚ))
    (i : N n) (l ω) :
    ((σ • form (route n z τ i) Y) l ω : K) =
      σ ((clearRow (route n z τ i)).d:K) *
        ∑ j, route n z (σ*τ) i j * ((σ • Y) j l ω:K) := by
  change σ ((∑ j, (clearRow (route n z τ i)).num j * Y j l ω : 𝓞 K):K) = _
  simp [Cleared.eqn,route_apply,Finset.mul_sum,mul_assoc]
  rfl

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
A separate resonant order on each leading form is enough for every linear combination in the local lattice.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Jets ProbeCalculus.BProbe OrderTriple.Sweep
variable {v : FinPlace K} {κ : ℝ} {E : ScaledModel v κ} {W : World E.series}
  {P : Prism v.resPrime K} {f : ℝ → ℝ} {I : Sector} {D B : Band}
  {τ σ : Gal(K/ℚ)} {x y : W.Val (fun _ => 𝓞 K)} {a t u δ : ℝ} {j : ℕ}
variable {z : K} {Y : N n → W.Val (fun _ => 𝓞 K)} {S : Matrix (N n) (N n) K}

variable [E.WindowLaws]
lemma mixed_forms (hk : 0 < κ) (q : N n → ℕ)
    (hc : ∀ i, v.abv (σ ((clearRow (route n z τ i)).d:K)) = 1)
    (he : Express S (route n z (σ*τ)) v (fun i => q i * lp v))
    (hy : ∀ i, E.RealizesProfile W (.full I)
      ((D.scale κ hk).lid 0 t (κ * (q i * lp v))) (σ • form (route n z τ i) Y))
    (l : N n) : RealizesRow W (.full I) (D.scale κ hk) t (S l) (σ • Y) := by
  obtain ⟨C,rfl,hC⟩ := he
  let b (i : N n) := σ ((clearRow (route n z τ i)).d:K)
  have hn (i) : b i ≠ 0 := by
    intro h
    have hv : v.abv (b i) = 1 := hc i
    simp [h] at hv
  refine RealizesRow.of_linearCombination _ (fun i => C l i/b i) _
    (fun i => (D.scale κ hk).window_lid ..) hy ?_ ?_
  · intro m ω
    simp only [Matrix.mul_apply,Finset.sum_mul,form_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_assoc,← Finset.mul_sum]
    change _ = _ / b i * (b i * _)
    rw [← mul_assoc,div_mul_cancel₀ _ (hn i)]
  intro i hi r hr
  have hr0 := (D.scale κ hk).pos.trans_le hr.1
  rw [Band.lid_of_mem _ _ _ _ hr]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hr0.le)
  rw [add_mul,div_mul_cancel₀ _ hr0.ne']
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (v.abv.pos hi)).mpr ?_) hk.le)
  rw [map_div₀,show v.abv (b i) = 1 from hc i,div_one]
  exact hC l i

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Assemble the order-by-order jet transfers for a symmetric block.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Jets ProbeCalculus.BProbe OrderTriple.Sweep
variable {v : FinPlace K} {κ : ℝ} {E : ScaledModel v κ} {W : World E.series}
  {P : Prism v.resPrime K} {f : ℝ → ℝ} {I : Sector} {D B : Band}
  {τ σ : Gal(K/ℚ)} {x y : W.Val (fun _ => 𝓞 K)} {a t u δ : ℝ} {j : ℕ}
variable {z : K} {Y : N n → W.Val (fun _ => 𝓞 K)} {S : Matrix (N n) (N n) K}
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

variable [IsGalois ℚ K]
lemma combined_lift (lo : Lower K) {B₀ : Band} (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hδ : 0 < δ) (ha : a = cooling B₀ δ v.resPrime)
    (hp : v.resPrime ∈ denominators B₀ D) (ht : 0 ≤ t) (e : σ*τ = frob v)
    (q : N n → ℕ) (hδ' : ∀ i, (q i:ℝ)*δ ≤ 2)
    (hc : ∀ i, v.abv (σ ((clearRow (route n z τ i)).d:K)) = 1)
    (he : Express S (route n z (frob v)) v (fun i => q i * lp v))
    (hy : ∀ i, W.HasTapMod (.full I) (a*t) 0 (Y i))
    (hx : ∀ i, 1 ≤ q i → ∃ B : Band, v.resPrime ∈ denominators B D ∧
      Feed W I τ (q i) B (a*(t+1)) (form (route n z τ i) Y))
    (l : N n) : RealizesRow W (.full I) (D.scale κ hk) (a*t) (S l) (σ • Y) := by
  refine mixed_forms hk q hc (by rwa [e]) (fun i => ?_) l
  have h := lift_all lo hk hu hδ ha hp (hδ' i) ht (hx i) (form_tap _ hy)
  rwa [← mul_smul,← e,mul_inv_cancel_right] at h

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Uniformly bounded order gives a single positive parameter for the cooling argument.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}

def peak (L : Layers ι) := ∑ i, L.order i

lemma level_peak (L : Layers ι) (D : Band) (p : Nat.Primes) : L.level D p ≤ peak L := by
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  exact Nat.zero_le _

lemma total_peak (L : Layers ι) (A : (ZMod m)ˣ → Layers ι') (D : Band) (p : Nat.Primes)
    (j : N n) :
    Short.charge L A D p j ≤ (∑ a, peak (A a))+n*peak L := by
  apply Nat.add_le_add _ (Nat.mul_le_mul (show j.val ≤ n by omega) (level_peak ..))
  apply Finset.sum_le_sum
  intro i _
  exact le_trans (by unfold Scalar.selected; split <;> simp) (level_peak (A i) D p)

lemma step [Fintype H] (L : Layers ι) (rank : H → ℕ)
    (U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h σ D p (j : N (rank h)),
      (Short.charge L (U h σ) D p j:ℝ)*δ ≤ 2 := by
  let M (x : H × Gal(K/ℚ)) := (∑ a, peak (U x.1 x.2 a))+rank x.1*peak L
  let B : ℝ := ∑ i, (M i:ℝ)
  have hp : 0 < B+1 := by unfold B; positivity
  refine ⟨2/(B+1),div_pos zero_lt_two hp,fun h σ D p j => ?_⟩
  have hl : (Short.charge L (U h σ) D p j:ℝ) ≤ B :=
    (show (Short.charge L (U h σ) D p j:ℝ) ≤ (M (h,σ):ℝ) from Nat.cast_le.mpr (total_peak L (U h σ) D p j)).trans (Finset.single_le_sum
      (f:=fun i => (M i:ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (h,σ)))
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
All slot bands lie in one compact range, even for empty index sets.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}

lemma outer [Fintype H] (L : Layers ι) (U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι') :
    ∃ B : Band, Includes B L U := by
  have small (D : Band) : ∀ᶠ x : ℝ in 𝓝[>] 0, x < D.lo :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds D.pos)
  have high (D : Band) : ∀ᶠ x : ℝ in atTop, D.hi < x := eventually_gt_atTop _
  obtain ⟨x,hx,hx',hx₀⟩ := ((eventually_all.mpr fun i => small (L.band i)).and
    ((eventually_all.mpr fun h => eventually_all.mpr fun σ =>
      eventually_all.mpr fun a => eventually_all.mpr fun i => small ((U h σ a).band i)).and
        self_mem_nhdsWithin)).exists
  obtain ⟨y,hy,hy',hy₀⟩ := ((eventually_all.mpr fun i => high (L.band i)).and
    ((eventually_all.mpr fun h => eventually_all.mpr fun σ =>
      eventually_all.mpr fun a => eventually_all.mpr fun i => high ((U h σ a).band i)).and
        (eventually_gt_atTop x))).exists
  exact ⟨⟨x,y,hx₀,hy₀⟩,includes_of (fun i => Band.le_iff.mpr ⟨(hx i).le,(hy i).le⟩)
    (fun h σ a i => Band.le_iff.mpr ⟨(hx' h σ a i).le,(hy' h σ a i).le⟩)⟩

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Release at all large primes follows from supplying one jet for every resonant leading form.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}
namespace Family
variable [Fintype H] [Fintype J] [Finite X] [Nonempty X] (Y : Family K A J rank)
  (hd : ∀ h, 0 ≤ d h) (hk : 0 < κ) (P : PriceSystem K) (T : Test K A)
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

def Fed (κ : ℝ) (I : Sector) (L : Layers ι) (z : K)
    (U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι') (v : FinPlace K) :=
  ∀ (r : ℝ), 0 < r → r ≤ 1 →
    ∀ (E : ScaledModel v κ) (W : World E.series) x,
      W.Sees (((T+Y.taps 0).scale r).read E) x →
    ∀ (D : Band) h (σ τ : Gal(K/ℚ)), σ*τ = frob v →
    ∀ i : N (rank h), 1 ≤ Short.charge L (U h σ) D v.resPrime i →
    ∀ j, ∃ B : Band, v.resPrime ∈ denominators B D ∧
      Feed W I τ (Short.charge L (U h σ) D v.resPrime i) B (r*((Y h).t j+1))
        (form (route (rank h) z τ i) ((Y h).signal x j))

variable [IsGalois ℚ K] {I : Sector}

lemma release (lo : Jets.Lower K) (ht : ∀ h j, 0 ≤ (Y h).t j)
    (hI : ∀ h, (Y h).cut = .full I) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : ∀ h σ D p (i : N (rank h)), (Short.charge L (U h σ) D p i:ℝ)*δ ≤ 2)
    {z : K} (hs : ∀ᶠ v in cofinite, Y.Fed T κ I L z U v) (B₀ : Band) :
    ∀ᶠ v in cofinite, Y.Release hk T B₀ δ L z U v := by
  filter_upwards [hs,discr_unit,eventually_all.mpr fun h => clear_unit z (rank h)]
    with v hfeed hu hclear r hr hr' E W x hx D hp h σ Z hZ l j
  let τ := σ⁻¹ * frob v
  have he : σ * τ = frob v := by simp [τ]
  have ha : 0 < r := hr ▸ cooling_pos hδ
  rw [hI h]
  refine combined_lift lo hk hu hδ hr hp (ht h j) he _ (hδ' h σ D v.resPrime)
    (hclear h σ τ) hZ (fun i => ?_) (fun i hi => hfeed r ha hr' E W x hx D h σ τ he i hi j) l
  rw [← hI h]
  exact Y.taps_at T E r hx h j i

end Family

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Outside the weighted set the integer flag taps cost at most the ordinary coordinate taps.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}
namespace Family
variable [Fintype H] [Fintype J] [Finite X] [Nonempty X] (Y : Family K A J rank)
  (hd : ∀ h, 0 ≤ d h) (hk : 0 < κ) (P : PriceSystem K) (T : Test K A)
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

open Finset
variable {f : FinPlace K → Spectral.Flag} {S S' : Finset (FinPlace K)}

include hk
lemma free (h : (f v).w = 0) :
    (P.W v κ).cost (T+Y.flags (f v)) ≤ (P.W v κ).cost (T+Y.taps 0) := by
  refine (P.W_transfer v hk).cost_le fun E => ?_
  rw [Test.read_add,Test.read_add,taps,flags,Test.read_sum,Test.read_sum]
  refine sup_le_sup le_rfl (Finset.sup_mono_fun fun h₁ _ =>
    Read.le_iff.mpr fun W x hx => ?_)
  have hy := ((Y h₁).sees_taps hx.assigns 0).mp hx
  simp only [sub_zero] at hy
  refine ((Y h₁).sees_flag hx.assigns _).mpr fun j i => ?_
  rw [flagWeight,h,mul_zero,add_zero]
  exact World.hasTapMod_pointwise_sum fun k _ => (hy j k).mul_left _

lemma trim (hT : T.Pure) (hs : S ⊆ S') (h : ∀ v, v ∉ S → (f v).w = 0) :
    Y.debt κ P T f S ≤ Y.debt κ P T f S' := by
  have hp : (T+Y.taps 0).Pure := by
    rw [Test.Pure,Test.all_add]
    exact ⟨hT,by simp [taps,Track.taps]⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg hs
  intro v _ hv
  exact mul_nonneg v.place.weight_pos.le
    (sub_nonneg.mpr ((Y.free hk P T (h v hv)).trans (P.dom v hk hp)))

end Family

end OrderTriple.Neutral
end

/-
SPDX-License-Identifier: Apache-2.0
Neutral substitution for any finite set covering the weighted flags, with exact discounts.
-/
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}
namespace Family
variable [Fintype H] [Fintype J] [Finite X] [Nonempty X] (Y : Family K A J rank)
  (hd : ∀ h, 0 ≤ d h) (hk : 0 < κ) (P : PriceSystem K) (T : Test K A)
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

variable [IsGalois ℚ K] {y : Fin 2 → K} {cover : Cover}
  {f : FinPlace K → Spectral.Flag} {w : FinPlace K → ℝ} {I : Sector}
open Mass
include hd

theorem law (lo : Jets.Lower K)
    (ht : ∀ h j, 0 ≤ (Y h).t j) (hT : T.Pure) (hI : ∀ h, (Y h).cut = .full I)
    {fee : ℝ} (hR : Energy.R cover ≤ L.R)
    (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0) (hy : Quadratic.Ready y)
    (h : ∀ v, 0 ≤ w v) (hw : w.HasFiniteSupport) (hb : Balanced cover f w)
    (hs : ∀ᶠ v in cofinite, Y.Fed T κ I L (y 1/y 0) U v)
    (hc : ∀ h σ, d h ≤ delta L (rank h) (U h σ))
    (hj : ∀ b : H → ℝ, ∀ hb : ∀ h, 0 ≤ b h, b ≤ d → Y.Joint hb hk P T fee)
    (S : Finset (FinPlace K)) (hS : ∀ v, v ∉ S → w v = 0) :
    Y.debt κ P T (Task.setWeights f w h) S ≤
      P.C.cost (T+Y.taps d)-P.C.cost (T+Y.taps 0)+fee := by
  obtain ⟨M,hf,hz,hsub,_⟩ := Task.uniform h₀ hi hy h hw hb hR S
  obtain ⟨δ,hδ,hδ'⟩ := step L rank U
  obtain ⟨B,hB⟩ := outer L U
  refine (Y.trim hk P T hT hsub (fun v hv => by simp [Task.setWeights,hS v hv])).trans ?_
  rw [← hf]
  apply Y.neutral hd hk P T lo ht hT hB hδ ((Energy.mass_pos cover).trans_le hR) _ hc hj
  rw [hz]
  exact Y.release hk T lo ht hI hδ hδ' hs B

end Family

end OrderTriple.Neutral
end
