import Conjectures.Goldbach.RoughRealPrimeExcessInVariableRowIntervals.Defs
import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Pnt

noncomputable section
open Finset Filter
open scoped Classical
namespace PEx

-- Use allezgavin's uniform prime count estimate.
private lemma count_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, 1 < u ∧ Lay.cnt u ≤ (1+ε)*u/Real.log u := by
  obtain ⟨C,hC,h⟩ := Lay.uniform_pi
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (max 4 ((max K 2 : ℕ):ℝ)),
    Real.tendsto_log_atTop.eventually_ge_atTop (4*C/ε)] with u hu hl
  have hu4 : 4 ≤ u := (le_max_left _ _).trans hu
  have hu1 : 1 < u := by linarith
  have hf : max K 2 ≤ ⌊u⌋₊ := Nat.le_floor ((le_max_right _ _).trans hu)
  have hf2 : 2 ≤ ⌊u⌋₊ := (le_max_right _ _).trans hf
  have hf' : (2:ℝ) ≤ (⌊u⌋₊:ℝ) := by exact_mod_cast hf2
  have hfloor := Nat.floor_le (show 0 ≤ u by linarith)
  have hs := Nat.lt_floor_add_one u
  have huSq : u ≤ (⌊u⌋₊:ℝ)^2 := by nlinarith
  have hp : 0 < Real.log u := Real.log_pos hu1
  have hfp : 0 < Real.log (⌊u⌋₊:ℝ) := Real.log_pos (by linarith)
  have hlog := Real.log_le_log (by linarith : 0 < u) huSq
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hlog' := Real.log_le_log (by linarith : 0 < (⌊u⌋₊:ℝ)) hfloor
  have hb := (hK _ ((le_max_left _ _).trans hf) hf2 u
    (by unfold Lay.L; linarith) (by linarith)).2 1 (by norm_num [Lay.I])
  simp only [one_mul, Lay.L] at hb
  have hh := (abs_le.mp hb).2
  have hden : Real.log u^2 / 4 ≤ Real.log (⌊u⌋₊:ℝ)^2 := by nlinarith
  have herr : C*u/Real.log (⌊u⌋₊:ℝ)^2 ≤ ε*u/Real.log u := by
    have hc : 4*C ≤ ε*Real.log u := by simpa [mul_comm] using (div_le_iff₀ he).mp hl
    calc
      _ ≤ C*u/(Real.log u^2/4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (4*C/Real.log u)* (u/Real.log u) := by ring
      _ ≤ ε*(u/Real.log u) := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).2 (by linarith)) (by positivity)
      _ = _ := by ring
  exact ⟨hu1, by linarith [show (1+ε)*u/Real.log u = u/Real.log u + ε*u/Real.log u by ring]⟩

private lemma card_le {s : Finset ℕ} {u : ℝ}
    (h : ∀ p ∈ s, p.Prime ∧ (p:ℝ) ≤ u) : (s.card:ℝ) ≤ Lay.cnt u := by
  unfold Lay.cnt
  exact_mod_cast card_le_card (show s ⊆ Nat.primesLE ⌊u⌋₊ from fun p hp => by
    rw [Nat.mem_primesLE]
    exact ⟨Nat.le_floor (h p hp).2, (h p hp).1⟩)

theorem prime {a ε : ℝ} (ha : 0 < a) (_ha' : a < 1/4) (he : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, 4 ≤ N → ∀ z : ℝ, (N:ℝ)^a ≤ z →
    (∀ d ∈ D N z, Real.log N*((Q N d).card:ℝ)/(N:ℝ) ≤
      (1+ε)/((d:ℝ)*(1-Real.log d/Real.log N))) ∧
    (∀ d ∈ D N z, Real.log N*((Q N d).card:ℝ)/(N:ℝ) ≤ ((1+ε)/a)*(1/(d:ℝ))) ∧
    ∀ X : ℝ, (N:ℝ)^a ≤ X → ∀ d : ℕ,
    (((Q N d).filter (fun q : ℕ => (q:ℝ) ≤ X)).card:ℝ) ≤ ((1+ε)/a)*X/Real.log N := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (count_bound he)
  have ht := ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop T
  filter_upwards [ht] with N hN h4 z hz
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn0 : (0:ℝ) < N := by linarith
  have hl := Real.log_pos hn
  have hlarge (u : ℝ) (hu : (N:ℝ)^a ≤ u) := hT u (hN.trans hu)
  have hlog (u : ℝ) (hu : (N:ℝ)^a ≤ u) : a*Real.log N ≤ Real.log u := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hn0 a) hu
    rwa [Real.log_rpow hn0] at hh
  have rows (d : ℕ) (hd : d ∈ D N z) :
      Real.log N*((Q N d).card:ℝ)/(N:ℝ) ≤ (1+ε)/((d:ℝ)*(1-Real.log d/Real.log N)) ∧
      Real.log N*((Q N d).card:ℝ)/(N:ℝ) ≤ ((1+ε)/a)*(1/(d:ℝ)) := by
    have hd' := mem_filter.mp hd
    have hd2 := (mem_Ico.mp hd'.1).1
    have hdN := (mem_Ico.mp hd'.1).2
    have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hdn : (d:ℝ) < N := by exact_mod_cast hdN
    have hden : 0 < 1-Real.log d/Real.log N := by
      have hh := Real.log_lt_log hd0 hdn
      exact sub_pos.mpr ((div_lt_iff₀ hl).2 (by simpa using hh))
    by_cases hq : (Q N d).Nonempty
    · obtain ⟨q,hq⟩ := hq
      have hq' := (mem_filter.mp hq).2
      have hm : d.minFac ∈ d.primeFactors :=
        (Nat.minFac_prime (by omega)).mem_primeFactors (Nat.minFac_dvd _) (by omega)
      have hqd : (d.minFac:ℝ) < q := by exact_mod_cast hq'.2.2 _ hm
      have hmul : (d:ℝ)*q < N := by exact_mod_cast hq'.2.1
      have hu : (N:ℝ)^a ≤ (N:ℝ)/d := hz.trans ((hd'.2.2 _ hm).trans (hqd.le.trans ((le_div_iff₀ hd0).2 (by nlinarith))))
      have hc : ((Q N d).card:ℝ) ≤ (1+ε)*((N:ℝ)/d)/Real.log ((N:ℝ)/d) := by
        apply (card_le (fun p hp => ?_)).trans (hlarge _ hu).2
        have hp' := (mem_filter.mp hp).2
        refine ⟨hp'.1, (le_div_iff₀ hd0).2 ?_⟩
        have hh : (d:ℝ)*p < N := by exact_mod_cast hp'.2.1
        linarith [mul_comm (d:ℝ) (p:ℝ)]
      have hre : Real.log ((N:ℝ)/d) = Real.log N - Real.log d := Real.log_div hn0.ne' hd0.ne'
      have hbase := mul_le_mul_of_nonneg_left hc hl.le
      have hbase' := div_le_div_of_nonneg_right hbase hn0.le
      have hfirst : Real.log N*((Q N d).card:ℝ)/(N:ℝ) ≤ (1+ε)/((d:ℝ)*(1-Real.log d/Real.log N)) := by
        refine hbase'.trans_eq ?_
        rw [hre]
        field_simp [hn0.ne', hd0.ne', hl.ne', hden.ne', show Real.log N - Real.log d ≠ 0 by linarith [Real.log_lt_log hd0 hdn]]
      refine ⟨hfirst,hfirst.trans ?_⟩
      have hratio : a ≤ 1-Real.log d/Real.log N := by
        have hh := hlog _ hu
        rw [hre] at hh
        have hh2 : a ≤ (Real.log N-Real.log d)/Real.log N := (le_div_iff₀ hl).2 hh
        convert hh2 using 1
        field_simp
      calc
        _ ≤ (1+ε)/((d:ℝ)*a) := div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)
        _ = _ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hq
      rw [hq, card_empty, Nat.cast_zero, mul_zero, zero_div]
      exact ⟨by positivity, by positivity⟩
  refine ⟨fun d hd => (rows d hd).1, fun d hd => (rows d hd).2, ?_⟩
  intro X hX d
  have hXX := hlarge X hX
  calc
    _ ≤ Lay.cnt X := card_le (fun p hp => ⟨(mem_filter.mp (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩)
    _ ≤ (1+ε)*X/Real.log X := hXX.2
    _ ≤ (1+ε)*X/(a*Real.log N) := div_le_div_of_nonneg_left (by positivity [hXX.1]) (by positivity) (hlog X hX)
    _ = _ := by ring
end PEx
