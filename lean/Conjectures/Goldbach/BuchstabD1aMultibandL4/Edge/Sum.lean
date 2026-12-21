import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Tariff
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.ClosedRows

/- Seventeen half-open intervals in the new band. Each numerical cell
   uses the upper sieve rate at its right endpoint and the exact tariff
   for m = b + 0.0003. The displayed cell prices include strict slack. -/
noncomputable section
namespace L4Edge
open Filter

private def Local (C : ℕ → ℝ → ℝ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ {m a b : ℝ}, 1/3 < m → m ≤ 0.361 → 0.3328 ≤ a → a < b → b+0.0003 ≤ m →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      C N a b ≤ (1+extra m) * Real.log (b/a) * F (0.5709-b) + ε

private def Split (C : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ a b c : ℝ, a < b → b < c → C N a c = C N a b + C N b c

private def Priced (F : ℝ → ℝ) : Prop :=
  (∀ {x y : ℝ}, 0 < x → x ≤ y → Real.log (y/x) ≤ (y-x)*(x+y)/(2*x*y)) ∧
  ∀ {k : ℕ}, 0 < k → k ≤ 56000 →
    F (L2cNat.unit k) ≤ (L2cFast.fast k true:ℝ) / 100000000

private def Piece (C : ℕ → ℝ → ℝ → ℝ) (a b r : ℝ) : Prop :=
  a < b ∧ ∀ᶠ N : ℕ in atTop, Even N → C N a b ≤ r

variable {C : ℕ → ℝ → ℝ → ℝ} {F : ℝ → ℝ} {a b c m r s : ℝ}

private theorem glue (hs : Split C) (h₁ : Piece C a b r) (h₂ : Piece C b c s) :
    Piece C a c (r+s) := by
  refine ⟨h₁.1.trans h₂.1,?_⟩
  filter_upwards [eventually_ge_atTop 2,h₁.2,h₂.2] with N hn hl hr hev
  rw [hs N hn a b c h₁.1 h₂.1]
  exact add_le_add (hl hev) (hr hev)

private theorem price (h : Local C F) (hp : Priced F) (k n : ℕ)
    (hd : 1/3 < m ∧ m ≤ 0.361 ∧ 0.3328 ≤ a ∧ a < b ∧ b+0.0003 ≤ m)
    (hk : 0 < k ∧ k ≤ 56000 ∧ 0.5709-b = L2cNat.unit k)
    (ht : L2cFast.fast k true = n)
    (hv : 0 ≤ 1+extra m ∧
      (1+extra m)*((b-a)*(a+b)/(2*a*b))*((n:ℝ)/100000000) < r) :
    Piece C a b r := by
  obtain ⟨hl,hu,ha,hab,hb⟩ := hd
  have ha' : 0 < a := by linarith
  have hl' : 0 ≤ Real.log (b/a) := Real.log_nonneg ((le_div_iff₀ ha').mpr (by linarith))
  have hf : F (0.5709-b) ≤ (n:ℝ)/100000000 := by
    rw [hk.2.2,← ht]
    exact hp.2 hk.1 hk.2.1
  have h₀ : (1+extra m)*Real.log (b/a)*F (0.5709-b) < r := by
    refine lt_of_le_of_lt ?_ hv.2
    refine le_trans (mul_le_mul_of_nonneg_left hf (mul_nonneg hv.1 hl')) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hp.1 ha' hab.le) hv.1) (by positivity)
  refine ⟨hab,?_⟩
  filter_upwards [h hl hu ha hab hb _ (sub_pos.mpr h₀)] with N hn hev
  linarith only [hn hev]

set_option maxHeartbeats 20000000 in
private theorem summed (h : Local C F) (hs : Split C) (hp : Priced F) :
    ∀ᶠ N : ℕ in atTop, Even N → C N 0.3328 0.36 ≤ 1.561 := by
  have p0 : Piece C 0.3328 0.3344 0.084126 := by
    apply price (m:=0.33470) h hp 23650 1739554148
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p1 : Piece C 0.3344 0.336 0.084874 := by
    apply price (m:=0.33630) h hp 23490 1746261308
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p2 : Piece C 0.336 0.3376 0.085658 := by
    apply price (m:=0.33790) h hp 23330 1753291856
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p3 : Piece C 0.3376 0.3392 0.086479 := by
    apply price (m:=0.33950) h hp 23170 1760661994
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p4 : Piece C 0.3392 0.3408 0.087338 := by
    apply price (m:=0.34110) h hp 23010 1768388837
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p5 : Piece C 0.3408 0.3424 0.088239 := by
    apply price (m:=0.34270) h hp 22850 1776490468
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p6 : Piece C 0.3424 0.344 0.089183 := by
    apply price (m:=0.34430) h hp 22690 1784986008
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p7 : Piece C 0.344 0.3456 0.090172 := by
    apply price (m:=0.34590) h hp 22530 1793895681
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p8 : Piece C 0.3456 0.3472 0.091209 := by
    apply price (m:=0.34750) h hp 22370 1803240892
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p9 : Piece C 0.3472 0.3488 0.092295 := by
    apply price (m:=0.34910) h hp 22210 1813044308
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p10 : Piece C 0.3488 0.3504 0.093435 := by
    apply price (m:=0.35070) h hp 22050 1823329944
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p11 : Piece C 0.3504 0.352 0.094631 := by
    apply price (m:=0.35230) h hp 21890 1834123262
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p12 : Piece C 0.352 0.3536 0.095886 := by
    apply price (m:=0.35390) h hp 21730 1845451271
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p13 : Piece C 0.3536 0.3552 0.097203 := by
    apply price (m:=0.35550) h hp 21570 1857342643
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p14 : Piece C 0.3552 0.3568 0.098586 := by
    apply price (m:=0.35710) h hp 21410 1869827830
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p15 : Piece C 0.3568 0.3584 0.100039 := by
    apply price (m:=0.35870) h hp 21250 1882939203
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have p16 : Piece C 0.3584 0.36 0.101566 := by
    apply price (m:=0.36030) h hp 21090 1896711191
    · norm_num
    · norm_num [L2cNat.unit]
    · decide +kernel
    norm_num [extra,upperThird,pivot,floorExp,span,delta]
  have hall := (glue hs (glue hs (glue hs (glue hs (glue hs p0 p1) (glue hs p2 p3)) (glue hs (glue hs p4 p5) (glue hs p6 p7))) (glue hs (glue hs (glue hs p8 p9) (glue hs p10 p11)) (glue hs (glue hs p12 p13) (glue hs p14 p15)))) p16)
  filter_upwards [hall.2] with N hn hev
  exact (hn hev).trans (by norm_num)

end L4Edge
end

/- Adapted from BuchstabD1aMultibandL2c/Low/Logged, Goldbach-Proofs
   contributors, Apache-2.0. Additivity does not require the old upper cutoff. -/
noncomputable section
namespace L4Edge
open Finset Filter LC07 L2c07.Pack L2c07.Ordered
open scoped Classical

private theorem divide (N : ℕ) (hn : 2 ≤ N) (pre post : L2c07.Ordered.Box) (a b c : ℝ)
    (hab : a < b) (hbc : b < c) :
    count N (pre ++ [(a,c)] ++ post) =
      count N (pre ++ [(a,b)] ++ post) + count N (pre ++ [(b,c)] ++ post) := by
  simp only [count,avg,← add_div,← sum_add_distrib,← mul_add]
  refine congrArg (· / scale N) (sum_congr rfl fun p _ => ?_)
  obtain ⟨he,hd⟩ := section_split N (N-p) hn a b c hab hbc
  obtain ⟨ht,hdis⟩ := L2c07.tuples_split (pre.map (sectionAt N (N-p))) (post.map (sectionAt N (N-p))) _ _ hd
  simp only [T,List.map_append,List.map_cons,List.map_nil,he,ht,card_union_of_disjoint hdis,
    Nat.cast_add]

open L2cCurve WangSieve

private theorem actual_price : Priced (fun x => feeR x true) := by
  have e := L2cAlt.estimates_of_delay suzuki_delay amp_positive plus_low
  refine ⟨e.highLog,?_⟩
  intro k hk hu
  rw [L2cFast.fast_eq hk hu]
  exact e.hi hk hu

theorem whole_strong
    (h : ∀ {m a b : ℝ}, 1/3 < m → m ≤ 0.361 → 0.3328 ≤ a → a < b → b+0.0003 ≤ m →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
        L2c07.Ordered.count N [(a,b)] ≤
          (1+extra m) * Real.log (b/a) * L2cCurve.feeR (0.5709-b) true + ε) :
    ∀ᶠ N : ℕ in atTop, Even N → L2c07.Ordered.count N [(0.3328,0.36)] ≤ 1.561 :=
  summed (C:=fun N a b => L2c07.Ordered.count N [(a,b)])
    (F:=fun x => L2cCurve.feeR x true) h (fun N hn => divide N hn [] []) actual_price

theorem whole
    (h : ∀ {m a b : ℝ}, 1/3 < m → m ≤ 0.361 → 0.3328 ≤ a → a < b → b+0.0003 ≤ m →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
        L2c07.Ordered.count N [(a,b)] ≤
          (1+extra m) * Real.log (b/a) * L2cCurve.feeR (0.5709-b) true + ε) :
    ∀ᶠ N : ℕ in atTop, Even N → L2c07.Ordered.count N [(0.3328,0.36)] ≤ 1.57 := by
  filter_upwards [whole_strong h] with N hn hev
  exact (hn hev).trans (by norm_num)

end L4Edge
end
