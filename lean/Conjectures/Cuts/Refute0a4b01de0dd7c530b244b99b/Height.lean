import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Columns
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Realize
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Ordinary
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.DyadicPayments
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Ternary

/-
SPDX-License-Identifier: Apache-2.0
The weighted product bound, in three ranges of height.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
Simultaneous comparison for the eight signed points, including the factor
three for the cubic map. Adapted from Oai14OrderTriple and FctBalanced.
-/
noncomputable section
namespace Neighbours
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open NumberField Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted Cyclic.Bridge
open scoped Classical BigOperators

def Credit (p : Nat.Primes) (w : PadicAlgCl p.val) (z : Index → PadicAlgCl p.val) (g : ℝ) :=
  ∃ d : Index → ℝ, (∀ i, Net (Bid p) w (z i) (d i)) ∧
    g ≤ 3*∑ i, d i ∧ (∀ i, 0 ≤ padVal (z i ^ 3))

lemma in_field {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {w : K} {z : Index → K} {D : ℝ} {g : Nat.Primes → ℝ}
    (h : MarkBoundPS .D K (-0.3028927 - Cover.feePN .D))
    (hw : Shape.hex.Root w) (h₂ : ∃ a : K, a^2 = 2)
    (hs : ∀ j, Separated w (mark w (z j))) (hne : ∀ j, z j ≠ 0) (hz : ∀ j, 1-z j ≠ 0)
    (hg : g.HasFiniteSupport)
    (ha : ∀ σ : K →+* ℂ, 3*∑ j, termInfinity (σ (z j)^3) 1 ≤ D)
    (hl : ∀ v : FinPlace K, Credit v.resPrime (v.embedding w)
      (fun j => v.embedding (z j)) (g v.resPrime)) :
    primeSum g ≤ D + 24*(log 3/4 - 0.3028927) := by
  have hn (j) : Shape.hex.row w (z j) 0 ≠ 0 ∧
      ∀ r : ℚ, Shape.hex.row w (z j) 1 ≠ r*Shape.hex.row w (z j) 0 := by
    refine ⟨hz j,fun r he => nonrational hw (hs j) r ?_⟩
    rw [mark_eq hw]
    exact (div_eq_iff (show Shape.hex.row w (z j) 0 ≠ 0 from hz j)).mpr he
  have hr (j) : ReadyPS (Shape.hex.row w (z j)) := by
    refine ⟨⟨w,hw⟩,h₂,?_⟩
    intro _
    rw [← mark_eq hw]
    exact splitting hw (hs j)
  choose C hC he using fun j =>
    Height.total_adj hw (one_ne_zero : (1:K) ≠ 0) (hne j) (mul_one _)
  have hp : Total (fun v : FinPlace K => g v.resPrime * lp v) (primeSum g) :=
    total_resPrime K (hg.mul_left (fun p => log p.val))
  have hb := h.sum hn hr ((hp.div 3).sub (Total.sum (s:=Finset.univ) fun j _ => hC j)) (by
    intro v
    obtain ⟨d,hd,hg',hi⟩ := hl v
    refine ⟨_,fun j => quote (w:=w) (u:=z j) (hd j) (hi j),?_⟩
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    exact sub_le_sub (by linarith only [mul_le_mul_of_nonneg_right hg' (lp_pos v).le]) le_rfl)
  have ha' := Finset.expect_le Finset.univ_nonempty (fun σ _ => ha σ)
  rw [← Finset.mul_expect,Finset.expect_sum_comm] at ha'
  have hs' := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => he i
  simp only [map_pow,map_one,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Index,Sheet,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at hs' hb
  linarith only [ha',hb,hs']

local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

theorem comparison {w : Qbar} {z : Index → Qbar} {D : ℝ} {g : Nat.Primes → ℝ}
    (hw : Shape.hex.Root w) (hs : ∀ j, Identifies w (mark w (z j)))
    (hne : ∀ j, z j ≠ 0) (hz : ∀ j, 1-z j ≠ 0) (hg : g.HasFiniteSupport)
    (ha : ∀ σ : Qbar →+* ℂ, 3*∑ j, termInfinity (σ (z j)^3) 1 ≤ D)
    (hl : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      Credit p (σ w) (fun j => σ (z j)) (g p)) :
    primeSum g ≤ D + 24*(log 3/4 - 0.3028927) := by
  obtain ⟨a,ha'⟩ := IsAlgClosed.exists_pow_nat_eq (2:Qbar) (show 0<2 by decide)
  obtain ⟨K,_,_,_,f,hf,hK⟩ := realizationPS
    (((Set.finite_range z).insert a).insert w)
    (Realization.suffices_boundPS .D) (sub_pos.mpr (fee_upperPN .D))
  obtain ⟨w',rfl⟩ := hf (Set.mem_insert _ _)
  obtain ⟨a',rfl⟩ := hf (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  choose u hu using fun j => hf (show z j ∈ _ from .inr (.inr ⟨j,rfl⟩))
  have hw' : Shape.hex.Root w' := f.injective (by simpa [Shape.Root] using hw)
  refine in_field (z:=u) (w:=w') (hK (totally_complex hw')) hw'
    ⟨a',f.injective (by rw [map_pow,map_ofNat,ha'])⟩ ?_ ?_ ?_ hg ?_ ?_
  · exact fun j => sep f (by rw [map_mark,hu]; exact hs j)
  · exact fun j => (map_ne_zero f).mp (by rw [hu]; exact hne j)
  · exact fun j => (map_ne_zero f).mp (by rw [map_sub,map_one,hu]; exact hz j)
  · intro σ
    obtain ⟨τ,rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply,hu] using ha τ
  intro v
  obtain ⟨τ,hτ⟩ := Emb.exists_comp_eq f v.embedding
  rw [← hτ]
  simpa only [RingHom.comp_apply,hu] using hl v.resPrime τ

end Neighbours
end

/-
The simultaneous height inequality for consecutive powerful integers.
-/
noncomputable section
namespace Neighbours
open OrderTriple NumberField Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped Classical BigOperators

local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

def Pays (n : ℕ) (g : Nat.Primes → ℝ) : Prop :=
  ∀ (p : Nat.Primes) (w y : PadicAlgCl p.val) (t u : Sheet → PadicAlgCl p.val),
    Shape.hex.Root w → Family y t u →
      Entry y (n.factorization p.val) ((n+1).factorization p.val) → Earn (Bid p) w u (g p)

theorem inequality {n : ℕ} {C : ℝ} {g : Nat.Primes → ℝ}
    (hn : 32 ≤ n+1) (hx : Full 2 n) (hy : Full 3 (n+1))
    (hc : 40 ≤ C) (hl : 2000*C^9 < 64*((n+1:ℕ):ℝ))
    (hg : g.HasFiniteSupport) (hp : Pays n g) :
    primeSum g ≤ log ((n+1:ℕ):ℝ) + 6*log 2 + 12.4/C + 24*(log 3/4 - 0.3028927) := by
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨t,u,f⟩ := family ((n+1:ℕ):Qbar)
  have hs : Safe ((n+1:ℕ):Qbar) := safe_big hn
  refine comparison (z:=signed u) hw (fun i => (f.signed i).identified hs hw)
    (fun i => (f.signed i).nonzero) (fun i => (f.signed i).denom hs.nz) hg ?_ ?_
  · intro σ
    have hf := f.map σ
    rw [map_natCast] at hf
    simp_rw [signed_map]
    simpa only [Complex.norm_natCast] using hf.arch hc (by simpa only [Complex.norm_natCast] using hl)
  intro p σ
  have hf := f.map σ
  rw [map_natCast] at hf
  have e := arithmetic (p:=p.val) (by omega) hx hy
  obtain ⟨d,hd,hd'⟩ := hp p _ _ _ _ (root_map σ hw) hf e
  simp_rw [signed_map]
  exact ⟨d,hd,hd',fun j => (hf.signed j).integral (p:=p) e⟩

end Neighbours
end

/-
Summing the three local estimates gives a bound on a weighted integer.
-/
noncomputable section
namespace Neighbours
open OrderTriple Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

def gross (n : ℕ) (p : Nat.Primes) : ℝ :=
  (n.factorization p.val:ℝ) +
    if p.val = 2 then dyBonus (n.factorization p.val) else
    if p.val = 3 then triBonus (n.factorization p.val) else
    margin*score (n.factorization p.val)

variable {n a b k i j : ℕ}

lemma Form3.gross_sum (f : Form3 n a b k i j) : HasPrimeSum (gross n)
    (log n + margin*log (load k i j) + dyBonus a*log 2 + triBonus b*log 3) := by
  refine ((((HasPrimeSum.factorization _).add ((HasPrimeSum.factorization _).const_mul _)).add
    (HasPrimeSum.two.const_mul _)).add (HasPrimeSum.three.const_mul _)).congr ?_
  intro p
  rw [f.load_val]
  rcases prime_cases p.val with hp|hp|hp
  · norm_num [gross,hp,f.va]
  · norm_num [gross,hp,f.vb]
  simp [gross,hp,show p.val ≠ 2 by omega,show p.val ≠ 3 by omega]

lemma gross_pays (hy : Full 3 (n+1)) : Pays n (gross (n+1)) := by
  intro p w y t u hw f e
  have h := ordersFull hy p.property
  unfold gross
  rcases prime_cases p.val with hp|hp|hp
  · rw [ite_eq_left hp]
    exact earn_two hp hw f h e
  · rw [ite_eq_right (by omega : p.val ≠ 2),ite_eq_left hp]
    exact earn_three hp hw f h e
  rw [ite_eq_right (by omega : p.val ≠ 2),ite_eq_right (by omega : p.val ≠ 3)]
  exact earn_standard hp hw f h e

theorem load_bound {C : ℝ} (hn : 32 ≤ n+1) (hx : Full 2 n) (hy : Full 3 (n+1))
    (f : Form3 (n+1) a b k i j) (hc : 40 ≤ C) (hl : 2000*C^9 < 64*((n+1:ℕ):ℝ)) :
    margin*log (load k i j) + dyBonus a*log 2 + triBonus b*log 3 ≤
      6*log 2+12.4/C+24*(log 3/4-0.3028927) := by
  have h := inequality hn hx hy hc hl f.gross_sum.fin (gross_pays hy)
  rw [f.gross_sum.eq] at h
  linarith only [h]

end Neighbours
end

/-
Rounding the two exceptional prices down to powers of two, allowing a
twentieth of a unit of slack at each of the two primes.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple

def tax2 (a : ℕ) :=
  if a = 0 then 0 else if a = 3 then 41 else if a = 4 then 102 else
  if a = 5 then 96 else if a = 6 then 136 else 128+9*(a-7)

def tax3 (b : ℕ) :=
  if b = 0 then 0 else if b = 3 then 23 else if b = 4 then 48 else 68+14*(b-5)

lemma tax_two (a : ℕ) (ha : a = 0 ∨ 3 ≤ a) :
    margin*((tax2 a:ℝ)-0.05)*log 2 - 0.07048*log 2 ≤ dyBonus a*log 2 := by
  rw [← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
  rcases show a=0 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7 ≤ a by omega with h|h|h|h|h|h
  all_goals try subst a; norm_num [margin,tax2,dyBonus]
  have hh : (7:ℝ) ≤ a := by exact_mod_cast h
  simp only [margin,tax2,dyBonus,ite_eq_right (by omega : a ≠ 0),
    ite_eq_right (by omega : a ≠ 3),ite_eq_right (by omega : a ≠ 4),
    ite_eq_right (by omega : a ≠ 5),ite_eq_right (by omega : a ≠ 6),
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h]
  linarith only [hh]

lemma tax_three (b : ℕ) (hb : b = 0 ∨ 3 ≤ b) :
    margin*((tax3 b:ℝ)-0.05)*log 2 - 6.1091*log 3 ≤ triBonus b*log 3 := by
  rcases show b=0 ∨ b=3 ∨ b=4 ∨ 5 ≤ b by omega with h|h|h|h
  · subst b
    norm_num [margin,tax3,triBonus]
    linarith only [log_two_gt_d9]
  · subst b
    norm_num [margin,tax3,triBonus]
    linarith only [log_two_lt_d9,log_three_gt_d9]
  · subst b
    norm_num [margin,tax3,triBonus]
    linarith only [log_two_lt_d9,log_three_gt_d9]
  simp only [margin,tax3,triBonus,ite_eq_right (by omega : b ≠ 0),
    ite_eq_right (by omega : b ≠ 3),ite_eq_right (by omega : b ≠ 4),
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h]
  have hh : (5:ℝ) ≤ b := by exact_mod_cast h
  have hv : 0.16925*3/13*14*log 2 ≤ 0.35546*log 3 := by
    linarith only [log_two_lt_d9,log_three_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hh),log_two_lt_d9,log_three_gt_d9]

end Neighbours
end

/-
Three elementary integer bounds, according to the size of the neighbour.
-/
noncomputable section
namespace Neighbours
open OrderTriple Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

def weight (a b k i j : ℕ) := 2^(tax2 a+tax3 b) * load k i j

variable {n a b k i j : ℕ}

lemma cap_of_price {C : ℝ} {d : ℕ} (hn : 32 ≤ n+1) (hx : Full 2 n) (hy : Full 3 (n+1))
    (f : Form3 (n+1) a b k i j) (hc : 40 ≤ C) (hl : 2000*C^9 < 64*((n+1:ℕ):ℝ))
    (ht : 6*log 2+12.4/C+24*(log 3/4-0.3028927)+0.07048*log 2+6.1091*log 3+
      margin*0.1*log 2 < margin*(d*log 2)) : weight a b k i j < 2^d := by
  have hp : 0 < (load k i j:ℝ) := by exact_mod_cast f.load_pos
  have hw : 0 < (2:ℝ)^(tax2 a+tax3 b)*(load k i j:ℝ) := by positivity
  have he := load_bound hn hx hy f hc hl
  have hv := tax_two a f.ca
  have hu := tax_three b f.cb
  unfold weight
  suffices (2:ℝ)^(tax2 a+tax3 b)*(load k i j:ℝ) < 2^d by exact_mod_cast this
  apply (log_lt_log_iff hw (by positivity)).mp
  rw [log_mul (by positivity) hp.ne',log_pow,log_pow,Nat.cast_add]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ margin by unfold margin; norm_num)
  unfold margin at *
  linarith only [he,hv,hu,ht]

def Limits (y a b k i j : ℕ) : Prop :=
  y < 2^53 ∨ y < 2^65 ∧ weight a b k i j < 2^390 ∨
  y < 2^73 ∧ weight a b k i j < 2^383 ∨ weight a b k i j < 2^381

theorem caps (hx : Full 2 n) (hy : Full 3 (n+1)) (f : Form3 (n+1) a b k i j) :
    Limits (n+1) a b k i j := by
  by_cases hs : n+1 < 2^53
  · exact .inl hs
  have hn : 32 ≤ n+1 := by omega
  right
  by_cases hm : n+1 < 2^65
  · left
    refine ⟨hm,cap_of_price (C:=40) hn hx hy f le_rfl ?_ ?_⟩
    · have hl : (2:ℝ)^53 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast le_of_not_gt hs
      linarith only [hl]
    rw [Nat.cast_ofNat,margin]
    linarith only [log_two_gt_d9,log_three_lt_d9]
  right
  by_cases hh : n+1 < 2^73
  · left
    refine ⟨hh,cap_of_price (C:=100) hn hx hy f (by norm_num) ?_ ?_⟩
    · have hl : (2:ℝ)^65 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast le_of_not_gt hm
      linarith only [hl]
    rw [Nat.cast_ofNat,margin]
    linarith only [log_two_gt_d9,log_three_lt_d9]
  right
  refine cap_of_price (C:=180) hn hx hy f (by norm_num) ?_ ?_
  · have hl : (2:ℝ)^73 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast le_of_not_gt hh
    linarith only [hl]
  rw [Nat.cast_ofNat,margin]
  linarith only [log_two_gt_d9,log_three_lt_d9]

end Neighbours
end
