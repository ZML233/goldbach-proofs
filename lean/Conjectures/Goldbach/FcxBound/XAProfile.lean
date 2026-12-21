import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.XAProfile.
-/

/-
SPDX-License-Identifier: Apache-2.0
Hexagonal comparison on [2,5) and [5,8). Exact masses and logarithmic contributions.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal.Weighted OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

inductive CoverXA
  | first
  deriving DecidableEq

namespace Energy

def LXA : Cell := ⟨1/8,1/5,1⟩
def HXA : Cell := ⟨1/5,1/2,2⟩
def RXA (_k : CoverXA) : ℝ := LXA.mass + HXA.mass

lemma R_valXA (k : CoverXA) : RXA k = 27/40 := by norm_num [RXA,Cell.mass,LXA,HXA]

lemma mass_posXA (k : CoverXA) : 0 < RXA k := by norm_num [R_valXA]

def archXA (_k : CoverXA) := same LXA + same HXA + cross LXA HXA + reflection LXA LXA +
    reflection LXA HXA + reflection HXA LXA + reflection HXA HXA


lemma arch_valXA (k : CoverXA) : archXA k = (-51/80)*Γ + (41/16)*log 2 + (-51/80)*log 3 + (3/8)*log 5 + (-7/10)*log 7 + (13/80)*log 13 := by
  norm_num [archXA,same,cross,reflection,LXA,HXA,F]
  have h10 : log 10 = log 2+log 5 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h20 : log 20 = log 2+log 10 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h40 : log 40 = log 2+log 20 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h4 : log 4 = log 2+log 2 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h8 : log 8 = log 2+log 4 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  simp (disch := norm_num) only [log_div,log_one,h4,h8,h10,h20,h40]
  ring

def overlapXA (_k : CoverXA) (q : ℝ) := intersection LXA LXA q + intersection HXA LXA q +
    intersection LXA HXA q + intersection HXA HXA q

lemma largeXA {q : ℝ} (k : CoverXA) (hq : 4 ≤ q) : overlapXA k q = 0 := by
  have hz (a b : Cell) (ha : a.hi ≤ 1/2) (hb : 1/8 ≤ b.lo) : intersection a b q = 0 := by
    have hh : a.hi/q ≤ 1/8 := by
      rw [div_le_iff₀ (by linarith : 0 < q)]; linarith
    rw [intersection,max_eq_left (sub_nonpos.mpr
      ((min_le_left ..).trans (hh.trans (hb.trans (le_max_right ..))))),mul_zero]
  rw [overlapXA,hz LXA LXA,hz HXA LXA,hz LXA HXA,hz HXA HXA] <;> norm_num [LXA,HXA]

def contactXA (k : CoverXA) (p : Nat.Primes) :=
  log p.val * (∑ᶠ i : ℕ, overlapXA k (p.val^(i+1) : ℕ))

lemma contact_eqXA (k : CoverXA) (p : Nat.Primes) :
    contactXA k p = log p.val * (overlapXA k p.val + overlapXA k (p.val^2 : ℕ)) := by
  have h : Function.support (fun i : ℕ => overlapXA k (p.val^(i+1) : ℕ)) ⊆
      (↑({0,1} : Finset ℕ) : Set ℕ) := by
    intro i hi
    by_contra hi'
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi'
    have hl : 5 ≤ p.val ^ (i+1) := calc
      5 ≤ (2:ℕ)^3 := by decide
      _ ≤ p.val ^ 3 := Nat.pow_le_pow_left p.prop.two_le _
      _ ≤ p.val ^ (i+1) := Nat.pow_le_pow_right p.prop.pos (by omega)
    have h : 4 ≤ p.val ^ (i+1) := by omega
    exact hi (largeXA k (by exact_mod_cast h))
  rw [contactXA,finsum_eq_sum_of_support_subset _ h]; simp


lemma supportXA (k : CoverXA) : Function.support (contactXA k) ⊆
    (↑({p₂,p₃} : Finset Nat.Primes) : Set Nat.Primes) := by
  intro p hp
  by_contra hn
  have hl : 5 ≤ p.val := by
    have hp₂ : p.val ≠ 2 := fun h => hn (by
      have : p = p₂ := Subtype.ext h
      simp [this])
    have hp₃ : p.val ≠ 3 := fun h => hn (by
      have : p = p₃ := Subtype.ext h
      simp [this])
    have hp₄ : p.val ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ p.prop)
    have := p.prop.two_le
    omega
  have hl' : 5 ≤ p.val^2 := hl.trans (Nat.le_self_pow (by decide) p.val)
  apply hp
  rw [contact_eqXA,largeXA k (by exact_mod_cast (show 4 ≤ p.val by omega)),largeXA k (by exact_mod_cast (show 4 ≤ p.val^2 by omega)),
    zero_add,mul_zero]

def CXA (k : CoverXA) := ∑ᶠ p, contactXA k p


lemma C_valXA (k : CoverXA) : CXA k = (7/20)*log 2 + (1/12)*log 3 := by
  rw [CXA,finsum_eq_sum_of_support_subset _ (supportXA k),Finset.sum_pair (by decide : p₂ ≠ p₃),
    contact_eqXA,contact_eqXA]
  norm_num [p₂,p₃,overlapXA,intersection,LXA,HXA]
  ring

lemma total_contactXA (K : Type) [Field K] [NumberField K] (k : CoverXA) :
    Total (fun v : FinPlace K => contactXA k v.resPrime) (CXA k) :=
  total_resPrime K (Finset.finite_toSet _ |>.subset (supportXA k))


end Energy
open Energy

def CoverXA.fee (k : CoverXA) := (archXA k + CXA k)/(2*RXA k)

lemma fee_eqXA (k : CoverXA) : (archXA k + CXA k)/(2*RXA k) = k.fee := rfl

lemma lx7 : 1945910148/1000000000 ≤ log 7 ∧ log 7 ≤ 1945910151/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 7 1 1945910148 1945910151 (by decide) (by decide +kernel)

lemma lx13 : 2564949356/1000000000 ≤ log 13 ∧ log 13 ≤ 2564949359/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 13 1 2564949356 2564949359 (by decide) (by decide +kernel)

lemma feeXA_lt (k : CoverXA) : k.fee < -0.3491 := by
  rw [CoverXA.fee,arch_valXA,C_valXA,R_valXA]
  norm_num
  linarith only [gamma_lower,log_two_lt_d9,log_three_gt_d9,log_five_lt_d9,lx7.1,lx13.2]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Reciprocal intervals of frequencies up to 32.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open Finset Real Filter Carry Kummer Energy Atlas
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
lemma slice_scoreWide (hc : 0 < c) (h₁ : c ≤ 1) (hd : 32 ≤ d) (hx : 1/32 ≤ x) (hy : y ≤ 1) :
    Scored c d (slice x y) (max 0 (y-x)) := by
  have hcd : c ≤ d := by linarith
  by_cases he : x < y
  · have hxp : 0 < x := by linarith
    have hyp := hxp.trans he
    have hle : y⁻¹ ≤ x⁻¹ := (inv_lt_inv₀ hyp hxp).mpr he |>.le
    have hs : Set.Ico y⁻¹ x⁻¹ ⊆ Set.Ico c d := by
      intro t ht
      exact ⟨le_trans (le_trans h₁ (one_le_inv₀ hyp |>.mpr hy)) ht.1,
        ht.2.trans_le (le_trans ((inv_le_comm₀ hxp (by norm_num : (0:ℝ)<32)).mpr
          (by rwa [← one_div])) hd)⟩
    rw [max_eq_right (sub_nonneg.mpr he.le)]
    have h := (Scored.whole (inv_pos.mpr hyp) hle).cut hle hcd hs
    rw [inv_inv,inv_inv] at h
    refine h.congr hcd ?_
    intro t ht
    have hp := hc.trans_le ht.1
    simp only [slice,Set.mem_Ico,inv_le_comm₀ hyp hp,lt_inv_comm₀ hxp hp,and_comm]
  rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt he))]
  have h := (Scored.whole hc hcd).scale 0
  simp only [zero_mul] at h
  exact h.congr hcd fun _ _ => (ite_eq_right fun h => he (h.1.trans_le h.2)).symm

def inCoreWide (A : Cell) := 1/32 ≤ A.lo ∧ A.hi ≤ 1

lemma score_downWide (hc : 0 < c) (h₁ : c ≤ 1) (hd : 32 ≤ d) (h : inCoreWide A) (B : Cell)
    (hr : 0 < r) :
    Scored c d (fun t => cell A t * cell B (t/r)) (intersection B A r) := by
  refine ((slice_scoreWide hc h₁ hd (h.1.trans (le_max_right (B.lo/r) _))
    ((min_le_right (B.hi/r) _).trans h.2)).scale (B.order*A.order)).congr (by linarith) ?_
  exact fun t _ => (cell_down A B t hr).symm

lemma score_upWide (hc : 0 < c) (h₁ : c ≤ 1) (hd : 32 ≤ d) (h : inCoreWide A) (B : Cell)
    (hr : 0 < r) :
    Scored c d (fun t => cell A t * cell B (r*t) /r) (intersection A B r) := by
  have hs := ((slice_scoreWide hc h₁ hd (h.1.trans (le_max_left _ (B.lo*r)))
    ((min_le_left _ (B.hi*r)).trans h.2)).scale (A.order*B.order)).scale r⁻¹
  refine (hs.val ?_).congr (by linarith) ?_
  · rw [inv_mul_eq_div,mul_div_assoc,← max_div_div_right hr.le,zero_div,sub_div,
      ← min_div_div_right hr.le,← max_div_div_right hr.le,mul_div_cancel_right₀ _ hr.ne',
      mul_div_cancel_right₀ _ hr.ne']
    rfl
  exact fun t _ => by rw [cell_up A B t hr,inv_mul_eq_div]

lemma paired_cellWide (hc : 0 < c) (h₁ : c ≤ 1) (hd : 32 ≤ d) (h : inCoreWide A) (B : Cell)
    (hr : 0 < r) :
    Scored c d (fun t => cell A t * (cell B (t/r) + cell B (r*t) / r))
      (intersection B A r + intersection A B r) := by
  exact ((score_downWide hc h₁ hd h B hr).add (score_upWide hc h₁ hd h B hr)).congr
    (by linarith) fun _ _ => by ring

lemma cell_measureWide {I : Cell} (hc : 0 < c) (h₁ : c ≤ 1) (hd : 32 ≤ d)
    (hh : inCoreWide I) (hI : I.lo ≤ I.hi) :
    Scored c d (cell I) I.mass := by
  have he := (slice_scoreWide hc h₁ hd hh.1 hh.2).scale I.order
  rw [max_eq_right (sub_nonneg.mpr hI)] at he
  exact he


variable {α : Type} [Fintype α]
lemma any_spanWide (f : α → Band) : ∃ c d, Inside f c d ∧ c ≤ 1 ∧ 32 ≤ d := by
  let S := insert 1 (univ.image fun i => (f i).lo)
  let U := insert 32 (univ.image fun i => (f i).hi)
  have hs : S.Nonempty := insert_nonempty _ _
  have hu : U.Nonempty := insert_nonempty _ _
  have hc : S.min' hs ≤ 1 := min'_le _ _ (mem_insert_self ..)
  have hd : 32 ≤ U.max' hu := le_max' _ _ (mem_insert_self ..)
  refine ⟨_,_,⟨?_,by linarith,?_⟩,hc,hd⟩
  · have hh : ∀ x ∈ S, 0 < x := by
      intro x hx
      rcases mem_insert.mp hx with rfl|h
      · norm_num
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (f i).pos
    exact hh _ (min'_mem _ _)
  intro i t ht
  exact ⟨le_trans (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))) ht.1,
    ht.2.trans_le (le_max' U (f i).hi (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))⟩


end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
A rational function of the hexagonal direction recovers a quadratic irrational.
Its square is the signed ratio of the square term to the high power, divided by minus three.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {t : K}

def ratioXA (s : K) := (3*s*(1+s))/(2+3*s-3*s^2-2*s^3)

def codeXA (s : K) :=
  let r := ratioXA s
  (243*r^4+54*r^2-1)/(8*r)

omit [CharZero K] [CharZero L] in
lemma codeXA_map (σ : K →+* L) (s : K) :
    σ (codeXA s) = codeXA (σ s) := by
  simp [codeXA,ratioXA,map_ofNat]

def FoundXA (s : K) : Prop :=
  ∃ d : ℚ, ¬ IsSquare d ∧ codeXA s ^ 2 = d

omit [CharZero K] [CharZero L] in
lemma FoundXA.of_map (σ : K →+* L) (h : FoundXA (σ t)) : FoundXA t := by
  obtain ⟨d,hd,he⟩ := h
  exact ⟨d,hd,σ.injective (by rw [map_pow,codeXA_map,map_ratCast,he])⟩

open NumberField
variable {E : Type} [Field E] [CharZero E] {m : ℕ} {s ζ : E} {d : ℚ}

def GuidedXA (s : E) (ζ : E) :=
  ∃ (d : ℚ) (m : ℕ), ¬ IsSquare d ∧ codeXA s ^ 2 = d ∧
    0 < m ∧ IsPrimitiveRoot ζ m ∧ Adequate m d

lemma guideXA [IsAlgClosed E] (hs : FoundXA s) : ∃ ζ, GuidedXA s ζ := by
  obtain ⟨d,hd,he⟩ := hs
  obtain ⟨m,hm,ha⟩ := rational d
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E m
  exact ⟨ζ,d,m,hd,he,hm,hζ,ha⟩

omit [CharZero E] in
lemma GuidedXA.of_map {L : Type} [Field L] [CharZero L]
    (σ : E →+* L) (h : GuidedXA (σ s) (σ ζ)) : GuidedXA s ζ := by
  obtain ⟨d,m,hd,he,hm,hζ,ha⟩ := h
  exact ⟨d,m,hd,σ.injective (by rw [map_pow,codeXA_map,map_ratCast,he]),hm,
    hζ.of_map_of_injective σ.injective,ha⟩

structure ReadyXA (y : Fin 2 → E) : Prop where
  cube : ∃ w : E, Shape.hex.Root w
  two : ∃ a : E, a^2 = 2
  guide : ∃ ζ, GuidedXA (y 1/y 0) ζ

omit [CharZero E] in
lemma readyXA {u w : E} (hw : Shape.hex.Root w) (ht : ∃ a : E, a^2 = 2)
    (_hh : FoundXA (slope w u)) (hc : ∃ ζ, GuidedXA (slope w u) ζ) :
    ReadyXA (Shape.hex.row w u) := by
  have he : -w - Shape.hex.e = w^2 := by
    rw [Shape.Root] at hw
    simp [Shape.e] at *
    linear_combination -hw
  refine ⟨⟨w,hw⟩,ht,?_⟩
  change ∃ ζ, GuidedXA ((w-(-w-Shape.hex.e)*u)/(1-u)) ζ
  rw [he]; exact hc
end OrderTriple.Quadratic
end
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Finset Filter Real
open scoped Classical Topology
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {m : ℕ} {s ζ : E} {d : ℚ}

lemma splitXA (h : GuidedXA s ζ) : Nonempty (Split s) := by
  obtain ⟨d,m,hd,he,hm,hζ,ha⟩ := h
  have h₀ : NeZero m := ⟨hm.ne'⟩
  refine ⟨m,h₀,fun t => choices hζ (codeXA s) (codeXA t),
    fun t => half hζ ha hd he _,?_⟩
  filter_upwards [frob_residues hζ] with v hv
  refine ⟨_,?_,hv⟩
  rw [← show frob v (codeXA s) = codeXA (frob v s) from
    codeXA_map (frob v).toRingEquiv.toRingHom s]
  exact choice_mem hζ _ _


end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
Two readings at low frequencies and one at high frequencies.
The zero-weight tests use both frequencies in each orbit at 2 and 3.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple
open Real MeasureTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Energy Column
open scoped OAI.NumberTheory.Beal.Cyclic

def gainXA (s w c d : ℝ) :=
  amount 2 5 (two w c d) + amount 5 8 (one w c) - s*w

inductive OfferXA (S c d : ℝ) (k : CoverXA) : ℕ → ℝ → Prop
  | iso {p : ℕ} {w g : ℝ} (hw : 0 ≤ w) (hg : g*RXA k ≤ gainXA S w c d) : OfferXA S c d k p g
  | dyad {g : ℝ} (hd : d ≤ 0) (hg : g*RXA k ≤ pairX 2 (-d)/10 + 3/20*joint (1/2) 0 0 d) :
      OfferXA S c d k 2 g
  | triad {g : ℝ} (hd : d ≤ 0) (hg : g*RXA k ≤ joint (1/3) 0 0 d/8 + 7/40*d) :
      OfferXA S c d k 3 g

namespace OfferXA
variable {s c d g g' : ℝ} {p : ℕ} {i : CoverXA}

lemma mono (h : OfferXA s c d i p g) (hg : g' ≤ g) : OfferXA s c d i p g' := by
  have he := mul_le_mul_of_nonneg_right hg (mass_posXA i).le
  cases h with
  | iso hw h => exact .iso hw (he.trans h)
  | dyad hd h => exact .dyad hd (he.trans h)
  | triad hd h => exact .triad hd (he.trans h)

lemma trivial (i : CoverXA) (s : ℝ) (p : ℕ) : OfferXA s 0 0 i p 0 :=
  .iso (w:=0) le_rfl (by simp [gainXA,amount,two,one])

end OfferXA

section
variable {p : ℕ} [Fact p.Prime]

def NetXA (k : CoverXA) (w u : PadicAlgCl p) (g : ℝ) : Prop :=
  ∃ (F : Spectral.Flag) (c d r : ℝ),
    0 ≤ c ∧ d ≤ c ∧ F.pivot (Shape.hex.row w u) ≠ 0 ∧
    JBound (F.slope (Shape.hex.row w u)) c d ∧
    OfferXA (Shape.hex.penalty F) c d k p r ∧
    g ≤ r + Shape.hex.corr w u / log p

lemma NetXA.mono {k : CoverXA} {w u : PadicAlgCl p} {g g' : ℝ}
    (h : NetXA k w u g) (hle : g' ≤ g) : NetXA k w u g' := by
  obtain ⟨F,c,d,r,hc,hd,hp,hj,ho,hr⟩ := h
  exact ⟨F,c,d,r,hc,hd,hp,hj,ho,hle.trans hr⟩

def LocalXA (k : CoverXA) (w a b : PadicAlgCl p) (g : ℝ) : Prop :=
  ∀ u : PadicAlgCl p, u^3 = a/b →
    NetXA k w u (g - min (padVal a) (padVal b) / 3)

lemma LocalXA.mono {k : CoverXA} {w a b : PadicAlgCl p} {g g' : ℝ}
    (h : LocalXA k w a b g) (hle : g' ≤ g) : LocalXA k w a b g' :=
  fun u hu => (h u hu).mono (sub_le_sub hle le_rfl)

def ComparisonXA (k : CoverXA) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (w : Qbar) (a b : ι → Qbar) (H : ℝ) (g : Nat.Primes → ℝ),
    Shape.hex.Root w →
    (∀ j, a j ≠ 0 ∧ b j ≠ 0) →
    (∀ j u, u^3 = a j/b j → Nonrational w u ∧ Quadratic.FoundXA (Quadratic.slope w u)) →
    g.HasFiniteSupport →
    (∀ σ : Qbar →+* ℂ, ∑ j, termInfinity (σ (a j)) (σ (b j)) ≤ Fintype.card ι * H) →
    (∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ, (∀ j, LocalXA k (σ w) (σ (a j)) (σ (b j)) (d j)) ∧
        Fintype.card ι * g p ≤ ∑ j, d j) →
    primeSum g ≤ H + log 3/4 + k.fee
end


end OrderTriple
end

noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Real Energy
variable {p : Nat.Primes} {s : ℂ_[p]} {c d w S g : ℝ} {k : CoverXA}

inductive PayXA (F : Fontaine p) (s : ℂ_[p]) (k : CoverXA) : ℝ → ℝ → Prop
  | iso {w g : ℝ} {f h : ℝ → ℝ}
      (hf : Segment (Two F s) w 2 5 f) (hh : Segment (One F s) w 5 8 h)
      (hg : g ≤ amount 2 5 f + amount 5 8 h) : PayXA F s k w g
  | dyad {u v g : ℝ} (hp : p.val = 2) (hu : Four F s u) (hv : Three F s 0 v)
      (hn : g ≤ 0) (hg : g ≤ u/10 + 3/20*v) : PayXA F s k 0 g
  | triad {u v g : ℝ} (hp : p.val = 3) (hu : Three F s 0 u) (hv : Two F s 0 v)
      (hr : One F s 0 0)
      (hn : g ≤ 0) (hg : g ≤ u/8 + 7/40*v) : PayXA F s k 0 g

lemma silentThreeXA (F : Fontaine p) (hs : VBound p s 0) (hd : VBound p (F.D s) d) :
    Three F s 0 (joint (1/p.val) 0 0 d) := by
  obtain ⟨δ,hδ,he⟩ := choose_deriv F hd 0
  have ht := (joint_seg F hs he hδ (le_refl 0) (by norm_num) zero_lt_one zero_lt_one
    (by norm_num)).2 0 (by simp)
  simpa [jointF_eq] using ht

lemma silentOneXA (F : Fontaine p) (hs : VBound p s 0) : One F s 0 0 := by
  have ht := (one_seg F hs 1 1 0).2 0 (by simp)
  simpa [one] using ht

lemma silentTwoXA (F : Fontaine p) (hs : VBound p s 0) (hd : VBound p (F.D s) d)
    (hl : d ≤ 0) : Two F s 0 d := by
  intro R hT hR
  refine ⟨_,_,iso_low F hs le_rfl hd hR hT,?_⟩
  rw [min_eq_right hl,zero_add,sub_zero]

lemma one_chargeXA (hs : VBound p s c) (hc : 0 ≤ c)
    (hd : ∀ F : Fontaine p, VBound p (F.D s) d)
    (h : OfferXA S c d k p.val g) :
    ∃ w ≥ 0, ∀ F : Fontaine p, PayXA F s k w (g*RXA k+S*w) := by
  obtain ⟨p,hp⟩ := p
  change OfferXA S c d k p g at h
  cases h with
  | iso hw hg =>
    exact ⟨_,hw,fun F => .iso (two_seg F hs (hd F) hc hw _ _) (one_seg F hs _ _ _)
      (le_sub_iff_add_le.mp hg)⟩
  | dyad hl hg =>
    refine ⟨0,le_rfl,fun F => .dyad rfl (four F (ℓ:=-d) (hs.mono hc) (by simpa using hd F))
      (silentThreeXA F (hs.mono hc) (hd F)) ?_ ?_⟩
    · have hx : pairX 2 (-d) ≤ 0 := min_le_left .. 
      have hj : joint (1/2) 0 0 d ≤ 0 := (min_le_left ..).trans (by norm_num)
      linarith
    · simpa using hg
  | triad hl hg =>
    refine ⟨0,le_rfl,fun F => .triad rfl (silentThreeXA F (hs.mono hc) (hd F))
      (silentTwoXA F (hs.mono hc) (hd F) hl) (silentOneXA F (hs.mono hc)) ?_ ?_⟩
    · have hj : joint (1/3) 0 0 d ≤ 0 := (min_le_left ..).trans (by norm_num)
      linarith
    · simpa using hg

def BXA (_k : CoverXA) := log 2 + log 5

def scalarXA (k : CoverXA) (p : Nat.Primes) := overlapXA k p.val + overlapXA k (p.val^2 : ℕ)

lemma scalar_nonnegXA (k : CoverXA) (p : Nat.Primes) : 0 ≤ scalarXA k p := by
  have h (a b : Cell) (q : ℝ) (ha : 0 ≤ a.order) (hb : 0 ≤ b.order) :
      0 ≤ intersection a b q :=
    mul_nonneg (mul_nonneg ha hb) (le_max_left ..)
  unfold scalarXA overlapXA; repeat' first | apply add_nonneg | apply h
  all_goals norm_num [LXA,HXA]

lemma envelopeXA {F : Fontaine p} (hs : VExact p s c) (hc : 0 ≤ c)
    (hw : 0 ≤ w) (h : PayXA F s k w g) :
    g ≤ scalarXA k p+BXA k/2*w ∧ g ≤ scalarXA k p+RXA k*c-BXA k/2*w := by
  have hh := scalar_nonnegXA k p
  have hn := mul_nonneg (mass_posXA k).le hc
  cases h with
  | iso hf hh' hg =>
    obtain ⟨h₁,h₂⟩ := caps_two hs (by norm_num) (by norm_num) hw hf
    obtain ⟨h₃,h₄⟩ := caps_one hs (by norm_num) (by norm_num) hw hh'
    have h8 : log 8 = 3*log 2 := by
      rw [show (8:ℝ) = 2^3 by norm_num,log_pow,Nat.cast_ofNat]
    rw [BXA,R_valXA]
    norm_num [h8] at h₁ h₂ h₃ h₄
    constructor <;> linarith
  | dyad _ _ _ hn' _ | triad _ _ _ _ hn' _ => constructor <;> linarith

end OrderTriple.Column
end
