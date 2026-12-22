import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A031Affine
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A070Divisors

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- AffineElliott.DivisorBudget
/-! # Finite budgets for sampling from a concentrated divisor family -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla.Law

/-- Reciprocal mass of the dilations. -/
def divMass (A : Finset ℕ) := ArrayChowla.Divisors.mass A

/-- The number of allowed divisors of v. -/
def multiplicityAt (A : Finset ℕ) (v : ℕ) := ArrayChowla.Divisors.w A v

/-- Contribution from an integer with atypical divisor multiplicity. -/
def atypical (A : Finset ℕ) (U V : ℝ) (v : ℕ) :=
  if U ≤ multiplicityAt A v ∧ multiplicityAt A v ≤ V then 0 else multiplicityAt A v

theorem multiplicity_nonneg (A : Finset ℕ) (v : ℕ) : 0 ≤ multiplicityAt A v :=
  ArrayChowla.Divisors.w_nonneg _ _

theorem atypical_nonneg (A : Finset ℕ) (U V : ℝ) (v : ℕ) : 0 ≤ atypical A U V v := by
  unfold atypical
  split
  · exact le_rfl
  · exact multiplicity_nonneg _ _

theorem multiplicity_sum (A : Finset ℕ) (v : ℕ) :
    multiplicityAt A v = ∑ d ∈ A, if d ∣ v then (1:ℝ) else 0 :=
  ArrayChowla.Divisors.w_nat _ _

theorem multiplicity_card (A : Finset ℕ) (v : ℕ) :
    multiplicityAt A v = (#(A.filter (fun d => d ∣ v)):ℝ) := by
  rw [multiplicity_sum,← sum_filter]
  simp

theorem raw_to_budget {b : ℕ} {f : ℕ → ℝ} {L : ℝ}
    (hf : Bdd (fun _ n => f n)) (hL : 0 < L)
    (h : ∀ u : Cut, I u b (fun _ n => f n) ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∑ n ∈ Ioc 0 (b*N), f n ≤ 2 * L * N := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro U hU
  let u : Cut := ⟨U,hU,fun _ _ => 0,by simp,by simp⟩
  have hh := (tendsto_I u b hf).eventually (gt_mem_nhds (show I u b (fun _ n => f n) < 2*L by
    linarith [h u]))
  change ∀ᶠ N in (u.U:Filter ℕ), ∑ n ∈ Ioc 0 (b*N), f n ≤ 2 * L * N
  filter_upwards [hh,(eventually_gt_atTop 0).filter_mono u.large] with N he hN
  have he' : (∑ i ∈ range (b*N), f (i+1)) / (N:ℝ) < 2*L := he
  have hs : (∑ i ∈ range (b*N), f (i+1)) = ∑ n ∈ Ioc 0 (b*N), f n := by
    apply sum_bij' (fun i _ => i+1) (fun n _ => n-1)
    all_goals intros; simp_all only [mem_range,mem_Ioc]
    all_goals omega
  rw [← hs]
  exact ((div_lt_iff₀ (by positivity : (0:ℝ)<N)).mp he').le

/-- The upstream divisor lemma in ordinary finite sums. -/
def DivisorSupply (A : Finset ℕ) (Q : ℕ) (U V η : ℝ) :=
  (∀ d ∈ A, Q ≤ d ∧ d < 2*Q) ∧ 0 < divMass A ∧
    ∀ b : ℕ, 0 < b → ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ioc 0 (b*N), multiplicityAt A n) ≤ 2 * (b * divMass A) * N ∧
      (∑ n ∈ Ioc 0 (b*N), atypical A U V n) ≤ 2 * (η * b * divMass A) * N

theorem divMass_count {A : Finset ℕ} {Q : ℕ} (hq : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) : Q * divMass A ≤ (#A:ℝ) := by
  unfold divMass ArrayChowla.Divisors.mass
  rw [mul_sum]
  have he : ∀ d ∈ A, Q * (d:ℝ)⁻¹ ≤ (1:ℝ) := by
    intro d hd
    have h := (ha d hd).1
    rw [← div_eq_mul_inv,div_le_one (by exact_mod_cast hq.trans_le h)]
    exact_mod_cast h
  simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ he

theorem divisor_supply :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ < c → ∀ η : ℝ, 0 < η →
      ∀ᶠ Q : ℕ in atTop, ∃ A : Finset ℕ,
        DivisorSupply A Q (exp ((c-γ)*log (log Q)^2)) (exp ((c+γ)*log (log Q)^2)) η := by
  obtain ⟨c,hc,h⟩ := ArrayChowla.Divisors.families ∅ 1 (by simp) one_pos
  refine ⟨c,hc,fun γ hγ hc' η hη => ?_⟩
  filter_upwards [h γ hγ hc' η hη,eventually_gt_atTop 0] with Q hQ hq
  obtain ⟨A,hA,_,hμ,_,_,hW⟩ := hQ
  have hμ' : 0 < divMass A := hμ
  refine ⟨A,hA,hμ',?_⟩
  intro b hb
  let U := exp ((c-γ)*log (log Q)^2)
  let V := exp ((c+γ)*log (log Q)^2)
  have he (n : ℕ) : atypical A U V n =
      (ArrayChowla.Divisors.w A n / divMass A - ArrayChowla.Divisors.W A U V n) * divMass A := by
    unfold atypical multiplicityAt divMass ArrayChowla.Divisors.W
    split <;> simp [hμ.ne']
  have hw : Bdd (fun _ n => multiplicityAt A n) := ArrayChowla.Divisors.bdd_w A Nat.cast
  have ht : Bdd (fun _ n => atypical A U V n) := by
    refine ⟨A.card,fun _ n => ?_⟩
    rw [abs_of_nonneg (atypical_nonneg _ _ _ _)]
    unfold atypical
    split
    · positivity
    · exact ArrayChowla.Divisors.w_le_card _ _
  have h₁ := raw_to_budget (b:=b) hw (show 0 < (b:ℝ) * divMass A by positivity)
    (fun u => (ArrayChowla.Divisors.I_w u b A (fun d hd => hq.trans_le (hA d hd).1)).le)
  have h₂ := raw_to_budget (b:=b) ht (show 0 < η*b*divMass A by positivity) (fun u => by
    let f := fun n : ℕ => ArrayChowla.Divisors.w A n / divMass A - ArrayChowla.Divisors.W A U V n
    have hf : Bdd (fun _ n => f n) := by
      have ht' := ht.mul (bdd_const (divMass A)⁻¹)
      have hx : ∀ n, atypical A U V n * (divMass A)⁻¹ = f n :=
        fun n => by rw [he,mul_inv_cancel_right₀ hμ'.ne']
      simpa only [hx] using ht'
    have h₃ := mul_le_mul_of_nonneg_right (hW u b) hμ'.le
    simp_rw [he]
    rw [I_mul_const u b hf]
    exact h₃)
  exact h₁.and h₂

end
end ShiftAffine
end

-- AffineElliott.Sites
/-! # Geometry of the sampling positions for nonzero integral shifts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- Translation of a positive integer by a possibly negative shift. -/
def translateN (h : ℤ) (n : ℕ) := ((n:ℤ)+h).toNat

/-- Half-width of the list of possible offsets. -/
def radius (C Q : ℕ) := (2*C+1)*Q

/-- A position includes the side index. Two equal shifts at different
side indices still give separate letters. -/
abbrev Letter (s C Q : ℕ) :=
  Fin s × ↥(Icc (-(radius C Q:ℤ)) (radius C Q:ℤ))

variable {s C Q i d e : ℕ} {h : Fin s → ℤ}

theorem letter_count (s C : ℕ) (hQ : 0 < Q) :
    Fintype.card (Letter s C Q) ≤ s * (4*C+3) * Q := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Int.card_Icc,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have he : (4*C+3)*Q = 2*radius C Q + Q := by unfold radius; ring
  omega

/-- The same letter is used each time a position recurs. Outside the
encountered range the offset defaults to zero. -/
def site (h : Fin s → ℤ) (C Q i d : ℕ) (j : Fin s) : Letter s C Q :=
  let e : ℤ := i + h j * d
  (j, if he : e ∈ Icc (-(radius C Q:ℤ)) (radius C Q:ℤ) then ⟨e,he⟩
      else ⟨0,mem_Icc.mpr (by omega)⟩)

theorem site_inj (h : Fin s → ℤ) (C Q i d : ℕ) : Function.Injective (site h C Q i d) :=
  fun _ _ he => congrArg Prod.fst he

theorem site_offset (hh : ∀ j, (h j).natAbs ≤ C) (hi : i < Q) (hd : d < 2*Q)
    (j : Fin s) : (site h C Q i d j).2.val = (i:ℤ) + h j * d := by
  have h₀ := hh j
  have h₁ : -(C:ℤ) ≤ h j := by omega
  have h₂ : h j ≤ (C:ℤ) := by omega
  have h₃ : (d:ℤ) < 2*Q := by exact_mod_cast hd
  have h₄ : (i:ℤ) < Q := by exact_mod_cast hi
  have he : (i:ℤ) + h j * d ∈ Icc (-(radius C Q:ℤ)) (radius C Q:ℤ) := by
    rw [mem_Icc]
    unfold radius
    push_cast
    constructor <;> nlinarith [Int.natCast_nonneg C,Int.natCast_nonneg d,Int.natCast_nonneg i]
  simp [site,he]

/-- One query reads all the positions arising from the same d. -/
def sites (h : Fin s → ℤ) (C Q i d : ℕ) : Finset (Letter s C Q) :=
  univ.image (site h C Q i d)

theorem sites_card (h : Fin s → ℤ) (C Q i d : ℕ) : #(sites h C Q i d) = s := by
  rw [sites,card_image_of_injective _ (site_inj _ _ _ _ _),card_univ,Fintype.card_fin]

/-- This is the only noncollision needed between queries at the same i. -/
theorem sites_disjoint (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C)
    (hi : i < Q) (hd : d < 2*Q) (he : e < 2*Q) (hne : d ≠ e) :
    Disjoint (sites h C Q i d) (sites h C Q i e) := by
  rw [disjoint_left]
  intro p hp hp'
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  obtain ⟨k,_,hk⟩ := mem_image.mp hp'
  have hj : k = j := congrArg Prod.fst hk
  subst k
  have htail := congrArg (fun u : Letter s C Q => u.2.val) hk
  change (site h C Q i e j).2.val = (site h C Q i d j).2.val at htail
  rw [site_offset hh hi he,site_offset hh hi hd] at htail
  exact hne ((Int.natCast_inj.mp (mul_left_cancel₀ (hn j) (add_left_cancel htail))).symm)

theorem translated_identity {n : ℕ} {z : ℤ} (hn : 0 < translateN z n) (d : ℕ) :
    (↑(d*n):ℤ) + z*d = (↑(d * translateN z n):ℤ) := by
  unfold translateN at *
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  ring

theorem translateN_inj {z : ℤ} {m n : ℕ} (hm : 0 < translateN z m)
    (he : translateN z m = translateN z n) : m = n := by
  unfold translateN at *
  omega

end
end ShiftAffine
end

-- AffineElliott.QueryList
/-! # The query list and periodic coefficients depend only on finitely many cuts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- Acceptable multiplicity at the indicated site. -/
def admissibleCount (A : Finset ℕ) (U V : ℝ) (n : ℕ) :=
  U ≤ multiplicityAt A n ∧ multiplicityAt A n ≤ V

/-- List of active dilations. The tests at the side positions are
absorbed into the values of the letters. -/
def queries (A : Finset ℕ) (U V : ℝ) (l r x i : ℕ) :=
  A.filter (fun d => d ∣ x+i ∧ (x+i)/d ∈ Ioc l r ∧ admissibleCount A U V (x+i))

/-- A common period for the counts and the weight after division by d. -/
def queryPeriod (Q M : ℕ) := (2*Q).factorial * M

/-- Multiplication of the two endpoints by each possible dilation,
followed by translation into the coordinate of the starting point. -/
def queryCuts (A : Finset ℕ) (Q l r : ℕ) :=
  insert 0 (((range Q) ×ˢ A).biUnion fun z => {z.2*l-z.1,z.2*r-z.1})

variable {A : Finset ℕ} {Q M l r i d x y : ℕ} {U V : ℝ}

theorem queryPeriod_pos (Q : ℕ) (hM : 0 < M) : 0 < queryPeriod Q M :=
  Nat.mul_pos (Nat.factorial_pos _) hM

theorem queryCuts_size (A : Finset ℕ) (Q l r : ℕ) :
    #(queryCuts A Q l r) ≤ Q * #A * 2 + 1 := by
  apply (card_insert_le _ _).trans
  have hh := card_biUnion_le_card_mul (range Q ×ˢ A)
    (fun z => ({z.2*l-z.1,z.2*r-z.1} : Finset ℕ)) 2 (by
      intro z _
      exact card_le_two)
  rw [card_product,card_range] at hh
  exact Nat.add_le_add_right hh _

theorem query_size (A : Finset ℕ) (U V : ℝ) (l r x i : ℕ) :
    (#(queries A U V l r x i):ℝ) ≤ multiplicityAt A (x+i) := by
  rw [multiplicity_card,Nat.cast_le]
  exact card_le_card (fun d hd => by
    obtain ⟨ha,h⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨ha,h.1⟩)

theorem query_cap (hV : 0 ≤ V) (A : Finset ℕ) (U : ℝ) (l r x i : ℕ) :
    (#(queries A U V l r x i):ℝ) ≤ V := by
  rcases (queries A U V l r x i).eq_empty_or_nonempty with h|⟨d,hd⟩
  · simpa [h] using hV
  exact (query_size _ _ _ _ _ _ _).trans (mem_filter.mp hd).2.2.2.2

theorem query_periodic (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (he : x ≡ y [MOD queryPeriod Q M]) (i : ℕ) :
    multiplicityAt A (x+i) = multiplicityAt A (y+i) :=
  ArrayChowla.Divisors.w_modEq hQ hA ((he.of_dvd (dvd_mul_right _ _)).add_right i)

theorem query_divisor (hd : 0 < d) (hd' : d < 2*Q)
    (he : x ≡ y [MOD queryPeriod Q M]) (i : ℕ) :
    x+i ≡ y+i [MOD d*M] :=
  (he.of_dvd (Nat.mul_dvd_mul_right (Nat.dvd_factorial hd hd'.le) M)).add_right i

theorem query_slice_cut (h : sameSlice (queryPeriod Q M) (queryCuts A Q l r) x y)
    (hi : i ∈ range Q) (hd : d ∈ A) {t : ℕ} (ht : t = l ∨ t = r) :
    x+i ≤ d*t ↔ y+i ≤ d*t := by
  have h₀ := h.2 0 (mem_insert_self _ _)
  have he := h.2 (d*t-i) (mem_insert_of_mem (mem_biUnion.mpr
    ⟨(i,d),mem_product.mpr ⟨hi,hd⟩,by rcases ht with rfl|rfl <;> simp⟩))
  omega

theorem query_slice (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (h : sameSlice (queryPeriod Q M) (queryCuts A Q l r) x y)
    (hi : i ∈ range Q) :
    queries A U V l r x i = queries A U V l r y i ∧
    ∀ d ∈ queries A U V l r x i, (x+i)/d ≡ (y+i)/d [MOD M] := by
  have hdvd (d : ℕ) (hd : d ∈ A) : d ∣ x+i ↔ d ∣ y+i :=
    (query_divisor (hQ.trans_le (hA d hd).1) (hA d hd).2 h.1 i).dvd_iff (dvd_mul_right _ _)
  constructor
  · unfold queries
    apply filter_congr
    intro d hd
    rw [admissibleCount,admissibleCount,query_periodic hQ hA h.1 i]
    by_cases hx : d ∣ x+i
    · have hy := (hdvd d hd).mp hx
      have hd' := hQ.trans_le (hA d hd).1
      have hc (z t : ℕ) (hz : d ∣ z) : z/d ≤ t ↔ z ≤ d*t := by
        conv_rhs => lhs; rw [← Nat.mul_div_cancel' hz]
        exact (Nat.mul_le_mul_left_iff hd').symm
      simp only [hx,hy,mem_Ioc,true_and,← not_le (a:=_) (b:=l),
        hc _ _ hx,hc _ _ hy,query_slice_cut h hi hd (.inl rfl),query_slice_cut h hi hd (.inr rfl)]
    · simp [hx,← hdvd d hd]
  · intro d hd
    obtain ⟨ha,hx,_⟩ := mem_filter.mp hd
    have hy := (hdvd d ha).mp hx
    have hd' := hQ.trans_le (hA d ha).1
    apply Nat.ModEq.mul_left_cancel' hd'.ne'
    rw [Nat.mul_div_cancel' hx,Nat.mul_div_cancel' hy]
    exact query_divisor hd' (hA d ha).2 h.1 i

end
end ShiftAffine
end

-- AffineElliott.Decode
/-! # Exact decoding by fixed dilations, with no rounding error -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {s C Q M l r x i d : ℕ} {U V : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}
    {w f : ℕ → ℂ} {F : Fin s → ℕ → ℂ}

/-- The shift correlation summand with the distinguished coordinate first. -/
def shiftEntry (h : Fin s → ℤ) (f : ℕ → ℂ) (F : Fin s → ℕ → ℂ)
    (w : ℕ → ℂ) (n : ℕ) := w n * f n * ∏ j, F j (translateN (h j) n)

theorem shift_bound (h : Fin s → ℤ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hF : ∀ j n, ‖F j n‖ ≤ 1) (hw : Weight M w) (n : ℕ) :
    ‖shiftEntry h f F w n‖ ≤ 1 := by
  rw [shiftEntry,norm_mul,norm_mul,norm_prod]
  have he := (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans (hf n)
  exact (mul_le_of_le_one_left (by positivity) he).trans
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hF j _))

/-- The only letter held at position (j,e) is a function of x+e.
It is shared by all queries through that position. -/
def letters (A : Finset ℕ) (U V : ℝ) (F : Fin s → ℕ → ℂ)
    (x : ℕ) (p : Letter s C Q) : ℂ :=
  let n := translateN p.2.val x
  if 0 < n ∧ admissibleCount A U V n then F p.1 n else 0

theorem letters_bound (A : Finset ℕ) (U V : ℝ) (hF : ∀ j n, ‖F j n‖ ≤ 1)
    (x : ℕ) (p : Letter s C Q) : ‖letters A U V F x p‖ ≤ 1 := by
  unfold letters
  dsimp only
  split
  · exact hF _ _
  · simp

/-- The phase correction at one query. -/
def coefficient (w φ : ℕ → ℂ) (x i d : ℕ) := w ((x+i)/d) * conj (φ d)

theorem coefficient_free (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    {y : ℕ} (hp : sameSlice (queryPeriod Q M) (queryCuts A Q l r) x y)
    (hw : Weight M w) (φ : ℕ → ℂ) (hi : i ∈ range Q) :
    queries A U V l r x i = queries A U V l r y i ∧
    ∀ d ∈ queries A U V l r x i, coefficient w φ x i d = coefficient w φ y i d := by
  obtain ⟨he,hd⟩ := query_slice (U:=U) (V:=V) hQ hA hp hi
  refine ⟨he,fun d h => ?_⟩
  have hmod : (x+i)/d % M = (y+i)/d % M := hd d h
  unfold coefficient
  rw [← hw.1.map_mod_nat ((x+i)/d),hmod,hw.1.map_mod_nat]

theorem coefficient_bound (hw : Weight M w) {φ : ℕ → ℂ} (hφ : ‖φ d‖ = 1)
    (x i : ℕ) : ‖coefficient w φ x i d‖ ≤ 1 := by
  rw [coefficient,norm_mul,RCLike.norm_conj,hφ,mul_one]
  exact hw.2 _

/-- Whether this term is retained at every site. -/
def fullCount (h : Fin s → ℤ) (A : Finset ℕ) (U V : ℝ) (d n : ℕ) :=
  admissibleCount A U V (d*n) ∧
    ∀ j, admissibleCount A U V (d * translateN (h j) n)

/-- Product of all the fixed dilation phases. -/
def jointPhase (ω : ℕ → ℂ) (ψ : Fin s → ℕ → ℂ) (d : ℕ) :=
  ω d * ∏ j, ψ j d

theorem jointPhase_norm {ω : ℕ → ℂ} {ψ : Fin s → ℕ → ℂ}
    (hω : ‖ω d‖ = 1) (hψ : ∀ j, ‖ψ j d‖ = 1) : ‖jointPhase ω ψ d‖ = 1 := by
  simp [jointPhase,norm_prod,hω,hψ]

theorem letters_read {n : ℕ} (hh : ∀ j, (h j).natAbs ≤ C)
    (hi : i < Q) (hd : d < 2*Q) (hd' : 0 < d) (he : x+i = d*n)
    (hn : ∀ j, 0 < translateN (h j) n) (F : Fin s → ℕ → ℂ) (A : Finset ℕ)
    (U V : ℝ) (j : Fin s) :
    letters (C:=C) (Q:=Q) A U V F x (site h C Q i d j) =
      if admissibleCount A U V (d * translateN (h j) n)
      then F j (d * translateN (h j) n) else 0 := by
  have he' : translateN (site h C Q i d j).2.val x = d * translateN (h j) n := by
    rw [translateN,site_offset hh hi hd,← add_assoc,← Nat.cast_add,he,
      translated_identity (hn j),Int.toNat_natCast]
  simp only [letters,he',Nat.mul_pos hd' (hn j),true_and]
  rfl

theorem decode {n : ℕ} {ω : ℕ → ℂ} {ψ : Fin s → ℕ → ℂ}
    (hh : ∀ j, (h j).natAbs ≤ C) (hi : i < Q) (hd : d < 2*Q) (hd' : 0 < d)
    (he : x+i = d*n) (hn : ∀ j, 0 < translateN (h j) n)
    (hc : admissibleCount A U V (d*n))
    (hω : ‖ω d‖ = 1) (hψ : ∀ j, ‖ψ j d‖ = 1) (hf : f (d*n) = ω d * f n)
    (hF : ∀ j, F j (d * translateN (h j) n) = ψ j d * F j (translateN (h j) n))
    (w : ℕ → ℂ) :
    f (x+i) * (coefficient w (jointPhase ω ψ) x i d *
      ∏ p ∈ sites h C Q i d, letters A U V F x p) =
      if fullCount h A U V d n then shiftEntry h f F w n else 0 := by
  rw [sites,prod_image (site_inj _ _ _ _ _).injOn]
  simp_rw [letters_read hh hi hd hd' he hn,coefficient,he,Nat.mul_div_cancel_left n hd',hf]
  unfold fullCount
  by_cases hg : ∀ j, admissibleCount A U V (d * translateN (h j) n)
  · rw [ite_eq_left (And.intro hc hg)]
    simp only [hg,ite_true,hF,prod_mul_distrib,shiftEntry]
    have hφ : jointPhase ω ψ d * conj (jointPhase ω ψ d) = 1 := by
      rw [Complex.mul_conj',jointPhase_norm hω hψ]; simp
    conv_rhs => rw [← one_mul (w n * f n * _),← hφ]
    unfold jointPhase
    ring
  · have heq : (∏ j, if admissibleCount A U V (d * translateN (h j) n)
        then F j (d * translateN (h j) n) else 0) = 0 := by
      obtain ⟨j,hj⟩ := not_forall.mp hg
      exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
    rw [heq,mul_zero,mul_zero,ite_eq_right (fun e => hg e.2)]

end
end ShiftAffine
end

-- AffineElliott.Extraction
/-! # Reindexing the sampled rows recovers a truncated correlation exactly -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {s C Q M N l r i d : ℕ} {U V : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}
    {w f ω : ℕ → ℂ} {F ψ : Fin s → ℕ → ℂ}

/-- All observed integers stay in the prescribed initialSegment. -/
def SampleRange (h : Fin s → ℤ) (C N l r : ℕ) :=
  ∀ n ∈ Ioc l r, (1 ≤ n ∧ n ≤ C*N) ∧
    ∀ j, 1 ≤ translateN (h j) n ∧ translateN (h j) n ≤ C*N

/-- The finite list of exact dilation relations used by a sample. -/
def ExactAt (A : Finset ℕ) (f ω : ℕ → ℂ) :=
  ∀ d ∈ A, ‖ω d‖ = 1 ∧ ∀ n, 0 < n → f (d*n) = ω d * f n

/-- Width multiplier for the sampled windows. -/
def sampleWidth (C Q : ℕ) := 2*C*Q

/-- A common upper bound on the positive positions reached by all queries. -/
def sampleCap (C Q : ℕ) := (4*C+1)*Q

theorem sample_position {n : ℕ} (h₁ : Q ≤ d) (h₂ : d < 2*Q) (hi : i < Q)
    (hn : 1 ≤ n ∧ n ≤ C*N) :
    d*n-i ∈ Ioc 0 (sampleWidth C Q * N) ∧ d*n-i+i = d*n := by
  have h₃ : i < d*n := (hi.trans_le h₁).trans_le (Nat.le_mul_of_pos_right d hn.1)
  have h₄ : d*n ≤ sampleWidth C Q * N := calc
    _ ≤ 2*Q*(C*N) := Nat.mul_le_mul h₂.le hn.2
    _ = _ := by unfold sampleWidth; ring
  rw [mem_Ioc]
  omega

/-- The sum retained after discarding atypical multiplicities. -/
def retained (h : Fin s → ℤ) (A : Finset ℕ) (U V : ℝ) (l r : ℕ) (g : ℕ → ℂ) :=
  ∑ d ∈ A, ∑ n ∈ Ioc l r, if fullCount h A U V d n then g n else 0

theorem query_reindex (hQ : 0 < Q) (h₁ : Q ≤ d) (h₂ : d < 2*Q)
    (hi : i < Q) (hr : SampleRange h C N l r) (g : ℕ → ℂ) :
    (∑ x ∈ Ioc 0 (sampleWidth C Q * N) with
      d ∣ x+i ∧ (x+i)/d ∈ Ioc l r ∧ admissibleCount A U V (x+i), g x) =
    ∑ n ∈ Ioc l r with admissibleCount A U V (d*n), g (d*n-i) := by
  have hd := hQ.trans_le h₁
  symm
  refine sum_bij' (fun n _ => d*n-i) (fun x _ => (x+i)/d) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro n hn
    obtain ⟨hn',ha⟩ := mem_filter.mp hn
    obtain ⟨hp,he⟩ := sample_position h₁ h₂ hi (hr n hn').1
    refine mem_filter.mpr ⟨hp,?_⟩
    rw [he,Nat.mul_div_cancel_left n hd]
    exact ⟨dvd_mul_right _ _,hn',ha⟩
  · intro x hx
    obtain ⟨_,hdv,hm,ha⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,by rwa [Nat.mul_div_cancel' hdv]⟩
  · intro n hn
    rw [(sample_position h₁ h₂ hi (hr n (mem_filter.mp hn).1).1).2,Nat.mul_div_cancel_left n hd]
  · intro x hx
    rw [Nat.mul_div_cancel' (mem_filter.mp hx).2.1,Nat.add_sub_cancel]

theorem extract_row (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hh : ∀ j, (h j).natAbs ≤ C) (hi : i < Q) (hr : SampleRange h C N l r)
    (hf : ExactAt A f ω) (hF : ∀ j, ExactAt A (F j) (ψ j)) (U V : ℝ) (w : ℕ → ℂ) :
    (∑ x ∈ Ioc 0 (sampleWidth C Q * N), f (x+i) *
      readRow (queries A U V l r x i) (sites h C Q i)
        (coefficient w (jointPhase ω ψ) x i) (letters A U V F x)) =
      retained h A U V l r (shiftEntry h f F w) := by
  unfold readRow queries retained
  simp_rw [mul_sum,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  obtain ⟨h₁,h₂⟩ := hA d hd
  have hd' := hQ.trans_le h₁
  rw [← sum_filter,query_reindex hQ h₁ h₂ hi hr,sum_filter]
  apply sum_congr rfl
  intro n hn
  obtain ⟨h0,hs⟩ := hr n hn
  have he := (sample_position h₁ h₂ hi h0).2
  by_cases hc : admissibleCount A U V (d*n)
  · rw [ite_eq_left hc]
    exact decode hh hi h₂ hd' he (fun j => (hs j).1) hc
      (hf d hd).1 (fun j => (hF j d hd).1) ((hf d hd).2 n h0.1)
      (fun j => (hF j d hd).2 _ (hs j).1) w
  · rw [ite_eq_right hc,ite_eq_right (fun h => hc h.1)]

theorem extract_all (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hh : ∀ j, (h j).natAbs ≤ C) (hr : SampleRange h C N l r)
    (hf : ExactAt A f ω) (hF : ∀ j, ExactAt A (F j) (ψ j)) (U V : ℝ) (w : ℕ → ℂ) :
    (∑ x ∈ Ioc 0 (sampleWidth C Q * N), ∑ i ∈ range Q, (f (x+i) *
      readRow (queries A U V l r x i) (sites h C Q i)
        (coefficient w (jointPhase ω ψ) x i) (letters A U V F x)).re) =
      Q * (retained h A U V l r (shiftEntry h f F w)).re := by
  rw [sum_comm]
  conv_rhs => rw [← nsmul_eq_mul,← card_range Q,← sum_const]
  refine sum_congr rfl (fun i hi => ?_)
  rw [← Complex.re_sum,extract_row hQ hA hh (mem_range.mp hi) hr hf hF]

end
end ShiftAffine
end

-- AffineElliott.SampleMass
/-! # Mass of the query list and the usable letters -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {s C Q N l r : ℕ} {U V : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}

/-- Sum a nonnegative function along an injection on the support. -/
theorem sum_pull_le {S T : Finset ℕ} (u : ℕ → ℕ)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) {f : ℕ → ℝ}
    (h₁ : ∀ x ∈ S, f x ≠ 0 → u x ∈ T) (h₂ : ∀ x ∈ S, f x ≠ 0 →
      ∀ y ∈ S, u x = u y → x = y) (hf : ∀ x ∈ S, f x ≠ 0 → f x ≤ g (u x)) :
    ∑ x ∈ S, f x ≤ ∑ n ∈ T, g n := by
  let D := S.filter (fun x => f x ≠ 0)
  have hi : Set.InjOn u (D:Set ℕ) := by
    intro x hx y hy hxy
    obtain ⟨hs,hz⟩ := mem_filter.mp hx
    exact h₂ x hs hz y (mem_filter.mp hy).1 hxy
  have ht : D.image u ⊆ T := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact h₁ x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  calc
    _ = ∑ x ∈ D, f x := by
      symm
      apply sum_subset (filter_subset _ _)
      intro x hx h
      by_contra he
      exact h (mem_filter.mpr ⟨hx,he⟩)
    _ ≤ ∑ x ∈ D, g (u x) :=
      sum_le_sum fun x hx => hf x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    _ = ∑ n ∈ D.image u, g n := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => hg i)

theorem sample_reach (C Q : ℕ) (hN : 1 ≤ N) :
    sampleWidth C Q * N + radius C Q ≤ sampleCap C Q * N := by
  have he : sampleCap C Q = sampleWidth C Q + radius C Q := by
    unfold sampleCap sampleWidth radius
    ring
  rw [he,add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hN) _

/-- Sum of multiplicities over an envelope of all positions. -/
def sampleMass (A : Finset ℕ) (C Q N : ℕ) :=
  ∑ n ∈ Ioc 0 (sampleCap C Q * N), multiplicityAt A n

theorem sampleMass_nonneg (A : Finset ℕ) (C Q N : ℕ) : 0 ≤ sampleMass A C Q N :=
  sum_nonneg (fun n _ => multiplicity_nonneg A n)

theorem query_mass (hN : 1 ≤ N) (A : Finset ℕ) (C Q l r : ℕ) (U V : ℝ) :
    ∑ x ∈ Ioc 0 (sampleWidth C Q * N), ∑ i ∈ range Q, (#(queries A U V l r x i):ℝ) ≤
      Q * sampleMass A C Q N := by
  rw [sum_comm]
  suffices ∀ i ∈ range Q, ∑ x ∈ Ioc 0 (sampleWidth C Q * N),
      (#(queries A U V l r x i):ℝ) ≤ sampleMass A C Q N by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ this
  intro i hi
  apply sum_pull_le (·+i) (multiplicityAt A) (multiplicity_nonneg A)
  · intro x hx _
    have hi' := mem_range.mp hi
    have hq : Q ≤ radius C Q := Nat.le_mul_of_pos_left _ (by omega)
    have hl := sample_reach C Q hN
    rw [mem_Ioc] at hx ⊢
    omega
  · exact fun _ _ _ _ _ he => Nat.add_right_cancel he
  · exact fun _ _ _ => query_size _ _ _ _ _ _ _

theorem one_letter_mass (hN : 1 ≤ N) (hU : 0 < U) (A : Finset ℕ) (V : ℝ)
    {F : Fin s → ℕ → ℂ} (hF : ∀ j n, ‖F j n‖ ≤ 1) (p : Letter s C Q) :
    U * (∑ x ∈ Ioc 0 (sampleWidth C Q * N), ‖letters A U V F x p‖) ≤ sampleMass A C Q N := by
  have he (x : ℕ) (hx : U * ‖letters A U V F x p‖ ≠ 0) :
      0 < translateN p.2.val x ∧ admissibleCount A U V (translateN p.2.val x) := by
    by_contra h
    simp [letters,h] at hx
  rw [mul_sum]
  apply sum_pull_le (translateN p.2.val) (multiplicityAt A) (multiplicity_nonneg A)
  · intro x hx hx'
    apply mem_Ioc.mpr
    refine ⟨(he x hx').1,?_⟩
    have hp := (mem_Icc.mp p.2.property).2
    have hl := sample_reach C Q hN
    have hx₁ := (mem_Ioc.mp hx).2
    unfold translateN
    omega
  · exact fun x _ hx _ _ h => translateN_inj (he x hx).1 h
  · intro x _ hx
    exact (mul_le_of_le_one_right hU.le (letters_bound A U V hF x p)).trans (he x hx).2.1

theorem letters_mass (hN : 1 ≤ N) (hQ : 0 < Q) (hU : 0 < U) (A : Finset ℕ) (C : ℕ)
    (V : ℝ) {F : Fin s → ℕ → ℂ} (hF : ∀ j n, ‖F j n‖ ≤ 1) :
    ∑ x ∈ Ioc 0 (sampleWidth C Q * N), ∑ p : Letter s C Q, ‖letters A U V F x p‖ ≤
      (s:ℝ)*(4*C+3)*Q * (sampleMass A C Q N / U) := by
  rw [sum_comm]
  have ht := sum_le_card_nsmul (univ : Finset (Letter s C Q))
    (fun p => ∑ x ∈ Ioc 0 (sampleWidth C Q * N), ‖letters A U V F x p‖)
    (sampleMass A C Q N / U) (fun p _ => (le_div_iff₀' hU).mpr (one_letter_mass hN hU A V hF p))
  rw [nsmul_eq_mul,card_univ] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast letter_count s C hQ)
    (div_nonneg (sampleMass_nonneg _ _ _ _) hU.le))

end
end ShiftAffine
end

-- AffineElliott.SampleLoss
/-! # Transfer of exceptional divisor counts without independence between the forms -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {s C Q N l r : ℕ} {U V : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}

/-- An indicator, evaluated on a single marked integer. -/
def lost (A : Finset ℕ) (U V : ℝ) (m : ℕ) : ℝ :=
  if admissibleCount A U V m then 0 else 1

def lossBudget (A : Finset ℕ) (C Q N : ℕ) (U V : ℝ) :=
  ∑ m ∈ Ioc 0 (sampleCap C Q * N), atypical A U V m

theorem lost_nonneg (A : Finset ℕ) (U V : ℝ) (m : ℕ) : 0 ≤ lost A U V m := by
  unfold lost
  split <;> simp

theorem lost_sum (A : Finset ℕ) (U V : ℝ) (m : ℕ) :
    (∑ d ∈ A, if d ∣ m then lost A U V m else 0) = atypical A U V m := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,← multiplicity_card]
  unfold lost admissibleCount atypical
  split <;> simp

theorem loss_one_site (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (u : ℕ → ℕ) (hu : ∀ n ∈ Ioc l r, 1 ≤ u n ∧ u n ≤ C*N)
    (hi : ∀ n ∈ Ioc l r, ∀ m ∈ Ioc l r, u n = u m → n = m) (U V : ℝ) :
    ∑ d ∈ A, ∑ n ∈ Ioc l r, lost A U V (d * u n) ≤ lossBudget A C Q N U V := by
  unfold lossBudget
  simp_rw [← lost_sum]
  rw [sum_comm (s:=Ioc _ _)]
  apply sum_le_sum
  intro d hd
  have hd' := hQ.trans_le (hA d hd).1
  refine sum_pull_le (fun n => d*u n) _ (fun m => ?_) ?_ ?_ ?_
  · split
    · exact lost_nonneg _ _ _ _
    · exact le_rfl
  · intro n hn _
    obtain ⟨h₁,h₂⟩ := hu n hn
    have he : d * u n ≤ 2*Q*(C*N) := Nat.mul_le_mul (hA d hd).2.le h₂
    refine mem_Ioc.mpr ⟨Nat.mul_pos hd' h₁,he.trans ?_⟩
    rw [show 2*Q*(C*N) = sampleWidth C Q*N by unfold sampleWidth; ring]
    exact Nat.mul_le_mul_right N (Nat.mul_le_mul_right Q (by omega))
  · exact fun n hn _ m hm h => hi n hn m hm (Nat.eq_of_mul_eq_mul_left hd' h)
  · intro n _ _
    simp

theorem loss_point {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1)
    (h : Fin s → ℤ) (A : Finset ℕ) (U V : ℝ) (d n : ℕ) :
    ‖g n - (if fullCount h A U V d n then g n else 0)‖ ≤
      lost A U V (d*n) + ∑ j, lost A U V (d * translateN (h j) n) := by
  have h₀ := lost_nonneg A U V (d*n)
  have hs : ∀ j ∈ (univ : Finset (Fin s)), 0 ≤ lost A U V (d * translateN (h j) n) :=
    fun _ _ => lost_nonneg _ _ _ _
  split
  · rw [sub_self,norm_zero]
    exact add_nonneg h₀ (sum_nonneg hs)
  next he =>
    rw [sub_zero]
    apply (hg n).trans
    by_cases hc : admissibleCount A U V (d*n)
    · obtain ⟨j,hj⟩ := not_forall.mp (fun hy => he ⟨hc,hy⟩)
      have hh := single_le_sum hs (mem_univ j)
      have hh' : lost A U V (d * translateN (h j) n) = 1 := ite_eq_right hj
      exact (hh'.symm.le.trans hh).trans (le_add_of_nonneg_left h₀)
    · exact (show (1:ℝ) ≤ lost A U V (d*n) by simp [lost,hc]).trans
        (le_add_of_nonneg_right (sum_nonneg hs))

/-- At each site each dilation gives an injection. A union bound costs
only the number of forms. There is no coprimality requirement. -/
theorem discarded (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hr : SampleRange h C N l r) (U V : ℝ) {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖(#A:ℂ) * (∑ n ∈ Ioc l r, g n) - retained h A U V l r g‖ ≤
      (s+1:ℝ) * lossBudget A C Q N U V := by
  rw [← nsmul_eq_mul,← sum_const,retained,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have he := norm_sum_le_of_le A fun d _ => norm_sum_le_of_le (Ioc l r)
    fun n _ => loss_point hg h A U V d n
  refine he.trans ?_
  simp_rw [sum_add_distrib]
  have h₀ := loss_one_site hQ hA (fun n => n) (fun n hn => (hr n hn).1)
    (fun _ _ _ _ he => he) U V
  rw [add_mul,one_mul,add_comm ((s:ℝ) * _)]
  refine add_le_add h₀ ?_
  simp_rw [sum_comm (s:=Ioc _ _) (t:=univ)]
  rw [sum_comm]
  have ht := sum_le_card_nsmul (univ : Finset (Fin s))
    (fun j => ∑ d ∈ A, ∑ n ∈ Ioc l r, lost A U V (d * translateN (h j) n))
    (lossBudget A C Q N U V) (fun j _ => loss_one_site hQ hA (translateN (h j))
      (fun n hn => (hr n hn).2 j) (fun n hn _ _ he => translateN_inj ((hr n hn).2 j).1 he) U V)
  simpa [nsmul_eq_mul] using ht

end
end ShiftAffine
end

-- AffineElliott.SampleEstimate
/-! # A finite upper bound for the distinguished-site correlation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {s C Q M N l r : ℕ} {U V ρ τ : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}
    {w f ω : ℕ → ℂ} {F ψ : Fin s → ℕ → ℂ}

/-- The reference expression uses the joint dilation phase but no
side letters. -/
def refSum (A : Finset ℕ) (C Q : ℕ) (U V τ : ℝ) (h : Fin s → ℤ)
    (N l r : ℕ) (w f φ : ℕ → ℂ) :=
  ∑ x ∈ Ioc 0 (sampleWidth C Q * N),
    reference Q τ (queries A U V l r x) (sites h C Q) (coefficient w φ x) (fun i => f (x+i))

theorem retained_bound (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C) (hN : 1 ≤ N)
    (hr : SampleRange h C N l r) (hw : Weight M w) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hF : ∀ j n, ‖F j n‖ ≤ 1) (he : ExactAt A f ω) (he' : ∀ j, ExactAt A (F j) (ψ j))
    (hρ : 0 < ρ) (hu : ρ ≤ 1/4) (hτ : 0 < τ) (hU : 0 < U) (hV : 0 < V) :
    τ * ρ^s * (Q * (retained h A U V l r (shiftEntry h f F w)).re) ≤
      2 * τ^2 * (1+(ρ^s)^2*V) * (Q * sampleMass A C Q N) +
      2*ρ * ((s:ℝ)*(4*C+3)*Q * (sampleMass A C Q N / U)) +
      refSum A C Q U V τ h N l r w f (jointPhase ω ψ) := by
  let T := Ioc 0 (sampleWidth C Q * N)
  let φ := jointPhase ω ψ
  have hv (x i d : ℕ) (hd : d ∈ queries A U V l r x i) :=
    (mem_filter.mp hd).1
  have ht := sum_le_sum (s:=T) (fun x _ => prediction (A:=queries A U V l r x)
    (B:=sites h C Q) (a:=coefficient w φ x) (f:=letters A U V F x)
    (H:=Q) (s:=s) (S:=fun i => f (x+i))
    hρ.le hu hτ.le (letters_bound A U V hF x) (fun i _ => hf _)
    (fun i _ d hd => coefficient_bound hw (jointPhase_norm (he d (hv x i d hd)).1
      (fun j => (he' j d (hv x i d hd)).1)) x i)
    (fun i _ d _ => sites_card h C Q i d)
    (fun i hi d hd e he hne => sites_disjoint hn hh (mem_range.mp hi)
      (hA d (hv x i d hd)).2 (hA e (hv x i e he)).2 hne)
    (fun i _ => query_cap hV.le A U l r x i))
  unfold T φ at ht
  rw [← mul_sum,extract_all hQ hA hh hr he he',sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum] at ht
  exact ht.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (query_mass hN A C Q l r U V) (by positivity))
    (mul_le_mul_of_nonneg_left (letters_mass hN hQ hU A C V hF) (by positivity))) le_rfl)

/-- Deterministic estimate before passage to the limit in the scale. -/
theorem sample_estimate (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C) (hN : 1 ≤ N)
    (hr : SampleRange h C N l r) (hw : Weight M w) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hF : ∀ j n, ‖F j n‖ ≤ 1) (he : ExactAt A f ω) (he' : ∀ j, ExactAt A (F j) (ψ j))
    (hρ : 0 < ρ) (hu : ρ ≤ 1/4) (hτ : 0 < τ) (hU : 0 < U) (hV : 0 < V) :
    τ * ρ^s * Q * #A * (∑ n ∈ Ioc l r, shiftEntry h f F w n).re ≤
      2 * τ^2 * (1+(ρ^s)^2*V) * (Q * sampleMass A C Q N) +
      2*ρ * ((s:ℝ)*(4*C+3)*Q * (sampleMass A C Q N / U)) +
      refSum A C Q U V τ h N l r w f (jointPhase ω ψ) +
      τ * ρ^s * Q * (s+1:ℝ) * lossBudget A C Q N U V := by
  have hb := retained_bound hQ hA hn hh hN hr hw hf hF he he' hρ hu hτ hU hV
  have h₁ := discarded hQ hA hr U V (shift_bound h hf hF hw)
  have h₂ := (Complex.re_le_norm _).trans h₁
  rw [Complex.sub_re,← Complex.ofReal_natCast,Complex.re_ofReal_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ τ*ρ^s*Q by positivity)
  linarith only [hb,h₃]

end
end ShiftAffine
end

-- AffineElliott.SampleParameters
/-! # Choosing a fixed divisor family before taking the limit in X -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- Numerical conditions for the prediction and information costs to be
small at the same time. -/
def SampleCosts (s : ℕ) (η U V ρ τ : ℝ) :=
  0 < U ∧ 0 < V ∧ 0 < ρ ∧ ρ ≤ 1/4 ∧ 0 < τ ∧
  2*τ^2 * (1+(ρ^s)^2*V) ≤ 4*η*(τ*ρ^s) ∧ ρ/U ≤ η*(τ*ρ^s)

theorem choose_cost (s : ℕ) {η U V ρ : ℝ} (hη : 0 < η) (hU : 0 < U) (hV : 0 < V)
    (hρ : 0 < ρ) (hu : ρ ≤ 1/4) (hz : 1 ≤ (ρ^s)^2*V) (ha : ρ*V ≤ η^2*U) :
    ∃ τ, SampleCosts s η U V ρ τ := by
  let τ := η / (ρ^s*V)
  have hτ : 0 < τ := by unfold τ; positivity
  have he : τ * ρ^s * V = η := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨τ,hU,hV,hρ,hu,hτ,?_,?_⟩
  · calc
      _ ≤ 2 * τ^2 * (2 * ((ρ^s)^2*V)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4*(τ*ρ^s*V)*(τ*ρ^s) := by ring
      _ = _ := by rw [he]
  · apply le_of_mul_le_mul_right _ hV
    rw [div_mul_eq_mul_div,mul_assoc η,he,div_le_iff₀ hU]
    simpa [sq] using ha

theorem sign_costs_eventually (s : ℕ) {c γ η : ℝ} (hγ : 0 < γ)
    (hc : (8*s+2:ℝ)*γ ≤ c) (hη : 0 < η) :
    ∀ᶠ Q : ℕ in atTop, ∃ ρ τ, SampleCosts s η (exp ((c-γ)*log (log Q)^2))
      (exp ((c+γ)*log (log Q)^2)) ρ τ := by
  have hll : Tendsto (fun Q : ℕ => log (log Q)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h₀ : Tendsto (fun Q : ℕ => 2*γ*log (log Q)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.comp hll).const_mul_atTop (by positivity)
  have he := tendsto_exp_neg_atTop_nhds_zero.comp h₀
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < (1/4:ℝ) by norm_num)),
    he.eventually (gt_mem_nhds (show 0 < η^2 by positivity))] with Q hq ht
  let t := log (log Q)^2
  have ht' : 0 ≤ t := sq_nonneg _
  change exp (-(2*γ*t)) < 1/4 at hq
  change exp (-(2*γ*t)) < η^2 at ht
  let ρ := exp (-(4*γ*t))
  have hρ : 0 < ρ := exp_pos _
  refine ⟨ρ,choose_cost s hη (exp_pos _) (exp_pos _) hρ ?_ ?_ ?_⟩
  · exact (exp_le_exp.mpr (by nlinarith)).trans hq.le
  · unfold ρ
    rw [← exp_nat_mul, sq (exp _),← exp_add,← exp_add, one_le_exp_iff]
    change 0 ≤ ↑s * -(4*γ*t) + ↑s * -(4*γ*t) + (c+γ)*t
    nlinarith [mul_le_mul_of_nonneg_right hc ht']
  · have heq : ρ * exp ((c+γ)*t) = exp (-(2*γ*t)) * exp ((c-γ)*t) := by
      unfold ρ
      rw [← exp_add,← exp_add]
      congr 1
      ring
    exact heq.le.trans (mul_le_mul_of_nonneg_right ht.le (exp_pos _).le)

/-- All choices are fixed while the ambient scale tends to infinity. -/
theorem choose_sample (s : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (Q : ℕ) (A : Finset ℕ) (U V ρ τ : ℝ), 0 < Q ∧
      DivisorSupply A Q U V η ∧ SampleCosts s η U V ρ τ := by
  obtain ⟨c,hc,h⟩ := divisor_supply
  let γ := c/(8*s+2)
  have hγ : 0 < γ := by unfold γ; positivity
  have he : (8*s+2:ℝ)*γ = c := mul_div_cancel₀ _ (by positivity)
  have hg : γ < c := by nlinarith [(Nat.cast_nonneg (α:=ℝ) s)]
  obtain ⟨Q,⟨A,hA⟩,⟨ρ,τ,hc'⟩,hQ⟩ :=
    ((h γ hγ hg η hη).and ((sign_costs_eventually s hγ he.le hη).and (eventually_gt_atTop 0))).exists
  exact ⟨Q,A,_,_,ρ,τ,hQ,hA,hc'⟩

end
end ShiftAffine
end

-- AffineElliott.SampleNormalize
/-! # A normalized error independent of the selected divisors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {s C Q N : ℕ} {A : Finset ℕ} {U V ρ τ η X : ℝ}

theorem budgets_eventually (hQ : 0 < Q) (hη : 0 < η)
    (hs : DivisorSupply A Q U V η) (C : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      sampleMass A C Q ⌊X⌋₊ ≤ 2*(4*C+1:ℝ) * #A * X ∧
      lossBudget A C Q ⌊X⌋₊ U V ≤ 2*η*(4*C+1:ℝ) * #A * X := by
  have hp : 0 < sampleCap C Q := by unfold sampleCap; positivity
  filter_upwards [tendsto_nat_floor_atTop.eventually (hs.2.2 _ hp),eventually_ge_atTop 0]
    with X he hX
  have hμ := hs.2.1
  have hk := divMass_count hQ hs.1
  obtain ⟨h₁,h₂⟩ := he
  unfold sampleCap at h₁ h₂
  push_cast at h₁ h₂
  constructor
  · refine h₁.trans ?_
    calc
      _ = 2*(4*C+1:ℝ) * ((Q:ℝ)*divMass A) * ⌊X⌋₊ := by ring
      _ ≤ _ := by gcongr; exact Nat.floor_le hX
  · refine h₂.trans ?_
    calc
      _ = 2*η*(4*C+1:ℝ) * ((Q:ℝ)*divMass A) * ⌊X⌋₊ := by ring
      _ ≤ _ := by gcongr; exact Nat.floor_le hX

/-- Cost of the finite comparison as a function of the fixed number
and size of the shifts. -/
def sampleFactor (s C : ℕ) : ℝ :=
  8*(4*C+1:ℝ) + 4*s*(4*C+3)*(4*C+1) + 1 + 2*(s+1)*(4*C+1)

theorem sampleFactor_pos (s C : ℕ) : 0 < sampleFactor s C := by
  unfold sampleFactor
  positivity

/-- Simultaneous normalization of the diagonal, letter, reference and
truncation costs. The main term comes with the factor Q times the
actual number of allowed divisors. -/
theorem sample_normalize {Y W S L R : ℝ} (hQ : 0 < Q) (hW : 0 < W)
    (hη : 0 < η) (hc : SampleCosts s η U V ρ τ) (hS : 0 ≤ S)
    (h₁ : S ≤ 2*(4*C+1:ℝ)*W*X) (h₂ : L ≤ 2*η*(4*C+1:ℝ)*W*X)
    (h₃ : R ≤ η*(τ*ρ^s*Q*W)*X)
    (h : τ * ρ^s * Q * W * Y ≤
      2 * τ^2 * (1+(ρ^s)^2*V) * (Q*S) +
      2*ρ * ((s:ℝ)*(4*C+3)*Q * (S / U)) +
      R + τ * ρ^s * Q * (s+1:ℝ) * L) :
    Y ≤ sampleFactor s C * η * X := by
  obtain ⟨_,_,hρ,_,hτ,hb,ha⟩ := hc
  apply le_of_mul_le_mul_left _ (show 0 < τ*ρ^s*Q*W by positivity)
  refine h.trans ?_
  have he₁ := mul_le_mul hb (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg Q))
    (by positivity) (by positivity)
  have he₂ := mul_le_mul ha h₁ hS (by positivity)
  have he₃ := mul_le_mul_of_nonneg_left he₂
    (show 0 ≤ 2*(s:ℝ)*(4*C+3)*Q by positivity)
  have he₄ := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ τ * ρ^s * Q * (s+1:ℝ) by positivity)
  have he₅ := add_le_add (add_le_add (add_le_add he₁ he₃) h₃) he₄
  unfold sampleFactor
  convert he₅ using 1 <;> ring

end
end ShiftAffine
end

-- AffineElliott.ShiftSampling
/-! # Proposition 2.2 for shifts with a variable periodic weight and variable intervals -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- Eventually exact, separately for each fixed positive dilation.
Neither the array nor the phases need to converge. -/
def FixedDilations (f ω : ℕ → ℕ → ℂ) :=
  ∀ d : ℕ, 0 < d → ∀ᶠ k in atTop,
    ‖ω k d‖ = 1 ∧ ∀ n, 0 < n → f k (d*n) = ω k d * f k n

variable {s C M Q : ℕ} {U V τ : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}
    {X : ℕ → ℝ} {l r : ℕ → ℕ} {w f ω : ℕ → ℕ → ℂ}
    {F ψ : ℕ → Fin s → ℕ → ℂ}

theorem dilation_list (hf : FixedDilations f ω) (hA : ∀ d ∈ A, 0 < d) :
    ∀ᶠ k in atTop, ExactAt A (f k) (ω k) :=
  (eventually_all_finset A).mpr fun d hd => hf d (hA d hd)

theorem reference_small (hX : Tendsto X atTop atTop) (hf : ∀ k n, ‖f k n‖ ≤ 1)
    (hm : PrefixMoments X f) (hM : 0 < M) (hw : ∀ k, Weight M (w k))
    (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hτ : 0 ≤ τ)
    (h : Fin s → ℤ) (C : ℕ) (l r : ℕ → ℕ) (φ : ℕ → ℕ → ℂ) (U V : ℝ) :
    negligible X (fun k =>
      refSum A C Q U V τ h ⌊X k⌋₊ (l k) (r k) (w k) (f k) (φ k)) := by
  exact public_reference hX hf hm (queryPeriod_pos Q hM) hτ
    (sampleWidth C Q) (Q * #A * 2 + 1) (fun k => queryCuts A Q (l k) (r k))
    (fun k => queryCuts_size _ _ _ _) (fun k => queries A U V (l k) (r k))
    (sites h C Q) (fun k => coefficient (w k) (φ k))
    (fun k _ _ hp _ hi => coefficient_free hQ hA hp (hw k) (φ k) hi)

theorem shifted_real (hX : Tendsto X atTop atTop) (hf : ∀ k n, ‖f k n‖ ≤ 1)
    (hm : PrefixMoments X f) (hM : 0 < M) (hw : ∀ k, Weight M (w k))
    (he : FixedDilations f ω) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j))
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C)
    (hr : ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (l k) (r k))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (∑ n ∈ Ioc (l k) (r k), shiftEntry h (f k) (F k) (w k) n).re ≤ ε * X k := by
  let η := ε / sampleFactor s C
  have hη : 0 < η := div_pos hε (sampleFactor_pos _ _)
  obtain ⟨Q,A,U,V,ρ,τ,hQ,hs,hc⟩ := choose_sample s hη
  have hA := hs.1
  have ha : ∀ d ∈ A, 0 < d := fun d hd => hQ.trans_le (hA d hd).1
  have hw₀ : 0 < (#A:ℝ) := (mul_pos (Nat.cast_pos.mpr hQ) hs.2.1).trans_le (divMass_count hQ hA)
  have hρ := hc.2.2.1
  have hτ := hc.2.2.2.2.1
  have h₁ := reference_small hX hf hm hM hw hQ hA hτ.le h C l r
    (fun k => jointPhase (ω k) (ψ k)) U V
  have h₂ : ∀ᶠ k in atTop, ∀ j, ExactAt A (F k j) (ψ k j) :=
    eventually_all.mpr (fun j => dilation_list (he' j) ha)
  filter_upwards [hX.eventually (budgets_eventually hQ hη hs C),hr,dilation_list he ha,h₂,
      h₁ (η*(τ*ρ^s*Q*#A)) (by positivity),
      (tendsto_nat_floor_atTop.comp hX).eventually_ge_atTop 1] with k hb hk hk₁ hk₂ ht hp
  have heq : ε = sampleFactor s C * η := (mul_div_cancel₀ _ (sampleFactor_pos _ _).ne').symm
  rw [heq]
  exact sample_normalize hQ hw₀ hη hc (sampleMass_nonneg _ _ _ _) hb.1 hb.2
    ((le_abs_self _).trans ht) (sample_estimate hQ hA hn hh hp hk (hw k) (hf k) (hF k)
      hk₁ hk₂ hρ hc.2.2.2.1 hτ hc.1 hc.2.1)

/-- Rotating a whole word is allowed at each scale. -/
def rotateToReal (z : ℂ) := conj z / (‖z‖:ℂ)

theorem rotate_norm (z : ℂ) : ‖rotateToReal z‖ ≤ 1 := by
  rw [rotateToReal,norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

theorem rotate_re (z : ℂ) : (rotateToReal z * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [rotateToReal,div_mul_eq_mul_div,mul_comm,Complex.mul_conj',sq,
    mul_div_cancel_right₀ _ hn,Complex.ofReal_re]

theorem rotate_weight (z : ℂ) {g : ℕ → ℂ} (hw : Weight M g) :
    Weight M (fun n => rotateToReal z * g n) := by
  refine ⟨fun n => congrArg (rotateToReal z * ·) (hw.1 n),fun n => ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (rotate_norm _)).trans (hw.2 _)

/-- The shift version needs only mixed initialSegment moments and eventual exact
dilations. All shifts except the distinguished zero may coincide. -/
theorem shifted_sampling (hX : Tendsto X atTop atTop) (hf : ∀ k n, ‖f k n‖ ≤ 1)
    (hm : PrefixMoments X f) (hM : 0 < M) (hw : ∀ k, Weight M (w k))
    (he : FixedDilations f ω) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j))
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C)
    (hr : ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (l k) (r k)) :
    negligible X (fun k => ∑ n ∈ Ioc (l k) (r k), shiftEntry h (f k) (F k) (w k) n) := by
  let z := fun k => ∑ n ∈ Ioc (l k) (r k), shiftEntry h (f k) (F k) (w k) n
  let W := fun k n => rotateToReal (z k) * w k n
  have hW (k) : Weight M (W k) := rotate_weight (z k) (hw k)
  intro ε hε
  filter_upwards [shifted_real hX hf hm hM hW he hF he' hn hh hr hε] with k hk
  have heq : (∑ n ∈ Ioc (l k) (r k), shiftEntry h (f k) (F k) (W k) n) =
      rotateToReal (z k) * z k := by
    unfold W z
    rw [mul_sum]
    refine sum_congr rfl (fun n _ => ?_)
    unfold shiftEntry
    ring
  rwa [heq,rotate_re] at hk

end
end ShiftAffine
end

-- AffineElliott.Progression
/-! # Exact extension of a weight and reindexing an affine progression -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {D a M : ℕ} {B b : ℤ} {w : ℕ → ℂ} {I : Finset ℕ}

/-- Put the original periodic weight on the desired progression and
zero off that progression. The Euclidean remainder handles either sign of B. -/
def progressionWeight (D : ℕ) (B : ℤ) (M : ℕ) (w : ℕ → ℂ) (x : ℕ) :=
  if (D:ℤ) ∣ (x:ℤ)-B then w ((((x:ℤ)-B)/D % M).toNat) else 0

theorem progression_weight (hD : 0 < D) (B : ℤ) (hw : Weight M w) :
    Weight (D*M) (progressionWeight D B M w) := by
  have hd : (D:ℤ) ≠ 0 := by omega
  constructor
  · intro x
    unfold progressionWeight
    rw [Nat.cast_add,Nat.cast_mul,add_sub_right_comm,Int.add_mul_ediv_left _ _ hd,Int.add_emod_right]
    simp only [Int.dvd_add_left (dvd_mul_right (D:ℤ) (M:ℤ))]
  · intro x
    unfold progressionWeight
    split
    · exact hw.2 _
    · simp

theorem lin_pos_eq {n : ℕ} (hn : 0 < lin D B n) : (lin D B n:ℤ) = D*(n:ℤ)+B := by
  unfold lin at *
  omega

theorem lin_progression {n : ℕ} (hn : 0 < lin D B n) : (D:ℤ) ∣ (lin D B n:ℤ)-B :=
  ⟨n,by rw [lin_pos_eq hn,add_sub_cancel_right]⟩

theorem progression_value (hD : 0 < D) (hw : Weight M w) {n : ℕ} (hn : 0 < lin D B n) :
    progressionWeight D B M w (lin D B n) = w n := by
  rw [progressionWeight,ite_eq_left (lin_progression hn),lin_pos_eq hn,add_sub_cancel_right,
    Int.mul_ediv_cancel_left _ (by omega),← Int.natCast_emod,Int.toNat_natCast,hw.1.map_mod_nat]

theorem lin_mono (D : ℕ) (B : ℤ) : Monotone (lin D B) := by
  intro m n h
  apply Int.toNat_le_toNat
  gcongr

theorem lin_strict_on (hD : 0 < D) {m n : ℕ} (hm : 0 < lin D B m)
    (he : lin D B m = lin D B n) : m = n := by
  have hn := he ▸ hm
  have hi := congrArg (Nat.cast : ℕ → ℤ) he
  rw [lin_pos_eq hm,lin_pos_eq hn] at hi
  exact Int.natCast_inj.mp (mul_left_cancel₀ (by omega : (D:ℤ) ≠ 0) (add_right_cancel hi))

/-- The endpoints of the image interval, with a default empty interval. -/
def leftCut (D : ℕ) (B : ℤ) (I : Finset ℕ) :=
  if h : I.Nonempty then lin D B (I.min' h) - 1 else 0

def rightCut (D : ℕ) (B : ℤ) (I : Finset ℕ) :=
  if h : I.Nonempty then lin D B (I.max' h) else 0

def progressionSpan (D : ℕ) (B : ℤ) (I : Finset ℕ) :=
  Ioc (leftCut D B I) (rightCut D B I)

theorem lin_mem (hp : ∀ n ∈ I, 0 < lin D B n) {n : ℕ} (hn : n ∈ I) :
    lin D B n ∈ progressionSpan D B I := by
  have h : I.Nonempty := ⟨n,hn⟩
  rw [progressionSpan,mem_Ioc,leftCut,rightCut,dite_eq_left h,dite_eq_left h]
  have hh := lin_mono D B (I.min'_le _ hn)
  exact ⟨by have := hp n hn; omega,lin_mono D B (I.le_max' _ hn)⟩

theorem span_ends {x : ℕ} (hx : x ∈ progressionSpan D B I) :
    ∃ m ∈ I, ∃ n ∈ I, lin D B m ≤ x ∧ x ≤ lin D B n := by
  by_cases h : I.Nonempty
  · rw [progressionSpan,mem_Ioc,leftCut,rightCut,dite_eq_left h,dite_eq_left h] at hx
    exact ⟨_,I.min'_mem h,_,I.max'_mem h,by omega⟩
  · simp [progressionSpan,leftCut,rightCut,h] at hx

theorem span_preimage (hD : 0 < D) (hp : ∀ n ∈ I, 0 < lin D B n)
    (hI : Set.OrdConnected (I:Set ℕ)) {x : ℕ} (hx : x ∈ progressionSpan D B I)
    (hd : (D:ℤ) ∣ (x:ℤ)-B) : ∃ n ∈ I, lin D B n = x := by
  obtain ⟨a,ha,b,hb,hax,hxb⟩ := span_ends hx
  obtain ⟨z,hz⟩ := hd
  have h₁ := lin_pos_eq (hp a ha)
  have h₂ := lin_pos_eq (hp b hb)
  have hd' : 0 < (D:ℤ) := by omega
  have hl : (a:ℤ) ≤ z := le_of_mul_le_mul_left (by omega) hd'
  have hr : z ≤ (b:ℤ) := le_of_mul_le_mul_left (by omega) hd'
  refine ⟨z.toNat,hI.out ha hb (Set.mem_Icc.mpr ⟨by omega,by omega⟩),?_⟩
  unfold lin
  rw [Int.toNat_of_nonneg (show 0 ≤ z by omega)]
  omega

/-- Sum reindexing with no change in normalization. -/
theorem progression_sum (hD : 0 < D) (hw : Weight M w) (hp : ∀ n ∈ I, 0 < lin D B n)
    (hI : Set.OrdConnected (I:Set ℕ)) (g : ℕ → ℂ) :
    (∑ x ∈ progressionSpan D B I, progressionWeight D B M w x * g x) =
      ∑ n ∈ I, w n * g (lin D B n) := by
  let P := fun x : ℕ => (D:ℤ) ∣ (x:ℤ)-B
  let J := (progressionSpan D B I).filter P
  have hJ : J = I.image (lin D B) := by
    ext x
    rw [mem_image]
    refine ⟨fun h => span_preimage hD hp hI (mem_filter.mp h).1 (mem_filter.mp h).2,?_⟩
    rintro ⟨n,hn,rfl⟩
    exact mem_filter.mpr ⟨lin_mem hp hn,lin_progression (hp n hn)⟩
  have hsub := sum_subset (f:=fun x => progressionWeight D B M w x * g x)
    (show J ⊆ progressionSpan D B I from filter_subset _ _) (fun x hx hn => by
      have he : ¬ P x := fun h => hn (mem_filter.mpr ⟨hx,h⟩)
      rw [progressionWeight,ite_eq_right he,zero_mul])
  rw [← hsub,hJ,sum_image (show Set.InjOn (lin D B) (I:Set ℕ) from
    fun m hm n _ he => lin_strict_on hD (hp m hm) he)]
  exact sum_congr rfl fun n hn => by rw [progression_value hD hw (hp n hn)]

end
end ShiftAffine
end

-- AffineElliott.AffineGrid
/-! # Clearing all slopes and bounding the image of a dyadic interval -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {s D a₀ m₀ : ℕ} {a m : Fin s → ℕ} {b₀ B : ℤ} {b h : Fin s → ℤ}

/-- Clearing the slopes uses only fixed positive integer dilations. -/
theorem common_slopes (h₀ : 0 < a₀) (ha : ∀ j, 0 < a j) :
    ∃ (D m₀ : ℕ) (m : Fin s → ℕ),
      0 < D ∧ 0 < m₀ ∧ (∀ j, 0 < m j) ∧ m₀ * a₀ = D ∧ ∀ j, m j * a j = D := by
  let P := ∏ j, a j
  have hp : 0 < P := prod_pos fun j _ => ha j
  have hd : 0 < P*a₀ := Nat.mul_pos hp h₀
  have hv (j) : a j ∣ P*a₀ :=
    dvd_mul_of_dvd_left (dvd_prod_of_mem a (mem_univ j)) _
  exact ⟨P*a₀,P,fun j => P*a₀ / a j,hd,hp,
    fun j => Nat.div_pos (Nat.le_of_dvd hd (hv j)) (ha j),rfl,
    fun j => Nat.div_mul_cancel (hv j)⟩

/-- Only collisions with the distinguished root are excluded. -/
theorem cleared_nonzero (hD : 0 < D) (h₀ : m₀ * a₀ = D) (ha : ∀ j, m j * a j = D)
    (hsep : ∀ j, (a₀:ℤ) * b j ≠ a j * b₀) (j : Fin s) :
    (m j:ℤ) * b j - m₀ * b₀ ≠ 0 := by
  intro he
  have hu : (m₀:ℤ)*a₀ = D := by exact_mod_cast h₀
  have hv : (m j:ℤ)*a j = D := by exact_mod_cast ha j
  apply hsep j
  apply mul_left_cancel₀ (by omega : (D:ℤ) ≠ 0)
  calc
    _ = a₀ * (a j:ℤ) * (m j * b j) := by rw [← hv]; ring
    _ = _ := by rw [sub_eq_zero.mp he,← hu]; ring

theorem lin_clear {a m n : ℕ} {b : ℤ} (h : m*a = D) (hp : 0 < lin a b n) :
    lin D ((m:ℤ)*b) n = m * lin a b n := by
  unfold lin
  rw [← h,Nat.cast_mul,mul_assoc,← mul_add]
  have hc : 0 ≤ (a:ℤ)*n+b := by unfold lin at hp; omega
  rw [Int.toNat_mul (by omega) hc,Int.toNat_natCast]

theorem translate_clear {a m n : ℕ} {b : ℤ} (h : m*a = D) (hp : 0 < lin a b n)
    (h₀ : 0 < lin D B n) :
    translateN ((m:ℤ)*b-B) (lin D B n) = m * lin a b n := by
  rw [translateN,lin_pos_eq h₀,show (D:ℤ)*n+B+(m*b-B) = (D:ℤ)*n+m*b by ring]
  exact lin_clear h hp

theorem scale_nat {X : ℝ} {I : Finset ℕ} (hX : 2 ≤ X) (hI : InScale X I)
    {n : ℕ} (hn : n ∈ I) : ⌊X⌋₊ ≤ n ∧ n ≤ 3 * ⌊X⌋₊ := by
  obtain ⟨hl,hr⟩ := hI.2 n hn
  have hf := Nat.lt_floor_add_one X
  have h₁ : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have h₂ : (2:ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast h₁
  constructor
  · exact (Nat.floor_mono hl).trans_eq (Nat.floor_natCast _)
  · exact_mod_cast (show (n:ℝ) ≤ 3 * ⌊X⌋₊ by linarith)

theorem scale_positive {X : ℕ → ℝ} {I : ℕ → Finset ℕ}
    (hX : Tendsto X atTop atTop) (hI : ∀ k, InScale (X k) (I k))
    (hD : 0 < D) (B : ℤ) :
    ∀ᶠ k in atTop, ∀ n ∈ I k, 0 < lin D B n := by
  filter_upwards [(tendsto_nat_floor_atTop.comp hX).eventually_gt_atTop B.natAbs,
    hX.eventually_ge_atTop 2] with k hk hx
  intro n hn
  change B.natAbs < ⌊X k⌋₊ at hk
  have hl := (scale_nat hx (hI k) hn).1
  have he := Nat.le_mul_of_pos_left n hD
  unfold lin
  rw [← Nat.cast_mul]
  omega

/-- A single fixed envelope works for all intermediate integers of the
image span, whether or not they lie on the original progression. -/
theorem grid_range {X : ℕ → ℝ} {I : ℕ → Finset ℕ}
    (hX : Tendsto X atTop atTop) (hI : ∀ k, InScale (X k) (I k))
    (hD : 0 < D) (B : ℤ) (h : Fin s → ℤ) :
    ∃ C : ℕ, (∀ j, (h j).natAbs ≤ C) ∧
      ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (leftCut D B (I k)) (rightCut D B (I k)) := by
  let K := univ.sup (fun j => (h j).natAbs)
  have hk (j) : (h j).natAbs ≤ K := le_sup (f:=fun j => (h j).natAbs) (mem_univ j)
  refine ⟨3*D+(B.natAbs+K),fun j => by have := hk j; omega,?_⟩
  filter_upwards [(tendsto_nat_floor_atTop.comp hX).eventually_gt_atTop (B.natAbs+K),
    hX.eventually_ge_atTop 2] with k hl hx
  change B.natAbs+K < ⌊X k⌋₊ at hl
  intro x hy
  obtain ⟨u,hu,v,hv,hu',hv'⟩ := span_ends (D:=D) (B:=B) (I:=I k) hy
  have hu₁ := (scale_nat hx (hI k) hu).1
  have hv₂ := (scale_nat hx (hI k) hv).2
  have h₁ := Nat.le_mul_of_pos_left u hD
  have h₂ : D*v ≤ 3*D*⌊X k⌋₊ :=
    (Nat.mul_le_mul_left _ hv₂).trans_eq (by ring)
  have h₃ := Nat.le_mul_of_pos_right (B.natAbs+K) (show 0 < ⌊X k⌋₊ by omega)
  unfold lin at hu' hv'
  rw [← Nat.cast_mul] at hu' hv'
  rw [add_mul]
  refine ⟨by omega,fun j => ?_⟩
  have := hk j
  unfold translateN
  omega

end
end ShiftAffine
end

-- AffineElliott.Sampling
/-! # Proposition 2.2 for arbitrary positive slopes and integral offsets -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {s D a₀ m₀ M : ℕ} {a m : Fin s → ℕ} {b₀ : ℤ} {b : Fin s → ℤ}

/-- Unnormalized correlation with a distinguished first site. -/
def anchoredSum (a₀ : ℕ) (b₀ : ℤ) (a : Fin s → ℕ) (b : Fin s → ℤ)
    (f : ℕ → ℂ) (F : Fin s → ℕ → ℂ) (w : ℕ → ℂ) (I : Finset ℕ) :=
  ∑ n ∈ I, w n * f (lin a₀ b₀ n) * ∏ j, F j (lin (a j) (b j) n)

theorem clear_sum {I : Finset ℕ} {w f ω : ℕ → ℂ} {F ψ : Fin s → ℕ → ℂ}
    (hD : 0 < D) (hm₀ : 0 < m₀) (hc : m₀*a₀ = D) (hd : ∀ j, m j * a j = D)
    (hw : Weight M w) (hI : Set.OrdConnected (I:Set ℕ))
    (hp : ∀ n ∈ I, 0 < lin a₀ b₀ n) (hp' : ∀ j, ∀ n ∈ I, 0 < lin (a j) (b j) n)
    (he : ∀ n, 0 < n → f (m₀*n) = ω m₀ * f n)
    (he' : ∀ j n, 0 < n → F j (m j*n) = ψ j (m j) * F j n) :
    (∑ x ∈ progressionSpan D (m₀*b₀) I,
      shiftEntry (fun j => (m j:ℤ)*b j-m₀*b₀) f F (progressionWeight D (m₀*b₀) M w) x) =
      (ω m₀ * ∏ j, ψ j (m j)) * anchoredSum a₀ b₀ a b f F w I := by
  have ht (n) (hn : n ∈ I) : 0 < lin D (m₀*b₀) n := by
    rw [lin_clear hc (hp n hn)]
    exact Nat.mul_pos hm₀ (hp n hn)
  let g := fun x => f x * ∏ j, F j (translateN ((m j:ℤ)*b j-m₀*b₀) x)
  unfold anchoredSum shiftEntry
  simp_rw [mul_assoc (progressionWeight _ _ _ _ _)]
  rw [progression_sum hD hw ht hI g, mul_sum]
  apply sum_congr rfl
  intro n hn
  have h₁ (j) := translate_clear (hd j) (hp' j n hn) (ht n hn)
  have h₂ (j) := he' j _ (hp' j n hn)
  unfold g
  simp_rw [h₁,lin_clear hc (hp n hn),he _ (hp n hn),h₂,prod_mul_distrib]
  ring

/-- Proposition 2.2. The conclusion holds along every sequence of
scales tending to infinity. Only nonnegative shifts and prefixes of
the mixed moment hypothesis are used. The other roots may coincide
with each other, and the periodic weight may vary with the scale. -/
theorem distinguished_sampling
    (h₀ : 0 < a₀) (ha : ∀ j, 0 < a j) (hsep : ∀ j, (a₀:ℤ)*b j ≠ a j*b₀)
    {X : ℕ → ℝ} {I : ℕ → Finset ℕ} (hX : Tendsto X atTop atTop)
    (hI : ∀ k, InScale (X k) (I k))
    {w f ω : ℕ → ℕ → ℂ} {F ψ : ℕ → Fin s → ℕ → ℂ}
    (hM : 0 < M) (hw : ∀ k, Weight M (w k)) (hf : ∀ k n, ‖f k n‖ ≤ 1)
    (hm : PrefixMoments X f) (he : FixedDilations f ω)
    (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j)) :
    Tendsto (fun k => anchoredSum a₀ b₀ a b (f k) (F k) (w k) (I k) / (X k:ℂ))
      atTop (𝓝 0) := by
  obtain ⟨D,m₀,m,hD,hm₀,hm',hc,hd⟩ := common_slopes h₀ ha
  let B := (m₀:ℤ)*b₀
  let h := fun j => (m j:ℤ)*b j-B
  have hn (j) : h j ≠ 0 := cleared_nonzero hD hc hd hsep j
  obtain ⟨C,hC,hr⟩ := grid_range hX hI hD B h
  let W := fun k => progressionWeight D B M (w k)
  have hW (k) : Weight (D*M) (W k) := progression_weight hD B (hw k)
  have hmain := shifted_sampling hX hf hm (Nat.mul_pos hD hM) hW he hF he' hn hC hr
  have h₁ : ∀ᶠ k in atTop, ∀ j, ∀ n ∈ I k, 0 < lin (a j) (b j) n :=
    eventually_all.mpr fun j => scale_positive hX hI (ha j) (b j)
  have h₂ : ∀ᶠ k in atTop, ∀ j, ‖ψ k j (m j)‖ = 1 ∧
      ∀ n, 0 < n → F k j (m j*n) = ψ k j (m j) * F k j n :=
    eventually_all.mpr fun j => he' j (m j) (hm' j)
  apply negligible_limit hX
  intro ε hε
  filter_upwards [hmain ε hε,scale_positive hX hI h₀ b₀,h₁,he m₀ hm₀,h₂]
    with k hk hp hp' hd₀ hd'
  have hv := clear_sum hD hm₀ hc hd (hw k) (hI k).1 hp hp'
    (ω:=ω k) (ψ:=ψ k) (f:=f k) (F:=F k) hd₀.2 (fun j => (hd' j).2)
  change ‖∑ x ∈ progressionSpan D B (I k), shiftEntry h (f k) (F k) (W k) x‖ ≤ _ at hk
  unfold h W B at hk
  rw [hv,norm_mul,norm_mul,hd₀.1,norm_prod] at hk
  simpa only [fun j => (hd' j).1,prod_const_one,one_mul] using hk

end
end ShiftAffine
end

-- AffineElliott.ClassDilation
/-! # Removal of a common divisor from an array initialSegment -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {X : ℕ → ℝ} {F G : ℕ → ℂ} {K : ℝ} {f ω : ℕ → ℕ → ℂ}
    {p q a : ℕ} {r x : ℝ}

theorem negligible.congr (h : negligible X F) (he : ∀ᶠ i in atTop, F i = G i) :
    negligible X G := by
  intro ε hε
  filter_upwards [h ε hε,he] with i hi hi'
  rwa [← hi']

theorem negligible.mul_bound (h : negligible X F)
    (hg : ∀ᶠ i in atTop, ‖G i‖ ≤ K) :
    negligible X (fun i => G i * F i) := by
  intro ε hε
  filter_upwards [h (ε/(|K|+1)) (by positivity),hg] with i hi hg'
  rw [norm_mul]
  refine (mul_le_mul (hg'.trans ((le_abs_self _).trans (by linarith))) hi (norm_nonneg _)
    (by positivity : 0 ≤ |K|+1)).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : |K|+1 ≠ 0)]

theorem negligible.scale (h : negligible X F) (c : ℂ) :
    negligible X (fun i => c * F i) :=
  h.mul_bound (K:=‖c‖) (G:=fun _ => c) (Eventually.of_forall fun _ => le_rfl)

theorem negligible.sub (h : negligible X F) (hg : negligible X G) :
    negligible X (fun i => F i - G i) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using negligible_add h (hg.scale (-1))

theorem negligible_of_bound (hX : Tendsto X atTop atTop)
    (h : ∀ᶠ i in atTop, ‖F i‖ ≤ K) : negligible X F := by
  intro ε hε
  filter_upwards [hX.eventually_ge_atTop (K/ε),h] with i hi h'
  exact h'.trans (by linarith [(div_le_iff₀ hε).mp hi])

def classSum (g : ℕ → ℂ) (x : ℝ) (q a : ℕ) :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊ with n % q = a, g n

def ClassPrefixes (X : ℕ → ℝ) (f : ℕ → ℕ → ℂ) :=
  ∀ q : ℕ, 0 < q → ∀ a < q, ∀ r : ℝ, 0 < r →
    negligible X (fun i => classSum (f i) (r*X i) q a)

theorem classSum_mul {g : ℕ → ℂ} {c : ℂ}
    (hp : 0 < p) (hg : ∀ n, 0 < n → g (p*n) = c*g n)
    (hx : 0 < x) (hr : 0 < r) (q a : ℕ) :
    classSum g (r*x) (p*q) (p*a) = c * classSum g (r/p*x) q a := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hm (m : ℕ) : p*m ≤ ⌊r*x⌋₊ ↔ m ≤ ⌊r/p*x⌋₊ := by
    rw [Nat.le_floor_iff (by positivity),Nat.le_floor_iff (by positivity),Nat.cast_mul,
      div_mul_eq_mul_div,le_div_iff₀ hp',mul_comm (p:ℝ)]
  unfold classSum
  rw [mul_sum]
  symm
  refine sum_bij (fun m _ => p*m) ?_ (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e) ?_ ?_
  · intro m hm'
    obtain ⟨h,e⟩ := mem_filter.mp hm'
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos hp hl,(hm m).mpr hu⟩,by rw [Nat.mul_mod_mul_left,e]⟩
  · intro n hn
    obtain ⟨h,e⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    have hd : p ∣ n := (Nat.dvd_mod_iff (dvd_mul_right p q)).mp (e ▸ dvd_mul_right p a)
    obtain ⟨m,rfl⟩ := hd
    rw [Nat.mul_mod_mul_left] at e
    exact ⟨m,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hl,(hm m).mp hu⟩,
      Nat.eq_of_mul_eq_mul_left hp e⟩,rfl⟩
  exact fun m hm' => (hg m (mem_Ioc.mp (mem_filter.mp hm').1).1).symm

theorem nonunit_classes (hX : Tendsto X atTop atTop) (hd : FixedDilations f ω)
    (hq : 0 < q)
    (ih : ∀ b < q, 0 < b → ∀ c < b, ∀ r : ℝ, 0 < r →
      negligible X (fun i => classSum (f i) (r*X i) b c))
    (ha : a < q) (hc : ¬ a.Coprime q) (hr : 0 < r) :
    negligible X (fun i => classSum (f i) (r*X i) q a) := by
  obtain ⟨p,hp,⟨c,rfl⟩,⟨b,rfl⟩⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hb : 0 < b := Nat.pos_of_mul_pos_left hq
  have hl : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hb
  have h := ih b hl hb c (lt_of_mul_lt_mul_left' ha) (r/p) (by have := hp.pos; positivity)
  have h' := hd p hp.pos
  apply (h.mul_bound (G:=fun i => ω i p) (K:=1) (h'.mono fun _ e => e.1.le)).congr
  filter_upwards [h',hX.eventually_gt_atTop 0] with i he hx
  exact (classSum_mul hp.pos he.2 hx hr b c).symm

end
end ShiftAffine
end

-- AffineElliott.ClassCharacters
/-! # Fixed arithmetic progressions by dilation and character orthogonality -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {X : ℕ → ℝ} {f ω : ℕ → ℕ → ℂ} {q a : ℕ} {r : ℝ}

theorem principal_split (hq : 0 < q) (g : ℕ → ℂ) (x : ℝ) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, g n) -
      (∑ a ∈ range q with ¬ a.Coprime q, classSum g x q a) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, g n * (1:DirichletCharacter ℂ q) n := by
  have hm : ∀ n ∈ Ioc 0 ⌊x⌋₊, n % q ∈ range q := fun n _ => mem_range.mpr (Nat.mod_lt n hq)
  rw [sub_eq_iff_eq_add,← sum_fiberwise_of_maps_to hm g,
    ← sum_fiberwise_of_maps_to hm (fun n => g n * (1:DirichletCharacter ℂ q) n),
    sum_filter (s:=range q),← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases hc : a.Coprime q
  · rw [ite_eq_right (not_not.mpr hc),add_zero]
    refine sum_congr rfl fun n hn => ?_
    have he : n.Coprime q := by
      simpa only [Nat.Coprime,Nat.gcd_comm n q,Nat.gcd_rec q n,(mem_filter.mp hn).2] using hc
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr he),mul_one]
  rw [ite_eq_left hc]
  have hz : ∑ n ∈ Ioc 0 ⌊x⌋₊ with n % q = a, g n * (1:DirichletCharacter ℂ q) n = 0 := by
    apply sum_eq_zero
    intro n hn
    have he : ¬ n.Coprime q := by
      simpa only [Nat.Coprime,Nat.gcd_comm n q,Nat.gcd_rec q n,(mem_filter.mp hn).2] using hc
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp he),mul_zero]
  rw [hz,zero_add]
  rfl

theorem character_filter [NeZero q] (ha : a < q) (hc : a.Coprime q) (g : ℕ → ℂ) (x : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a:ZMod q)⁻¹ *
      ∑ n ∈ Ioc 0 ⌊x⌋₊, g n * χ n) = (q.totient:ℂ) * classSum g x q a := by
  simp_rw [mul_sum]
  rw [sum_comm,classSum,sum_filter,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [mul_left_comm _ (g n),← mul_sum]
  simp only [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime _ _).mpr hc),
    ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha]
  by_cases h : n % q = a
  · rw [ite_eq_left h.symm,ite_eq_left h,mul_comm]
  rw [ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero,mul_zero]

/-- All nonunit classes are settled at smaller moduli. This also
supplies the principal character, by subtracting just those classes. -/
theorem class_prefixes (hX : Tendsto X atTop atTop) (hd : FixedDilations f ω)
    (hu : ∀ r : ℝ, 0 < r → negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, f i n))
    (ht : ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ r : ℝ, 0 < r →
      negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, f i n * χ n)) :
    ClassPrefixes X f := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq a ha r hr
    let _ : NeZero q := ⟨hq.ne'⟩
    by_cases hc : a.Coprime q
    · have hh (χ : DirichletCharacter ℂ q) :
          negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, f i n * χ n) := by
        by_cases he : χ = 1
        · subst χ
          have hz := negligible_sum hX ((range q).filter (fun b => ¬ b.Coprime q))
            (fun b i => classSum (f i) (r*X i) q b) (fun b hb =>
              nonunit_classes hX hd hq ih (mem_range.mp (mem_filter.mp hb).1) (mem_filter.mp hb).2 hr)
          exact ((hu r hr).sub hz).congr (Eventually.of_forall fun i => principal_split hq _ _)
        exact ht q hq χ he r hr
      have hg := negligible_sum hX univ (fun (χ : DirichletCharacter ℂ q) i =>
        χ (a:ZMod q)⁻¹ * ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, f i n * χ n) (fun χ _ => (hh χ).scale _)
      apply (hg.scale (q.totient:ℂ)⁻¹).congr
      refine Eventually.of_forall fun i => ?_
      rw [character_filter ha hc,inv_mul_cancel_left₀ (by exact_mod_cast (Nat.totient_pos.mpr hq).ne')]
    exact nonunit_classes hX hd hq ih ha hc hr

end
end ShiftAffine
end
