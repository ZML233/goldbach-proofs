import Mathlib
import Conjectures.Erdos.P436.A06WideSeparation
import Conjectures.Erdos.P436.C25Divisors

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- AffineElliott.DivisorBudget
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla.Law

def divMass (A : Finset ℕ) := Chowla.Divisors.mass A

def multiplicityAt (A : Finset ℕ) (v : ℕ) := Chowla.Divisors.w A v

def atypical (A : Finset ℕ) (U V : ℝ) (v : ℕ) :=
  if U ≤ multiplicityAt A v ∧ multiplicityAt A v ≤ V then 0 else multiplicityAt A v

theorem multiplicity_nonneg (A : Finset ℕ) (v : ℕ) : 0 ≤ multiplicityAt A v :=
  Chowla.Divisors.w_nonneg _ _

theorem atypical_nonneg (A : Finset ℕ) (U V : ℝ) (v : ℕ) : 0 ≤ atypical A U V v := by
  unfold atypical
  split
  · exact le_rfl
  · exact multiplicity_nonneg _ _

theorem multiplicity_sum (A : Finset ℕ) (v : ℕ) :
    multiplicityAt A v = ∑ d ∈ A, if d ∣ v then (1:ℝ) else 0 :=
  Chowla.Divisors.w_nat _ _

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
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < N)).mp he').le

def DivisorSupply (A : Finset ℕ) (Q : ℕ) (U V η : ℝ) :=
  (∀ d ∈ A, Q ≤ d ∧ d < 2*Q) ∧ 0 < divMass A ∧
    ∀ b : ℕ, 0 < b → ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ioc 0 (b*N), multiplicityAt A n) ≤ 2 * (b * divMass A) * N ∧
      (∑ n ∈ Ioc 0 (b*N), atypical A U V n) ≤ 2 * (η * b * divMass A) * N

theorem divMass_count {A : Finset ℕ} {Q : ℕ} (hq : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) : Q * divMass A ≤ (#A:ℝ) := by
  unfold divMass Chowla.Divisors.mass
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
  obtain ⟨c,hc,h⟩ := Chowla.Divisors.families ∅ 1 (by simp) one_pos
  refine ⟨c,hc,fun γ hγ hc' η hη => ?_⟩
  filter_upwards [h γ hγ hc' η hη,eventually_gt_atTop 0] with Q hQ hq
  obtain ⟨A,hA,_,hμ,_,_,hW⟩ := hQ
  have hμ' : 0 < divMass A := hμ
  refine ⟨A,hA,hμ',?_⟩
  intro b hb
  let U := exp ((c-γ)*log (log Q)^2)
  let V := exp ((c+γ)*log (log Q)^2)
  have he (n : ℕ) : atypical A U V n =
      (Chowla.Divisors.w A n / divMass A - Chowla.Divisors.W A U V n) * divMass A := by
    unfold atypical multiplicityAt divMass Chowla.Divisors.W
    split <;> simp [hμ.ne']
  have hw : Bdd (fun _ n => multiplicityAt A n) := Chowla.Divisors.bdd_w A Nat.cast
  have ht : Bdd (fun _ n => atypical A U V n) := by
    refine ⟨A.card,fun _ n => ?_⟩
    rw [abs_of_nonneg (atypical_nonneg _ _ _ _)]
    unfold atypical
    split
    · positivity
    · exact Chowla.Divisors.w_le_card _ _
  have h₁ := raw_to_budget (b:=b) hw (show 0 < (b:ℝ) * divMass A by positivity)
    (fun u => (Chowla.Divisors.I_w u b A (fun d hd => hq.trans_le (hA d hd).1)).le)
  have h₂ := raw_to_budget (b:=b) ht (show 0 < η*b*divMass A by positivity) (fun u => by
    let f := fun n : ℕ => Chowla.Divisors.w A n / divMass A - Chowla.Divisors.W A U V n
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
end AffineElliott
end

-- AffineElliott.Sites
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def translateN (h : ℤ) (n : ℕ) := ((n:ℤ)+h).toNat

def radius (C Q : ℕ) := (2*C+1)*Q

abbrev Letter (s C Q : ℕ) :=
  Fin s × ↥(Icc (-(radius C Q:ℤ)) (radius C Q:ℤ))

variable {s C Q i d e : ℕ} {h : Fin s → ℤ}

theorem letter_count (s C : ℕ) (hQ : 0 < Q) :
    Fintype.card (Letter s C Q) ≤ s * (4*C+3) * Q := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Int.card_Icc,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have he : (4*C+3)*Q = 2*radius C Q + Q := by unfold radius; ring
  omega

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

def sites (h : Fin s → ℤ) (C Q i d : ℕ) : Finset (Letter s C Q) :=
  univ.image (site h C Q i d)

theorem sites_card (h : Fin s → ℤ) (C Q i d : ℕ) : #(sites h C Q i d) = s := by
  rw [sites,card_image_of_injective _ (site_inj _ _ _ _ _),card_univ,Fintype.card_fin]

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
end AffineElliott
end

-- AffineElliott.QueryList
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def admissibleCount (A : Finset ℕ) (U V : ℝ) (n : ℕ) :=
  U ≤ multiplicityAt A n ∧ multiplicityAt A n ≤ V

def queries (A : Finset ℕ) (U V : ℝ) (l r x i : ℕ) :=
  A.filter (fun d => d ∣ x+i ∧ (x+i)/d ∈ Ioc l r ∧ admissibleCount A U V (x+i))

def queryPeriod (Q M : ℕ) := (2*Q).factorial * M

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
  Chowla.Divisors.w_modEq hQ hA ((he.of_dvd (dvd_mul_right _ _)).add_right i)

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
end AffineElliott
end

-- AffineElliott.Decode
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {s C Q M l r x i d : ℕ} {U V : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}
    {w f : ℕ → ℂ} {F : Fin s → ℕ → ℂ}

def shiftEntry (h : Fin s → ℤ) (f : ℕ → ℂ) (F : Fin s → ℕ → ℂ)
    (w : ℕ → ℂ) (n : ℕ) := w n * f n * ∏ j, F j (translateN (h j) n)

theorem shift_bound (h : Fin s → ℤ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hF : ∀ j n, ‖F j n‖ ≤ 1) (hw : Weight M w) (n : ℕ) :
    ‖shiftEntry h f F w n‖ ≤ 1 := by
  rw [shiftEntry,norm_mul,norm_mul,norm_prod]
  have he := (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans (hf n)
  exact (mul_le_of_le_one_left (by positivity) he).trans
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hF j _))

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

def fullCount (h : Fin s → ℤ) (A : Finset ℕ) (U V : ℝ) (d n : ℕ) :=
  admissibleCount A U V (d*n) ∧
    ∀ j, admissibleCount A U V (d * translateN (h j) n)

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
end AffineElliott
end

-- AffineElliott.Extraction
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {s C Q M N l r i d : ℕ} {U V : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}
    {w f ω : ℕ → ℂ} {F ψ : Fin s → ℕ → ℂ}

def SampleRange (h : Fin s → ℤ) (C N l r : ℕ) :=
  ∀ n ∈ Ioc l r, (1 ≤ n ∧ n ≤ C*N) ∧
    ∀ j, 1 ≤ translateN (h j) n ∧ translateN (h j) n ≤ C*N

def ExactAt (A : Finset ℕ) (f ω : ℕ → ℂ) :=
  ∀ d ∈ A, ‖ω d‖ = 1 ∧ ∀ n, 0 < n → f (d*n) = ω d * f n

def sampleWidth (C Q : ℕ) := 2*C*Q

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
end AffineElliott
end

-- AffineElliott.SampleMass
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {s C Q N l r : ℕ} {U V : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}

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
end AffineElliott
end

-- AffineElliott.SampleLoss
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {s C Q N l r : ℕ} {U V : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}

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
end AffineElliott
end

-- AffineElliott.Center
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {x X y V t : ℝ} {B f g : ℕ → ℂ}

def center (X : ℝ) (g : ℕ → ℂ) (n : ℕ) := g n - tmean 0 X g * 1

theorem mean_center (X x t : ℝ) (g : ℕ → ℂ) :
    tmean t x (center X g) = tmean t x g - tmean 0 X g * tmean t x (fun _ => 1) :=
  tmean_sub t x _ g (fun _ => 1)

theorem center_bound (t : ℝ) (hx : 0 < x) (hX : 0 < X)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) : ‖tmean t x (center X g)‖ ≤ 2 := by
  rw [mean_center]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (tmean_bound _ hx hg) ((mul_le_of_le_one_left (norm_nonneg _)
    (tmean_bound _ hX hg)).trans (tmean_bound _ hx (fun _ _ => norm_one.le)))).trans_eq (by norm_num)

theorem wave_approx (hv : 2 ≤ V) (hx : 0 < x) (hL : 2*V^60 ≤ log x)
    (hly : V^120 ≤ log y) (ht : (3+|t| * log x)*log y ≤ exp (V^60)) :
    ‖tmean t x (fun _ => 1) - waveAverage t x‖ ≤ 1/V^24 := by
  have hv₁ : 1 ≤ V := by linarith
  have hv₀ := zero_lt_one.trans_le hv₁
  have h₁ := one_le_pow₀ hv₁ (n:=60)
  have h₂ := (one_le_pow₀ hv₁ (n:=120)).trans hly
  have hx' : 0 ≤ log x := by linarith
  have h₃ : 3+|t| * log x ≤ exp (V^60) :=
    (le_mul_of_one_le_right (by positivity) h₂).trans ht
  have h₄ : V^24 ≤ exp (V^60) := (pow_le_pow_right₀ hv₁ (by decide : 24 ≤ 60)).trans
    (by linarith [add_one_le_exp (V^60)])
  apply (tmean_one _ ((log_nonneg_iff hx).mp hx')).trans
  rw [div_le_div_iff₀ hx (by positivity),one_mul]
  refine (mul_le_mul h₃ h₄ (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← le_log_iff_exp_le hx]
  linarith

theorem wave_approx_room (hv : 2 ≤ V) (hx : 0 < x) (hL : 4*V^60 ≤ log x)
    (hly : V^120 ≤ log y) (ht : CofactorRoom t x y (V^60) (V^25)) :
    ‖tmean t x (fun _ => 1) - waveAverage t x‖ ≤ 1/V^24 := by
  have hv₁ : 1 ≤ V := by linarith
  have hv₀ := zero_lt_one.trans_le hv₁
  have h₁ := one_le_pow₀ hv₁ (n:=60)
  have h₂ := (one_le_pow₀ hv₁ (n:=120)).trans hly
  have hx' : 1 ≤ log x := by linarith
  rcases ht with ht | ht
  · exact wave_approx hv hx (by linarith) hly ht
  have he : 1 ≤ V^60 + 2*V^25*log y := h₁.trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith)))
  have h₃ : 3+|t| ≤ exp (V^60) :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ 3+|t|) h₂).trans (le_trans
      (mul_le_mul_of_nonneg_right (add_le_add_right
        (le_mul_of_one_le_right (abs_nonneg t) he) _) (by linarith)) ht)
  have h₄ : V^24 ≤ exp (V^60) := (pow_le_pow_right₀ hv₁ (by decide : 24 ≤ 60)).trans
    (by linarith [add_one_le_exp (V^60)])
  have h₅ : log x ≤ exp (log x/2) := by
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ log x/4+1) (add_one_le_exp _) 2
    rw [sq (exp _),← exp_add,show log x/4+log x/4 = log x/2 by ring] at hh
    nlinarith [sq_nonneg (log x/4-1)]
  apply (tmean_one _ ((log_nonneg_iff hx).mp (by linarith))).trans
  rw [div_le_div_iff₀ hx (by positivity),one_mul]
  have h : 3+|t| *  log x ≤ exp (V^60)*exp (log x/2) :=
    (show 3+|t| * log x ≤ (3+|t|)*log x by linarith).trans
    (mul_le_mul h₃ h₅ (by linarith) (exp_pos _).le)
  refine (mul_le_mul h h₄ (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,← le_log_iff_exp_le hx]
  linarith

theorem center_drift_room (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X)
    (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60) (ht : CofactorRoom t x y (V^60) (V^25))
    (hf : Phase f) (hm : MassBound f V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff f) (observe y B) g) :
    ‖tmean t x (center X g)‖ ≤ 85000/V^24 := by
  have hv₀ : 0 < V := by linarith
  have ha := middle_drift_room hv hX hL hy hly hx he ht hf hm hB hc
  have hb := wave_approx_room hv hx (by linarith [log_margin hv hL,(abs_le.mp he).1,pow_nonneg hv₀.le 60]) hly ht
  rw [mean_center,mul_comm (tmean 0 X g)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (waveAverage t x * tmean 0 X g) _).trans ?_
  rw [← sub_mul,norm_mul,norm_sub_rev (waveAverage t x)]
  have he' := (mul_le_of_le_one_right (norm_nonneg _) (tmean_bound 0 hX hg)).trans hb
  refine (add_le_add ha he').trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem center_drift (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X)
    (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60) (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hf : Phase f) (hm : MassBound f V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff f) (observe y B) g) :
    ‖tmean t x (center X g)‖ ≤ 85000/V^24 :=
  center_drift_room hv hX hL hy hly hx he (Or.inl ht) hf hm hB hg hc

end
end AffineElliott
end

-- AffineElliott.LowDrift
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {x X y z V t : ℝ} {B f g h w : ℕ → ℂ}

theorem low_transfer (hv : 2 ≤ V) (hx : 0 < x) (hX : 0 < X) (hz : 1 ≤ z) (hz' : log z ≤ V^40)
    (hf : Phase f) (hm : MassBound f V) (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff f) (center X g) w)
    (he : ∀ d : ℕ, 0 < d → log d ≤ V^60/2 →
      ‖tmean t (x/d) (center X g)‖ ≤ 85000/V^24) :
    ‖tmean t x w‖ ≤ 86000/V^19 := by
  have hv₁ : 1 ≤ V := by linarith
  have hv₀ := zero_lt_one.trans_le hv₁
  let S := Ioc 0 ⌊x⌋₊
  let T := S.filter (fun d : ℕ => log d ≤ V^60/2)
  let F := outerTerm (diffCoeff f) (center X g) t x
  have a : ∑ d ∈ T, ‖F d‖ ≤ 85000/V^19 := by
    have h₁ : ∑ d ∈ T, ‖diffCoeff f d‖/d ≤ V :=
      (sum_le_sum_of_subset_of_nonneg (show T ⊆ S from filter_subset _ _)
        (fun d _ _ => by positivity)).trans (hm _)
    calc
      _ ≤ (∑ d ∈ T, ‖diffCoeff f d‖/d) * (85000/V^24) := by
        rw [sum_mul]
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd,hl⟩ := mem_filter.mp hd
        have hp := (mem_Ioc.mp hd).1
        unfold F
        rw [outer_norm _ _ _ _ hp]
        exact mul_le_mul_of_nonneg_left (he d hp hl) (by positivity)
      _ ≤ V * (85000 / V^24) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = 85000/V^23 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hv₁ (by decide))
  have b : ∑ d ∈ S \ T, ‖F d‖ ≤ 32/V^19 := by
    have h₁ : ∀ d ∈ S \ T, d ∈ Ioc 0 ⌊x⌋₊ ∧ V^60/2 ≤ log d := by
      intro d hd
      obtain ⟨hd,ht⟩ := mem_sdiff.mp hd
      exact ⟨hd,le_of_not_gt fun h => ht (mem_filter.mpr ⟨hd,h.le⟩)⟩
    have h₂ := diff_tail hf hm hz hs (by positivity) h₁
    calc
      _ ≤ (∑ d ∈ S \ T, ‖diffCoeff f d‖/d) * 2 := by
        rw [sum_mul]
        refine sum_le_sum fun d hd => ?_
        have hp := (mem_Ioc.mp (h₁ d hd).1).1
        unfold F
        rw [outer_norm _ _ _ _ hp]
        exact mul_le_mul_of_nonneg_left (center_bound t (by positivity) hX hg) (by positivity)
      _ ≤ V * (8 * V^40) / (V^60/2) * 2 := by
        apply le_trans (mul_le_mul_of_nonneg_right h₂ (by norm_num))
        gcongr
      _ = _ := by field_simp; ring
  rw [tmean_convolution t hx hc]
  apply (norm_sum_le _ _).trans
  change (∑ d ∈ S, ‖F d‖) ≤ _
  rw [sum_sdiff_eq_sub (show T ⊆ S from filter_subset _ _)] at b
  apply ((sub_le_iff_le_add.mp b).trans (add_le_add_right a _)).trans
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem residual_drift_room (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X) (hz : 1 ≤ z)
    (hz' : log z ≤ V^40) (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60/2) (ht : CofactorRoom t x y (V^60) (V^25))
    (hf : Phase f) (hm : MassBound f V) (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1)
    (hh : Phase h) (hhm : MassBound h V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff h) (observe y B) g)
    (hw : Convolves (diffCoeff f) (center X g) w) :
    ‖tmean t x w‖ ≤ 86000/V^19 := by
  apply low_transfer hv hx hX hz hz' hf hm hs hg hw
  intro d hd hl
  have hp : (0:ℝ) < d := by positivity
  refine center_drift_room hv hX hL hy hly (by positivity) ?_ ?_ hh hhm hB hg hc
  · rw [log_div hx.ne' hp.ne',abs_le]
    rw [abs_le] at he
    have hd' : 0 ≤ log d := log_nonneg (by exact_mod_cast hd)
    constructor <;> linarith
  · exact ht.shrink hy (by positivity) (div_le_self hx.le (by exact_mod_cast hd))

theorem residual_drift (hv : 2 ≤ V) (hX : 0 < X) (hL : V^120 ≤ log X) (hz : 1 ≤ z)
    (hz' : log z ≤ V^40) (hy : 1 ≤ y) (hly : V^120 ≤ log y) (hx : 0 < x)
    (he : |log x-log X| ≤ V^60/2) (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hf : Phase f) (hm : MassBound f V) (hs : ∀ p : ℕ, p.Prime → z < p → f p = 1)
    (hh : Phase h) (hhm : MassBound h V) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (hc : Convolves (diffCoeff h) (observe y B) g)
    (hw : Convolves (diffCoeff f) (center X g) w) :
    ‖tmean t x w‖ ≤ 86000/V^19 :=
  residual_drift_room hv hX hL hz hz' hy hly hx he (Or.inl ht) hf hm hs hh hhm hB hg hc hw

end
end AffineElliott
end

-- AffineElliott.UnitMask
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {b : ℕ} {x X y V t z : ℝ} {f w : ℕ → ℂ}

def unitsOnly (b : ℕ) (w : ℕ → ℂ) (n : ℕ) : ℂ := if n.Coprime b then w n else 0

def maskCoeff (b : ℕ) (f : ℕ → ℂ) (d : ℕ) : ℂ := if d ∣ b then muC d * f d else 0

theorem mask_convolution (b : ℕ) (hw : ∀ d, d ∣ b → 0 < d →
    ∀ m, 0 < m → w (d*m) = f d * w m) :
    Convolves (maskCoeff b f) w (unitsOnly b w) := by
  intro n hn
  have e : n.divisors.filter (fun d => d ∣ b) = (n.gcd b).divisors := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hn.ne',(Nat.gcd_pos_of_pos_left b hn).ne']
  simp only [unitsOnly,Nat.Coprime]
  conv => lhs; rw [← one_mul (w n),← zero_mul (w n),← ite_mul,← mu_sum,← e,sum_mul,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  have h := Nat.pos_of_mem_divisors hd
  have hr := (Nat.mem_divisors.mp hd).1
  have h' := Nat.div_pos (Nat.le_of_dvd hn hr) h
  by_cases he : d ∣ b
  · have hs := hw d he h _ h'
    rw [Nat.mul_div_cancel' hr] at hs
    simp only [maskCoeff,he,ite_true,mul_assoc,← hs]
  simp [maskCoeff,he]

theorem mask_bound {ε : ℝ} (hb : 0 < b) (hx : 0 < x) (hε : 0 ≤ ε)
    (hf : ∀ d, 0 < d → ‖f d‖ ≤ 1)
    (hw : ∀ d, d ∣ b → 0 < d → ∀ m, 0 < m → w (d*m) = f d * w m)
    (ht : ∀ d : ℕ, 0 < d → d ≤ b → ‖tmean t (x/d) w‖ ≤ ε) :
    ‖tmean t x (unitsOnly b w)‖ ≤ (1+log b)*ε := by
  rw [tmean_convolution t hx (mask_convolution b hw)]
  apply (norm_sum_le _ _).trans
  change ∑ d ∈ Ioc 0 ⌊x⌋₊, ‖outerTerm (maskCoeff b f) w t x d‖ ≤ _
  let S := (Ioc 0 ⌊x⌋₊).filter fun d => d ≤ b
  calc
    _ ≤ ∑ d ∈ S, 1/(d:ℝ)*ε := by
      unfold S
      rw [sum_filter]
      refine sum_le_sum fun d hd => ?_
      have h := (mem_Ioc.mp hd).1
      rw [outer_norm _ _ _ _ h]
      by_cases he : d ∣ b
      · have e := Nat.le_of_dvd hb he
        rw [ite_eq_left e,maskCoeff,ite_eq_left he,norm_mul]
        exact mul_le_mul (div_le_div_of_nonneg_right
          ((mul_le_of_le_one_right (norm_nonneg _) (hf d h)).trans (mu_norm _))
          (by positivity)) (ht d h e) (norm_nonneg _) (by positivity)
      simp only [maskCoeff,ite_eq_right he,norm_zero,zero_div,zero_mul]
      split <;> positivity
    _ ≤ (∑ d ∈ Ioc 0 b, 1/(d:ℝ)) * ε := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ => by positivity)) hε
      intro d hd
      obtain ⟨a,e⟩ := mem_filter.mp hd
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp a).1,e⟩
    _ ≤ _ := by rw [harmonic_prefix]; exact mul_le_mul_of_nonneg_right (harmonic_le_one_add_log _) hε

theorem mask_drift (hb : 0 < b) (hv : 2 ≤ V) (hb' : 1+log b ≤ V)
    (hx : 0 < x) (he : |log x-log X| ≤ V^60/4) (hy : 1 ≤ y)
    (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hf : Phase f) (hw : ∀ d, d ∣ b → 0 < d → ∀ m, 0 < m → w (d*m) = f d * w m)
    (h : ∀ u, 0 < u → |log u-log X| ≤ V^60/2 → (3+|t| * log u)*log y ≤ exp (V^60) →
      ‖tmean t u w‖ ≤ 86000/V^19) :
    ‖tmean t x (unitsOnly b w)‖ ≤ 86000/V^18 := by
  have hv₀ : 0 < V := by linarith
  refine (mask_bound hb hx (show 0 ≤ 86000/V^19 by positivity) hf.1.2.1 hw ?_).trans ?_
  · intro d hd hd'
    have hp : (0:ℝ) < d := by positivity
    refine h _ (by positivity) ?_ ?_
    · have h₁ := log_le_log hp (Nat.cast_le.mpr hd')
      have h₂ : 0 ≤ log d := log_nonneg (by exact_mod_cast hd)
      have h₃ : 4*V ≤ V^60 := by
        have hv₁ : 1 ≤ V := by linarith
        refine le_trans ?_ (pow_le_pow_right₀ hv₁ (show 3 ≤ 60 by decide))
        rw [pow_succ]
        have hsq : (4:ℝ) ≤ V^2 := by nlinarith only [hv]
        exact mul_le_mul_of_nonneg_right hsq hv₀.le
      rw [log_div hx.ne' hp.ne',abs_le]
      rw [abs_le] at he
      constructor <;> linarith
    · have hy' := log_nonneg hy
      apply le_trans _ ht
      gcongr
      exact div_le_self hx.le (by exact_mod_cast hd)
  exact (mul_le_mul_of_nonneg_right hb' (by positivity)).trans_eq (by field_simp)

end
end AffineElliott
end
