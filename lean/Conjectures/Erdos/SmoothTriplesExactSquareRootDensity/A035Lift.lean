import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A019Clusters

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Lift.Denominator
/-! # Bounding the largest rational denominator on the last graph -/

noncomputable section

namespace ArrayChowla.Lift

open Finset

variable {α : Type*} {d b : ℕ} {a : α → ℚ} {V : Finset α}
  {E : Edges α} {P : Finset ℕ} {R A t η Q : ℝ}

/-- Number of labelled edges, cast to the reals for the density estimates. -/
noncomputable def countEdges (E : Edges α) (S T : Finset α) : ℝ :=
  ((∑ x ∈ S, ∑ y ∈ T, (E x y).card : ℕ) : ℝ)

theorem count_rows [DecidableEq α] (E : Edges α) (S T : Finset α) :
    countEdges E S T = ∑ x ∈ S, ((row E T x).card : ℝ) := by
  simp only [countEdges, Nat.cast_sum, row_card]

/-- The upper bound used for the rational part of the last graph.
The constants in this formulation already absorb the local multiplicity
of the positions and an upper bound for the mass of the ambient vertex set. -/
def TwistedMix (E : Edges α) (V : Finset α) (P : Finset ℕ) (d : ℕ)
    (R η A : ℝ) : Prop :=
  ∀ b : ℕ, 0 < b → (b : ℝ) ≤ R → ∀ S ⊆ V, ∀ (f : α → ZMod b) (E' : Edges α),
    (∀ i ∈ S, IsUnit (f i)) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ ⦃p q : ℕ⦄, (p,q) ∈ E' x y →
      (p,q) ∈ E x y ∧ p.Coprime b ∧ q.Coprime b ∧
      f y * (p : ZMod b)^d = f x * (q : ZMod b)^d) →
    countEdges E' S S ≤ (η + A / Real.sqrt b) * S.card * (P.card : ℝ)^2

def clean (E : Edges α) (b : ℕ) : Edges α :=
  fun x y => (E x y).filter (fun z => z.1.Coprime b ∧ z.2.Coprime b)

@[simp] theorem mem_clean {x y : α} {p q : ℕ} :
    (p,q) ∈ clean E b x y ↔ (p,q) ∈ E x y ∧ p.Coprime b ∧ q.Coprime b := by
  simp [clean]

theorem few_factors (hb : 0 < b) : 2^b.primeFactors.card ≤ b := by
  calc
    2^b.primeFactors.card = ∏ _ ∈ b.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ b.primeFactors, p :=
      prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ b := Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd b)

/-- Delete both prime labels dividing b. Each surviving row loses at most
twice the number of prime factors of b times the size of the prime set. -/
theorem clean_cost [DecidableEq α] (hE : Labelling E P) (hb : 0 < b) (x : α) :
    (row E V x).card ≤ (row (clean E b) V x).card +
      (b.primeFactors.card + b.primeFactors.card) * P.card := by
  have sub : row (clean E b) V x ⊆ row E V x := by
    rintro ⟨y,p,q⟩ hz
    exact mem_row.mpr ⟨(mem_row.mp hz).1, (mem_clean.mp (mem_row.mp hz).2).1⟩
  rw [← card_sdiff_add_card_eq_card sub, Nat.add_comm]
  apply Nat.add_le_add_left
  have h := hE.delete_cost V x b.primeFactors b.primeFactors false
    (row E V x \ row (clean E b) V x) sdiff_subset
  simp only [Bool.toNat_false, Nat.add_zero] at h
  refine h ?_
  rintro ⟨y,p,q⟩ hz
  obtain ⟨he,hn⟩ := mem_sdiff.mp hz
  obtain ⟨hy,hxy⟩ := mem_row.mp he
  obtain ⟨hp,hq⟩ := hE.labels hxy
  have pp := hE.primes _ hp
  have pq := hE.primes _ hq
  by_cases hpb : p ∣ b
  · exact .inl (Nat.mem_primeFactors.mpr ⟨pp,hpb,hb.ne'⟩)
  by_cases hqb : q ∣ b
  · exact .inr (.inl (Nat.mem_primeFactors.mpr ⟨pq,hqb,hb.ne'⟩))
  exact (hn (mem_row.mpr ⟨hy, mem_clean.mpr ⟨hxy,pp.coprime_iff_not_dvd.mpr hpb,
    pq.coprime_iff_not_dvd.mpr hqb⟩⟩)).elim

/-- All maximal denominator vertices form a closed set for the cleaned edges. -/
theorem row_max [DecidableEq α] (he : ExactEdges E V a d) (hb : ∀ y ∈ V, (a y).den ≤ b)
    {x : α} (hx : x ∈ V) (hxb : (a x).den = b) :
    row (clean E b) (V.filter fun y => (a y).den = b) x = row (clean E b) V x := by
  ext ⟨y,p,q⟩
  rw [mem_row, mem_row, mem_filter, mem_clean]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hy, hxy, hp, hq⟩
    have hd := he.transfer hx hy hxy (by rw [hxb]; exact hq)
    rw [hxb] at hd
    exact ⟨⟨hy, le_antisymm (hb y hy) (Nat.le_of_dvd (a y).den_pos hd)⟩,hxy,hp,hq⟩

theorem ExactEdges.max_bound [DecidableEq α]
    (h : ExactEdges E V a d) (hE : Labelling E P)
    (hv : V.Nonempty) (hp : 0 < P.card) (ht : 0 < t)
    (hdeg : ∀ x ∈ V, t * (P.card : ℝ)^2 ≤ (row E V x).card)
    (hR : ∀ x ∈ V, ((a x).den : ℝ) ≤ R)
    (hfac : ∀ b : ℕ, 0 < b → (b : ℝ) ≤ R →
      2 * (b.primeFactors.card : ℝ) ≤ (t/4) * P.card)
    (hmix : TwistedMix E V P d R η A) (hη : η ≤ t/4) :
    ∀ x ∈ V, ((a x).den : ℝ) ≤ (2*A/t)^2 := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image V (fun x => (a x).den) hv
  let b := (a x).den
  have hb : 0 < b := (a x).den_pos
  have hb' : (b : ℝ) ≤ R := hR x hx
  let S := V.filter fun y => (a y).den = b
  have hS : S.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hm := hmix b hb hb' S (filter_subset _ _) (fun y => ((a y).num : ZMod b))
    (clean E b) (fun i hi => by
      have hden : (a i).den = b := (mem_filter.mp hi).2
      rw [← hden]
      exact Near.num_unit _)
    (by
      intro i hi j hj p q he
      obtain ⟨hi,hbi⟩ := mem_filter.mp hi
      obtain ⟨hj,hbj⟩ := mem_filter.mp hj
      obtain ⟨he,hp,hq⟩ := mem_clean.mp he
      exact ⟨he,hp,hq,h.edge_congr hi hj he hbi hbj⟩)
  have hl : 3*t/4 * (S.card : ℝ) * (P.card : ℝ)^2 ≤ countEdges (clean E b) S S := by
    rw [count_rows, mul_right_comm _ (S.card : ℝ), mul_comm _ (S.card : ℝ),
      ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum ?_
    intro y hy
    obtain ⟨hy,hby⟩ := mem_filter.mp hy
    rw [show row (clean E b) S y = _ from row_max h hmax hy hby]
    have hc : ((row E V y).card : ℝ) ≤ (row (clean E b) V y).card +
        (b.primeFactors.card + (b.primeFactors.card : ℝ)) * P.card :=
      by exact_mod_cast clean_cost (V := V) hE hb y
    linarith [hdeg y hy, mul_le_mul_of_nonneg_right (hfac b hb hb') (Nat.cast_nonneg P.card)]
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hle := le_of_mul_le_mul_right
    (le_of_mul_le_mul_right (hl.trans hm) (by positivity)) hS'
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hr : Real.sqrt b ≤ 2 * A / t := by
    have h0 : t / 2 ≤ A / Real.sqrt b := by linarith
    have h1 := (le_div_iff₀ (Real.sqrt_pos.mpr hb0)).mp h0
    exact (le_div_iff₀ ht).mpr (by linarith)
  intro y hy
  have hsmall : ((a y).den : ℝ) ≤ b := Nat.cast_le.mpr (hmax y hy)
  exact hsmall.trans ((Real.sq_sqrt hb0.le).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2))

/-- Once all denominators are below the prime band, they agree along every edge. -/
theorem ExactEdges.equal_den (h : ExactEdges E V a d) (hE : Labelling E P)
    (hl : ∀ p ∈ P, Q ≤ (p : ℝ))
    (hsmall : ∀ x ∈ V, ((a x).den : ℝ) < Q)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (he : (p,q) ∈ E x y) :
    (a x).den = (a y).den := by
  have hcop : ∀ p ∈ P, ∀ x ∈ V, p.Coprime (a x).den := by
    intro p hp x hx
    apply (hE.primes p hp).coprime_iff_not_dvd.mpr
    intro hd
    exact (hsmall x hx).not_ge ((hl p hp).trans (Nat.cast_le.mpr
      (Nat.le_of_dvd (a x).den_pos hd)))
  obtain ⟨hp,hq⟩ := hE.labels he
  refine Nat.dvd_antisymm (h.transfer hx hy he (hcop q hq x hx)) ?_
  have hh := (h hx hy he).neg
  rw [neg_sub, ← Nat.cast_pow, ← Nat.cast_pow] at hh
  exact Near.den_dvd hh ((hcop p hp y hy).pow_left _)

end ArrayChowla.Lift
end

-- Chowla.Lift.Core
/-! # A single denominator and a common residual on many edges -/

noncomputable section

namespace ArrayChowla.Lift

open Finset
noncomputable section
variable {α : Type*} {d : ℕ} {Y Q ε τ B t : ℝ} {X ρ : α → ℝ}
  {a : α → ℚ} {E : Edges α} {P : Finset ℕ} {V U : Finset α}

theorem popular_denominator (a : α → ℚ) (S : Finset α) (hS : S.Nonempty)
    (hB : ∀ x ∈ S, ((a x).den : ℝ) ≤ B) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ B ∧ (S.card : ℝ) ≤
      B * ((S.filter fun x => (a x).den = b).card : ℝ) := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun x => (a x).den) hS
  let D := Icc 1 (a x).den
  let f := fun x => (a x).den
  have hmap : Set.MapsTo f (S : Set α) (D : Set ℕ) :=
    fun y hy => mem_Icc.mpr ⟨(a y).den_pos,hmax y hy⟩
  obtain ⟨b,hb,hm⟩ := exists_max_image D (fun k => (S.filter fun y => f y = k).card)
    ⟨f x,hmap hx⟩
  have hcard : D.card = (a x).den := by simp [D, Nat.card_Icc]
  have hcount : S.card ≤ D.card * (S.filter fun y => f y = b).card := by
    rw [card_eq_sum_card_fiberwise hmap, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hm
  rw [hcard] at hcount
  refine ⟨b,(mem_Icc.mp hb).1,(Nat.cast_le.mpr (mem_Icc.mp hb).2).trans (hB _ hx),?_⟩
  exact (Nat.cast_le.mpr hcount).trans (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (hB _ hx) (by positivity))

theorem abs_propagate {f : α → ℝ} {u : ℝ} {r : ℕ → ℝ} {x y : α} {i : ℕ}
    (hp : Propagates E V f u r) (he : Link E V x y)
    (hx : |f x - u| ≤ r i) : |f y - u| ≤ r (i+1) := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  have h3 := hp he 1 (by norm_num) i (by simpa using h2)
  have h4 := hp he (-1) (by norm_num) i (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- An induced subgraph with many labelled edges, one denominator and one
residual center. The fifth step includes the neighbors of the selected vertices. -/
theorem common_core [DecidableEq α]
    (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε) (hε : 0 ≤ ε)
    (ha : ExactEdges E V a d) (hB : ∀ x ∈ V, ((a x).den : ℝ) ≤ B)
    (hb0 : 0 < B) (hbq : B < Q) (ht : 0 < t) (hτ : 0 < τ)
    (hreach : Reaches E V U τ) (hu : U ⊆ V) (hU : t * Y + 2 * τ ≤ U.card)
    (hdeg : ∀ x ∈ V, t * (P.card : ℝ)^2 ≤ (row E V x).card) :
    ∃ (u : ℝ) (b : ℕ) (T : Finset α), 0 < b ∧ (b : ℝ) ≤ B ∧ T ⊆ V ∧
      (∀ x ∈ T, (a x).den = b ∧
        |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 5) ∧
      (t^2/B) * Y * (P.card : ℝ)^2 ≤ countEdges E T T := by
  have hY := h.ypos
  have hQ := h.qpos
  have hD : 0 ≤ ε / Q^d := by positivity
  obtain ⟨u,hcount⟩ := hreach.concentrate (h.propagates hρ hε)
    (fun u => radius_nonneg hY hD d u 0) hτ (by linarith [mul_pos ht hY])
  let S := U.filter fun x => |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 4
  have hS : t * Y ≤ (S.card : ℝ) := (by linarith : t*Y ≤ (U.card : ℝ) - 2*τ).trans hcount
  have hsV : S ⊆ V := (filter_subset _ _).trans hu
  have hs0 : S.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos ht hY).trans_le hS)
  obtain ⟨b,hb1,hb2,hb⟩ := popular_denominator a S hs0 (fun x hx => hB x (hsV hx))
  let R := S.filter fun x => (a x).den = b
  let T := V.filter fun x => (a x).den = b ∧
    |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 5
  have hR : t*Y/B ≤ (R.card : ℝ) := (div_le_iff₀' hb0).mpr (hS.trans hb)
  have hrT : R ⊆ T := by
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hsV hx,hb,(mem_filter.mp hx).2.trans
      (radius_mono hY hD _ _ (show 4 ≤ 5 by decide))⟩
  have hrow : ∀ x ∈ R, row E V x ⊆ row E T x := by
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    rintro ⟨y,p,q⟩ hy
    obtain ⟨hy,he⟩ := mem_row.mp hy
    have hden := ha.equal_den h.labelling (fun p hp => (h.band p hp).1)
      (fun z hz => (hB z hz).trans_lt hbq) (hsV hx) hy he
    have hl : Link E V x y := ⟨hsV hx,hy,⟨(p,q),he⟩⟩
    exact mem_row.mpr ⟨mem_filter.mpr ⟨hy,hden.symm.trans hb,
      abs_propagate (h.propagates hρ hε u) hl (mem_filter.mp hx).2⟩,he⟩
  refine ⟨u,b,T,hb1,hb2,filter_subset _ _,fun _ hx => (mem_filter.mp hx).2,?_⟩
  calc
    _ = (t*Y/B) * (t * (P.card : ℝ)^2) := by ring
    _ ≤ R.card * (t * (P.card : ℝ)^2) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ ≤ countEdges E T T := by
      rw [count_rows, ← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum (s := R) (g := fun x => ((row E T x).card : ℝ)) fun x hx =>
        (hdeg x (hsV (mem_filter.mp hx).1)).trans (Nat.cast_le.mpr
          (card_le_card (hrow x hx)))).trans
          (sum_le_sum_of_subset_of_nonneg hrT (fun _ _ _ => by positivity))

end
end ArrayChowla.Lift
end

-- Chowla.Lift.Reciprocal
/-! # Reciprocal positions from a large real residual -/

noncomputable section

namespace ArrayChowla.Lift

noncomputable section
variable {α : Type*} {Y Q u ε D A : ℝ} {d : ℕ} {X ρ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {x y : α}

/-- Inverting a positive power when one argument is bounded away from zero. -/
theorem inverse_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hd : 0 < d) :
    |a - b| ≤ |a^d - b^d| := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hb0 := zero_le_one.trans hb
  rw [pow_succ, pow_succ]
  have h1 := one_le_pow₀ hb (n := d)
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    refine le_trans ?_ (neg_le_abs _)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h d) ha
    linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_trans ?_ (le_abs_self _)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 h d) ha
    linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)]

theorem inverse_pow_quarter {a b : ℝ} (ha : 0 ≤ a) (hb : 1/4 ≤ b) (hd : 0 < d) :
    |a - b| ≤ 4^d * |a^d - b^d| := by
  have h := inverse_pow (by positivity : 0 ≤ 4*a) (by linarith : 1 ≤ 4*b) hd
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
    mul_pow, mul_pow, ← mul_sub, abs_mul (4^d : ℝ), abs_of_pos (by positivity : 0 < (4:ℝ)^d)] at h
  linarith [abs_nonneg (a-b)]

def width (d : ℕ) : ℝ := 2 * (2 * cost d)^5

theorem width_pos (d : ℕ) : 0 < width d := by unfold width cost; positivity

/-- At large center, the relative error of the weighted residual
is on the scale of one unit of vertex separation. -/
theorem relative_error (hY : 0 < Y) (hu : Y * D < |u|) (hD : 0 ≤ D)
    {z : ℝ} (he : |z-u| ≤ radius d Y D u 5) :
    |z/u - 1| ≤ width d / Y := by
  have hu0 := (mul_nonneg hY.le hD).trans_lt hu
  have hune := abs_pos.mp hu0
  have hh : D ≤ |u|/Y := (le_div_iff₀' hY).mpr hu.le
  rw [div_sub_one hune, abs_div, div_le_iff₀ hu0]
  apply he.trans
  unfold radius width
  calc
    _ ≤ (2 * cost d)^5 * (|u|/Y + |u|/Y) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hh _) (by unfold cost; positivity)
    _ = _ := by ring

/-- The d-th root is taken after dividing by the center. The two signs
of the center are treated identically. -/
def normalized (X ρ : α → ℝ) (Y u : ℝ) (d : ℕ) (x : α) : ℝ :=
  (Y / X x) * ((weight X ρ Y d x / u) ^ ((d:ℝ)⁻¹))

theorem Positions.normalized_facts (h : Positions E X P Y Q) (hd : 0 < d)
    (hlarge : 2 * width d ≤ Y)
    (herr : |weight X ρ Y d x / u - 1| ≤ width d / Y) :
    (normalized X ρ Y u d x)^d = ρ x/u ∧
    1/4 ≤ normalized X ρ Y u d x ∧ normalized X ρ Y u d x ≤ 2 ∧
    |Y * normalized X ρ Y u d x - Y^2 / X x| ≤ width d := by
  let a := weight X ρ Y d x / u
  let w := a ^ ((d:ℝ)⁻¹)
  have hY := h.ypos
  have hx := h.xpos x
  have hh : width d / Y ≤ 1/2 := (div_le_iff₀ hY).mpr (by linarith)
  have ha : 0 ≤ a := by dsimp [a]; linarith [(abs_le.mp herr).1]
  have hw : 0 ≤ w := Real.rpow_nonneg ha _
  have hp : w^d = a := Real.rpow_inv_natCast_pow ha hd.ne'
  have hdist : |w-1| ≤ width d / Y := by
    have h1 := inverse_pow hw (le_refl 1) hd
    rw [hp,one_pow] at h1
    exact h1.trans herr
  have hw1 : 1/2 ≤ w := by linarith [(abs_le.mp hdist).1]
  have hw2 : w ≤ 2 := by linarith [(abs_le.mp hdist).2]
  have hr1 : 1/2 ≤ Y / X x := (le_div_iff₀ hx).mpr (by linarith [(h.scale x).2])
  have hr2 : Y / X x ≤ 1 := div_le_one_of_le₀ (h.scale x).1 hx.le
  change (Y / X x * w)^d = _ ∧ 1/4 ≤ Y / X x * w ∧ Y / X x * w ≤ 2 ∧
      |Y * (Y / X x * w) - Y^2 / X x| ≤ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_pow, hp]
    dsimp [a,weight]
    rw [div_pow, div_pow]
    field_simp
  · exact (by norm_num : (1:ℝ)/4 = 1/2*(1/2)).le.trans
      (mul_le_mul hr1 hw1 (by norm_num) (by positivity))
  · exact (mul_le_of_le_one_left hw hr2).trans hw2
  · rw [show Y * (Y / X x * w) - Y^2 / X x = Y * (Y / X x * (w-1)) by ring,
      abs_mul, abs_mul, abs_of_pos hY, abs_of_pos (by positivity : 0 < Y/X x)]
    exact (le_div_iff₀' hY).mp
      ((mul_le_of_le_one_left (abs_nonneg _) hr2).trans hdist)

/-- The edge is now read with the primes interchanged. -/
theorem Positions.normalized_edge (h : Positions E X P Y Q)
    {p q : ℕ} (he : (p,q) ∈ E x y) (hd : 0 < d)
    (hx : (normalized X ρ Y u d x)^d = ρ x/u)
    (hy : (normalized X ρ Y u d y)^d = ρ y/u)
    (hx1 : 1/4 ≤ normalized X ρ Y u d x) (hy1 : 1/4 ≤ normalized X ρ Y u d y)
    (hρ : |(q:ℝ)^d * ρ x - (p:ℝ)^d * ρ y| ≤ ε) :
    |q * (Y * normalized X ρ Y u d x) - p * (Y * normalized X ρ Y u d y)| ≤
      (4^d * Y * (ε/Q^d) / |u|) * Q := by
  let a := normalized X ρ Y u d x
  let b := normalized X ρ Y u d y
  have hY := h.ypos
  have hQ := h.qpos
  have hp := (h.band _ (h.labels he).1).1
  have hp1 := (one_le_div hQ).mpr hp
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hb' : 1/4 ≤ p/Q * b := hy1.trans (le_mul_of_one_le_left hb hp1)
  have h1 := inverse_pow_quarter (by positivity : 0 ≤ q/Q * a) hb' hd
  have heq : (q/Q * a)^d - (p/Q * b)^d =
      ((q:ℝ)^d * ρ x - (p:ℝ)^d * ρ y) / Q^d / u := by
    rw [mul_pow, mul_pow, div_pow, div_pow, hx, hy]
    ring
  rw [heq, abs_div, abs_div, abs_of_pos (pow_pos hQ d)] at h1
  change |q * (Y * a) - p * (Y * b)| ≤ _
  rw [show q * (Y * a) - p * (Y * b) = Y * Q * (q/Q*a - p/Q*b) by
    field_simp, abs_mul, abs_of_pos (by positivity : 0 < Y*Q)]
  calc
    _ ≤ Y*Q * (4^d * (ε/Q^d/|u|)) := by
      exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by positivity)
    _ = _ := by ring

end
end ArrayChowla.Lift
end

-- Chowla.Lift.Magnitude
/-! # The coefficient bound by reversed location mixing -/

noncomputable section

namespace ArrayChowla.Lift

open Finset
noncomputable section

variable {α : Type*} {X ρ : α → ℝ} {E : Edges α}
  {P : Finset ℕ} {V S : Finset α} {Y Q u μ D η A ε : ℝ} {d : ℕ}

/-- Location mixing applied to a bounded perturbation of the reciprocal
configuration, with the prime labels reversed. -/
def SpatialMix (E : Edges α) (V : Finset α) (X : α → ℝ) (P : Finset ℕ)
    (Y Q D η A : ℝ) : Prop :=
  ∀ S ⊆ V, ∀ (v : α → ℝ) (s : ℝ), Y⁻¹ ≤ s → s ≤ 1 →
    (∀ x ∈ S, Y/10 ≤ v x ∧ v x ≤ 10*Y ∧ |v x - Y^2 / X x| ≤ D) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ ⦃p q : ℕ⦄, (p,q) ∈ E x y → |q * v x - p * v y| ≤ s * Q) →
    countEdges E S S ≤ (η + A * s) * Y * (P.card : ℝ)^2

def gain (d : ℕ) (A μ : ℝ) : ℝ := (1 + 2 * A / μ) * 4^d

theorem gain_ge (hA : 0 ≤ A) (hμ : 0 < μ) (d : ℕ) : 1 ≤ gain d A μ := by
  unfold gain
  exact one_le_mul_of_one_le_of_one_le
    (by linarith [show 0 ≤ 2 * A / μ by positivity])
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))

theorem Positions.magnitude (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε)
    (hε : 0 ≤ ε) (hd : 0 < d) (hlarge : 2 * width d ≤ Y)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hη : η + A / Y ≤ μ/2)
    (hmix : SpatialMix E V X P Y Q (width d) η A)
    (hP : 0 < P.card) (hS : S ⊆ V)
    (hedges : μ * Y * (P.card : ℝ)^2 ≤ countEdges E S S)
    (hu : ∀ x ∈ S, |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 5) :
    |u| ≤ gain d A μ * Y * (ε/Q^d) := by
  have hY := h.ypos
  have hQ := h.qpos
  have hD : 0 ≤ ε/Q^d := by positivity
  have hbase : Y * (ε/Q^d) ≤ gain d A μ * Y * (ε/Q^d) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hY.le (gain_ge hA hμ _)) hD
  by_cases hub : |u| ≤ Y * (ε/Q^d)
  · exact hub.trans hbase
  have hbig := lt_of_not_ge hub
  have hup := (mul_nonneg hY.le hD).trans_lt hbig
  let f := normalized X ρ Y u d
  let v := fun x => Y * f x
  let k := (4:ℝ)^d * Y * (ε/Q^d)
  let s := max Y⁻¹ (k/|u|)
  have hk : 0 ≤ k := by unfold k; positivity
  have hfinal : gain d A μ * Y * (ε/Q^d) = (1 + 2*A/μ) * k := by
    unfold gain k; ring
  have hlow : 1 ≤ 1 + 2*A/μ := by linarith [show 0 ≤ 2*A/μ by positivity]
  by_cases hs : 1 < k/|u|
  · rw [hfinal]
    have hlt : |u| < k := by simpa using (lt_div_iff₀ hup).mp hs
    exact hlt.le.trans (le_mul_of_one_le_left hk hlow)
  have hle : s ≤ 1 := max_le (inv_le_one_of_one_le₀ h.hY) (le_of_not_gt hs)
  have facts : ∀ x ∈ S, (f x)^d = ρ x / u ∧ 1/4 ≤ f x ∧ f x ≤ 2 ∧
      |v x - Y^2 / X x| ≤ width d :=
    fun x hx => h.normalized_facts hd hlarge (relative_error hY hbig hD (hu x hx))
  have hm := hmix S hS v s (le_max_left _ _) hle
    (fun x hx => by
      obtain ⟨_,h1,h2,h3⟩ := facts x hx
      refine ⟨?_,?_,h3⟩
      · unfold v; nlinarith
      · unfold v; nlinarith)
    (by
      intro x hx y hy p q he
      obtain ⟨h1,h2,_⟩ := facts x hx
      obtain ⟨h3,h4,_⟩ := facts y hy
      exact (h.normalized_edge he hd h1 h3 h2 h4 (hρ (hS hx) (hS hy) he)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le))
  have hmin : μ ≤ η + A*s :=
    le_of_mul_le_mul_right (le_of_mul_le_mul_right (hedges.trans hm) (by positivity)) hY
  have hsum : A*s ≤ A/Y + A*(k/|u|) := by
    rw [div_eq_mul_inv A Y, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hA
    exact max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (by positivity))
  have hlast : μ/2 ≤ A * k / |u| := by rw [mul_div_assoc]; linarith
  rw [hfinal, add_mul, one_mul]
  apply le_add_of_nonneg_of_le hk
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hμ).mpr (by linarith [(le_div_iff₀ hup).mp hlast])

end
end ArrayChowla.Lift
end

-- Chowla.Lift.Last
/-! # Return from the terminal graph to the original lift scale -/

noncomputable section

namespace ArrayChowla.Lift

open Finset
noncomputable section

variable {α : Type*} {d l : ℕ} {X φ ψ ρ : α → ℝ} {E : Edges α}
  {P : Finset ℕ} {V S U : Finset α} {Y Q u μ D η A B C ε t R M τ : ℝ}

/-- A common small denominator and a common real phase on an induced subgraph.
The scale parameter ε is the upper bound on the original edge error. -/
def Synchronized (E : Edges α) (V : Finset α) (X φ : α → ℝ) (P : Finset ℕ)
    (d : ℕ) (Y Q ε B C μ : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (z : ℝ), 0 < b ∧ (b : ℝ) ≤ B ∧ S ⊆ V ∧
    μ * Y * (P.card : ℝ)^2 ≤ countEdges E S S ∧
    |z| ≤ C * Y^(d+1) * (ε / Q^d) ∧
    ∀ x ∈ S, ∃ a : ℤ,
      |φ x - ((a : ℝ) / b + z / (X x)^d)| ≤ C * (ε / Q^d)

/-- An integer change of scale multiplies both the phase error and the real
coefficient by the same factor, and preserves the denominator. -/
theorem Synchronized.return_scale {m : ℕ}
    (h : Synchronized E V X φ P d Y Q ε B C μ)
    (hψ : ∀ x ∈ V, Near (m * φ x - ψ x) 0) :
    Synchronized E V X ψ P d Y Q (m * ε) B C μ := by
  obtain ⟨S,b,z,hb,hB,hS,hedge,hz,hφ⟩ := h
  refine ⟨S,b,m*z,hb,hB,hS,hedge,?_,?_⟩
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
  intro x hx
  obtain ⟨a,ha⟩ := hφ x hx
  obtain ⟨k,hk⟩ := Near.exact_iff.mp (hψ x (hS hx))
  refine ⟨m*a-k*b, ?_⟩
  have eq : ψ x - (((m*a-k*b : ℤ) : ℝ) / b + m*z/(X x)^d) =
      m * (φ x - (a / (b : ℝ) + z / (X x)^d)) := by
    push_cast
    rw [← hk, sub_div, mul_div_cancel_right₀ _ (by positivity : (b : ℝ) ≠ 0)]
    ring
  rw [eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

def errorCost (d : ℕ) (A μ : ℝ) : ℝ := (2 * cost d)^5 * (1 + gain d A μ)

theorem Positions.weight_error (h : Positions E X P Y Q)
    {x : α}
    (hu : |u| ≤ gain d A μ * Y * D)
    (he : |weight X ρ Y d x - u| ≤ radius d Y D u 5) :
    |ρ x - u*Y^d/(X x)^d| ≤ errorCost d A μ * D := by
  have hY := h.ypos
  have hx := h.xpos x
  have h1 : |u|/Y ≤ gain d A μ * D := (div_le_iff₀ hY).mpr
    (hu.trans (le_of_eq (by ring)))
  have h2 : Y / X x ≤ 1 := div_le_one_of_le₀ (h.scale x).1 hx.le
  have eq : ρ x - u * Y^d/(X x)^d = (Y / X x)^d * (weight X ρ Y d x - u) := by
    unfold weight
    rw [div_pow, div_pow]
    field_simp
  rw [eq, abs_mul, abs_of_pos (by positivity : 0 < (Y / X x)^d)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity) h2)).trans
    (he.trans ?_)
  unfold radius errorCost
  calc
    _ ≤ (2 * cost d)^5 * (D + gain d A μ * D) :=
      mul_le_mul_of_nonneg_left (add_le_add_right h1 _) (by unfold cost; positivity)
    _ = _ := by ring

theorem Positions.synchronize (h : Positions E X P Y Q) (hd : 0 < d)
    {a : α → ℚ} {b : ℕ} (hb : 0 < b) (hbB : (b : ℝ) ≤ B) (hS : S ⊆ V)
    (hφ : ∀ x, φ x = (a x : ℝ) + ρ x)
    (hρ : RealEdges E V ρ d ε) (hε : 0 ≤ ε) (hlarge : 2 * width d ≤ Y)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hη : η + A / Y ≤ μ/2)
    (hmix : SpatialMix E V X P Y Q (width d) η A)
    (hP : 0 < P.card)
    (hedges : μ * Y * (P.card : ℝ)^2 ≤ countEdges E S S)
    (hu : ∀ x ∈ S, (a x).den = b ∧
      |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 5) :
    Synchronized E V X φ P d Y Q ε B (errorCost d A μ) μ := by
  have hY := h.ypos
  have hQ := h.qpos
  have hbound := h.magnitude hρ hε hd hlarge hμ hA hη hmix hP hS hedges
    (fun x hx => (hu x hx).2)
  refine ⟨S,b,u*Y^d,hb,hbB,hS,hedges,?_,?_⟩
  · have hgain : gain d A μ ≤ errorCost d A μ := by
      have hg := gain_ge hA hμ d
      have hc : 1 ≤ (2 * cost d)^5 := one_le_pow₀ (by linarith [cost_pos d])
      exact (by linarith : gain d A μ ≤ 1 + gain d A μ).trans
        (le_mul_of_one_le_left (by linarith) hc)
    rw [abs_mul, abs_of_pos (pow_pos hY d), pow_succ]
    exact (mul_le_mul_of_nonneg_right hbound (by positivity)).trans
      ((le_of_eq (by ring : gain d A μ * Y * (ε/Q^d) * Y^d =
        gain d A μ * (Y^d * Y) * (ε/Q^d))).trans (by gcongr))
  intro x hx
  obtain ⟨hden,hx'⟩ := hu x hx
  refine ⟨(a x).num, ?_⟩
  rw [hφ, Rat.cast_def, hden, add_sub_add_left_eq_sub]
  exact h.weight_error hbound hx'

/-- Finitary last-scale theorem. Mixing is used twice, once on the cleaned maximal
denominator graph and once on the reversed reciprocal locations. -/
theorem Positions.high_lift [DecidableEq α] {η₁ η₂ A₁ A₂ : ℝ}
    (h : Positions E X P Y Q) (hd : 0 < d) (hP : 0 < P.card)
    (hphase : Phase E φ d ε) (hε : 0 ≤ ε)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hsize : V.card < P.card^l)
    (hR : (((2*Q)^d)^l)^2 ≤ R)
    (hsmall : R^2 * (ε + 2 * (2*Q)^d * (2 * l * R * ε)) < 1)
    (ht : 0 < t) (hmin : ∀ x ∈ V, t * (P.card : ℝ)^2 ≤ (row E V x).card)
    (hreach : Reaches E V U τ) (hu : U ⊆ V) (hU : t * Y + 2 * τ ≤ U.card) (hτ : 0 < τ)
    (hfac : ∀ b : ℕ, 0 < b → (b : ℝ) ≤ R →
      2 * (b.primeFactors.card : ℝ) ≤ (t/4) * P.card)
    (htwist : TwistedMix E V P d R η₁ A₁) (hη₁ : η₁ ≤ t/4)
    (hb0 : 0 < B) (hb : (2*A₁/t)^2 ≤ B) (hbq : B < Q)
    (hlarge : 2 * width d ≤ Y) (hA : 0 ≤ A₂)
    (hη₂ : η₂ + A₂ / Y ≤ (t^2/B)/2)
    (hspace : SpatialMix E V X P Y Q (width d) η₂ A₂) :
    Synchronized E V X φ P d Y Q ε B (errorCost d A₂ (t^2/B)) (t^2/B) := by
  have hM : 1 ≤ (2*Q)^d := one_le_pow₀ (by linarith [h.hQ])
  have hp : ∀ p ∈ P, (p : ℝ)^d ≤ (2*Q)^d :=
    fun p h' => pow_le_pow_left₀ (Nat.cast_nonneg _) (h.band _ h').2 _
  obtain ⟨a,ρ,hφ,ha,he,hρ⟩ := decompose h.labelling hphase hd hε hM hp hdeg hsize hR hsmall
  have hU0 : (0:ℝ) < U.card := by linarith [mul_pos ht h.ypos]
  have hv : V.Nonempty := (card_pos.mp (by exact_mod_cast hU0 : 0 < U.card)).mono hu
  have hB := he.max_bound h.labelling hv hP ht hmin ha hfac htwist hη₁
  obtain ⟨u,b,S,hb1,hb2,hS,hc,hcount⟩ :=
    common_core h hρ hε he (fun x hx => (hB x hx).trans hb) hb0 hbq ht hτ hreach hu hU hmin
  exact h.synchronize hd hb1 hb2 hS hφ hρ hε hlarge (by positivity) hA hη₂ hspace hP
    hcount hc

end
end ArrayChowla.Lift
end

-- Chowla.Lift.Scale
/-! # Numerical scales for the terminal walks -/

noncomputable section

namespace ArrayChowla.Lift

open Finset
noncomputable section

/-- The dyadic prime count enters via these inequalities only. -/
structure Scale (Y Q : ℝ) (N : ℕ) : Prop where
  large : 16 ≤ Real.log Y
  lower : Real.log Y ^ 44 ≤ Q
  upper : Q ≤ Y
  many : Real.log Y ^ 16 ≤ (N : ℝ)
  size : (N : ℝ) ≤ Y
  prime_bound : 2 * Q ≤ (N : ℝ)^2
  count : (N : ℝ) ≤ 3*Q

variable {Y Q t : ℝ} {N k : ℕ}

def length (Y : ℝ) (N : ℕ) : ℕ := ⌈2 * Real.log Y / Real.log N⌉₊

def rounds (Y : ℝ) := ⌈Real.log Y ^ 10⌉₊

def exponent (k : ℕ) := 12 * k

theorem half_log_two : (1:ℝ)/2 ≤ Real.log 2 := by
  rw [show (1:ℝ)/2 = 1 - 2⁻¹ by norm_num]
  exact Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)

namespace Scale

theorem log_one (h : Scale Y Q N) : 1 ≤ Real.log Y := by linarith [h.large]

theorem log_q (h : Scale Y Q N) : Real.log Y ≤ Q := by
  exact (show Real.log Y ≤ Real.log Y ^ 44 by
    simpa only [pow_one] using pow_le_pow_right₀ h.log_one (show 1 ≤ 44 by decide)).trans h.lower

theorem log_n (h : Scale Y Q N) : Real.log Y ≤ (N : ℝ) := by
  exact (show Real.log Y ≤ Real.log Y ^ 16 by
    simpa only [pow_one] using pow_le_pow_right₀ h.log_one (show 1 ≤ 16 by decide)).trans h.many

theorem y16 (h : Scale Y Q N) : 16 ≤ Y := (h.large.trans h.log_q).trans h.upper

theorem q16 (h : Scale Y Q N) : 16 ≤ Q := h.large.trans h.log_q

theorem n16 (h : Scale Y Q N) : 16 ≤ (N : ℝ) := h.large.trans h.log_n

theorem ypos (h : Scale Y Q N) : 0 < Y := by linarith [h.y16]

theorem qpos (h : Scale Y Q N) : 0 < Q := by linarith [h.q16]

theorem npos (h : Scale Y Q N) : (0:ℝ) < N := by linarith [h.n16]

theorem logN (h : Scale Y Q N) : (1:ℝ)/2 ≤ Real.log N :=
  half_log_two.trans (Real.log_le_log (by norm_num) (by linarith [h.n16]))

theorem logQ (h : Scale Y Q N) : (1:ℝ)/2 ≤ Real.log Q :=
  half_log_two.trans (Real.log_le_log (by norm_num) (by linarith [h.q16]))

theorem len (h : Scale Y Q N) : (length Y N : ℝ) ≤ 5 * Real.log Y := by
  have hn : 0 < Real.log N := by linarith [h.logN]
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log Y / Real.log N)).le.trans
  have hq : 2 * Real.log Y / Real.log N ≤ 4 * Real.log Y := by
    rw [div_le_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_left h.logN hy]
  linarith [h.large]

theorem length_lo (h : Scale Y Q N) : Y^2 ≤ (N : ℝ)^(length Y N) := by
  have hY := h.ypos
  have hN := h.npos
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  exact (div_le_iff₀ (by linarith [h.logN] : 0 < Real.log N)).mp (Nat.le_ceil _)

theorem length_hi (h : Scale Y Q N) : (N : ℝ)^(length Y N) ≤ Y^3 := by
  have hY := h.ypos
  have hN := h.npos
  have hn : 0 < Real.log N := by linarith [h.logN]
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  apply (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log Y / Real.log N)).le hn.le).trans
  rw [add_mul,div_mul_cancel₀ _ hn.ne']
  linarith [Real.log_le_log hN h.size]

theorem power_bound (h : Scale Y Q N) (k : ℕ) :
    (((2*Q)^k)^(length Y N))^2 ≤ Y^(exponent k) := by
  have hQ := h.qpos
  have hN := h.npos
  calc
    _ ≤ ((((N:ℝ)^2)^k)^(length Y N))^2 := by gcongr; exact h.prime_bound
    _ = ((N:ℝ)^(length Y N))^(4*k) := by
      simp only [← pow_mul]
      congr 1
      ring
    _ ≤ (Y^3)^(4*k) := pow_le_pow_left₀ (by positivity) h.length_hi _
    _ = _ := by rw [← pow_mul,exponent]; congr 1; ring

theorem walk_size (h : Scale Y Q N) (v : ℕ) (hv : (v:ℝ) ≤ 2*Y) :
    v < N ^ length Y N := by
  have hlt : (v:ℝ) < (N:ℝ) ^ length Y N := hv.trans_lt
    ((by nlinarith [h.y16] : 2*Y < Y^2).trans_le h.length_lo)
  exact_mod_cast hlt

theorem reserve (h : Scale Y Q N) (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) :
    Real.log Y ^ 4 ≤ t * N := by
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  have hn := h.npos
  have h1 := Real.rpow_le_rpow (pow_nonneg hy 16) h.many (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast_mul hy, show ((16:ℕ):ℝ)*(1/4) = (4:ℕ) by norm_num,
    Real.rpow_natCast] at h1
  apply h1.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hn.le)
  rw [← Real.rpow_add_one hn.ne']
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [h.n16]) (by norm_num)

theorem degree (h : Scale Y Q N) (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t)
    {v : ℕ} (hv : t * (N : ℝ)^2 ≤ v) : capacity (length Y N) N ≤ v := by
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  have h1 : (length Y N : ℝ)+1 ≤ 6 * Real.log Y := by linarith [h.len,h.large]
  have h2 : ((length Y N : ℝ)+1)^2 + (length Y N + (length Y N : ℝ) + 1) ≤
      72 * (Real.log Y)^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h1 2,
      mul_le_mul_of_nonneg_left h.log_one hy, h.len, h.log_one]
  have h3 : 72 * (Real.log Y)^2 ≤ (Real.log Y)^4 := by
    have hh : 72 ≤ (Real.log Y)^2 := by nlinarith [h.large]
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (le_of_eq (by ring))
  have hle : (capacity (length Y N) N : ℝ) ≤ v := by
    unfold capacity
    push_cast
    apply (mul_le_mul_of_nonneg_right (h2.trans (h3.trans (h.reserve ht))) h.npos.le).trans
    rwa [mul_assoc,← sq]
  exact_mod_cast hle

theorem factors (h : Scale Y Q N) (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t)
    (hk : 16 * (exponent k : ℝ) ≤ Real.log Y)
    (b : ℕ) (hb : 0 < b) (hb' : (b:ℝ) ≤ Y^(exponent k)) :
    2 * (b.primeFactors.card : ℝ) ≤ (t/4) * N := by
  have hlo : (2:ℝ)^b.primeFactors.card ≤ (b:ℝ) := by exact_mod_cast few_factors hb
  have hle := Real.log_le_log (by positivity) (hlo.trans hb')
  rw [Real.log_pow,Real.log_pow] at hle
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  have h2 : Real.log Y^2 ≤ Real.log Y^4 :=
    pow_le_pow_right₀ h.log_one (show 2 ≤ 4 by decide)
  linarith only [h2,h.reserve ht,hle,mul_le_mul_of_nonneg_left half_log_two
    (Nat.cast_nonneg b.primeFactors.card),mul_le_mul_of_nonneg_right hk hy]

end Scale
end
end ArrayChowla.Lift
end

-- Chowla.Lift.Height
/-! # Separation of rational and residual equations at the final height -/

noncomputable section

namespace ArrayChowla.Lift

noncomputable section
namespace Scale

variable {Y Q H : ℝ} {N k m : ℕ}

/-- A polynomial bound for every single prime power. -/
theorem prime_power (h : Scale Y Q N) (k : ℕ) : (2*Q)^k ≤ Y^(exponent k) := by
  have hQ := h.qpos
  have hY := h.ypos
  have h1 : 2 * Q ≤ Y^2 := h.prime_bound.trans (pow_le_pow_left₀ h.npos.le h.size 2)
  apply (pow_le_pow_left₀ (by positivity) h1 k).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith [h.y16]) (by unfold exponent; omega)

/-- Rounding up the number of lifts gives more than enough precision. -/
theorem multiplier (h : Scale Y Q N) (hk : 16 * (exponent k : ℝ) ≤ Real.log Y)
    (hm : Q^(rounds Y) ≤ (m : ℝ)) : Y^(4 * exponent k + 2) ≤ (m : ℝ) := by
  have hQ := h.qpos
  have hY := h.ypos
  have hy : 0 ≤ Real.log Y := zero_le_one.trans h.log_one
  apply le_trans _ hm
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have hin : Real.log Y^2 ≤ (rounds Y : ℝ) :=
    (pow_le_pow_right₀ h.log_one (show 2 ≤ 10 by decide)).trans (Nat.le_ceil _)
  have he : 4 * (exponent k : ℝ) + 2 ≤ Real.log Y / 2 := by linarith [h.large]
  linarith only [hin,mul_le_mul_of_nonneg_right he hy,
    mul_le_mul_of_nonneg_left h.logQ (Nat.cast_nonneg (rounds Y))]

theorem small_error (h : Scale Y Q N) (hk : 16 * (exponent k : ℝ) ≤ Real.log Y)
    (hm : Q^(rounds Y) ≤ (m : ℝ)) (hH : 1 ≤ H) :
    let R := Y^(exponent k)
    let ε := 1 / (10 * ((m:ℝ) * H))
    R^2 * (ε + 2 * (2*Q)^k * (2 * length Y N * R * ε)) < 1 := by
  let R := Y^(exponent k)
  have hQ := h.qpos
  have hY := h.ypos
  have hm' := (pow_pos hQ (rounds Y)).trans_le hm
  have hH' := zero_lt_one.trans_le hH
  have hR : 1 ≤ R := one_le_pow₀ (by linarith [h.y16])
  have hR' := zero_lt_one.trans_le hR
  have hl : (length Y N : ℝ) ≤ 5 * Y :=
    h.len.trans (mul_le_mul_of_nonneg_left (h.log_q.trans h.upper) (by norm_num))
  have hmR : R^4 * Y^2 ≤ (m : ℝ) * H := by
    apply le_trans _ (le_mul_of_one_le_right hm'.le hH)
    unfold R
    rw [← pow_mul, ← pow_add, Nat.mul_comm (exponent k)]
    exact h.multiplier hk hm
  have hsmall : R^2 + 4*(2*Q)^k * length Y N * R^3 < 10 * ((m:ℝ)*H) := by
    calc
      _ ≤ R^4 + 4 * R * (5 * Y) * R^3 := by
        apply add_le_add (pow_le_pow_right₀ hR (by decide))
        have hp : (2*Q)^k ≤ R := h.prime_power k
        gcongr
      _ = (1 + 20*Y) * R^4 := by ring
      _ < (10 * Y^2) * R^4 :=
        mul_lt_mul_of_pos_right (by nlinarith [h.y16]) (by positivity)
      _ = 10 * (R^4 * Y^2) := by ring
      _ ≤ _ := by gcongr
  change R^2 * (1 / (10 * ((m:ℝ) * H)) + 2 * (2*Q)^k *
    (2 * length Y N * R * (1 / (10 * ((m:ℝ) * H))))) < 1
  field_simp
  linarith only [hsmall]

end Scale
end
end ArrayChowla.Lift
end

-- Chowla.PrimeTwist.LoopBudget
/-!
# Precision for recovering prescribed central coefficients

The unequal-product loop estimate yields bounded denominators.
The same precision recovers the exact integer on each prescribed edge.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {d N M l : ℕ} {H U : ℝ}

/-- Size bound for the denominators supplied by the unequal-product loop. -/
def loopBound (l : ℕ) (U : ℝ) : ℝ := (U ^ l) ^ 2

/-- Size of a residual coefficient in physical coordinates. -/
def residueBound (l : ℕ) (U H : ℝ) : ℝ := 2 * l * loopBound l U * H

/-- The precision needed to separate two rational representatives.
The last summand also makes the prescribed integer unique. -/
def clearance (l : ℕ) (U H : ℝ) : ℝ :=
  loopBound l U ^ 2 * (H + 2 * U * residueBound l U H) + 2 * H

structure LoopBudget (E : Edges ι) (P : Finset ℕ) (V : Finset ι)
    (N M l : ℕ) (U H : ℝ) : Prop where
  labels : Labelling E P
  degree : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card
  size : V.card < P.card ^ l
  first : 1 ≤ U
  power : ∀ p ∈ P, (p : ℝ) ^ N ≤ U
  scale : 0 ≤ H
  precision : clearance l U H < M

theorem LoopBudget.label_power (h : LoopBudget E P V N M l U H)
    (hd : d ≤ N) : ∀ p ∈ P, (p : ℝ) ^ d ≤ U := by
  intro p hp
  have h₁ : (1 : ℝ) ≤ p := by exact_mod_cast (h.labels.primes p hp).one_le
  exact (pow_le_pow_right₀ h₁ hd).trans (h.power p hp)

theorem LoopBudget.small (h : LoopBudget E P V N M l U H) (hd : 0 < d) :
    0 < (M : ℝ) ^ d ∧ 2 * (H / (M : ℝ) ^ d) < 1 ∧
    loopBound l U ^ 2 * (H / (M : ℝ) ^ d +
      2 * U * (2 * l * loopBound l U * (H / (M : ℝ) ^ d))) < 1 := by
  have hu : 0 < U := zero_lt_one.trans_le h.first
  have hh := h.scale
  have he : 0 ≤ loopBound l U ^ 2 * (H + 2 * U * residueBound l U H) := by
    unfold residueBound loopBound; positivity
  have hM : (0 : ℝ) < M := by
    exact lt_of_le_of_lt (by unfold clearance; linarith) h.precision
  have hm : (1 : ℝ) ≤ M := by
    have : 0 < M := by exact_mod_cast hM
    exact_mod_cast this
  have hprec : clearance l U H < (M : ℝ) ^ d :=
    h.precision.trans_le (by simpa using pow_le_pow_right₀ hm hd)
  have hp : 0 < (M : ℝ) ^ d := by positivity
  refine ⟨hp, ?_, ?_⟩
  · rw [← mul_div_assoc, div_lt_one hp]
    unfold clearance at hprec
    linarith
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc, div_lt_one hp]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hprec

/-- Closeness to one specified integer and to a second integer implies
they agree, as soon as the two error bars have total length below one. -/
theorem prescribed_integer {a b ε : ℝ} {m : ℤ} (ha : |a - m| ≤ ε) (hb : Near b 0)
    (hab : |a - b| ≤ ε) (hε : 2 * ε < 1) : b = m := by
  obtain ⟨n, rfl⟩ := Near.exact_iff.mp hb
  have h : n - m = 0 := by
    apply Near.int_eq_of_abs_lt
    rw [Int.cast_sub]
    rw [abs_le] at ha hab
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact congrArg (fun r : ℤ => (r : ℝ)) (sub_eq_zero.mp h)

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ClearOne
/-!
# Removing one lifted central coefficient

After dividing by the full lift power, unequal products give a rational
approximation at every vertex. The denominator separation estimate then
identifies every prescribed integer, preserving the original real error.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {d N M l : ℕ} {H U : ℝ} {z : ι → ℝ} {τ : ι → ℤ}

def normalizedCoeff (M d : ℕ) (z : ι → ℝ) (τ : ι → ℤ) (x : ι) : ℝ :=
  (z x + τ x) / (M : ℝ)^d

def congruenceError (d : ℕ) (z : ι → ℝ) (x y : ι) (p q : ℕ) (c : ℤ) : ℝ :=
  (q : ℝ)^d * z x - (p : ℝ)^d * z y - c

def CorrectedFactor (M d : ℕ) (τ : ι → ℤ) (x y : ι) (p q : ℕ) (c : ℤ) : Prop :=
  (M : ℤ)^d ∣ c + (q : ℤ)^d * τ x - (p : ℤ)^d * τ y

omit [DecidableEq ι] in
theorem corrected_factor_eq {x y : ι} {p q : ℕ} {c : ℤ}
    (hc : CorrectedFactor M d τ x y p q c) (hM : 0 < (M : ℝ) ^ d) (z : ι → ℝ) :
    ∃ m : ℤ,
      (q : ℝ)^d * normalizedCoeff M d z τ x - (p : ℝ)^d * normalizedCoeff M d z τ y - m =
      congruenceError d z x y p q c / (M : ℝ)^d := by
  obtain ⟨m, hm⟩ := hc
  refine ⟨m, ?_⟩
  have hmr : (c : ℝ) + (q : ℝ)^d * τ x - (p : ℝ)^d * τ y = (M : ℝ)^d * m := by
    exact_mod_cast hm
  rw [normalizedCoeff, normalizedCoeff, congruenceError, ← mul_div_assoc, ← mul_div_assoc,
    ← sub_div, sub_eq_iff_eq_add, div_eq_iff hM.ne', add_mul, div_mul_cancel₀ _ hM.ne']
  linear_combination hmr

/-- All prescribed integers for this coefficient lift exactly. A single
rational choice per vertex works even when an edge has several labels. -/
theorem LoopBudget.clear_one (h : LoopBudget E P V N M l U H)
    (hd₀ : 0 < d) (hd : d ≤ N)
    (he : ∀ ⦃x y p q⦄, (p,q) ∈ E x y →
      ∃ c : ℤ, CorrectedFactor M d τ x y p q c ∧ |congruenceError d z x y p q c| ≤ H) :
    ∃ β : ι → ℝ, (∀ x ∈ V, |β x| ≤ residueBound l U H) ∧
      ∀ x ∈ V, ∀ y ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E x y →
        ∀ c : ℤ, CorrectedFactor M d τ x y p q c → |congruenceError d z x y p q c| ≤ H →
        (q : ℝ)^d * β x - (p : ℝ)^d * β y = congruenceError d z x y p q c := by
  obtain ⟨hM, huniq, hs⟩ := h.small hd₀
  let φ := normalizedCoeff M d z τ
  let ε := H / (M : ℝ)^d
  have hε : 0 ≤ ε := div_nonneg h.scale hM.le
  have hφ : Phase E φ d ε := by
    intro x y p q hpq
    obtain ⟨c, hc, hbound⟩ := he hpq
    obtain ⟨m, hm⟩ := corrected_factor_eq hc hM z
    refine ⟨m, ?_⟩
    unfold φ
    rw [hm, abs_div, abs_of_pos hM]
    exact div_le_div_of_nonneg_right hbound hM.le
  have hwalk : ∀ x, ∃ a : ℚ, x ∈ V → (a.den : ℝ) ≤ loopBound l U ∧
      |φ x - (a : ℝ)| ≤ 2 * l * loopBound l U * ε := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨a, ha⟩ := rational_of_walks h.labels hφ hd₀ hε h.first (h.label_power hd)
        h.degree h.size hx
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hh => (hx hh).elim⟩
  choose a ha using hwalk
  obtain ⟨hExact, hReal⟩ := split_edges h.labels hφ hε (zero_le_one.trans h.first)
    (h.label_power hd) (fun x hx => ha x hx) hs
  refine ⟨fun x => (φ x - a x) * (M : ℝ)^d, ?_, ?_⟩
  · intro x hx
    rw [abs_mul, abs_of_pos hM]
    refine (mul_le_mul_of_nonneg_right (ha x hx).2 hM.le).trans (le_of_eq ?_)
    rw [mul_assoc, show ε * (M : ℝ)^d = H from div_mul_cancel₀ _ hM.ne']
    rfl
  · intro x hx y hy p q hpq c hc hbound
    obtain ⟨m, hm⟩ := corrected_factor_eq hc hM z
    have hm' : (q : ℝ)^d * φ x - (p : ℝ)^d * φ y - m =
        congruenceError d z x y p q c / (M : ℝ)^d := hm
    have ha' : |(q : ℝ)^d * φ x - (p : ℝ)^d * φ y - m| ≤ ε := by
      rw [hm', abs_div, abs_of_pos hM]
      exact div_le_div_of_nonneg_right hbound hM.le
    have hb := prescribed_integer ha' (hExact hx hy hpq)
      (by convert hReal hx hy hpq using 2; ring) huniq
    rw [← mul_assoc, ← mul_assoc ((p : ℝ)^d), ← sub_mul,
      show (q : ℝ)^d * (φ x - a x) - (p : ℝ)^d * (φ y - a y) =
        (q : ℝ)^d * φ x - (p : ℝ)^d * φ y - m by rw [← hb]; ring,
      hm', div_mul_cancel₀ _ hM.ne']

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.ClearAll
/-!
# Simultaneous clearance of all positive central coefficients

All degrees and all edges share one assignment to the vertices.
The constant coefficient is kept exactly as supplied.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {N M l : ℕ} {H U : ℝ} {z : ι → ℕ → ℝ} {τ : ι → ℕ → ℤ}

/-- Conditions on a prescribed right factor in physical coordinates. -/
def LiftedFactor (N M : ℕ) (H : ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (x y : ι) (p q : ℕ) (D : ℕ → ℤ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ N →
    (M : ℤ)^i ∣ D i + (q : ℤ)^i * τ x i - (p : ℤ)^i * τ y i ∧
    |(q : ℝ)^i * z x i - (p : ℝ)^i * z y i - D i| ≤ H

/-- A choice of corrected real coefficients, independent of the edge. -/
structure Cleared (N M l : ℕ) (U H : ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) (β : ι → ℕ → ℝ) : Prop where
  constant : ∀ x, β x 0 = z x 0
  bound : ∀ x ∈ V, ∀ i, 0 < i → i ≤ N → |β x i| ≤ residueBound l U H
  preserved : ∀ x ∈ V, ∀ y ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E x y →
    ∀ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D →
    ∀ i, 0 < i → i ≤ N →
      (q : ℝ)^i * β x i - (p : ℝ)^i * β y i =
        (q : ℝ)^i * z x i - (p : ℝ)^i * z y i - D i

theorem LoopBudget.clear (h : LoopBudget E P V N M l U H)
    (he : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D) :
    ∃ β : ι → ℕ → ℝ, Cleared N M l U H z τ E V β := by
  have each : ∀ i : ℕ, ∃ b : ι → ℝ, (i = 0 → ∀ x, b x = z x 0) ∧
      (0 < i → i ≤ N → ∀ x ∈ V, |b x| ≤ residueBound l U H) ∧
      (0 < i → i ≤ N → ∀ x ∈ V, ∀ y ∈ V, ∀ ⦃p q⦄, (p,q) ∈ E x y →
        ∀ D : ℕ → ℤ, LiftedFactor N M H z τ x y p q D →
        (q : ℝ)^i * b x - (p : ℝ)^i * b y =
          (q : ℝ)^i * z x i - (p : ℝ)^i * z y i - D i) := by
    intro i
    by_cases hi : 0 < i ∧ i ≤ N
    · have hh : ∀ ⦃x y p q⦄, (p,q) ∈ E x y →
          ∃ c : ℤ, CorrectedFactor M i (fun x => τ x i) x y p q c ∧
            |congruenceError i (fun x => z x i) x y p q c| ≤ H := by
        intro x y p q hpq
        obtain ⟨D, hD⟩ := he hpq
        exact ⟨D i, hD i hi.1 hi.2⟩
      obtain ⟨b, hb, h'⟩ := h.clear_one hi.1 hi.2 hh
      refine ⟨b, fun h => (hi.1.ne' h).elim, fun _ _ => hb, ?_⟩
      intro _ _ x hx y hy p q hpq D hD
      exact h' x hx y hy hpq (D i) (hD i hi.1 hi.2).1 (hD i hi.1 hi.2).2
    · exact ⟨fun x => z x 0, fun _ _ => rfl, fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim,
        fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim⟩
  choose b hb using each
  refine ⟨fun x i => b i x, (hb 0).1 rfl, fun x hx i h₁ h₂ => (hb i).2.1 h₁ h₂ x hx, ?_⟩
  intro x hx y hy p q hpq D hD i hi hiN
  exact (hb i).2.2 hi hiN x hx y hy hpq D hD

end ArrayChowla.PrimeTwist.Spectrum
end
