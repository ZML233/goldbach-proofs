import Mathlib
import Conjectures.Erdos.P436.C09Subdirect
import Conjectures.Erdos.P436.C12Bipartition
import Conjectures.Erdos.P436.C13Divisors
import Conjectures.Erdos.P436.C16StepDrop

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

-- Chowla.MarkedGraph.Window
/-! # Short cofactor windows meet at most one interval for each prime -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q : ℝ}
  {X h j : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ} {x q t : ℕ}

theorem Scale.step_width (a : Scale X h Q) {q : ℕ} (hq : (q:ℝ) ≤ 2*Q) :
    q * step h Q ≤ h := by
  have h₁ := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (step h Q))
  exact_mod_cast (by linarith only [h₁,a.step_le,a.hpos] :
    (q:ℝ)*step h Q ≤ h)

omit [Fintype ι] in theorem Blocks.unique (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) {d u v : ℕ} (hq : q*d ≤ h)
    {i l : ι} (hu : u < d) (hv : v < d)
    (hi : f i (q*(x+u)) ≠ 0) (hl : f l (q*(x+v)) ≠ 0) : i = l := by
  by_contra hne
  have h₁ := hf i _ hi
  have h₂ := hf l _ hl
  rw [Nat.mul_add] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left q hu.le
  have h₄ := Nat.mul_le_mul_left q hv.le
  rcases b.sep _ _ hne with h | h <;> omega

theorem Blocks.window [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) (hq : (q:ℝ) ≤ 2*Q) (x : ℕ) :
    ∃ i, ∀ u ∈ range (step h Q), bundle c f (q*(x+u)) = c i * f i (q*(x+u)) := by
  classical
  by_cases h : ∃ i, ∃ u ∈ range (step h Q), f i (q*(x+u)) ≠ 0
  · obtain ⟨i,u,hu,hi⟩ := h
    refine ⟨i,fun v hv => sum_eq_single_of_mem i (mem_univ _) ?_⟩
    intro l _ hne
    have ht : f l (q*(x+v)) = 0 := by
      by_contra hl
      exact hne (b.unique hf (a.step_width hq)
        (mem_range.mp hv) (mem_range.mp hu) hl hi)
    rw [ht,mul_zero]
  push Not at h
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact ⟨i, fun u hu => by simp [bundle, h _ u hu]⟩

theorem Blocks.early_zero (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) (hq : (q:ℝ) ≤ 2*Q)
    (ht : t < step h Q) : bundle c f (q*t) = 0 := by
  by_contra hn
  have h₁ := (b.global a hf c hn).1
  have h₂ := Nat.mul_le_mul_left q ht.le
  have h₃ := a.hx
  have h₄ := a.pos
  have h₅ := a.step_width hq
  omega

theorem Blocks.late_zero (a : Scale X h Q) (b : Blocks X h z)
    (hf : ∀ i, Supported (z i) h (f i)) (c : ι → ℂ) (hq : Q ≤ q)
    (ht : length X Q ≤ t) : bundle c f (q*t) = 0 := by
  by_contra hn
  have h₁ := (b.global a hf c hn).2
  have h₂ := a.length_lo.trans
    (mul_le_mul hq (Nat.cast_le (α := ℝ) |>.mpr ht) (by positivity) (by positivity))
  exact h₁.not_ge (by exact_mod_cast h₂)

/-- Summing an initial segment over all offsets of a window. The zero
margins allow this exact identity even at the ends of the segment. -/
theorem sliding_eq {M d : ℕ} (F : ℕ → ℂ)
    (h₁ : ∀ t < d, F t = 0) (h₂ : ∀ t, M ≤ t → F t = 0) :
    (∑ x ∈ range M, ∑ u ∈ range d, F (x+u)) = d * ∑ t ∈ range M, F t := by
  rw [sum_comm]
  apply Eq.trans _ (show (∑ _ ∈ range d, ∑ t ∈ range M, F t) = _ by
    rw [sum_const,card_range,nsmul_eq_mul])
  refine sum_congr rfl fun u hu => ?_
  have hs := sum_Ico_eq_sum_range F u (u+M)
  rw [Nat.add_sub_cancel_left] at hs
  simp_rw [add_comm _ u]
  rw [← hs]
  have e₁ : (∑ t ∈ range u, F t) = 0 :=
    sum_eq_zero fun t ht => h₁ t ((mem_range.mp ht).trans (mem_range.mp hu))
  have e₂ : (∑ t ∈ Ico M (u+M), F t) = 0 :=
    sum_eq_zero fun t ht => h₂ t (mem_Ico.mp ht).1
  have e₃ := sum_range_add_sum_Ico F (show M ≤ u+M by omega)
  rw [e₂,add_zero] at e₃
  have e₄ := sum_range_add_sum_Ico F (show u ≤ u+M by omega)
  rw [e₁,zero_add] at e₄
  exact e₄.trans e₃.symm

def pair (A B : ℕ → ℂ) (p q t : ℕ) : ℂ := A (q*t) * conj (B (p*t))

def overlap (M : ℕ) (A B : ℕ → ℂ) (p q : ℕ) : ℂ :=
  ∑ t ∈ range M, pair A B p q t

def fluctuation (P : Finset ℕ) (j : ℕ) (A B : ℕ → ℂ) (p q t : ℕ) : ℂ :=
  ((ν P j t - 1:ℝ):ℂ) * pair A B p q t

/-- The arithmetic replacement input, requiring only products of two
individual tests on each short window. -/
def Discrepancy (P U : Finset ℕ) (j M d : ℕ) (f : ι → ℕ → ℂ) (κ : ℝ) : Prop :=
  ∀ p ∈ U, ∀ q ∈ U, ∀ i l : ℕ → ι, (∑ x ∈ range M,
    ‖∑ u ∈ range d, fluctuation P j (f (i x)) (f (l x)) p q (x+u)‖) ≤ κ * M * d

theorem Blocks.fluctuation_sum [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) {κ : ℝ}
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) {p : ℕ} (hp : p ∈ U) (hq : q ∈ U) :
    ‖∑ t ∈ range (length X Q), fluctuation P j (bundle c f) (bundle c f) p q t‖ ≤
      κ * length X Q := by
  let F := fluctuation P j (bundle c f) (bundle c f) p q
  have h₁ (t : ℕ) (ht : t < step h Q) : F t = 0 := by
    simp [F,fluctuation,pair,b.early_zero a hf c (g.band q hq).2 ht]
  have h₂ (t : ℕ) (ht : length X Q ≤ t) : F t = 0 := by
    simp [F,fluctuation,pair,b.late_zero a hf c (g.band q hq).1 ht]
  choose i hi using b.window a hf c (g.band q hq).2
  choose l hl using b.window a hf c (g.band p hp).2
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr a.step_pos)
  rw [mul_comm _ (step h Q:ℝ), ← Complex.norm_natCast (step h Q),← norm_mul,
    ← sliding_eq F h₁ h₂,Complex.norm_natCast]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (ha p hp q hq i l)
  refine sum_le_sum fun x _ => ?_
  have he : ∑ u ∈ range (step h Q), F (x+u) = c (i x) * conj (c (l x)) *
      ∑ u ∈ range (step h Q), fluctuation P j (f (i x)) (f (l x)) p q (x+u) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    unfold F fluctuation pair
    rw [hi x u hu,hl x u hu,map_mul]
    ring
  rw [he,norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (hc _))

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Expansion
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open Chowla.Levels.Band

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q : ℝ}
  {X h j M : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ} {A : ℕ → ℂ}

theorem energy_nonneg (P U : Finset ℕ) (j M : ℕ) (A : ℕ → ℂ) :
    0 ≤ energy M (ν P j) U A :=
  sum_nonneg fun _ _ => mul_nonneg (nu_nonneg ..) (sq_nonneg _)

theorem comb_pair (U : Finset ℕ) (A : ℕ → ℂ) (t : ℕ) :
    ((‖comb U A t‖^2:ℝ):ℂ) = ∑ p ∈ U, ∑ q ∈ U, rot q * conj (rot p) * pair A A p q t := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',comb,map_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun q _ => by rw [map_mul,pair]; ring

theorem energy_expand (hA : A 0 = 0) :
    (energy M (ν P j) U A:ℂ) =
      ∑ p ∈ U, ∑ q ∈ U, rot q * conj (rot p) * ((∑ t ∈ range M, fluctuation P j A A p q t) +
        overlap M A A p q) := by
  have he (m : ℕ) : ((ν P j m * ‖comb U A m‖^2:ℝ):ℂ) =
      ∑ p ∈ U, ∑ q ∈ U, rot q * conj (rot p) * (fluctuation P j A A p q m + pair A A p q m) := by
    rw [Complex.ofReal_mul,comb_pair,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by
      rw [fluctuation,Complex.ofReal_sub,Complex.ofReal_one]
      ring
  rw [energy,Complex.ofReal_sum]
  calc
    _ = ∑ m ∈ range M, ((ν P j m * ‖comb U A m‖^2:ℝ):ℂ) := by
      apply sum_subset (fun n hn => mem_range.mpr (mem_Ico.mp hn).2)
      intro n hn hn'
      have h : n = 0 := by
        by_contra hh
        exact hn' (mem_Ico.mpr ⟨Nat.pos_of_ne_zero hh,mem_range.mp hn⟩)
      simp [h,comb,hA]
    _ = _ := by
      simp only [he,overlap, ← sum_add_distrib, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem overlap_bundle (M p q : ℕ) (f : ι → ℕ → ℂ) (c : ι → ℂ)
    (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖overlap M (bundle c f) (bundle c f) p q‖ ≤
      ∑ i, ∑ l, ‖overlap M (f i) (f l) p q‖ := by
  have he : overlap M (bundle c f) (bundle c f) p q =
      ∑ i, ∑ l, c i * conj (c l) * overlap M (f i) (f l) p q := by
    simp only [overlap,pair,bundle,map_sum,sum_mul,mul_sum,map_mul]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun t _ => by ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l _
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (hc _))

def overlapSum (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) : ℝ :=
  ∑ p ∈ U, ∑ q ∈ U, ∑ i, ∑ l, ‖overlap M (f i) (f l) p q‖

theorem Blocks.erase [Nonempty ι] (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) {κ : ℝ}
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    energy (length X Q) (ν P j) U (bundle c f) ≤
      κ * length X Q * (U.card:ℝ)^2 + overlapSum (length X Q) U f := by
  let M := length X Q
  let A := bundle c f
  have hz : A 0 = 0 := b.early_zero a hf c (q := 1) (by
    have h := a.one
    push_cast
    linarith) (t := 0) a.step_pos
  rw [← Complex.norm_of_nonneg (energy_nonneg ..), energy_expand hz]
  apply le_trans (b := ∑ p ∈ U, ∑ q ∈ U, (κ * M + ∑ i, ∑ l, ‖overlap M (f i) (f l) p q‖))
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro p hp
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro q hq
    rw [norm_mul,norm_mul,Complex.norm_conj,norm_rot,norm_rot,one_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add (b.fluctuation_sum a g hf ha c hc hp hq)
      (overlap_bundle _ _ _ f c hc))
  · simp only [sum_add_distrib,sum_const,nsmul_eq_mul,M,overlapSum]
    exact le_of_eq (by ring)

theorem Blocks.overlaps [Nonempty ι] (act : Acts U) (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) {κ η : ℝ} (hη : 0 < η)
    (hb : η * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖)
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (hk : 128 * κ ≤ η^2) :
    3 * η^2 * height X h * width h Q * (U.card:ℝ)^2 ≤ overlapSum (length X Q) U f := by
  obtain ⟨c,hc,he⟩ := b.weighted act a g hf hη hb
  have hQ := a.qpos
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (b.erase a g hf ha c hc) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ Q * length X Q * (U.card:ℝ)^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right a.length_hi
    (show 0 ≤ η^2 * (U.card:ℝ)^2 by positivity)
  have h₄ := (eq_div_iff hQ.ne').mp a.y_width
  apply le_of_mul_le_mul_left _ hQ
  linarith only [h₁,h₂,h₃,mul_nonneg (sq_nonneg η)
    (show 0 ≤ (X:ℝ)*(U.card:ℝ)^2 by positivity),
    congrArg (fun x : ℝ => x * η^2 * (U.card:ℝ)^2) h₄]

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Location
/-! # Locality and multiplicity of the cofactor overlaps -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open Chowla.Lift

variable {ι : Type*} {P U : Finset ℕ} {Q : ℝ}
  {X h M p q : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ}

theorem nat_sep (m n : ℕ) (h : m ≠ n) : 1 ≤ |(m:ℝ) - n| := by
  rcases lt_or_gt_of_ne h with lt | gt
  · have h₁ : (m:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt lt
    linarith only [h₁,neg_le_abs ((m:ℝ)-n)]
  · have h₁ : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt gt
    linarith only [h₁,le_abs_self ((m:ℝ)-n)]

theorem overlap_le (a : Scale X h Q) {x : ℕ} {u v : ℕ → ℂ}
    (hs : Supported x h u) (hu : UnitTest u) (hv : UnitTest v) (hq : Q ≤ q) :
    ‖overlap M u v p q‖ ≤ 2 * width h Q := by
  let S := (range M).filter fun t => u (q*t) ≠ 0
  have ht : ∑ t ∈ range M, pair u v p q t = ∑ t ∈ S, pair u v p q t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hm'
    have he : u (q*m) = 0 := by
      by_contra hn
      exact hm' (mem_filter.mpr ⟨hm,hn⟩)
    simp [pair,he]
  have h₁ : ∀ t ∈ S, 0 ≤ (q:ℝ)*t-x ∧ (q:ℝ)*t-x ≤ h := by
    intro t ht
    obtain ⟨hl,hr⟩ := hs _ (mem_filter.mp ht).2
    exact ⟨sub_nonneg.mpr (by exact_mod_cast hl),
      (sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast hr.le))⟩
  have h₂ : ∀ t ∈ S, ∀ w ∈ S, |(t:ℝ)-w| ≤ width h Q := by
    intro t ht w hw
    have hq₀ := a.qpos
    rw [width,le_div_iff₀ hq₀,mul_comm]
    apply (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans
    rw [← abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q),← abs_mul,mul_sub,abs_le]
    constructor <;> linarith only [(h₁ t ht).1,(h₁ t ht).2,(h₁ w hw).1,(h₁ w hw).2]
  rw [overlap,ht]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _t ∈ S, (1:ℝ))
  · apply sum_le_sum
    intro t _
    rw [pair,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans (hv _)
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply (separated_count S Nat.cast nat_sep (zero_le_one.trans a.wide) h₂).trans
  linarith only [a.wide]

theorem supported_loc {x y : ℕ} {u v : ℕ → ℂ}
    (a : Scale X h Q) (hu : Supported x h u) (hv : Supported y h v)
    (hp : (p:ℝ) ≤ 2*Q) (hq : (q:ℝ) ≤ 2*Q) (he : overlap M u v p q ≠ 0) :
    |p * position h x - q * position h y| ≤ Q/10 := by
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hx₁,hx₂⟩ := hu (q*t) (left_ne_zero_of_mul ht)
  have hv' : v (p*t) ≠ 0 := fun h => ht (by simp [pair,h])
  obtain ⟨hy₁,hy₂⟩ := hv _ hv'
  have hu₁ : (p:ℝ)*x ≤ p*(q*t:ℝ) := by exact_mod_cast Nat.mul_le_mul_left p hx₁
  have hu₂ : (p:ℝ)*(q*t:ℝ) ≤ p*(x+h:ℝ) := by exact_mod_cast Nat.mul_le_mul_left p hx₂.le
  have hv₁ : (q:ℝ)*y ≤ q*(p*t:ℝ) := by exact_mod_cast Nat.mul_le_mul_left q hy₁
  have hv₂ : (q:ℝ)*(p*t:ℝ) ≤ q*(y+h:ℝ) := by exact_mod_cast Nat.mul_le_mul_left q hy₂.le
  have hh := a.hpos
  have hc : 0 < (100:ℝ)*h := by positivity
  have hp₁ := mul_le_mul_of_nonneg_right hp hh.le
  have hq₁ := mul_le_mul_of_nonneg_right hq hh.le
  have h₁ := mul_pos a.qpos hh
  rw [position,position,← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hc,
    div_le_iff₀ hc,abs_le]
  constructor <;> linarith only [hu₁,hu₂,hv₁,hv₂,hp₁,hq₁,h₁]

def live (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) : Edges ι :=
  fun i l => (U ×ˢ U).filter (fun pq => overlap M (f i) (f l) pq.1 pq.2 ≠ 0)

theorem mem_live {i l : ι} : (p,q) ∈ live M U f i l ↔
    p ∈ U ∧ q ∈ U ∧ overlap M (f i) (f l) p q ≠ 0 := by
  simp [live,and_assoc]

theorem Blocks.positions (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (M : ℕ) :
    Positions (live M U f) (fun i => position h (z i)) U (height X h) Q := by
  have hh := a.hpos
  have ht : 0 < 100*(h:ℝ) := by positivity
  refine ⟨a.one.trans a.small,a.one,?_,?_,g.outer,g.band,?_,?_⟩
  · intro i
    obtain ⟨hi,hj⟩ := b.extent i
    unfold height position
    rw [← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi) ht.le,
      div_le_div_of_nonneg_right (by exact_mod_cast hj.le) ht.le⟩
  · intro i l hne
    rw [position,position,← sub_div,abs_div,abs_of_pos ht,one_le_div ht]
    rcases b.sep _ _ hne with hl | hr
    · have h : (z i:ℝ)+100*h ≤ z l := by exact_mod_cast hl
      linarith only [h,neg_le_abs ((z i:ℝ)-z l)]
    · have h : (z l:ℝ)+100*h ≤ z i := by exact_mod_cast hr
      linarith only [h,le_abs_self ((z i:ℝ)-z l)]
  · intro i l p q he
    exact ⟨(mem_live.mp he).1,(mem_live.mp he).2.1⟩
  · intro i l p q he
    obtain ⟨hp,hq,hne⟩ := mem_live.mp he
    exact supported_loc a (hf _) (hf _) (g.band _ hp).2 (g.band _ hq).2 hne

theorem diag_iff {T : ι → ℝ} {Y : ℝ} {E : Edges ι} (hpos : Positions E T U Y Q)
    (hQ : Q ≤ Y) {i l : ι} (h : (p,q) ∈ E i l) : i = l ↔ p = q := by
  have he := hpos.loc h
  have hp := (hpos.band p (hpos.labels h).1).1
  have hq := hpos.qpos
  constructor
  · rintro rfl
    by_contra hne
    rw [← sub_mul,abs_mul,abs_of_pos (hpos.xpos i)] at he
    have h₁ := le_mul_of_one_le_left (hpos.xpos i).le (nat_sep p q hne)
    linarith only [he,h₁,(hpos.scale i).1,hQ,hq]
  · rintro rfl
    by_contra hne
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg p)] at he
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) p) (hpos.sep i l hne)
    linarith only [he,h₁,hp,hq]

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Edges
/-! # Counting significant labelled overlaps and excluding the diagonal -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open Chowla.Lift

variable {ι : Type*} {P U : Finset ℕ} {Q δ : ℝ}
  {X h M p q : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ} {i l : ι}

def strong (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) (δ : ℝ) : Edges ι :=
  fun i l => (live M U f i l).filter fun pq =>
    pq.1 ≠ pq.2 ∧ δ ≤ ‖overlap M (f i) (f l) pq.1 pq.2‖

def loops (E : Edges ι) : Edges ι :=
  fun i l => (E i l).filter fun pq => pq.1 = pq.2

theorem mem_strong : (p,q) ∈ strong M U f δ i l ↔
    (p,q) ∈ live M U f i l ∧ p ≠ q ∧ δ ≤ ‖overlap M (f i) (f l) p q‖ := by
  simp [strong]

theorem strong_sub : strong M U f δ ≤ live M U f :=
  fun _ _ => filter_subset ..

theorem overlap_symm (A B : ℕ → ℂ) (p q M : ℕ) :
    overlap M B A q p = conj (overlap M A B p q) := by
  simp only [overlap,pair,map_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem strong_balanced : Balanced (strong M U f δ) := by
  intro i l p q h
  obtain ⟨he,hpq,ht⟩ := mem_strong.mp h
  obtain ⟨hp,hq,hn⟩ := mem_live.mp he
  rw [mem_strong,mem_live,overlap_symm,RCLike.norm_conj]
  exact ⟨⟨hq,hp,by simpa using hn⟩,hpq.symm,ht⟩

variable [Fintype ι]

theorem count_max {E : Edges ι} {T : ι → ℝ} {Y : ℝ} (a : Positions E T U Y Q) :
    countEdges E univ univ ≤ 2*Y*(U.card:ℝ)^2 := by
  classical
  rw [count_rows]
  apply le_trans (b := ∑ _i : ι, (U.card:ℝ)^2)
  · exact sum_le_sum fun i _ => by exact_mod_cast a.labelling.row_le univ i
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (a.card_bound univ) (by positivity)

theorem loops_max {E : Edges ι} {T : ι → ℝ} {Y : ℝ} (a : Positions E T U Y Q) :
    countEdges (loops E) univ univ ≤ 2*Y*U.card := by
  classical
  rw [count_rows]
  have hr (i : ι) : (row (loops E) univ i).card ≤ U.card := by
    have hs : row (loops E) univ i ⊆ row E univ i := by
      rintro ⟨l,p,q⟩ h
      exact mem_row.mpr ⟨mem_univ _,(mem_filter.mp (mem_row.mp h).2).1⟩
    apply le_trans _ (card_image_le (s := U) (f := fun p => (p,p)))
    apply card_le_card_of_injOn Prod.snd _ ((a.labelling.row_inj _ _).mono hs)
    rintro ⟨l,p,q⟩ h
    obtain ⟨he,hpq⟩ := mem_filter.mp (mem_row.mp h).2
    exact mem_image.mpr ⟨p,(a.labels he).1,Prod.ext rfl hpq⟩
  apply le_trans (b := ∑ _i : ι, (U.card:ℝ))
  · exact sum_le_sum fun i _ => Nat.cast_le.mpr (hr i)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (a.card_bound univ) (by positivity)

theorem overlapSum_eq (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) :
    overlapSum M U f =
      ∑ i, ∑ l, ∑ pq ∈ live M U f i l, ‖overlap M (f i) (f l) pq.1 pq.2‖ := by
  unfold overlapSum
  rw [← sum_product']
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  symm
  apply sum_subset (filter_subset _ _)
  intro pq hp he
  have hn : overlap M (f i) (f l) pq.1 pq.2 = 0 := by
    by_contra h
    exact he (mem_filter.mpr ⟨hp,h⟩)
  simp [hn]

omit [Fintype ι] in theorem pair_sum_le (a : Scale X h Q)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 ≤ δ) (i l : ι) (M : ℕ) :
    (∑ pq ∈ live M U f i l, ‖overlap M (f i) (f l) pq.1 pq.2‖) ≤
      (live M U f i l).card * δ +
        (loops (live M U f) i l).card * (2 * width h Q) +
        (strong M U f δ i l).card * (2 * width h Q) := by
  let r := 2 * width h Q
  have hr : 0 ≤ r := by unfold r; linarith only [a.wide]
  let L := live M U f i l
  let H (pq : ℕ × ℕ) := pq.1 ≠ pq.2 ∧ δ ≤ ‖overlap M (f i) (f l) pq.1 pq.2‖
  apply le_trans (b := ∑ pq ∈ L, (δ + (if pq.1 = pq.2 then r else 0) +
      if H pq then r else 0))
  · refine sum_le_sum ?_
    rintro ⟨p,q⟩ hpq
    have hq := (mem_live.mp hpq).2.1
    have h₁ := overlap_le (M := M) (p := p) a (hf i) (hu i) (hu l) (g.band q hq).1
    change ‖overlap M (f i) (f l) p q‖ ≤ δ + (if p = q then r else 0) +
      if H (p,q) then r else 0
    by_cases ht : H (p,q)
    · rw [ite_eq_left ht]
      exact le_add_of_nonneg_of_le (add_nonneg hδ (by split <;> positivity)) h₁
    rw [ite_eq_right ht,add_zero]
    by_cases he : p = q
    · rw [ite_eq_left he]
      exact le_add_of_nonneg_of_le hδ h₁
    rw [ite_eq_right he,add_zero]
    exact (lt_of_not_ge fun h => ht ⟨he,h⟩).le
  · rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    exact le_rfl

theorem overlapSum_le (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 ≤ δ) (M : ℕ) :
    overlapSum M U f ≤ 2 * height X h * (U.card:ℝ)^2 * δ +
      2 * height X h * U.card * (2 * width h Q) +
      countEdges (strong M U f δ) univ univ * (2 * width h Q) := by
  have hs := b.positions a g hf M
  rw [overlapSum_eq]
  have ht := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    sum_le_sum (s := (univ : Finset ι)) fun l _ => pair_sum_le a g hf hu hδ i l M
  apply ht.trans
  have hw : 0 ≤ width h Q := zero_le_one.trans a.wide
  have h₁ := mul_le_mul_of_nonneg_right (count_max hs) hδ
  have h₂ := mul_le_mul_of_nonneg_right (loops_max hs) (show 0 ≤ 2*width h Q by positivity)
  simp only [sum_add_distrib,← sum_mul]
  simp only [countEdges,Nat.cast_sum] at h₁ h₂ ⊢
  exact add_le_add (add_le_add h₁ h₂) le_rfl

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Polynomial
/-! # Cyclic detection of polynomial phases -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Sieve OAI.Erdos3 Polynomial Real
open scoped BigOperators

variable {N a b j : ℕ} [NeZero N]

private def cutInput (f : ZMod N → ℂ) (a b : ℕ) : ZMod N → ℂ :=
  fun z => f z * finiteIndicator (cyclicInterval (a : ZMod N) (b-a)) z

private lemma outside (f : ZMod N → ℂ) (z : ZMod N)
    (hab : a ≤ b) (hb : b ≤ N) (hz : ¬ (a ≤ z.val ∧ z.val < b)) :
    cutInput f a b z = 0 := by
  simp [cutInput,finiteIndicator,mem_cyclicInterval_representatives a b hab hb,hz]

/-- On an interval shorter than half the period or on a single point,
a translation turns the polynomial into one on an initial segment. -/
private lemma polynomial_cut_gowers (f : ZMod N → ℂ)
    (hab : a ≤ b) (hb : b ≤ N) (hw : 2*(b-a) ≤ N ∨ b ≤ a+1)
    (F : Polynomial ℝ) (hf : F.natDegree ≤ j) :
    gowersNorm (j+1) (fun x => ePhase (F.eval x.val) * cutInput f a b x) =
      gowersNorm (j+1) (cutInput f a b) := by
  rcases hw with hw | hw
  · let g (x : ZMod N) := cutInput f a b (a+x)
    have hg (x : ZMod N) (hx : b-a ≤ x.val) : g x = 0 := by
      have hn : (a:ZMod N)+x ∉ cyclicInterval (a:ZMod N) (b-a) := by
        intro he
        obtain ⟨k,hk,hke⟩ := mem_image.mp he
        have hkn := mem_range.mp hk
        have heq : (k:ZMod N) = x := add_left_cancel hke
        rw [← heq, ZMod.val_natCast_of_lt (by omega : k < N)] at hx
        omega
      simp [g,cutInput,finiteIndicator,hn]
    have he : (fun x : ZMod N => ePhase (F.eval ((a:ZMod N)+x).val) * g x) =
        (fun x => ePhase ((taylor (a:ℝ) F).eval x.val) * g x) := by
      funext x
      rcases lt_or_ge x.val (b-a) with hx|hx
      · have ha : ((a:ZMod N)+x).val = a+x.val := by
          rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : a < N), Nat.mod_eq_of_lt (by omega)]
        rw [ha, taylor_eval,Nat.cast_add,add_comm (a:ℝ)]
      · rw [hg x hx,mul_zero,mul_zero]
    rw [← gowersNorm_translate _ _ (a:ZMod N)]
    change gowersNorm (j+1) (fun x => ePhase (F.eval ((a:ZMod N)+x).val) * g x) = _
    rw [he,gowersNorm_polynomial hw _ ((natDegree_taylor F (a:ℝ)).le.trans hf) g hg]
    exact gowersNorm_translate _ (cutInput f a b) a
  · have he : (fun x => ePhase (F.eval x.val) * cutInput f a b x) =
        (fun x => ePhase (F.eval a) * cutInput f a b x) := by
      funext x
      by_cases hx : a ≤ x.val ∧ x.val < b
      · rw [show x.val = a by omega]
      · rw [outside f x hab hb hx,mul_zero,mul_zero]
    rw [he,gowersNorm_const_mul,norm_ePhase,one_mul]

private lemma norm_cut (f : ZMod N → ℂ)
    (hab : a ≤ b) (hb : b ≤ N) (hw : 2*(b-a) ≤ N ∨ b ≤ a+1)
    (F : Polynomial ℝ) (hf : F.natDegree ≤ j) :
    ‖finiteCorrelation univ (cutInput f a b) (fun x => ePhase (F.eval x.val))‖ ≤
      gowersNorm (j+1) (cutInput f a b) := by
  have hs := norm_expect_le_gowersNorm j
    (fun x : ZMod N => ePhase ((-F).eval x.val) * cutInput f a b x)
  rw [polynomial_cut_gowers f hab hb hw _ (by simpa using hf)] at hs
  refine le_trans (le_of_eq (congrArg norm (expect_congr rfl fun x _ => ?_))) hs
  rw [eval_neg,← zero_sub,ePhase_sub,ePhase_zero,one_mul,mul_comm]

private lemma decompose (f : ZMod N → ℂ) (u : ZMod N → ℂ) :
    finiteCorrelation univ f u =
      finiteCorrelation univ (cutInput f 0 (N/2)) u +
      finiteCorrelation univ (cutInput f (N/2) (2*(N/2))) u +
      finiteCorrelation univ (cutInput f (2*(N/2)) N) u := by
  have h₁ : N/2 ≤ 2*(N/2) := by omega
  have h₂ : 2*(N/2) ≤ N := by omega
  have h₃ : N/2 ≤ N := h₁.trans h₂
  unfold finiteCorrelation
  simp only [← Finset.expect_add_distrib]
  apply expect_congr rfl
  intro x _
  rw [← add_mul,← add_mul]
  congr 1
  simp only [cutInput, finiteIndicator,mem_cyclicInterval_representatives _ _ (Nat.zero_le _) h₃,
    mem_cyclicInterval_representatives _ _ h₁ h₂,
    mem_cyclicInterval_representatives _ _ h₂ le_rfl]
  have := ZMod.val_lt x
  split_ifs <;> first | omega | ring

/-- Taking one of three intervals preserves a fixed fraction of any
global correlation. The third piece contains at most one point. -/
private lemma polynomial_detect (s : ℕ) (F : Polynomial ℝ) (hf : F.natDegree ≤ s+1)
    (f : ZMod N → ℂ) (hunit : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : 3*η ≤ ‖finiteCorrelation univ f (fun x => ePhase (F.eval x.val))‖) :
    (η / 2) ^ (2 ^ (s + 2) + 1) / 4 ≤ gowersNorm (s+2) f := by
  by_contra! h
  let u (x : ZMod N) := ePhase (F.eval x.val)
  have hs (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (hw : 2*(b-a) ≤ N ∨ b ≤ a+1) :
      ‖finiteCorrelation univ (cutInput f a b) u‖ < η := by
    by_contra! ht
    have hcut := ht.trans (norm_cut f hab hb hw F hf)
    exact h.not_ge (gowersNorm_transfer_cyclicInterval s f hunit (a:ZMod N) (b-a) hη hη1 hcut)
  change 3*η ≤ ‖finiteCorrelation univ f u‖ at hc
  rw [decompose f u] at hc
  have h₁ := hs 0 (N/2) (Nat.zero_le _) (by omega) (Or.inl (by omega))
  have h₂ := hs (N/2) (2*(N/2)) (by omega) (by omega) (Or.inl (by omega))
  have h₃ := hs (2*(N/2)) N (by omega) le_rfl (Or.inr (by omega))
  exact (hc.trans_lt ((norm_add_le _ _).trans_lt (add_lt_add
    ((norm_add_le _ _).trans_lt (add_lt_add h₁ h₂)) h₃))).not_ge (by linarith)

/-- The cyclic witness uses the same detector budget as the nilpotent
case. Coefficients need not be rational with denominator dividing N. -/
theorem exists_cyclic_poly (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ F : Polynomial ℝ, F.natDegree ≤ d →
      Direct.CyclicWitness d c p (fun n : ℤ => ePhase (F.eval n)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨c,hc,hbound⟩ := exists_cyclicDetectionBudget_bound s 1
  refine ⟨c,hc,?_⟩
  intro p hp F hf N _ f hunit hcor
  refine (Real.exp_le_exp.mpr (neg_le_neg (hbound (p+8) (by positivity)))).trans
    ((cyclic_transfer_exponential s 1 (p+8)).trans ?_)
  have hlow : p+8+8 ≤ cyclicCutoffBudget s 1 (p+8) := by
    unfold cyclicCutoffBudget
    rw [pow_one]
    have h₁ : (1:ℝ) ≤ ((2^(s+2) : ℕ):ℝ) := by exact_mod_cast Nat.one_le_two_pow
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) 1))
      ((le_mul_of_one_le_left (by positivity) h₁).trans (le_add_of_nonneg_left (by positivity)))
  apply polynomial_detect s F hf f hunit (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith only [hlow,hp]))
  simp only [Int.cast_natCast] at hcor
  have he := (Real.exp_le_exp.mpr (show -cyclicCutoffBudget s 1 (p+8) ≤ -(p+8)-8 by
    linarith only [hlow])).trans (exp_sub_eight_le_eighth_exp (-(p+8)))
  linarith only [he,hcor,Real.exp_pos (-(p+8))]

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Selection
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open Chowla.Levels.Band

variable {P U : Finset ℕ} {Q ε : ℝ} {X h j : ℕ} {f : ℕ → ℕ → ℂ}

theorem norm_score {x : ℕ} (hf : UnitTest (f x)) :
    ‖score P U j h x (f x)‖ ≤ blockMass P U j h x := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  rw [norm_mul,F,mul_assoc,← Complex.ofReal_mul,mul_comm (mark U n),
    ← weight, norm_mul, Complex.norm_of_nonneg (weight_nonneg P U j n)]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (weight_nonneg ..)) (hf n)).trans
    (mul_le_of_le_one_left (weight_nonneg P U j n) (signalAt_bound n))

def Good (P U : Finset ℕ) (j h : ℕ) (f : ℕ → ℕ → ℂ) (ε : ℝ) (x : ℕ) : Prop :=
  (ε/4)*h ≤ ‖score P U j h x (f x)‖ ∧ blockMass P U j h x ≤ 2*h

open scoped Classical in
theorem score_dom {x : ℕ} (hf : UnitTest (f x)) (he : 0 < ε) :
    ‖score P U j h x (f x)‖ ≤
      (ε/4)*h + (if Good P U j h f ε x then 2*(h:ℝ) else 0) +
        2 * |blockMass P U j h x - h| := by
  have h₁ : 0 ≤ (ε/4)*h := by positivity
  have h₂ := abs_nonneg (blockMass P U j h x - h)
  split
  · next hy => linarith only [norm_score (P := P) (U := U) (j := j) (h := h) hf,hy.2,h₁,h₂]
  · next hy =>
    unfold Good at hy
    push Not at hy
    by_cases hsmall : (ε/4)*h ≤ ‖score P U j h x (f x)‖
    · linarith only [hy hsmall,norm_score (P := P) (U := U) (j := j) (h := h) hf,h₁,
        le_abs_self (blockMass P U j h x - h)]
    · linarith only [le_of_not_ge hsmall,h₂]

open scoped Classical in
theorem good_many (hh : 0 < h) (he : 0 < ε)
    (hf : ∀ x ∈ Ico X (2*X), UnitTest (f x))
    (hc : ε * X * h ≤ ∑ x ∈ Ico X (2*X), ‖score P U j h x (f x)‖)
    (hm : (∑ x ∈ Ico X (2*X), |blockMass P U j h x - h|) ≤ ε * X * h / 8) :
    (ε/4)*X ≤ (((Ico X (2*X)).filter (Good P U j h f ε)).card:ℝ) := by
  have hu := hc.trans (sum_le_sum (fun x hx => score_dom (P := P) (U := U) (j := j)
    (h := h) (hf x hx) he))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum, ← sum_filter,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.card_Ico,show 2*X-X=X by omega] at hu
  rw [← mul_sum] at hu
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hh)
  linarith only [hu,hm]

theorem residue_sep {x y k : ℕ} (hne : x ≠ y) (he : x % k = y % k) :
    x + k ≤ y ∨ y + k ≤ x := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp he)
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp he.symm)
    omega

theorem separate (hh : 0 < h) {S : Finset ℕ} (hs : S ⊆ Ico X (2*X))
    (hc : ε*X ≤ S.card) :
    ∃ V ⊆ S, ε * height X h ≤ V.card ∧ Blocks X h (fun x : V => x.val) := by
  have hh' : 0 < 100*h := Nat.mul_pos (by decide) hh
  have hm : ∀ x ∈ S, x % (100*h) ∈ range (100*h) := fun _ _ =>
    mem_range.mpr (Nat.mod_lt _ hh')
  have h₁ : (range (100*h)).card • (ε*height X h) ≤ (S.card:ℝ) := by
    rw [card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,height,position]
    apply le_trans _ hc
    exact le_of_eq (by field_simp)
  obtain ⟨r, _, hr⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm
    (nonempty_range_iff.mpr hh'.ne') h₁
  refine ⟨S.filter (fun x => x % (100*h) = r),filter_subset _ _, hr,?_,?_⟩
  · exact fun x => mem_Ico.mp (hs (mem_filter.mp x.property).1)
  · intro x y hne
    exact residue_sep (Subtype.val_injective.ne hne)
      ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm)

theorem select_blocks (hh : 0 < h) (he : 0 < ε)
    (hf : ∀ x ∈ Ico X (2*X), UnitTest (f x))
    (hc : ε * X * h ≤ ∑ x ∈ Ico X (2*X), ‖score P U j h x (f x)‖)
    (hm : (∑ x ∈ Ico X (2*X), |blockMass P U j h x - h|) ≤ ε * X * h / 8) :
    ∃ V ⊆ Ico X (2*X), (ε/4) * height X h ≤ V.card ∧
      Blocks X h (fun x : V => x.val) ∧ ∀ x ∈ V, Good P U j h f ε x := by
  classical
  obtain ⟨V,hV,hb,hz⟩ := separate hh (filter_subset _ _) (good_many hh he hf hc hm)
  exact ⟨V,hV.trans (filter_subset _ _),hb,hz,fun _ hx => (mem_filter.mp (hV hx)).2⟩

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Graph
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open Chowla.Lift

structure Graph {ι : Type*} [Fintype ι] (E : Edges ι) (z : ι → ℕ)
    (f : ι → ℕ → ℂ) (U : Finset ℕ) (X h : ℕ) (Q δ : ℝ) : Prop where
  positions : Positions E (fun i => position h (z i)) U (height X h) Q
  balanced : Balanced E
  dense : δ * height X h * (U.card:ℝ)^2 ≤ countEdges E univ univ
  off : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → i ≠ l ∧ p ≠ q
  large : ∀ ⦃i l p q⦄, (p,q) ∈ E i l →
    δ * width h Q ≤ ‖overlap (length X Q) (f i) (f l) p q‖

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q σ δ η κ : ℝ}
  {X h j : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ}

theorem graph_of_overlap (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hn : 4 ≤ η^2 * U.card)
    (ha : 3 * η^2 * height X h * width h Q * (U.card:ℝ)^2 ≤
      overlapSum (length X Q) U f) :
    Graph (strong (length X Q) U f (η^2/4 * width h Q)) z f U X h Q (η^2/4) := by
  have hs := b.positions a g hf (length X Q)
  refine ⟨hs.sub strong_sub,strong_balanced,?_,?_,?_⟩
  · have hw : 0 < width h Q := zero_lt_one.trans_le a.wide
    have hy := a.ypos
    have ht := ha.trans (overlapSum_le a b g hf hu
      (show 0 ≤ η^2/4 * width h Q by positivity) _)
    apply le_of_mul_le_mul_right _ hw
    have h₁ := mul_le_mul_of_nonneg_right hn
      (show 0 ≤ height X h * width h Q * U.card by positivity)
    linarith only [ht,h₁,show 0 ≤ η^2 * height X h * width h Q * (U.card:ℝ)^2 by positivity]
  · intro i l p q he
    obtain ⟨h₁,h₂,_⟩ := mem_strong.mp he
    exact ⟨(diag_iff hs a.small h₁).not.mpr h₂,h₂⟩
  · exact fun _ _ _ _ he => (mem_strong.mp he).2.2

theorem extract {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (act : Acts U) (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hη : 0 < η)
    (hb : η * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖)
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (hk : 128 * κ ≤ η^2) (hn : 4 ≤ η^2 * U.card) :
    ∃ E, Graph E z f U X h Q (η^2/4) := by
  have : Nonempty ι := by
    by_contra! h
    have ht := a.xpos
    have h₁ : 0 < η * X := by positivity
    simpa using (not_le_of_gt h₁) (by simpa using hb)
  exact ⟨_, graph_of_overlap a b g hf hu hn (b.overlaps act a g hf hη hb ha hk)⟩

theorem extract_per_vertex {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (act : Acts U) (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 < δ) (hσ : 0 < σ) (hv : δ * height X h ≤ Fintype.card ι)
    (hb : ∀ i, σ*h ≤ ‖score P U j h (z i) (f i)‖)
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (hk : 128 * κ ≤ (δ * σ / 100)^2) (hn : 4 ≤ (δ * σ / 100)^2 * U.card) :
    ∃ E, Graph E z f U X h Q ((δ * σ / 100)^2/4) :=
  extract act a b g hf hu (by positivity) (score_lower a hδ hσ hv hb) ha hk hn

end Chowla.MarkedGraph
end
end

-- Chowla.Pair.Cofactor
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open scoped ComplexConjugate BigOperators
open MarkedGraph Real

/-- A cutoff test with one periodic multiplier.  This part of the
comparison does not need information about nilmanifolds. -/
def Cutoff (h : ℕ) (r : ℝ) (u : ℕ) (f A : ℕ → ℂ) : Prop :=
  ∃ l t m : ℕ, u ≤ l ∧ l ≤ t ∧ t ≤ u+h ∧ 0 < m ∧ (m:ℝ) ≤ exp r ∧
    ∃ ψ : ℕ → ℂ, Function.Periodic ψ m ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l t then ψ n * A n else 0

/-- Dilate the two endpoints, pass to their intersection, and strip
the two multipliers at once. Both physical origins stay in their blocks. -/
theorem cofactor {h u v p q N : ℕ} {Q r w : ℝ}
    {f g A D : ℕ → ℂ} (hf : Cutoff h r u f A) (hg : Cutoff h r v g D)
    (hQ : 0 < Q) (hq : Q ≤ q) (hH : 1 ≤ width h Q)
    (hw : 0 < w) (he : w ≤ ‖overlap N f g p q‖) :
    ∃ b m n : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
      0 < m ∧ (m:ℝ) ≤ exp (2*r) ∧ 0 < n ∧ (n:ℝ) ≤ 2 * width h Q ∧
      w ≤ m * ‖∑ i ∈ range n, pair A D p q (b+m*i)‖ := by
  obtain ⟨l,t,k,hl,_,ht,hk,hk',ψ,hψ,hψ',hψf⟩ := hf
  obtain ⟨l',t',k',hl',_,ht',hK,hK',φ,hφ,hφ',hφg⟩ := hg
  let keep := fun a : ℕ => q*a ∈ Ico l t ∧ p*a ∈ Ico l' t'
  let S := (range N).filter keep
  let m := k*k'
  let χ := fun a : ℕ => ψ (q*a) * conj (φ (p*a))
  have hχ : Function.Periodic χ m := by
    intro a
    have h₁ := hψ.nat_mul (q*k') (q*a)
    have h₂ := hφ.nat_mul (p*k) (p*a)
    rw [Nat.cast_id, show q*k'*k = q*m by unfold m; ring] at h₁
    rw [Nat.cast_id, show p*k*k' = p*m by unfold m; ring] at h₂
    unfold χ
    rw [Nat.mul_add,Nat.mul_add,h₁,h₂]
  have hχ' (a : ℕ) : ‖χ a‖ ≤ 1 := by
    unfold χ
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' _)).trans (hφ' _)
  have hS (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (c : ℕ)
      (hac : a ≤ c) (hcb : c ≤ b) : c ∈ S := by
    obtain ⟨_,ha₁,ha₂⟩ := mem_filter.mp ha
    obtain ⟨hb,hb₁,hb₂⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (hcb.trans_lt (mem_range.mp hb)),
      mem_Ico.mpr ⟨(mem_Ico.mp ha₁).1.trans (Nat.mul_le_mul_left _ hac),
        (Nat.mul_le_mul_left _ hcb).trans_lt (mem_Ico.mp hb₁).2⟩,
      mem_Ico.mpr ⟨(mem_Ico.mp ha₂).1.trans (Nat.mul_le_mul_left _ hac),
        (Nat.mul_le_mul_left _ hcb).trans_lt (mem_Ico.mp hb₂).2⟩⟩
  have hsum : overlap N f g p q = ∑ i ∈ S, χ i * pair A D p q i := by
    unfold S overlap
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases h₁ : q*a ∈ Ico l t <;> by_cases h₂ : p*a ∈ Ico l' t' <;>
      simp [pair,hψf,hφg,h₁,h₂,χ]
    ring
  rw [hsum] at he
  have hm : 0 < m := Nat.mul_pos hk hK
  obtain ⟨b,n,hb,hn,hc,hs⟩ := strip hm hS hχ hχ' hw he
  have hbq := mem_Ico.mp (mem_filter.mp hb).2.1
  have hbp := mem_Ico.mp (mem_filter.mp hb).2.2
  refine ⟨b,m,n,hl.trans hbq.1,hbq.2.trans_le ht,hl'.trans hbp.1,hbp.2.trans_le ht',
    hm,?_,hn,?_,hs⟩
  · rw [show m = k*k' from rfl,Nat.cast_mul,two_mul,exp_add]
    exact mul_le_mul hk' hK' (Nat.cast_nonneg _) (exp_pos _).le
  · have hcq := (mem_Ico.mp (mem_filter.mp hc).2.1).2.trans_le ht
    have hi : q * (n-1) ≤ h := by
      have h₁ := hl.trans hbq.1
      have h₂ := Nat.mul_le_mul_left q (Nat.le_mul_of_pos_left (n-1) hm)
      rw [Nat.mul_add] at hcq
      omega
    have hz : ((n-1:ℕ):ℝ) ≤ width h Q := by
      apply (le_div_iff₀ hQ).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans (by exact_mod_cast hi)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hz
    linarith

/-- Conversion from raw edge weight to a bias on a sufficiently long
progression. The logarithmic losses include both periods. -/
theorem density {n m : ℕ} {r R H δ : ℝ} (hr : 1 ≤ r) (hR : 4*r ≤ R)
    (hδ : exp (-r) ≤ δ) (hH : 0 < H) (hm : (m:ℝ) ≤ exp (2*r))
    (hn : 0 < n) (hu : (n:ℝ) ≤ 2*H) {F : ℕ → ℂ} (hF : ∀ i, ‖F i‖ ≤ 1)
    (hh : δ * H ≤ m * ‖∑ i ∈ range n, F i‖) :
    (m:ℝ) ≤ exp R ∧ exp (-R)*H ≤ n ∧ (n:ℝ) ≤ exp R*H ∧
    exp (-R) ≤ ‖𝔼 i ∈ range n, F i‖ := by
  have h₂ : 2 ≤ exp r := by linarith [add_one_le_exp r]
  have h₃ : exp (-3*r)*H ≤ ‖∑ i ∈ range n, F i‖ := by
    apply le_of_mul_le_mul_left _ (exp_pos (2*r))
    rw [← mul_assoc,← exp_add,show 2*r + -3*r = -r by ring]
    exact (mul_le_mul_of_nonneg_right hδ hH.le).trans
      (hh.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
  refine ⟨hm.trans (exp_le_exp.mpr (by linarith)), ?_,
    hu.trans (mul_le_mul_of_nonneg_right (h₂.trans (exp_le_exp.mpr (by linarith))) hH.le),?_⟩
  · calc
      _ ≤ exp (-3*r)*H := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hH.le
      _ ≤ ‖∑ i ∈ range n, F i‖ := h₃
      _ ≤ ∑ i ∈ range n, ‖F i‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ range n, (1:ℝ) := sum_le_sum (fun i _ => hF i)
      _ = _ := by simp
  · rw [expect_eq_sum_div_card,norm_div,card_range,Complex.norm_natCast]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ exp (-R)*(exp r*H) := mul_le_mul_of_nonneg_left
        (hu.trans (mul_le_mul_of_nonneg_right h₂ hH.le)) (exp_pos _).le
      _ = exp (-R+r)*H := by rw [← mul_assoc,← exp_add]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hH.le).trans h₃

end Chowla.Pair
end
end

-- Chowla.Bipartition.Graph
/-! # Retaining the graph bounds under a common rational identification -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph

variable {α γ ι : Type*} [Fintype α] {E F : Edges α} {z : α → ℕ}
    {f : α → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ T : ℝ}

theorem retain (g : Graph E z f U X h Q δ) (he : 0 ≤ δ) (ht : 1 ≤ T)
    (hs : F ≤ E) (hbal : Balanced F)
    (hm : countEdges E univ univ ≤ T * countEdges F univ univ) :
    Graph F z f U X h Q (δ/T) := by
  have hp := zero_lt_one.trans_le ht
  refine ⟨g.positions.sub hs,hbal,?_,fun i l _ _ e => g.off (hs i l e),?_⟩
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm _ T]
    exact g.dense.trans hm
  intro i l p q e
  have hq := g.positions.qpos
  exact (mul_le_mul_of_nonneg_right (div_le_self he ht)
    (show 0 ≤ MarkedGraph.width h Q by unfold MarkedGraph.width; positivity)).trans (g.large (hs i l e))

variable [Fintype ι] {B : Bracket ι} {C : Finset γ} {b : γ → ℕ}
    {H K K' : ℝ} {d : ℕ} {v : γ → Bool → α → ℕ → ι → ℝ}
    {w : γ → Bool → α → ℕ → ℝ}

/-- The graph keeps the original physical overlaps and a symmetric
family of two-step comparisons in the transformed coordinates. -/
theorem selectGraph (g : Graph E z f U X h Q δ) (he : 0 < δ) (hU : 0 < U.card)
    (ht : 1 ≤ T) (ht' : 2*(C.card:ℝ) ≤ T)
    (hh : 0 < H) (hK : 0 ≤ K) (h₁ : K ≤ K') (h₂ : reverseCost d K ≤ K')
    (hedge : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∃ a ∈ C,
      DirectedEdge B d (b a) (v a) (w a) (fun i => position h (z i)) Q H K i l p q) :
    ∃ a ∈ C, ∃ σ : α → Bool, ∃ D : Edges α, D ≤ E ∧
      Graph D z f U X h Q (δ/T) ∧
      Raw B d (b a) D (fun i => position h (z i))
        (fun i => v a (σ i) i) (fun i => w a (σ i) i) Q H K' := by
  have hy := g.positions.ypos
  have hc : 0 < countEdges E univ univ := lt_of_lt_of_le (by positivity) g.dense
  obtain ⟨a,ha,σ,D,hs,hb,hc,hr⟩ := selectRaw g.positions g.balanced
    (fun _ _ _ _ e => (g.off e).1) hc hh hK h₁ h₂ hedge
  have hd : 0 ≤ countEdges D univ univ := by unfold countEdges; positivity
  exact ⟨a,ha,σ,D,hs,retain g he.le ht hs hb
    (hc.trans (mul_le_mul_of_nonneg_right ht' hd)),hr⟩

end Chowla.Bipartition
end
end

-- Chowla.Forbidden.Graph
/-! # Removing forbidden labels from the actual graph of tests -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.MarkedGraph
open scoped Classical
namespace Chowla.Forbidden

variable {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ : ℝ}

private def banned (E : Edges ι) (B : ι → Finset ℕ) : Finset (Arc ι) :=
  univ.biUnion fun x => ((row E univ x).filter fun a =>
    a.2.1 ∈ B x ∨ a.2.2 ∈ B x).image (Prod.mk x)

private lemma mem_banned {x y : ι} {p q : ℕ} {B : ι → Finset ℕ} :
    (x,y,p,q) ∈ banned E B ↔ (p,q) ∈ E x y ∧ (p ∈ B x ∨ q ∈ B x) := by
  simp [banned]

private lemma banned_bound (a : Labelling E U) (B : ι → Finset ℕ) :
    ((banned E B).card : ℝ) ≤ 2 * (∑ i, ((B i).card : ℝ)) * U.card := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,mul_sum,sum_mul]
  refine sum_le_sum fun x _ => ?_
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  let S := (row E univ x).filter fun a => a.2.1 ∈ B x ∨ a.2.2 ∈ B x
  have hle := a.delete_cost univ x (B x) (B x) false S
    (filter_subset _ _) (fun z hz => (mem_filter.mp hz).2.imp_right Or.inl)
  apply (Nat.cast_le.mpr hle).trans
  simp only [Bool.toNat_false,add_zero,Nat.cast_mul,← two_mul]
  exact le_rfl

/-- A weighted cost bound suffices. This allows a few vertices to lose
every label, while all other vertices lose only the exceptional ones. -/
theorem prune (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ) (B : ι → Finset ℕ)
    (hb : 8 * (∑ i, ((B i).card : ℝ)) ≤ δ * height X h * U.card) :
    ∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      ∀ ⦃i l p q⦄, (p,q) ∈ E' i l → p ∉ B i ∧ q ∉ B i ∧ q ∉ B l ∧ p ∉ B l := by
  let D := banned E B
  have hsub := remove_le E D
  refine ⟨remove E D,hsub,⟨a.positions.sub hsub,a.balanced.remove D,?_,?_,?_⟩,?_⟩
  · have hc := banned_bound a.positions.labelling B
    have hd := remove_cost E D
    have he := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) U.card)
    change (D.card : ℝ) ≤ _ at hc
    linarith only [a.dense,hc,hd,he]
  · exact fun _ _ _ _ he => a.off (hsub _ _ he)
  · intro i l p q he
    have hq := a.positions.qpos
    exact (mul_le_mul_of_nonneg_right (half_le_self hδ)
      (show 0 ≤ MarkedGraph.width h Q by unfold MarkedGraph.width; positivity)).trans (a.large (hsub _ _ he))
  intro i l p q he
  obtain ⟨he',h₁,h₂⟩ := mem_remove.mp he
  have hx : ¬(p ∈ B i ∨ q ∈ B i) := fun hx => h₁ (mem_banned.mpr ⟨he',hx⟩)
  have hy : ¬(q ∈ B l ∨ p ∈ B l) := fun hy => h₂ (mem_banned.mpr ⟨a.balanced he',hy⟩)
  exact ⟨(not_or.mp hx).1,(not_or.mp hx).2,not_or.mp hy⟩

/-- Delete both directions at an exceptional set V and both labels at
both endpoints everywhere else. Cost is polynomial in the label bound. -/
theorem prune_outside (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ)
    (V : Finset ι) (B : ι → Finset ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hv : 16 * (V.card : ℝ) ≤ δ * height X h)
    (hk : 32 * K ≤ δ * U.card)
    (hb : ∀ i ∉ V, ((B i).card : ℝ) ≤ K) :
    ∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      ∀ ⦃i l p q⦄, (p,q) ∈ E' i l → i ∉ V ∧ l ∉ V ∧
        p ∉ B i ∧ q ∉ B i ∧ q ∉ B l ∧ p ∉ B l := by
  let C (i : ι) := if i ∈ V then U else B i
  have hc : (∑ i, ((C i).card : ℝ)) ≤ V.card * (U.card : ℝ) +
      (univ : Finset ι).card * K := by
    calc
      _ ≤ ∑ i, ((if i ∈ V then (U.card : ℝ) else 0) + K) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ V
        · simpa only [C,ite_eq_left hi] using le_add_of_nonneg_right (a := (U.card : ℝ)) hK
        simpa only [C,ite_eq_right hi,zero_add] using hb i hi
      _ = _ := by
        rw [sum_add_distrib,← sum_filter]
        simp
  have hmass : 8 * (∑ i, ((C i).card : ℝ)) ≤ δ * height X h * U.card := by
    have h₁ := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) U.card)
    have h₂ := mul_le_mul_of_nonneg_right hk a.positions.ypos.le
    have h₃ := mul_le_mul_of_nonneg_right (a.positions.card_bound univ) hK
    linarith only [hc,h₁,h₂,h₃]
  obtain ⟨E',hs,ha,he⟩ := prune a hδ C hmass
  refine ⟨E',hs,ha,?_⟩
  intro i l p q hm
  have ht := he hm
  obtain ⟨hp,hq⟩ := ha.positions.labels hm
  have hi : i ∉ V := fun hi => ht.1 (by simpa only [C,ite_eq_left hi] using hp)
  have hl : l ∉ V := fun hl => ht.2.2.1 (by simpa only [C,ite_eq_left hl] using hq)
  exact ⟨hi,hl,by simpa only [C,ite_eq_right hi,ite_eq_right hl] using ht⟩

end Chowla.Forbidden
end
end

-- Chowla.Forbidden.Forms
/-! # Counting possible horizontal forms and denominators -/

noncomputable section
noncomputable section
open Finset Module OAI.Erdos3 Chowla.Subdirect
open scoped Classical
namespace Chowla.Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

def formBound (m H : ℕ) := ((2 * H + 1) * (H + 1)) ^ m

def candidates (e : Basis (Fin m) ℚ L) (H : ℕ) : Set (L →ₗ[ℚ] ℚ) :=
  {χ | χ ≠ 0 ∧ Horizontal χ ∧ FormHeight e χ H}

lemma count (e : Basis (Fin m) ℚ L) (H : ℕ) :
    (candidates e H).Finite ∧ (candidates e H).ncard ≤ formBound m H := by
  let f : candidates e H → (Fin m → ↥(boundedRationalCandidates H)) :=
    fun χ i => ⟨χ.val (e i),mem_boundedRationalCandidates (χ.property.2.2 i)⟩
  have hf : Function.Injective f := by
    intro χ ψ he
    apply Subtype.ext
    apply e.ext
    intro i
    exact congrArg Subtype.val (congrFun he i)
  let : Finite (candidates e H) := Finite.of_injective f hf
  have hc := Nat.card_le_card_of_injective f hf
  refine ⟨Set.toFinite _,?_⟩
  have ht : (candidates e H).ncard ≤ (boundedRationalCandidates H).card ^ m := by
    simpa only [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using hc
  exact ht.trans (Nat.pow_le_pow_left (boundedRationalCandidates_card H) m)

/-- Actual nonzero horizontal rational characters in the coefficient box. -/
def forms (e : Basis (Fin m) ℚ L) (H : ℕ) : Finset (L →ₗ[ℚ] ℚ) :=
  (count e H).1.toFinset

variable {e : Basis (Fin m) ℚ L} {H : ℕ} {χ : L →ₗ[ℚ] ℚ}

@[simp] theorem mem_forms :
    χ ∈ forms e H ↔ χ ≠ 0 ∧ Horizontal χ ∧ FormHeight e χ H := by
  rw [forms,Set.Finite.mem_toFinset]
  rfl

theorem card_forms (e : Basis (Fin m) ℚ L) (H : ℕ) :
    (forms e H).card ≤ formBound m H := by
  rw [forms,← Set.ncard_eq_toFinset_card _ (count e H).1]
  exact (count e H).2

theorem mem_forms_exp {p : ℝ} :
    χ ∈ forms e ⌊Real.exp p⌋₊ ↔ χ ≠ 0 ∧ Horizontal χ ∧
      ∀ j, rationalLogHeight (χ (e j)) ≤ p := by
  simp only [mem_forms,FormHeight,height_floor_exp]

/-- Explicit polynomial bound for the number of labels deleted at a vertex,
including all denominators between 1 and H. -/
def labelBound (m H : ℕ) := 2 * (formBound m H * H)

theorem formBound_le {T : ℝ} (hT : 6 ≤ T) (hH : (H:ℝ) ≤ T) :
    (formBound m H : ℝ) ≤ T^(3*m) := by
  have h0 : 0 ≤ T := by linarith
  rw [formBound,Nat.cast_pow,pow_mul]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 3*T*(2*T) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hT (sq_nonneg T)]

theorem labelBound_le {T : ℝ} (hT : 6 ≤ T) (hH : (H:ℝ) ≤ T) :
    (labelBound m H : ℝ) ≤ T^(3*m+2) := by
  have h0 : 0 ≤ T := by linarith
  rw [labelBound,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul]
  calc
    _ ≤ T * (T^(3*m) * T) := mul_le_mul (by linarith)
      (mul_le_mul (formBound_le hT hH) hH (by positivity) (by positivity))
      (by positivity) h0
    _ = _ := by rw [pow_add]; ring

end Chowla.Forbidden
end
end

-- Chowla.Bipartition.Palette
/-! # Counting rational automorphisms and common denominators -/

noncomputable section
noncomputable section
open Finset Module OAI.Erdos3 Chowla.Subdirect
open scoped Classical

namespace Chowla.Bipartition
open Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

def maps (e : Basis (Fin m) ℚ L) (p : ℝ) : Set (L ≃ₗ⁅ℚ⁆ L) :=
  {φ | (∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p) ∧
       (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ p)}

theorem count_maps (e : Basis (Fin m) ℚ L) (p : ℝ) :
    (maps e p).Finite ∧ (maps e p).ncard ≤ formBound (m*m) ⌊Real.exp p⌋₊ := by
  let T : Set (Fin m × Fin m → ℚ) := {c | ∀ x, rationalLogHeight (c x) ≤ p}
  obtain ⟨ht,hc⟩ := finite_card_bounded_height_arrays T ⌊Real.exp p⌋₊
    (fun _ h x => (Subdirect.height_floor_exp _ _).mpr (h x))
  let f (φ : L ≃ₗ⁅ℚ⁆ L) := fun x : Fin m × Fin m => e.repr (φ (e x.1)) x.2
  have hf : Function.Injective f := by
    intro φ ψ he
    have hl : φ.toLinearEquiv.toLinearMap = ψ.toLinearEquiv.toLinearMap := by
      apply e.ext
      intro i
      apply e.repr.injective
      ext j
      exact congrFun he (i,j)
    ext x
    exact DFunLike.congr_fun hl x
  have hm : Set.MapsTo f (maps e p) T := fun _ h x => h.1 x.1 x.2
  refine ⟨Set.Finite.of_injOn hm hf.injOn ht,?_⟩
  exact (Set.ncard_le_ncard_of_injOn f hm hf.injOn ht).trans
    (by simpa only [formBound,Fintype.card_prod,Fintype.card_fin] using hc)

/-- The palette also controls the inverse, which is needed when
returning a horizontal obstruction to the original vertex. -/
def palette (e : Basis (Fin m) ℚ L) (p : ℝ) : Finset ((L ≃ₗ⁅ℚ⁆ L) × ℕ) :=
  (count_maps e p).1.toFinset ×ˢ Ioc 0 ⌊Real.exp p⌋₊

theorem mem_palette {e : Basis (Fin m) ℚ L} {p : ℝ} {φ : L ≃ₗ⁅ℚ⁆ L} {b : ℕ} :
    (φ,b) ∈ palette e p ↔
      ((∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p) ∧
       (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ p)) ∧
        0 < b ∧ (b:ℝ) ≤ Real.exp p := by
  rw [palette,mem_product,Set.Finite.mem_toFinset,mem_Ioc,
    Nat.le_floor_iff (Real.exp_pos _).le]
  rfl

/-- The factor 2 pays for the subsequent directed cut and its mirror. -/
theorem palette_cost (e : Basis (Fin m) ℚ L) {p T : ℝ}
    (hT : 6 ≤ T) (hp : Real.exp p ≤ T) :
    2*((palette e p).card:ℝ) ≤ T^(3*(m*m)+2) := by
  have hu : 2*(palette e p).card ≤ labelBound (m*m) ⌊Real.exp p⌋₊ := by
    rw [palette,card_product,← Set.ncard_eq_toFinset_card _ (count_maps e p).1,
      Nat.card_Ioc,Nat.sub_zero,labelBound]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (count_maps e p).2)
  have h₁ := labelBound_le (m := m*m) hT
    ((Nat.floor_le (Real.exp_pos _).le).trans hp)
  exact le_trans (by exact_mod_cast hu) h₁

theorem palette_exp (e : Basis (Fin m) ℚ L) {p : ℝ}
    (hp : 0 ≤ p) :
    2*((palette e p).card:ℝ) ≤ Real.exp (((3*(m*m)+2:ℕ):ℝ)*(p+5)) := by
  have hm : 6 ≤ Real.exp (p+5) := by linarith [Real.add_one_le_exp (p+5)]
  rw [Real.exp_nat_mul]
  exact palette_cost e hm (Real.exp_le_exp.mpr (by linarith))

end Chowla.Bipartition
end
end

-- Chowla.Minimax.Subgroups
/-! # Counting the possible rational subgroups at a dimension drop

Choose one rational spanning list for each possible Lie subalgebra.
The matrix of its coordinates determines the subalgebra, even when
the list is redundant. The excluded vector does not affect the bound.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 Real
open scoped Classical

namespace Chowla.Minimax

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

private theorem subgroup_count {p : ℝ} (hp : 2 ≤ p) (hd : (d:ℝ) ≤ p) :
    (Forbidden.formBound (d*d) ⌊exp p⌋₊ : ℝ) ≤ exp ((p+4)^4) := by
  have he : 6 ≤ exp (p+4) := by linarith [add_one_le_exp (p+4)]
  have h₁ := Forbidden.formBound_le (m:=d*d) he
    ((Nat.floor_le (exp_pos p).le).trans (exp_le_exp.mpr (by linarith)))
  rw [← exp_nat_mul] at h₁
  refine h₁.trans (exp_le_exp.mpr ?_)
  push_cast
  calc
    _ = 3*d*d*(p+4) := by ring
    _ ≤ (p+4)*(p+4)*(p+4)*(p+4) := by gcongr <;> linarith
    _ = _ := by ring

theorem subgroups (D : RationalFilteredNilmanifold L s d) (v : L)
    {p : ℝ} (hp : 2 ≤ p) (hd : (d:ℝ) ≤ p) :
    ∃ S : Finset (LieSubalgebra ℚ L), (S.card : ℝ) ≤ exp ((p+4)^4) ∧
      ∀ K, K ∈ S ↔ StepDrop.Small D K p ∧ v ∉ K := by
  let T := {K : LieSubalgebra ℚ L | StepDrop.Small D K p ∧ v ∉ K}
  choose b hb hw using fun K : T => K.property.1
  let f (K : T) := fun z : Fin d × Fin d => D.basis.repr (b K z.1) z.2
  have hf : Function.Injective f := by
    intro K M he
    have hb' : b K = b M := by
      funext i
      apply D.basis.repr.injective
      ext j
      exact congrFun he (i,j)
    apply Subtype.ext
    apply LieSubalgebra.toSubmodule_injective
    rw [← hb K, ← hb M, hb']
  obtain ⟨hfin,hcard⟩ := finite_card_bounded_height_arrays (Set.range f) ⌊exp p⌋₊ (by
    rintro _ ⟨K,rfl⟩ z
    exact (Subdirect.height_floor_exp _ _).mpr (hw K z.1 z.2))
  let e : T ≃ Set.range f := Equiv.ofInjective f hf
  let : Fintype (Set.range f) := hfin.fintype
  let : Finite T := Finite.of_injective e e.injective
  have ht : T.Finite := Set.toFinite _
  refine ⟨ht.toFinset, ?_, fun K => ht.mem_toFinset⟩
  have hcount : T.ncard = (Set.range f).ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr e
  rw [← Set.ncard_eq_toFinset_card T ht,hcount]
  rw [Fintype.card_prod,Fintype.card_fin] at hcard
  exact (Nat.cast_le.mpr hcard).trans (subgroup_count hp hd)

end Chowla.Minimax
end
end
