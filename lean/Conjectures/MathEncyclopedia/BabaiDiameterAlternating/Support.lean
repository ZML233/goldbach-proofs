import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.SupportPartOne

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/Support.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

section

namespace Fourteen
open Finset LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {J : Finset V → Subgroup (Equiv.Perm V)} {X Y F : Finset V} {k : ℕ}

def eligible (J : Finset V → Subgroup (Equiv.Perm V)) (F : Finset V) (k : ℕ)
    (X Y : Finset V) : Prop :=
  X ⊆ F ∧ 4*X.card ≤ 3*k ∧ Y ⊆ F \ X ∧ k ≤ Y.card ∧ invariant (J X) Y

def optimal (J : Finset V → Subgroup (Equiv.Perm V)) (F : Finset V) (k : ℕ)
    (X Y : Finset V) : Prop :=
  ∀ A B, eligible J F k A B → cost X.card Y.card ≤ cost A.card B.card

omit [Fintype V] in
theorem minimal_moves (he : eligible J F k X Y) (hm : optimal J F k X Y)
    (hn : 2*k ≤ Y.card) : moves (J X) Y := by
  obtain ⟨hx,ha,hy,_,hi⟩ := he
  by_contra h
  obtain ⟨A,hs,hA,hB,hst⟩ := split_action hi h
  have heq := card_sdiff_of_subset hs
  have hpos := card_pos.mpr hA
  have hpos' := card_pos.mpr hB
  by_cases hl : k ≤ A.card
  · exact (cost_smaller (a:=X.card) (show A.card < Y.card by omega)).not_ge
      (hm X A ⟨hx,ha,hs.trans hy,hl,hst⟩)
  · exact (cost_smaller (a:=X.card) (show (Y \ A).card < Y.card by omega)).not_ge
      (hm X (Y \ A) ⟨hx,ha,sdiff_subset.trans hy,by omega,invariant_diff hi hst⟩)

theorem minimal_pin (hj : descends J) (hgap : gap J F k) (hk : 100 ≤ k)
    (he : eligible J F k X Y) (hm : optimal J F k X Y) (ha : 100000*X.card ≤ k)
    (T : Finset V) (hT : T ⊆ Y) (hs : T.card ≤ 8) :
    moves (pin (J X) T) (Y \ T) := by
  have hn := hgap X he.1 he.2.1 Y he.2.2.1
    ((Nat.sub_le _ _).trans he.2.2.2.1) he.2.2.2.2
  have hbig : 2*k ≤ Y.card :=
    (Nat.mul_le_mul_right _ (show 2 ≤ k by omega)).trans ((sq k).symm.le.trans hn.le)
  induction T using Finset.induction_on with
  | empty =>
    rw [sdiff_empty]
    intro a ha b hb
    obtain ⟨g,hg,hg'⟩ := minimal_moves he hm hbig a ha b hb
    exact ⟨g,mem_pin.mpr ⟨hg,by simp⟩,hg'⟩
  | @insert u Z hu ih =>
    obtain ⟨huy,hz⟩ := insert_subset_iff.mp hT
    have hcard : Z.card ≤ 7 := by rw [card_insert_of_notMem hu] at hs; omega
    have ht := ih hz (by omega)
    obtain ⟨hx,_,hy,_,hi⟩ := he
    by_contra h
    obtain ⟨B,hsub,hB,hhalf,hI⟩ := small_piece (pin_invariant hi (insert u Z)) h
    have hsu : B ⊆ (Y \ Z).erase u := by
      intro a ha'
      obtain ⟨hay,han⟩ := mem_sdiff.mp (hsub ha')
      exact mem_erase.mpr ⟨fun h => han (mem_insert.mpr (Or.inl h)),
        mem_sdiff.mpr ⟨hay,fun h => han (mem_insert.mpr (Or.inr h))⟩⟩
    have hb : k ≤ B.card := by
      apply exclude_small hj hgap hk hx ha hy hn hi hz hcard ht u
        (mem_sdiff.mpr ⟨huy,hu⟩) B hB hsu
      intro g hg hu'
      obtain ⟨hg,hg'⟩ := mem_pin.mp hg
      refine hI g (mem_pin.mpr ⟨hg,?_⟩)
      intro a h
      rcases mem_insert.mp h with rfl|hm'
      · exact hu'
      · exact hg' a hm'
    have hcap := card_union_le X (insert u Z)
    have hey : eligible J F k (X ∪ insert u Z) B :=
      ⟨union_subset hx (hT.trans (hy.trans sdiff_subset)),by omega,rem_subset hy hsub,
        hb,fun g hg => hI g (hj _ _ hg)⟩
    have hhalf' : 2*B.card ≤ Y.card := hhalf.trans (card_le_card sdiff_subset)
    exact (cost_half (a:=X.card) (b:=(X ∪ insert u Z).card)
      (by omega : 0 < Y.card) (by omega) hhalf').not_ge (hm _ _ hey)

theorem nine_at_minimum (hj : descends J) (hgap : gap J F k) (hk : 100 ≤ k)
    (he : eligible J F k X Y) (hm : optimal J F k X Y) (ha : 100000*X.card ≤ k)
    (p q : Tuple ↥Y 9) :
    ∃ g ∈ J X, ∀ i, g (p i).val = (q i).val :=
  nine_of_pin he.2.2.2.2 (minimal_pin hj hgap hk he hm ha) p q

end
end Fourteen

end

section

namespace Fourteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W k : ℕ} {X : Finset V}

def generated (S : Finset (Equiv.Perm V)) (W : ℕ) (h : Equiv.Perm V)
    (X : Finset V) : Subgroup (Equiv.Perm V) :=
  Subgroup.closure (central S W h X : Set (Equiv.Perm V))

lemma in_generated {h g : Equiv.Perm V} (hg : g ∈ central S W h X) :
    g ∈ generated S W h X := Subgroup.subset_closure hg

theorem generated_descends (S : Finset (Equiv.Perm V)) (W : ℕ) (h : Equiv.Perm V) :
    descends (generated S W h) := by
  intro X T
  rw [generated,Subgroup.closure_le]
  intro g hg
  change g ∈ central S W h (X ∪ T) at hg
  exact mem_pin.mpr ⟨in_generated (central_anti subset_union_left hg),
    fun a ha => (mem_central.mp hg).2.2 a (mem_union_right _ ha)⟩

theorem generated_fixed (S : Finset (Equiv.Perm V)) (W : ℕ) (h : Equiv.Perm V)
    (X : Finset V) : invariant (generated S W h X) (fixed h) := by
  intro g hg a ha
  have hiff : ∀ z, z ∈ fixed h ↔ g z ∈ fixed h := by
    refine Subgroup.closure_induction
      (p := fun b _ => ∀ z, z ∈ fixed h ↔ b z ∈ fixed h) ?_ ?_ ?_ ?_ hg
    · intro b hb z
      change b ∈ central S W h X at hb
      refine ⟨central_fixed hb z,fun hz => mem_filter.mpr ⟨mem_univ _,b.injective ?_⟩⟩
      have hc : b (h z) = h (b z) :=
        congrArg (fun s : Equiv.Perm V => s z) (mem_central.mp hb).2.1
      exact hc.trans (mem_filter.mp hz).2
    · exact fun _ => Iff.rfl
    · exact fun b c _ _ hb hc z => (hc z).trans (hb (c z))
    · intro b _ hb z
      change z ∈ fixed h ↔ b.symm z ∈ fixed h
      simpa only [b.apply_symm_apply] using (hb (b.symm z)).symm
  exact (hiff a).mp ha

theorem equation_eighteen (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V)
    (hh : h ∈ ball S W) (hk : 100000000 ≤ k) (hf : k^3 ≤ (fixed h).card)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (hlog : Real.log (ball S (4*W)).card ≤ (k:ℝ)*Real.log (Fintype.card V) +
      (1/10000000:ℝ)*k*Real.log (fixed h).card)
    (X U : Finset V) (hx : X ⊆ fixed h) (ha : 4*X.card ≤ 3*k)
    (hu : U ⊆ fixed h \ X) (hsize : k-X.card ≤ U.card)
    (hi : ∀ g ∈ central S W h X, ∀ a ∈ U, g a ∈ U) :
    ∃ M : ℕ, ((fixed h).card:ℝ)^(((k-X.card:ℕ):ℝ) - (1/1000000:ℝ)*k) ≤ M ∧
      M ≤ U.card^(k-X.card) ∧ M ≤ (restrictions (central S W h X) U).card ∧
      ((fixed h).card:ℝ)^((9999:ℝ)/10000) ≤ U.card := by
  obtain ⟨M,hc,hm,hr⟩ := central_count hs h hh ht X U hx (by omega) hu hsize hi
  have hB : 0 < (ball S (4*W)).card := card_pos.mpr ⟨1,one_mem S _⟩
  have he := restriction_bound _ _ _ _ _ M hk hf (card_le_univ (fixed h)) ha hB hlog hc
  exact ⟨M,he,hm,hr,large_orbit _ _ _ _ _ hk hf ha he hm⟩

theorem central_gap (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V)
    (hh : h ∈ ball S W) (hk : 100000000 ≤ k) (hf : k^3 ≤ (fixed h).card)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (hlog : Real.log (ball S (4*W)).card ≤ (k:ℝ)*Real.log (Fintype.card V) +
      (1/10000000:ℝ)*k*Real.log (fixed h).card) :
    gap (generated S W h) (fixed h) k := by
  intro X hx ha U hu hsize hi
  obtain ⟨_,_,_,_,hlarge⟩ := equation_eighteen hs h hh hk hf ht hlog X U hx ha hu hsize
    (fun g hg => hi g (in_generated hg))
  exact_mod_cast (gap_size _ _ hk hf).trans_le hlarge

end
end Fourteen

end

section

open Finset LowDegree BoundaryDecay Fourteen
namespace WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W k : ℕ}

theorem lemma_fourteen_of_bounds (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V)
    (hh : h ∈ ball S W) (hk : 100000000 ≤ k)
    (hfk : 100000000 * Real.log (fixed h).card ≤ (k:ℝ))
    (hf : k^3 ≤ (fixed h).card)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S W, ∀ i, g (p i) = q i)
    (hlog : Real.log (ball S (4*W)).card ≤ (k:ℝ)*Real.log (Fintype.card V) +
      (1/10000000:ℝ)*k*Real.log (fixed h).card) :
    ∃ X Y : Finset V, X ⊆ fixed h ∧ Y ⊆ fixed h \ X ∧
      (X.card:ℝ) ≤ 1000 * Real.log (fixed h).card ∧ 100000*X.card ≤ k ∧
      ((fixed h).card:ℝ)^((9999:ℝ)/10000) ≤ Y.card ∧ k ≤ Y.card ∧
      (∀ g ∈ central S W h X, Y.image g = Y) ∧
      (∀ p q : Tuple ↥Y 9, ∃ g ∈ generated S W h X, ∀ i, g (p i).val = (q i).val) ∧
      ∃ P : Finset (Equiv.Perm ↥Y),
        (∀ s, s ∈ P ↔ ∃ g ∈ central S W h X, ∀ y : ↥Y, (s y).val = g y.val) ∧
        (Y.card:ℝ)^((9998:ℝ)/10000*k) ≤ P.card ∧
        ∀ p q : Tuple ↥Y 9, ∃ g ∈ Subgroup.closure (P : Set (Equiv.Perm ↥Y)),
          ∀ i, g (p i) = q i := by
  have hkl : k ≤ (fixed h).card :=
    (show k ≤ k^3 by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 1 ≤ 3)).trans hf
  let J := generated S W h
  have hinit : eligible J (fixed h) k ∅ (fixed h) :=
    ⟨empty_subset _,by simp,by simp,hkl,generated_fixed S W h ∅⟩
  obtain ⟨X,Y,he,hm⟩ := minimize (eligible J (fixed h) k) (fixed h) hinit
  have hbest : optimal J (fixed h) k X Y := hm
  have hcost : cost X.card Y.card ≤ cost 0 (fixed h).card := hm _ _ hinit
  have h9 := nine_at_minimum (generated_descends S W h)
    (central_gap hs h hh hk hf ht hlog) (by omega) he hbest
  obtain ⟨hx,ha,hy,hky,hi⟩ := he
  obtain ⟨hbudget,hsmall⟩ := cost_size _ _ _ _ (by omega : 1 ≤ Y.card)
    (by omega : 1 ≤ (fixed h).card) hcost hfk
  have hp : ∀ g ∈ central S W h X, ∀ z ∈ Y, g z ∈ Y :=
    fun g hg => hi g (in_generated hg)
  obtain ⟨M,hM,_,hr,hbig⟩ :=
    equation_eighteen hs h hh hk hf ht hlog X Y hx ha hy ((Nat.sub_le _ _).trans hky) hp
  have hrest := large_image _ _ _ _ M hk hf hsmall
    (card_le_card (hy.trans sdiff_subset)) hM
  have ht9 := h9 hsmall
  obtain ⟨P,hP,hc,htrans⟩ := induced_action _ Y hp ht9
  refine ⟨X,Y,hx,hy,hbudget,hsmall,hbig,hky,?_,ht9,P,hP,?_,htrans⟩
  · intro g hg
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
      exact hp g hg x hx'
    · exact (card_image_of_injective Y g.injective).symm.le
  · rw [hc]
    exact hrest.trans (Nat.cast_le.mpr hr)

end WordBall

end

section

namespace Fifteen
open Finset Law Law.Prob LowDegree BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def turn (h g : Equiv.Perm V) := g*h*g⁻¹

def Mix (p : Prob V) : Prop :=
  ∀ a b : Tuple V 2, |(Fintype.card (Tuple V 2):ℝ)*p.imageMass a b - 1| ≤
    (Fintype.card V:ℝ)^(-3:ℝ)

def mass (p : Prob V) (P : Equiv.Perm V → Prop) : ℝ := by
  classical
  exact ∑ g, if P g then p.w g else 0

def draw (p : Prob V) {q : ℕ} (g : Fin q → Equiv.Perm V) : ℝ :=
  ∏ i, p.w (g i)

def word (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) :=
  (List.ofFn fun i => turn h (g i)).prod

def common (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) : Finset V :=
  univ.filter fun x => ∀ i, turn h (g i) x = x

lemma draw_nn (p : Prob V) {q : ℕ} (g : Fin q → Equiv.Perm V) : 0 ≤ draw p g :=
  prod_nonneg fun _ _ => p.nonneg _

lemma draw_total (p : Prob V) (q : ℕ) : ∑ g : Fin q → Equiv.Perm V, draw p g = 1 := by
  unfold draw
  rw [← Fintype.prod_sum (κ := fun _ : Fin q => Equiv.Perm V) (fun _ => p.w)]
  simp only [p.total,prod_const_one]

lemma mass_nn (p : Prob V) (P : Equiv.Perm V → Prop) : 0 ≤ mass p P := by
  unfold mass
  refine sum_nonneg fun a _ => ?_
  split
  · exact p.nonneg a
  · exact le_rfl

end
end Fifteen

end

section

namespace Fifteen
open Finset WordBall BoundaryDecay Law

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem word_length {S : Finset (Equiv.Perm V)} {U q : ℕ} {h : Equiv.Perm V}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hh : h ∈ ball S U)
    (g : Fin q → Equiv.Perm V) (hg : ∀ i, g i ∈ ball S U) :
    word h g ∈ ball S (3*U*q) := by
  induction q with
  | zero => exact WordBall.one_mem _ _
  | succ q ih =>
    have h0 : turn h (g 0) ∈ ball S (3*U) := by
      rw [show 3*U = U+U+U by omega]
      exact WordBall.mul_mem (WordBall.mul_mem (hg 0) hh) (WordBall.inv_mem hs (hg 0))
    rw [word,List.ofFn_succ,List.prod_cons,Nat.mul_succ,Nat.add_comm]
    exact WordBall.mul_mem h0 (ih (fun i => g i.succ) (fun i => hg i.succ))

theorem fraction (h : Equiv.Perm V) (hn : 3 ≤ Fintype.card V)
    (hf : (Fintype.card V:ℝ)^((999:ℝ)/1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    let s := ((fixed h).card:ℝ)/(Fintype.card V:ℝ)
    (Fintype.card V:ℝ)^(-(1:ℝ)/1000) < s ∧ s ≤ 49/100 := by
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨(lt_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
  · have he : (999:ℝ)/1000 = -1/1000 + 1 := by norm_num
    rw [he,Real.rpow_add hp,Real.rpow_one] at hf
    exact hf
  · have he := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun a => h a = a)
    rw [card_univ] at he
    change 51 * Fintype.card V < 100 * (univ.filter (fun a => ¬ h a = a)).card at hm
    have hl : 100 * (fixed h).card < 49 * Fintype.card V := by
      unfold fixed
      omega
    have hr : 100 * ((fixed h).card:ℝ) < 49 * Fintype.card V := by exact_mod_cast hl
    linarith only [hr]

end Fifteen

end

section

namespace Fifteen
open Finset Law LowDegree BoundaryDecay
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem event_bounds {A : Type*} [Fintype A] (p : Prob V) {δ : ℝ}
    (hp : ∀ z y : Tuple V k, |(Fintype.card (Tuple V k) : ℝ) * p.imageMass z y - 1| ≤ δ)
    (P : Equiv.Perm V → Prop) (a : A → Tuple V k) (b : Tuple V k)
    (ha : Function.Injective a) (he : ∀ g, P g ↔ ∃ i, onTuple k g (a i) = b) :
    (1-δ) * ((Fintype.card A : ℝ) / Fintype.card (Tuple V k)) ≤ mass p P ∧
    mass p P ≤ (1+δ) * ((Fintype.card A : ℝ) / Fintype.card (Tuple V k)) := by
  classical
  have hsum : mass p P = ∑ i, p.imageMass (a i) b := by
    unfold mass Prob.imageMass
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    by_cases h : P g
    · obtain ⟨i,hi⟩ := (he g).mp h
      rw [ite_eq_left h, sum_eq_single i, ite_eq_left hi]
      · intro j _ hj
        exact ite_eq_right (fun hj' => hj (ha ((onTuple k g).injective (hj'.trans hi.symm))))
      · simp
    · rw [ite_eq_right h]
      exact (sum_eq_zero (fun i _ => ite_eq_right (fun hi => h ((he g).mpr ⟨i,hi⟩)))).symm
  have hc : 0 < (Fintype.card (Tuple V k) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨b⟩)
  have hconst (r : ℝ) : r * ((Fintype.card A : ℝ) / Fintype.card (Tuple V k)) =
      ∑ _ : A, r / (Fintype.card (Tuple V k) : ℝ) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [hconst,hconst,hsum]
  constructor
  · refine sum_le_sum fun i _ => (div_le_iff₀ hc).mpr ?_
    linarith only [(abs_le.mp (hp (a i) b)).1]
  · refine sum_le_sum fun i _ => (le_div_iff₀ hc).mpr ?_
    linarith only [(abs_le.mp (hp (a i) b)).2]

def forget (h : Equiv.Perm V) (z : Tuple ↥(fixed h) k) : Tuple V k where
  toFun i := (z i).val
  inj' _ _ he := z.injective (Subtype.ext he)

theorem fixed_event (p : Prob V) {δ : ℝ}
    (hp : ∀ z y : Tuple V k, |(Fintype.card (Tuple V k) : ℝ) * p.imageMass z y - 1| ≤ δ)
    (h : Equiv.Perm V) (b : Tuple V k) :
    let s := (Fintype.card (Tuple ↥(fixed h) k) : ℝ) / Fintype.card (Tuple V k)
    (1-δ)*s ≤ mass p (fun g => ∀ i, turn h g (b i) = b i) ∧
      mass p (fun g => ∀ i, turn h g (b i) = b i) ≤ (1+δ)*s := by
  apply event_bounds p hp _ (forget h) b
  · intro z y he
    exact Function.Embedding.ext fun i => Subtype.ext
      (congrArg (fun a : Tuple V k => a i) he)
  intro g
  constructor
  · intro hg
    have hf (i : Fin k) : g.symm (b i) ∈ fixed h := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      apply g.injective
      rw [g.apply_symm_apply]
      exact hg i
    let z : Tuple ↥(fixed h) k :=
      ⟨fun i => ⟨g.symm (b i),hf i⟩,
        fun _ _ he => b.injective (g.symm.injective (congrArg Subtype.val he))⟩
    exact ⟨z,Function.Embedding.ext fun i => g.apply_symm_apply _⟩
  · rintro ⟨z,hz⟩ i
    have hi : g (z i).val = b i := congrArg (fun a : Tuple V k => a i) hz
    change g (h (g.symm (b i))) = b i
    rw [← hi,g.symm_apply_apply,(mem_filter.mp (z i).property).2]

def pair (x y : V) (hxy : x ≠ y) : Tuple V 2 where
  toFun i := if i = 0 then x else y
  inj' := by
    intro i j he
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · exact (hxy (by simpa only [hi,hj,↓reduceIte] using he)).elim
    · exact (hxy (by simpa only [hi,hj,↓reduceIte] using he.symm)).elim
    · omega

theorem move_event (p : Prob V) (h : Equiv.Perm V) (hp : Mix p)
    (x y : V) (hxy : x ≠ y) :
    mass p (fun g => turn h g y = x) ≤
      (1 + (Fintype.card V : ℝ)^(-3 : ℝ)) *
        ((((fixed h)ᶜ).card : ℝ) / Fintype.card (Tuple V 2)) := by
  have hm (z : ↥(fixed h)ᶜ) : z.val ≠ h z.val := fun he =>
    mem_compl.mp z.property (mem_filter.mpr ⟨mem_univ _,he.symm⟩)
  let a (z : ↥(fixed h)ᶜ) := pair z.val (h z.val) (hm z)
  have ha : Function.Injective a := fun _ _ he => Subtype.ext
    (congrArg (fun t : Tuple V 2 => t 0) he)
  have he (g : Equiv.Perm V) :
      turn h g y = x ↔ ∃ z, onTuple 2 g (a z) = pair y x hxy.symm := by
    change g (h (g.symm y)) = x ↔ _
    constructor
    · intro hv
      have hz : g.symm y ∉ fixed h := by
        intro hmem
        rw [(mem_filter.mp hmem).2,g.apply_symm_apply] at hv
        exact hxy hv.symm
      refine ⟨⟨g.symm y,mem_compl.mpr hz⟩,Function.Embedding.ext (fun i => ?_)⟩
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact g.apply_symm_apply y
      · exact hv
    · rintro ⟨z,hz⟩
      have hy : g z.val = y := congrArg (fun t : Tuple V 2 => t 0) hz
      have hx : g (h z.val) = x := congrArg (fun t : Tuple V 2 => t 1) hz
      rw [← hy,g.symm_apply_apply,hx]
  have h' := (event_bounds p hp (fun g => turn h g y = x) a _ ha he).2
  rw [Fintype.card_coe] at h'
  exact h'

theorem card_two (X : Type*) [Fintype X] :
    (Fintype.card (Tuple X 2) : ℝ) = ((Fintype.card X : ℝ)-1) * Fintype.card X := by
  rw [WordBall.label_card, Nat.descFactorial_succ, Nat.descFactorial_one]
  by_cases hx : 1 ≤ Fintype.card X
  · rw [Nat.cast_mul,Nat.cast_sub hx,Nat.cast_one]
  · simp [show Fintype.card X = 0 by omega]

lemma two_ratio (n f : ℝ) (hn : 3 ≤ n) (hf : 0 ≤ f) (hle : f ≤ n) :
    (f-1)*f / ((n-1)*n) ≤ (f/n)^2 := by
  have hp : 0 < n := by linarith
  have hq : 0 < n-1 := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hle hf]

lemma move_ratio (n m : ℝ) (hn : 3 ≤ n) (hm : 0 ≤ m) (hle : m ≤ n) :
    (1+n^(-3 : ℝ)) * (m / ((n-1)*n)) ≤ 2/n := by
  have hp : 0 < n := by linarith
  have hq : 0 < n-1 := by linarith
  have he : n^(-3 : ℝ) ≤ n⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc
    _ ≤ (1+n⁻¹) * (n / ((n-1)*n)) :=
      mul_le_mul (add_le_add le_rfl he) (div_le_div_of_nonneg_right hle (by positivity))
        (by positivity) (by positivity)
    _ ≤ _ := by field_simp; linarith

theorem one_conjugate (p : Prob V) (h : Equiv.Perm V)
    (hn : 3 ≤ Fintype.card V) (hp : Mix p) :
    let n := (Fintype.card V : ℝ)
    let s := ((fixed h).card : ℝ) / n
    (∀ x : V, (1-n^(-3 : ℝ))*s ≤ mass p (fun g => turn h g x = x) ∧
      mass p (fun g => turn h g x = x) ≤ (1+n^(-3 : ℝ))*s) ∧
    (∀ x y : V, x ≠ y → mass p (fun g => turn h g x = x ∧ turn h g y = y) ≤
      (1+n^(-3 : ℝ))*s^2) ∧
    (∀ x y : V, x ≠ y → mass p (fun g => turn h g y = x) ≤ 2/n) := by
  intro n s
  have hn' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  refine ⟨?_,?_,?_⟩
  · intro x
    have hp₁ := Eleven.relative_mono (by decide : 1 ≤ 2) (by omega : 2 ≤ Fintype.card V) hp
    have hm := fixed_event p hp₁ h (WordBall.single x)
    have he : (fun g => ∀ i, turn h g (WordBall.single x i) = WordBall.single x i) =
        (fun g => turn h g x = x) := by
      funext g
      exact propext ⟨fun h => h 0,fun h _ => h⟩
    simpa only [he,WordBall.label_card,Nat.descFactorial_one,Fintype.card_coe] using hm
  · intro x y hxy
    let b := pair x y hxy
    have hm := (fixed_event p hp h b).2
    have he : (fun g => ∀ i, turn h g (b i) = b i) =
        (fun g => turn h g x = x ∧ turn h g y = y) := by
      funext g
      apply propext
      refine ⟨fun hh => ⟨hh 0,hh 1⟩,?_⟩
      intro hh i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact hh.1
      · exact hh.2
    rw [he,card_two,card_two,Fintype.card_coe] at hm
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact two_ratio _ _ hn' (by positivity) (Nat.cast_le.mpr (card_le_univ _))
  · intro x y hxy
    have hm := move_event p h hp x y hxy
    rw [card_two] at hm
    exact hm.trans (move_ratio _ _ hn' (by positivity) (Nat.cast_le.mpr (card_le_univ _)))

end
end Fifteen

end

section

namespace Fifteen
open Finset Law
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem independent (p : Prob V) (q : ℕ) (P : Equiv.Perm V → Prop) :
    (∑ g : Fin q → Equiv.Perm V, if ∀ i, P (g i) then draw p g else 0) = (mass p P)^q := by
  let f (a : Equiv.Perm V) := if P a then p.w a else 0
  have h : (mass p P)^q = ∏ _i : Fin q, ∑ a, f a := by
    rw [prod_const,card_univ,Fintype.card_fin]
    rfl
  rw [h,Fintype.prod_sum (κ := fun _ : Fin q => Equiv.Perm V) (fun _ => f)]
  refine sum_congr rfl fun g _ => ?_
  unfold draw f
  rw [Fintype.prod_ite_zero]
  by_cases hg : ∀ i, P (g i) <;> simp only [hg,↓reduceIte]

lemma indicator_card (s : Finset V) : (s.card:ℝ) =
    ∑ x : V, if x ∈ s then (1:ℝ) else 0 := by
  rw [← sum_filter]
  simp

theorem first_moment (p : Prob V) (h : Equiv.Perm V) (q : ℕ) :
    (∑ g : Fin q → Equiv.Perm V, draw p g * (common h g).card) =
      ∑ x, (mass p (fun a => turn h a x = x))^q := by
  simp_rw [indicator_card, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← independent]
  refine sum_congr rfl fun g _ => ?_
  by_cases hh : ∀ i, turn h (g i) x = x <;> simp [common,hh]

lemma pair_card (s : Finset V) : (s.card:ℝ)^2 =
    ∑ x : V, ∑ y : V, if x ∈ s ∧ y ∈ s then (1:ℝ) else 0 := by
  rw [sq,indicator_card,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx,hy]

theorem second_moment (p : Prob V) (h : Equiv.Perm V) (q : ℕ) :
    (∑ g : Fin q → Equiv.Perm V, draw p g * ((common h g).card:ℝ)^2) =
      ∑ x, ∑ y, (mass p (fun a => turn h a x = x ∧ turn h a y = y))^q := by
  simp_rw [pair_card,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← independent]
  refine sum_congr rfl fun g _ => ?_
  have he : x ∈ common h g ∧ y ∈ common h g ↔
      ∀ i, turn h (g i) x = x ∧ turn h (g i) y = y := by
    simp [common,forall_and]
  by_cases hh : x ∈ common h g ∧ y ∈ common h g
  · rw [ite_eq_left hh,ite_eq_left (he.mp hh),mul_one]
  · rw [ite_eq_right hh,ite_eq_right (mt he.mpr hh),mul_zero]

end
end Fifteen

end

section

namespace Fifteen

theorem power_error (n q : ℕ) (hL : 100000000 ≤ Real.log n)
    (hq : (q:ℝ) ≤ Real.log n) :
    3 ≤ n ∧ 0 ≤ 1-(n:ℝ)^(-3:ℝ) ∧
    99/100 ≤ (1-(n:ℝ)^(-3:ℝ))^q ∧ (1+(n:ℝ)^(-3:ℝ))^q ≤ 101/100 := by
  have hn : (100:ℝ) ≤ n := by
    by_cases h0 : 0 < (n:ℝ)
    · linarith only [hL,Real.log_le_sub_one_of_pos h0]
    · linarith only [hL,Real.log_nonpos (Nat.cast_nonneg _) (by linarith only [h0] : (n:ℝ) ≤ 1)]
  have hn0 : 0 < (n:ℝ) := by linarith only [hn]
  have hn3 : 3 ≤ n := by exact_mod_cast (show (3:ℝ) ≤ n by linarith only [hn])
  let δ := (n:ℝ)^(-3:ℝ)
  have hd : 0 ≤ δ := (Real.rpow_pos_of_pos hn0 _).le
  have hd' : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith only [hn]) (by norm_num)
  have hsmall : (q:ℝ) * δ ≤ 1/1000 := by
    unfold δ
    rw [Real.rpow_neg hn0.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have hsq : 1000 ≤ (n:ℝ)^2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn 2)
    rw [pow_succ]
    linarith only [hq,Real.log_le_sub_one_of_pos hn0,mul_le_mul_of_nonneg_right hsq hn0.le]
  have hlow : 999/1000 ≤ (1-δ)^q := by
    have hb := one_add_mul_le_pow (by linarith only [hd'] : -2 ≤ -δ) q
    rw [sub_eq_add_neg]
    linarith only [hb,hsmall]
  refine ⟨hn3,sub_nonneg.mpr hd',le_trans (by norm_num) hlow,?_⟩
  have hmul : (999/1000) * (1+δ)^q ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ (1+δ)^q)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hd') (by positivity))
      (by nlinarith only [sq_nonneg δ])
  change (1+δ)^q ≤ 101/100
  linarith only [hmul]

end Fifteen

end

section

namespace Fifteen
open Finset Law BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem common_moments (p : Prob V) (h : Equiv.Perm V) (q : ℕ)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hq : (q:ℝ) ≤ Real.log (Fintype.card V)) (hp : Mix p) :
    let n := (Fintype.card V:ℝ)
    let s := ((fixed h).card:ℝ)/n
    let m := n*s^q
    (99/100)*m ≤ (∑ g : Fin q → Equiv.Perm V, draw p g * (common h g).card) ∧
    (∑ g : Fin q → Equiv.Perm V, draw p g * ((common h g).card:ℝ)^2) ≤
      (101/100)*(m+m^2) := by
  intro n s m
  obtain ⟨hn,hd,hl,hu⟩ := power_error _ q hL hq
  obtain ⟨h₁,h₂,_⟩ := one_conjugate p h hn hp
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlo (x : V) : (99/100)*s^q ≤ (mass p (fun a => turn h a x = x))^q := by
    refine (mul_le_mul_of_nonneg_right hl (pow_nonneg hs q)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hd hs) (h₁ x).1 q
  have hup (x : V) : (mass p (fun a => turn h a x = x))^q ≤ (101/100)*s^q := by
    refine (pow_le_pow_left₀ (mass_nn p _) (h₁ x).2 q).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hu (pow_nonneg hs q)
  have hpair (x y : V) :
      (mass p (fun a => turn h a x = x ∧ turn h a y = y))^q ≤
        (if x = y then (101/100)*s^q else 0) + (101/100)*(s^q)^2 := by
    by_cases hxy : x = y
    · subst y
      simp only [and_self,↓reduceIte]
      exact (hup x).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hxy,zero_add]
      refine (pow_le_pow_left₀ (mass_nn p _) (h₂ x y hxy) q).trans ?_
      rw [mul_pow,← pow_mul, Nat.mul_comm 2 q, pow_mul]
      exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  constructor
  · rw [first_moment]
    refine le_trans ?_ (sum_le_sum (s := univ) fun x _ => hlo x)
    rw [sum_const,card_univ,nsmul_eq_mul]
    unfold m n
    exact (mul_left_comm _ _ _).le
  · rw [second_moment]
    refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hpair x y).trans_eq ?_
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul]
    unfold m n
    ring

end
end Fifteen

end

section

namespace Fifteen
open Finset Law BoundaryDecay
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def prepend {q : ℕ} (a : Equiv.Perm V) (g : Fin q → Equiv.Perm V) :
    Fin (q+1) → Equiv.Perm V := Fin.cons a g

omit [Fintype V] [DecidableEq V] in
theorem word_prepend (h a : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) :
    word h (prepend a g) = turn h a * word h g := by
  simp [word, prepend, List.ofFn_succ]

theorem common_prepend (h a : Equiv.Perm V) {q : ℕ}
    (g : Fin q → Equiv.Perm V) (x : V) :
    x ∈ common h (prepend a g) ↔ turn h a x = x ∧ x ∈ common h g := by
  simp [common, prepend, Fin.forall_fin_succ]

theorem common_sub (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) :
    common h g ⊆ fixed (word h g) := by
  induction q with
  | zero => simp [word,fixed]
  | succ q ih =>
    obtain ⟨⟨a,t⟩,rfl⟩ :=
      (Fin.consEquiv (fun _ : Fin (q+1) => Equiv.Perm V)).surjective g
    change common h (prepend a t) ⊆ fixed (word h (prepend a t))
    intro x hx
    obtain ⟨ha,ht⟩ := (common_prepend h a t x).mp hx
    have he := (mem_filter.mp (ih t ht)).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [word_prepend, Equiv.Perm.mul_apply, he, ha]⟩

def extra (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) (x : V) : ℝ :=
  if word h g x = x ∧ x ∉ common h g then 1 else 0

theorem sum_extra (h : Equiv.Perm V) {q : ℕ} (g : Fin q → Equiv.Perm V) :
    ((fixed (word h g)).card : ℝ) - (common h g).card = ∑ x, extra h g x := by
  have he : fixed (word h g) \ common h g =
      univ.filter (fun x => word h g x = x ∧ x ∉ common h g) := by
    ext x
    simp [fixed]
  rw [← Nat.cast_sub (card_le_card (common_sub h g)), ← card_sdiff_of_subset (common_sub h g),
    he]
  simp only [extra, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem one_step (p : Prob V) (h : Equiv.Perm V)
    (hret : ∀ x y : V, x ≠ y → mass p (fun g => turn h g y = x) ≤ 2/(Fintype.card V : ℝ))
    {q : ℕ} (g : Fin q → Equiv.Perm V) (x : V) :
    (∑ a, p.w a * extra h (prepend a g) x) ≤ extra h g x + 2/(Fintype.card V : ℝ) := by
  by_cases he : word h g x = x
  · have hle (a : Equiv.Perm V) : extra h (prepend a g) x ≤ extra h g x := by
      by_cases ha : turn h a x = x
      · simp only [extra, word_prepend, Equiv.Perm.mul_apply, he, common_prepend,
          ha, true_and, le_rfl]
      · simp only [extra, word_prepend, Equiv.Perm.mul_apply, he, ha, false_and,
          ↓reduceIte, true_and]
        split <;> norm_num
    calc
      _ ≤ ∑ a, p.w a * extra h g x :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (p.nonneg a)
      _ ≤ _ := by
        rw [← sum_mul, p.total, one_mul]
        exact le_add_of_nonneg_right (by positivity)
  · have hzero : extra h g x = 0 := by simp [extra,he]
    rw [hzero, zero_add]
    refine le_trans ?_ (hret x (word h g x) (Ne.symm he))
    unfold mass
    apply sum_le_sum
    intro a _
    by_cases ha : turn h a (word h g x) = x
    · rw [ite_eq_left ha]
      exact mul_le_of_le_one_right (p.nonneg a) (by unfold extra; split <;> norm_num)
    · simp [extra,word_prepend,Equiv.Perm.mul_apply,ha]

theorem point_mean (p : Prob V) (h : Equiv.Perm V)
    (hret : ∀ x y : V, x ≠ y → mass p (fun g => turn h g y = x) ≤ 2/(Fintype.card V : ℝ))
    (q : ℕ) (x : V) :
    (∑ g : Fin q → Equiv.Perm V, draw p g * extra h g x) ≤
      (q : ℝ) * (2/(Fintype.card V : ℝ)) := by
  induction q with
  | zero => simp [extra,common]
  | succ q ih =>
    let e := Fin.consEquiv (fun _ : Fin (q+1) => Equiv.Perm V)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    change (∑ g : Fin q → Equiv.Perm V, ∑ a, draw p (prepend a g) * extra h (prepend a g) x) ≤ _
    let c := 2/(Fintype.card V : ℝ)
    calc
      _ ≤ ∑ g : Fin q → Equiv.Perm V, draw p g * (extra h g x + c) := by
        refine sum_le_sum fun g _ => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_step p h hret g x) (draw_nn p g))
        rw [mul_sum]
        refine le_of_eq (sum_congr rfl fun a _ => ?_)
        have hd : draw p (prepend a g) = p.w a * draw p g := by
          simp [draw,prepend,Fin.prod_univ_succ]
        rw [hd]
        ac_rfl
      _ ≤ _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, draw_total, one_mul, Nat.cast_succ, add_mul]
        exact add_le_add ih le_rfl

theorem extra_mean (p : Prob V) (h : Equiv.Perm V) (hn : 3 ≤ Fintype.card V)
    (hret : ∀ x y : V, x ≠ y → mass p (fun g => turn h g y = x) ≤ 2/(Fintype.card V : ℝ))
    (q : ℕ) :
    (∑ g : Fin q → Equiv.Perm V, draw p g *
      (((fixed (word h g)).card : ℝ) - (common h g).card)) ≤ 2*(q : ℝ) := by
  simp only [sum_extra, mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun x _ => point_mean p h hret q x) ?_
  have hp : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm, mul_div_cancel₀ _ hp.ne', mul_comm]

end
end Fifteen

end

section

namespace Fifteen
open Finset
noncomputable section

lemma outside_cost {z f m : ℝ} (hm : 0 ≤ m) (hz : z ≤ f)
    (h : ¬ (m/2 ≤ f ∧ f ≤ 2*m)) :
    m^2/4 ≤ (z-m)^2 + m*(f-z) := by
  by_cases hlow : m/2 ≤ f
  · have hh : 2*m < f := lt_of_not_ge (fun hf => h ⟨hlow,hf⟩)
    by_cases hmid : z ≤ 3*m/2
    · have he : m/2 ≤ f-z := by linarith only [hmid,hh]
      linarith only [sq_nonneg (z-m),sq_nonneg m,mul_le_mul_of_nonneg_left he hm]
    · have he : m/2 ≤ z-m := by linarith only [hmid]
      linarith only [pow_le_pow_left₀ (by positivity) he 2,
        mul_nonneg hm (sub_nonneg.mpr hz)]
  · have he : m/2 ≤ m-z := by linarith only [hlow,hz]
    linarith only [pow_le_pow_left₀ (by positivity) he 2,mul_nonneg hm (sub_nonneg.mpr hz)]

theorem good_mass {A : Type*} [Fintype A] (w Z F : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1) (hf : ∀ a, Z a ≤ F a)
    (m q : ℝ) (hq : 0 ≤ q) (hm : 100*(q+1) ≤ m)
    (hl : (99/100)*m ≤ ∑ a, w a * Z a)
    (h₂ : (∑ a, w a * (Z a)^2) ≤ (101/100)*(m+m^2))
    (he : (∑ a, w a * (F a - Z a)) ≤ 2*q) :
    3/4 ≤ ∑ a, if m/2 ≤ F a ∧ F a ≤ 2*m then w a else 0 := by
  have hp : 0 < m := by linarith only [hm,hq]
  let score (a : A) := (Z a - m)^2 + m*(F a - Z a)
  have hs : (∑ a, w a * score a) ≤ m^2/16 := by
    have heq (a : A) : w a * score a = w a * (Z a)^2 - 2*m*(w a * Z a) +
        w a * m^2 + m*(w a*(F a - Z a)) := by unfold score; ring
    simp only [heq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,ht,one_mul]
    linarith only [h₂,mul_le_mul_of_nonneg_left hl hp.le,
      mul_le_mul_of_nonneg_left he hp.le,mul_le_mul_of_nonneg_left hm hp.le,
      hp,sq_nonneg m]
  have hpoint (a : A) : m^2/4 * w a ≤ w a * score a +
      m^2/4 * (if m/2 ≤ F a ∧ F a ≤ 2*m then w a else 0) := by
    split
    · have hnn : 0 ≤ score a := add_nonneg (sq_nonneg _)
        (mul_nonneg hp.le (sub_nonneg.mpr (hf a)))
      exact le_add_of_nonneg_left (mul_nonneg (hw a) hnn)
    · rename_i h
      rw [mul_zero,add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_left (outside_cost hp.le (hf a) h) (hw a)
  have h := sum_le_sum (s := univ) fun a _ => hpoint a
  rw [sum_add_distrib,← mul_sum,← mul_sum,ht,mul_one] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < m^2/4)).mp
  linarith only [h,hs]

theorem choose_positive {A : Type*} [Fintype A] (w : A → ℝ) (P : A → Prop)
    [DecidablePred P] (h : (3/4:ℝ) ≤ ∑ a, if P a then w a else 0) :
    ∃ a, w a ≠ 0 ∧ P a := by
  by_contra! hn
  have hzero (a : A) : (if P a then w a else 0) = 0 := by
    by_cases ha : w a = 0
    · simp [ha]
    · exact ite_eq_right (hn a ha)
  rw [sum_eq_zero (fun a _ => hzero a)] at h
  norm_num at h

end
end Fifteen

end

section

namespace Fifteen
open Real

lemma positive {n : ℕ} (hL : 100000000 ≤ log n) : 0 < (n:ℝ) := by
  by_contra! hn
  linarith only [hL,log_nonpos (Nat.cast_nonneg n) (hn.trans zero_le_one)]

theorem reduction_length (n : ℕ) (s : ℝ) (hL : 100000000 ≤ Real.log n)
    (hs : (n:ℝ)^(-(1:ℝ)/1000) < s) (hu : s ≤ 49/100) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ Real.log n ∧
      (n:ℝ)^((989:ℝ)/1000) ≤ (n:ℝ)*s^q ∧
      (n:ℝ)*s^q ≤ (n:ℝ)^((99:ℝ)/100) := by
  have hn := positive hL
  have hs0 : 0 < s := (rpow_pos_of_pos hn _).trans hs
  have hlo : 1/2 ≤ -log s := by
    linarith only [hu,log_le_sub_one_of_pos hs0]
  have hhi : -log s ≤ log n/1000 := by
    rw [rpow_def_of_pos hn] at hs
    linarith only [(le_log_iff_exp_le hs0).mpr hs.le]
  have hd : 0 < -log s := by linarith only [hlo]
  have hp : 0 < (log n/100)/(-log s) := div_pos (by linarith only [hL]) hd
  let q := ⌈(log n/100)/(-log s)⌉₊
  have hq : (log n/100)/(-log s) ≤ (q:ℝ) := Nat.le_ceil _
  have hq0 : 0 < q := Nat.cast_pos.mp (hp.trans_le hq)
  have hl := (div_le_iff₀ hd).mp hq
  have hr : ((q:ℝ)-1)*(-log s) < log n/100 := by
    apply (lt_div_iff₀ hd).mp
    have hc : (q:ℝ) < (log n/100)/(-log s) + 1 := Nat.ceil_lt_add_one hp.le
    linarith only [hc]
  have he : (n:ℝ)*s^q = exp (log n + (q:ℝ)*log s) := by
    rw [exp_add,exp_nat_mul,exp_log hn,exp_log hs0]
  refine ⟨q,hq0,?_,?_,?_⟩
  · linarith only [hr,hhi,hL,mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg q)]
  · rw [he,rpow_def_of_pos hn,exp_le_exp]
    linarith only [hr,hhi]
  · rw [he,rpow_def_of_pos hn,exp_le_exp]
    linarith only [hl]

lemma double_le {n a b : ℝ} (hn : 0 < n)
    (h : 1 ≤ log n * (b-a)) : 2*n^a ≤ n^b := by
  rw [rpow_def_of_pos hn,rpow_def_of_pos hn]
  calc
    _ ≤ exp (log n * (b-a)) * exp (log n * a) :=
      mul_le_mul_of_nonneg_right (by linarith only [h,add_one_le_exp (log n*(b-a))])
        (exp_pos _).le
    _ = _ := by rw [← exp_add,mul_sub,sub_add_cancel]

theorem room (n q : ℕ) (m : ℝ) (hL : 100000000 ≤ Real.log n)
    (hq : (q:ℝ) ≤ Real.log n) (hm : (n:ℝ)^((989:ℝ)/1000) ≤ m)
    (hm' : m ≤ (n:ℝ)^((99:ℝ)/100)) :
    (n:ℝ)^((98:ℝ)/100) ≤ m/2 ∧ 2*m ≤ (n:ℝ)^((999:ℝ)/1000) ∧
      100*((q:ℝ)+1) ≤ m := by
  have hn := positive hL
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact (double_le hn (by linarith only [hL])).trans hm
  · exact (mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 2)).trans
      (double_le hn (by linarith only [hL]))
  · calc
      _ = ((q:ℝ)+1)/2 * 200 := by ring
      _ ≤ exp (log n/2) * exp (log n*(489/1000)) :=
        mul_le_mul (by linarith only [hq,add_one_le_exp (log n/2)])
          (by linarith only [hL,add_one_le_exp (log n*(489/1000))])
          (by norm_num) (exp_pos _).le
      _ = (n:ℝ)^((989:ℝ)/1000) := by
        rw [← exp_add,rpow_def_of_pos hn]
        congr 1
        ring
      _ ≤ m := hm

end Fifteen

end

section

namespace Fifteen
open Finset Law BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem typical (p : Prob V) (h : Equiv.Perm V) (q : ℕ)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hq : (q:ℝ) ≤ Real.log (Fintype.card V)) (hp : Mix p) :
    let n := (Fintype.card V:ℝ)
    let s := ((fixed h).card:ℝ)/n
    let m := n*s^q
    100*((q:ℝ)+1) ≤ m →
    3/4 ≤ ∑ g : Fin q → Equiv.Perm V,
      if m/2 ≤ ((fixed (word h g)).card:ℝ) ∧ ((fixed (word h g)).card:ℝ) ≤ 2*m
      then draw p g else 0 := by
  intro n s m hm
  have hn := (power_error _ q hL hq).1
  obtain ⟨hl,hu⟩ := common_moments p h q hL hq hp
  have he := extra_mean p h hn (one_conjugate p h hn hp).2.2 q
  exact good_mass (draw p) (fun g => ((common h g).card:ℝ))
    (fun g => ((fixed (word h g)).card:ℝ)) (draw_nn p) (draw_total p q)
    (fun g => Nat.cast_le.mpr (card_le_card (common_sub h g))) m q (Nat.cast_nonneg _) hm hl hu he

theorem reduction_probability (p : Prob V) (h : Equiv.Perm V)
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hp : Mix p)
    (hf : (Fintype.card V:ℝ)^((999:ℝ)/1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ Real.log (Fintype.card V) ∧
      3/4 ≤ ∑ g : Fin q → Equiv.Perm V,
        if (Fintype.card V:ℝ)^((98:ℝ)/100) ≤ ((fixed (word h g)).card:ℝ) ∧
          ((fixed (word h g)).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)
        then draw p g else 0 := by
  have hn := (power_error _ 0 hL (by push_cast; linarith only [hL])).1
  obtain ⟨hs,hu⟩ := fraction h hn hf hm
  obtain ⟨q,hq,hq',hl,hh⟩ := reduction_length _ _ hL hs hu
  obtain ⟨hlo,hhi,hbig⟩ := room _ q _ hL hq' hl hh
  refine ⟨q,hq,hq',(typical p h q hL hq' hp hbig).trans ?_⟩
  refine sum_le_sum fun g _ => ?_
  split
  · rename_i hgood
    exact (ite_eq_left (And.intro (hlo.trans hgood.1) (hgood.2.trans hhi))).symm.le
  · split
    · exact draw_nn p g
    · exact le_rfl

end
end Fifteen

end

section

namespace WordBall
open Finset LowDegree BoundaryDecay Law Fifteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U : ℕ}

theorem lemma_fifteen_product (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (p : Prob V) (hsup : p.Supported S U) (hp : Mix p)
    (h : Equiv.Perm V) (hh : h ∈ ball S U)
    (hf : (Fintype.card V:ℝ)^((999:ℝ)/1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ Real.log (Fintype.card V) ∧
      ∃ g : Fin q → Equiv.Perm V, (∀ i, p.w (g i) ≠ 0 ∧ g i ∈ ball S U) ∧
        word h g ∈ ball S (3*U*q) ∧
        (Fintype.card V:ℝ)^((98:ℝ)/100) ≤ ((fixed (word h g)).card:ℝ) ∧
        ((fixed (word h g)).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000) := by
  obtain ⟨q,hq,hq',he⟩ := reduction_probability p h hL hp hf hm
  let good (g : Fin q → Equiv.Perm V) :=
    (Fintype.card V:ℝ)^((98:ℝ)/100) ≤ ((fixed (word h g)).card:ℝ) ∧
    ((fixed (word h g)).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)
  let _ : DecidablePred good := fun g => by unfold good; infer_instance
  obtain ⟨g,hg,hgood⟩ := choose_positive (draw p) good he
  have hpos (i : Fin q) : p.w (g i) ≠ 0 := prod_ne_zero_iff.mp hg i (mem_univ _)
  have hw (i : Fin q) := hsup (g i) (hpos i)
  exact ⟨q,hq,hq',g,fun i => ⟨hpos i,hw i⟩,Fifteen.word_length hs hh g hw,hgood⟩

theorem lemma_fifteen (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (p : Prob V) (hsup : p.Supported S U)
    (hp : ∀ a b : Tuple V 2, |(Fintype.card (Tuple V 2):ℝ)*p.imageMass a b - 1| ≤
      (Fintype.card V:ℝ)^(-3:ℝ))
    (h : Equiv.Perm V) (hh : h ∈ ball S U)
    (hf : (Fintype.card V:ℝ)^((999:ℝ)/1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    ∃ w ∈ ball S ⌊3*(U:ℝ)*Real.log (Fintype.card V)⌋₊,
      (Fintype.card V:ℝ)^((98:ℝ)/100) ≤ ((fixed w).card:ℝ) ∧
      ((fixed w).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000) := by
  obtain ⟨q,_,hq,g,_,hw,hbounds⟩ := lemma_fifteen_product hs hL p hsup hp h hh hf hm
  refine ⟨word h g,ball_mono (Nat.le_floor ?_) hw,hbounds⟩
  push_cast
  exact mul_le_mul_of_nonneg_left hq (by positivity)

end WordBall

end

section

namespace Fifteen
open Finset LowDegree Law Law.Prob

theorem mix_of_accurate {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (p : Prob V) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hd : Real.log (Fintype.card V) ≤ (D : ℝ)) (hn : D ≤ Fintype.card V)
    (hp : Accuracy.Accurate D p.w) : Mix p := by
  have hD : 2 ≤ D := by
    exact_mod_cast (show (2 : ℝ) ≤ D by linarith only [hL,hd])
  have hN : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hD.trans hn
  have hN₀ : 0 < (Fintype.card V : ℝ) := by linarith only [hN]
  have hpair := ((accurate_iff p D).mp hp).mono hD hn
  have hc : (Fintype.card (Tuple V 2) : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    rw [WordBall.label_card]
    exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) 2
  intro a b
  let M : ℝ := Fintype.card (Tuple V 2)
  have hM : 0 < M := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
  have he : |p.imageMass a b - M⁻¹| ≤ 2 * Real.exp (-10 * D) := by
    refine le_trans ?_ ((err_iff p 2 _).mp hpair a)
    exact single_le_sum (f := fun y => |p.imageMass a y - M⁻¹|)
      (fun _ _ => abs_nonneg _) (mem_univ b)
  calc
    _ = M * |p.imageMass a b - M⁻¹| := by
      have hh := abs_mul M (p.imageMass a b - M⁻¹)
      rw [abs_of_pos hM, mul_sub, mul_inv_cancel₀ hM.ne'] at hh
      exact hh
    _ ≤ (Fintype.card V : ℝ)^2 * ((Fintype.card V : ℝ) * Real.exp (-10 * D)) :=
      mul_le_mul hc (he.trans (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le))
        (abs_nonneg _) (sq_nonneg _)
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hN₀,sq]
      conv_lhs => rw [← Real.exp_log hN₀]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hL,hd]

end Fifteen

end

section

namespace WordBall
open Finset LowDegree BoundaryDecay Law Fifteen
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U R D j r : ℕ}

theorem lemma_fifteen_of_accurate (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (p : Prob V) (hsup : p.Supported S U) (hur : U ≤ R)
    (hd : Real.log (Fintype.card V) ≤ (D:ℝ)) (hn : D ≤ Fintype.card V)
    (hp : Accuracy.Accurate D p.w) (h : Equiv.Perm V) (hh : h ∈ ball S R)
    (hf : (Fintype.card V:ℝ)^((999:ℝ)/1000) < (fixed h).card)
    (hm : 51 * Fintype.card V < 100 * (univ.filter (fun x => h x ≠ x)).card) :
    ∃ w ∈ ball S ⌊3*(R:ℝ)*Real.log (Fintype.card V)⌋₊,
      (Fintype.card V:ℝ)^((98:ℝ)/100) ≤ ((fixed w).card:ℝ) ∧
      ((fixed w).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000) :=
  lemma_fifteen hs hL p (fun g hg => ball_mono hur (hsup g hg))
    (mix_of_accurate p hL hd hn hp) h hh hf hm

end WordBall

end

section

namespace Sixteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section

def rad (W : ℕ) (L : ℝ) (a : ℕ) := W * ⌈L⌉₊ ^ a

variable {L : ℝ} {a b W R c : ℕ}

lemma large_ceil (hL : 100000000 ≤ L) : 100000000 ≤ ⌈L⌉₊ := by
  exact_mod_cast hL.trans (Nat.le_ceil L)

lemma rad_mono (W : ℕ) (hL : 100000000 ≤ L) (hab : a ≤ b) :
    rad W L a ≤ rad W L b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := large_ceil hL; omega) hab)

lemma rad_base (W a : ℕ) (hL : 100000000 ≤ L) : W ≤ rad W L a := by
  simpa only [rad,pow_zero,mul_one] using rad_mono W hL (Nat.zero_le a)

lemma rad_factor (W : ℕ) (hL : 100000000 ≤ L) (hc : c ≤ 100000000) (hab : a < b) :
    c * rad W L a ≤ rad W L b := by
  refine le_trans ?_ (rad_mono W hL (show a+1 ≤ b from hab))
  unfold rad
  rw [pow_succ,mul_comm c,← mul_assoc W]
  exact Nat.mul_le_mul_left _ (hc.trans (large_ceil hL))

lemma rad_real (W a b : ℕ) (hL : 100000000 ≤ L) :
    (rad W L a:ℝ) * L^b ≤ (rad W L (a+b):ℝ) := by
  unfold rad
  rw [pow_add,← mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [hL]) (Nat.le_ceil _) _) (by positivity)

lemma rad_floor (W a : ℕ) (hL : 100000000 ≤ L) :
    ⌊(rad W L a:ℝ)*L^12⌋₊ ≤ rad W L (a+12) := by
  exact Nat.floor_le_of_le (rad_real W a 12 hL)

lemma rad_product (W : ℕ) (hL : 100000000 ≤ L) :
    ⌊3*(rad W L 32:ℝ)*L⌋₊ ≤ rad W L 40 := by
  apply Nat.floor_le_of_le
  have h := rad_real W 32 1 hL
  rw [pow_one] at h
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  exact_mod_cast rad_factor W hL (by decide : 3 ≤ 100000000) (by decide : 32+1 < 40)

lemma two_le (n : ℕ) (hL : 100000000 ≤ Real.log n) : 2 ≤ n := by
  by_contra! h
  have hu : (n:ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
  linarith only [hL, Real.log_nonpos (Nat.cast_nonneg n) hu]

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}

lemma narrow (h : NoSmall S R) (hr : W ≤ R) : NoSmall S W :=
  fun g hg => h g (ball_mono (Nat.mul_le_mul_left 2 hr) hg)

lemma log_ball_mono (S : Finset (Equiv.Perm V)) (hr : W ≤ R) :
    Real.log (ball S W).card ≤ Real.log (ball S R).card :=
  Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S W⟩))
    (Nat.cast_le.mpr (card_le_card (ball_mono hr)))

lemma exp_mono (S : Finset (Equiv.Perm V)) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hr : W ≤ R) : exponent S W ≤ exponent S R :=
  div_le_div_of_nonneg_right (log_ball_mono S hr) (by linarith only [hL])

end
end Sixteen

end

section

open Finset LowDegree Law Law.Prob BoundaryDecay StepBridge Ten
namespace WordBall
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W U D : ℕ} {σ : Prob V}

theorem reach_mass {R : ℕ} {u : Prob V} (hu : u.Supported S R)
    (hmin : ∀ x y : Tuple V D,
      1 / (2 * (Fintype.card (Tuple V D) : ℝ)) ≤ u.imageMass x y) :
    ∀ p q : Tuple V D, ∃ g ∈ ball S R, ∀ i, g (p i) = q i := by
  intro p q
  have hc : 0 < (Fintype.card (Tuple V D) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  have hpos : 0 < u.imageMass p q := lt_of_lt_of_le (by positivity) (hmin p q)
  obtain ⟨g,hg,he⟩ : ∃ g ∈ ball S R, onTuple D g p = q := by
    by_contra! hnone
    apply hpos.ne'
    refine sum_eq_zero fun g _ => ?_
    split
    · rename_i he
      by_contra hg
      exact hnone g (hu g hg) he
    · exact rfl
  exact ⟨g,hg,fun i => congrArg (fun t : Tuple V D => t i) he⟩

theorem reach_accurate (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hd : 1 ≤ D)
    (hσ : σ.Supported S U) (hmix : Accuracy.Accurate D σ.w) :
    ∀ p q : Tuple V D, ∃ g ∈ ball S (2*U), ∀ i, g (p i) = q i := by
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hlow : 16 ≤ Real.exp (10 * D) := calc
    _ = (4 : ℝ)^2 := by norm_num
    _ ≤ Real.exp (5 * D)^2 :=
      pow_le_pow_left₀ (by norm_num)
        (le_trans (by linarith only [hd']) (Real.add_one_le_exp _)) _
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  have he : 2 * Real.exp (-10 * D) ≤ 1/8 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [hlow]
  have herr : σ.Err D (1/8) := fun x f hf => (((accurate_iff σ D).mp hmix) x f hf).trans he
  obtain ⟨u,hu,hmin⟩ := Ten.mixing hs hσ herr
  exact reach_mass hu hmin

end
end WordBall

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Sixteen
open WordBall Real

lemma base_pos {n : ℕ} (hL : 100000000 ≤ log n) : 0 < (n:ℝ) := by
  by_contra! h
  linarith only [hL,log_nonpos (Nat.cast_nonneg n) (h.trans zero_le_one)]

theorem threshold (n : ℕ) (hL : 100000000 ≤ Real.log n) :
    4*(⌈Real.log n^4⌉₊:ℝ) ≤ 5*Real.log n^4 ∧
    5*Real.log n^4 ≤ (n:ℝ)^((1:ℝ)/10000) ∧
    19*Real.log (Real.log n) ≤ (9/10:ℝ)*Real.log n := by
  have hn := base_pos hL
  let L := log n
  change 100000000 ≤ L at hL
  have hL0 : 0 < L := by linarith only [hL]
  refine ⟨?_,?_,?_⟩
  · change 4*(⌈L^4⌉₊:ℝ) ≤ 5*L^4
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ L^4 by positivity),
      pow_le_pow_left₀ (by norm_num) hL 4]
  · rw [rpow_def_of_pos hn]
    change 5*L^4 ≤ exp (L*(1/10000))
    have hs : 5*(120000:ℝ)^12 ≤ L^8 :=
      (by norm_num : 5*(120000:ℝ)^12 ≤ (100000000:ℝ)^8).trans
        (pow_le_pow_left₀ (by norm_num) hL 8)
    calc
      _ = (5*(120000:ℝ)^12)*L^4 / (120000:ℝ)^12 := by ring
      _ ≤ L^8*L^4 / (120000:ℝ)^12 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
          (by norm_num)
      _ = (L/120000)^12 := by ring
      _ ≤ exp (L/120000)^12 :=
        pow_le_pow_left₀ (by positivity)
          (by linarith only [add_one_le_exp (L/120000)]) 12
      _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  · change 19*log L ≤ 9/10*L
    have hh := log_le_sub_one_of_pos (show 0 < L/100 by positivity)
    rw [log_div hL0.ne' (by norm_num)] at hh
    linarith only [hL,hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

theorem reduced_sizes (n : ℕ) (T F : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : 10^30 * Real.log n ≤ T) (ht : T ≤ (n:ℝ)^((1:ℝ)/10000))
    (hF : (n:ℝ)^((98:ℝ)/100) ≤ F) :
    let L := Real.log n
    let k := ⌊(1-eta)*T⌋₊
    (9/10:ℝ)*L ≤ (9999/10000:ℝ)*Real.log F ∧
    (9999/10000:ℝ)*T ≤ k ∧ (k:ℝ) ≤ F^((1:ℝ)/3) ∧
    (T-(k:ℝ))*L ≤ (1/10^8:ℝ)*k*Real.log F := by
  have hn := base_pos hL
  have hF0 : 0 < F := (rpow_pos_of_pos hn _).trans_le hF
  rw [rpow_def_of_pos hn] at hF ht
  intro L k
  change 100000000 ≤ L at hL
  change 10^30 * L ≤ T at hT
  change T ≤ exp (L*(1/10000)) at ht
  have hlog : L*(98/100) ≤ log F := (le_log_iff_exp_le hF0).mpr hF
  have hL0 : 0 < L := by linarith only [hL]
  have hT0 : 0 < T := by linarith only [hT,hL]
  have hlow : (1-eta)*T < (k:ℝ)+1 := Nat.lt_floor_add_one _
  unfold eta at hlow
  have hk : (9999/10000:ℝ)*T ≤ k := by linarith only [hlow,hL,hT]
  have hkT : (k:ℝ) ≤ T := by
    have he : 0 < eta := by norm_num [eta]
    have he' : 0 < 1-eta := by norm_num [eta]
    exact (Nat.floor_le (mul_pos he' hT0).le).trans
      (mul_le_of_le_one_left hT0.le (by linarith only [he]))
  refine ⟨by linarith only [hlog,hL],hk,hkT.trans (ht.trans ?_),?_⟩
  · rw [rpow_def_of_pos hF0,exp_le_exp]
    linarith only [hlog,hL]
  · have hgap : T-(k:ℝ) ≤ (1/10^9:ℝ)*k := by linarith only [hlow,hT,hL]
    have hh := mul_le_mul_of_nonneg_right hgap hL0.le
    have hl := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
    linarith only [hh,hl,mul_nonneg (Nat.cast_nonneg k) hL0.le]

lemma first_round (L T F : ℝ) (hL : 100000000 ≤ L) (hT : 10^30 * L ≤ T)
    (hlo : 1 ≤ log F) (hhi : log F ≤ L) :
    let k := ⌊T-1⌋₊ - ⌈10000*log F⌉₊
    (9999/10000:ℝ)*T ≤ k ∧ (k:ℝ) ≤ T ∧
      (T-(k:ℝ))*L ≤ (1/10^8:ℝ)*k*log F := by
  intro k
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 10000*log F by linarith only [hlo])
  have hnat : ⌊T-1⌋₊ ≤ k + ⌈10000*log F⌉₊ := by unfold k; omega
  have hreal : (⌊T-1⌋₊:ℝ) ≤ (k:ℝ) + ⌈10000*log F⌉₊ := by exact_mod_cast hnat
  have hgap : T-(k:ℝ) ≤ 10003*log F := by
    linarith only [hceil,hreal,hlo,Nat.lt_floor_add_one (T-1)]
  have hk : (9999/10000:ℝ)*T ≤ k := by linarith only [hgap,hhi,hL,hT]
  refine ⟨hk,?_,?_⟩
  · have hle : k ≤ ⌊T-1⌋₊ := Nat.sub_le _ _
    exact (Nat.cast_le.mpr hle).trans
      ((Nat.floor_le (by linarith only [hL,hT])).trans (by linarith))
  · have hfactor : 10003*L ≤ (1/10^8:ℝ)*k := by linarith only [hk,hL,hT]
    have hl := mul_le_mul_of_nonneg_right hgap (show 0 ≤ L by linarith only [hL])
    have hr := mul_le_mul_of_nonneg_right hfactor (show 0 ≤ log F by linarith only [hlo])
    linarith only [hl,hr]

lemma first_gain (L T : ℝ) (k j : ℕ) (hL : 100000000 ≤ L)
    (hll : 1 ≤ log L) (hT : 10^30 * L ≤ T) (hk : (9999/10000:ℝ)*T ≤ k)
    (hj : (j:ℝ)+2 = k)
    (hloss : (T-(k:ℝ))*L ≤ (1/10^8:ℝ)*k*log (L^20)) :
    T*L+(1/10^8:ℝ)*T*log L ≤ (j:ℝ)*L+(1/1000:ℝ)*j*log j := by
  rw [log_pow,Nat.cast_ofNat] at hloss
  have hlj : 1000000*L ≤ j := by linarith only [hk,hT,hj,hL]
  have hkj : (k:ℝ) ≤ 2*j := by linarith only [hlj,hL,hj]
  have htj : T ≤ 2*(j:ℝ) := by linarith only [hk,hT,hj,hL]
  have hp : 0 < L := by linarith only [hL]
  have hp' : 0 ≤ log L := by linarith only [hll]
  have hlog : log L ≤ log j :=
    log_le_log hp (by linarith only [hlj,hL])
  have he := congrArg (fun x : ℝ => x*L) hj
  change ((j:ℝ)+2)*L = (k:ℝ)*L at he
  have h₁ := mul_le_mul_of_nonneg_right hkj hp'
  have h₂ := mul_le_mul_of_nonneg_right htj hp'
  have h₃ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)
  have h₄ := mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg j)
  linarith only [hloss,he,h₁,h₂,h₃,h₄,hlj,hL]

theorem first_sizes (n : ℕ) (T F : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : 10^30 * Real.log n ≤ T) (ht : T ≤ 5 * Real.log n^4)
    (hF : Real.log n^20 ≤ F) (hf : F ≤ (n:ℝ)^((999:ℝ)/1000)) :
    let L := Real.log n
    let k := ⌊T-1⌋₊ - ⌈10000*Real.log F⌉₊
    let j := k-2
    19*Real.log L ≤ (9999/10000:ℝ)*Real.log F ∧
      (9999/10000:ℝ)*T ≤ k ∧ (k:ℝ) ≤ F^((1:ℝ)/3) ∧
      (T-(k:ℝ))*L ≤ (1/10^8:ℝ)*k*Real.log F ∧
      j+2 ≤ k ∧ L ≤ j ∧ (j:ℝ) ≤ (n:ℝ)^((999:ℝ)/1000)+1 ∧
      (F=L^20 → T*L+(1/10^8:ℝ)*T*Real.log L ≤ (j:ℝ)*L+(1/1000:ℝ)*j*Real.log j) := by
  have hn := base_pos hL
  intro L k j
  change 100000000 ≤ L at hL
  change 10^30 * L ≤ T at hT
  change T ≤ 5*L^4 at ht
  change L^20 ≤ F at hF
  have hL0 : 0 < L := by linarith only [hL]
  have hll : 1 ≤ log L :=
    (le_log_iff_exp_le hL0).mpr (by linarith only [hL,exp_one_lt_three])
  have hF1 : 1 ≤ F := (one_le_pow₀ (by linarith only [hL] : 1 ≤ L)).trans hF
  have hF0 : 0 < F := lt_of_lt_of_le zero_lt_one hF1
  have hlog := log_le_log (by positivity : 0 < L^20) hF
  rw [log_pow,Nat.cast_ofNat] at hlog
  have hhi : log F ≤ L := by
    have hu := log_le_log hF0 hf
    rw [rpow_def_of_pos hn,log_exp] at hu
    change log F ≤ L*(999/1000) at hu
    linarith only [hu,hL]
  obtain ⟨hk,hkt,hloss⟩ := first_round L T F hL hT (by linarith only [hlog,hll]) hhi
  change (9999/10000:ℝ)*T ≤ k at hk
  have hroot : (k:ℝ) ≤ F^((1:ℝ)/3) := by
    refine hkt.trans (ht.trans ?_)
    calc
      _ ≤ L*L^4 :=
        mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
      _ = L^5 := by ring
      _ = exp (5*log L) := by
        rw [show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hL0]
      _ ≤ _ := by rw [rpow_def_of_pos hF0,exp_le_exp]; linarith only [hll,hlog]
  have hlk : L+2 ≤ (k:ℝ) := by linarith only [hL,hT,hk]
  have hk2 : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith only [hlk,hL])
  have hj : j+2 = k := Nat.sub_add_cancel hk2
  have hj' : (j:ℝ)+2 = k := by exact_mod_cast hj
  refine ⟨by linarith only [hlog,hll],hk,hroot,hloss,hj.le,by linarith only [hj',hlk],?_,?_⟩
  · have hroot' : F^((1:ℝ)/3) ≤ F :=
      (rpow_le_rpow_of_exponent_le hF1 (by norm_num : (1:ℝ)/3 ≤ 1)).trans_eq (rpow_one _)
    linarith only [hj',hroot,hroot',hf]
  · intro he
    refine first_gain L T k j hL hll hT hk hj' ?_
    rw [← he]
    exact hloss

end Sixteen

end

section

open Finset WordBall Law Law.Prob
namespace Sixteen

def Ready {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W D : ℕ) : Prop :=
  ∃ σ : Prob V, σ.Supported S W ∧ (∀ g, σ.w g⁻¹ = σ.w g) ∧ Accuracy.Accurate D σ.w

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W D R J : ℕ}

theorem Ready.mono (h : Ready S W D) (hW : W ≤ R) (hJ : J ≤ D)
    (hd : D ≤ Fintype.card V) : Ready S R J := by
  obtain ⟨σ,hσ,hinv,hmix⟩ := h
  refine ⟨σ,fun g hg => ball_mono hW (hσ g hg),hinv,(accurate_iff σ J).mpr ?_⟩
  have he := ((accurate_iff σ D).mp hmix).mono hJ hd
  intro x f hf
  refine (he x f hf).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Real.exp_le_exp]
  linarith only [Nat.cast_le (α := ℝ) |>.mpr hJ]

lemma radius_upgrade (W : ℕ) {L : ℝ} (hL : 100000000 ≤ L) :
    10^30 * (W : ℝ) * L^2 ≤ ((W * ⌈L⌉₊^10 : ℕ) : ℝ) := by
  have hp : 0 ≤ L := by linarith only [hL]
  have h8 : (10 : ℝ)^30 ≤ L^8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 8)
  push_cast
  calc
    _ ≤ L^8 * W * L^2 := by gcongr
    _ = (W : ℝ) * L^10 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (Nat.le_ceil _) 10)
      (Nat.cast_nonneg _)

lemma log_increment (D : ℕ) (hD : (10 : ℝ)^27 ≤ D) :
    let d := ⌊(1 + alpha/1000) * D⌋₊
    D < d ∧ Real.log D + 1/10^22 ≤ Real.log d := by
  intro d
  have hfloor : (1 + alpha/1000) * D < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  norm_num [alpha,eta] at hfloor
  have hlt : (D : ℝ) < d := by linarith only [hfloor,hD]
  have hp : 0 < (D : ℝ) := by linarith only [hD]
  have hp' := hp.trans hlt
  have hratio : (D : ℝ) / d ≤ 1 - 1/10^22 :=
    (div_le_iff₀ hp').mpr (by linarith only [hfloor,hD])
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp hp')
  rw [Real.log_div hp.ne' hp'.ne'] at hlog
  exact ⟨Nat.cast_lt.mp hlt,by linarith only [hlog,hratio]⟩

theorem extend_law (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hD : (100/alpha)*Real.log (Fintype.card V) ≤ D)
    (hd : D ≤ Fintype.card V) (hJ : (J : ℝ) ≤ (1-eta)*exponent S W)
    (hcap : (J : ℝ) ≤ (Fintype.card V : ℝ)^((1 : ℝ)/1000)) (hr : Ready S W D) :
    let L := Real.log (Fintype.card V)
    let R := W * ⌈L⌉₊^10
    (∃ d : ℕ, D < d ∧ d ≤ J ∧ Real.log D + 1/10^22 ≤ Real.log d ∧ Ready S R d) ∨
      (Ready S R J ∧ (∀ m : ℕ, 2*m ≤ J → Ready S W m)) := by
  intro L R
  have hbig : (10 : ℝ)^27 ≤ D := by
    have hd' := hD
    norm_num [alpha,eta] at hd'
    linarith only [hd',hL]
  have hn : 9 ≤ Fintype.card V :=
    le_trans (show 9 ≤ D by exact_mod_cast (show (9 : ℝ) ≤ D by linarith only [hbig])) hd
  have hW : W ≤ R := by
    have hc : 0 < ⌈L⌉₊ := Nat.ceil_pos.mpr (by unfold L; linarith only [hL])
    exact Nat.le_mul_of_pos_right W (pow_pos hc 10)
  have grow (k : ℕ) (hk : k ≤ J) (hu : (k : ℝ) ≤ (1+alpha/1000)*D) :
      Ready S R k := by
    rcases le_or_gt k D with hkD | hkD
    · exact hr.mono hW hkD hd
    obtain ⟨σ,hσ,hinv,hmix⟩ := hr
    have hk' : (k : ℝ) ≤ J := Nat.cast_le.mpr hk
    obtain ⟨T,ρ,hT,hρ,hi,ha⟩ := proposition_nine hs h hn hD hkD hu
      (hk'.trans hJ) (hk'.trans hcap) hσ hinv hmix
    have hTR : T ≤ R := Nat.cast_le.mp (hT.trans (radius_upgrade W hL))
    exact ⟨ρ,fun g hg => ball_mono hTR (hρ g hg),hi,ha⟩
  by_cases hu : (J : ℝ) ≤ (1+alpha/1000)*D
  · right
    refine ⟨grow J le_rfl hu,fun m hm => hr.mono le_rfl ?_ hd⟩
    have hm' : 2 * (m : ℝ) ≤ J := by exact_mod_cast hm
    norm_num [alpha,eta] at hu
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [hm',hu,hbig])
  · left
    let d := ⌊(1+alpha/1000)*D⌋₊
    have hfloor : (d : ℝ) ≤ (1+alpha/1000)*D :=
      Nat.floor_le (by norm_num [alpha,eta])
    have hdJ : d ≤ J := Nat.cast_le.mp (hfloor.trans (le_of_not_ge hu))
    obtain ⟨hinc,hlog⟩ := log_increment D hbig
    exact ⟨d,hinc,hdJ,hlog,grow d hdJ hfloor⟩

end Sixteen

end

section

open Finset WordBall
namespace Sixteen

lemma base_one {n : ℕ} (hL : 100000000 ≤ Real.log n) : 1 ≤ (n : ℝ) := by
  by_contra! hn
  linarith only [hL,Real.log_nonpos (Nat.cast_nonneg n) hn.le]

lemma capped_degree (n : ℕ) (T : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : 0 ≤ T) (ht : T ≤ (n : ℝ)^((1 : ℝ)/10000)) :
    (⌊(1-eta)*T⌋₊ : ℝ) ≤ (n : ℝ)^((1 : ℝ)/1000) ∧ ⌊(1-eta)*T⌋₊ ≤ n := by
  have hn := base_one hL
  have he : 0 ≤ 1 - eta := by norm_num [eta]
  have hf := Nat.floor_le (mul_nonneg he hT)
  have hcap : (⌊(1-eta)*T⌋₊ : ℝ) ≤ (n : ℝ)^((1 : ℝ)/1000) := calc
    _ ≤ (1-eta)*T := hf
    _ ≤ T := mul_le_of_le_one_left hT (by norm_num [eta])
    _ ≤ _ := ht.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  refine ⟨hcap,Nat.cast_le (α := ℝ) |>.mp (hcap.trans ?_)⟩
  exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1 : ℝ)/1000 ≤ 1)).trans_eq
    (Real.rpow_one _)

theorem target_degree (n : ℕ) (T : ℝ) (hL : 100000000 ≤ Real.log n)
    (hT : 10^30 * Real.log n ≤ T) (ht : T ≤ (n : ℝ)^((1 : ℝ)/10000)) :
    Real.log n ≤ (⌊(1-eta)*T⌋₊ : ℝ) ∧ ⌊(1-eta)*T⌋₊ ≤ n := by
  have hT0 : 0 ≤ T := by linarith only [hL,hT]
  refine ⟨?_,(capped_degree n T hL hT0 ht).2⟩
  have hf := Nat.lt_floor_add_one ((1-eta)*T)
  unfold eta at hf ⊢
  linarith only [hL,hT,hf]

end Sixteen

end

section

namespace Sixteen
open WordBall Finset

theorem exp_upper {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W : ℕ) (hn : 9 ≤ Fintype.card V) :
    exponent S W ≤ (Fintype.card V : ℝ) := by
  have hn' : (1 : ℝ) < Fintype.card V := by
    exact_mod_cast (show 1 < Fintype.card V by omega)
  have hcard : (ball S W).card ≤ Fintype.card V ^ Fintype.card V := by
    refine (card_le_univ _).trans ?_
    have he := Fintype.card_le_of_injective (fun g : Equiv.Perm V => (g : V → V))
      (fun _ _ h => Equiv.ext (congrFun h))
    rwa [Fintype.card_fun] at he
  have hreal : ((ball S W).card : ℝ) ≤ (Fintype.card V : ℝ) ^ Fintype.card V := by
    exact_mod_cast hcard
  have hpos : 0 < ((ball S W).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_mem S W⟩)
  rw [exponent, div_le_iff₀ (Real.log_pos hn')]
  simpa only [Real.log_pow] using Real.log_le_log hpos hreal

theorem start_size (n : ℕ) (H T : ℝ) (hn : 9 ≤ n)
    (hH : Real.exp (Real.exp 100000) ≤ H) (ht : H * Real.log n ≤ T) (hu : T ≤ n) :
    100000000 ≤ Real.log n ∧ 100000 ≤ Real.log (Real.log n) ∧
      10^30 ≤ H ∧ 1 ≤ Real.log T ∧ 0 < T := by
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le (by linarith only [hn'])).mpr
      (by linarith only [Real.exp_one_lt_three,hn'])
  have hHp := (Real.exp_pos _).trans_le hH
  have hHT := (le_mul_of_one_le_right hHp.le hlog).trans ht
  have hTp := hHp.trans_le hHT
  have hlogT : Real.exp 100000 ≤ Real.log T :=
    (Real.le_log_iff_exp_le hTp).mpr (hH.trans hHT)
  have hlogn := hlogT.trans (Real.log_le_log hTp hu)
  have hbig : (10 : ℝ)^30 ≤ Real.exp 100000 := calc
    _ = (1000 : ℝ)^10 := by norm_num
    _ ≤ Real.exp 10000 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (Real.add_one_le_exp 10000)) 10
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  exact ⟨by linarith only [hbig,hlogn],
    (Real.le_log_iff_exp_le (by linarith only [hlog])).mpr hlogn,
    by linarith only [hbig,Real.add_one_le_exp (Real.exp 100000),hH],
    by linarith only [hbig,hlogT],hTp⟩

theorem rad_cost (W a : ℕ) (L : ℝ) (hW : 1 ≤ W) (ha : a ≤ 100)
    (hL : 100000000 ≤ L) :
    Real.log (rad W L a) ≤ Real.log W + 200 * Real.log L := by
  have hw : 0 < (W : ℝ) := Nat.cast_pos.mpr hW
  have ha' : (a : ℝ) ≤ 100 := by exact_mod_cast ha
  have hc : (1 : ℝ) ≤ ⌈L⌉₊ := le_trans (by linarith only [hL]) (Nat.le_ceil L)
  have hc' : 0 < (⌈L⌉₊ : ℝ) := zero_lt_one.trans_le hc
  have hceil : (⌈L⌉₊ : ℝ) ≤ L^2 := by
    have hf := Nat.ceil_lt_add_one (show 0 ≤ L by linarith only [hL])
    nlinarith only [hf,hL]
  have hlog := Real.log_le_log hc' hceil
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  rw [rad, Nat.cast_mul, Nat.cast_pow, Real.log_mul hw.ne' (pow_pos hc' a).ne',
    Real.log_pow]
  have hmul := mul_le_mul ha' hlog (Real.log_nonneg hc) (by norm_num)
  linarith only [hmul]

theorem constant_cost (W : ℕ) (hW : 1 ≤ W) :
    Real.log (4000000*W : ℕ) ≤ Real.log W + 100 := by
  have hw : 0 < (W : ℝ) := Nat.cast_pos.mpr hW
  have hb : (4000000 : ℝ) ≤ Real.exp 100 := calc
    _ ≤ (11 : ℝ)^10 := by norm_num
    _ ≤ Real.exp 10 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (Real.add_one_le_exp 10)) 10
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4000000)).mpr hb
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hw.ne', add_comm]
  exact add_le_add le_rfl h

end Sixteen

end

section

namespace Sixteen
open Finset WordBall BoundaryDecay LowDegree BabaiDiameter.Complement
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {U j : ℕ}

def stab (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S (6*U)).filter (fun g => onTuple j g x = x)

end
end Sixteen

end

section

namespace Sixteen
open Finset WordBall Fourteen

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {U : ℕ} {h : Equiv.Perm V} {X Y : Finset V}

theorem central_inverse (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    {g : Equiv.Perm V} (hg : g ∈ central S U h X) : g⁻¹ ∈ central S U h X := by
  obtain ⟨hb,hc,hx⟩ := mem_central.mp hg
  refine mem_central.mpr ⟨inv_mem hs hb,?_,?_⟩
  · suffices g * (g⁻¹ * h) = g * (h * g⁻¹) from mul_left_cancel this
    rw [mul_inv_cancel_left,← mul_assoc,hc,mul_assoc,mul_inv_cancel,mul_one]
  · exact fun z hz => g.symm_apply_eq.mpr (hx z hz).symm

theorem lift_list {P : Finset (Equiv.Perm ↥Y)}
    (hP : ∀ s, s ∈ P ↔ ∃ g ∈ central S U h X, ∀ y : ↥Y, (s y).val = g y.val)
    (l : List (Equiv.Perm ↥Y)) (hl : ∀ s ∈ l, s ∈ P) :
    ∃ g ∈ ball S (2*U*l.length), ∀ y : ↥Y, (l.prod y).val = g y.val := by
  induction l with
  | nil => exact ⟨1,one_mem _ _,fun _ => rfl⟩
  | cons s l ih =>
    obtain ⟨g,hg,he⟩ := (hP s).mp (hl s List.mem_cons_self)
    obtain ⟨v,hv,hf⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem s ha))
    refine ⟨g*v,?_,?_⟩
    · rw [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
      exact WordBall.mul_mem (mem_central.mp hg).1 hv
    · intro y
      change (s (l.prod y)).val = g (v y.val)
      rw [he,hf]

theorem lift_large (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V) (X Y : Finset V)
    (P : Finset (Equiv.Perm ↥Y))
    (hP : ∀ s, s ∈ P ↔ ∃ g ∈ central S U h X, ∀ y : ↥Y, (s y).val = g y.val) :
    (∀ s ∈ P, s⁻¹ ∈ P) ∧ ∀ R : ℕ, 2 ≤ Y.card →
      (∀ a ∈ alternatingGroup ↥Y, a ∈ ball P R) →
      Y.card.factorial ≤ 2*(ball S (2*U*R)).card := by
  constructor
  · intro s hs'
    obtain ⟨g,hg,he⟩ := (hP s).mp hs'
    refine (hP _).mpr ⟨g⁻¹,central_inverse hs hg,?_⟩
    intro y
    change (s.symm y).val = g.symm y.val
    apply g.injective
    rw [← he, s.apply_symm_apply, g.apply_symm_apply]
  intro R hY hall
  have hex (a : alternatingGroup ↥Y) : ∃ g ∈ ball S (2*U*R),
      ∀ y : ↥Y, (a.val y).val = g y.val := by
    obtain ⟨l,hl,hR,he⟩ := mem_ball.mp (hall a.val a.property)
    obtain ⟨g,hg,hf⟩ := lift_list hP l hl
    rw [he] at hf
    exact ⟨g,ball_mono (Nat.mul_le_mul_left _ hR) hg,hf⟩
  choose v hv he using hex
  let code (a : alternatingGroup ↥Y) : ↥(ball S (2*U*R)) := ⟨v a,hv a⟩
  have hinj : Function.Injective code := by
    intro a b hab
    have hval : v a = v b := congrArg Subtype.val hab
    apply Subtype.ext
    apply Equiv.ext
    intro y
    apply Subtype.ext
    rw [he,he,hval]
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe] at hc
  let : Nontrivial ↥Y := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    exact hY)
  have hcard := Nat.mul_le_mul_left 2 hc
  rw [two_mul_card_alternatingGroup,Fintype.card_perm,Fintype.card_coe] at hcard
  exact hcard

end Sixteen

end

section

namespace Sixteen
open Finset WordBall LowDegree BoundaryDecay Fourteen
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def Nine (S : Finset (Equiv.Perm V)) : Prop :=
  ∀ p q : Tuple V 9, ∃ g ∈ Subgroup.closure (S : Set (Equiv.Perm V)),
    ∀ i, g (p i) = q i

def Child (S : Finset (Equiv.Perm V)) (U : ℕ) (H lo : ℝ) : Prop :=
  ∃ (Y : Finset V) (P : Finset (Equiv.Perm ↥Y)),
    9 ≤ Y.card ∧ Y.card < Fintype.card V ∧ lo ≤ Real.log Y.card ∧
    Real.log Y.card ≤ (999/1000 : ℝ)*Real.log (Fintype.card V) ∧
    (∀ g ∈ P, g⁻¹ ∈ P) ∧ Nine P ∧ H * Real.log Y.card ≤ exponent P 1 ∧
    ∀ R : ℕ, (∀ g ∈ alternatingGroup ↥Y, g ∈ ball P R) →
      Y.card.factorial ≤ 2*(ball S (2*U*R)).card

theorem generator_exponent (P : Finset (Equiv.Perm V)) (a : ℝ)
    (hN : 0 < (Fintype.card V : ℝ)) (hL : 0 < Real.log (Fintype.card V))
    (ha : (Fintype.card V : ℝ)^a ≤ P.card) : a ≤ exponent P 1 := by
  have hp : P ⊆ ball P 1 := by
    intro g hg
    exact mem_ball.mpr ⟨[g],by simp [hg]⟩
  have hc := Real.log_le_log (Real.rpow_pos_of_pos hN a)
    (ha.trans (Nat.cast_le.mpr (card_le_card hp)))
  rw [Real.log_rpow hN] at hc
  exact (le_div_iff₀ hL).mpr hc

theorem absorb_loss {T L k F lo : ℝ} (ht : 0 ≤ T) (hF : 0 ≤ F)
    (hlo : lo ≤ (9999/10000 : ℝ)*F) (hk : (9999/10000 : ℝ)*T ≤ k)
    (hloss : (T-k)*L ≤ (1/10^8 : ℝ)*k*F) :
    T*L + (1/10^8 : ℝ)*T*lo ≤ k*L + (1/10000000 : ℝ)*k*F := by
  have ha := mul_le_mul_of_nonneg_left hlo ht
  have hb := mul_le_mul_of_nonneg_right hk hF
  linarith only [ha,hb,hloss,mul_nonneg ht hF]

theorem many_fixed {S : Finset (Equiv.Perm V)} {U k : ℕ} {H T lo : ℝ}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : Equiv.Perm V) (hh : h ∈ ball S U)
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hH : 10^30 ≤ H)
    (hT : H*Real.log (Fintype.card V) ≤ T) (hl : 10 ≤ lo)
    (hlo : lo ≤ (9999/10000 : ℝ)*Real.log (fixed h).card)
    (hf : ((fixed h).card : ℝ) ≤ (Fintype.card V : ℝ)^((999 : ℝ)/1000))
    (hk : (9999/10000 : ℝ)*T ≤ k) (hu : (k : ℝ) ≤ ((fixed h).card : ℝ)^((1 : ℝ)/3))
    (hloss : (T-(k : ℝ))*Real.log (Fintype.card V) ≤ (1/10^8 : ℝ)*k*Real.log (fixed h).card)
    (ht : ∀ p q : Tuple V k, ∃ g ∈ ball S U, ∀ i, g (p i) = q i) :
    T*Real.log (Fintype.card V) + (1/10^8 : ℝ)*T*lo ≤ Real.log (ball S (4*U)).card ∨
      Child S U H lo := by
  have hL₀ : 0 ≤ Real.log (Fintype.card V) := by linarith only [hL]
  have hH₀ : 0 ≤ H := by linarith only [hH]
  have hT₀ := (mul_nonneg hH₀ hL₀).trans hT
  have hF₀ : 0 ≤ Real.log (fixed h).card := by linarith only [hl,hlo]
  have hlarge : 100000000 * Real.log (Fintype.card V) ≤ (k : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hH hL₀,hT,hk,hL]
  have hk' : 100000000 ≤ k := by
    exact_mod_cast (show (100000000 : ℝ) ≤ k by linarith only [hlarge,hL])
  have hcube := Fourteen.cube_bound _ _ hu
  have hfp : 0 < (fixed h).card := (pow_pos (by omega : 0 < k) 3).trans_le hcube
  have hfn := card_le_univ (fixed h)
  have hnp : 0 < Fintype.card V := hfp.trans_le hfn
  have hfk : 100000000 * Real.log (fixed h).card ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hfp) (Nat.cast_le.mpr hfn))
      (by norm_num : (0 : ℝ) ≤ 100000000)).trans hlarge
  by_cases hb : T*Real.log (Fintype.card V) + (1/10^8 : ℝ)*T*lo ≤ Real.log (ball S (4*U)).card
  · exact Or.inl hb
  right
  have hlog := (le_of_not_ge hb).trans (absorb_loss hT₀ hF₀ hlo hk hloss)
  obtain ⟨X,Y,_,hy,_,_,hbig,hky,_,_,P,hP,hcard,htrans⟩ :=
    lemma_fourteen_of_bounds hs h hh hk' hfk hcube ht hlog
  have hyp : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hylo : lo ≤ Real.log Y.card := by
    have he := Real.log_le_log (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hfp) _) hbig
    rw [Real.log_rpow (Nat.cast_pos.mpr hfp)] at he
    exact hlo.trans he
  have hyhi : Real.log Y.card ≤ (999/1000 : ℝ)*Real.log (Fintype.card V) := by
    have hyf : Y.card ≤ (fixed h).card := card_le_card (hy.trans sdiff_subset)
    have he := Real.log_le_log hyp ((Nat.cast_le.mpr hyf).trans hf)
    rw [Real.log_rpow (Nat.cast_pos.mpr hnp)] at he
    exact he
  have hylt : Y.card < Fintype.card V := by
    by_contra! hge
    have he := Real.log_le_log (Nat.cast_pos.mpr hnp) (Nat.cast_le.mpr hge)
    linarith only [hL,hyhi,he]
  obtain ⟨hsym,hlift⟩ := lift_large hs h X Y P hP
  refine ⟨Y,P,by omega,hylt,hylo,hyhi,hsym,htrans,?_,fun R => hlift R (by omega)⟩
  have hstart : H * Real.log Y.card ≤ (9998/10000 : ℝ)*k := by
    linarith only [mul_le_mul_of_nonneg_left hyhi hH₀,hT,hk,hT₀]
  refine hstart.trans (generator_exponent P _ ?_ ?_ ?_)
  · rw [Fintype.card_coe]; exact hyp
  · rw [Fintype.card_coe]; linarith only [hl,hylo]
  · rw [Fintype.card_coe]; exact hcard

end
end Sixteen

end

section

namespace Sixteen
open Finset WordBall BoundaryDecay LowDegree
noncomputable section

lemma first_radius {W R b : ℕ} {L c : ℝ} (hL : 100000000 ≤ L)
    (hc' : c ≤ 10^7) (hb : b ≤ 6)
    (hr : (R:ℝ) ≤ c * ((W:ℝ)+rad W L 10) * L^b) : R ≤ rad W L 20 := by
  have hW : (W:ℝ) ≤ rad W L 10 := Nat.cast_le.mpr (rad_base W _ hL)
  have hp : 1 ≤ L := by linarith only [hL]
  have hh : c*((W:ℝ)+rad W L 10) ≤ 20000000*rad W L 10 := by
    have hu := mul_le_mul_of_nonneg_right hc'
      (show 0 ≤ (W:ℝ)+rad W L 10 by positivity)
    linarith only [hu,hW]
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine hr.trans ((mul_le_mul hh (pow_le_pow_right₀ hp hb)
    (pow_nonneg (zero_le_one.trans hp) _) (by positivity)).trans ?_)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (rad_real W 10 6 hL) (by norm_num : (0:ℝ) ≤ 20000000)).trans ?_
  exact_mod_cast rad_factor W hL (by decide : 20000000 ≤ 100000000) (by decide : 10+6 < 20)

lemma floor_cap (n : ℕ) (hL : 100000000 ≤ Real.log n) :
    Real.log n^20 ≤ (n:ℝ)^((999:ℝ)/1000) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := two_le n hL; omega)
  have hl := (threshold n hL).2.1
  calc
    _ = (Real.log n ^ 4)^5 := by rw [← pow_mul]
    _ ≤ ((n:ℝ)^((1:ℝ)/10000))^5 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hl,show 0 ≤ Real.log n ^ 4 by positivity]) _
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W : ℕ} {H : ℝ}

def Capped (S : Finset (Equiv.Perm V)) (R : ℕ) : Prop :=
  ∀ g ∈ ball S R, g ≠ 1 → ((fixed g).card:ℝ) ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000)

end
end Sixteen

end

section

namespace Sixteen
open WordBall BoundaryDecay Finset LowDegree
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W : ℕ} {H : ℝ}

theorem high_growth (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hH : 10^30 ≤ H) (hT : H*Real.log (Fintype.card V) ≤ exponent S W)
    (ht : exponent S W ≤ (Fintype.card V:ℝ)^((1:ℝ)/10000))
    (h : NoSmall S (rad W (Real.log (Fintype.card V)) 100))
    (hr : Ready S (rad W (Real.log (Fintype.card V)) 10) ⌊(1-eta)*exponent S W⌋₊)
    (hc : ¬ Capped S (rad W (Real.log (Fintype.card V)) 32)) :
    let L := Real.log (Fintype.card V)
    exponent S W*(1+1/10^10) ≤ exponent S (rad W L 100) ∨
      Child S (rad W L 40) H (9/10*L) := by
  intro L
  let T := exponent S W
  let D := ⌊(1-eta)*T⌋₊
  have hL' : 100000000 ≤ L := hL
  have hl : 0 < L := by linarith only [hL']
  have hb : 10^30*L ≤ T := (mul_le_mul_of_nonneg_right hH hl.le).trans hT
  obtain ⟨hd,hdn⟩ := target_degree _ _ hL hb ht
  have hd1 : 1 ≤ D := by
    exact_mod_cast (show (1:ℝ) ≤ D from le_trans (by linarith only [hL'] : (1:ℝ) ≤ L) hd)
  obtain ⟨p,hp,_,ha⟩ := hr
  unfold Capped at hc
  push Not at hc
  obtain ⟨g,hg,hne,hf⟩ := hc
  have hrs := rad_mono W hL (by decide : 32 ≤ 100)
  have hmov := h g (ball_mono (hrs.trans (by omega)) hg) hne
  obtain ⟨w,hw,hlo,hup⟩ := lemma_fifteen_of_accurate hs hL p hp
    (rad_mono W hL (by decide : 10 ≤ 32)) hd hdn ha g hg hf hmov
  obtain ⟨hlog,hk,hu,hloss⟩ := reduced_sizes _ T _ hL hb ht hlo
  have hm := many_fixed hs w (ball_mono (rad_product W hL) hw)
    hL hH hT (by linarith only [hL'] : 10 ≤ (9/10:ℝ)*L) hlog hup hk hu hloss (by
      intro x y
      obtain ⟨a,hg',hxy⟩ := reach_accurate hs hd1 hp ha x y
      exact ⟨a,ball_mono (rad_factor W hL (by decide) (by decide)) hg',hxy⟩)
  refine hm.imp_left fun hgain => (le_div_iff₀ hl).mpr ?_
  have hpos : 0 ≤ T := by linarith only [hb,hl]
  refine le_trans ?_ (hgain.trans (log_ball_mono S (rad_factor W hL (by decide) (by decide))))
  change T * _ * L ≤ T*L + _*T*(_*L)
  linarith only [mul_nonneg hpos hl.le]

end Sixteen

end

section

namespace Sixteen
open Real

noncomputable def fuel (L T d : ℝ) : ℝ :=
  10^30 * (Real.log L * Real.log d + L * min (Real.log T) (5*Real.log L) +
    L * Real.log (Real.log T) + Real.log L * Real.log T)

end Sixteen

end

section

namespace Sixteen
open Real

theorem factorial_gain (N B : ℕ) (hn : 9 ≤ N) (hc : N.factorial ≤ 2*B) :
    (N : ℝ)/4 ≤ log B := by
  have hpow : 2^(N-1) ≤ N.factorial := calc
    _ ≤ (N+1-(N-1))^(N-1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ N.descFactorial (N-1) := Nat.pow_sub_le_descFactorial N (N-1)
    _ ≤ _ := by
      rw [Nat.descFactorial_eq_div (Nat.sub_le _ _)]
      exact Nat.div_le_self _ _
  have hb : 0 < B := by
    have hh := (Nat.factorial_pos N).trans_le hc
    omega
  have he : log ((2 : ℝ)^(N-1)) ≤ log (2*(B : ℝ)) :=
    log_le_log (by positivity) (by exact_mod_cast hpow.trans hc)
  rw [log_pow,log_mul (by norm_num) (by positivity),Nat.cast_sub (by omega),Nat.cast_one] at he
  have hn' : (9 : ℝ) ≤ N := by exact_mod_cast hn
  have htwo : 1/2 ≤ log 2 := by
    have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at hl
    linarith only [hl]
  linarith only [hn',he,mul_le_mul_of_nonneg_left htwo (show 0 ≤ (N : ℝ)-2 by linarith)]

theorem exp_room {L : ℝ} (hL : 100000000 ≤ L) :
    4*L ≤ exp (L*(1/10000)) := by
  have hs : 4*(30000 : ℝ)^3 ≤ L^2 :=
    (by norm_num : 4*(30000 : ℝ)^3 ≤ (100000000 : ℝ)^2).trans
      (pow_le_pow_left₀ (by norm_num) hL 2)
  calc
    _ = 4*(30000 : ℝ)^3*L/(30000 : ℝ)^3 := by ring
    _ ≤ L^2*L/(30000 : ℝ)^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by linarith)) (by norm_num)
    _ = (L/30000)^3 := by ring
    _ ≤ exp (L/30000)^3 :=
      pow_le_pow_left₀ (by linarith) (by linarith only [add_one_le_exp (L/30000)]) 3
    _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring

theorem jump (n N B : ℕ) (hL : 100000000 ≤ Real.log n) (hn : 9 ≤ N)
    (hN : 19*Real.log (Real.log n) ≤ Real.log N) (hc : N.factorial ≤ 2*B) :
    let L := Real.log n
    4*(⌈L^4⌉₊ : ℝ) ≤ Real.log B / L ∧
      ((2/10000 : ℝ)*L ≤ Real.log N → (n : ℝ)^((1 : ℝ)/10000) ≤ Real.log B / L) := by
  intro L
  change 100000000 ≤ L at hL
  have hl : 0 < L := by linarith only [hL]
  have hp : 0 < (N : ℝ) := by positivity
  have hg := factorial_gain N B hn hc
  constructor
  · have hpow : L^19 ≤ (N : ℝ) := by
      apply (Real.log_le_log_iff (by positivity) hp).mp
      rw [log_pow,Nat.cast_ofNat]
      exact hN
    have h₄ : 1 ≤ L^4 := one_le_pow₀ (by linarith only [hL])
    have hceil : (⌈L^4⌉₊ : ℝ) ≤ 2*L^4 :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [h₄])
    have h₅ : 32*L^5 ≤ L^6 := by
      rw [pow_succ L 5,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hL]) (by positivity)
    have h₆ : L^6 ≤ L^19 := pow_le_pow_right₀ (by linarith only [hL]) (by decide)
    apply (le_div_iff₀ hl).mpr
    linarith only [mul_le_mul_of_nonneg_right hceil hl.le,h₅,h₆,hpow,hg]
  · intro hlarge
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro hz; unfold L at hL; norm_num [hz] at hL)
    have hsq : exp (L*(1/10000)) * exp (L*(1/10000)) ≤ N := by
      rw [← exp_add,show L*(1/10000) + L*(1/10000) = (2/10000)*L by ring]
      exact (le_log_iff_exp_le hp).mp hlarge
    rw [rpow_def_of_pos (by positivity),le_div_iff₀ hl]
    change exp (L*(1/10000)) * L ≤ log B
    linarith only [hsq,hg,mul_le_mul_of_nonneg_left (exp_room hL) (exp_pos (L*(1/10000))).le]

end Sixteen

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Sixteen
open Real

noncomputable def bonus (n : ℕ) (A T : ℝ) : ℝ :=
  let L := Real.log n
  (if T < 4*(⌈L^4⌉₊:ℝ) then 0 else
    if T < (n:ℝ)^((1:ℝ)/10000) then 25/100000 else 9996/10000) * A * L * Real.log L

end Sixteen

end

section

namespace Sixteen

noncomputable def allowance (n : ℕ) (A C T d : ℝ) : ℝ :=
  let L := Real.log n
  C*L*Real.log L + fuel L T d + bonus n A T

end Sixteen

end

section

namespace Sixteen
open WordBall Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def Target (S : Finset (Equiv.Perm V)) (R : ℕ) (A : ℝ) : Prop :=
  ∃ X : ℕ, 1 ≤ X ∧
    Real.log X ≤ Real.log R + A * Real.log (Fintype.card V) * Real.log (Real.log (Fintype.card V)) ∧
    ∀ g ∈ alternatingGroup V, g ∈ ball S X

end Sixteen

end

section

namespace Sixteen
open WordBall Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def Start (S : Finset (Equiv.Perm V)) (R : ℕ) (C : ℝ) : Prop :=
  let L := Real.log (Fintype.card V)
  ∃ W D : ℕ, R ≤ W ∧ Real.log W ≤ Real.log R + C*L*Real.log L ∧
    1 ≤ D ∧ (100/alpha)*L ≤ D ∧ D ≤ Fintype.card V ∧ Ready S W D

def Admissible (S : Finset (Equiv.Perm V)) (R : ℕ) (A C : ℝ) (W : ℕ) : Prop :=
  let n := Fintype.card V
  R ≤ W ∧ ∃ D : ℕ, 1 ≤ D ∧ (100/alpha)*Real.log n ≤ D ∧ D ≤ n ∧ Ready S W D ∧
    Real.log W ≤ Real.log R + allowance n A C (exponent S W) D

variable {S : Finset (Equiv.Perm V)} {R : ℕ} {A C H : ℝ}

end
end Sixteen

end

section

namespace Sixteen
open Finset WordBall
universe u

def Entry {V : Type u} [Fintype V] [DecidableEq V] (S : Finset (Equiv.Perm V))
    (R : ℕ) (C : ℝ) : Prop :=
  Start S R C ∨ ∃ W : ℕ, 1 ≤ W ∧
    Real.log W ≤ Real.log R + C*Real.log (Fintype.card V)*Real.log (Real.log (Fintype.card V)) ∧
    ¬ NoSmall S W

end Sixteen

end

section

namespace Sixteen
open WordBall Real

theorem start_degree (n : ℕ) (hL : 100000000 ≤ Real.log n)
    (hll : 100000 ≤ Real.log (Real.log n)) :
    let L := Real.log n
    let D := ⌈(100/alpha)*L⌉₊
    6 ≤ D ∧ D ≤ n ∧ (D:ℝ) ≤ L^3 ∧ (D:ℝ) ≤ 10^21*L := by
  intro L D
  change 100000000 ≤ L at hL
  change 100000 ≤ log L at hll
  have hn : 0 < (n:ℝ) := by
    have hl : 0 < log n := by change 0 < L; linarith only [hL]
    by_contra! hh
    exact hl.not_ge (log_nonpos (Nat.cast_nonneg n) (hh.trans zero_le_one))
  have hL0 : 0 < L := by linarith only [hL]
  have hbig : (10:ℝ)^21 ≤ L := calc
    _ ≤ (1000:ℝ)^10 := by norm_num
    _ ≤ exp 10000 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 10000)) _
    _ = exp 100000 := by rw [← exp_nat_mul]; norm_num
    _ ≤ L := (le_log_iff_exp_le hL0).mp hll
  have ha : (100/alpha:ℝ) = 10^19 := by norm_num [alpha,eta]
  have hl : (100/alpha)*L ≤ (D:ℝ) := Nat.le_ceil _
  have hu : (D:ℝ) < (100/alpha)*L+1 := Nat.ceil_lt_add_one (by rw [ha]; positivity)
  rw [ha] at hl hu
  have hD : (D:ℝ) ≤ 10^21*L := by linarith only [hu,hL]
  have hD3 : (D:ℝ) ≤ L^3 := calc
    _ ≤ 10^21*L := hD
    _ ≤ L*L := mul_le_mul_of_nonneg_right hbig hL0.le
    _ = L^2 := (sq _).symm
    _ ≤ L^3 := pow_le_pow_right₀ (by linarith only [hL]) (by decide)
  refine ⟨?_,?_,hD3,hD⟩
  · exact_mod_cast (show (6:ℝ) ≤ D by linarith only [hl,hL])
  · have hlog := log_le_sub_one_of_pos (show 0 < L/4 by positivity)
    rw [log_div hL0.ne' (by norm_num)] at hlog
    apply (Nat.cast_le (α := ℝ)).mp
    refine hD3.trans ((log_le_log_iff (by positivity) hn).mp ?_)
    rw [log_pow,Nat.cast_ofNat]
    change 3*log L ≤ L
    linarith only [hlog,hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

end Sixteen

end

end BabaiDiameter
