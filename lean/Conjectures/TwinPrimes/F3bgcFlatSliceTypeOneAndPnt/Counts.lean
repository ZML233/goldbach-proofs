import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.Lattice

/-
SPDX-License-Identifier: Apache-2.0
Counting short directions with multiplicity, and the unsigned estimate.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace FlatThree
open FlatThree.Frame
open Conjectures.TwinPrimes.F31p1BagshawAux (monicDivs mem_monicDivs divisor_bound)

abbrev divs (p : R) := monicDivs p
theorem div_mem {p d : R} (hp : p ≠ 0) : d ∈ divs p ↔ d.Monic ∧ d ∣ p :=
  mem_monicDivs hp

/-- Keep polynomial losses and the divisor estimate explicit in integer units. -/
structure Small (n k : ℕ) : Prop where
  big : 10 ≤ k
  pos : 0 < n
  poly : n+1 ≤ 3^k
  div : ∀ p : R, p ≠ 0 → p.natDegree ≤ 20*n → (divs p).card ≤ 3^k

def Regular (D k : ℕ) (d : R) : Prop :=
  (pick d).γ ≤ 16*k ∧ D ≤ 2*(pick d).α + 100*k

def allowance (n D a g : ℕ) :=
  min (2*(n/3+1-a)) (max (n/3+1-a) (2*(n/3+1) + 3*g - D))

def index (d : R) := ((pick d).α,(pick d).γ)
def load (n D : ℕ) (d : R) : ℕ := 3^(allowance n D (pick d).α (pick d).γ)

variable {n k D a g : ℕ} {d : R}

theorem short_of_mem (h : d ∈ M D) : (pick d).Short d := pick_short (mMem.mp h).1
theorem ht_short (h : d ∈ M D) : 2*(pick d).α ≤ D := (short_of_mem h).small h

theorem sol_load (h : d ∈ M D) (hd : D ≤ 2*(n/3)) (b : R) :
    (sol n d b).card ≤ load n D d := by
  have hs := short_of_mem h
  have ha : (pick d).α ≤ n/3+1 := by have := ht_short h; omega
  have he : sol n d b ⊆ sq (n/3+1) := fun _ hp => box_sq (sol_mem.mp hp).1
  unfold load allowance
  rw [show ∀ i j : ℕ, (3:ℕ)^min i j = min (3^i) (3^j) from by
    intro i j
    rcases le_total i j with hij|hij
    · rw [min_eq_left hij,min_eq_left (nPow hij)]
    · rw [min_eq_right hij,min_eq_right (nPow hij)]]
  exact le_min (hs.packing (sol_clump n d b) he ha) (hs.upper h (sol_clump n d b) he ha)

theorem expected_load (h : d ∈ M D) (n : ℕ) : 3^(size n - D) ≤ load n D d := by
  have := ht_short h
  have := size_high n
  unfold load allowance
  apply nPow
  omega

theorem count_moduli (hs : Small n k) (hd : D ≤ 2*(n/3))
    (s : Finset R) (hm : ∀ d ∈ s, d ∈ M D ∧ index d = (a,g)) :
    s.card ≤ 3^(2*a-g+2+k) := by
  rcases s.eq_empty_or_nonempty with he|⟨d,hd'⟩
  · simp [he]
  have hi (d : R) (h : d ∈ s) : (pick d).α = a ∧ (pick d).γ = g :=
    Prod.mk.inj (hm d h).2
  have ha : 2*a ≤ D := (hi _ hd').1 ▸ ht_short (hm _ hd').1
  have hg : g ≤ a := by have := (pick d).ag; obtain ⟨_,_⟩ := hi _ hd'; omega
  let code := fun d => ((pick d).g,(pick d).u)
  have hc (d : R) (h : d ∈ s) : code d ∈ M g ×ˢ sq (a-g+1) := by
    obtain ⟨h₁,h₂⟩ := hi _ h
    have := (pick d).ag
    exact mem_product.mpr ⟨mMem.mpr ⟨(pick d).mon,h₂⟩,sq_iff.mpr (.inr (by dsimp [code]; omega))⟩
  have ht : (M g ×ˢ sq (a-g+1)).card ≤ 3^(2*a-g+2) := by
    rw [card_product,mCard,sq_card,← pow_add]
    exact nPow (by omega)
  refine pack code hc ht ?_ le_rfl
  intro b _
  let u := scale b.1 b.2
  let T := s.filter fun d => code d = b
  rcases T.eq_empty_or_nonempty with he|⟨d,hd'⟩
  · rw [show (s.filter fun d => code d = b) = ∅ from he]; simp
  have hu (e : R) (he : e ∈ T) : (pick e).w = u := by
    have hc := (mem_filter.mp he).2
    unfold u
    rw [← hc]
    rfl
  have hn := G_ne (pick d).wn
  have hl := G_degree (pick d).w
  have ha' : height (pick d).w = a := (hi d (mem_filter.mp hd').1).1
  rw [hu d hd'] at hn hl ha'
  have hn' := hs.pos
  refine (card_le_card ?_).trans (hs.div (G u) hn (by omega))
  intro e he
  have hv := (hm e (mem_filter.mp he).1).1
  rw [div_mem hn, ← hu e he]
  exact ⟨(mMem.mp hv).1,(short_of_mem hv).1⟩

theorem sum_load (hs : Small n k) (hd : D ≤ 2*(n/3)) {s : Finset R} (hm : s ⊆ M D)
    {b : ℕ} (hb : ∀ d ∈ s, 2*(pick d).α - (pick d).γ + 2 + k +
      allowance n D (pick d).α (pick d).γ ≤ b) :
    ∑ d ∈ s, load n D d ≤ 3^(2*k+b) := by
  let I := range (n+1) ×ˢ range (n+1)
  have hi (d : R) (h : d ∈ s) : index d ∈ I := by
    have := ht_short (hm h)
    have := (pick d).ag
    unfold I index
    rw [mem_product,mem_range,mem_range]
    dsimp
    omega
  rw [← sum_fiberwise_of_maps_to hi]
  refine (sum_le_card_nsmul _ _ (3^b) ?_).trans ?_
  · rintro ⟨a,g⟩ _
    let S := s.filter fun d => index d = (a,g)
    have he (d : R) (h : d ∈ S) : d ∈ M D ∧ index d = (a,g) :=
      ⟨hm (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have hc := count_moduli hs hd S he
    have hw (d : R) (h : d ∈ S) : load n D d = 3^(allowance n D a g) := by
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he d h).2
      unfold load
      rw [h₁,h₂]
    change (∑ d ∈ S, load n D d) ≤ _
    rcases S.eq_empty_or_nonempty with hz|⟨d,h⟩
    · simp [hz]
    rw [sum_const_nat hw]
    apply (Nat.mul_le_mul_right _ hc).trans
    rw [← pow_add]
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he d h).2
    exact nPow (by rw [← h₁,← h₂]; exact hb _ (mem_filter.mp h).1)
  · rw [smul_eq_mul, pow_add, two_mul, pow_add]
    unfold I
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hs.poly hs.poly)

theorem load_all (hs : Small n k) (hd : D ≤ 2*(n/3)) :
    ∑ d ∈ M D, load n D d ≤ 3^(size n + 4*k) := by
  refine (sum_load hs hd (Subset.refl _) (b := size n + 2*k) ?_).trans (nPow (by omega))
  intro d h
  have := ht_short h
  have := (pick d).ag
  have := size_low n
  have := hs.big
  unfold allowance
  omega

theorem load_bad (hs : Small n k) (hd : D + 300*k ≤ 2*(n/3)) :
    ∑ d ∈ (M D).filter (fun d => ¬Regular D k d), load n D d ≤ 3^(size n - 10*k) := by
  refine (sum_load hs (by omega : D ≤ 2*(n/3)) (filter_subset _ _)
    (b := size n - 12*k) ?_).trans (nPow (by have := size_low n; omega))
  intro d h
  obtain ⟨h,hh⟩ := mem_filter.mp h
  have := ht_short h
  have := (pick d).ag
  have := size_low n
  have := hs.big
  unfold Regular at hh
  unfold allowance
  omega

theorem points_all (hs : Small n k) (hd : D ≤ 2*(n/3)) (b : R → R) :
    ∑ d ∈ M D, (sol n d (b d)).card ≤ 3^(size n + 4*k) :=
  (sum_le_sum fun _ h => sol_load h hd _).trans (load_all hs hd)

theorem points_bad (hs : Small n k) (hd : D + 300*k ≤ 2*(n/3)) (b : R → R) :
    ∑ d ∈ (M D).filter (fun d => ¬Regular D k d), (sol n d (b d)).card ≤ 3^(size n - 10*k) :=
  (sum_le_sum fun _ h => sol_load (mem_filter.mp h).1 (by omega) _).trans (load_bad hs hd)


def residue (s : Finset R) (d b : R) : Finset R :=
  @Finset.filter R (fun p => d ∣ p - b) (Classical.decPred _) s

def sfM (n : ℕ) : Finset R := @Finset.filter R (fun d => Squarefree d) (Classical.decPred _) (M n)

theorem sfMem : d ∈ sfM D ↔ d ∈ M D ∧ Squarefree d := mem_filter

theorem fMem : d ∈ flat n ↔ d ∈ M n ∧ ∀ i : ℕ, i % 3 = 2 → d.coeff i = 0 :=
  mem_filter

theorem residue_card (ho : ok n) (d b : R) : (residue (flat n) d b).card = (sol n d b).card := by
  rw [residue, sol_image ho, card_image_of_injective _ G_inj]

theorem unsigned (ho : ok n) (hs : Small n k) (hd : D + 300*k ≤ 2*(n/3)) (b : R → R) :
    ∑ d ∈ sfM D, |((residue (flat n) d (b d)).card : ℝ) - (3:ℝ)^(size n - D)| ≤
      (3:ℝ)^(size n - 10*k) := by
  let F (d : R) := if ¬Regular D k d then (load n D d : ℝ) else 0
  have hF (d : R) : 0 ≤ F d := by unfold F; split <;> positivity
  calc
    _ ≤ ∑ d ∈ sfM D, F d := by
      refine sum_le_sum fun d h => ?_
      obtain ⟨hm,hsq⟩ := sfMem.mp h
      rw [residue_card ho]
      by_cases hr : Regular D k d
      · obtain ⟨_,hreg⟩ := (show Regular D k d from hr)
        have ha := ht_short hm
        have hp := (short_of_mem hm).sol_exact hm (n := n) (by omega) (by omega) hsq (b d)
        rw [hp, Nat.cast_pow, Nat.cast_ofNat, sub_self, abs_zero]
        exact hF d
      unfold F
      rw [ite_eq_left hr, abs_le]
      have h₁ : (3:ℝ)^(size n-D) ≤ (load n D d : ℝ) := by exact_mod_cast expected_load hm n
      have h₂ : ((sol n d (b d)).card : ℝ) ≤ (load n D d : ℝ) := by
        exact_mod_cast sol_load hm (by omega : D ≤ 2*(n/3)) (b d)
      constructor
      · linarith [Nat.cast_nonneg (α := ℝ) (sol n d (b d)).card]
      · exact (sub_le_self _ (by positivity)).trans h₂
    _ ≤ ∑ d ∈ M D, F d := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => hF d)
    _ ≤ _ := by
      unfold F
      rw [← sum_filter]
      exact_mod_cast load_bad hs hd

end FlatThree
