import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.BoundedDifferences

/-!
Two different bounds for the number of candidates rejected by a single
residue in the early stage. The candidates are tested simultaneously
on both portions of this stage. The late conditional stage is unchanged.
-/

namespace GN06.Translate.Bounded
open Finset GN06.Segments GN06.Translate.Bounds GN06.Translate.Supply
open scoped Classical
noncomputable section

variable {P : Finset ℕ} {F : ℕ → Finset ℕ} {c : ℕ → ℝ}
  {d t : ℝ} {r k j b g M : ℕ} {α ι : Type*}

section
variable {G : Finset ℕ} {a n : ℕ} {A : Pool α} {L : ℝ} {w : ℕ → ℝ}

def weighted (G : Finset ℕ) (d : ℝ) (w : ℕ → ℝ) (p : ℕ) :=
  if p ∈ G then d*w p*(p:ℝ)⁻¹ else 0

theorem Pool.weighted_impact (A : Pool α)
    (h : ∀ p ∈ G, ∀ y ∈ F p, ((A.reject p y).card:ℝ) ≤ d*w p*(p:ℝ)⁻¹)
    (p : ℕ) (y : ℕ) (hy : y ∈ F p) :
    (((A.sheet G).bad p y).card:ℝ) ≤ weighted G d w p := by
  by_cases hg : p ∈ G
  · have he : (A.sheet G).bad p y = A.reject p y := by
      ext x
      simp [Sheet.bad,sheet,reject,hg]
    rw [he,weighted,ite_eq_left hg]
    exact h p hg y hy
  · simp [Sheet.bad,sheet,hg,weighted]

theorem Band.weighted_budget (h : Band P G F a n) (hd : 0 < d)
    (hm : 2*d*2^(48*n) ≤ (A.items.card:ℝ))
    (hi : ∀ p ∈ G, ∀ y ∈ F p, ((A.reject p y).card:ℝ) ≤ d*w p*(p:ℝ)⁻¹)
    (hr : 2*(r:ℝ)*(∑ p ∈ P, weighted G d w p ^ 2) ≤ d^2) :
    (A.sheet G).Budget P F d r := by
  have ha := h.large
  refine Sheet.Budget.of_factors hd (fun p _ => (inv_pos.mpr (price_pos G p)).le)
    ?_ (h.mass hd hm) (fun p _ y hy => A.weighted_impact hi p y hy) hr
  intro x hx p _
  apply A.factor hx p _ (h.left p)
  intro hp
  exact (by decide : 24 ≤ 2^5).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans (h.primes p hp).2.1)

def splitWeight (j : ℕ) (L : ℝ) (p : ℕ) :=
  if p ≤ 2^(20*j) then L else 2^(6*j)

def firstPart (G : Finset ℕ) (j : ℕ) :=
  G.filter (fun p => p ≤ 2^(20*j))

def secondPart (G : Finset ℕ) (j : ℕ) :=
  G.filter (fun p => ¬ p ≤ 2^(20*j))

theorem split_square (G P : Finset ℕ) (d L : ℝ) (j : ℕ) :
    (∑ p ∈ P, weighted G d (splitWeight j L) p ^ 2) =
      (∑ p ∈ P, exposure (firstPart G j) d L p ^ 2) +
      (∑ p ∈ P, exposure (secondPart G j) d (2^(6*j)) p ^ 2) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hg : p ∈ G <;> by_cases hp : p ≤ 2^(20*j) <;>
    simp [weighted,exposure,firstPart,secondPart,splitWeight,hp,hg]

theorem split_cost (ha : 0 < a) (hj : 0 < j) (hG : G ⊆ P)
    (hp : ∀ p ∈ G, p.Prime ∧ 2^a ≤ p)
    (hl : 16*(↑(2*r):ℝ)*L^2 ≤ a*2^a)
    (hh : 16*(↑(2*r):ℝ)*((2:ℝ)^(6*j))^2 ≤ (↑(20*j):ℝ)*2^(20*j)) :
    2*(r:ℝ)*(∑ p ∈ P, weighted G d (splitWeight j L) p ^ 2) ≤ d^2 := by
  have h1 : firstPart G j ⊆ P := (filter_subset ..).trans hG
  have h2 : secondPart G j ⊆ P := (filter_subset ..).trans hG
  have left := exposure_cost (d := d) ha h1 (fun p h => hp p (mem_filter.mp h).1) hl
  have right := exposure_cost (d := d) (by omega : 0 < 20*j) h2 (fun p h =>
    ⟨(hp p (mem_filter.mp h).1).1, Nat.le_of_not_ge (mem_filter.mp h).2⟩) hh
  rw [split_square]
  push_cast at left right
  linarith
end

section
variable {u C : ℕ} {L : ℝ}

theorem first_exponent (hl : 16*(C:ℝ)*(2*L)^2 ≤ 2^u)
    (hr : r ≤ C*cost j) :
    16*(↑(2*r):ℝ)*L^2 ≤ (↑(j+u):ℝ)*2^(j+u) := by
  have hh : 16*(↑(2*C):ℝ)*L^2 ≤ 2^u := by
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg C : (0:ℝ) ≤ C) (sq_nonneg L)]
  exact low_exponent hh (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hr)

theorem middle_exponent (hj : 1 ≤ j) (hC : C ≤ copies j) (hr : r ≤ C*cost j) :
    16*(↑(2*r):ℝ)*((2:ℝ)^(6*j))^2 ≤ (↑(20*j):ℝ)*2^(20*j) := by
  have hj' : j ≤ copies j := Nat.lt_two_pow_self.le
  have hr' : r ≤ 2^(3*j) := by
    apply hr.trans
    apply (Nat.mul_le_mul hC (Nat.mul_le_mul_right (copies j) hj')).trans
    unfold copies
    rw [←pow_add,←pow_add,show j+(j+j)=3*j by omega]
  have hh : (r:ℝ) ≤ 2^(3*j) := by exact_mod_cast hr'
  calc
    _ = (2:ℝ)^5 * (r:ℝ) * (2^(6*j))^2 := by push_cast; ring
    _ ≤ (2:ℝ)^5 * 2^(3*j) * (2^(6*j))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
    _ = (2:ℝ)^(5+3*j+6*j*2) := by rw [←pow_mul,←pow_add,←pow_add]
    _ ≤ (2:ℝ)^(20*j) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show 1 ≤ 20*j by omega))
end

section
variable {G : Finset ℕ} {L : ℝ} {A : Pool α} {S : Sheets} {u e C : ℕ}

/-- In the upper portion of the early band a much larger relative
change per residue is affordable. The two portions are screened together. -/
structure Pool.SplitSize (A : Pool α) (G : Finset ℕ) (F : ℕ → Finset ℕ)
    (j : ℕ) (L d : ℝ) : Prop where
  pos : 0 < d
  mass : 2*d*2^(48*9) ≤ (A.items.card:ℝ)
  first : ∀ p ∈ G, p ≤ 2^(20*j) → ∀ y ∈ F p,
    ((A.reject p y).card:ℝ) ≤ d*L*(p:ℝ)⁻¹
  second : ∀ p ∈ G, 2^(20*j) < p → ∀ y ∈ F p,
    ((A.reject p y).card:ℝ) ≤ d*2^(6*j)*(p:ℝ)⁻¹

theorem Pool.SplitSize.impact (h : A.SplitSize G F j L d) :
    ∀ p ∈ G, ∀ y ∈ F p, ((A.reject p y).card:ℝ) ≤ d*splitWeight j L p*(p:ℝ)⁻¹ := by
  intro p hp
  unfold splitWeight
  split
  · rename_i hl
    exact h.first p hp hl
  · rename_i hh
    exact h.second p hp (Nat.lt_of_not_ge hh)

structure Sheets.SplitSize (S : Sheets) (G : Finset ℕ) (F : ℕ → Finset ℕ)
    (j e : ℕ) (L : ℝ) : Prop where
  count : S.ids.card ≤ 2^e
  bounds : ∀ i ∈ S.ids, (S.pool i).SplitSize G F j L (S.aim i)

theorem Sheets.SplitSize.likely (h : S.SplitSize G F j e L)
    (hb : Band P G F (j+u) 9) (hj : 1 ≤ j)
    (hC : C ≤ copies j) (he : r+e ≤ C*cost j)
    (hl : 16*(C:ℝ)*(2*L)^2 ≤ 2^u) (prior : ℕ → ℕ) :
    Likely P F prior (S.Good G) r := by
  unfold Good
  apply Likely.all h.count
  intro i hi
  have hq := h.bounds i hi
  have hc := split_cost (d := S.aim i) (by omega : 0 < j+u) hj hb.subset
    (fun p hp => ⟨(hb.primes p hp).1,(hb.primes p hp).2.1⟩)
    (first_exponent hl he) (middle_exponent hj hC he)
  apply ((hb.weighted_budget hq.pos hq.mass hq.impact hc).likely prior).weaken
  intro θ _ hθ
  rwa [Pool.pass _ hb.subset] at hθ

variable {R : Finset ℤ} {prior : ℕ → ℕ} {event : (ℕ → ℕ) → Prop}

theorem split_stages (hb : 0 < b) (h : Tuning b j e (2*L))
    (hm : ∀ p ≤ cut b j, p.Prime → p ∣ M) (hr : R.card ≤ 4)
    (hl : S.SplitSize (early (tested b j M) j) (permits R) j e L)
    (hh : Continuation S (tested b j M) j e R prior event) :
    Likely (tested b j M) (permits R) prior event 1 := by
  obtain ⟨C,u,hC,he,hL,hu⟩ := h.parameters
  have h1 := hl.likely (early_band hb h.large hu hm hr)
    (by have := h.large; omega) hC he hL prior
  have h2 : ∀ θ ∈ cube (tested b j M) (permits R),
      S.Good (early (tested b j M) j) (extend θ prior) →
      Likely (tested b j M)
        (freeze (early (tested b j M) j) (permits R) (extend θ prior)) prior event 2 := by
    intro θ hθ hθ'
    obtain ⟨T,hT,hgoal⟩ := hh θ hθ hθ'
    have ht := hT.freeze_on (W := early (tested b j M) j)
      (fun _ hp => (mem_sdiff.mp hp).2) (extend θ prior)
    exact (ht.likely (late_band b M h.large hr (extend θ prior))
      (late_exponent h.large hC he (by positivity) le_rfl) prior).weaken hgoal
  exact (h1.staged (S.depends _) h2).weaken (fun _ _ he' => he'.2)

theorem split_required (hb : 0 < b) (hg : 2 ≤ g) (hj : beginAt b g ≤ j)
    (h : Tuning b j e (2*L)) (hm : ∀ p ≤ cut b j, p.Prime → p ∣ M) (hr : R.card ≤ 4)
    (hl : S.SplitSize (early (tested b j M) j) (permits R) j e L)
    (hh : Continuation S (tested b j M) j e R prior event) :
    Required b j M g prior R event :=
  Likely.required hb hg hj hm hr (split_stages hb h hm hr hl hh)
end

section
variable {G : Finset ℕ} {L D : ℝ} {A : Pool α}

theorem Pool.SplitSize.of_counts (hp : ∀ p ∈ G, 0 < p)
    (hd : 0 < d) (hm : 2*d*2^(48*9) ≤ (A.items.card:ℝ))
    (h1 : ∀ p ∈ G, p ≤ 2^(20*j) → ∀ y ∈ F p,
      ((A.reject p y).card:ℝ)*p ≤ d*L)
    (h2 : ∀ p ∈ G, 2^(20*j) < p → ∀ y ∈ F p,
      ((A.reject p y).card:ℝ)*p ≤ d*2^(6*j)) :
    A.SplitSize G F j L d := by
  refine ⟨hd,hm,?_,?_⟩
  · intro p h hl y hy
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (Nat.cast_pos.mpr (hp p h))).mpr (h1 p h hl y hy)
  · intro p h hl y hy
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (Nat.cast_pos.mpr (hp p h))).mpr (h2 p h hl y hy)

theorem Pool.SplitSize.by_density (hp : ∀ p ∈ G, 0 < p)
    (ht : 0 < d) (he : d*(2*2^(48*9)) = A.items.card) (hj : 433 ≤ j)
    (hL : D*(2*2^(48*9)) ≤ L)
    (h1 : ∀ p ∈ G, p ≤ 2^(20*j) → ∀ y ∈ F p,
      ((A.reject p y).card:ℝ)*p ≤ D*A.items.card)
    (h2 : ∀ p ∈ G, 2^(20*j) < p → ∀ y ∈ F p,
      ((A.reject p y).card:ℝ)*p ≤ 2^(5*j)*A.items.card) :
    A.SplitSize G F j L d := by
  have hD : (2:ℝ)^(5*j)*(2*2^(48*9)) ≤ 2^(6*j) := by
    rw [← pow_succ',← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine Pool.SplitSize.of_counts (A := A) (j := j) (L := L) (F := F) (d := d) hp ht ?_ ?_ ?_
  · rw [mul_comm (2:ℝ) d,mul_assoc,he]
  · intro p h hl y hy
    apply (h1 p h hl y hy).trans
    rw [← he,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hL ht.le
  · intro p h hl y hy
    apply (h2 p h hl y hy).trans
    rw [← he,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hD ht.le

theorem Pool.target_info (ha : A.items.Nonempty) (n : ℕ) :
    0 < A.target n ∧ A.target n * (2*2^(48*n)) = A.items.card := by
  have hc : (0:ℝ) < A.items.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hden : (0:ℝ) < 2 * 2^(48*n) := by positivity
  exact ⟨div_pos hc hden,div_mul_cancel₀ _ hden.ne'⟩
end

end
end GN06.Translate.Bounded
