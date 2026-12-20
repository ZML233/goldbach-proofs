import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Correction

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

def low : ℕ := N*N/8 - N*N/100000000
def high : ℕ := 13*N*N/100
def floorDeg : ℕ := 35*N*N/100
def price : ℕ := 2*N
def capacity : ℕ := N*N/1000000

theorem link_range (s : Bool) (a : Pt) :
    low ≤ (link (side s) a).card ∧ (link (side s) a).card ≤ high := by
  obtain ⟨h1,h2⟩ := mass_range s a
  obtain ⟨h3,h4⟩ := link_mass s a
  have h5 := correction_range s a
  unfold low high
  unfold W at h5
  unfold K at *
  simp only [N_eq] at *
  omega

theorem mass_side (s t : Bool) (a : Pt) : mass s a = mass t a := by
  let f := fun v w : Tv =>
    if red (label a) v = red (label a) w ∧ red (label a) w = red v w then 1 else (0 : ℕ)
  calc
    _ = ∑ b ∈ side s, ∑ c ∈ side t, f (label b) (label c) := by
      apply sum_congr rfl
      intro b _
      exact coord_sum s t (f (label b))
    _ = _ := coord_sum s t (fun v => ∑ c ∈ side t, f v (label c))

theorem rate_le (s : Bool) (a : Pt) :
    rate s a ≤ (link (side s) a).card + price := by
  have lo := (link_mass (!s) a).1
  have hi := (link_mass s a).2
  rw [mass_side (!s) s,correction_eq] at lo
  rw [correction_eq] at hi
  unfold rate price
  omega

theorem total_le (s : Bool) : total s ≤ 3*(faces s).card + N*price := by
  have h := sum_le_sum (s := side s) (fun a _ => rate_le s a)
  have t : (∑ a ∈ side s, (link (side s) a).card) = 3*(faces s).card := by
    rw [← deg_sum (show faces s ⊆ (side s).powersetCard 3 from inter_subset_left)]
    exact sum_congr rfl (fun _ ha => (deg_faces s ha).symm)
  rw [sum_add_distrib, sum_const, smul_eq_mul, side_card, t] at h
  exact h

theorem face_sum (s : Bool) :
    (∑ a ∈ side s, (link (side s) a).card) = 3*(faces s).card := by
  rw [← deg_sum (show faces s ⊆ (side s).powersetCard 3 from inter_subset_left)]
  exact sum_congr rfl (fun _ ha => (deg_faces s ha).symm)

theorem sum_low (s t : Bool) :
    N * low ≤ ∑ a ∈ side s, (link (side t) a).card := by
  have h := sum_le_sum (s := side s) fun a _ => (link_range t a).1
  rw [sum_const, smul_eq_mul, side_card] at h
  exact h

theorem arithmetic_lo (f z t w u D A M P Z : ℕ)
    (h : 2*(3*f) + D ≤ z) (m : 2*z + A = M)
    (ht : t ≤ 3*f + P) (hc : 6*(w+f) = Z) (hu : u ≤ 1)
    (ok : 2*M + 12*P + 6 ≤ Z + 4*D + 2*A) :
    t + u + P ≤ w := by omega

theorem arithmetic_hi (f t w u L Q Z : ℕ)
    (h : L ≤ 3*f) (ht : L ≤ t) (hc : 6*(w+f) = Z)
    (ok : Z ≤ 8*L + 6*Q) : w ≤ t+u+Q := by omega

theorem num_lo (n p : ℕ) (hp : p = 2*n) (hn : n = 364798189600000000000000000000000000) :
    2 * (3 * (n * (n * n / 2) + shortfall * K * (2 * K * K))) + 12 * (n * p) + 6 ≤
      n * (n - 1) * (n - 2) + 4 * ((W + W + W) * (2 * W * W)) + 2 * (n * (n * n)) := by
  subst p
  subst n
  decide

theorem num_hi (n : ℕ) (hn : n = 364798189600000000000000000000000000) :
    n*(n-1)*(n-2) ≤ 8*(n*(n*n/8 - n*n/100000000)) + 6*(n*(n*n/1000000)/3) := by
  subst n
  decide

theorem spare_lo (s : Bool) :
    total s + unit s + N*price ≤ (raw s).card := by
  have h := sum_le_sum (s := side s) fun a _ => (link_mass s a).1
  rw [sum_add_distrib, ← mul_sum, face_sum, correction_total] at h
  have m := mass_total s
  have t := total_le s
  have cr : 6*((raw s).card + (faces s).card) = N*(N-1)*(N-2) :=
    (congrArg (fun n => 6*n) (raw_card_add s)).trans (choose3 N)
  have u : unit s ≤ 1 := by cases s <;> decide
  refine arithmetic_lo _ _ _ _ _ _ _ _ _ _ h m t cr u ?_
  exact num_lo N price rfl N_eq

theorem spare_hi (s : Bool) : (raw s).card ≤ total s + unit s + N*capacity/3 := by
  have h := sum_low s s
  rw [face_sum] at h
  have t : N * low ≤ total s := sum_low s (!s)
  have cr : 6*((raw s).card + (faces s).card) = N*(N-1)*(N-2) :=
    (congrArg (fun n => 6*n) (raw_card_add s)).trans (choose3 N)
  refine arithmetic_hi _ _ _ _ _ _ _ h t cr ?_
  exact num_hi N N_eq

end
end ScarLift
