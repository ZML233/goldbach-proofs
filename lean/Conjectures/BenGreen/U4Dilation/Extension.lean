import Conjectures.BenGreen.U4Five

/-
SPDX-License-Identifier: Apache-2.0
The vertical-count argument extends the one by @oscar123technion in
Conjectures.BenGreen.U4Transfer.TripleExact (verticalSize),
commit d79c3e29ccfdbf51c9d6fa1b9f104927baeed0eb.
Here we include translates from a covering of the domain in order to
control the defects of a total extension.
-/

namespace GreenDilation
noncomputable section
open Finset
open scoped Pointwise

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def pairs (S : Finset X) (f : X → Y) := S.image fun x => (x, f x)

@[simp] lemma card_pairs (S : Finset X) (f : X → Y) : (pairs S f).card = S.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

lemma mem_pairs {S : Finset X} {f : X → Y} {x : X} (h : x ∈ S) : (x, f x) ∈ pairs S f :=
  mem_image_of_mem _ h

variable [AddCommGroup X] [AddCommGroup Y]

lemma small_sum {A : Finset X} (ha : A.Nonempty) {K : ℝ}
    (hd : ((A-A).card : ℝ) ≤ K * A.card) :
    ((A+A).card : ℝ) ≤ K ^ 2 * A.card := by
  have h : (0 : ℝ) < A.card := Nat.cast_pos.mpr ha.card_pos
  have hl := (NNRat.cast_le (K := ℝ)).mpr (pluennecke_ruzsa_inequality_nsmul_sub ha A 2)
  rw [two_nsmul] at hl
  push_cast at hl
  exact hl.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ h).mpr hd) 2) h.le)

private lemma seven {A : Finset X} (ha : A.Nonempty) {K : ℝ}
    (hd : ((A-A).card : ℝ) ≤ K * A.card) :
    (((4:ℕ) • A - (3:ℕ) • A).card : ℝ) ≤ K ^ 7 * A.card := by
  have h : (0 : ℝ) < A.card := Nat.cast_pos.mpr ha.card_pos
  have hl := (NNRat.cast_le (K := ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ha A 4 3)
  push_cast at hl
  exact hl.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ h).mpr hd) 7) h.le)

private lemma seven_mem {A Z : Finset X} {a b c : X}
    (ha : a ∈ Z + (A-A)) (hb : b ∈ Z + (A-A)) (hc : c ∈ Z + (A-A)) {d : X} (hd : d ∈ A) :
    a+b-c+d ∈ Z+Z-Z + ((4:ℕ) • A - (3:ℕ) • A) := by
  obtain ⟨z, hz, t, ht, rfl⟩ := mem_add.mp ha
  obtain ⟨x, hx, x', hx', rfl⟩ := mem_sub.mp ht
  obtain ⟨w, hw, t, ht, rfl⟩ := mem_add.mp hb
  obtain ⟨y, hy, y', hy', rfl⟩ := mem_sub.mp ht
  obtain ⟨r, hr, t, ht, rfl⟩ := mem_add.mp hc
  obtain ⟨s, hs, s', hs', rfl⟩ := mem_sub.mp ht
  rw [show (4 : ℕ) = 3+1 from rfl, succ_nsmul, three_nsmul]
  refine mem_add.mpr ⟨_, sub_mem_sub (add_mem_add hz hw) hr, _,
    sub_mem_sub (add_mem_add (add_mem_add hx (add_mem_add hy hs')) hd)
      (add_mem_add hx' (add_mem_add hy' hs)), ?_⟩
  abel

variable [Fintype X]

private lemma extend_pairs (S : Finset X) (f : X → Y) (hs : S.Nonempty) {K : ℝ}
    (hK : 2 ≤ K) (hsize : (Fintype.card X : ℝ) ≤ K * S.card) :
    ∃ (Z : Finset (X × Y)) (g : X → Y), (Z.card : ℝ) ≤ K^2 ∧ (∀ x ∈ S, g x = f x) ∧
      ∀ x, (x,g x) ∈ Z + (pairs S f - pairs S f) := by
  have hh : (((univ : Finset X) + S).card : ℝ) ≤ K * S.card :=
    (Nat.cast_le.mpr (card_le_univ _)).trans hsize
  obtain ⟨F, _, hF, hc⟩ := ruzsa_covering_add hs hh
  obtain ⟨a, ha⟩ := hs
  let Z := insert (a,f a) (F.image (fun x => (x, (0 : Y))))
  let A := pairs S f
  have hZ : (Z.card : ℝ) ≤ K^2 := by
    have hn := (card_insert_le (a,f a) (F.image (fun x => (x, (0 : Y))))).trans
      (Nat.add_le_add_right card_image_le 1)
    exact (show (Z.card : ℝ) ≤ F.card + 1 by exact_mod_cast hn).trans (by nlinarith)
  have hg (x : X) : ∃ y : Y, (x ∈ S → y = f x) ∧ (x,y) ∈ Z + (A-A) := by
    by_cases hx : x ∈ S
    · refine ⟨f x, fun _ => rfl, mem_add.mpr ⟨_, mem_insert_self _ _, _,
        sub_mem_sub (mem_pairs hx) (mem_pairs ha), ?_⟩⟩
      abel
    obtain ⟨z, hz, t, ht, hz'⟩ := mem_add.mp (hc (mem_univ x))
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_sub.mp ht
    refine ⟨f i - f j, fun h => (hx h).elim, mem_add.mpr
      ⟨(z, 0), mem_insert_of_mem (mem_image_of_mem (fun t => (t, (0:Y))) hz), _,
        sub_mem_sub (mem_pairs hi) (mem_pairs hj), ?_⟩⟩
    exact Prod.ext hz' (zero_add _)
  choose g he hg using hg
  exact ⟨Z, g, hZ, fun x hx => he x hx, hg⟩

theorem extend_graph (S : Finset X) (f : X → Y) (hs : S.Nonempty) {K : ℝ}
    (hK : 2 ≤ K) (hsize : (Fintype.card X : ℝ) ≤ K * S.card)
    (hd : ((pairs S f - pairs S f).card : ℝ) ≤ K * S.card) :
    ∃ (g : X → Y) (B : Finset Y), (∀ x ∈ S, g x = f x) ∧
      (∀ x y, g x + g y - g (x+y) ∈ B) ∧ (B.card : ℝ) ≤ K ^ 13 := by
  obtain ⟨Z, g, hZ, he, hg⟩ := extend_pairs S f hs hK hsize
  let A := pairs S f
  let B := (univ : Finset (X × X)).image fun z => g z.1 + g z.2 - g (z.1+z.2)
  let T := Z+Z-Z + ((4:ℕ) • A - (3:ℕ) • A)
  have hi : (B ×ˢ S).card ≤ T.card := by
    apply card_le_card_of_injOn (fun z => (z.2, z.1 + f z.2))
    · rintro ⟨b, x⟩ h
      obtain ⟨hb, hx⟩ := mem_product.mp h
      obtain ⟨⟨u,v⟩, _, rfl⟩ := mem_image.mp hb
      have h1 := seven_mem (hg u) (hg v) (hg (u+v)) (mem_pairs hx)
      change (x, g u + g v - g (u+v) + f x) ∈ T
      convert h1 using 1
      apply Prod.ext <;> simp
    · rintro ⟨b, x⟩ _ ⟨c, y⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, e⟩ := h
      rw [add_right_cancel e]
  have hA : A.Nonempty := hs.image _
  have h7 := seven hA (K := K) (by simpa [A] using hd)
  have hcard : (T.card : ℝ) ≤ K^13 * S.card := by
    have h0 : 0 ≤ K := by linarith
    have h1 : (Z+Z-Z).card ≤ Z.card ^ 3 :=
      card_sub_le.trans ((Nat.mul_le_mul_right _ card_add_le).trans_eq (by ring))
    calc
      _ ≤ ((Z+Z-Z).card : ℝ) * ((4:ℕ) • A - (3:ℕ) • A).card := by
        unfold T
        exact_mod_cast card_add_le
      _ ≤ (K^2)^3 * (K^7 * A.card) := mul_le_mul
        ((show ((Z+Z-Z).card : ℝ) ≤ (Z.card : ℝ)^3 by exact_mod_cast h1).trans
          (pow_le_pow_left₀ (by positivity) hZ 3)) h7 (by positivity) (by positivity)
      _ = K^13 * S.card := by rw [show A.card = S.card from card_pairs _ _]; ring
  refine ⟨g, B, he, fun x y => mem_image_of_mem _ (mem_univ (x,y)), ?_⟩
  rw [card_product] at hi
  exact le_of_mul_le_mul_right ((show (B.card : ℝ) * S.card ≤ T.card by exact_mod_cast hi).trans
    hcard) (Nat.cast_pos.mpr hs.card_pos)

end
end GreenDilation
