import Mathlib

/- RG08, combinatorial part. A double count over a family of bijective
moves, the moves that send three marked points to three given points,
and the number of ordered triples of distinct points of a finite set. -/
namespace RG8
open Finset

lemma dc {α κ : Type*} [DecidableEq α] (P G : Finset α) (K : Finset κ) (act : κ → α → α)
    (B : ℕ) (hGP : G ⊆ P)
    (hmap : ∀ k ∈ K, ∀ a ∈ P, act k a ∈ P)
    (hinj : ∀ k ∈ K, Set.InjOn (act k) (↑P : Set α))
    (hB : ∀ b ∈ P, (K.filter fun k => act k b ∈ G).card ≤ B) :
    K.card * G.card ≤ B * P.card := by
  classical
  have h1 : ∀ k ∈ K, (P.filter fun b => act k b ∈ G).card = G.card := by
    intro k hk
    have himg : P.image (act k) = P := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        exact hmap k hk a ha
      · rw [card_image_of_injOn (hinj k hk)]
    have hG : (P.filter fun b => act k b ∈ G).image (act k) = G := by
      ext g
      constructor
      · intro hg
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hg
        exact (mem_filter.mp hb).2
      · intro hg
        have hgP : g ∈ P.image (act k) := by rw [himg]; exact hGP hg
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hgP
        exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hg⟩, rfl⟩
    have hsub : (↑(P.filter fun b => act k b ∈ G) : Set α) ⊆ ↑P := by
      intro x hx
      exact (mem_filter.mp (mem_coe.mp hx)).1
    rw [← card_image_of_injOn ((hinj k hk).mono hsub), hG]
  have h2 : ∑ k ∈ K, (P.filter fun b => act k b ∈ G).card =
      ∑ b ∈ P, (K.filter fun k => act k b ∈ G).card := by
    simp only [card_filter]
    exact sum_comm
  calc K.card * G.card = ∑ k ∈ K, (P.filter fun b => act k b ∈ G).card := by
        rw [sum_congr rfl h1, sum_const, smul_eq_mul]
    _ = ∑ b ∈ P, (K.filter fun k => act k b ∈ G).card := h2
    _ ≤ ∑ _b ∈ P, B := sum_le_sum hB
    _ = B * P.card := by rw [sum_const, smul_eq_mul, mul_comm]

section moves
variable {α : Type*} [DecidableEq α]

def Supp (F : Finset α) (σ : Equiv.Perm α) : Prop :=
  (∀ x, x ∉ F → σ x = x) ∧ ∀ x ∈ F, σ x ∈ F

lemma supp_swap {F : Finset α} {a b : α} (ha : a ∈ F) (hb : b ∈ F) :
    Supp F (Equiv.swap a b) := by
  constructor
  · intro x hx
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ ha)) (fun h => hx (h ▸ hb))
  · intro x hx
    by_cases h1 : x = a
    · rw [h1, Equiv.swap_apply_left]; exact hb
    by_cases h2 : x = b
    · rw [h2, Equiv.swap_apply_right]; exact ha
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hx

omit [DecidableEq α] in
lemma supp_mul {F : Finset α} {σ τ : Equiv.Perm α} (hσ : Supp F σ) (hτ : Supp F τ) :
    Supp F (σ * τ) := by
  constructor
  · intro x hx
    rw [Equiv.Perm.mul_apply, hτ.1 x hx, hσ.1 x hx]
  · intro x hx
    rw [Equiv.Perm.mul_apply]
    exact hσ.2 _ (hτ.2 x hx)

/-- A permutation with c ↦ z1, l ↦ z2, l' ↦ z3. -/
def mv (c l l' z1 z2 z3 : α) : Equiv.Perm α :=
  Equiv.swap (Equiv.swap (Equiv.swap c z1 l) z2 (Equiv.swap c z1 l')) z3 *
    (Equiv.swap (Equiv.swap c z1 l) z2 * Equiv.swap c z1)

lemma mv_c {c l l' z1 z2 z3 : α} (hcl : c ≠ l) (hcl' : c ≠ l') (h12 : z1 ≠ z2)
    (h13 : z1 ≠ z3) : mv c l l' z1 z2 z3 c = z1 := by
  have e1 : Equiv.swap c z1 l ≠ z1 := by
    intro h
    exact hcl ((Equiv.swap c z1).injective (h.trans (Equiv.swap_apply_left c z1).symm)).symm
  have e2 : Equiv.swap (Equiv.swap c z1 l) z2 z1 = z1 :=
    Equiv.swap_apply_of_ne_of_ne (Ne.symm e1) h12
  have e3 : Equiv.swap (Equiv.swap c z1 l) z2 (Equiv.swap c z1 l') ≠ z1 := by
    intro h
    have h' := (Equiv.swap (Equiv.swap c z1 l) z2).injective (h.trans e2.symm)
    exact hcl' ((Equiv.swap c z1).injective (h'.trans (Equiv.swap_apply_left c z1).symm)).symm
  simp only [mv, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  rw [e2]
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm e3) h13

lemma mv_l {c l l' z1 z2 z3 : α} (hll' : l ≠ l') (h23 : z2 ≠ z3) :
    mv c l l' z1 z2 z3 l = z2 := by
  have e3 : Equiv.swap (Equiv.swap c z1 l) z2 (Equiv.swap c z1 l') ≠ z2 := by
    intro h
    have h' := (Equiv.swap (Equiv.swap c z1 l) z2).injective
      (h.trans (Equiv.swap_apply_left (Equiv.swap c z1 l) z2).symm)
    exact hll' ((Equiv.swap c z1).injective h').symm
  simp only [mv, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm e3) h23

lemma mv_l' {c l l' z1 z2 z3 : α} : mv c l l' z1 z2 z3 l' = z3 := by
  simp only [mv, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

lemma mv_supp {F : Finset α} {c l l' z1 z2 z3 : α} (hc : c ∈ F) (hl : l ∈ F) (hl' : l' ∈ F)
    (h1 : z1 ∈ F) (h2 : z2 ∈ F) (h3 : z3 ∈ F) : Supp F (mv c l l' z1 z2 z3) := by
  have s1 : Supp F (Equiv.swap c z1) := supp_swap hc h1
  have s2 : Supp F (Equiv.swap (Equiv.swap c z1 l) z2) := supp_swap (s1.2 l hl) h2
  have s3 : Supp F (Equiv.swap (Equiv.swap (Equiv.swap c z1 l) z2 (Equiv.swap c z1 l')) z3) :=
    supp_swap (s2.2 _ (s1.2 l' hl')) h3
  exact supp_mul s3 (supp_mul s2 s1)

/-- Ordered triples of distinct points of F. -/
def trip (F : Finset α) : Finset (Σ _ : α, Σ _ : α, α) :=
  F.sigma fun z1 => (F.erase z1).sigma fun z2 => (F.erase z1).erase z2

lemma mem_trip {F : Finset α} {z : Σ _ : α, Σ _ : α, α} :
    z ∈ trip F ↔ z.1 ∈ F ∧ z.2.1 ∈ F ∧ z.2.2 ∈ F ∧ z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2 := by
  obtain ⟨z1, z2, z3⟩ := z
  simp only [trip, mem_sigma, mem_erase]
  constructor
  · rintro ⟨h1, ⟨h21, h2⟩, h32, h31, h3⟩
    exact ⟨h1, h2, h3, Ne.symm h21, Ne.symm h31, Ne.symm h32⟩
  · rintro ⟨h1, h2, h3, h12, h13, h23⟩
    exact ⟨h1, ⟨Ne.symm h12, h2⟩, Ne.symm h23, Ne.symm h13, h3⟩

lemma card_trip (F : Finset α) :
    (trip F).card = F.card * ((F.card - 1) * (F.card - 2)) := by
  unfold trip
  rw [card_sigma]
  have h : ∀ z1 ∈ F, ((F.erase z1).sigma fun z2 => (F.erase z1).erase z2).card =
      (F.card - 1) * (F.card - 2) := by
    intro z1 h1
    rw [card_sigma]
    have h' : ∀ z2 ∈ F.erase z1, ((F.erase z1).erase z2).card = F.card - 2 := by
      intro z2 h2
      rw [card_erase_of_mem h2, card_erase_of_mem h1]
      omega
    rw [sum_congr rfl h', sum_const, smul_eq_mul, card_erase_of_mem h1]
  rw [sum_congr rfl h, sum_const, smul_eq_mul]

end moves

/-- One step. Labelings a : X → Y, a class function cd on X, a set U of
points that are already placed and three new points c, l, l' of class k. -/
lemma step {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (P : Finset (X → Y)) (U : Finset X) (cd : X → ℕ) (k : ℕ) (c l l' : X)
    (g3 : Y → Y → Y → Prop) [∀ a b d, Decidable (g3 a b d)] (B : ℕ)
    (hinv : ∀ κ : Equiv.Perm X, (∀ x ∈ U, κ x = x) → (∀ x, cd (κ x) = cd x) →
      ∀ a ∈ P, a ∘ κ ∈ P)
    (hc : cd c = k) (hl : cd l = k) (hl' : cd l' = k)
    (hcl : c ≠ l) (hcl' : c ≠ l') (hll' : l ≠ l')
    (hcU : c ∉ U) (hlU : l ∉ U) (hl'U : l' ∉ U) (w : ℕ)
    (hw : ((univ.filter fun x => cd x = k) \ U).card = w)
    (hB : ∀ b ∈ P, ((trip ((univ.filter fun x => cd x = k) \ U)).filter
      fun z => g3 (b z.1) (b z.2.1) (b z.2.2)).card ≤ B) :
    (w * ((w - 1) * (w - 2))) *
      (P.filter fun a => g3 (a c) (a l) (a l')).card ≤ B * P.card ∧
    (∀ κ : Equiv.Perm X, (∀ x ∈ insert c (insert l (insert l' U)), κ x = x) →
      (∀ x, cd (κ x) = cd x) →
      ∀ a ∈ P.filter fun a => g3 (a c) (a l) (a l'), a ∘ κ ∈ P.filter fun a => g3 (a c) (a l) (a l')) := by
  classical
  subst hw
  set F := (univ.filter fun x => cd x = k) \ U with hF
  have memF : ∀ x, x ∈ F ↔ cd x = k ∧ x ∉ U := by
    intro x
    simp only [hF, mem_sdiff, mem_filter, mem_univ, true_and]
  have hcF : c ∈ F := (memF c).mpr ⟨hc, hcU⟩
  have hlF : l ∈ F := (memF l).mpr ⟨hl, hlU⟩
  have hl'F : l' ∈ F := (memF l').mpr ⟨hl', hl'U⟩
  constructor
  · rw [← card_trip F]
    refine dc P (P.filter fun a => g3 (a c) (a l) (a l')) (trip F)
      (fun z a => a ∘ (mv c l l' z.1 z.2.1 z.2.2)) B (filter_subset _ _) ?_ ?_ ?_
    · intro z hz a ha
      obtain ⟨h1, h2, h3, -, -, -⟩ := mem_trip.mp hz
      have hs := mv_supp hcF hlF hl'F h1 h2 h3
      refine hinv _ (fun x hx => hs.1 x (fun hxF => ((memF x).mp hxF).2 hx)) (fun x => ?_) a ha
      by_cases hx : x ∈ F
      · rw [((memF _).mp (hs.2 x hx)).1, ((memF x).mp hx).1]
      · rw [hs.1 x hx]
    · intro z _ a _ a' _ h
      funext x
      have := congrFun h ((mv c l l' z.1 z.2.1 z.2.2).symm x)
      simpa using this
    · intro b hb
      refine (card_le_card ?_).trans (hB b hb)
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
      obtain ⟨-, -, -, h12, h13, h23⟩ := mem_trip.mp hz1
      have hg := (mem_filter.mp hz2).2
      simp only [Function.comp_apply, mv_c hcl hcl' h12 h13, mv_l hll' h23, mv_l'] at hg
      exact mem_filter.mpr ⟨hz1, hg⟩
  · intro κ hκ hcd a ha
    obtain ⟨haP, hg⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨hinv κ (fun x hx => hκ x (by simp [hx])) hcd a haP, ?_⟩
    simp only [Function.comp_apply, hκ c (by simp), hκ l (by simp), hκ l' (by simp)]
    exact hg

lemma acc {A C N B p p' p0 : ℕ} (h : A * p ≤ C * p0) (hs : N * p' ≤ B * p) :
    (A * N) * p' ≤ (C * B) * p0 := by
  calc (A * N) * p' = A * (N * p') := by ring
    _ ≤ A * (B * p) := Nat.mul_le_mul_left _ hs
    _ = B * (A * p) := by ring
    _ ≤ B * (C * p0) := Nat.mul_le_mul_left _ h
    _ = (C * B) * p0 := by ring

lemma fin {A C g p' p : ℕ} (hC : 0 < C) (hnum : 1000000 * C ≤ A) (h : A * p' ≤ C * p)
    (hg : g ≤ p') : 1000000 * g ≤ p := by
  have h1 : C * (1000000 * g) ≤ C * p := by
    calc C * (1000000 * g) = (1000000 * C) * g := by ring
      _ ≤ A * g := Nat.mul_le_mul_right _ hnum
      _ ≤ A * p' := Nat.mul_le_mul_left _ hg
      _ ≤ C * p := h
  exact Nat.le_of_mul_le_mul_left h1 hC

end RG8
