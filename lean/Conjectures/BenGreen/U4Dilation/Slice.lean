import Conjectures.BenGreen.U4Dilation.Kernel

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical

variable {X Y : Type}

lemma pick_fibre [DecidableEq Y] (s : Finset X) (hs : s.Nonempty) (f : X → Y) :
    ∃ y ∈ s.image f, s.card ≤ (s.image f).card * (s.filter fun x => f x = y).card := by
  obtain ⟨y, hy, h⟩ := exists_max_image (s.image f)
    (fun y => (s.filter fun x => f x = y).card) (hs.image f)
  refine ⟨y, hy, ?_⟩
  calc
    s.card = ∑ i ∈ s.image f, (s.filter fun x => f x = i).card :=
      card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem f hx)
    _ ≤ ∑ _i ∈ s.image f, (s.filter fun x => f x = y).card := sum_le_sum h
    _ = _ := by simp

variable [AddCommGroup X] [Fintype X] [AddCommGroup Y]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]

omit [Module (ZMod p) X] [Fact p.Prime] in
lemma dense_translate {Z : Type} [Fintype Z] (D : Finset X) (f : Z → X) :
    ∃ a : X, D.card * Fintype.card Z ≤
      Fintype.card X * (univ.filter fun z => a + f z ∈ D).card := by
  let s (a : X) := univ.filter fun z => a + f z ∈ D
  obtain ⟨a, _, ha⟩ := exists_max_image univ (fun x => (s x).card) univ_nonempty
  have he (z : Z) : (∑ x : X, if x + f z ∈ D then 1 else 0 : ℕ) = D.card := by
    exact (Equiv.sum_comp (Equiv.addRight (f z)) (fun x => if x ∈ D then (1 : ℕ) else 0)).trans (by simp)
  refine ⟨a, ?_⟩
  calc
    _ = ∑ z : Z, D.card := by simp [mul_comm]
    _ = ∑ x : X, (s x).card := by
      simp only [s, card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => (he z).symm
    _ ≤ ∑ _ : X, (s a).card := sum_le_sum ha
    _ = _ := by simp [s]

theorem affine_slice (g : X → Y) (B : Finset Y)
    (hB : ∀ x y, g x + g y - g (x+y) ∈ B) (hp : height B.card < p)
    (S : Finset X) (hS : S.Nonempty) :
    ∃ (U : Submodule (ZMod p) X) (L : X →ₗ[ZMod p] Y) (a : X) (b : Y)
      (D : Finset U),
      Fintype.card X ≤ Fintype.card U * B.card ^ steps p ∧
      S.card * Fintype.card U ≤ Fintype.card X * (boxSize B.card * D.card) ∧
      ∀ x ∈ D, a + (x : X) ∈ S ∧ g (a + x) = L (a+x) + b := by
  let v : B → Y := Subtype.val
  let d (x y : X) : B := ⟨_, hB x y⟩
  have hb : Fintype.card B = B.card := Fintype.card_coe _
  obtain ⟨U, L, hu, hl⟩ := kernel_fit (p := p) g v d (fun _ _ => rfl)
    Subtype.val_injective (hb ▸ hp)
  rw [hb] at hu hl
  obtain ⟨a, ha⟩ := dense_translate S (fun x : U => x.val)
  let T := univ.filter fun x : U => a + (x : X) ∈ S
  have ht : T.Nonempty := by
    have hh : 0 < Fintype.card X * T.card :=
      (Nat.mul_pos (card_pos.mpr hS) Fintype.card_pos).trans_le ha
    exact card_pos.mp (Nat.pos_of_mul_pos_left hh)
  let f (x : U) := g (a + x) - L (a + x)
  obtain ⟨b, _, hf⟩ := pick_fibre T ht f
  refine ⟨U, L, a, b, T.filter (fun x => f x = b), hu, ?_, ?_⟩
  · have hle : (T.image f).card ≤ boxSize B.card :=
      (card_le_card (image_mono f (subset_univ T))).trans (hl a)
    exact ha.trans (Nat.mul_le_mul_left _ (hf.trans (Nat.mul_le_mul_right _ hle)))
  · intro x hx
    have h := mem_filter.mp hx
    exact ⟨(mem_filter.mp h.1).2, sub_eq_iff_eq_add'.mp h.2⟩

end
end GreenDilation
