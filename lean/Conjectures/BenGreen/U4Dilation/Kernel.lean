import Conjectures.BenGreen.U4Dilation.Potential

/-! Reduction modulo p gives a genuine linear quotient. On each coset
of its kernel the remaining error takes values in an integer box. -/

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical

variable {I X G : Type} [Fintype I] [AddCommGroup X] [Fintype X]
  [AddCommGroup G] {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) G]

def boxSize (k : ℕ) := (4 * height k + 1) ^ k

private lemma residue_kernel (z : X → I → ℤ) (e : X → X → I → ℤ)
    (h : ∀ x y, z x + z y = z (x+y) + (p : ℤ) • e x y) :
    ∃ (U : Submodule (ZMod p) X) (w : U → I → ℤ),
      Fintype.card X ≤ Fintype.card U * (univ.image z).card ∧
      (∀ x : U, z x = (p : ℤ) • w x) ∧
      (∀ x y : U, w x + w y = w (x+y) + e x y) := by
  let a (t : I → ℤ) (i : I) : ZMod p := t i
  have ha (x y : X) : a (z (x+y)) = a (z x) + a (z y) := by
    funext i
    have hi := congrFun (h x y) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simpa [a] using (congrArg (fun b : ℤ => (b : ZMod p)) hi).symm
  let L := (AddMonoidHom.mk' (fun x => a (z x)) ha).toZModLinearMap p
  let U := L.ker
  have hw (x : U) (i : I) : ∃ t : ℤ, z x i = (p : ℤ) * t :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (LinearMap.mem_ker.mp x.property) i)
  choose w hw using hw
  have hzw (x : U) : z x = (p : ℤ) • w x := funext (hw x)
  refine ⟨U, w, ?_, hzw, ?_⟩
  · have hs : Fintype.card (LinearMap.range L) ≤ (univ.image z).card := by
      let f (t : ↥(univ.image z)) : LinearMap.range L :=
        ⟨a t, by
          obtain ⟨x, _, he⟩ := mem_image.mp t.property
          exact ⟨x, congrArg a he⟩⟩
      have hf : Function.Surjective f := by
        rintro ⟨_, x, rfl⟩
        exact ⟨⟨z x, mem_image_of_mem _ (mem_univ _)⟩, rfl⟩
      simpa using Fintype.card_le_of_surjective f hf
    have hcard := Submodule.card_eq_card_quotient_mul_card L.ker
    rw [Nat.card_congr L.quotKerEquivRange.toEquiv] at hcard
    simp only [Nat.card_eq_fintype_card] at hcard
    exact hcard.trans_le (Nat.mul_le_mul_left _ hs)
  · intro x y
    have he := h x y
    rw [hzw x, hzw y, show (x : X) + y = ↑(x+y) from rfl, hzw (x+y), ← smul_add,
      ← smul_add] at he
    exact smul_right_injective (I → ℤ)
      (show (p : ℤ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero) he

omit [AddCommGroup X] [Fintype X] [Module (ZMod p) X] [Module (ZMod p) G] [Fact p.Prime] in
private lemma box_count (t : X → I → ℤ) (π : (I → ℤ) →+ G) (b : G)
    (ht : ∀ x i, |t x i| ≤ 2 * (height (Fintype.card I) : ℤ)) (S : Finset X) :
    (S.image fun x => b + π (t x)).card ≤ boxSize (Fintype.card I) := by
  let h : ℤ := 2 * height (Fintype.card I)
  let J := ↥(Set.Icc (-h) h)
  let A := (univ : Finset (I → J))
  let f (x : I → J) := b + π (fun i => x i)
  have ha : (S.image fun x => b + π (t x)) ⊆ A.image f := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(fun i => ⟨t x i, abs_le.mp (ht x i)⟩), mem_univ _, rfl⟩
  refine (card_le_card ha).trans (card_image_le.trans ?_)
  have hj : Fintype.card J = 4 * height (Fintype.card I) + 1 := by
    unfold J
    rw [Fintype.card_Icc, Int.card_Icc]
    unfold h
    omega
  simp [A, hj, boxSize]

theorem kernel_fit (g : X → G) (v : I → G) (d : X → X → I)
    (hd : ∀ x y, v (d x y) = g x + g y - g (x+y)) (hv : Function.Injective v)
    (hp : height (Fintype.card I) < p) :
    ∃ (U : Submodule (ZMod p) X) (L : X →ₗ[ZMod p] G),
      Fintype.card X ≤ Fintype.card U * (Fintype.card I) ^ steps p ∧
      ∀ a : X, (univ.image fun x : U => g (a+x) - L (a+x)).card ≤ boxSize (Fintype.card I) := by
  obtain ⟨z, u, π, hz, hu, hπ, he⟩ := defect_potential p g v d hd hv hp
  obtain ⟨U, w, hU, hw, hew⟩ := residue_kernel z (fun x y => u (d x y)) he
  have hb := potential_count p _ hp z (fun x => d x x)
    (fun i => (p : ℤ) • u i) hz (fun x => by rw [two_smul]; exact he x x)
  let l (x : U) := g x - π (w x)
  have hl (x y : U) : l (x+y) = l x + l y := by
    have h := congrArg π (hew x y)
    rw [map_add, map_add, hπ, hd] at h
    unfold l
    rw [Submodule.coe_add, sub_add_sub_comm, h]
    abel
  obtain ⟨L, hL⟩ := ((AddMonoidHom.mk' l hl).toZModLinearMap p).exists_extend
  have hL' (x : U) : L x = g x - π (w x) := LinearMap.congr_fun hL x
  refine ⟨U, L, hU.trans (Nat.mul_le_mul_left _ hb), ?_⟩
  intro a
  let t (x : U) := w x - u (d a x)
  have ht (x : U) (i : I) : |t x i| ≤ 2 * (height (Fintype.card I) : ℤ) := by
    have hwi : |w x i| ≤ (height (Fintype.card I) : ℤ) := by
      have h := hz x i
      rw [hw x, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at h
      exact le_of_mul_le_mul_left h (Int.natCast_pos.mpr (Fact.out : p.Prime).pos)
    dsimp only [t, Pi.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add hwi (hu _ _)).trans_eq (two_mul _).symm)
  have hform : (fun x : U => g (a+x) - L (a+x)) =
      (fun x : U => (g a - L a) + π (t x)) := by
    funext x
    rw [map_add, hL']
    unfold t
    rw [map_sub, hπ, hd]
    abel
  rw [hform]
  exact box_count t π _ ht univ

end
end GreenDilation
