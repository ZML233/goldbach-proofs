import Conjectures.BenGreen.U4Dilation.Columns

namespace GreenDilation
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate Pointwise
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

variable {p n : ℕ} [Fact p.Prime] {K P : ℝ}

def trimmed (S B : Finset (V p n)) (φ : V p n → V p n) (Q : Mat p n) :=
  pairs (S \ B) (fun x => φ x - Q x)

lemma mem_trimmed {S B : Finset (V p n)} {φ : V p n → V p n} {Q : Mat p n}
    {z : V p n × V p n} :
    z ∈ trimmed S B φ Q ↔ z.1 ∈ S ∧ z.1 ∉ B ∧ z.2 = φ z.1 - Q z.1 := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,rfl⟩
  rintro ⟨h,h',he⟩
  exact mem_image.mpr ⟨z.1,mem_sdiff.mpr ⟨h,h'⟩,Prod.ext rfl he.symm⟩

lemma trimmed_size (S B : Finset (V p n)) (φ : V p n → V p n) (Q : Mat p n) :
    (trimmed S B φ Q).card = (S \ B).card := card_pairs _ _

lemma trimmed_add {S : Finset (V p n)} (B : Finset (V p n)) {φ : V p n → V p n}
    (Q : Mat p n) (hs : Chunk K S φ) :
    ((trimmed S B φ Q + trimmed S B φ Q).card : ℝ) ≤ K^2 * Fintype.card (V p n) := by
  let L : V p n × V p n →+ V p n × V p n :=
    { toFun := fun z => (z.1,z.2 - Q z.1)
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
        exact Prod.ext rfl (show a.2+b.2-(Q a.1+Q b.1) = a.2-Q a.1+(b.2-Q b.1) by abel) }
  have h1 : trimmed S B φ Q ⊆ (pairs S φ).image L := by
    intro z hz
    obtain ⟨hx,_,he⟩ := mem_trimmed.mp hz
    exact mem_image.mpr ⟨_,mem_pairs hx,Prod.ext rfl he.symm⟩
  have h2 : trimmed S B φ Q + trimmed S B φ Q ⊆ (pairs S φ + pairs S φ).image L := by
    rw [image_add]
    exact add_subset_add h1 h1
  have hh := small_sum (A := pairs S φ) (hs.ne.image _) (K := K) (by
    rw [card_pairs]; exact hs.diff)
  rw [card_pairs] at hh
  exact (Nat.cast_le.mpr ((card_le_card h2).trans card_image_le)).trans
    (hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ S)) (by positivity)))

lemma range_price (M : Mat p n) :
    (Fintype.card (LinearMap.range M) : ℝ) = price M := by
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, Nat.cast_pow, price, rk,
    Real.rpow_natCast]
lemma trimmed_frequencies {S : Finset (V p n)} (B : Finset (V p n)) {φ : V p n → V p n}
    {M Q : Mat p n} {r : ℕ} {g : V p n → ℂ}
    (hs : Row K P g S φ M) (hq : price (M-Q) ≤ P^r) :
    (((trimmed S B φ Q).image Prod.snd).card : ℝ) ≤ P^(r+135) := by
  let A := (univ : Finset (LinearMap.range (M-Q))).image Subtype.val
  have hh : (trimmed S B φ Q).image Prod.snd ⊆ A - residuals S φ M := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,_,he⟩ := mem_trimmed.mp hz
    have hm : (M-Q) z.1 ∈ A :=
      mem_image.mpr ⟨⟨_,LinearMap.mem_range_self _ _⟩,mem_univ _,rfl⟩
    have hr : M z.1 - φ z.1 ∈ residuals S φ M := mem_image_of_mem _ hx
    exact mem_sub.mpr ⟨_,hm,_,hr,by rw [he,LinearMap.sub_apply]; abel⟩
  have ha : (A.card : ℝ) ≤ price (M-Q) := by
    rw [← range_price, ← card_univ]
    exact Nat.cast_le.mpr card_image_le
  have hl := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hh).trans card_sub_le)
  rw [Nat.cast_mul] at hl
  rw [pow_add]
  exact hl.trans (mul_le_mul (ha.trans hq) hs.small (by positivity)
    ((price_pos _).le.trans hq))

end
end GreenDilation
