import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Present
import Conjectures.AbelianCayleyHamilton.SixRegularOddOrder
import Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal

namespace SixBridge
open AlspachSixReg SectionFour AddSubgroup SimpleGraph
open Conjectures.AbelianCayleyHamilton
variable {A : FinAbelianGroup}

lemma mult (a : Point A) (m : ℕ) : multiple A a m = m • a := by
  induction m with
  | zero => rw [zero_smul]; rfl
  | succ m ih =>
    change A.add (multiple A a m) a = _
    rw [ih,succ_nsmul]; rfl

lemma dir (a x : Point A) : InDirection A a x ↔ x ∈ zmultiples a := by
  constructor
  · rintro ⟨p,q,h⟩
    rw [mult a,mult a] at h
    change x = p • a + -(q • a) at h
    rw [h]
    exact (zmultiples a).add_mem (nsmul_mem (mem_zmultiples a) _)
      (neg_mem (nsmul_mem (mem_zmultiples a) _))
  · rw [mem_zmultiples_iff]
    rintro ⟨z,rfl⟩
    cases z with
    | ofNat p =>
      refine ⟨p,0,?_⟩
      rw [mult a,mult a]
      change Int.ofNat p • a = p • a + -(0 • a)
      simp
    | negSucc q =>
      refine ⟨0,q+1,?_⟩
      rw [mult a,mult a]
      change Int.negSucc q • a = (0 : ℕ) • a + -((q+1) • a)
      rw [zero_smul,zero_add,show Int.negSucc q = -((q+1 : ℕ) : ℤ) by omega,neg_smul,natCast_zsmul]

lemma same (a x y : Point A) :
    InSameCoset A a x y ↔ (x : Point A ⧸ zmultiples a) = y := by
  rw [QuotientAddGroup.eq]
  constructor
  · rintro ⟨z,hz,e⟩
    let u : Point A := z
    change x + u = y at e
    rw [← e,neg_add_cancel_left]
    exact (dir a z).mp hz
  · intro h
    exact ⟨-x+y,(dir a _).mpr h,show x + (-x + y) = y by abel⟩

lemma dirIndex (a : Point A) {m : ℕ} (h : DirectionIndex A a m) :
    (zmultiples a).index = m := by
  obtain ⟨label,sur,eq⟩ := h
  choose f hf using sur
  let g : Fin m → Point A := f
  let q (i : Fin m) : Point A ⧸ zmultiples a := ↑(g i)
  have pair (i : Fin m) (x : Point A) : q i = x ↔ i = label x := by
    change (↑(g i) : Point A ⧸ zmultiples a) = x ↔ i = label x
    rw [← same]
    exact (eq (f i) x).symm.trans (by rw [hf])
  have b : Function.Bijective q := by
    constructor
    · intro i j e
      exact ((pair i (g j)).mp e).trans (hf _)
    · intro y
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨label x,(pair _ x).mpr rfl⟩
  change Nat.card (Point A ⧸ zmultiples a) = m
  rw [← Nat.card_congr (Equiv.ofBijective q b),Nat.card_fin]

lemma ix_mul {V : Type} [AddCommGroup V] [Fintype V] (a : V) :
    (zmultiples a).index * addOrderOf a = Fintype.card V := by
  rw [← Nat.card_zmultiples,index_mul_card,Nat.card_eq_fintype_card]

lemma odd_base (A : FinAbelianGroup) (S : SixRegCayley A) (_ : InvFree S)
    (odd : A.order % 2 = 1) : HasThreeHamiltonDecomp A S := by
  have card := sizeSix S
  apply toOriginal
  apply (HamDecomp.perm_iff _ _ (by rw [count]; omega)).mp
  exact SixRegularOddOrder (Point A) (steps S) (by rwa [count,Nat.odd_iff]) (valid S)

lemma wide_base (A : FinAbelianGroup) (S : SixRegCayley A) (s : Point A) (h : ℕ)
    (hf : InvFree S) (he : A.order % 2 = 0) (hs : Generator S s)
    (hi : DirectionIndex A s h) (hl : 4 ≤ h)
    (out : ∀ u, Generator S u → u ≠ s → u ≠ A.neg s → ¬ InDirection A s (A.add u u)) :
    HasThreeHamiltonDecomp A S := by
  have card := sizeSix S
  apply toOriginal
  apply (HamDecomp.perm_iff _ _ (by rw [count]; omega)).mp
  apply SixRegularEvenStronglyAMinimal (Point A) (steps S) (by rwa [count,Nat.even_iff])
    (valid S) (clean hf)
  refine ⟨s,(mem_steps S _).mpr hs,?_,?_⟩
  · rw [← ix_mul s,dirIndex s hi]
    exact Nat.mul_le_mul_right _ hl
  · intro u hu us un hmem
    exact out u ((mem_steps S _).mp hu) us un ((dir s (u+u)).mpr hmem)

end SixBridge
