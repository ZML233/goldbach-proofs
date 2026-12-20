import Conjectures.ArxivProblems.StrongFour.Cubic

/- At a saturated endpoint of a remaining edge, exchange the two
   copies. The matching factor is symmetric, the pairing changes sign,
   and the difference of the two parallel links gives two vertical links. -/
namespace FourBlocks
open Finset Function
variable {V : Type} [DecidableEq V]

def flipSlot (i : V) (F : Form V) : Form V :=
  fun x y => F (update x i (y i)) (update y i (x i))

lemma flip_twice (i : V) (F : Form V) (x y : V → R) :
    flipSlot i (flipSlot i F) x y = F x y := by simp [flipSlot]

lemma band_symmetric (e : V × V) (he : e.1 ≠ e.2) (i : V) (x y : V → R) :
    flipSlot i (band e) x y = band e x y := by
  by_cases h : e.1 = i
  · subst i
    simp only [flipSlot,band,rail,crossLink,update_self,update_of_ne he.symm]
    ring
  by_cases k : e.2 = i
  · subst i
    simp only [flipSlot,band,rail,crossLink,update_self,update_of_ne he]
    ring
  simp only [flipSlot,band,rail,crossLink,update_of_ne h,update_of_ne k]

lemma rail_difference (e : V × V) (he : e.1 ≠ e.2) (i : V) (hi : i = e.1 ∨ i = e.2)
    (x y : V → R) :
    rail e x y - flipSlot i (rail e) x y =
    (x e.1 - y e.1) * (x e.2 - y e.2) := by
  rcases hi with rfl|rfl
  · simp only [rail,flipSlot,update_self,update_of_ne he.symm]
    ring
  · simp only [rail,flipSlot,update_self,update_of_ne he]
    ring

variable [Fintype V]

lemma weight_flip (i : V) (x y : V → R) :
    flipSlot i weight x y = -weight x y := by
  unfold flipSlot weight
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
    (fun j => skew (x j) (y j)) (mem_univ i), update_self, update_self, skew_flip, neg_mul]
  congr 2
  exact prod_congr rfl fun j hj => by
    simp only [update_of_ne (mem_erase.mp hj).1]

lemma test_flip (i : V) (F : Form V) : test (flipSlot i F) = -test F := by
  let e : (V → R) × (V → R) → (V → R) × (V → R) :=
    fun p => (update p.1 i (p.2 i),update p.2 i (p.1 i))
  have he : Involutive e := by
    rintro ⟨x,y⟩
    simp [e]
  have hsum (A : Form V) : total (flipSlot i A) = total A := by
    have hh := Equiv.sum_comp (he.toPerm e) (fun p => A p.1 p.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
    exact hh
  unfold test
  rw [← hsum (fun x y => weight x y * flipSlot i F x y)]
  change total (fun x y => flipSlot i weight x y * flipSlot i (flipSlot i F) x y) = _
  simp only [weight_flip,flip_twice,neg_mul,total,sum_neg_distrib]

lemma raised (a : V → ℕ) (e : V × V) (he : e.1 ≠ e.2) (x y : V → R) :
    pillars (fun i => a i + hit e i) x y =
    pillars a x y * ((x e.1 - y e.1) * (x e.2 - y e.2)) := by
  have hh (i : V) : (x i - y i)^hit e i =
      (if i = e.1 then x i - y i else 1) * (if i = e.2 then x i - y i else 1) := by
    by_cases hi : i = e.1
    · subst i
      simp [hit,he]
    simp only [hit, hi, false_or, ite_false, one_mul]
    split <;> simp
  simp only [pillars,pow_add,prod_mul_distrib,hh,Fintype.prod_ite_eq']

lemma symmetric_rest {M U : Edges V} {a : V → ℕ} (hm : Clean M) {i : V}
    (ha : a i = 0) (hd : deg U i = 0) (x y : V → R) :
    flipSlot i (network M U a) x y = network M U a x y := by
  have hp : flipSlot i (pillars a) x y = pillars a x y := by
    apply prod_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      simp [ha]
    simp [update_of_ne h]
  have hu (e : V × V) (he : e ∈ U) : flipSlot i (rail e) x y = rail e x y := by
    obtain ⟨h₁,h₂⟩ := miss_of_zero hd he
    simp only [flipSlot,rail,update_of_ne h₁.symm,update_of_ne h₂.symm]
  change (flipSlot i (pillars a) x y * ∏ e ∈ U, flipSlot i (rail e) x y) *
    (∏ e ∈ M, flipSlot i (band e) x y) = _
  rw [hp, prod_congr rfl hu, prod_congr rfl (fun e he => band_symmetric e (hm e he) i x y)]
  rfl

lemma delete_rail {M U : Edges V} {a : V → ℕ} {e : V × V} (he : e ∉ U)
    (hm : Clean M) (ht : e.1 ≠ e.2) (hb : Balanced M (insert e U) a)
    (hc : deg M e.1 = 1 ∨ deg M e.2 = 1) :
    test (network M U (fun i => a i + hit e i)) = 2 * test (network M (insert e U) a) := by
  obtain ⟨i, hi, hs⟩ : ∃ i, (i = e.1 ∨ i = e.2) ∧ deg M i = 1 := by
    rcases hc with h|h
    · exact ⟨e.1,Or.inl rfl,h⟩
    · exact ⟨e.2,Or.inr rfl,h⟩
  have hh := hb i
  rw [deg_ins he, show hit e i = 1 from ite_eq_left hi,hs] at hh
  have hrest := symmetric_rest (a := a) (i := i) (U := U) hm
    (show a i = 0 by omega) (show deg U i = 0 by omega)
  let F := network M (insert e U) a
  have hF (x y : V → R) : F x y = network M U a x y * rail e x y := by
    simp only [F,network,prod_insert he]
    ring
  have hd (x y : V → R) : network M U (fun j => a j + hit e j) x y =
      F x y - flipSlot i F x y := by
    have h' : flipSlot i F x y = flipSlot i (network M U a) x y * flipSlot i (rail e) x y :=
      hF _ _
    rw [h',hrest,hF,← mul_sub,rail_difference e ht i hi]
    simp only [network,raised a e ht]
    ring
  simp only [test,hd,mul_sub,total_sub]
  change test F - test (flipSlot i F) = 2 * test F
  rw [test_flip, sub_neg_eq_add, two_mul]

lemma reduce_rails {M U : Edges V} {a : V → ℕ} (hm : Clean M)
    (hu : Clean U) (hc : Covered M U) (hb : Balanced M U a)
    (base : ∀ b, Balanced M ∅ b → test (network M ∅ b) ≠ 0) :
    test (network M U a) ≠ 0 := by
  induction U using Finset.induction_on generalizing a with
  | empty => exact base a hb
  | @insert e U he ih =>
    have hsub : U ⊆ insert e U := subset_insert _ _
    have hb' : Balanced M U (fun i => a i + hit e i) := by
      intro i
      have h := hb i
      rw [deg_ins he] at h
      dsimp only
      omega
    have hn := ih (hu.sub hsub) (fun f hf => hc f (hsub hf)) hb'
    rw [delete_rail he hm (hu e (mem_insert_self ..)) hb (hc e (mem_insert_self ..))] at hn
    exact right_ne_zero_of_mul hn

end FourBlocks
