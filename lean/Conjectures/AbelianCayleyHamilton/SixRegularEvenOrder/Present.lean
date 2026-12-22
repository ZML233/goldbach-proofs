import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.TourBridge
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.ZeroInvMain

namespace SixBridge
open AlspachSixReg SectionFour SimpleGraph AddSubgroup

/- An abstract finite group can be numbered without changing its Cayley graph. -/
section
variable {V : Type} [AddCommGroup V] {n : ℕ}

def number (e : V ≃ Fin n) : FinAbelianGroup where
  order := n
  order_pos := Nat.zero_lt_of_lt (e 0).isLt
  zero := e 0
  add x y := e (e.symm x + e.symm y)
  neg x := e (-e.symm x)
  assocLaw := by intros; simp [add_assoc]
  commLaw := by intros; simp [add_comm]
  zero_add := by intros; simp
  negLaw := by intros; simp

def Good (S : Finset V) (k : ℕ) : Prop :=
  1 ≤ k ∧ (0 : V) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
    AddSubgroup.closure (S : Set V) = ⊤

lemma adj_sum {S : Finset V} {k} (h : Good S k) (x y : V) :
    (addCayley (S : Set V)).Adj x y ↔ ∃ z ∈ S, x + z = y := by
  rw [addCayley_adj']
  constructor
  · rintro ⟨_,z,hz,a|a⟩
    · exact ⟨z,hz,a⟩
    · exact ⟨-z,h.2.2.1 _ hz,by rw [a,add_neg_cancel_right]⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨fun eq => h.2.1 ((add_left_cancel ((add_zero x).trans eq)).symm ▸ hz),
      z,hz,Or.inl rfl⟩

theorem present [Fintype V] [DecidableEq V] (e : V ≃ Fin n) (S : Finset V) (h : Good S 3) :
    ∃ T : SixRegCayley (number e), ∀ x y, (addCayley (S : Set V)).Adj x y ↔
      CayleyAdj (number e) T.gens (e x) (e y) := by
  let f : Fin 6 ≃ ↥S := (Finset.equivFinOfCardEq h.2.2.2.1).symm
  let g (i : Fin 6) := e (f i)
  have adj (x y : V) : (addCayley (S : Set V)).Adj x y ↔
      CayleyAdj (number e) g (e x) (e y) := by
    rw [adj_sum h]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨i,hi⟩ := f.surjective ⟨z,hz⟩
      exact ⟨i,by simp [number,g,hi]⟩
    · rintro ⟨i,hi⟩
      exact ⟨f i,(f i).property,by simpa [number,g] using hi⟩
  refine ⟨⟨g,?_,?_,?_,?_⟩,adj⟩
  · intro i hi
    exact h.2.1 ((e.injective hi : (f i).val = 0) ▸ (f i).property)
  · intro i j eq
    exact f.injective (Subtype.ext (e.injective eq))
  · intro i
    obtain ⟨j,hj⟩ := f.surjective ⟨-(f i).val,h.2.2.1 _ (f i).property⟩
    exact ⟨j,by simp [number,g,hj]⟩
  · intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    obtain ⟨w⟩ := ((HamDecomp.connected_iff V S).mpr h.2.2.2.2).preconnected x y
    induction w using Walk.concatRec with
    | Hnil => exact .refl _
    | Hconcat w edge ih => exact .step ih ((adj _ _).mp edge)

theorem finish [Fintype V] [DecidableEq V] (S : Finset V) (h : Good S 3)
    (base : ClassicalAlspachBaselines) :
    HamDecomp.HasHamiltonDecomp (addCayley (S : Set V)) 3 := by
  let e := Fintype.equivFin V
  obtain ⟨T,adj⟩ := present e S h
  obtain ⟨t⟩ := ofSix e adj (alspach_six_regular_abelian_cayley base _ T)
  exact (HamDecomp.perm_iff _ _ t.large).mpr t.perms
end

/- In the converse direction, avoid overlap with modular addition on Fin. -/
def Point (A : FinAbelianGroup) := Fin A.order

instance (A : FinAbelianGroup) : Fintype (Point A) := inferInstanceAs (Fintype (Fin A.order))
instance (A : FinAbelianGroup) : DecidableEq (Point A) := inferInstanceAs (DecidableEq (Fin A.order))
instance (A : FinAbelianGroup) : Zero (Point A) := ⟨A.zero⟩
instance (A : FinAbelianGroup) : Add (Point A) := ⟨A.add⟩
instance (A : FinAbelianGroup) : Neg (Point A) := ⟨A.neg⟩
instance (A : FinAbelianGroup) : AddCommGroup (Point A) :=
  { AddGroup.ofLeftAxioms (G := Point A) A.assocLaw A.zero_add A.negLaw with add_comm := A.commLaw }

variable {A : FinAbelianGroup}
def idx (A : FinAbelianGroup) : Point A ≃ Fin A.order := Equiv.refl _
lemma count (A : FinAbelianGroup) : Fintype.card (Point A) = A.order := Fintype.card_fin _
def gen (S : SixRegCayley A) : Fin 6 → Point A := S.gens
def steps (S : SixRegCayley A) : Finset (Point A) :=
  Finset.univ.image (gen S)

lemma mem_steps (S : SixRegCayley A) (x : Point A) : x ∈ steps S ↔ Generator S x := by
  unfold steps
  rw [Finset.mem_image]
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,Finset.mem_univ _,h⟩⟩

lemma fromReach {d : ℕ} {g : Fin d → Fin A.order} {K : AddSubgroup (Point A)}
    (h : ∀ i, g i ∈ K) {x y : Point A} (p : CayleyReach A g x y) (hx : x ∈ K) : y ∈ K := by
  induction p with
  | refl => exact hx
  | step _ a ih =>
    obtain ⟨i,rfl⟩ := a
    exact K.add_mem ih (h i)

lemma valid (S : SixRegCayley A) : Good (steps S) 3 := by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · rw [mem_steps]
    rintro ⟨i,hi⟩
    exact S.gens_ne_zero i hi
  · intro s hs
    rw [mem_steps] at hs ⊢
    obtain ⟨i,rfl⟩ := hs
    obtain ⟨j,hj⟩ := S.gens_neg_closed i
    exact ⟨j,hj.symm⟩
  · unfold steps
    have inj : Function.Injective (gen S) := S.gens_inj
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  · apply top_unique
    intro x _
    exact fromReach (K := closure (↑(steps S) : Set (Point A)))
      (fun i => subset_closure ((mem_steps S _).mpr ⟨i,rfl⟩)) (S.connected A.zero x)
      (zero_mem _)

lemma sizeSix (S : SixRegCayley A) : 6 ≤ A.order := by
  have h := Finset.card_le_univ (steps S)
  rw [(valid S).2.2.2.1,count] at h
  exact h

lemma clean {S : SixRegCayley A} (h : InvFree S) : ∀ s ∈ steps S, s + s ≠ 0 := by
  intro s hs
  obtain ⟨i,rfl⟩ := (mem_steps S s).mp hs
  exact h i

lemma toOriginal (S : SixRegCayley A)
    (h : HamDecomp.PermDecomp (addCayley (steps S : Set (Point A))) 3) :
    HasThreeHamiltonDecomp A S := by
  obtain ⟨t⟩ := makeTours (count A) (by have := sizeSix S; omega) h
  refine toSix (idx A) ?_ t
  intro x y
  rw [adj_sum (valid S)]
  constructor
  · rintro ⟨z,hz,eq⟩
    obtain ⟨i,rfl⟩ := (mem_steps S _).mp hz
    exact ⟨i,eq⟩
  · rintro ⟨i,eq⟩
    exact ⟨S.gens i,(mem_steps S _).mpr ⟨i,rfl⟩,eq⟩

end SixBridge
