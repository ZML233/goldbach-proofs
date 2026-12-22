import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
namespace Instruction
open Function Equiv Equiv.Perm
variable {n k : ℕ} (E : Fin n → Fin k) (D : Fin k → Bool → Fin k)
def Can (f : Fin n → Fin n) := ∃ w : List Bool, ∀ i, w.foldl D (E i) = E (f i)

lemma comp {f g : Fin n → Fin n} (hf : Can E D f) (hg : Can E D g) :
    Can E D (fun i => g (f i)) := by
  obtain ⟨v,hv⟩ := hf
  obtain ⟨w,hw⟩ := hg
  exact ⟨v++w,fun i => by rw [List.foldl_append,hv,hw]⟩

lemma gen (h : 2 ≤ n) (x : Fin n) (hr : Can E D (finRotate n))
    (hs : Can E D (swap x (finRotate n x))) (p : Perm (Fin n)) : Can E D p := by
  have a := closure_cycle_adjacent_swap (isCycle_finRotate_of_le h) (support_finRotate_of_le h) x
  let S : Submonoid (Perm (Fin n)) :=
    { carrier := {q | Can E D q}
      one_mem' := ⟨[],fun _ => rfl⟩
      mul_mem' := fun {u v} hu hv => comp E D (f := v) (g := u) hv hu }
  have sub : Submonoid.closure ({finRotate n,swap x (finRotate n x)} : Set (Perm (Fin n))) ≤ S := by
    apply Submonoid.closure_le.mpr
    rintro q (rfl|he)
    · exact hr
    rw [Set.mem_singleton_iff] at he
    subst q
    exact hs
  rw [← Subgroup.closure_toSubmonoid_of_finite,a,Subgroup.top_toSubmonoid] at sub
  exact sub (show p ∈ (⊤ : Submonoid (Perm (Fin n))) from trivial)

def squash (x y : Fin n) := fun z => if z = x then y else z

lemma full (x y : Fin n) (hxy : x ≠ y) (hp : ∀ p : Perm (Fin n), Can E D p)
    (hs : Can E D (squash x y)) (f : Fin n → Fin n) : Can E D f := by
  classical
  by_cases hi : Injective f
  · exact hp (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi))
  have hn := mt Finite.injective_iff_surjective.mpr hi
  unfold Injective at hi
  push Not at hi
  obtain ⟨a,b,he,hab⟩ := hi
  unfold Surjective at hn
  push Not at hn
  obtain ⟨c,hc⟩ := hn
  let g i := if i = a then c else f i
  have larger : Finset.univ.image f ⊂ Finset.univ.image g := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ?_
    swap
    · exact ⟨c,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by simp [g]⟩,by simp [hc]⟩
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    by_cases ei : i = a
    · exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,by simp [g,hab.symm,ei,he]⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [g,ei]⟩
  let t := swap a x
  let p := t.trans (swap (t b) y)
  have ta : t a = x := swap_apply_left _ _
  have tb : x ≠ t b := by rw [← ta];exact t.injective.ne hab
  have pa : p a = x := by simp only [p,trans_apply,ta,swap_apply_of_ne_of_ne tb hxy]
  have pb : p b = y := swap_apply_left _ _
  have eq : f = (fun i => g (p.symm (squash x y (p i)))) := by
    funext i
    by_cases e : i = a
    · rw [e,pa,squash,ite_eq_left rfl,← pb,symm_apply_apply]
      simp [g,hab.symm,he]
    have hne : p i ≠ x := by rw [← pa];exact p.injective.ne e
    simp [squash,hne,g,e]
  have hg := full x y hxy hp hs g
  exact eq.symm ▸ comp E D (comp E D (comp E D (hp p) hs) (hp p.symm)) hg
termination_by n - (Finset.univ.image f).card
decreasing_by
  have ht := Finset.card_lt_card larger
  have le := Finset.card_le_univ (Finset.univ.image g)
  rw [Fintype.card_fin] at le
  exact Nat.sub_lt_sub_left (lt_of_lt_of_le ht le) ht
end Instruction
namespace Instruction
open Function Equiv Equiv.Perm
variable {n : ℕ}
def run (D : Fin n → Bool → Fin n) (w : List Bool) := fun i => w.foldl D i
def letter (D : Fin n → Bool → Fin n) (b : Bool) := fun i => D i b
lemma all_inj (D : Fin n → Bool → Fin n) (h : ∀ b, Injective (letter D b))
    (w : List Bool) : Injective (run D w) := by
  induction w with
  | nil => exact injective_id
  | cons a w ih => exact ih.comp (h a)
lemma swaprun (D : Fin n → Bool → Fin n) (h : ¬ ∀ b, Injective (letter D b))
    (w v : List Bool) (hw : Injective (run D w)) (hv : Injective (run D v)) :
    Commute (show Function.End (Fin n) from run D w) (show Function.End (Fin n) from run D v) := by
  have all (u : List Bool) (hu : Injective (run D u)) (b : Bool) :
      Injective (letter D b) → ∀ i, run D u (D i b) = D (run D u i) b := by
    intro hb
    induction u with
    | nil => intro i; rfl
    | cons a u ih =>
      have ha := Injective.of_comp (g := letter D a) (f := run D u) hu
      have same : a = b := by
        by_contra hh
        apply h
        intro c
        cases a <;> cases b <;> cases c <;> first | exact ha | exact hb | contradiction
      subst a
      have hu' := Injective.of_comp_right (g := letter D b) (f := run D u) hu
        (Finite.injective_iff_surjective.mp hb)
      exact fun i => ih hu' (D i b)
  change (fun i => run D w (run D v i)) = (fun i => run D v (run D w i))
  induction v with
  | nil => rfl
  | cons a v ih =>
    have ha := Injective.of_comp (g := letter D a) (f := run D v) hv
    have hv' := Injective.of_comp_right (g := letter D a) (f := run D v) hv
      (Finite.injective_iff_surjective.mp ha)
    funext i
    change run D w (run D v (D i a)) = run D v (D (run D w i) a)
    rw [← all w hw a ha]
    exact congrFun (ih hv') (D i a)

lemma lower (hn : 3 ≤ n) (E : Fin n → Fin n) (D : Fin n → Bool → Fin n)
    (he : Injective E) (h : ∀ f, Can E D f) : False := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have ab : a ≠ b := by unfold a b; simp
  have ac : a ≠ c := by unfold a c; simp
  have bc : b ≠ c := by unfold b c; simp
  have no : ¬ ∀ i, Injective (letter D i) := by
    intro hi
    obtain ⟨w,hw⟩ := h (fun _ => a)
    exact ab (he (all_inj D hi w ((hw a).trans (hw b).symm)))
  have pw (p : Perm (Fin n)) : ∃ w, Injective (run D w) ∧ ∀ i, run D w (E i) = E (p i) := by
    obtain ⟨w,hw⟩ := h p
    refine ⟨w,?_,hw⟩
    have es := Finite.injective_iff_surjective.mp he
    intro x y
    obtain ⟨i,rfl⟩ := es x
    obtain ⟨j,rfl⟩ := es y
    change w.foldl D (E i) = w.foldl D (E j) → _
    rw [hw,hw]
    exact fun eq => congrArg E (p.injective (he eq))
  obtain ⟨w,hw,ew⟩ := pw (swap a b)
  obtain ⟨v,hv,ev⟩ := pw (swap b c)
  have eq : run D w (run D v (E a)) = run D v (run D w (E a)) :=
    congrFun (swaprun D no w v hw hv).eq (E a)
  rw [ev,ew,ew,ev,swap_apply_of_ne_of_ne ab ac,swap_apply_left,swap_apply_left] at eq
  exact bc (he eq)

end Instruction


theorem Conjectures.Goldbach.TmBinaryInstructionActionCapacity : (by
  exact
    ∀ n : ℕ, 3 ≤ n →
      let realizes := fun k : ℕ =>
        ∃ (E : Fin n → Fin k) (D : Fin k → Bool → Fin k), Function.Injective E ∧
          ∀ f : Fin n → Fin n, ∃ w : List Bool, ∀ i : Fin n, w.foldl D (E i) = E (f i)
      realizes (2*n) ∧ ¬ realizes n) := by
  intro n hn realizes
  constructor
  · let x : Fin n := ⟨0,by omega⟩
    let y := finRotate n x
    have xy : x ≠ y := by
      have h := support_finRotate_of_le (n := n) (by omega)
      have h' : x ∈ (finRotate n).support := by rw [h];simp
      exact (Equiv.Perm.mem_support.mp h').symm
    let e := Fintype.equivOfCardEq (α := Fin n ⊕ Fin n) (β := Fin (2*n))
      (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin];omega)
    let E (i : Fin n) := e (.inl i)
    let A (i : Fin n) := e (.inr i)
    let d : (Fin n ⊕ Fin n) → Bool → Fin (2*n)
      | .inl i, false => E (finRotate n i)
      | .inl i, true => A i
      | .inr i, false => E (Equiv.swap x y i)
      | .inr i, true => E (Instruction.squash x y i)
    let D := fun i => d (e.symm i)
    refine ⟨E,D,fun _ _ he => Sum.inl.inj (e.injective he),?_⟩
    have r : Instruction.Can E D (finRotate n) := by
      refine ⟨[false],fun i => ?_⟩
      simp [D,E,d]
    have s : Instruction.Can E D (Equiv.swap x y) := by
      refine ⟨[true,false],fun i => ?_⟩
      simp [D,E,d,A]
    have t : Instruction.Can E D (Instruction.squash x y) := by
      refine ⟨[true,true],fun i => ?_⟩
      simp [D,E,d,A]
    exact Instruction.full E D x y xy (Instruction.gen E D (by omega) x r s) t
  · rintro ⟨E,D,he,h⟩
    exact Instruction.lower hn E D he h
