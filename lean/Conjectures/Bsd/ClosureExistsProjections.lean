import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
theorem Conjectures.Bsd.ClosureExistsProjections : (by classical exact ∀ {A : Type*} [AddCommGroup A] {H K : AddSubgroup A}, H ⊔ K = ⊤ → Finite ↥(H ⊓ K) → ∃ (f : A →+ H) (g : A →+ K) (n : ℕ), 0 < n ∧ (∀ x : A, (f x).val + (g x).val = n • x) ∧ ∀ (a : A →+ A) (b : H →+ H) (c : K →+ K), (∀ y : H, (b y).val = a y.val) → (∀ z : K, (c z).val = a z.val) → ∀ x : A, f (a x) = b (f x) ∧ g (a x) = c (g x)) := by
  classical
  intro A _ H K htop hfin
  let n := Nat.card ↥(H ⊓ K)
  have split (x : A) : ∃ y : H, ∃ z : K, y.val + z.val = x := by
    obtain ⟨y,hy,z,hz,e⟩ := AddSubgroup.mem_sup.mp (show x ∈ H ⊔ K by rw [htop]; trivial)
    exact ⟨⟨y,hy⟩,⟨z,hz⟩,e⟩
  choose u v huv using split
  have uniq (x : A) (y : H) (z : K) (he : y.val + z.val = x) :
      n • u x = n • y ∧ n • v x = n • z := by
    have eq : (u x).val - y.val = z.val - (v x).val := by
      rw [sub_eq_sub_iff_add_eq_add, huv, add_comm z.val, he]
    let d : ↥(H ⊓ K) := ⟨(u x).val - y.val, H.sub_mem (u x).property y.property,
      by rw [eq]; exact K.sub_mem z.property (v x).property⟩
    have dz : n • d = 0 := card_nsmul_eq_zero'
    have h0 : n • ((u x).val - y.val) = 0 := congrArg Subtype.val dz
    constructor
    · apply Subtype.ext
      rw [smul_sub, sub_eq_zero] at h0
      exact h0
    · apply Subtype.ext
      rw [eq, smul_sub, sub_eq_zero] at h0
      exact h0.symm
  have hzero := uniq 0 0 0 (by simp)
  have hadd (x y : A) := uniq (x+y) (u x + u y) (v x + v y) (by
    change (u x).val + (u y).val + ((v x).val + (v y).val) = x+y
    rw [add_add_add_comm, huv, huv])
  let f : A →+ H := {
    toFun := fun x => n • u x
    map_zero' := by simpa using hzero.1
    map_add' := fun x y => by rw [(hadd x y).1, smul_add] }
  let g : A →+ K := {
    toFun := fun x => n • v x
    map_zero' := by simpa using hzero.2
    map_add' := fun x y => by rw [(hadd x y).2, smul_add] }
  refine ⟨f,g,n,Nat.card_pos,?_,?_⟩
  · intro x
    change n • (u x).val + n • (v x).val = n • x
    rw [← smul_add, huv]
  · intro a b c hb hc x
    have h := uniq (a x) (b (u x)) (c (v x)) (by rw [hb,hc,← map_add,huv])
    change n • u (a x) = b (n • u x) ∧ n • v (a x) = c (n • v x)
    rw [map_nsmul,map_nsmul]
    exact h
