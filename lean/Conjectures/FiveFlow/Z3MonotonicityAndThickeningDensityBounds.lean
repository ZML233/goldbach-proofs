import Mathlib
import Conjectures.FiveFlow.JlptTwoTreeGroupConnectivityAndSparsity

open Finset
namespace OddBoundary
variable {m : ℕ}

theorem double_unit (odd : Odd m) : IsUnit (2 : ZMod m) := by
  simpa using (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr odd)).isUnit

theorem rep (hm : 3 ≤ m) (odd : Odd m) (a : ZMod m) (ha : a ≠ 0) :
    ∃ x : ℕ, x ≤ m-2 ∧ a = 2 * (x : ZMod m) - ↑(m-2 : ℕ) := by
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨u,hu⟩ := double_unit odd
  let z : ZMod m := ↑u⁻¹ * (a + ↑(m-2 : ℕ))
  have hz : 2 * z = a + ↑(m-2 : ℕ) := by
    dsimp [z]
    rw [← hu,← mul_assoc,Units.mul_inv,one_mul]
  have hlt := ZMod.val_lt z
  refine ⟨z.val,?_,by rw [ZMod.natCast_zmod_val,hz,add_sub_cancel_right]⟩
  by_contra! hl
  have hval : z = ↑(m-1 : ℕ) := by
    rw [← show z.val = m-1 by omega,ZMod.natCast_zmod_val]
  rw [hval,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_sub (by omega : 2 ≤ m),ZMod.natCast_self] at hz
  push_cast at hz
  exact ha (by linear_combination -hz)

theorem nonzero (hm : 3 ≤ m) (odd : Odd m) (x : ℕ) (hx : x ≤ m-2) :
    2 * (x : ZMod m) - ↑(m-2 : ℕ) ≠ 0 := by
  haveI : NeZero m := ⟨by omega⟩
  rw [Nat.cast_sub (by omega : 2 ≤ m),ZMod.natCast_self]
  push_cast
  intro e
  have h' : 2 * (↑(x+1 : ℕ) : ZMod m) = 2*0 := by push_cast; linear_combination e
  have z := (double_unit odd).mul_left_cancel h'
  have val := congrArg ZMod.val z
  rw [ZMod.val_cast_of_lt (by omega : x+1 < m),ZMod.val_zero] at val
  omega

theorem signs (hm : 3 ≤ m) (odd : Odd m) (a : ZMod m) :
    a ≠ 0 ↔ ∃ g : Fin (m-2) → ZMod m, (∀ i, g i = 1 ∨ g i = -1) ∧ ∑ i, g i = a := by
  classical
  constructor
  · intro ha
    obtain ⟨x,hx,rfl⟩ := rep hm odd a ha
    obtain ⟨s,_,hs⟩ := exists_subset_card_eq (show x ≤ (univ : Finset (Fin (m-2))).card by simpa)
    refine ⟨fun i => 2 * (if i ∈ s then 1 else 0) - 1,?_,?_⟩
    · intro i; dsimp only; split <;> [left;right] <;> ring
    · simp [sum_sub_distrib, ← mul_sum, sum_boole,hs];ring
  · rintro ⟨g,hg,rfl⟩
    have hh : ∀ i, g i = 2*(if g i = 1 then 1 else 0)-1 := by
      intro i
      split
      · rename_i e; rw [e];ring
      · rename_i e; rw [(hg i).resolve_left e];ring
    rw [sum_congr rfl (fun i _ => hh i),sum_sub_distrib,← mul_sum,sum_boole]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact nonzero hm odd _ (by simpa using card_filter_le univ (fun i => g i = 1))
end OddBoundary

open Finset
namespace OddBoundary
variable {m : ℕ}
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V)

theorem thicken (hm : 3 ≤ m) (odd : Odd m) (β : V → ZMod m) :
    (∃ f : E → ZMod m, (∀ e, f e ≠ 0) ∧ ∀ v, TwoTrees19.bd t h f v = β v) ↔
    ∃ f : E × Fin (m-2) → ZMod m, (∀ e, f e = 1 ∨ f e = -1) ∧
      ∀ v, TwoTrees19.bd (t ∘ Prod.fst) (h ∘ Prod.fst) f v = β v := by
  have eq (g : E × Fin (m-2) → ZMod m) (v : V) :
      TwoTrees19.bd (t ∘ Prod.fst) (h ∘ Prod.fst) g v =
      TwoTrees19.bd t h (fun e => ∑ i, g (e,i)) v := by
    unfold TwoTrees19.bd
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro e _
    by_cases a : t e = v <;> by_cases b : h e = v <;> simp [a,b,sum_sub_distrib]
  constructor
  · rintro ⟨f,hf,g⟩
    choose r hr u using fun e => (signs hm odd _).mp (hf e)
    refine ⟨fun e => r e.1 e.2,fun e => hr _ _,?_⟩
    intro v
    rw [eq]
    simpa only [u] using g v
  · rintro ⟨f,hf,g⟩
    exact ⟨fun e => ∑ i, f (e,i),fun e => (signs hm odd _).mpr ⟨_,fun i => hf (e,i),rfl⟩,
      fun v => (eq f v).symm.trans (g v)⟩

theorem realizeClass {p : ℕ} (π : V → Fin p) (hπ : Function.Surjective π)
    (r : Fin p) (w : Fin p → ZMod m)
    (conn : TwoTrees19.GroupFlow t h (ZMod m)) :
    ∃ f : E → ZMod m, (∀ e, f e ≠ 0) ∧
    ∀ i, i ≠ r → (∑ e, ((if π (t e) = i then f e else 0) -
                          (if π (h e) = i then f e else 0))) = w i := by
  choose j hj using hπ
  let g : V → ZMod m := fun v => ∑ i, if j i = v then w i else 0
  let β : V → ZMod m := fun v => g v - if j r = v then ∑ u, g u else 0
  have zero : ∑ v, β v = 0 := by simp [β,sum_sub_distrib]
  obtain ⟨f,hf,e⟩ := conn β zero
  refine ⟨f,hf,?_⟩
  intro i hi
  let U := univ.filter (fun v => π v = i)
  calc
    _ = ∑ v ∈ U, TwoTrees19.bd t h f v := by
      unfold TwoTrees19.bd
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      simp [sum_sub_distrib,U,eq_comm]
    _ = ∑ v ∈ U, g v := sum_congr rfl (fun v hv => by
      have hn : j r ≠ v := fun h1 => hi (((mem_filter.mp hv).2.symm.trans
        (congrArg π h1.symm)).trans (hj r))
      rw [e];simp [β,hn])
    _ = w i := by
      unfold g
      rw [sum_comm]
      simp [U,hj]
end OddBoundary

open Finset
namespace OddBoundary
variable {m : ℕ}
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V)
theorem density (hm : 3 ≤ m) (odd : Odd m) (conn : TwoTrees19.GroupFlow t h (ZMod m))
    (p : ℕ) (π : V → Fin p) (hp : 2 ≤ p) (hπ : Function.Surjective π) :
    (m-1)*(p-1) ≤ (m-2)*(univ.filter (fun e => π (t e) ≠ π (h e))).card := by
  haveI : NeZero m := ⟨by omega⟩
  let r : Fin p := ⟨0,by omega⟩
  let a := π ∘ t
  let b := π ∘ h
  let D : Fin p → E → ZMod m := fun i e => if a e = b e then 0 else
     if a e = i ∨ b e = i then ↑(m-2 : ℕ) else 0
  obtain ⟨f,hf,hbd⟩ := realizeClass t h π hπ r (fun i => 2 * ((m-1 : ℕ) : ZMod m) - ∑ e, D i e) conn
  choose x hx hfx using fun e => rep hm odd (f e) (hf e)
  let C (i : Fin p) (e : E) := if a e = b e then 0 else
     (if a e = i then x e else 0) + (if b e = i then m - 2 - x e else 0)
  have eq (i : Fin p) (e : E) :
      (if π (t e) = i then f e else 0) - (if π (h e) = i then f e else 0) =
        2 * (C i e : ZMod m) - D i e := by
    change (if a e = i then f e else 0) - (if b e = i then f e else 0) = _
    by_cases hab : a e = b e
    · simp [C,D,hab]
    by_cases ha : a e = i <;> by_cases hb : b e = i
    · exact (hab (ha.trans hb.symm)).elim
    all_goals simp only [D,C,if_neg hab] <;> simp [ha,hb,hfx,Nat.cast_sub (hx e)] <;> ring
  have low (i : Fin p) (hi : i ∈ univ.erase r) : m-1 ≤ ∑ e, C i e := by
    have he := hbd i (mem_erase.mp hi).1
    simp_rw [eq] at he
    rw [sum_sub_distrib,← mul_sum,sub_left_inj,← Nat.cast_sum] at he
    have hv := congrArg ZMod.val ((double_unit odd).mul_left_cancel he)
    rw [ZMod.val_cast_of_lt (by omega : m-1 < m),ZMod.val_natCast] at hv
    rw [← hv]; exact Nat.mod_le _ _
  have csum (e : E) : ∑ i, C i e = if a e ≠ b e then m-2 else 0 := by
    by_cases h : a e = b e
    · simp [C,h]
    · simp [C,h,sum_add_distrib,Nat.add_sub_of_le (hx e)]
  calc
    _ = ∑ _i ∈ univ.erase r, (m-1) := by simp [card_erase_of_mem, Nat.mul_comm]
    _ ≤ ∑ i ∈ univ.erase r, ∑ e, C i e := sum_le_sum low
    _ ≤ ∑ i, ∑ e, C i e := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      rw [sum_comm]
      simp_rw [csum]
      rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
      rfl
end OddBoundary

open Finset OddBoundary ParallelForest TwoTrees19
theorem Conjectures.FiveFlow.Z3MonotonicityAndThickeningDensityBounds : (by
  classical
  let BIA (A : Type) [AddCommGroup A] (V E : Type) [Fintype E] [DecidableEq V]
      (t h : E → V) (f : E → A) (x : V) : A :=
    ∑ e : E, ((if t e = x then f e else (0 : A)) - (if h e = x then f e else (0 : A)))
  let GConn (A : Type) [AddCommGroup A] (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
      (t h : E → V) : Prop :=
    ∀ β : V → A, (∑ v : V, β v) = (0 : A) →
      ∃ f : E → A, (∀ e : E, f e ≠ (0 : A)) ∧ ∀ v : V, BIA A V E t h f v = β v
  let IsSpanningTree (V E : Type) [Fintype V] (t h : E → V) (T : Finset E) : Prop :=
    T.card + 1 = Fintype.card V ∧
    ∀ u v : V, Relation.ReflTransGen
      (fun x y => ∃ e ∈ T, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)) u v
  exact
    (∀ (m : ℕ) (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      3 ≤ m → Odd m →
      (GConn (ZMod m) V E t h ↔
        (∀ β : V → ZMod m, (∑ v : V, β v) = (0 : ZMod m) →
          ∃ f : E × Fin (m - 2) → ZMod m,
            (∀ e : E × Fin (m - 2), f e = (1 : ZMod m) ∨ f e = (-1 : ZMod m)) ∧
            ∀ v : V, BIA (ZMod m) V (E × Fin (m - 2)) (fun e => t e.1) (fun e => h e.1) f v = β v))) ∧
    (∀ (m : ℕ) (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      3 ≤ m → Odd m → GConn (ZMod m) V E t h →
      ∀ (p : ℕ) (π : V → Fin p), 2 ≤ p → Function.Surjective π →
        (m - 1) * (p - 1) ≤
          (m - 2) * ((Finset.univ : Finset E).filter (fun e : E => π (t e) ≠ π (h e))).card) ∧
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty V]
      (t h : E → V),
      GConn (ZMod 3) V E t h →
      (∃ T₁ T₂ : Finset E, Disjoint T₁ T₂ ∧ IsSpanningTree V E t h T₁ ∧ IsSpanningTree V E t h T₂) ∧
      ∀ (A : Type) [Fintype A] [AddCommGroup A], 4 ≤ Fintype.card A → GConn A V E t h) ∧
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      2 ≤ Fintype.card V → 3 * Fintype.card E < 4 * (Fintype.card V - 1) →
      ¬ GConn (ZMod 5) V E t h)) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro m V E _ _ _ _ t h hm odd
    constructor
    · intro g β hz
      exact (thicken t h hm odd β).mp (g β hz)
    · intro g β hz
      exact (thicken t h hm odd β).mpr (g β hz)
  · intro m V E _ _ _ _ t h hm odd g p π hp hπ
    exact density t h hm odd g p π hp hπ
  · intro V E _ _ _ _ _ t h g
    have pp : ParallelForest.split t h := by
      intro p π hp hπ
      simpa using density t h (m:=3) (by decide) ⟨1,rfl⟩ g p π hp hπ
    obtain ⟨S,T,d,s,u⟩ := suf t h pp
    exact ⟨⟨S,T,d,s,u⟩,fun A _ _ hc => nowhere t h d s u A hc⟩
  · intro V E _ _ _ _ t h hv he g
    let π := Fintype.equivFin V
    have z := density t h (m:=5) (by decide) ⟨2,rfl⟩ g _ π hv π.surjective
    have l := card_filter_le univ (fun e => π (t e) ≠ π (h e))
    rw [card_univ] at l
    norm_num at z l
    omega
