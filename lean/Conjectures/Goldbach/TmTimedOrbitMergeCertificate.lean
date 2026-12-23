import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation

namespace OrbitHeight
open Finset Relation
variable {n : ℕ} {X : Type}

def walk (f : X → X) (x : X) (d : ℕ) : X :=
  Nat.rec (motive := fun _ => X) x (fun _ y => f y) d

theorem append (f : X → X) (x : X) (d e : ℕ) :
    walk f x (d + e) = walk f (walk f x d) e := by
  induction e with
  | zero => rfl
  | succ e ih => exact congrArg f ih

def below (t : Fin n → ℕ) (r : ℕ) := (univ.image t).filter (· < r)
def rank (t : Fin n → ℕ) (i : Fin n) := (below t (t i)).card

theorem rank_strict {t : Fin n → ℕ} {i j : Fin n} (h : t i < t j) :
    rank t i < rank t j := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).2 ⟨t i, ?_, ?_⟩
  · intro x hx
    obtain ⟨mem,lt⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,lt.trans h⟩
  · exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,h⟩
  · simp [below]

theorem rank_lt (t : Fin n → ℕ) (i : Fin n) : rank t i < n := by
  have hs : below t (t i) ⊂ univ.image t := by
    refine (ssubset_iff_of_subset (filter_subset ..)).2 ⟨t i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    simp
  exact (card_lt_card hs).trans_le (card_image_le.trans (by simp))

theorem rank_gap (t : Fin n → ℕ) (i j : Fin n) :
    rank t i ≤ rank t j + (t i - t j) := by
  have hs : below t (t i) ⊆ below t (t j) ∪ Ico (t j) (t i) := by
    intro x hx
    obtain ⟨mem,lt⟩ := mem_filter.mp hx
    rcases lt_or_ge x (t j) with h | h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem,h⟩))
    · exact mem_union.mpr (.inr (mem_Ico.mpr ⟨h,lt⟩))
  have h := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Ico] at h
  exact h

theorem along {E : Fin n → Fin n → Prop} {P : Fin n → X}
    (h : ∀ i j, E i j → P i = P j) {i j} (e : EqvGen E i j) : P i = P j := by
  induction e with
  | rel i j hij => exact h i j hij
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih hj => exact ih.trans hj

def link (E : Fin n → Fin n → Prop) (h : Fin n → ℕ) (r : ℕ) (i j : Fin n) :=
  r = 0 ∨ E i j ∧ r ≤ h i ∧ r ≤ h j

def node (E : Fin n → Fin n → Prop) (h : Fin n → ℕ) (i : Fin n) (r : ℕ) :
    ℕ × (Fin n → Prop) := (r, EqvGen (link E h r) i)

def lower (E : Fin n → Fin n → Prop) (h : Fin n → ℕ)
    (s : ℕ × (Fin n → Prop)) : ℕ × (Fin n → Prop) :=
  (s.1 - 1, fun y => ∃ x, s.2 x ∧ EqvGen (link E h (s.1 - 1)) x y)

theorem lower_node (E : Fin n → Fin n → Prop) (h : Fin n → ℕ) (i : Fin n) (r : ℕ) :
    lower E h (node E h i r) = node E h i (r - 1) := by
  apply Prod.ext
  · rfl
  funext y
  apply propext
  constructor
  · rintro ⟨x,hx,hy⟩
    have sub : link E h r ≤ link E h (r-1) := by
      intro a b ab
      rcases ab with eq|ab
      · exact .inl (by omega)
      exact .inr ⟨ab.1, le_trans (Nat.sub_le ..) ab.2.1, le_trans (Nat.sub_le ..) ab.2.2⟩
    exact EqvGen.trans _ x _ (EqvGen.mono sub i x hx) hy
  · intro hy
    exact ⟨i,EqvGen.refl _,hy⟩

theorem descend (E : Fin n → Fin n → Prop) (h : Fin n → ℕ) (i : Fin n) (r d : ℕ) :
    walk (lower E h) (node E h i r) d = node E h i (r - d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change lower E h (walk _ _ d) = _
    rw [ih,lower_node,Nat.sub_sub]

theorem same_node {E : Fin n → Fin n → Prop} {h : Fin n → ℕ} {i j : Fin n} {r : ℕ}
    (e : EqvGen (link E h r) i j) : node E h i r = node E h j r := by
  apply Prod.ext
  · rfl
  funext y
  exact propext ⟨fun a => EqvGen.trans _ i _ (EqvGen.symm _ _ e) a,
    fun a => EqvGen.trans _ j _ e a⟩
end OrbitHeight
open OrbitHeight


theorem Conjectures.Goldbach.TmTimedOrbitMergeCertificate : (by
  exact
    ∀ (n : ℕ) (z : Fin n) (E : Fin n → Fin n → Prop) (B : Fin n → Fin n → ℕ),
      let feasible :=
        ∃ (X : Type) (f : X → X) (a : Fin n → X),
          let go := fun (i : Fin n) (d : ℕ) =>
            Nat.rec (motive := fun _ => X) (a i) (fun _ x => f x) d
          Function.Injective a ∧ f (a z) = a z ∧
          (∀ i : Fin n, ∃ d : ℕ, go i d = a z) ∧
          (∀ i j : Fin n, E i j →
            ∃ d : ℕ, 0 < d ∧ d ≤ B i j ∧ go i d = a j ∧
              (∀ t : ℕ, t < d → go i t ≠ a z))
      let cert :=
        ∃ h : Fin n → ℕ,
          h z = 0 ∧ (∀ i : Fin n, h i = 0 → i = z) ∧
          (∀ i : Fin n, h i < n) ∧
          (∀ i j : Fin n, E i j → h j < h i ∧ h i ≤ h j + B i j) ∧
          (∀ i j : Fin n, h i = h j →
            Relation.EqvGen (fun u v : Fin n => E u v ∧ h i ≤ h u ∧ h i ≤ h v) i j →
            i = j)
      (feasible ↔ cert)) := by
  classical
  intro n z E B
  constructor
  · rintro ⟨X,f,a,inj,_,reaches,edges⟩
    change ∀ i, ∃ d, walk f (a i) d = a z at reaches
    let t (i : Fin n) := Nat.find (reaches i)
    have hit (i) : walk f (a i) (t i) = a z := Nat.find_spec (reaches i)
    have least (i d) (hd : walk f (a i) d = a z) : t i ≤ d := Nat.find_min' (reaches i) hd
    have tz : t z = 0 := Nat.eq_zero_of_le_zero (least z 0 rfl)
    have times (i j) (e : E i j) :
        ∃ d, 0 < d ∧ d ≤ B i j ∧ walk f (a i) d = a j ∧ t i = d + t j := by
      obtain ⟨d,pos,bd,eq,early⟩ := edges i j e
      change walk f (a i) d = a j at eq
      have dl : d ≤ t i := le_of_not_gt fun lt => early (t i) lt (hit i)
      have up : t i ≤ d + t j := least i _ (by rw [append,eq,hit])
      have lo : t j ≤ t i - d := least j _ (by rw [← eq,← append,Nat.add_sub_of_le dl,hit])
      exact ⟨d,pos,bd,eq,by omega⟩
    refine ⟨rank t,?_,?_,rank_lt t,?_,?_⟩
    · simp [rank,below,tz]
    · intro i hi
      have e : t i = 0 := by
        by_contra hn
        have := rank_strict (show t z < t i by omega)
        omega
      apply inj
      have v := hit i
      rw [e] at v
      exact v
    · intro i j e
      obtain ⟨d,pos,bd,_,eq⟩ := times i j e
      exact ⟨rank_strict (show t j < t i by omega), (rank_gap t i j).trans (by omega)⟩
    · intro i j eq path
      have lift (u v) (le : rank t u ≤ rank t v) : t u ≤ t v :=
        le_of_not_gt fun lt => (not_lt_of_ge le) (rank_strict lt)
      have ti : t i = t j := le_antisymm (lift i j eq.le) (lift j i eq.ge)
      let P := fun u => walk f (a u) (t u - t i)
      have he : P i = P j := by
        refine along ?_ path
        rintro u v ⟨e,_,hv⟩
        obtain ⟨d,_,_,atv,td⟩ := times u v e
        have le := lift i v hv
        dsimp [P]
        rw [show t u - t i = d + (t v - t i) by omega,append,atv]
      apply inj
      dsimp [P] at he
      rw [ti,Nat.sub_self] at he
      exact he
  · rintro ⟨h,hz,unique,_,dist,separate⟩
    let a := fun i => node E h i (h i)
    refine ⟨ℕ × (Fin n → Prop),lower E h,a,?_,?_,?_,?_⟩
    · intro i j e
      have hi : h i = h j := congrArg Prod.fst e
      by_cases h0 : h i = 0
      · exact (unique i h0).trans (unique j (hi.symm.trans h0)).symm
      apply separate i j hi
      have path : Relation.EqvGen (link E h (h i)) i j := by
        change (a i).2 j
        rw [e]
        exact Relation.EqvGen.refl j
      apply Relation.EqvGen.mono _ i j path
      intro u v l
      exact l.resolve_left h0
    · dsimp [a]
      rw [lower_node,hz]
    · intro i
      refine ⟨h i,?_⟩
      change walk (lower E h) (node E h i (h i)) (h i) = node E h z (h z)
      rw [descend,Nat.sub_self,hz]
      exact same_node (Relation.EqvGen.rel i z (.inl rfl))
    · intro i j e
      obtain ⟨lt,bd⟩ := dist i j e
      refine ⟨h i - h j,by omega,by omega,?_,?_⟩
      · change walk (lower E h) (node E h i (h i)) _ = node E h j (h j)
        rw [descend,Nat.sub_sub_self lt.le]
        exact same_node (Relation.EqvGen.rel i j (.inr ⟨e,lt.le,le_rfl⟩))
      · intro r hr he
        change walk (lower E h) (node E h i (h i)) r = node E h z (h z) at he
        rw [descend] at he
        have eq : h i - r = h z := congrArg Prod.fst he
        omega
