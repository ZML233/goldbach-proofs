import Conjectures.AbelianCayleyHamilton.SixRegularOddOrder.Horizontal

section

namespace HamSix.Tree
open Equiv Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {m n : ℕ} [NeZero m] {A Q : Type} [AddCommGroup A]
    {a : A} {π : A → Q} {B C : Perm A}
    {L : Board a π B n m} {R : Board a π C n m} {D E : Cuts n m}
    {f : A → ℤ}

def jump (a : A) (f : A → ℤ) (x : A) : ℤ := f (x+a) - f x

structure Rule (D : Cuts n m) (L : Board a π B n m) (f : A → ℤ) : Prop where
  lo : ∀ x, D.atPoint L x → f x = f (B x)
  hi : ∀ x, D.atPoint L x → f (x+a) = f (B x+a)
  sep : ∀ x, D.atPoint L x → ¬ D.atPoint L (B x)

structure Pair (D E : Cuts n m) (L : Board a π B n m) (R : Board a π C n m)
    (f : A → ℤ) : Prop where
  size : n = D.u.length + E.u.length + 5
  linked : Linked D E L R
  sparse : SparseMeet L R
  apart : Apart D E L R
  left : Rule D L f
  right : Rule E R f
  free : ∀ x, ¬ D.hit L x → ¬ E.hit R x → jump a f x = 0

lemma Rule.joint (h : Rule D L f) {x : A} (hx : D.atPoint L x) :
    jump a f x = jump a f (B x) := by
  rw [jump,jump,h.hi x hx,h.lo x hx]

lemma Pair.swap (h : Pair D E L R f) : Pair E D R L f where
  size := by have := h.size; omega
  linked g i j := h.linked g j i
  sparse x y i j k l := h.sparse x y j i l k
  apart x i j := h.apart x j i
  left := h.right
  right := h.left
  free x i j := h.free x j i

abbrev Ind (D : Cuts n m) := Fin D.u.length ⊕ Bool

def idx (D : Cuts n m) : Ind D → ℕ
  | .inl k => D.u.get k
  | .inr false => n-2
  | .inr true => n-1

lemma tree_index {i : ℕ} (h : D.treeEdge i) : ∃ e : Ind D, idx D e = i := by
  rcases h with h|h|h
  · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨.inl j,rfl⟩
  · exact ⟨.inr false, by simp [idx]; omega⟩
  · exact ⟨.inr true, by simp [idx]; omega⟩

lemma mark_index {i : ℕ} {j : Fin m} (h : D.mark i j) : D.treeEdge i := by
  rcases h with ⟨k,hk,rfl,_⟩|⟨hi,_⟩|⟨hi,_⟩
  · exact Or.inl (List.getElem_mem _)
  · exact Or.inr (.inl hi)
  · exact Or.inr (.inr hi)

def source (D E : Cuts n m) (L : Board a π B n m) (R : Board a π C n m)
    (j : ℕ) : Ind D ⊕ Ind E → Q
  | .inl e => L.col (idx D e+j)
  | .inr e => R.col (idx E e+j)

variable [Fintype Q]

lemma Pair.weights (h : Pair D E L R f) (hq : n = Fintype.card Q) (i : ℕ) :
    ∃ g : Q → ℚ,
      (∀ j, D.treeEdge j → g (L.col j) + g (L.col (j+1)) = if j=i then 1 else 0) ∧
      (∀ j, E.treeEdge j → g (R.col j) + g (R.col (j+1)) = 0) := by
  have sz : Fintype.card (Ind D ⊕ Ind E) + 1 = Fintype.card Q := by
    simp only [Ind,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    have := h.size
    omega
  have conn : ∀ g : Q → ℤ,
      (∀ e, g (source D E L R 0 e) = g (source D E L R 1 e)) → ∀ x y, g x = g y := by
    intro g e
    apply h.linked
    · intro j hj
      obtain ⟨z,rfl⟩ := tree_index hj
      exact e (.inl z)
    · intro j hj
      obtain ⟨z,rfl⟩ := tree_index hj
      exact e (.inr z)
  obtain ⟨g,hg⟩ := HamOdd.unsigned (L.col 0) _ _ sz conn
    (Sum.elim (fun e => if idx D e=i then 1 else 0) (fun _ => 0))
  refine ⟨g,?_,?_⟩
  · intro j hj
    obtain ⟨z,rfl⟩ := tree_index hj
    exact hg (.inl z)
  · intro j hj
    obtain ⟨z,rfl⟩ := tree_index hj
    exact hg (.inr z)

def pulse (D : Cuts n m) (L : Board a π B n m) (f : A → ℤ) (g : A → ℚ) (x : A) :=
  if D.atPoint L x then g x * (jump a f x : ℚ) else 0

omit [Fintype Q] in
lemma Rule.both (h : Rule D L f) (g : A → ℚ) (x : A) :
    pulse D L f g x + pulse D L f (g ∘ B) (B⁻¹ x) =
      if D.hit L x then g x * (jump a f x : ℚ) else 0 := by
  by_cases hx : D.atPoint L x
  · have hh : D.hit L x := (Cuts.hit_iff L D x).mpr (.inl hx)
    have nx : ¬D.atPoint L (B⁻¹ x) := by
      intro h'
      exact h.sep _ h' (by simpa)
    simp only [pulse,ite_eq_left hx,ite_eq_left hh,ite_eq_right nx,add_zero]
  by_cases nx : D.atPoint L (B⁻¹ x)
  · have hh : D.hit L x := (Cuts.hit_iff L D x).mpr (.inr nx)
    simp only [pulse,ite_eq_right hx,ite_eq_left hh,ite_eq_left nx,zero_add,h.joint nx]
    simp
  have hh : ¬D.hit L x := fun e => ((Cuts.hit_iff L D x).mp e).elim hx nx
  simp only [pulse,ite_eq_right hx,ite_eq_right nx,ite_eq_right hh,add_zero]

variable [Fintype A]

def flux (D : Cuts n m) (L : Board a π B n m) (f : A → ℤ) (g : Q → ℚ) : ℚ :=
  ∑ x : A, if D.atPoint L x then
    (g (π x)+g (π (B x))) * (jump a f x : ℚ) else 0

omit [Fintype Q] in
lemma Rule.flux_eq (h : Rule D L f) (g : Q → ℚ) :
    flux D L f g =
      ∑ x : A, if D.hit L x then g (π x) * (jump a f x : ℚ) else 0 := by
  have eq : flux D L f g = (∑ x, pulse D L f (g ∘ π) x) +
      ∑ x, pulse D L f ((g ∘ π) ∘ B) x := by
    rw [flux,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases e : D.atPoint L x <;> simp [pulse,e,add_mul]
  rw [eq,← Equiv.sum_comp (B⁻¹) (pulse D L f ((g ∘ π) ∘ B)),←sum_add_distrib]
  exact sum_congr rfl (fun x _ => h.both (g ∘ π) x)

omit [Fintype Q] in
lemma Pair.balance (h : Pair D E L R f) (g : Q → ℚ) :
    flux D L f g + flux E R f g = 0 := by
  let F := fun x => g (π x) * (f x : ℚ)
  have eq : (∑ x, (F (x+a)-F x)) = 0 := by
    rw [sum_sub_distrib,sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight a) F
  rw [h.left.flux_eq,h.right.flux_eq,←sum_add_distrib]
  refine Eq.trans ?_ eq
  apply sum_congr rfl
  intro x _
  have j : F (x+a) - F x = g (π x) * (jump a f x : ℚ) := by
    simp [F,L.col_step,jump,mul_sub]
  rw [j]
  by_cases hx : D.hit L x
  · simp [hx,h.apart x hx]
  by_cases hy : E.hit R x
  · simp [hx,hy]
  simp [hx,hy,h.free x hx hy]

lemma Pair.rows (h : Pair D E L R f) (hq : n = Fintype.card Q) (i : ℕ) :
    ∑ j ∈ Finset.univ.filter (D.mark i), jump a f (L.pos i j) = 0 := by
  obtain ⟨g,dl,er⟩ := h.weights hq i
  have zr : flux E R f g = 0 := by
    apply sum_eq_zero
    intro x _
    split
    next he =>
      obtain ⟨j,k,hk,rfl⟩ := he
      rw [R.along,R.proj,R.proj,er j (mark_index hk),zero_mul]
    rfl
  have zl := h.balance g
  rw [zr,add_zero] at zl
  let H (x : A) := ∃ j, D.mark i j ∧ L.pos i j = x
  have hl : flux D L f g = ∑ x ∈ Finset.univ.filter H, (jump a f x : ℚ) := by
    rw [flux,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : D.atPoint L x
    · obtain ⟨r,j,hj,rfl⟩ := hx
      rw [ite_eq_left (show D.atPoint L (L.pos r j) from ⟨r,j,hj,rfl⟩),
        L.along,L.proj,L.proj,dl r (mark_index hj)]
      by_cases ri : r=i
      · subst r
        rw [ite_eq_left rfl, ite_eq_left (show H _ from ⟨j,hj,rfl⟩),one_mul]
      have hn : ¬H (L.pos r j) := by
        rintro ⟨k,hk,e⟩
        exact ri (L.exact (Cuts.lt hk) (Cuts.lt hj) e).1.symm
      rw [ite_eq_right ri,ite_eq_right hn,zero_mul]
    have hn : ¬H x := by
      rintro ⟨j,hj,e⟩
      exact hx ⟨i,j,hj,e⟩
    rw [ite_eq_right hx,ite_eq_right hn]
  have hi : (∑ j ∈ Finset.univ.filter (D.mark i), (jump a f (L.pos i j) : ℚ)) =
      ∑ x ∈ Finset.univ.filter H, (jump a f x : ℚ) := by
    apply sum_bij (fun j _ => L.pos i j)
    · exact fun j hj => mem_filter.mpr ⟨mem_univ _, j, (mem_filter.mp hj).2,rfl⟩
    · exact fun _ _ _ _ e => L.rows _ e
    · intro x hx
      obtain ⟨j,hj,e⟩ := (mem_filter.mp hx).2
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,e⟩
    · intros; rfl
  rw [hl,←hi,←Int.cast_sum] at zl
  exact_mod_cast zl

omit [Fintype Q] [Fintype A] in
lemma pre_unique {i : ℕ} {j k : Fin m} (u : D.pre i j) (v : D.mark i k) : k=j := by
  have lt := Cuts.pre_lt u
  rcases v with v|h|h
  · obtain ⟨t,ht,et,rfl⟩ := u
    obtain ⟨r,hr,er,rfl⟩ := v
    have nd : D.u.Nodup := D.sorted.imp (fun e => Nat.ne_of_lt e)
    have eq : r=t := nd.getElem_inj_iff.mp (er.trans et.symm)
    subst r
    rfl
  · omega
  · omega

lemma Pair.pre_zero (h : Pair D E L R f) (hq : n = Fintype.card Q) {i : ℕ} {j : Fin m}
    (u : D.pre i j) : jump a f (L.pos i j) = 0 := by
  have eq := h.rows hq i
  rw [sum_eq_single j] at eq
  · exact eq
  · exact fun k hk ne => (ne (pre_unique u (mem_filter.mp hk).2)).elim
  · exact fun h => (h (mem_filter.mpr ⟨mem_univ _,Or.inl u⟩)).elim

end
end HamSix.Tree

end

section

namespace HamSix.Tree
open Equiv Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {m n i k : ℕ} [NeZero m] {A Q : Type} [AddCommGroup A]
    {a : A} {π : A → Q} {B C : Perm A}
    {L : Board a π B n m} {R : Board a π C n m} {D E : Cuts n m}
    {f : A → ℤ} {j r : Fin m} {x : A}

def Fan (n i : ℕ) : Prop := i+2=n ∨ i+1=n

def opposite (n i : ℕ) := if i+2=n then n else n-2

def Touch (D : Cuts n m) (L : Board a π B n m) (i : ℕ) (x : A) :=
  Fan n i ∧ ∃ j, D.mark i j ∧ (L.pos i j = x ∨ L.pos (i+1) j = x)

lemma Rule.low (h : Rule D L f) (u : D.mark i j) :
    f (L.pos i j) = f (L.pos (i+1) j) := by
  rw [←L.along]
  exact h.lo _ ⟨i,j,u,rfl⟩

lemma Rule.high (h : Rule D L f) (u : D.mark i j) :
    f (L.pos i (j+1)) = f (L.pos (i+1) (j+1)) := by
  rw [←L.up,←L.up,←L.along]
  exact h.hi _ ⟨i,j,u,rfl⟩

lemma Rule.flat (h : Rule D L f) (h1 : 0 < j.val) (h2 : j.val+1 < D.d) :
    f (L.pos (n-2) j) = f (L.pos (n-1) j) ∧
    f (L.pos (n-1) j) = f (L.pos n j) := by
  have := L.three
  have e1 : n-2+1=n-1 := by omega
  have e2 : n-1+1=n := by omega
  have j0 : j ≠ 0 := by intro e; subst j; simp at h1
  have v := Fin.val_sub_one_of_ne_zero j0
  by_cases hj : Even j.val
  · have l : D.mark (n-2) j := Or.inr (.inl ⟨by omega,h2,hj⟩)
    have r : D.mark (n-1) (j-1) := by
      rw [Nat.even_iff] at hj
      exact Or.inr (.inr ⟨e2,by omega, Nat.odd_iff.mpr (by omega)⟩)
    simpa only [e1,e2,sub_add_cancel] using And.intro (h.low l) (h.high r)
  · rw [Nat.even_iff] at hj
    have l : D.mark (n-2) (j-1) :=
      Or.inr (.inl ⟨by omega,by omega,Nat.even_iff.mpr (by omega)⟩)
    have r : D.mark (n-1) j := Or.inr (.inr ⟨e2,h2,Nat.odd_iff.mpr (by omega)⟩)
    simpa only [e1,e2,sub_add_cancel] using And.intro (h.high l) (h.low r)

lemma Rule.middle (h : Rule D L f) (hi : Fan n i) (h1 : 0 < j.val) (h2 : j.val+2 < D.d) :
    jump a f (L.pos i j) = jump a f (L.pos (opposite n i) j) := by
  have := L.width
  have := D.dmax
  have v : (j+1).val = j.val+1 := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < m by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨e1,e2⟩ := h.flat h1 (by omega)
  obtain ⟨e3,e4⟩ := h.flat (j:=j+1) (by omega) (by omega)
  rw [jump,jump,L.up,L.up,opposite]
  rcases hi with hi|hi
  · rw [ite_eq_left hi,show i=n-2 by omega,e1,e2,e3,e4]
  · rw [ite_eq_right (show i+2 ≠ n by omega),show i=n-1 by omega,e1,e3]

lemma fan_mark (hi : Fan n i) (u : D.mark i j) :
    j.val+1 < D.d ∧ ((i+2=n ∧ j.val % 2=0) ∨ (i+1=n ∧ j.val % 2=1)) := by
  rcases u with u|⟨e,v,p⟩|⟨e,v,p⟩
  · have := Cuts.pre_lt u
    unfold Fan at hi
    omega
  · exact ⟨v,Or.inl ⟨e,Nat.even_iff.mp p⟩⟩
  · exact ⟨v,Or.inr ⟨e,Nat.odd_iff.mp p⟩⟩

lemma fan_end (hi : Fan n i) (u : D.mark i j) (w : D.mark i r)
    (h1 : ¬(0 < j.val ∧ j.val+2 < D.d)) (h2 : ¬(0 < r.val ∧ r.val+2 < D.d)) :
    r=j := by
  have hj := fan_mark hi u
  have hr := fan_mark hi w
  have := Nat.odd_iff.mp D.odd
  apply Fin.ext
  omega

lemma triple_inj (L : Board a π B n m) (hi : n-2 ≤ i ∧ i ≤ n) (hk : n-2 ≤ k ∧ k ≤ n)
    (e : L.col i = L.col k) : i=k := by
  have := L.three
  by_cases a : i=n
  · subst i
    by_cases b : k=n
    · exact b.symm
    rw [L.same] at e
    have := L.inj 0 k (by omega) (by omega) e
    omega
  by_cases b : k=n
  · subst k
    rw [L.same] at e
    have := L.inj i 0 (by omega) (by omega) e
    omega
  exact L.inj _ _ (by omega) (by omega) e

lemma opp_three (L : Board a π B n m) (i : ℕ) : Triple L (L.col (opposite n i)) := by
  unfold opposite
  split
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl

lemma Touch.point (t : Touch D L i x) :
    ∃ k j, (k=i ∨ k=i+1) ∧ D.mark i j ∧ L.pos k j = x := by
  obtain ⟨hi,j,hj,e|e⟩ := t
  · exact ⟨i,j,Or.inl rfl,hj,e⟩
  · exact ⟨i+1,j,Or.inr rfl,hj,e⟩

lemma Touch.col (t : Touch D L i x) :
    Triple L (π x) ∧ π x ≠ L.col (opposite n i) := by
  have hi := t.1
  unfold Fan at hi
  obtain ⟨k,j,hk,hj,rfl⟩ := t.point
  have := L.three
  rw [L.proj]
  constructor
  · rcases (show k=n-2 ∨ k=n-1 ∨ k=n by omega) with e|e|e
    · exact .inl (congrArg _ e)
    · exact .inr (.inl (congrArg _ e))
    · exact .inr (.inr (congrArg _ e))
  intro e
  have eq := triple_inj L (i:=k) (k:=opposite n i) (by omega) (by unfold opposite; split <;> omega) e
  unfold opposite at eq
  split at eq <;> omega

lemma opposite_clear (hi : Fan n i) (u : D.mark i j) :
    ¬ Touch D L k (L.pos (opposite n i) j) := by
  intro t
  have hk := t.1
  obtain ⟨s,r,hs,hr,e⟩ := t.point
  have hs' : n-2 ≤ s ∧ s ≤ n := by unfold Fan at hk; omega
  have hz : s = opposite n i := triple_inj L hs' (by unfold opposite; split <;> omega)
    (by rw [←L.proj s r,e,L.proj])
  subst s
  have he := L.rows _ e
  subst r
  have hu := fan_mark hi u
  have hw := fan_mark hk hr
  have := L.three
  unfold opposite at hs
  split at hs <;> omega

end
end HamSix.Tree

end

section

namespace HamSix
namespace Tree
open Equiv Finset
open scoped Fin.CommRing
noncomputable section
open Classical
variable {m n i k : ℕ} [NeZero m] {A Q : Type} [AddCommGroup A]
    {a : A} {π : A → Q} {B C : Perm A}
    {L : Board a π B n m} {R : Board a π C n m} {D E : Cuts n m}
    {f : A → ℤ} {j r : Fin m} {x : A}

lemma Rule.jump_eq (h : Rule D L f) (u : D.mark i j)
    (e : L.pos i j = x ∨ L.pos (i+1) j = x) :
    jump a f (L.pos i j) = jump a f x := by
  rcases e with rfl|rfl
  · rfl
  rw [←L.along]
  exact h.joint ⟨i,j,u,rfl⟩

variable [Fintype A] [Fintype Q]

lemma Pair.reason_left (h : Pair D E L R f) (hq : n = Fintype.card Q)
    (hx : jump a f x ≠ 0) (e : D.hit L x) : ∃ i, Touch D L i x := by
  obtain ⟨i,j,u,e⟩ := e
  by_cases t : D.pre i j
  · exact (hx ((h.left.jump_eq u e).symm.trans (h.pre_zero hq t))).elim
  refine ⟨i,?_,j,u,e⟩
  rcases u with u|u|u
  · exact (t u).elim
  · exact Or.inl u.1
  · exact Or.inr u.1

lemma Pair.reason (h : Pair D E L R f) (hq : n = Fintype.card Q)
    (hx : jump a f x ≠ 0) : (∃ i, Touch D L i x) ∨ ∃ k, Touch E R k x := by
  by_cases e : D.hit L x
  · exact Or.inl (h.reason_left hq hx e)
  by_cases d : E.hit R x
  · exact Or.inr (h.swap.reason_left hq hx d)
  exact (hx (h.free _ e d)).elim

lemma Pair.fan_zero (h : Pair D E L R f) (hq : n = Fintype.card Q)
    (hi : Fan n i)
    (clear : ∀ y, π y = L.col (opposite n i) → ∀ k, Touch E R k y → jump a f y = 0)
    (u : D.mark i j) : jump a f (L.pos i j) = 0 := by
  have inner : ∀ r, D.mark i r → (0 < r.val ∧ r.val+2 < D.d) →
      jump a f (L.pos i r) = 0 := by
    intro r hr mid
    rw [h.left.middle hi mid.1 mid.2]
    by_contra hne
    rcases h.reason hq hne with ⟨k,t⟩|⟨k,t⟩
    · exact opposite_clear hi hr t
    · exact hne (clear _ (L.proj _ _) k t)
  by_cases hj : 0 < j.val ∧ j.val+2 < D.d
  · exact inner j u hj
  have eq := h.rows hq i
  rw [sum_eq_single j] at eq
  · exact eq
  · intro r hr ne
    have w := (mem_filter.mp hr).2
    exact inner r w (by by_contra hn; exact ne (fan_end hi u w hj hn))
  · exact fun h => (h (mem_filter.mpr ⟨mem_univ _,u⟩)).elim

lemma Pair.touch_zero (h : Pair D E L R f) (hq : n = Fintype.card Q) (t : Touch D L i x)
    (clear : ∀ y, π y = L.col (opposite n i) → ∀ k, Touch E R k y → jump a f y = 0) :
    jump a f x = 0 := by
  obtain ⟨hi,j,hj,e⟩ := t
  exact (h.left.jump_eq hj e).symm.trans (h.fan_zero hq hi clear hj)

lemma Pair.vanish (h : Pair D E L R f) (hq : n = Fintype.card Q) (t : Touch D L i x) :
    jump a f x = 0 := by
  apply h.touch_zero hq t
  intro y ey k tk
  apply h.swap.touch_zero hq tk
  intro z ez l tl
  have e := h.sparse (π y) (π z) (by rw [ey]; exact opp_three L i) tk.col.1 tl.col.1
    (by rw [ez]; exact opp_three R k)
  exact (tk.col.2 (e.trans ez)).elim

lemma Pair.zero (h : Pair D E L R f) (hq : n = Fintype.card Q) (x : A) :
    jump a f x = 0 := by
  by_contra hx
  rcases h.reason hq hx with ⟨i,t⟩|⟨i,t⟩
  · exact hx (h.vanish hq t)
  · exact hx (h.swap.vanish hq t)

lemma Pair.fiber (h : Pair D E L R f) (hq : n = Fintype.card Q)
    {x y : A} (eq : π x = π y) : f x = f y := by
  have step : ∀ z, f (z+a) = f z := fun z => sub_eq_zero.mp (h.zero hq z)
  have prev : ∀ z, f (z-a) = f z := by
    intro z
    simpa only [sub_add_cancel] using (step (z-a)).symm
  have many : ∀ t : ℤ, f (x+t • a) = f x := by
    intro t
    induction t using Int.induction_on with
    | zero => simp
    | succ i ih => rw [add_smul,one_smul,←add_assoc,step,ih]
    | pred i ih => rw [sub_smul,one_smul,←add_sub_assoc,prev,ih]
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((L.fibers _ _).mp eq)
  simpa only [hk,add_sub_cancel] using (many k).symm

omit [Fintype A] [Fintype Q] in
lemma exists_mark (w : D.treeEdge i) : ∃ j, D.mark i j := by
  have := D.dmin
  have := D.dmax
  rcases w with w|w|w
  · obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp w
    exact ⟨_,Or.inl ⟨k,hk,e,rfl⟩⟩
  · exact ⟨0,Or.inr (.inl ⟨w,by simp; omega,by simp⟩)⟩
  · have e : (1 : Fin m).val = 1 := by
      rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    exact ⟨1,Or.inr (.inr ⟨w,by omega,by rw [e]; exact odd_one⟩)⟩

omit [Fintype A] [Fintype Q] in
lemma Rule.agree (h : Rule D L f) {g : Q → ℤ} (hg : ∀ x, g (π x) = f x)
    (i) (w : D.treeEdge i) : g (L.col i) = g (L.col (i+1)) := by
  obtain ⟨j,hj⟩ := exists_mark w
  rw [←L.proj i j,←L.proj (i+1) j,hg,hg]
  exact h.low hj

lemma Pair.constant (h : Pair D E L R f) (hq : n = Fintype.card Q) (x y : A) : f x = f y := by
  let g : Q → ℤ := fun q => if e : ∃ x, π x=q then f (Classical.choose e) else 0
  have hg : ∀ x, g (π x) = f x := by
    intro z
    have e : ∃ x, π x=π z := ⟨z,rfl⟩
    simp only [g,dite_eq_left e]
    exact h.fiber hq (Classical.choose_spec e)
  rw [←hg x,←hg y]
  exact h.linked g (h.left.agree hg) (h.right.agree hg) _ _

end
end Tree

theorem treeGoal : TreeGoal := by
  intro m n hm A Q hA fa fq a π B C D E L R hq hs _fitD _fitE sm ln apart nd ne f free lo hi lo' hi'
  have h : Tree.Pair D E L R f := by
    refine ⟨hs,ln,sm,apart,⟨lo,hi,nd⟩,⟨lo',hi',ne⟩,?_⟩
    intro x hL hR
    rw [Cuts.hit_iff,not_or] at hL hR
    exact sub_eq_zero.mpr (free _ hL.1 hL.2 hR.1 hR.2).symm
  exact h.constant hq

end HamSix

end
