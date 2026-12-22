import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Layers

/- Along two disjoint triples, the two exchanged columns alternate at
successive interfaces. At each interior level all three values coincide.
This leaves a precise boundary condition at the top and bottom. -/
namespace SixBridge.Layers
noncomputable section
open Equiv CaySq Finset
variable {X : Type} {m : ℕ}

structure Rail (X : Type) where
  x : X
  u : X
  v : X
  xu : x ≠ u
  xv : x ≠ v
  uv : u ≠ v

namespace Rail
def hit (R : Rail X) (z : X) : Prop := z = R.x ∨ z = R.u ∨ z = R.v
def far (R S : Rail X) : Prop := ∀ z, R.hit z → ¬ S.hit z
def tip (R : Rail X) (i : ℕ) := if Even i then R.u else R.v
def bar (R : Rail X) (i : ℕ) : Tie X := ⟨R.x,R.tip i⟩
def turn (R : Rail X) : Rail X := ⟨R.x,R.v,R.u,R.xv,R.xu,R.uv.symm⟩
def dir (R : Rail X) (b : Bool) := if b then R.turn else R
lemma tip_ne (R : Rail X) (i : ℕ) : R.x ≠ R.tip i := by
  unfold tip; split; exact R.xu; exact R.xv

lemma tip_flip (R : Rail X) (i : ℕ) : R.tip i ≠ R.tip (i+1) := by
  simp only [tip,Nat.even_iff]
  split_ifs <;> first | exact R.uv | exact R.uv.symm | omega

lemma flip_case (R : Rail X) (i : ℕ) :
    R.tip i = R.u ∧ R.tip (i+1) = R.v ∨ R.tip i = R.v ∧ R.tip (i+1) = R.u := by
  simp only [tip,Nat.even_iff]
  split_ifs <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩ | omega

lemma tip_hit (R : Rail X) (i : ℕ) : R.hit (R.tip i) := by
  unfold tip hit; split <;> simp

lemma bar_hit (R : Rail X) (i : ℕ) (j : Bool) : R.hit ((R.bar i).atEnd j) := by
  cases j
  · exact .inl rfl
  · exact R.tip_hit i

lemma bar_inj (R : Rail X) (i : ℕ) : Function.Injective (R.bar i).atEnd := by
  intro j k h
  cases j <;> cases k
  · rfl
  · exact (R.tip_ne i h).elim
  · exact (R.tip_ne i h.symm).elim
  · rfl

lemma side_ne (R : Rail X) (i : ℕ) : (R.bar i).code ≠ (R.bar (i+1)).code := by
  intro e
  rcases Sym2.eq_iff.mp e with ⟨_,e⟩|⟨e,_⟩
  · exact R.tip_flip i e
  · exact R.tip_ne (i+1) e

lemma far.symm {R S : Rail X} (h : R.far S) : S.far R := fun z hz hr => h z hr hz
lemma far.diff {R S : Rail X} (h : R.far S) (i j : ℕ) :
    (R.bar i).code ≠ (S.bar j).code := by
  intro e
  apply h R.x (.inl rfl)
  rcases Sym2.eq_iff.mp e with ⟨a,_⟩|⟨a,_⟩
  · exact .inl a
  · exact (show R.x = S.tip j from a).symm ▸ S.tip_hit j

lemma hit_dir (R : Rail X) (a : Bool) (z : X) : (R.dir a).hit z ↔ R.hit z := by
  cases a <;> simp [dir,turn,hit,or_comm]

variable {R : Rail X} {F : Board m X → ℤ}

structure Strip (R : Rail X) (F : Board m X → ℤ) : Prop where
  low : ∀ i : Fin m, F (i.castSucc,R.x) = F (i.castSucc,R.tip i.val)
  high : ∀ i : Fin m, F (i.succ,R.x) = F (i.succ,R.tip i.val)
  link : ∀ i : Fin m, F (i.castSucc,R.tip (i.val+1)) = F (i.succ,R.tip (i.val+1))

lemma Strip.entry (S : R.Strip F) (i : Fin m) :
    F (i.castSucc,R.tip (i.val+1)) = F (0,R.v) := by
  obtain ⟨i,h⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    let j : Fin m := ⟨i,by omega⟩
    let k : Fin m := ⟨i+1,h⟩
    have same : R.tip (i+1+1) = R.tip i := by
      simp only [tip,Nat.even_iff,show (i+1+1) % 2 = i % 2 by omega]
    change F (j.succ,R.tip (i+1+1)) = _
    rw [same]
    exact (S.high j).symm.trans ((S.low k).trans ((S.link j).symm.trans (ih j.isLt)))

lemma Strip.path (S : R.Strip F) (i : Fin m) :
    F (i.succ,R.tip (i.val+1)) = F (0,R.v) := (S.link i).symm.trans (S.entry i)

lemma Strip.ends (S : R.Strip F) (hm : 0 < m) :
    F (0,R.x) = F (0,R.u) ∧
    F (Fin.last m,R.x) = F (Fin.last m,R.tip (m-1)) ∧
    F (Fin.last m,R.tip m) = F (0,R.v) := by
  let i : Fin m := ⟨m-1,by omega⟩
  have e : i.succ = Fin.last m := Fin.ext (by simp [i, Nat.sub_add_cancel hm])
  have v : i.val + 1 = m := by simp [i,Nat.sub_add_cancel hm]
  refine ⟨S.low ⟨0,hm⟩,?_,?_⟩
  · rw [← e]; exact S.high i
  · have h := S.path i
    rwa [v,e] at h

lemma Strip.uniform (S : R.Strip F) (hm : 0 < m) (z : ℤ)
    (low : ∀ x, R.hit x → F (0,x) = z)
    (high : ∀ x, R.hit x → F (Fin.last m,x) = z)
    (i : Fin (m+1)) (x : X) (hx : R.hit x) : F (i,x) = z := by
  by_cases h0 : i = 0
  · rw [h0]; exact low x hx
  by_cases ht : i = Fin.last m
  · rw [ht]; exact high x hx
  have hlt : i.val < m := by apply Nat.lt_of_le_of_ne (by omega); intro h; exact ht (Fin.ext h)
  have hi : 0 < i.val := by
    by_contra! h; exact h0 (Fin.ext (by rw [Fin.val_zero];omega))
  let j : Fin m := ⟨i.val-1,by omega⟩
  let k : Fin m := ⟨i.val,hlt⟩
  have e : j.succ = i := Fin.ext (by simp [j,Nat.sub_add_cancel hi])
  have h1 : F (i,R.tip k.val) = z := by
    have a := S.path j
    rw [e,show j.val+1=k.val by simp [j,k,Nat.sub_add_cancel hi]] at a
    exact a.trans (low _ (.inr (.inr rfl)))
  have h2 : F (i,R.x) = z := (S.low k).trans h1
  have h3 : F (i,R.tip (k.val+1)) = z := (S.entry k).trans (low _ (.inr (.inr rfl)))
  rcases hx with rfl|rfl|rfl
  · exact h2
  · rcases R.flip_case k.val with ⟨a,_⟩|⟨_,a⟩
    · rwa [a] at h1
    · rwa [a] at h3
  · rcases R.flip_case k.val with ⟨_,a⟩|⟨a,_⟩
    · rwa [a] at h3
    · rwa [a] at h1

end Rail

structure Climb (m : ℕ) (T : Perm X) (V : Perm (Board m X)) : Prop where
  up : ∀ (i : Fin m) x, V (i.castSucc,x) = (i.succ,x)
  wrap : ∀ x, V (Fin.last m,x) = (0,T x)

def Boundary (T : Perm X) (R S : Rail X) (m : ℕ) : Prop :=
  ∀ lo hi : X → ℤ,
    (∀ x, hi x = lo (T x)) →
    (∀ x, ¬ R.hit x → ¬ S.hit x → lo x = hi x) →
    lo R.x = lo R.u → hi R.x = hi (R.tip (m-1)) → hi (R.tip m) = lo R.v →
    lo S.x = lo S.u → hi S.x = hi (S.tip (m-1)) → hi (S.tip m) = lo S.v →
    ∀ x y, lo x = lo y

def select (R S : Rail X) (swap : Bool) (i : ℕ) (j : Bool) : Rail X :=
  if swap && !decide (Even i) then (if j then R else S) else (if j then S else R)

def cross (R S : Rail X) (swap : Bool) (z : Bool × Fin m) :=
  (sq z.2 ((select R S swap z.2.val z.1).bar z.2.val)).flip

lemma picked (R S : Rail X) (swap : Bool) (i : ℕ) (j : Bool) :
    select R S swap i j = R ∨ select R S swap i j = S := by
  unfold select; split_ifs <;> simp

lemma pick_left (R S : Rail X) (swap : Bool) (i : ℕ) :
    ∃ j, select R S swap i j = R := by
  unfold select; by_cases h : (swap && !decide (Even i)) = true
  · exact ⟨true,by simp [h]⟩
  · exact ⟨false,by simp [h]⟩

lemma pick_right (R S : Rail X) (swap : Bool) (i : ℕ) :
    ∃ j, select R S swap i j = S := by
  unfold select; by_cases h : (swap && !decide (Even i)) = true
  · exact ⟨false,by simp [h]⟩
  · exact ⟨true,by simp [h]⟩

lemma col_eq (i : Fin m) (e : Tie X) (j : Bool) :
    (sq i e).flip.side j = s((i.castSucc,e.atEnd j),(i.succ,e.atEnd j)) := by
  cases j <;> rfl

lemma col_match {i j : Fin m} {x y : X}
    (h : s((i.castSucc,x),(i.succ,x)) = s((j.castSucc,y),(j.succ,y))) : i = j ∧ x = y := by
  simp only [Sym2.eq_iff,Prod.mk.injEq] at h
  rcases h with ⟨⟨e,a⟩,_⟩|⟨⟨e,_⟩,f,_⟩
  · exact ⟨Fin.ext (congrArg (@Fin.val (m+1)) e),a⟩
  · have := congrArg Fin.val e
    have := congrArg Fin.val f
    simp at *
    omega

end
end SixBridge.Layers
