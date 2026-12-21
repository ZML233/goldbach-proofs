import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Vertical

namespace EvenLift
open Finset Equiv HamDecomp

variable {A Q I E : Type} {w : ℕ} [NeZero w]
  {v : Perm A} {π : A → Q} {r : I → Perm A}

structure Weave (v : Perm A) (π : A → Q) (tour : I → Perm A) (E : Type)
    (w : ℕ) [NeZero w] extends Board v π E w where
  hue : E → I
  across : ∀ e j, tour (hue e) (left e j) = right e j
  columns : ∀ a b, hue a = hue b → l a = l b → a = b
  index : ∀ e, Function.Injective (left e)
  sparse : ∀ e j, useL e j → ¬ useL e (j+1)
  full : ∀ e, cap e → ∀ j, useL e j ↔ ¬ useL e (j+1)

namespace Weave
variable (D : Weave v π r E w)

def outL (i : I) (x : A) := ∃ e j, D.hue e = i ∧ D.left e j = x ∧ D.useL e j
def outR (i : I) (x : A) := ∃ e j, D.hue e = i ∧ D.right e j = x ∧ D.useR e j
def take (i : I) (x : A) := D.outL i x ∨ D.outR i x
def hit (e : E) (j : Fin w) := D.useL e j ∨ D.useL e (j-1)
def cut (i : I) (x : A) := ∃ e j, D.hue e = i ∧ D.left e j = x ∧ D.hit e j

lemma hitCap (e) (c : D.cap e) (j) : D.hit e j := by
  unfold hit
  rw [D.full e c (j-1),sub_add_cancel]
  exact em _

lemma hitR (e) (j) : D.hit e j ↔ D.useR e j ∨ D.useR e (j-1) := by
  by_cases c : D.cap e
  · have s : D.useL e (j-1) ↔ ¬ D.useL e j := by simpa using D.full e c (j-1)
    simp [D.hitCap e c,D.types,c,s]; tauto
  · simp [hit,D.types,c]

lemma sparseR (e j) (h : D.useR e j) : ¬D.useR e (j+1) := by
  by_cases c : D.cap e
  · simp only [D.types,c,ite_true] at h ⊢
    exact not_not.mpr (by by_contra k; exact h ((D.full e c j).mpr k))
  · simp only [D.types,c,ite_false] at *
    exact D.sparse _ _ h

lemma same {a b j k} (col : D.hue a = D.hue b) (eq : D.left a j = D.left b k) :
    a = b ∧ j = k := by
  have hc := congrArg π eq
  rw [D.leftCol,D.leftCol] at hc
  obtain rfl := D.columns a b col hc
  exact ⟨rfl,D.index a eq⟩

lemma sameR {a b j k} (col : D.hue a = D.hue b) (eq : D.right a j = D.right b k) :
    a = b ∧ j = k := by
  rw [← D.across,← D.across,col] at eq
  exact D.same col ((r _).injective eq)

lemma disjoint (ha : D.Apart) (i j x) (h : D.outL i x) (k : D.outR j x) : False := by
  obtain ⟨a,t,_,u,hu⟩ := h
  obtain ⟨b,s,_,z,hz⟩ := k
  have eq : (a,t,false) = (b,s,true) :=
    ha (show D.toBoard.used (a,t,false) from hu)
      (show D.toBoard.used (b,s,true) from hz) (u.trans z.symm)
  simp at eq

lemma own (ha : D.Apart) (i j x) (h : D.take i x) (k : D.take j x) : i = j := by
  rcases h with h|h <;> rcases k with k|k
  · obtain ⟨a,t,hi,u,hu⟩ := h
    obtain ⟨b,s,hj,z,hz⟩ := k
    have eq : (a,t,false) = (b,s,false) :=
      ha (show D.toBoard.used (a,t,false) from hu)
        (show D.toBoard.used (b,s,false) from hz) (u.trans z.symm)
    rw [← hi,← hj,show a=b from congrArg Prod.fst eq]
  · exact (D.disjoint ha _ _ _ h k).elim
  · exact (D.disjoint ha _ _ _ k h).elim
  · obtain ⟨a,t,hi,u,hu⟩ := h
    obtain ⟨b,s,hj,z,hz⟩ := k
    have eq : (a,t,true) = (b,s,true) :=
      ha (show D.toBoard.used (a,t,true) from hu)
        (show D.toBoard.used (b,s,true) from hz) (u.trans z.symm)
    rw [← hi,← hj,show a=b from congrArg Prod.fst eq]

lemma outLsep (i x) (h : D.outL i x) (k : D.outL i (v⁻¹ x)) : False := by
  obtain ⟨a,t,hi,u,hu⟩ := h
  obtain ⟨b,s,hj,z,hz⟩ := k
  have eq : D.left a t = D.left b (s+1) := by rw [← D.leftStep,z,u]; simp
  obtain ⟨rfl,rfl⟩ := D.same (hi.trans hj.symm) eq
  exact D.sparse _ _ hz hu

lemma outRsep (i x) (h : D.outR i x) (k : D.outR i (v⁻¹ x)) : False := by
  obtain ⟨a,t,hi,u,hu⟩ := h
  obtain ⟨b,s,hj,z,hz⟩ := k
  have eq : D.right a t = D.right b (s+1) := by rw [← D.rightStep,z,u]; simp
  obtain ⟨rfl,rfl⟩ := D.sameR (hi.trans hj.symm) eq
  exact D.sparseR _ _ hz hu

lemma cutL (i x) : D.cut i x ↔ D.outL i x ∨ D.outL i (v⁻¹ x) := by
  constructor
  · rintro ⟨e,j,hi,rfl,hu|hu⟩
    · exact .inl ⟨e,j,hi,rfl,hu⟩
    · right
      refine ⟨e,j-1,hi,v.injective ?_,hu⟩
      rw [D.leftStep,sub_add_cancel]
      simp
  · rintro (⟨e,j,hi,u,hu⟩|⟨e,j,hi,u,hu⟩)
    · exact ⟨e,j,hi,u,.inl hu⟩
    · refine ⟨e,j+1,hi,?_,.inr (by simpa using hu)⟩
      rw [← D.leftStep,u]
      simp

lemma cutR (i x) : D.cut i ((r i)⁻¹ x) ↔ D.outR i x ∨ D.outR i (v⁻¹ x) := by
  constructor
  · rintro ⟨e,j,rfl,u,h⟩
    have eq : D.right e j = x := by rw [← D.across,u]; simp
    rcases (D.hitR e j).mp h with hu|hu
    · exact .inl ⟨e,j,rfl,eq,hu⟩
    · right
      refine ⟨e,j-1,rfl,v.injective ?_,hu⟩
      rw [D.rightStep,sub_add_cancel,eq]
      simp
  · rintro (⟨e,j,rfl,u,hu⟩|⟨e,j,rfl,u,hu⟩)
    · refine ⟨e,j,rfl,(r (D.hue e)).injective ?_,(D.hitR e j).mpr (.inl hu)⟩
      rw [D.across,u]
      simp
    · refine ⟨e,j+1,rfl,(r (D.hue e)).injective ?_,(D.hitR e _).mpr (.inr (by simpa using hu))⟩
      rw [D.across,← D.rightStep,u]
      simp

lemma flag_or {a b : Prop} (ne : a → b → False) : flag (a ∨ b) = flag a + flag b := by
  unfold flag
  by_cases u : a
  · simp [u,show ¬ b from ne u]
  split_ifs <;> simp_all

def trades (ha : D.Apart) : Trade v r where
  cut := D.cut
  take := D.take
  disj := D.own ha
  balance := by
    intro i x
    rw [D.cutL,D.cutR,flag_or (D.outLsep i x),flag_or (D.outRsep i x)]
    unfold take
    rw [flag_or (D.disjoint ha i i x),flag_or (D.disjoint ha i i (v⁻¹ x))]
    omega

lemma column (f : A → ℤ) (keep : ∀ x, (∀ i, ¬ D.take i x) → f x = f (v x))
    (cut : ∀ i x, D.cut i x → f x = f (r i x)) :
    D.Vertical f := by
  have go (e j) (hj : D.hit e j) : f (D.left e j) = f (D.right e j) := by
    rw [← D.across]
    exact cut _ _ ⟨e,j,rfl,rfl,hj⟩
  constructor
  · intro x hx
    apply keep
    rintro i (⟨e,j,_,s,hu⟩|⟨e,j,_,s,hu⟩)
    · exact hx (e,j,false) hu s
    · exact hx (e,j,true) hu s
  · rintro e j (m|c)
    · exact go e j (.inl m)
    · exact go e j (D.hitCap _ c _)
  · intro e j h
    rw [D.leftStep,D.rightStep]
    exact go e _ (h.elim (fun u => .inr (by simpa using u)) (fun c => D.hitCap _ c _))

structure Row (i : I) (f : A → ℤ) : Prop where
  uncut : ∀ x, (∀ e j, D.hue e = i → D.left e j = x → ¬ D.hit e j) → f x = f (r i x)
  first : ∀ e, D.hue e = i → ∀ j, D.useL e j → f (D.left e j) = f (D.left e (j+1))
  last : ∀ e, D.hue e = i → ∀ j, D.useR e j → f (D.right e j) = f (D.right e (j+1))

theorem finish [Fintype A] [Nonempty A] [Fintype E] [Fintype Q] [Nonempty Q] [Fintype I]
    {G : SimpleGraph A} (arc : Arcs G (dirs v r))
    (ha : D.Apart) (hv : ∀ x, π (v x) = π x)
    (hc : D.Joined) (he : D.Exact) (loc : D.Local)
    (sur : Function.Surjective π)
    (fib : ∀ g : A → ℤ, (∀ x, g x = g (v x)) → ∀ x y, π x = π y → g x = g y)
    (row : ∀ i f, D.Row i f → ∀ x y, f x = f y) :
    PermDecomp G (Fintype.card I + 1) := by
  apply (D.trades ha).finish arc
  · intro i f h s
    refine row i f ⟨?_,?_,?_⟩
    · intro x free
      exact h _ fun ⟨a,t,hue,eq,hit⟩ => free a t hue eq hit
    · intro e he j hj
      rw [← D.leftStep]
      exact s _ (.inl ⟨e,j,he,rfl,hj⟩)
    · intro e he j hj
      rw [← D.rightStep]
      exact s _ (.inr ⟨e,j,he,rfl,hj⟩)
  · intro f keep cut
    exact (D.column f keep cut).finish ha hv hc he loc sur fib

end Weave
end EvenLift
