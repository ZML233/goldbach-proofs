import Conjectures.AbelianCayleyHamilton.OddOrderMinimalGen.Placement

section


namespace HamOdd

variable {H Q : Type} [AddCommGroup H] [AddCommGroup Q] {τ : H} {π : H →+ Q}

lemma fiber_size (hs : Function.Surjective π) (hk : π.ker = AddSubgroup.zmultiples τ) (q : Q) :
    Nat.card (π ⁻¹' {q}) = addOrderOf τ := by
  rw [Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hs q),hk,Nat.card_zmultiples]

lemma group_size [Fintype H] [Fintype Q] (hs : Function.Surjective π)
    (hk : π.ker = AddSubgroup.zmultiples τ) :
    Fintype.card H = Fintype.card Q * addOrderOf τ := by
  have e := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hs).toEquiv,hk,
    Nat.card_zmultiples,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at e
  exact e

end HamOdd

end

section


namespace HamOdd.Proj
open Finset

variable {Q H : Type} {u v : H → Q} {R W : Q → Q → Prop} {E : Finset H}

def ConstOn (R : Q → Q → Prop) (f : Q → ℤ) : Prop :=
  ∀ x y, R x y → f x = f y

def Connected (u v : H → Q) (R : Q → Q → Prop) (E : Finset H) : Prop :=
  ∀ f : Q → ℤ, ConstOn R f → (∀ a ∈ E, f (u a) = f (v a)) → ∀ x y, f x = f y

lemma Connected.drop [DecidableEq H] (h : Connected u v R E) {a b : Q}
    (hw : ∀ f : Q → ℤ, ConstOn W f → ConstOn R f ∧ f a = f b)
    (g : Q → ℤ) (hg : ConstOn R g) (ne : g a ≠ g b) :
    ∃ x ∈ E, Connected u v W (E.erase x) := by
  classical
  by_contra hn
  have sep (x : H) (m : x ∈ E) : ∃ f : Q → ℤ, ConstOn W f ∧
      (∀ y ∈ E, y ≠ x → f (u y) = f (v y)) ∧ f (u x) = 1 ∧ f (v x) = 0 := by
    have bad : ¬Connected u v W (E.erase x) := fun e => hn ⟨x,m,e⟩
    unfold Connected at bad
    push Not at bad
    obtain ⟨f,hf,he,c,d,neq⟩ := bad
    have p : f (u x) ≠ f (v x) := by
      intro e
      apply neq
      apply h f (hw f hf).1 _ c d
      intro y my
      by_cases hy : y = x
      · rwa [hy]
      exact he _ (mem_erase.mpr ⟨hy,my⟩)
    refine ⟨fun q => if f q = f (u x) then 1 else 0,?_,?_,by simp,by simp [p.symm]⟩
    · intro s t st
      simp only [hf _ _ st]
    · intro y my ny
      simp only [he _ (mem_erase.mpr ⟨ny,my⟩)]
  choose! f hf he h1 h0 using sep
  let d (x) := g (u x) - g (v x)
  let F (q) := ∑ x ∈ E, d x * f x q
  have cw : ConstOn W F := by
    intro x y e
    exact sum_congr rfl fun j hj => congrArg (d j * ·) (hf j hj _ _ e)
  have dp (x) (m : x ∈ E) : F (u x) - F (v x) = g (u x) - g (v x) := by
    unfold F
    rw [← sum_sub_distrib,sum_eq_single_of_mem x m]
    · simp [h1 x m,h0 x m,d]
    · intro y my ny
      rw [he y my x m ny.symm,sub_self]
  have eq := h (fun x => g x - F x)
    (fun x y e => by simp only [hg _ _ e,(hw F cw).1 _ _ e])
    (fun x m => by have := dp x m; omega) a b
  exact ne (by have := (hw F cw).2; omega)

lemma Connected.erase_fresh [DecidableEq H] (h : Connected u v R E) {a b : Q}
    (hw : ∀ f : Q → ℤ, ConstOn W f → ConstOn R f ∧ f a = f b)
    (na : ∀ x y, R x y → x ≠ a ∧ y ≠ a) (ne : a ≠ b)
    (ban : H → Prop) (be : ∀ x, ban x → ∀ f : Q → ℤ, ConstOn W f → f (u x) = f (v x))
    (bu : ∀ x y, ban x → ban y → x = y) :
    ∃ D ⊆ E, Connected u v W D ∧ D.card + 1 = E.card ∧ ∀ x ∈ D, ¬ban x := by
  classical
  suffices p : ∃ x ∈ E, Connected u v W (E.erase x) ∧ ∀ y ∈ E, ban y → x = y by
    obtain ⟨x,m,hx,he⟩ := p
    refine ⟨E.erase x,erase_subset _ _,hx,?_,?_⟩
    · rw [card_erase_of_mem m]
      have := card_pos.mpr ⟨x,m⟩
      omega
    · exact fun y my by' => ne_of_mem_erase my (he y (mem_of_mem_erase my) by').symm
  by_cases hb : ∃ x ∈ E, ban x
  · obtain ⟨x,m,hb⟩ := hb
    refine ⟨x,m,?_,fun y _ yb => bu x y hb yb⟩
    intro f hf e
    apply h f (hw f hf).1
    intro y my
    by_cases hy : y = x
    · rw [hy]; exact be _ hb _ hf
    exact e _ (mem_erase.mpr ⟨hy,my⟩)
  let g (x : Q) : ℤ := if x = a then 1 else 0
  have hg : ConstOn R g := by
    intro x y m
    simp [g,(na _ _ m).1,(na _ _ m).2]
  obtain ⟨x,m,ex⟩ := h.drop hw g hg (by simp [g,ne.symm])
  exact ⟨x,m,ex,fun y my yb => (hb ⟨y,my,yb⟩).elim⟩

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Finset Equiv

variable {H Q : Type} [Fintype H] [Fintype Q] {P : Perm H} {π : H → Q}

lemma crossing (hp : P.IsCycleOn Set.univ) (hs : Function.Surjective π)
    (S : Finset Q) (hn : S.Nonempty) (hc : S.card < Fintype.card Q) :
    ∃ x, π x ∈ S ∧ π (P x) ∉ S := by
  classical
  obtain ⟨a,ma⟩ := hn
  obtain ⟨x,rfl⟩ := hs a
  by_contra! no
  have step (i : ℕ) : π ((P ^ i) x) ∈ S := by
    induction i with
    | zero => simpa using ma
    | succ i ih =>
      rw [pow_succ',Perm.mul_apply]
      exact no _ ih
  have cyc : P.IsCycleOn (↑(univ : Finset H) : Set H) := by simpa using hp
  have eq : S = univ := by
    rw [eq_univ_iff_forall]
    intro b
    obtain ⟨y,rfl⟩ := hs b
    obtain ⟨i,_,hi⟩ := cyc.exists_pow_eq (mem_univ x) (mem_univ y)
    rw [← hi]
    exact step _
  rw [eq,card_univ] at hc
  exact Nat.lt_irrefl _ hc

lemma growing [Nonempty Q] (hp : P.IsCycleOn Set.univ) (hs : Function.Surjective π)
    (m : ℕ) (hm : m < Fintype.card Q) :
    ∃ (E : Finset H) (S : Finset Q), E.card = m ∧ S.card = m+1 ∧
      (∀ x ∈ E, π (P x) ∈ S) ∧
      ∀ f : Q → ℤ, (∀ x ∈ E, f (π x) = f (π (P x))) → ∀ a ∈ S, ∀ b ∈ S, f a = f b := by
  classical
  induction m with
  | zero =>
    obtain ⟨a⟩ := ‹Nonempty Q›
    exact ⟨∅,{a},by simp⟩
  | succ m ih =>
    obtain ⟨E,S,ce,cs,sub,conn⟩ := ih (by omega)
    obtain ⟨x,a,b⟩ := crossing hp hs S (card_pos.mp (by omega)) (by omega)
    have ne : x ∉ E := fun h => b (sub x h)
    refine ⟨insert x E,insert (π (P x)) S,by rw [card_insert_of_notMem ne,ce],
      by rw [card_insert_of_notMem b,cs],?_,?_⟩
    · intro y my
      rcases mem_insert.mp my with rfl|my
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (sub _ my)
    · intro f he u hu v hv
      have same (y) (my : y ∈ insert (π (P x)) S) : f y = f (π x) := by
        rcases mem_insert.mp my with rfl|my
        · exact (he x (mem_insert_self _ _)).symm
        · exact conn f (fun t h => he _ (mem_insert_of_mem h)) _ my _ a
      exact (same _ hu).trans (same _ hv).symm

lemma initial [Nonempty Q] (hp : P.IsCycleOn Set.univ) (hs : Function.Surjective π)
    (R : Q → Q → Prop) :
    ∃ E : Finset H, Connected π (π ∘ P) R E ∧ E.card + 1 = Fintype.card Q := by
  have cp := Fintype.card_pos (α:=Q)
  obtain ⟨E,S,ce,cs,_,conn⟩ := growing hp hs (Fintype.card Q - 1) (by omega)
  rw [eq_univ_of_card S (by omega)] at conn
  exact ⟨E,fun f _ he x y => conn f he x (mem_univ _) y (mem_univ _),by omega⟩

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Finset

variable {Q H : Type} {u v : H → Q} {R W : Q → Q → Prop} {E : Finset H} {a b c : Q}

def Fresh (R : Q → Q → Prop) (a : Q) := ∀ x y, R x y → x ≠ a ∧ y ≠ a

def Exclude (u v : H → Q) (a b : Q) (A : H → Prop) :=
  (∀ x y, A x → A y → x = y) ∧
    ∀ x, A x → ∀ f : Q → ℤ, f a = f b → f (u x) = f (v x)

lemma Exclude.symm {A : H → Prop} (e : Exclude u v a b A) : Exclude u v b a A :=
  ⟨e.1,fun x h f p => e.2 x h f p.symm⟩

lemma Connected.insert_two_aux (h : Connected u v R E)
    (hw : ∀ f : Q → ℤ, ConstOn W f → ConstOn R f ∧ f a = f b ∧ f b = f c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (fr : Fresh R a ∨ Fresh R b) (fc : Fresh R c)
    {A B : H → Prop} (ea : Exclude u v a b A) (eb : Exclude u v b c B) :
    ∃ D ⊆ E, Connected u v W D ∧ D.card + 2 = E.card ∧ ∀ x ∈ D, ¬A x ∧ ¬B x := by
  classical
  let T (x y) := R x y ∨ (x = a ∧ y = b)
  have old (f : Q → ℤ) (hf : ConstOn T f) : ConstOn R f ∧ f a = f b :=
    ⟨fun x y e => hf _ _ (Or.inl e),hf _ _ (Or.inr ⟨rfl,rfl⟩)⟩
  have pr (x) (m : A x) (f) (hf : ConstOn T f) := ea.2 x m f (old f hf).2
  have ex : ∃ D ⊆ E, Connected u v T D ∧ D.card + 1 = E.card ∧ ∀ x ∈ D, ¬A x := by
    rcases fr with fa|fb
    · exact h.erase_fresh old fa hab A pr ea.1
    exact h.erase_fresh (fun f hf => ⟨(old f hf).1,(old f hf).2.symm⟩) fb hab.symm A pr ea.1
  obtain ⟨D,sub,hd,cd,nd⟩ := ex
  have fresh : Fresh T c := by
    intro x y m
    rcases m with m|⟨rfl,rfl⟩
    · exact fc x y m
    · exact ⟨hac,hbc⟩
  have next (f : Q → ℤ) (hf : ConstOn W f) : ConstOn T f ∧ f c = f b := by
    refine ⟨?_,(hw f hf).2.2.symm⟩
    intro x y m
    rcases m with m|⟨rfl,rfl⟩
    · exact (hw f hf).1 x y m
    · exact (hw f hf).2.1
  obtain ⟨L,sl,hl,cl,nl⟩ := hd.erase_fresh next fresh hbc.symm B
    (fun x m f hf => eb.2 x m f (hw f hf).2.2) eb.1
  exact ⟨L,sl.trans sub,hl,by omega,fun x m => ⟨nd x (sl m),nl x m⟩⟩

lemma Connected.insert_two (h : Connected u v R E)
    (hw : ∀ f : Q → ℤ, ConstOn W f → ConstOn R f ∧ f a = f b ∧ f b = f c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (fr : (Fresh R a ∨ Fresh R b) ∧ (Fresh R a ∨ Fresh R c) ∧ (Fresh R b ∨ Fresh R c))
    {A B : H → Prop} (ea : Exclude u v a b A) (eb : Exclude u v b c B) :
    ∃ D ⊆ E, Connected u v W D ∧ D.card + 2 = E.card ∧ ∀ x ∈ D, ¬A x ∧ ¬B x := by
  by_cases fc : Fresh R c
  · exact h.insert_two_aux hw hab hac hbc fr.1 fc ea eb
  have fa := fr.2.1.resolve_right fc
  have fb := fr.2.2.resolve_right fc
  obtain ⟨D,sub,hd,cd,nd⟩ := h.insert_two_aux
    (fun f hf => ⟨(hw f hf).1,(hw f hf).2.2.symm,(hw f hf).2.1.symm⟩)
    hbc.symm hac.symm hab.symm (Or.inr fb) fa eb.symm ea.symm
  exact ⟨D,sub,hd,cd,fun x m => (nd x m).symm⟩

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Equiv

variable {H Q : Type} [DecidableEq H] {k : ℕ}

def incid (P : Perm H) (E : Finset H) (x : H) : ℕ :=
  (if x ∈ E then 1 else 0) + (if P⁻¹ x ∈ E then 1 else 0)

structure Bundle [Fintype Q] (p : Fin k → Perm H) (π : H → Q) where
  main : Fin k
  x : Fin k → H
  E : Finset H
  sep : Separate x (fun i => p i (x i)) (fun i => p i (p i (x i)))
  small : ∀ i, i ≠ main →
    incid (p main) E (x i) + 2 * incid (p main) E (p i (x i)) +
    incid (p main) E (p i (p i (x i))) < 2
  start : x main ∉ E
  next : p main (x main) ∉ E
  count : E.card + 2*k + 1 = Fintype.card Q
  conn : ∀ f : Q → ℤ, (∀ e ∈ E, f (π e) = f (π (p main e))) →
    (∀ i, f (π (x i)) = f (π (p i (x i))) ∧
      f (π (p i (x i))) = f (π (p i (p i (x i))))) →
    ∀ a b, f a = f b

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Equiv Finset

lemma exp_bound (m : ℕ) : 8*m+1 ≤ 3^(m+1) := by
  cases m with
  | zero => decide
  | succ m =>
    induction m with
    | zero => decide
    | succ m ih =>
      apply le_trans (b:=3 * (8*(m+1)+1)) (by omega)
      rw [pow_succ',show m.succ + 1 = m+1+1 by rfl]
      exact Nat.mul_le_mul_left _ ih

lemma capacity {n t k m s : ℕ} (hn : 3^k ≤ n)
    (ht : 5 ≤ t) (hm : m+2 ≤ k) (hs : s+2*m+1=n) :
    8*s + 6*(3*m) + 3*(3*m*t) < 2*(n*t) := by
  have a : 24*m + 3 ≤ n := by
    have l := (Nat.pow_le_pow_right (by decide : 0 < 3) hm).trans hn
    rw [pow_succ] at l
    have := exp_bound m
    omega
  nlinarith [Nat.mul_le_mul ht a,Nat.mul_le_mul (show 0 ≤ t-5 by omega)
    (show 0 ≤ 2*n-9*m by omega),Nat.mul_le_mul (show 5 ≤ t from ht)
    (show 9*m ≤ 2*n by omega)]

lemma final_capacity {n t k m : ℕ} (hn : 3^k ≤ n) (ht : 3 ≤ t) (hm : m+1 ≤ k) :
    6*(3*m) + 3*(3*m*t) < 2*(n*t) := by
  have a : 8*m + 1 ≤ n := (exp_bound m).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 3) hm).trans hn)
  nlinarith

variable {H Q : Type} [Fintype H] [DecidableEq H] [DecidableEq Q] {π : H → Q}

lemma incid_sum (P : Perm H) (E : Finset H) : ∑ x, incid P E x = 2 * E.card := by
  let g (x : H) : ℕ := if x ∈ E then 1 else 0
  have sm : ∑ x, g x = E.card := by simp [g]
  change ∑ x, (g x + g (P⁻¹ x)) = _
  rw [sum_add_distrib,Equiv.sum_comp (P⁻¹) g,sm,two_mul]

lemma fiber_bound (A : Finset H) {t : ℕ} (ht : ∀ q, Nat.card (π ⁻¹' {q}) = t) :
    #{x | π x ∈ A.image π} ≤ A.card * t := by
  let B (q : Q) := univ.filter fun x => π x = q
  have sz (q) : (B q).card = t := by
    change (univ.filter fun x => π x = q).card = t
    rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
    exact ht q
  have sub : (univ.filter fun x => π x ∈ A.image π) ⊆ (A.image π).biUnion B := by
    intro x hx
    exact mem_biUnion.mpr ⟨π x,(mem_filter.mp hx).2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  rw [sum_const_nat (fun q _ => sz q)]
  exact Nat.mul_le_mul_right _ card_image_le

def Outside (π : H → Q) (A : Finset H) (x : H) := π x ∉ A.image π

lemma choose_triple (P J : Perm H) (E A : Finset H) {t : ℕ}
    (ht : ∀ q, Nat.card (π ⁻¹' {q}) = t)
    (hc : 8*E.card + 6*A.card + 3*(A.card*t) < 2*Fintype.card H) :
    ∃ x : H, x ∉ A ∧ J x ∉ A ∧ J (J x) ∉ A ∧
      (Outside π A x ∨ Outside π A (J x)) ∧
      (Outside π A x ∨ Outside π A (J (J x))) ∧
      (Outside π A (J x) ∨ Outside π A (J (J x))) ∧
      incid P E x + 2*incid P E (J x) + incid P E (J (J x)) < 2 := by
  let phys (x : H) : ℕ := if x ∈ A then 1 else 0
  let proj (x : H) : ℕ := if π x ∈ A.image π then 1 else 0
  let w (x : H) := incid P E x + 2*phys x + proj x
  have sp : ∑ x, phys x = A.card := by simp [phys]
  have sq : ∑ x, proj x ≤ A.card*t := by
    simp only [proj,sum_boole,Nat.cast_id]
    exact fiber_bound A ht
  have sw : ∑ x, w x ≤ 2*E.card + 2*A.card + A.card*t := by
    simp only [w,sum_add_distrib,← mul_sum,sp,incid_sum]
    omega
  let cost (x) := w x + w (J x) + w (J (J x)) + incid P E (J x)
  have sc : ∑ x, cost x < ∑ _x : H, 2 := by
    change ∑ x, (w x + w (J x) + w ((J.trans J) x) + incid P E (J x)) < _
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
      Equiv.sum_comp J w,Equiv.sum_comp (J.trans J) w,Equiv.sum_comp J (incid P E),
      incid_sum,sum_const_nat (m:=2) (fun _ _ => rfl),card_univ]
    omega
  obtain ⟨x,_,hx⟩ := exists_lt_of_sum_lt sc
  refine ⟨x,?_⟩
  simp only [cost,w] at hx
  have no (a : H) (h : phys a < 1) : a ∉ A := by
    intro m
    simp [phys,m] at h
  have no2 (a b : H) (h : proj a + proj b < 2) : Outside π A a ∨ Outside π A b := by
    by_contra! he
    unfold Outside at he
    push Not at he
    simp only [proj,he.1,he.2,ite_true] at h
    omega
  exact ⟨no _ (by omega),no _ (by omega),no _ (by omega),
    no2 _ _ (by omega),no2 _ _ (by omega),no2 _ _ (by omega),by omega⟩

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Finset Equiv

variable {H Q : Type} [DecidableEq H] [DecidableEq Q] {k : ℕ}
  {π : H → Q} {p : Fin k → Perm H} {m i : Fin k} {S : Finset (Fin k)}
  {x : Fin k → H} {E : Finset H}

def slot (p : Fin k → Perm H) (x : Fin k → H) (i : Fin k) (a : H) :=
  a = x i ∨ a = p i (x i) ∨ a = p i (p i (x i))

def blocked (p : Fin k → Perm H) (S : Finset (Fin k)) (x : Fin k → H) : Finset H :=
  S.image x ∪ S.image (fun i => p i (x i)) ∪ S.image (fun i => p i (p i (x i)))

lemma mem_blocked {a : H} : a ∈ blocked p S x ↔ ∃ i ∈ S, slot p x i a := by
  simp only [blocked,mem_union,mem_image,slot]
  constructor
  · rintro ((⟨i,mi,e⟩|⟨i,mi,e⟩)|⟨i,mi,e⟩)
    · exact ⟨i,mi,Or.inl e.symm⟩
    · exact ⟨i,mi,Or.inr (Or.inl e.symm)⟩
    · exact ⟨i,mi,Or.inr (Or.inr e.symm)⟩
  · rintro ⟨i,mi,e|e|e⟩
    · exact Or.inl (Or.inl ⟨i,mi,e.symm⟩)
    · exact Or.inl (Or.inr ⟨i,mi,e.symm⟩)
    · exact Or.inr ⟨i,mi,e.symm⟩

lemma blocked_card (p : Fin k → Perm H) (S : Finset (Fin k)) (x : Fin k → H) :
    (blocked p S x).card ≤ 3*S.card := by
  unfold blocked
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    card_image_le).trans
  omega

def links (π : H → Q) (p : Fin k → Perm H) (S : Finset (Fin k)) (x : Fin k → H)
    (u v : Q) := ∃ i ∈ S, (u = π (x i) ∧ v = π (p i (x i))) ∨
    (u = π (p i (x i)) ∧ v = π (p i (p i (x i))))

lemma links_fresh {a : H} (h : Outside π (blocked p S x) a) :
    Fresh (links π p S x) (π a) := by
  have ne (i) (mi : i ∈ S) (b) (m : slot p x i b) : π b ≠ π a := by
    intro e
    exact h (mem_image.mpr ⟨b,mem_blocked.mpr ⟨i,mi,m⟩,e⟩)
  rintro _ _ ⟨i,mi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨ne _ mi _ (Or.inl rfl),ne _ mi _ (Or.inr (Or.inl rfl))⟩
  · exact ⟨ne _ mi _ (Or.inr (Or.inl rfl)),ne _ mi _ (Or.inr (Or.inr rfl))⟩

def cost (P J : Perm H) (E : Finset H) (a : H) :=
  incid P E a + 2*incid P E (J a) + incid P E (J (J a))

lemma cost_mono (P J : Perm H) (a : H) {D : Finset H} (sub : D ⊆ E) :
    cost P J D a ≤ cost P J E a := by
  have le (b : H) : incid P D b ≤ incid P E b := by
    unfold incid
    apply Nat.add_le_add <;> split_ifs <;> first | omega | exact (by grind)
  unfold cost
  exact Nat.add_le_add (Nat.add_le_add (le _) (Nat.mul_le_mul_left _ (le _))) (le _)

structure Ready [Fintype Q] (π : H → Q) (p : Fin k → Perm H) (m : Fin k)
    (S : Finset (Fin k)) (x : Fin k → H) (E : Finset H) : Prop where
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ a, slot p x i a → ¬slot p x j a
  cheap : ∀ i ∈ S, i ≠ m → cost (p m) (p i) E (x i) < 2
  leave : m ∈ S → x m ∉ E ∧ p m (x m) ∉ E
  count : E.card + 2*S.card + 1 = Fintype.card Q
  conn : Connected π (π ∘ p m) (links π p S x) E

def GoodProj (π : H → Q) (p : Fin k → Perm H) :=
  ∀ i x, π x ≠ π (p i x) ∧ π x ≠ π (p i (p i x)) ∧ π (p i x) ≠ π (p i (p i x))

omit [DecidableEq H] [DecidableEq Q] in
lemma projection (h : ∀ i x, π (p i x) ≠ π x ∧ π (p i x) ≠ π ((p i)⁻¹ x)) :
    GoodProj π p := by
  intro i a
  have ne := (h i (p i a)).2
  simp at ne
  exact ⟨(h i a).1.symm,Ne.symm ne,(h i (p i a)).1.symm⟩

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Finset Equiv

variable {H Q : Type} [DecidableEq H] [DecidableEq Q] [Fintype Q] {k : ℕ}
  {π : H → Q} {p : Fin k → Perm H} {m i : Fin k} {S : Finset (Fin k)}
  {x : Fin k → H} {E : Finset H}

lemma Ready.extend (h : Ready π p m S x E) (hp : GoodProj π p)
    (nm : m ∉ S) (ni : i ∉ S) (a : H)
    (nx : a ∉ blocked p S x) (ny : p i a ∉ blocked p S x)
    (nz : p i (p i a) ∉ blocked p S x)
    (fxy : Outside π (blocked p S x) a ∨ Outside π (blocked p S x) (p i a))
    (fxz : Outside π (blocked p S x) a ∨ Outside π (blocked p S x) (p i (p i a)))
    (fyz : Outside π (blocked p S x) (p i a) ∨ Outside π (blocked p S x) (p i (p i a)))
    (cheap : i ≠ m → cost (p m) (p i) E a < 2) :
    ∃ y D, Ready π p m (insert i S) y D := by
  let y := Function.update x i a
  have yi : y i = a := by simp [y]
  have yj (j) (mj : j ∈ S) : y j = x j := by
    exact Function.update_of_ne (show j ≠ i from fun e => ni (e ▸ mj)) _ _
  have extend (f : Q → ℤ) (hf : ConstOn (links π p (insert i S) y) f) :
      ConstOn (links π p S x) f ∧ f (π a) = f (π (p i a)) ∧
        f (π (p i a)) = f (π (p i (p i a))) := by
    refine ⟨?_,hf _ _ ⟨i,mem_insert_self _ _,Or.inl (by rw [yi]; simp)⟩,
      hf _ _ ⟨i,mem_insert_self _ _,Or.inr (by rw [yi]; simp)⟩⟩
    rintro u v ⟨j,mj,e⟩
    exact hf _ _ ⟨j,mem_insert_of_mem mj,by rw [yj j mj]; exact e⟩
  have ban (z : H) : Exclude π (π ∘ p m) (π z) (π (p i z)) (fun e => i=m ∧ e=z) := by
    constructor
    · exact fun u v h1 h2 => h1.2.trans h2.2.symm
    · rintro u ⟨e,rfl⟩ f hf
      rw [← e]
      exact hf
  obtain ⟨ab,ac,bc⟩ := hp i a
  obtain ⟨D,sub,conn,card,no⟩ := h.conn.insert_two extend ab ac bc
    ⟨fxy.imp links_fresh links_fresh,fxz.imp links_fresh links_fresh,
      fyz.imp links_fresh links_fresh⟩ (ban a) (ban (p i a))
  have new (b) (mb : slot p y i b) : b ∉ blocked p S x := by
    unfold slot at mb
    rw [yi] at mb
    rcases mb with rfl|rfl|rfl
    · exact nx
    · exact ny
    · exact nz
  have old (j) (mj : j ∈ S) (b) (mb : slot p y j b) : slot p x j b := by
    unfold slot at mb
    rw [yj _ mj] at mb
    exact mb
  refine ⟨y,D,⟨?_,?_,?_,?_,conn⟩⟩
  · intro j mj t mt ne b bj bt
    rcases mem_insert.mp mj with rfl|sj <;> rcases mem_insert.mp mt with rfl|st
    · exact ne rfl
    · exact new b bj (mem_blocked.mpr ⟨_,st,old _ st b bt⟩)
    · exact new b bt (mem_blocked.mpr ⟨_,sj,old _ sj b bj⟩)
    · exact h.apart _ sj _ st ne b (old _ sj b bj) (old _ st b bt)
  · intro j mj ne
    apply lt_of_le_of_lt (cost_mono _ _ _ sub)
    rcases mem_insert.mp mj with rfl|sj
    · rw [yi]; exact cheap ne
    · rw [yj j sj]; exact h.cheap j sj ne
  · intro mem
    have eq := (mem_insert.mp mem).resolve_right nm
    rw [eq,yi]
    exact ⟨fun ha => (no _ ha).1 ⟨eq.symm,rfl⟩,fun ha => (no _ ha).2 ⟨eq.symm,rfl⟩⟩
  · rw [card_insert_of_notMem ni]
    have := h.count
    omega

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Equiv Finset

variable {H Q : Type} [Fintype H] [Fintype Q] [DecidableEq H]
  {k t : ℕ} {π : H → Q} {p : Fin k → Perm H} {m : Fin k}

lemma partial_large (hp : GoodProj π p) (hs : Function.Surjective π)
    (cyc : (p m).IsCycleOn Set.univ) (ht : 5 ≤ t) (hn : 3^k ≤ Fintype.card Q)
    (fsize : ∀ q, Nat.card (π ⁻¹' {q}) = t) (size : Fintype.card H = Fintype.card Q * t)
    (S : Finset (Fin k)) (nm : m ∉ S) : ∃ x E, Ready π p m S x E := by
  classical
  have qpos : 0 < Fintype.card Q := lt_of_lt_of_le (by positivity) hn
  let _ := Fintype.card_pos_iff.mp qpos
  let _ := Fintype.card_pos_iff.mp (show 0 < Fintype.card H by rw [size]; positivity)
  induction S using Finset.induction_on with
  | empty =>
    let x : Fin k → H := fun _ => Classical.arbitrary H
    obtain ⟨E,hc,cs⟩ := initial cyc hs (links π p ∅ x)
    exact ⟨x,E,⟨by simp,by simp,by simp,by simpa using cs,hc⟩⟩
  | @insert i S ni ih =>
    have ms : m ∉ S := fun e => nm (mem_insert_of_mem e)
    obtain ⟨x,E,h⟩ := ih ms
    have le : S.card + 2 ≤ k := by
      have b := card_le_univ (insert m (insert i S))
      rw [card_insert_of_notMem nm,card_insert_of_notMem ni,Fintype.card_fin] at b
      exact b
    have a := blocked_card p S x
    have b := Nat.mul_le_mul_right t a
    have cb : 8*E.card + 6*(blocked p S x).card + 3*((blocked p S x).card*t)
        < 2*Fintype.card H := by
      rw [size]
      have := capacity hn ht le h.count
      omega
    obtain ⟨z,hx,hy,hz,xy,xz,yz,cheap⟩ := choose_triple (p m) (p i) E (blocked p S x) fsize cb
    exact h.extend hp ms ni z hx hy hz xy xz yz (fun _ => cheap)

omit [Fintype H] in
lemma Ready.bundle (hp : GoodProj π p) {x : Fin k → H} {E : Finset H}
    (h : Ready π p m univ x E) : Nonempty (Bundle p π) := by
  refine ⟨⟨m,x,E,⟨?_,?_⟩,(fun i => h.cheap _ (mem_univ _)),(h.leave (mem_univ _)).1,
    (h.leave (mem_univ _)).2,?_,?_⟩⟩
  · intro i
    obtain ⟨a,b,c⟩ := hp i (x i)
    exact ⟨fun e => a (congrArg π e),fun e => b (congrArg π e),fun e => c (congrArg π e)⟩
  · intro i j n a hi
    have ne := h.apart i (mem_univ _) j (mem_univ _) n a hi
    exact ⟨fun e => ne (Or.inl e),fun e => ne (Or.inr (Or.inl e)),fun e => ne (Or.inr (Or.inr e))⟩
  · simpa using h.count
  · intro f fe fi
    apply h.conn f _ fe
    rintro _ _ ⟨i,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (fi i).1
    · exact (fi i).2

lemma finish_main (hp : GoodProj π p) (ht : 3 ≤ t) (hn : 3^k ≤ Fintype.card Q)
    (fsize : ∀ q, Nat.card (π ⁻¹' {q}) = t) (size : Fintype.card H = Fintype.card Q * t)
    {x : Fin k → H} {E : Finset H} (h : Ready π p m (univ.erase m) x E) :
    Nonempty (Bundle p π) := by
  classical
  let S := (univ : Finset (Fin k)).erase m
  have sub : S.card+1 ≤ k := by
    have b := card_le_univ (insert m S)
    rw [card_insert_of_notMem (show m ∉ S from notMem_erase _ _),Fintype.card_fin] at b
    exact b
  have a := blocked_card p S x
  have b := Nat.mul_le_mul_right t a
  have cb : 8*(∅ : Finset H).card + 6*(blocked p S x).card + 3*((blocked p S x).card*t)
      < 2*Fintype.card H := by
    rw [size,card_empty]
    have := final_capacity hn ht sub
    omega
  obtain ⟨z,hx,hy,hz,xy,xz,yz,_⟩ := choose_triple (p m) (p m) ∅ (blocked p S x) fsize cb
  obtain ⟨y,D,done⟩ := h.extend hp (notMem_erase _ _) (notMem_erase _ _) z hx hy hz xy xz yz
    (fun e => (e rfl).elim)
  rw [insert_erase (mem_univ _)] at done
  exact done.bundle hp

theorem large {A B : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [Fintype B] {τ : A} {π : A →+ B} {k : ℕ} {p : Fin k → Perm A}
    (ht : 5 ≤ addOrderOf τ) (hk : 2 ≤ k) (hn : 3^k ≤ Fintype.card B)
    (hs : Function.Surjective π) (ker : π.ker = AddSubgroup.zmultiples τ)
    (hp : ∀ i, (p i).IsCycleOn Set.univ)
    (he : ∀ i x, π (p i x) ≠ π x ∧ π (p i x) ≠ π ((p i)⁻¹ x)) :
    Nonempty (Bundle p π) := by
  classical
  let m : Fin k := ⟨0,by omega⟩
  have proj := projection (π:=π) (p:=p) he
  obtain ⟨x,E,h⟩ := partial_large proj hs (hp m) ht hn (fiber_size hs ker) (group_size hs ker)
    (univ.erase m) (notMem_erase _ _)
  exact finish_main proj (by omega) hn (fiber_size hs ker) (group_size hs ker) h

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Equiv
variable {H : Type} [DecidableEq H]
def onEdge (P : Perm H) (e x : H) := x=e ∨ x=P e

lemma meet_one {P : Perm H} {E : Finset H} {a x : H} (he : a ∈ E) (h : onEdge P a x) :
    1 ≤ incid P E x := by
  unfold incid
  rcases h with rfl|rfl <;> simp [he]

lemma only_one {P : Perm H} {E : Finset H} {a b x : H} (he : a ∈ E) (h : onEdge P a x)
    (hf : b ∈ E) (g : onEdge P b x) (hc : incid P E x < 2) : a=b := by
  unfold incid at hc
  rcases h with rfl|rfl <;> rcases g with k|k
  · exact k
  · subst_vars
    simp [he,hf] at hc
  · subst b
    simp [he,hf] at hc
  · exact P.injective k

omit [DecidableEq H] in
lemma arrow (P : Perm H) (e x : H) : onEdge P e x ↔ e=x ∨ P e=x := by unfold onEdge; grind

variable {ℓ : ℕ} [NeZero ℓ]

lemma choose_dir (P : Perm H) (E : Finset H) (c : H → Fin ℓ) (x y z : H)
    (hc : incid P E x + 2*incid P E y + incid P E z < 2) :
    ∃ b : Bool, ∀ e ∈ E,
      ((onEdge P e x ∨ onEdge P e y) → ¬(EvenAt 0 (c e) ↔ b=true)) ∧
      ((onEdge P e y ∨ onEdge P e z) → (EvenAt 0 (c e) ↔ b=true)) := by
  classical
  let p := ∃ a ∈ E, (onEdge P a x ∧ ¬EvenAt 0 (c a)) ∨ (onEdge P a z ∧ EvenAt 0 (c a))
  refine ⟨decide p,?_⟩
  intro e he
  have notY : ¬onEdge P e y := fun h => by have := meet_one he h; omega
  rw [decide_eq_true_iff]
  constructor
  · intro h
    have u := h.resolve_right notY
    have hz : ∀ a ∈ E, ¬ onEdge P a z := by
      intro a ha ht
      have := meet_one he u
      have := meet_one ha ht
      omega
    intro eq
    by_cases v : EvenAt 0 (c e)
    · obtain ⟨a,ha,⟨ax,ne⟩|⟨az,_⟩⟩ := eq.mp v
      · exact ne (only_one he u ha ax (by omega) ▸ v)
      exact hz a ha az
    exact v (eq.mpr ⟨e,he,.inl ⟨u,v⟩⟩)
  · intro h
    have u := h.resolve_left notY
    constructor
    · exact fun v => ⟨e,he,.inr ⟨u,v⟩⟩
    · rintro ⟨a,ha,⟨ax,_⟩|⟨az,ev⟩⟩
      · have := meet_one ha ax
        have := meet_one he u
        omega
      rw [only_one he u ha az (by omega)]
      exact ev

end HamOdd.Proj

end

section

namespace HamOdd.Proj
open Equiv Finset
open scoped Fin.CommRing

variable {H Q : Type} [Fintype H] [DecidableEq H] [Fintype Q]
  {k : ℕ} {p : Fin k → Perm H} {π : H → Q}

lemma Bundle.ordering (A : Bundle p π) (hp : ∀ i, (p i).IsCycleOn Set.univ)
    (hc : 1 < Fintype.card H) :
    ∃ L : List H, (∀ x, x ∈ L ↔ x ∈ A.E) ∧ L.Nodup ∧ L.length = A.E.card ∧
      (A.x A.main :: p A.main (A.x A.main) :: L).Pairwise
        (fun a b => place (p A.main) (A.x A.main) a < place (p A.main) (A.x A.main) b) := by
  let P := p A.main
  let r := A.x A.main
  let ord : LinearOrder H := LinearOrder.lift' (place P r) (place_injective (hp _) r)
  let L := A.E.sort (· ≤ ·)
  have hs : L.Pairwise (fun u v => place P r u < place P r v) :=
    (sortedLT_sort A.E).pairwise
  have hm (x : H) : x ∈ L ↔ x ∈ A.E := mem_sort (· ≤ ·)
  refine ⟨L,hm,sort_nodup _ _,length_sort _,?_⟩
  have fst : place P r r = 0 := place_self (hp _) r
  have snd : place P r (P r) = 1 := place_next (hp _) r hc
  have strong (x : H) (hx : x ∈ L) : 1 < place P r x := by
    have hn := (hm _).mp hx
    have neq : place P r x ≠ place P r r := fun e => A.start ((show x = A.x A.main from place_injective (hp _) r e) ▸ hn)
    have neq' : place P r x ≠ place P r (P r) := fun e => A.next ((show x = p A.main (A.x A.main) from place_injective (hp _) r e) ▸ hn)
    omega
  change (r::P r::L).Pairwise (fun u v => place P r u < place P r v)
  rw [List.pairwise_cons,List.pairwise_cons]
  refine ⟨?_,?_,hs⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    have := strong x hx
    omega
  · rw [snd]
    exact strong

variable [AddCommGroup H] {ℓ : ℕ} [NeZero ℓ]

lemma Bundle.layout (A : Bundle p π) (τ : H)
    (hp : ∀ i, (p i).IsCycleOn Set.univ) (hl : 3 ≤ ℓ)
    (ho : Odd (Fintype.card Q)) (hc : 1 < Fintype.card H) :
    ∃ D : Layout ℓ p, D.Valid τ π := by
  classical
  obtain ⟨L,mem,nd,len,ord⟩ := A.ordering hp hc
  let level (j : ℕ) : ℤ := if Even j then 0 else 1
  let c (a : H) : Fin ℓ := (level (L.idxOf a) : ℤ)
  let P := p A.main
  let Y (i) := p i (A.x i)
  let Z (i) := p i (Y i)
  have exist (i : Fin k) : ∃ b : Bool, (i=A.main → b=true) ∧
      (i≠A.main → ∀ e ∈ A.E,
      ((onEdge P e (A.x i) ∨ onEdge P e (Y i)) → ¬(EvenAt 0 (c e) ↔ b=true)) ∧
      ((onEdge P e (Y i) ∨ onEdge P e (Z i)) → (EvenAt 0 (c e) ↔ b=true))) := by
    by_cases eq : i = A.main
    · exact ⟨true,fun _ => rfl,fun h => (h eq).elim⟩
    obtain ⟨b,hb⟩ := choose_dir P A.E c (A.x i) (Y i) (Z i) (A.small i eq)
    exact ⟨b,fun h => (eq h).elim,fun _ => hb⟩
  choose b good first using exist
  let D : Layout ℓ p := ⟨A.main,A.x,fun _ => 0,b,L,c,level⟩
  refine ⟨D,rfl,good _ rfl,?_,A.sep,ord,?_,?_,?_,?_,?_,?_,?_⟩
  · refine fun _ => ⟨fun _ => rfl, fun e _ => ?_⟩
    change (c e).val + 1 < ℓ
    unfold c level
    split <;> simp only [Int.cast_one,Int.cast_zero,Fin.val_zero,Fin.val_one',
      Nat.mod_eq_of_lt (show 1<ℓ by omega)] <;> omega
  · change L.length + 2*k+1=_
    rw [len,A.count]
  · intro f a h
    exact A.conn f (fun e he => a _ ((mem e).mpr he)) h
  · change level 0 = 0
    simp [level]
  · change level L.length = 0
    have := A.count
    rw [Nat.odd_iff] at ho
    have t : Even L.length := Nat.even_iff.mpr (by omega)
    simp [level,t]
  · intro j _
    change level (j+1) = level j+1 ∨ level j = level (j+1)+1
    simp only [level,Nat.even_iff]
    split_ifs <;> omega
  · intro j hj
    change c L[j] = ((level j : ℤ) : Fin ℓ)
    simp only [c,nd.idxOf_getElem j hj]
  · intro e he i hi
    obtain ⟨x,z⟩ := first i hi e ((mem e).mp he)
    have avoid (a) (ha : onEdge P e a) : ¬ D.through i a (D.color e) := by
      rintro (⟨h,hx|hy⟩|⟨h,hy|hz⟩)
      · subst a; exact x (.inl ha) h.2
      · subst a; exact x (.inr ha) h.2
      · subst a; exact h.2 (z (.inl ha))
      · subst a; exact h.2 (z (.inr ha))
    exact ⟨avoid e (.inl rfl),avoid _ (.inr rfl)⟩

end HamOdd.Proj

end

section


namespace HamOdd

def ThreeBundles : Prop :=
  ∀ (H Q : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] [AddCommGroup Q] [Fintype Q]
    (τ : H) (π : H →+ Q) (k : ℕ)
    (p : Fin k → Equiv.Perm H), addOrderOf τ = 3 →
    2 ≤ k → Odd (Fintype.card Q) → 3^k ≤ Fintype.card Q →
    Function.Surjective π → π.ker = AddSubgroup.zmultiples τ →
    (∀ i, (p i).IsCycleOn Set.univ) →
    (∀ i j, i≠j → ∀ x, p j x ≠ p i x ∧ p j x ≠ (p i)⁻¹ x) →
    (∀ i x, π (p i x) ≠ π x ∧ π (p i x) ≠ π ((p i)⁻¹ x)) →
    Nonempty (Proj.Bundle p π)

lemma oddTwisted (three : ThreeBundles) : TwistedPlanExists := by
  classical
  intro H Q _ _ _ _ ℓ _ τ π k p hnz hk ho hn hh hl hol hs ker hp hd he
  have hq : 3 ≤ Fintype.card Q := by
    have hw : 3^1 ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hc := hq.trans (Fintype.card_le_of_surjective _ hs)
  suffices h : Nonempty (Proj.Bundle p π) by
    obtain ⟨A⟩ := h
    exact A.layout τ hp hl ho (by omega)
  by_cases h3 : addOrderOf τ = 3
  · exact three H Q τ π k p h3 hk ho hn hs ker hp hd he
  rw [group_size hs ker] at hh
  have ht := (Nat.odd_mul.mp hh).2
  rw [Nat.odd_iff] at ht
  have h1 : addOrderOf τ ≠ 1 := fun e => hnz (by simpa [e] using addOrderOf_nsmul_eq_zero τ)
  exact Proj.large (by omega : 5 ≤ addOrderOf τ) hk hn hs ker hp he

end HamOdd

end

section

namespace HamOdd.Proj
open Finset Equiv

section
variable {Q E : Type} [Fintype Q] [Fintype E]

lemma sizeBound (z : Q) (u v : E → Q) 
    (h : ∀ f : Q → ℤ, (∀ i, f (u i) = f (v i)) → ∀ a b, f a=f b) :
    Fintype.card Q ≤ Fintype.card E + 1 := by
  let L : (Q → ℚ) →ₗ[ℚ] (Option E → ℚ) :=
    { toFun := fun f a => match a with
        | none => f z
        | some i => f (u i) + f (v i)
      map_add' := by intro f f'; funext i; cases i <;> simp <;> ring
      map_smul' := by intro c f; funext i; cases i <;> simp <;> ring }
  have hi : Function.Injective L := by
    intro f f' e
    let t (x : Q) : ℤ := if f x = f' x then 1 else 0
    have ez : f z = f' z := congrFun e none
    have ht (i : E) : t (u i) = t (v i) := by
      have ei : f (u i) + f (v i) = f' (u i) + f' (v i) := congrFun e (some i)
      have iff : f (u i) = f' (u i) ↔ f (v i) = f' (v i) := by constructor <;> intro <;> linarith
      simp [t,iff]
    funext x
    simpa [t,ez] using h t ht x z
  simpa using LinearMap.finrank_le_finrank_of_injective hi
end

variable {H Q : Type} [Fintype Q] {k : ℕ}
  {π : H → Q} {p : Fin k → Perm H} {m : Fin k} {S : Finset (Fin k)}
  {x : Fin k → H} {E : Finset H}

lemma Connected.card_bound (h : Connected π (π ∘ p m) (links π p S x) E) :
    Fintype.card Q ≤ E.card + 2*S.card + 1 := by
  classical
  rcases isEmpty_or_nonempty Q with hq|hne
  · simp
  obtain ⟨z⟩ := hne
  let u : (↥E ⊕ Bool × ↥S) → Q
    | .inl a => π a
    | .inr (false,i) => π (x i)
    | .inr (true,i) => π (p i (x i))
  let v : (↥E ⊕ Bool × ↥S) → Q
    | .inl a => π (p m a)
    | .inr (false,i) => π (p i (x i))
    | .inr (true,i) => π (p i (p i (x i)))
  have hc (f : Q → ℤ) (hf : ∀ e, f (u e) = f (v e)) : ∀ a b, f a = f b := by
    apply h f _ (fun a ha => hf (.inl ⟨a,ha⟩))
    rintro a b ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact hf (.inr (false,⟨i,hi⟩))
    · exact hf (.inr (true,⟨i,hi⟩))
  simpa using sizeBound z u v hc

end HamOdd.Proj

end

section

namespace HamOdd.Proj
open Equiv Finset
variable {H Q : Type} [DecidableEq H] [DecidableEq Q]

def trialSet (π : H → Q) (J : Perm H) (a : H) : Finset Q :=
  {π a,π (J a),π (J (J a))}

def trial (π : H → Q) (P J : Perm H) (e a : H) :=
  if π e ∈ trialSet π J a ∧ π (P e) ∈ trialSet π J a then 0 else cost P J {e} a

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Finset Equiv

variable {H Q : Type} [DecidableEq H] [DecidableEq Q] [Fintype Q] {k : ℕ}
  {π : H → Q} {p : Fin k → Perm H} {m i : Fin k} {S : Finset (Fin k)}
  {x : Fin k → H} {E : Finset H}

omit [DecidableEq Q] [Fintype Q] in
lemma cost_singletons (P J : Perm H) (a : H) :
    cost P J E a = ∑ e ∈ E, cost P J {e} a := by
  have hh (x : H) : incid P E x = ∑ e ∈ E, incid P {e} x := by
    simp only [incid,mem_singleton,sum_add_distrib,sum_ite_eq]
  simp only [cost,sum_add_distrib,← Finset.mul_sum, ← hh]

lemma Ready.extendSides (h : Ready π p m S x E) (hp : GoodProj π p)
    (nm : m ∉ S) (ni : i ∉ S) (a : H)
    (nx : a ∉ blocked p S x) (ny : p i a ∉ blocked p S x)
    (nz : p i (p i a) ∉ blocked p S x)
    (fxy : Outside π (blocked p S x) a ∨ Outside π (blocked p S x) (p i a))
    (fxz : Outside π (blocked p S x) a ∨ Outside π (blocked p S x) (p i (p i a)))
    (fyz : Outside π (blocked p S x) (p i a) ∨ Outside π (blocked p S x) (p i (p i a)))
    (cheap : i ≠ m → (∑ e ∈ E, trial π (p m) (p i) e a) < 2) :
    ∃ y D, Ready π p m (insert i S) y D := by
  let y := Function.update x i a
  have yi : y i = a := by simp [y]
  have yj (j) (mj : j ∈ S) : y j = x j := by
    exact Function.update_of_ne (show j ≠ i from fun e => ni (e ▸ mj)) _ _
  have extend (f : Q → ℤ) (hf : ConstOn (links π p (insert i S) y) f) :
      ConstOn (links π p S x) f ∧ f (π a) = f (π (p i a)) ∧
        f (π (p i a)) = f (π (p i (p i a))) := by
    refine ⟨?_,hf _ _ ⟨i,mem_insert_self _ _,Or.inl (by rw [yi]; simp)⟩,
      hf _ _ ⟨i,mem_insert_self _ _,Or.inr (by rw [yi]; simp)⟩⟩
    rintro u v ⟨j,mj,e⟩
    exact hf _ _ ⟨j,mem_insert_of_mem mj,by rw [yj j mj]; exact e⟩
  have ban (z : H) : Exclude π (π ∘ p m) (π z) (π (p i z)) (fun e => i=m ∧ e=z) := by
    constructor
    · exact fun u v h1 h2 => h1.2.trans h2.2.symm
    · rintro u ⟨e,rfl⟩ f hf
      rw [← e]
      exact hf
  obtain ⟨ab,ac,bc⟩ := hp i a
  obtain ⟨D,sub,conn,card,no⟩ := h.conn.insert_two extend ab ac bc
    ⟨fxy.imp links_fresh links_fresh,fxz.imp links_fresh links_fresh,
      fyz.imp links_fresh links_fresh⟩ (ban a) (ban (p i a))
  have big : D.card + 2*(insert i S).card + 1 = Fintype.card Q := by
    rw [card_insert_of_notMem ni]
    have := h.count
    omega
  have avoid (e) (he : e ∈ D) :
      ¬ (π e ∈ trialSet π (p i) a ∧ π (p m e) ∈ trialSet π (p i) a) := by
    intro both
    have small : Connected π (π ∘ p m) (links π p (insert i S) y) (D.erase e) := by
      intro f hf d
      apply conn f hf
      intro u hu
      by_cases eq : u = e
      · subst u
        obtain ⟨_,hab,hbc⟩ := extend f hf
        have same (q : Q) (m : q ∈ trialSet π (p i) a) : f q = f (π a) := by
          simp only [trialSet,mem_insert,mem_singleton] at m
          rcases m with rfl|rfl|rfl
          · rfl
          · exact hab.symm
          · exact (hab.trans hbc).symm
        exact (same _ both.1).trans (same _ both.2).symm
      exact d _ (mem_erase.mpr ⟨eq,hu⟩)
    have b := small.card_bound
    have hdel := card_erase_add_one he
    omega
  have new (b) (mb : slot p y i b) : b ∉ blocked p S x := by
    unfold slot at mb
    rw [yi] at mb
    rcases mb with rfl|rfl|rfl
    · exact nx
    · exact ny
    · exact nz
  have old (j) (mj : j ∈ S) (b) (mb : slot p y j b) : slot p x j b := by
    unfold slot at mb
    rw [yj _ mj] at mb
    exact mb
  refine ⟨y,D,⟨?_,?_,?_,?_,conn⟩⟩
  · intro j mj t mt ne b bj bt
    rcases mem_insert.mp mj with rfl|sj <;> rcases mem_insert.mp mt with rfl|st
    · exact ne rfl
    · exact new b bj (mem_blocked.mpr ⟨_,st,old _ st b bt⟩)
    · exact new b bt (mem_blocked.mpr ⟨_,sj,old _ sj b bj⟩)
    · exact h.apart _ sj _ st ne b (old _ sj b bj) (old _ st b bt)
  · intro j mj ne
    rcases mem_insert.mp mj with rfl|sj
    · rw [yi,cost_singletons]
      refine lt_of_le_of_lt ?_ (cheap ne)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
      exact sum_le_sum (fun e he => le_of_eq (if_neg (avoid e he)).symm)
    · rw [yj j sj]; exact lt_of_le_of_lt (cost_mono _ _ _ sub) (h.cheap j sj ne)
  · intro mem
    have eq := (mem_insert.mp mem).resolve_right nm
    rw [eq,yi]
    exact ⟨fun ha => (no _ ha).1 ⟨eq.symm,rfl⟩,fun ha => (no _ ha).2 ⟨eq.symm,rfl⟩⟩
  · exact big

end HamOdd.Proj

end
