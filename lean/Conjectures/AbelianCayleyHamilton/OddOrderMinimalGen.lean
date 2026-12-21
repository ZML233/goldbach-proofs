import Conjectures.AbelianCayleyHamilton.OddOrderMinimalGen.Lifts

section


namespace HamOdd.Proj
open Equiv Finset

variable {H Q : Type} [DecidableEq H] [DecidableEq Q]
  {π : H → Q} {P : Perm H} {E A : Finset H} {V : Finset Q} {q : Q} {e : H}

def inside (π : H → Q) (P : Perm H) (E : Finset H) (V : Finset Q) :=
  E.filter fun e => π e ∈ V ∧ π (P e) ∈ V

def border (π : H → Q) (P : Perm H) (E : Finset H) (V : Finset Q) (q : Q) :=
  E.filter fun e => (π e = q ∧ π (P e) ∈ V) ∨ (π (P e) = q ∧ π e ∈ V)

def clean [Fintype H] (P : Perm H) (A : Finset H) :=
  univ.filter fun e => e ∉ A ∧ P e ∉ A

omit [DecidableEq H] in
lemma in_inside : e ∈ inside π P E V ↔ e ∈ E ∧ π e ∈ V ∧ π (P e) ∈ V := mem_filter

omit [DecidableEq H] in
lemma in_border : e ∈ border π P E V q ↔
    e ∈ E ∧ ((π e = q ∧ π (P e) ∈ V) ∨ (π (P e) = q ∧ π e ∈ V)) := mem_filter

lemma in_clean [Fintype H] : e ∈ clean P A ↔ e ∉ A ∧ P e ∉ A := by simp [clean]

lemma inside_card (hP : ∀ x, π x ≠ π (P x)) (E : Finset H)
    (hq : q ∉ V) :
    (inside π P E (insert q V)).card = (inside π P E V).card + (border π P E V q).card := by
  have eq : inside π P E (insert q V) = inside π P E V ∪ border π P E V q := by
    ext x
    simp only [in_inside,mem_insert,mem_union,in_border]
    have := hP x
    grind
  have dis : Disjoint (inside π P E V) (border π P E V q) := by
    rw [disjoint_left]
    intro x mx my
    rw [in_inside] at mx
    rw [in_border] at my
    grind
  rw [eq,card_union_of_disjoint dis]

omit [DecidableEq H] in
lemma inside_first (hP : ∀ x, π x ≠ π (P x)) (E : Finset H) (q : Q) :
    inside π P E {q} = ∅ := by
  ext x
  simp only [in_inside,mem_singleton,notMem_empty,iff_false]
  exact fun ⟨_,a,b⟩ => hP x (a.trans b.symm)

lemma clean_card [Fintype H] (P : Perm H) (A : Finset H) :
    Fintype.card H ≤ (clean P A).card + 2*A.card := by
  have sub : univ ⊆ clean P A ∪ (A ∪ A.image (Equiv.symm P)) := by
    intro x _
    by_cases h : x ∈ A
    · exact mem_union_right _ (mem_union_left _ h)
    by_cases h' : P x ∈ A
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨P x,h',by simp⟩))
    exact mem_union_left _ (in_clean.mpr ⟨h,h'⟩)
  have l := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ] at l
  have r := card_union_le A (A.image (Equiv.symm P))
  have b : (A.image (Equiv.symm P)).card ≤ A.card := card_image_le
  omega

omit [DecidableEq Q] in
lemma edge_bound (D : Finset H) (q : Q) (Z : Finset H)
    (hd : ∀ e ∈ D, (π e = q ∧ e ∈ Z) ∨ (π (P e) = q ∧ P e ∈ Z)) :
    D.card ≤ 2*Z.card := by
  have sub : D ⊆ Z ∪ Z.image (Equiv.symm P) := by
    intro x mx
    rcases hd x mx with ⟨_,m⟩|⟨_,m⟩
    · exact mem_union_left _ m
    · exact mem_union_right _ (mem_image.mpr ⟨P x,m,by simp⟩)
  have l := (card_le_card sub).trans (card_union_le _ _)
  have b : (Z.image (Equiv.symm P)).card ≤ Z.card := card_image_le
  omega

omit [DecidableEq H] in
lemma triple_fiber [Fintype H] (ht : ∀ z, Nat.card (π ⁻¹' {z}) = 3) (q : Q) :
    (univ.filter fun x => π x = q).card = 3 := by
  rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
  exact ht q

lemma border_bound [Fintype H] (ht : ∀ z, Nat.card (π ⁻¹' {z}) = 3)
    (P : Perm H) (E : Finset H) (V : Finset Q) (q : Q) :
    (border π P E V q).card ≤ 6 := by
  have h := triple_fiber ht q
  apply le_trans (b:=2*(univ.filter fun x => π x = q).card) _ (by omega)
  apply edge_bound (π:=π) (P:=P) _ q
  intro x m
  rcases (in_border.mp m).2 with ⟨e,_⟩|⟨e,_⟩
  · exact Or.inl ⟨e,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  · exact Or.inr ⟨e,mem_filter.mpr ⟨mem_univ _,e⟩⟩

lemma clean_bound [Fintype H] (ht : ∀ z, Nat.card (π ⁻¹' {z}) = 3)
    (P : Perm H) (A : Finset H) (V : Finset Q) (a : H) (ma : a ∈ A) :
    (border π P (clean P A) V (π a)).card ≤ 4 := by
  let Z := (univ.filter fun x => π x = π a).erase a
  have z : Z.card = 2 := by
    unfold Z
    rw [card_erase_of_mem (by simp),triple_fiber ht]
  apply le_trans (b:=2*Z.card) _ (by omega)
  apply edge_bound (π:=π) (P:=P) _ (π a)
  intro x m
  obtain ⟨e,f⟩ := in_clean.mp (in_border.mp m).1
  rcases (in_border.mp m).2 with ⟨b,_⟩|⟨b,_⟩
  · exact Or.inl ⟨b,mem_erase.mpr ⟨fun j => e (j.symm ▸ ma),mem_filter.mpr ⟨mem_univ _,b⟩⟩⟩
  · exact Or.inr ⟨b,mem_erase.mpr ⟨fun j => f (j.symm ▸ ma),mem_filter.mpr ⟨mem_univ _,b⟩⟩⟩

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Equiv Finset

variable {H Q : Type} [Fintype H] [DecidableEq H] [DecidableEq Q]
  {π : H → Q} {P J : Perm H} {E A : Finset H} {V : Finset Q} {q : Q}
  {D : H → Finset H} {R : Q → Q → Prop}

def bill (π : H → Q) (P J : Perm H) (D : H → Finset H) (a : H) :=
  ∑ e ∈ D a, trial π P J e a

structure Build (π : H → Q) (P J : Perm H) (A E : Finset H)
    (R : Q → Q → Prop) (V : Finset Q) (D : H → Finset H) : Prop where
  usable : ∀ a, D a ⊆ E ∪ clean P A
  inner : ∀ a, ∀ e ∈ D a, π e ∈ V ∧ π (P e) ∈ V
  number : ∀ a, (D a).card ≤ (inside π P E V).card
  reach : ∀ a (f : Q → ℤ), ConstOn R f → (∀ e ∈ D a, f (π e) = f (π (P e))) →
    ∀ r ∈ V, ∀ s ∈ V, f r = f s
  budget : 5*(∑ a, bill π P J D a) + 8*(inside π P (clean P A) V).card + 32 ≤
    16*(inside π P E V).card + 32*V.card

lemma start_build (hp : ∀ x, π x ≠ π (P x)) (q : Q) (J : Perm H)
    (A E : Finset H) (R : Q → Q → Prop) :
    Build π P J A E R {q} (fun _ => ∅) := by
  exact ⟨by simp,by simp,by simp,by simp,by simp [bill,inside_first hp]⟩

omit [Fintype H] [DecidableEq H] in
lemma connect_insert {f : Q → ℤ} (h : ∀ r ∈ V, ∀ s ∈ V, f r = f s)
    (h' : ∃ w ∈ V, f q = f w) :
    ∀ r ∈ insert q V, ∀ s ∈ insert q V, f r = f s := by
  obtain ⟨w,mw,eq⟩ := h'
  have localEq (r) (mr : r ∈ insert q V) : f r = f w := by
    rcases mem_insert.mp mr with rfl|m
    · exact eq
    · exact h r m w mw
  exact fun r mr s ms => (localEq r mr).trans (localEq s ms).symm

lemma Build.free (b : Build π P J A E R V D) (hp : ∀ x, π x ≠ π (P x))
    (ht : ∀ z, Nat.card (π ⁻¹' {z}) = 3) (hq : q ∉ V)
    (hx : ∃ a ∈ A, π a = q) (he : ∀ f, ConstOn R f → ∃ z ∈ V, f q = f z) :
    Build π P J A E R (insert q V) D := by
  have extra : (border π P (clean P A) V q).card ≤ 4 := by
    obtain ⟨a,m,rfl⟩ := hx
    exact clean_bound ht P A V a m
  refine ⟨b.usable,?_,?_,?_,?_⟩
  · intro a e me
    have m := b.inner a e me
    exact ⟨mem_insert_of_mem m.1,mem_insert_of_mem m.2⟩
  · intro a
    rw [inside_card hp E hq]
    exact (b.number a).trans (Nat.le_add_right _ _)
  · intro a f hf h
    exact connect_insert (b.reach a f hf h) (he _ hf)
  · rw [inside_card hp E hq,inside_card hp _ hq,card_insert_of_notMem hq]
    have := b.budget
    omega

lemma Build.pay (b : Build π P J A E R V D) (hp : ∀ x, π x ≠ π (P x))
    (hq : q ∉ V) (drive : (border π P E V q).Nonempty)
    (g : H → H) (hg : ∀ a, g a ∈ border π P (E ∪ clean P A) V q)
    (cost : 5*(∑ a, trial π P J (g a) a) + 8*(border π P (E ∪ clean P A) V q).card ≤ 48) :
    Build π P J A E R (insert q V) (fun a => insert (g a) (D a)) := by
  have outside (a) : g a ∉ D a := by
    intro m
    rcases (in_border.mp (hg a)).2 with ⟨e,_⟩|⟨e,_⟩
    · exact hq (e ▸ (b.inner a _ m).1)
    · exact hq (e ▸ (b.inner a _ m).2)
  have sub : border π P (clean P A) V q ⊆ border π P (E ∪ clean P A) V q := by
    intro x m
    exact in_border.mpr ⟨mem_union_right _ (in_border.mp m).1,(in_border.mp m).2⟩
  have r : 0 < (border π P E V q).card := card_pos.mpr drive
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun a => insert_subset (in_border.mp (hg a)).1 (b.usable a)
  · intro a e me
    rcases mem_insert.mp me with rfl|m
    · rcases (in_border.mp (hg a)).2 with ⟨j,k⟩|⟨j,k⟩
      · exact ⟨mem_insert.mpr (Or.inl j),mem_insert_of_mem k⟩
      · exact ⟨mem_insert_of_mem k,mem_insert.mpr (Or.inl j)⟩
    · exact ⟨mem_insert_of_mem (b.inner a e m).1,mem_insert_of_mem (b.inner a e m).2⟩
  · intro a
    rw [inside_card hp E hq,card_insert_of_notMem (outside a)]
    exact Nat.add_le_add (b.number a) r
  · intro a f hf fe
    apply connect_insert (b.reach a f hf (fun e m => fe e (mem_insert_of_mem m)))
    have eq := fe (g a) (mem_insert_self _ _)
    rcases (in_border.mp (hg a)).2 with ⟨j,k⟩|⟨j,k⟩
    · exact ⟨_,k,j ▸ eq⟩
    · exact ⟨_,k,j ▸ eq.symm⟩
  · have add : (∑ a, bill π P J (fun a => insert (g a) (D a)) a) =
        (∑ a, trial π P J (g a) a) + ∑ a, bill π P J D a := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun a _ => sum_insert (outside a)
    rw [add,inside_card hp E hq,inside_card hp _ hq,card_insert_of_notMem hq]
    have eq := b.budget
    have le := card_le_card sub
    omega

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Equiv Finset

variable {H Q : Type} [Fintype H] [DecidableEq H] [DecidableEq Q]
  {π : H → Q} {P J : Perm H} {E A : Finset H} {V : Finset Q} {q : Q}
  {D : H → Finset H} {R : Q → Q → Prop}

def Picker (π : H → Q) (P J : Perm H) : Prop :=
  ∀ (q : Q) (T : Finset H), T.Nonempty → T.card ≤ 6 →
    (∀ e ∈ T, π e = q ∨ π (P e) = q) →
    ∃ g : H → H, (∀ a, g a ∈ T) ∧
      5*(∑ a,trial π P J (g a) a) + 8*T.card ≤ 48

def Endpoints (π : H → Q) (R : Q → Q → Prop) (A : Finset H) :=
  ∀ x y, R x y → (∃ a ∈ A, π a = x) ∧ (∃ b ∈ A, π b = y)

lemma Build.next (b : Build π P J A E R V D) (hp : ∀ x, π x ≠ π (P x))
    (ht : ∀ z, Nat.card (π ⁻¹' {z}) = 3)
    (pick : Picker π P J) (he : Endpoints π R A)
    (conn : Connected π (π ∘ P) R E) (vn : V.Nonempty) (vx : ∃ z, z ∉ V) :
    ∃ q ∉ V, ∃ D', Build π P J A E R (insert q V) D' := by
  let f : Q → ℤ := fun q => if q ∈ V then 1 else 0
  have split (x y) (ne : f x ≠ f y) : (x ∉ V ∧ y ∈ V) ∨ (y ∉ V ∧ x ∈ V) := by
    unfold f at ne
    split_ifs at ne <;> grind
  by_cases h : ConstOn R f
  · have diff : ∃ e ∈ E, f (π e) ≠ f (π (P e)) := by
      by_contra! no
      obtain ⟨a,ma⟩ := vn
      obtain ⟨z,nz⟩ := vx
      have eq := conn f h no a z
      simp [f,ma,nz] at eq
    obtain ⟨e,m,ne⟩ := diff
    have post : ∃ q ∉ V, e ∈ border π P E V q := by
      rcases split _ _ ne with ⟨n,u⟩|⟨n,u⟩
      · exact ⟨_,n,in_border.mpr ⟨m,Or.inl ⟨rfl,u⟩⟩⟩
      · exact ⟨_,n,in_border.mpr ⟨m,Or.inr ⟨rfl,u⟩⟩⟩
    obtain ⟨q,n,u⟩ := post
    let T := border π P (E ∪ clean P A) V q
    have mt : e ∈ T := in_border.mpr ⟨mem_union_left _ m,(in_border.mp u).2⟩
    have endpt (d) (md : d ∈ T) : π d = q ∨ π (P d) = q :=
      (in_border.mp md).2.imp And.left And.left
    obtain ⟨g,hg,cg⟩ := pick q T ⟨e,mt⟩ (border_bound ht _ _ _ _) endpt
    exact ⟨q,n,_,b.pay hp n ⟨e,u⟩ g hg cg⟩
  · unfold ConstOn at h
    push Not at h
    obtain ⟨x,y,r,ne⟩ := h
    rcases split _ _ ne with ⟨nx,my⟩|⟨ny,mx⟩
    · exact ⟨x,nx,_,b.free hp ht nx (he _ _ r).1 (fun g hg => ⟨y,my,hg _ _ r⟩)⟩
    · exact ⟨y,ny,_,b.free hp ht ny (he _ _ r).2 (fun g hg => ⟨x,mx,(hg _ _ r).symm⟩)⟩

variable [Fintype Q] [Nonempty Q]

lemma build_to_size (hp : ∀ x, π x ≠ π (P x)) (ht : ∀ z, Nat.card (π ⁻¹' {z}) = 3)
    (pick : Picker π P J) (he : Endpoints π R A) (conn : Connected π (π ∘ P) R E)
    (n : ℕ) (hn : n < Fintype.card Q) :
    ∃ V D, Build π P J A E R V D ∧ V.card = n+1 := by
  induction n with
  | zero =>
    obtain ⟨q⟩ := ‹Nonempty Q›
    exact ⟨_,_,start_build hp q J A E R,card_singleton _⟩
  | succ n ih =>
    obtain ⟨V,D,b,cv⟩ := ih (by omega)
    have vx : ∃ z, z ∉ V := by
      by_contra! h
      rw [eq_univ_iff_forall.mpr h,card_univ] at cv
      omega
    obtain ⟨q,m,T,h⟩ := b.next hp ht pick he conn (card_pos.mp (by omega)) vx
    exact ⟨_,_,h,by rw [card_insert_of_notMem m,cv]⟩

lemma build_all (hp : ∀ x, π x ≠ π (P x)) (ht : ∀ z, Nat.card (π ⁻¹' {z}) = 3)
    (pick : Picker π P J) (he : Endpoints π R A) (conn : Connected π (π ∘ P) R E) :
    ∃ D, Build π P J A E R univ D := by
  have pos := Fintype.card_pos (α:=Q)
  obtain ⟨V,D,b,cv⟩ := build_to_size hp ht pick he conn (Fintype.card Q - 1) (by omega)
  rw [eq_univ_of_card V (by omega)] at b
  exact ⟨D,b⟩

end HamOdd.Proj

end

section

namespace HamOdd.Proj
open Equiv Finset

lemma trial_room (i : ℕ) : 196*i < 6*3^(i+2)+48 := by
  induction i with
  | zero => decide
  | succ i ih =>
    cases i with
    | zero => decide
    | succ i =>
      change 196*(i+1) < 6*3^(i+3)+48 at ih
      change 196*(i+2) < 6*3^(i+3+1)+48
      rw [pow_succ]
      omega

variable {H Q : Type} [Fintype H] [DecidableEq H] [DecidableEq Q] {π : H → Q}

lemma choose_cost (J : Perm H) (A : Finset H) (C : H → ℕ) {n i : ℕ}
    (ht : ∀ q, Nat.card (π ⁻¹' {q}) = 3) (hn : Fintype.card H = 3*n)
    (hk : 3^(i+2) ≤ n) (ha : A.card ≤ 3*i) (hc : 5*(∑ a, C a)+48 ≤ 24*n + 16*i) :
    ∃ x : H, x ∉ A ∧ J x ∉ A ∧ J (J x) ∉ A ∧
      (Outside π A x ∨ Outside π A (J x)) ∧
      (Outside π A x ∨ Outside π A (J (J x))) ∧
      (Outside π A (J x) ∨ Outside π A (J (J x))) ∧ C x < 2 := by
  let w (x : H) := (if x ∈ A then 1 else 0) + (if π x ∈ A.image π then 1 else 0)
  have sw : ∑ x, w x ≤ 4*A.card := by
    have := fiber_bound A ht
    simp only [w,sum_add_distrib,sum_boole,Nat.cast_id,show univ.filter (fun x => x ∈ A) = A by ext; simp]
    omega
  let F := fun x => w x + w (J x) + w (J (J x)) + C x
  have room := trial_room i
  have sc : ∑ x, F x < ∑ _x : H, 2 := by
    change ∑ x, (w x + w (J x) + w ((J.trans J) x) + C x) < _
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,Equiv.sum_comp J w,
      Equiv.sum_comp (J.trans J) w,sum_const_nat (m:=2) (fun _ _ => rfl),card_univ]
    omega
  obtain ⟨x,_,hx⟩ := exists_lt_of_sum_lt sc
  unfold F at hx
  have no (a : H) (h : w a < 2) : a ∉ A := by
    intro m
    simp only [w,ite_eq_left m,ite_eq_left (mem_image_of_mem π m)] at h
    omega
  have no2 (a b : H) (h : w a + w b < 2) : Outside π A a ∨ Outside π A b := by
    by_contra! he
    unfold Outside at he
    push Not at he
    simp only [w,he.1,he.2,ite_true] at h
    omega
  exact ⟨x,no _ (by omega),no _ (by omega),no _ (by omega),
    no2 _ _ (by omega),no2 _ _ (by omega),no2 _ _ (by omega),by omega⟩

end HamOdd.Proj

end

section


namespace HamOdd.Proj.Bid
open Finset Equiv

variable {H Q : Type} [DecidableEq H] [DecidableEq Q] {π : H → Q}
  {P J : Perm H} {q : Q} {E : Finset H}

def unit (u v : H) : ℕ := if v=u then 1 else 0

def price (J : Perm H) (u a : H) : ℕ :=
  unit u a + 2*unit u (J a) + unit u (J (J a))

def hits (J : Perm H) (a u : H) := a=u ∨ J a=u ∨ J (J a)=u

def inner (π : H → Q) (P : Perm H) (q : Q) (e : H) := if π e = q then e else P e

def outer (π : H → Q) (P : Perm H) (q : Q) (e : H) := if π e = q then P e else e

lemma price_sum [Fintype H] (J : Perm H) (u : H) : ∑ a, price J u a = 4 := by
  have hu : ∑ a, unit u a = 1 := by simp [unit]
  change ∑ a, (unit u a + 2*unit u (J a) + unit u ((J.trans J) a)) = _
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,Equiv.sum_comp J (unit u),
    Equiv.sum_comp (J.trans J) (unit u),hu]
  decide

lemma price_hits {a u : H} (h : 0 < price J u a) : hits J a u := by
  unfold price unit at h
  unfold hits
  split_ifs at h <;> grind only

omit [DecidableEq H] in
lemma hit_mem {a u : H} (h : hits J a u) : π u ∈ trialSet π J a := by
  simp only [trialSet,mem_insert,mem_singleton]
  unfold hits at h
  grind only

lemma price_pair [Fintype H] (hjc : J.IsCycleOn Set.univ) (hs : 9 ≤ Fintype.card H)
    {u v : H} (hne : u ≠ v) : ∑ a, min (price J u a) (price J v a) ≤ 2 := by
  let W := Place.win J u ∩ Place.win J v
  have hw : W.card ≤ 2 := by
    by_contra! h
    have l : W=Place.win J u := eq_of_subset_of_card_le inter_subset_left
      ((Place.win_card _ _).trans h)
    have r : W=Place.win J v := eq_of_subset_of_card_le inter_subset_right
      ((Place.win_card _ _).trans h)
    exact hne (Place.win_inj hjc hs (l.symm.trans r))
  have bound (a : H) : min (price J u a) (price J v a) ≤ if a ∈ W then 1 else 0 := by
    split
    · have h := Place.lengths hjc hs a
      have low (w : H) (hw : J a ≠ w) : price J w a ≤ 1 := by
        unfold price unit
        split_ifs <;> grind only
      by_cases hu : J a=u
      · exact (min_le_right _ _).trans (low v (hu.symm ▸ hne))
      exact (min_le_left _ _).trans (low u hu)
    next h =>
      by_contra! h'
      rw [lt_min_iff] at h'
      exact h (mem_inter.mpr ⟨(Place.win_mem _ _ _).mpr (price_hits h'.1),
        (Place.win_mem _ _ _).mpr (price_hits h'.2)⟩)
  exact (sum_le_sum (s := univ) (fun a _ => bound a)).trans (by simpa using hw)

lemma singleton (P J : Perm H) (e a : H) :
    cost P J {e} a = price J e a + price J (P e) a := by
  have hv (v : H) : incid P {e} v = unit e v + unit (P e) v := by
    simp only [incid,mem_singleton,unit]
    simp only [show P⁻¹ v=e ↔ v=P e from P.symm_apply_eq]
  simp only [cost,hv,price]
  omega

lemma sum_price (π : H → Q) (P J : Perm H) (q : Q) (e a : H) :
    cost P J {e} a = price J (inner π P q e) a + price J (outer π P q e) a := by
  rw [singleton,inner,outer]
  split <;> omega

lemma upper (π : H → Q) (P J : Perm H) (e a : H) :
    trial π P J e a ≤ cost P J {e} a := by
  unfold trial
  split <;> omega

omit [DecidableEq H] in
lemma inside {e : H} (he : π e=q ∨ π (P e)=q) : π (inner π P q e)=q := by
  unfold inner
  split <;> grind only

omit [DecidableEq H] in
lemma incident (π : H → Q) (P : Perm H) (q : Q) (e : H) :
    inner π P q e=e ∧ outer π P q e=P e ∨ inner π P q e=P e ∧ outer π P q e=e := by
  unfold inner outer
  split <;> simp

lemma bound_in (P : Perm H) {a : H} (h : q ∈ trialSet π J a) (e : H) :
    trial π P J e a ≤ price J (inner π P q e) a ∨ π (inner π P q e) ≠ q := by
  by_cases qe : π (inner π P q e)=q
  · left
    by_cases out : 0 < price J (outer π P q e) a
    · have hi : π (inner π P q e) ∈ trialSet π J a := by rw [qe]; exact h
      have ho : π (outer π P q e) ∈ trialSet π J a := hit_mem (price_hits out)
      have pair := incident π P q e
      rw [trial,ite_eq_left (by grind only)]
      exact Nat.zero_le _
    apply (upper π P J e a).trans
    rw [sum_price π P J q]
    omega
  exact Or.inr qe

lemma bound_out {a e : H} (h : q ∉ trialSet π J a) (he : π e=q ∨ π (P e)=q) :
    trial π P J e a ≤ price J (outer π P q e) a := by
  apply (upper π P J e a).trans
  rw [sum_price π P J q]
  have hn : ¬ 0 < price J (inner π P q e) a := by
    intro x
    have e' : π (inner π P q e) ∈ trialSet π J a := hit_mem (price_hits x)
    exact h ((inside he) ▸ e')
  omega

end HamOdd.Proj.Bid

end

section


namespace HamOdd.Proj
open Finset Equiv
variable {H Q : Type} [DecidableEq H] [DecidableEq Q] {π : H → Q}
    {P J : Perm H} {q : Q} {E : Finset H}

namespace Bid

omit [DecidableEq H] in
lemma outer_ne (hp : ∀ v, π v ≠ π (P v) ∧ π v ≠ π (P (P v)) ∧ π (P v) ≠ π (P (P v)))
    (he : ∀ e ∈ E, π e=q ∨ π (P e)=q) :
    Set.InjOn (outer π P q) E := by
  intro e me f mf eq
  have he' := Bid.inside (he _ me)
  have hf' := Bid.inside (he _ mf)
  have h1 := (hp e).2.1
  have h2 := (hp f).2.1
  have h3 := incident π P q e
  have h4 := incident π P q f
  have inj := P.injective
  grind only [Function.Injective]

lemma inner_small (hj : ∀ v, π v ≠ π (J v) ∧ π v ≠ π (J (J v)) ∧ π (J v) ≠ π (J (J v)))
    (he : ∀ e ∈ E, π e=q ∨ π (P e)=q) {a : H}
    (h : q ∈ trialSet π J a) (m : ∀ e ∈ E, 0 < trial π P J e a) : E.card ≤ 2 := by
  obtain ⟨u,hu,eq⟩ : ∃ u, hits J a u ∧ π u=q := by
    simp only [trialSet,mem_insert,mem_singleton] at h
    rcases h with h|h|h
    · exact ⟨a,Or.inl rfl,h.symm⟩
    · exact ⟨J a,Or.inr (Or.inl rfl),h.symm⟩
    · exact ⟨J (J a),Or.inr (Or.inr rfl),h.symm⟩
  have sub : E ⊆ {u,P.symm u} := by
    intro e me
    have qi := Bid.inside (he e me)
    have hx := price_hits ((m _ me).trans_le ((bound_in P h e).resolve_right (not_not.mpr qi)))
    have equ : inner π P q e=u := by
      have := hj a
      unfold hits at hu hx
      grind only
    have := incident π P q e
    simp only [mem_insert,mem_singleton,P.eq_symm_apply]
    grind only
  exact (card_le_card sub).trans (by
    simpa only [card_singleton] using card_insert_le u ({P.symm u} : Finset H))

lemma outer_small (hp : ∀ v, π v ≠ π (P v) ∧ π v ≠ π (P (P v)) ∧ π (P v) ≠ π (P (P v)))
    (he : ∀ e ∈ E, π e=q ∨ π (P e)=q) {a : H}
    (h : q ∉ trialSet π J a) (m : ∀ e ∈ E, 0 < trial π P J e a) : E.card ≤ 3 := by
  have sub : E.image (outer π P q) ⊆ [a,J a,J (J a)].toFinset := by
    intro v hv
    obtain ⟨e,me,rfl⟩ := mem_image.mp hv
    have hx := price_hits ((m _ me).trans_le (bound_out h (he e me)))
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
    unfold hits at hx
    grind only
  rw [← card_image_of_injOn (outer_ne hp he)]
  exact (card_le_card sub).trans (List.toFinset_card_le _)

end Bid

open Bid

theorem trials [Fintype H]
    (hp : ∀ v, π v ≠ π (P v) ∧ π v ≠ π (P (P v)) ∧ π (P v) ≠ π (P (P v)))
    (hj : ∀ v, π v ≠ π (J v) ∧ π v ≠ π (J (J v)) ∧ π (J v) ≠ π (J (J v)))
    (hjc : J.IsCycleOn Set.univ) (hs : 9 ≤ Fintype.card H)
    (q : Q) (E : Finset H) (hn : E.Nonempty) (hc : E.card ≤ 6)
    (he : ∀ e ∈ E, π e=q ∨ π (P e)=q) :
    ∃ g : H → H, (∀ a,g a ∈ E) ∧ 5*(∑ a,trial π P J (g a) a)+8*E.card ≤ 48 := by
  choose g hg gm using fun a => exists_min_image E (fun e => trial π P J e a) hn
  refine ⟨g,hg,?_⟩
  let W := fun a => trial π P J (g a) a
  have low (a : H) (ha : 0 < W a) (e : H) (me : e ∈ E) :
      0 < trial π P J e a := ha.trans_le (gm a e me)
  have hi (a : H) (e : H) (me : e ∈ E) (h : q ∈ trialSet π J a) :
      W a ≤ price J (inner π P q e) a :=
    (gm a e me).trans ((bound_in P h e).resolve_right (not_not.mpr (Bid.inside (he _ me))))
  have ho (a : H) (e : H) (me : e ∈ E) (h : q ∉ trialSet π J a) :
      W a ≤ price J (outer π P q e) a := (gm a e me).trans (bound_out h (he e me))
  change 5*(∑ a,W a)+8*E.card ≤ 48
  obtain ⟨e,me⟩ := hn
  by_cases h1 : E.card ≤ 1
  · have h : (∑ a,W a) ≤ ∑ a, (price J e a + price J (P e) a) := by
      refine sum_le_sum fun a _ => ?_
      rw [← Bid.singleton]
      exact (gm a e me).trans (upper _ _ _ _ _)
    rw [sum_add_distrib,price_sum,price_sum] at h
    omega
  by_cases h2 : E.card ≤ 2
  · obtain ⟨f,mf,nef⟩ := exists_mem_ne (show 1 < E.card by omega) e
    have ne := (outer_ne hp he).ne mf me nef
    have h : (∑ a,W a) ≤ ∑ a, (price J (inner π P q e) a +
        min (price J (outer π P q f) a) (price J (outer π P q e) a)) := by
      refine sum_le_sum fun a _ => ?_
      by_cases h : q ∈ trialSet π J a
      · exact (hi _ e me h).trans (Nat.le_add_right _ _)
      exact (le_min (ho _ f mf h) (ho _ e me h)).trans (Nat.le_add_left _ _)
    rw [sum_add_distrib,price_sum] at h
    have := price_pair hjc hs ne
    omega
  have hout (a : H) (h : 0 < W a) : q ∉ trialSet π J a :=
    fun v => h2 (inner_small hj he v (low a h))
  by_cases h3 : E.card ≤ 3
  · have h : (∑ a,W a) ≤ ∑ a, price J (outer π P q e) a := by
      refine sum_le_sum fun a _ => ?_
      rcases Nat.eq_zero_or_pos (W a) with h|h
      · exact h ▸ Nat.zero_le _
      exact ho _ e me (hout a h)
    rw [price_sum] at h
    omega
  have zero : (∑ a,W a) = 0 := by
    apply sum_eq_zero
    intro a _
    by_contra! h
    have ha := Nat.pos_of_ne_zero h
    exact h3 (outer_small hp he (hout _ ha) (low a ha))
  omega

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Equiv Finset

variable {H Q : Type} [Fintype H] [Fintype Q] [DecidableEq H] [DecidableEq Q]
  {π : H → Q} {k : ℕ} {p : Fin k → Perm H} {m i : Fin k} {S : Finset (Fin k)}
  {x : Fin k → H} {E : Finset H} {D : H → Finset H}

omit [Fintype H] [Fintype Q] [DecidableEq Q] in
lemma link_endpoints (π : H → Q) (p : Fin k → Perm H) (S : Finset (Fin k)) (x : Fin k → H) :
    Endpoints π (links π p S x) (blocked p S x) := by
  have ok (i) (mi : i ∈ S) (b) (m : slot p x i b) :
      ∃ a ∈ blocked p S x, π a = π b := ⟨b,mem_blocked.mpr ⟨_,mi,m⟩,rfl⟩
  rintro _ _ ⟨i,mi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨ok _ mi _ (Or.inl rfl),ok _ mi _ (Or.inr (Or.inl rfl))⟩
  · exact ⟨ok _ mi _ (Or.inr (Or.inl rfl)),ok _ mi _ (Or.inr (Or.inr rfl))⟩

omit [Fintype Q] [DecidableEq Q] in
lemma incid_clean {P : Perm H} {U A : Finset H} {z : H} (hz : z ∈ A)
    (sub : U ⊆ E ∪ clean P A) : incid P U z ≤ incid P E z := by
  have h1 (m : z ∈ U) : z ∈ E :=
    (mem_union.mp (sub m)).resolve_right (fun v => (in_clean.mp v).1 hz)
  have h2 (m : P⁻¹ z ∈ U) : P⁻¹ z ∈ E :=
    (mem_union.mp (sub m)).resolve_right (fun v => (in_clean.mp v).2 (by simpa using hz))
  unfold incid
  apply Nat.add_le_add <;> split_ifs <;> grind

omit [Fintype H] [DecidableEq H] in
lemma inside_all (π : H → Q) (P : Perm H) (E : Finset H) :
    inside π P E univ = E := by ext x; simp [inside]

lemma Ready.rebuild (h : Ready π p m S x E) (nm : m ∉ S)
    (b : Build π (p m) (p i) (blocked p S x) E (links π p S x) univ D)
    (a : H) : Ready π p m S x (D a) := by
  have conn : Connected π (π ∘ p m) (links π p S x) (D a) :=
    fun f hf fe u v => b.reach a f hf fe u (mem_univ _) v (mem_univ _)
  refine ⟨h.apart,?_,fun m => (nm m).elim,?_,conn⟩
  · intro j mj ne
    have le (z) (mz : slot p x j z) : incid (p m) (D a) z ≤ incid (p m) E z :=
      incid_clean (mem_blocked.mpr ⟨j,mj,mz⟩) (b.usable a)
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (le _ (Or.inl rfl))
      (Nat.mul_le_mul_left 2 (le _ (Or.inr (Or.inl rfl))))) (le _ (Or.inr (Or.inr rfl))))
      (h.cheap j mj ne)
  · have ub := b.number a
    rw [inside_all] at ub
    have lb := conn.card_bound
    have c := h.count
    omega

lemma Ready.pick [Nonempty Q] (h : Ready π p m S x E) (hp : GoodProj π p)
    (cyc : (p i).IsCycleOn Set.univ) (nm : m ∉ S) (ni : i ∉ S)
    (ht : ∀ q, Nat.card (π ⁻¹' {q}) = 3) (size : Fintype.card H = 3*Fintype.card Q)
    (hn : 3^(S.card+2) ≤ Fintype.card Q) : ∃ y T, Ready π p m (insert i S) y T := by
  have nQ : 9 ≤ Fintype.card Q := (show 3^2 ≤ 3^(S.card+2) from
    Nat.pow_le_pow_right (by decide) (by omega)).trans hn
  have nH : 9 ≤ Fintype.card H := by omega
  have pick : Picker π (p m) (p i) := trials (hp m) (hp i) cyc nH
  obtain ⟨D,b⟩ := build_all (fun u => (hp m u).1) ht pick (link_endpoints π p S x) h.conn
  have bound : 5*(∑ a, bill π (p m) (p i) D a)+48 ≤ 24*Fintype.card Q + 16*S.card := by
    have bb := b.budget
    rw [inside_all,inside_all,card_univ] at bb
    have cl := clean_card (p m) (blocked p S x)
    have bl := blocked_card p S x
    have count := h.count
    omega
  obtain ⟨a,nx,ny,nz,xy,xz,yz,cheap⟩ := choose_cost (p i) (blocked p S x)
    (bill π (p m) (p i) D) ht size hn (blocked_card p S x) bound
  exact (h.rebuild nm b a).extendSides hp nm ni a nx ny nz xy xz yz (fun _ => cheap)

end HamOdd.Proj

end

section


namespace HamOdd.Proj
open Equiv Finset

variable {H Q : Type} [Fintype H] [Fintype Q] [DecidableEq H]
  {k : ℕ} {π : H → Q} {p : Fin k → Perm H} {m : Fin k}

lemma partial_three (hp : GoodProj π p) (hs : Function.Surjective π)
    (cyc : ∀ i, (p i).IsCycleOn Set.univ) (hn : 3^k ≤ Fintype.card Q)
    (fsize : ∀ q, Nat.card (π ⁻¹' {q}) = 3) (size : Fintype.card H = 3*Fintype.card Q)
    (S : Finset (Fin k)) (nm : m ∉ S) : ∃ x E, Ready π p m S x E := by
  classical
  have qpos : 0 < Fintype.card Q := lt_of_lt_of_le (by positivity) hn
  let _ := Fintype.card_pos_iff.mp qpos
  let _ := Fintype.card_pos_iff.mp (show 0 < Fintype.card H by rw [size]; positivity)
  induction S using Finset.induction_on with
  | empty =>
    let x : Fin k → H := fun _ => Classical.arbitrary H
    obtain ⟨E,hc,cs⟩ := initial (cyc m) hs (links π p ∅ x)
    exact ⟨x,E,⟨by simp,by simp,by simp,by simpa using cs,hc⟩⟩
  | @insert i S ni ih =>
    have ms : m ∉ S := fun e => nm (mem_insert_of_mem e)
    obtain ⟨x,E,h⟩ := ih ms
    have le : S.card + 2 ≤ k := by
      have b := card_le_univ (insert m (insert i S))
      rw [card_insert_of_notMem nm,card_insert_of_notMem ni,Fintype.card_fin] at b
      exact b
    exact h.pick hp (cyc i) ms ni fsize size
      ((Nat.pow_le_pow_right (by decide : 0 < 3) le).trans hn)

theorem three {A B : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [Fintype B] {τ : A} {π : A →+ B} {k : ℕ} {p : Fin k → Perm A}
    (ht : addOrderOf τ = 3) (hk : 2 ≤ k) (hn : 3^k ≤ Fintype.card B)
    (hs : Function.Surjective π) (ker : π.ker = AddSubgroup.zmultiples τ)
    (hp : ∀ i, (p i).IsCycleOn Set.univ)
    (he : ∀ i x, π (p i x) ≠ π x ∧ π (p i x) ≠ π ((p i)⁻¹ x)) :
    Nonempty (Bundle p π) := by
  classical
  let m : Fin k := ⟨0,by omega⟩
  have proj := projection (π:=π) (p:=p) he
  have size := group_size hs ker
  rw [ht,mul_comm] at size
  have fsize (q : B) : Nat.card (π ⁻¹' {q}) = 3 := (fiber_size hs ker q).trans ht
  obtain ⟨x,E,h⟩ := partial_three proj hs hp hn fsize size (univ.erase m) (notMem_erase _ _)
  exact finish_main proj (by omega) hn (fiber_size hs ker) (group_size hs ker) h

end HamOdd.Proj

end

section


namespace HamOdd
lemma third_direction : ThreeBundles := by
  classical
  intro H Q _ _ _ _ _ τ π k p ht hk ho hn hs ker hp hd he
  exact Proj.three ht hk hn hs ker hp he
end HamOdd

end


theorem Conjectures.AbelianCayleyHamilton.OddOrderMinimalGen : (
by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
    fun {A} _ S k =>
      1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
      AddSubgroup.closure (S : Set A) = ⊤
  exact ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    Odd (Fintype.card A) → IsValidCayleyGen S k →
    (∀ s ∈ S, AddSubgroup.closure ((S \ {s, -s} : Finset A) : Set A) ≠ ⊤) →
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k
) :=
  oddMinimalH (HamOdd.merge_of_plan (HamOdd.oddTwisted HamOdd.third_direction))
