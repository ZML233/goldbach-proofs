import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.PlaceFour

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

namespace Net
open HamOdd.Thin Sat
variable {I Q : Type} {P : Perm Q} {p : I → Perm Q} {a : I → Q}
  {cap : Q → Prop} {cycle : Prop} {U₀ U : Finset Q} {x y : Q}

def Mark (p : I → Perm Q) (a : I → Q) (S : Finset I) (x : Q) :=
  ∃ i ∈ S, group (p i) (a i) x
def Bond (p : I → Perm Q) (a : I → Q) (S : Finset I) (x y : Q) :=
  ∃ i ∈ S, group (p i) (a i) x ∧ p i x = y

structure Thin (P : Perm Q) (U₀ U : Finset Q) (W : Q → Prop) : Prop where
  touch : ∀ y, W y → missing P U y
  preserve : ∀ e ∈ U₀, ¬W e → ¬W (P e) → e ∈ U
  labels : ∀ d, (∀ e, e ∉ U₀ → e=d) → Labeled P U d W

lemma Thin.start (P : Perm Q) (U₀ : Finset Q) : Thin P U₀ U₀ (fun _ => False) := by
  refine ⟨fun _ h => h.elim,fun _ h _ _ => h,fun d hd => ⟨id,?_,?_⟩⟩
  · exact fun e h ne => (ne (hd e h)).elim
  · intros; assumption

lemma Thin.add [DecidableEq Q] {W : Q → Prop} (h : Thin P U₀ U W)
    {e} (he : e ∈ U) (hy : e=y ∨ P e=y) (hn : ¬W y) :
    Thin P U₀ (U.erase e) (fun v => v=y ∨ W v) := by
  constructor
  · rintro v (rfl|m)
    · exact ⟨e,notMem_erase _ _,hy⟩
    exact missing_mono (erase_subset _ _) (h.touch v m)
  · intro u hu x z
    exact mem_erase.mpr ⟨by rintro rfl; tauto,h.preserve u hu (fun m => x (.inr m)) (fun m => z (.inr m))⟩
  exact fun d hd => (h.labels d hd).add he hy hn

lemma Thin.equiv {W Z : Q → Prop} (h : Thin P U₀ U W)
    (eq : ∀ x, W x ↔ Z x) : Thin P U₀ U Z :=
  ⟨fun q m => h.touch _ ((eq _).mpr m),
   fun e he h₁ h₂ => h.preserve e he (mt (eq _).mp h₁) (mt (eq _).mp h₂),
   fun d hd => (h.labels d hd).mono fun _ => (eq _).mp⟩

lemma Thin.unique {W : Q → Prop} (h : Thin P U₀ U W)
    {y e f} (m : W y) (he : e ∈ U) (hf : f ∈ U)
    (ie : Incident P e y) (ic : Incident P f y) : e=f := by
  obtain ⟨g,hg,ig⟩ := h.touch _ m
  have a : e≠g := fun t => hg (t ▸ he)
  have b : f≠g := fun t => hg (t ▸ hf)
  have inj := P.injective
  unfold Incident at ie ic
  grind only [Function.Injective]

variable [Fintype I]
lemma shrink (pos : Place.Four P p a) (space : ∀ i, Space (p i) (a i))
    (init : Good P U₀ (fun _ _ => False) cap cycle) (S : Finset I) :
    ∃ U, U.card + 3*S.card = U₀.card ∧ Thin P U₀ U (Mark p a S) ∧
      Good P U (Bond p a S) cap cycle := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨U₀,by simp,(Thin.start P U₀).equiv (by simp [Mark]),init.change ?_⟩
    exact fun _ _ h => h.elim
  | @insert i S hi ih =>
    obtain ⟨U,hu,thin,net⟩ := ih
    let A := a i
    let B := p i A
    let C := p i B
    let D := p i C
    have dis (x) (hx : area (p i) A true x) (j) (hj : j ∈ S) :
        ¬area (p j) (a j) true x :=
      (pos.apart i j (fun t => hi (t.symm ▸ hj))).1 x hx
    have neither (x) (hx : group (p i) A x) :
        ¬Mark p a S x ∧ (∀ u z, Bond p a S u z → u ≠ x ∧ z ≠ x) := by
      have hx' := dis x (.inl hx)
      refine ⟨fun ⟨j,hj,w⟩ => hx' j hj (.inl w),?_⟩
      rintro u z ⟨j,hj,w,rfl⟩
      have on : area (p j) (a j) true (p j u) := by
        rcases w with rfl|rfl|rfl
        · exact .inl (.inr (.inl rfl))
        · exact .inl (.inr (.inr rfl))
        · exact .inr ⟨rfl,rfl⟩
      exact ⟨fun e => hx' j hj (e ▸ (show area (p j) (a j) true u from .inl w)),
        fun e => hx' j hj (e ▸ on)⟩
    have nA := neither A (.inl rfl)
    have nB := neither B (.inr (.inl rfl))
    have nC := neither C (.inr (.inr rfl))
    have hs := space i
    obtain ⟨e,he,ey,k⟩ := net.dropOne (x:=D) (y:=C) hs.cd.symm nC.2
    obtain ⟨t,ht,ty,l⟩ := k.dropOne (x:=C) (y:=B) hs.bc.symm (by
      rintro u z (g|⟨rfl,rfl⟩)
      · exact nB.2 _ _ g
      exact ⟨hs.bd.symm,hs.bc.symm⟩)
    obtain ⟨u,hu',uy,m⟩ := l.dropOne (x:=B) (y:=A) hs.ab.symm (by
      rintro u z ((g|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)
      · exact nA.2 _ _ g
      · exact ⟨hs.ad.symm,hs.ac.symm⟩
      exact ⟨hs.ac.symm,hs.ab.symm⟩)
    have keep := ((thin.add he ey nC.1).add ht ty (not_or.mpr ⟨hs.bc,nB.1⟩)).add hu' uy
      (not_or.mpr ⟨hs.ab,not_or.mpr ⟨hs.ac,nA.1⟩⟩)
    refine ⟨_,?_,keep.equiv ?_,?_⟩
    · rw [card_insert_of_notMem hi]
      have := card_erase_add_one he
      have := card_erase_add_one ht
      have := card_erase_add_one hu'
      omega
    · intro q
      simp only [Mark,group,mem_insert,A,B,C]
      grind only
    refine ⟨?_,?_⟩
    · intro f h z
      apply m.conn f h
      rintro q r (((⟨j,hj,w,g⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)
      · exact z q r ⟨j,mem_insert_of_mem hj,w,g⟩
      · exact (z C D ⟨i,mem_insert_self _ _,.inr (.inr rfl),rfl⟩).symm
      · exact (z B C ⟨i,mem_insert_self _ _,.inr (.inl rfl),rfl⟩).symm
      · exact (z A B ⟨i,mem_insert_self _ _,.inl rfl,rfl⟩).symm
    intro c f nf h z
    have back (x y) (hy : Bond p a (insert i S) x y) : f y = -f x := by
      rw [z _ _ hy,neg_neg]
    apply m.signed c f nf h
    rintro q r (((⟨j,hj,w,g⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)
    · exact z q r ⟨j,mem_insert_of_mem hj,w,g⟩
    · exact back C D ⟨i,mem_insert_self _ _,.inr (.inr rfl),rfl⟩
    · exact back B C ⟨i,mem_insert_self _ _,.inr (.inl rfl),rfl⟩
    · exact back A B ⟨i,mem_insert_self _ _,.inl rfl,rfl⟩

lemma done [DecidableEq Q] (pos : Place.Four P p a) (space : ∀ i, Space (p i) (a i))
    (init : Good P U₀ (fun _ _ => False) cap cycle) :
    ∃ U, U.card + 3*Fintype.card I = U₀.card ∧ Thin P U₀ U (Mark p a univ) ∧
      Good P U (Family.arcs p (fun i => field (p i) (a i) true)) cap cycle := by
  obtain ⟨U,card,t,g⟩ := shrink pos space init univ
  rw [card_univ] at card
  refine ⟨U,card,t,g.change ?_⟩
  rintro x y ⟨j,_,h,e⟩
  exact ⟨j,by simpa [field,group] using h,e⟩

end Net

end EvenLift
