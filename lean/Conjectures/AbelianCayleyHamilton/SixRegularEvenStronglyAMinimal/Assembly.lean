import Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal.Wide
import Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal.Chain
import Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal.Quad
import Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal.Mixed
import Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal.MixedShort
import Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal.EvenFibres
import Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal.Cross
import Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal.Tiny
import Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal.Short
import Conjectures.AbelianCayleyHamilton.SixRegularEvenStronglyAMinimal.Rows

namespace WideCase.LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] [Fintype A] [Fintype Q]
  {n m : ℕ} [NeZero m] {a : A} {π : A → Q} {B C : Perm A} {p q : Perm Q}
  {G : SimpleGraph A} {u v : Fin m}

lemma odd_counts (f : Fibers a π m) (fr : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q) (hn : n=Fintype.card Q) (h5 : 5 ≤ n)
    (em : Even m ∨ Even n)
    (pos : p=q ∨ p=q⁻¹ ∨ (∀ x, q x≠p x ∧ q x≠p⁻¹ x))
    (hu : (B^n) 0=0+rung f.size u) (hv : (C^n) 0=0+rung f.size v)
    (ou : Odd (count u)) (ov : Odd (count v)) : PermDecomp G 3 := by
  have both (j : Fin m) (e : (B^n) 0=0+rung f.size j ∨ (C^n) 0=0+rung f.size j) :
      Odd (count j) := by
    rcases e with e|e
    · rw [rung_inj f.size (add_left_cancel (e.symm.trans hu))]; exact ou
    rw [rung_inj f.size (add_left_cancel (e.symm.trans hv))]; exact ov
  by_cases s : n=5 ∨ n=7
  · have ev : Even m := em.resolve_right (by rw [Nat.even_iff];omega)
    exact TinyCase.LiftSix.tiny hn ev ⟨fr.sep,fr.adj⟩ ⟨f.width,f.size,f.onto,f.eq⟩
      ⟨b.cyc,b.proj,b.step⟩ ⟨c.cyc,c.proj,c.step⟩ s pos both
  subst n
  exact ShortCase.LiftSix.oddTurns (by omega) (.inl (by omega)) pos
    ⟨fr.sep,fr.adj⟩ ⟨f.width,f.size,f.onto,f.eq⟩
    ⟨b.cyc,b.proj,b.step⟩ ⟨c.cyc,c.proj,c.step⟩ (.inr both)

lemma unlike_counts (f : Fibers a π m) (fr : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q) (hn : n=Fintype.card Q) (h5 : 5 ≤ n)
    (ok : Odd n ∨ (p=q ∨ p=q⁻¹))
    (hu : (B^n) 0=0+rung f.size u) (hv : (C^n) 0=0+rung f.size v)
    (eu : Even (count u)) (ov : Odd (count v)) : PermDecomp G 3 := by
  have em : Even m := even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp eu).trans (count_law f.width u).2)
  rcases Nat.even_or_odd n with en|on
  · have h6 : 6 ≤ n := by rw [Nat.even_iff] at en;omega
    exact MixedCase.LiftSix.mixed hn (.inr ⟨h6,ok.resolve_left (by
      rw [Nat.odd_iff];rw [Nat.even_iff] at en;omega)⟩) en
      ⟨f.width,f.size,f.onto,f.eq⟩ ⟨fr.sep,fr.adj⟩
      ⟨b.cyc,b.proj,b.step⟩ ⟨c.cyc,c.proj,c.step⟩ hu hv eu ov
  exact CrossCase.LiftSix.splitCycles hn h5 on em ⟨f.width,f.size,f.onto,f.eq⟩
    ⟨fr.sep,fr.adj⟩ ⟨b.cyc,b.proj,b.step⟩ ⟨c.cyc,c.proj,c.step⟩ hu hv eu ov

lemma even_counts (f : Fibers a π m) (fr : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q) (hn : n=Fintype.card Q) (h5 : 5 ≤ n)
    (ok : Odd n ∨ (p=q ∨ p=q⁻¹))
    (hu : (B^n) 0=0+rung f.size u) (hv : (C^n) 0=0+rung f.size v)
    (eu : Even (count u)) (ev : Even (count v)) : PermDecomp G 3 := by
  have em : Even m := even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp eu).trans (count_law f.width u).2)
  rcases Nat.even_or_odd n with en|on
  · have qp := ok.resolve_left (by rw [Nat.odd_iff];rw [Nat.even_iff] at en;omega)
    exact ChainCase.LiftSix.Band.parallel ⟨f.width,f.size,f.onto,f.eq⟩ ⟨fr.sep,fr.adj⟩
      ⟨b.cyc,b.proj,b.step⟩ ⟨c.cyc,c.proj,c.step⟩ qp hn (by omega) en em
      hu hv (.inr eu) (.inr ev)
  have g : EvenCase.LiftSix.Fibers a π m := ⟨f.width,f.size,f.onto,f.eq⟩
  have l : EvenCase.LiftSix.Cover a π B p := ⟨b.cyc,b.proj,b.step⟩
  have r : EvenCase.LiftSix.Cover a π C q := ⟨c.cyc,c.proj,c.step⟩
  have ue : Even u.val := even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp eu).trans (((count_law f.width u).1 u).mp (mem_zmultiples _)))
  have ve : Even v.val := even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp ev).trans (((count_law f.width v).1 v).mp (mem_zmultiples _)))
  obtain ⟨s,ls⟩ := l.stripe g hn h5 em u hu ue
  obtain ⟨t,rt⟩ := r.stripe g hn h5 em v hv ve
  exact EvenCase.LiftSix.striped g ⟨fr.sep,fr.adj⟩ l r ls rt hn h5 on

theorem assembled [DecidableEq A] (S : Finset A)
    (order : Even (Fintype.card A))
    (hv : (0:A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 6 ∧ closure (S : Set A) = ⊤)
    (ht : ∀ s ∈ S, s+s ≠ 0)
    (he : ∃ a ∈ S, 5 * addOrderOf a ≤ Fintype.card A ∧
      (Odd (zmultiples a).index ∨ Odd (addOrderOf a) ∨
        ∀ x ∈ S, ∀ y ∈ S, x+x ∉ zmultiples a → y+y ∉ zmultiples a →
          y-x ∈ zmultiples a ∨ -y-x ∈ zmultiples a) ∧
      ∀ s ∈ S, s ≠ a → s ≠ -a → s+s ∉ zmultiples a) :
    HasHamiltonDecomp (addCayley (S : Set A)) 3 := by
  obtain ⟨hz,hs,hn,hg⟩ := hv
  obtain ⟨a,ha,hq,alt,hi⟩ := he
  obtain ⟨b,c,h,ub,uc,eq⟩ := select ha hz hs hn hg ht hi
  apply (perm_iff _ _ (by have := Finset.card_le_univ S;omega)).mpr
  rw [eq]
  refine reduce h ?_ ub uc
  intro _ π B C p q G _ sur ker hp hc pos dis adj
  have card : Fintype.card (A ⧸ zmultiples a) * addOrderOf a = Fintype.card A := by
    rw [←Nat.card_eq_fintype_card,←AddSubgroup.index_eq_card,←Nat.card_zmultiples,
      (zmultiples a).index_mul_card,Nat.card_eq_fintype_card]
  have h5 := Nat.le_of_mul_le_mul_right (hq.trans_eq card.symm) (addOrderOf_pos a)
  rw [←card,Nat.even_mul] at order
  rw [AddSubgroup.index_eq_card,Nat.card_eq_fintype_card] at alt
  let _ : NeZero (addOrderOf a) := ⟨(addOrderOf_pos a).ne'⟩
  have f : Fibers a π (addOrderOf a) :=
    ⟨HamFour.order_ge_three (mt neg_eq_iff_add_eq_zero.mp (ht a ha)),rfl,sur,ker⟩
  have fr : Frame a B C G := ⟨dis,adj⟩
  obtain ⟨u,hu⟩ := hp.turn f rfl 0
  obtain ⟨v,hv⟩ := hc.turn f rfl 0
  have ok (w : Even (addOrderOf a)) : Odd (Fintype.card (A ⧸ zmultiples a)) ∨ p=q ∨ p=q⁻¹ := by
    rcases alt with x|x|x
    · exact .inl x
    · exact (Nat.not_even_iff_odd.mpr x w).elim
    rcases pos with ⟨z,_⟩|⟨_,l,r,_⟩
    · exact .inr z
    have hb : b∈S := by change b∈(S:Set A); rw [eq];simp
    have hc' : c∈S := by change c∈(S:Set A); rw [eq];simp
    exact ((x b hb c hc' ub uc).elim (fun t => l ((ker _ _).mpr t)) (fun t => r ((ker _ _).mpr t))).elim
  have em (i : Fin (addOrderOf a)) (e : Even (count i)) : Even (addOrderOf a) :=
    even_iff_two_dvd.mpr ((even_iff_two_dvd.mp e).trans (count_law f.width i).2)
  rcases Nat.even_or_odd (count u) with eu|ou <;> rcases Nat.even_or_odd (count v) with ev|ov
  · exact even_counts f fr hp hc rfl h5 (ok (em u eu)) hu hv eu ev
  · exact unlike_counts f fr hp hc rfl h5 (ok (em u eu)) hu hv eu ov
  · have sw : Odd (Fintype.card (A ⧸ zmultiples a)) ∨ q=p ∨ q=p⁻¹ := by
      rcases ok (em v ev) with z|z|z
      · exact .inl z
      · exact .inr (.inl z.symm)
      exact .inr (.inr (by rw [z,inv_inv]))
    exact unlike_counts f fr.swap hc hp rfl h5 sw hv hu ev ou
  apply odd_counts f fr hp hc rfl h5 order.symm _ hu hv ou ov
  rcases pos with ⟨z,_⟩|⟨_,_,_,z⟩
  · exact z.elim Or.inl (fun e => .inr (.inl e))
  exact .inr (.inr z)
end WideCase.LiftSix

namespace WideCase.LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] [Fintype A] [Fintype Q]
  {n m : ℕ} [NeZero m] {a : A} {π : A → Q} {B C : Perm A} {p q : Perm Q}
  {G : SimpleGraph A} {u v : Fin m}

omit [Fintype A] [Fintype Q] in
lemma same_parity {b c : A} (f : Fibers a π m) (hn : Even n)
    (rel : π b=π c ∨ π b=π (-c))
    (hu : (Equiv.addRight b^n) 0=0+rung f.size u)
    (hv : (Equiv.addRight c^n) 0=0+rung f.size v) :
    Even (count u) ↔ Even (count v) := by
  by_cases em : Even m
  · have sub (x : A) (t : π b=π x) : n • x ∈ zmultiples (a+a) ↔ n • b ∈ zmultiples (a+a) := by
      obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp ((f.eq _ _).mp t)
      have step : n • x - n • b ∈ zmultiples (a+a) := by
        obtain ⟨k,rfl⟩ := hn
        rw [←smul_sub,←hz,add_smul,←smul_add,←smul_add]
        exact (zmultiples _).nsmul_mem ((zmultiples _).zsmul_mem (mem_zmultiples _) z) k
      exact ⟨fun h => by simpa using (zmultiples (a+a)).sub_mem h step,
        fun h => by simpa using (zmultiples (a+a)).add_mem step h⟩
    rw [ChainCase.LiftSix.turn_right,zero_add] at hu hv
    change Even (ChainCase.LiftSix.count u) ↔ Even (ChainCase.LiftSix.count v)
    rw [ChainCase.LiftSix.parity a f.size f.width em,ChainCase.LiftSix.parity a f.size f.width em]
    change rung f.size u ∈ zmultiples (a+a) ↔ rung f.size v ∈ zmultiples (a+a)
    rw [←hu,←hv]
    rcases rel with t|t
    · exact (sub _ t).symm
    simpa using (sub _ t).symm
  have odd (i : Fin m) : ¬Even (count i) := fun e =>
    em (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp e).trans (count_law f.width i).2))
  simp [odd]

omit [Fintype Q] in
lemma reverse_sep (h : ∀ x, q x ≠ p x ∧ q x ≠ p⁻¹ x) :
    ∀ x, p x ≠ q x ∧ p x ≠ q⁻¹ x := by
  intro x
  refine ⟨(h x).1.symm,?_⟩
  intro e
  apply (h (p x)).2
  rw [show p⁻¹ (p x)=x by simp,e]
  simp

lemma disjoint_mixed (f : Fibers a π m) (fr : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q) (hn : n=Fintype.card Q)
    (h6 : 6 ≤ n) (en : Even n) (sep : ∀ x, q x≠p x ∧ q x≠p⁻¹ x)
    (hu : (B^n) 0=0+rung f.size u) (hv : (C^n) 0=0+rung f.size v)
    (eu : Even (count u)) (ov : Odd (count v)) : PermDecomp G 3 := by
  by_cases big : 9 ≤ n
  · exact MixedCase.LiftSix.mixed hn (.inl big) en ⟨f.width,f.size,f.onto,f.eq⟩
      ⟨fr.sep,fr.adj⟩ ⟨b.cyc,b.proj,b.step⟩ ⟨c.cyc,c.proj,c.step⟩ hu hv eu ov
  have sz : MixedShortCase.LiftSix.short n := by
    unfold MixedShortCase.LiftSix.short
    rw [Nat.even_iff] at en
    omega
  exact MixedShortCase.LiftSix.mixedShort hn sz sep
    ⟨f.width,f.size,f.onto,f.eq⟩ ⟨fr.sep,fr.adj⟩
    ⟨b.cyc,b.proj,b.step⟩ ⟨c.cyc,c.proj,c.step⟩ hu hv eu ov

lemma bounded_count (f : Fibers a π m) (fr : Frame a B C G)
    (b : Cover a π B p) (c : Cover a π C q) (hn : n=Fintype.card Q)
    (h6 : 6 ≤ n) (en : Even n) (sep : ∀ x, q x≠p x ∧ q x≠p⁻¹ x)
    (hu : (B^n) 0=0+rung f.size u) (hv : (C^n) 0=0+rung f.size v)
    (eu : Even (count u)) (ev : Even (count v)) (bad : ¬PermDecomp G 3) :
    count u=2 ∨ count u=4 := by
  have em := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp ev).trans (count_law f.width v).2)
  have ve := even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp ev).trans (((count_law f.width v).1 v).mp (mem_zmultiples _)))
  obtain ⟨_,st⟩ := c.evenStripe f hn (by omega) em v hv ve
  have pos := Nat.pos_of_dvd_of_pos (count_law f.width u).2 (NeZero.pos m)
  by_contra h
  exact bad (Wide.joinBand f fr b c sep hn h6 en hu (by rw [Nat.even_iff] at eu;omega) eu st)

def Remainder (a : A) (G : SimpleGraph A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (π : A → Q) (p q : Perm Q) (B C : Perm A)
    (m : ℕ) (_ : NeZero m) (f : Fibers a π m) (u v : Fin m),
    Cover a π B p ∧ Cover a π C q ∧ Frame a B C G ∧
    (B^Fintype.card Q) 0=0+rung f.size u ∧ (C^Fintype.card Q) 0=0+rung f.size v ∧
    ((Fintype.card Q=4 ∧ (p=q ∨ p=q⁻¹) ∧ (∃ b c, B=Equiv.addRight b ∧ C=Equiv.addRight c) ∧
      Odd (count u) ∧ Odd (count v) ∧ 3 ≤ count u ∧ 3 ≤ count v) ∨
     (6 ≤ Fintype.card Q ∧ Even (Fintype.card Q) ∧ Even m ∧
      (∀ y, q y≠p y ∧ q y≠p⁻¹ y) ∧ (count u=2 ∨ count u=4) ∧ (count v=2 ∨ count v=4)))

set_option maxHeartbeats 4000000 in
theorem narrow [DecidableEq A] (S : Finset A)
    (order : Even (Fintype.card A))
    (hv : (0:A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 6 ∧ closure (S : Set A) = ⊤)
    (ht : ∀ s ∈ S, s+s ≠ 0) (ha : a ∈ S)
    (hq : 4 * addOrderOf a ≤ Fintype.card A)
    (hi : ∀ s ∈ S, s ≠ a → s ≠ -a → s+s ∉ zmultiples a)
    (bad : ¬HasHamiltonDecomp (addCayley (S : Set A)) 3) :
    Remainder a (addCayley (S : Set A)) := by
  obtain ⟨hz,hs,hn,hg⟩ := hv
  obtain ⟨b,c,h,ub,uc,eq⟩ := select ha hz hs hn hg ht hi
  have size : 3 ≤ Fintype.card A := by have := Finset.card_le_univ S;omega
  rw [eq,perm_iff _ _ size] at bad
  rw [eq]
  by_contra no
  apply bad
  refine reduce h ?_ ub uc
  intro inst π B C p q G link sur ker hp hc pos dis adj
  subst G
  let Q := A ⧸ zmultiples a
  have card : Fintype.card Q * addOrderOf a = Fintype.card A := by
    unfold Q
    rw [←Nat.card_eq_fintype_card,←AddSubgroup.index_eq_card,←Nat.card_zmultiples,
      (zmultiples a).index_mul_card,Nat.card_eq_fintype_card]
  have h4 := Nat.le_of_mul_le_mul_right (hq.trans_eq card.symm) (addOrderOf_pos a)
  rw [←card,Nat.even_mul] at order
  let _ : NeZero (addOrderOf a) := ⟨(addOrderOf_pos a).ne'⟩
  have lo := HamFour.order_ge_three (mt neg_eq_iff_add_eq_zero.mp (ht a ha))
  have f : Fibers a π (addOrderOf a) := ⟨lo,rfl,sur,ker⟩
  have fr : Frame a B C (addCayley ({a,-a,b,-b,c,-c} : Set A)) := ⟨dis,adj⟩
  obtain ⟨u,hu⟩ := hp.turn f rfl 0
  obtain ⟨v,hv⟩ := hc.turn f rfl 0
  have neB : count u ≠ 1 := fun h => bad (fr.one hc hp h4 lo ker
    (hp.unit f rfl (hp.orbit f rfl (le_trans (by decide : 3 ≤ 4) h4) 0 hu) h))
  have neC : count v ≠ 1 := fun h => bad (fr.swap.one hp hc h4 lo ker
    (hc.unit f rfl (hc.orbit f rfl (le_trans (by decide : 3 ≤ 4) h4) 0 hv) h))
  change 4 ≤ Fintype.card (A ⧸ zmultiples a) at h4
  change Even (Fintype.card (A ⧸ zmultiples a)) ∨ Even (addOrderOf a) at order
  rcases pos with ⟨par,rfl,rfl,rel⟩|⟨h5,_,_,sep⟩
  · have ap : p=q ∨ p=q⁻¹ ∨ (∀ x, q x≠p x ∧ q x≠p⁻¹ x) := par.elim Or.inl (fun e => .inr (.inl e))
    rcases Nat.even_or_odd (Fintype.card (A ⧸ zmultiples a)) with ev|od
    · have pv := same_parity f ev rel hu hv
      by_cases eu : Even (count u)
      · have em := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp eu).trans (count_law f.width u).2)
        exact ChainCase.LiftSix.Band.parallel ⟨f.width,f.size,f.onto,f.eq⟩ ⟨fr.sep,fr.adj⟩
          ⟨hp.cyc,hp.proj,hp.step⟩ ⟨hc.cyc,hc.proj,hc.step⟩ par rfl h4 ev em hu hv
          (.inr eu) (.inr (pv.mp eu))
      have ou := Nat.not_even_iff_odd.mp eu
      have ov := Nat.not_even_iff_odd.mp (mt pv.mpr eu)
      by_cases h5 : 5 ≤ Fintype.card (A ⧸ zmultiples a)
      · exact odd_counts f fr hp hc rfl h5 order.symm ap hu hv ou ov
      exfalso
      apply no
      refine ⟨_,inst,π,p,q,_,_,_,inferInstance,f,u,v,hp,hc,fr,hu,hv,.inl
        ⟨by omega,par,⟨b,c,rfl,rfl⟩,ou,ov,?_,?_⟩⟩
      · rw [Nat.odd_iff] at ou; omega
      rw [Nat.odd_iff] at ov; omega
    have h5 : 5 ≤ Fintype.card (A ⧸ zmultiples a) := by rw [Nat.odd_iff] at od;omega
    rcases Nat.even_or_odd (count u) with eu|ou <;> rcases Nat.even_or_odd (count v) with ev|ov
    · exact even_counts f fr hp hc rfl h5 (.inl od) hu hv eu ev
    · exact unlike_counts f fr hp hc rfl h5 (.inl od) hu hv eu ov
    · exact unlike_counts f fr.swap hc hp rfl h5 (.inl od) hv hu ev ou
    exact odd_counts f fr hp hc rfl h5 order.symm ap hu hv ou ov
  have ap : p=q ∨ p=q⁻¹ ∨ (∀ x, q x≠p x ∧ q x≠p⁻¹ x) := .inr (.inr sep)
  rcases Nat.even_or_odd (count u) with eu|ou <;> rcases Nat.even_or_odd (count v) with ev|ov
  · rcases Nat.even_or_odd (Fintype.card (A ⧸ zmultiples a)) with en|on
    · have h6 : 6 ≤ Fintype.card (A ⧸ zmultiples a) := by rw [Nat.even_iff] at en;omega
      have em := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp eu).trans (count_law f.width u).2)
      exfalso
      exact no ⟨_,inst,π,p,q,B,C,_,inferInstance,f,u,v,hp,hc,fr,hu,hv,.inr
        ⟨h6,en,em,sep,bounded_count f fr hp hc rfl h6 en sep hu hv eu ev bad,
          bounded_count f fr.swap hc hp rfl h6 en (reverse_sep sep) hv hu ev eu bad⟩⟩
    exact even_counts f fr hp hc rfl h5 (.inl on) hu hv eu ev
  · rcases Nat.even_or_odd (Fintype.card (A ⧸ zmultiples a)) with en|on
    · exact disjoint_mixed f fr hp hc rfl (by rw [Nat.even_iff] at en;omega) en sep hu hv eu ov
    exact unlike_counts f fr hp hc rfl h5 (.inl on) hu hv eu ov
  · rcases Nat.even_or_odd (Fintype.card (A ⧸ zmultiples a)) with en|on
    · exact disjoint_mixed f fr.swap hc hp rfl (by rw [Nat.even_iff] at en;omega) en
        (reverse_sep sep) hv hu ev ou
    exact unlike_counts f fr.swap hc hp rfl h5 (.inl on) hv hu ev ou
  exact odd_counts f fr hp hc rfl h5 order.symm ap hu hv ou ov
end WideCase.LiftSix

namespace WideCase.LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] [Fintype A] [Fintype Q]
  {m : ℕ} [NeZero m] {a b c : A} {π : A → Q} {p q : Perm Q}
  {u v : Fin m}

theorem quad [DecidableEq A] (S : Finset A) (order : Even (Fintype.card A))
    (hv : (0:A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 6 ∧ closure (S : Set A) = ⊤)
    (ht : ∀ s ∈ S, s+s ≠ 0) (f : Fibers a π m)
    (l : Cover a π (Equiv.addRight b) p) (r : Cover a π (Equiv.addRight c) q)
    (fr : Frame a (Equiv.addRight b) (Equiv.addRight c) (addCayley (S : Set A)))
    (h4 : Fintype.card Q=4) (pos : p=q ∨ p=q⁻¹)
    (hu : (Equiv.addRight b^Fintype.card Q) 0=0+rung f.size u)
    (hy : (Equiv.addRight c^Fintype.card Q) 0=0+rung f.size v)
    (ou : Odd (count u)) (ov : Odd (count v)) (lu : 3 ≤ count u) (lv : 3 ≤ count v) :
    HasHamiltonDecomp (addCayley (S : Set A)) 3 := by
  have sz : 3 ≤ Fintype.card A := by have := Fintype.card_le_of_surjective π f.onto;omega
  have card : 4*m=Fintype.card A := by
    let e : Q ≃ (A ⧸ zmultiples a) :=
      Equiv.ofBijective (fun y => QuotientAddGroup.mk' (zmultiples a) (Function.surjInv f.onto y)) (by
        have co (x y : A) : QuotientAddGroup.mk' (zmultiples a) x =
            QuotientAddGroup.mk' (zmultiples a) y ↔ π x=π y := by
          rw [f.eq]
          conv_rhs => rw [←show (QuotientAddGroup.mk' (zmultiples a)).ker=zmultiples a from
            QuotientAddGroup.ker_mk' _,AddMonoidHom.mem_ker,map_sub,sub_eq_zero]
          exact eq_comm
        constructor
        · intro x y h
          simpa only [Function.surjInv_eq] using (co _ _).mp h
        intro y
        obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (zmultiples a) y
        exact ⟨π x,(co _ _).mpr (Function.surjInv_eq _ _)⟩)
    rw [←h4,←Nat.card_eq_fintype_card,Nat.card_congr e,←AddSubgroup.index_eq_card,
      f.size,←Nat.card_zmultiples,(zmultiples a).index_mul_card,Nat.card_eq_fintype_card]
  have g : QuadCase.LiftSix.Fibers a π m := ⟨f.width,f.size,f.onto,f.eq⟩
  have bl : QuadCase.LiftSix.Cover a π (Equiv.addRight b) p := ⟨l.cyc,l.proj,l.step⟩
  have cr : QuadCase.LiftSix.Cover a π (Equiv.addRight c) q := ⟨r.cyc,r.proj,r.step⟩
  have w : QuadCase.LiftSix.Frame a (Equiv.addRight b) (Equiv.addRight c)
      (addCayley (S : Set A)) := ⟨fr.sep,fr.adj⟩
  rw [h4] at hu hy
  have ib : (zmultiples b).index=count u := QuadCase.LiftSix.count_index g bl h4.symm card hu
  have ic : (zmultiples c).index=count v := QuadCase.LiftSix.count_index g cr h4.symm card hy
  have size : 4*addOrderOf a=Fintype.card A := by rw [←f.size];exact card
  rcases lt_trichotomy (count u) (count v) with smaller|same|larger
  · obtain ⟨inS,k,rest⟩ := QuadCase.LiftSix.by_index hv.1 hv.2.1 w.swap size (by rw [ic];exact ov)
      (by rw [ic];rw [Nat.odd_iff] at ov;omega) (by rw [ib,ic];exact smaller)
    exact assembled S order hv ht ⟨c,inS,k,.inl (by rw [ic];exact ov),rest⟩
  · apply (perm_iff _ _ sz).mpr
    rcases QuadCase.LiftSix.equal_counts g h4.symm bl cr w pos hu hy ou lu same with
      answer|⟨em,P,T,bp,tq,ff,hp,hc⟩
    · exact answer
    have even : Even (count (0:Fin m)) := by
      have e := QuadCase.LiftSix.count_order f.width (0:Fin m)
      simp only [addOrderOf_zero,mul_one] at e
      change Even (QuadCase.LiftSix.count (0:Fin m))
      rw [e];exact em
    exact ChainCase.LiftSix.Band.parallel (π:=π) (m:=m) (B:=P) (C:=T) (p:=p) (q:=p)
      ⟨f.width,f.size,f.onto,f.eq⟩ ⟨ff.sep,ff.adj⟩ ⟨bp.cyc,bp.proj,bp.step⟩
      ⟨tq.cyc,tq.proj,tq.step⟩ (.inl rfl) h4.symm le_rfl (by decide) em
      (u:=0) (v:=0) (by simpa using hp) (by simpa using hc) (.inr even) (.inr even)
  obtain ⟨inS,k,rest⟩ := QuadCase.LiftSix.by_index hv.1 hv.2.1 w size (by rw [ib];exact ou)
    (by rw [ib];rw [Nat.odd_iff] at ou;omega) (by rw [ib,ic];exact larger)
  exact assembled S order hv ht ⟨b,inS,k,.inl (by rw [ib];exact ou),rest⟩

def SmallEven (a : A) (G : SimpleGraph A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (π : A → Q) (p q : Perm Q) (B C : Perm A)
    (m : ℕ) (_ : NeZero m) (f : Fibers a π m) (u v : Fin m),
    Cover a π B p ∧ Cover a π C q ∧ Frame a B C G ∧
    (B^Fintype.card Q) 0=0+rung f.size u ∧ (C^Fintype.card Q) 0=0+rung f.size v ∧
    6 ≤ Fintype.card Q ∧ Even (Fintype.card Q) ∧ Even m ∧
    (∀ y, q y≠p y ∧ q y≠p⁻¹ y) ∧ (count u=2 ∨ count u=4) ∧ (count v=2 ∨ count v=4)

theorem reduced [DecidableEq A] (S : Finset A) (order : Even (Fintype.card A))
    (hv : (0:A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 6 ∧ closure (S : Set A) = ⊤)
    (ht : ∀ s ∈ S, s+s ≠ 0) (ha : a ∈ S) (hq : 4*addOrderOf a ≤ Fintype.card A)
    (hi : ∀ s ∈ S, s ≠ a → s ≠ -a → s+s ∉ zmultiples a)
    (bad : ¬ HasHamiltonDecomp (addCayley (S : Set A)) 3) :
    SmallEven a (addCayley (S : Set A)) := by
  obtain ⟨Q,inst,π,p,q,B,C,m,nz,f,u,v,l,r,fr,hu,hy,h⟩ := narrow S order hv ht ha hq hi bad
  rcases h with ⟨h4,par,⟨b,c,rfl,rfl⟩,ou,ov,lu,lv⟩|rest
  · exact (bad (quad S order hv ht f l r fr h4 par hu hy ou ov lu lv)).elim
  exact ⟨Q,inst,π,p,q,B,C,m,nz,f,u,v,l,r,fr,hu,hy,rest⟩
end WideCase.LiftSix

namespace WideCase.LiftSix
open Equiv AddSubgroup HamDecomp SimpleGraph
open scoped Fin.CommRing
variable {A : Type} [AddCommGroup A] [Fintype A] {a : A}

theorem resolve {G : SimpleGraph A} (rem : SmallEven a G) : PermDecomp G 3 := by
  obtain ⟨Q,inst,π,p,q,B,C,m,nz,f,u,v,b,c,fr,hu,hv,h6,en,em,sep,du,dv⟩ := rem
  have ev : Even v.val := by
    apply even_iff_two_dvd.mpr
    exact dvd_trans (by rcases dv with h|h <;> rw [h] <;> decide : 2 ∣ count v)
      (((count_law f.width v).1 v).mp (mem_zmultiples v))
  obtain ⟨r,st⟩ := c.evenStripe f rfl (by omega) em v hv ev
  exact RowCase.LiftSix.Row.close (A:=A) (Q:=Q) (π:=π) (m:=m) (a:=a) (B:=B) (C:=C)
    (p:=p) (q:=q) (u:=u) (r:=r) ⟨f.width,f.size,f.onto,f.eq⟩ ⟨fr.sep,fr.adj⟩
    ⟨b.cyc,b.proj,b.step⟩ ⟨c.cyc,c.proj,c.step⟩ sep rfl h6 en em hu du ⟨st.flip,st.flat⟩

theorem complete [DecidableEq A] (S : Finset A) (order : Even (Fintype.card A))
    (hv : (0:A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 6 ∧ closure (S : Set A) = ⊤)
    (ht : ∀ s ∈ S, s+s ≠ 0) (ha : a ∈ S) (hq : 4*addOrderOf a ≤ Fintype.card A)
    (hi : ∀ s ∈ S, s ≠ a → s ≠ -a → s+s ∉ zmultiples a) :
    HasHamiltonDecomp (addCayley (S : Set A)) 3 := by
  by_contra h
  have big : 3 ≤ Fintype.card A := by have := Finset.card_le_univ S;have := hv.2.2.1;omega
  exact h ((perm_iff _ _ big).mpr (resolve (reduced S order hv ht ha hq hi h)))
end WideCase.LiftSix
