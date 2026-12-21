import Conjectures.AbelianCayleyHamilton.SixRegularOddOrder.Small

section

namespace HamSix
open Equiv AddSubgroup
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] {m n : ℕ} [NeZero m] {a b : A}

def rung (h : m = addOrderOf a) : Fin m →+ A where
  toFun j := j.val • a
  map_zero' := zero_smul _ _
  map_add' := by
    intro x y
    rw [←add_smul,nsmul_eq_nsmul_iff_modEq,←h,Fin.val_add,Nat.ModEq,Nat.mod_mod]

lemma rung_one (h : m = addOrderOf a) (hm : 3 ≤ m) : rung h 1 = a := by
  change (1 : Fin m).val • a = a
  rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),one_smul]

lemma rung_inj (h : m = addOrderOf a) : Function.Injective (rung h) := by
  intro i j e
  exact Fin.ext (nsmul_injOn_Iio_addOrderOf (x:=a) (show i.val < addOrderOf a by rw [←h]; omega)
    (show j.val < addOrderOf a by rw [←h]; omega) e)

lemma rung_mem (h : m = addOrderOf a) (j) : rung h j ∈ zmultiples a :=
  (zmultiples a).nsmul_mem (mem_zmultiples a) j.val

lemma rung_full (h : m = addOrderOf a) (hm : 3 ≤ m) {x : A} (hx : x ∈ zmultiples a) :
    ∃ j, rung h j = x := by
  obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp hx
  exact ⟨z • (1:Fin m),by rw [map_zsmul,rung_one h hm,hz]⟩

lemma rung_image (h : m = addOrderOf a) (j r : Fin m) :
    r ∈ zmultiples j ↔ rung h r ∈ zmultiples (rung h j) := by
  rw [mem_zmultiples_iff,mem_zmultiples_iff]
  exact exists_congr (fun z => by rw [←map_zsmul,(rung_inj h).eq_iff])

lemma shift_mem (L : AddSubgroup A) {x y : A} (e : x-y ∈ L) :
    x ∈ L ↔ y ∈ L := by
  constructor
  · intro hx; simpa using L.sub_mem hx e
  intro hy; simpa using L.add_mem e hy

lemma step_top [AddCommGroup Q] (π : A →+ Q) (hs : Function.Surjective π)
    (hk : π.ker = zmultiples a) (hg : closure ({a,b} : Set A) = ⊤) :
    ∀ x, x ∈ zmultiples (π b) := by
  intro x
  obtain ⟨y,rfl⟩ := hs x
  have h : closure ({a,b} : Set A) ≤ (zmultiples (π b)).comap π := by
    refine (closure_le _).mpr ?_
    rintro u (rfl|rfl)
    · have e : π u = 0 := (AddMonoidHom.mem_ker).mp (hk.symm ▸ mem_zmultiples _)
      exact show π u ∈ zmultiples _ from e.symm ▸ zero_mem _
    exact mem_zmultiples _
  exact h (by rw [hg]; trivial : y ∈ closure ({a,b} : Set A))

lemma step_size [AddCommGroup Q] [Fintype Q] (π : A →+ Q) (hs : Function.Surjective π)
    (hk : π.ker = zmultiples a) (hg : closure ({a,b} : Set A) = ⊤) :
    addOrderOf (π b) = Fintype.card Q := by
  rw [←Nat.card_eq_fintype_card]
  exact addOrderOf_eq_card_of_forall_mem_zmultiples (step_top π hs hk hg)

lemma length_dvd [Fintype A] (hg : closure ({a,b} : Set A) = ⊤) (j : ℕ) :
    j • a ∈ zmultiples b ↔ Fintype.card A / addOrderOf b ∣ j := by
  let K := zmultiples b
  let _ := Fintype.ofFinite (A ⧸ K)
  let π := QuotientAddGroup.mk' K
  have hs : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  have hk : π.ker = zmultiples b := QuotientAddGroup.ker_mk' _
  have hc := HamOdd.group_size hs hk
  have ho := step_size π hs hk (a:=b) (b:=a) (by rw [Set.pair_comm]; exact hg)
  rw [hc,Nat.mul_div_cancel _ (addOrderOf_pos b),←ho,addOrderOf_dvd_iff_nsmul_eq_zero,
    ←map_nsmul,←AddMonoidHom.mem_ker,hk]

end HamSix

end

section

namespace HamSix
open Equiv AddSubgroup
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] {m n : ℕ} [NeZero m] {a b : A} {π : A → Q}
    {P : Perm A} {p : Perm Q}

structure Fibers (a : A) (π : A → Q) (m : ℕ) : Prop where
  width : 3 ≤ m
  size : m = addOrderOf a
  onto : Function.Surjective π
  eq : ∀ x y, π x = π y ↔ y-x ∈ zmultiples a

lemma Fibers.keep (h : Fibers a π m) (x : A) (j : Fin m) :
    π (x + rung h.size j) = π x := by
  symm
  rw [h.eq,add_sub_cancel_left]
  exact rung_mem h.size j

lemma Fibers.reach (h : Fibers a π m) (x y : A) (hx : π x = π y) :
    ∃ j, x + rung h.size j = y := by
  obtain ⟨j,hj⟩ := rung_full h.size h.width ((h.eq x y).mp hx)
  exact ⟨j, by rw [hj,add_sub_cancel]⟩

lemma Cover.walk (h : Cover a π P p) (x : A) (k : ℕ) :
    P (x + k • a) = P x + k • a := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,←add_assoc,h.step,ih,add_assoc]

lemma Cover.project (h : Cover a π P p) (x : A) (k : ℕ) :
    π ((P^k) x) = (p^k) (π x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,h.proj,ih,pow_succ',Perm.mul_apply]

lemma Cover.rev (h : Cover a π P p) : Cover a π P⁻¹ p⁻¹ where
  cyc := h.cyc.inv
  proj x := p.eq_symm_apply.mpr (by rw [←h.proj]; simp)
  step x := by
    apply P.injective
    rw [h.step]
    simp

variable [Fintype Q]

lemma circ (hp : p.IsCycleOn Set.univ) :
    p.IsCycleOn (↑(Finset.univ : Finset Q) : Set Q) := by simpa

lemma Cover.turn (h : Cover a π P p) (f : Fibers a π m) (hn : n = Fintype.card Q)
    (o : A) : ∃ u, (P^n) o = o + rung f.size u := by
  have he : π o = π ((P^n) o) := by
    rw [h.project,hn,←Finset.card_univ,(circ h.cyc).pow_card_apply (Finset.mem_univ _)]
  obtain ⟨u,hu⟩ := f.reach _ _ he
  exact ⟨u,hu.symm⟩

lemma Cover.build (h : Cover a π P p) (f : Fibers a π m) (hn : n = Fintype.card Q)
    (hn3 : 3 ≤ n) (o : A) {u : Fin m} (hu : (P^n) o = o + rung f.size u) :
    ∃ L : Board a π P n m, L.twist = u ∧
      (∀ i j, L.pos i j = (P^i) o + rung f.size j) ∧ (∀ i, L.col i = (p^i) (π o)) := by
  have ho : π o ∈ (Finset.univ : Finset Q) := Finset.mem_univ _
  have hc : n = (Finset.univ : Finset Q).card := hn.trans Finset.card_univ.symm
  refine ⟨⟨fun i j => (P^i) o + rung f.size j,fun i => (p^i) (π o),u,hn3,f.width,
    ?_,?_,?_,?_,?_,?_,?_,?_,f.eq⟩,rfl,fun _ _ => rfl,fun _ => rfl⟩
  · intro x
    obtain ⟨i,hi,e⟩ := (circ h.cyc).exists_pow_eq ho (Finset.mem_univ (π x))
    refine ⟨i,hc.symm ▸ hi,?_⟩
    exact f.reach _ _ (by rw [h.project,e])
  · intro i j
    rw [f.keep,h.project]
  · intro i j hi hj he
    rw [hc] at hi hj
    exact (circ h.cyc).injOn_pow_apply ho hi hj he
  · rw [hc,(circ h.cyc).pow_card_apply ho]
    simp
  · intro i j r e
    exact rung_inj f.size (add_left_cancel e)
  · intro i j
    rw [pow_succ',Perm.mul_apply]
    exact h.walk _ _
  · intro i j
    rw [map_add,rung_one f.size f.width,add_assoc]
  · intro j
    rw [hu,map_add,pow_zero,Perm.one_apply]
    abel
end HamSix

end

section

namespace HamSix
open Equiv AddSubgroup
open scoped Fin.CommRing

variable {m n d : ℕ} [NeZero m] {a b : Fin m}

structure Count (u : Fin m) (d : ℕ) : Prop where
  three : 3 ≤ d
  width : d ≤ m
  odd : Odd d
  rule : LowLaw u d

lemma Count.wrap (h : Count a d) (r : Fin m) (hr : r.val+1<d) (ho : Odd r.val) :
    r + a ≠ 0 := by
  intro e
  have hd := h.three
  have hm : 3 ≤ m := hd.trans h.width
  have he : -a = r := (eq_neg_of_add_eq_zero_left e).symm
  rcases h.rule with t|⟨rfl,k,hk,hs,hu⟩
  · have dv := (t r).mp (he ▸ (zmultiples a).neg_mem (mem_zmultiples a))
    rw [Nat.odd_iff] at ho
    have := Nat.le_of_dvd (by omega) dv
    omega
  have v : r.val = 1 := by rw [Nat.odd_iff] at ho; omega
  have er : r = 1 := Fin.ext (v.trans (val_one hm).symm)
  have hka : (k+1) • a = 0 := by rw [succ_nsmul,hu,←er,e]
  have := nsmul_unique hu (i:=k+1) (j:=0) (by omega) (by omega) (by rw [hka,zero_smul])
  omega

lemma order_one (hm : 3 ≤ m) (i : Fin m) : i.val • (1:Fin m) = i := by
  rw [nsmul_one,Fin.cast_val_eq_self]

lemma law_exists (hm : 3 ≤ m) (om : Odd m) (u : Fin m) :
    (∃ d, Count u d) ∨ (∃ d, Count (-u) d) := by
  let K := zmultiples u
  let φ := QuotientAddGroup.mk' K
  let d := addOrderOf (φ 1)
  have ht : ∀ j : Fin m, j ∈ zmultiples u ↔ d ∣ j.val := by
    intro j
    change j ∈ K ↔ addOrderOf (φ 1) ∣ j.val
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul,order_one hm,←AddMonoidHom.mem_ker]
    exact Iff.of_eq (by rw [show φ.ker = K from QuotientAddGroup.ker_mk' K])
  have hm' : d ∣ m := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [←map_nsmul,nsmul_one,Fin.natCast_self,map_zero]
  have od := Odd.of_dvd_nat om hm'
  by_cases e : d=1
  · have h1 : (1 : Fin m) ∈ zmultiples u := (ht _).mpr (by rw [e]; exact one_dvd _)
    obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp h1
    let j := (z : Fin m)
    have eq : j.val • u = 1 := by
      rw [nsmul_eq_mul,Fin.cast_val_eq_self]
      rw [zsmul_eq_mul] at hz
      exact hz
    have hp : 0 < j.val := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he,zero_smul] at eq
      have := congrArg Fin.val eq
      rw [Fin.val_zero,val_one hm] at this; omega
    by_cases h : 2*j.val < m
    · exact .inl ⟨3,le_rfl,hm,by decide,.inr ⟨rfl,j.val,hp,h,eq⟩⟩
    right
    refine ⟨3,le_rfl,hm,by decide,.inr ⟨rfl,m-j.val,by omega,?_,?_⟩⟩
    · rw [Nat.odd_iff] at om; omega
    have z : m • u = 0 := by rw [nsmul_eq_mul,Fin.natCast_self,zero_mul]
    have e2 : (m-j.val) • u + 1 = 0 := by rw [←eq,←add_smul,Nat.sub_add_cancel j.isLt.le,z]
    rw [smul_neg,eq_neg_of_add_eq_zero_left e2,neg_neg]
  exact .inl ⟨d,by rw [Nat.odd_iff] at od; omega,Nat.le_of_dvd (by omega) hm',od,Or.inl ht⟩
end HamSix

end

section

namespace HamSix
open Equiv AddSubgroup
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] {m n : ℕ} [NeZero m] {a : A} {π : A → Q}
    {P : Perm A} {p : Perm Q}

lemma Cover.steps (h : Cover a π P p) (x : A) (k l : ℕ) :
    (P^l) (x+k • a) = (P^l) x + k • a := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ',Perm.mul_apply,ih,h.walk,Perm.mul_apply]

variable [Fintype Q]

lemma Cover.orbit (h : Cover a π P p) (f : Fibers a π m) (hn : n = Fintype.card Q)
    (hn3 : 3 ≤ n) (o : A) {u : Fin m} (hu : (P^n) o = o + rung f.size u) (x : A) :
    (P^n) x = x + rung f.size u := by
  obtain ⟨L,_,e,_⟩ := h.build f hn hn3 o hu
  obtain ⟨i,hi,j,rfl⟩ := L.onto x
  rw [e]
  change (P^n) ((P^i) o + j.val • a) = (P^i) o + j.val • a + u.val • a
  rw [h.steps,← Perm.mul_apply,←pow_add,add_comm n i,pow_add,Perm.mul_apply,hu]
  rw [show rung f.size u = u.val • a from rfl,h.steps,add_right_comm]

structure Ready (f : Fibers a π m) (n : ℕ) (P : Perm A) (p : Perm Q) where
  lift : Cover a π P p
  u : Fin m
  d : ℕ
  cnt : Count u d
  pow : ∀ x, (P^n) x = x + rung f.size u

lemma prepare (h : Cover a π P p) (f : Fibers a π m) (hn : n = Fintype.card Q)
    (hn3 : 3 ≤ n) (om : Odd m) :
    Nonempty (Ready f n P p) ∨ Nonempty (Ready f n P⁻¹ p⁻¹) := by
  obtain ⟨u,hu⟩ := h.turn f hn (0:A)
  have e := h.orbit f hn hn3 _ hu
  rcases law_exists f.width om u with ⟨d,hc⟩|⟨d,hc⟩
  · exact .inl ⟨⟨h,u,d,hc,e⟩⟩
  right
  refine ⟨⟨h.rev,-u,d,hc,?_⟩⟩
  intro x
  rw [inv_pow]
  apply (P^n).injective
  rw [e (x+rung f.size (-u)),map_neg]
  simp

lemma Ready.board {f : Fibers a π m} (D : Ready f n P p) (hn : n = Fintype.card Q)
    (hn3 : 3 ≤ n) (o : Q) :
    ∃ L : Board a π P n m, L.twist = D.u ∧ (∀ i, L.col i = (p^i) o) := by
  obtain ⟨x,rfl⟩ := f.onto o
  obtain ⟨L,t,_,e⟩ := D.lift.build f hn hn3 x (D.pow x)
  exact ⟨L,t,e⟩

def Board.slide (L : Board a π P n m) (j : Fin m) : Board a π P n m where
  pos i r := L.pos i (j+r)
  col := L.col
  twist := L.twist
  three := L.three
  width := L.width
  onto x := by
    obtain ⟨i,h,r,e⟩ := L.onto x
    exact ⟨i,h,r-j,by rw [add_sub_cancel,e]⟩
  proj i r := L.proj _ _
  inj := L.inj
  same := L.same
  rows i _ _ h := add_left_cancel (L.rows i h)
  along i r := L.along _ _
  up i r := by rw [L.up,add_assoc]
  seam r := by rw [L.seam,add_assoc]
  fibers := L.fibers

end HamSix

end

section

namespace HamSix
open Equiv HamOdd
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] {m n : ℕ} [NeZero m] {a : A} {π : A → Q}
    {P B C : Perm A} {p q : Perm Q} {f : Fibers a π m}

def Spot (n x : ℕ) : Prop := 0 < x ∧ x+2<n

structure Three (n x y z : ℕ) : Prop where
  first : Spot n x
  second : Spot n y
  third : Spot n z
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

structure Match (L : Board a π B n m) (R : Board a π C n m) (x y z : ℕ) : Prop where
  seq : Three n x y z
  first : R.col (n-2) = L.col x
  second : R.col (n-1) = L.col y
  third : R.col n = L.col z

lemma Match.slide {L : Board a π B n m} {R : Board a π C n m} {x y z}
    (s : Match L R x y z) (j : Fin m) : Match L (R.slide j) x y z :=
  ⟨s.seq,s.first,s.second,s.third⟩

lemma Match.sparse {L : Board a π B n m} {R : Board a π C n m} {x y z}
    (s : Match L R x y z) : SparseMeet L R := by
  intro r t hr hr' _ _
  obtain ⟨⟨hx1,hx2⟩,⟨hy1,hy2⟩,⟨hz1,hz2⟩,_⟩ := s.seq
  rw [Triple,s.first,s.second,s.third] at hr'
  rw [Triple,L.same] at hr
  have := L.three
  rcases hr' with rfl|rfl|rfl <;> rcases hr with h|h|h <;>
    have hh := L.inj _ _ (by omega) (by omega) h <;> omega

variable [Fintype Q]

lemma Ready.board_at (D : Ready f n P p) (hn : n = Fintype.card Q)
    (hn3 : 3 ≤ n) (o : Q) :
    ∃ L : Board a π P n m, L.twist = D.u ∧
      L.col (n-2) = o ∧ L.col (n-1) = p o ∧ L.col n = p (p o) := by
  obtain ⟨L,t,e⟩ := D.board hn hn3 (p (p o))
  have ret (x : Q) : (p^n) x = x := by
    rw [hn,←Finset.card_univ,(circ D.lift.cyc).pow_card_apply (Finset.mem_univ _)]
  refine ⟨L,t,?_,?_,?_⟩
  · rw [e,←Perm.mul_apply,←pow_succ,←Perm.mul_apply,←pow_succ,show n-2+1+1=n by omega,ret]
  · rw [e,←Perm.mul_apply,←pow_succ,Nat.sub_add_cancel (by omega),ret]
  · rw [e,ret]

lemma triple_layout (U : Ready f n B p) (V : Ready f n C q) (hn : n = Fintype.card Q)
    (h9 : 9 ≤ n) :
    ∃ (L : Board a π B n m) (R : Board a π C n m) (x y z : ℕ),
      L.twist = U.u ∧ R.twist = V.u ∧ Match L R x y z := by
  classical
  obtain ⟨s,r,h⟩ := Place.initial U.lift.cyc V.lift.cyc (hn ▸ h9)
  obtain ⟨L,lw,l1,l2,l3⟩ := U.board_at hn (by omega) r
  obtain ⟨R,rw,r1,r2,r3⟩ := V.board_at hn (by omega) s
  simp only [Finset.mem_union,not_or,Place.win_mem] at h
  have place (o : Q) (e : r≠o ∧ p r≠o ∧ p (p r)≠o) :
      ∃ i : ℕ, Spot n i ∧ o = L.col i := by
    obtain ⟨t,rfl⟩ := f.onto o
    obtain ⟨i,hi,j,rfl⟩ := L.onto t
    rw [L.proj] at e ⊢
    refine ⟨i,?_,rfl⟩
    rw [←l3,←l2,←l1,L.same] at e
    unfold Spot
    by_contra! w
    rcases (show i=n-2 ∨ i=n-1 ∨ i=0 by omega) with e'|e'|e' <;> rw [e'] at e <;> tauto
  obtain ⟨x,hx,ex⟩ := place _ h.1.1
  obtain ⟨y,hy,ey⟩ := place _ h.1.2
  obtain ⟨z,hz,ez⟩ := place _ h.2
  have sep := Place.lengths V.lift.cyc (hn ▸ h9) s
  have sep' := Place.lengths V.lift.cyc (hn ▸ h9) (q s)
  refine ⟨L,R,x,y,z,lw,rw,⟨⟨hx,hy,hz,?_,?_,?_⟩,r1.trans ex,r2.trans ey,r3.trans ez⟩⟩
  · exact fun e => sep.1 (ey.trans ((congrArg L.col e.symm).trans ex.symm))
  · exact fun e => sep.2.1 (ez.trans ((congrArg L.col e.symm).trans ex.symm))
  exact fun e => sep'.1 (ez.trans ((congrArg L.col e.symm).trans ey.symm))
end HamSix

end

section

namespace HamSix
structure Selection (n x y z : ℕ) where
  u : List ℕ
  sorted : u.Pairwise (· < ·)
  short : ∀ i ∈ u, i+2<n
  size : n = u.length + 5
  free : ∀ i ∈ u, i ≠ y ∧ i+1 ≠ y
  single : ∀ i ∈ u, ∀ j ∈ u, (i=z ∨ i+1=z) → (j=z ∨ j+1=z) → i=j
  conn : ∀ g : ℕ → ℤ, g n = g 0 → g x = g y → g y = g z →
    (∀ i, i ∈ u ∨ i+2=n ∨ i+1=n → g i = g (i+1)) →
    ∀ i < n, g i = g 0

def SelectionGoal : Prop := ∀ {n x y z : ℕ}, 9 ≤ n → Three n x y z → Nonempty (Selection n x y z)
end HamSix

end

section

namespace HamSix
namespace Segments

def inner (y w i : ℕ) : Prop := (w < i ∧ i < y) ∨ (y < i ∧ i ≤ w)

def outer (y w i : ℕ) : Prop := (i ≤ w ∧ i < y) ∨ (w < i ∧ y < i)

lemma choose {n x y z : ℕ} (h : Three n x y z) :
    ∃ w, (w=z ∨ w+1=z) ∧
    ((inner y w x ∧ outer y w z) ∨ (inner y w z ∧ outer y w x)) := by
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩,xy,xz,yz⟩ := h
  unfold inner outer
  by_cases t : (x < z ∧ z < y) ∨ (z < y ∧ y < x) ∨ (y < x ∧ x < z)
  · exact ⟨z-1,by omega⟩
  · exact ⟨z,by omega⟩

lemma chain {g : ℕ → ℤ} {a b : ℕ} (hab : a ≤ b)
    (step : ∀ i, a ≤ i → i < b → g i = g (i+1)) : g a = g b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    exact (ih (fun i lo hi => step i lo (by omega))).trans (step b hb (by omega))

lemma connected {n x y z w : ℕ} (hx : x < n) (hz : z < n)
    (sx : inner y w x) (sz : outer y w z) (g : ℕ → ℤ)
    (circ : g n = g 0) (ex : g x = g y) (ez : g y = g z)
    (step : ∀ i, i < n → i≠y → i+1≠y → i≠w → g i = g (i+1)) :
    ∀ i < n, g i = g 0 := by
  have outside (i : ℕ) (hi : i < n) (t : outer y w i) : g i = g 0 := by
    rcases t with t|t
    · exact (chain (Nat.zero_le i) (fun j lo hj => step j (by omega) (by omega)
        (by omega) (by omega))).symm
    · exact (chain hi.le (fun j lo hj => step j hj (by omega) (by omega)
        (by omega))).trans circ
  have gy := ez.trans (outside z hz sz)
  have gx := ex.trans gy
  intro i hi
  by_cases o : outer y w i
  · exact outside i hi o
  by_cases e : i=y
  · exact e ▸ gy
  unfold inner at sx
  unfold outer at o
  rcases le_total i x with lo|lo
  · exact (chain lo (fun j h1 h2 => step j (by omega) (by omega) (by omega)
      (by omega))).trans gx
  · exact (chain lo (fun j h1 h2 => step j (by omega) (by omega) (by omega)
      (by omega))).symm.trans gx

end Segments
open Segments Finset

theorem selection : SelectionGoal := by
  intro n x y z hn h
  obtain ⟨w,hw,hs⟩ := Segments.choose h
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩,xy,xz,yz⟩ := h
  have sep : w ≠ y ∧ w+1 ≠ y := by unfold Segments.inner at hs; omega
  let holes : Finset ℕ := {w,y,y-1}
  let s := Finset.range (n-2) \ holes
  let u := s.sort (· ≤ ·)
  have mem (i : ℕ) : i ∈ u ↔ i+2 < n ∧ i ≠ y ∧ i+1 ≠ y ∧ i ≠ w := by
    simp only [u,s,holes,Finset.mem_sort,mem_sdiff,mem_range,mem_insert,mem_singleton]
    omega
  have hsub : holes ⊆ Finset.range (n-2) := by
    intro i hi
    simp only [holes,mem_insert,mem_singleton] at hi
    rw [mem_range]
    omega
  have count : holes.card = 3 := by
    unfold holes
    rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    · simp only [mem_singleton]
      omega
    · simp only [mem_insert,mem_singleton]
      omega
  refine ⟨⟨u,s.sortedLT_sort.pairwise,fun i hi => ((mem i).mp hi).1,?_,?_,?_,?_⟩⟩
  · simp only [u,s,Finset.length_sort,card_sdiff_of_subset hsub,count,card_range]
    omega
  · intro i hi
    rw [mem] at hi
    omega
  · intro i hi j hj ti tj
    rw [mem] at hi hj
    omega
  · intro g circ ex ez edge
    have step (i : ℕ) (hi : i < n) (a : i ≠ y) (b : i+1 ≠ y) (c : i ≠ w) :
        g i = g (i+1) := by
      apply edge
      rw [mem]
      omega
    rcases hs with ⟨sx,sz⟩|⟨sz,sx⟩
    · exact Segments.connected (by omega) (by omega) sx sz g circ ex ez step
    · exact Segments.connected (by omega) (by omega) sz sx g circ ez.symm ex.symm step

end HamSix

end

section

namespace HamSix
open Equiv
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] {m n : ℕ} [NeZero m] {a : A} {π : A → Q}
    {B C : Perm A} {L : Board a π B n m} {R : Board a π C n m}
    {x y z : ℕ}

lemma Board.iter (L : Board a π B n m) (i : ℕ) (j : Fin m) (k : ℕ) :
    L.pos i (j + k) = L.pos i j + k • a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ,←add_assoc,←L.up,ih,succ_nsmul,add_assoc]

lemma Board.progress (L : Board a π B n m) (i : ℕ) (j : Fin m) :
    L.pos i j = L.pos i 0 + j.val • a := by
  simpa only [zero_add,Fin.cast_val_eq_self] using L.iter i 0 j.val

lemma Board.align (L : Board a π B n m) (R : Board a π C n m) {i k : ℕ}
    (h : L.col i = R.col k) (ha : m = addOrderOf a) :
    ∃ t, ∀ r, (R.slide t).pos k r = L.pos i r := by
  have hu : L.pos i 0 - R.pos k 0 ∈ AddSubgroup.zmultiples a :=
    (L.fibers _ _).mp (by rw [L.proj,R.proj,h])
  obtain ⟨t,ht⟩ := rung_full ha L.width hu
  have e : R.pos k t = L.pos i 0 := by
    rw [R.progress,show t.val • a = _ from ht,add_sub_cancel]
  refine ⟨t,fun r => ?_⟩
  have hr : (R.slide t).pos k 0 = L.pos i 0 := by simpa [Board.slide] using e
  rw [(R.slide t).progress,hr,←L.progress]

namespace Selection
variable (U : Selection n x y z)

lemma even (h : Odd n) : Even U.u.length := by
  have := U.size
  rw [Nat.odd_iff] at h
  rw [Nat.even_iff]
  omega

def left {v : Fin m} {d : ℕ} (w : Count v d) (ho : Odd n) (s : Bool) : Cuts n m :=
  ⟨d,w.three,w.width,w.odd,U.u,U.sorted,U.short,U.even ho,s⟩

def right {v : Fin m} {d : ℕ} (w : Count v d) (n : ℕ) : Cuts n m :=
  ⟨d,w.three,w.width,w.odd,[],by simp,by simp,by simp,false⟩

lemma fits_left {d} (w : Count L.twist d) (ho : Odd n) (s) : Fits (U.left w ho s) L := by
  refine ⟨w.rule,?_⟩
  rintro i j ⟨k,hk,h,rfl⟩ rfl r hr e
  have z : k=0 := by
    by_contra! ne
    have t := List.pairwise_iff_getElem.mp U.sorted 0 k (by exact Nat.pos_of_ne_zero ne |>.trans_le (show k≤U.u.length from le_of_lt hk)) hk (Nat.pos_of_ne_zero ne)
    change U.u[k] = 0 at h
    omega
  subst k
  rw [show (U.left w ho s).level 0 = 0 by simp [Cuts.level],Int.cast_zero]
  exact w.wrap r hr e

lemma fits_right {d} (w : Count R.twist d) : Fits (right w n) R := by
  refine ⟨w.rule,?_⟩
  rintro _ _ ⟨k,hk,_⟩
  exact (Nat.not_lt_zero k hk).elim

lemma linked (surj : Function.Surjective π) (h : Match L R x y z) {d e} {u v : Fin m} (w : Count u d) (g : Count v e)
    (ho : Odd n) (s) : Linked (U.left w ho s) (right g n) L R := by
  intro f l r
  have hn := L.three
  have h₁ := r (n-2) (Or.inr (Or.inl (by omega)))
  have h₂ := r (n-1) (Or.inr (Or.inr (by omega)))
  rw [show n-2+1=n-1 by omega,h.first,h.second] at h₁
  rw [show n-1+1=n by omega,h.second,h.third] at h₂
  have eq := U.conn (fun i => f (L.col i)) (congrArg f L.same) h₁ h₂ l
  have all (q : Q) : f q = f (L.col 0) := by
    obtain ⟨a,ha⟩ := surj q
    obtain ⟨i,hi,j,rfl⟩ := L.onto a
    rw [←ha,L.proj]
    exact eq _ hi
  intro p q; rw [all p,all q]
end Selection
end HamSix

end

section

namespace HamSix
open Equiv
open scoped Fin.CommRing
variable {A Q : Type} [AddCommGroup A] {m n : ℕ} [NeZero m] {a : A} {π : A → Q}
    {B C : Perm A} {L : Board a π B n m} {R : Board a π C n m}
    {x y z : ℕ} {d e : ℕ} {u v : Fin m}

def touchIndex (i z : ℕ) : Prop := i=z ∨ i+1=z

lemma at_inner (L : Board a π B n m) {D : Cuts n m} {t} (ht : Spot n t)
    {q : A} (h : D.hit L q) (hs : π q = L.col t) :
    ∃ k, ∃ hk : k < D.u.length, touchIndex D.u[k] t ∧ L.pos t (D.level k : Fin m) = q := by
  obtain ⟨i,j,h,hq⟩ := h
  obtain ⟨lo,hi⟩ := ht
  have hlt := Cuts.lt h
  have hv : touchIndex i t := by
    rcases hq with rfl|rfl
    · rw [L.proj] at hs
      exact Or.inl (L.inj _ _ hlt (by omega) hs)
    rw [L.proj] at hs
    rcases (show i+1 ≤ n from hlt).eq_or_lt with e|e
    · rw [e,L.same] at hs
      have := L.inj _ _ (by omega) (by omega) hs
      omega
    exact Or.inr (L.inj _ _ e (by omega) hs)
  unfold touchIndex at hv
  rcases h with ⟨k,hk,rfl,rfl⟩|h|h
  · refine ⟨k,hk,hv,?_⟩
    rcases hq with rfl|rfl
    · rw [L.proj] at hs
      rw [L.inj _ _ (by omega) (by omega) hs]
    rw [L.proj] at hs
    rw [L.inj _ _ (by omega) (by omega) hs]
  · omega
  · omega

lemma right_hit (R : Board a π C n m) {g : Count v e} {q : A}
    (h : (Selection.right g n).hit R q) :
    (∃ j, R.pos (n-2) j = q ∧ j.val+1 < m ∧ Even j.val) ∨
      π q = R.col (n-1) ∨ (∃ j, R.pos n j = q ∧ j.val+1 < m ∧ Odd j.val) := by
  obtain ⟨i,j,(⟨k,hk,_⟩|⟨b,c,p⟩|⟨b,c,p⟩),rfl|rfl⟩ := h
  · exact (Nat.not_lt_zero k hk).elim
  · exact (Nat.not_lt_zero k hk).elim
  · exact Or.inl ⟨j,by rw [show n-2=i by omega],c.trans_le g.width,p⟩
  · exact Or.inr (Or.inl (by rw [R.proj,show n-1=i+1 by omega]))
  · exact Or.inr (Or.inl (by rw [R.proj,show n-1=i by omega]))
  exact Or.inr (Or.inr ⟨j,by rw [b],c.trans_le g.width,p⟩)

def pitch (m : ℕ) [NeZero m] (s : Bool) : Fin m := if s then 1+1 else 1

lemma level_gap {D : Cuts n m} (om : Odd m) (hm : 3 ≤ m) (k) (r : Fin m)
    (hr : r.val+1 < m) (he : Even r.val) :
    pitch m D.sign + r ≠ (D.level k : Fin m) := by
  have vr : r.val+2 < m := by
    rw [Nat.odd_iff] at om
    rw [Nat.even_iff] at he
    omega
  have v := val_next (j:=r) hr
  have v' := val_next (j:=r+1) (by omega)
  have e : ((-1:ℤ) : Fin m).val = m-1 := by
    rw [Int.cast_neg,Int.cast_one,←zero_sub,Fin.val_sub,val_one hm,Fin.val_zero,add_zero,Nat.mod_eq_of_lt (by omega)]
  intro h
  rw [add_comm] at h
  have hc := congrArg Fin.val h
  cases s : D.sign <;> by_cases l : Even k <;>
    simp only [pitch,Cuts.level,l,s,Bool.false_eq_true,ite_false,ite_true,←add_assoc,
      Int.cast_one,Int.cast_zero,e,Fin.val_zero,val_one hm] at hc <;> omega

namespace Selection
variable {U : Selection n x y z}

def Blocked (U : Selection n x y z) (L : Board a π B n m) (R : Board a π C n m)
    (w : Count u d) (g : Count v e) (ho : Odd n) (s : Bool) : Prop :=
  ∃ q, (U.left w ho s).hit L q ∧ (right g n).hit (R.slide (pitch m s)) q

lemma clash {w : Count u d} {g : Count v e} {ho : Odd n} {s}
    (mt : Match L R x y z) (om : Odd m) (al : ∀ r, R.pos (n-2) r = L.pos x r)
    (h : U.Blocked L R w g ho s) :
    ∃ k, ∃ hk : k < U.u.length, touchIndex U.u[k] z ∧ ∃ j : Fin m, j.val+1 < m ∧ Odd j.val ∧
      L.pos z ((U.left w ho s).level k : Fin m) = R.pos n (pitch m s + j) := by
  obtain ⟨q,b,c⟩ := h
  rcases right_hit _ c with ⟨j,rfl,hr,he⟩|mid|⟨j,rfl,hr,he⟩
  · obtain ⟨k,hk,th,hp⟩ := at_inner L mt.seq.first b (by rw [(R.slide (pitch m s)).proj]; exact mt.first)
    change L.pos x _ = R.pos (n-2) (pitch m s + j) at hp
    rw [al] at hp
    exact (level_gap (D:=U.left w ho s) om L.width k j hr he (L.rows x hp.symm)).elim
  · obtain ⟨k,hk,th,_⟩ := at_inner L mt.seq.second b (mid.trans mt.second)
    have f := U.free U.u[k] (List.getElem_mem _)
    exact (th.elim f.1 f.2).elim
  obtain ⟨k,hk,th,hp⟩ := at_inner L mt.seq.third b (by rw [(R.slide (pitch m s)).proj]; exact mt.third)
  exact ⟨k,hk,th,j,hr,he,hp⟩
end Selection
end HamSix

end

section

namespace HamSix
open Equiv AddSubgroup
open scoped Fin.CommRing

lemma right_nat {A : Type} [AddCommGroup A] (a x : A) (i : ℕ) :
    ((Equiv.addRight a)^i) x = x + i • a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Perm.mul_apply,ih,succ_nsmul,←add_assoc]
    rfl

theorem transBoard : TransGoal := by
  intro A Q _ _ _ _ m n _ a b o π hk hs hm hn hm3 hn3 hg hb
  have top : zmultiples (π b) = ⊤ :=
    eq_top_iff.mpr (fun x _ => step_top π hs hk hg x)
  have f : Fibers a π m := ⟨hm3,hm,hs,kernel_eq hk⟩
  have h : Cover a π (Equiv.addRight b) (Equiv.addRight (π b)) :=
    ⟨right_cycle top,fun x => map_add π x b,fun x => add_right_comm x a b⟩
  obtain ⟨u,hu⟩ := h.turn f hn o
  obtain ⟨L,tw,pos,col⟩ := h.build f hn hn3 o hu
  refine ⟨L,?_,?_,?_⟩
  · intro i j
    rw [pos,right_nat]
    rfl
  · intro i
    rw [col,right_nat]
  intro r
  rw [right_nat] at hu
  have hue := add_left_cancel hu
  rw [tw,rung_image f.size,←hue]
  change r.val • a ∈ zmultiples (n • b) ↔ _
  rw [←length_dvd hg]
  constructor
  · intro e
    exact AddSubgroup.zmultiples_le.mpr ((zmultiples b).nsmul_mem (mem_zmultiples b) n) e
  intro e
  have ht : π a = 0 := AddMonoidHom.mem_ker.mp (by rw [hk]; exact mem_zmultiples a)
  obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp e
  have z0 := congrArg π hz
  rw [map_zsmul,map_nsmul,ht,smul_zero] at z0
  have hdiv := addOrderOf_dvd_iff_zsmul_eq_zero.mpr z0
  rw [step_size π hs hk hg,←hn] at hdiv
  obtain ⟨l,rfl⟩ := hdiv
  rw [←hz,mul_comm,mul_smul,natCast_zsmul]
  exact (zmultiples (n • b)).zsmul_mem (mem_zmultiples _) _

end HamSix

end
