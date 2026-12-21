import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Plot
import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.AvoidFour

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

namespace Strip
variable {w : ℕ} [NeZero w]

lemma short (hw : Even w) {t : ℕ} (ht : 3 ≤ t) (odd : Odd t) (hd : t ∣ w)
    (a b c : Fin w) :
    ∃ T : Strip w, T.n+1=t ∧ T.more=false ∧ ¬T.side false a ∧
      ¬T.mid b ∧ ¬T.mid (b+1) ∧ ¬T.side true c := by
  have hl : 2*t ≤ w := odd_room odd hd hw
  have he : Even (t-1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at odd; omega
  obtain ⟨s,sa,sb,sb',sc⟩ := avoid (t-1) he (by omega) a b c
  let T : Strip w := ⟨s,t-1,t-1,by omega,he,le_rfl,false,by simp; omega,fun _ => rfl,0⟩
  have ok (u) (x) (h : T.side u x) : arm (t-1) s x u := by
    obtain ⟨j,hj,aj,rfl⟩ := h
    have hh : j < t-1 := hj
    have e : T.atRank j = s + (j:Fin w) := by simp [T,atRank,stamp,level,hh]
    rw [e]
    refine ⟨act_cast (by omega) hh _,?_⟩
    rw [add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : j<w)]
    cases u <;> simp [armAt,T] at aj ⊢ <;> omega
  have mm (x) (h : T.mid x) : active (t-1) s x :=
    h.elim (fun q => (ok _ _ q).1) (fun q => (ok _ _ q).1)
  exact ⟨T,by simp [T,Strip.n]; omega,rfl,fun m => sa (ok _ _ m),
    fun m => sb (mm _ m),fun m => sb' (mm _ m),fun m => sc (ok _ _ m)⟩

lemma longFit (hw : Even w) {t : ℕ} (ht : 3 ≤ t) (hd : t ∣ w)
    (a b c d e : Fin w) (ne : a≠c) :
    ∃ T : Strip w, (T.n+1=t ∨ T.n=t ∧ Odd t) ∧ T.more=true ∧ T.avoids a b c d e := by
  rcases Nat.even_or_odd t with even|odd
  · have htw := Nat.le_of_dvd (NeZero.pos w) hd
    have ee := Nat.even_iff.mp even
    obtain ⟨T,hT,hm,ha⟩ := fit hw a b c d e ne (t-1) (by omega)
      (by rw [Nat.odd_iff]; omega) (by omega)
    exact ⟨T,.inl (by omega),hm,ha⟩
  have he := odd_room odd hd hw
  obtain ⟨T,hT,hm,ha⟩ := fit hw a b c d e ne t ht odd (by omega)
  exact ⟨T,.inr ⟨hT,odd⟩,hm,ha⟩

end Strip

namespace Sat
variable {Q : Type} [DecidableEq Q] {w : ℕ} [NeZero w] {J : Perm Q} {x : Q}

def group (J : Perm Q) (x y : Q) := y=x ∨ y=J x ∨ y=J (J x)
def area (J : Perm Q) (x : Q) (b : Bool) (y : Q) :=
  group J x y ∨ b=true ∧ y=J (J (J x))
def field (J : Perm Q) (x : Q) (b : Bool) : Finset Q :=
  if b then {x,J x,J (J x)} else {x,J x}

lemma member {b : Bool} {y} : y ∈ field J x b ↔ y=x ∨ y=J x ∨ y=J (J x) ∧ b=true := by
  cases b <;> simp [field]

structure Space (J : Perm Q) (x : Q) : Prop where
  ab : x ≠ J x
  ac : x ≠ J (J x)
  ad : x ≠ J (J (J x))
  bc : J x ≠ J (J x)
  bd : J x ≠ J (J (J x))
  cd : J (J x) ≠ J (J (J x))

omit [DecidableEq Q] in
lemma space [Fintype Q] (hp : J.IsCycleOn Set.univ) (hn : 9 ≤ Fintype.card Q) (x) :
    Space J x := by
  obtain ⟨u,v,g,_⟩ := HamOdd.Place.lengths hp hn x
  exact ⟨u.symm,v.symm,g.symm,J.injective.ne u.symm,J.injective.ne v.symm,
    J.injective.ne (J.injective.ne u.symm)⟩

lemma count (hx : Space J x) (b : Bool) : (field J x b).card = 2+b.toNat := by
  cases b <;> simp [field,hx.ab,hx.ac,hx.bc]

def use (J : Perm Q) (x : Q) (T : Strip w) (y : Q) (j : Fin w) :=
  if y=x then T.side false j else if y=J x then T.side true j else T.tail j

lemma atA (J : Perm Q) (x : Q) (T : Strip w) (j) : use J x T x j ↔ T.side false j := by
  simp [use]

variable (hx : Space J x) (T : Strip w)
include hx
lemma atB (j) : use J x T (J x) j ↔ T.side true j := by simp [use,hx.ab.symm]
lemma atC (j) : use J x T (J (J x)) j ↔ T.tail j := by simp [use,hx.ac.symm,hx.bc.symm]

lemma linear (y) (hy : y ∈ field J x T.more) (j) (h : use J x T y j)
    (hy' : J y ∈ field J x T.more) : ¬use J x T (J y) j := by
  rcases member.mp hy with rfl|rfl|⟨rfl,_⟩
  · rw [atB hx]
    exact T.arms_disjoint ((atA _ _ _ _).mp h)
  · rw [atC hx]
    exact fun t => T.tip_out t (.inr ((atB hx _ _).mp h))
  have := member.mp hy'
  obtain ⟨_,_,ad,_,bd,cd⟩ := hx
  grind only

def plot : Plot (field J x T.more) w where
  cap _ := False
  useAt := use J x T
  live y hy := by
    rcases member.mp hy with rfl|rfl|⟨rfl,m⟩
    · simp only [atA]; exact T.live _
    · simp only [atB hx]; exact T.live _
    exact ⟨_,(atC hx T _).mpr ⟨m,rfl⟩⟩
  sep y hy := by
    rcases member.mp hy with rfl|rfl|⟨rfl,_⟩
    · simp only [atA]; exact T.sparse _
    · simp only [atB hx]; exact T.sparse _
    simp only [atC hx]
    rintro j ⟨_,h⟩ ⟨_,k⟩
    have t := T.long.trans_lt T.bound
    exact (HamOdd.three_ne t j).1 (h.symm.trans k)
  full _ _ h := h.elim

lemma straight (y) (hy : y ∈ field J x T.more) : y ≠ J (J (J x)) ∧ ¬(plot hx T).cap y := by
  obtain ⟨_,_,ad,_,bd,cd⟩ := hx
  refine ⟨?_,id⟩
  have := member.mp hy
  grind only

end Sat

namespace Chart
variable {A Q : Type} {w : ℕ} [NeZero w] {v r : Perm A} {π : A → Q}
  {p : Perm Q} {a : Q} (C : Chart v r π p a w)

lemma band_num (B : Bands v r w) [NeZero B.t] (x y : Q) (s : Fin w) (k : ℕ) :
    B.label (C.pt x (s+k)) = B.label (C.pt y s) + k := by
  have e : C.pt x (s+k) = (v^k) (C.pt x s) := by
    rw [C.fibres.nth,pt,pt,C.fibres.add]
  rw [e,increment B.label B.rotates,nsmul_one,C.label B x s,C.label B y s]

end Chart

end EvenLift
