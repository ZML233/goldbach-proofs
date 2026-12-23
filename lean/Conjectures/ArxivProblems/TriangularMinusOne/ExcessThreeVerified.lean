import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeBucketsD

/-! ### ExcessThreeView -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

open Slit
variable {B : PhysPlane D V} {x y z a : V} {p q s : D} {j : Seven} {l r : ℕ}

variable {Q X Y : Bits}

def rel (i j : Seven) (k : ℕ) (a b : Seven) : Bool :=
  k != 0 && ((a == i && b == j) ||
    (k == 2 && a == i+6 && b == j+1) || (k == 4 && a == i+1 && b == j+6))

structure Layout where
  j : Seven
  l : ℕ
  r : ℕ
  d : Seven
  e : Seven
  t : ℕ

namespace Layout
variable (c : Layout)
def qx := rel 0 0 c.l
def qy := rel c.j 0 c.r
def xy := rel c.d c.e c.t
end Layout

def domain (H : Seven → Seven → Bool) (i : Seven) := (List.finRange 7).any (H i)
def pull (H : Seven → Seven → Bool) (Q : Bits) (i : Seven) :=
  (List.finRange 7).any (fun k => H k i && Q k)
def flipR (H : Seven → Seven → Bool) (i j : Seven) := H j i

structure View (B : PhysPlane D V) (p q s : D) (c : Layout) : Prop where
  qx : ∀ i j, c.qx i j ↔ nbr7 B.T p i = nbr7 B.T q j
  qy : ∀ i j, c.qy i j ↔ nbr7 B.T p i = nbr7 B.T s j
  xy : ∀ i j, c.xy i j ↔ nbr7 B.T q i = nbr7 B.T s j

def leftSigns (c : Layout) (Q X : Bits) (i : Seven) := X i || pull c.qx Q i
def rightSigns (c : Layout) (Q X Y : Bits) (i : Seven) :=
  Y i || pull c.qy Q i || pull c.xy X i

variable {c : Layout} {H : Seven → Seven → Bool}

lemma dom (e : ∀ i j, H i j ↔ nbr7 B.T p i = nbr7 B.T q j)
    (hq : B.T.vert q = y) (dy : B.deg y = 7) (i : Seven) :
    domain H i ↔ B.toPlaneTri.adj y (nbr7 B.T p i) := by
  simp only [domain,List.any_eq_true,List.mem_finRange,true_and,e,
    adj_center_iff_nbr7' B.toSimplePlaneTri dy hq]
  exact exists_congr fun _ => eq_comm

lemma flipped (e : ∀ i j, H i j ↔ nbr7 B.T p i = nbr7 B.T q j) :
    ∀ i j, flipR H i j ↔ nbr7 B.T q i = nbr7 B.T p j :=
  fun i j => (e j i).trans eq_comm

lemma moved (e : ∀ i j, H i j ↔ nbr7 B.T p i = nbr7 B.T q j)
    (hp : B.T.vert p = x) (dx : B.deg x = 7) (F : V → Prop)
    (h : ∀ i, Q i ↔ F (nbr7 B.T p i)) (i : Seven) :
    pull H Q i ↔ B.toPlaneTri.adj x (nbr7 B.T q i) ∧ F (nbr7 B.T q i) := by
  simp only [pull,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,e,h,
    adj_center_iff_nbr7' B.toSimplePlaneTri dx hp]
  constructor
  · rintro ⟨k,eq,u⟩; exact ⟨⟨k,eq⟩,eq ▸ u⟩
  · rintro ⟨⟨k,eq⟩,u⟩; exact ⟨k,eq,by rw [eq]; exact u⟩

lemma Signs.left (R : Signs B p q s Q X Y) (A : View B p q s c)
    (hp : B.T.vert p = x) (dx : B.deg x = 7) (i : Seven) :
    leftSigns c Q X i ↔ B.deg (nbr7 B.T q i) < 6 := by
  rw [leftSigns,Bool.or_eq_true,R.second,moved A.qx hp dx (fun a => B.deg a < 6) R.first,hp]
  tauto

lemma Signs.right (R : Signs B p q s Q X Y) (A : View B p q s c)
    (hp : B.T.vert p = x) (dx : B.deg x = 7)
    (hq : B.T.vert q = y) (dy : B.deg y = 7) (i : Seven) :
    rightSigns c Q X Y i ↔ B.deg (nbr7 B.T s i) < 6 := by
  rw [rightSigns,Bool.or_eq_true,Bool.or_eq_true,R.third,
    moved A.qy hp dx (fun a => B.deg a < 6) R.first,
    moved A.xy hq dy (fun a => B.deg a < 6 ∧ ¬ B.toPlaneTri.adj (B.T.vert p) a) R.second,hp,hq]
  tauto

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeReject -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

open Slit
variable {B : PhysPlane D V} {x y z a : V} {p q s : D} {j : Seven} {l r : ℕ}

variable {Q X Y : Bits}


def shifted (b : Bool) (j i : Seven) := if b then prof7W' (i-j) else prof7W (i-j)

lemma profile_ok (b : Bool) (j : Seven) : Pair87.Profile (shifted b j) := by
  revert b j; unfold Pair87.Profile P3StarValid; decide +kernel

def weights (A N : Bits) (w : Seven → ℤ) (t : ℤ) : Bool :=
  (List.finRange 7).all (fun i => (!A i || w i == t) && (!N i || decide (w i ≤ t))) &&
  (t == 0 || (List.finRange 7).any fun i => N i && w i == 0)

def can (A N : Bits) (i : Seven) : Bool :=
  [true,false].any fun b => (List.finRange 7).any fun j =>
    weights A N (shifted b j) (shifted b j i)

lemma reject (T : Apart7 B x y z) (hp : B.T.vert p = x) (A N : Bits)
    (adj : ∀ i, A i ↔ B.toPlaneTri.adj y (nbr7 B.T p i) ∨ B.toPlaneTri.adj z (nbr7 B.T p i))
    (neg : ∀ i, N i ↔ B.deg (nbr7 B.T p i) < 6) (k : Seven) :
    ¬ can A N k := by
  intro bad
  simp only [can,List.any_eq_true,weights,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.all_eq_true,List.mem_finRange,true_and,forall_const,decide_eq_true_eq] at bad
  obtain ⟨b,_,j,cost,save⟩ := bad
  have H := profile_ok b j
  apply T.rot.passive.profile T.rot.toTriple7 hp _ H _ (H.2.1 k)
  · rintro i u h e
    have ai : A i := (adj i).mpr (by rcases h with rfl|rfl <;> tauto)
    have r := (cost i).1
    simpa [ai] using r
  · intro i d; have ni := (neg i).mpr d
    simpa [ni] using (cost i).2
  · rcases save with h|⟨i,ni,h⟩
    · exact .inl h
    · exact .inr ⟨i,(neg i).mp ni,h⟩

def clear (c : Layout) (Q X Y : Bits) : Bool :=
  can (fun i => domain c.qx i || domain c.qy i) Q 0 ||
  can (fun i => domain (flipR c.qx) i || domain c.xy i) (leftSigns c Q X) 0 ||
  can (fun i => domain (flipR c.qy) i || domain (flipR c.xy) i) (rightSigns c Q X Y) 0

lemma Signs.block {c : Layout} (R : Signs B p q s Q X Y) (F : View B p q s c)
    (T : Apart7 B x y z) (hp : B.T.vert p = x) (hq : B.T.vert q = y) (hs : B.T.vert s = z) :
    ¬ clear c Q X Y := by
  rw [clear,Bool.or_eq_true,Bool.or_eq_true]
  rintro ((h|h)|h)
  · exact reject T hp (fun i => domain c.qx i || domain c.qy i) Q (fun i => by
      rw [Bool.or_eq_true,dom F.qx hq T.dy,dom F.qy hs T.dz]) R.first 0 h
  · exact reject T.rot hq (fun i => domain (flipR c.qx) i || domain c.xy i) _ (fun i => by
      rw [Bool.or_eq_true,dom (flipped F.qx) hp T.dx,dom F.xy hs T.dz,or_comm])
      (R.left F hp T.dx) 0 h
  · exact reject T.rot.rot hs (fun i => domain (flipR c.qy) i || domain (flipR c.xy) i) _ (fun i => by
      rw [Bool.or_eq_true,dom (flipped F.qy) hp T.dx,dom (flipped F.xy) hq T.dy])
      (R.right F hp T.dx hq T.dy) 0 h

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeResolve -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

open Slit

def testLeft (c : Layout) (Q X Y : Bits) : Bool :=
  test c.d (bg Q 0-c.l) c.t (leftSigns c Q X)
    (fun i => Q i && !domain c.qx i) (fun i => Y (c.e+i))

def testRight (c : Layout) (Q X Y : Bits) : Bool :=
  test c.e (bg Q c.j-c.r) (bg (leftSigns c Q X) c.d-c.t) (rightSigns c Q X Y)
    (fun i => Q (c.j+i) && !domain c.qy (c.j+i))
    (fun i => X (c.d+i) && !domain c.xy (c.d+i))

def ok (c : Layout) (X Y : Bits) : Bool :=
  (c.d != 0 && c.e != 0) && (c.t != 3 || !X c.d) &&
  (List.finRange 7).all (fun i =>
    (!domain c.xy i || !domain (flipR c.qx) i) &&
    (!domain (flipR c.xy) i || (!domain (flipR c.qy) i && !Y i)))

def resolve (j : Seven) (l r : ℕ) (N : List Label) : Bool :=
  let Q := labels N qa
  let X := labels N xb
  let Y := labels N yc
  if j = 0 then clear ⟨j,l,r,0,0,2⟩ Q X Y
  else clear ⟨j,l,r,0,0,0⟩ Q X Y &&
    (List.finRange 7).all fun d => (List.finRange 7).all fun e =>
      [2,3].all fun t =>
        let c := Layout.mk j l r d e t
        !ok c X Y || !testLeft c Q X Y || !testRight c Q X Y || clear c Q X Y

def resolved (j : Seven) (l r : ℕ) := (bucket j l r).all (resolve j l r)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
lemma at0 : resolved 0 2 4 := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
lemma at1 : resolved 1 2 3 := by decide +kernel

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeVerified -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Atlas

open Slit

def shape (j : Seven) (l r : ℕ) : Prop :=
  (j = 0 ∧ l = 2 ∧ r = 4) ∨ (j ≠ 0 ∧ (l = 2 ∨ l = 3) ∧ (r = 2 ∨ r = 3) ∧
    (l = 2 → j ≠ 6) ∧ (r = 2 → j ≠ 1))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass133 : resolved 1 3 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass222 : resolved 2 2 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass223 : resolved 2 2 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass232 : resolved 2 3 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass233 : resolved 2 3 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass322 : resolved 3 2 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass323 : resolved 3 2 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass332 : resolved 3 3 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass333 : resolved 3 3 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass422 : resolved 4 2 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass423 : resolved 4 2 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass432 : resolved 4 3 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass433 : resolved 4 3 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass522 : resolved 5 2 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass523 : resolved 5 2 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass532 : resolved 5 3 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass533 : resolved 5 3 3 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass632 : resolved 6 3 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
lemma pass633 : resolved 6 3 3 := by decide +kernel

set_option maxHeartbeats 1500000 in
lemma all_checks (j : Seven) (l r : ℕ) (h : shape j l r) : Check j l r ∧ resolved j l r := by
  have choices : (j = 0 ∧ l = 2 ∧ r = 4) ∨
      (j = 1 ∧ l = 2 ∧ r = 3) ∨
      (j = 1 ∧ l = 3 ∧ r = 3) ∨
      (j = 2 ∧ l = 2 ∧ r = 2) ∨
      (j = 2 ∧ l = 2 ∧ r = 3) ∨
      (j = 2 ∧ l = 3 ∧ r = 2) ∨
      (j = 2 ∧ l = 3 ∧ r = 3) ∨
      (j = 3 ∧ l = 2 ∧ r = 2) ∨
      (j = 3 ∧ l = 2 ∧ r = 3) ∨
      (j = 3 ∧ l = 3 ∧ r = 2) ∨
      (j = 3 ∧ l = 3 ∧ r = 3) ∨
      (j = 4 ∧ l = 2 ∧ r = 2) ∨
      (j = 4 ∧ l = 2 ∧ r = 3) ∨
      (j = 4 ∧ l = 3 ∧ r = 2) ∨
      (j = 4 ∧ l = 3 ∧ r = 3) ∨
      (j = 5 ∧ l = 2 ∧ r = 2) ∨
      (j = 5 ∧ l = 2 ∧ r = 3) ∨
      (j = 5 ∧ l = 3 ∧ r = 2) ∨
      (j = 5 ∧ l = 3 ∧ r = 3) ∨
      (j = 6 ∧ l = 3 ∧ r = 2) ∨
      (j = 6 ∧ l = 3 ∧ r = 3) := by
    unfold shape at h; fin_cases j <;> norm_num at h ⊢ <;> grind only
  rcases choices with ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩
  · exact ⟨check024,at0⟩
  · exact ⟨demo,at1⟩
  · exact ⟨check133,pass133⟩
  · exact ⟨check222,pass222⟩
  · exact ⟨check223,pass223⟩
  · exact ⟨check232,pass232⟩
  · exact ⟨check233,pass233⟩
  · exact ⟨check322,pass322⟩
  · exact ⟨check323,pass323⟩
  · exact ⟨check332,pass332⟩
  · exact ⟨check333,pass333⟩
  · exact ⟨check422,pass422⟩
  · exact ⟨check423,pass423⟩
  · exact ⟨check432,pass432⟩
  · exact ⟨check433,pass433⟩
  · exact ⟨check522,pass522⟩
  · exact ⟨check523,pass523⟩
  · exact ⟨check532,pass532⟩
  · exact ⟨check533,pass533⟩
  · exact ⟨check632,pass632⟩
  · exact ⟨check633,pass633⟩

lemma proven (j : Seven) (l r : ℕ) (h : shape j l r)
    (a b c : Label) (ab : a ≤ b) (bc : b ≤ c)
    (pl : plausible j l r (labels [a,b,c] qa) (labels [a,b,c] xb) (labels [a,b,c] yc))
    (ok1 : test j l r (labels [a,b,c] qa) (labels [a,b,c] xb) (labels [a,b,c] yc)) :
    resolve j l r [a,b,c] := by
  obtain ⟨check,passed⟩ := all_checks j l r h
  have tr := check a b c ab bc
  simp only [trial,pl,ok1,Bool.not_true,Bool.false_or,List.contains_iff_mem] at tr
  exact List.all_eq_true.mp passed _ tr

end Atlas

end Conjectures.ArxivProblems.TriangularMinusOneAux
