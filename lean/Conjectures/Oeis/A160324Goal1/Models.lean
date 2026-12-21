import Conjectures.Oeis.A160324Goal1.Wheel

-- SPDX-License-Identifier: Apache-2.0

section
/-! Finite criteria for the plane and permutation data. -/

namespace Polygonal456.Grid
open Polygonal345 Plane Route Route.Move Route.State

def eqM (r t : M) : Bool := eqV r.a t.a && eqV r.b t.b && eqV r.c t.c

lemma eqM_ok {r t : M} (h : eqM r t = true) : r = t := by
  cases r; cases t
  simp only [eqM,Bool.and_eq_true] at h
  exact (M.mk.injEq ..).mpr ⟨eqV_ok h.1.1,eqV_ok h.1.2,eqV_ok h.2⟩

namespace Scheme
def test (g : Scheme) (pull : ℕ → Move → ℕ) :=
  ((List.range (2*g.κ)).all fun i =>
    decide (Gram g.p (g.M i)) && moves fun a =>
      decide (g.push i a < 2*g.κ) &&
        eqM ((turn (g.move i a)).prod (g.M i)) ((g.M (g.push i a)).prod (turn a))) &&
  (List.range g.κ).all fun i => decide (g.inv i < 2*g.κ) &&
    eqM ((g.M (g.inv i)).prod (g.M i)) (scalar (g.p*g.p)) &&
    moves fun a => pull (g.succ i a) a == i

variable {g : Scheme} {n : ℕ} {pull : ℕ → Move → ℕ} {i j : ℕ}

lemma get_pull (h : g.test pull = true) (i : ℕ) (hi : i < g.κ) (a : Move) :
    pull (g.succ i a) a = i := by
  have r := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_range.mpr hi)
  exact beq_iff_eq.mp (moves_ok (Bool.and_eq_true_iff.mp r).2 a)

lemma of_test (h : g.test pull = true) (hp : 0 < g.p) (hc : g.p % 3 ≠ 0)
    (hs : ∀ i, i < 2*g.κ → ∀ v, g.Touch v i → g.Touch v (i % g.κ))
    (hr : ∀ i, i < g.κ → ∀ (s : State) (v w : V),
      residue v s → (g.M i).act v = V.scale g.p w → residue w (g.side i s)) : g.Laws := by
  have hh := get_pull h
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  refine ⟨hp,hc,fun i r => (h.1 i r).1,hs,hr,fun i r => (h.2 i r).1.1,
    fun i r => eqM_ok (h.2 i r).1.2,?_,?_,?_⟩
  · exact fun i r a => of_decide_eq_true (Bool.and_eq_true_iff.mp
      (moves_ok (h.1 i r).2 a)).1
  · exact fun i r a => eqM_ok (Bool.and_eq_true_iff.mp (moves_ok (h.1 i r).2 a)).2
  · intro i j hij hj a he
    have hi := hh i (hij.trans hj) a
    rw [he,hh j hj a] at hi
    exact hij.ne' hi

def hits (g : Scheme) (v : V) : List ℕ :=
  (List.range g.κ).filter fun i =>
    let w := (g.M i).act v
    w.x % g.p == 0 && w.b % g.p == 0 && w.y % g.p == 0

def two (g : Scheme) (v : V) : Bool :=
  match g.hits v with
  | [a,b] => decide (a < b)
  | _ => false

lemma hit_iff {v : V} : i ∈ g.hits v ↔ i < g.κ ∧ g.Touch v i := by
  simp only [hits,Touch,divisible,List.mem_filter,List.mem_range,Bool.and_eq_true,
    beq_iff_eq,Int.dvd_iff_emod_eq_zero,and_assoc]

def reduce (p : ℤ) (v : V) : V := ⟨v.x % p,v.b % p,v.y % p⟩
lemma dot_reduce (p : ℤ) (r v : V) : r.dot (reduce p v) % p = r.dot v % p := by
  unfold V.dot
  simp only [reduce,Int.add_emod,Int.mul_emod,Int.emod_emod]

lemma norm_reduce (p : ℤ) (v : V) :
    Q (reduce p v).x (reduce p v).b (reduce p v).y % p = Q v.x v.b v.y % p := by
  unfold Q
  simp only [reduce,sq,Int.add_emod,Int.mul_emod,Int.emod_emod]

lemma hits_reduce (g : Scheme) (v : V) : g.hits (reduce g.p v) = g.hits v := by
  simp only [hits,M.act,dot_reduce]

def all_two (g : Scheme) (f : ℤ → Bool) : Bool :=
  let l := List.range g.p.toNat
  l.all fun x => l.all fun b => l.all fun y =>
    !f (Q x b y % g.p) || g.two ⟨x,b,y⟩

lemma regular {f : ℤ → Bool} (h : g.all_two f = true) (hp : 0 < g.p)
    (hn : f ((6*(n:ℤ)+1) % g.p) = true) : g.Regular n := by
  intro v hv
  have hm (a : ℤ) : (a % g.p).toNat < g.p.toNat ∧ ((a % g.p).toNat:ℤ) = a % g.p := by
    have := Int.emod_nonneg a hp.ne'
    have := Int.emod_lt_of_pos a hp
    omega
  simp only [all_two,List.all_eq_true,List.mem_range] at h
  have ht := h _ (hm v.x).1 _ (hm v.b).1 _ (hm v.y).1
  rw [(hm v.x).2,(hm v.b).2,(hm v.y).2] at ht
  change (!f (Q (reduce g.p v).x (reduce g.p v).b (reduce g.p v).y % g.p) ||
    g.two (reduce g.p v)) = true at ht
  rw [norm_reduce,hv.1,hn] at ht
  change g.two (reduce g.p v) = true at ht
  rw [two,hits_reduce] at ht
  split at ht
  · rename_i a b he
    have ha : a < g.κ ∧ g.Touch v a := hit_iff.mp (by simp [he])
    have hb : b < g.κ ∧ g.Touch v b := hit_iff.mp (by simp [he])
    refine ⟨a,b,⟨of_decide_eq_true ht,hb.1,ha.2,hb.2⟩,?_⟩
    intro t ht h
    have hh := (hit_iff (g := g) (v := v)).mpr ⟨ht,h⟩
    simpa [he] using hh
  · contradiction

end Scheme
end Polygonal456.Grid
end

section
/-! A short check for the effect of a matrix on the four states. -/

namespace Polygonal456.PlaneTest
open Polygonal345 Plane Grid Route State Move Sky

def model : State → V
  | A => ⟨1,0,0⟩
  | C => ⟨1,2,0⟩
  | B => ⟨0,1,0⟩
  | D => ⟨0,3,0⟩

def same (v w : V) :=
  v.x % 2 == w.x % 2 && (v.x+v.b) % 4 == (w.x+w.b) % 4

def sideTest (p : ℤ) (m : M) (next : State → State) :=
  m.a.y % 2 == 0 && (m.a.y+m.b.y) % 4 == 0 &&
    (m.a.x+m.b.x-(m.a.b+m.b.b)) % 2 == 0 &&
    Grid.states fun s => same (m.act (model s)) (V.scale p (model (next s)))

variable {v w : V} {s t : State} {m : M} {p : ℤ} {next : State → State}

lemma same_iff (v : V) (s : State) : same v (model s) = true ↔ residue v s := by
  cases s <;> simp [same,model,residue]

lemma as_model (hv : residue v s) :
    ∃ r k : ℤ, v.x = (model s).x+2*r ∧ v.b = (model s).b-2*r+4*k := by
  refine ⟨(v.x-(model s).x)/2,(v.x+v.b-(model s).x-(model s).b)/4,?_⟩
  cases s <;> simp only [residue,model] at hv ⊢ <;> omega

lemma rescale (hp : p % 2=1) (he : same (V.scale p v) (V.scale p w) = true) :
    same v w = true := by
  simp only [same,V.scale,Bool.and_eq_true,beq_iff_eq,← mul_add] at he ⊢
  have hp' : IsCoprime (4:ℤ) p := by
    have h : IsCoprime (2:ℤ) p := ⟨-(p/2),1,by omega⟩
    exact (show IsCoprime ((2:ℤ)^2) p from h.pow_left)
  constructor
  · have := he.1
    rwa [Int.mul_emod p,Int.mul_emod p,hp,one_mul,one_mul,Int.emod_emod,Int.emod_emod] at this
  · have h := Int.modEq_iff_dvd.mp (show p*(v.x+v.b) ≡ p*(w.x+w.b) [ZMOD 4] from he.2)
    rw [← mul_sub] at h
    exact Int.modEq_iff_dvd.mpr (hp'.dvd_of_dvd_mul_left h)

lemma side_valid (hp : p % 2=1) (h : sideTest p m next = true)
    (hv : residue v s) (he : m.act v = V.scale p w) : residue w (next s) := by
  simp only [sideTest,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hy,hy'⟩,hc⟩,ht⟩ := h
  rw [← same_iff]
  apply rescale hp
  rw [← he]
  have ha := Grid.states_ok ht s
  simp only [same,Bool.and_eq_true,beq_iff_eq] at ha ⊢
  obtain ⟨r,k,h₁,h₂⟩ := as_model hv
  have h₀ : (model s).y = 0 := by cases s <;> rfl
  constructor
  · apply Eq.trans _ ha.1
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero hy
    refine ⟨-m.a.x*r+m.a.b*(r-2*k)-a*v.y,?_⟩
    simp only [M.act,V.dot,h₀,h₁,h₂,ha]
    ring
  · apply Eq.trans _ ha.2
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero hy'
    obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero hc
    refine ⟨-b*r-(m.a.b+m.b.b)*k-a*v.y,?_⟩
    simp only [M.act,V.dot,h₀,h₁,h₂]
    linear_combination -v.y*ha - 2*r*hb

end Polygonal456.PlaneTest
end

section
/-! Finite data for a split prime. All labels have the same format.
Signs are chosen so that the action on moves is a cyclic permutation. -/

namespace Polygonal456.PlaneTest
open Polygonal345 Plane Grid Route State Move Sky Sieve

def header (i : ℕ) (a : Move) := match a with | Z => i | U => i+1 | W => i+2
def code (a : Move) := header 0 a
def letter : ℕ → Move | 0 => Z | 1 => U | _ => W
def sid : State → ℕ | A => 0 | C => 1 | B => 2 | D => 3
def phase : ℕ → State | 0 => A | 1 => C | 2 => B | _ => D

def read (x d b : ℕ) := (x >>> d) &&& ((1 <<< b) - 1)
def coord (x d : ℕ) : ℤ := (read x d 10 : ℤ) - 512
def row (x d : ℕ) : V := ⟨coord x d,coord x (d+10),coord x (d+20)⟩
def matrix (x : ℕ) : M := ⟨row x 0,row x 30,row x 60⟩
def opposite (q : V) : V := ⟨-q.x,-q.b,-q.y⟩
def flip (m : M) : M := ⟨m.a,opposite m.b,opposite m.c⟩

structure Panel where
  p : ℕ
  r : ℤ
  t : ℤ
  data : ℕ

namespace Panel
def κ (g : Panel) := g.p+1
def chunk (g : Panel) (i : ℕ) := g.data >>> (i*212)
def block (g : Panel) (i : ℕ) := g.chunk (i % g.κ)
def rot (g : Panel) (i : ℕ) := read (g.block i) 90 2
def mat (g : Panel) (i : ℕ) := matrix (g.block i)
def rotM (j : ℕ) (a : Move) := letter ((j+code a) % 3)

def model (g : Panel) : Scheme where
  p := g.p
  κ := g.κ
  M := g.mat
  side := fun i s => phase (read (g.chunk i) (124 + 2*sid s) 2)
  push := fun i a => read (g.block i) (92+8*code a) 8
  move := fun i a => rotM (g.rot i) a
  inv := fun i => read (g.chunk i) 116 8

def pull (g : Panel) (i : ℕ) (a : Move) := read (g.chunk i) (132+8*code a) 8
def idOf (g : Panel) (i : ℕ) := read (g.chunk i) 156 8
def src (g : Panel) (i : ℕ) := read (g.chunk i) 164 8
def coef (g : Panel) (i : ℕ) (j : ℕ) : ℤ := read (g.chunk i) (172+8*j) 8
def rev (g : Panel) (i : ℕ) := read (g.chunk i) 196 8
def alt (g : Panel) (i : ℕ) := read (g.chunk i) 204 8
end Panel

def checkRow (p : ℤ) (v : V) (c : ℤ) (u : V) :=
  (u.x-c*v.x) % p == 0 && (u.b-c*v.b) % p == 0 && (u.y-c*v.y) % p == 0

def Panel.link (g : Panel) (i : ℕ) : Bool :=
  let t := g.idOf i
  let v := normal g.p g.r g.t i
  let m := g.mat t
  decide (t < g.κ) && (g.src t == i) &&
    checkRow g.p v (g.coef i 0) m.a && checkRow g.p v (g.coef i 1) m.b &&
    checkRow g.p v (g.coef i 2) m.c

def Panel.test (g : Panel) :=
  (g.r^2+g.t^2+1) % (g.p:ℤ) == 0 &&
  g.model.test g.pull &&
  (List.range g.κ).all fun i => g.link i && sideTest g.p (g.mat i) (g.model.side i)

variable {p c : ℤ} {i j n : ℕ} {v w u : V} {g : Panel}

lemma checkRow_ok (h : checkRow p v c u = true) (hp : p ∣ v.dot w) : p ∣ u.dot w := by
  simp only [checkRow,Bool.and_eq_true,beq_iff_eq,← Int.dvd_iff_emod_eq_zero] at h
  rw [show u.dot w = (u.x-c*v.x)*w.x+(u.b-c*v.b)*w.b+(u.y-c*v.y)*w.y+c*v.dot w by
    unfold V.dot;ring]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left h.1.1 _)
    (dvd_mul_of_dvd_left h.1.2 _)) (dvd_mul_of_dvd_left h.2 _)) (dvd_mul_of_dvd_right hp _)

lemma Panel.link_ok (h : g.link i = true)
    (hp : (g.p:ℤ) ∣ (normal g.p g.r g.t i).dot w) :
    g.idOf i < g.κ ∧ g.src (g.idOf i) = i ∧ g.model.Touch w (g.idOf i) := by
  simp only [link,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,checkRow_ok h.1.1.2 hp,checkRow_ok h.1.2 hp,checkRow_ok h.2 hp⟩

lemma Panel.two (ht : g.test = true) (hp : g.p.Prime) (hl : 3 < g.p)
    (hs : ¬NoSplit (6*n+1) g.p) (hv : Point n v) :
    ∃ i j, i < g.κ ∧ j < g.κ ∧ i ≠ j ∧ g.model.Touch v i ∧ g.model.Touch v j := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ht
  obtain ⟨i,j,hi,hj,hij,hi',hj'⟩ :=
    two_planes hp (by omega) (Int.dvd_of_emod_eq_zero ht.1.1) hs hv
  obtain ⟨il,ir,it⟩ := link_ok (ht.2 i (Nat.lt_succ_of_le hi)).1 hi'
  obtain ⟨jl,jr,jt⟩ := link_ok (ht.2 j (Nat.lt_succ_of_le hj)).1 hj'
  exact ⟨_,_,il,jl,fun e => hij (ir.symm.trans ((congrArg g.src e).trans jr)),it,jt⟩

lemma Panel.sign (g : Panel) (i : ℕ) (v : V) (h : g.model.Touch v i) :
    g.model.Touch v (i % g.κ) := by
  change divisible g.p ((g.mat i).act v) at h
  change divisible g.p ((g.mat (i % g.κ)).act v)
  simpa only [mat,block,Nat.mod_mod] using h

lemma Panel.laws (ht : g.test = true) (hp : g.p.Prime) (hl : 3 < g.p) : g.model.Laws := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have ha : (g.p:ℤ) % 2 = 1 := by omega
  have hb : (g.p:ℤ) % 3 ≠ 0 := by
    have h : ¬ 3 ∣ g.p := fun h => by
      rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
    omega
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ht
  exact Scheme.of_test ht.1.2 (by change 0 < (g.p:ℤ);omega) hb (fun i _ => sign g i)
    (fun i hi _ _ _ => side_valid ha (ht.2 i hi).2)

end Polygonal456.PlaneTest
end

section
/-! Testing matrix products with a single pair of vectors.
The vectors pick out nine different base-2^24 digits. -/

namespace Polygonal456.PlaneTest.Word
open Polygonal345 Plane Grid Route State Move Sky Sieve

def h : ℕ := 16777216
def z : ℕ := 4722366482869645213696
def limit (v : V) (l : ℤ) := |v.x| ≤ l ∧ |v.b| ≤ l ∧ |v.y| ≤ l
def size (m : M) (l : ℤ) := limit m.a l ∧ limit m.b l ∧ limit m.c l
def eval (k : ℕ) (v : V) := v.x+(k:ℤ)*(v.b+(k:ℤ)*v.y)
def vector (k : ℕ) : V := ⟨1,k,(k:ℤ)^2⟩
def total (m : M) := eval z (m.act (vector h))

variable {m t : M} {u v : V} {a k d p : ℕ} {l : ℤ}

lemma dot_vec (u : V) (k : ℕ) : u.dot (vector k) = eval k u := by
  unfold vector V.dot eval
  dsimp only
  ring

lemma eval_inj (hk : 2*l < (k:ℤ)) (hu : limit u l) (hv : limit v l)
    (he : eval k u = eval k v) : u = v := by
  have hx : u.x = v.x := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show (k:ℤ) ∣ u.x-v.x from
      ⟨v.b+(k:ℤ)*v.y-(u.b+(k:ℤ)*u.y),by unfold eval at he;linear_combination he⟩)
    simp only [limit,abs_le] at hu hv
    omega
  have hn : (k:ℤ) ≠ 0 := by simp only [limit,abs_le] at hu;omega
  rw [eval,eval,hx] at he
  have hb := mul_left_cancel₀ hn (add_left_cancel he)
  have hc : u.b = v.b := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show (k:ℤ) ∣ u.b-v.b from
      ⟨v.y-u.y,by linear_combination hb⟩)
    simp only [limit,abs_le] at hu hv
    omega
  rw [hc] at hb
  have hy := mul_left_cancel₀ hn (add_left_cancel hb)
  cases u;cases v
  exact (V.mk.injEq ..).mpr ⟨hx,hc,hy⟩

lemma eval_le (hu : limit u 4000000) : |u.dot (vector h)| ≤ 1200000000000000000000 := by
  rw [dot_vec,eval]
  simp only [limit,abs_le] at hu
  rw [abs_le];norm_num [h]
  omega

lemma total_inj (hm : size m 4000000) (ht : size t 4000000)
    (he : total m = total t) : m = t := by
  have aux (a : M) (hh : size a 4000000) : limit (a.act (vector h)) 1200000000000000000000 :=
    ⟨eval_le hh.1,eval_le hh.2.1,eval_le hh.2.2⟩
  have hv := eval_inj (by decide : 2*(1200000000000000000000:ℤ)<(z:ℤ))
    (aux m hm) (aux t ht) he
  simp only [M.act,V.mk.injEq,dot_vec] at hv
  have hl : 2*(4000000:ℤ)<(h:ℤ) := by decide
  cases m;cases t
  exact (M.mk.injEq ..).mpr ⟨eval_inj hl hm.1 ht.1 hv.1,eval_inj hl hm.2.1 ht.2.1 hv.2.1,
    eval_inj hl hm.2.2 ht.2.2 hv.2.2⟩

lemma read_lt (x d b : ℕ) : read x d b < 2^b := by
  unfold read
  rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

lemma size_matrix (x : ℕ) : size (matrix x) 512 := by
  have aux (d : ℕ) : |coord x d| ≤ 512 := by
    have := read_lt x d 10
    unfold coord;rw [abs_le]
    omega
  exact ⟨⟨aux _,aux _,aux _⟩,⟨aux _,aux _,aux _⟩,aux _,aux _,aux _⟩

lemma size_flip (hm : size m l) : size (flip m) l := by
  simpa [size,flip,limit,opposite] using hm

lemma size_turn (a : Move) : size (turn a) 512 := by
  cases a <;> unfold size limit <;> decide

lemma cols (hm : size m l) : limit m.X l ∧ limit m.B l ∧ limit m.Y l :=
  ⟨⟨hm.1.1,hm.2.1.1,hm.2.2.1⟩,⟨hm.1.2.1,hm.2.1.2.1,hm.2.2.2.1⟩,
    hm.1.2.2,hm.2.1.2.2,hm.2.2.2.2⟩

lemma mul_le {a b : ℤ} (ha : |a| ≤ 512) (hb : |b| ≤ 512) : |a*b| ≤ 262144 :=
  (abs_mul a b).trans_le (mul_le_mul ha hb (abs_nonneg _) (by decide))

lemma dot_le (hu : limit u 512) (hv : limit v 512) : |u.dot v| ≤ 4000000 := by
  have := mul_le hu.1 hv.1
  have := mul_le hu.2.1 hv.2.1
  have := mul_le hu.2.2 hv.2.2
  unfold V.dot;simp only [abs_le] at *;omega

lemma inner_le (hu : limit u 512) (hv : limit v 512) : |innerQ u v| ≤ 4000000 := by
  have := mul_le hu.1 hv.1
  have := mul_le hu.2.1 hv.2.1
  have := mul_le hu.2.2 hv.2.2
  rw [innerQ,mul_assoc,mul_assoc 6];simp only [abs_le] at *
  omega

lemma size_prod (hm : size m 512) (ht : size t 512) : size (m.prod t) 4000000 := by
  obtain ⟨hx,hb,hy⟩ := cols ht
  have hr {v : V} (hv : limit v 512) : limit (v.row t) 4000000 :=
    ⟨dot_le hv hx,dot_le hv hb,dot_le hv hy⟩
  exact ⟨hr hm.1,hr hm.2.1,hr hm.2.2⟩

def obs (m : M) (u : V) := V.mk (innerQ u m.X) (innerQ u m.B) (innerQ u m.Y)
def energy (m : M) : M := ⟨obs m m.X,obs m m.B,obs m m.Y⟩
def standard (p : ℕ) : M :=
  ⟨⟨(p:ℤ)*p,0,0⟩,⟨0,3*(p:ℤ)*p,0⟩,⟨0,0,6*(p:ℤ)*p⟩⟩

lemma size_energy (hm : size m 512) : size (energy m) 4000000 := by
  obtain ⟨hx,hb,hy⟩ := cols hm
  have hr {v : V} (hv : limit v 512) : limit (obs m v) 4000000 :=
    ⟨inner_le hv hx,inner_le hv hb,inner_le hv hy⟩
  exact ⟨hr hx,hr hb,hr hy⟩

lemma size_both (hp : p ≤ 200) :
    size (standard p) 4000000 ∧ size (scalar ((p:ℤ)*p)) 4000000 := by
  have h := mul_le (a:=(p:ℤ)) (b:=(p:ℤ)) (by rw [abs_le];omega) (by rw [abs_le];omega)
  simp only [size,limit,standard,scalar,mul_assoc,abs_le] at *
  omega

lemma energy_ok (hm : size m 512) (hp : p ≤ 200) (he : total (energy m) = total (standard p)) :
    innerQ m.X m.X = (p:ℤ) * p ∧ innerQ m.B m.B = 3 * p * (p:ℤ) ∧
    innerQ m.Y m.Y = 6 * p * (p:ℤ) ∧ innerQ m.X m.B = 0 ∧ innerQ m.X m.Y = 0 ∧
    innerQ m.B m.Y = 0 := by
  have hu := total_inj (size_energy hm) (size_both hp).1 he
  simp only [energy,obs,standard,M.mk.injEq,V.mk.injEq] at hu
  exact ⟨hu.1.1,hu.2.1.2.1,hu.2.2.2.2,hu.1.2.1,hu.1.2.2,hu.2.1.2.2⟩

lemma total_energy (m : M) :
    total (energy m) = innerQ (m.act (vector z)) (m.act (vector h)) := by
  simp only [total,energy,obs,M.X,M.B,M.Y,M.act,vector,V.dot,innerQ,eval]
  ring

lemma total_prod (m t : M) :
    total (m.prod t) = ((vector z).row m).dot (t.act (vector h)) := by
  rw [total,prod_act,V.dot_row,← dot_vec]
  simp only [vector,V.dot];ring

end Polygonal456.PlaneTest.Word
end

section
/-! Natural-number version of the two test vectors. -/

namespace Polygonal456.PlaneTest.Word
open Polygonal345 Plane Grid Route State Move Sky Sieve

structure Raw where
  x : ℕ
  b : ℕ
  y : ℕ

def bias (w : ℕ) := 512*(1+w+w*w)
def val (w x d o : ℕ) := read x d 10 + w*(read x (d+o) 10+w*read x (d+o+o) 10)
def negVal (w x d : ℕ) :=
  read x d 10 + w*((1024-read x (d+30) 10)+w*(1024-read x (d+60) 10))
def push (w x : ℕ) : Raw := ⟨val w x 0 10,val w x 30 10,val w x 60 10⟩
def pull (x : ℕ) (sg : Bool) : Raw :=
  if sg then ⟨negVal z x 0,negVal z x 10,negVal z x 20⟩
  else ⟨val z x 0 30,val z x 10 30,val z x 20 30⟩
def decoded (k : ℕ) (t : Raw) : V :=
  ⟨(t.x:ℤ)-bias k,(t.b:ℤ)-bias k,(t.y:ℤ)-bias k⟩
def node (x : ℕ) (sg : Bool) := if sg then flip (matrix x) else matrix x

def spin : Move → ℕ
  | Z => 620781638066209956783718915
  | U => 620785180987234916728567296
  | W => 620785178681391905354812928

lemma spin_correct (a : Move) : matrix (spin a) = turn a := by cases a <;> rfl

variable {x y k i j p : ℕ} {f e : Bool} {g : Panel}

lemma size_node (x : ℕ) (sg : Bool) : size (node x sg) 512 := by
  unfold node;split
  · exact size_flip (size_matrix _)
  · exact size_matrix _

lemma val_push (x k d : ℕ) :
    (val k x d 10:ℤ)-bias k = eval k (row x d) := by
  simp only [val,bias,eval,row,coord,show d+10+10=d+20 from rfl]
  push_cast;ring

lemma decoded_push (k x : ℕ) : decoded k (push k x) = (matrix x).act (vector k) := by
  simp only [decoded,push,matrix,M.act,dot_vec,val_push]

lemma val_pull (x d : ℕ) : (val z x d 30:ℤ)-bias z =
    (vector z).dot ⟨coord x d,coord x (d+30),coord x (d+60)⟩ := by
  simp only [val,bias,V.dot,coord,vector,show d+30+30=d+60 from rfl]
  push_cast;ring

lemma val_neg (x d : ℕ) : (negVal z x d:ℤ)-bias z =
    (vector z).dot ⟨coord x d,-coord x (d+30),-coord x (d+60)⟩ := by
  have hl (i : ℕ) : read x i 10 ≤ 1024 := (read_lt x i 10).le
  simp only [negVal,bias,V.dot,coord,vector,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (hl _)]
  push_cast;ring

lemma decoded_pull (x : ℕ) (sg : Bool) :
    decoded z (pull x sg) = (vector z).row (node x sg) := by
  cases sg
  · exact (V.mk.injEq ..).mpr ⟨val_pull x 0,val_pull x 10,val_pull x 20⟩
  · exact (V.mk.injEq ..).mpr ⟨val_neg x 0,val_neg x 10,val_neg x 20⟩

abbrev Bill := ℕ × ℕ
def cost (c r : Raw) : Bill :=
  (c.x*r.x+c.b*r.b+c.y*r.y+3*bias z*bias h,
    bias z*(r.x+r.b+r.y)+bias h*(c.x+c.b+c.y))

def weighted (c r : Raw) : Bill :=
  (c.x*r.x+3*c.b*r.b+6*c.y*r.y+10*bias z*bias h,
    bias z*(r.x+3*r.b+6*r.y)+bias h*(c.x+3*c.b+6*c.y))

def testCost (x : ℕ) (sg : Bool) (y : ℕ) := cost (pull x sg) (push h y)
def agrees (a b : Bill) := (a.1+b.2 == a.2+b.1)
def net (a : Bill) := (a.1:ℤ)-a.2

lemma net_agree {a b : Bill} (h : agrees a b = true) : net a = net b := by
  simp only [agrees,beq_iff_eq] at h
  unfold net;omega

lemma net_eq {a : Bill} {b : ℕ} (h : a.1 == a.2+b) : net a = b := by
  rw [beq_iff_eq] at h
  unfold net;omega

lemma cost_ok (c r : Raw) : net (cost c r) = (decoded z c).dot (decoded h r) := by
  simp only [cost,net,decoded,V.dot]
  push_cast;ring

lemma weighted_ok (c r : Raw) : net (weighted c r) = innerQ (decoded z c) (decoded h r) := by
  simp only [weighted,net,decoded,innerQ]
  push_cast;ring

lemma net_prod (x y : ℕ) (sg : Bool) :
    net (testCost x sg y) = total ((node x sg).prod (matrix y)) := by
  rw [testCost,cost_ok,decoded_pull,decoded_push,total_prod]

def diag (p : ℕ) := p*p*(1+z*h+z*z*h*h)
def mass (p : ℕ) := p*p*(1+3*z*h+6*z*z*h*h)

lemma total_diag (p : ℕ) : total (scalar ((p:ℤ)*p)) = diag p := by
  simp only [total,scalar,diag,eval,M.act,vector,V.dot]
  push_cast;ring

lemma total_standard (p : ℕ) : total (standard p) = mass p := by
  simp only [total,standard,mass,eval,M.act,vector,V.dot]
  push_cast;ring

def isGram (x p : ℕ) :=
  let w := weighted (push z x) (push h x)
  w.1 == w.2+mass p &&
   ((read x 0 10)+1024) % 3 == p % 3 &&
   ((read x 10 10)+1024) % 3 == 0 && ((read x 20 10)+1024) % 3 == 0

lemma gram_ok (hp : p ≤ 200) (h₀ : isGram x p = true) : Gram p (matrix x) := by
  simp only [isGram,Bool.and_eq_true] at h₀
  have hr := net_eq h₀.1.1.1
  rw [weighted_ok,decoded_push,decoded_push,← total_energy,← total_standard] at hr
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := energy_ok (size_matrix _) hp hr
  simp only [beq_iff_eq] at h₀
  refine ⟨ha,hb,hc,hd,he,hf,?_⟩
  simp only [matrix,row,coord,Nat.zero_add]
  omega

def inverse (x : ℕ) (sg : Bool) (y p : ℕ) :=
  let b := testCost x sg y
  b.1 == b.2+diag p

lemma inverse_ok (hp : p ≤ 200) (he : inverse x f y p = true) :
    (node x f).prod (matrix y) = scalar ((p:ℤ)*p) := by
  apply total_inj (size_prod (size_node ..) (size_matrix _)) (size_both hp).2
  rw [← net_prod,total_diag]
  exact net_eq he

def connects (x : ℕ) (sg : Bool) (y : ℕ) (a b : Move) :=
  agrees (testCost (spin b) false y) (testCost x sg (spin a))

lemma connects_ok {a b : Move} (he : connects x f y a b = true) :
    (turn b).prod (matrix y) = (node x f).prod (turn a) := by
  have ht := net_agree he
  change net (testCost (spin b) false y) = net (testCost x f (spin a)) at ht
  rw [net_prod,net_prod,show node (spin b) false = turn b from spin_correct b,spin_correct] at ht
  exact total_inj (size_prod (size_turn b) (size_matrix _))
    (size_prod (size_node ..) (size_turn a)) ht

end Polygonal456.PlaneTest.Word
end

section
/-! Verify the cyclic choice of signs, movement rules and inverse table. -/

namespace Polygonal456.PlaneTest
open Polygonal345 Plane Grid Route State Move Sky Sieve

lemma eqM_refl (x : M) : eqM x x = true := by simp [eqM,eqV]
lemma moves_iff {P : Move → Bool} : moves P = true ↔ ∀ a, P a = true := by
  refine ⟨moves_ok,fun h => ?_⟩
  simp [moves,h]

namespace Panel
variable {g : Panel} {i : ℕ}
lemma first (hi : i < g.κ) : g.model.M i = matrix (g.chunk i) := by
  change g.mat i = _
  rw [mat,block,Nat.mod_eq_of_lt hi]

lemma index (g : Panel) (i : ℕ) :
    g.model.M i = g.model.M (i % g.κ) ∧
    (∀ a, g.model.push i a = g.model.push (i % g.κ) a) ∧
    (∀ a, g.model.move i a = g.model.move (i % g.κ) a) := by
  simp only [model,mat,block,rot,Nat.mod_mod,and_self];exact ⟨trivial,fun _ => trivial⟩

def movesTest (g : Panel) (i : ℕ) (a : Move) : Bool :=
  let m := g.model
  let j := m.push i a
  decide (j < g.κ) && Word.connects (g.chunk j) false (g.chunk i) a (m.move i a) &&
    (g.pull (m.succ i a) a == i)

def checks (g : Panel) (i : ℕ) :=
  let m := g.model
  let j := m.inv i
  Word.isGram (g.chunk i) g.p && decide (j < g.κ) &&
    Word.inverse (g.chunk j) false (g.chunk i) g.p &&
    moves (g.movesTest i)

def fast (g : Panel) :=
  decide (g.p ≤ 200) &&
  (g.r^2+g.t^2+1) % (g.p:ℤ) == 0 &&
  (List.range g.κ).all fun i =>
    g.checks i && g.link i && sideTest g.p (g.mat i) (g.model.side i)

def valid (g : Panel) (i : ℕ) :=
  Gram g.model.p (g.model.M i) ∧ ∀ a,
    g.model.push i a < 2*g.κ ∧
    (turn (g.model.move i a)).prod (g.model.M i) =
      (g.model.M (g.model.push i a)).prod (turn a)

lemma validated (hp : g.p ≤ 200) (hi : i < g.κ) (ht : g.checks i = true) :
    g.valid i := by
  simp only [checks,moves_iff,movesTest,Bool.and_eq_true,decide_eq_true_eq] at ht
  refine ⟨?_,?_⟩
  · rw [first hi];exact Word.gram_ok hp ht.1.1.1
  intro a
  obtain ⟨⟨hl,he⟩,_⟩ := ht.2 a
  rw [first hi,first hl]
  exact ⟨by omega,Word.connects_ok he⟩

lemma closed (ht : ∀ j, j < g.κ → g.valid j) (i : ℕ) : g.valid i := by
  have hh := index g i
  have h := ht _ (Nat.mod_lt i (Nat.succ_pos g.p))
  unfold valid
  simp only [hh.1,hh.2.1,hh.2.2]
  exact h

lemma fast_ok (ht : g.fast = true) : g.test = true := by
  simp only [fast,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  have hp := ht.1.1
  have hh := closed (g:=g) (fun i hi => validated hp hi (ht.2 i hi).1.1)
  simp only [test,Scheme.test,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    moves_iff]
  refine ⟨⟨ht.1.2,?_,?_⟩,fun i hi => ⟨(ht.2 i hi).1.2,(ht.2 i hi).2⟩⟩
  · intro i hi
    refine ⟨(hh i).1,fun a => ⟨((hh i).2 a).1,?_⟩⟩
    rw [((hh i).2 a).2,eqM_refl]
  · intro i hi
    have hf := (ht.2 i hi).1.1
    simp only [checks,moves_iff,movesTest,Bool.and_eq_true,decide_eq_true_eq] at hf
    have hi2 : g.model.inv i < 2*g.model.κ := (hf.1.1.2).trans_le (by change g.κ ≤ 2*g.κ;omega)
    refine ⟨⟨hi2,?_⟩,fun a => (hf.2 a).2⟩
    have hv := Word.inverse_ok hp hf.1.2
    change (matrix (g.chunk (g.model.inv i))).prod (matrix (g.chunk i)) = _ at hv
    rw [first hi,first hf.1.1.2,hv]
    exact eqM_refl _

end Panel
end Polygonal456.PlaneTest
end

section
/-! Applying the same label mask in all the cells of a table. -/

namespace Polygonal456.Wire

def stretch (u x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let y := stretch u x n
    if x.testBit n then y ||| (low u <<< (u*n)) else y

def lift (u n w x : ℕ) := rep (u*n) w (if u == 1 then x else stretch u x n)
def pos (u n a i j : ℕ) := u*n*a+(u*i+j)

variable {d u n w x k a b i j l q : ℕ}

lemma impossible (i : ℕ) : ¬hit 0 i := by simp [hit]

lemma hit.change (h : hit x i) (he : i = j) : hit x j := he ▸ h

lemma hit.local (h : hit x i) (hi : i < n) (hj : j < u) :
    hit (if u == 1 then x else stretch u x n) (u*i+j) := by
  split
  · rename_i he
    rw [beq_iff_eq] at he
    exact h.change (by rw [he,one_mul];omega)
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stretch]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi|rfl
    · split
      · exact (ih hi).left _
      · exact ih hi
    · unfold hit at h;rw [ite_eq_left h]
      exact ((low_iff.mpr hj).shift _).right _

lemma hit.lift (h : hit x i) (hi : i < n) (hj : j < u) (ha : a < w) :
    hit (Wire.lift u n w x) (pos u n a i j) :=
  (h.local hi hj).rep _ ha

lemma stretch_out (h : hit (stretch u x n) l) :
    ∃ i j, i < n ∧ j < u ∧ hit x i ∧ l = u*i+j := by
  induction n with
  | zero => exact (impossible _ h).elim
  | succ n ih =>
    have next (ht : hit (stretch u x n) l) :
        ∃ i j, i < n+1 ∧ j < u ∧ hit x i ∧ l = u*i+j := by
      obtain ⟨i,j,hi,hj,he⟩ := ih ht
      exact ⟨i,j,by omega,hj,he⟩
    rw [stretch] at h
    split at h
    · rename_i hn
      rcases or_iff.mp h with ht|ht
      · exact next ht
      obtain ⟨hs,ht⟩ := left_iff.mp ht
      exact ⟨n,l-u*n,by omega,low_iff.mp ht,hn,by omega⟩
    · exact next h

lemma lift_out (h : hit (lift u n w x) l) (hw : 0 < w) (hx : x < 2^n) :
    ∃ a i j, a < w ∧ i < n ∧ j < u ∧ hit x i ∧ l = pos u n a i j := by
  obtain ⟨a,ha,b,hb,he⟩ := copies_from h hw
  split at hb
  · rename_i hu
    rw [beq_iff_eq] at hu
    exact ⟨_,b,0,ha,hb.lt hx,by omega,hb,by simpa [pos,hu] using he⟩
  · obtain ⟨i,j,hi,hj,ht,rfl⟩ := stretch_out hb
    exact ⟨_,_,_,ha,hi,hj,ht,he⟩

lemma offset_lt (hi : i < n) (hj : j < u) : u*i+j < u*n :=
  (Nat.add_lt_add_left hj _).trans_le (by
    rw [← Nat.mul_succ];exact Nat.mul_le_mul_left _ hi)

lemma pos_unique (hi : i < n) (hj : j < u) (hl : l < n) (hq : q < u)
    (he : pos u n a i j = pos u n b l q) : i = l := by
  unfold pos at he
  have ht := congrArg (· % (u*n)) he
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (offset_lt hi hj),
    Nat.mod_eq_of_lt (offset_lt hl hq)] at ht
  exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < u)
    (show u*i = u*l by
      have hm := congrArg (· % u) ht
      simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hq] at hm
      omega))

lemma upper (hx : x <<< d < 2^n) : x < 2^n := by
  rw [Nat.shiftLeft_eq] at hx
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hx

lemma lift_iff (hx : x < 2^n) (ha : a < w) (hi : i < n) (hj : j < u) :
    hit (lift u n w x) (pos u n a i j) ↔ hit x i := by
  refine ⟨?_,fun h => h.lift hi hj ha⟩
  intro h
  obtain ⟨_,_,_,_,hl,hq,hh,he⟩ := lift_out h (by omega) hx
  exact hh.change (pos_unique hl hq hi hj he.symm)

lemma pos_shift (u n a i j d : ℕ) : u*d+pos u n a i j = pos u n a (d+i) j := by
  unfold pos;ring

lemma lift_shift_iff (hx : x <<< d < 2^n) (ha : a < w) (hi : i < n) (hj : j < u) :
    hit (lift u n w x <<< (u*d)) (pos u n a i j) ↔ hit (x <<< d) i := by
  rw [left_iff,left_iff]
  constructor
  · rintro ⟨hm,hh⟩
    obtain ⟨b,l,q,_,_,hq,ht,he⟩ := lift_out hh (by omega) (upper hx)
    have hc := ht.shift d
    have hu := pos_unique hi hj (hc.lt hx) hq (a:=a) (b:=b) (by rw [← pos_shift,← he];omega)
    subst i
    exact left_iff.mp hc
  · rintro ⟨hm,hh⟩
    have hl : i-d < n := by omega
    have ht := (hh.lift hl hj ha).shift (u*d)
    rw [pos_shift,Nat.add_sub_of_le hm] at ht
    exact left_iff.mp ht

end Polygonal456.Wire
end

section
/-! Disjoint exchanges between positions a fixed distance apart.
The same list of exchanges works at any number of rows or columns. -/

namespace Polygonal456.Wire

def swap (d m x : ℕ) :=
  let t := (x ^^^ (x >>> d)) &&& m
  x ^^^ t ^^^ (t <<< d)
def target (d m i : ℕ) :=
  if m.testBit i then d+i else if (m <<< d).testBit i then i-d else i

variable {x d m i j a u n w : ℕ}

lemma swap_get (h : ¬(hit m i ∧ hit (m <<< d) i)) :
    (swap d m x).testBit i = x.testBit (target d m i) := by
  simp only [swap,target,hit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight] at *
  by_cases hl : d ≤ i
  · simp only [decide_eq_true hl,ge_iff_le,Bool.true_and,Nat.add_sub_of_le hl] at *
    cases e : m.testBit i <;> cases f : m.testBit (i-d) <;> simp [e,f] at *
    cases x.testBit i <;> cases x.testBit (i-d) <;> rfl
  · cases m.testBit i <;> simp [hl]

structure Switch where
  d : ℕ
  m : ℕ

namespace Switch

def test (s : Switch) (n : ℕ) :=
  decide (s.m <<< s.d < 1 <<< n) && (s.m &&& (s.m <<< s.d) == 0)

def go (s : Switch) (i : ℕ) := target s.d s.m i
def run (s : Switch) (u n w x : ℕ) := swap (u*s.d) (lift u n w s.m) x

variable {s : Switch}

lemma lt (hs : s.test n = true) : s.m <<< s.d < 2^n := by
  simpa [Nat.one_shiftLeft] using (Bool.and_eq_true_iff.mp hs).1

lemma disjoint (hs : s.test n = true) (i : ℕ) :
    ¬(hit s.m i ∧ hit (s.m <<< s.d) i) := by
  intro h
  have ht := h.1.and h.2
  rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp hs).2] at ht
  exact impossible _ ht

lemma go_lt (hs : s.test n = true) (hi : i < n) : s.go i < n := by
  unfold go target
  split
  · rename_i h
    exact ((show hit s.m i from h).shift _).lt (lt hs)
  · split <;> omega

lemma get (hs : s.test n = true) (ha : a < w) (hi : i < n) (hj : j < u) (x : ℕ) :
    (s.run u n w x).testBit (pos u n a i j) = x.testBit (pos u n a (s.go i) j) := by
  have he := lift_iff (upper (lt hs)) ha hi hj
  have hf := lift_shift_iff (lt hs) ha hi hj
  have hd := mt (And.imp he.mp hf.mp) (disjoint hs i)
  rw [run,swap_get hd,go,target,target]
  unfold hit at he hf
  simp only [he,hf]
  split
  · rw [pos_shift]
  split
  · rename_i h
    have hk := (left_iff.mp (show hit (s.m <<< s.d) i from h)).1
    have ho := pos_shift u n a (i-s.d) j s.d
    rw [Nat.add_sub_of_le hk] at ho
    rw [← ho,Nat.add_sub_cancel_left]
  rfl

end Switch

abbrev Net := List Switch

namespace Net
def test (n : ℕ) (l : Net) := l.all (fun t => t.test n)
def map : Net → ℕ → ℕ
  | [],i => i
  | s::ss,i => map ss (s.go i)

def run (u n w x : ℕ) : Net → ℕ
  | [] => x
  | s::ss => s.run u n w (run u n w x ss)

variable {l : Net}

lemma map_lt (ht : test n l = true) (hi : i < n) : map l i < n := by
  induction l generalizing i with
  | nil => exact hi
  | cons s l ih =>
    rw [test,List.all_cons,Bool.and_eq_true] at ht
    exact ih ht.2 (Switch.go_lt ht.1 hi)

lemma get (ht : test n l = true) (ha : a < w) (hi : i < n) (hj : j < u) (x : ℕ) :
    (run u n w x l).testBit (pos u n a i j) = x.testBit (pos u n a (map l i) j) := by
  induction l generalizing i with
  | nil => rfl
  | cons s l ih =>
    rw [test,List.all_cons,Bool.and_eq_true] at ht
    rw [run,Switch.get ht.1 ha hi hj,map]
    exact ih ht.2 (Switch.go_lt ht.1 hi)

def once (n w : ℕ) (l : Net) (x : ℕ) := run 1 n w x l
def twice (n w : ℕ) (l : Net) (x : ℕ) := once n (n*w) l (run n n w x l)

lemma single (ht : test n l = true) (ha : a < w) (hi : i < n) (x : ℕ) :
    (once n w l x).testBit (n*a+i) = x.testBit (n*a+map l i) := by
  simpa [once,pos] using get ht ha hi (show 0 < 1 by decide) x

lemma pair (ht : test n l = true) (ha : a < w) (hi : i < n) (hj : j < n) (x : ℕ) :
    (twice n w l x).testBit (n*(n*a+j)+i) = x.testBit (n*(n*a+map l j)+map l i) := by
  rw [twice,single ht (offset_lt ha hj) hi]
  simpa only [pos,mul_add,← mul_assoc,add_assoc] using get ht ha hj (map_lt ht hi) x

end Net
end Polygonal456.Wire
end

section
/-! Wiring for a split prime. Each of the three permutations of the
labels is a small switch followed by one common permutation. -/

namespace Polygonal456.PlaneTest
open Polygonal345 Plane Grid Route State Move Sky Sieve Wire

structure Circuit where
  g : Panel
  k : Net
  inv : Net
  r : Move → Net

namespace Circuit

def width (c : Circuit) := c.g.κ+1
def next (c : Circuit) (i : ℕ) (a : Move) := c.g.model.push i a

def wired (c : Circuit) : Bool :=
  Net.test c.width c.k && Net.test c.width c.inv && moves (fun a => Net.test c.width (c.r a)) &&
    (List.range c.g.κ).all fun i =>
      let j := c.g.rev i
      (Net.map c.k i == j) && decide (j < c.g.κ) &&
      (Net.map c.inv i == c.g.model.inv i) && moves fun a =>
        let l := Net.map (c.r a) i
        decide (l < c.g.κ) && (c.g.rev l == c.next i a) &&
          (Net.map (c.r a) j == c.g.pull i a)

structure OK (c : Circuit) : Prop where
  K : Net.test c.width c.k = true
  I : Net.test c.width c.inv = true
  R : ∀ a, Net.test c.width (c.r a) = true
  rot : ∀ i, i < c.g.κ → ∀ a, Net.map (c.r a) i < c.g.κ
  pull : ∀ i, i < c.g.κ → Net.map c.k i < c.g.κ
  fwd : ∀ i, i < c.g.κ → ∀ a, Net.map c.k (Net.map (c.r a) i) = c.next i a
  bwd : ∀ i, i < c.g.κ → ∀ a, Net.map (c.r a) (Net.map c.k (c.next i a)) = i
  back : ∀ i, i < c.g.κ → Net.map c.inv i = c.g.model.inv i
  inside : ∀ i, i < c.g.κ → c.g.model.inv i < c.g.κ
  goes : ∀ i, i < c.g.κ → ∀ a, c.next i a < c.g.κ

variable {c : Circuit} {i j w l : ℕ} {a : Move}

lemma of_check (hc : c.g.fast = true) (hw : c.wired = true) : c.OK := by
  simp only [Panel.fast,Panel.checks,Panel.movesTest,Bool.and_eq_true,moves_iff,beq_iff_eq,
    List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  simp only [wired,Bool.and_eq_true,moves_iff,beq_iff_eq,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at hw
  have h := hw.2
  have hf (i : ℕ) (hi : i < c.g.κ) := (hc.2 i hi).1.1
  have hx (i : ℕ) (hi : i < c.g.κ) (a : Move) : c.next i a < c.g.κ :=
    ((hf i hi).2 a).1.1
  refine ⟨hw.1.1.1,hw.1.1.2,hw.1.2,fun i hi a => ((h i hi).2 a).1.1,?_,?_,?_,
    fun i hi => (h i hi).1.2,fun i hi => (hf i hi).1.1.2,hx⟩
  · intro i hi;rw [(h i hi).1.1.1];exact (h i hi).1.1.2
  · intro i hi a
    obtain ⟨⟨hl,he⟩,_⟩ := (h i hi).2 a
    rw [(h _ hl).1.1.1,he]
  · intro i hi a
    have hj := h _ (hx i hi a)
    rw [hj.1.1.1,(hj.2 a).2]
    have hh := ((hf i hi).2 a).2
    change c.g.pull (c.next i a % c.g.κ) a = i at hh
    rwa [Nat.mod_eq_of_lt (hx i hi a)] at hh

lemma wi (hi : i < c.g.κ) : i < c.width := Nat.lt_succ_of_lt hi

def idx (c : Circuit) (l i j : ℕ) := c.width*(c.width*l+j)+i
def id1 (c : Circuit) (l i : ℕ) := c.width*l+i
def rotate (c : Circuit) (a : Move) (w x : ℕ) := Net.twice c.width w (c.r a) x
def reverse (c : Circuit) (w x : ℕ) := Net.twice c.width w c.k x
def single (c : Circuit) (a : Move) (w x : ℕ) :=
  Net.once c.width w (c.r a) (Net.once c.width w c.k x)

lemma OK.rotate (hc : c.OK) (hl : l < w) (hi : i < c.g.κ) (hj : j < c.g.κ) (x : ℕ) :
    (c.rotate a w x).testBit (c.idx l i j) =
    x.testBit (c.idx l (Net.map (c.r a) i) (Net.map (c.r a) j)) :=
  Net.pair (hc.R _) hl (wi hi) (wi hj) x

lemma OK.reverse (hc : c.OK) (hl : l < w) (hi : i < c.g.κ) (hj : j < c.g.κ) (x : ℕ) :
    (c.reverse w x).testBit (c.idx l i j) =
    x.testBit (c.idx l (Net.map c.k i) (Net.map c.k j)) :=
  Net.pair hc.K hl (wi hi) (wi hj) x

lemma OK.single (hc : c.OK) (hl : l < w) (hi : i < c.g.κ) (x : ℕ) :
    (c.single a w x).testBit (c.id1 l i) = x.testBit (c.id1 l (c.next i a)) := by
  rw [Circuit.single,id1,id1,Net.single (hc.R _) hl (wi hi),Net.single hc.K hl
    (wi (hc.rot _ hi _)),hc.fwd i hi]

end Circuit
end Polygonal456.PlaneTest
end

section
/-! Necessary continuation rules for two ordered, distinct labels. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Sieve Wire

structure Sound (c : Circuit) (n : ℕ) : Prop extends c.OK where
  laws : c.g.model.Laws
  two : ∀ v, Point n v → ∃ i j, i < c.g.κ ∧ j < c.g.κ ∧ i ≠ j ∧
    c.g.model.Touch v i ∧ c.g.model.Touch v j

structure Link (c : Circuit) (v : V) (i j : ℕ) : Prop where
  il : i < c.g.κ
  jl : j < c.g.κ
  diff : i ≠ j
  it : c.g.model.Touch v i
  jt : c.g.model.Touch v j

def Seen (c : Circuit) (n : ℕ) (s : State) (l : List Move) (i j : ℕ) :=
  ∃ v, Walk n v l ∧ residue v s ∧ c.Link v i j

variable {n i j : ℕ} {v w : V} {s : State} {a b : Move} {l : List Move} {c : Circuit}

lemma sound (hf : c.g.fast = true) (hw : c.wired = true)
    (hp : c.g.p.Prime) (hl : 3 < c.g.p) (hs : ¬NoSplit (6*n+1) c.g.p) :
    c.Sound n :=
  ⟨of_check hf hw,Panel.laws (Panel.fast_ok hf) hp hl,
    fun _ => Panel.two (Panel.fast_ok hf) hp hl hs⟩

lemma Sound.link (hc : c.Sound n) (hv : Point n v) : ∃ i j, c.Link v i j := by
  obtain ⟨i,j,hi,hj,hh,ht,hu⟩ := hc.two v hv
  exact ⟨i,j,hi,hj,hh,ht,hu⟩

lemma Sound.partner (hc : c.Sound n) (hv : Point n v) (hi : i < c.g.κ)
    (ht : c.g.model.Touch v i) : ∃ j, c.Link v i j := by
  obtain ⟨k,l,h⟩ := hc.link hv
  by_cases he : i=k
  · exact ⟨l,he.symm ▸ h⟩
  exact ⟨k,hi,h.il,he,ht,h.it⟩

lemma Link.swap (h : c.Link v i j) : c.Link v j i := ⟨h.jl,h.il,h.diff.symm,h.jt,h.it⟩

lemma Seen.swap (h : c.Seen n s l i j) : c.Seen n s l j i := by
  obtain ⟨v,hv,hs,ht⟩ := h
  exact ⟨v,hv,hs,ht.swap⟩

lemma Seen.bounds (h : c.Seen n s l i j) : i < c.g.κ ∧ j < c.g.κ ∧ i ≠ j := by
  obtain ⟨_,_,_,ht⟩ := h
  exact ⟨ht.il,ht.jl,ht.diff⟩

lemma OK.succ (hc : c.OK) (hi : i < c.g.κ) (a : Move) :
    c.g.model.succ i a = c.next i a := Nat.mod_eq_of_lt (hc.goes i hi a)

lemma Sound.forward (hc : c.Sound n) (hi : i < c.g.κ) (ht : c.g.model.Touch v i)
    (he : (turn a).act v = V.scale 3 w) : c.g.model.Touch w (c.next i a) := by
  rw [← hc.succ hi a]
  exact hc.laws.at_succ hi ht he

lemma Link.after (h : c.Link v i j) (hc : c.Sound n)
    (he : (turn a).act v = V.scale 3 w) : c.Link w (c.next i a) (c.next j a) := by
  refine ⟨hc.goes _ h.il _,hc.goes _ h.jl _,?_,hc.forward h.il h.it he,hc.forward h.jl h.jt he⟩
  intro hx
  apply h.diff
  rw [← hc.bwd _ h.il a,hx,hc.bwd _ h.jl a]

lemma Sound.onto (hc : c.Sound n) (hi : i < c.g.κ) (a : Move) :
    ∃ r < c.g.κ, c.next r a = i := by
  let f : Fin c.g.κ → Fin c.g.κ := fun r => ⟨c.next r.val a,hc.goes _ r.isLt a⟩
  have hf : Function.Injective f := by
    intro r t he
    have ht : c.next r.val a = c.next t.val a := congrArg Fin.val he
    exact Fin.ext ((hc.bwd _ r.isLt a).symm.trans
      ((congrArg (fun i => Net.map (c.r a) (Net.map c.k i)) ht).trans (hc.bwd _ t.isLt a)))
  obtain ⟨r,h⟩ := Finite.surjective_of_injective hf ⟨i,hi⟩
  exact ⟨_,r.isLt,congrArg Fin.val h⟩

lemma scaleK (d : ℤ) (v : V) : K (V.scale d v) = V.scale d (K v) := by simp [K,V.scale]

lemma Sound.backward (hc : c.Sound n) (hi : i < c.g.κ) (ht : c.g.model.Touch w (c.next i a))
    (he : (turn a).act v = V.scale 3 w) : c.g.model.Touch v i := by
  have hl : i < 2*c.g.model.κ := by change i < 2*c.g.κ;omega
  have h := congrArg (fun m : M => m.act v) (hc.laws.push_ok i hl a)
  simp only [prod_act,he,act_scale] at h
  have hr := Grid.reverse h
  obtain ⟨z,hz⟩ := scale_iff.mp ht
  unfold next at hz
  rw [hz,scaleK,act_scale] at hr
  have hh := cancel_three hc.laws.cop (scale_iff.mpr ⟨_,hr.symm⟩)
  simpa only [Scheme.Touch,divisible,K,dvd_neg] using hh

lemma Link.before (h : c.Link w i j) (hc : c.Sound n)
    (he : (turn a).act v = V.scale 3 w) :
    ∃ l r, c.Link v l r ∧ c.next l a = i ∧ c.next r a = j := by
  obtain ⟨l,hl,rfl⟩ := hc.onto h.il a
  obtain ⟨r,hr,rfl⟩ := hc.onto h.jl a
  exact ⟨l,r,⟨hl,hr,fun he => h.diff (congrArg (fun i => c.next i a) he),
    hc.backward hl h.it he,hc.backward hr h.jt he⟩,rfl,rfl⟩

lemma Seen.forward (h : c.Seen n s (a::l) i j) (hc : c.Sound n) :
    c.Seen n (advance s a) l (c.next i a) (c.next j a) := by
  obtain ⟨_,⟨_,w,he,hw⟩,hs,ht⟩ := h
  exact ⟨w,hw,advance_ok hs he,ht.after hc he⟩

lemma Seen.extend (h : c.Seen n s l i j) : ∃ b, c.Seen n s (l++[b]) i j := by
  obtain ⟨v,hv,hs,ht⟩ := h
  obtain ⟨b,hb⟩ := hv.extend
  exact ⟨b,v,hb,hs,ht⟩

lemma Seen.initialSegment (h : c.Seen n s (l++[a]) i j) : c.Seen n s l i j := by
  obtain ⟨v,hv,hs,ht⟩ := h
  exact ⟨v,by simpa using hv.take l.length,hs,ht⟩

lemma Seen.backward (h : c.Seen n s l i j) (hc : c.Sound n) :
    ∃ a u v, c.Seen n (Site.prior s a) (a::l) u v ∧ c.next u a = i ∧ c.next v a = j := by
  obtain ⟨w,hw,hs,ht⟩ := h
  obtain ⟨a,v,he,hv⟩ := prev hw.source
  obtain ⟨i,j,hi,hi',hj'⟩ := ht.before hc he
  obtain ⟨r,hr⟩ := initial hv
  have hh := stated hs (advance_ok hr he)
  rw [hh]
  exact ⟨a,i,j,⟨v,⟨hv,w,he,hw⟩,by rwa [Site.prior_advance],hi⟩,hi',hj'⟩

lemma Seen.peer (h : c.Seen n s l i j) (hc : c.Sound n) :
    ∃ b, c.Seen n (c.g.model.side i s) (c.g.model.converted i l) (c.g.model.inv i) b := by
  obtain ⟨v,hv,hs,ht⟩ := h
  obtain ⟨z,hz⟩ := scale_iff.mp ht.it
  have hi := ht.il
  have hl : i < 2*c.g.model.κ := by change i < 2*c.g.κ;omega
  have hw := hc.laws.convert hl hv hz
  have hb := hc.laws.back hi hz
  rw [Nat.mod_eq_of_lt (show c.g.model.inv i < c.g.model.κ from hc.inside _ hi)] at hb
  obtain ⟨b,hb'⟩ := hc.partner hw.source (hc.inside _ hi) hb
  exact ⟨b,z,hw,hc.laws.sides i hi _ _ _ hs hz,hb'⟩

end Polygonal456.PlaneTest.Circuit
end

section
/-! In a pointed cone in three-space, a positive linear functional
is positive on a ray of intersection of two boundary planes. The proof
uses integer arithmetic, moving in the kernel of the functional until
a new boundary is met. -/

namespace Polygonal456.Active
open Polygonal345 Plane Grid

def Nonzero (v : V) : Prop := v.x ≠ 0 ∨ v.b ≠ 0 ∨ v.y ≠ 0
def Feasible (P : List V) (v : V) := ∀ r ∈ P, 0 ≤ r.dot v
def Spans (P : List V) := ∀ v, Nonzero v → ∃ r ∈ P, r.dot v ≠ 0

variable {P : List V} {v w u a b z : V}

lemma zero_dot (hv : ¬ Nonzero v) (r : V) : r.dot v = 0 := by
  simp only [Nonzero,not_or,not_not] at hv
  simp [V.dot,hv.1,hv.2.1,hv.2.2]

lemma zero_left {v : V} (r : V) (hv : ¬Nonzero v) : v.dot r = 0 := by
  simp only [Nonzero,not_or,not_not] at hv
  simp [V.dot,hv.1,hv.2.1,hv.2.2]

lemma next_plane (hv : Feasible P v) (first : ∃ t ∈ P, t.dot u < 0) :
    ∃ a ∈ P, a.dot u < 0 ∧ ∀ b ∈ P, 0 ≤ a.dot v*b.dot u - a.dot u*b.dot v := by
  classical
  let f (r : V) := (r.dot v : ℚ) / (-(r.dot u:ℚ))
  let L := P.toFinset.filter (fun t => t.dot u < 0)
  have hl : L.Nonempty := by simpa [L,Finset.Nonempty] using first
  obtain ⟨a,ha,hh⟩ := Finset.exists_min_image L f hl
  simp only [L,Finset.mem_filter,List.mem_toFinset] at ha hh
  refine ⟨a,ha.1,ha.2,fun b hb => ?_⟩
  rcases lt_or_ge (b.dot u) 0 with h|h
  · have hf := hh b ⟨hb,h⟩
    unfold f at hf
    rw [div_le_div_iff₀ (neg_pos.mpr (by exact_mod_cast ha.2))
      (neg_pos.mpr (by exact_mod_cast h)),mul_neg,mul_neg,neg_le_neg_iff,mul_comm (b.dot v:ℚ)] at hf
    exact sub_nonneg.mpr (by exact_mod_cast hf)
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg ha.2.le (hv b hb)).trans
      (mul_nonneg (hv a ha.1) h))

lemma boundary (hp : Spans P) (hv : Feasible P v) (hz : 0 < z.dot v)
    (hu : Nonzero u) (he : z.dot u = 0) :
    ∃ a ∈ P, a.dot u ≠ 0 ∧ ∃ w, Feasible P w ∧ 0 < z.dot w ∧ a.dot w = 0 ∧
      ∀ r : V, r.dot u = 0 → r.dot v = 0 → r.dot w = 0 := by
  obtain ⟨t,ht,hn⟩ := hp u hu
  obtain ⟨e,he',en⟩ : ∃ e : ℤ, e ≠ 0 ∧ t.dot (V.scale e u) < 0 := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨1,by decide,by simpa only [V.dot_scale,one_mul]⟩
    exact ⟨-1,by decide,by rw [V.dot_scale];omega⟩
  obtain ⟨a,ha,hl,hb⟩ := next_plane hv ⟨t,ht,en⟩
  let q := V.scale e u
  let w := V.mk (a.dot v*q.x-a.dot q*v.x) (a.dot v*q.b-a.dot q*v.b) (a.dot v*q.y-a.dot q*v.y)
  have form (r : V) : r.dot w = a.dot v*r.dot q-a.dot q*r.dot v := by
    unfold w V.dot;dsimp;ring
  refine ⟨a,ha,?_,w,fun b h => (form b).symm ▸ hb b h,?_,?_,?_⟩
  · intro h;rw [V.dot_scale,h,mul_zero] at hl;omega
  · have hx : z.dot q = 0 := by rw [show q = _ from rfl,V.dot_scale,he,mul_zero]
    rw [form,hx,mul_zero,zero_sub,neg_mul_eq_neg_mul]
    exact mul_pos (neg_pos.mpr hl) hz
  · rw [form,mul_comm,sub_self]
  · intro r hr hs
    have ht : r.dot q = 0 := by rw [show q = _ from rfl,V.dot_scale,hr,mul_zero]
    rw [form,hs,ht,mul_zero,mul_zero,sub_zero]

lemma first_ray (_hz : 0 < z.dot v) : ∃ u : V, Nonzero u ∧ z.dot u = 0 := by
  by_cases hx : z.x = 0
  · exact ⟨⟨1,0,0⟩,Or.inl (by decide),by simp [V.dot,hx]⟩
  exact ⟨⟨-z.b,z.x,0⟩,Or.inr (Or.inl hx),by simp [V.dot];ring⟩

lemma perpendicular (v w : V) :
    v.dot (cross v w) = 0 ∧ w.dot (cross v w) = 0 := by
  simp only [cross,V.dot];constructor <;> ring

lemma cyclic (v w t : V) : v.dot (cross w t) = t.dot (cross v w) := by
  simp only [cross,V.dot];ring

lemma combination (v z a b w : V) :
    z.dot (cross a b) * v.dot w =
    z.dot w * v.dot (cross a b) + a.dot w * v.dot (cross b z) + b.dot w * v.dot (cross z a) := by
  simp only [cross,V.dot];ring

lemma second_ray (ha : a.dot u ≠ 0) (hz : 0 < z.dot w) (hw : a.dot w = 0) :
    Nonzero (cross z a) := by
  by_contra h
  have helper : z.dot w*a.dot u-a.dot w*z.dot u = (cross z a).dot (cross w u) := by
    simp only [cross,V.dot];ring
  rw [zero_left _ h,hw,zero_mul,sub_zero] at helper
  exact mul_ne_zero hz.ne' ha helper

lemma choose (hp : Spans P) (hv : Feasible P v) (hz : 0 < z.dot v) :
    ∃ a ∈ P, ∃ b ∈ P, 0 < z.dot (cross a b) ∧ Feasible P (cross a b) := by
  obtain ⟨u,hu,he⟩ := first_ray hz
  obtain ⟨a,ha,hn,w,hw,hwz,hwa,_⟩ := boundary hp hv hz hu he
  obtain ⟨b,hb,ht,x,hx,hxz,hxb,hxa⟩ :=
    boundary hp hw hwz (second_ray hn hwz hwa) (perpendicular ..).1
  have ha' := hxa a (perpendicular ..).2 hwa
  rw [← cyclic] at ht
  have hh (a b : V) (ha : a.dot x = 0) (hb : b.dot x = 0) (h : 0 < z.dot (cross a b)) :
      Feasible P (cross a b) := by
    intro r hr
    apply nonneg_of_mul_nonneg_right _ hxz
    have hf := combination r z a b x
    rw [ha,hb,zero_mul,zero_mul,add_zero,add_zero] at hf
    exact hf ▸ mul_nonneg h.le (hx r hr)
  rcases lt_or_gt_of_ne ht with h|h
  · have he : 0 < z.dot (cross b a) := by
      rw [show z.dot (cross b a) = -z.dot (cross a b) by simp only [cross,V.dot];ring]
      exact neg_pos.mpr h
    exact ⟨b,hb,a,ha,he,hh b a hxb ha' he⟩
  exact ⟨a,ha,b,hb,h,hh a b ha' hxb h⟩

end Polygonal456.Active
end

section
/-! A common table of directions perpendicular to pairs of normals.
The cross product of two integer vectors of polynomials evaluates
all the ordered pairs at once, using unequal strides for the two
indices. Each determinant occupies one digit. -/

namespace Polygonal456.Chart
open Polygonal345 Plane Active Wire Radix PlaneTest.Word

def count : ℕ := 215
def records : ℕ := 0x818080808180604f81a04f817c6181846181706381906381786f81886f81587381a873816c7581947581347b817c7b81847b81cc7b81807d81547f81787f817c7f81807f81847f81887f81ac7f818080815481817881817c8181808181848181888181ac81818083813485817c8581848581cc85816c8b81948b81588d81a88d81789181889181709d81909d817c9f81849f8160b181a0b181406383c063837c6f83846f83707383907383787983887983347f837c7f83847f83cc7f833481837c8183848183cc8183788783888783708d83908d837c9183849183409d83c09d83784b85884b853c6985c469857075859075856c79859479857c7b85847b85787f85887f857881858881857c85858485856c8785948785708b85908b853c9785c4978578b58588b5856c67879467877c7387847387707987907987587b87a87b87588587a885877087879087877c8d87848d876c9987949987406789c067896c69899469893c6d89c46d897879898879897887898887893c9389c493896c9789949789409989c099897c4f8d844f8d6c518d94518d48638db8638d406d8dc06d8d40938dc0938d489d8db89d8d6caf8d94af8d7cb18d84b18d78518f88518f64558f9c558f7c6f8f846f8f70738f90738f708d8f908d8f7c918f84918f64ab8f9cab8f78af8f88af8f6c5591945591407f91c07f91408191c081916cab9194ab91546795ac6795487b95b87b95488595b88595549995ac9995586997a86997546d97ac6d97549397ac9397589797a897976c6399946399606999a06999609799a097996c9d99949d996c699b94699b6c979b94979b786d9d886d9d647f9d9c7f9d64819d9c819d78939d88939d7c7b9f847b9f787f9f887f9f78819f88819f7c859f84859f

def coord8 (x i : ℕ) : ℤ := (PlaneTest.read x i 8 : ℤ)-128
def normal (i : ℕ) : V :=
  let x := records >>> (i*24)
  ⟨coord8 x 0,coord8 x 8,coord8 x 16⟩
def col (i j : ℕ) := count*i+j
def line (k : ℕ) := cross (normal (k/count)) (normal (k % count))
def cache (d : ℕ) : ℕ → V
  | 0 => ⟨0,0,0⟩
  | n+1 => (cache d n).plus (V.scale ((1 <<< (d*n):ℕ):ℤ) (normal n))
def allLines := cross (cache (25*count) count) (cache 25 count)
def space : ℕ := count*count
def sample (r : V) (t : ℕ) :=
  let x := (r.dot allLines + ((16777216:ℤ)-t)*ones 25 space).toNat
  down 1 space 25 (x >>> 24)

variable {i j k : ℕ} {r a b : V}

lemma cn : 0 < count := by decide
lemma bounded (i : ℕ) : limit (normal i) 128 := by
  have h (x i : ℕ) : |coord8 x i| ≤ 128 := by
    have := read_lt x i 8
    rw [coord8,abs_le];omega
  exact ⟨h _ _,h _ _,h _ _⟩

lemma line_col (i : ℕ) (hj : j < count) :
    line (col i j) = cross (normal i) (normal j) := by
  rw [line,col,Nat.mul_add_div cn,Nat.div_eq_of_lt hj,add_zero,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hj]

lemma col_lt (hi : i < count) (hj : j < count) : col i j < space :=
  (Nat.add_lt_add_left hj _).trans_le (by
    rw [← Nat.mul_succ];exact Nat.mul_le_mul_left _ hi)

lemma triple (hr : limit r 128) (ha : limit a 128) (hb : limit b 128) :
    |r.dot (cross a b)| ≤ 12582912 := by
  have hh {x y z t : ℤ} (hx : |x| ≤ 128) (hy : |y| ≤ 128)
      (hz : |z| ≤ 128) (ht : |t| ≤ 128) : |x*y-z*t| ≤ 32768 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hx hy (abs_nonneg _) (by decide))
      (mul_le_mul hz ht (abs_nonneg _) (by decide))
  have hc {x y : ℤ} (hx : |x| ≤ 128) (hy : |y| ≤ 32768) : |x*y| ≤ 4194304 := by
    rw [abs_mul];exact mul_le_mul hx hy (abs_nonneg _) (by decide)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (hc hr.1 (hh ha.2.1 hb.2.2 ha.2.2 hb.2.1))
      (hc hr.2.1 (hh ha.2.2 hb.1 ha.1 hb.2.2))))
    (hc hr.2.2 (hh ha.1 hb.2.1 ha.2.1 hb.1)))

lemma cache_dot (r : V) (d n : ℕ) :
    r.dot (cache d n) = val d n fun i => r.dot (normal i) := by
  induction n with
  | zero => simp [cache,V.dot,zero]
  | succ n ih =>
    rw [cache,succ,← ih]
    simp only [V.dot,V.plus,V.scale,Nat.one_shiftLeft,Nat.cast_pow]
    push_cast;ring

lemma commute (r v : V) : r.dot v = v.dot r := by simp only [V.dot];ring

lemma lines_dot (r : V) : r.dot allLines = val 25 space fun k => r.dot (line k) := by
  rw [allLines,cyclic,cyclic,commute,cache_dot,space,← blocks 25 count count]
  apply eqv
  intro i _
  rw [commute,← cyclic,commute,cache_dot]
  apply eqv
  intro j hj
  rw [show count*i+j=col i j from rfl,line_col _ hj,commute,← cyclic]

lemma sample_hit (hr : limit r 128) (hk : k < space) {t : ℕ} (ht : t ≤ 1)
    (hp : (t:ℤ) ≤ r.dot (line k)) : hit (sample r t) k := by
  let f (i : ℕ) := r.dot (line i)+(16777216-t:ℤ)
  have hb : good 25 space f := by
    intro i _
    have := abs_le.mp (triple hr (bounded (i/count)) (bounded (i % count)))
    unfold f line;omega
  have hh : 2^24 ≤ f k := by unfold f;omega
  have he := high (d:=24) hb hk hh
  unfold sample
  rw [lines_dot,repunit (by decide),Radix.mul,plus]
  simp only [mul_one]
  have ht' : hit ((val 25 space f).toNat >>> 24) (1*(25*k)+0) :=
    he.rshift (by ring)
  simpa only [one_mul,add_zero] using ht'.down hk (by decide) (by decide)

end Polygonal456.Chart
end

section
/-! Each cell keeps the allowed rays and the sets of rows and columns
of the determinant table contributed by its defining inequalities. -/

namespace Polygonal456.Chart
open Polygonal345 Plane Active Wire PlaneTest

def index (k : ℕ) := (k / 2) % count
def wall (k : ℕ) := if k % 2 = 0 then normal (index k) else opposite (normal (index k))
def byKey {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | i+1 => f (i+1)
lemma byKey_eq {α : Type} (f : ℕ → α) (i : ℕ) : byKey f i = f i := by cases i <;> rfl

def weak := byKey (fun k => sample (wall k) 0)
def strong := byKey (fun k => sample (wall k) 1)
def rowSet (k : ℕ) := low count <<< (count*index k)
def colSet (k : ℕ) := rep count count (1 <<< index k)
def exceptDiag := low space ^^^ rep (count+1) count 1

structure Cell where
  y : ℕ
  a : ℕ
  b : ℕ

def Cell.push (p : Cell) (k : ℕ) : Cell :=
  ⟨Nat.land p.y (weak k),Nat.lor p.a (rowSet k),Nat.lor p.b (colSet k)⟩
def Cell.rays (p : Cell) := Nat.land (Nat.land p.y p.a) p.b
def cell : List ℕ → Cell
  | [] => ⟨exceptDiag,0,0⟩
  | k::l => (cell l).push k

def Encloses (p : Cell) (v : V) :=
  ∃ l : List ℕ, p = cell l ∧ Spans (l.map wall) ∧ Feasible (l.map wall) v
def Possible (l : List Cell) (v : V) := ∃ p ∈ l, Encloses p v

variable {i j k z : ℕ} {v r : V} {l : List ℕ} {p : Cell}

lemma index_lt (i : ℕ) : index i < count := Nat.mod_lt _ cn

lemma bound (k : ℕ) : Word.limit (wall k) 128 := by
  unfold wall
  split
  · exact bounded _
  · simpa [Word.limit,opposite] using bounded (index k)

lemma weak_get (hk : z < space) (hp : 0 ≤ (wall k).dot (line z)) :
    hit (weak k) z := by
  rw [weak,byKey_eq]
  exact sample_hit (bound k) hk (by decide) (by simpa)

lemma strong_get (hk : z < space) (hp : 0 < (wall k).dot (line z)) :
    hit (strong k) z := by
  rw [strong,byKey_eq]
  exact sample_hit (bound k) hk (by decide) (by omega)

lemma off_diag (hi : i < count) (hj : j < count) (he : i ≠ j) :
    hit exceptDiag (col i j) := by
  have hn : ¬ hit (rep (count+1) count 1) (col i j) := by
    intro h
    obtain ⟨t,_,a,ha,h⟩ := copies_from h cn
    have hz := ha.lt (d:=1) (by decide)
    have he' : count*i+j = count*t+t := by unfold col at h;rw [add_mul,one_mul] at h;omega
    rcases lt_trichotomy i t with ht|ht|ht
    · have := Nat.mul_le_mul_left count ht
      rw [Nat.mul_succ] at this;omega
    · subst t;omega
    · have hm := Nat.mul_le_mul_left count ht
      rw [Nat.mul_succ] at hm;omega
  unfold hit at *
  rw [exceptDiag,Nat.testBit_xor,low_iff.mpr (col_lt hi hj),
    Bool.eq_false_iff.mpr hn];rfl

lemma in_rows (hi : i ∈ l) (hj : j < count) : hit (cell l).a (col (index i) j) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [cell];apply or_iff.mpr
    rcases List.mem_cons.mp hi with rfl|hh
    · exact Or.inr ((low_iff.mpr hj).shift _)
    exact Or.inl (ih hh)

lemma in_cols (hi : i < count) (hj : j ∈ l) : hit (cell l).b (col i (index j)) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [cell];apply or_iff.mpr
    rcases List.mem_cons.mp hj with rfl|hh
    · apply Or.inr
      exact ((show hit 1 0 from rfl).lshift (d:=index j) (Nat.add_zero _)).rep _ hi
    exact Or.inl (ih hh)

lemma in_mask (hi : i < count) (hj : j < count) (he : i ≠ j)
    (hh : Feasible (l.map wall) (line (col i j))) : hit (cell l).y (col i j) := by
  induction l with
  | nil => exact off_diag hi hj he
  | cons k l ih =>
    rw [cell]
    simp only [Feasible,List.map_cons,List.mem_cons,forall_eq_or_imp] at hh
    exact (ih hh.2).and (weak_get (col_lt hi hj) hh.1)

lemma orient (i j : ℕ) :
    cross (wall i) (wall j) = line (col (index i) (index j)) ∨
    cross (wall i) (wall j) = line (col (index j) (index i)) := by
  rw [line_col _ (index_lt j),line_col _ (index_lt i)]
  unfold wall
  split <;> split
  · left;rfl
  · right;simp only [cross,opposite,V.mk.injEq];constructor <;> try constructor
    all_goals ring
  · right;simp only [cross,opposite,V.mk.injEq];constructor <;> try constructor
    all_goals ring
  · left;simp [cross,opposite]

lemma Encloses.witness (hp : Encloses p v) (hr : 0 < r.dot v) :
    ∃ z < space, hit p.rays z ∧ 0 < r.dot (line z) := by
  obtain ⟨l,rfl,hs,hf⟩ := hp
  obtain ⟨a,ha,b,hb,hr,hv⟩ := Active.choose hs hf hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  have aux (i j : ℕ) (hi : i ∈ l) (hj : j ∈ l)
      (hr : 0 < r.dot (line (col (index i) (index j))))
      (hv : Feasible (l.map wall) (line (col (index i) (index j)))) :
      hit (cell l).rays (col (index i) (index j)) := by
    have he : index i ≠ index j := by
      intro he
      rw [he,line_col _ (index_lt j)] at hr
      simp [cross,mul_comm,V.dot] at hr
    exact ((in_mask (index_lt i) (index_lt j) he hv).and
      (in_rows hi (index_lt j))).and (in_cols (index_lt i) hj)
  rcases orient i j with h|h <;> rw [h] at hr hv
  · exact ⟨_,col_lt (index_lt _) (index_lt _),aux i j hi hj hr hv,hr⟩
  · exact ⟨_,col_lt (index_lt _) (index_lt _),aux j i hj hi hr hv,hr⟩

lemma Encloses.push (hp : Encloses p v) (hr : 0 ≤ (wall k).dot v) :
    Encloses (p.push k) v := by
  obtain ⟨l,rfl,hs,hf⟩ := hp
  refine ⟨k::l,rfl,?_,?_⟩
  · intro u hu
    obtain ⟨a,ha,hh⟩ := hs u hu
    exact ⟨a,List.mem_cons_of_mem _ ha,hh⟩
  · simp only [Feasible,List.map_cons,List.mem_cons,forall_eq_or_imp]
    exact ⟨hr,hf⟩

lemma Encloses.test (hp : Encloses p v) (hr : 0 < (wall k).dot v) :
    (p.y &&& strong k) ≠ 0 := by
  obtain ⟨z,hz,h,hh⟩ := hp.witness hr
  have ha := (and_iff.mp (and_iff.mp h).1).1.and (strong_get hz hh)
  intro he
  exact impossible _ (he ▸ ha)

end Polygonal456.Chart
end

section
/-! Start with the eight octants and branch on the two possible
pairs of strict inequalities at each step of the route. -/

namespace Polygonal456.Chart
open Polygonal345 Plane Active Wire Grid PlaneTest

def sgn (i : ℕ) (b : Bool) : ℕ := if b then 2*i else 2*i+1
def unit (b : Bool) : ℤ := if b then 1 else -1
def oct (a b c : Bool) := [sgn 188 a,sgn 213 b,sgn 214 c]
def pm := [true,false]
def start := pm.flatMap fun a => pm.flatMap fun b => pm.map fun c => cell (oct a b c)

lemma oct_eq (a b c : Bool) :
    (oct a b c).map wall = [⟨unit a,0,0⟩,⟨0,unit b,0⟩,⟨0,0,unit c⟩] := by
  have hx (a : Bool) : wall (sgn 188 a) = ⟨unit a,0,0⟩ := by
    apply eqV_ok;cases a <;> decide +kernel
  have hb (a : Bool) : wall (sgn 213 a) = ⟨0,unit a,0⟩ := by
    apply eqV_ok;cases a <;> decide +kernel
  have hy (a : Bool) : wall (sgn 214 a) = ⟨0,0,unit a⟩ := by
    apply eqV_ok;cases a <;> decide +kernel
  simp only [oct,List.map_cons,List.map_nil,hx,hb,hy]

lemma spans_oct (a b c : Bool) : Spans ((oct a b c).map wall) := by
  rw [oct_eq]
  intro v hv
  by_contra! ha
  simp only [Nonzero] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    V.dot,zero_mul,add_zero,zero_add] at ha
  have h (b : Bool) : unit b ≠ 0 := by cases b <;> decide
  simp only [mul_eq_zero,h,false_or] at ha
  rcases hv with h|h|h
  · exact h ha.1
  · exact h ha.2.1
  exact h ha.2.2

lemma initial (v : V) : Possible start v := by
  have aux (x : ℤ) : ∃ b ∈ pm, 0 ≤ unit b*x := by
    rcases le_total 0 x with h|h
    · exact ⟨true,by simp [pm],by simpa [unit]⟩
    · exact ⟨false,by simp [pm],by simpa [unit]⟩
  obtain ⟨a,ha,hx⟩ := aux v.x
  obtain ⟨b,hb,hy⟩ := aux v.b
  obtain ⟨c,hc,hz⟩ := aux v.y
  refine ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr
    ⟨b,hb,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩,_,rfl,spans_oct a b c,?_⟩
  simp only [oct_eq,Feasible,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    V.dot,zero_mul,add_zero,zero_add]
  exact ⟨hx,hy,hz⟩

structure Cut where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Cut.gate (r : Cut) : Gate := ((wall r.a,wall r.b),(wall r.c,wall r.d))
def sliceBy (i j : ℕ) (p : Cell) :=
  let q := (p.push i).push j
  if (Nat.land q.y (strong i) == 0) || (Nat.land q.y (strong j) == 0) then [] else [q]

def peel (r : Cut) (l : List Cell) := l.flatMap fun p => sliceBy r.a r.b p ++ sliceBy r.c r.d p
def pieces : List Cut → List Cell → List Cell
  | [],l => l
  | r::rs,l => pieces rs (peel r l)

variable {i j : ℕ} {v : V} {p : Cell} {r : Cut} {l : List Cell} {rs : List Cut}

lemma sliceBy_ok (hp : Encloses p v) (h : Wall.meets v (wall i,wall j)) :
    Possible (sliceBy i j p) v := by
  have ht := (hp.push h.1.le).push h.2.le
  refine ⟨_,?_,ht⟩
  unfold sliceBy
  dsimp only
  split
  · rename_i hf
    rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at hf
    exact (hf.elim (ht.test h.1) (ht.test h.2)).elim
  exact List.mem_singleton_self _

lemma peel_ok (hl : Possible l v) (hh : Gate.meets v r.gate) : Possible (peel r l) v := by
  obtain ⟨p,hp,hv⟩ := hl
  rcases hh with h|h
  · obtain ⟨x,hx,hy⟩ := sliceBy_ok hv (i:=r.a) (j:=r.b) h
    exact ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_append_left _ hx⟩,hy⟩
  · obtain ⟨x,hx,hy⟩ := sliceBy_ok hv (i:=r.c) (j:=r.d) h
    exact ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_append_right _ hx⟩,hy⟩

lemma pieces_ok (hl : Possible l v) (hh : ∀ r ∈ rs, Gate.meets v r.gate) :
    Possible (pieces rs l) v := by
  induction rs generalizing l with
  | nil => exact hl
  | cons r rs ih =>
    exact ih (peel_ok hl (hh _ List.mem_cons_self)) (fun x hx => hh _ (List.mem_cons_of_mem _ hx))

end Polygonal456.Chart
end

section
/-! A block for each word, numbered in base three, and a square of
bits in that block for the ordered labels. -/

namespace Polygonal456.PlaneTest
open Polygonal345 Plane Grid Route State Move Sky Wire

def number : List Move → ℕ
  | [] => 0
  | a::l => 3^l.length * code a + number l

variable {n i j k w d x y t : ℕ} {l r : List Move} {a b : Move}

lemma code_lt (a : Move) : code a < 3 := by cases a <;> decide
lemma number_lt (l : List Move) : number l < 3^l.length := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons a l ih =>
    rw [number,List.length_cons,pow_succ]
    exact offset_lt (code_lt _) ih

lemma number_append (l r : List Move) :
    number (l++r) = number l * 3^r.length + number r := by
  induction l with
  | nil => simp [number]
  | cons a l ih =>
    rw [List.cons_append,number,number,List.length_append,pow_add,ih]
    ring

lemma number_last (l : List Move) (a : Move) : number (l++[a]) = 3*number l+code a := by
  simp [number_append,number,Nat.mul_comm]

def union (f : Move → ℕ) := f Z ||| f U ||| f W
def join (d : ℕ) (f : Move → ℕ) := f Z ||| (f U <<< d) ||| (f W <<< (2*d))
def anyLast (d w x : ℕ) := down d w 3 (x ||| (x >>> d) ||| (x >>> (2*d)))
def allLast (d w x : ℕ) := rep d 3 (up d w 3 x)

lemma in_union {f : Move → ℕ} (he : hit (f a) i) : hit (union f) i := by
  rw [union,or_iff,or_iff]
  cases a
  · exact .inl (.inl he)
  · exact .inl (.inr he)
  · exact .inr he

lemma in_join {f : Move → ℕ} (he : hit (f a) i) (d : ℕ) : hit (join d f) (d*code a+i) := by
  rw [join,or_iff,or_iff]
  cases a
  · exact .inl (.inl (he.change (by simp [code,header])))
  · exact .inl (.inr (he.lshift (by simp [code,header])))
  · exact .inr (he.lshift (by simp [code,header,mul_comm]))

lemma anyLast_get (hi : i < w) (hj : j < d)
    (hh : hit x (d*(3*i+code a)+j)) : hit (anyLast d w x) (d*i+j) := by
  apply Wire.hit.down _ hi hj (by decide : 0 < 3)
  rw [or_iff,or_iff]
  cases a
  · exact .inl (.inl (hh.change (by simp [code,header])))
  · exact .inl (.inr (hh.rshift (by simp only [code,header];ring)))
  · exact .inr (hh.rshift (by simp only [code,header];ring))

lemma allLast_get (hi : i < w) (hj : j < d)
    (hh : hit x (d*i+j)) (a : Move) : hit (allLast d w x) (d*(3*i+code a)+j) := by
  exact (((hh.up hi hj (by decide : 0 < 3))).rep d (code_lt a)).change (by ring)

namespace Circuit

abbrev Array := State → ℕ

def All (c : Circuit) (n k : ℕ) (E : Array) := ∀ ⦃s l i j⦄, List.length l = k →
  c.Seen n s l i j → hit (E s) (c.idx (number l) i j)

def cell (c : Circuit) := c.width*c.width
def slot (c : Circuit) (i j : ℕ) := c.width*j+i
def sub (c : Circuit) (w x : ℕ) (a : Move) := slice x (c.cell*w) (code a)
def tack (c : Circuit) (w : ℕ) (f : Move → ℕ) := join (c.cell*w) f
def leaving (c : Circuit) (w : ℕ) (E : Array) (s : State) :=
  c.reverse w (anyLast c.cell w (E s))
def needForward (c : Circuit) (w : ℕ) (E : Array) (s : State) :=
  c.tack w fun a => c.rotate a w (c.leaving w E (advance s a))
def entering (c : Circuit) (w : ℕ) (E : Array) (s : State) :=
  c.reverse w (union fun a => c.rotate a w (c.sub w (E (Site.prior s a)) a))
def needBackward (c : Circuit) (w : ℕ) (E : Array) (s : State) :=
  allLast c.cell w (c.entering w E s)

variable {c : Circuit} {E : Array} {s : State}
lemma idx_cell (c : Circuit) (w i j : ℕ) :
    c.idx w i j = c.cell*w+c.slot i j := by unfold idx cell slot;ring

lemma slot_lt (hi : i < c.g.κ) (hj : j < c.g.κ) : c.slot i j < c.cell :=
  offset_lt (wi hj) (wi hi)
lemma idx_lt (hi : i < c.g.κ) (hj : j < c.g.κ) (ht : t < w) :
    c.idx t i j < c.cell*w := by rw [idx_cell];exact offset_lt ht (slot_lt hi hj)

lemma sub_get (hi : i < c.g.κ) (hj : j < c.g.κ) (ht : t < w)
    (hh : hit x (c.idx (w*code a+t) i j)) : hit (c.sub w x a) (c.idx t i j) := by
  apply slice_iff.mpr
  exact ⟨hh.change (by unfold idx cell;ring),idx_lt hi hj ht⟩

lemma tack_get {f : Move → ℕ} (hh : hit (f a) (c.idx t i j)) :
    hit (c.tack w f) (c.idx (w*code a+t) i j) :=
  (in_join hh _).change (by unfold idx cell;ring)

lemma before_test (hc : c.Sound n) (he : c.All n (k+1) E)
    (hk : l.length = k) (h : c.Seen n s l i j) :
    hit (c.entering (3^k) E s) (c.idx (number l) i j) := by
  obtain ⟨hi,hj,_⟩ := h.bounds
  obtain ⟨a,u,v,ht,hu,hv⟩ := h.backward hc
  have hw : number l < 3^k := hk ▸ number_lt l
  have hf := he (by rw [List.length_cons,hk]) ht
  rw [number,hk] at hf
  obtain ⟨hl,hr,_⟩ := ht.bounds
  rw [entering,hit,hc.reverse hw hi hj]
  apply in_union (a:=a)
  rw [hit,hc.rotate hw (hc.pull _ hi) (hc.pull _ hj)]
  rw [← hu,← hv,hc.bwd _ hl,hc.bwd _ hr]
  exact sub_get hl hr hw hf

lemma check_backward (hc : c.Sound n) (he : c.All n (k+1) E) :
    c.All n (k+1) (c.needBackward (3^k) E) := by
  intro s l i j hl h
  obtain ⟨l,a,rfl⟩ : ∃ r a, l = r++[a] := by
    cases hr : l.reverse with
    | nil => simp at hr; simp [hr] at hl
    | cons a r => exact ⟨r.reverse,a,by simpa using congrArg List.reverse hr⟩
  have hk : l.length = k := by simpa using hl
  have hw : number l < 3^k := hk ▸ number_lt l
  have hb := before_test hc he hk h.initialSegment
  rw [idx_cell] at hb
  rw [number_last,idx_cell]
  exact allLast_get hw (slot_lt h.bounds.1 h.bounds.2.1) hb _

lemma check_forward (hc : c.Sound n) (he : c.All n (k+1) E) :
    c.All n (k+1) (c.needForward (3^k) E) := by
  intro s l i j hl h
  cases l with
  | nil => simp at hl
  | cons a l =>
    have hk : l.length = k := by simpa using hl
    have hw : number l < 3^k := hk ▸ number_lt l
    obtain ⟨hi,hj,_⟩ := h.bounds
    obtain ⟨b,ht⟩ := (h.forward hc).extend
    have hf := he (by simp [hk]) ht
    rw [number_last,idx_cell] at hf
    have hb := anyLast_get hw (slot_lt ht.bounds.1 ht.bounds.2.1) hf
    rw [number,hk]
    apply tack_get
    rw [hit,hc.rotate hw hi hj,leaving,hc.reverse hw (hc.rot _ hi _) (hc.rot _ hj _),
      hc.fwd _ hi,hc.fwd _ hj,idx_cell]
    exact hb

end Circuit
end Polygonal456.PlaneTest
end

section
/-! Finite positive cones. Containment is used only through the dual
formulation, by testing an arbitrary linear functional. -/

namespace Polygonal456.Hull
open Polygonal345 Plane Grid Route

abbrev Poly := List V

def lower (r : V) (P : Poly) := ∀ a ∈ P, r.dot a ≤ 0
def contains (P : Poly) (v : V) := ∀ r : V, lower r P → r.dot v ≤ 0

def divisor (a : V) := (Nat.gcd a.x.natAbs (Nat.gcd a.b.natAbs a.y.natAbs))
def reduce (a : V) : V :=
  let d := (divisor a:ℤ)
  ⟨a.x/d, a.b/d, a.y/d⟩

variable {P S : Poly} {r a b v w z : V} {d : ℤ}

lemma witness (hv : contains P v) (h : 0 < r.dot v) : ∃ a ∈ P, 0 < r.dot a := by
  by_contra! hh
  exact h.not_ge (hv r hh)

lemma contains.more (hv : contains P v) (he : ∀ r, lower r S → lower r P) :
    contains S v := fun s hs => hv s (he _ hs)

lemma original (a : V) : V.scale (divisor a) (reduce a) = a := by
  have hx : divisor a ∣ a.x.natAbs := Nat.gcd_dvd_left _ _
  have hb : divisor a ∣ a.b.natAbs :=
    (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hy : divisor a ∣ a.y.natAbs :=
    (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have div {x : ℤ} (hd : divisor a ∣ x.natAbs) : (divisor a:ℤ) ∣ x := by
    rw [← Int.natAbs_dvd_natAbs]
    exact hd
  have eq {x : ℤ} (hd : divisor a ∣ x.natAbs) :
      (divisor a:ℤ)*(x/(divisor a:ℤ)) = x := Int.mul_ediv_cancel' (div hd)
  cases a
  exact (V.mk.injEq ..).mpr ⟨eq hx,eq hb,eq hy⟩

lemma reduce_ok (h : r.dot (reduce a) ≤ 0) : r.dot a ≤ 0 := by
  rw [← original a,V.dot_scale]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h

lemma move (hv : contains P v) {m : M} (he : m.act v = V.scale d w) (hd : 0 < d) :
    contains (P.map fun a => reduce (m.act a)) w := by
  intro r hr
  apply nonpos_of_mul_nonpos_right _ hd
  rw [← V.dot_scale,← he,← V.dot_row]
  apply hv
  intro a ha
  rw [V.dot_row]
  exact reduce_ok (hr _ (List.mem_map_of_mem ha))

def crossAt (r a b : V) : V :=
  let l := r.dot a
  let h := r.dot b
  ⟨l*b.x-h*a.x,l*b.b-h*a.b,l*b.y-h*a.y⟩

lemma on_wall (r a b : V) : r.dot (crossAt r a b) = 0 := by
  simp only [crossAt,V.dot];ring

lemma cross_formula (z r a b : V) :
    z.dot (crossAt r a b) = r.dot a * z.dot b - r.dot b * z.dot a := by
  simp only [crossAt,V.dot];ring

lemma extreme (P : Poly) (r z : V) (hp : ∃ a ∈ P, 0 < r.dot a) :
    ∃ a ∈ P, 0 < r.dot a ∧ ∀ b ∈ P, 0 < r.dot b →
      r.dot a*z.dot b ≤ z.dot a*r.dot b := by
  classical
  let f (v : V) := (z.dot v:ℚ)/(r.dot v:ℚ)
  let H := P.toFinset.filter (fun a => 0 < r.dot a)
  have hh : H.Nonempty := by simpa [H,Finset.Nonempty] using hp
  obtain ⟨a,ha,hf⟩ := Finset.exists_max_image H f hh
  simp only [H,Finset.mem_filter,List.mem_toFinset] at ha hf
  refine ⟨a,ha.1,ha.2,fun b hb hh => ?_⟩
  have ht := hf b ⟨hb,hh⟩
  unfold f at ht
  rw [div_le_div_iff₀ (by exact_mod_cast hh) (by exact_mod_cast ha.2),mul_comm] at ht
  exact_mod_cast ht

lemma cut_bound (hv : contains P v) (hr : 0 < r.dot v)
    (h₁ : ∀ a ∈ P, 0 ≤ r.dot a → z.dot a ≤ 0)
    (h₂ : ∀ a ∈ P, 0 < r.dot a → ∀ b ∈ P, r.dot b < 0 → z.dot (crossAt r a b) ≤ 0) :
    z.dot v ≤ 0 := by
  obtain ⟨a,ha,hh,hm⟩ := extreme P r z (witness hv hr)
  let t := V.mk (r.dot a*z.x-z.dot a*r.x) (r.dot a*z.b-z.dot a*r.b) (r.dot a*z.y-z.dot a*r.y)
  have eq (u : V) : t.dot u = r.dot a*z.dot u-z.dot a*r.dot u := by
    unfold t V.dot;dsimp only;ring
  have h : lower t P := by
    intro b hb;rw [eq]
    rcases lt_trichotomy (r.dot b) 0 with hd|hd|hd
    · have ht := h₂ a ha hh b hb hd
      rwa [cross_formula,mul_comm (r.dot b)] at ht
    · rw [hd,mul_zero,sub_zero];exact mul_nonpos_of_nonneg_of_nonpos hh.le (h₁ b hb hd.ge)
    · exact sub_nonpos.mpr (hm _ hb hd)
  have ht := hv t h
  rw [eq] at ht
  exact nonpos_of_mul_nonpos_right
    ((sub_nonpos.mp ht).trans (mul_nonpos_of_nonpos_of_nonneg (h₁ a ha hh.le) hr.le)) hh

end Polygonal456.Hull
end

section
/-! Moving the walls back to the central point. A lookup table gives
their indices. Each entry is checked against the exact matrix action. -/

namespace Polygonal456.Chart
open Polygonal345 Plane Grid Route Move State PlaneTest

def kMat : M := ⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩
def spin (b : Bool) (a : Move) :=
  if b then kMat.prod ((turn a).prod kMat) else turn a
def stage (b : Bool) (s : State) (a : Move) := if b then Site.prior s a else advance s a
def motion (b : Bool) : List Move → M
  | [] => scalar 1
  | a::l => (motion b l).prod (spin b a)
def sectorWalls (s : State) : Gate :=
  match s with
  | A => ((⟨1,1,0⟩,⟨1,1,0⟩),(⟨1,-1,0⟩,⟨-1,-1,0⟩))
  | _ => walls s

structure View where
  back : Bool
  w : List Move
  s : State

def View.id (t : View) := (2*((3^t.w.length-1)/2+number t.w)+t.back.toNat)*4+sid t.s
def View.mat (t : View) := motion t.back t.w
def View.raw (t : View) := project t.mat (sectorWalls t.s)

def tags : ℕ := 0x2be0cda033e8008f83381740f80299808042dd48110404c10b5520496e09522d820b45a2136c637f185fc86db1810afedb210c48643165bc7ed71f35c5b6f1f0b1af6f160fc5a2d4bb69d5a175e852cda75a5f42da4bba92c968bd4d34d64db5a2d534dc5dad538ba6a2d161ae2070c81cb2069881c8d591881a8e0683422b90516814da088e414916d0e4228a08844305ac1f030740cc36b07182076b3003cc261013fcbb7b2e5ec06ff2e00af6ff011740603775a916c945325df6a453b9936a7722ddeef53396277a895e94ee58929af4e55344d4ea70c3e5434e5053832f9500629cf90c2843219466902b050a4151ba40a2320ba4460551a8d4ed6c3d020fc09395b0fa76055b4e879389c09bf9219948e6424fe4884f32fe09a402412c8d6a934fa453f215aa46469f5ac8d272190d3696cd98b3e634fa5b3e9b31a5d359b4fa7003f4bf872f61c02fd2f0030efd0017c0201315dc1b0106404c7770618a037731034c66323b98556815da08ce61591ed0e6238a88c461be2074ca1db286d881d8dd95881b8e86c365239e2386886194ae7882930ce7524454aa5765d912cb4432ddb76443b1977676225daed175cc7ad51e3545f731e0b9ab73170f45e2f2036467831960c82d91910306d9200cc82412cd40150605c18b150059660d502c828b05803be8c99e32e780cfa3281f3cfa039900c068ad4530d44cb5229514cc55a9518aa6229144ab61d19f74e7d28d874a573ed84aba1289408bf1259749e5c20fc498472efc08a4820104fd6439000ec013d590ea7e01594f8713c9e476882f070b41d1fa20b23a0fa24705d1e8f0d3ed474c5153036fb5106a98fb0d28c361bd468ec196b0e5b53a3b0ea32da3d458353a9c5d62974da55371558a562e9b58c5d2f158a8c4949c76279da332527c60ed258c13a3319299ea8b39a24e4a47aa214e727a29d14a4522b1fe617e98df8ae7f9895afc7f2b4c0ae5794db89673251ce516e254a4e76e9492e5128429f8de77371dd087e37214ee7e429bd0884411ecd072349c9067b34a08e47b411a1068397dc89271241c65d72244bce372979265d2e2a1f66d829be08aa7d9b953047d2a4d8aa55289e28f3ba34eca078a3146767828d1ca0508d49c9874269d2372726c68e9278d132371b401e4d470359c1027935a00e079401a90281439f0da75361d50c7c3621cea7c439b50c8658c9156af552bd6124552c55f2458aad60b06330d79385ece18ec35eb1a70c3632f18ec7623057d3a5fce98ac15fb1274c1622f98ac559c9952ad542b56526542cd5b2659aa564b212b0044ae11ab848c0118955cc012888482413b0840ac10ab04cc21089d58c2138804c26c95fd9cf867be3277f67e49f17fc933b279371c12bb6fae5bdc504ae38edf0471d75c4e26940f3588cde21a703cdb4b110369669a6d3aada1beff6f3fea9686f555ff68aab7ea95485c09e2f9783e615027842df30285bc6150a86415ecfe7bbfa1b057bc31fd05863da1b0dabda1bafd6e3f6ad686e55dfb68abb76ad56684073988cee21a301ceb43110168671a2d170c1abf73af5cdc106af386e70670d7dc0e0ca60d98fa66beb2b8366e51f583ca3332b958741de8fc7abf21f077ac39f907873d21f0f84c01e6fb793ee110079425f70084bce11089edfa3b258e496797e8e4f64b7e9ec76793ca04e6416e90dba833990d02dd39a04828341a14ee457291dca873b91d0ae53ba148a87439fe0a3f278f49e7d828f4fe4f829fc7e7d3e5dce969245ac91753a5aaee493a5dad174ba5cce16d265bc9971385bae64d385cad970b8c7e22db7fb65ff1d88b663eff88c7db71d8ebe5bec968b2da2fb6fb2df2d16fbe592fb7dc25cec568b1da30b73b1e12d173c258b0b85c6e22eb83ba60f1988ba6370788c6dd7198c96dca657e99dfa597299cb6fd7296cca592c95dba69829ae0a556e9acaf056e95cd2552ab8da30188c0e22e168c0dc71168b8e02e170b8da30188c0e22e168c0dc71168b8e02e170

def View.cut (t : View) : Cut :=
  let x := tags >>> (36*t.id)
  ⟨PlaneTest.read x 0 9,PlaneTest.read x 9 9,PlaneTest.read x 18 9,PlaneTest.read x 27 9⟩
def aligned (r : V) (i : ℕ) := eqV (Hull.reduce r) (wall i)
def View.check (t : View) :=
  let r := t.raw
  let c := t.cut
  aligned r.1.1 c.a && aligned r.1.2 c.b && aligned r.2.1 c.c && aligned r.2.2 c.d
def checkWord (w : List Move) :=
  states fun s => View.check ⟨false,w,s⟩ && View.check ⟨true,w,s⟩

variable {v w r : V} {s : State} {k : ℕ} {d : ℤ} {t : View} {b : Bool}
  {l u : List Move}

set_option maxRecDepth 16000 in
lemma checked : Certificate.words checkWord (fun _ => 0) 3 [] = true := by decide +kernel

lemma View.valid (ht : t.w.length ≤ 3) : t.check = true := by
  obtain ⟨w,_,h,_,he⟩ := Certificate.words_ok (fun _ _ _ => rfl) checked t.w ht
  rw [he rfl,List.nil_append] at h
  have hh := Bool.and_eq_true_iff.mp (states_ok h t.s)
  cases t with
  | mk b w s => cases b
                · exact hh.1
                · exact hh.2

lemma align_pos (ha : aligned r k = true) (hp : 0 < r.dot v) : 0 < (wall k).dot v := by
  rw [← eqV_ok ha]
  rw [commute] at hp ⊢
  exact lt_of_not_ge fun h => hp.not_ge (Hull.reduce_ok h)

lemma View.meets (ht : t.w.length ≤ 3) (hr : Gate.meets v t.raw) :
    Gate.meets v t.cut.gate := by
  have h := View.valid ht
  simp only [View.check,Bool.and_eq_true] at h
  rcases hr with ⟨ha,hb⟩|⟨hc,hd⟩
  · exact Or.inl ⟨align_pos h.1.1.1 ha,align_pos h.1.1.2 hb⟩
  · exact Or.inr ⟨align_pos h.1.2 hc,align_pos h.2 hd⟩

lemma View.allowed (hs : residue w t.s) (hh : sector w t.s)
    (he : t.mat.act v = V.scale d w) (hd : 0 < d) : Gate.meets v t.raw := by
  simp only [View.raw,Gate.meets,Wall.meets,project,V.dot_row,he,
    V.dot_scale,mul_pos_iff_of_pos_left hd]
  cases eq : t.s <;> rw [eq] at hs hh <;>
    simp only [sectorWalls,walls,sector,residue,V.dot] at hs hh ⊢ <;> omega

def View.more (t : View) (a : Move) : View :=
  ⟨t.back,t.w++[a],stage t.back t.s a⟩

def views (t : View) : List Move → List View
  | [] => []
  | a::l => t.more a :: views (t.more a) l

def survey (s : State) (l u : List Move) :=
  (⟨false,[],s⟩ : View)::(views ⟨true,[],s⟩ l ++ views ⟨false,[],s⟩ u)

lemma views_le {q : View} (h : t ∈ views q l) :
    t.w.length ≤ q.w.length+l.length := by
  induction l generalizing q with
  | nil => contradiction
  | cons a l ih =>
    rw [views,List.mem_cons] at h
    rcases h with rfl|h
    · simp [View.more]
    · have := ih h
      simp only [View.more,List.length_append,List.length_nil,List.length_cons] at this ⊢
      omega

lemma survey_le (hl : l.length ≤ 3) (hu : u.length ≤ 3) (h : t ∈ survey s l u) :
    t.w.length ≤ 3 := by
  simp only [survey,List.mem_cons,List.mem_append] at h
  rcases h with rfl|h|h
  · exact Nat.zero_le _
  · exact (views_le h).trans (by simpa)
  · exact (views_le h).trans (by simpa)

def polygons (s : State) (l u : List Move) :=
  pieces ((survey s l u).map View.cut) start

lemma polygons_ok (hl : l.length ≤ 3) (hu : u.length ≤ 3)
    (h : ∀ t ∈ survey s l u, Gate.meets v t.raw) : Possible (polygons s l u) v := by
  apply pieces_ok (initial _)
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  exact View.meets (survey_le hl hu ht) (h t ht)

end Polygonal456.Chart
end

section
/-! The measure of a spherical cap, computed by slicing the solid cone
that it cuts out of the unit ball. We retain the radial variable so
that all integrations may use ordinary volume. -/

noncomputable section
namespace Polygonal456.Caps
open MeasureTheory Metric Real Set WithLp
open scoped RealInnerProductSpace

abbrev P := EuclideanSpace ℝ (Fin 2)
abbrev E := WithLp 2 (ℝ × P)
def axis : E := toLp 2 (1,0)
def ball₁ := closedBall (0:E) 1
def volume₁ : ℝ := 4*π/3

lemma ball₁_real : volume.real ball₁ = volume₁ := by
  have hh : Module.finrank ℝ E = 2*1+1 := by
    change Module.finrank ℝ (WithLp 2 (ℝ × P)) = _
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × P)).finrank_eq]
    simp [P]
  rw [ball₁,measureReal_def,InnerProductSpace.volume_closedBall_of_dim_odd hh]
  norm_num [hh,volume₁,mul_comm,Nat.doubleFactorial, ENNReal.toReal_ofReal (by positivity :
    0 ≤ 4*π/3)]
  positivity

lemma norm_axis : ‖axis‖ = 1 := by
  have hx := prod_norm_sq_eq_of_L2 axis
  change ‖axis‖^2 = ‖(1:ℝ)‖^2 + ‖(0:P)‖^2 at hx
  norm_num at hx
  exact hx.resolve_right (by linarith [norm_nonneg axis])

def cap (a : ℝ) (u : E) := {x : E | ‖x‖ ≤ 1 ∧ a*‖x‖ ≤ ⟪u,x⟫}

lemma measurable (a : ℝ) (u : E) : MeasurableSet (cap a u) :=
  (isClosed_le continuous_norm continuous_const).measurableSet.inter
    (isClosed_le (continuous_const.mul continuous_norm)
      (continuous_const.inner continuous_id)).measurableSet

lemma sub (a : ℝ) (u : E) : cap a u ⊆ ball₁ := by
  intro x hx
  simpa only [ball₁,mem_closedBall,dist_zero_right] using hx.1

lemma finite (a : ℝ) (u : E) : volume (cap a u) < ⊤ :=
  lt_of_le_of_lt (measure_mono (sub a u)) (measure_closedBall_lt_top ..)

lemma preimage (a : ℝ) (u : E) (T : E ≃ₗᵢ[ℝ] E) :
    T ⁻¹' cap a (T u) = cap a u := by
  ext x
  simp only [mem_preimage,cap,mem_ofPred_eq,T.norm_map,T.inner_map_map]

lemma volume_map (a : ℝ) (u : E) (T : E ≃ₗᵢ[ℝ] E) :
    volume.real (cap a u) = volume.real (cap a (T u)) := by
  rw [← T.measurePreserving.measureReal_preimage (measurable a (T u)).nullMeasurableSet,preimage]

def crossSect (a t : ℝ) : Set P := {z | toLp 2 (t,z) ∈ cap a axis}

lemma cross_meas (a t : ℝ) : MeasurableSet (crossSect a t) :=
  (measurable _ _).preimage ((WithLp.volume_preserving_toLp ℝ P).measurable.comp
    (measurable_const.prodMk measurable_id))

lemma cross_def {t a : ℝ} {z : P} (ha : 0 ≤ a) :
    z ∈ crossSect a t ↔ t^2+‖z‖^2 ≤ 1 ∧ 0 ≤ t ∧ a^2*(t^2+‖z‖^2) ≤ t^2 := by
  let y : E := toLp 2 (t,z)
  have ht : ⟪axis,y⟫ = t := by
    rw [prod_inner_apply]
    change ⟪(1:ℝ),t⟫ + ⟪(0:P),z⟫ = t
    simp
  have he : ‖y‖^2 = t^2+‖z‖^2 := by
    rw [prod_norm_sq_eq_of_L2]
    change ‖t‖^2 + ‖z‖^2 = _
    rw [Real.norm_eq_abs,sq_abs]
  change (‖y‖ ≤ 1 ∧ a*‖y‖ ≤ ⟪axis,y⟫) ↔ _
  rw [ht,← he,← mul_pow]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨by nlinarith [norm_nonneg y], (by positivity : 0 ≤ a*‖y‖).trans hr,
      pow_le_pow_left₀ (by positivity) hr 2⟩
  · rintro ⟨hl,ht,hr⟩
    exact ⟨by nlinarith,by nlinarith⟩

lemma cross_near {a t : ℝ} (ha : 0 < a) (hu : a ≤ 1) (ht : 0 ≤ t) (hl : t ≤ a) :
    crossSect a t = closedBall 0 (√((1/a^2-1)*t^2)) := by
  ext z
  rw [cross_def ha.le,mem_closedBall,dist_zero_right]
  have he : (1/a^2-1)*t^2 = t^2/a^2-t^2 := by rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  rw [he]
  have h : t^2/a^2 ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_left₀ ht hl _)
  have hh : a^2*(t^2+‖z‖^2) ≤ t^2 ↔ ‖z‖^2 ≤ t^2/a^2-t^2 := by
    rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    constructor <;> intro e <;> linarith only [e]
  rw [hh]
  constructor
  · exact fun hs => Real.le_sqrt_of_sq_le hs.2.2
  · intro hs
    have ht' : ‖z‖^2 ≤ t^2/a^2-t^2 := by
      exact (Real.le_sqrt (norm_nonneg z) (sub_nonneg.mpr
        ((le_div_iff₀ (by positivity)).mpr
          (by nlinarith [mul_le_mul_of_nonneg_left (show a^2 ≤ 1 by nlinarith) (sq_nonneg t)])))).mp hs
    exact ⟨by linarith,ht,ht'⟩

lemma cross_far {a t : ℝ} (ha : 0 ≤ a) (hl : a ≤ t) (hu : t ≤ 1) :
    crossSect a t = closedBall 0 (√(1-t^2)) := by
  ext z
  rw [cross_def ha,mem_closedBall,dist_zero_right,Real.le_sqrt (by positivity) (by nlinarith)]
  constructor
  · rintro ⟨h,_,_⟩
    linarith
  · intro hs
    have h : t^2+‖z‖^2 ≤ 1 := by linarith
    exact ⟨h,ha.trans hl,by nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg a)]⟩

lemma disk {s : ℝ} (hs : 0 ≤ s) :
    volume.real (closedBall (0:P) (√s)) = s * π := by
  rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal pi_pos.le,
    Real.sq_sqrt hs]

end Polygonal456.Caps
end
end

section
noncomputable section
namespace Polygonal456.Caps
open MeasureTheory Metric Real Set WithLp
open scoped RealInnerProductSpace

lemma slices {a : ℝ} (ha : 0 < a) :
    volume.real (cap a axis) =
      ∫ t in (0:ℝ)..1, volume.real (crossSect a t) := by
  let S : Set (ℝ × P) := (toLp 2) ⁻¹' cap a axis
  have hs : MeasurableSet S :=
    (measurable a axis).preimage (WithLp.volume_preserving_toLp ℝ P).measurable
  have h : volume S = volume (cap a axis) :=
    (WithLp.volume_preserving_toLp ℝ P).measure_preimage (measurable ..).nullMeasurableSet
  have hf : Integrable (S.indicator (1 : ℝ × P → ℝ)) (volume.prod volume) := by
    apply (integrableOn_const (by rw [← Measure.volume_eq_prod,h];exact (finite a axis).ne)).integrable_indicator hs
  have he : volume.real (cap a axis) = ∫ t, volume.real (crossSect a t) := by
    rw [measureReal_def,← h,← measureReal_def,← integral_indicator_one hs,
      Measure.volume_eq_prod,integral_prod _ hf]
    apply integral_congr_ae
    filter_upwards with t
    rw [← integral_indicator_one (μ := volume) (cross_meas a t)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ crossSect a t
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show (t,z) ∈ S from hz)]
      rfl
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (show (t,z) ∉ S from hz)]
  rw [he,intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · rw [Set.indicator_of_mem ht]
  · have hempty : crossSect a t = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      have hg := (cross_def ha.le).mp hz
      exact ht ⟨hg.2.1,by nlinarith [hg.1,sq_nonneg ‖z‖]⟩
    rw [Set.indicator_of_notMem ht,hempty,measureReal_empty]

lemma axis_area {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    volume.real (cap a axis) = volume₁*((1-a)/2) := by
  let f := fun t : ℝ => (1/a^2-1)*t^2*π
  let g := fun t : ℝ => (1-t^2)*π
  let w := fun t : ℝ => volume.real (crossSect a t)
  have hi : ∀ t ∈ uIcc 0 a, w t = f t := by
    rw [uIcc_of_le ha.le]
    intro t ht
    unfold w f
    rw [cross_near ha hu ht.1 ht.2,disk]
    exact mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by nlinarith))) (sq_nonneg _)
  have hj : ∀ t ∈ uIcc a 1, w t = g t := by
    rw [uIcc_of_le hu]
    intro t ht
    unfold w g
    rw [cross_far ha.le ht.1 ht.2,disk]
    nlinarith [ht.2,ht.1]
  have hf : IntervalIntegrable w volume 0 a :=
    (show Continuous f by unfold f;fun_prop).intervalIntegrable 0 a |>.congr (fun t ht => (hi t (uIoc_subset_uIcc ht)).symm)
  have hg : IntervalIntegrable w volume a 1 :=
    (show Continuous g by unfold g;fun_prop).intervalIntegrable a 1 |>.congr (fun t ht => (hj t (uIoc_subset_uIcc ht)).symm)
  rw [slices ha,← intervalIntegral.integral_add_adjacent_intervals hf hg,
    intervalIntegral.integral_congr hi,intervalIntegral.integral_congr hj]
  unfold f g
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_pow,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,integral_pow]
  norm_num [volume₁]
  field_simp
  ring

lemma cap_area {a : ℝ} {u : E} (hu : ‖u‖ = 1) (h : 0 < a) (hh : a ≤ 1) :
    volume.real (cap a u) = volume₁*((1-a)/2) := by
  have he := Submodule.reflection_sub (hu.trans norm_axis.symm)
  rw [volume_map a u (Submodule.span ℝ {u-axis})ᗮ.reflection,he]
  exact axis_area h hh

end Polygonal456.Caps
end
end

section
/-! Reflecting across the bisector moves the part of one cap outside
the other into the second cap. This proves that the volume of an
intersection is monotone in the inner product of its two axes. -/

noncomputable section
namespace Polygonal456.Caps
open MeasureTheory Metric Real Set WithLp
open scoped RealInnerProductSpace

variable {u v w x y : E} {a b : ℝ}

def meet (a : ℝ) (u v : E) := volume.real (cap a u ∩ cap a v)

lemma meet_map (a : ℝ) (u v : E) (T : E ≃ₗᵢ[ℝ] E) :
    meet a u v = meet a (T u) (T v) := by
  unfold meet
  rw [← T.measurePreserving.measureReal_preimage
    ((measurable a (T u)).inter (measurable a (T v))).nullMeasurableSet,
    Set.preimage_inter,preimage,preimage]

lemma finite_part {s : Set E} (h : s ⊆ cap a u) : volume s ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono h) (finite _ _)).ne

lemma half_turn (a : ℝ) (hv : ‖v‖ = ‖w‖) (h : ⟪u,v⟫ ≤ ⟪u,w⟫) :
    meet a u v ≤ meet a u w := by
  let r := (Submodule.span ℝ {v-w})ᗮ.reflection
  have rv : r v = w := Submodule.reflection_sub hv
  have rw' : r w = v := by
    rw [← rv]
    exact Submodule.reflection_reflection _ _
  have hsub : (cap a u ∩ cap a v) \ cap a w ⊆
      r ⁻¹' ((cap a u ∩ cap a w) \ cap a v) := by
    intro x hx
    have hvx : x ∈ r ⁻¹' cap a w := by rw [← rv,preimage]; exact hx.1.2
    have hwx : x ∉ r ⁻¹' cap a v := by rw [← rw',preimage]; exact hx.2
    refine ⟨⟨?_,hvx⟩,hwx⟩
    have hu : x ∈ cap a u := hx.1.1
    have hv' : ⟪w,x⟫ < a*‖x‖ := lt_of_not_ge fun ht => hx.2 ⟨hu.1,ht⟩
    have h₁ : 0 ≤ ⟪v-w,x⟫ / ‖v-w‖^2 :=
      div_nonneg (by rw [inner_sub_left];exact sub_nonneg.mpr (hv'.le.trans hx.1.2.2)) (sq_nonneg _)
    have h₂ : ⟪u,v-w⟫ ≤ 0 := by rw [inner_sub_right];exact sub_nonpos.mpr h
    change ‖r x‖ ≤ 1 ∧ a*‖r x‖ ≤ ⟪u,r x⟫
    rw [r.norm_map]
    refine ⟨hu.1, hu.2.trans ?_⟩
    unfold r
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
      inner_neg_right,inner_sub_right,two_smul,inner_add_right,real_inner_smul_right]
    rw [show (RCLike.ofReal ‖v-w‖ : ℝ) = ‖v-w‖ from rfl]
    linarith only [mul_nonpos_of_nonneg_of_nonpos h₁ h₂]
  have hm := ((measurable a u).inter (measurable a w)).diff (measurable a v)
  have hv₁ := r.measurePreserving.measure_preimage hm.nullMeasurableSet
  have hv₂ := r.measurePreserving.measureReal_preimage hm.nullMeasurableSet
  have hs := measureReal_mono hsub (μ := volume)
    (by rw [hv₁];exact finite_part (sdiff_subset.trans inter_subset_left))
  rw [hv₂] at hs
  unfold meet
  rw [← measureReal_inter_add_sdiff (measurable a w) (finite_part inter_subset_left),
    ← measureReal_inter_add_sdiff (measurable a v)
      (finite_part (inter_subset_left (s := cap a u) (t := cap a w))),
    inter_assoc,inter_assoc (cap a u) (cap a w), inter_comm (cap a v)]
  exact add_le_add_right hs _

lemma mono (a : ℝ) (hu : ‖u‖ = ‖x‖) (hv : ‖v‖ = ‖y‖) (h : ⟪u,v⟫ ≤ ⟪x,y⟫) :
    meet a u v ≤ meet a x y := by
  let r := (Submodule.span ℝ {u-x})ᗮ.reflection
  have he : r u = x := Submodule.reflection_sub hu
  rw [meet_map a u v r,he]
  apply half_turn a ((r.norm_map v).trans hv)
  rw [← he,r.inner_map_map,he]
  exact h

lemma disjoint (ha : 0 < a) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u,v⟫ < 2*a^2-1) : meet a u v = 0 := by
  have h₁ : ‖u+v‖ < 2*a := by
    have hh := norm_add_sq_real u v
    rw [hu,hv] at hh
    nlinarith
  have ht : cap a u ∩ cap a v ⊆ {0} := by
    intro z hz
    change z = 0
    by_contra hn
    have hh := real_inner_le_norm (u+v) z
    rw [inner_add_left] at hh
    have h₂ : a*‖z‖ ≤ ⟪u,z⟫ := hz.1.2
    have h₃ : a*‖z‖ ≤ ⟪v,z⟫ := hz.2.2
    linarith only [hh,h₂,h₃,mul_lt_mul_of_pos_right h₁ (norm_pos_iff.mpr hn)]
  simp only [meet,measureReal_def,measure_mono_null ht (measure_singleton _),ENNReal.toReal_zero]

end Polygonal456.Caps
end
end

section
/-! The mean intersection with a fixed cap by reversing the two integrations. -/

noncomputable section
namespace Polygonal456.Caps
open MeasureTheory Metric Real Set WithLp
open scoped RealInnerProductSpace

variable {a b : ℝ} {x y u : E}

def area (a : ℝ) : ℝ := volume₁*((1-a)/2)

lemma vol_pos : 0 < volume₁ := by unfold volume₁; positivity

lemma area_pos (ha : a < 1) : 0 < area a := by
  unfold area
  exact mul_pos vol_pos (half_pos (sub_pos.mpr ha))

def unit (x : E) := ‖x‖⁻¹ • x

lemma unit_norm (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  rw [unit,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma cap_unit (hx : x ≠ 0) :
    y ∈ cap a (unit x) ↔ ‖y‖ ≤ 1 ∧ a*‖x‖*‖y‖ ≤ ⟪x,y⟫ := by
  unfold unit cap
  rw [mem_ofPred_eq,real_inner_smul_left,le_inv_mul_iff₀ (norm_pos_iff.mpr hx),← mul_assoc,
    mul_comm ‖x‖ a]

lemma unit_inner (hx : x ≠ 0) : b ≤ ⟪u,unit x⟫ ↔ b*‖x‖ ≤ ⟪u,x⟫ := by
  rw [unit,real_inner_smul_right,le_inv_mul_iff₀ (norm_pos_iff.mpr hx),mul_comm ‖x‖]

def pairs (a : ℝ) := {p : E × E | p.1 ∈ cap a axis ∧ ‖p.2‖ ≤ 1 ∧
    a*‖p.1‖*‖p.2‖ ≤ ⟪p.1,p.2⟫}

def mass (a : ℝ) (y : E) := ∫ x, (pairs a).indicator (1 : E × E → ℝ) (x,y)

lemma mass_pos (a : ℝ) (y : E) : 0 ≤ mass a y := by
  apply integral_nonneg
  intro x
  exact Set.indicator_nonneg (fun _ _ => by simp) _

lemma mass_eq (hy : y ≠ 0) (hl : ‖y‖ ≤ 1) :
    mass a y = meet a axis (unit y) := by
  unfold mass meet
  rw [← integral_indicator_one ((measurable a axis).inter (measurable a (unit y)))]
  apply integral_congr_ae
  filter_upwards with x
  have he : (x,y) ∈ pairs a ↔ x ∈ cap a axis ∩ cap a (unit y) := by
    rw [mem_inter_iff,cap_unit hy,real_inner_comm x y,mul_right_comm a ‖y‖]
    exact ⟨fun h => ⟨h.1,h.1.1,h.2.2⟩,fun h => ⟨h.1,hl,h.2.2⟩⟩
  by_cases h : (x,y) ∈ pairs a
  · rw [indicator_of_mem h,indicator_of_mem (he.mp h)]
    rfl
  · rw [indicator_of_notMem h,indicator_of_notMem (he.not.mp h)]

lemma pair_int (a : ℝ) :
    Integrable ((pairs a).indicator (1 : E × E → ℝ)) (volume.prod volume) := by
  have hs : MeasurableSet (pairs a) := by
    have h₁ : Continuous (fun p : E × E => a*‖p.1‖*‖p.2‖) := by fun_prop
    have h₂ : Continuous (fun p : E × E => ⟪p.1,p.2⟫) := by fun_prop
    have h₃ : Continuous (fun p : E × E => ‖p.2‖) := by fun_prop
    have h₄ : Continuous (fun _ : E × E => (1:ℝ)) := continuous_const
    exact (MeasurableSet.inter ((measurable a axis).preimage (measurable_fst (β := E)))
      ((isClosed_le h₃ h₄).measurableSet.inter (isClosed_le h₁ h₂).measurableSet))
  have ht : pairs a ⊆ cap a axis ×ˢ ball₁ :=
    fun p hp => ⟨hp.1,by simpa only [ball₁,mem_closedBall,dist_zero_right] using hp.2.1⟩
  have hv : (volume.prod volume) (pairs a) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono ht)
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (finite ..) (measure_closedBall_lt_top ..)
  exact (integrableOn_const hv.ne).integrable_indicator hs

lemma mass_integrable (a : ℝ) : Integrable (mass a) volume :=
  (pair_int a).integral_prod_right

lemma total_mass (ha : 0 < a) (hu : a < 1) :
    (∫ y, mass a y) = area a ^ 2 := by
  calc
    _ = ∫ x, ∫ y, (pairs a).indicator (1 : E × E → ℝ) (x,y) := by
      rw [← integral_prod _ (pair_int a),integral_prod_symm _ (pair_int a)]
      rfl
    _ = ∫ x, (cap a axis).indicator (fun _ => area a) x := by
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ x : E ∂volume, x ≠ 0 from by rw [ae_iff];simp] with x hx
      by_cases h : x ∈ cap a axis
      · rw [indicator_of_mem h,area,← cap_area (unit_norm hx) ha hu.le,
          ← integral_indicator_one (measurable ..)]
        apply integral_congr_ae
        filter_upwards with y
        by_cases hy : y ∈ cap a (unit x)
        · rw [indicator_of_mem hy,indicator_of_mem (show (x,y) ∈ pairs a from
            ⟨h,(cap_unit hx).mp hy⟩)]
          rfl
        · rw [indicator_of_notMem hy,indicator_of_notMem
            (show (x,y) ∉ pairs a from fun h' => hy ((cap_unit hx).mpr h'.2))]
      · rw [indicator_of_notMem h]
        have he : (fun y => (pairs a).indicator (1 : E × E → ℝ) (x,y)) = fun _ => 0 := by
          funext y
          exact indicator_of_notMem (show (x,y) ∉ pairs a from fun hh => h hh.1) _
        rw [he,integral_zero]
    _ = _ := by
      rw [integral_indicator_const _ (measurable ..),cap_area norm_axis ha hu.le,smul_eq_mul,
        area,sq]

end Polygonal456.Caps
end
end

section
/-! A decreasing, compactly supported angular weight. -/

noncomputable section
namespace Polygonal456.Caps
open MeasureTheory Metric Real Set WithLp Finset
open scoped RealInnerProductSpace

variable {a b r s : ℝ} {u v : E}

def pole (b : ℝ) : E := toLp 2 (b, (!₂[√(1-b^2),0] : P))

lemma norm_pole (hb : 0 ≤ b) (hu : b ≤ 1) : ‖pole b‖ = 1 := by
  have h : ‖pole b‖^2 = 1 := by
    rw [prod_norm_sq_eq_of_L2]
    change ‖b‖^2 + ‖(!₂[√(1-b^2),0] : P)‖^2 = _
    simp [Real.norm_eq_abs,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,
      Real.sq_sqrt (by nlinarith : 0 ≤ 1-b^2)]
  nlinarith [norm_nonneg (pole b)]

lemma inner_pole (b : ℝ) : ⟪axis,pole b⟫ = b := by
  rw [prod_inner_apply]
  change ⟪(1:ℝ),b⟫ + ⟪(0:P),_⟫ = _
  simp

def kernel (a r : ℝ) :=
  if 0 < 1-r then meet a axis (pole (1-r)) / area a else 0

lemma kernel_nonneg (ha : a < 1) (r : ℝ) : 0 ≤ kernel a r := by
  unfold kernel
  split
  · exact div_nonneg measureReal_nonneg (area_pos ha).le
  · exact le_rfl

lemma kernel_le_one (ha : 0 < a) (hu : a < 1) (r : ℝ) : kernel a r ≤ 1 := by
  unfold kernel
  split
  · rw [div_le_one (area_pos hu)]
    exact (measureReal_mono inter_subset_left (finite a axis).ne).trans_eq
      (cap_area norm_axis ha hu.le)
  · exact zero_le_one

lemma kernel_anti (hu : a < 1) (hr : 0 ≤ r) (he : r ≤ s) :
    kernel a s ≤ kernel a r := by
  by_cases h' : 0 < 1-s
  · have h : 0 < 1-r := by linarith
    rw [kernel,kernel,ite_eq_left h',ite_eq_left h]
    apply div_le_div_of_nonneg_right _ (area_pos hu).le
    apply mono _ rfl ((norm_pole h'.le (by linarith)).trans (norm_pole h.le (by linarith)).symm)
    rw [inner_pole,inner_pole]
    linarith
  · rw [kernel,ite_eq_right h']
    exact kernel_nonneg hu _

lemma kernel_vanish (ha : 0 < a) (hr : 2*(1-a^2) < r) (hr' : 0 ≤ r) :
    kernel a r = 0 := by
  unfold kernel
  split
  · rename_i h
    rw [disjoint ha norm_axis (norm_pole h.le (by linarith)) (by rw [inner_pole]; linarith),
      zero_div]
  · rfl

lemma meet_eq (ha : 0 < a) (hh : 1 < 2*a^2) (hl : a < 1) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (he : ⟪u,v⟫ = 1-r) (hr : 0 ≤ r) :
    meet a u v = area a * kernel a r := by
  unfold kernel
  split
  · rename_i h
    rw [mul_div_cancel₀ _ (area_pos hl).ne']
    have hp := hv.trans (norm_pole h.le (by linarith : 1-r ≤ 1)).symm
    exact le_antisymm (mono _ (hu.trans norm_axis.symm) hp (by rw [he,inner_pole]))
      (mono _ (norm_axis.trans hu.symm) hp.symm (by rw [he,inner_pole]))
  · rename_i h
    rw [mul_zero,disjoint ha hu hv (by linarith)]

lemma mass_lower (ha : a < 1) (hr : 0 ≤ r) (hh : r < 1) (hv : v ≠ 0)
    (hm : v ∈ cap (1-r) axis) :
    area a * kernel a r ≤ mass a v := by
  rw [mass_eq hv hm.1,kernel,ite_eq_left (by linarith : 0 < 1-r),
    mul_div_cancel₀ _ (area_pos ha).ne']
  apply mono _ rfl ((norm_pole (by linarith : 0 ≤ 1-r) (by linarith)).trans (unit_norm hv).symm)
  rw [inner_pole,unit_inner hv]
  exact hm.2

end Polygonal456.Caps
end
end

section
namespace Polygonal456.Wheel.Close

def answers1 : List ℕ := [
  0x11f66191908d84580032573420c10a512ee5540440032a2408107c4bb8bd3014610300bb103223e85dfc8eb041f2efa13f019c19ec1a761c8c904025530c02d1c9829a0f0b4426348ae893508c2343907781fb23d649f007c01914566284008302a307c6d854e881b7223723294116878f02543368696a018153e023c99004a1190e1ffdc2c8e61035e109035720681894a744af1880904e418383ed932413e81720411917209b2846c527291e11d672383100d5330d0046822883951100a1342c007762f16158489c98fc2fea1b707d500a116689464c0709bb012c29d049581f93c72161c848907c046a2fe81f80aeb2c40027011b8868603c06342fa81f01d1435b422790780e06076c1f085e713c20f2cb1c05890cb234441aa886c13300a9481e93bc2bc22df8300172513ec17502ac8fb505602bb469e80f83570136823a050f1aba25449a0827903c8acc03d403670768953c6050142,
  0x1109814e095c80972ce803983ea8579319615900f913020e9e598886d13022e6e355c48f0adf2e66507c4f60a33463805000e8143625461928ae514cf1ecc36189a1833b16646afc85784bc02e608342423566002e0cd483284880be216442bf17770776141c1aa177018b05a5448a2cd605381e945fc2b4e233452a86b105cd07a41b244fa9df90e3857b04f18f41080e40044de881c058e3b9c34883f402bc09b466695dd31e838681da16310d16142c4e19f463a00416847b8c5308a405e45098d8f15941f98cfd8ac00f3a7bb8c8e0296036e7f183958caf0760089c57e08ef06f230558390a6152763c64193028f000463ecbf308d4007466d414e8f4f192211d02e09cc108e05f1ca30a2710266128c79e8b8b033220fc3e2065f09d80d8c24b07bd1d420d3c7538a071bbe1a988f589d5256a4ff052c9ad705824be03570a3e,
  0x10be40b700340e432570167480e8a9714da34e022790cd2e5025d4346098508420d0cd630a6013f459dc37705a61c8239ac222875f087038443cf06460ca82a7457b0020053c3c6437589941c0403fc12a848514de34c48740a23126004887ef83e431041c1c256013819d23b8cc0615fe15247184e8c08951ca6190849a947a04fa2440bc212161c8e0e2c0d80a730132017c138017028846dc46c905651246359c2ba8e5d263227fc2a81ace0a7213743a980b020be24fc55f0b8231f235843a9016b05ba3a101eb02780ebe04681778f2f50be1638a6f16d2091a04f4d051353263a51305e78a2909567bc43348adc06584f902b085641668097881e188f2fae325443b05fa023262d49c7003930b02e848bf804c1dc8097413f9b7222ac038cd6082ce18e83a7461b8bdd0956042463b8c051c8e30844679c7f018a139cbfc888e24cab2d8c670fbb193e04b063d8bbf3ae63524348101e0a6203e453210bf09022d281c9a4aa18fc2548482138e2c681058f2102b4171c53b47e080a20f065bb886383ef04d204a4a540e7a129451cc1960041,
  0x459f8169135236cc6479135138e545416904b2044811ac8e795d5362210f84c60e2f1394080c1a3022618e8219c32b080e32ac56844c30cda0a1a32c8a459480123a03d4554991002d2284454b0a15019c3020340923e126409709748b9f346208ac62702f9012a12c4d4401f423ae2530012141b1bfe26205390051004a0af0d1b9941196ab8b017780d207c035fc2ee000b0c28339803888520be2798491209f204c2870c8af029b391e2ef4119083b037203d42248041034237e4e6705cc144a17982b28c5d0d6e014451e15a40ae82328345809c0e885a281b70b24060c00d815f1312084c28286a1820410901ea42a61ed955bc35880d289710206088803c82b91d9e30dcac388a716fc3924550200a1192142c706033b210a5e1cd2483cb0e26428443303c109ec3128c1517bd1112093c0ac143f11de7fc458380b439ea568491f87be03063eecf3503a4,
  0x4f1d876c24a0213c24e0b9a18c01598a1f8cf832161d6ca638cd302623d4846e8b39042c39a858322180c6a0a6ca50892803be01f4063982e119a01347bc011d12dc5db866111d9019836b811e01b20ed69d2c7fc8a0f067a368424d0bb8281c0bdd2960b711f6425e4050042e17f6497c0e28b0b0ce4783030711be195a173c41404df170a2fd066f011b17b20800716810d0138049837585180996200471e134a1a8c21143ff03e70dbe3090e098c4712c60a080588f94040e37982730d2923ce66749f00a7f3bca00f022f1f8d2e980c305930300009209543950c970be20bec55a88fb119219e434b0cf60b8e8afc0a8059e3bc43980301858518f40c95175a1c7017a0da45fe82a607f248284f613622e4c126c11c807c001c7c5c0e812d742e61ebc2f515522be60f84104082722a2493c6670fe125a22bf4228837031fa0c8cc58002a30ca04cc2240af9,
  0x4299845f1386158c6010ffe042848a00c4018f0a7473290d00aff19f40a9c4011e821b1458b82a005ef0fb236e0ad307981b9e6854461124134e61b783be0b7607604c2401e032a1c1048186588203187a6e1c2c00bbf049a01b468c848a1bdc72805f405fa0b4a59ece2d972807b61140451934f1ba6257c50909ce02c4440479288550a3402a14c68c4c2c72179804316a82a6a007016a0686086e298c09f888f067a0bb01f90cf30e7e41440f780b6021804683b4032313ae50d40e804370eac18d88c982a014b21374bd8a7df4266ae244dc1227129601c0ddb923b04442decf6213950c4434d86c50bca275a245080602583824311c7eb0b4317fa0f84b7c8819074253a4beb020b06162e8c7518c9c1802119c494005f27222c84c641cd3224a1a3c755006d023a1b881498ac51fc425b44ec92791cae13203bf01790bac569c08d22e00a3a34243b3027d039853346b1006342d623f0e07091311e236949568332,
  0x10b44609c09e03140fbc1f7cb24846a05e839f462f0d371b6a744c7a7869d0c8e1b8c6e495a90f96067c16016252b70271825b0216037275b841b02a2120a15a474a814c0a182d9863d19c5381211a42090e14272c3ce47c315ed19ee09a510d8d69010c6c909270b7f111236104fa99802ac2585c20b8117164a32e452e856615d2062c5f203b009ce06d4bfd83d005381549c9a10a6001c06602eda6b90296300436990210c0e0a8c3a0817603cc18bc672023f0c9c14d43798b4725107e881e78cc108665a64588828c172e1c185200d131200093450888b510bc2f2ccf39b6f01ee10382e680a206f63ba815808841070369c59e82750edc77d474f8b0915482768164044a33fc2b9094b052514b025441e7868b294a760c0098e68010c194c972161506c61c18a5912b301f200ec31f8be81f642b84854102a119625e0ca98368207235dc18c8cb212200b8430b834c0f567c88bc788a0028c02c871d9293,
  0x437e84e9246e6f0c12695c6035a5e201b7881815c259a422d164c13fe23fc80aa85e304e0cc467a03a61ab40d280a3031014b453c07411f56043243541e414660dda82804760aeb15a23c740578bce22760f34b92088d13da536c78a00f7399a0724bd30b2957d232705958cbc127e127c7e10abb406278742c60e03074c21f034f046519ae1dd0c4f17cd2e6a14b01a813420d2c0ed04c18c05242a2fb412d020b166c0bfcb9c9ce80eb8348828e8a6925001bc873c80dc047c34e831781d10f8282e44e18052171a3b1c5039a6b020401907470c2e2736621422c955b0b9819d420205aa061651a83e68e4f0f623d64a2c0997171c05dce460de507622d3c4c0a1a90e722c200e8999319de39f0a0384051ba603b87a8882400f8045424111841dee26cc2c012a40016207c3470352,
  0x1012e1968fbc08b2239e200c0f78ff8126405505850d7306b421a84cf0de909a03e34faa0b7a18343ec8a6e00623f6e3efc383098b2daa11a40468941258424c827b8c861e2804bcc778c2a26a412a40c5935f1ad0207c6d50b9e14822d704b5015c3660019c1b501b02c123948420040c0cf08c8491d85080f8009101b580fe0d283afc3fb0577361e13140ef81684d5c124c29006c3051e466065e89612a147d7c0cb14fb411c0c10a0f0180346c789c387805310640c3c30f9bb30d5217e4b010a7e01ee14c05b5034703904b6898c8141024a11b8b8101ed27aea8841eb871125b80344cc28d101af4166827e16270e3857cc675803003063a2484097cd,
  0x4a288b9107da9174848b26210442f2834c83ae040e4a3910d127d02ac00e07120135031a44c423881b1250673b479103081a1c1bfc1d2916513ce470041309ed0b4e5c651600cf608d80d942c3821a1ace3b2036b808600c64c8414508e11ae6783855781e300c0310090594102554482821c0b3912fe00b005e21470c601f5825000892e664014b7e0cf51e8c0600b4384342c541ed01408508064427c86520815066e5778130a361177a1fdc1d30f69041218a02d80a95074c25c013c8a6835e486980b00a510ec011a0fd1890d2b48184418b01390eae5b1800891d10d8a51b01c88a0824826460ed90420103e4b78c4b9b5c03ce0ad4d5806e30a041f58635829608ae1820ec504e818622b1046f893b06c46350b760dc90bce27b4675864904d823702fc070b15b019ac3b18af82f7a33241f58e73076415e44d49d040fce7c083c48a0f06b268315c12af60e3405c48380f621cb21424afb845a1834558850105da,
  0x41d89bd908de16b402c068536c031d46200275281a1790447982f1e562cd42b6032e48dc2cc901f8f4402e212006d81a7312d427bc2ef0709255425e010a1771074c1134310010c2fc809500a983b208161280fdc0ad6429003f47e813b32cac39142320b320a30485839201ed3cf668302c80c9e2f5810242c603062db02fb822d83151bda42b059416361e3613d05aa919d16be45bc57f8f04413cb08c2d40d91090a22f02d40e140e780b9417609e501b456006498f701c7243d4547835f01640dbc4cd89ac0bc62e310cd84c8190a03040e088e422e6519c29d0e63200495e49951a7502ac106c48780ff1ef0018c0ff8f6f125a093c0430353098c206803e15740ac44f485c185f10c543fb897406763b5e470800806a001bc58b84418aa515721d70cdeaee552de4cdce37854104021028703816411ee142449892141a323ae436287b10b844b2c3dc996a138c387420708c9,
  0x132004d8c1c386f7072a13fcae311e60b0e09bc3620eb101824b383508a7b08562c1c285074d0b4c311c06a80090528721c426917004481adcc1c1e3f27a610887528acd25e41118816805b267224d0d8e0ab30308285c0fd086c012810c808a017d349a18f82f402511e502acc21e8b113c00310c4ca063a0be67e3816816e70dbe403c60087d92f8c383020a87574e5a0e102b2817f0d0c2d5c81c80da0daa0a685a581b709fa325ca7585bc58a2511070e189301641410507844119a00bc803807271b4e49e493180771b244c3433110720e323c7c21582894d400f348ad161f0b1002185bb12ee282242dc38204131ca2504c25412212cfa39d4c4c8b492d3e1df095b14df0a54018c9fcb17718481d6c8d9a10326260b8c1bb08f1045c8aa41b2066b067a3fec83b86ed3d1a25e853ca9aa3a341b0428186e819681a943b200fd2ca632487b482d820d41e7c62701391ff430b813198b30ca6015c302976a]
set_option maxRecDepth 65535 in
theorem part1 : actC 1 answers1 0 = true := by decide +kernel
end Polygonal456.Wheel.Close
end

