import Conjectures.ChromaticTrees.FourBranchingReconstruction.CrossMoment

noncomputable section
namespace PathCubic
open Finset SimpleGraph ForestSignature TwigTree FourBoughs Polynomial Classical Cross

/- A three-dimensional quotient of the marked-component algebra.
The moment recursion makes X^3-X-1 invisible under multiplication by
any polynomial, and leaves a two-dimensional space of centered messages. -/

def μ : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n+3 => μ (n+1) + μ n

def rel (p q : ℤ[X]) := ∀ z : ℤ[X], mom μ (p*z) = mom μ (q*z)

variable {p q v w : ℤ[X]}

theorem exact_rel (p : ℤ[X]) : rel p p := fun _ => rfl

theorem rel.chain (h : rel p q) (u : rel q v) : rel p v :=
  fun z => (h z).trans (u z)

theorem rel.mul (h : rel p q) (u : rel v w) : rel (p*v) (q*w) := by
  intro z
  rw [mul_assoc,h,mul_comm q (v*z),mul_assoc,u]
  congr 1
  ring

theorem rel.read (h : rel p q) : mom μ p = mom μ q := by simpa using h 1

theorem vanishes (q : ℤ[X]) : mom μ ((X^3-X-1)*q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add,map_add,ha,hb,add_zero]
  | monomial i a =>
    have e : (X^3-X-1)*monomial i a = C a * (X^(i+3) - X^(i+1) - X^i) := by
      rw [← C_mul_X_pow_eq_monomial,pow_add,pow_add]
      ring
    rw [e,mom_mul,map_sub,map_sub,mom_pow,mom_pow,mom_pow,μ]
    ring

theorem modulo (r : ℤ[X]) (h : p = q + (X^3-X-1)*r) : rel p q := by
  intro z
  rw [h,add_mul,mul_assoc _ r z,map_add,vanishes,add_zero]

def msg (x t : ℤ) : ℤ[X] := C x*X + C (t-x)*(X^2-1)

theorem msg_zero (x t : ℤ) : mom μ (msg x t) = 0 := by
  rw [msg,map_add,mom_mul,mom_mul,mom_X,map_sub,mom_pow,mom_one]
  simp [μ]

theorem reduced {u x t : ℤ} (a : rel p (C u + msg x t)) : rel (center μ p) (msg x t) := by
  have h := a.read
  rw [map_add,mom_const,msg_zero,μ,mul_one,add_zero] at h
  intro z
  rw [Cross.center,h,sub_mul,map_sub,a z,add_mul,map_add,add_sub_cancel_left]

theorem unit_msg : rel (center μ (1+X)) (msg 1 1) := by
  apply reduced (u := 1)
  simpa [msg] using exact_rel ((1+X) : ℤ[X])

theorem advance (x t : ℤ) (a : rel p ((1+X)*msg x t)) :
    rel (center μ p) (msg x (t+x)) := by
  apply reduced (u := t)
  apply a.chain
  apply modulo (C (t-x))
  simp only [msg,map_add,map_sub]
  ring

theorem fork (x t y u : ℤ) (a : rel p ((1+X)*msg x t*msg y u)) :
    rel (center μ p) (msg (t*u) (x*y+t*u)) := by
  apply reduced (u := x*u+y*t)
  apply a.chain
  apply modulo (C (x*y - (t-x)*(u-y) + x*(u-y) + y*(t-x)) +
    C ((t-x)*(u-y)+x*(u-y)+y*(t-x))*X + C ((t-x)*(u-y))*X^2)
  simp only [msg,map_add,map_sub,map_mul]
  ring

theorem inner (x t y u : ℤ) : mom μ (msg x t*msg y u) = t*y+x*u-x*y := by
  have h : rel (msg x t*msg y u) (C (t*y+x*u-x*y) + msg ((t-x)*(u-y)) (x*y)) := by
    apply modulo (C (x*(u-y)+y*(t-x)) + C ((t-x)*(u-y))*X)
    simp only [msg,map_add,map_sub,map_mul]
    ring
  rw [h.read,map_add,mom_const,msg_zero,μ,mul_one,add_zero]

theorem pairing {x t y u : ℤ} (a : rel (center μ p) (msg x t)) (b : rel q (msg y u)) :
    mom μ (p*q) = t*y+x*u-x*y := by
  have e := (a.mul b).read
  rw [Cross.center,sub_mul,map_sub,mom_mul,b.read,msg_zero,mul_zero,sub_zero,inner] at e
  exact e

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {L : Multiset ℕ}

def tree (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :=
  root (1+X) (costs μ (1+X)) G A x

theorem attach (ht : G.IsTree) (h : Join G A B x y) :
    tree G (A ∪ B) x = tree G A x * center μ (tree G B y) :=
  join_law _ _ ht h

theorem tip (G : SimpleGraph (Fin n)) (x : Fin n) : tree G {x} x = 1+X :=
  root_tip _ _ _ _

theorem limb (ht : G.IsTree) (h : Stick G A x l) :
    rel (center μ (tree G A x)) (msg 1 l) := by
  induction h with
  | one x => rw [tip,Nat.cast_one]; exact unit_msg
  | step _ h ih =>
    rw [attach ht h,tip,Nat.cast_add,Nat.cast_one]
    exact advance _ _ ((exact_rel _).mul ih)

theorem spider (ht : G.IsTree) (a : Spider G x A L) :
    rel (tree G A x) ((1+X)*(L.map fun i : ℕ => msg 1 i).prod) := by
  induction a with
  | one =>
    rw [tip,Multiset.map_zero,Multiset.prod_zero,mul_one]
    exact exact_rel _
  | add _ b j ih =>
    rw [attach ht j,Multiset.map_cons,Multiset.prod_cons,mul_comm (msg _ _),← mul_assoc]
    exact ih.mul (limb ht b)

theorem terminal (ht : G.IsTree) {i j : ℕ} (a : Spider G x A {i,j}) :
    rel (center μ (tree G A x)) (msg (i*j) (1+i*j)) := by
  have f := spider ht a
  rw [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,
    Multiset.prod_cons,Multiset.prod_singleton,← mul_assoc] at f
  simpa only [mul_one] using fork 1 i 1 j f

theorem through (ht : G.IsTree) (h : Span G A x B y U k)
    {a b : ℤ} (q : rel (center μ (tree G B y)) (msg a b)) :
    rel (tree G U x) (tree G A x * msg a (b+k*a)) := by
  induction h generalizing b with
  | direct h =>
    rw [attach ht h,Nat.cast_zero,zero_mul,add_zero]
    exact (exact_rel _).mul q
  | @step B y U z k h _ ih =>
    have c := advance a b ((exact_rel (1+X)).mul q)
    rw [← tip G z] at c
    rw [← attach ht h] at c
    rw [Nat.cast_add,Nat.cast_one,show b + ((k:ℤ) + 1)*a = b+a+k*a by ring]
    exact ih c


theorem half (ht : G.IsTree) {g i j m : ℕ} (pg : 0 < g) (a : Spider G x A {m})
    (b : Spider G y B {i,j}) (h : Span G A x B y U (g-1)) :
    rel (center μ (tree G U x))
      (msg (m*(1+g*(i*j))) (i*j + m*(1+g*(i*j)))) := by
  have f := through ht h (terminal ht b)
  have e : 1+(i:ℤ)*j+↑(g-1)*((i:ℤ)*j) = 1+g*((i:ℤ)*j) := by
    rw [Nat.cast_sub pg,Nat.cast_one]
    ring
  rw [e] at f
  have z := spider ht a
  rw [Multiset.map_singleton,Multiset.prod_singleton] at z
  have u := f.chain (z.mul (exact_rel _))
  simpa only [one_mul] using fork _ _ _ _ u

def reading (t m l g k h : ℤ) :=
  (t*m+k*(l*(1+g*(t*m)))) * (t*(1+h*(l*m))) + l*(1+g*(t*m))*(l*m)

theorem formula (ht : G.IsTree) {t m l g k h : ℕ}
    (a : PathForm G {t,m} {l} {t} {l,m} g k h) :
    ∃ x, mom μ (tree G univ x) = reading t m l g k h := by
  obtain ⟨pg,pk,ph,_,_,_,_,x,y,z,w,P,Q,R,W,L,M,_,a,b,c,d,j,r,v⟩ := a
  have left := half ht pg b a j
  have right := half ht ph c d r
  have mid := through ht v right
  refine ⟨y,?_⟩
  rw [mid.read,pairing left (exact_rel _),Nat.cast_sub pk,Nat.cast_one,reading]
  ring

theorem stop (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ ν, countS G ν = countS H ν)
    (t m r δ : ℕ) (pt : 0 < t) (pm : 0 < m) (pr : 0 < r) (pd : 0 < δ)
    (a : PathForm G {t,m} {t+δ} {t} {t+δ,m} (r+δ) r (t+(r+δ)))
    (b : PathForm H {t,m} {t+δ} {t} {t+δ,m} (t+(r+δ)) (r+δ) r) : False := by
  have _ := pr
  obtain ⟨x,hx⟩ := formula ht a
  obtain ⟨y,hy⟩ := formula hu b
  have e : mom μ (tree G univ x) = mom μ (tree H univ y) :=
    recover _ _ ht hu hs x y
  rw [hx,hy] at e
  simp only [reading,Nat.cast_add] at e
  have z : (δ:ℤ)*t*(t+δ)*(1+m*t*(t+δ)) = 0 := by linear_combination -e
  have h : 0 < (δ:ℤ)*t*(t+δ)*(1+m*t*(t+δ)) := by positivity
  exact h.ne' z

end PathCubic
end
