import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Tauto
namespace JgFour

abbrev Weight := List (ℕ × ℕ)
def unitHit (p i : ℕ) : ℕ := if p.testBit i then 1 else 0
def totalHit (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => unitHit p i + totalHit i ps

def dot (f : ℕ → ℕ) : Weight → ℕ
  | [] => 0
  | (i,w)::L => f i * w + dot f L

def score (p : ℕ) (w : Weight) := dot (unitHit p) w
def value (P : List ℕ) (w : Weight) := dot (fun i => totalHit i P) w

theorem vcons (p : ℕ) (P : List ℕ) (w : Weight) :
    value (p::P) w = score p w + value P w := by
  unfold value score
  induction w with
  | nil => simp [dot]
  | cons a L ih =>
    rcases a with ⟨i,u⟩
    rw [dot,ih,dot,dot,totalHit,Nat.add_mul]
    omega

theorem vcover {P A : List ℕ} {q : ℕ → ℕ}
    (h : ∀ i, q i ≤ totalHit i P + totalHit i A) (w : Weight) :
    dot q w ≤ value P w + value A w := by
  unfold value
  induction w with
  | nil => simp [dot]
  | cons a L ih =>
    rcases a with ⟨i,u⟩
    have v := Nat.mul_le_mul_right u (h i)
    rw [Nat.add_mul] at v
    simp only [dot]
    omega

theorem vlimit {P : List ℕ} {w : Weight} {b : ℕ}
    (h : ∀ p ∈ P, score p w ≤ b) : value P w ≤ P.length * b := by
  induction P with
  | nil =>
    have e : value [] w = 0 := by
      clear h
      unfold value
      induction w with
      | nil => rfl
      | cons a L ih => rcases a with ⟨i,u⟩; rw [dot, ih, totalHit, Nat.zero_mul, Nat.zero_add]
    simp [e]
  | cons p P ih =>
    rw [vcons,List.length_cons,Nat.succ_mul]
    have a := h p (by simp)
    have c := ih (fun t ht => h t (by simp [ht]))
    omega

theorem getRow (i : ℕ) (P : List ℕ) (h : 0 < totalHit i P) :
    ∃ p A, p.testBit i = true ∧ A.length + 1 = P.length ∧
      (∀ r, r ∈ P ↔ r = p ∨ r ∈ A) ∧ ∀ j, totalHit j P = unitHit p j + totalHit j A := by
  induction P with
  | nil => simp [totalHit] at h
  | cons p P ih =>
    by_cases e : p.testBit i = true
    · exact ⟨p,P,e,rfl,fun r => List.mem_cons,fun j => rfl⟩
    simp only [totalHit,unitHit,e, Bool.false_eq_true, ite_false,Nat.zero_add] at h
    obtain ⟨u,L,hu,len,mem,eq⟩ := ih h
    refine ⟨u,p::L,hu,by simp [len],fun r => ?_,fun j => ?_⟩
    · simp only [List.mem_cons,mem]; tauto
    rw [totalHit,eq,totalHit];omega

inductive Plan where
  | leaf (b : ℕ) (w : Weight)
  | split (i : ℕ) (L : List (ℕ × Plan))

def fit : ℕ → Plan → ℕ → Bool
  | 0, _, _ => false
  | _+1, .leaf b w, p => decide (score p w ≤ b)
  | d+1, .split i L, p =>
    (!p.testBit i || L.any fun a => p &&& a.1 == p) &&
      L.all (fun a => fit d a.2 p)

def valid (q : ℕ → ℕ) : ℕ → Plan → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | _+1, .leaf b w, A, k => decide (k * b + value A w < dot q w)
  | d+1, .split i L, A, k =>
    decide (totalHit i A < q i) && L.all (fun a => valid q d a.2 (a.1::A) (k-1))

theorem block {q : ℕ → ℕ} {d : ℕ} {t : Plan} {A P : List ℕ} {k : ℕ}
    (ok : valid q d t A k = true) (h : ∀ p ∈ P, fit d t p = true)
    (s : P.length ≤ k) (cov : ∀ i, q i ≤ totalHit i P + totalHit i A) : False := by
  induction d generalizing t A P k with
  | zero => simp [valid] at ok
  | succ d ih =>
    cases t with
    | leaf b w =>
      simp only [valid, decide_eq_true_eq] at ok
      simp only [fit, decide_eq_true_eq] at h
      exact ok.not_ge ((vcover cov w).trans
        (Nat.add_le_add_right ((vlimit h).trans (Nat.mul_le_mul_right b s)) _))
    | split i L =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true] at ok
      simp only [fit, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true] at h
      have hh := cov i
      obtain ⟨p,B,hp,len,mem,eq⟩ := getRow i P (by omega)
      have g := (h p ((mem p).mpr (.inl rfl))).1
      simp only [hp, Bool.not_true, Bool.false_eq_true, false_or, beq_iff_eq] at g
      obtain ⟨z,hz,hsub⟩ := g
      apply ih (P:=B) (ok.2 z hz) (fun r hr => (h r ((mem r).mpr (.inr hr))).2 z hz) (by omega)
      intro j
      have e := congrArg (fun m : ℕ => m.testBit j) hsub
      change (p &&& z.1).testBit j = p.testBit j at e
      rw [Nat.testBit_and] at e
      have v : unitHit p j ≤ unitHit z.1 j := by
        unfold unitHit
        cases hp' : p.testBit j <;> cases hz' : z.1.testBit j <;> simp [hp',hz'] at e ⊢
      have c := cov j
      rw [eq] at c
      rw [totalHit]
      omega

end JgFour
