import Mathlib
namespace DegFiveSmall
open Finset
abbrev V (n:ℕ) := Fin n

/-- The strict upper triangle, in row-lexicographic order. -/
def catalog (n : ℕ) : List (V n × V n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter (i < ·)).map (i, ·)
def ix {n} (a b : V n) : ℕ :=
  let l := min a.val b.val
  l*(2*n-l-1)/2 + (max a.val b.val-l-1)
def atCode {n} (w : ℕ → Bool) (a b : V n) : Bool := (a != b) && w (ix a b)
def valOf {n} (A : V n → V n → Bool) (j:ℕ) : Bool :=
  match (catalog n)[j]? with
  | some (a,b) => A a b
  | none => false
def word {n} (A : V n → V n → Bool) := (catalog n).map fun e => A e.1 e.2

def row {n} (A : V n → V n → Bool) (a : V n) : ℕ := (univ.filter (A a ·)).card
theorem row_mono {n} {A B : V n → V n → Bool} (h : ∀ a b,A a b=true → B a b=true) (a) :
    row A a ≤ row B a := card_le_card fun b hb => mem_filter.mpr ⟨mem_univ _,h a b (mem_filter.mp hb).2⟩

def CatOK (n : ℕ) : Prop := ∀a b : V n, a≠b → (catalog n)[ix a b]?=some (min a b,max a b)
instance (n : ℕ) : Decidable (CatOK n) := by unfold CatOK; infer_instance

theorem at_val {n} (ok : CatOK n) (A : V n → V n → Bool)
    (symm:∀a b,A a b=A b a) (irr:∀a,A a a=false) (a b) :
    atCode (valOf A) a b = A a b := by
  by_cases h : a=b
  · subst b; simp [atCode,irr]
  · simp only [atCode,bne_iff_ne.mpr h,Bool.true_and,valOf,ok a b h]
    rcases le_total a b with ab|ba
    · simp [min_eq_left ab,max_eq_right ab]
    · simpa [min_eq_right ba,max_eq_left ba] using symm b a

def Mat {n} (k:ℕ) (A:V n → V n → Bool) : Prop :=
  ∃ f : Fin (k+k) ↪ V n, ∀ i:Fin k, A (f (Fin.castAdd k i)) (f (Fin.natAdd k i)) = true
def Cut {n} (A:V n → V n → Bool) : Prop :=
  ∃ s:Finset (V n),s.card=3 ∧ ∀a∈s,∀b,b∉s → A a b=false

structure Frame (n k lo hi cap : ℕ) (allowCut : Bool) where
  w : ℕ → Bool
  low : ∀a:V n, lo ≤ row (atCode w) a
  high : ∀a:V n, row (atCode w) a ≤ hi
  gap : ∀a b:V n,a≠b → atCode w a b=false → row (atCode w) a + row (atCode w) b ≤ cap
  nm : ¬ Mat (n:=n) k (atCode w)
  nc : allowCut=true → ¬ Cut (n:=n) (atCode w)
  can : ∀ a b : V n, word (fun i j => atCode w ((Equiv.swap a b) i) ((Equiv.swap a b) j))
    ≤ word (atCode (n:=n) w)

def lb (p:ℕ) (i:ℕ) := p.testBit i
def ub (z:ℕ) (i:ℕ) := !(z.testBit i)
def Covers (w:ℕ → Bool) (p z:ℕ) : Prop :=
  (∀i,lb p i = true → w i=true) ∧ (∀i,ub z i=false → w i=false)

theorem split_box (w) {p z:ℕ} (h:Covers w p z) (i:ℕ) :
    Covers w (p ||| 2^i) z ∨ Covers w p (z ||| 2^i) := by
  cases e:w i with
  | false =>
    right; refine ⟨h.1,?_⟩; intro j hj
    by_cases eq:j=i
    · simpa [eq] using e
    · apply h.2; simpa [ub,Nat.testBit_or,Nat.testBit_two_pow,eq,Ne.symm eq] using hj
  | true =>
    left; refine ⟨?_,h.2⟩; intro j hj
    by_cases eq:j=i
    · simpa [eq] using e
    · apply h.1; simpa [lb,Nat.testBit_or,Nat.testBit_two_pow,eq,Ne.symm eq] using hj

theorem lower_true {n w p z} (h : Covers w p z) (a b:V n) (hh:atCode (lb p) a b=true) :
    atCode w a b=true := by
  simp only [atCode,Bool.and_eq_true] at *; exact ⟨hh.1,h.1 _ hh.2⟩
theorem upper_true {n w p z} (h : Covers w p z) (a b:V n) (hh:atCode w a b=true) :
    atCode (ub z) a b=true := by
  simp only [atCode,Bool.and_eq_true] at *; refine ⟨hh.1,?_⟩
  by_contra! he; have eq : ub z (ix a b)=false := by simpa using he
  have hh' := h.2 _ eq; simp_all
theorem upper_false {n w p z} (h : Covers w p z) (a b:V n) (hh:atCode (ub z) a b=false) :
    atCode w a b=false := by
  cases e:atCode w a b with
  | false => rfl
  | true => simp [upper_true h a b e] at hh

/-- Compare the two graph words until the first decisive position.
Positions fixed as unordered edges are equal independently of the completions. -/
def wins {n} (L U : V n → V n → Bool) (s:V n ≃ V n) : List (V n × V n) → Bool
  | [] => false
  | (a,b)::es =>
    if ix a b = ix (s a) (s b) then wins L U s es
    else if !U a b && L (s a) (s b) then true
    else if (L a b && L (s a) (s b)) || (!U a b && !U (s a) (s b)) then wins L U s es
    else false

private theorem wins_sound {n w p z} (h:Covers w p z) (s:V n ≃ V n)
    (es:List (V n × V n)) (yes:wins (atCode (lb p)) (atCode (ub z)) s es=true) :
    es.map (fun e => atCode w e.1 e.2) < es.map (fun e => atCode w (s e.1) (s e.2)) := by
  induction es with
  | nil => simp [wins] at yes
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [wins] at yes
    simp only [List.map_cons]
    split at yes
    · rename_i eq
      have eq' : atCode w a b=atCode w (s a) (s b) := by
        by_cases ab:a=b
        · subst b; simp [atCode]
        · have sb : s a≠s b := s.injective.ne ab
          simp only [atCode,eq,bne_iff_ne.mpr ab,bne_iff_ne.mpr sb]
      rw [eq']; exact List.Lex.cons (ih yes)
    · split at yes
      · rename_i step
        have hpair := Bool.and_eq_true_iff.mp step
        have ha:=upper_false h a b (by simpa using hpair.1)
        have hb:=lower_true h (s a) (s b) hpair.2
        exact List.Lex.rel (by simp [ha,hb])
      · split at yes
        · rename_i eq
          have eq' : atCode w a b=atCode w (s a) (s b) := by
            rcases Bool.or_eq_true_iff.mp eq with hh|hh
            · obtain ⟨aa,bb⟩:=Bool.and_eq_true_iff.mp hh
              rw [lower_true h _ _ aa,lower_true h _ _ bb]
            · obtain ⟨aa,bb⟩:=Bool.and_eq_true_iff.mp hh
              rw [upper_false h _ _ (by simpa using aa),upper_false h _ _ (by simpa using bb)]
          rw [eq']; exact List.Lex.cons (ih yes)
        · contradiction

inductive Tree (n:ℕ) where
  | split (i:ℕ) (zero one:Tree n)
  | low (a:V n)
  | high (a:V n)
  | gap (a b:V n)
  | mat (code:ℕ)
  | cut (mask:ℕ)
  | swap (a b:V n)

def unpack {n} [NeZero n] (code:ℕ) (i:ℕ) : V n := Fin.ofNat n ((code / 8^i) % 8)
def testMat (n k:ℕ) [NeZero n] (A:V n → V n → Bool) (code:ℕ) : Bool := by
  let f : Fin (k+k) → V n := fun i => unpack code i.val
  exact decide (Function.Injective f ∧ ∀i:Fin k,A (f (Fin.castAdd k i)) (f (Fin.natAdd k i)) = true)
def part (n mask : ℕ) := (univ : Finset (V n)).filter (fun i => mask.testBit i.val)
def testCut (n : ℕ) (A:V n → V n → Bool) (mask:ℕ) : Bool :=
  decide ((part n mask).card=3 ∧ ∀a∈part n mask,∀b,b∉part n mask → A a b=false)

def check {n : ℕ} [NeZero n] (k lo hi cap : ℕ) (allowCut:Bool) (t:Tree n) (p z:ℕ) : Bool :=
  match t with
  | .split i a b => check k lo hi cap allowCut a p (z ||| 2^i) && check k lo hi cap allowCut b (p ||| 2^i) z
  | .low a => decide (row (atCode (ub z)) a < lo)
  | .high a => decide (hi < row (atCode (lb p)) a)
  | .gap a b => (a != b) && !atCode (ub z) a b && decide (cap < row (atCode (lb p)) a + row (atCode (lb p)) b)
  | .mat code => testMat n k (atCode (lb p)) code
  | .cut mask => allowCut && testCut n (atCode (ub z)) mask
  | .swap a b => wins (atCode (lb p)) (atCode (ub z)) (Equiv.swap a b) (catalog n)

theorem sound {n : ℕ} [NeZero n] {k lo hi cap : ℕ} {allowCut:Bool}
    (X:Frame n k lo hi cap allowCut) (t:Tree n) {p z:ℕ}
    (h:Covers X.w p z) (ok:check k lo hi cap allowCut t p z=true) : False := by
  induction t generalizing p z with
  | split i a b ihA ihB =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    rcases split_box _ h i with l|r
    · exact ihB l hb
    · exact ihA r ha
  | low a => exact (not_lt_of_ge ((X.low a).trans (row_mono (upper_true h) a))) (of_decide_eq_true ok)
  | high a => exact (not_lt_of_ge ((row_mono (lower_true h) a).trans (X.high a))) (of_decide_eq_true ok)
  | gap a b =>
    change ((_ && _) && _) = true at ok
    obtain ⟨hab,hq⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ne,neg⟩ := Bool.and_eq_true_iff.mp hab
    have u:=X.gap a b (by simpa using ne) (upper_false h _ _ (by simpa using neg))
    exact (not_lt_of_ge ((Nat.add_le_add (row_mono (lower_true h) a) (row_mono (lower_true h) b)).trans u)) (of_decide_eq_true hq)
  | mat code =>
    change decide _ = true at ok
    rcases of_decide_eq_true ok with ⟨inj,hp⟩
    exact X.nm ⟨⟨_,inj⟩,fun i => lower_true h _ _ (hp i)⟩
  | cut mask =>
    obtain ⟨c,cc⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨sz,hs⟩ := of_decide_eq_true cc
    exact X.nc c ⟨part n mask,sz,fun a ha b hb => upper_false h _ _ (hs a ha b hb)⟩
  | swap a b =>
    exact (not_lt_of_ge (X.can a b)) (wins_sound h _ _ ok)

end DegFiveSmall
