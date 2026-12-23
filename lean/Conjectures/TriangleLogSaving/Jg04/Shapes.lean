import Conjectures.TriangleLogSaving.Jg04.Incidence
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity

-- The subdivision into old parents, children and free subsets is adapted
-- from alkaid910, Jz02, generalized here to certify a predicate on the actual row.
namespace JgFour
open Finset
open scoped Classical
variable {x y z i j k a b v w l r s n m d e : ℕ} {V U A B S I : Pt} {K F : Fam}
variable {T : ℕ → Bool} {L : List ℕ}
def zBit (b : ℕ) := b &&& (b-1)
lemma zTrunc (n : ℕ) : uSet (n % 2^179) = uSet n := by
  ext i
  simp only [uSetMem,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,and_self_left]
lemma zPos (l : n < 2^179) : n ≠ 0 ↔ 1 ≤ (uSet n).card := by
  have h := (uHas (z:=n))
  rw [uNon,Nat.mod_eq_of_lt l,bne_iff_ne,← card_pos] at h
  exact h

lemma zNotLost (lo : i < j) (bit : n.testBit i = true) :
    (n-1).testBit j = n.testBit j := by
  have e : n % 2^j ≠ 0 := by
    intro eq
    have q := Nat.testBit_mod_two_pow n j i
    simp [eq,bit,lo] at q
  have a := Nat.div_add_mod n (2^j)
  have b : (n-1) / 2^j = n / 2^j := by
    apply le_antisymm (Nat.div_le_div_right (Nat.sub_le _ _))
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,b]

lemma zDec (l : n < 2^179) : (uSet (zBit n)).card = (uSet n).card - 1 := by
  have sub : uSet (zBit n) ⊆ uSet n := by rw [zBit,uAnd];exact inter_subset_left
  by_cases zero : n = 0
  · simp [zero,zBit,uSet]
  have lt : zBit n < n := lt_of_le_of_lt Nat.and_le_right (by omega)
  have neq : uSet (zBit n) ≠ uSet n := by
    intro f
    apply lt.ne
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases ii : i < 179
    · have k := Finset.ext_iff.mp f i
      simpa [uSetMem,ii] using k
    have t : n < 2^i := l.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp ii))
    rw [Nat.testBit_lt_two_pow t,Nat.testBit_lt_two_pow (lt.trans t)]
  have a := card_lt_card (show uSet (zBit n) ⊂ uSet n from
    ⟨sub,fun h => neq (Subset.antisymm sub h)⟩)
  have small : (uSet n \ uSet (zBit n)).card ≤ 1 := by
    have f : ∀ i ∈ uSet n \ uSet (zBit n), ∀ j ∈ uSet n \ uSet (zBit n), ¬ i < j := by
      intro i hi j hj ij
      obtain ⟨it,ib⟩ := uSetMem.mp (mem_sdiff.mp hi).1
      obtain ⟨jt,jb⟩ := uSetMem.mp (mem_sdiff.mp hj).1
      apply (mem_sdiff.mp hj).2
      exact uSetMem.mpr ⟨jt,by rw [zBit,Nat.testBit_and,zNotLost ij ib,jb];rfl⟩
    exact card_le_one.mpr fun i hi j hj =>
      le_antisymm (not_lt.mp (f j hj i hi)) (not_lt.mp (f i hi j hj))
  rw [card_sdiff_of_subset sub] at small
  omega

def cStep (n : ℕ) := zBit (n % 2^179)
lemma cSub (n : ℕ) : uSet (cStep n) ⊆ uSet n := by
  rw [cStep,zBit,uAnd,zTrunc]
  exact inter_subset_left
lemma cDec (n : ℕ) : (uSet (cStep n)).card = (uSet n).card - 1 := by
  rw [cStep,zDec (Nat.mod_lt _ (by positivity)),zTrunc]

def cOdd : ℕ → ℕ → Bool
  | 0, _ => false
  | d+1, n => uNon n && (!uNon (cStep n) || cOdd d (cStep (cStep n)))

lemma cOddOk (h : cOdd d n = true) : (uSet n).card % 2 = 1 := by
  induction d generalizing n with
  | zero => simp [cOdd] at h
  | succ d ih =>
    rw [cOdd,Bool.and_eq_true,uHas,← card_pos,Bool.or_eq_true,Bool.not_eq_true',uBlank] at h
    obtain ⟨a,b|b⟩ := h
    · have t := cDec n
      rw [b,card_empty] at t
      omega
    have z := ih b
    rw [cDec,cDec] at z
    omega


def cSaf (s : ℕ) (T : ℕ → Bool) (v : ℕ) :=
  cOdd 8 (v &&& s) || T v
def witnessed (V : Pt) (T : ℕ → Bool) := ∃ v, uSet v = V ∧ T v = true
lemma cSafeOk (h : cSaf s T v = true) (ev : Even (uSet v ∩ uSet s).card) :
    witnessed (uSet v) T := by
  rw [cSaf,Bool.or_eq_true] at h
  refine ⟨v,rfl,h.resolve_left ?_⟩
  intro q
  have e := cOddOk q
  rw [uAnd,Nat.even_iff.mp ev] at e
  contradiction
def cFree (s : ℕ) (T : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, n, a => !uNon n && cSaf s T a
  | d+1, n, a => if uNon n then
      let m := cStep n
      cFree s T d m a && cFree s T d m (a ||| uDiff n m)
    else cSaf s T a

lemma cFreeOk (h : cFree s T d n a = true)
    (ev : Even (V ∩ uSet s).card) (lo : uSet a ⊆ V)
    (hi : V ⊆ uSet a ∪ uSet n) : witnessed V T := by
  induction d generalizing n a with
  | zero =>
    simp only [cFree,Bool.and_eq_true,Bool.not_eq_true',uBlank] at h
    rw [h.1,union_empty] at hi
    have e := Subset.antisymm hi lo
    rw [e] at ev ⊢
    exact cSafeOk h.2 ev
  | succ d ih =>
    rw [cFree] at h
    by_cases f : uNon n = true
    · simp only [f,ite_true,Bool.and_eq_true] at h
      by_cases sub : V ⊆ uSet a ∪ uSet (cStep n)
      · exact ih h.1 lo sub
      obtain ⟨x,hx,no⟩ := not_subset.mp sub
      simp only [mem_union,not_or] at no
      have r : x ∈ uSet n := (mem_union.mp (hi hx)).resolve_left no.1
      have b : (uSet n \ uSet (cStep n)).card ≤ 1 := by
        rw [card_sdiff_of_subset (cSub n),cDec]
        omega
      have xmem : x ∈ uSet n \ uSet (cStep n) := mem_sdiff.mpr ⟨r,no.2⟩
      apply ih h.2
      · rw [uOr,uMinus]
        apply union_subset lo
        intro y hy
        rw [card_le_one.mp b _ hy _ xmem]
        exact hx
      rw [uOr,uMinus]
      intro y hy
      have t := hi hy
      simp only [mem_union,mem_sdiff] at t ⊢
      tauto
    simp only [f] at h
    have e := uBlank.mp (Bool.eq_false_iff.mpr f)
    rw [e,union_empty] at hi
    rw [Subset.antisymm hi lo] at ev ⊢
    exact cSafeOk h ev
-- The members of the list may be used in full, or omitted.
def cAny (s : ℕ) (T : ℕ → Bool) (n : ℕ) : List ℕ → ℕ → Bool
  | [], a => cFree s T 6 n a
  | i::L, a => cAny s T n L a && cAny s T n L (a ||| uM i)

lemma cAnyOk (h : cAny s T n L a = true)
    (ev : Even (V ∩ uSet s).card) (lo : uSet a ⊆ V)
    (hi : ∀ x ∈ V, x ∈ uSet a ∨ x ∈ uSet n ∨ ∃ i ∈ L, uRow i ⊆ V ∧ x ∈ uRow i) :
    witnessed V T := by
  induction L generalizing a with
  | nil =>
    apply cFreeOk (d:=6) (n:=n) (a:=a) h ev lo
    simpa only [subset_iff,mem_union,List.not_mem_nil,false_and,exists_false,or_false] using hi
  | cons i L ih =>
    simp only [cAny,Bool.and_eq_true] at h
    by_cases sub : uRow i ⊆ V
    · apply ih h.2
      · rw [uOr]
        exact union_subset lo sub
      intro x hx
      rw [uOr,mem_union]
      rcases hi x hx with t|t|⟨j,q,r,t⟩
      · exact .inl (.inl t)
      · exact .inr (.inl t)
      rcases List.mem_cons.mp q with rfl|q
      · exact .inl (.inr t)
      exact .inr (.inr ⟨j,q,r,t⟩)
    apply ih h.1 lo
    intro x hx
    rcases hi x hx with t|t|⟨j,q,r,t⟩
    · exact .inl t
    · exact .inr (.inl t)
    rcases List.mem_cons.mp q with rfl|q
    · exact False.elim (sub r)
    exact .inr (.inr ⟨j,q,r,t⟩)


def cSmall (s : ℕ) (T : ℕ → Bool) (v : ℕ) := cFree s T 6 v 0
lemma cZero : uSet 0 = ∅ := by simp [uSet]
lemma cSmallOk (h : cSmall s T v = true) (ev : Even (V ∩ uSet s).card)
    (sub : V ⊆ uSet v) : witnessed V T := by
  apply cFreeOk (d:=6) (n:=v) (a:=0) h ev
  · rw [cZero];exact empty_subset _
  exact sub.trans subset_union_right
def cRest (i : ℕ) (L : List ℕ) :=
  uDiff (uM i) (L.foldr (fun j m => uM j ||| m) 0)
def cKids (b i : ℕ) := (List.range 175).filter fun j =>
  decide (35 ≤ j) && (j % 35 == i) && !b.testBit j
def cPart (s b : ℕ) (T : ℕ → Bool) (i : ℕ) :=
  let L := cKids b i
  ((L.all fun j => cSmall s T (uM j)) &&
    cAny s T (cRest i L) L 0)
def cClass (s b : ℕ) (T : ℕ → Bool) :=
  ((List.range 7).all fun r =>
    cAny s T 0 ((List.range 35).filter fun j => j % 7 == r) 0) &&
  ((List.range 35).all fun i =>
    (List.range 35).all fun j => i == j || cSmall s T (uM i &&& uM j)) &&
  ((List.range 35).all (cPart s b T))
lemma cKid : j ∈ cKids b i ↔ j ∈ cL b ∧ j % 35 = i := by
  simp only [cKids,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,Bool.not_eq_true',cL,mem_filter,mem_Ico]
  tauto
lemma cOrMem (L : List ℕ) :
    x ∈ uSet (L.foldr (fun j m => uM j ||| m) 0) ↔ ∃ j ∈ L, x ∈ uRow j := by
  induction L with
  | nil => simp [cZero]
  | cons i L ih =>
    rw [List.foldr_cons,uOr,mem_union,ih]
    simp [uRow]
lemma cPartOk (h : cPart s b T i = true)
    (ev : Even (V ∩ uSet s).card) (sub : V ⊆ uRow i)
    (lam : ∀ j ∈ cL b, j % 35 = i →
      Disjoint V (uRow j) ∨ V ⊆ uRow j ∨ uRow j ⊆ V) :
    witnessed V T := by
  simp only [cPart,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨a,f⟩ := h
  by_cases m : ∃ j ∈ cKids b i, V ⊆ uRow j
  · obtain ⟨j,hj,r⟩ := m
    exact cSmallOk (a j hj) ev r
  apply cAnyOk f ev (by rw [cZero];exact empty_subset _)
  intro x hx
  right
  rw [cRest,uMinus,mem_sdiff,cOrMem]
  by_cases l : ∃ j ∈ cKids b i, x ∈ uRow j
  · obtain ⟨j,hj,q⟩ := l
    obtain ⟨p,e⟩ := cKid.mp hj
    rcases lam j p e with z|z|z
    · exact False.elim (disjoint_left.mp z hx q)
    · exact False.elim (m ⟨j,hj,z⟩)
    exact .inr ⟨j,hj,z,q⟩
  exact .inl ⟨sub hx,l⟩

lemma cClassOk (h : cClass s b T = true)
    (ev : Even (V ∩ uSet s).card) (a : cAllowed b V) :
    witnessed V T := by
  simp only [cClass,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,beq_iff_eq] at h
  rcases a with ⟨r,hr,I,hI,e,rfl⟩|⟨i,hi,j,hj,m,f⟩|⟨i,hi,j,l⟩
  · apply cAnyOk (h.1.1 r (mem_range.mp hr)) ev (by rw [cZero];exact empty_subset _)
    intro x hx
    obtain ⟨i,hi,u⟩ := mem_biUnion.mp hx
    refine .inr (.inr ⟨i,?_,?_,u⟩)
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp (mem_powerset.mp hI hi)),
        beq_iff_eq.mpr (e i hi)⟩
    exact fun y hy => mem_biUnion.mpr ⟨i,hi,hy⟩
  · apply cSmallOk ((h.1.2 i (mem_range.mp hi) j (mem_range.mp hj)).resolve_left m) ev
    rw [uAnd]
    exact f
  exact cPartOk (h.2 i (mem_range.mp hi)) ev j l

lemma parityFlip (ss : uSet s ⊆ uD) (size : (uSet s).card = 80)
    (ev : Even (U ∩ uSet s).card) : Even ((uD \ U) ∩ uSet s).card := by
  have e : (uD \ U) ∩ uSet s = uSet s \ (U ∩ uSet s) := by
      ext i
      simp only [mem_sdiff,mem_inter]
      have p : i ∈ uSet s → i ∈ uD := fun h => ss h
      tauto
  rw [e,card_sdiff_of_subset inter_subset_right,size,Nat.even_iff]
  rw [Nat.even_iff] at ev
  omega

theorem represent (h : cClass s b T = true)
    (ss : uSet s ⊆ uD) (size : (uSet s).card = 80)
    (ev : Even (U ∩ uSet s).card)
    (a : ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed b V) :
    ∃ v, (uSet v = U ∨ uSet v = uD \ U) ∧ T v = true := by
  obtain ⟨V,e,p⟩ := a
  have f : Even (V ∩ uSet s).card := by
    rcases e with rfl|rfl
    · exact ev
    exact parityFlip ss size ev
  obtain ⟨v,rfl,t⟩ := cClassOk h f p
  exact ⟨v,e,t⟩
end JgFour
