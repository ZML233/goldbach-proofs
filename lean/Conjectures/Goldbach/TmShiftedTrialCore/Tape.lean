import Conjectures.Goldbach.TmShiftedTrialCore.Entry
import Conjectures.Goldbach.TmShiftedTrialCore.Realize
namespace ShiftTrial
variable {T : Table} {w : Bool}

lemma lenO (k : ℕ) : (O k [false]).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

lemma revO (k : ℕ) (r : Bits) :
    (O k [false]).reverse ++ r = false::O k r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    change (true::O k [false]).reverse ++ r = _
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih]
    exact congrArg (List.cons false) (push true k r)

lemma fillO (f : Tape) (k : ℕ) (r : Bits) (s i : ℤ) :
    paint f s (O k r) i =
    if s ≤ i ∧ i < s+k then true else paint f (s+k) r i := by
  induction k generalizing s with
  | zero => simp [O,seg]
  | succ k ih =>
    change paint f s (true::O k r) i = _
    rw [paint,ih, Nat.cast_succ,show s+1+(k:ℤ)=s+((k:ℤ)+1) by omega]
    split_ifs <;> first | rfl | omega

def outQ (n : ℕ) : Q := if n=1 then 4 else if n.Prime then 14 else 2
def outH (n : ℕ) : ℕ := if n=1 then 2 else if n.Prime then n+2 else n-divMax n+2
def outF (w : Bool) (n : ℕ) (f : Tape) : Tape :=
  fun i => if i=0 then false else if n.Prime ∧ i=(n:ℤ)+1 then w else f i

lemma showResult (w : Bool) (n : ℕ) (f : Tape) (hn : 1 ≤ n) :
    embed f (result w n) = (outQ n,(outH n:ℤ),
      paint f 0 (false::O n [if n.Prime then w else false])) := by
  by_cases h1 : n=1
  · subst n
    rfl
  unfold result outQ outH
  rw [ite_eq_right h1,ite_eq_right h1,ite_eq_right h1]
  by_cases hp : n.Prime
  · simp only [ite_eq_left hp,embed,home,List.length_cons,lenO,List.reverse_cons,
      List.append_assoc,List.singleton_append,revO,List.append_nil]
    <;> rfl
  · have hn3 : 3 ≤ n := by
      have h2 : n ≠ 2 := fun he => hp (he.symm ▸ Nat.prime_two)
      omega
    obtain ⟨hl,hu,_⟩ := factors hn3
    simp only [ite_eq_right hp,embed,home,lenO,revO]
    have he : O (n-divMax n+1) (O (divMax n-1) [false]) = O n [false] :=
      (seg_add true _ _ _).trans (by rw [show n-divMax n+1+(divMax n-1)=n by omega])
    rw [he]

lemma tapeStart (f : Tape) (n : ℕ) (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true)
    (hz : f ((n:ℤ)+1) = false) : embed f (14,[],O (n+1) [false]) = (14,0,f) := by
  change (14,(0:ℤ),paint f 0 (O (n+1) [false])) = ((14,0,f) : Config)
  have he : paint f 0 (O (n+1) [false]) = f := by
    funext i
    rw [fillO,Nat.cast_succ,zero_add,paint,paint]
    split
    · exact (hf i (by omega) (by omega)).symm
    · split
      · subst i; exact hz.symm
      · rfl
  rw [he]

lemma tapeEnd (w : Bool) (f : Tape) (n : ℕ) (hf : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = true)
    (hz : f ((n:ℤ)+1) = false) (hn : 1 ≤ n) :
    embed f (result w n) = (outQ n,(outH n:ℤ),outF w n f) := by
  rw [showResult w n f hn]
  have he : paint f 0 (false::O n [if n.Prime then w else false]) = outF w n f := by
    funext i
    unfold outF
    rw [paint,fillO,paint,paint]
    by_cases h0 : i=0
    · rw [ite_eq_left h0,ite_eq_left h0]
    rw [ite_eq_right h0,ite_eq_right h0]
    by_cases h1 : i=(n:ℤ)+1
    · subst i
      rw [ite_eq_right (by omega : ¬ ((0:ℤ)+1 ≤ (n:ℤ)+1 ∧ (n:ℤ)+1 < 0+1+n)),
          ite_eq_left (by omega : (n:ℤ)+1 = 0+1+n),hz]
      simp
    rw [ite_eq_right (show ¬(n.Prime ∧ i=(n:ℤ)+1) from fun g => h1 g.2)]
    split
    · exact (hf i (by omega) (by omega)).symm
    · rw [ite_eq_right (by omega : i ≠ (0:ℤ)+1+n)]
  rw [he]

end ShiftTrial
