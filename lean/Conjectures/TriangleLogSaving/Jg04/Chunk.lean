import Conjectures.TriangleLogSaving.Jg04.Fast
namespace JgFour
variable {a b v z : ℕ} {T S : List CT} {B D : Dict}
def encode : List CT → ℕ
 | [] => 0
 | t::ts => 2^t.1 ||| 2^t.2.1 ||| 2^t.2.2 ||| encode ts
theorem project (v : ℕ) (T : List CT) :
    pack (v &&& encode T) T = pack v T := by
  have h : ∀ s : ℕ, (∀ i, (encode T).testBit i = true → s.testBit i = v.testBit i) →
      pack s T = pack v T := by
    induction T with
    | nil => simp [pack]
    | cons t T ih =>
      intro s p
      have same : pack s T = pack v T := ih s (fun i hi => p i (by simp [encode,Nat.testBit_or,hi]))
      have h₁ := p t.1 (by simp [encode,Nat.testBit_or,Nat.testBit_two_pow])
      have h₂ := p t.2.1 (by simp [encode,Nat.testBit_or,Nat.testBit_two_pow])
      have h₃ := p t.2.2 (by simp [encode,Nat.testBit_or,Nat.testBit_two_pow])
      rw [pack,pack,same]
      simp only [cHit,h₁,h₂,h₃]
  exact h _ (fun i hi => by rw [Nat.testBit_and,hi,Bool.and_true])
def smallPack (T : List CT) : ℕ → ℕ
 | 0 => 0
 | n+1 => pack (n+1) T
lemma matchPack (T : List CT) (n : ℕ) : smallPack T n = pack n T := by
  cases n with
  | zero =>
    rw [smallPack]
    induction T with
    | nil => rfl
    | cons x xs ih => simp [pack,← ih,cHit,Nat.bit]
  | succ n => rfl
lemma concat (v : ℕ) (T S : List CT) :
    pack v (T ++ S) = pack v T + 2^T.length * pack v S := by
  induction T with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [List.cons_append,pack,pack,ih,List.length_cons,pow_succ]
    unfold Nat.bit
    cases cHit v x <;> simp only [Bool.cond_true,Bool.cond_false] <;> ring

def bulk (v : ℕ) : List (List CT) → ℕ
 | [] => 0
 | t::ts => smallPack t (v &&& encode t) + 2^t.length * bulk v ts
lemma joint (v : ℕ) (G : List (List CT)) : bulk v G = pack v G.flatten := by
  induction G with
  | nil => rfl
  | cons t ts ih =>
    rw [bulk,matchPack,project,ih,List.flatten_cons,concat]
def fastRow (G : List (List CT)) (z : ℕ) (B D : Dict) (v : ℕ) : Bool :=
  let p := bulk v G
  (D.has (Nat.bit true p)) || (B.has (uDiff v z) && D.has (Nat.bit false p))
lemma sameRow (G : List (List CT)) (z : ℕ) (B D : Dict) :
    fastRow G z B D = quick G.flatten z B D := by
  funext v
  simp only [fastRow,quick,joint]
end JgFour
