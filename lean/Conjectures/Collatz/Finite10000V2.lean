import Mathlib

namespace CollatzInterval

def step (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

def run (n x : ℕ) : ℕ := Nat.rec x (fun _ y => step y) n

lemma shift (k x : ℕ) : run k (step x) = run (k+1) x := by
  induction k with
  | zero => rfl
  | succ k h => exact congrArg step h

def hit : ℕ → ℕ → Bool
  | 0, x => x == 1
  | t+1, x => if x == 1 then true else hit t (step x)

lemma sound (t x : ℕ) (h : hit t x) : ∃ k ≤ t, run k x = 1 := by
  induction t generalizing x with
  | zero => exact ⟨0,le_rfl,eq_of_beq h⟩
  | succ t ih =>
    rw [hit] at h
    split at h
    next hx => exact ⟨0,Nat.zero_le _,eq_of_beq hx⟩
    next =>
      obtain ⟨k,hk,he⟩ := ih _ h
      exact ⟨k+1, Nat.succ_le_succ hk,(shift _ _).symm.trans he⟩

def testBlock (a t : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => hit t (a+k) && testBlock a t k

lemma cover (a t k : ℕ) (h : testBlock a t k) {x : ℕ} (hx : a ≤ x) (hx' : x < a+k) :
    ∃ n ≤ t, run n x = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [testBlock, Bool.and_eq_true] at h
    by_cases he : x = a+k
    · exact sound _ _ (he.symm ▸ h.1)
    · exact ih h.2 (by omega)

/- Separate blocks keep the kernel reductions independent and bounded. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block0 : testBlock 1 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block1 : testBlock 501 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block2 : testBlock 1001 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block3 : testBlock 1501 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block4 : testBlock 2001 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block5 : testBlock 2501 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block6 : testBlock 3001 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block7 : testBlock 3501 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block8 : testBlock 4001 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block9 : testBlock 4501 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block10 : testBlock 5001 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block11 : testBlock 5501 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block12 : testBlock 6001 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block13 : testBlock 6501 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block14 : testBlock 7001 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block15 : testBlock 7501 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block16 : testBlock 8001 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block17 : testBlock 8501 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block18 : testBlock 9001 400 500 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private lemma block19 : testBlock 9501 400 500 = true := by decide +kernel

lemma certificate (i : Fin 20) : testBlock (i.val*500+1) 400 500 = true := by
  fin_cases i
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19

end CollatzInterval

theorem Conjectures.Collatz.Finite10000V2 : (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec x (fun _ y => T y) k; ∀ x : ℕ, 1 ≤ x → x ≤ 10000 → ∃ k : ℕ, k ≤ 400 ∧ Tn k x = 1) := by
  intro T Tn x hx hx'
  let j : Fin 20 := ⟨(x-1)/500,by omega⟩
  exact CollatzInterval.cover _ _ _ (CollatzInterval.certificate j)
    (x := x) (by dsimp [j]; omega) (by dsimp [j]; omega)
