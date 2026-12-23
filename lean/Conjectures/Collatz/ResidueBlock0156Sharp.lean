import Conjectures.Collatz.ResidueBlock0157Sharp

-- Ported from SatoriYoukai/collatz-step-differences-lean4 (Apache 2.0 License).
-- Safe exponentiation (>256) extension of CollatzBlockShared, instantiated for block 156.
namespace CollatzBlockSafe
open CollatzBlockShared

def pow2 (e : Nat) : Nat :=
  if Nat.ble e 200 then 2 ^ e
  else if Nat.ble e 400 then 2 ^ 200 * 2 ^ (e - 200)
  else 2 ^ 200 * (2 ^ 200 * 2 ^ (e - 400))

theorem pow2_eq (e : Nat) : pow2 e = 2 ^ e := by
  unfold pow2
  by_cases h1 : e ≤ 200
  · simp [Nat.ble_eq.mpr h1]
  · have hb1 : Nat.ble e 200 = false := by
      cases h : Nat.ble e 200
      · rfl
      · exact False.elim (h1 (Nat.ble_eq.mp h))
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : e ≤ 400
    · simp only [Nat.ble_eq.mpr h2, ↓reduceIte]
      rw [← Nat.pow_add, show 200 + (e - 200) = e by omega]
    · have hb2 : Nat.ble e 400 = false := by
        cases h : Nat.ble e 400
        · rfl
        · exact False.elim (h2 (Nat.ble_eq.mp h))
      simp only [hb2, Bool.false_eq_true, ↓reduceIte]
      rw [← Nat.pow_add, ← Nat.pow_add, show 200 + (200 + (e - 400)) = e by omega]

def pow3 (u : Nat) : Nat :=
  if Nat.ble u 200 then 3 ^ u
  else if Nat.ble u 400 then 3 ^ 200 * 3 ^ (u - 200)
  else 3 ^ 200 * (3 ^ 200 * 3 ^ (u - 400))

theorem pow3_eq (u : Nat) : pow3 u = 3 ^ u := by
  unfold pow3
  by_cases h1 : u ≤ 200
  · simp [Nat.ble_eq.mpr h1]
  · have hb1 : Nat.ble u 200 = false := by
      cases h : Nat.ble u 200
      · rfl
      · exact False.elim (h1 (Nat.ble_eq.mp h))
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : u ≤ 400
    · simp only [Nat.ble_eq.mpr h2, ↓reduceIte]
      rw [← Nat.pow_add, show 200 + (u - 200) = u by omega]
    · have hb2 : Nat.ble u 400 = false := by
        cases h : Nat.ble u 400
        · rfl
        · exact False.elim (h2 (Nat.ble_eq.mp h))
      simp only [hb2, Bool.false_eq_true, ↓reduceIte]
      rw [← Nat.pow_add, ← Nat.pow_add, show 200 + (200 + (u - 400)) = u by omega]

def checkTripleS (maxE cLHS cRHS n : Nat) : Nat × Nat × Nat → Bool
  | (x, e, u) => Nat.beq x 1 && Nat.ble e maxE && Nat.ble (pow2 e * cLHS) (cRHS * (pow3 u * n))

def checkOneS (maxE cLHS cRHS n : Nat) : Bool :=
  checkTripleS maxE cLHS cRHS n (runFast4 100 500 n 0 0)

def checkTreeS (maxE cLHS cRHS : Nat) : Nat → Nat → Bool
  | 0, lo => checkOneS maxE cLHS cRHS lo
  | d + 1, lo => checkTreeS maxE cLHS cRHS d lo && checkTreeS maxE cLHS cRHS d (lo + 2 ^ d)

theorem checkTreeS_sound (maxE cLHS cRHS d lo : Nat) (h : checkTreeS maxE cLHS cRHS d lo = true) :
    ∀ n, lo ≤ n → n < lo + 2 ^ d → checkOneS maxE cLHS cRHS n = true := by
  induction d generalizing lo with
  | zero =>
    intro n h1 h2
    have hn : n = lo := by omega
    subst hn; exact h
  | succ d ih =>
    simp only [checkTreeS, Bool.and_eq_true] at h
    intro n h1 h2
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
    by_cases hlt : n < lo + 2 ^ d
    · exact ih lo h.1 n h1 hlt
    · exact ih (lo + 2 ^ d) h.2 n (by omega) (by omega)

theorem combine1S (maxE cLHS cRHS d lo : Nat)
    (h1 : checkTreeS maxE cLHS cRHS d lo = true)
    (h2 : checkTreeS maxE cLHS cRHS d (lo + 2 ^ d) = true) :
    checkTreeS maxE cLHS cRHS (d + 1) lo = true := by
  change (checkTreeS maxE cLHS cRHS d lo && checkTreeS maxE cLHS cRHS d (lo + 2 ^ d)) = true
  rw [h1, h2]; rfl

theorem combine8S (maxE cLHS cRHS lo : Nat)
    (h0 : checkTreeS maxE cLHS cRHS 6 lo = true)
    (h1 : checkTreeS maxE cLHS cRHS 6 (lo + 64) = true)
    (h2 : checkTreeS maxE cLHS cRHS 6 (lo + 128) = true)
    (h3 : checkTreeS maxE cLHS cRHS 6 (lo + 192) = true)
    (h4 : checkTreeS maxE cLHS cRHS 6 (lo + 256) = true)
    (h5 : checkTreeS maxE cLHS cRHS 6 (lo + 320) = true)
    (h6 : checkTreeS maxE cLHS cRHS 6 (lo + 384) = true)
    (h7 : checkTreeS maxE cLHS cRHS 6 (lo + 448) = true) :
    checkTreeS maxE cLHS cRHS 9 lo = true := by
  have a0 := combine1S maxE cLHS cRHS 6 lo h0 h1
  have a1 := combine1S maxE cLHS cRHS 6 (lo + 128) h2 (by rw [Nat.add_assoc]; exact h3)
  have a2 := combine1S maxE cLHS cRHS 6 (lo + 256) h4 (by rw [Nat.add_assoc]; exact h5)
  have a3 := combine1S maxE cLHS cRHS 6 (lo + 384) h6 (by rw [Nat.add_assoc]; exact h7)
  have b0 := combine1S maxE cLHS cRHS 7 lo a0 a1
  have b1 := combine1S maxE cLHS cRHS 7 (lo + 256) a2 (by rw [Nat.add_assoc]; exact a3)
  exact combine1S maxE cLHS cRHS 8 lo b0 b1

theorem prove_block_safe
    (stepFn : Nat × Nat × Nat → Nat × Nat × Nat)
    (runFn : Nat → Nat × Nat × Nat)
    (hstep : ∀ s, stepFn s = step s)
    (hrunDef : ∀ n, runFn n = Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => stepFn s) 500)
    (lo hi pt1 e1 u1 pt2 maxE cLHS cRHS : Nat)
    (hhi : hi = lo + 4095)
    (hLHS : cLHS = 3 ^ u1 * pt1)
    (hRHS : cRHS = 2 ^ e1)
    (hpt1 : runFast4 100 500 pt1 0 0 = (1, e1, u1))
    (hpt2 : (runFast4 100 500 pt2 0 0).2.1 = maxE)
    (h0 : checkTreeS maxE cLHS cRHS 9 lo = true)
    (h1 : checkTreeS maxE cLHS cRHS 9 (lo + 512) = true)
    (h2 : checkTreeS maxE cLHS cRHS 9 (lo + 1024) = true)
    (h3 : checkTreeS maxE cLHS cRHS 9 (lo + 1536) = true)
    (h4 : checkTreeS maxE cLHS cRHS 9 (lo + 2048) = true)
    (h5 : checkTreeS maxE cLHS cRHS 9 (lo + 2560) = true)
    (h6 : checkTreeS maxE cLHS cRHS 9 (lo + 3072) = true)
    (h7 : checkTreeS maxE cLHS cRHS 9 (lo + 3584) = true) :
    runFn pt1 = (1, e1, u1) ∧ (runFn pt2).2.1 = maxE ∧
    (∀ n : Nat, lo ≤ n → n ≤ hi → (runFn n).1 = 1 ∧ (runFn n).2.1 ≤ maxE ∧ 2 ^ (runFn n).2.1 * (3 ^ u1 * pt1) ≤ 2 ^ e1 * (3 ^ (runFn n).2.2 * n)) := by
  have hrun : ∀ n, runFn n = runFast4 100 500 n 0 0 := fun n =>
    (hrunDef n).trans ((iter_eq_runTail stepFn hstep 500 n 0 0).trans (runFast4_eq_runTail 100 500 n 0 0).symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun]; exact hpt1
  · rw [hrun]; exact hpt2
  · intro n hlo hnhi
    have hok : checkOneS maxE cLHS cRHS n = true := by
      by_cases c0 : n < lo + 512
      · exact checkTreeS_sound maxE cLHS cRHS 9 lo h0 n hlo c0
      · by_cases c1 : n < lo + 1024
        · exact checkTreeS_sound maxE cLHS cRHS 9 (lo + 512) h1 n (by omega) c1
        · by_cases c2 : n < lo + 1536
          · exact checkTreeS_sound maxE cLHS cRHS 9 (lo + 1024) h2 n (by omega) c2
          · by_cases c3 : n < lo + 2048
            · exact checkTreeS_sound maxE cLHS cRHS 9 (lo + 1536) h3 n (by omega) c3
            · by_cases c4 : n < lo + 2560
              · exact checkTreeS_sound maxE cLHS cRHS 9 (lo + 2048) h4 n (by omega) c4
              · by_cases c5 : n < lo + 3072
                · exact checkTreeS_sound maxE cLHS cRHS 9 (lo + 2560) h5 n (by omega) c5
                · by_cases c6 : n < lo + 3584
                  · exact checkTreeS_sound maxE cLHS cRHS 9 (lo + 3072) h6 n (by omega) c6
                  · exact checkTreeS_sound maxE cLHS cRHS 9 (lo + 3584) h7 n (by omega) (by omega)
    rw [hrun]
    unfold checkOneS at hok
    rcases hr : runFast4 100 500 n 0 0 with ⟨x, e, u⟩
    rw [hr] at hok
    simp only [checkTripleS, pow2_eq, pow3_eq, hLHS, hRHS, Bool.and_eq_true] at hok
    exact ⟨Nat.eq_of_beq_eq_true hok.1.1, Nat.le_of_ble_eq_true hok.1.2, Nat.le_of_ble_eq_true hok.2⟩

end CollatzBlockSafe

namespace CollatzBlock0156
open CollatzBlockSafe

def cLHS : Nat := 284772481588073043200695447030293633507121827
def cRHS : Nat := 356811923176489970264571492362373784095686656

private theorem c00 : checkTreeS 262 cLHS cRHS 6 638977 = true := rfl
private theorem c01 : checkTreeS 262 cLHS cRHS 6 (638977 + 64) = true := rfl
private theorem c02 : checkTreeS 262 cLHS cRHS 6 (638977 + 128) = true := rfl
private theorem c03 : checkTreeS 262 cLHS cRHS 6 (638977 + 192) = true := rfl
private theorem c04 : checkTreeS 262 cLHS cRHS 6 (638977 + 256) = true := rfl
private theorem c05 : checkTreeS 262 cLHS cRHS 6 (638977 + 320) = true := rfl
private theorem c06 : checkTreeS 262 cLHS cRHS 6 (638977 + 384) = true := rfl
private theorem c07 : checkTreeS 262 cLHS cRHS 6 (638977 + 448) = true := rfl
private theorem chk0 : checkTreeS 262 cLHS cRHS 9 638977 = true :=
  combine8S 262 cLHS cRHS 638977 c00 c01 c02 c03 c04 c05 c06 c07

private theorem c10 : checkTreeS 262 cLHS cRHS 6 639489 = true := rfl
private theorem c11 : checkTreeS 262 cLHS cRHS 6 (639489 + 64) = true := rfl
private theorem c12 : checkTreeS 262 cLHS cRHS 6 (639489 + 128) = true := rfl
private theorem c13 : checkTreeS 262 cLHS cRHS 6 (639489 + 192) = true := rfl
private theorem c14 : checkTreeS 262 cLHS cRHS 6 (639489 + 256) = true := rfl
private theorem c15 : checkTreeS 262 cLHS cRHS 6 (639489 + 320) = true := rfl
private theorem c16 : checkTreeS 262 cLHS cRHS 6 (639489 + 384) = true := rfl
private theorem c17 : checkTreeS 262 cLHS cRHS 6 (639489 + 448) = true := rfl
private theorem chk1 : checkTreeS 262 cLHS cRHS 9 639489 = true :=
  combine8S 262 cLHS cRHS 639489 c10 c11 c12 c13 c14 c15 c16 c17

private theorem c20 : checkTreeS 262 cLHS cRHS 6 640001 = true := rfl
private theorem c21 : checkTreeS 262 cLHS cRHS 6 (640001 + 64) = true := rfl
private theorem c22 : checkTreeS 262 cLHS cRHS 6 (640001 + 128) = true := rfl
private theorem c23 : checkTreeS 262 cLHS cRHS 6 (640001 + 192) = true := rfl
private theorem c24 : checkTreeS 262 cLHS cRHS 6 (640001 + 256) = true := rfl
private theorem c25 : checkTreeS 262 cLHS cRHS 6 (640001 + 320) = true := rfl
private theorem c26 : checkTreeS 262 cLHS cRHS 6 (640001 + 384) = true := rfl
private theorem c27 : checkTreeS 262 cLHS cRHS 6 (640001 + 448) = true := rfl
private theorem chk2 : checkTreeS 262 cLHS cRHS 9 640001 = true :=
  combine8S 262 cLHS cRHS 640001 c20 c21 c22 c23 c24 c25 c26 c27

private theorem c30 : checkTreeS 262 cLHS cRHS 6 640513 = true := rfl
private theorem c31 : checkTreeS 262 cLHS cRHS 6 (640513 + 64) = true := rfl
private theorem c32 : checkTreeS 262 cLHS cRHS 6 (640513 + 128) = true := rfl
private theorem c33 : checkTreeS 262 cLHS cRHS 6 (640513 + 192) = true := rfl
private theorem c34 : checkTreeS 262 cLHS cRHS 6 (640513 + 256) = true := rfl
private theorem c35 : checkTreeS 262 cLHS cRHS 6 (640513 + 320) = true := rfl
private theorem c36 : checkTreeS 262 cLHS cRHS 6 (640513 + 384) = true := rfl
private theorem c37 : checkTreeS 262 cLHS cRHS 6 (640513 + 448) = true := rfl
private theorem chk3 : checkTreeS 262 cLHS cRHS 9 640513 = true :=
  combine8S 262 cLHS cRHS 640513 c30 c31 c32 c33 c34 c35 c36 c37

private theorem c40 : checkTreeS 262 cLHS cRHS 6 641025 = true := rfl
private theorem c41 : checkTreeS 262 cLHS cRHS 6 (641025 + 64) = true := rfl
private theorem c42 : checkTreeS 262 cLHS cRHS 6 (641025 + 128) = true := rfl
private theorem c43 : checkTreeS 262 cLHS cRHS 6 (641025 + 192) = true := rfl
private theorem c44 : checkTreeS 262 cLHS cRHS 6 (641025 + 256) = true := rfl
private theorem c45 : checkTreeS 262 cLHS cRHS 6 (641025 + 320) = true := rfl
private theorem c46 : checkTreeS 262 cLHS cRHS 6 (641025 + 384) = true := rfl
private theorem c47 : checkTreeS 262 cLHS cRHS 6 (641025 + 448) = true := rfl
private theorem chk4 : checkTreeS 262 cLHS cRHS 9 641025 = true :=
  combine8S 262 cLHS cRHS 641025 c40 c41 c42 c43 c44 c45 c46 c47

private theorem c50 : checkTreeS 262 cLHS cRHS 6 641537 = true := rfl
private theorem c51 : checkTreeS 262 cLHS cRHS 6 (641537 + 64) = true := rfl
private theorem c52 : checkTreeS 262 cLHS cRHS 6 (641537 + 128) = true := rfl
private theorem c53 : checkTreeS 262 cLHS cRHS 6 (641537 + 192) = true := rfl
private theorem c54 : checkTreeS 262 cLHS cRHS 6 (641537 + 256) = true := rfl
private theorem c55 : checkTreeS 262 cLHS cRHS 6 (641537 + 320) = true := rfl
private theorem c56 : checkTreeS 262 cLHS cRHS 6 (641537 + 384) = true := rfl
private theorem c57 : checkTreeS 262 cLHS cRHS 6 (641537 + 448) = true := rfl
private theorem chk5 : checkTreeS 262 cLHS cRHS 9 641537 = true :=
  combine8S 262 cLHS cRHS 641537 c50 c51 c52 c53 c54 c55 c56 c57

private theorem c60 : checkTreeS 262 cLHS cRHS 6 642049 = true := rfl
private theorem c61 : checkTreeS 262 cLHS cRHS 6 (642049 + 64) = true := rfl
private theorem c62 : checkTreeS 262 cLHS cRHS 6 (642049 + 128) = true := rfl
private theorem c63 : checkTreeS 262 cLHS cRHS 6 (642049 + 192) = true := rfl
private theorem c64 : checkTreeS 262 cLHS cRHS 6 (642049 + 256) = true := rfl
private theorem c65 : checkTreeS 262 cLHS cRHS 6 (642049 + 320) = true := rfl
private theorem c66 : checkTreeS 262 cLHS cRHS 6 (642049 + 384) = true := rfl
private theorem c67 : checkTreeS 262 cLHS cRHS 6 (642049 + 448) = true := rfl
private theorem chk6 : checkTreeS 262 cLHS cRHS 9 642049 = true :=
  combine8S 262 cLHS cRHS 642049 c60 c61 c62 c63 c64 c65 c66 c67

private theorem c70 : checkTreeS 262 cLHS cRHS 6 642561 = true := rfl
private theorem c71 : checkTreeS 262 cLHS cRHS 6 (642561 + 64) = true := rfl
private theorem c72 : checkTreeS 262 cLHS cRHS 6 (642561 + 128) = true := rfl
private theorem c73 : checkTreeS 262 cLHS cRHS 6 (642561 + 192) = true := rfl
private theorem c74 : checkTreeS 262 cLHS cRHS 6 (642561 + 256) = true := rfl
private theorem c75 : checkTreeS 262 cLHS cRHS 6 (642561 + 320) = true := rfl
private theorem c76 : checkTreeS 262 cLHS cRHS 6 (642561 + 384) = true := rfl
private theorem c77 : checkTreeS 262 cLHS cRHS 6 (642561 + 448) = true := rfl
private theorem chk7 : checkTreeS 262 cLHS cRHS 9 642561 = true :=
  combine8S 262 cLHS cRHS 642561 c70 c71 c72 c73 c74 c75 c76 c77

end CollatzBlock0156

theorem Conjectures.Collatz.ResidueBlock0156Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 642209 = (1, 148, 81) ∧ (run 640641).2.1 = 262 ∧
        (∀ n : Nat, 638977 ≤ n → n ≤ 643072 → (run n).1 = 1 ∧ (run n).2.1 ≤ 262 ∧ 2 ^ (run n).2.1 * (3 ^ 81 * 642209) ≤ 2 ^ 148 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  exact CollatzBlockSafe.prove_block_safe step run (fun _ => rfl) (fun _ => rfl) 638977 643072 642209 148 81 640641 262
    CollatzBlock0156.cLHS CollatzBlock0156.cRHS rfl rfl rfl rfl rfl
    CollatzBlock0156.chk0 CollatzBlock0156.chk1 CollatzBlock0156.chk2 CollatzBlock0156.chk3
    CollatzBlock0156.chk4 CollatzBlock0156.chk5 CollatzBlock0156.chk6 CollatzBlock0156.chk7
