import Mathlib

/-!
This bounded check for residue block 0128 adapts the verified kernel checker
by wuumark in Conjectures/Collatz/ResidueBlock0039Sharp.lean,
commit 69ebb18adef2ee38bd6e439526307c4350e56d0b (Apache-2.0).
Block constants and all eight interval certificates are specific to this theorem.
The accelerated step in the task originates from SatoriYoukai's
collatz-step-differences-lean4, CollatzUnconditional/FFDefs.lean,
commit d7c92086b8aefc05f5081b6751742bbba2d97c74.
-/

namespace CollatzBlock0128

def step (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.1 = 1 then s
  else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

def runTail : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, x, e, u => (x, e, u)
  | k + 1, x, e, u =>
    if Nat.beq x 1 then (1, e, u)
    else if Nat.beq (x % 2) 0 then runTail k (x / 2) (e + 1) u
    else runTail k ((3 * x + 1) / 2) (e + 1) (u + 1)

private theorem iter_step (f : Nat × Nat × Nat → Nat × Nat × Nat) (k : Nat) (s : Nat × Nat × Nat) :
    Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ y => f y) (k + 1) =
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (f s) (fun _ y => f y) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ y => f y) (k + 1)) =
           f (Nat.rec (motive := fun _ => Nat × Nat × Nat) (f s) (fun _ y => f y) k)
    rw [ih]

private theorem iter_one (f : Nat × Nat × Nat → Nat × Nat × Nat) (hf : ∀ s, f s = step s) (k e u : Nat) :
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (1, e, u) (fun _ y => f y) k = (1, e, u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (Nat.rec (motive := fun _ => Nat × Nat × Nat) (1, e, u) (fun _ y => f y) k) = (1, e, u)
    rw [ih, hf]
    rfl

private theorem iter_eq_runTail (f : Nat × Nat × Nat → Nat × Nat × Nat) (hf : ∀ s, f s = step s) (k x e u : Nat) :
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (x, e, u) (fun _ y => f y) k =
    runTail k x e u := by
  induction k generalizing x e u with
  | zero => rfl
  | succ k ih =>
    rw [iter_step]
    unfold runTail
    by_cases h1 : x = 1
    · subst h1
      have hst : f (1, e, u) = (1, e, u) := by rw [hf]; rfl
      rw [hst]
      simpa using iter_one f hf k e u
    · have hb1 : Nat.beq x 1 = false := by
        cases h : Nat.beq x 1
        · rfl
        · exact False.elim (h1 (Nat.eq_of_beq_eq_true h))
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : x % 2 = 0
      · have hst : f (x, e, u) = (x / 2, e + 1, u) := by
          rw [hf]; unfold step; simp [h1, h2]
        have hb2 : Nat.beq (x % 2) 0 = true := by simp [h2]
        rw [hst, hb2]
        simpa using ih (x / 2) (e + 1) u
      · have hst : f (x, e, u) = ((3 * x + 1) / 2, e + 1, u + 1) := by
          rw [hf]; unfold step; simp [h1, h2]
        have hb2 : Nat.beq (x % 2) 0 = false := by
          cases h : Nat.beq (x % 2) 0
          · rfl
          · exact False.elim (h2 (Nat.eq_of_beq_eq_true h))
        rw [hst, hb2]
        simpa using ih ((3 * x + 1) / 2) (e + 1) (u + 1)

def affIter : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, a, b, u => (a, b, u)
  | d + 1, a, b, u =>
    if Nat.beq (b % 2) 0 then affIter d a (b / 2) u
    else affIter d (3 * a) ((3 * b + 1) / 2) (u + 1)

private theorem runTail_affIter (d k q a b e u : Nat) (hq : 1 ≤ q) (ha : 1 ≤ a) :
    runTail (k + d) (2 ^ d * (a * q) + b) e u =
    let p := affIter d a b 0
    runTail k (p.1 * q + p.2.1) (e + d) (u + p.2.2) := by
  induction d generalizing a b e u with
  | zero =>
    simp [affIter]
  | succ d ih =>
    have hgt1 : 2 ^ (d + 1) * (a * q) + b ≠ 1 := by
      have h2p : 2 ≤ 2 ^ (d + 1) := by
        have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        omega
      have haq : 1 ≤ a * q := Nat.mul_pos ha hq
      have hmul : 2 ≤ 2 ^ (d + 1) * (a * q) := by
        calc 2 = 2 * 1 := by omega
          _ ≤ 2 ^ (d + 1) * (a * q) := Nat.mul_le_mul h2p haq
      omega
    have hb1 : Nat.beq (2 ^ (d + 1) * (a * q) + b) 1 = false := by
      cases h : Nat.beq (2 ^ (d + 1) * (a * q) + b) 1
      · rfl
      · exact False.elim (hgt1 (Nat.eq_of_beq_eq_true h))
    have hkd : k + (d + 1) = (k + d) + 1 := by omega
    rw [hkd]
    conv => lhs; unfold runTail
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : (2 ^ (d + 1) * (a * q) + b) % 2 = b % 2 := by
      rw [hpow, Nat.mul_assoc, Nat.mul_add_mod]
    rw [hmod]
    unfold affIter
    by_cases hev : b % 2 = 0
    · have hbev : Nat.beq (b % 2) 0 = true := by simp [hev]
      simp only [hbev, ↓reduceIte]
      have hdiv : (2 ^ (d + 1) * (a * q) + b) / 2 = 2 ^ d * (a * q) + b / 2 := by
        rw [hpow, Nat.mul_assoc, Nat.mul_add_div (by omega)]
      rw [hdiv]
      have hrec := ih a (b / 2) (e + 1) u ha
      simp only [Nat.add_assoc, Nat.add_comm 1 d] at hrec ⊢
      exact hrec
    · have hbev : Nat.beq (b % 2) 0 = false := by
        cases h : Nat.beq (b % 2) 0
        · rfl
        · exact False.elim (hev (Nat.eq_of_beq_eq_true h))
      simp only [hbev, Bool.false_eq_true, ↓reduceIte]
      have hdiv : (3 * (2 ^ (d + 1) * (a * q) + b) + 1) / 2 = 2 ^ d * (3 * a * q) + (3 * b + 1) / 2 := by
        rw [hpow]
        have heq : 3 * (2 * 2 ^ d * (a * q) + b) + 1 = 2 * (2 ^ d * (3 * a * q)) + (3 * b + 1) := by
          have : 3 * (2 * 2 ^ d * (a * q)) = 2 * (2 ^ d * (3 * a * q)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm 3 2, Nat.mul_assoc, Nat.mul_left_comm (2 ^ d) 3]
          omega
        rw [heq, Nat.mul_add_div (by omega)]
      rw [hdiv]
      have hrec := ih (3 * a) ((3 * b + 1) / 2) (e + 1) (u + 1) (by omega)
      have hshift : ∀ n a0 b0 u0, affIter n a0 b0 (u0 + 1) =
          let p := affIter n a0 b0 u0; (p.1, p.2.1, p.2.2 + 1) := by
        intro n
        induction n with
        | zero => intro a0 b0 u0; rfl
        | succ n ihn =>
          intro a0 b0 u0
          unfold affIter
          split
          · exact ihn a0 (b0 / 2) u0
          · exact ihn (3 * a0) ((3 * b0 + 1) / 2) (u0 + 1)
      rw [hshift]
      dsimp only at hrec ⊢
      have he1 : e + 1 + d = e + (d + 1) := by omega
      have hu1 : u + 1 + (affIter d (3 * a) ((3 * b + 1) / 2) 0).2.2 =
                 u + ((affIter d (3 * a) ((3 * b + 1) / 2) 0).2.2 + 1) := by omega
      rw [he1, hu1] at hrec
      exact hrec

def tbl16 (r : Nat) : Nat × Nat × Nat :=
  (if Nat.blt r 8 then (if Nat.blt r 4 then (if Nat.blt r 2 then (if Nat.blt r 1 then (1, 0, 0) else (9, 1, 2)) else (if Nat.blt r 3 then (9, 2, 2) else (9, 2, 2))) else (if Nat.blt r 6 then (if Nat.blt r 5 then (3, 1, 1) else (3, 1, 1)) else (if Nat.blt r 7 then (9, 4, 2) else (27, 13, 3)))) else (if Nat.blt r 12 then (if Nat.blt r 10 then (if Nat.blt r 9 then (3, 2, 1) else (27, 17, 3)) else (if Nat.blt r 11 then (3, 2, 1) else (27, 20, 3))) else (if Nat.blt r 14 then (if Nat.blt r 13 then (9, 8, 2) else (9, 8, 2)) else (if Nat.blt r 15 then (27, 26, 3) else (81, 80, 4)))))

def eqTriple : Nat × Nat × Nat → Nat × Nat × Nat → Bool
  | (a1, b1, u1), (a2, b2, u2) => Nat.beq a1 a2 && Nat.beq b1 b2 && Nat.beq u1 u2

def checkTblTree : Nat → Nat → Bool
  | 0, r => eqTriple (tbl16 r) (affIter 4 1 r 0)
  | d + 1, lo => checkTblTree d lo && checkTblTree d (lo + 2 ^ d)

private theorem checkTbl16_ok : checkTblTree 4 0 = true := rfl

private theorem tbl16_eq (r : Nat) (hr : r < 16) : tbl16 r = affIter 4 1 r 0 := by
  have aux : ∀ d lo, checkTblTree d lo = true → ∀ i, lo ≤ i → i < lo + 2 ^ d →
      eqTriple (tbl16 i) (affIter 4 1 i 0) = true := by
    intro d
    induction d with
    | zero =>
      intro lo h i h1 h2
      have : i = lo := by omega
      subst this; exact h
    | succ d ih =>
      intro lo h i h1 h2
      simp only [checkTblTree, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
      by_cases hlt : i < lo + 2 ^ d
      · exact ih lo h.1 i h1 hlt
      · exact ih (lo + 2 ^ d) h.2 i (by omega) (by omega)
  have h := aux 4 0 checkTbl16_ok r (Nat.zero_le r) hr
  rcases hp : tbl16 r with ⟨a1, b1, u1⟩
  rcases hq : affIter 4 1 r 0 with ⟨a2, b2, u2⟩
  rw [hp, hq] at h
  simp only [eqTriple, Bool.and_eq_true] at h
  have ha := Nat.eq_of_beq_eq_true h.1.1
  have hb := Nat.eq_of_beq_eq_true h.1.2
  have hu := Nat.eq_of_beq_eq_true h.2
  subst ha; subst hb; subst hu; rfl

def smallTbl (x : Nat) : Nat × Nat :=
  (if Nat.blt x 16 then (if Nat.blt x 8 then (if Nat.blt x 4 then (if Nat.blt x 2 then (if Nat.blt x 1 then (0, 0) else (0, 0)) else (if Nat.blt x 3 then (1, 0) else (5, 2))) else (if Nat.blt x 6 then (if Nat.blt x 5 then (2, 0) else (4, 1)) else (if Nat.blt x 7 then (6, 2) else (11, 5)))) else (if Nat.blt x 12 then (if Nat.blt x 10 then (if Nat.blt x 9 then (3, 0) else (13, 6)) else (if Nat.blt x 11 then (5, 1) else (10, 4))) else (if Nat.blt x 14 then (if Nat.blt x 13 then (7, 2) else (7, 2)) else (if Nat.blt x 15 then (12, 5) else (12, 5))))) else (if Nat.blt x 24 then (if Nat.blt x 20 then (if Nat.blt x 18 then (if Nat.blt x 17 then (4, 0) else (9, 3)) else (if Nat.blt x 19 then (14, 6) else (14, 6))) else (if Nat.blt x 22 then (if Nat.blt x 21 then (6, 1) else (6, 1)) else (if Nat.blt x 23 then (11, 4) else (11, 4)))) else (if Nat.blt x 28 then (if Nat.blt x 26 then (if Nat.blt x 25 then (8, 2) else (16, 7)) else (if Nat.blt x 27 then (8, 2) else (70, 41))) else (if Nat.blt x 30 then (if Nat.blt x 29 then (13, 5) else (13, 5)) else (if Nat.blt x 31 then (13, 5) else (67, 39))))))

def eqSmall (x : Nat) : Nat × Nat × Nat → Nat × Nat → Bool
  | (rx, re, ru), (se, su) => Nat.beq x 0 || (Nat.beq rx 1 && Nat.beq re se && Nat.beq ru su)

def checkSmallTree : Nat → Nat → Bool
  | 0, x => eqSmall x (runTail 75 x 0 0) (smallTbl x)
  | d + 1, lo => checkSmallTree d lo && checkSmallTree d (lo + 2 ^ d)

private theorem checkSmall_ok : checkSmallTree 5 0 = true := rfl

private theorem runTail_add_shift (k x e u : Nat) :
    runTail k x e u =
    let r := runTail k x 0 0
    (r.1, e + r.2.1, u + r.2.2) := by
  induction k generalizing x e u with
  | zero => simp [runTail]
  | succ k ih =>
    unfold runTail
    by_cases h1 : x = 1
    · subst h1; simp
    · have hb1 : Nat.beq x 1 = false := by
        cases h : Nat.beq x 1
        · rfl
        · exact False.elim (h1 (Nat.eq_of_beq_eq_true h))
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : x % 2 = 0
      · have hb2 : Nat.beq (x % 2) 0 = true := by simp [h2]
        simp only [hb2, ↓reduceIte]
        rw [ih (x / 2) (e + 1) u, ih (x / 2) 1 0]
        simp [Nat.add_assoc]
      · have hb2 : Nat.beq (x % 2) 0 = false := by
          cases h : Nat.beq (x % 2) 0
          · rfl
          · exact False.elim (h2 (Nat.eq_of_beq_eq_true h))
        simp only [hb2, Bool.false_eq_true, ↓reduceIte]
        rw [ih ((3 * x + 1) / 2) (e + 1) (u + 1), ih ((3 * x + 1) / 2) 1 1]
        simp [Nat.add_assoc]

private theorem runTail_freeze (k d x e u e0 u0 : Nat) (h : runTail k x e u = (1, e0, u0)) :
    runTail (k + d) x e u = (1, e0, u0) := by
  induction k generalizing x e u with
  | zero =>
    simp [runTail] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    induction d with
    | zero => rfl
    | succ d ihd =>
      simp [runTail]
  | succ k ih =>
    have hkd : k + 1 + d = (k + d) + 1 := by omega
    rw [hkd]
    unfold runTail at h ⊢
    split at h
    · rename_i hb1
      simp [hb1, h]
    · rename_i hb1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hb2
        simp only [hb2, ↓reduceIte]
        exact ih _ _ _ h
      · rename_i hb2
        simp only [hb2, Bool.false_eq_true, ↓reduceIte]
        exact ih _ _ _ h

private theorem smallTbl_spec (x k e u : Nat) (hx1 : 1 ≤ x) (hx2 : x < 32) (hk : 75 ≤ k) :
    runTail k x e u = (1, e + (smallTbl x).1, u + (smallTbl x).2) := by
  have aux : ∀ d lo, checkSmallTree d lo = true → ∀ i, lo ≤ i → i < lo + 2 ^ d →
      eqSmall i (runTail 75 i 0 0) (smallTbl i) = true := by
    intro d
    induction d with
    | zero =>
      intro lo h i h1 h2
      have : i = lo := by omega
      subst this; exact h
    | succ d ih =>
      intro lo h i h1 h2
      simp only [checkSmallTree, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
      by_cases hlt : i < lo + 2 ^ d
      · exact ih lo h.1 i h1 hlt
      · exact ih (lo + 2 ^ d) h.2 i (by omega) (by omega)
  have h := aux 5 0 checkSmall_ok x (Nat.zero_le x) hx2
  rcases hr : runTail 75 x 0 0 with ⟨rx, re, ru⟩
  rcases hs : smallTbl x with ⟨se, su⟩
  rw [hr, hs] at h
  have hnz : Nat.beq x 0 = false := by
    cases hz : Nat.beq x 0
    · rfl
    · have : x = 0 := Nat.eq_of_beq_eq_true hz; omega
  simp only [eqSmall, hnz, Bool.false_or, Bool.and_eq_true] at h
  have hrx := Nat.eq_of_beq_eq_true h.1.1
  have hre := Nat.eq_of_beq_eq_true h.1.2
  have hru := Nat.eq_of_beq_eq_true h.2
  subst hrx; subst hre; subst hru
  have hk' : k = 75 + (k - 75) := by omega
  rw [hk', runTail_add_shift, runTail_freeze 75 (k - 75) x 0 0 re ru hr]

def runFast4 : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, k, x, e, u => runTail k x e u
  | gas + 1, k, x, e, u =>
    if Nat.blt x 32 then
      if Nat.ble 75 k && Nat.ble 1 x then
        match smallTbl x with
        | (de, du) => (1, e + de, u + du)
      else runTail k x e u
    else if Nat.ble 4 k then
      match tbl16 (x % 16) with
      | (a, b, du) => runFast4 gas (k - 4) (a * (x / 16) + b) (e + 4) (u + du)
    else runTail k x e u

private theorem runFast4_eq_runTail (gas k x e u : Nat) :
    runFast4 gas k x e u = runTail k x e u := by
  induction gas generalizing k x e u with
  | zero => rfl
  | succ gas ih =>
    unfold runFast4
    by_cases hlt : x < 32
    · have hblt : Nat.blt x 32 = true := Nat.blt_eq.mpr hlt
      simp only [hblt, ↓reduceIte]
      by_cases hcond : 75 ≤ k ∧ 1 ≤ x
      · have h1 : Nat.ble 75 k = true := Nat.ble_eq.mpr hcond.1
        have h2 : Nat.ble 1 x = true := Nat.ble_eq.mpr hcond.2
        simp only [h1, h2, Bool.and_self, ↓reduceIte]
        have hs := smallTbl_spec x k e u hcond.2 hlt hcond.1
        rcases hst : smallTbl x with ⟨de, du⟩
        rw [hst] at hs
        exact hs.symm
      · have hbf : (Nat.ble 75 k && Nat.ble 1 x) = false := by
          cases h1 : Nat.ble 75 k <;> cases h2 : Nat.ble 1 x <;> simp_all [Nat.ble_eq]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    · have hblt : Nat.blt x 32 = false := by
        cases h : Nat.blt x 32
        · rfl
        · exact False.elim (hlt (Nat.blt_eq.mp h))
      simp only [hblt, Bool.false_eq_true, ↓reduceIte]
      by_cases hk4 : 4 ≤ k
      · have hbk : Nat.ble 4 k = true := Nat.ble_eq.mpr hk4
        simp only [hbk, ↓reduceIte]
        have hrem : x % 16 < 16 := Nat.mod_lt x (by omega)
        have hq : 1 ≤ x / 16 := by omega
        have hdecomp : 2 ^ 4 * (1 * (x / 16)) + x % 16 = x := by
          have : 16 * (x / 16) + x % 16 = x := Nat.div_add_mod x 16
          omega
        have hk' : (k - 4) + 4 = k := by omega
        have haff := runTail_affIter 4 (k - 4) (x / 16) 1 (x % 16) e u hq (by omega)
        rw [hk', hdecomp, ← tbl16_eq (x % 16) hrem] at haff
        rcases htb : tbl16 (x % 16) with ⟨a, b, du⟩
        rw [htb] at haff
        dsimp only at haff
        rw [ih, ← haff]
      · have hbk : Nat.ble 4 k = false := by
          cases h : Nat.ble 4 k
          · rfl
          · exact False.elim (hk4 (Nat.ble_eq.mp h))
        simp only [hbk, Bool.false_eq_true, ↓reduceIte]

def cLHS : Nat := 2450048042032701346500922200181489312085821927765333890
def cRHS : Nat := 3064991081731777716716694054300618367237478244367204352

private theorem cLHS_eq : cLHS = 3 ^ 102 * 528210 := rfl
private theorem cRHS_eq : cRHS = 2 ^ 181 := rfl

/- Split the power in the certificate into two factors.  Each factor is at
most 2^129 on this finite interval, independently of the arithmetic model.
The following identity is valid for every natural exponent. -/
private theorem two_pow_split (e : Nat) :
    (2 : Nat) ^ (e / 2) * 2 ^ (e - e / 2) = 2 ^ e := by
  rw [← Nat.pow_add]
  have h : e / 2 + (e - e / 2) = e := by omega
  rw [h]

def checkTriple (n : Nat) : Nat × Nat × Nat → Bool
  | (x, e, u) => Nat.beq x 1 && Nat.ble e 257 && Nat.ble ((2 ^ (e / 2) * 2 ^ (e - e / 2)) * cLHS) (cRHS * (3 ^ u * n))

def checkOne (n : Nat) : Bool :=
  checkTriple n (runFast4 80 500 n 0 0)

def checkTree : Nat → Nat → Bool
  | 0, lo => checkOne lo
  | d + 1, lo => checkTree d lo && checkTree d (lo + 2 ^ d)

private theorem checkTree_sound (d lo : Nat) (h : checkTree d lo = true) :
    ∀ n, lo ≤ n → n < lo + 2 ^ d → checkOne n = true := by
  induction d generalizing lo with
  | zero =>
    intro n h1 h2
    have hn : n = lo := by omega
    subst hn
    exact h
  | succ d ih =>
    simp only [checkTree, Bool.and_eq_true] at h
    intro n h1 h2
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
    by_cases hlt : n < lo + 2 ^ d
    · exact ih lo h.1 n h1 hlt
    · exact ih (lo + 2 ^ d) h.2 n (by omega) (by omega)

private theorem check_pt1 : runFast4 80 500 528210 0 0 = (1, 181, 102) := rfl
private theorem check_pt2 : (runFast4 80 500 525543 0 0).2.1 = 257 := rfl
set_option maxHeartbeats 2000000 in
private theorem check_0 : checkTree 9 524289 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem check_1 : checkTree 9 524801 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem check_2 : checkTree 9 525313 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem check_3 : checkTree 9 525825 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem check_4 : checkTree 9 526337 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem check_5 : checkTree 9 526849 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem check_6 : checkTree 9 527361 = true := rfl
set_option maxHeartbeats 2000000 in
private theorem check_7 : checkTree 9 527873 = true := rfl

private theorem check_all (n : Nat) (hlo : 524289 ≤ n) (hhi : n ≤ 528384) : checkOne n = true := by
  by_cases h0 : n < 524801
  · exact checkTree_sound 9 524289 check_0 n hlo h0
  · by_cases h1 : n < 525313
    · exact checkTree_sound 9 524801 check_1 n (by omega) h1
    · by_cases h2 : n < 525825
      · exact checkTree_sound 9 525313 check_2 n (by omega) h2
      · by_cases h3 : n < 526337
        · exact checkTree_sound 9 525825 check_3 n (by omega) h3
        · by_cases h4 : n < 526849
          · exact checkTree_sound 9 526337 check_4 n (by omega) h4
          · by_cases h5 : n < 527361
            · exact checkTree_sound 9 526849 check_5 n (by omega) h5
            · by_cases h6 : n < 527873
              · exact checkTree_sound 9 527361 check_6 n (by omega) h6
              · exact checkTree_sound 9 527873 check_7 n (by omega) (by omega)

end CollatzBlock0128

theorem Conjectures.Collatz.ResidueBlock0128Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 528210 = (1, 181, 102) ∧ (run 525543).2.1 = 257 ∧
        (∀ n : Nat, 524289 ≤ n → n ≤ 528384 → (run n).1 = 1 ∧ (run n).2.1 ≤ 257 ∧ 2 ^ (run n).2.1 * (3 ^ 102 * 528210) ≤ 2 ^ 181 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  have hrun : ∀ n, run n = CollatzBlock0128.runFast4 80 500 n 0 0 := fun n =>
    (CollatzBlock0128.iter_eq_runTail step (fun _ => rfl) 500 n 0 0).trans (CollatzBlock0128.runFast4_eq_runTail 80 500 n 0 0).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun]; exact CollatzBlock0128.check_pt1
  · rw [hrun]; exact CollatzBlock0128.check_pt2
  · intro n hlo hhi
    have hok := CollatzBlock0128.check_all n hlo hhi
    rw [hrun]
    unfold CollatzBlock0128.checkOne at hok
    rcases hr : CollatzBlock0128.runFast4 80 500 n 0 0 with ⟨x, e, u⟩
    rw [hr] at hok
    simp only [CollatzBlock0128.checkTriple, CollatzBlock0128.two_pow_split, CollatzBlock0128.cLHS_eq, CollatzBlock0128.cRHS_eq, Bool.and_eq_true] at hok
    exact ⟨Nat.eq_of_beq_eq_true hok.1.1, Nat.le_of_ble_eq_true hok.1.2, Nat.le_of_ble_eq_true hok.2⟩
