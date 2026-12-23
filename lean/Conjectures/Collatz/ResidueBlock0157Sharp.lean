-- Ported from SatoriYoukai/collatz-step-differences-lean4 (Apache 2.0 License).
-- Reusable kernel-checked verifier for Collatz block extrema, instantiated for block 157.
namespace CollatzBlockShared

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

theorem iter_step (f : Nat × Nat × Nat → Nat × Nat × Nat) (k : Nat) (s : Nat × Nat × Nat) :
    Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ y => f y) (k + 1) =
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (f s) (fun _ y => f y) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ y => f y) (k + 1)) =
           f (Nat.rec (motive := fun _ => Nat × Nat × Nat) (f s) (fun _ y => f y) k)
    rw [ih]

theorem iter_one (f : Nat × Nat × Nat → Nat × Nat × Nat) (hf : ∀ s, f s = step s) (k e u : Nat) :
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (1, e, u) (fun _ y => f y) k = (1, e, u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (Nat.rec (motive := fun _ => Nat × Nat × Nat) (1, e, u) (fun _ y => f y) k) = (1, e, u)
    rw [ih, hf]
    rfl

theorem iter_eq_runTail (f : Nat × Nat × Nat → Nat × Nat × Nat) (hf : ∀ s, f s = step s) (k x e u : Nat) :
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

theorem runTail_affIter (d k q a b e u : Nat) (hq : 1 ≤ q) (ha : 1 ≤ a) :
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

theorem checkTbl16_ok : checkTblTree 4 0 = true := rfl

theorem tbl16_eq (r : Nat) (hr : r < 16) : tbl16 r = affIter 4 1 r 0 := by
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

theorem checkSmall_ok : checkSmallTree 5 0 = true := rfl

theorem runTail_add_shift (k x e u : Nat) :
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

theorem runTail_freeze (k d x e u e0 u0 : Nat) (h : runTail k x e u = (1, e0, u0)) :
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

theorem smallTbl_spec (x k e u : Nat) (hx1 : 1 ≤ x) (hx2 : x < 32) (hk : 75 ≤ k) :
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

theorem runFast4_eq_runTail (gas k x e u : Nat) :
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

def checkTripleP (maxE cLHS cRHS n : Nat) : Nat × Nat × Nat → Bool
  | (x, e, u) => Nat.beq x 1 && Nat.ble e maxE && Nat.ble (2 ^ e * cLHS) (cRHS * (3 ^ u * n))

def checkOneP (maxE cLHS cRHS n : Nat) : Bool :=
  checkTripleP maxE cLHS cRHS n (runFast4 100 500 n 0 0)

def checkTreeP (maxE cLHS cRHS : Nat) : Nat → Nat → Bool
  | 0, lo => checkOneP maxE cLHS cRHS lo
  | d + 1, lo => checkTreeP maxE cLHS cRHS d lo && checkTreeP maxE cLHS cRHS d (lo + 2 ^ d)

theorem checkTreeP_sound (maxE cLHS cRHS d lo : Nat) (h : checkTreeP maxE cLHS cRHS d lo = true) :
    ∀ n, lo ≤ n → n < lo + 2 ^ d → checkOneP maxE cLHS cRHS n = true := by
  induction d generalizing lo with
  | zero =>
    intro n h1 h2
    have hn : n = lo := by omega
    subst hn
    exact h
  | succ d ih =>
    simp only [checkTreeP, Bool.and_eq_true] at h
    intro n h1 h2
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
    by_cases hlt : n < lo + 2 ^ d
    · exact ih lo h.1 n h1 hlt
    · exact ih (lo + 2 ^ d) h.2 n (by omega) (by omega)

theorem combine1 (maxE cLHS cRHS d lo : Nat)
    (h1 : checkTreeP maxE cLHS cRHS d lo = true)
    (h2 : checkTreeP maxE cLHS cRHS d (lo + 2 ^ d) = true) :
    checkTreeP maxE cLHS cRHS (d + 1) lo = true := by
  change (checkTreeP maxE cLHS cRHS d lo && checkTreeP maxE cLHS cRHS d (lo + 2 ^ d)) = true
  rw [h1, h2]; rfl

theorem combine8_6 (maxE cLHS cRHS lo : Nat)
    (h0 : checkTreeP maxE cLHS cRHS 6 lo = true)
    (h1 : checkTreeP maxE cLHS cRHS 6 (lo + 64) = true)
    (h2 : checkTreeP maxE cLHS cRHS 6 (lo + 128) = true)
    (h3 : checkTreeP maxE cLHS cRHS 6 (lo + 192) = true)
    (h4 : checkTreeP maxE cLHS cRHS 6 (lo + 256) = true)
    (h5 : checkTreeP maxE cLHS cRHS 6 (lo + 320) = true)
    (h6 : checkTreeP maxE cLHS cRHS 6 (lo + 384) = true)
    (h7 : checkTreeP maxE cLHS cRHS 6 (lo + 448) = true) :
    checkTreeP maxE cLHS cRHS 9 lo = true := by
  have a0 := combine1 maxE cLHS cRHS 6 lo h0 h1
  have a1 := combine1 maxE cLHS cRHS 6 (lo + 128) h2 (by rw [Nat.add_assoc]; exact h3)
  have a2 := combine1 maxE cLHS cRHS 6 (lo + 256) h4 (by rw [Nat.add_assoc]; exact h5)
  have a3 := combine1 maxE cLHS cRHS 6 (lo + 384) h6 (by rw [Nat.add_assoc]; exact h7)
  have b0 := combine1 maxE cLHS cRHS 7 lo a0 a1
  have b1 := combine1 maxE cLHS cRHS 7 (lo + 256) a2 (by rw [Nat.add_assoc]; exact a3)
  exact combine1 maxE cLHS cRHS 8 lo b0 b1

theorem prove_block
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
    (h0 : checkTreeP maxE cLHS cRHS 9 lo = true)
    (h1 : checkTreeP maxE cLHS cRHS 9 (lo + 512) = true)
    (h2 : checkTreeP maxE cLHS cRHS 9 (lo + 1024) = true)
    (h3 : checkTreeP maxE cLHS cRHS 9 (lo + 1536) = true)
    (h4 : checkTreeP maxE cLHS cRHS 9 (lo + 2048) = true)
    (h5 : checkTreeP maxE cLHS cRHS 9 (lo + 2560) = true)
    (h6 : checkTreeP maxE cLHS cRHS 9 (lo + 3072) = true)
    (h7 : checkTreeP maxE cLHS cRHS 9 (lo + 3584) = true) :
    runFn pt1 = (1, e1, u1) ∧ (runFn pt2).2.1 = maxE ∧
    (∀ n : Nat, lo ≤ n → n ≤ hi → (runFn n).1 = 1 ∧ (runFn n).2.1 ≤ maxE ∧ 2 ^ (runFn n).2.1 * (3 ^ u1 * pt1) ≤ 2 ^ e1 * (3 ^ (runFn n).2.2 * n)) := by
  have hrun : ∀ n, runFn n = runFast4 100 500 n 0 0 := fun n =>
    (hrunDef n).trans ((iter_eq_runTail stepFn hstep 500 n 0 0).trans (runFast4_eq_runTail 100 500 n 0 0).symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun]; exact hpt1
  · rw [hrun]; exact hpt2
  · intro n hlo hnhi
    have hok : checkOneP maxE cLHS cRHS n = true := by
      by_cases c0 : n < lo + 512
      · exact checkTreeP_sound maxE cLHS cRHS 9 lo h0 n hlo c0
      · by_cases c1 : n < lo + 1024
        · exact checkTreeP_sound maxE cLHS cRHS 9 (lo + 512) h1 n (by omega) c1
        · by_cases c2 : n < lo + 1536
          · exact checkTreeP_sound maxE cLHS cRHS 9 (lo + 1024) h2 n (by omega) c2
          · by_cases c3 : n < lo + 2048
            · exact checkTreeP_sound maxE cLHS cRHS 9 (lo + 1536) h3 n (by omega) c3
            · by_cases c4 : n < lo + 2560
              · exact checkTreeP_sound maxE cLHS cRHS 9 (lo + 2048) h4 n (by omega) c4
              · by_cases c5 : n < lo + 3072
                · exact checkTreeP_sound maxE cLHS cRHS 9 (lo + 2560) h5 n (by omega) c5
                · by_cases c6 : n < lo + 3584
                  · exact checkTreeP_sound maxE cLHS cRHS 9 (lo + 3072) h6 n (by omega) c6
                  · exact checkTreeP_sound maxE cLHS cRHS 9 (lo + 3584) h7 n (by omega) (by omega)
    rw [hrun]
    unfold checkOneP at hok
    rcases hr : runFast4 100 500 n 0 0 with ⟨x, e, u⟩
    rw [hr] at hok
    simp only [checkTripleP, hLHS, hRHS, Bool.and_eq_true] at hok
    exact ⟨Nat.eq_of_beq_eq_true hok.1.1, Nat.le_of_ble_eq_true hok.1.2, Nat.le_of_ble_eq_true hok.2⟩

end CollatzBlockShared

namespace CollatzBlock0157
open CollatzBlockShared

def cLHS : Nat := 285173339133444749344728664696373345010215739
def cRHS : Nat := 356811923176489970264571492362373784095686656

private theorem c00 : checkTreeP 205 cLHS cRHS 6 643073 = true := rfl
private theorem c01 : checkTreeP 205 cLHS cRHS 6 (643073 + 64) = true := rfl
private theorem c02 : checkTreeP 205 cLHS cRHS 6 (643073 + 128) = true := rfl
private theorem c03 : checkTreeP 205 cLHS cRHS 6 (643073 + 192) = true := rfl
private theorem c04 : checkTreeP 205 cLHS cRHS 6 (643073 + 256) = true := rfl
private theorem c05 : checkTreeP 205 cLHS cRHS 6 (643073 + 320) = true := rfl
private theorem c06 : checkTreeP 205 cLHS cRHS 6 (643073 + 384) = true := rfl
private theorem c07 : checkTreeP 205 cLHS cRHS 6 (643073 + 448) = true := rfl
private theorem chk0 : checkTreeP 205 cLHS cRHS 9 643073 = true :=
  combine8_6 205 cLHS cRHS 643073 c00 c01 c02 c03 c04 c05 c06 c07
private theorem c10 : checkTreeP 205 cLHS cRHS 6 643585 = true := rfl
private theorem c11 : checkTreeP 205 cLHS cRHS 6 (643585 + 64) = true := rfl
private theorem c12 : checkTreeP 205 cLHS cRHS 6 (643585 + 128) = true := rfl
private theorem c13 : checkTreeP 205 cLHS cRHS 6 (643585 + 192) = true := rfl
private theorem c14 : checkTreeP 205 cLHS cRHS 6 (643585 + 256) = true := rfl
private theorem c15 : checkTreeP 205 cLHS cRHS 6 (643585 + 320) = true := rfl
private theorem c16 : checkTreeP 205 cLHS cRHS 6 (643585 + 384) = true := rfl
private theorem c17 : checkTreeP 205 cLHS cRHS 6 (643585 + 448) = true := rfl
private theorem chk1 : checkTreeP 205 cLHS cRHS 9 643585 = true :=
  combine8_6 205 cLHS cRHS 643585 c10 c11 c12 c13 c14 c15 c16 c17
private theorem c20 : checkTreeP 205 cLHS cRHS 6 644097 = true := rfl
private theorem c21 : checkTreeP 205 cLHS cRHS 6 (644097 + 64) = true := rfl
private theorem c22 : checkTreeP 205 cLHS cRHS 6 (644097 + 128) = true := rfl
private theorem c23 : checkTreeP 205 cLHS cRHS 6 (644097 + 192) = true := rfl
private theorem c24 : checkTreeP 205 cLHS cRHS 6 (644097 + 256) = true := rfl
private theorem c25 : checkTreeP 205 cLHS cRHS 6 (644097 + 320) = true := rfl
private theorem c26 : checkTreeP 205 cLHS cRHS 6 (644097 + 384) = true := rfl
private theorem c27 : checkTreeP 205 cLHS cRHS 6 (644097 + 448) = true := rfl
private theorem chk2 : checkTreeP 205 cLHS cRHS 9 644097 = true :=
  combine8_6 205 cLHS cRHS 644097 c20 c21 c22 c23 c24 c25 c26 c27
private theorem c30 : checkTreeP 205 cLHS cRHS 6 644609 = true := rfl
private theorem c31 : checkTreeP 205 cLHS cRHS 6 (644609 + 64) = true := rfl
private theorem c32 : checkTreeP 205 cLHS cRHS 6 (644609 + 128) = true := rfl
private theorem c33 : checkTreeP 205 cLHS cRHS 6 (644609 + 192) = true := rfl
private theorem c34 : checkTreeP 205 cLHS cRHS 6 (644609 + 256) = true := rfl
private theorem c35 : checkTreeP 205 cLHS cRHS 6 (644609 + 320) = true := rfl
private theorem c36 : checkTreeP 205 cLHS cRHS 6 (644609 + 384) = true := rfl
private theorem c37 : checkTreeP 205 cLHS cRHS 6 (644609 + 448) = true := rfl
private theorem chk3 : checkTreeP 205 cLHS cRHS 9 644609 = true :=
  combine8_6 205 cLHS cRHS 644609 c30 c31 c32 c33 c34 c35 c36 c37
private theorem c40 : checkTreeP 205 cLHS cRHS 6 645121 = true := rfl
private theorem c41 : checkTreeP 205 cLHS cRHS 6 (645121 + 64) = true := rfl
private theorem c42 : checkTreeP 205 cLHS cRHS 6 (645121 + 128) = true := rfl
private theorem c43 : checkTreeP 205 cLHS cRHS 6 (645121 + 192) = true := rfl
private theorem c44 : checkTreeP 205 cLHS cRHS 6 (645121 + 256) = true := rfl
private theorem c45 : checkTreeP 205 cLHS cRHS 6 (645121 + 320) = true := rfl
private theorem c46 : checkTreeP 205 cLHS cRHS 6 (645121 + 384) = true := rfl
private theorem c47 : checkTreeP 205 cLHS cRHS 6 (645121 + 448) = true := rfl
private theorem chk4 : checkTreeP 205 cLHS cRHS 9 645121 = true :=
  combine8_6 205 cLHS cRHS 645121 c40 c41 c42 c43 c44 c45 c46 c47
private theorem c50 : checkTreeP 205 cLHS cRHS 6 645633 = true := rfl
private theorem c51 : checkTreeP 205 cLHS cRHS 6 (645633 + 64) = true := rfl
private theorem c52 : checkTreeP 205 cLHS cRHS 6 (645633 + 128) = true := rfl
private theorem c53 : checkTreeP 205 cLHS cRHS 6 (645633 + 192) = true := rfl
private theorem c54 : checkTreeP 205 cLHS cRHS 6 (645633 + 256) = true := rfl
private theorem c55 : checkTreeP 205 cLHS cRHS 6 (645633 + 320) = true := rfl
private theorem c56 : checkTreeP 205 cLHS cRHS 6 (645633 + 384) = true := rfl
private theorem c57 : checkTreeP 205 cLHS cRHS 6 (645633 + 448) = true := rfl
private theorem chk5 : checkTreeP 205 cLHS cRHS 9 645633 = true :=
  combine8_6 205 cLHS cRHS 645633 c50 c51 c52 c53 c54 c55 c56 c57
private theorem c60 : checkTreeP 205 cLHS cRHS 6 646145 = true := rfl
private theorem c61 : checkTreeP 205 cLHS cRHS 6 (646145 + 64) = true := rfl
private theorem c62 : checkTreeP 205 cLHS cRHS 6 (646145 + 128) = true := rfl
private theorem c63 : checkTreeP 205 cLHS cRHS 6 (646145 + 192) = true := rfl
private theorem c64 : checkTreeP 205 cLHS cRHS 6 (646145 + 256) = true := rfl
private theorem c65 : checkTreeP 205 cLHS cRHS 6 (646145 + 320) = true := rfl
private theorem c66 : checkTreeP 205 cLHS cRHS 6 (646145 + 384) = true := rfl
private theorem c67 : checkTreeP 205 cLHS cRHS 6 (646145 + 448) = true := rfl
private theorem chk6 : checkTreeP 205 cLHS cRHS 9 646145 = true :=
  combine8_6 205 cLHS cRHS 646145 c60 c61 c62 c63 c64 c65 c66 c67
private theorem c70 : checkTreeP 205 cLHS cRHS 6 646657 = true := rfl
private theorem c71 : checkTreeP 205 cLHS cRHS 6 (646657 + 64) = true := rfl
private theorem c72 : checkTreeP 205 cLHS cRHS 6 (646657 + 128) = true := rfl
private theorem c73 : checkTreeP 205 cLHS cRHS 6 (646657 + 192) = true := rfl
private theorem c74 : checkTreeP 205 cLHS cRHS 6 (646657 + 256) = true := rfl
private theorem c75 : checkTreeP 205 cLHS cRHS 6 (646657 + 320) = true := rfl
private theorem c76 : checkTreeP 205 cLHS cRHS 6 (646657 + 384) = true := rfl
private theorem c77 : checkTreeP 205 cLHS cRHS 6 (646657 + 448) = true := rfl
private theorem chk7 : checkTreeP 205 cLHS cRHS 9 646657 = true :=
  combine8_6 205 cLHS cRHS 646657 c70 c71 c72 c73 c74 c75 c76 c77

end CollatzBlock0157

theorem Conjectures.Collatz.ResidueBlock0157Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 643113 = (1, 148, 81) ∧ (run 646153).2.1 = 205 ∧
        (∀ n : Nat, 643073 ≤ n → n ≤ 647168 → (run n).1 = 1 ∧ (run n).2.1 ≤ 205 ∧ 2 ^ (run n).2.1 * (3 ^ 81 * 643113) ≤ 2 ^ 148 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  exact CollatzBlockShared.prove_block step run (fun _ => rfl) (fun _ => rfl) 643073 647168 643113 148 81 646153 205
    CollatzBlock0157.cLHS CollatzBlock0157.cRHS rfl rfl rfl rfl rfl
    CollatzBlock0157.chk0 CollatzBlock0157.chk1 CollatzBlock0157.chk2 CollatzBlock0157.chk3
    CollatzBlock0157.chk4 CollatzBlock0157.chk5 CollatzBlock0157.chk6 CollatzBlock0157.chk7
