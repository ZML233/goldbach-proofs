namespace TwoClocks0125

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
    rw [ih, hf]; rfl

private theorem iter_eq_runTail (f : Nat × Nat × Nat → Nat × Nat × Nat) (hf : ∀ s, f s = step s) (k x e u : Nat) :
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (x, e, u) (fun _ y => f y) k =
    runTail k x e u := by
  induction k generalizing x e u with
  | zero => rfl
  | succ k ih =>
    rw [iter_step]; unfold runTail
    by_cases h1 : x = 1
    · subst h1
      have hst : f (1, e, u) = (1, e, u) := by rw [hf]; rfl
      rw [hst]; simpa using iter_one f hf k e u
    · have hb1 : Nat.beq x 1 = false := by
        cases h : Nat.beq x 1
        · rfl
        · exact False.elim (h1 (Nat.eq_of_beq_eq_true h))
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : x % 2 = 0
      · have hst : f (x, e, u) = (x / 2, e + 1, u) := by rw [hf]; unfold step; simp [h1, h2]
        have hb2 : Nat.beq (x % 2) 0 = true := by simp [h2]
        rw [hst, hb2]; simpa using ih (x / 2) (e + 1) u
      · have hst : f (x, e, u) = ((3 * x + 1) / 2, e + 1, u + 1) := by rw [hf]; unfold step; simp [h1, h2]
        have hb2 : Nat.beq (x % 2) 0 = false := by
          cases h : Nat.beq (x % 2) 0
          · rfl
          · exact False.elim (h2 (Nat.eq_of_beq_eq_true h))
        rw [hst, hb2]; simpa using ih ((3 * x + 1) / 2) (e + 1) (u + 1)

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
  | zero => simp [affIter]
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
    rw [hkd]; conv => lhs; unfold runTail
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : (2 ^ (d + 1) * (a * q) + b) % 2 = b % 2 := by rw [hpow, Nat.mul_assoc, Nat.mul_add_mod]
    rw [hmod]; unfold affIter
    by_cases hev : b % 2 = 0
    · have hbev : Nat.beq (b % 2) 0 = true := by simp [hev]
      simp only [hbev, ↓reduceIte]
      have hdiv : (2 ^ (d + 1) * (a * q) + b) / 2 = 2 ^ d * (a * q) + b / 2 := by
        rw [hpow, Nat.mul_assoc, Nat.mul_add_div (by omega)]
      rw [hdiv]
      have hrec := ih a (b / 2) (e + 1) u ha
      simp only [Nat.add_assoc, Nat.add_comm 1 d] at hrec ⊢; exact hrec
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
      have hshift : ∀ n a0 b0 u0, affIter n a0 b0 (u0 + 1) = let p := affIter n a0 b0 u0; (p.1, p.2.1, p.2.2 + 1) := by
        intro n; induction n with
        | zero => intro a0 b0 u0; rfl
        | succ n ihn =>
          intro a0 b0 u0; unfold affIter; split
          · exact ihn a0 (b0 / 2) u0
          · exact ihn (3 * a0) ((3 * b0 + 1) / 2) (u0 + 1)
      rw [hshift]; dsimp only at hrec ⊢
      have he1 : e + 1 + d = e + (d + 1) := by omega
      have hu1 : u + 1 + (affIter d (3 * a) ((3 * b + 1) / 2) 0).2.2 = u + ((affIter d (3 * a) ((3 * b + 1) / 2) 0).2.2 + 1) := by omega
      rw [he1, hu1] at hrec; exact hrec

def tbl16 (r : Nat) : Nat × Nat × Nat := (if Nat.blt r 8 then (if Nat.blt r 4 then (if Nat.blt r 2 then (if Nat.blt r 1 then (1, 0, 0) else (9, 1, 2)) else (if Nat.blt r 3 then (9, 2, 2) else (9, 2, 2))) else (if Nat.blt r 6 then (if Nat.blt r 5 then (3, 1, 1) else (3, 1, 1)) else (if Nat.blt r 7 then (9, 4, 2) else (27, 13, 3)))) else (if Nat.blt r 12 then (if Nat.blt r 10 then (if Nat.blt r 9 then (3, 2, 1) else (27, 17, 3)) else (if Nat.blt r 11 then (3, 2, 1) else (27, 20, 3))) else (if Nat.blt r 14 then (if Nat.blt r 13 then (9, 8, 2) else (9, 8, 2)) else (if Nat.blt r 15 then (27, 26, 3) else (81, 80, 4)))))
def eqTriple : Nat × Nat × Nat → Nat × Nat × Nat → Bool
  | (a1, b1, u1), (a2, b2, u2) => Nat.beq a1 a2 && Nat.beq b1 b2 && Nat.beq u1 u2
def checkTblTree : Nat → Nat → Bool
  | 0, r => eqTriple (tbl16 r) (affIter 4 1 r 0)
  | d + 1, lo => checkTblTree d lo && checkTblTree d (lo + 2 ^ d)
private theorem checkTbl16_ok : checkTblTree 4 0 = true := rfl
private theorem tbl16_eq (r : Nat) (hr : r < 16) : tbl16 r = affIter 4 1 r 0 := by
  have aux : ∀ d lo, checkTblTree d lo = true → ∀ i, lo ≤ i → i < lo + 2 ^ d → eqTriple (tbl16 i) (affIter 4 1 i 0) = true := by
    intro d; induction d with
    | zero =>
      intro lo h i h1 h2
      have : i = lo := by omega
      subst this; exact h
    | succ d ih =>
      intro lo h i h1 h2; simp only [checkTblTree, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
      by_cases hlt : i < lo + 2 ^ d
      · exact ih lo h.1 i h1 hlt
      · exact ih (lo + 2 ^ d) h.2 i (by omega) (by omega)
  have h := aux 4 0 checkTbl16_ok r (Nat.zero_le r) hr
  rcases hp : tbl16 r with ⟨a1, b1, u1⟩
  rcases hq : affIter 4 1 r 0 with ⟨a2, b2, u2⟩
  rw [hp, hq] at h; simp only [eqTriple, Bool.and_eq_true] at h
  have ha := Nat.eq_of_beq_eq_true h.1.1; have hb := Nat.eq_of_beq_eq_true h.1.2; have hu := Nat.eq_of_beq_eq_true h.2
  subst ha; subst hb; subst hu; rfl

def smallTbl (x : Nat) : Nat × Nat := (if Nat.blt x 16 then (if Nat.blt x 8 then (if Nat.blt x 4 then (if Nat.blt x 2 then (if Nat.blt x 1 then (0, 0) else (0, 0)) else (if Nat.blt x 3 then (1, 0) else (5, 2))) else (if Nat.blt x 6 then (if Nat.blt x 5 then (2, 0) else (4, 1)) else (if Nat.blt x 7 then (6, 2) else (11, 5)))) else (if Nat.blt x 12 then (if Nat.blt x 10 then (if Nat.blt x 9 then (3, 0) else (13, 6)) else (if Nat.blt x 11 then (5, 1) else (10, 4))) else (if Nat.blt x 14 then (if Nat.blt x 13 then (7, 2) else (7, 2)) else (if Nat.blt x 15 then (12, 5) else (12, 5))))) else (if Nat.blt x 24 then (if Nat.blt x 20 then (if Nat.blt x 18 then (if Nat.blt x 17 then (4, 0) else (9, 3)) else (if Nat.blt x 19 then (14, 6) else (14, 6))) else (if Nat.blt x 22 then (if Nat.blt x 21 then (6, 1) else (6, 1)) else (if Nat.blt x 23 then (11, 4) else (11, 4)))) else (if Nat.blt x 28 then (if Nat.blt x 26 then (if Nat.blt x 25 then (8, 2) else (16, 7)) else (if Nat.blt x 27 then (8, 2) else (70, 41))) else (if Nat.blt x 30 then (if Nat.blt x 29 then (13, 5) else (13, 5)) else (if Nat.blt x 31 then (13, 5) else (67, 39))))))
def eqSmall (x : Nat) : Nat × Nat × Nat → Nat × Nat → Bool
  | (rx, re, ru), (se, su) => Nat.beq x 0 || (Nat.beq rx 1 && Nat.beq re se && Nat.beq ru su)
def checkSmallTree : Nat → Nat → Bool
  | 0, x => eqSmall x (runTail 75 x 0 0) (smallTbl x)
  | d + 1, lo => checkSmallTree d lo && checkSmallTree d (lo + 2 ^ d)
private theorem checkSmall_ok : checkSmallTree 5 0 = true := rfl

private theorem runTail_add_shift (k x e u : Nat) :
    runTail k x e u = let r := runTail k x 0 0; (r.1, e + r.2.1, u + r.2.2) := by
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
        simp only [hb2, ↓reduceIte]; rw [ih (x / 2) (e + 1) u, ih (x / 2) 1 0]; simp [Nat.add_assoc]
      · have hb2 : Nat.beq (x % 2) 0 = false := by
          cases h : Nat.beq (x % 2) 0
          · rfl
          · exact False.elim (h2 (Nat.eq_of_beq_eq_true h))
        simp only [hb2, Bool.false_eq_true, ↓reduceIte]; rw [ih ((3 * x + 1) / 2) (e + 1) (u + 1), ih ((3 * x + 1) / 2) 1 1]; simp [Nat.add_assoc]

private theorem runTail_freeze (k d x e u e0 u0 : Nat) (h : runTail k x e u = (1, e0, u0)) :
    runTail (k + d) x e u = (1, e0, u0) := by
  induction k generalizing x e u with
  | zero =>
    simp [runTail] at h; rcases h with ⟨rfl, rfl, rfl⟩
    induction d with
    | zero => rfl
    | succ d _ => simp [runTail]
  | succ k ih =>
    have hkd : k + 1 + d = (k + d) + 1 := by omega
    rw [hkd]; unfold runTail at h ⊢
    split at h
    · rename_i hb1; simp [hb1, h]
    · rename_i hb1; simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hb2; simp only [hb2, ↓reduceIte]; exact ih _ _ _ h
      · rename_i hb2; simp only [hb2, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ _ h

private theorem smallTbl_spec (x k e u : Nat) (hx1 : 1 ≤ x) (hx2 : x < 32) (hk : 75 ≤ k) :
    runTail k x e u = (1, e + (smallTbl x).1, u + (smallTbl x).2) := by
  have aux : ∀ d lo, checkSmallTree d lo = true → ∀ i, lo ≤ i → i < lo + 2 ^ d → eqSmall i (runTail 75 i 0 0) (smallTbl i) = true := by
    intro d; induction d with
    | zero =>
      intro lo h i h1 h2
      have : i = lo := by omega
      subst this; exact h
    | succ d ih =>
      intro lo h i h1 h2; simp only [checkSmallTree, Bool.and_eq_true] at h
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
    · have : x = 0 := Nat.eq_of_beq_eq_true hz
      omega
  simp only [eqSmall, hnz, Bool.false_or, Bool.and_eq_true] at h
  have hrx := Nat.eq_of_beq_eq_true h.1.1; have hre := Nat.eq_of_beq_eq_true h.1.2; have hru := Nat.eq_of_beq_eq_true h.2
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
        rcases hst : smallTbl x with ⟨de, du⟩; rw [hst] at hs; exact hs.symm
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
        rw [htb] at haff; dsimp only at haff; rw [ih, ← haff]
      · have hbk : Nat.ble 4 k = false := by
          cases h : Nat.ble 4 k
          · rfl
          · exact False.elim (hk4 (Nat.ble_eq.mp h))
        simp only [hbk, Bool.false_eq_true, ↓reduceIte]


def wFast (i : Nat) : Nat × Nat × Nat := runFast4 135 500 (131099 + 32 * i) 0 0

def evalOne (i : Nat) : Bool × Nat × Nat × Nat :=
  let r := wFast i
  let ok := Nat.beq r.1 1
  let bh := Nat.ble (r.2.1 + r.2.2) 119
  let bu := Nat.ble r.2.2 34
  (ok, if bh then 1 else 0, if bu then 1 else 0, if bh && bu then 1 else 0)

def comb : (Bool × Nat × Nat × Nat) → (Bool × Nat × Nat × Nat) → (Bool × Nat × Nat × Nat)
  | (o1, a1, b1, c1), (o2, a2, b2, c2) => (o1 && o2, a1 + a2, b1 + b2, c1 + c2)

def aggTree : Nat → Nat → (Bool × Nat × Nat × Nat)
  | 0, lo => evalOne lo
  | d + 1, lo => comb (aggTree d lo) (aggTree d (lo + 2 ^ d))

def aggList (h u : Nat → Bool) : List Nat → (Bool × Nat × Nat × Nat)
  | [] => (true, 0, 0, 0)
  | i :: xs => comb (Nat.beq (wFast i).1 1, if h i then 1 else 0, if u i then 1 else 0, if h i && u i then 1 else 0) (aggList h u xs)

private theorem aggList_append (h u : Nat → Bool) (xs ys : List Nat) :
    aggList h u (xs ++ ys) = comb (aggList h u xs) (aggList h u ys) := by
  induction xs with
  | nil =>
    rcases hr : aggList h u ys with ⟨o, a, b, c⟩
    simp [aggList, comb, hr]
  | cons x xs ih =>
    simp only [List.cons_append, aggList, ih]
    rcases h1 : aggList h u xs with ⟨o1, a1, b1, c1⟩
    rcases h2 : aggList h u ys with ⟨o2, a2, b2, c2⟩
    simp only [comb, Bool.and_assoc, Nat.add_assoc]

private theorem aggList_range' (h u : Nat → Bool)
    (hh : ∀ i, h i = Nat.ble ((wFast i).2.1 + (wFast i).2.2) 119)
    (hu : ∀ i, u i = Nat.ble (wFast i).2.2 34) :
    ∀ d lo, aggList h u (List.range' lo (2 ^ d)) = aggTree d lo := by
  intro d; induction d with
  | zero =>
    intro lo
    simp only [Nat.pow_zero, List.range', aggList, aggTree, evalOne, comb, hh, hu, Bool.and_true, Nat.add_zero]
  | succ d ih =>
    intro lo
    have hsplit : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
    have hcat : List.range' lo (2 ^ d + 2 ^ d) = List.range' lo (2 ^ d) ++ List.range' (lo + 2 ^ d) (2 ^ d) := by
      simp
    rw [hsplit, hcat, aggList_append, ih lo, ih (lo + 2 ^ d)]
    rfl

private theorem aggList_spec (h u : Nat → Bool) (xs : List Nat) :
    let r := aggList h u xs
    (r.1 = true → ∀ i ∈ xs, (wFast i).1 = 1) ∧
    r.2.1 = (xs.filter h).length ∧
    r.2.2.1 = (xs.filter u).length ∧
    r.2.2.2 = (xs.filter (fun i => h i && u i)).length := by
  induction xs with
  | nil =>
    simp [aggList]
  | cons x xs ih =>
    rcases hr : aggList h u xs with ⟨o, a, b, c⟩
    rw [hr] at ih; dsimp only at ih
    simp only [aggList, hr, comb, List.filter_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hok i hi
      simp only [Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact Nat.eq_of_beq_eq_true hok.1
      · exact ih.1 hok.2 i hmem
    · cases hx : h x <;> simp [ih.2.1, Nat.add_comm]
    · cases ux : u x <;> simp [ih.2.2.1, Nat.add_comm]
    · cases hx : h x <;> cases ux : u x <;> simp [ih.2.2.2, Nat.add_comm]

set_option maxHeartbeats 2000000 in
private theorem check_L9_0 : aggTree 9 0 = (true, 216, 173, 173) := rfl
set_option maxHeartbeats 2000000 in
private theorem check_L9_1 : aggTree 9 512 = (true, 222, 169, 169) := rfl
set_option maxHeartbeats 2000000 in
private theorem check_L9_2 : aggTree 9 1024 = (true, 199, 178, 178) := rfl
set_option maxHeartbeats 2000000 in
private theorem check_L9_3 : aggTree 9 1536 = (true, 196, 153, 153) := rfl
set_option maxHeartbeats 2000000 in
private theorem check_L9_4 : aggTree 9 2048 = (true, 211, 134, 134) := rfl
set_option maxHeartbeats 2000000 in
private theorem check_L9_5 : aggTree 9 2560 = (true, 195, 165, 165) := rfl
set_option maxHeartbeats 2000000 in
private theorem check_L9_6 : aggTree 9 3072 = (true, 192, 167, 167) := rfl
set_option maxHeartbeats 2000000 in
private theorem check_L9_7 : aggTree 9 3584 = (true, 191, 167, 167) := rfl
private theorem check_L10_0 : aggTree 10 0 = (true, 438, 342, 342) := by
  unfold aggTree; change comb (aggTree 9 0) (aggTree 9 512) = (true, 438, 342, 342)
  rw [check_L9_0, check_L9_1]; rfl
private theorem check_L10_1 : aggTree 10 1024 = (true, 395, 331, 331) := by
  unfold aggTree; change comb (aggTree 9 1024) (aggTree 9 1536) = (true, 395, 331, 331)
  rw [check_L9_2, check_L9_3]; rfl
private theorem check_L10_2 : aggTree 10 2048 = (true, 406, 299, 299) := by
  unfold aggTree; change comb (aggTree 9 2048) (aggTree 9 2560) = (true, 406, 299, 299)
  rw [check_L9_4, check_L9_5]; rfl
private theorem check_L10_3 : aggTree 10 3072 = (true, 383, 334, 334) := by
  unfold aggTree; change comb (aggTree 9 3072) (aggTree 9 3584) = (true, 383, 334, 334)
  rw [check_L9_6, check_L9_7]; rfl
private theorem check_L11_0 : aggTree 11 0 = (true, 833, 673, 673) := by
  unfold aggTree; change comb (aggTree 10 0) (aggTree 10 1024) = (true, 833, 673, 673)
  rw [check_L10_0, check_L10_1]; rfl
private theorem check_L11_1 : aggTree 11 2048 = (true, 789, 633, 633) := by
  unfold aggTree; change comb (aggTree 10 2048) (aggTree 10 3072) = (true, 789, 633, 633)
  rw [check_L10_2, check_L10_3]; rfl
private theorem check_L12_0 : aggTree 12 0 = (true, 1622, 1306, 1306) := by
  unfold aggTree; change comb (aggTree 11 0) (aggTree 11 2048) = (true, 1622, 1306, 1306)
  rw [check_L11_0, check_L11_1]; rfl

end TwoClocks0125

theorem Conjectures.Collatz.TwoClocks0125Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (131099+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 119); let u := fun i : Nat => decide ((w i).2.2 ≤ 34); let xs := List.range 4096; (∀ i : Nat, i < 4096 → (w i).1 = 1) ∧ (xs.filter h).length = 1622 ∧ (xs.filter u).length = 1306 ∧ (xs.filter (fun i => h i && u i)).length = 1306) := by
  intro step run w h u xs
  have hrun : ∀ fuel n, run fuel n = TwoClocks0125.runFast4 135 fuel n 0 0 := fun fuel n =>
    (TwoClocks0125.iter_eq_runTail step (fun _ => rfl) fuel n 0 0).trans
      (TwoClocks0125.runFast4_eq_runTail 135 fuel n 0 0).symm
  have hw : ∀ i, w i = TwoClocks0125.wFast i := by intro i; unfold TwoClocks0125.wFast; dsimp only [w]; rw [hrun]
  have hh : ∀ i, h i = Nat.ble ((TwoClocks0125.wFast i).2.1 + (TwoClocks0125.wFast i).2.2) 119 := by
    intro i; dsimp only [h]; rw [hw i]; cases hb : Nat.ble ((TwoClocks0125.wFast i).2.1 + (TwoClocks0125.wFast i).2.2) 119
    · have : ¬ ((TwoClocks0125.wFast i).2.1 + (TwoClocks0125.wFast i).2.2 ≤ 119) := by
        intro hle; have := Nat.ble_eq.mpr hle; rw [hb] at this; cases this
      simp [this]
    · have := Nat.le_of_ble_eq_true hb; simp [this]
  have hu : ∀ i, u i = Nat.ble (TwoClocks0125.wFast i).2.2 34 := by
    intro i; dsimp only [u]; rw [hw i]; cases hb : Nat.ble (TwoClocks0125.wFast i).2.2 34
    · have : ¬ ((TwoClocks0125.wFast i).2.2 ≤ 34) := by
        intro hle; have := Nat.ble_eq.mpr hle; rw [hb] at this; cases this
      simp [this]
    · have := Nat.le_of_ble_eq_true hb; simp [this]
  have hxs : xs = List.range' 0 (2 ^ 12) := by
    dsimp only [xs]; exact List.range_eq_range'
  have hagg : TwoClocks0125.aggList h u xs = (true, 1622, 1306, 1306) := by
    rw [hxs, TwoClocks0125.aggList_range' h u hh hu 12 0, TwoClocks0125.check_L12_0]
  have hspec := TwoClocks0125.aggList_spec h u xs
  rw [hagg] at hspec; dsimp only at hspec
  refine ⟨?_, hspec.2.1.symm, hspec.2.2.1.symm, hspec.2.2.2.symm⟩
  intro i hi
  rw [hw i]
  exact hspec.1 rfl i (by dsimp only [xs]; exact List.mem_range.mpr hi)
