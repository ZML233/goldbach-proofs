import Mathlib

theorem Conjectures.M08.ad {R : Type*} [Ring R] (e t z b : R)
    (hz : ∀ x, Commute z x) (hb : ∀ x, Commute b x) (P : ℕ → R)
    (p0 : P 0 = e) (p1 : (1+b) * P 1 = t * e)
    (recP : ∀ n, P (n+2) = t * P (n+1) - z * P n)
    (adams : ℕ → R) (had0 : adams 0 = 2) (had1 : adams 1 = t)
    (hadrec : ∀ n, adams (n + 2) = t * adams (n + 1) - z * adams n)
    (n : ℕ) :
    (1+b) * (P (n+2) - z * P n) = (adams (n+2) - z*b*adams n)*e := by
  let Q (m : ℕ) := (1+b) * P m
  have hc (x : R) : Commute (1+b) x := (Commute.one_left _).add_left (hb x)
  have recQ (m : ℕ) : Q (m+2) = t * Q (m+1) - z * Q m := by
    unfold Q
    rw [recP, mul_sub, (hc t).left_comm, (hc z).left_comm]
  have q0 : Q 0 = (1+b)*e := by unfold Q; rw [p0]
  have q1 : Q 1 = t*e := p1
  have recur (A : ℕ → R) (hA : ∀ m, A (m+2) = t * A (m+1) - z * A m)
      (c : R) (ht : Commute c t) (hz' : Commute c z) (m : ℕ) :
      A (m+2+2) - c * A (m+2) =
        t * (A (m+1+2) - c * A (m+1)) - z * (A (m+2) - c * A m) := by
    rw [hA (m+2),hA m,mul_sub c,ht.left_comm,hz'.left_comm]
    noncomm_ring
  rw [mul_sub, (hc z).left_comm]
  change Q (n+2) - z * Q n = _
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [recQ, hadrec, q0, q1, had0, had1]
    noncomm_ring
  | one =>
    rw [recQ, hadrec, show 1+1 = (0+2:ℕ) by rfl,recQ, hadrec, q0, q1, had0, had1]
    simp only [mul_sub t, (hz t).symm.left_comm, (hc t).symm.left_comm]
    noncomm_ring
  | more m hm hm' =>
    rw [recur Q recQ z (hz t) (Commute.refl _) m,
      recur adams hadrec (z*b) ((hz t).mul_left (hb t)) (hz _).symm m,
      hm, hm']
    noncomm_ring

theorem Conjectures.M08.recur {R : Type*} [Ring R] (e f t u z b : R)
    (hz : ∀ x, Commute z x) (hb : ∀ x, Commute b x)
    (ee : e * e = e) (ef : e * f = e) (uf : u * f = u)
    (compress : ((1 + b) * e) * u * e = t * e)
    (rank : u * u - z * b * f = u * ((1 + b) * e) * u - z * ((1 + b) * e)) :
    let P := fun i : ℕ => e * u ^ i * e
    ∀ n, P (n+2) = t * P (n+1) - z * P n := by
  intro P n
  have hb1 (x : R) : Commute (1+b) x := (Commute.one_left x).add_left (hb x)
  have ec : e * (u * ((1+b) * e) * u) = t * e * u := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← (hb1 (e*u)).eq,
      ← mul_assoc, compress]
  have ez : e * (z * b * f) = z * b * e := by
    rw [← mul_assoc, ← ((hz e).mul_left (hb e)).eq, mul_assoc, ef]
  have ea : e * (z * ((1+b) * e)) = z * e + z * b * e := by
    rw [← mul_assoc, ← (hz e).eq, mul_assoc, ← mul_assoc e (1+b),
      ← (hb1 e).eq, mul_assoc (1+b), ee, ← mul_assoc, mul_add, mul_one, add_mul]
  have h := congrArg (fun x => e * x) rank
  change e * (_ - _) = e * (_ - _) at h
  rw [mul_sub,mul_sub,ec,ez,ea,← sub_sub] at h
  have eq : e * (u * u) = t * e * u - z * e := sub_left_injective h
  have q := congrArg (fun x => x * u^n * e) eq
  rw [sub_mul,sub_mul] at q
  simp only [P,pow_succ',mul_assoc] at q ⊢
  exact q

theorem Conjectures.M08.trace {R M : Type*} [Ring R] [AddCommGroup M] (τ : R →+ M) (e f t u z b : R) (hz : ∀ x, Commute z x) (hb : ∀ x, Commute b x) (ee : e * e = e) (ef : e * f = e) (uf : u * f = u) (compress : ((1 + b) * e) * u * e = t * e) (rank : u * u - z * b * f = u * ((1 + b) * e) * u - z * ((1 + b) * e)) (cyce : ∀ x, τ (e * x) = τ (x * e)) (cycu : ∀ x, τ (u * x) = τ (x * u))
    (n : ℕ) (c : R) (hc : ∀ x, Commute c x) :
    let P := fun i : ℕ => e * u^i * e
    τ (c * ((u^(n+2) - z*b*u^n) * f)) = τ (c * ((1+b) * (P (n+2) - z * P n))) := by
  intro P
  have hw (x : R) : Commute (1 + b) x := (Commute.one_left x).add_left (hb x)
  have aux (d : R) (hd : ∀ x, Commute d x) (i : ℕ) :
      τ (d * u^i * e) = τ (d * P i) := by
    unfold P
    rw [← mul_assoc d, ← mul_assoc d, (hd e).eq, mul_assoc e d, mul_assoc e,
      cyce, mul_assoc _ e e, ee]
  have hzero : (u^(n+2) - z*b*u^n) * f = u^n * (u * u - z * b * f) := by
    rw [pow_add, pow_two, sub_mul, mul_sub, mul_assoc (u ^ n) (u*u) f,
      mul_assoc u u f, uf, ((hz (u ^ n)).mul_left (hb _)).eq, mul_assoc _ (z*b) f]
  rw [hzero, rank, mul_sub, mul_sub, map_sub, mul_sub, mul_sub, map_sub]
  congr 1
  · calc
      _ = τ (c * (u^n * (u * ((1+b)*e))) * u) := by simp only [mul_assoc]
      _ = τ (u * (c * (u^n * (u * ((1+b)*e))))) := (cycu _).symm
      _ = τ ((c * (1+b)) * u^(n+2) * e) := by
        rw [← mul_assoc u c, ← (hc u).eq, pow_succ, pow_succ',
          mul_assoc c (1+b), (hw (u * u^n * u)).eq]
        simp only [mul_assoc]
      _ = τ (c * ((1+b) * P (n+2))) := by
        rw [aux _ (fun x => (hc x).mul_left (hw x)), mul_assoc]
  · calc
      _ = τ (((c * (1+b)) * z) * u^n * e) := by
        rw [mul_assoc c (1+b), (hw z).eq, mul_assoc c _ (u^n), ((hz (u^n)).mul_left (hw (u^n))).eq]
        simp only [mul_assoc]
      _ = τ (c * ((1+b) * (z * P n))) := by
        rw [aux _ (fun x => ((hc x).mul_left (hw x)).mul_left (hz x))]
        simp only [mul_assoc]


theorem Conjectures.Bsd.ClosureSupRcCocenterReel : (by classical exact ∀ {R M : Type*} [Ring R] [AddCommGroup M] (τ : R →+ M) (e f t u z b : R) (hz : ∀ x, Commute z x) (hb : ∀ x, Commute b x) (ee : e * e = e) (ef : e * f = e) (uf : u * f = u) (compress : ((1 + b) * e) * u * e = t * e) (rank : u * u - z * b * f = u * ((1 + b) * e) * u - z * ((1 + b) * e)) (cyce : ∀ x, τ (e * x) = τ (x * e)) (cycu : ∀ x, τ (u * x) = τ (x * u)) (adams : ℕ → R) (had0 : adams 0 = 2) (had1 : adams 1 = t) (hadrec : ∀ n, adams (n + 2) = t * adams (n + 1) - z * adams n) (n k : ℕ), τ ((u ^ (n + 2 * k) - (z * b) ^ k * u ^ n) * f) = τ ((adams (n + 2 * k) - (z * b) ^ k * adams n) * e)) := by
  intro R M _ _ τ e f t u z b hz hb ee ef uf compress rank cyce cycu A a0 a1 recA n k
  let P := fun i : ℕ => e * u ^ i * e
  have p0 : P 0 = e := by simp [P,ee]
  have p1 : (1+b) * P 1 = t * e := by unfold P; rw [pow_one,← mul_assoc,← mul_assoc,compress]
  have recP := Conjectures.M08.recur e f t u z b hz hb ee ef uf compress rank
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have tr := Conjectures.M08.trace τ e f t u z b hz hb ee ef uf compress rank cyce cycu
      n ((z*b)^k) (fun x => ((hz x).mul_left (hb x)).pow_left k)
    dsimp only at tr
    rw [Conjectures.M08.ad e t z b hz hb P p0 p1 recP A a0 a1 recA n] at tr
    have split (v : ℕ → R) (a : R) :
        (v (n + 2*(k+1)) - (z*b)^(k+1)*v n)*a =
          (v (n+2+2*k) - (z*b)^k*v (n+2))*a + (z*b)^k*((v (n+2) - z*b*v n)*a) := by
      rw [show n+2*(k+1) = n+2+2*k by omega,pow_succ]
      simp only [sub_mul,mul_sub,mul_assoc]
      abel
    rw [split (fun j => u^j) f,split A e,map_add,map_add,tr,ih]
